/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.InductiveLimit
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_6.SeminormExtension

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.Separation

/-!
# Strict Countable Locally Convex Inductive Limits

This module establishes the structural, boundedness, and completeness theory of strict countable
locally convex inductive limits over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Gluing compatible seminorms (`Seminorm.glueOfInductive`)**: a family of seminorms
   $(p_n)_{n \in \mathbb{N}}$ satisfying $p_{n+1} \circ T_n = p_n$ descends uniquely to a seminorm
   $P$ on any inductive cocone $(L, \iota)$ with injective stage maps covering $L$, and $P$ is
   continuous when $L$ carries the final locally convex topology.
2. **Infimal-convolution and continuous seminorm extensions (`Seminorm.infConv`,
   `Seminorm.exists_continuous_extension_of_strictInductive`,
   `Seminorm.exists_extension_of_isInducing`)**: infimal convolution of seminorms along a linear
   map and continuous extension of seminorms along inducing maps and strict inductive limits.
3. **Embeddings, automatic Hausdorffness, and closed stages (Schaefer Ch. II, 6.4)**:
   - Every stage inclusion $\iota_m \colon E_m \to L$ is a topological embedding
     (`LocallyConvex.isEmbedding_of_strictInductive`).
   - If every stage $E_m$ is Hausdorff, then $L$ is automatically Hausdorff
     (`LocallyConvex.t2Space_of_strictInductive`).
   - If every step $T_m \colon E_m \to E_{m+1}$ is a closed embedding, then every stage inclusion
     $\iota_m \colon E_m \to L$ is a closed embedding
     (`LocallyConvex.isClosedEmbedding_of_closedStrictInductive`).
4. **Regularity of strict inductive limits with closed steps (Schaefer Ch. II, 6.5)**:
   When every step $T_m$ is a closed embedding (in particular when every stage $E_m$ is complete
   and Hausdorff), a subset $B \subseteq L$ is von Neumann bounded if and only if there exists
   $m \in \mathbb{N}$ and a von Neumann bounded subset $B_m \subseteq E_m$ such that
   $B = \iota_m(B_m)$ (`LocallyConvex.exists_stage_isVonNBounded_of_closedStrictInductive`,
   `LocallyConvex.isVonNBounded_iff_exists_stage_of_closedStrictInductive`).
5. **Completeness and quasi-completeness (Köthe–Schaefer)**:
   Every strict countable locally convex inductive limit of complete locally convex spaces is
   complete (`LocallyConvex.completeSpace_of_strictInductive`) and quasi-complete
   (`LocallyConvex.quasiCompleteSpace_of_strictInductive`).

All results are established both for an arbitrary inductive cocone $(L, \iota)$ carrying the final
locally convex topology and for the canonical construction `LocallyConvex.CountableInductiveLimit`.

## Main declarations

- `Seminorm.glueOfInductive`, `Seminorm.glueOfInductive_comp`, `Seminorm.continuous_glueOfInductive`
- `Seminorm.infConv`, `Seminorm.infConv_apply`, `Seminorm.infConv_le`, `Seminorm.infConv_comp_eq`,
  `Seminorm.continuous_infConv`, `Seminorm.le_infConv_of_forall_le`,
  `Seminorm.exists_extension_of_isInducing`, `Seminorm.exists_extension_of_isInducing_polynormable`,
  `Seminorm.exists_extension_of_isInducing_ge_of_not_mem_range`,
  `Seminorm.exists_continuous_extension_of_strictInductive`,
  `Seminorm.exists_continuous_extension_ge_of_closedStrictInductive`
- `LocallyConvex.isEmbedding_of_strictInductive`, `LocallyConvex.t2Space_of_strictInductive`,
  `LocallyConvex.isClosedEmbedding_of_closedStrictInductive`,
  `LocallyConvex.exists_stage_isVonNBounded_of_closedStrictInductive`,
  `LocallyConvex.isVonNBounded_iff_exists_stage_of_closedStrictInductive`,
  `LocallyConvex.exists_stage_isVonNBounded_of_completeStrictInductive`,
  `LocallyConvex.completeSpace_of_strictInductive`,
  `LocallyConvex.quasiCompleteSpace_of_strictInductive`
- `LocallyConvex.CountableInductiveLimit.isEmbedding_of`,
  `LocallyConvex.CountableInductiveLimit.t2Space_of_isEmbedding`,
  `LocallyConvex.CountableInductiveLimit.isClosedEmbedding_of`,
  `LocallyConvex.CountableInductiveLimit.exists_stage_isVonNBounded_of_isClosedEmbedding`,
  `LocallyConvex.CountableInductiveLimit.isVonNBounded_iff_exists_stage_of_isClosedEmbedding`,
  `LocallyConvex.CountableInductiveLimit.exists_stage_isVonNBounded_of_completeSpace`,
  `LocallyConvex.CountableInductiveLimit.completeSpace`,
  `LocallyConvex.CountableInductiveLimit.quasiCompleteSpace`
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter Function Set TopologicalSpace Topology UniformSpace
open scoped ComplexOrder Pointwise Uniformity

namespace Seminorm

section GlueInductive

variable {𝕜 : Type*} [NormedField 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [TopologicalSpace L]

private lemma comp_inductiveTransition_of_succ {p : ∀ n, Seminorm 𝕜 (E n)}
    (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) {m n : ℕ} (hmn : m ≤ n) :
    (p n).comp (LocallyConvex.inductiveTransition T hmn).toLinearMap = p m := by
  induction n, hmn using Nat.le_induction with
  | base =>
    ext x
    simp
  | succ n hmn ih =>
    ext x
    rw [Seminorm.comp_apply, ← LocallyConvex.inductiveTransition_succ_right T hmn]
    change p (n + 1) (T n (LocallyConvex.inductiveTransition T hmn x)) = p m x
    have hstep := congr($(hp n) (LocallyConvex.inductiveTransition T hmn x))
    rw [Seminorm.comp_apply] at hstep
    exact hstep.trans (congr($(ih) x))

private lemma exists_stage_seminorm_eq {ι : ∀ n, E n →L[𝕜] L}
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) {p : ∀ n, Seminorm 𝕜 (E n)}
    (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) {j k : ℕ} (hjk : j ≤ k) (y : E j) :
    ∃ y' : E k, ι k y' = ι j y ∧ p k y' = p j y :=
  ⟨LocallyConvex.inductiveTransition T hjk y,
    congr($(LocallyConvex.comp_inductiveTransition_of_succ hι hjk) y),
    congr($(comp_inductiveTransition_of_succ hp hjk) y)⟩

private lemma seminorm_apply_eq_of_eq {ι : ∀ n, E n →L[𝕜] L}
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    {p : ∀ n, Seminorm 𝕜 (E n)} (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    {j k : ℕ} {y : E j} {y' : E k} (h : ι j y = ι k y') : p j y = p k y' := by
  rcases le_total j k with hjk | hkj
  · obtain ⟨z, hz, hpz⟩ := exists_stage_seminorm_eq hι hp hjk y
    rw [← hpz, hinj k (hz.trans h)]
  · obtain ⟨z, hz, hpz⟩ := exists_stage_seminorm_eq hι hp hkj y'
    rw [← hpz, hinj j (h.trans hz.symm)]

/-- Glues a compatible family of seminorms `p n : Seminorm 𝕜 (E n)` (`p (n + 1) ∘ T n = p n`) onto
an inductive cocone `(L, ι)` whose injective stage maps cover `L`. -/
@[expose]
def glueOfInductive (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) :
    Seminorm 𝕜 L where
  toFun x := p (hcover x).choose (hcover x).choose_spec.choose
  map_zero' := by
    have hz : p (hcover 0).choose (hcover 0).choose_spec.choose = p 0 0 :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover 0).choose_spec.choose_spec.trans (map_zero (ι 0)).symm)
    rw [hz, map_zero]
  add_le' x₁ x₂ := by
    let m₁ := (hcover x₁).choose
    let y₁ := (hcover x₁).choose_spec.choose
    let m₂ := (hcover x₂).choose
    let y₂ := (hcover x₂).choose_spec.choose
    have hy₁ : ι m₁ y₁ = x₁ := (hcover x₁).choose_spec.choose_spec
    have hy₂ : ι m₂ y₂ = x₂ := (hcover x₂).choose_spec.choose_spec
    obtain ⟨z₁, hz₁, hp₁⟩ := exists_stage_seminorm_eq hι hp (le_max_left m₁ m₂) y₁
    obtain ⟨z₂, hz₂, hp₂⟩ := exists_stage_seminorm_eq hι hp (le_max_right m₁ m₂) y₂
    have heq : ι (max m₁ m₂) (z₁ + z₂) = x₁ + x₂ := by
      rw [map_add, hz₁, hz₂, hy₁, hy₂]
    have hsum : p (hcover (x₁ + x₂)).choose (hcover (x₁ + x₂)).choose_spec.choose =
        p (max m₁ m₂) (z₁ + z₂) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (x₁ + x₂)).choose_spec.choose_spec.trans heq.symm)
    rw [hsum, ← hp₁, ← hp₂]
    exact map_add_le_add (p (max m₁ m₂)) z₁ z₂
  neg' x := by
    have heq : ι (hcover x).choose (-(hcover x).choose_spec.choose) = -x := by
      rw [map_neg, (hcover x).choose_spec.choose_spec]
    have hneg : p (hcover (-x)).choose (hcover (-x)).choose_spec.choose =
        p (hcover x).choose (-(hcover x).choose_spec.choose) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (-x)).choose_spec.choose_spec.trans heq.symm)
    rw [hneg, map_neg_eq_map]
  smul' c x := by
    have heq : ι (hcover x).choose (c • (hcover x).choose_spec.choose) = c • x := by
      rw [map_smul, (hcover x).choose_spec.choose_spec]
    have hsmul : p (hcover (c • x)).choose (hcover (c • x)).choose_spec.choose =
        p (hcover x).choose (c • (hcover x).choose_spec.choose) :=
      seminorm_apply_eq_of_eq hι hinj hp
        ((hcover (c • x)).choose_spec.choose_spec.trans heq.symm)
    rw [hsmul, map_smul_eq_mul]

/-- Evaluating `Seminorm.glueOfInductive` on the image of `ι n` recovers `p n`. -/
@[simp, grind =]
theorem glueOfInductive_apply (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    (n : ℕ) (z : E n) :
    glueOfInductive ι hι hinj hcover p hp (ι n z) = p n z :=
  seminorm_apply_eq_of_eq hι hinj hp ((hcover (ι n z)).choose_spec.choose_spec)

/-- Composing `Seminorm.glueOfInductive` with `ι n` recovers `p n`. -/
@[simp]
theorem glueOfInductive_comp (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) (n : ℕ) :
    (glueOfInductive ι hι hinj hcover p hp).comp (ι n).toLinearMap = p n := by
  ext z
  exact glueOfInductive_apply ι hι hinj hcover p hp n z

end GlueInductive

section StrictExtensions

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- When `L` carries `TauCeti.finalLocallyConvexTopology` for `ι`, `glueOfInductive` is continuous
provided every stage seminorm `p n` is continuous. -/
theorem continuous_glueOfInductive (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (p : ∀ n, Seminorm 𝕜 (E n)) (hp : ∀ n, (p (n + 1)).comp (T n).toLinearMap = p n)
    (hp_cont : ∀ n, Continuous (p n)) :
    Continuous (glueOfInductive ι hι hinj hcover p hp) := by
  have hcont : @Continuous L ℝ
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) inferInstance
      (glueOfInductive ι hι hinj hcover p hp) := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
      (fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)]
    intro n
    have hcomp : (glueOfInductive ι hι hinj hcover p hp).comp (ι n).toLinearMap = p n :=
      glueOfInductive_comp ι hι hinj hcover p hp n
    change Continuous ((glueOfInductive ι hι hinj hcover p hp).comp (ι n).toLinearMap)
    rw [hcomp]
    exact hp_cont n
  rwa [← htL] at hcont

variable [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]

/-- Recursively extends a continuous seminorm `p₀` on stage `E m` along topologically inducing
step maps `T n : E n →L[𝕜] E (n + 1)` to a compatible family of continuous seminorms on all
stages `E n`. -/
private theorem exists_compatible_continuous_seminorm_family (hT : ∀ n, IsInducing (T n))
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) :
    ∃ p : ∀ n, Seminorm 𝕜 (E n),
      (∀ n, Continuous (p n)) ∧ (∀ n, (p (n + 1)).comp (T n).toLinearMap = p n) ∧ p m = p₀ := by
  let extStep : ∀ k, {q : Seminorm 𝕜 (E (m + k)) // Continuous q} →
      {q : Seminorm 𝕜 (E (m + (k + 1))) // Continuous q} :=
    fun k q ↦
      let h := exists_continuous_extension_of_isInducing (T (m + k)) (hT (m + k)) q.property
      ⟨h.choose, h.choose_spec.1⟩
  have hextStep_comp : ∀ k (q : {q : Seminorm 𝕜 (E (m + k)) // Continuous q}),
      (extStep k q).val.comp (T (m + k)).toLinearMap = q.val :=
    fun k q ↦ (exists_continuous_extension_of_isInducing (T (m + k)) (hT (m +
        k)) q.property).choose_spec.2
  let seq : ∀ k, {q : Seminorm 𝕜 (E (m + k)) // Continuous q} :=
    Nat.rec ⟨p₀, hp₀⟩ extStep
  let p : ∀ n, Seminorm 𝕜 (E n) := fun n ↦
    if h : m ≤ n then
      (Nat.add_sub_cancel' h ▸ (seq (n - m)).val : Seminorm 𝕜 (E n))
    else
      p₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).toLinearMap
  have hp_ge : ∀ d : ℕ, p (m + d) = (seq d).val := fun d ↦ by
    simp only [p, Nat.le_add_right, ↓reduceDIte]
    have hsub : m + d - m = d := Nat.add_sub_cancel_left m d
    generalize Nat.add_sub_cancel' (Nat.le_add_right m d) = pf
    revert pf
    rw [hsub]
    intro pf
    rfl
  have hp_lt : ∀ n (h : ¬ m ≤ n),
      p n = p₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).toLinearMap :=
    fun n h ↦ dite_eq_right h
  refine ⟨p, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · by_cases h : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hp_ge d]
      exact (seq d).property
    · rw [hp_lt n h]
      exact hp₀.comp (LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h)).continuous
  · by_cases h : m ≤ n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      change (p (m + (d + 1))).comp (T (m + d)).toLinearMap = p (m + d)
      rw [hp_ge (d + 1), hp_ge d]
      exact hextStep_comp d (seq d)
    · by_cases h' : m ≤ n + 1
      · have hmeq : m = n + 1 := le_antisymm h' (Nat.succ_le_of_lt (Nat.lt_of_not_ge h))
        subst hmeq
        have hpm : p (n + 1) = p₀ := hp_ge 0
        rw [hpm, hp_lt n h]
        have htr : LocallyConvex.inductiveTransition T (Nat.le_of_not_ge h) = T n :=
          LocallyConvex.inductiveTransition_succ T n
        rw [htr]
      · rw [hp_lt (n + 1) h', hp_lt n h]
        ext x
        simp only [Seminorm.comp_apply]
        have hcomp := LocallyConvex.inductiveTransition_comp T (Nat.le_succ n)
          (Nat.le_of_not_ge h')
        rw [LocallyConvex.inductiveTransition_succ] at hcomp
        exact congrArg p₀ (congr($hcomp x))
  · exact hp_ge 0

/-- **Continuous seminorm extension to a strict inductive limit**: if every step map `T n` is
topologically inducing between locally convex spaces and `L` carries the final locally convex
topology, then every continuous seminorm on any stage `E m` extends to a continuous seminorm on
`L`. -/
theorem exists_continuous_extension_of_strictInductive (hT : ∀ n, IsInducing (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) :
    ∃ P : Seminorm 𝕜 L, Continuous P ∧ P.comp (ι m).toLinearMap = p₀ := by
  obtain ⟨p, hp_cont, hp_compat, hpm⟩ := exists_compatible_continuous_seminorm_family hT m hp₀
  refine ⟨glueOfInductive ι hι hinj hcover p hp_compat,
    continuous_glueOfInductive ι hι hinj hcover htL p hp_compat hp_cont, ?_⟩
  rw [glueOfInductive_comp, hpm]

/-- **Continuous seminorm extension with point separation on a closed-step strict inductive limit**:
if every step map `T n` is a closed embedding and `x₀ ∉ Set.range (ι m)`, then any continuous
seminorm `p₀` on `E m` extends to a continuous seminorm `P` on `L` with `C ≤ P x₀`. -/
theorem exists_continuous_extension_ge_of_closedStrictInductive
    (hT : ∀ n, IsClosedEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) {p₀ : Seminorm 𝕜 (E m)} (hp₀ : Continuous p₀) {x₀ : L} (hx₀ : x₀ ∉ range (ι m))
    (C : ℝ) :
    ∃ P : Seminorm 𝕜 L, Continuous P ∧ P.comp (ι m).toLinearMap = p₀ ∧ C ≤ P x₀ := by
  obtain ⟨k, y₀, hy₀⟩ := hcover x₀
  have hmk : m ≤ k := by
    by_contra! hkm
    apply hx₀
    refine ⟨LocallyConvex.inductiveTransition T hkm.le y₀, ?_⟩
    rw [← ContinuousLinearMap.comp_apply, LocallyConvex.comp_inductiveTransition_of_succ hι hkm.le,
      hy₀]
  have hcl : IsClosedEmbedding (LocallyConvex.inductiveTransition T hmk) :=
    LocallyConvex.inductiveTransition_isClosedEmbedding hT hmk
  have hy₀_not : y₀ ∉ closure (range (LocallyConvex.inductiveTransition T hmk)) := by
    rw [hcl.isClosed_range.closure_eq]
    rintro ⟨z, hz⟩
    apply hx₀
    refine ⟨z, ?_⟩
    rw [← LocallyConvex.comp_inductiveTransition_of_succ hι hmk, ContinuousLinearMap.comp_apply,
      hz, hy₀]
  obtain ⟨p_k, hpk_cont, hpk_comp, hpk_ge⟩ :=
    exists_continuous_extension_ge_of_not_mem_closure (LocallyConvex.inductiveTransition T hmk)
      hcl.isInducing hp₀ hy₀_not C
  obtain ⟨P, hP_cont, hP_comp⟩ :=
    exists_continuous_extension_of_strictInductive (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL
      k hpk_cont
  refine ⟨P, hP_cont, ?_, ?_⟩
  · ext z
    have h1 := congr($hP_comp (LocallyConvex.inductiveTransition T hmk z))
    rw [Seminorm.comp_apply] at h1
    change P (ι k (LocallyConvex.inductiveTransition T hmk z)) = _ at h1
    rw [← ContinuousLinearMap.comp_apply, LocallyConvex.comp_inductiveTransition_of_succ hι hmk]
      at h1
    change P (ι m z) = p₀ z
    rw [h1]
    exact congr($hpk_comp z)
  · rw [← hy₀]
    have h1 := congr($hP_comp y₀)
    rw [Seminorm.comp_apply] at h1
    exact hpk_ge.trans_eq h1.symm

end StrictExtensions

section InfConv

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The infimal convolution seminorm $q(y) = \inf_{x \in E} (p(x) + r(y - T x))$ on $F$,
combining a seminorm $p$ on $E$ with an ambient seminorm $r$ on $F$ along a linear map
$T \colon E \to F$. When $p \le r \circ T$, its pullback along $T$ equals $p$ identically
(`Seminorm.infConv_comp_eq`). -/
@[expose]
def infConv (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    Seminorm 𝕜 F :=
  have hbdd : ∀ y : F, BddBelow (Set.range fun x : E ↦ p x + r (y - T x)) := fun _ ↦
    ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)⟩
  have hne : ∀ y : F, (Set.range fun x : E ↦ p x + r (y - T x)).Nonempty := fun y ↦
    ⟨p 0 + r (y - T 0), 0, rfl⟩
  Seminorm.ofSMulLE (fun y ↦ sInf (Set.range fun x : E ↦ p x + r (y - T x)))
    (le_antisymm
      (le_trans (csInf_le (hbdd 0) ⟨0, rfl⟩) (by simp))
      (le_csInf (hne 0) <| by
        rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)))
    (fun y₁ y₂ ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := exists_lt_of_csInf_lt (hne y₁) (lt_add_of_pos_right _ hε2)
      obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := exists_lt_of_csInf_lt (hne y₂) (lt_add_of_pos_right _ hε2)
      have hle_sum : sInf (Set.range fun x : E ↦ p x + r (y₁ + y₂ - T x)) ≤
          p (x₁ + x₂) + r (y₁ + y₂ - T (x₁ + x₂)) :=
        csInf_le (hbdd (y₁ + y₂)) ⟨x₁ + x₂, rfl⟩
      have htri : p (x₁ + x₂) + r (y₁ + y₂ - T (x₁ + x₂)) ≤
          (p x₁ + r (y₁ - T x₁)) + (p x₂ + r (y₂ - T x₂)) := by
        have hsub : y₁ + y₂ - T (x₁ + x₂) = (y₁ - T x₁) + (y₂ - T x₂) := by
          rw [map_add]; abel
        rw [hsub]
        linarith [map_add_le_add p x₁ x₂, map_add_le_add r (y₁ - T x₁) (y₂ - T x₂)]
      linarith)
    (fun c y ↦ by
      rcases eq_or_ne c 0 with rfl | hc
      · simp only [zero_smul, norm_zero, zero_mul]
        exact le_trans (csInf_le (hbdd 0) ⟨0, rfl⟩) (by simp)
      · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (hne y)
          (lt_add_of_pos_right _ (div_pos hε hc_pos))
        have hle_c : sInf (Set.range fun z : E ↦ p z + r (c • y - T z)) ≤
            p (c • x) + r (c • y - T (c • x)) :=
          csInf_le (hbdd (c • y)) ⟨c • x, rfl⟩
        have hhom : p (c • x) + r (c • y - T (c • x)) = ‖c‖ * (p x + r (y - T x)) := by
          rw [T.map_smul c x, ← smul_sub, map_smul_eq_mul, map_smul_eq_mul, mul_add]
        have hmul : ‖c‖ * (p x + r (y - T x)) <
            ‖c‖ * (sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε / ‖c‖) :=
          mul_lt_mul_of_pos_left hx hc_pos
        have hrhs : ‖c‖ * (sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε / ‖c‖) =
            ‖c‖ * sInf (Set.range fun x : E ↦ p x + r (y - T x)) + ε := by
          rw [mul_add, mul_div_cancel₀ _ hc_pos.ne']
        linarith)

/-- Pointwise evaluation formula for `Seminorm.infConv`. -/
@[simp, grind =]
theorem infConv_apply (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    infConv T p r y = sInf (Set.range fun x : E ↦ p x + r (y - T x)) := rfl

private lemma infConv_bddBelow (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    BddBelow (Set.range fun x : E ↦ p x + r (y - T x)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact add_nonneg (apply_nonneg p x) (apply_nonneg r _)⟩

private lemma infConv_nonempty (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (y : F) :
    (Set.range fun x : E ↦ p x + r (y - T x)).Nonempty :=
  ⟨p 0 + r (y - T 0), 0, rfl⟩

/-- The infimal convolution seminorm is dominated by the ambient seminorm $r$. -/
theorem infConv_le (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) :
    infConv T p r ≤ r := fun y ↦ by
  rw [infConv_apply]
  exact le_trans (csInf_le (infConv_bddBelow T p r y) ⟨0, rfl⟩) (by simp)

/-- Pulling back `Seminorm.infConv T p r` along $T$ recovers $p$ identically whenever
$p \le r \circ T$. -/
@[simp]
theorem infConv_comp_eq (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F)
    (hle : p ≤ r.comp T) : (infConv T p r).comp T = p := by
  ext x₀
  rw [Seminorm.comp_apply, infConv_apply]
  refine le_antisymm ?_ ?_
  · exact le_trans (csInf_le (infConv_bddBelow T p r (T x₀)) ⟨x₀, rfl⟩) (by simp)
  · refine le_csInf (infConv_nonempty T p r (T x₀)) ?_
    rintro _ ⟨x, rfl⟩
    have h1 : p (x₀ - x) ≤ r (T x₀ - T x) := by
      simpa [Seminorm.comp_apply, map_sub] using hle (x₀ - x)
    have h2 : p x₀ ≤ p x + p (x₀ - x) := by
      have hadd : x₀ = x + (x₀ - x) := by abel
      conv_lhs => rw [hadd]
      exact map_add_le_add p x (x₀ - x)
    linarith

/-- If the ambient seminorm $r$ is continuous on a topological additive group $F$, then
`Seminorm.infConv T p r` is continuous. -/
theorem continuous_infConv [TopologicalSpace F] [IsTopologicalAddGroup F]
    (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F) (hr : Continuous r) :
    Continuous (infConv T p r) :=
  Seminorm.continuous_of_le hr (infConv_le T p r)

/-- A uniform lower bound $C \le r(y_0 - T x)$ for all $x \in E$ implies
$C \le (\mathrm{infConv}\; T\; p\; r)(y_0)$. -/
theorem le_infConv_of_forall_le (T : E →ₗ[𝕜] F) (p : Seminorm 𝕜 E) (r : Seminorm 𝕜 F)
    {y₀ : F} {C : ℝ} (hC : ∀ x : E, C ≤ r (y₀ - T x)) :
    C ≤ infConv T p r y₀ := by
  rw [infConv_apply]
  refine le_csInf (infConv_nonempty T p r y₀) ?_
  rintro _ ⟨x, rfl⟩
  linarith [apply_nonneg p x, hC x]

end InfConv

section EmbeddingExtension

/-- Every continuous $\mathbb{K}$-seminorm $p$ on $E$ extends to a continuous $\mathbb{K}$-seminorm
$q$ on a locally convex space $F$ along any topology-inducing $\mathbb{K}$-linear map
$T \colon E \to F$. -/
theorem exists_extension_of_isInducing {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    {T : E →ₗ[𝕜] F} (hT : Topology.IsInducing T)
    {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T = p :=
  exists_continuous_extension_of_isInducing ⟨T, hT.continuous⟩ hT hp

/-- Every continuous seminorm $p$ on $E$ extends to a continuous seminorm $q$ on a polynormable
space $F$ along any topology-inducing linear map $T \colon E \to F$. -/
theorem exists_extension_of_isInducing_polynormable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    {T : E →ₗ[𝕜] F} (hT : Topology.IsInducing T) {p : Seminorm 𝕜 E} (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T = p := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  obtain ⟨r, hr_cont, hle⟩ := Seminorm.exists_le_comp_of_isInducing (f := T) hp hT
  exact ⟨infConv T p r, continuous_infConv T p r hr_cont, infConv_comp_eq T p r hle⟩

/-- **Prescribed-value seminorm extension off a closed subspace**: along a topology-inducing
$\mathbb{K}$-linear map $T \colon E \to F$ with closed range in a locally convex space $F$,
any continuous $\mathbb{K}$-seminorm $p$ on $E$ extends to a continuous $\mathbb{K}$-seminorm $q$
on $F$ satisfying $q \circ T = p$ and $C \le q(y_0)$ for a given $y_0 \notin \mathrm{range}(T)$
and $C \in \mathbb{R}$. -/
theorem exists_extension_of_isInducing_ge_of_not_mem_range {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
    {T : E →ₗ[𝕜] F} (hT : Topology.IsInducing T) (hclosed : IsClosed (Set.range T))
    {p : Seminorm 𝕜 E} (hp : Continuous p) {y₀ : F} (hy₀ : y₀ ∉ Set.range T) (C : ℝ) :
    ∃ q : Seminorm 𝕜 F, Continuous q ∧ q.comp T = p ∧ C ≤ q y₀ :=
  exists_continuous_extension_ge_of_not_mem_closure ⟨T, hT.continuous⟩ hT hp
    (by simpa [hclosed.closure_eq] using hy₀) C

end EmbeddingExtension

end Seminorm

namespace LocallyConvex

section StrictInductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- **Schaefer Ch. II, 6.4 (inducing stage maps)**: in a strict countable locally convex inductive
limit (each step `T n` topologically inducing and stage maps `ι n` injective), every canonical
stage map `ι m : E m →L[𝕜] L` is topologically inducing. -/
theorem isInducing_of_strictInductive (hT : ∀ n, IsInducing (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) : IsInducing (ι m) := by
  refine ⟨?_⟩
  have hle : (inferInstance : TopologicalSpace (E m)) ≤ tL.induced (ι m) :=
    (ι m).continuous.le_induced
  refine le_antisymm hle ?_
  have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace 𝕜 (E m) := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
  let _ : PolynormableSpace 𝕜 (E m) := LocallyConvexSpace.toPolynormableSpace
  have hIsTopL : IsTopologicalAddGroup L := by
    have h : @IsTopologicalAddGroup L
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ :=
      inferInstance
    rwa [← htL] at h
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [@isOpen_iff_mem_nhds (E m) (tL.induced (ι m))]
  intro x hx
  have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
  have hshift : (fun z : E m ↦ x + z) ⁻¹' U ∈ 𝓝 (0 : E m) :=
    (continuous_const_add x).continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E m)).mem_iff.mp hshift
  obtain ⟨P, hP_cont, hP_comp⟩ := Seminorm.exists_continuous_extension_of_strictInductive
    hT ι hι hinj hcover htL m hp_cont
  let V : Set L := {y : L | P (y - ι m x) < 1}
  have hV_open : IsOpen V :=
    isOpen_lt (hP_cont.comp (continuous_sub_right (ι m x))) continuous_const
  have hVx : ι m x ∈ V := by
    change P (ι m x - ι m x) < 1
    rw [sub_self, map_zero]
    exact one_pos
  have hpre_sub : ι m ⁻¹' V ⊆ U := fun z hz ↦ by
    have h1 : p (z - x) < 1 := by
      have hcomp := congr($hP_comp (z - x))
      rw [Seminorm.comp_apply] at hcomp
      change P (ι m (z - x)) = p (z - x) at hcomp
      rw [map_sub] at hcomp
      exact hcomp ▸ hz
    have hmem : x + (z - x) ∈ U := hp_sub (p.mem_ball_zero.mpr h1)
    rwa [add_sub_cancel] at hmem
  have hopen_ind : @IsOpen (E m) (tL.induced (ι m)) (ι m ⁻¹' V) := isOpen_induced hV_open
  exact Filter.mem_of_superset (@IsOpen.mem_nhds (E m) (tL.induced (ι m)) _ _ hopen_ind hVx)
    hpre_sub

/-- **Schaefer Ch. II, 6.4 (stage embeddings)**: in a strict countable locally convex inductive
limit (each step `T n` a topological embedding), every canonical stage map `ι m : E m →L[𝕜] L` is a
topological embedding. -/
theorem isEmbedding_of_strictInductive (hT : ∀ n, IsEmbedding (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) : IsEmbedding (ι m) :=
  ⟨isInducing_of_strictInductive (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL m, hinj m⟩

/-- **Schaefer Ch. II, 6.4 (automatic Hausdorffness)**: a strict countable locally convex inductive
limit of Hausdorff locally convex spaces is automatically Hausdorff (`T2Space`). -/
theorem t2Space_of_strictInductive [∀ n, T2Space (E n)] (hT : ∀ n, IsEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    T2Space L := by
  have hIsTopL : IsTopologicalAddGroup L := by
    have h : @IsTopologicalAddGroup L
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _ :=
      inferInstance
    rwa [← htL] at h
  have hT1 : T1Space L := by
    rw [t1Space_iff_exists_open]
    intro x y hxy
    obtain ⟨n₁, z₁, rfl⟩ := hcover x
    obtain ⟨n₂, z₂, rfl⟩ := hcover y
    let m := max n₁ n₂
    let w₁ : E m := inductiveTransition T (le_max_left n₁ n₂) z₁
    let w₂ : E m := inductiveTransition T (le_max_right n₁ n₂) z₂
    have hw₁ : ι m w₁ = ι n₁ z₁ :=
      congr($(comp_inductiveTransition_of_succ hι (le_max_left _ _)) z₁)
    have hw₂ : ι m w₂ = ι n₂ z₂ :=
      congr($(comp_inductiveTransition_of_succ hι (le_max_right _ _)) z₂)
    have hne : w₁ ≠ w₂ := fun heq ↦ hxy (by rw [← hw₁, ← hw₂, heq])
    have : ContinuousSMul ℝ (E m) := IsScalarTower.continuousSMul 𝕜
    let _ : LocallyConvexSpace 𝕜 (E m) := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
    let _ : PolynormableSpace 𝕜 (E m) := LocallyConvexSpace.toPolynormableSpace
    have hcompl : ({0}ᶜ : Set (E m)) ∈ 𝓝 (w₁ - w₂) :=
      isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr hne)
    have hshift : (fun z : E m ↦ (w₁ - w₂) + z) ⁻¹' ({0}ᶜ : Set (E m)) ∈ 𝓝 (0 : E m) :=
      (continuous_const_add (w₁ - w₂)).continuousAt.preimage_mem_nhds (by simpa using hcompl)
    obtain ⟨p, hp_cont, hp_sub⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 (E m)).mem_iff.mp hshift
    have hp_pos : 0 < p (w₁ - w₂) := by
      by_contra! hle
      have hmem : -(w₁ - w₂) ∈ p.ball 0 1 := by
        rw [p.mem_ball_zero, map_neg_eq_map]
        linarith
      have hne0 : (w₁ - w₂) + -(w₁ - w₂) ≠ 0 := hp_sub hmem
      exact hne0 (add_neg_cancel _)
    obtain ⟨P, hP_cont, hP_comp⟩ := Seminorm.exists_continuous_extension_of_strictInductive
      (fun n ↦ (hT n).isInducing) ι hι hinj hcover htL m hp_cont
    refine ⟨{z : L | P (z - ι m w₂) > 0},
      isOpen_lt continuous_const (hP_cont.comp (continuous_sub_right (ι m w₂))), ?_, ?_⟩
    · change 0 < P (ι n₁ z₁ - ι m w₂)
      rw [← hw₁, ← map_sub]
      have h1 := congr($hP_comp (w₁ - w₂))
      rw [Seminorm.comp_apply] at h1
      exact h1.symm ▸ hp_pos
    · change ¬ (0 < P (ι n₂ z₂ - ι m w₂))
      rw [← hw₂, sub_self, map_zero]
      exact lt_irrefl 0
  infer_instance

/-- **Schaefer Ch. II, 6.4 (closed stage embeddings)**: if every step map `T n` is a closed
topological embedding, then every canonical stage map `ι m : E m →L[𝕜] L` is a closed topological
embedding. -/
theorem isClosedEmbedding_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    (m : ℕ) : IsClosedEmbedding (ι m) := by
  refine ⟨isEmbedding_of_strictInductive (fun n ↦ (hT n).isEmbedding) ι hι hinj hcover htL m, ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨P, hP_cont, hP_comp, hP_ge⟩ :=
    Seminorm.exists_continuous_extension_ge_of_closedStrictInductive hT ι hι hinj hcover htL m
      (p₀ := 0) continuous_const hx 1
  refine Filter.mem_of_superset
    ((isOpen_lt continuous_const hP_cont).mem_nhds (lt_of_lt_of_le zero_lt_one hP_ge)) ?_
  rintro y hy ⟨z, rfl⟩
  have h0 : P (ι m z) = 0 := congr($hP_comp z)
  exact (lt_irrefl (0 : ℝ)) (h0 ▸ hy)

/-- **Schaefer Ch. II, 6.5 (regularity of closed-step strict inductive limits)**: in a strict
countable locally convex inductive limit whose step maps `T n` are closed embeddings, every von
Neumann bounded subset `B ⊆ L` is contained in the image of a single stage `E m` and its preimage
in `E m` is von Neumann bounded. -/
theorem exists_stage_isVonNBounded_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m := by
  have hsub : ∃ m : ℕ, B ⊆ range (ι m) := by
    by_contra! hnot
    -- Inductively pick a strictly increasing sequence of stages `k n` and points
    -- `x n ∈ B \ range (ι (k n))` with `x n = ι (k (n + 1)) (y n)`.
    have hstep : ∀ r : ℕ, ∃ k' : ℕ, r < k' ∧ ∃ y : E k', ι k' y ∈ B ∧ ι k' y ∉ range (ι r) := by
      intro r
      obtain ⟨x, hxB, hx_not⟩ := Set.not_subset.mp (hnot r)
      obtain ⟨k, y, rfl⟩ := hcover x
      have hrk : r < k := by
        by_contra! hkr
        apply hx_not
        refine ⟨inductiveTransition T hkr y, ?_⟩
        rw [← ContinuousLinearMap.comp_apply, comp_inductiveTransition_of_succ hι hkr]
      exact ⟨k, hrk, y, hxB, hx_not⟩
    let k : ℕ → ℕ := Nat.rec 0 fun _ r ↦ (hstep r).choose
    have hk_lt : ∀ n, k n < k (n + 1) := fun n ↦ (hstep (k n)).choose_spec.1
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ hk_lt
    have hle_k : ∀ n, n ≤ k n := hk_mono.id_le
    let y : ∀ n, E (k (n + 1)) := fun n ↦ (hstep (k n)).choose_spec.2.choose
    have hyB : ∀ n, ι (k (n + 1)) (y n) ∈ B := fun n ↦ (hstep (k n)).choose_spec.2.choose_spec.1
    have hy_not : ∀ n, ι (k (n + 1)) (y n) ∉ range (ι (k n)) :=
      fun n ↦ (hstep (k n)).choose_spec.2.choose_spec.2
    -- Build compatible continuous seminorms `p n` on `E (k n)` with `p (n + 1) (y n) ≥ n + 1`.
    have hy_not_cl : ∀ n,
        y n ∉ closure (range (inductiveTransition T (hk_lt n).le)) := fun n ↦ by
      have hcl := inductiveTransition_isClosedEmbedding hT (hk_lt n).le
      rw [hcl.isClosed_range.closure_eq]
      rintro ⟨z, hz⟩
      apply hy_not n
      refine ⟨z, ?_⟩
      rw [← comp_inductiveTransition_of_succ hι (hk_lt n).le, ContinuousLinearMap.comp_apply, hz]
    let nextSem : ∀ n, {q : Seminorm 𝕜 (E (k n)) // Continuous q} →
        {q : Seminorm 𝕜 (E (k (n + 1))) // Continuous q} := fun n q ↦
      let h := Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.property (hy_not_cl n) ((n : ℝ) + 1)
      ⟨h.choose, h.choose_spec.1⟩
    have hnext_comp : ∀ n (q : {q : Seminorm 𝕜 (E (k n)) // Continuous q}),
        (nextSem n q).val.comp (inductiveTransition T (hk_lt n).le).toLinearMap = q.val :=
      fun n q ↦ (Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.property (hy_not_cl n) ((n : ℝ) + 1)).choose_spec.2.1
    have hnext_ge : ∀ n (q : {q : Seminorm 𝕜 (E (k n)) // Continuous q}),
        (n : ℝ) + 1 ≤ (nextSem n q).val (y n) :=
      fun n q ↦ (Seminorm.exists_continuous_extension_ge_of_not_mem_closure
        (inductiveTransition T (hk_lt n).le)
        (inductiveTransition_isEmbedding (fun r ↦ (hT r).isEmbedding) (hk_lt n).le).isInducing
        q.property (hy_not_cl n) ((n : ℝ) + 1)).choose_spec.2.2
    let pSeq : ∀ n, {q : Seminorm 𝕜 (E (k n)) // Continuous q} :=
      Nat.rec ⟨0, continuous_const⟩ nextSem
    have hpSeq_comp : ∀ {a b : ℕ} (hab : a ≤ b),
        (pSeq b).val.comp (inductiveTransition T (hk_mono.monotone hab)).toLinearMap =
          (pSeq a).val := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base =>
        ext z
        simp
      | succ b hab ih =>
        ext z
        have hcomp := inductiveTransition_comp T (hk_mono.monotone hab) (hk_lt b).le
        have h1 := congr($(hnext_comp b (pSeq b))
          (inductiveTransition T (hk_mono.monotone hab) z))
        rw [Seminorm.comp_apply] at h1 ⊢
        change (pSeq (b + 1)).val (inductiveTransition T (hk_lt b).le
          (inductiveTransition T (hk_mono.monotone hab) z)) = _ at h1
        rw [← ContinuousLinearMap.comp_apply, hcomp] at h1
        exact h1.trans (congr($ih z))
    -- Pull back `pSeq` to every stage `E r` using `r ≤ k r`.
    let q : ∀ r, Seminorm 𝕜 (E r) := fun r ↦
      (pSeq r).val.comp (inductiveTransition T (hle_k r)).toLinearMap
    have hq_cont : ∀ r, Continuous (q r) := fun r ↦
      (pSeq r).property.comp (inductiveTransition T (hle_k r)).continuous
    have hq_compat : ∀ r, (q (r + 1)).comp (T r).toLinearMap = q r := fun r ↦ by
      ext z
      have h1 := congr($(hpSeq_comp (Nat.le_succ r)) (inductiveTransition T (hle_k r) z))
      have hc₁ := inductiveTransition_comp T (Nat.le_succ r) (hle_k (r + 1))
      rw [inductiveTransition_succ] at hc₁
      have hc₂ := inductiveTransition_comp T (hle_k r) (hk_lt r).le
      simp only [q, Seminorm.comp_apply] at h1 ⊢
      change (pSeq (r + 1)).val ((inductiveTransition T (hle_k (r + 1))).comp (T r) z) = _
      rw [hc₁]
      change _ = (pSeq r).val (inductiveTransition T (hle_k r) z)
      rw [← h1]
      exact congrArg (pSeq (r + 1)).val (congr($hc₂ z)).symm
    let P : Seminorm 𝕜 L := Seminorm.glueOfInductive ι hι hinj hcover q hq_compat
    have hP_cont : Continuous P :=
      Seminorm.continuous_glueOfInductive ι hι hinj hcover htL q hq_compat hq_cont
    have hP_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ P (ι (k (n + 1)) (y n)) := fun n ↦ by
      rw [Seminorm.glueOfInductive_apply]
      have h1 := congr($(hpSeq_comp (hle_k (n + 1))) (y n))
      simp only [q, Seminorm.comp_apply] at h1 ⊢
      rw [h1]
      exact hnext_ge n (pSeq n)
    -- Contradict von Neumann boundedness of `B` using the continuous seminorm `P`.
    have hball : P.ball 0 1 ∈ 𝓝 (0 : L) := Seminorm.ball_mem_nhds hP_cont one_pos
    obtain ⟨c, hc_pos, hcB⟩ := (hB hball).exists_pos
    obtain ⟨n, hn⟩ := exists_nat_gt c
    have hlt_c : c < ((n : ℝ) + 1) := hn.trans (lt_add_one _)
    have hmem : (((n : ℝ) + 1 : 𝕜))⁻¹ • ι (k (n + 1)) (y n) ∈ P.ball 0 1 := by
      have hsub_smul : B ⊆ (((n : ℝ) + 1 : 𝕜)) • P.ball 0 1 :=
        hcB (((n : ℝ) + 1 : 𝕜)) (by
          rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl,
            RCLike.norm_ofReal, abs_of_pos (by positivity)]
          exact hlt_c.le)
      obtain ⟨w, hw, hweq⟩ := hsub_smul (hyB n)
      have hne : (((n : ℝ) + 1 : 𝕜)) ≠ 0 := by
        rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl]
        exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
      rw [← hweq, inv_smul_smul₀ hne]
      exact hw
    rw [P.mem_ball_zero, map_smul_eq_mul, norm_inv] at hmem
    have hnorm : ‖(((n : ℝ) + 1 : 𝕜))‖ = (n : ℝ) + 1 := by
      rw [show (((n : ℝ) + 1 : 𝕜)) = (((n : ℝ) + 1 : ℝ) : 𝕜) by push_cast; rfl,
        RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [hnorm] at hmem
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle1 : (1 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ * P (ι (k (n + 1)) (y n)) := by
      have h := mul_le_mul_of_nonneg_left (hP_ge n) (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at h
    linarith
  obtain ⟨m, hm⟩ := hsub
  have himg : B = ι m '' (ι m ⁻¹' B) := (image_preimage_eq_iff.mpr hm).symm
  have hemb : IsEmbedding (ι m) :=
    isEmbedding_of_strictInductive (fun n ↦ (hT n).isEmbedding) ι hι hinj hcover htL m
  exact ⟨m, ι m ⁻¹' B, hB.preimage_of_isInducing (ι m) hemb.isInducing, himg⟩

/-- **Schaefer Ch. II, 6.5 (equivalence characterization of bounded sets)**: in a closed-step strict
countable locally convex inductive limit, a subset `B ⊆ L` is von Neumann bounded if and only if
it is the image of a von Neumann bounded subset of a single stage `E m`. -/
theorem isVonNBounded_iff_exists_stage_of_closedStrictInductive (hT : ∀ n, IsClosedEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} :
    IsVonNBounded 𝕜 B ↔ ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m := by
  refine ⟨exists_stage_isVonNBounded_of_closedStrictInductive hT ι hι hinj hcover htL, ?_⟩
  rintro ⟨m, B_m, hBm, rfl⟩
  exact hBm.image (ι m)

end StrictInductiveLimit

section CompleteStrictInductiveLimit

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
  [tL : TopologicalSpace L]

/-- **Schaefer Ch. II, 6.5 (complete Hausdorff stages)**: a strict countable locally convex
inductive limit of complete Hausdorff locally convex spaces is automatically regular (every
bounded subset lies as a bounded subset inside a single stage `E m`). -/
theorem exists_stage_isVonNBounded_of_completeStrictInductive (hT : ∀ n, IsEmbedding (T n))
    (ι : ∀ n, E n →L[𝕜] L) (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hinj : ∀ n, Injective (ι n)) (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ)
    {B : Set L} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = ι m '' B_m :=
  exists_stage_isVonNBounded_of_closedStrictInductive
    (fun n ↦ isClosedEmbedding_of_isEmbedding_of_completeSpace (T n) (hT n))
    ι hι hinj hcover htL hB

end CompleteStrictInductiveLimit

section CompletenessStrictInductiveLimit

private lemma completeSpace_of_topEq {L : Type*} [AddCommGroup L]
    {t₁ t₂ : TopologicalSpace L} (ht : t₁ = t₂)
    (h₁ : @IsTopologicalAddGroup L t₁ _) (h₂ : @IsTopologicalAddGroup L t₂ _)
    (hc : @CompleteSpace L (@IsTopologicalAddGroup.rightUniformSpace L _ t₁ h₁)) :
    @CompleteSpace L (@IsTopologicalAddGroup.rightUniformSpace L _ t₂ h₂) := by
  subst ht
  exact hc

private lemma quasiCompleteSpace_of_topEq {𝕜 L : Type*} [SeminormedRing 𝕜]
    [AddCommGroup L] [SMul 𝕜 L]
    {t₁ t₂ : TopologicalSpace L} (ht : t₁ = t₂)
    (h₁ : @IsTopologicalAddGroup L t₁ _) (h₂ : @IsTopologicalAddGroup L t₂ _)
    (hq : @QuasiCompleteSpace 𝕜 L _
      (@IsTopologicalAddGroup.rightUniformSpace L _ t₁ h₁) _ _) :
    @QuasiCompleteSpace 𝕜 L _
      (@IsTopologicalAddGroup.rightUniformSpace L _ t₂ h₂) _ _ := by
  subst ht
  exact hq

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}
  {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]

omit [∀ n, LocallyConvexSpace ℝ (E n)] in
private lemma exists_stage_of_cauchy (ι : ∀ n, E n →ₗ[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n).toLinearMap = ι n)
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    {f : Filter L}
    (hf : @Cauchy L
      (@IsTopologicalAddGroup.rightUniformSpace L _
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _) f) :
    ∃ n : ℕ, ∀ U ∈ @nhds L
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) 0,
      ∃ S ∈ f, S ⊆ Set.range (ι n) + U := by
  classical
  let _ : TopologicalSpace L := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have _ : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  let _ : ContinuousSMul 𝕜 L := TauCeti.FinalLocallyConvexTopology.continuousSMul
    (fun n ↦ (ι n).restrictScalars ℝ) (fun n c x ↦ map_smul (ι n) c x)
  have : ∀ k, ContinuousSMul ℝ (E k) := fun k ↦ IsScalarTower.continuousSMul 𝕜
  let ιCLM : ∀ n, E n →L[𝕜] L := fun n ↦
    ⟨ι n, TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ (ι m).restrictScalars ℝ) n⟩
  have hιCLM : ∀ n, (ιCLM (n + 1)).comp (T n) = ιCLM n := fun n ↦
    ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun (hι n) x
  by_contra! hbad
  choose U hU_nhds hU_not using hbad
  have hr_ex : ∀ n : ℕ, ∃ r : Seminorm 𝕜 L, Continuous r ∧ r.ball 0 1 ⊆ U n := fun n ↦ by
    let _ : LocallyConvexSpace 𝕜 L := TauCeti.locallyConvexSpace_RCLike_iff.mpr inferInstance
    let _ : PolynormableSpace 𝕜 L := LocallyConvexSpace.toPolynormableSpace
    exact (PolynormableSpace.hasBasis_zero_ball 𝕜 L).mem_iff.mp (hU_nhds n)
  choose r hr_cont hr_sub using hr_ex
  let s : ∀ k : ℕ, Seminorm 𝕜 (E k) :=
    fun k ↦ (Finset.range k).sup fun j ↦ (r j).comp (ι k)
  have hs_cont : ∀ k, Continuous (s k) := fun k ↦
    Seminorm.continuous_finsetSup fun j _ ↦ (hr_cont j).comp (ιCLM k).continuous
  let Wk : ∀ k : ℕ, Set (E k) := fun k ↦ (s k).closedBall 0 (1 / 2)
  have hWk_nhds : ∀ k, Wk k ∈ 𝓝 (0 : E k) := fun k ↦
    Filter.mem_of_superset (Seminorm.ball_mem_nhds (hs_cont k) (by norm_num : (0 : ℝ) < 1 / 2))
      ((s k).ball_subset_closedBall 0 (1 / 2))
  let W : Set L := convexHull 𝕜 (⋃ k : ℕ, ι k '' Wk k)
  have hWk_bal : ∀ k, Balanced 𝕜 (ι k '' Wk k) := fun k ↦ by
    rintro c hc _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨c • y, ?_, map_smul (ι k) c y⟩
    exact (s k).balanced_closedBall_zero (1 / 2) c hc (mem_smul_set.mpr ⟨y, hy, rfl⟩)
  have hW_bal : Balanced 𝕜 W := (balanced_iUnion hWk_bal).convexHull
  have hW_conv : Convex ℝ W := (convex_convexHull 𝕜 _).lift ℝ
  have hW_abs : Absorbent ℝ W := fun x ↦ by
    obtain ⟨k, y, rfl⟩ := hcover x
    have hy_abs : Absorbent ℝ (Wk k) := absorbent_nhds_zero (hWk_nhds k)
    refine (hy_abs y).eventually.mono fun c hc ↦ ?_
    rw [singleton_subset_iff] at hc ⊢
    rcases hc with ⟨u, hu, hcu⟩
    refine ⟨ι k u, subset_convexHull 𝕜 _ (mem_iUnion.mpr ⟨k, u, hu, rfl⟩), ?_⟩
    have hsmul : c • ι k u = ι k (c • u) :=
      (map_smul ((ι k).restrictScalars ℝ) c u).symm
    have hcu' : c • u = y := hcu
    change c • ι k u = ι k y
    rw [hsmul, hcu']
  have hW_zero : (0 : L) ∈ W := hW_abs.zero_mem
  let q : Seminorm 𝕜 L := gaugeSeminorm hW_bal hW_conv hW_abs
  have hq_cont : Continuous q := by
    rw [TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
      (fun n ↦ (ι n).restrictScalars ℝ) q]
    intro k
    change Continuous (q.comp (ι k))
    refine Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hWk_nhds k) fun y hy ↦ ?_)
    rw [Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
    exact gauge_le_one_of_mem (subset_convexHull 𝕜 _ (mem_iUnion.mpr ⟨k, y, hy, rfl⟩))
  have hW_sub : ∀ n : ℕ, W ⊆ Set.range (ι n) + U n := fun n ↦ by
    have htarget_sub : Set.range (ι n) + (r n).closedBall 0 (1 / 2) ⊆ Set.range (ι n) + U n :=
      add_subset_add_left fun z hz ↦ hr_sub n <| by
        rw [Seminorm.mem_ball_zero]
        rw [Seminorm.mem_closedBall_zero] at hz
        linarith
    refine Subset.trans (convexHull_min ?_ ?_) htarget_sub
    · refine iUnion_subset fun k ↦ ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hkn : k ≤ n
      · refine ⟨ι k y, ⟨inductiveTransition T hkn y, ?_⟩, 0, ?_, add_zero _⟩
        · exact congr($(comp_inductiveTransition_of_succ hιCLM hkn) y)
        · rw [Seminorm.mem_closedBall_zero, map_zero]
          norm_num
      · have hnk : n < k := Nat.lt_of_not_ge hkn
        refine ⟨0, ⟨0, map_zero (ι n)⟩, ι k y, ?_, zero_add _⟩
        rw [Seminorm.mem_closedBall_zero]
        have hle : r n (ι k y) ≤ s k y :=
          (Finset.le_sup (f := fun j ↦ (r j).comp (ι k))
            (Finset.mem_range.mpr hnk)) y
        exact hle.trans ((s k).mem_closedBall_zero.mp hy)
    · have hrange_conv : Convex 𝕜 (Set.range (ι n)) := by
        have hcoe : (LinearMap.range (ι n) : Set L) = Set.range (ι n) := rfl
        rw [← hcoe]
        exact (LinearMap.range (ι n)).convex
      exact hrange_conv.add (convex_RCLike_iff_convex_real.mpr ((r n).convex_closedBall 0 (1 / 2)))
  have hent : (fun p : L × L ↦ p.2 - p.1) ⁻¹' q.ball 0 1 ∈ 𝓤 L := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.preimage_mem_comap (Seminorm.ball_mem_nhds hq_cont one_pos)
  obtain ⟨S, hSf, hSS⟩ := mem_prod_same_iff.mp (hf.2 hent)
  obtain ⟨x₀, hx₀S⟩ := hf.1.nonempty_of_mem hSf
  obtain ⟨n, y₀, rfl⟩ := hcover x₀
  refine hU_not n S hSf fun x hxS ↦ ?_
  have hdiff_ball : x - ι n y₀ ∈ q.ball 0 1 := hSS (Set.mk_mem_prod hx₀S hxS)
  have hdiff_W : x - ι n y₀ ∈ W :=
    setOfPred_gauge_lt_one_subset_self hW_conv hW_zero hW_abs (q.mem_ball_zero.mp hdiff_ball)
  obtain ⟨a, ⟨z, rfl⟩, u, huU, hdiff_eq⟩ := hW_sub n hdiff_W
  refine ⟨ι n (y₀ + z), ⟨y₀ + z, rfl⟩, u, huU, ?_⟩
  have hdiff_eq' : ι n z + u = x - ι n y₀ := hdiff_eq
  change ι n (y₀ + z) + u = x
  rw [map_add, add_assoc, hdiff_eq', add_sub_cancel]

private lemma completeSpace_of_strictInductive_aux [∀ n, CompleteSpace (E n)]
    (hT : ∀ n, IsInducing (T n)) (ι : ∀ n, E n →ₗ[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n).toLinearMap = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x) :
    @CompleteSpace L
      (@IsTopologicalAddGroup.rightUniformSpace L _
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _) := by
  let _ : TopologicalSpace L := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have _ : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  let ιCLM : ∀ n, E n →L[𝕜] L := fun n ↦
    ⟨ι n, TauCeti.FinalLocallyConvexTopology.continuous (fun m ↦ (ι m).restrictScalars ℝ) n⟩
  have hιCLM : ∀ n, (ιCLM (n + 1)).comp (T n) = ιCLM n := fun n ↦
    ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun (hι n) x
  refine ⟨fun {f} hf ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_stage_of_cauchy ι hι hcover hf
  let gF : Filter L := Filter.map (fun p : L × L ↦ p.1 + p.2) (f ×ˢ 𝓝 (0 : L))
  have hfg : f ≤ gF := by
    intro A hA
    rw [Filter.mem_map, Filter.mem_prod_iff] at hA
    obtain ⟨S, hSf, U, hU, hSU⟩ := hA
    refine Filter.mem_of_superset hSf fun x hx ↦ ?_
    have h0U : (0 : L) ∈ U := mem_of_mem_nhds hU
    simpa [add_zero] using hSU (Set.mk_mem_prod hx h0U)
  have hgF_neBot : gF.NeBot := hf.1.mono hfg
  have hgF_cauchy : Cauchy gF := by
    refine ⟨hgF_neBot, ?_⟩
    intro E_ent hE_ent
    rw [uniformity_eq_comap_nhds_zero] at hE_ent
    obtain ⟨V, hV, hVE⟩ := Filter.mem_comap.mp hE_ent
    obtain ⟨W, hW, hW_add⟩ := exists_nhds_zero_half hV
    obtain ⟨W₁, hW₁, hW₁_add⟩ := exists_nhds_zero_half hW
    have hW₁_symm : W₁ ∩ -W₁ ∈ 𝓝 (0 : L) := inter_mem hW₁ (neg_mem_nhds_zero L hW₁)
    have hWent : (fun p : L × L ↦ p.2 - p.1) ⁻¹' W ∈ 𝓤 L := by
      rw [uniformity_eq_comap_nhds_zero]; exact Filter.preimage_mem_comap hW
    obtain ⟨S, hSf, hSS⟩ := mem_prod_same_iff.mp (hf.2 hWent)
    have hmem_gF : S + (W₁ ∩ -W₁) ∈ gF := by
      refine Filter.mem_map.mpr (Filter.mem_prod_iff.mpr ⟨S, hSf, W₁ ∩ -W₁, hW₁_symm, ?_⟩)
      rintro ⟨s, w⟩ ⟨hs, hw⟩
      exact ⟨s, hs, w, hw, rfl⟩
    refine Filter.mem_of_superset (Filter.prod_mem_prod hmem_gF hmem_gF) ?_
    rintro ⟨a, b⟩ ⟨⟨s₁, hs₁, w₁, hw₁, rfl⟩, ⟨s₂, hs₂, w₂, hw₂, rfl⟩⟩
    apply hVE
    change (s₂ + w₂) - (s₁ + w₁) ∈ V
    have hdiff : (s₂ + w₂) - (s₁ + w₁) = (s₂ - s₁) + (w₂ + (-w₁)) := by abel
    rw [hdiff]
    exact hW_add _ (hSS (Set.mk_mem_prod hs₁ hs₂)) _ (hW₁_add _ hw₂.1 _ (Set.mem_neg.mp hw₁.2))
  have hmeet : ∀ A ∈ gF, (A ∩ Set.range (ι n)).Nonempty := by
    intro A hA
    rw [Filter.mem_map, Filter.mem_prod_iff] at hA
    obtain ⟨S₁, hS₁f, U, hU, hSU⟩ := hA
    have hnegU : -U ∈ 𝓝 (0 : L) := neg_mem_nhds_zero L hU
    obtain ⟨S₂, hS₂f, hS₂_sub⟩ := hn (-U) hnegU
    obtain ⟨x, hx₁, hx₂⟩ := hf.1.nonempty_of_mem (inter_mem hS₁f hS₂f)
    obtain ⟨y, hy_range, u, hu_neg, hxy⟩ := hS₂_sub hx₂
    have huU : -u ∈ U := Set.mem_neg.mp hu_neg
    refine ⟨y, ?_, hy_range⟩
    have hxy' : y + u = x := hxy
    have hy_eq : x + (-u) = y := by rw [← hxy']; abel
    rw [← hy_eq]
    exact hSU (Set.mk_mem_prod hx₁ huU)
  let hEn : Filter (E n) := Filter.comap (ι n) gF
  have hhEn_neBot : hEn.NeBot := Filter.comap_neBot fun A hA ↦ by
    obtain ⟨_, hA_mem, z, rfl⟩ := hmeet A hA
    exact ⟨z, hA_mem⟩
  have hind_unif : IsUniformInducing (ι n) :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := (ι n).toAddMonoidHom)
      (isInducing_of_strictInductive hT ιCLM hιCLM hinj hcover rfl n)
  have hhEn_cauchy : Cauchy hEn := by
    refine ⟨hhEn_neBot, ?_⟩
    rw [← hind_unif.comap_uniformity]
    calc
      hEn ×ˢ hEn = Filter.comap (Prod.map (ι n) (ι n)) (gF ×ˢ gF) :=
        Filter.prod_comap_comap_eq
      _ ≤ Filter.comap (Prod.map (ι n) (ι n)) (𝓤 L) :=
        Filter.comap_mono hgF_cauchy.2
  obtain ⟨z, hz⟩ := CompleteSpace.complete hhEn_cauchy
  have hcont_n : Continuous (ι n) := (ιCLM n).continuous
  have hmap_le : Filter.map (ι n) hEn ≤ 𝓝 (ι n z) :=
    (Filter.map_mono hz).trans hcont_n.continuousAt
  have hclust : ClusterPt (ι n z) gF := by
    have hmap_le_gF : Filter.map (ι n) hEn ≤ gF := Filter.map_comap_le
    have : (Filter.map (ι n) hEn).NeBot := hhEn_neBot.map (ι n)
    exact Filter.NeBot.mono this (le_inf hmap_le hmap_le_gF)
  have hgF_le : gF ≤ 𝓝 (ι n z) := le_nhds_of_cauchy_adhp hgF_cauchy hclust
  exact ⟨ι n z, hfg.trans hgF_le⟩

private lemma quasiCompleteSpace_of_strictInductive_aux [∀ n, CompleteSpace (E n)]
    (hT : ∀ n, IsInducing (T n)) (ι : ∀ n, E n →ₗ[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n).toLinearMap = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x) :
    @QuasiCompleteSpace 𝕜 L _
      (@IsTopologicalAddGroup.rightUniformSpace L _
        (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ) _) _ _ := by
  let _ : TopologicalSpace L := TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).restrictScalars ℝ
  let _ : UniformSpace L := IsTopologicalAddGroup.rightUniformSpace L
  have _ : IsUniformAddGroup L := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace L := completeSpace_of_strictInductive_aux hT ι hι hinj hcover
  infer_instance

variable [tL : TopologicalSpace L]

/-- **Köthe–Schaefer completeness theorem**: every strict countable locally convex inductive limit
of complete locally convex spaces (equipped with its canonical right uniformity
`IsTopologicalAddGroup.rightUniformSpace L`) is complete. -/
theorem completeSpace_of_strictInductive [∀ n, CompleteSpace (E n)]
    (hT : ∀ n, IsInducing (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    @CompleteSpace L
      (@IsTopologicalAddGroup.rightUniformSpace L _ tL
        (htL ▸ (inferInstance : @IsTopologicalAddGroup L
          (TauCeti.finalLocallyConvexTopology
            fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _))) :=
  completeSpace_of_topEq htL.symm
    (inferInstance : @IsTopologicalAddGroup L
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _)
    (htL ▸ (inferInstance : @IsTopologicalAddGroup L
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _))
    (completeSpace_of_strictInductive_aux hT (fun n ↦ (ι n).toLinearMap)
      (fun n ↦ by ext x; exact congr($(hι n) x)) hinj hcover)

/-- **Quasi-completeness of strict inductive limits**: every strict countable locally convex
inductive limit of complete locally convex spaces is quasi-complete with respect to its canonical
right uniformity. -/
theorem quasiCompleteSpace_of_strictInductive [∀ n, CompleteSpace (E n)]
    (hT : ∀ n, IsInducing (T n)) (ι : ∀ n, E n →L[𝕜] L)
    (hι : ∀ n, (ι (n + 1)).comp (T n) = ι n) (hinj : ∀ n, Injective (ι n))
    (hcover : ∀ x : L, ∃ n, ∃ y, ι n y = x)
    (htL : tL = TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) :
    @QuasiCompleteSpace 𝕜 L _
      (@IsTopologicalAddGroup.rightUniformSpace L _ tL
        (htL ▸ (inferInstance : @IsTopologicalAddGroup L
          (TauCeti.finalLocallyConvexTopology
            fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _))) _ _ :=
  quasiCompleteSpace_of_topEq htL.symm
    (inferInstance : @IsTopologicalAddGroup L
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _)
    (htL ▸ (inferInstance : @IsTopologicalAddGroup L
      (TauCeti.finalLocallyConvexTopology fun n ↦ (ι n).toLinearMap.restrictScalars ℝ) _))
    (quasiCompleteSpace_of_strictInductive_aux hT (fun n ↦ (ι n).toLinearMap)
      (fun n ↦ by ext x; exact congr($(hι n) x)) hinj hcover)

end CompletenessStrictInductiveLimit

/-! ### Specializations to `CountableInductiveLimit` -/

namespace CountableInductiveLimit

section StrictCanonical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- In `CountableInductiveLimit T`, if every step `T n` is a topological embedding, then every
canonical inclusion `CountableInductiveLimit.of T m` is a topological embedding. -/
theorem isEmbedding_of (hT : ∀ n, IsEmbedding (T n)) (m : ℕ) :
    IsEmbedding (of T m) :=
  isEmbedding_of_strictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl m

/-- **Schaefer Ch. II, 6.4**: if every stage `E n` is a Hausdorff locally convex space and every
step `T n` is a topological embedding, then `CountableInductiveLimit T` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isEmbedding [∀ n, T2Space (E n)] (hT : ∀ n, IsEmbedding (T n)) :
    T2Space (CountableInductiveLimit T) :=
  t2Space_of_strictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

/-- If every step `T n` is a closed embedding, then every canonical inclusion
`CountableInductiveLimit.of T m` is a closed embedding. -/
theorem isClosedEmbedding_of (hT : ∀ n, IsClosedEmbedding (T n)) (m : ℕ) :
    IsClosedEmbedding (of T m) :=
  isClosedEmbedding_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl m

/-- **Schaefer Ch. II, 6.5**: if every step `T n` is a closed embedding, then every von Neumann
bounded subset of `CountableInductiveLimit T` is the image of a von Neumann bounded subset of a
single stage `E m`. -/
theorem exists_stage_isVonNBounded_of_isClosedEmbedding (hT : ∀ n, IsClosedEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  exists_stage_isVonNBounded_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl hB

/-- Equivalence characterization of von Neumann bounded subsets in a closed-step strict
`CountableInductiveLimit T`. -/
theorem isVonNBounded_iff_exists_stage_of_isClosedEmbedding (hT : ∀ n, IsClosedEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} :
    IsVonNBounded 𝕜 B ↔ ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  isVonNBounded_iff_exists_stage_of_closedStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

end StrictCanonical

section CompleteCanonical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)] [∀ n, T2Space (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Schaefer Ch. II, 6.5 (complete Hausdorff stages)**: for a strict inductive limit of complete
Hausdorff locally convex spaces, every von Neumann bounded subset of `CountableInductiveLimit T`
is the image of a von Neumann bounded subset of a single stage `E m`. -/
theorem exists_stage_isVonNBounded_of_completeSpace (hT : ∀ n, IsEmbedding (T n))
    {B : Set (CountableInductiveLimit T)} (hB : IsVonNBounded 𝕜 B) :
    ∃ m : ℕ, ∃ B_m : Set (E m), IsVonNBounded 𝕜 B_m ∧ B = of T m '' B_m :=
  exists_stage_isVonNBounded_of_completeStrictInductive hT (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl hB

end CompleteCanonical

section CompletenessCanonical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsUniformAddGroup (E n)]
  [∀ n, CompleteSpace (E n)]
  [∀ n, ContinuousSMul 𝕜 (E n)] [∀ n, LocallyConvexSpace ℝ (E n)]
  {T : ∀ n, E n →L[𝕜] E (n + 1)}

/-- **Köthe–Schaefer completeness**: a strict countable inductive limit of complete locally convex
spaces is complete with respect to its canonical right uniformity. -/
theorem completeSpace (hT : ∀ n, IsEmbedding (T n)) :
    @CompleteSpace (CountableInductiveLimit T)
      (IsTopologicalAddGroup.rightUniformSpace (CountableInductiveLimit T)) :=
  completeSpace_of_strictInductive (fun n ↦ (hT n).isInducing) (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

/-- **Quasi-completeness**: a strict countable inductive limit of complete locally convex spaces is
quasi-complete with respect to its canonical right uniformity. -/
theorem quasiCompleteSpace (hT : ∀ n, IsEmbedding (T n)) :
    @QuasiCompleteSpace 𝕜 (CountableInductiveLimit T) _
      (IsTopologicalAddGroup.rightUniformSpace (CountableInductiveLimit T)) _ _ :=
  quasiCompleteSpace_of_strictInductive (fun n ↦ (hT n).isInducing) (of T) (of_comp_T T)
    (of_injective fun n ↦ (hT n).injective) (exists_of T) rfl

end CompletenessCanonical

end CountableInductiveLimit

end LocallyConvex
