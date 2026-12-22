/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.CStarAlgebra.Fuglede
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Ando's Commuting Dilation Theorem and Bidisc Inequality

This module proves Ando's 1963 commuting unitary dilation theorem for pairs of commuting
contractions on an arbitrary complex Hilbert space `H : Type u`, together with Ando's bidisc
polynomial and double power series inequalities via Gelfand duality.

## Main declarations

* `OperatorDilation.exists_commuting_unitary_extension`: simultaneous commuting unitary
  extension of two commuting isometries.
* `OperatorDilation.ando_isometric_dilation`: Ando's commuting isometric dilation theorem.
* `OperatorDilation.ando_unitary_dilation`: Ando's commuting unitary dilation theorem.
* `OperatorDilation.evalPair`: polynomial evaluation for a pair of bounded operators.
* `OperatorDilation.unitary_mvPolynomial_norm_le`: bidisc bound for commuting unitaries via
  Gelfand duality.
* `OperatorDilation.ando_mvPolynomial_norm_le`, `OperatorDilation.ando_mvPolynomial_enorm_le`:
  Ando's bidisc polynomial inequality for commuting contractions.
* `OperatorDilation.ando_doublePowerSeries_norm_le`: Ando's double power series inequality for
  commuting contractions.
* `OperatorDilation.exists_commuting_unitary_extension_witness`,
  `OperatorDilation.ando_mvPolynomial_witness`: concrete `EuclideanSpace ℂ (Fin 2)` witnesses.

## References

* Jim Agler, Zinaida A. Lykova, N. J. Young, *On the Operators with Numerical Range in an
  Ellipse*, arXiv:2311.00680 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal

namespace OperatorDilation

universe u

section UnitaryExtension

private lemma isometry_pow' {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) (n : ℕ) : Isometry (V ^ n) :=
  Nat.rec (by rw [pow_zero]; exact isometry_id)
    (fun _ ih ↦ by rw [pow_succ]; exact ih.comp hV) n

private lemma clm_inner_map_map {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : K →L[ℂ] K} (hT : Isometry T) (x y : K) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : K →ₗᵢ[ℂ] K).inner_map_map x y

private lemma pow_comm_of_comm {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A B : K →L[ℂ] K} (h : A ∘L B = B ∘L A) (k : ℕ) : (A ^ k) ∘L B = B ∘L (A ^ k) :=
  Nat.rec (by ext; simp) (fun _ ih ↦ by
    rw [pow_succ, ContinuousLinearMap.mul_def, comp_assoc, h, ← comp_assoc, ih, comp_assoc]) k

private lemma isometry_pow_inner_shift {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N) (x y : K) :
    ⟪(V ^ (N - n)) x, (V ^ (N - m)) y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  rw [show N - n = (N - max n m) + (max n m - n) by omega,
    show N - m = (N - max n m) + (max n m - m) by omega,
    pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp]
  exact clm_inner_map_map (isometry_pow' hV (N - max n m)) _ _

private noncomputable def shiftInner {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (f g : ℕ →₀ K) : ℂ :=
  ∑ n ∈ f.support, ∑ m ∈ g.support,
    ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ

private lemma shiftInner_eq_sum {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (f g : ℕ →₀ K) (s t : Finset ℕ) (hs : f.support ⊆ s) (ht : g.support ⊆ t) :
    shiftInner V f g =
      ∑ n ∈ s, ∑ m ∈ t, ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ := by
  dsimp only [shiftInner]
  rw [Finset.sum_subset hs fun n _ hn ↦ Finset.sum_eq_zero fun m _ ↦ by
    simp [Finsupp.notMem_support_iff.mp hn]]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_subset ht fun m _ hm ↦ by
    simp [Finsupp.notMem_support_iff.mp hm]

private structure ShiftPre {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u where
  ofFinsupp ::
  toFinsupp : ℕ →₀ K

private noncomputable def shiftPreEquiv {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : ShiftPre V hV ≃ (ℕ →₀ K) where
  toFun := ShiftPre.toFinsupp
  invFun := ShiftPre.ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : AddCommGroup (ShiftPre V hV) :=
  (shiftPreEquiv V hV).addCommGroup

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Module ℂ (ShiftPre V hV) where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul f := congr_arg ShiftPre.ofFinsupp (one_smul ℂ f.toFinsupp)
  mul_smul c₁ c₂ f := congr_arg ShiftPre.ofFinsupp (mul_smul c₁ c₂ f.toFinsupp)
  smul_zero c := congr_arg ShiftPre.ofFinsupp (smul_zero c)
  smul_add c f g := congr_arg ShiftPre.ofFinsupp (smul_add c f.toFinsupp g.toFinsupp)
  add_smul c₁ c₂ f := congr_arg ShiftPre.ofFinsupp (add_smul c₁ c₂ f.toFinsupp)
  zero_smul f := congr_arg ShiftPre.ofFinsupp (zero_smul ℂ f.toFinsupp)

@[instance_reducible]
private noncomputable def shiftCore {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : PreInnerProductSpace.Core ℂ (ShiftPre V hV) where
  inner f g := shiftInner V f.toFinsupp g.toFinsupp
  conj_inner_symm f g := by
    dsimp only [shiftInner]; rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (map_sum _ _ _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [inner_conj_symm, max_comm])
  re_inner_nonneg f := by
    let N : ℕ := f.toFinsupp.support.sup id
    have hip_eq : shiftInner V f.toFinsupp f.toFinsupp =
        ⟪∑ n ∈ f.toFinsupp.support, (V ^ (N - n)) (f.toFinsupp n),
         ∑ m ∈ f.toFinsupp.support, (V ^ (N - m)) (f.toFinsupp m)⟫_ℂ := by
      dsimp only [shiftInner]; rw [sum_inner]
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [inner_sum]
      exact Finset.sum_congr rfl fun m hm ↦ (isometry_pow_inner_shift hV
        (Finset.le_sup (f := id) hn) (Finset.le_sup (f := id) hm) _ _).symm
    rw [hip_eq, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; exact sq_nonneg _
  add_left f₁ f₂ g := by
    classical
    change shiftInner V (f₁.toFinsupp + f₂.toFinsupp) g.toFinsupp =
      shiftInner V f₁.toFinsupp g.toFinsupp + shiftInner V f₂.toFinsupp g.toFinsupp
    rw [shiftInner_eq_sum V _ _ (f₁.toFinsupp.support ∪ f₂.toFinsupp.support) g.toFinsupp.support
        Finsupp.support_add Finset.Subset.rfl,
      shiftInner_eq_sum V f₁.toFinsupp _ _ _ Finset.subset_union_left Finset.Subset.rfl,
      shiftInner_eq_sum V f₂.toFinsupp _ _ _ Finset.subset_union_right Finset.Subset.rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun m _ ↦ by rw [add_apply, map_add, inner_add_left])).symm
  smul_left f g c := by
    change shiftInner V (c • f.toFinsupp) g.toFinsupp =
      starRingEnd ℂ c * shiftInner V f.toFinsupp g.toFinsupp
    rw [shiftInner_eq_sum V (c • f.toFinsupp) g.toFinsupp f.toFinsupp.support g.toFinsupp.support
      Finsupp.support_smul Finset.Subset.rfl]
    dsimp only [shiftInner]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_apply, map_smul, inner_smul_left]

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : SeminormedAddCommGroup (ShiftPre V hV) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := shiftCore V hV)

private noncomputable instance {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : InnerProductSpace ℂ (ShiftPre V hV) :=
  InnerProductSpace.ofCore (shiftCore V hV)

private abbrev ShiftSpace {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u :=
  UniformSpace.Completion (ShiftPre V hV)

private lemma shiftPre_inner_single {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (n m : ℕ) (x y : K) :
    ⟪ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x),
     ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single m y)⟫_ℂ =
      ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  change shiftInner V (Finsupp.single n x) (Finsupp.single m y) = _
  rw [shiftInner_eq_sum V _ _ {n} {m} Finsupp.support_single_subset Finsupp.support_single_subset,
    Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]

private noncomputable def shiftSingleLinear {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗ[ℂ] ShiftPre V hV where
  toFun x := ShiftPre.ofFinsupp (Finsupp.single 0 x)
  map_add' x y := congr_arg ShiftPre.ofFinsupp (Finsupp.single_add 0 x y)
  map_smul' c x := congr_arg ShiftPre.ofFinsupp (Finsupp.smul_single c 0 x).symm

private noncomputable def shiftEmbed {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗᵢ[ℂ] ShiftSpace V hV where
  toLinearMap := (UniformSpace.Completion.toComplL (S := ℂ) (α := ShiftPre V hV)).toLinearMap.comp
    (shiftSingleLinear V hV)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) : ShiftSpace V hV)‖ ^ 2 =
      ‖x‖ ^ 2
    rw [UniformSpace.Completion.norm_coe, @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K, shiftPre_inner_single]
    simp

private lemma shiftSingle_shift {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (n : ℕ) (x : K) :
    ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : ShiftSpace V hV) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))) :
        ShiftSpace V hV) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, ← sq_eq_zero_iff (a := ‖_‖),
    @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV)]
  have hzero : ⟪ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x)),
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, shiftPre_inner_single,
      show max n n - n = 0 by omega, show max (n + 1) (n + 1) - (n + 1) = 0 by omega,
      show max n (n + 1) - n = 1 by omega, show max n (n + 1) - (n + 1) = 0 by omega,
      show max (n + 1) n - (n + 1) = 0 by omega, show max (n + 1) n - n = 1 by omega,
      pow_zero, pow_one, one_apply_eq_self, clm_inner_map_map hV]
    ring
  rw [hzero, map_zero]

private noncomputable def shiftMapRange {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (W : K →L[ℂ] K) :
    ShiftPre V hV →ₗ[ℂ] ShiftPre V hV where
  toFun f := ShiftPre.ofFinsupp (Finsupp.mapRange W (map_zero W) f.toFinsupp)
  map_add' f₁ f₂ := congr_arg ShiftPre.ofFinsupp
    (Finsupp.mapRange_add (f := W) (hf := map_zero W) (map_add W) f₁.toFinsupp f₂.toFinsupp)
  map_smul' c f := congr_arg ShiftPre.ofFinsupp
    (Finsupp.ext fun n ↦ by
      change W (c • f.toFinsupp n) = c • W (f.toFinsupp n)
      exact map_smul W c (f.toFinsupp n))

private lemma shiftMapRange_norm {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (W : K →L[ℂ] K) (hW : Isometry W) (hWV : W ∘L V = V ∘L W)
    (f : ShiftPre V hV) :
    ‖shiftMapRange V hV W f‖ = ‖f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (ShiftPre V hV)]
    congr 1
    change shiftInner V (Finsupp.mapRange W (map_zero W) f.toFinsupp)
      (Finsupp.mapRange W (map_zero W) f.toFinsupp) = shiftInner V f.toFinsupp f.toFinsupp
    rw [shiftInner_eq_sum V _ _ f.toFinsupp.support f.toFinsupp.support
      Finsupp.support_mapRange Finsupp.support_mapRange]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hWpow : ∀ k (y : K), (V ^ k) (W y) = W ((V ^ k) y) := fun k y ↦ by
      simpa using congr($(pow_comm_of_comm hWV.symm k) y)
    rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, hWpow, hWpow, clm_inner_map_map hW]

private noncomputable def shiftLiftCLM {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (W : K →L[ℂ] K) (hW : Isometry W) (hWV : W ∘L V = V ∘L W) :
    ShiftPre V hV →L[ℂ] ShiftPre V hV :=
  (shiftMapRange V hV W).mkContinuous 1 fun f ↦
    (shiftMapRange_norm V hV W hW hWV f).le.trans_eq (one_mul _).symm

private noncomputable def shiftLiftIsom {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (W : K →L[ℂ] K) (hW : Isometry W) (hWV : W ∘L V = V ∘L W) :
    ShiftSpace V hV →ₗᵢ[ℂ] ShiftSpace V hV where
  toLinearMap := (shiftLiftCLM V hV W hW hWV).completion.toLinearMap
  norm_map' x := UniformSpace.Completion.induction_on x
    (isClosed_eq (shiftLiftCLM V hV W hW hWV).completion.continuous.norm continuous_norm)
    fun f ↦ by
      change ‖(shiftLiftCLM V hV W hW hWV).completion (f : ShiftSpace V hV)‖ =
        ‖(f : ShiftSpace V hV)‖
      rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe]
      exact shiftMapRange_norm V hV W hW hWV f

private lemma shiftLiftIsom_apply_coe {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (W : K →L[ℂ] K) (hW : Isometry W) (hWV : W ∘L V = V ∘L W)
    (f : ShiftPre V hV) :
    shiftLiftIsom V hV W hW hWV (f : ShiftSpace V hV) =
      ((shiftMapRange V hV W f) : ShiftSpace V hV) :=
  ContinuousLinearMap.completion_apply_coe (shiftLiftCLM V hV W hW hWV) f

private lemma shiftLiftIsom_surjective {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (W₁ W₂ : K →L[ℂ] K) (hW₁ : Isometry W₁)
    (hW₁V : W₁ ∘L V = V ∘L W₁) (hW₁₂ : W₁ ∘L W₂ = V) :
    Function.Surjective (shiftLiftIsom V hV W₁ hW₁ hW₁V) := by
  have hsub : Set.range (UniformSpace.Completion.coe' (α := ShiftPre V hV)) ⊆
      Set.range (shiftLiftIsom V hV W₁ hW₁ hW₁V) := by
    rintro _ ⟨⟨f⟩, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact UniformSpace.Completion.coe_zero.symm⟩
    | add f₁ f₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by
        rw [map_add, hx₁, hx₂]
        exact (UniformSpace.Completion.coe_add
          (ShiftPre.ofFinsupp (V := V) (hV := hV) f₁)
          (ShiftPre.ofFinsupp (V := V) (hV := hV) f₂)).symm⟩
    | single n x =>
      refine ⟨((ShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.single (n + 1) (W₂ x))) : ShiftSpace V hV), ?_⟩
      rw [shiftLiftIsom_apply_coe]
      change ((ShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.mapRange W₁ (map_zero W₁) (Finsupp.single (n + 1) (W₂ x)))) : ShiftSpace V hV) = _
      rw [Finsupp.mapRange_single, show W₁ (W₂ x) = V x from congr($hW₁₂ x)]
      exact (shiftSingle_shift V hV n x).symm
  intro y
  change y ∈ Set.range (shiftLiftIsom V hV W₁ hW₁ hW₁V)
  rw [← (shiftLiftIsom V hV W₁ hW₁ hW₁V).isometry.isClosedEmbedding.isClosed_range.closure_eq]
  exact (UniformSpace.Completion.denseRange_coe.mono hsub) y

/-- **Commuting unitary extension of commuting isometries.** Given commuting linear isometries
`V₁, V₂` on a complex Hilbert space `K : Type u`, there exist a complex Hilbert space
`U_space : Type u`, a linear isometry `ι : K →ₗᵢ[ℂ] U_space`, and commuting unitaries
`U₁, U₂ : U_space ≃ₗᵢ[ℂ] U_space` extending `V₁, V₂` via `ι`. -/
theorem exists_commuting_unitary_extension {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (V₁ V₂ : K →L[ℂ] K)
    (hV₁ : Isometry V₁) (hV₂ : Isometry V₂) (hcomm : V₁ ∘L V₂ = V₂ ∘L V₁) :
    ∃ (U_space : Type u) (_ : NormedAddCommGroup U_space) (_ : InnerProductSpace ℂ U_space)
      (_ : CompleteSpace U_space) (ι : K →ₗᵢ[ℂ] U_space) (U₁ U₂ : U_space ≃ₗᵢ[ℂ] U_space),
      (U₁ : U_space →L[ℂ] U_space) ∘L (U₂ : U_space →L[ℂ] U_space) =
        (U₂ : U_space →L[ℂ] U_space) ∘L (U₁ : U_space →L[ℂ] U_space) ∧
      (U₁ : U_space →L[ℂ] U_space) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₁ ∧
      (U₂ : U_space →L[ℂ] U_space) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₂ ∧
      ∀ m n : ℕ, (ι.toContinuousLinearMap)† ∘L
        (((U₁ : U_space →L[ℂ] U_space) ^ m) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ n)) ∘L
          ι.toContinuousLinearMap =
        (V₁ ^ m) ∘L (V₂ ^ n) := by
  let V : K →L[ℂ] K := V₁ ∘L V₂
  have hV : Isometry V := hV₁.comp hV₂
  have hV₁V : V₁ ∘L V = V ∘L V₁ := by
    change V₁ ∘L (V₁ ∘L V₂) = (V₁ ∘L V₂) ∘L V₁; rw [comp_assoc, hcomm, ← comp_assoc]
  have hV₂V : V₂ ∘L V = V ∘L V₂ := by
    change V₂ ∘L (V₁ ∘L V₂) = (V₁ ∘L V₂) ∘L V₂; rw [← comp_assoc, hcomm, comp_assoc]
  let U_space : Type u := ShiftSpace V hV
  let ι : K →ₗᵢ[ℂ] U_space := shiftEmbed V hV
  let U₁ := LinearIsometryEquiv.ofSurjective (shiftLiftIsom V hV V₁ hV₁ hV₁V)
    (shiftLiftIsom_surjective V hV V₁ V₂ hV₁ hV₁V rfl)
  let U₂ := LinearIsometryEquiv.ofSurjective (shiftLiftIsom V hV V₂ hV₂ hV₂V)
    (shiftLiftIsom_surjective V hV V₂ V₁ hV₂ hV₂V hcomm.symm)
  have hU₁_coe : ∀ f : ShiftPre V hV, U₁ (f : U_space) = ((shiftMapRange V hV V₁ f) : U_space) :=
    fun f ↦ (congr_fun (LinearIsometryEquiv.coe_ofSurjective _ _) _).trans
      (shiftLiftIsom_apply_coe V hV V₁ hV₁ hV₁V f)
  have hU₂_coe : ∀ f : ShiftPre V hV, U₂ (f : U_space) = ((shiftMapRange V hV V₂ f) : U_space) :=
    fun f ↦ (congr_fun (LinearIsometryEquiv.coe_ofSurjective _ _) _).trans
      (shiftLiftIsom_apply_coe V hV V₂ hV₂ hV₂V f)
  have hU_comm : (U₁ : U_space →L[ℂ] U_space) ∘L (U₂ : U_space →L[ℂ] U_space) =
      (U₂ : U_space →L[ℂ] U_space) ∘L (U₁ : U_space →L[ℂ] U_space) := by
    refine ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
      (isClosed_eq ((U₁ : U_space →L[ℂ] U_space) ∘L (U₂ : U_space →L[ℂ] U_space)).continuous
        ((U₂ : U_space →L[ℂ] U_space) ∘L (U₁ : U_space →L[ℂ] U_space)).continuous) fun f ↦ ?_
    change U₁ (U₂ (f : U_space)) = U₂ (U₁ (f : U_space))
    rw [hU₂_coe, hU₁_coe, hU₁_coe, hU₂_coe]
    congr 1; apply congr_arg ShiftPre.ofFinsupp
    exact Finsupp.ext fun n ↦ congr($hcomm (f.toFinsupp n))
  have hU_ext : ∀ (U : U_space ≃ₗᵢ[ℂ] U_space) (W : K →L[ℂ] K),
      (∀ f : ShiftPre V hV, U (f : U_space) = ((shiftMapRange V hV W f) : U_space)) →
      (U : U_space →L[ℂ] U_space) ∘L ι.toContinuousLinearMap =
        ι.toContinuousLinearMap ∘L W := fun U W hUc ↦ by
    ext x
    change U ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) : U_space) =
      ((ShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 (W x))) : U_space)
    rw [hUc]; congr 1; exact congr_arg ShiftPre.ofFinsupp (Finsupp.mapRange_single)
  have hU₁_ext := hU_ext U₁ V₁ hU₁_coe
  have hU₂_ext := hU_ext U₂ V₂ hU₂_coe
  have hpow : ∀ (U : U_space →L[ℂ] U_space) (V₀ : K →L[ℂ] K),
      U ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L V₀ →
      ∀ k, (U ^ k) ∘L ι.toContinuousLinearMap = ι.toContinuousLinearMap ∘L (V₀ ^ k) :=
    fun U V₀ hUV k ↦ Nat.rec (by ext; rw [pow_zero, pow_zero]; rfl) (fun _ ih ↦ by
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        comp_assoc, ih, ← comp_assoc, hUV, comp_assoc]) k
  refine ⟨U_space, inferInstance, inferInstance, inferInstance, ι, U₁, U₂,
    hU_comm, hU₁_ext, hU₂_ext, fun m n ↦ ?_⟩
  rw [comp_assoc ((U₁ : U_space →L[ℂ] U_space) ^ m), hpow _ _ hU₂_ext n,
    ← comp_assoc ((U₁ : U_space →L[ℂ] U_space) ^ m), hpow _ _ hU₁_ext m, comp_assoc]
  ext x; refine ext_inner_right ℂ fun y ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
    ι.inner_map_map]

end UnitaryExtension

section AndoIsometricDilation

private lemma contraction_defect_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - T† ∘L T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h1 : ⟪((1 : H →L[ℂ] H) - T† ∘L T) x, x⟫_ℂ = ((‖x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hTx : ‖T x‖ ≤ ‖x‖ := (T.le_of_opNorm_le hT x).trans_eq (one_mul _)
  rw [h1, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, by nlinarith [norm_nonneg (T x), norm_nonneg x]⟩

private lemma norm_defectPosSqrt_apply_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x : H) :
    ‖((1 : H →L[ℂ] H) - T† ∘L T).posSqrt x‖ ^ 2 = ‖x‖ ^ 2 - ‖T x‖ ^ 2 := by
  rw [norm_posSqrt_apply_sq (contraction_defect_nonneg hT) x]
  simp only [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, map_sub,
    adjoint_inner_left, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private lemma orthonormal_card_le_hilbertBasis {M : Type u} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] {ι ι' : Type u}
    (b : HilbertBasis ι ℂ M) {v : ι' → M} (hv : Orthonormal ℂ v) :
    Cardinal.mk ι' ≤ Cardinal.mk ι := by
  classical
  by_cases hfin : Finite ι
  · let _ : Fintype ι := Fintype.ofFinite ι
    have _ : Module.Finite ℂ M := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    have hdim : Module.finrank ℂ M = Fintype.card ι :=
      Module.finrank_eq_card_basis b.toOrthonormalBasis.toBasis
    by_cases hfin' : Finite ι'
    · let _ : Fintype ι' := Fintype.ofFinite ι'
      simpa [hdim] using
        (Nat.cast_le (α := Cardinal.{u})).mpr hv.linearIndependent.fintype_card_le_finrank
    · have _ : Infinite ι' := not_finite_iff_infinite.mp hfin'
      let f : Fin (Fintype.card ι + 1) ↪ ι' := ⟨fun k ↦ Infinite.natEmbedding ι' k,
        (Infinite.natEmbedding ι').injective.comp Fin.val_injective⟩
      have hcard := (Orthonormal.linearIndependent ⟨fun k ↦ hv.1 (f k),
        fun _ _ hab ↦ hv.2 (f.injective.ne hab)⟩).fintype_card_le_finrank
      simp only [Fintype.card_fin, hdim] at hcard; omega
  · have _ : Infinite ι := not_finite_iff_infinite.mp hfin
    have haleph : Cardinal.aleph0 ≤ Cardinal.mk ι := Cardinal.aleph0_le_mk ι
    let S : ι → Set ι' := fun i ↦ {k | ⟪b i, v k⟫_ℂ ≠ 0}
    have hS_cnt : ∀ i, (S i).Countable := fun i ↦ by
      rw [show S i = Function.support (fun k ↦ ‖⟪v k, b i⟫_ℂ‖ ^ 2) by
        ext k; simp [S, norm_eq_zero, inner_eq_zero_symm]]
      exact (hv.inner_products_summable (b i)).countable_support
    have huniv : (Set.univ : Set ι') ⊆ ⋃ i : ι, S i := fun k _ ↦ by
      by_contra hnone
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hnone
      have h0 : v k = 0 :=
        b.repr.injective (lp.ext (funext fun i ↦ by simp [b.repr_apply_apply, hnone i]))
      have h1 := hv.norm_eq_one k; rw [h0, norm_zero] at h1; norm_num at h1
    calc Cardinal.mk ι' = Cardinal.mk (Set.univ : Set ι') := (Cardinal.mk_univ (α := ι')).symm
      _ ≤ Cardinal.mk (⋃ i : ι, S i) := Cardinal.mk_le_mk_of_subset huniv
      _ ≤ Cardinal.sum (fun i : ι ↦ Cardinal.mk (S i)) := Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ι ↦ Cardinal.aleph0) :=
          Cardinal.sum_le_sum _ _ fun i ↦ (hS_cnt i).le_aleph0
      _ = Cardinal.mk ι * Cardinal.aleph0 := Cardinal.sum_const' ι Cardinal.aleph0
      _ = Cardinal.mk ι :=
          (Cardinal.mul_eq_max_of_aleph0_le_left haleph Cardinal.aleph0_ne_zero).trans
            (max_eq_left haleph)

private noncomputable def prodHilbertBasis {A B ιA ιB : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace B] (bA : HilbertBasis ιA ℂ A) (bB : HilbertBasis ιB ℂ B) :
    HilbertBasis (ιA ⊕ ιB) ℂ (WithLp 2 (A × B)) := by
  classical
  let v : ιA ⊕ ιB → WithLp 2 (A × B) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 (bA i, 0)) (fun j ↦ WithLp.toLp 2 (0, bB j))
  refine HilbertBasis.mkOfOrthogonalEqBot (v := v) (by
    rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂) <;>
      simp [v, WithLp.prod_inner_apply, orthonormal_iff_ite.mp bA.orthonormal,
        orthonormal_iff_ite.mp bB.orthonormal]) (eq_bot_iff.mpr fun x hx ↦ ?_)
  rw [Submodule.mem_orthogonal] at hx
  exact WithLp.ofLp_injective 2 (Prod.ext
    (bA.repr.injective (lp.ext (funext fun i ↦ by
      simpa [v, WithLp.prod_inner_apply, bA.repr_apply_apply] using
        hx (v (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩))))
    (bB.repr.injective (lp.ext (funext fun j ↦ by
      simpa [v, WithLp.prod_inner_apply, bB.repr_apply_apply] using
        hx (v (Sum.inr j)) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)))))

private noncomputable def lpNatHilbertBasis {H ιH : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (bH : HilbertBasis ιH ℂ H) :
    HilbertBasis (ℕ × ιH) ℂ (lp (fun _ : ℕ ↦ H) 2) := by
  classical
  let v : ℕ × ιH → lp (fun _ : ℕ ↦ H) 2 := fun p ↦ lp.single 2 p.1 (bH p.2)
  refine HilbertBasis.mkOfOrthogonalEqBot (v := v) (by
    rw [orthonormal_iff_ite]; intro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩
    simp only [v, lp.inner_single_left, lp.single_apply]
    by_cases hn : n₁ = n₂
    · subst hn; simp only [Pi.single_eq_same, orthonormal_iff_ite.mp bH.orthonormal]
      by_cases hi : i₁ = i₂ <;> simp [hi]
    · simp [hn]) (eq_bot_iff.mpr fun f hf ↦ ?_)
  rw [Submodule.mem_orthogonal] at hf; ext n
  exact bH.repr.injective (lp.ext (funext fun i ↦ by
    simpa [v, lp.inner_single_left, bH.repr_apply_apply] using
      hf (v (n, i)) (Submodule.subset_span ⟨(n, i), rfl⟩)))

private noncomputable def withLpInl (H B : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] : H →ₗᵢ[ℂ] WithLp 2 (H × B) where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (H × B)).symm.toLinearMap.comp (LinearMap.inl ℂ H B)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 (x, (0 : B))‖ ^ 2 = ‖x‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp

private noncomputable def shiftStep {E : Type*} [NormedAddCommGroup E]
    (e : E) (f : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ E) 2 :=
  ⟨fun | 0 => e | k + 1 => f k, memℓp_gen <| (summable_nat_add_iff 1).mp <| by
    simpa using (lp.memℓp f).summable (by norm_num)⟩

private lemma norm_shiftStep_sq {E : Type*} [NormedAddCommGroup E]
    (e : E) (f : lp (fun _ : ℕ ↦ E) 2) : ‖shiftStep e f‖ ^ 2 = ‖e‖ ^ 2 + ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (lp.memℓp (shiftStep e f)).summable hp
  have hn := lp.norm_rpow_eq_tsum hp (shiftStep e f); have hf := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs hn hf
  rw [hn, hs.tsum_eq_zero_add]
  change ‖e‖ ^ 2 + ∑' b, ‖f b‖ ^ 2 = ‖e‖ ^ 2 + ‖f‖ ^ 2; rw [← hf]

private noncomputable def pairLpFwd {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) (k : ℕ) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (f (2 * k), f (2 * k + 1))

private lemma lp_norm_sq_summable {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : Summable (fun n ↦ ‖f n‖ ^ 2) := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp f).summable (by norm_num)

private lemma pairLpFwd_mem {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : Memℓp (pairLpFwd f) 2 := memℓp_gen <| by
  have hsum := lp_norm_sq_summable f
  simpa [ENNReal.toReal_ofNat, Real.rpow_two, pairLpFwd, WithLp.prod_norm_sq_eq_of_L2] using
    (hsum.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)).add
      (hsum.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega))

private noncomputable def pairLpBwd {E : Type*} [NormedAddCommGroup E]
    (g : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2) (n : ℕ) : E :=
  if n % 2 = 0 then (g (n / 2)).fst else (g (n / 2)).snd

private lemma pairLpBwd_mem {E : Type*} [NormedAddCommGroup E]
    (g : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2) : Memℓp (pairLpBwd g) 2 := memℓp_gen <| by
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum : Summable (fun k ↦ ‖(g k).fst‖ ^ 2 + ‖(g k).snd‖ ^ 2) := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2] using
      (lp.memℓp g).summable (by norm_num)
  exact ((Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ le_add_of_nonneg_right (by positivity)) hsum).congr fun k ↦ by
      simp [pairLpBwd]).even_add_odd
    ((Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_add_of_nonneg_left (by positivity)) hsum).congr fun k ↦ by
        simp [pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div])

private noncomputable def pairLpFun {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2 :=
  ⟨pairLpFwd f, pairLpFwd_mem f⟩

private lemma pairLpFun_apply {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) (i : ℕ) :
    pairLpFun f i = WithLp.toLp 2 (f (2 * i), f (2 * i + 1)) := rfl

private lemma pairLpFwd_norm_sq {E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : ℕ ↦ E) 2) : ‖pairLpFun f‖ ^ 2 = ‖f‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (pairLpFun f); have h2 := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have hsum := lp_norm_sq_summable f
  have heven := hsum.comp_injective (fun a b (hab : 2 * a = 2 * b) ↦ by omega)
  have hodd := hsum.comp_injective (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  have hcoe : ∀ i, ‖pairLpFun f i‖ ^ 2 = ‖f (2 * i)‖ ^ 2 + ‖f (2 * i + 1)‖ ^ 2 := fun i ↦ by
    rw [pairLpFun_apply, WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hadd := heven.tsum_add hodd
  dsimp only [Function.comp_def] at hadd
  calc ‖pairLpFun f‖ ^ 2 = ∑' i, ‖pairLpFun f i‖ ^ 2 := h1
    _ = ∑' i, (‖f (2 * i)‖ ^ 2 + ‖f (2 * i + 1)‖ ^ 2) := tsum_congr hcoe
    _ = (∑' i, ‖f (2 * i)‖ ^ 2) + ∑' i, ‖f (2 * i + 1)‖ ^ 2 := hadd
    _ = ∑' n, ‖f n‖ ^ 2 := (heven.hasSum.even_add_odd hodd.hasSum).tsum_eq.symm
    _ = ‖f‖ ^ 2 := h2.symm

private noncomputable def pairLpEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    lp (fun _ : ℕ ↦ E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ WithLp 2 (E × E)) 2 where
  toFun := pairLpFun
  invFun g := ⟨pairLpBwd g, pairLpBwd_mem g⟩
  left_inv f := by
    ext n; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [pairLpFun, pairLpFwd, pairLpBwd]
    · simp [pairLpFun, pairLpFwd, pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div]
  right_inv g := by
    ext k; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [pairLpFun, pairLpFwd, pairLpBwd])
      (by simp [pairLpFun, pairLpFwd, pairLpBwd, Nat.add_mod, Nat.mul_mod_right, Nat.mul_add_div]))
  map_add' _ _ := by ext; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  map_smul' _ _ := by ext; exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  norm_map' f := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (pairLpFwd_norm_sq f)

private noncomputable def lpMapEquiv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (G : W ≃ₗᵢ[ℂ] W) : lp (fun _ : ℕ ↦ W) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ W) 2 where
  toFun g := ⟨fun k ↦ G (g k), memℓp_gen <| by
    simpa [G.norm_map] using (lp.memℓp g).summable (by norm_num)⟩
  invFun g := ⟨fun k ↦ G.symm (g k), memℓp_gen <| by
    simpa [G.symm.norm_map] using (lp.memℓp g).summable (by norm_num)⟩
  left_inv g := by ext k; exact G.symm_apply_apply (g k)
  right_inv g := by ext k; exact G.apply_symm_apply (g k)
  map_add' g₁ g₂ := by ext k; exact map_add G (g₁ k) (g₂ k)
  map_smul' c g := by ext k; exact map_smul G c (g k)
  norm_map' g := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    let g' : lp (fun _ : ℕ ↦ W) 2 := ⟨fun k ↦ G (g k), memℓp_gen
      (by simpa [G.norm_map] using (lp.memℓp g).summable (by norm_num))⟩
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g'
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    exact h1.trans ((tsum_congr fun k ↦ by change ‖G (g k)‖ ^ 2 = ‖g k‖ ^ 2; simp).trans h2.symm)

private noncomputable def isomEquivBetweenRangeClosures {H W : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (F₁ F₂ : H →L[ℂ] W) (hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖) :
    { G₀ : F₁.range.topologicalClosure ≃ₗᵢ[ℂ] F₂.range.topologicalClosure //
      ∀ h : H, (G₀ ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩ : W) = F₂ h } := by
  classical
  let M₁ := F₁.range.topologicalClosure; let M₂ := F₂.range.topologicalClosure
  let _ : CompleteSpace M₁ := F₁.range.isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace M₂ := F₂.range.isClosed_topologicalClosure.completeSpace_coe
  let pick : F₁.range → H := fun y ↦ (LinearMap.mem_range.mp y.property).choose
  have hpick : ∀ y : F₁.range, F₁ (pick y) = y :=
      fun y ↦ (LinearMap.mem_range.mp y.property).choose_spec
  have hF₂_eq : ∀ h₁ h₂, F₁ h₁ = F₁ h₂ → F₂ h₁ = F₂ h₂ := fun h₁ h₂ eq ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp <| by rw [← map_sub, ← hF_norm, map_sub, eq, sub_self, norm_zero]
  let gPre : F₁.range →ₗ[ℂ] M₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), Submodule.le_topologicalClosure _
        (LinearMap.mem_range.mpr ⟨pick y, rfl⟩)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂)
        rw [← map_add]
        exact hF₂_eq _ _ (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y)
        rw [← map_smul]
        exact hF₂_eq _ _ (by rw [map_smul, hpick, hpick, Submodule.coe_smul]) }
  let incl₁ : F₁.range →ₗ[ℂ] M₁ := Submodule.inclusion (Submodule.le_topologicalClosure _)
  have hd₁ : DenseRange incl₁ := fun ⟨x, hx⟩ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hx : x ∈ closure (F₁.range : Set W)) ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
  have hnorm_gPre : ∀ y : F₁.range, ‖gPre y‖ = ‖incl₁ y‖ := fun y ↦ by
    change ‖F₂ (pick y)‖ = ‖(y : W)‖; rw [← hF_norm, hpick y]
  let G₀_isom : M₁ →ₗᵢ[ℂ] M₂ := gPre.extendOfIsometry hd₁ hnorm_gPre
  have hG₀_apply : ∀ h : H,
      (G₀_isom ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩ : W) = F₂ h := fun h ↦
    (congr_arg Subtype.val (LinearMap.extendOfIsometry_eq gPre hd₁ hnorm_gPre
      ⟨F₁ h, ⟨h, rfl⟩⟩)).trans (hF₂_eq _ _ (hpick _))
  have hG₀_surj : Function.Surjective G₀_isom := fun ⟨x, hx⟩ ↦ by
    change (⟨x, hx⟩ : M₂) ∈ Set.range G₀_isom
    rw [← G₀_isom.isometry.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨h, rfl⟩, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (F₂.range : Set W)) ε hε
    exact ⟨⟨F₂ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩,
      ⟨⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩, Subtype.ext (hG₀_apply h)⟩, hxy⟩
  refine ⟨LinearIsometryEquiv.ofSurjective G₀_isom hG₀_surj, fun h ↦ ?_⟩
  exact (congr_arg Subtype.val (congr_fun (LinearIsometryEquiv.coe_ofSurjective G₀_isom hG₀_surj)
    ⟨F₁ h, Submodule.le_topologicalClosure _ ⟨h, rfl⟩⟩)).trans (hG₀_apply h)

private lemma exists_orth_equiv_of_embedding {W L ιW ιL : Type u} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (M₁ M₂ : Submodule ℂ W)
    (bW : HilbertBasis ιW ℂ W) (bL : HilbertBasis ιL ℂ L) (j : L →ₗᵢ[ℂ] W)
    (hcard : Cardinal.mk ιW = Cardinal.mk ιL)
    (hj₁ : ∀ f : L, j f ∈ M₁ᗮ) (hj₂ : ∀ f : L, j f ∈ M₂ᗮ) :
    Nonempty (M₁ᗮ ≃ₗᵢ[ℂ] M₂ᗮ) := by
  let _ : CompleteSpace M₁ᗮ := M₁.isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace M₂ᗮ := M₂.isClosed_orthogonal.completeSpace_coe
  obtain ⟨w₁, b₁, _⟩ := exists_hilbertBasis ℂ M₁ᗮ; obtain ⟨w₂, b₂, _⟩ := exists_hilbertBasis ℂ M₂ᗮ
  have card_eq : ∀ (M : Submodule ℂ W) (w : Type u) (b : HilbertBasis w ℂ Mᗮ)
      (hj : ∀ f : L, j f ∈ Mᗮ), Cardinal.mk w = Cardinal.mk ιL := fun M w b hj ↦
    le_antisymm (hcard ▸ orthonormal_card_le_hilbertBasis bW
        ⟨fun i ↦ b.orthonormal.1 i, fun _ _ hij ↦ b.orthonormal.2 hij⟩)
      (orthonormal_card_le_hilbertBasis b (v := fun p ↦ ⟨j (bL p), hj (bL p)⟩)
        ⟨fun p ↦ by simpa [Subtype.coe_mk] using (j.norm_map _).trans (bL.orthonormal.1 p),
         fun p q hpq ↦ by
           change ⟪j (bL p), j (bL q)⟫_ℂ = 0; rw [j.inner_map_map]; exact bL.orthonormal.2 hpq⟩)
  obtain ⟨e₁₂⟩ := Cardinal.eq.mp ((card_eq M₁ w₁ b₁ hj₁).trans (card_eq M₂ w₂ b₂ hj₂).symm)
  let b₂' : HilbertBasis w₁ ℂ M₂ᗮ := HilbertBasis.mk
    ⟨fun i ↦ b₂.orthonormal.1 (e₁₂ i), fun _ _ hij ↦ b₂.orthonormal.2 (e₁₂.injective.ne hij)⟩
    (by
      rw [show Set.range (fun i ↦ b₂ (e₁₂ i)) = Set.range b₂ from e₁₂.surjective.range_comp b₂]
      exact b₂.dense_span.ge)
  exact ⟨b₁.repr.trans b₂'.repr.symm⟩

private lemma exists_unitary_map_of_norm_eq {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (F₁ F₂ : H →L[ℂ] WithLp 2 (WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2) ×
      WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2)))
    (hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖)
    (hF₁_snd : ∀ h : H, (F₁ h).fst.snd = 0) (hF₂_snd : ∀ h : H, (F₂ h).fst.snd = 0) :
    ∃ G : WithLp 2 (WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2) ×
        WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2) ×
        WithLp 2 (H × lp (fun _ : ℕ ↦ H) 2)),
      ∀ h : H, G (F₁ h) = F₂ h := by
  let L := lp (fun _ : ℕ ↦ H) 2; let E := WithLp 2 (H × L); let W := WithLp 2 (E × E)
  let M₁ := F₁.range.topologicalClosure; let M₂ := F₂.range.topologicalClosure
  let _ : CompleteSpace M₁ := F₁.range.isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace M₂ := F₂.range.isClosed_topologicalClosure.completeSpace_coe
  obtain ⟨G₀, hG₀⟩ := isomEquivBetweenRangeClosures F₁ F₂ hF_norm
  obtain ⟨wH, bH, _⟩ := exists_hilbertBasis ℂ H
  let _ : Nonempty wH := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    obtain ⟨x, y, hxy⟩ := exists_pair_ne H
    have hz : ∀ z : H, z = 0 := fun z ↦
      bH.repr.injective (lp.ext (funext fun i ↦ (hemp.false i).elim))
    exact hxy ((hz x).trans (hz y).symm)
  let bL := lpNatHilbertBasis bH
  let bW := prodHilbertBasis (prodHilbertBasis bH bL) (prodHilbertBasis bH bL)
  let j_lp : L →ₗᵢ[ℂ] W :=
    { toLinearMap :=
        { toFun := fun f ↦ WithLp.toLp 2 (WithLp.toLp 2 (0, f), (0 : E))
          map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext
            (WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm rfl)) (add_zero _).symm)
          map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext
            (WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl)) (smul_zero _).symm) }
      norm_map' := fun f ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        change ‖WithLp.toLp 2 (WithLp.toLp 2 ((0 : H), f), (0 : E))‖ ^ 2 = ‖f‖ ^ 2
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp }
  have hj_orth : ∀ (F : H →L[ℂ] W), (∀ h, (F h).fst.snd = 0) →
      ∀ f : L, j_lp f ∈ F.range.topologicalClosureᗮ := fun F hFsnd f ↦ by
    rw [Submodule.orthogonal_closure]; rintro _ ⟨h, rfl⟩
    change ⟪F h, j_lp f⟫_ℂ = 0
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(F h).fst.fst, (0 : H)⟫_ℂ + ⟪(F h).fst.snd, f⟫_ℂ + ⟪(F h).snd, (0 : E)⟫_ℂ = 0
    simp [hFsnd h]
  have hcardW : Cardinal.mk ((wH ⊕ (ℕ × wH)) ⊕ (wH ⊕ (ℕ × wH))) = Cardinal.mk (ℕ × wH) := by
    have haleph : Cardinal.aleph0 ≤ Cardinal.mk (ℕ × wH) := by
      rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      exact Cardinal.le_mul_right (Cardinal.mk_ne_zero wH)
    have hE : Cardinal.mk (wH ⊕ (ℕ × wH)) = Cardinal.mk (ℕ × wH) := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.add_eq_max' haleph,
        max_eq_right (by
          rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
          exact Cardinal.le_mul_left Cardinal.aleph0_ne_zero)]
    rw [Cardinal.mk_sum, Cardinal.lift_id, hE, Cardinal.add_eq_max haleph, max_self]
  obtain ⟨eOrth⟩ := exists_orth_equiv_of_embedding M₁ M₂ bW bL j_lp hcardW
    (hj_orth F₁ hF₁_snd) (hj_orth F₂ hF₂_snd)
  refine ⟨M₁.orthogonalDecomposition.trans
    ((G₀.withLpProdCongr 2 eOrth).trans M₂.orthogonalDecomposition.symm), fun h ↦ ?_⟩
  have hm₁ : F₁ h ∈ M₁ := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
  have hm₂ : F₂ h ∈ M₂ := Submodule.le_topologicalClosure _ ⟨h, rfl⟩
  have hdec₁ : M₁.orthogonalDecomposition.symm (WithLp.toLp 2 (⟨F₁ h, hm₁⟩, 0)) = F₁ h := add_zero _
  change M₂.orthogonalDecomposition.symm
    ((G₀.withLpProdCongr 2 eOrth) (M₁.orthogonalDecomposition (F₁ h))) = F₂ h
  rw [← hdec₁, LinearIsometryEquiv.apply_symm_apply,
    show (G₀.withLpProdCongr 2 eOrth) (WithLp.toLp 2 (⟨F₁ h, hm₁⟩, 0)) =
      WithLp.toLp 2 (⟨F₂ h, hm₂⟩, 0) from
      WithLp.ofLp_injective 2 (Prod.ext (Subtype.ext (hG₀ h)) (map_zero eOrth))]
  exact add_zero _

/-- **Ando's commuting isometric dilation theorem.** Any pair of commuting contractions
`T₁, T₂` on a complex Hilbert space `H : Type u` dilates simultaneously to a pair of commuting
linear isometries `V₁, V₂` on a complex Hilbert space `K : Type u`. -/
theorem ando_isometric_dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (ι : H →ₗᵢ[ℂ] K) (V₁ V₂ : K →L[ℂ] K),
      Isometry V₁ ∧ Isometry V₂ ∧ V₁ ∘L V₂ = V₂ ∘L V₁ ∧
      ∀ m n : ℕ, (ι.toContinuousLinearMap)† ∘L ((V₁ ^ m) ∘L (V₂ ^ n)) ∘L ι.toContinuousLinearMap =
        (T₁ ^ m) ∘L (T₂ ^ n) := by
  by_cases hsub : Subsingleton H
  · exact ⟨H, inferInstance, inferInstance, inferInstance,
      (LinearIsometryEquiv.refl ℂ H).toLinearIsometry, 1, 1,
      isometry_id, isometry_id, rfl, fun _ _ ↦ by ext x; exact Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  let D₁ := ((1 : H →L[ℂ] H) - T₁† ∘L T₁).posSqrt
  let D₂ := ((1 : H →L[ℂ] H) - T₂† ∘L T₂).posSqrt
  let L := lp (fun _ : ℕ ↦ H) 2; let E := WithLp 2 (H × L); let W := WithLp 2 (E × E)
  let e₀ := withLpInl H L
  let mkF : (H →L[ℂ] E) → (H →L[ℂ] E) → (H →L[ℂ] W) := fun A B ↦
    { toLinearMap :=
        { toFun := fun h ↦ WithLp.toLp 2 (A h, B h)
          map_add' := fun _ _ ↦
            WithLp.ofLp_injective 2 (Prod.ext (map_add A _ _) (map_add B _ _))
          map_smul' := fun _ _ ↦
            WithLp.ofLp_injective 2 (Prod.ext (map_smul A _ _) (map_smul B _ _)) }
      cont := (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.continuous.comp
        (A.continuous.prodMk B.continuous) }
  let F₁ : H →L[ℂ] W := mkF (e₀.toContinuousLinearMap ∘L D₁ ∘L T₂) (e₀.toContinuousLinearMap ∘L D₂)
  let F₂ : H →L[ℂ] W := mkF (e₀.toContinuousLinearMap ∘L D₂ ∘L T₁) (e₀.toContinuousLinearMap ∘L D₁)
  have hF_norm : ∀ h : H, ‖F₁ h‖ = ‖F₂ h‖ := fun h ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [WithLp.prod_norm_sq_eq_of_L2 (F₁ h), WithLp.prod_norm_sq_eq_of_L2 (F₂ h)]
      change ‖e₀ (D₁ (T₂ h))‖ ^ 2 + ‖e₀ (D₂ h)‖ ^ 2 = ‖e₀ (D₂ (T₁ h))‖ ^ 2 + ‖e₀ (D₁ h)‖ ^ 2
      simp only [e₀.norm_map]; dsimp only [D₁, D₂]
      rw [norm_defectPosSqrt_apply_sq hT₁, norm_defectPosSqrt_apply_sq hT₂,
        norm_defectPosSqrt_apply_sq hT₂, norm_defectPosSqrt_apply_sq hT₁,
        show T₁ (T₂ h) = T₂ (T₁ h) from congr($hcomm h)]; ring
  obtain ⟨G, hG_F⟩ := exists_unitary_map_of_norm_eq F₁ F₂ hF_norm (fun _ ↦ rfl) (fun _ ↦ rfl)
  let LE := lp (fun _ : ℕ ↦ E) 2; let Kplus : Type u := WithLp 2 (H × LE)
  let mkW : ∀ (T : H →L[ℂ] H), ‖T‖ ≤ 1 → Kplus →ₗᵢ[ℂ] Kplus := fun T hT ↦
    let D := ((1 : H →L[ℂ] H) - T† ∘L T).posSqrt
    { toLinearMap :=
        { toFun := fun x ↦ WithLp.toLp 2 (T x.fst, shiftStep (e₀ (D x.fst)) x.snd)
          map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext (map_add T _ _)
            (lp.ext (funext fun
              | 0 => by
                change e₀ (D (x.fst + y.fst)) = e₀ (D x.fst) + e₀ (D y.fst)
                rw [map_add, map_add]
              | _ + 1 => rfl)))
          map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext (map_smul T c x.fst)
            (lp.ext (funext fun
              | 0 => by change e₀ (D (c • x.fst)) = c • e₀ (D x.fst); rw [map_smul, map_smul]
              | _ + 1 => rfl))) }
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖T x.fst‖ ^ 2 + ‖shiftStep (e₀ (D x.fst)) x.snd‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
        rw [norm_shiftStep_sq, e₀.norm_map, norm_defectPosSqrt_apply_sq hT x.fst]; ring }
  let W₁ := (mkW T₁ hT₁).toContinuousLinearMap; let W₂ := (mkW T₂ hT₂).toContinuousLinearMap
  let 𝒢_lp := (pairLpEquiv E).trans ((lpMapEquiv G).trans (pairLpEquiv E).symm)
  let 𝒢 := (LinearIsometryEquiv.refl ℂ H).withLpProdCongr 2 𝒢_lp
  let V₁ : Kplus →L[ℂ] Kplus := (𝒢 : Kplus →L[ℂ] Kplus) ∘L W₁
  let V₂ : Kplus →L[ℂ] Kplus := W₂ ∘L (𝒢.symm : Kplus →L[ℂ] Kplus)
  have hV_comm : V₁ ∘L V₂ = V₂ ∘L V₁ := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact congr($hcomm x.fst)
    · change ((V₁ ∘L V₂) x).snd = ((V₂ ∘L V₁) x).snd
      have h𝒢_at : ∀ (f : LE) (j : ℕ), (𝒢_lp f) j =
          if j % 2 = 0 then (G (WithLp.toLp 2 (f (2 * (j / 2)), f (2 * (j / 2) + 1)))).fst
          else (G (WithLp.toLp 2 (f (2 * (j / 2)), f (2 * (j / 2) + 1)))).snd := fun _ _ ↦ rfl
      have h𝒢_pair : ∀ (f : LE) (k : ℕ), WithLp.toLp 2 ((𝒢_lp f) (2 * k), (𝒢_lp f) (2 * k + 1)) =
          G (WithLp.toLp 2 (f (2 * k), f (2 * k + 1))) := fun f k ↦ by
        simp only [h𝒢_at, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2),
          show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
        exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
      have h𝒢_symm_pair : ∀ (f : LE) (k : ℕ),
          WithLp.toLp 2 ((𝒢_lp.symm f) (2 * k), (𝒢_lp.symm f) (2 * k + 1)) =
            G.symm (WithLp.toLp 2 (f (2 * k), f (2 * k + 1))) := fun f k ↦
        G.eq_symm_apply.mpr <| by
          simpa only [LinearIsometryEquiv.apply_symm_apply] using (h𝒢_pair (𝒢_lp.symm f) k).symm
      have hV12 : ((V₁ ∘L V₂) x).snd = 𝒢_lp (shiftStep (e₀ (D₁ (T₂ x.fst)))
          (shiftStep (e₀ (D₂ x.fst)) (𝒢_lp.symm x.snd))) := rfl
      have hV21 : ((V₂ ∘L V₁) x).snd =
          shiftStep (e₀ (D₂ (T₁ x.fst))) (shiftStep (e₀ (D₁ x.fst)) x.snd) := by
        change shiftStep (e₀ (D₂ (T₁ x.fst)))
          (𝒢_lp.symm (𝒢_lp (shiftStep (e₀ (D₁ x.fst)) x.snd))) = _
        rw [𝒢_lp.symm_apply_apply]
      rw [hV12, hV21]; ext n; rcases n with _ | _ | m
      · rw [h𝒢_at]; change (G (F₁ x.fst)).fst = _; rw [hG_F]; rfl
      · rw [h𝒢_at]; change (G (F₁ x.fst)).snd = _; rw [hG_F]; rfl
      · rw [h𝒢_at]
        have hs2 : ∀ (a b : E) (u : LE) (j : ℕ), (shiftStep a (shiftStep b u)) (j + 2) = u j :=
          fun _ _ _ _ ↦ rfl
        rw [show (m + 2) / 2 = m / 2 + 1 by omega, show (m + 2) % 2 = m % 2 by omega,
          show 2 * (m / 2 + 1) = 2 * (m / 2) + 2 by omega,
          show 2 * (m / 2) + 2 + 1 = 2 * (m / 2) + 1 + 2 by omega, hs2, hs2, h𝒢_symm_pair,
          G.apply_symm_apply]
        by_cases hm0 : m % 2 = 0
        · simp [hm0, show 2 * (m / 2) = m by omega]; rfl
        · simp [hm0, show 2 * (m / 2) + 1 = m by omega]; rfl
  let ι := withLpInl H LE
  have hι_adj : ∀ y : Kplus, adjoint ι.toContinuousLinearMap y = y.fst := fun y ↦
    ext_inner_left ℂ fun x ↦ by
      rw [adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
      change ⟪WithLp.toLp 2 (x, (0 : LE)), y⟫_ℂ = ⟪x, y.fst⟫_ℂ; simp [WithLp.prod_inner_apply]
  have hpow_fst : ∀ (V₀ : Kplus →L[ℂ] Kplus) (T₀ : H →L[ℂ] H),
      (∀ y : Kplus, (V₀ y).fst = T₀ y.fst) → ∀ k (y : Kplus), ((V₀ ^ k) y).fst = (T₀ ^ k) y.fst :=
    fun V₀ T₀ hV₀ k ↦ Nat.rec (fun _ ↦ by simp) (fun _ ih y ↦ by
      rw [pow_succ', mul_apply_eq_comp, hV₀, ih, pow_succ', mul_apply_eq_comp]) k
  refine ⟨Kplus, inferInstance, inferInstance, inferInstance, ι, V₁, V₂,
    𝒢.isometry.comp (mkW T₁ hT₁).isometry, (mkW T₂ hT₂).isometry.comp 𝒢.symm.isometry,
    hV_comm, fun m n ↦ ?_⟩
  ext x
  rw [comp_apply, comp_apply, hι_adj, comp_apply,
    hpow_fst V₁ T₁ (fun _ ↦ rfl) m, hpow_fst V₂ T₂ (fun _ ↦ rfl) n, comp_apply]; rfl

end AndoIsometricDilation

section AndoUnitaryDilation

/-- **Ando's commuting unitary dilation theorem.** Any pair of commuting contractions
`T₁, T₂` on a complex Hilbert space `H : Type u` admits a complex Hilbert space `U_space : Type u`,
a linear isometry `I : H →ₗᵢ[ℂ] U_space`, and commuting unitaries `U₁, U₂ : U_space ≃ₗᵢ[ℂ] U_space`
such that `I† ∘L (U₁^m ∘L U₂^n) ∘L I = T₁^m ∘L T₂^n` for all `m, n : ℕ`. -/
theorem ando_unitary_dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) :
    ∃ (U_space : Type u) (_ : NormedAddCommGroup U_space) (_ : InnerProductSpace ℂ U_space)
      (_ : CompleteSpace U_space) (I : H →ₗᵢ[ℂ] U_space) (U₁ U₂ : U_space ≃ₗᵢ[ℂ] U_space),
      (U₁ : U_space →L[ℂ] U_space) ∘L (U₂ : U_space →L[ℂ] U_space) =
        (U₂ : U_space →L[ℂ] U_space) ∘L (U₁ : U_space →L[ℂ] U_space) ∧
      ∀ m n : ℕ, (I.toContinuousLinearMap)† ∘L
        (((U₁ : U_space →L[ℂ] U_space) ^ m) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ n)) ∘L
          I.toContinuousLinearMap =
        (T₁ ^ m) ∘L (T₂ ^ n) := by
  obtain ⟨K, _, _, _, ι₁, V₁, V₂, hV₁, hV₂, hV_comm, hdil₁⟩ :=
    ando_isometric_dilation T₁ T₂ hT₁ hT₂ hcomm
  obtain ⟨U_space, _, _, _, ι₂, U₁, U₂, hU_comm, _, _, hdil₂⟩ :=
    exists_commuting_unitary_extension V₁ V₂ hV₁ hV₂ hV_comm
  refine ⟨U_space, inferInstance, inferInstance, inferInstance, ι₂.comp ι₁, U₁, U₂, hU_comm,
    fun m n ↦ ?_⟩
  change (ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap)† ∘L
    (((U₁ : U_space →L[ℂ] U_space) ^ m) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ n)) ∘L
      (ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap) = (T₁ ^ m) ∘L (T₂ ^ n)
  rw [adjoint_comp]
  have hassoc : (ι₁.toContinuousLinearMap† ∘L ι₂.toContinuousLinearMap†) ∘L
      (((U₁ : U_space →L[ℂ] U_space) ^ m) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ n)) ∘L
        (ι₂.toContinuousLinearMap ∘L ι₁.toContinuousLinearMap) =
      ι₁.toContinuousLinearMap† ∘L (ι₂.toContinuousLinearMap† ∘L
        (((U₁ : U_space →L[ℂ] U_space) ^ m) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ n)) ∘L
          ι₂.toContinuousLinearMap) ∘L ι₁.toContinuousLinearMap := by simp only [comp_assoc]
  rw [hassoc, hdil₂ m n, hdil₁ m n]

end AndoUnitaryDilation

section AndoBidiscInequality

/-- Evaluate `p : MvPolynomial (Fin 2) ℂ` at `(T₁, T₂)` as
`∑ α ∈ p.support, p.coeff α • ((T₁ ^ α 0) ∘L (T₂ ^ α 1))`. -/
@[expose] public noncomputable def evalPair {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T₁ T₂ : H →L[ℂ] H) (p : MvPolynomial (Fin 2) ℂ) : H →L[ℂ] H :=
  p.support.sum fun α ↦ p.coeff α • ((T₁ ^ α 0) ∘L (T₂ ^ α 1))

theorem evalPair_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (p : MvPolynomial (Fin 2) ℂ) :
    evalPair T₁ T₂ p = p.support.sum fun α ↦ p.coeff α • ((T₁ ^ α 0) ∘L (T₂ ^ α 1)) := rfl

@[simp] theorem evalPair_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) : evalPair T₁ T₂ 0 = 0 := by simp [evalPair]

@[simp] theorem evalPair_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (p q : MvPolynomial (Fin 2) ℂ) :
    evalPair T₁ T₂ (p + q) = evalPair T₁ T₂ p + evalPair T₁ T₂ q := by
  classical
  have hsub : ∀ r : MvPolynomial (Fin 2) ℂ, r.support ⊆ p.support ∪ q.support →
      evalPair T₁ T₂ r = (p.support ∪ q.support).sum fun α ↦
        r.coeff α • ((T₁ ^ α 0) ∘L (T₂ ^ α 1)) := fun r hr ↦
    Finset.sum_subset hr fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
  rw [hsub (p + q) Finsupp.support_add, hsub p Finset.subset_union_left,
    hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) α, add_apply, add_smul]

@[simp] theorem evalPair_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (c : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    evalPair T₁ T₂ (c • p) = c • evalPair T₁ T₂ p := by
  classical
  rw [evalPair_def, Finset.sum_subset MvPolynomial.support_smul (fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]), evalPair_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul c p) α, smul_apply, smul_eq_mul,
      smul_smul]

@[simp] theorem evalPair_monomial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T₁ T₂ : H →L[ℂ] H) (α : Fin 2 →₀ ℕ) (c : ℂ) :
    evalPair T₁ T₂ (MvPolynomial.monomial α c) = c • ((T₁ ^ α 0) ∘L (T₂ ^ α 1)) := by
  classical
  by_cases hc : c = 0 <;> simp [evalPair_def, MvPolynomial.support_monomial, hc]

private lemma evalPair_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℂ) (T₁ T₂ : H →L[ℂ] H) :
    evalPair T₁ T₂ (∑ i ∈ s, f i) = ∑ i ∈ s, evalPair T₁ T₂ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalPair_add, ih, Finset.sum_insert hi]

private lemma linearIsometryEquiv_mem_unitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have hadj : adjoint (U : K →L[ℂ] K) = (U.symm : K →L[ℂ] K) :=
    ((eq_adjoint_iff (U.symm : K →L[ℂ] K) (U : K →L[ℂ] K)).mpr fun a b ↦
      ((U.inner_map_map _ _).symm.trans (by simp))).symm
  rw [Unitary.mem_iff]
  change adjoint (U : K →L[ℂ] K) * U = 1 ∧ (U : K →L[ℂ] K) * adjoint (U : K →L[ℂ] K) = 1
  rw [hadj]; constructor <;> ext x <;> simp

private lemma continuous_mvPolynomial_eval (p : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun z : Fin 2 → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simpa using continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

open scoped IsMulCommutative in
private lemma evalPair_eq_aeval {K S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [CStarAlgebra S] [IsMulCommutative S] (f : S →⋆ₐ[ℂ] (K →L[ℂ] K))
    (s₁ s₂ : S) (p : MvPolynomial (Fin 2) ℂ) :
    evalPair (f s₁) (f s₂) p = f (MvPolynomial.aeval ![s₁, s₂] p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ hp hq => rw [evalPair_add, map_add, map_add, hp, hq]
  | monomial α c =>
    have hprod : (α.prod fun i k ↦ ![s₁, s₂] i ^ k) = s₁ ^ α 0 * s₂ ^ α 1 := by
      rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
      · simp [Fin.prod_univ_two]
      · intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [evalPair_monomial, MvPolynomial.aeval_monomial, hprod, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, map_mul, map_pow, map_pow, ContinuousLinearMap.mul_def]

open scoped IsMulCommutative in
private lemma cstar_mvPolynomial_norm_le {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (S : Type*) [CStarAlgebra S]
    [IsMulCommutative S] (f : S →⋆ₐ[ℂ] (K →L[ℂ] K)) (hf : Isometry f)
    (s₁ s₂ : S) (hs₁ : star s₁ * s₁ = 1) (hs₂ : star s₂ * s₂ = 1) (p : MvPolynomial (Fin 2) ℂ)
    (hbdd : BddAbove (Set.range fun z : Fin 2 → Circle ↦
      ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖)) :
    ‖evalPair (f s₁) (f s₂) p‖ ≤
      ⨆ z : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖ := by
  rw [evalPair_eq_aeval, hf.norm_map_of_map_zero (map_zero f),
    ← (gelfandTransform_isometry S).norm_map_of_map_zero (map_zero _)]
  refine (ContinuousMap.norm_le _ (le_ciSup_of_le hbdd (fun _ ↦ 1) (norm_nonneg _))).mpr fun φ ↦ ?_
  have hφ_eval : WeakDual.gelfandTransform ℂ S (MvPolynomial.aeval ![s₁, s₂] p) φ =
      MvPolynomial.eval (fun i ↦ φ (![s₁, s₂] i)) p := by
    change (WeakDual.CharacterSpace.equivAlgHom φ) (MvPolynomial.aeval ![s₁, s₂] p) = _
    rw [MvPolynomial.comp_aeval_apply]; rfl
  have hnorm_unit : ∀ s : S, star s * s = 1 → ‖φ s‖ = 1 := fun s hs ↦ by
    have hre : (star (φ s) * φ s).re = 1 := by rw [← map_star, ← map_mul, hs, map_one]; simp
    have hsq : ‖φ s‖ ^ 2 = 1 := by
      simpa [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, sq] using hre
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (φ s)])
  rw [hφ_eval]
  exact le_ciSup hbdd fun i ↦ ⟨φ (![s₁, s₂] i), mem_sphere_zero_iff_norm.mpr <| by
    fin_cases i <;> [exact hnorm_unit s₁ hs₁; exact hnorm_unit s₂ hs₂]⟩

/-- **Bidisc polynomial inequality for commuting unitaries.** For commuting unitaries
`U₁, U₂` on a complex Hilbert space `K` and any `p : MvPolynomial (Fin 2) ℂ`,
`‖evalPair U₁ U₂ p‖ ≤ ⨆ z : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖`. -/
theorem unitary_mvPolynomial_norm_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U₁ U₂ : K ≃ₗᵢ[ℂ] K)
    (hcomm : (U₁ : K →L[ℂ] K) ∘L (U₂ : K →L[ℂ] K) = (U₂ : K →L[ℂ] K) ∘L (U₁ : K →L[ℂ] K))
    (p : MvPolynomial (Fin 2) ℂ) :
    ‖evalPair (U₁ : K →L[ℂ] K) (U₂ : K →L[ℂ] K) p‖ ≤
      ⨆ z : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖ := by
  have hcont : Continuous
      (fun z : Fin 2 → Circle ↦ ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖) :=
    ((continuous_mvPolynomial_eval p).comp
      (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i))).norm
  have hbdd : BddAbove (Set.range fun z : Fin 2 → Circle ↦
      ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖) := (isCompact_range hcont).bddAbove
  by_cases hsub : Subsingleton K
  · rw [show evalPair (U₁ : K →L[ℂ] K) (U₂ : K →L[ℂ] K) p = 0 from Subsingleton.elim _ _, norm_zero]
    exact le_ciSup_of_le hbdd (fun _ ↦ 1) (norm_nonneg _)
  rw [not_subsingleton_iff_nontrivial] at hsub
  let u₁ : K →L[ℂ] K := U₁; let u₂ : K →L[ℂ] K := U₂
  have hu₁ := linearIsometryEquiv_mem_unitary U₁; have hu₂ := linearIsometryEquiv_mem_unitary U₂
  let A₀ := StarAlgebra.adjoin ℂ ({u₁, u₂} : Set (K →L[ℂ] K))
  let S : StarSubalgebra ℂ (K →L[ℂ] K) := A₀.topologicalClosure
  let _ : IsMulCommutative A₀ := CStarAlgebra.isMulCommutative_adjoin_pair hcomm
    (isStarNormal_of_mem_unitary hu₁) (isStarNormal_of_mem_unitary hu₂)
  let _ : CStarAlgebra S :=
    StarSubalgebra.cstarAlgebra S (h_closed := A₀.isClosed_topologicalClosure)
  exact cstar_mvPolynomial_norm_le S S.subtype (fun _ _ ↦ rfl)
    ⟨u₁, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩
    ⟨u₂, StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ (by simp))⟩
    (Subtype.ext (Unitary.coe_star_mul_self ⟨u₁, hu₁⟩))
    (Subtype.ext (Unitary.coe_star_mul_self ⟨u₂, hu₂⟩)) p hbdd

/-- **Ando's bidisc polynomial inequality.** For commuting contractions `T₁, T₂` on `H` and
`p : MvPolynomial (Fin 2) ℂ`, `‖evalPair T₁ T₂ p‖` is bounded by the supremum over `Circle²`. -/
theorem ando_mvPolynomial_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) (p : MvPolynomial (Fin 2) ℂ) :
    ‖evalPair T₁ T₂ p‖ ≤
      ⨆ z : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) p‖ := by
  obtain ⟨U_space, _, _, _, I, U₁, U₂, hU_comm, hdil⟩ := ando_unitary_dilation T₁ T₂ hT₁ hT₂ hcomm
  let u₁ : U_space →L[ℂ] U_space := U₁; let u₂ : U_space →L[ℂ] U_space := U₂
  have hp_dil : (I.toContinuousLinearMap)† ∘L evalPair u₁ u₂ p ∘L I.toContinuousLinearMap =
      evalPair T₁ T₂ p := by
    ext x; simp only [evalPair_def, comp_apply, sum_apply, smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun α _ ↦ congr_arg (p.coeff α • ·) (congr($(hdil (α 0) (α 1)) x))
  have hI : ‖I.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun x ↦ by simp [I.norm_map]
  have hIadj : ‖(I.toContinuousLinearMap)†‖ ≤ 1 := by simpa [adjoint.norm_map] using hI
  rw [← hp_dil]
  exact ((opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
    (norm_nonneg _)).trans <| (mul_le_mul hIadj (mul_le_mul_of_nonneg_left hI (norm_nonneg _))
    (by positivity) zero_le_one).trans_eq (by ring)).trans <|
    unitary_mvPolynomial_norm_le U₁ U₂ hU_comm p

/-- **Ando's bidisc polynomial inequality (open bidisc `enorm` form).** -/
theorem ando_mvPolynomial_enorm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1)
    (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁) (p : MvPolynomial (Fin 2) ℂ) :
    ‖evalPair T₁ T₂ p‖ₑ ≤
      ⨆ z : Set.pi Set.univ (fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1),
        ‖MvPolynomial.eval (fun i ↦ z.val i) p‖ₑ := by
  let B := ⨆ z : Set.pi Set.univ (fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1),
    ‖MvPolynomial.eval (fun i ↦ z.val i) p‖ₑ
  change ‖evalPair T₁ T₂ p‖ₑ ≤ B
  by_cases htop : B = ⊤
  · rw [htop]; exact le_top
  have hcircle : ∀ w : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (w i : ℂ)) p‖ₑ ≤ B := fun w ↦ by
    have hcont : Continuous (fun r : ℝ ↦ MvPolynomial.eval (fun i ↦ (r : ℂ) * (w i : ℂ)) p) :=
      (continuous_mvPolynomial_eval p).comp
        (continuous_pi fun _ ↦ Complex.continuous_ofReal.mul continuous_const)
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
        rw [show ‖MvPolynomial.eval (fun i ↦ (w i : ℂ)) p‖ₑ =
            ‖MvPolynomial.eval (fun i ↦ ((1 : ℝ) : ℂ) * (w i : ℂ)) p‖ₑ by simp]
        exact ((continuous_eNorm.comp hcont).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact le_iSup (fun z : Set.pi Set.univ (fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) ↦
      ‖MvPolynomial.eval (fun i ↦ z.val i) p‖ₑ) ⟨fun i ↦ (r : ℂ) * (w i : ℂ), fun i _ ↦ by
        simp [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le, hr.2]⟩
  have hsup : (⨆ w : Fin 2 → Circle, ‖MvPolynomial.eval (fun i ↦ (w i : ℂ)) p‖) ≤ B.toReal :=
    ciSup_le fun w ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp (by simpa [ofReal_norm] using hcircle w)
  calc ‖evalPair T₁ T₂ p‖ₑ = ENNReal.ofReal ‖evalPair T₁ T₂ p‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal B.toReal :=
        ENNReal.ofReal_le_ofReal ((ando_mvPolynomial_norm_le T₁ T₂ hT₁ hT₂ hcomm p).trans hsup)
    _ = B := ENNReal.ofReal_toReal htop

private lemma double_pow_norm_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : H →L[ℂ] H} (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (c : ℕ × ℕ → ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (k : ℕ × ℕ) :
    ‖r ^ (k.1 + k.2) • (c k • ((T₁ ^ k.1) ∘L (T₂ ^ k.2)))‖ ≤ ‖c k‖ * r ^ (k.1 + k.2) := by
  have pow_le : ∀ (T : H →L[ℂ] H), ‖T‖ ≤ 1 → ∀ n : ℕ, ‖T ^ n‖ ≤ 1 := fun T hT n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact norm_id_le
    | succ _ ih => rw [pow_succ]; exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg T])
  have hpow : ‖(T₁ ^ k.1) ∘L (T₂ ^ k.2)‖ ≤ 1 := (opNorm_comp_le _ _).trans <| by
    nlinarith [pow_le T₁ hT₁ k.1, pow_le T₂ hT₂ k.2, norm_nonneg (T₁ ^ k.1), norm_nonneg (T₂ ^ k.2)]
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 _), norm_smul, mul_comm (r ^ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hr0 _) hpow) (norm_nonneg _)

private lemma tendsto_tsum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : ℕ → E} (hb : Summable b) :
    Tendsto (fun r : ℝ ↦ ∑' m : ℕ, r ^ m • b m) (𝓝[<] (1 : ℝ)) (𝓝 (∑' m : ℕ, b m)) := by
  let s : ℕ → E := fun n ↦ ∑ m ∈ Finset.range n, b m; let L : E := ∑' m : ℕ, b m
  have hs_tendsto : Tendsto s atTop (𝓝 L) := hb.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tendsto (ε / 4) (by positivity)
  let C : ℝ := ∑ m ∈ Finset.range N, ‖s (m + 1) - L‖
  let δ := min (1 / 2) ((ε / 2) / (C + 1))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨δ, lt_min (by norm_num) (by positivity), fun r hr1 hdr ↦ ?_⟩
  have hdr_sub : 1 - r < δ := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hdr)).2
  have hr0 : 0 < r := by linarith [min_le_left (1 / 2 : ℝ) ((ε / 2) / (C + 1))]
  have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have hAbel : ∀ n : ℕ, ∑ m ∈ Finset.range n, r ^ m • b m - L =
      (1 - r) • ∑ m ∈ Finset.range n, r ^ m • (s (m + 1) - L) + r ^ n • (s n - L) := fun n ↦ by
    induction n with
    | zero => simp [s]
    | succ k ih =>
      have hstep : r ^ k • (s k - L) + r ^ k • (s (k + 1) - s k) =
          (1 - r) • (r ^ k • (s (k + 1) - L)) + r ^ (k + 1) • (s (k + 1) - L) := by
        rw [smul_smul, sub_mul, one_mul, ← pow_succ', sub_smul, ← smul_add]
        simp only [sub_add_sub_cancel']; abel
      rw [Finset.sum_range_succ, add_sub_right_comm, ih, add_assoc,
        show b k = s (k + 1) - s k by simp [s, Finset.sum_range_succ], hstep,
        Finset.sum_range_succ, smul_add, add_assoc]
  have summ_of_bdd : ∀ {u : ℕ → E}, (∃ M, ∀ m, ‖u m‖ ≤ M) →
      Summable (fun m : ℕ ↦ r ^ m • u m) := fun ⟨M, hM⟩ ↦
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0.le hr1).mul_left M) fun m ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM m) (pow_nonneg hr0.le _)
  have hb_r : Summable (fun m : ℕ ↦ r ^ m • b m) := summ_of_bdd <| by
    obtain ⟨M, hM⟩ := (Nat.cofinite_eq_atTop ▸ hb.tendsto_cofinite_zero.norm).bddAbove_range
    exact ⟨M, fun m ↦ hM ⟨m, rfl⟩⟩
  have hs_r : Summable (fun m : ℕ ↦ r ^ m • (s (m + 1) - L)) := summ_of_bdd <| by
    obtain ⟨M, hM⟩ := ((hs_tendsto.sub_const L).norm.comp (tendsto_add_atTop_nat 1)).bddAbove_range
    exact ⟨M, fun m ↦ hM ⟨m, rfl⟩⟩
  have htsum_eq : ∑' m : ℕ, r ^ m • b m - L = (1 - r) • ∑' m : ℕ, r ^ m • (s (m + 1) - L) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ r ^ n • (s n - L)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _)] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul
            (tendsto_iff_norm_sub_tendsto_zero.mp hs_tendsto)
    exact tendsto_nhds_unique ((hb_r.hasSum.tendsto_sum_nat.sub_const L).congr (hAbel ·))
      (by simpa using (((hs_r.hasSum.tendsto_sum_nat).const_smul (1 - r)).add hpow0))
  have hhead : ‖(1 - r) • ∑ m ∈ Finset.range N, r ^ m • (s (m + 1) - L)‖ ≤ (1 - r) * C := by
    rw [norm_smul, Real.norm_of_nonneg h1r0]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr1.le)) h1r0
  have htail : ‖(1 - r) • ∑' m : ℕ, r ^ (m + N) • (s (m + N + 1) - L)‖ ≤ ε / 4 := by
    rw [norm_smul, Real.norm_of_nonneg h1r0]
    have hnorm : ∀ m : ℕ, ‖r ^ (m + N) • (s (m + N + 1) - L)‖ ≤ r ^ m * (ε / 4) := fun m ↦ by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _), ← dist_eq_norm]
      exact mul_le_mul (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_add_right m N))
        (hN (m + N + 1) (by omega)).le dist_nonneg (pow_nonneg hr0.le _)
    have hsum_norm : Summable (fun m : ℕ ↦ ‖r ^ (m + N) • (s (m + N + 1) - L)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
        ((summable_geometric_of_lt_one hr0.le hr1).mul_right _)
    calc (1 - r) * ‖∑' m : ℕ, r ^ (m + N) • (s (m + N + 1) - L)‖
        ≤ (1 - r) * ∑' m : ℕ, r ^ m * (ε / 4) := mul_le_mul_of_nonneg_left
            ((norm_tsum_le_tsum_norm hsum_norm).trans <| Summable.tsum_le_tsum hnorm
              hsum_norm ((summable_geometric_of_lt_one hr0.le hr1).mul_right _)) h1r0
      _ = ε / 4 := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1, ← mul_assoc,
            mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_lt hr1).symm), one_mul]
  have h1rC : (1 - r) * C < ε / 2 := (mul_le_mul_of_nonneg_left (by linarith) h1r0).trans_lt <|
    (mul_lt_mul_of_pos_right hdr_sub (by positivity)).trans_le <|
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (div_mul_cancel₀ _ (by positivity))
  rw [dist_eq_norm, htsum_eq, ← hs_r.sum_add_tsum_nat_add N, smul_add]
  linarith [norm_add_le ((1 - r) • ∑ m ∈ Finset.range N, r ^ m • (s (m + 1) - L))
    ((1 - r) • ∑' m : ℕ, r ^ (m + N) • (s (m + N + 1) - L))]

private lemma square_partial_sum_tendsto {E : Type*} [NormedAddCommGroup E]
    {g : ℕ × ℕ → E} (hg : Summable g) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N ×ˢ Finset.range N, g k) atTop (𝓝 (∑' k : ℕ × ℕ, g k)) :=
  hg.hasSum.comp <| Filter.tendsto_atTop_atTop.mpr fun S ↦ by
    classical
    refine ⟨S.sup (fun k ↦ max k.1 k.2) + 1, fun n hn k hk ↦ Finset.mem_product.mpr ?_⟩
    have hle := Finset.le_sup (f := fun k : ℕ × ℕ ↦ max k.1 k.2) hk
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

/-- **Ando's double power series inequality.** Let `c : ℕ × ℕ → ℂ` be a double power series
bounded by `M : ℝ≥0` on the open unit bidisc. For commuting contractions `T₁, T₂` on `H` such
that `∑' k : ℕ × ℕ, c k • (T₁ ^ k.1 ∘L T₂ ^ k.2)` converges, its operator norm is at most `M`. -/
theorem ando_doublePowerSeries_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℕ × ℕ → ℂ)
    (hc_summable : ∀ r ∈ Set.Ioo (0 : ℝ) 1, Summable (fun k : ℕ × ℕ ↦ ‖c k‖ * r ^ (k.1 + k.2)))
    (M : NNReal)
    (hc_bound : ∀ z₁ z₂ : ℂ, ‖z₁‖ < 1 → ‖z₂‖ < 1 →
      ‖∑' k : ℕ × ℕ, c k * z₁ ^ k.1 * z₂ ^ k.2‖ ≤ M)
    (T₁ T₂ : H →L[ℂ] H) (hT₁ : ‖T₁‖ ≤ 1) (hT₂ : ‖T₂‖ ≤ 1) (hcomm : T₁ ∘L T₂ = T₂ ∘L T₁)
    (hT_summable : Summable (fun k : ℕ × ℕ ↦ c k • ((T₁ ^ k.1) ∘L (T₂ ^ k.2)))) :
    ‖∑' k : ℕ × ℕ, c k • ((T₁ ^ k.1) ∘L (T₂ ^ k.2))‖ ≤ M := by
  let a : ℕ × ℕ → (H →L[ℂ] H) := fun k ↦ c k • ((T₁ ^ k.1) ∘L (T₂ ^ k.2))
  let SN : ℕ → Finset (ℕ × ℕ) := fun N ↦ Finset.range N ×ˢ Finset.range N
  have hr_bound : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖∑' k : ℕ × ℕ, (r : ℝ) ^ (k.1 + k.2) • a k‖ ≤ M := fun r hr ↦ by
    let ar : ℕ × ℕ → (H →L[ℂ] H) := fun k ↦ (r : ℝ) ^ (k.1 + k.2) • a k
    have har_sum : Summable ar :=
      Summable.of_norm_bounded (hc_summable r hr) (double_pow_norm_bound hT₁ hT₂ c hr.1.le)
    have hpoly : ∀ N : ℕ, ‖∑ k ∈ SN N, ar k‖ ≤
        (M : ℝ) + ((∑' k : ℕ × ℕ, ‖c k‖ * r ^ (k.1 + k.2)) -
          ∑ k ∈ SN N, ‖c k‖ * r ^ (k.1 + k.2)) := fun N ↦ by
      let idx : ℕ × ℕ → (Fin 2 →₀ ℕ) := fun k ↦
        k.1 • Finsupp.single (0 : Fin 2) 1 + k.2 • Finsupp.single (1 : Fin 2) 1
      let p : MvPolynomial (Fin 2) ℂ := ∑ k ∈ SN N,
        MvPolynomial.monomial (idx k) (c k * (r : ℂ) ^ (k.1 + k.2))
      have hp_eval : evalPair T₁ T₂ p = ∑ k ∈ SN N, ar k := by
        rw [evalPair_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [evalPair_monomial, mul_comm (c k), ← smul_smul, ← Complex.ofReal_pow]
        simp only [idx, ar, a, add_apply, smul_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
        exact Complex.coe_smul (r ^ (k.1 + k.2)) (a k)
      rw [← hp_eval]
      refine (ando_mvPolynomial_norm_le T₁ T₂ hT₁ hT₂ hcomm p).trans (ciSup_le fun w ↦ ?_)
      let fw : ℕ × ℕ → ℂ := fun k ↦
        c k * ((r : ℂ) * (w 0 : ℂ)) ^ k.1 * ((r : ℂ) * (w 1 : ℂ)) ^ k.2
      have hfw_norm : ∀ k, ‖fw k‖ = ‖c k‖ * r ^ (k.1 + k.2) := fun k ↦ by
        simp [fw, Real.norm_of_nonneg hr.1.le, pow_add, mul_assoc]
      have hfw_sum : Summable fw :=
        Summable.of_norm_bounded (hc_summable r hr) (fun k ↦ le_of_eq (hfw_norm k))
      have htail : ‖(∑' k, fw k) - ∑ k ∈ SN N, fw k‖ ≤
          (∑' k : ℕ × ℕ, ‖c k‖ * r ^ (k.1 + k.2)) - ∑ k ∈ SN N, ‖c k‖ * r ^ (k.1 + k.2) := by
        rw [(hfw_sum.sum_add_tsum_compl (s := SN N)).symm, add_sub_cancel_left]
        refine (norm_tsum_le_tsum_norm (hfw_sum.subtype _).norm).trans_eq ?_
        rw [((hc_summable r hr).sum_add_tsum_compl (s := SN N)).symm, add_sub_cancel_left]
        exact tsum_congr fun k ↦ hfw_norm k.val
      have hball : ‖∑' k, fw k‖ ≤ M := hc_bound ((r : ℂ) * w 0) ((r : ℂ) * w 1)
        (by simp [Real.norm_of_nonneg hr.1.le, hr.2])
        (by simp [Real.norm_of_nonneg hr.1.le, hr.2])
      rw [show MvPolynomial.eval (fun i ↦ (w i : ℂ)) p = ∑ k ∈ SN N, fw k by
        simp only [p, map_sum, MvPolynomial.eval_monomial]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hprod : (idx k).prod (fun n e ↦ (w n : ℂ) ^ e) =
            (w 0 : ℂ) ^ k.1 * (w 1 : ℂ) ^ k.2 := by
          rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _)]
          · simp [Fin.prod_univ_two, idx]
          · intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
        rw [hprod]; simp only [fw, mul_pow, pow_add]; ring]
      calc ‖∑ k ∈ SN N, fw k‖ = ‖(∑' k, fw k) - ((∑' k, fw k) - ∑ k ∈ SN N, fw k)‖ := by ring_nf
        _ ≤ ‖∑' k, fw k‖ + ‖(∑' k, fw k) - ∑ k ∈ SN N, fw k‖ := norm_sub_le _ _
        _ ≤ M + ((∑' k, ‖c k‖ * r ^ (k.1 + k.2)) - ∑ k ∈ SN N, ‖c k‖ * r ^ (k.1 + k.2)) :=
            add_le_add hball htail
    have hlim_rhs : Tendsto (fun N ↦ (M : ℝ) + ((∑' k : ℕ × ℕ, ‖c k‖ * r ^ (k.1 + k.2)) -
        ∑ k ∈ SN N, ‖c k‖ * r ^ (k.1 + k.2))) atTop (𝓝 (M : ℝ)) := by
      simpa [SN, sub_self, add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (M : ℝ))
        atTop (𝓝 (M : ℝ))).add ((tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ ∑' k : ℕ × ℕ, ‖c k‖ * r ^ (k.1 + k.2)) atTop _).sub
          (square_partial_sum_tendsto (hc_summable r hr)))
    exact le_of_tendsto_of_tendsto (square_partial_sum_tendsto har_sum).norm
      hlim_rhs (Filter.Eventually.of_forall hpoly)
  let deg : ℕ × ℕ → ℕ := fun k ↦ k.1 + k.2
  let _ : ∀ m, Fintype {k : ℕ × ℕ // deg k = m} := fun m ↦
    Fintype.ofInjective (fun k : {k : ℕ × ℕ // deg k = m} ↦
        (⟨k.val.1, by have := k.property; dsimp [deg] at *; omega⟩ : Fin (m + 1)))
      fun k₁ k₂ h ↦ Subtype.ext (Prod.ext (Fin.mk.inj h)
        (by have h1 := Fin.mk.inj h; have := k₁.property; have :=
            k₂.property; dsimp [deg] at *; omega))
  let b : ℕ → (H →L[ℂ] H) := fun m ↦ ∑ k : {k : ℕ × ℕ // deg k = m}, a k.val
  let e : (Σ m : ℕ, {k : ℕ × ℕ // deg k = m}) ≃ ℕ × ℕ := Equiv.sigmaFiberEquiv deg
  have hfib : ∀ (g : ℕ × ℕ → (H →L[ℂ] H)), Summable g →
      ∑' m : ℕ, (∑ k : {k : ℕ × ℕ // deg k = m}, g k.val) = ∑' k, g k := fun g hg ↦ by
    have hsig : Summable (fun p : Σ m : ℕ, {k : ℕ × ℕ // deg k = m} ↦ g (e p)) :=
      e.summable_iff.mpr hg
    rw [← e.tsum_eq g, hsig.tsum_sigma' fun m ↦ hsig.sigma_factor m]
    exact tsum_congr fun m ↦ by rw [tsum_fintype]; rfl
  have hlim : Tendsto (fun r : ℝ ↦ ∑' k : ℕ × ℕ, (r : ℝ) ^ (k.1 + k.2) • a k)
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' k : ℕ × ℕ, a k)) := by
    rw [← hfib a hT_summable]
    refine (tendsto_tsum_pow_smul (by
      simpa [b, e, tsum_fintype] using (e.summable_iff.mpr hT_summable).sigma)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    have har : Summable (fun k : ℕ × ℕ ↦ (r : ℝ) ^ (k.1 + k.2) • a k) :=
      Summable.of_norm_bounded (hc_summable r hr) (double_pow_norm_bound hT₁ hT₂ c hr.1.le)
    rw [← hfib _ har]; refine tsum_congr fun m ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show k.val.1 + k.val.2 = m from k.property]
  exact le_of_tendsto hlim.norm
    (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr; exact hr_bound r hr)

end AndoBidiscInequality

section NonVacuityWitnesses

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for commuting unitary extension. -/
theorem exists_commuting_unitary_extension_witness :
    ∃ (U_space : Type) (_ : NormedAddCommGroup U_space) (_ : InnerProductSpace ℂ U_space)
      (_ : CompleteSpace U_space) (ι : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] U_space)
      (U₁ U₂ : U_space ≃ₗᵢ[ℂ] U_space),
      (U₁ : U_space →L[ℂ] U_space) ∘L (U₂ : U_space →L[ℂ] U_space) =
        (U₂ : U_space →L[ℂ] U_space) ∘L (U₁ : U_space →L[ℂ] U_space) ∧
      (ι.toContinuousLinearMap)† ∘L
        (((U₁ : U_space →L[ℂ] U_space) ^ 2) ∘L ((U₂ : U_space →L[ℂ] U_space) ^ 3)) ∘L
          ι.toContinuousLinearMap =
        ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2) ∘L
          (((-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ^ 3) := by
  obtain ⟨U_space, i₁, i₂, i₃, ι, U₁, U₂, hcomm, _, _, hdil⟩ :=
    exists_commuting_unitary_extension
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (-1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) isometry_id
      (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm, neg_add_eq_sub, norm_sub_rev])
      (by ext x; simp)
  exact ⟨U_space, i₁, i₂, i₃, ι, U₁, U₂, hcomm, hdil 2 3⟩

/-- Concrete witness on `EuclideanSpace ℂ (Fin 2)` for Ando's bidisc polynomial inequality. -/
theorem ando_mvPolynomial_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let T₁ : H →L[ℂ] H := ((1 / 2 : ℂ) • (1 : H →L[ℂ] H))
    let T₂ : H →L[ℂ] H := ((1 / 3 : ℂ) • (1 : H →L[ℂ] H))
    ‖evalPair T₁ T₂ (MvPolynomial.X 0 + MvPolynomial.X 1)‖ ≤
      ⨆ z : Fin 2 → Circle,
        ‖MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.X 0 + MvPolynomial.X 1)‖ := by
  intro H T₁ T₂
  have hc : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ x : H, ‖((r : ℂ) • (1 : H →L[ℂ] H)) x‖ ≤ 1 * ‖x‖ :=
    fun r hr0 hr1 x ↦ by
      simp only [smul_apply, one_apply_eq_self, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr0, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg x) hr1
  exact ando_mvPolynomial_norm_le T₁ T₂
    (opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [T₁] using hc (1 / 2) (by norm_num) (by norm_num) x)
    (opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [T₂] using hc (1 / 3) (by norm_num) (by norm_num) x)
    (by ext x; simp [T₁, T₂, smul_smul, mul_comm]) _

end NonVacuityWitnesses

end OperatorDilation
