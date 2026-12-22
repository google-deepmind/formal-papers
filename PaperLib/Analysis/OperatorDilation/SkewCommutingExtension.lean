/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Data.Finsupp.BigOperators

/-!
# Skew-Commuting Unitary Extensions and Coextensions

This module generalizes Itô's simultaneous commuting unitary extension theorem to skew-commuting
(`q`-commuting) families of bounded operators and isometries on an arbitrary complex Hilbert space
`H : Type u` (Dey, *Colloq. Math.* 107 (2007), 141–165; Keshari–Mallick, *Proc. Amer. Math. Soc.*
147 (2019), 655–669).

## Main declarations

* `OperatorDilation.IsSkewSystem`: predicate for a unimodular Hermitian-symmetric scalar matrix
  `q : ι → ι → ℂ` with unit diagonal.
* `OperatorDilation.exists_unitary_extension_with_skewCommuting_family`: simultaneous unitary
  extension of an isometry alongside a family `T i` satisfying `T i ∘L V = q i • (V ∘L T i)`.
* `OperatorDilation.exists_skewCommuting_unitary_extension_fin`: simultaneous `q`-commuting
  unitary extension of `n` `q`-commuting isometries.
* `OperatorDilation.exists_skewCommuting_unitary_extension_fintype`: finite-index version of
  `exists_skewCommuting_unitary_extension_fin`.
* `OperatorDilation.exists_skewCommuting_unitary_coextension_fintype`: simultaneous `q`-commuting
  unitary coextension of finite families of `q`-commuting coisometries.
* `OperatorDilation.exists_skewCommuting_unitary_extension_witness`: concrete anti-commuting
  (`q 0 1 = -1`) Pauli witness on `EuclideanSpace ℂ (Fin 2)`.

## References

* Sibaprasad Barik, Bappa Bisai, *A generalization of Ando's dilation, and isometric dilations
  for a class of tuples of $q$-commuting contractions*, arXiv:2210.10617 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

namespace OperatorDilation

universe u v

section SkewSystem

/-- A matrix of scalars `q : ι → ι → ℂ` is a **skew-commutation system** if every entry has
modulus `1`, every diagonal entry equals `1`, and `q i j = starRingEnd ℂ (q j i)` for all
`i, j : ι`. -/
def IsSkewSystem {ι : Type*} (q : ι → ι → ℂ) : Prop :=
  (∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i)

/-- Definitional unfolding of `OperatorDilation.IsSkewSystem`. -/
theorem isSkewSystem_def {ι : Type*} (q : ι → ι → ℂ) :
    IsSkewSystem q =
      ((∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i)) := by
  rfl

/-- Characterization of `OperatorDilation.IsSkewSystem`. -/
@[simp, grind =]
theorem isSkewSystem_iff {ι : Type*} (q : ι → ι → ℂ) :
    IsSkewSystem q ↔
      (∀ i j, ‖q i j‖ = 1) ∧ (∀ i, q i i = 1) ∧ ∀ i j, q i j = starRingEnd ℂ (q j i) := by
  rfl

/-- Every entry of a skew-commutation system has modulus `1`. -/
theorem IsSkewSystem.norm_eq_one {ι : Type*} {q : ι → ι → ℂ} (hq : IsSkewSystem q) (i j : ι) :
    ‖q i j‖ = 1 :=
  hq.1 i j

/-- Every diagonal entry of a skew-commutation system equals `1`. -/
theorem IsSkewSystem.diag {ι : Type*} {q : ι → ι → ℂ} (hq : IsSkewSystem q) (i : ι) :
    q i i = 1 :=
  hq.2.1 i

/-- Off-diagonal entries of a skew-commutation system satisfy `q i j = starRingEnd ℂ (q j i)`. -/
theorem IsSkewSystem.symm_conj {ι : Type*} {q : ι → ι → ℂ} (hq : IsSkewSystem q) (i j : ι) :
    q i j = starRingEnd ℂ (q j i) :=
  hq.2.2 i j

end SkewSystem

section SkewShiftExtension

private lemma mul_conj_eq_one_of_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ζ * starRingEnd ℂ ζ = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num

private lemma conj_mul_eq_one_of_norm {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    starRingEnd ℂ ζ * ζ = 1 := by
  rw [mul_comm]; exact mul_conj_eq_one_of_norm hζ

private lemma isometry_pow {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) (n : ℕ) : Isometry (V ^ n) :=
  Nat.rec (by rw [pow_zero]; exact isometry_id) (fun _ ih ↦ by rw [pow_succ]; exact ih.comp hV) n

private lemma clm_inner_map_map {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {T : K →L[ℂ] K} (hT : Isometry T) (x y : K) : ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩ : K →ₗᵢ[ℂ] K).inner_map_map x y

private lemma pow_skew_of_skew {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {A V : K →L[ℂ] K} {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hAV : A ∘L V = ζ • (V ∘L A)) (k : ℕ) :
    (V ^ k) ∘L A = (starRingEnd ℂ ζ) ^ k • (A ∘L (V ^ k)) := by
  have hVA : V ∘L A = starRingEnd ℂ ζ • (A ∘L V) := by
    rw [hAV, smul_smul, conj_mul_eq_one_of_norm hζ, one_smul]
  induction k with
  | zero => simp only [pow_zero, one_smul]; ext x; simp
  | succ k ih =>
    calc (V ^ (k + 1)) ∘L A = ((V ^ k) ∘L V) ∘L A := by rw [pow_succ, mul_def]
      _ = (V ^ k) ∘L (V ∘L A) := by rw [comp_assoc]
      _ = (starRingEnd ℂ ζ) • (((V ^ k) ∘L A) ∘L V) := by
          rw [hVA, comp_smul, ← comp_assoc]
      _ = ((starRingEnd ℂ ζ) ^ (k + 1)) • (A ∘L (V ^ (k + 1))) := by
          rw [ih, smul_comp, smul_smul, pow_succ', comp_assoc, pow_succ, mul_def]

private lemma isometry_pow_inner_shift {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {V : K →L[ℂ] K} (hV : Isometry V) {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N) (x y : K) :
    ⟪(V ^ (N - n)) x, (V ^ (N - m)) y⟫_ℂ = ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  rw [show N - n = (N - max n m) + (max n m - n) by omega,
    show N - m = (N - max n m) + (max n m - m) by omega,
    pow_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp]
  exact clm_inner_map_map (isometry_pow hV (N - max n m)) _ _

private noncomputable def skewShiftInner {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (f g : ℕ →₀ K) : ℂ :=
  ∑ n ∈ f.support, ∑ m ∈ g.support,
    ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ

private lemma skewShiftInner_eq_sum {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (f g : ℕ →₀ K) (s t : Finset ℕ) (hs : f.support ⊆ s) (ht : g.support ⊆ t) :
    skewShiftInner V f g =
      ∑ n ∈ s, ∑ m ∈ t, ⟪(V ^ (max n m - n)) (f n), (V ^ (max n m - m)) (g m)⟫_ℂ := by
  dsimp only [skewShiftInner]
  rw [Finset.sum_subset hs fun n _ hn ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Finsupp.notMem_support_iff.mp hn]]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subset ht fun _ _ hm ↦ by
    simp [Finsupp.notMem_support_iff.mp hm]

private structure SkewShiftPre {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u where
  ofFinsupp :: toFinsupp : ℕ →₀ K

private noncomputable def skewShiftPreEquiv {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : SkewShiftPre V hV ≃ (ℕ →₀ K) :=
  ⟨SkewShiftPre.toFinsupp, SkewShiftPre.ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable instance instAddCommGroupSkewShiftPre {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    AddCommGroup (SkewShiftPre V hV) :=
  (skewShiftPreEquiv V hV).addCommGroup

private noncomputable instance instModuleSkewShiftPre {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    Module ℂ (SkewShiftPre V hV) where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul f := congr_arg SkewShiftPre.ofFinsupp (one_smul ℂ f.toFinsupp)
  mul_smul c₁ c₂ f := congr_arg SkewShiftPre.ofFinsupp (mul_smul c₁ c₂ f.toFinsupp)
  smul_zero c := congr_arg SkewShiftPre.ofFinsupp (smul_zero c)
  smul_add c f g := congr_arg SkewShiftPre.ofFinsupp (smul_add c f.toFinsupp g.toFinsupp)
  add_smul c₁ c₂ f := congr_arg SkewShiftPre.ofFinsupp (add_smul c₁ c₂ f.toFinsupp)
  zero_smul f := congr_arg SkewShiftPre.ofFinsupp (zero_smul ℂ f.toFinsupp)

private lemma skewShiftInner_self_eq_norm_sq {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {V : K →L[ℂ] K} (hV : Isometry V) (f : ℕ →₀ K)
    (s : Finset ℕ) (hs : f.support ⊆ s) (N : ℕ) (hN : ∀ n ∈ s, n ≤ N) :
    skewShiftInner V f f =
      ⟪∑ n ∈ s, (V ^ (N - n)) (f n), ∑ m ∈ s, (V ^ (N - m)) (f m)⟫_ℂ := by
  rw [skewShiftInner_eq_sum V f f s s hs hs, sum_inner]
  refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [inner_sum]
  exact Finset.sum_congr rfl fun m hm ↦
    (isometry_pow_inner_shift hV (hN n hn) (hN m hm) _ _).symm

@[instance_reducible]
private noncomputable def skewShiftCore {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    PreInnerProductSpace.Core ℂ (SkewShiftPre V hV) where
  inner f g := skewShiftInner V f.toFinsupp g.toFinsupp
  conj_inner_symm f g := by
    dsimp only [skewShiftInner]; rw [map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ (map_sum _ _ _).trans
      (Finset.sum_congr rfl fun n _ ↦ by rw [inner_conj_symm, max_comm])
  re_inner_nonneg f := by
    rw [skewShiftInner_self_eq_norm_sq hV f.toFinsupp f.toFinsupp.support Finset.Subset.rfl
      (f.toFinsupp.support.sup id) (fun _ hn ↦ Finset.le_sup (f := id) hn),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact sq_nonneg _
  add_left f₁ f₂ g := by
    classical
    change skewShiftInner V (f₁.toFinsupp + f₂.toFinsupp) g.toFinsupp =
      skewShiftInner V f₁.toFinsupp g.toFinsupp + skewShiftInner V f₂.toFinsupp g.toFinsupp
    rw [skewShiftInner_eq_sum V _ _ (f₁.toFinsupp.support ∪ f₂.toFinsupp.support)
        g.toFinsupp.support Finsupp.support_add Finset.Subset.rfl,
      skewShiftInner_eq_sum V f₁.toFinsupp _ _ _ Finset.subset_union_left Finset.Subset.rfl,
      skewShiftInner_eq_sum V f₂.toFinsupp _ _ _ Finset.subset_union_right Finset.Subset.rfl,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib.symm.trans
      (Finset.sum_congr rfl fun _ _ ↦ by rw [add_apply, map_add, inner_add_left])).symm
  smul_left f g c := by
    change skewShiftInner V (c • f.toFinsupp) g.toFinsupp =
      starRingEnd ℂ c * skewShiftInner V f.toFinsupp g.toFinsupp
    rw [skewShiftInner_eq_sum V (c • f.toFinsupp) g.toFinsupp f.toFinsupp.support
      g.toFinsupp.support Finsupp.support_smul Finset.Subset.rfl]
    dsimp only [skewShiftInner]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, map_smul, inner_smul_left]

private noncomputable instance instSeminormedAddCommGroupSkewShiftPre {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    SeminormedAddCommGroup (SkewShiftPre V hV) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := skewShiftCore V hV)

private noncomputable instance instInnerProductSpaceSkewShiftPre {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    InnerProductSpace ℂ (SkewShiftPre V hV) :=
  InnerProductSpace.ofCore (skewShiftCore V hV)

private abbrev SkewShiftSpace {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) : Type u :=
  UniformSpace.Completion (SkewShiftPre V hV)

private lemma skewShiftPre_inner_single {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (n m : ℕ) (x y : K) :
    ⟪SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x),
     SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single m y)⟫_ℂ =
      ⟪(V ^ (max n m - n)) x, (V ^ (max n m - m)) y⟫_ℂ := by
  change skewShiftInner V (Finsupp.single n x) (Finsupp.single m y) = _
  rw [skewShiftInner_eq_sum V _ _ {n} {m} Finsupp.support_single_subset
    Finsupp.support_single_subset, Finset.sum_singleton, Finset.sum_singleton,
    Finsupp.single_eq_same, Finsupp.single_eq_same]

private lemma skewShiftPre_norm_eq {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (f : SkewShiftPre V hV) (s : Finset ℕ)
    (hs : f.toFinsupp.support ⊆ s) (N : ℕ) (hN : ∀ n ∈ s, n ≤ N) :
    ‖f‖ = ‖∑ n ∈ s, (V ^ (N - n)) (f.toFinsupp n)‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (SkewShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K]
    congr 1; exact skewShiftInner_self_eq_norm_sq hV f.toFinsupp s hs N hN

private noncomputable def skewShiftSingleLinear {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗ[ℂ] SkewShiftPre V hV where
  toFun x := SkewShiftPre.ofFinsupp (Finsupp.single 0 x)
  map_add' x y := congr_arg SkewShiftPre.ofFinsupp (Finsupp.single_add 0 x y)
  map_smul' c x := congr_arg SkewShiftPre.ofFinsupp (Finsupp.smul_single c 0 x).symm

private noncomputable def skewShiftEmbed {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) : K →ₗᵢ[ℂ] SkewShiftSpace V hV where
  toLinearMap :=
    (UniformSpace.Completion.toComplL (S := ℂ) (α := SkewShiftPre V hV)).toLinearMap.comp
      (skewShiftSingleLinear V hV)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖((SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) :
      SkewShiftSpace V hV)‖ ^ 2 = ‖x‖ ^ 2
    rw [UniformSpace.Completion.norm_coe,
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (SkewShiftPre V hV),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ K, skewShiftPre_inner_single]; simp

private lemma skewShiftSingle_shift {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (n : ℕ) (x : K) :
    ((SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x)) : SkewShiftSpace V hV) =
      ((SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))) :
        SkewShiftSpace V hV) := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, ← sq_eq_zero_iff (a := ‖_‖),
    @InnerProductSpace.norm_sq_eq_re_inner ℂ (SkewShiftPre V hV)]
  have hzero : ⟪SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x)),
      SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single n x) -
      SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x))⟫_ℂ = 0 := by
    simp only [inner_sub_left, inner_sub_right, skewShiftPre_inner_single,
      show max n n - n = 0 by omega, show max (n + 1) (n + 1) - (n + 1) = 0 by omega,
      show max n (n + 1) - n = 1 by omega, show max n (n + 1) - (n + 1) = 0 by omega,
      show max (n + 1) n - (n + 1) = 0 by omega, show max (n + 1) n - n = 1 by omega,
      pow_zero, pow_one, one_apply_eq_self, clm_inner_map_map hV]; ring
  rw [hzero, map_zero]

private noncomputable def skewMapFinsupp {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ζ : ℂ) (A : K →L[ℂ] K) (g : ℕ →₀ K) : ℕ →₀ K := by
  classical
  exact Finsupp.onFinset g.support (fun n ↦ (starRingEnd ℂ ζ) ^ n • A (g n)) fun n hn ↦
    Finsupp.mem_support_iff.mpr fun hg0 ↦ hn (by rw [hg0, map_zero, smul_zero])

private lemma skewMapFinsupp_apply {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ζ : ℂ) (A : K →L[ℂ] K) (g : ℕ →₀ K) (n : ℕ) :
    skewMapFinsupp ζ A g n = (starRingEnd ℂ ζ) ^ n • A (g n) := by
  classical
  exact Finsupp.onFinset_apply

private noncomputable def skewShiftMapRange {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (A : K →L[ℂ] K) :
    SkewShiftPre V hV →ₗ[ℂ] SkewShiftPre V hV where
  toFun f := SkewShiftPre.ofFinsupp (skewMapFinsupp ζ A f.toFinsupp)
  map_add' f₁ f₂ := congr_arg SkewShiftPre.ofFinsupp <| Finsupp.ext fun n ↦ by
    change skewMapFinsupp ζ A (f₁.toFinsupp + f₂.toFinsupp) n =
      skewMapFinsupp ζ A f₁.toFinsupp n + skewMapFinsupp ζ A f₂.toFinsupp n
    simp only [skewMapFinsupp_apply, add_apply, map_add, smul_add]
  map_smul' c f := congr_arg SkewShiftPre.ofFinsupp <| Finsupp.ext fun n ↦ by
    change skewMapFinsupp ζ A (c • f.toFinsupp) n = c • skewMapFinsupp ζ A f.toFinsupp n
    simp only [skewMapFinsupp_apply, smul_apply, map_smul]; rw [smul_comm]

private lemma skewShiftMapRange_norm_eq {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) (f : SkewShiftPre V hV) :
    ‖skewShiftMapRange V hV ζ A f‖ =
      ‖A (∑ n ∈ f.toFinsupp.support, (V ^ (f.toFinsupp.support.sup id - n)) (f.toFinsupp n))‖ := by
  classical
  let s := f.toFinsupp.support
  let N := s.sup id
  have hsupp : (skewShiftMapRange V hV ζ A f).toFinsupp.support ⊆ s := by
    intro n hn
    rw [Finsupp.mem_support_iff] at hn ⊢
    intro hfn; apply hn
    change skewMapFinsupp ζ A f.toFinsupp n = 0
    rw [skewMapFinsupp_apply, hfn, map_zero, smul_zero]
  rw [skewShiftPre_norm_eq V hV (skewShiftMapRange V hV ζ A f) s hsupp N
    (fun _ ↦ Finset.le_sup (f := id))]
  have hsum : ∑ n ∈ s, (V ^ (N - n)) ((skewShiftMapRange V hV ζ A f).toFinsupp n) =
      (starRingEnd ℂ ζ) ^ N • A (∑ n ∈ s, (V ^ (N - n)) (f.toFinsupp n)) := by
    rw [map_sum A, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    change (V ^ (N - n)) (skewMapFinsupp ζ A f.toFinsupp n) = _
    rw [skewMapFinsupp_apply, map_smul]
    have hpow : (V ^ (N - n)) (A (f.toFinsupp n)) =
        (starRingEnd ℂ ζ) ^ (N - n) • A ((V ^ (N - n)) (f.toFinsupp n)) :=
      DFunLike.congr_fun (pow_skew_of_skew hζ hAV (N - n)) (f.toFinsupp n)
    have hadd : n + (N - n) = N := by
      have hle : n ≤ N := Finset.le_sup (f := id) hn
      omega
    rw [hpow, smul_smul, ← pow_add, hadd]
  rw [hsum, norm_smul, norm_pow, Complex.norm_conj, hζ, one_pow, one_mul]

private lemma skewShiftMapRange_norm_le {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) (f : SkewShiftPre V hV) :
    ‖skewShiftMapRange V hV ζ A f‖ ≤ ‖A‖ * ‖f‖ := by
  rw [skewShiftMapRange_norm_eq V hV ζ hζ A hAV f,
    skewShiftPre_norm_eq V hV f f.toFinsupp.support Finset.Subset.rfl
      (f.toFinsupp.support.sup id) (fun _ ↦ Finset.le_sup (f := id))]
  exact A.le_opNorm _

private noncomputable def skewShiftLift {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (A : K →L[ℂ] K) (hAV : A ∘L V = ζ • (V ∘L A)) :
    SkewShiftSpace V hV →L[ℂ] SkewShiftSpace V hV :=
  ((skewShiftMapRange V hV ζ A).mkContinuous ‖A‖
    (skewShiftMapRange_norm_le V hV ζ hζ A hAV)).completion

private lemma skewShiftLift_apply_coe {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) (f : SkewShiftPre V hV) :
    skewShiftLift V hV ζ hζ A hAV (f : SkewShiftSpace V hV) =
      ((skewShiftMapRange V hV ζ A f) : SkewShiftSpace V hV) :=
  ContinuousLinearMap.completion_apply_coe _ f

private lemma norm_skewShiftLift_le {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) :
    ‖skewShiftLift V hV ζ hζ A hAV‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A) fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_le (continuous_norm.comp (skewShiftLift V hV ζ hζ A hAV).continuous)
      (continuous_const.mul continuous_norm)) fun f ↦ by
    rw [skewShiftLift_apply_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact skewShiftMapRange_norm_le V hV ζ hζ A hAV f

private lemma skewShiftLift_isometry {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) (hA : Isometry A) :
    Isometry (skewShiftLift V hV ζ hζ A hAV) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (skewShiftLift V hV ζ hζ A hAV).continuous.norm continuous_norm) fun f ↦ ?_
  rw [skewShiftLift_apply_coe, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe, skewShiftMapRange_norm_eq V hV ζ hζ A hAV f,
    hA.norm_map_of_map_zero (map_zero A), skewShiftPre_norm_eq V hV f f.toFinsupp.support
      Finset.Subset.rfl (f.toFinsupp.support.sup id) (fun _ ↦ Finset.le_sup (f := id))]

private lemma skewShiftLift_comp {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (ζ₁ ζ₂ : ℂ) (hζ₁ : ‖ζ₁‖ = 1) (hζ₂ : ‖ζ₂‖ = 1)
    (A B : K →L[ℂ] K) (hAV : A ∘L V = ζ₁ • (V ∘L A)) (hBV : B ∘L V = ζ₂ • (V ∘L B)) :
    skewShiftLift V hV ζ₁ hζ₁ A hAV ∘L skewShiftLift V hV ζ₂ hζ₂ B hBV =
      skewShiftLift V hV (ζ₁ * ζ₂) (by rw [norm_mul, hζ₁, hζ₂, mul_one]) (A ∘L B) (by
        rw [comp_assoc, hBV, comp_smul, ← comp_assoc, hAV, smul_comp, smul_smul, mul_comm ζ₁ ζ₂,
          comp_assoc]) :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [comp_apply, skewShiftLift_apply_coe, skewShiftLift_apply_coe, skewShiftLift_apply_coe]
    congr 1; apply congr_arg SkewShiftPre.ofFinsupp; ext n
    change skewMapFinsupp ζ₁ A (skewMapFinsupp ζ₂ B f.toFinsupp) n =
      skewMapFinsupp (ζ₁ * ζ₂) (A ∘L B) f.toFinsupp n
    simp only [skewMapFinsupp_apply, map_smul, smul_smul, map_mul, mul_pow, comp_apply]

private lemma skewShiftLift_one {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) :
    skewShiftLift V hV 1 norm_one 1 (by ext; simp) = 1 :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ by
    rw [skewShiftLift_apply_coe, one_apply_eq_self]
    congr 1; apply congr_arg SkewShiftPre.ofFinsupp; ext n
    change skewMapFinsupp 1 1 f.toFinsupp n = f.toFinsupp n
    simp [skewMapFinsupp_apply]

private lemma skewShiftLift_smul {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) (c ζ : ℂ) (hζ : ‖ζ‖ = 1) (A : K →L[ℂ] K)
    (hAV : A ∘L V = ζ • (V ∘L A)) :
    c • skewShiftLift V hV ζ hζ A hAV =
      skewShiftLift V hV ζ hζ (c • A) (by rw [smul_comp, comp_smul, hAV, smul_comm]) :=
  ContinuousLinearMap.ext fun x ↦ UniformSpace.Completion.induction_on x
    (isClosed_eq (c • skewShiftLift V hV ζ hζ A hAV).continuous
      (skewShiftLift V hV ζ hζ (c • A) _).continuous) fun f ↦ by
    rw [smul_apply, skewShiftLift_apply_coe, skewShiftLift_apply_coe]
    refine (UniformSpace.Completion.coe_smul c (skewShiftMapRange V hV ζ A f)).symm.trans ?_
    congr 1; apply congr_arg SkewShiftPre.ofFinsupp; ext n
    change c • skewMapFinsupp ζ A f.toFinsupp n = skewMapFinsupp ζ (c • A) f.toFinsupp n
    simp only [skewMapFinsupp_apply, smul_apply]; rw [smul_comm]

private lemma skewShiftLift_congr {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (V : K →L[ℂ] K) (hV : Isometry V) {ζ₁ ζ₂ : ℂ} (hζ : ζ₁ = ζ₂)
    (hζ₁ : ‖ζ₁‖ = 1) (hζ₂ : ‖ζ₂‖ = 1) {A B : K →L[ℂ] K} (hAB : A = B)
    (hAV : A ∘L V = ζ₁ • (V ∘L A)) (hBV : B ∘L V = ζ₂ • (V ∘L B)) :
    skewShiftLift V hV ζ₁ hζ₁ A hAV = skewShiftLift V hV ζ₂ hζ₂ B hBV := by
  subst hζ hAB; rfl

private lemma skewShiftLift_intertwines_embed {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (A : K →L[ℂ] K) (hAV : A ∘L V = ζ • (V ∘L A)) :
    skewShiftLift V hV ζ hζ A hAV ∘L (skewShiftEmbed V hV).toContinuousLinearMap =
      (skewShiftEmbed V hV).toContinuousLinearMap ∘L A := by
  ext x
  change skewShiftLift V hV ζ hζ A hAV
    ((SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 x)) : SkewShiftSpace V hV) =
    ((SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single 0 (A x))) :
      SkewShiftSpace V hV)
  rw [skewShiftLift_apply_coe]
  congr 1; apply congr_arg SkewShiftPre.ofFinsupp; ext n
  change skewMapFinsupp ζ A (Finsupp.single 0 x) n = Finsupp.single 0 (A x) n
  rw [skewMapFinsupp_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [Finsupp.single_eq_of_ne hn, Finsupp.single_eq_of_ne hn, map_zero, smul_zero]

private lemma skewShiftLift_surjective_self {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (V : K →L[ℂ] K) (hV : Isometry V) :
    Function.Surjective (skewShiftLift V hV 1 norm_one V (by ext; simp)) := by
  have hsub : Set.range (UniformSpace.Completion.coe' (α := SkewShiftPre V hV)) ⊆
      Set.range (skewShiftLift V hV 1 norm_one V (by ext; simp)) := by
    rintro _ ⟨⟨f⟩, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero]; exact UniformSpace.Completion.coe_zero.symm⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; exact (UniformSpace.Completion.coe_add _ _).symm⟩
    | single n x =>
      refine ⟨((SkewShiftPre.ofFinsupp (V := V) (hV := hV)
        (Finsupp.single (n + 1) x)) : SkewShiftSpace V hV), ?_⟩
      rw [skewShiftLift_apply_coe]
      have hmap : skewShiftMapRange V hV 1 V
          (SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) x)) =
          SkewShiftPre.ofFinsupp (V := V) (hV := hV) (Finsupp.single (n + 1) (V x)) := by
        apply congr_arg SkewShiftPre.ofFinsupp; ext m
        change skewMapFinsupp 1 V (Finsupp.single (n + 1) x) m = Finsupp.single (n + 1) (V x) m
        rw [skewMapFinsupp_apply, map_one, one_pow, one_smul]
        by_cases hm : m = n + 1
        · subst hm; simp
        · rw [Finsupp.single_eq_of_ne hm, Finsupp.single_eq_of_ne hm, map_zero]
      rw [hmap]; exact (skewShiftSingle_shift V hV n x).symm
  intro y; change y ∈ Set.range (skewShiftLift V hV 1 norm_one V (by ext; simp))
  rw [← (skewShiftLift_isometry V hV 1 norm_one V (by ext; simp) hV).isClosedEmbedding
    |>.isClosed_range.closure_eq]
  exact (UniformSpace.Completion.denseRange_coe.mono hsub) y

private noncomputable def linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    K ≃ₗᵢ[ℂ] K :=
  LinearIsometryEquiv.ofSurjective
    ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩

private lemma coe_linearIsometryEquivOfUnitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K →L[ℂ] K) (hu : u ∈ unitary (K →L[ℂ] K)) :
    (linearIsometryEquivOfUnitary u hu : K →L[ℂ] K) = u :=
  ContinuousLinearMap.ext fun x ↦ by
    let u_isom : K →ₗᵢ[ℂ] K := ⟨u.toLinearMap, ((isometry_iff_adjoint_comp_self u).mpr
      (Unitary.mem_iff.mp hu).1).norm_map_of_map_zero (map_zero u)⟩
    have hsurj : Function.Surjective u_isom :=
      fun y ↦ ⟨(star u) y, DFunLike.congr_fun (Unitary.mem_iff.mp hu).2 y⟩
    change (LinearIsometryEquiv.ofSurjective u_isom hsurj) x = u x
    exact congr_fun (LinearIsometryEquiv.coe_ofSurjective u_isom hsurj) x

private lemma linearIsometryEquiv_mem_unitary {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : K ≃ₗᵢ[ℂ] K) :
    (U : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have hadj : adjoint (U : K →L[ℂ] K) = (U.symm : K →L[ℂ] K) :=
    ((eq_adjoint_iff (U.symm : K →L[ℂ] K) (U : K →L[ℂ] K)).mpr fun _ _ ↦
      ((U.inner_map_map _ _).symm.trans (by simp))).symm
  rw [Unitary.mem_iff]
  change adjoint (U : K →L[ℂ] K) * U = 1 ∧ (U : K →L[ℂ] K) * adjoint (U : K →L[ℂ] K) = 1
  rw [hadj]; constructor <;> ext x <;> simp

/-- **Simultaneous unitary extension alongside a skew-commuting family.** Given an isometry
`V : H →L[ℂ] H`, unimodular scalars `q : ι → ℂ`, and a family `T : ι → H →L[ℂ] H` satisfying
`T i ∘L V = q i • (V ∘L T i)`, there exist a complex Hilbert space `K : Type u`, a linear isometry
`J : H →ₗᵢ[ℂ] K`, a unitary `U : K ≃ₗᵢ[ℂ] K`, and a family `T' : ι → K →L[ℂ] K` extending
`(V, T)` while preserving the skew-commutation relations with `U`, pairwise `c`-commutation
relations `T i ∘L T j = c • (T j ∘L T i)`, operator norms, isometries, and unitaries. -/
theorem exists_unitary_extension_with_skewCommuting_family {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type v}
    (V : H →L[ℂ] H) (hV : Isometry V) (q : ι → ℂ) (hq : ∀ i, ‖q i‖ = 1)
    (T : ι → H →L[ℂ] H) (hTV : ∀ i, T i ∘L V = q i • (V ∘L T i)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) (T' : ι → K →L[ℂ] K),
      (∀ i, T' i ∘L (U : K →L[ℂ] K) = q i • ((U : K →L[ℂ] K) ∘L T' i)) ∧
      (∀ i j (c : ℂ), T i ∘L T j = c • (T j ∘L T i) → T' i ∘L T' j = c • (T' j ∘L T' i)) ∧
      (U : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V ∧
      (∀ i, T' i ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L T i) ∧
      (∀ i, ‖T' i‖ ≤ ‖T i‖) ∧
      (∀ i, Isometry (T i) → Isometry (T' i)) ∧
      (∀ i, T i ∈ unitary (H →L[ℂ] H) → T' i ∈ unitary (K →L[ℂ] K)) := by
  let K : Type u := SkewShiftSpace V hV
  let J : H →ₗᵢ[ℂ] K := skewShiftEmbed V hV
  let U_isom : K →ₗᵢ[ℂ] K := ⟨(skewShiftLift V hV 1 norm_one V (by ext; simp)).toLinearMap,
    (skewShiftLift_isometry V hV 1 norm_one V (by ext; simp) hV).norm_map_of_map_zero (map_zero _)⟩
  let U_surj : Function.Surjective U_isom := skewShiftLift_surjective_self V hV
  let U : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective U_isom U_surj
  have hU_eq : (U : K →L[ℂ] K) = skewShiftLift V hV 1 norm_one V (by ext; simp) :=
    ContinuousLinearMap.ext fun x ↦ congr_fun (LinearIsometryEquiv.coe_ofSurjective U_isom U_surj) x
  let T' : ι → K →L[ℂ] K := fun i ↦ skewShiftLift V hV (q i) (hq i) (T i) (hTV i)
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U, T',
    fun i ↦ by
      rw [hU_eq, skewShiftLift_comp, skewShiftLift_comp, skewShiftLift_smul]
      exact skewShiftLift_congr V hV (mul_one (q i) |>.trans (one_mul (q i)).symm) _ _
        (hTV i) _ _,
    fun i j c hij ↦ by
      dsimp only [T']
      rw [skewShiftLift_comp, skewShiftLift_comp, skewShiftLift_smul]
      exact skewShiftLift_congr V hV (mul_comm (q i) (q j)) _ _ hij _ _,
    hU_eq ▸ skewShiftLift_intertwines_embed V hV 1 norm_one V (by ext; simp),
    fun i ↦ skewShiftLift_intertwines_embed V hV (q i) (hq i) (T i) (hTV i),
    fun i ↦ norm_skewShiftLift_le V hV (q i) (hq i) (T i) (hTV i),
    fun i hi ↦ skewShiftLift_isometry V hV (q i) (hq i) (T i) (hTV i) hi,
    fun i hu ↦ ?_⟩
  have hstar_norm : ‖starRingEnd ℂ (q i)‖ = 1 := by rw [Complex.norm_conj]; exact hq i
  have hstarV : star (T i) ∘L V = starRingEnd ℂ (q i) • (V ∘L star (T i)) := by
    have h1 : star (T i) ∘L T i = 1 := (Unitary.mem_iff.mp hu).1
    have h2 : T i ∘L star (T i) = 1 := (Unitary.mem_iff.mp hu).2
    have hVT : V ∘L T i = starRingEnd ℂ (q i) • (T i ∘L V) := by
      rw [hTV i, smul_smul, conj_mul_eq_one_of_norm (hq i), one_smul]
    calc star (T i) ∘L V = star (T i) ∘L ((V ∘L T i) ∘L star (T i)) := by
            rw [comp_assoc, h2]; ext x; simp
      _ = starRingEnd ℂ (q i) • ((star (T i) ∘L T i) ∘L (V ∘L star (T i))) := by
            rw [hVT, smul_comp, comp_smul]; simp only [comp_assoc]
      _ = starRingEnd ℂ (q i) • (V ∘L star (T i)) := by rw [h1]; ext; simp
  have hinv_r : T' i ∘L skewShiftLift V hV (starRingEnd ℂ (q i)) hstar_norm (star (T i)) hstarV =
      1 := by
    dsimp only [T']; rw [skewShiftLift_comp]
    refine (skewShiftLift_congr V hV (mul_conj_eq_one_of_norm (hq i)) _ _
      (Unitary.mem_iff.mp hu).2 _ _).trans (skewShiftLift_one V hV)
  let U_i_isom : K →ₗᵢ[ℂ] K := ⟨(T' i).toLinearMap,
    (skewShiftLift_isometry V hV (q i) (hq i) (T i) (hTV i)
      ((isometry_iff_adjoint_comp_self (T i)).mpr
        (Unitary.mem_iff.mp hu).1)).norm_map_of_map_zero (map_zero _)⟩
  have hsurj : Function.Surjective U_i_isom := fun y ↦
    ⟨skewShiftLift V hV (starRingEnd ℂ (q i)) hstar_norm (star (T i)) hstarV y,
      DFunLike.congr_fun hinv_r y⟩
  let U_i : K ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective U_i_isom hsurj
  have hUi_eq : (U_i : K →L[ℂ] K) = T' i :=
    ContinuousLinearMap.ext fun x ↦
      congr_fun (LinearIsometryEquiv.coe_ofSurjective U_i_isom hsurj) x
  exact hUi_eq ▸ linearIsometryEquiv_mem_unitary U_i

end SkewShiftExtension

section SkewUnitaryExtension

private theorem exists_skewCommuting_unitary_extension_fin_aux (n : ℕ) :
    ∀ {m : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (qVV : Fin n → Fin n → ℂ) (qVW : Fin n → Fin m → ℂ) (qWW : Fin m → Fin m → ℂ)
      (V : Fin n → H →L[ℂ] H) (W : Fin m → H ≃ₗᵢ[ℂ] H),
      IsSkewSystem qVV →
      (∀ i j, ‖qVW i j‖ = 1) →
      (∀ i j, ‖qWW i j‖ = 1) →
      (∀ i, Isometry (V i)) →
      (∀ i j, V i ∘L V j = qVV i j • (V j ∘L V i)) →
      (∀ i j, V i ∘L (W j : H →L[ℂ] H) = qVW i j • ((W j : H →L[ℂ] H) ∘L V i)) →
      (∀ i j, (W i : H →L[ℂ] H) ∘L (W j : H →L[ℂ] H) =
        qWW i j • ((W j : H →L[ℂ] H) ∘L (W i : H →L[ℂ] H))) →
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (J : H →ₗᵢ[ℂ] K) (U : Fin n → K ≃ₗᵢ[ℂ] K) (W' : Fin m → K ≃ₗᵢ[ℂ] K),
        (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
          qVV i j • ((U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
        (∀ i j, (U i : K →L[ℂ] K) ∘L (W' j : K →L[ℂ] K) =
          qVW i j • ((W' j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
        (∀ i j, (W' i : K →L[ℂ] K) ∘L (W' j : K →L[ℂ] K) =
          qWW i j • ((W' j : K →L[ℂ] K) ∘L (W' i : K →L[ℂ] K))) ∧
        (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) ∧
        (∀ j, (W' j : K →L[ℂ] K) ∘L J.toContinuousLinearMap =
          J.toContinuousLinearMap ∘L (W j : H →L[ℂ] H)) := by
  induction n with
  | zero =>
    intro m H _ _ _ qVV qVW qWW V W _ _ _ _ _ _ hWW
    exact ⟨H, inferInstance, inferInstance, inferInstance,
      (LinearIsometryEquiv.refl ℂ H).toLinearIsometry, Fin.elim0, W,
      fun i ↦ i.elim0, fun i ↦ i.elim0, hWW, fun i ↦ i.elim0, fun j ↦ by ext; rfl⟩
  | succ n ih =>
    intro m H _ _ _ qVV qVW qWW V W hqVV hqVW hqWW hViso hVV hVW hWW
    let fam : Fin n ⊕ Fin m → H →L[ℂ] H :=
      Sum.elim (fun i ↦ V i.succ) (fun j ↦ (W j : H →L[ℂ] H))
    let q₀ : Fin n ⊕ Fin m → ℂ :=
      Sum.elim (fun i ↦ qVV i.succ 0) (fun j ↦ starRingEnd ℂ (qVW 0 j))
    have hq₀ : ∀ a, ‖q₀ a‖ = 1 := by
      rintro (i | j)
      · exact hqVV.norm_eq_one i.succ 0
      · simp [q₀, hqVW 0 j]
    have hfamV : ∀ a, fam a ∘L V 0 = q₀ a • (V 0 ∘L fam a) := by
      rintro (i | j)
      · exact hVV i.succ 0
      · dsimp only [fam, q₀, Sum.elim_inr]
        rw [hVW 0 j, smul_smul, conj_mul_eq_one_of_norm (hqVW 0 j), one_smul]
    obtain ⟨K₁, _, _, _, J₁, U₀, fam', hfam'U, hfam'_comm, hU₀_ext, hfam'_ext, _, hfam'_iso,
      hfam'_unit⟩ :=
      exists_unitary_extension_with_skewCommuting_family (V 0) (hViso 0) q₀ hq₀ fam hfamV
    let V₁ : Fin n → K₁ →L[ℂ] K₁ := fun i ↦ fam' (Sum.inl i)
    let W₁ : Fin (m + 1) → K₁ ≃ₗᵢ[ℂ] K₁ := Fin.cons U₀ fun j ↦
      linearIsometryEquivOfUnitary (fam' (Sum.inr j))
        (hfam'_unit (Sum.inr j) (linearIsometryEquiv_mem_unitary (W j)))
    have hW₁_succ : ∀ j : Fin m, (W₁ j.succ : K₁ →L[ℂ] K₁) = fam' (Sum.inr j) := fun j ↦
      coe_linearIsometryEquivOfUnitary (fam' (Sum.inr j))
        (hfam'_unit (Sum.inr j) (linearIsometryEquiv_mem_unitary (W j)))
    let qVV₁ : Fin n → Fin n → ℂ := fun i j ↦ qVV i.succ j.succ
    let qVW₁ : Fin n → Fin (m + 1) → ℂ :=
      fun i ↦ Fin.cases (qVV i.succ 0) (fun j ↦ qVW i.succ j)
    let qWW₁ : Fin (m + 1) → Fin (m + 1) → ℂ :=
      Fin.cases (Fin.cases 1 (fun j ↦ qVW 0 j))
        (fun i ↦ Fin.cases (starRingEnd ℂ (qVW 0 i)) (fun j ↦ qWW i j))
    have hqVV₁ : IsSkewSystem qVV₁ :=
      ⟨fun i j ↦ hqVV.norm_eq_one i.succ j.succ, fun i ↦ hqVV.diag i.succ,
        fun i j ↦ hqVV.symm_conj i.succ j.succ⟩
    have hqVW₁ : ∀ i j, ‖qVW₁ i j‖ = 1 := fun i ↦
      Fin.cases (hqVV.norm_eq_one i.succ 0) (fun j ↦ hqVW i.succ j)
    have hqWW₁ : ∀ i j, ‖qWW₁ i j‖ = 1 :=
      Fin.cases (Fin.cases norm_one (fun j ↦ hqVW 0 j))
        (fun i ↦ Fin.cases (by
          change ‖starRingEnd ℂ (qVW 0 i)‖ = 1
          rw [Complex.norm_conj]; exact hqVW 0 i) (fun j ↦ hqWW i j))
    obtain ⟨K₂, _, _, _, J₂, U_tail, W₂, hUtUt, hUtW₂, hW₂W₂, hUt_ext, hW₂_ext⟩ :=
      ih qVV₁ qVW₁ qWW₁ V₁ W₁ hqVV₁ hqVW₁ hqWW₁
        (fun i ↦ hfam'_iso (Sum.inl i) (hViso i.succ))
        (fun i j ↦ hfam'_comm (Sum.inl i) (Sum.inl j) _ (hVV i.succ j.succ))
        (fun i j ↦ Fin.cases (hfam'U (Sum.inl i)) (fun j ↦ by
          rw [hW₁_succ]; exact hfam'_comm (Sum.inl i) (Sum.inr j) _ (hVW i.succ j)) j)
        (fun i j ↦ Fin.cases (Fin.cases (by rw [show qWW₁ 0 0 = 1 from rfl, one_smul])
          (fun j ↦ by
            rw [hW₁_succ]; dsimp only [qWW₁, Fin.cases_zero, Fin.cases_succ]
            have h := hfam'U (Sum.inr j)
            dsimp only [q₀, Sum.elim_inr] at h
            rw [show (W₁ 0 : K₁ →L[ℂ] K₁) = (U₀ : K₁ →L[ℂ] K₁) from rfl, h, smul_smul,
              mul_conj_eq_one_of_norm (hqVW 0 j), one_smul]) j)
          (fun i ↦ Fin.cases (by
            rw [hW₁_succ]; exact hfam'U (Sum.inr i)) (fun j ↦ by
            rw [hW₁_succ, hW₁_succ]; exact hfam'_comm (Sum.inr i) (Sum.inr j) _ (hWW i j)) j) i)
    refine ⟨K₂, inferInstance, inferInstance, inferInstance, J₂.comp J₁,
      Fin.cons (W₂ 0) U_tail, fun j ↦ W₂ j.succ, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.cases (Fin.cases (by
        change (W₂ 0 : K₂ →L[ℂ] K₂) ∘L (W₂ 0 : K₂ →L[ℂ] K₂) =
          qVV 0 0 • ((W₂ 0 : K₂ →L[ℂ] K₂) ∘L (W₂ 0 : K₂ →L[ℂ] K₂))
        rw [hqVV.diag 0, one_smul]) fun j ↦ ?_)
        (fun i ↦ Fin.cases (hUtW₂ i 0) (hUtUt i))
      have h := hUtW₂ j 0
      dsimp only [qVW₁, Fin.cases_zero] at h
      change (W₂ 0 : K₂ →L[ℂ] K₂) ∘L (U_tail j : K₂ →L[ℂ] K₂) =
        qVV 0 j.succ • ((U_tail j : K₂ →L[ℂ] K₂) ∘L (W₂ 0 : K₂ →L[ℂ] K₂))
      rw [h, smul_smul, hqVV.symm_conj 0 j.succ,
        conj_mul_eq_one_of_norm (hqVV.norm_eq_one j.succ 0), one_smul]
    · exact Fin.cases (fun j ↦ hW₂W₂ 0 j.succ) (fun i j ↦ hUtW₂ i j.succ)
    · exact fun i j ↦ hW₂W₂ i.succ j.succ
    · refine Fin.cases (by
        change (W₂ 0 : K₂ →L[ℂ] K₂) ∘L (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) =
          (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) ∘L V 0
        rw [← comp_assoc, hW₂_ext 0, comp_assoc, show W₁ 0 = U₀ from rfl, hU₀_ext, ← comp_assoc])
        (fun i ↦ by
          change (U_tail i : K₂ →L[ℂ] K₂) ∘L
            (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) = _
          rw [← comp_assoc, hUt_ext i, comp_assoc, hfam'_ext (Sum.inl i), ← comp_assoc]; rfl)
    · intro j
      change (W₂ j.succ : K₂ →L[ℂ] K₂) ∘L
        (J₂.toContinuousLinearMap ∘L J₁.toContinuousLinearMap) = _
      rw [← comp_assoc, hW₂_ext j.succ, comp_assoc, hW₁_succ, hfam'_ext (Sum.inr j),
        ← comp_assoc]; rfl

private lemma unitary_skew_adjoint {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {q : ℂ} (U V : K ≃ₗᵢ[ℂ] K)
    (hVU : (V : K →L[ℂ] K) ∘L (U : K →L[ℂ] K) =
      starRingEnd ℂ q • ((U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K))) :
    (U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K)† =
      starRingEnd ℂ q • ((V : K →L[ℂ] K)† ∘L (U : K →L[ℂ] K)) := by
  have hV_mem := linearIsometryEquiv_mem_unitary V
  have hVl : (V : K →L[ℂ] K)† ∘L (V : K →L[ℂ] K) = 1 := by
    simpa [star_eq_adjoint, mul_def] using (Unitary.mem_iff.mp hV_mem).1
  have hVr : (V : K →L[ℂ] K) ∘L (V : K →L[ℂ] K)† = 1 := by
    simpa [star_eq_adjoint, mul_def] using (Unitary.mem_iff.mp hV_mem).2
  calc (U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K)†
      = ((V : K →L[ℂ] K)† ∘L (V : K →L[ℂ] K)) ∘L (U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K)† := by
          rw [hVl]; ext x; simp
    _ = (V : K →L[ℂ] K)† ∘L ((V : K →L[ℂ] K) ∘L (U : K →L[ℂ] K)) ∘L (V : K →L[ℂ] K)† := by
          simp only [comp_assoc]
    _ = starRingEnd ℂ q • ((V : K →L[ℂ] K)† ∘L (U : K →L[ℂ] K) ∘L
          ((V : K →L[ℂ] K) ∘L (V : K →L[ℂ] K)†)) := by
          rw [hVU, smul_comp, comp_smul]; simp only [comp_assoc]
    _ = starRingEnd ℂ q • ((V : K →L[ℂ] K)† ∘L (U : K →L[ℂ] K)) := by
          rw [hVr]; ext x; simp

/-- **Simultaneous skew-commuting unitary extension of `n` `q`-commuting isometries.** Given a
skew-commutation system `q : Fin n → Fin n → ℂ` and an `n`-tuple of isometries `V` on `H : Type u`
satisfying `V i ∘L V j = q i j • (V j ∘L V i)`, there exist a complex Hilbert space `K : Type u`, a
linear isometry `J : H →ₗᵢ[ℂ] K`, and unitaries `U : Fin n → K ≃ₗᵢ[ℂ] K` extending `V` and
satisfying both `U i ∘L U j = q i j • (U j ∘L U i)` and
`U i ∘L (U j)† = starRingEnd ℂ (q i j) • ((U j)† ∘L U i)`. -/
theorem exists_skewCommuting_unitary_extension_fin {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (q : Fin n → Fin n → ℂ) (hq : IsSkewSystem q) (V : Fin n → H →L[ℂ] H)
    (hViso : ∀ i, Isometry (V i)) (hcomm : ∀ i j, V i ∘L V j = q i j • (V j ∘L V i)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : Fin n → K ≃ₗᵢ[ℂ] K),
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
        q i j • ((U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K)† =
        starRingEnd ℂ (q i j) • ((U j : K →L[ℂ] K)† ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) := by
  obtain ⟨K, _, _, _, J, U, -, hUcomm, -, -, hUext, -⟩ :=
    exists_skewCommuting_unitary_extension_fin_aux n q
      (fun _ j ↦ j.elim0) (fun i ↦ i.elim0) V (Fin.elim0 : Fin 0 → H ≃ₗᵢ[ℂ] H)
      hq (fun _ j ↦ j.elim0) (fun i ↦ i.elim0) hViso hcomm (fun _ j ↦ j.elim0) (fun i ↦ i.elim0)
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U, hUcomm, fun i j ↦ ?_, hUext⟩
  exact unitary_skew_adjoint (U i) (U j) (by rw [← hq.symm_conj j i]; exact hUcomm j i)

/-- **Simultaneous skew-commuting unitary extension for an arbitrary finite index type `ι`.** -/
theorem exists_skewCommuting_unitary_extension_fintype {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Finite ι]
    (q : ι → ι → ℂ) (hq : IsSkewSystem q) (V : ι → H →L[ℂ] H)
    (hViso : ∀ i, Isometry (V i)) (hcomm : ∀ i j, V i ∘L V j = q i j • (V j ∘L V i)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : ι → K ≃ₗᵢ[ℂ] K),
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
        q i j • ((U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K)† =
        starRingEnd ℂ (q i j) • ((U j : K →L[ℂ] K)† ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q' : Fin (Fintype.card ι) → Fin (Fintype.card ι) → ℂ := fun a b ↦ q (e.symm a) (e.symm b)
  have hq' : IsSkewSystem q' :=
    ⟨fun a b ↦ hq.norm_eq_one _ _, fun a ↦ hq.diag _, fun a b ↦ hq.symm_conj _ _⟩
  obtain ⟨K, _, _, _, J, U', hUcomm, hUadj, hUext⟩ :=
    exists_skewCommuting_unitary_extension_fin q' hq' (fun a ↦ V (e.symm a))
      (fun a ↦ hViso (e.symm a)) (fun a b ↦ hcomm (e.symm a) (e.symm b))
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, fun i ↦ U' (e i),
    fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
  · simpa [q'] using hUcomm (e i) (e j)
  · simpa [q'] using hUadj (e i) (e j)
  · simpa using hUext (e i)

/-- **Simultaneous skew-commuting unitary coextension for finite families of coisometries.** Given
a skew-commutation system `q : ι → ι → ℂ` and a finite family of coisometries `S : ι → H →L[ℂ] H`
satisfying `S i ∘L S j = q i j • (S j ∘L S i)`, there exist a complex Hilbert space `K : Type u`,
a linear isometry `J : H →ₗᵢ[ℂ] K`, and `q`-commuting unitaries `U : ι → K ≃ₗᵢ[ℂ] K` such that
`(U i)† ∘L J = J ∘L (S i)†` for all `i : ι`. -/
theorem exists_skewCommuting_unitary_coextension_fintype {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Finite ι]
    (q : ι → ι → ℂ) (hq : IsSkewSystem q) (S : ι → H →L[ℂ] H)
    (hScoiso : ∀ i, Isometry ((S i)†)) (hcomm : ∀ i j, S i ∘L S j = q i j • (S j ∘L S i)) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (J : H →ₗᵢ[ℂ] K) (U : ι → K ≃ₗᵢ[ℂ] K),
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
        q i j • ((U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K)† =
        starRingEnd ℂ (q i j) • ((U j : K →L[ℂ] K)† ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i, (U i : K →L[ℂ] K)† ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L (S i)†) := by
  have hSadj_comm : ∀ i j, (S i)† ∘L (S j)† = q i j • ((S j)† ∘L (S i)†) := fun i j ↦ by
    have h := congrArg (fun T : H →L[ℂ] H ↦ T†) (hcomm j i)
    simp only [← star_eq_adjoint, star_smul, ← ContinuousLinearMap.mul_def, star_mul,
      Complex.star_def, ← hq.symm_conj i j] at h
    exact h
  obtain ⟨K, _, _, _, J, W, hWcomm, hWadj, hWext⟩ :=
    exists_skewCommuting_unitary_extension_fintype q hq (fun i ↦ (S i)†) hScoiso hSadj_comm
  let U : ι → K ≃ₗᵢ[ℂ] K := fun i ↦ (W i).symm
  have hW_adj : ∀ i, (W i : K →L[ℂ] K)† = (U i : K →L[ℂ] K) := fun i ↦
    ((eq_adjoint_iff (U i : K →L[ℂ] K) (W i : K →L[ℂ] K)).mpr fun x y ↦ by
      simpa [U] using ((W i).inner_map_map ((W i).symm x) y).symm).symm
  have hU_adj : ∀ i, (U i : K →L[ℂ] K)† = (W i : K →L[ℂ] K) := fun i ↦ by
    rw [← hW_adj i, ← star_eq_adjoint, ← star_eq_adjoint, star_star]
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, U, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i ↦ by rw [hU_adj i]; exact hWext i⟩
  · rw [← hW_adj i, ← hW_adj j]
    have h := congrArg (fun T : K →L[ℂ] K ↦ T†) (hWcomm j i)
    simp only [← star_eq_adjoint, star_smul, ← ContinuousLinearMap.mul_def, star_mul,
      Complex.star_def, ← hq.symm_conj i j] at h
    exact h
  · rw [hU_adj j, ← hW_adj i]
    have ha := congrArg (starRingEnd ℂ (q i j) • ·) (hWadj j i)
    rw [smul_smul, ← hq.symm_conj i j, conj_mul_eq_one_of_norm (hq.norm_eq_one i j), one_smul] at ha
    exact ha.symm

end SkewUnitaryExtension

section NonVacuityWitness

private noncomputable def pauliZIsom :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ if i = 0 then x 0 else -x 1
  map_add' x y := by
    apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
    ext i; fin_cases i <;> simp; ring
  map_smul' c x := by
    apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
    ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private noncomputable def pauliXIsom :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℂ)).symm fun i ↦ if i = 0 then x 1 else x 0
  map_add' x y := by
    apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
    ext i; fin_cases i <;> simp
  map_smul' c x := by
    apply (WithLp.equiv 2 (Fin 2 → ℂ)).injective
    ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_comm]

/-- Concrete anti-commuting witness (`q 0 1 = -1`) on `EuclideanSpace ℂ (Fin 2)` using Pauli
unitaries `σ_z` and `σ_x`, establishing joint non-vacuity of the skew-commuting unitary extension
theorems for genuinely non-commuting isometries. -/
theorem exists_skewCommuting_unitary_extension_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let q : Fin 2 → Fin 2 → ℂ := fun i j ↦ if i = j then 1 else -1
    ∃ (V : Fin 2 → H →L[ℂ] H) (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (J : H →ₗᵢ[ℂ] K) (U : Fin 2 → K ≃ₗᵢ[ℂ] K),
      IsSkewSystem q ∧
      (∀ i, Isometry (V i)) ∧
      (∀ i j, V i ∘L V j = q i j • (V j ∘L V i)) ∧
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K) =
        q i j • ((U j : K →L[ℂ] K) ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i j, (U i : K →L[ℂ] K) ∘L (U j : K →L[ℂ] K)† =
        starRingEnd ℂ (q i j) • ((U j : K →L[ℂ] K)† ∘L (U i : K →L[ℂ] K))) ∧
      (∀ i, (U i : K →L[ℂ] K) ∘L J.toContinuousLinearMap = J.toContinuousLinearMap ∘L V i) ∧
      (U 0 : K →L[ℂ] K) ∘L (U 1 : K →L[ℂ] K) ≠ (U 1 : K →L[ℂ] K) ∘L (U 0 : K →L[ℂ] K) := by
  intro H q
  let V : Fin 2 → H →L[ℂ] H := ![pauliZIsom.toContinuousLinearMap, pauliXIsom.toContinuousLinearMap]
  have hq : IsSkewSystem q := by
    refine ⟨fun i j ↦ ?_, fun i ↦ by simp [q], fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [q]
    · fin_cases i <;> fin_cases j <;> simp [q]
  have hViso : ∀ i : Fin 2, Isometry (V i) := fun i ↦ by
    fin_cases i
    · exact pauliZIsom.isometry
    · exact pauliXIsom.isometry
  have hcomm : ∀ i j : Fin 2, V i ∘L V j = q i j • (V j ∘L V i) := fun i j ↦ by
    ext x k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [V, pauliZIsom, pauliXIsom, q] <;>
      simp [show ∀ f : Fin 2 → ℂ, (-WithLp.toLp 2 f).ofLp = -f from fun _ ↦ rfl]
  obtain ⟨K, _, _, _, J, U, hUcomm, hUadj, hUext⟩ :=
    exists_skewCommuting_unitary_extension_fin q hq V hViso hcomm
  refine ⟨V, K, inferInstance, inferInstance, inferInstance, J, U, hq, hViso, hcomm,
    hUcomm, hUadj, hUext, fun h_eq ↦ ?_⟩
  let x₀ : H := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]
  have hL : ((U 0 : K →L[ℂ] K) ∘L (U 1 : K →L[ℂ] K)) (J x₀) = J (V 0 (V 1 x₀)) := by
    rw [comp_apply]
    have h1 := DFunLike.congr_fun (hUext 1) x₀
    have h0 := DFunLike.congr_fun (hUext 0) (V 1 x₀)
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h0
    rw [h1, h0]
  have hR : ((U 1 : K →L[ℂ] K) ∘L (U 0 : K →L[ℂ] K)) (J x₀) = J (V 1 (V 0 x₀)) := by
    rw [comp_apply]
    have h0 := DFunLike.congr_fun (hUext 0) x₀
    have h1 := DFunLike.congr_fun (hUext 1) (V 0 x₀)
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h0 h1
    rw [h0, h1]
  have hJx := DFunLike.congr_fun h_eq (J x₀)
  rw [hL, hR] at hJx
  have hVx := congrArg (fun v : H ↦ v 0) (J.injective hJx)
  simp [V, pauliZIsom, pauliXIsom, x₀] at hVx
  norm_num at hVx

end NonVacuityWitness

end OperatorDilation
