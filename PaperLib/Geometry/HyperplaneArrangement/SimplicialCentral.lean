/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.Melchior

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial Central Hyperplane Arrangements in Dimension Three

Wall-chamber adjacency, Melchior equality, simplicial cone characterization, and extremal-ray
double counting for finite simple essential central hyperplane arrangements in three-dimensional
real vector spaces under standard Lean axioms.

## Main declarations

- `HyperplaneArrangement.IsAdjWall`, `HyperplaneArrangement.isAdjWall_def`,
  `HyperplaneArrangement.isAdjWall_iff`
- `HyperplaneArrangement.card_adj_chambers_eq_two`
- `HyperplaneArrangement.adjWallCount`, `HyperplaneArrangement.adjWallCount_def`
- `HyperplaneArrangement.three_le_adjWallCount`
- `HyperplaneArrangement.three_mul_card_chambers_eq_two_mul_card_walls_iff`
- `HyperplaneArrangement.melchior_equality_central_iff`
- `HyperplaneArrangement.adjWallCount_eq_three_iff_exists_linearEquiv`
- `HyperplaneArrangement.IsExtremalRay`, `HyperplaneArrangement.isExtremalRay_def`,
  `HyperplaneArrangement.isExtremalRay_iff`
- `HyperplaneArrangement.simplicial_central_triple_point_lower_bound`

## References

* Marek Janasz, Izabela Leśniak, *On free line arrangements with double, triple and quadruple
  points*, arXiv:2504.05872 (2025) (source licensed under CC BY 4.0).
-/

public section
open scoped Finset

namespace HyperplaneArrangement
section CentralSimplicial
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma isCentral_of_simple {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (h : IsSimpleCentral A) :
    IsCentral A := ((isSimpleCentral_iff A).mp h).1

private lemma isNonzero_of_simple {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (h : IsSimpleCentral A) (i : ι) :
    (A i).1 ≠ 0 := (isNonzero_iff A).mp ((isSimpleCentral_iff A).mp h).2.1 i

private lemma ker_inj_of_simple {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (h : IsSimpleCentral A) :
    Function.Injective (fun i ↦ LinearMap.ker (A i).1) := ((isSimpleCentral_iff A).mp h).2.2

private lemma iInf_ker_eq_bot {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (h : IsEssential A) :
    (⨅ i, LinearMap.ker (A i).1) = ⊥ := (isEssential_iff A).mp h

private lemma exists_eval_ne_zero {S : Type*} [AddCommGroup S] [Module ℝ S] {f : S →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) : ∃ v : S, f v ≠ 0 := by
  by_contra h; push Not at h; exact hf (LinearMap.ext h)

private lemma sign_neg_real (r : ℝ) : SignType.sign (-r) = -SignType.sign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [sign_neg h, sign_pos (neg_pos.mpr h)]; rfl
  · simp
  · rw [sign_pos h, sign_neg (neg_lt_zero.mpr h)]

private lemma sign_add_eq_of_abs_lt {a b : ℝ} (ha : a ≠ 0) (hab : |b| < |a|) :
    SignType.sign (a + b) = SignType.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [abs_of_neg h] at hab; rw [sign_neg h, sign_neg (by linarith [(abs_lt.mp hab).2])]
  · rw [abs_of_pos h] at hab; rw [sign_pos h, sign_pos (by linarith [(abs_lt.mp hab).1])]

private lemma sign_add_pos_smul_eq {a b t : ℝ} {s : SignType} (ht : 0 < t) (hs : s ≠ 0)
    (ha : SignType.sign a = s) (hb : SignType.sign b = s) : SignType.sign (a + t * b) = s := by
  cases s with
  | zero => exact (hs rfl).elim
  | pos => rw [SignType.pos_eq_one, sign_eq_one_iff] at ha hb ⊢; nlinarith
  | neg => rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at ha hb ⊢; nlinarith

private lemma exists_ker_ne {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hsimple : IsSimpleCentral A)
    {i j : ι} (hij : i ≠ j) : ∃ u : V, (A i).1 u = 0 ∧ (A j).1 u ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨v, hv⟩ := exists_eval_ne_zero (isNonzero_of_simple hsimple i)
  have hsmul : (A j).1 = ((A j).1 v / (A i).1 v) • (A i).1 := LinearMap.ext fun x ↦ by
    have hgx := h (x - ((A i).1 x / (A i).1 v) • v) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgx
    simp only [LinearMap.smul_apply, smul_eq_mul]; rw [hgx]; ring
  have hc : (A j).1 v / (A i).1 v ≠ 0 := fun h0 ↦
    isNonzero_of_simple hsimple j (by rw [hsmul, h0, zero_smul])
  exact (ker_inj_of_simple hsimple).ne hij <| by ext x; rw [hsmul]; simp [LinearMap.mem_ker, hc]

private lemma finrank_ker_eq_pred [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) + 1 = Module.finrank ℝ V := by
  obtain ⟨v, hv⟩ := exists_eval_ne_zero hf
  have htop : LinearMap.range f = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [htop, finrank_top, Module.finrank_self] at hrn; omega

private lemma finrank_le_finrank_iInf_ker_add_card [FiniteDimensional ℝ V]
    (g : ι → (V →ₗ[ℝ] ℝ)) (s : Finset ι) :
    Module.finrank ℝ V ≤
      Module.finrank ℝ (⨅ i ∈ s, LinearMap.ker (g i) : Submodule ℝ V) + s.card := by
  let Φ : V →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun v i ↦ g i.val v, map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _,
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  have hker : LinearMap.ker Φ = ⨅ i ∈ s, LinearMap.ker (g i) := by
    ext v; simp [Φ, LinearMap.mem_ker, Submodule.mem_iInf, funext_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ s.card := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range Φ)
  rw [hker] at hrn; omega

private lemma finrank_ker_dim_three {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (i : ι) :
    Module.finrank ℝ (LinearMap.ker (A i).1) = 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have := finrank_ker_eq_pred (isNonzero_of_simple hsimple i); omega

private lemma finrank_inf_ker_dim_three {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) {i j : ι} (hij : i ≠ j) :
    Module.finrank ℝ (LinearMap.ker (A i).1 ⊓ LinearMap.ker (A j).1 : Submodule ℝ V) = 1 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hi := finrank_ker_dim_three hdim hsimple i
  have hj := finrank_ker_dim_three hdim hsimple j
  have hlt : LinearMap.ker (A i).1 < LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 :=
    lt_of_le_of_ne le_sup_left fun heq ↦ (ker_inj_of_simple hsimple).ne hij <|
      (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (hj.trans hi.symm)).symm
  have hgt := hi ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hle :
      Module.finrank ℝ (LinearMap.ker (A i).1 ⊔ LinearMap.ker (A j).1 : Submodule ℝ V) ≤ 3 :=
    hdim ▸ Submodule.finrank_le _
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A i).1) (LinearMap.ker (A j).1)
  omega

private lemma exists_sign_preserving_step [Finite ι] (φ : ι → (V →ₗ[ℝ] ℝ)) (x v : V) :
    ∃ t : ℝ, 0 < t ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ j : ι, φ j x ≠ 0 →
      SignType.sign (φ j (x + (s * t) • v)) = SignType.sign (φ j x) := by
  classical
  have := Fintype.ofFinite ι
  let rad : ι → ℝ := fun j ↦ if φ j x = 0 then 1 else |φ j x| / (2 * (|φ j v| + 1))
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  let t : ℝ := S.min' (Finset.insert_nonempty 1 _)
  have ht : 0 < t := (Finset.lt_min'_iff ..).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr'; dsimp only [rad]
      split_ifs with h0 <;> [exact zero_lt_one; exact div_pos (abs_pos.mpr h0) (by positivity)]
  refine ⟨t, ht, fun s hs j hxj ↦ ?_⟩; rw [map_add, map_smul, smul_eq_mul]
  have hbd : t * (2 * (|φ j v| + 1)) ≤ |φ j x| :=
    (le_div_iff₀ (by positivity : 0 < 2 * (|φ j v| + 1))).mp <| by
      simpa [rad, hxj] using Finset.min'_le S (rad j)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ j)))
  exact sign_add_eq_of_abs_lt hxj <| by
    rw [abs_mul, abs_mul, abs_of_pos ht]; have hxpos : 0 < |φ j x| := abs_pos.mpr hxj
    have := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht.le hs) (abs_nonneg (φ j v))
    nlinarith

private lemma exists_perturb_signVector [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hcent : IsCentral A) (x v : V) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : ι, signVector A (x + t • v) j =
      if signVector A x j = 0 then SignType.sign ((A j).1 v) else signVector A x j := by
  obtain ⟨t, ht, hpres⟩ := exists_sign_preserving_step (fun j ↦ (A j).1) x v
  refine ⟨t, ht, fun j ↦ ?_⟩; rw [signVector_apply, eval_eq_of_isCentral hcent]
  split_ifs with h0
  · rw [signVector_apply, eval_eq_of_isCentral hcent, sign_eq_zero_iff] at h0
    rw [map_add, map_smul, smul_eq_mul, h0, zero_add, sign_mul, sign_pos ht, one_mul]
  · rw [signVector_apply, eval_eq_of_isCentral hcent] at h0 ⊢
    simpa [one_mul] using hpres 1 (by norm_num) j (sign_eq_zero_iff.not.mp h0)

private lemma exists_pos_preserving_step (I : Finset ι) (g : ι → (V →ₗ[ℝ] ℝ))
    {x : V} (hx : ∀ k ∈ I, 0 < g k x) (u : V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ k ∈ I, 0 < g k (x + (s * δ) • u) := by
  obtain ⟨δ, hδ, hstep⟩ := exists_sign_preserving_step (fun k : I ↦ g k.val) x u
  exact ⟨δ, hδ, fun s hs k hk ↦ sign_eq_one_iff.mp <| by
    rw [hstep s hs ⟨k, hk⟩ (hx k hk).ne', sign_pos (hx k hk)]⟩

private lemma existsUnique_zero_of_faceDim_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (F : FaceOfDim A 2) :
    ∃! i : ι, signOfFace A F.val i = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h2 : Module.finrank ℝ (zeroSubspace A (signOfFace A F.val)) = 2 := by
    rw [← faceDim_eq_finrank_zeroSubspace (isCentral_of_simple hsimple), F.property]
  obtain ⟨i, hi⟩ : ∃ i : ι, signOfFace A F.val i = 0 := by
    by_contra hno; push Not at hno
    rw [show zeroSubspace A (signOfFace A F.val) = ⊤ from eq_top_iff.mpr fun _ _ ↦
      (mem_zeroSubspace_iff ..).mpr fun i hi ↦ (hno i hi).elim, finrank_top, hdim] at h2; omega
  refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hji
  have hfin := Submodule.finrank_mono (show zeroSubspace A (signOfFace A F.val) ≤
    LinearMap.ker (A j).1 ⊓ LinearMap.ker (A i).1 from fun v hv ↦
      ⟨(mem_zeroSubspace_iff ..).mp hv j hj, (mem_zeroSubspace_iff ..).mp hv i hi⟩)
  rw [h2, finrank_inf_ker_dim_three hdim hsimple hji] at hfin; omega

private lemma signOfFace_faceOfDim_three_ne_zero [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    (C : FaceOfDim A 3) (i : ι) : signOfFace A C.val i ≠ 0 := fun hi ↦ by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hfin := Submodule.finrank_mono (show zeroSubspace A (signOfFace A C.val) ≤
    LinearMap.ker (A i).1 from fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i hi)
  rw [← faceDim_eq_finrank_zeroSubspace (isCentral_of_simple hsimple), C.property,
    finrank_ker_dim_three hdim hsimple i] at hfin; omega

private lemma eval_zero_of_signOfFace_zero {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A)
    {F : Face A} {x : V} (hx : x ∈ F.val) {i : ι} (hi : signOfFace A F i = 0) : (A i).1 x = 0 :=
  sign_eq_zero_iff.mp <| by
    simpa [signVector_apply, eval_eq_of_isCentral hcent] using
      (congrFun (signOfFace_eq_signVector hx) i).symm.trans hi

private lemma faceDim_faceAt_three_of_ne_zero [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hcent : IsCentral A) {x : V}
    (hne : ∀ j : ι, signVector A x j ≠ 0) : faceDim (faceAt A x).val = 3 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  rw [faceDim_eq_finrank_zeroSubspace hcent, signOfFace_faceAt,
    show zeroSubspace A (signVector A x) = ⊤ from
      eq_top_iff.mpr fun _ _ ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ (hne j hj).elim,
    finrank_top, hdim]

private lemma faceDim_faceAt_two_of_update_zero [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {σ : ι → SignType} (hσ : ∀ j, σ j ≠ 0) {i : ι} {x : V}
    (hx : signVector A x = Function.update σ i 0) : faceDim (faceAt A x).val = 2 := by
  rw [faceDim_eq_finrank_zeroSubspace (isCentral_of_simple hsimple), signOfFace_faceAt, hx,
    show zeroSubspace A (Function.update σ i 0) = LinearMap.ker (A i).1 from le_antisymm
      (fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i (Function.update_self i 0 σ))
      (fun v hv ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
        by_cases hji : j = i
        · exact hji ▸ hv
        · exact (hσ j (Function.update_of_ne hji 0 σ ▸ hj)).elim),
    finrank_ker_dim_three hdim hsimple i]

private def chamberDir (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) (i : ι) : V →ₗ[ℝ] ℝ :=
  if σ i = 1 then (A i).1 else -(A i).1

private lemma ker_chamberDir (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) (i : ι) :
    LinearMap.ker (chamberDir A σ i) = LinearMap.ker (A i).1 := by
  dsimp only [chamberDir]; split_ifs <;> [rfl; (ext v; simp [LinearMap.mem_ker])]

private lemma chamberDir_eq_zero_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) (i : ι)
    (v : V) : chamberDir A σ i v = 0 ↔ (A i).1 v = 0 := by
  dsimp only [chamberDir]; split_ifs <;> simp

private lemma chamberDir_pos_iff {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hcent : IsCentral A)
    {σ : ι → SignType} {i : ι} (hσ : σ i ≠ 0) (x : V) :
    0 < chamberDir A σ i x ↔ signVector A x i = σ i := by
  dsimp only [chamberDir]; cases h : σ i with
  | zero => exact (hσ h).elim
  | pos => simp [signVector_apply, eval_eq_of_isCentral hcent, sign_eq_one_iff]
  | neg => simp [signVector_apply, eval_eq_of_isCentral hcent, sign_eq_neg_one_iff]

private lemma chamberDir_of_neg {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {σ σ' : ι → SignType} {j : ι}
    (hσ : σ j ≠ 0) (h' : σ' j = -σ j) (v : V) : chamberDir A σ' j v = -chamberDir A σ j v := by
  dsimp only [chamberDir]; rw [h']; cases h : σ j with
  | zero => exact (hσ h).elim | pos => simp [SignType.pos_eq_one] | neg => simp

private lemma sign_eq_neg_of_chamberDir_neg {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    {σ : ι → SignType} {j : ι} (hσ : σ j ≠ 0) {v : V} (hv : chamberDir A σ j v < 0) :
    SignType.sign ((A j).1 v) = -σ j := by
  dsimp only [chamberDir] at hv; cases h : σ j with
  | zero => exact (hσ h).elim
  | pos =>
    rw [h] at hv; simp only [SignType.pos_eq_one, ↓reduceIte] at hv
    exact (sign_neg hv).trans rfl
  | neg =>
    rw [h] at hv; simp only [show (SignType.neg : SignType) ≠ 1 by decide, ↓reduceIte,
      LinearMap.neg_apply, neg_lt_zero] at hv; exact (sign_pos hv).trans rfl

private lemma chamber_pos_of_mem [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) {C : FaceOfDim A 3}
    {x : V} (hx : x ∈ C.val.val) (j : ι) : 0 < chamberDir A (signOfFace A C.val) j x :=
  (chamberDir_pos_iff (isCentral_of_simple hsimple)
    (signOfFace_faceOfDim_three_ne_zero hdim hsimple C j) x).mpr
    (congrFun (signOfFace_eq_signVector hx).symm j)

private lemma nonneg_on_wall_of_defining [DecidableEq ι] {g : ι → (V →ₗ[ℝ] ℝ)}
    {I : Finset ι} {i : ι} {x₀ : V} (hx₀ : ∀ j, 0 < g j x₀)
    (hI_def : ∀ x : V, (∀ k ∈ I, 0 < g k x) → ∀ j : ι, 0 < g j x)
    {w : V} (hwi : g i w = 0) (hwI : ∀ k ∈ I.erase i, 0 < g k w) (j : ι) : 0 ≤ g j w := by
  by_contra hneg; push Not at hneg; let s := (-g j w) / (2 * g j x₀)
  have hs : 0 < s := div_pos (neg_pos.mpr hneg) (by linarith [hx₀ j])
  have hpj := hI_def (w + s • x₀) (fun k hk ↦ by
    rw [map_add, map_smul, smul_eq_mul]; by_cases hki : k = i
    · subst hki; rw [hwi, zero_add]; exact mul_pos hs (hx₀ k)
    · exact add_pos (hwI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) (mul_pos hs (hx₀ k))) j
  rw [map_add, map_smul, smul_eq_mul] at hpj
  have : g j w + s * g j x₀ = g j w / 2 := by simp only [s]; field_simp [(hx₀ j).ne']; ring
  linarith

/-- Adjacency between a chamber (`3`-face) `C` and a wall (`2`-face) `W` of a central arrangement
in `ℝ³`: `signOfFace A W.1` is obtained from `signOfFace A C.1` by setting one coordinate `i` to
`0`. -/
def IsAdjWall (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : FaceOfDim A 3)
    (W : FaceOfDim A 2) : Prop := by
  classical exact ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0

theorem isAdjWall_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : FaceOfDim A 3)
    (W : FaceOfDim A 2) [DecidableEq ι] :
    IsAdjWall A C W ↔ ∃ i : ι, signOfFace A W.val = Function.update (signOfFace A C.val) i 0 := by
  classical dsimp only [IsAdjWall]; refine exists_congr fun i ↦ ?_
  simp only [funext_iff, Function.update_apply]; exact forall_congr' fun j ↦ by split_ifs <;> rfl

@[simp, grind =]
theorem isAdjWall_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : FaceOfDim A 3)
    (W : FaceOfDim A 2) :
    IsAdjWall A C W ↔
      ∃ i : ι, signOfFace A W.val i = 0 ∧ ∀ j, j ≠ i →
          signOfFace A W.val j = signOfFace A C.val j := by
  classical rw [isAdjWall_def]
  refine exists_congr fun i ↦ ⟨fun h ↦ ⟨by simpa using congrFun h i,
    fun j hji ↦ by simpa [hji] using congrFun h j⟩, fun ⟨hi, hj⟩ ↦ funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji, hj j hji]

/-- Every `2`-face (wall) `W` of a finite simple central arrangement in `ℝ³` bounds exactly `2`
`3`-faces (chambers). -/
theorem card_adj_chambers_eq_two [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (W : FaceOfDim A 2)
    [DecidablePred fun C : FaceOfDim A 3 ↦ IsAdjWall A C W] :
    (Finset.univ.filter fun C : FaceOfDim A 3 ↦ IsAdjWall A C W).card = 2 := by
  classical
  have hcent := isCentral_of_simple hsimple
  obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_zero_of_faceDim_two hdim hsimple W
  obtain ⟨x, hxW⟩ := W.val.property.1
  have hx_sign : signVector A x = signOfFace A W.val := (signOfFace_eq_signVector hxW).symm
  obtain ⟨v, hv⟩ : ∃ v : V, 0 < (A i₀).1 v := by
    obtain ⟨v₀, hv₀⟩ := exists_eval_ne_zero (isNonzero_of_simple hsimple i₀)
    rcases lt_or_gt_of_ne hv₀ with hlt | hgt
    · exact ⟨-v₀, by rw [map_neg]; linarith⟩
    · exact ⟨v₀, hgt⟩
  have hside : ∀ (w : V) (s : SignType), SignType.sign ((A i₀).1 w) = s → s ≠ 0 →
      ∃ C : FaceOfDim A 3, signOfFace A C.val = Function.update (signOfFace A W.val) i₀ s := by
    intro w s hws hs; obtain ⟨t, -, hpert⟩ := exists_perturb_signVector hcent x w
    have hsign : signVector A (x + t • w) = Function.update (signOfFace A W.val) i₀ s := by
      funext j; rw [hpert j, hx_sign]; by_cases hji : j = i₀
      · subst hji; simp [hi₀, hws]
      · simp [hji, show signOfFace A W.val j ≠ 0 from fun h0 ↦ hji (huniq j h0)]
    refine ⟨⟨faceAt A (x + t • w), faceDim_faceAt_three_of_ne_zero hdim hcent fun j hj ↦ ?_⟩,
      by rw [signOfFace_faceAt, hsign]⟩
    rw [hsign] at hj; by_cases hji : j = i₀
    · exact hs (by rwa [hji, Function.update_self] at hj)
    · exact hji (huniq j (by rwa [Function.update_of_ne hji] at hj))
  obtain ⟨Cp, hCp⟩ := hside v 1 (sign_pos hv) (by decide)
  obtain ⟨Cm, hCm⟩ := hside (-v) (-1) (by rw [map_neg, sign_neg (neg_lt_zero.mpr hv)]) (by decide)
  have hne : Cp ≠ Cm := fun hEq ↦ absurd (by
    have h0 := congrFun (congrArg (fun C : FaceOfDim A 3 ↦ signOfFace A C.val) hEq) i₀
    rwa [hCp, hCm, Function.update_self, Function.update_self] at h0) (by decide)
  rw [show (Finset.univ.filter fun C : FaceOfDim A 3 ↦ IsAdjWall A C W) = {Cp, Cm} from by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, isAdjWall_iff]; constructor
    · rintro ⟨i, hi, hj⟩; obtain rfl := huniq i hi
      have hupd : ∀ (D : FaceOfDim A 3) (s : SignType),
          signOfFace A D.val = Function.update (signOfFace A W.val) i s →
          signOfFace A C.val i = s → C = D := fun D s hD hci ↦ FaceOfDim.ext <|
        signOfFace_injective A <| hD.symm ▸ funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hci
          · rw [Function.update_of_ne hji, hj j hji]
      cases hci : signOfFace A C.val i with
      | zero => exact (signOfFace_faceOfDim_three_ne_zero hdim hsimple C i hci).elim
      | pos => exact Or.inl (hupd Cp 1 hCp hci)
      | neg => exact Or.inr (hupd Cm (-1) hCm hci)
    · rintro (rfl | rfl)
      · exact ⟨i₀, hi₀, fun j hji ↦ by rw [hCp, Function.update_of_ne hji]⟩
      · exact ⟨i₀, hi₀, fun j hji ↦ by rw [hCm, Function.update_of_ne hji]⟩,
    Finset.card_pair hne]

/-- Number of walls (`2`-faces) adjacent to a chamber (`3`-face) `C` of a finite central
arrangement `A` in `ℝ³`. -/
noncomputable def adjWallCount [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (C : FaceOfDim A 3) : ℕ := by
  classical exact (Finset.univ.filter fun W : FaceOfDim A 2 ↦ IsAdjWall A C W).card

theorem adjWallCount_def [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (C : FaceOfDim A 3)
    [DecidablePred fun W : FaceOfDim A 2 ↦ IsAdjWall A C W] :
    adjWallCount A C = (Finset.univ.filter fun W : FaceOfDim A 2 ↦ IsAdjWall A C W).card := by
  classical dsimp only [adjWallCount]; congr 1; ext W; simp

private lemma exists_wall_of_minimal_defining [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {C : FaceOfDim A 3} {x₀ : V} (hx₀ : x₀ ∈ C.val.val) {I : Finset ι} {i : ι} (hiI : i ∈ I)
    (hI_def : ∀ x : V, (∀ k ∈ I, 0 < chamberDir A (signOfFace A C.val) k x) →
      ∀ j : ι, 0 < chamberDir A (signOfFace A C.val) j x)
    (hnot_def : ¬ ∀ x : V, (∀ k ∈ I.erase i, 0 < chamberDir A (signOfFace A C.val) k x) →
      ∀ j : ι, 0 < chamberDir A (signOfFace A C.val) j x) :
    ∃ W : FaceOfDim A 2, signOfFace A W.val = Function.update (signOfFace A C.val) i 0 := by
  have hcent := isCentral_of_simple hsimple; let σ := signOfFace A C.val; let g := chamberDir A σ
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  have hx₀_pos : ∀ j, 0 < g j x₀ := chamber_pos_of_mem hdim hsimple hx₀
  push Not at hnot_def; obtain ⟨y, hyI, j₀, hj₀⟩ := hnot_def
  have hiy : g i y ≤ 0 := by
    by_contra hpos; push Not at hpos
    linarith [hI_def y (fun k hk ↦
      if hki : k = i then hki ▸ hpos else hyI k (Finset.mem_erase.mpr ⟨hki, hk⟩)) j₀]
  let t₀ := g i x₀ / (g i x₀ - g i y); have hden : 0 < g i x₀ - g i y := by linarith [hx₀_pos i]
  have ht₀_pos : 0 < t₀ := div_pos (hx₀_pos i) hden
  have ht₀_le : t₀ ≤ 1 := (div_le_one hden).mpr (by linarith)
  let z : V := (1 - t₀) • x₀ + t₀ • y
  have hgz_i : g i z = 0 := by simp only [z, map_add, map_smul, smul_eq_mul, t₀]; field_simp; ring
  have hgz_I : ∀ k ∈ I.erase i, 0 < g k z := fun k hk ↦ by
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - t₀) (hx₀_pos k).le, mul_pos ht₀_pos (hyI k hk)]
  have hgz_pos : ∀ j : ι, j ≠ i → 0 < g j z := fun j hji ↦ by
    rcases eq_or_lt_of_le (nonneg_on_wall_of_defining hx₀_pos hI_def hgz_i hgz_I j) with h0 | hpos
    · exfalso; obtain ⟨u, hui, huj⟩ := exists_ker_ne hsimple hji.symm
      have hgui : g i u = 0 := (chamberDir_eq_zero_iff A σ i u).mpr hui
      obtain ⟨δ, hδ, hstep⟩ := exists_pos_preserving_step (I.erase i) g hgz_I u
      have h1 := nonneg_on_wall_of_defining hx₀_pos hI_def
        (show g i (z + (1 * δ) • u) = 0 by simp [hgz_i, hgui]) (hstep 1 (by norm_num)) j
      have h2 := nonneg_on_wall_of_defining hx₀_pos hI_def
        (show g i (z + ((-1) * δ) • u) = 0 by simp [hgz_i, hgui]) (hstep (-1) (by norm_num)) j
      simp only [map_add, map_smul, smul_eq_mul, ← h0, zero_add, one_mul, neg_mul] at h1 h2
      exact huj ((chamberDir_eq_zero_iff A σ j u).mp (by nlinarith))
    · exact hpos
  have hsign_z : signVector A z = Function.update σ i 0 := funext fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, signVector_apply, eval_eq_of_isCentral hcent,
        (chamberDir_eq_zero_iff A σ j z).mp hgz_i, sign_zero]
    · rw [Function.update_of_ne hji]
      exact (chamberDir_pos_iff hcent (hC_nz j) z).mp (hgz_pos j hji)
  exact ⟨⟨faceAt A z, faceDim_faceAt_two_of_update_zero hdim hsimple hC_nz hsign_z⟩,
    by rw [signOfFace_faceAt, hsign_z]⟩

private lemma exists_minimal_defining_set [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3)
    (hsimple : IsSimpleCentral A) (hess : IsEssential A) (C : FaceOfDim A 3) :
    let g := chamberDir A (signOfFace A C.val)
    ∃ I : Finset ι, 3 ≤ I.card ∧ I.card ≤ adjWallCount A C ∧
      (∀ x : V, (∀ i ∈ I, 0 < g i x) → ∀ j : ι, 0 < g j x) ∧
      (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V) = ⊥ ∧
      (∀ i ∈ I, ∃ W : FaceOfDim A 2,
        signOfFace A W.val = Function.update (signOfFace A C.val) i 0) := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let σ := signOfFace A C.val; let g := chamberDir A σ
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  obtain ⟨x₀, hx₀⟩ := C.val.property.1; have hx₀_pos : ∀ i, 0 < g i x₀ :=
      chamber_pos_of_mem hdim hsimple hx₀
  let defines : Finset ι → Prop := fun I ↦ ∀ x : V, (∀ i ∈ I, 0 < g i x) → ∀ j : ι, 0 < g j x
  obtain ⟨I, hI_mem, hI_min⟩ := (Finset.univ.filter defines).exists_min_image Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx j ↦ hx j (Finset.mem_univ j)⟩⟩
  have hI_def : defines I := (Finset.mem_filter.mp hI_mem).2
  have hI_inf : (⨅ i ∈ I, LinearMap.ker (g i) : Submodule ℝ V) = ⊥ := by
    rw [eq_bot_iff]; intro v hvI; rw [Submodule.mem_bot]; by_contra hv0
    obtain ⟨j, hjv⟩ : ∃ j : ι, g j v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv0 ((Submodule.mem_bot ℝ).mp <| iInf_ker_eq_bot hess ▸
        (Submodule.mem_iInf _).mpr fun j ↦ ker_chamberDir A σ j ▸ hall j)
    have hxtj := hI_def (x₀ + (-(g j x₀) / g j v) • v) (fun i hi ↦ by
      have hvi : g i v = 0 := LinearMap.mem_ker.mp
        (((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvI i)) hi)
      rw [map_add, map_smul, hvi, smul_zero, add_zero]; exact hx₀_pos i) j
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjv] at hxtj; linarith
  have hI_ge3 : 3 ≤ I.card := by
    have := finrank_le_finrank_iInf_ker_add_card g I; rw [hI_inf, finrank_bot, zero_add] at this
    omega
  have hwall : ∀ i ∈ I, ∃ W : FaceOfDim A 2, signOfFace A W.val = Function.update σ i 0 :=
    fun i hiI ↦ exists_wall_of_minimal_defining hdim hsimple hx₀ hiI hI_def fun hdef ↦ by
      have := hI_min (I.erase i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdef⟩)
      have := Finset.card_erase_lt_of_mem hiI; omega
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  let wOf : ι → FaceOfDim A 2 := fun i ↦
    if hi : i ∈ I then (hwall i hi).choose else (hwall hIne.choose hIne.choose_spec).choose
  have hwOf : ∀ i ∈ I, signOfFace A (wOf i).val = Function.update σ i 0 := fun i hi ↦ by
    simp only [wOf, hi, ↓reduceDIte]; exact (hwall i hi).choose_spec
  refine ⟨I, hI_ge3, ?_, hI_def, hI_inf, hwall⟩; rw [adjWallCount_def]
  calc I.card = (I.image wOf).card := (Finset.card_image_of_injOn fun i₁ hi₁ i₂ hi₂ hEq ↦ by
        by_contra hne; have h0 : signOfFace A (wOf i₁).val i₁ = 0 := by
          rw [hwOf i₁ hi₁, Function.update_self]
        rw [hEq, hwOf i₂ hi₂, Function.update_of_ne hne] at h0; exact hC_nz i₁ h0).symm
    _ ≤ _ := Finset.card_le_card fun W hW ↦ by
        rcases Finset.mem_image.mp hW with ⟨i, hi, rfl⟩
        rw [Finset.mem_filter, isAdjWall_def]; exact ⟨Finset.mem_univ _, ⟨i, hwOf i hi⟩⟩

/-- In a simple essential central arrangement in `ℝ³`, every chamber has at least `3` adjacent
walls. -/
theorem three_le_adjWallCount [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A)
    (C : FaceOfDim A 3) : 3 ≤ adjWallCount A C := by
  classical obtain ⟨_, h3, hle, -, -, -⟩ := exists_minimal_defining_set hdim hsimple hess C
  exact h3.trans hle

/-- In a finite simple essential central arrangement in `ℝ³`,
`3 |FaceOfDim A 3| = 2 |FaceOfDim A 2|` holds if and only if every `3`-face (chamber) has
exactly `3` adjacent `2`-faces (walls). -/
theorem three_mul_card_chambers_eq_two_mul_card_walls_iff [Finite ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    (hess : IsEssential A) :
    3 * Fintype.card (FaceOfDim A 3) = 2 * Fintype.card (FaceOfDim A 2) ↔
      ∀ C : FaceOfDim A 3, adjWallCount A C = 3 := by
  classical
  have hsum : ∑ C : FaceOfDim A 3, adjWallCount A C = 2 * Fintype.card (FaceOfDim A 2) := by
    simp_rw [adjWallCount_def, Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_adj_chambers_eq_two hdim hsimple, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm]
  rw [show 3 * Fintype.card (FaceOfDim A 3) = ∑ _C : FaceOfDim A 3, 3 by simp [mul_comm], ← hsum,
    Finset.sum_eq_sum_iff_of_le fun C _ ↦ three_le_adjWallCount hdim hsimple hess C]
  simp only [Finset.mem_univ, forall_true_left]; exact forall_congr' fun _ ↦ eq_comm

private lemma card_faceOfDim_three_eq [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    (Fintype.card (FaceOfDim A 3) : ℤ) =
      2 - 2 * ((intersectionLines A).card : ℤ) + (Fintype.card (FaceOfDim A 2) : ℤ) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have heul := euler_characteristic_faceOfDim A
  rw [hdim, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, card_faceOfDim_zero_of_isEssential (isCentral_of_simple hsimple) hess,
    card_faceOfDim_one_dim_three hdim hsimple hess] at heul
  norm_num at heul; linarith

private lemma card_intersectionLines_cast [Fintype ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    ((intersectionLines A).card : ℤ) =
      ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (multiplicityCount A k : ℤ) := by
  exact_mod_cast (by
    simpa using sum_intersectionLines_eq_sum_multiplicityCount A (fun _ ↦ (1 : ℕ)) :
      (intersectionLines A).card = ∑ k ∈ Finset.Icc 2 (Fintype.card ι), multiplicityCount A k)

private lemma card_faceOfDim_two_int [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    (Fintype.card (FaceOfDim A 2) : ℤ) =
      2 * ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (k : ℤ) * (multiplicityCount A k : ℤ) := by
  exact_mod_cast card_faceOfDim_two_dim_three hdim hsimple hess

private lemma card_faceOfDim_three_int [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    (Fintype.card (FaceOfDim A 3) : ℤ) =
      2 + 2 * ∑ k ∈ Finset.Icc 2 (Fintype.card ι), ((k : ℤ) - 1) * (multiplicityCount A k : ℤ) := by
  have h3 := card_faceOfDim_three_eq hdim hsimple hess
  have h2 := card_faceOfDim_two_int hdim hsimple hess; have hV := card_intersectionLines_cast A
  have : ∑ k ∈ Finset.Icc 2 (Fintype.card ι), ((k : ℤ) - 1) * (multiplicityCount A k : ℤ) =
      (∑ k ∈ Finset.Icc 2 (Fintype.card ι), (k : ℤ) * (multiplicityCount A k : ℤ)) -
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (multiplicityCount A k : ℤ) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- **Equality case in Melchior's inequality (central `ℝ³` form)**: a finite simple essential
central arrangement `A` in `ℝ³` attains equality `3 = ∑_{k = 2}^{|ι|} (3 - k) t_k(A)` if and
only if every chamber has exactly `3` adjacent walls. -/
theorem melchior_equality_central_iff [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    (3 : ℤ) = ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (3 - (k : ℤ)) * (multiplicityCount A k : ℤ) ↔
      ∀ C : FaceOfDim A 3, adjWallCount A C = 3 := by
  have h3 := card_faceOfDim_three_eq hdim hsimple hess
  have h2 := card_faceOfDim_two_int hdim hsimple hess
  have hsum : ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (3 - (k : ℤ)) * (multiplicityCount A k : ℤ) =
      3 * ((intersectionLines A).card : ℤ) -
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι), (k : ℤ) * (multiplicityCount A k : ℤ) := by
    rw [card_intersectionLines_cast A, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine (?_ : _ ↔ 3 * Fintype.card (FaceOfDim A 3) = 2 * Fintype.card (FaceOfDim A 2)).trans
    (three_mul_card_chambers_eq_two_mul_card_walls_iff hdim hsimple hess)
  have hcast : (3 * Fintype.card (FaceOfDim A 3) = 2 * Fintype.card (FaceOfDim A 2)) ↔
      (3 : ℤ) * (Fintype.card (FaceOfDim A 3) : ℤ) = 2 * (Fintype.card (FaceOfDim A 2) : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hcast, hsum]; constructor <;> intro h <;> linarith

private lemma exists_forall_ne_zero_of_fin_three {S : Type*} [AddCommGroup S] [Module ℝ S]
    (s : Finset (Fin 3)) (φ : Fin 3 → (S →ₗ[ℝ] ℝ)) (hφ : ∀ a ∈ s, φ a ≠ 0) :
    ∃ v : S, ∀ a ∈ s, φ a v ≠ 0 := by
  classical induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb)
    obtain ⟨w, hw⟩ := exists_eval_ne_zero (hφ a (Finset.mem_insert_self a s))
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ
      ((insert a s).image fun b ↦ -(φ b v) / (φ b w))
    refine ⟨v + t • w, fun b hb ↦ ?_⟩; rw [map_add, map_smul, smul_eq_mul]
    by_cases hbw : φ b w = 0
    · rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact (hw hbw).elim
      · rw [hbw, mul_zero, add_zero]; exact hv b hbs
    · exact fun h0 ↦ ht (Finset.mem_image.mpr ⟨b, hb, ((eq_div_iff hbw).mpr (by linarith)).symm⟩)

private lemma adjWallCount_le_three_of_cone [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) {C : FaceOfDim A 3}
    (e : V ≃ₗ[ℝ] (Fin 3 → ℝ)) (hC_eq : C.val.val = {x : V | ∀ k : Fin 3, 0 < e x k}) :
    adjWallCount A C ≤ 3 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent := isCentral_of_simple hsimple; let σ := signOfFace A C.val
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  obtain ⟨x₀, hx₀⟩ := C.val.property.1; have hx₀_e : ∀ k : Fin 3, 0 < e x₀ k := by
      rwa [hC_eq] at hx₀
  let φ : Fin 3 → (V →ₗ[ℝ] ℝ) := fun k ↦ (LinearMap.proj k).comp e.toLinearMap
  have hφ_ker : ∀ W : FaceOfDim A 2, IsAdjWall A C W →
      ∃ i : ι, signOfFace A W.val = Function.update σ i 0 ∧
        ∃ k : Fin 3, LinearMap.ker (A i).1 = LinearMap.ker (φ k) := by
    intro W hW; obtain ⟨i, hiW⟩ := (isAdjWall_def A C W).mp hW; refine ⟨i, hiW, ?_⟩
    have hW_ex0 : ∀ w ∈ W.val.val, ∃ k : Fin 3, e w k = 0 := fun w hw ↦ by
      have hnn : ∀ k : Fin 3, 0 ≤ e w k := fun k ↦ by
        by_contra hneg; push Not at hneg; let t := (-e w k) / (2 * e x₀ k)
        have ht : 0 < t := div_pos (neg_pos.mpr hneg) (by linarith [hx₀_e k])
        have hmem : w + t • x₀ ∈ C.val.val := by
          rw [← faceOfSign_signOfFace A C.val, mem_faceOfSign_iff]; funext j
          rw [signVector_apply, eval_eq_of_isCentral hcent, map_add, map_smul, smul_eq_mul]
          have hxj : SignType.sign ((A j).1 x₀) = σ j := by
            simpa [signVector_apply, eval_eq_of_isCentral hcent] using
              congrFun (signOfFace_eq_signVector hx₀).symm j
          by_cases hji : j = i
          · subst hji
            rw [eval_zero_of_signOfFace_zero hcent hw (by rw [hiW, Function.update_self]),
              zero_add, sign_mul, sign_pos ht, one_mul, hxj]
          · exact sign_add_pos_smul_eq ht (hC_nz j) (by
              have h := congrFun (signOfFace_eq_signVector hw).symm j
              rwa [hiW, Function.update_of_ne hji, signVector_apply,
                eval_eq_of_isCentral hcent] at h) hxj
        have hpos : 0 < e (w + t • x₀) k := (by rwa [hC_eq] at hmem : ∀ m, 0 < e (w + t • x₀) m) k
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpos
        have : e w k + t * e x₀ k = e w k / 2 := by simp only [t]; field_simp [(hx₀_e k).ne']; ring
        linarith
      by_contra hno; push Not at hno
      exact Set.disjoint_left.mp
          (W.val.property.disjoint_of_ne C.val.property fun hEq ↦ hC_nz i <| by
        have h0 : signOfFace A W.val i = 0 := by rw [hiW, Function.update_self]
        rwa [Face.ext hEq] at h0) hw (hC_eq.symm ▸ fun k ↦ lt_of_le_of_ne (hnn k) (Ne.symm (hno k)))
    by_contra hno; push Not at hno; let Ki := LinearMap.ker (A i).1
    have hφ_ne : ∀ k : Fin 3, (φ k).comp Ki.subtype ≠ 0 := fun k h0 ↦ by
      have hk_dim : Module.finrank ℝ (LinearMap.ker (φ k)) = 2 := by
        have := finrank_ker_eq_pred (f := φ k) fun hz ↦ by
          have h1 := LinearMap.congr_fun hz (e.symm (Pi.single k 1)); simp [φ] at h1
        omega
      exact hno k (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦
        LinearMap.mem_ker.mpr (by simpa [φ] using LinearMap.congr_fun h0 ⟨v, hv⟩))
        ((finrank_ker_dim_three hdim hsimple i).trans hk_dim.symm))
    obtain ⟨u, hu⟩ := exists_forall_ne_zero_of_fin_three Finset.univ
      (fun k ↦ (φ k).comp Ki.subtype) (fun k _ ↦ hφ_ne k)
    obtain ⟨w₀, hw₀⟩ := W.val.property.1
    have hu_span : u.val ∈ vectorSpan ℝ W.val.val := by
      rw [vectorSpan_face_eq_zeroSubspace hcent]; exact (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
        by_cases hji : j = i
        · exact hji ▸ u.property
        · exact (hC_nz j (by rwa [hiW, Function.update_of_ne hji] at hj)).elim
    obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face W.val hw₀ hu_span
    obtain ⟨t, ht_in, ht_not⟩ := Set.Infinite.exists_notMem_finset
      (Set.Ioo_infinite (by linarith : -ε < ε))
      (Finset.univ.image fun k : Fin 3 ↦ -(e w₀ k) / e u.val k)
    obtain ⟨k, hk0⟩ := hW_ex0 (w₀ + t • u.val) (hmem t (abs_lt.mpr ht_in))
    have huk : e u.val k ≠ 0 := by simpa [φ] using hu k (Finset.mem_univ k)
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk0
    exact ht_not (Finset.mem_image.mpr
      ⟨k, Finset.mem_univ k, ((eq_div_iff huk).mpr (by linarith)).symm⟩)
  let adjWalls := Finset.univ.filter fun W : FaceOfDim A 2 ↦ IsAdjWall A C W
  let wallK : adjWalls → Fin 3 := fun W ↦
    (hφ_ker W.val (Finset.mem_filter.mp W.property).2).choose_spec.2.choose
  have hinj : Function.Injective wallK := fun W₁ W₂ hEq ↦ by
    have hs₁ := (hφ_ker W₁.val (Finset.mem_filter.mp W₁.property).2).choose_spec
    have hs₂ := (hφ_ker W₂.val (Finset.mem_filter.mp W₂.property).2).choose_spec
    have hker_eq : LinearMap.ker (A (hφ_ker W₁.val (Finset.mem_filter.mp W₁.property).2).choose).1 =
        LinearMap.ker (A (hφ_ker W₂.val (Finset.mem_filter.mp W₂.property).2).choose).1 := by
      have hk1 := hs₁.2.choose_spec
      have hk2 := hs₂.2.choose_spec
      change LinearMap.ker _ = LinearMap.ker (φ (wallK W₁)) at hk1
      change LinearMap.ker _ = LinearMap.ker (φ (wallK W₂)) at hk2
      rw [hk1, hEq, ← hk2]
    have hi_eq := ker_inj_of_simple hsimple hker_eq
    exact Subtype.ext <| FaceOfDim.ext <| signOfFace_injective A <| by rw [hs₁.1, hs₂.1, hi_eq]
  rw [adjWallCount_def, ← Fintype.card_coe]
  exact (Fintype.card_le_of_injective wallK hinj).trans_eq (Fintype.card_fin 3)

/-- **Simplicial chamber characterization**: in a finite simple essential central arrangement in
`ℝ³`, a chamber `C : FaceOfDim A 3` has `3` adjacent walls if and only if `C.1.1` is the open
positive orthant `{x : V | ∀ k : Fin 3, 0 < e x k}` under some linear isomorphism
`e : V ≃ₗ[ℝ] (Fin 3 → ℝ)`. -/
theorem adjWallCount_eq_three_iff_exists_linearEquiv [Finite ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    (hess : IsEssential A) (C : FaceOfDim A 3) :
    adjWallCount A C = 3 ↔
      ∃ e : V ≃ₗ[ℝ] (Fin 3 → ℝ), C.val.val = {x : V | ∀ k : Fin 3, 0 < e x k} := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent := isCentral_of_simple hsimple; let g := chamberDir A (signOfFace A C.val)
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  refine ⟨fun hadj3 ↦ ?_, fun ⟨e, hC_eq⟩ ↦ le_antisymm
    (adjWallCount_le_three_of_cone hdim hsimple e hC_eq)
    (three_le_adjWallCount hdim hsimple hess C)⟩
  obtain ⟨I, hI_ge3, hI_le, hI_def, hI_inf, -⟩ := exists_minimal_defining_set hdim hsimple hess C
  let b : Fin 3 ≃ I := (Finset.equivFinOfCardEq (by omega : I.card = 3)).symm
  let eFun : V →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x k ↦ g (b k) x, map_add' := fun x y ↦ funext fun k ↦ map_add _ x y,
      map_smul' := fun c x ↦ funext fun k ↦ map_smul _ c x }
  have heFun_inj : Function.Injective eFun := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    rw [← hI_inf, Submodule.mem_iInf]; intro i; rw [Submodule.mem_iInf]; intro hiI
    rw [LinearMap.mem_ker]; simpa [eFun] using congrFun hx (b.symm ⟨i, hiI⟩)
  refine ⟨LinearEquiv.ofBijective eFun ⟨heFun_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_fin_fun])).mp heFun_inj⟩, Set.ext fun x ↦ ?_⟩
  rw [← faceOfSign_signOfFace A C.val, mem_faceOfSign_iff, funext_iff]
  refine ⟨fun hx k ↦ (chamberDir_pos_iff hcent (hC_nz (b k).val) x).mpr (hx (b k).val),
    fun hk j ↦ (chamberDir_pos_iff hcent (hC_nz j) x).mp (hI_def x (fun i hi ↦ ?_) j)⟩
  have h := hk (b.symm ⟨i, hi⟩)
  change 0 < g (b (b.symm ⟨i, hi⟩)) x at h; rwa [Equiv.apply_symm_apply] at h

/-- Incidence predicate that a `1`-face (ray) `R` is an extremal ray of a `3`-face (chamber) `C`:
every hyperplane non-vanishing on `R` takes the same sign on `C` as on `R`. -/
def IsExtremalRay (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (R : FaceOfDim A 1) (C : FaceOfDim A 3) : Prop :=
  ∀ j : ι, signOfFace A R.val j ≠ 0 → signOfFace A C.val j = signOfFace A R.val j

theorem isExtremalRay_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (R : FaceOfDim A 1) (C : FaceOfDim A 3) :
    IsExtremalRay A R C ↔
      ∀ j : ι, signOfFace A R.val j ≠ 0 → signOfFace A C.val j = signOfFace A R.val j := Iff.rfl

@[simp, grind =]
theorem isExtremalRay_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (R : FaceOfDim A 1) (C : FaceOfDim A 3) :
    IsExtremalRay A R C ↔
      ∀ j : ι, signOfFace A R.val j ≠ 0 → signOfFace A C.val j = signOfFace A R.val j := Iff.rfl

private lemma card_sign_zero_eq_lineMultiplicity [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hsimple : IsSimpleCentral A) (R : Face A) :
    (Finset.univ.filter fun j : ι ↦ signOfFace A R j = 0).card =
      lineMultiplicity A (zeroSubspace A (signOfFace A R)) := by
  classical
  have hcent := isCentral_of_simple hsimple
  rw [lineMultiplicity_def]; refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  refine ⟨fun hj v hv ↦ (mem_zeroSubspace_iff ..).mp hv j hj, fun hle ↦ ?_⟩
  obtain ⟨x, hx⟩ := R.property.1
  have hx_mem : x ∈ zeroSubspace A (signOfFace A R) := (mem_zeroSubspace_iff ..).mpr fun k hk ↦
    eval_zero_of_signOfFace_zero hcent hx hk
  simpa [signVector_apply, eval_eq_of_isCentral hcent, LinearMap.mem_ker.mp (hle hx_mem)] using
    congrFun (signOfFace_eq_signVector hx) j

private lemma two_mul_mult2_le_card_doubleRays [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A) :
    2 * multiplicityCount A 2 ≤
      (Finset.univ.filter fun R : FaceOfDim A 1 ↦
        lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2).card := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hcent := isCentral_of_simple hsimple
  let dLines := (intersectionLines A).filter fun L ↦ lineMultiplicity A L = 2
  have hex : ∀ L : dLines, ∃ v : V, v ≠ 0 ∧ Module.finrank ℝ L.val = 1 ∧
      ∀ b : Bool, zeroSubspace A (signVector A (if b then v else -v)) = L.val := fun L ↦ by
    obtain ⟨⟨i, j⟩, hij, hEq⟩ :=
      Finset.mem_image.mp (intersectionLines_def A ▸ (Finset.mem_filter.mp L.property).1)
    have hL1 : Module.finrank ℝ L.val = 1 :=
      hEq ▸ finrank_inf_ker_dim_three hdim hsimple (Finset.mem_offDiag.mp hij).2.2
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L.val) fun hb ↦ by
      rw [hb, finrank_bot] at hL1; omega
    have hspan : ℝ ∙ v = L.val := Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv) (by rw [finrank_span_singleton hv0, hL1])
    have hvij : v ∈ LinearMap.ker (A i).1 ⊓ LinearMap.ker (A j).1 := hEq.symm ▸ hv
    refine ⟨v, hv0, hL1, fun b ↦ le_antisymm
      (fun w hw ↦ hEq ▸ ⟨(mem_zeroSubspace_iff ..).mp hw i (by
          rw [signVector_apply, eval_eq_of_isCentral hcent]
          cases b <;> simp [LinearMap.mem_ker.mp hvij.1]),
        (mem_zeroSubspace_iff ..).mp hw j (by
          rw [signVector_apply, eval_eq_of_isCentral hcent]
          cases b <;> simp [LinearMap.mem_ker.mp hvij.2])⟩)
      fun w hw ↦ (mem_zeroSubspace_iff ..).mpr fun k hk ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ hw) with ⟨c, rfl⟩
    rw [signVector_apply, eval_eq_of_isCentral hcent, sign_eq_zero_iff] at hk
    have hkv : (A k).1 v = 0 := by cases b <;> simp_all
    rw [map_smul, hkv, smul_zero]
  let f : dLines × Bool → {R : FaceOfDim A 1 //
      lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2} := fun ⟨L, b⟩ ↦
    ⟨⟨faceAt A (if b then (hex L).choose else -(hex L).choose), by
      rw [faceDim_eq_finrank_zeroSubspace hcent, signOfFace_faceAt, (hex L).choose_spec.2.2 b]
      exact (hex L).choose_spec.2.1⟩,
      by rw [signOfFace_faceAt, (hex L).choose_spec.2.2 b]; exact
          (Finset.mem_filter.mp L.property).2⟩
  have hinj : Function.Injective f := fun ⟨L₁, b₁⟩ ⟨L₂, b₂⟩ hEq ↦ by
    obtain rfl : L₁ = L₂ := Subtype.ext <| by
      have h := congrArg (fun x ↦ zeroSubspace A (signOfFace A x.val.val)) hEq; dsimp only [f] at h
      rwa [signOfFace_faceAt, signOfFace_faceAt, (hex L₁).choose_spec.2.2 b₁,
        (hex L₂).choose_spec.2.2 b₂] at h
    refine Prod.ext rfl ?_; by_contra hb
    obtain ⟨k, hk⟩ : ∃ k : ι, (A k).1 (hex L₁).choose ≠ 0 := by
      by_contra hall; push Not at hall
      exact (hex L₁).choose_spec.1 ((Submodule.mem_bot ℝ).mp (iInf_ker_eq_bot hess ▸
        (Submodule.mem_iInf _).mpr hall))
    have hface := congrFun ((faceAt_eq_iff A _ _).mp (congrArg (fun x ↦ x.val.val) hEq)) k
    cases b₁ <;> cases b₂ <;> first | exact (hb rfl).elim |
      (simp only [Bool.false_eq_true, ↓reduceIte, signVector_apply, eval_eq_of_isCentral hcent,
        map_neg, sign_neg_real] at hface
       rcases lt_or_gt_of_ne hk with h | h <;> [rw [sign_neg h] at hface; rw [sign_pos h] at hface]
       <;> exact absurd hface (by decide))
  rw [multiplicityCount_def, ← Fintype.card_subtype]
  simpa [dLines, Fintype.card_prod, Fintype.card_bool, mul_comm] using
    Fintype.card_le_of_injective f hinj

private lemma card_adj_chambers_of_double_ray [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) {R : FaceOfDim A 1}
    (hmult2 : lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2)
    [DecidablePred fun C : FaceOfDim A 3 ↦ IsExtremalRay A R C] :
    4 ≤ (Finset.univ.filter fun C : FaceOfDim A 3 ↦ IsExtremalRay A R C).card := by
  classical
  have hcent := isCentral_of_simple hsimple
  obtain ⟨i₁, i₂, hi₁₂, hzero_eq⟩ := Finset.card_eq_two.mp
    ((card_sign_zero_eq_lineMultiplicity hsimple R.val).trans hmult2)
  have hzi : ∀ j : ι, signOfFace A R.val j = 0 ↔ j = i₁ ∨ j = i₂ := fun j ↦ by
    simpa using (show j ∈ Finset.univ.filter (fun k : ι ↦ signOfFace A R.val k = 0) ↔
      j ∈ ({i₁, i₂} : Finset ι) by rw [hzero_eq])
  obtain ⟨x, hxR⟩ := R.val.property.1; obtain ⟨u₁, hu₁2, hu₁1⟩ := exists_ker_ne hsimple hi₁₂.symm
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_ker_ne hsimple hi₁₂
  have hx_sign : signVector A x = signOfFace A R.val := (signOfFace_eq_signVector hxR).symm
  have hmk : ∀ p : Bool × Bool, ∃ C : FaceOfDim A 3, IsExtremalRay A R C ∧
      signOfFace A C.val i₁ = (if p.1 then 1 else -1) ∧
      signOfFace A C.val i₂ = (if p.2 then 1 else -1) := fun ⟨b₁, b₂⟩ ↦ by
    let s₁ : ℝ := if b₁ then 1 else -1; let s₂ : ℝ := if b₂ then 1 else -1
    let v : V := (s₁ / (A i₁).1 u₁) • u₁ + (s₂ / (A i₂).1 u₂) • u₂
    have hv1 : (A i₁).1 v = s₁ := by simp [v, hu₂1, div_mul_cancel₀ _ hu₁1]
    have hv2 : (A i₂).1 v = s₂ := by simp [v, hu₁2, div_mul_cancel₀ _ hu₂2]
    obtain ⟨t, -, hpert⟩ := exists_perturb_signVector hcent x v
    have hsign : ∀ j : ι, signVector A (x + t • v) j =
        if j = i₁ then SignType.sign s₁ else if j = i₂ then SignType.sign s₂
        else signOfFace A R.val j := fun j ↦ by
      rw [hpert j, hx_sign]; by_cases hj1 : j = i₁
      · subst hj1; simp [(hzi j).mpr (Or.inl rfl), hv1]
      · by_cases hj2 : j = i₂
        · subst hj2; simp [hj1, (hzi j).mpr (Or.inr rfl), hv2]
        · simp [hj1, hj2, show signOfFace A R.val j ≠ 0 from fun h0 ↦ by
            rcases (hzi j).mp h0 with h | h <;> contradiction]
    refine ⟨⟨faceAt A (x + t • v), faceDim_faceAt_three_of_ne_zero hdim hcent fun j hj ↦ by
        rw [hsign j] at hj; split_ifs at hj with hj1 hj2
        · cases b₁ <;> simp [s₁] at hj
        · cases b₂ <;> simp [s₂] at hj
        · rcases (hzi j).mp hj with h | h <;> contradiction⟩,
      fun j hj ↦ by rw [signOfFace_faceAt, hsign j]
                    simp [show j ≠ i₁ from fun h ↦ hj ((hzi j).mpr (Or.inl h)),
                      show j ≠ i₂ from fun h ↦ hj ((hzi j).mpr (Or.inr h))],
      by rw [signOfFace_faceAt, hsign i₁]; cases b₁ <;> simp [s₁],
      by rw [signOfFace_faceAt, hsign i₂]; cases b₂ <;> simp [s₂, hi₁₂.symm]⟩
  let f : Bool × Bool → {C : FaceOfDim A 3 // IsExtremalRay A R C} := fun p ↦
    ⟨(hmk p).choose, (hmk p).choose_spec.1⟩
  have hinj : Function.Injective f := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hEq ↦ by
    have h1 := congrArg (fun C : {C : FaceOfDim A 3 // IsExtremalRay A R C} ↦
      signOfFace A C.val.val i₁) hEq
    have h2 := congrArg (fun C : {C : FaceOfDim A 3 // IsExtremalRay A R C} ↦
      signOfFace A C.val.val i₂) hEq
    dsimp only [f] at h1 h2
    rw [(hmk (a₁, a₂)).choose_spec.2.1, (hmk (b₁, b₂)).choose_spec.2.1] at h1
    rw [(hmk (a₁, a₂)).choose_spec.2.2, (hmk (b₁, b₂)).choose_spec.2.2] at h2
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
      first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
  rw [← Fintype.card_subtype]; simpa using Fintype.card_le_of_injective f hinj

private lemma double_ray_zeros_subset_defining [Fintype ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {C : FaceOfDim A 3} {I : Finset ι}
    (hI_def : ∀ x : V, (∀ k ∈ I, 0 < chamberDir A (signOfFace A C.val) k x) →
      ∀ j : ι, 0 < chamberDir A (signOfFace A C.val) j x)
    {R : FaceOfDim A 1} (hRC : IsExtremalRay A R C)
    (hRm : lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2) :
    ∃ J : Finset ι, J.card = 2 ∧ J ⊆ I ∧
      (Finset.univ.filter fun j : ι ↦ signOfFace A R.val j = 0) = J := by
  classical
  have hcent := isCentral_of_simple hsimple; let σ := signOfFace A C.val; let g := chamberDir A σ
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  obtain ⟨x₀, hx₀⟩ := C.val.property.1; have hx₀_pos : ∀ j, 0 < g j x₀ :=
      chamber_pos_of_mem hdim hsimple hx₀
  obtain ⟨x, hxR⟩ := R.val.property.1; let ZI := I.filter fun j ↦ signOfFace A R.val j = 0
  have hZI_ge2 : 2 ≤ ZI.card := by
    by_contra hlt; push Not at hlt
    rcases Finset.eq_empty_or_nonempty ZI with hZ0 | ⟨i₀, hi₀⟩
    · have hCmem : x ∈ C.val.val := by
        rw [← faceOfSign_signOfFace A C.val, mem_faceOfSign_iff]; funext j
        exact (chamberDir_pos_iff hcent (hC_nz j) x).mp (hI_def x (fun i hi ↦
          (chamberDir_pos_iff hcent (hC_nz i) x).mpr (by simpa [signOfFace_eq_signVector hxR] using
            (hRC i fun h0 ↦ Finset.notMem_empty i (hZ0 ▸ Finset.mem_filter.mpr ⟨hi, h0⟩)).symm)) j)
      exact Set.disjoint_left.mp (R.val.property.disjoint_of_ne C.val.property fun hEq ↦ by
        have h1 := congrArg faceDim hEq; rw [R.property, C.property] at h1; omega) hxR hCmem
    · have hi₀0 : signOfFace A R.val i₀ = 0 := (Finset.mem_filter.mp hi₀).2
      have hZI_eq : ZI = {i₀} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show ZI.card = 1 by
          have := Finset.card_pos.mpr ⟨i₀, hi₀⟩; omega)
        have ha' : i₀ = a := Finset.mem_singleton.mp (ha ▸ hi₀)
        rwa [ha']
      have hother : ∀ j : ι, j ≠ i₀ → signOfFace A R.val j ≠ 0 := fun j hji hj0 ↦ by
        obtain ⟨u, hui₀, huj⟩ := exists_ker_ne hsimple hji.symm
        obtain ⟨δ, hδ, hstep⟩ := exists_pos_preserving_step (I.erase i₀) g (fun k hk ↦
          (chamberDir_pos_iff hcent (hC_nz k) x).mpr (by simpa [signOfFace_eq_signVector hxR] using
            (hRC k fun h0 ↦ (Finset.mem_erase.mp hk).1 <| Finset.mem_singleton.mp
              (hZI_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hk).2, h0⟩)).symm)) u
        have hgi0 : ∀ s : ℝ, g i₀ (x + (s * δ) • u) = 0 := fun s ↦ by
          rw [chamberDir_eq_zero_iff, map_add, map_smul,
            eval_zero_of_signOfFace_zero hcent hxR hi₀0, hui₀, smul_zero, add_zero]
        have hgjx : g j x = 0 :=
          (chamberDir_eq_zero_iff A σ j x).mpr (eval_zero_of_signOfFace_zero hcent hxR hj0)
        have h1 := nonneg_on_wall_of_defining hx₀_pos hI_def (hgi0 1) (hstep 1 (by norm_num)) j
        have h2 := nonneg_on_wall_of_defining hx₀_pos hI_def (hgi0 (-1))
          (hstep (-1) (by norm_num)) j
        rw [map_add, map_smul, smul_eq_mul, hgjx, zero_add] at h1 h2
        exact huj ((chamberDir_eq_zero_iff A σ j u).mp (by nlinarith))
      have h1 : Module.finrank ℝ (zeroSubspace A (signOfFace A R.val)) = 1 := by
        rw [← faceDim_eq_finrank_zeroSubspace hcent, R.property]
      rw [show zeroSubspace A (signOfFace A R.val) = LinearMap.ker (A i₀).1 from le_antisymm
        (fun v hv ↦ (mem_zeroSubspace_iff ..).mp hv i₀ hi₀0)
        (fun v hv ↦ (mem_zeroSubspace_iff ..).mpr fun j hj ↦ by
          have : j = i₀ := by by_contra hne; exact hother j hne hj
          exact this ▸ hv), finrank_ker_dim_three hdim hsimple i₀] at h1; omega
  have hZ_card2 : (Finset.univ.filter fun j : ι ↦ signOfFace A R.val j = 0).card = 2 := by
    rw [card_sign_zero_eq_lineMultiplicity hsimple, hRm]
  have hZI_sub : ZI ⊆ Finset.univ.filter fun j : ι ↦ signOfFace A R.val j = 0 :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hZI_le : ZI.card ≤ 2 := hZ_card2 ▸ Finset.card_le_card hZI_sub
  exact ⟨ZI, by omega, Finset.filter_subset _ _,
    (Finset.eq_of_subset_of_card_le hZI_sub (by omega)).symm⟩

private lemma exists_wall_of_opp_chamber_from_ray [Fintype ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {C C' : FaceOfDim A 3} {i₀ ir : ι} (hir0 : ir ≠ i₀)
    (hC'_sign : signOfFace A C'.val =
        Function.update (signOfFace A C.val) i₀ (-signOfFace A C.val i₀))
    {R : FaceOfDim A 1} (hRC : IsExtremalRay A R C)
    (hZR : (Finset.univ.filter fun j : ι ↦ signOfFace A R.val j = 0) = {i₀, ir}) :
    ∃ W : FaceOfDim A 2, IsAdjWall A C' W ∧ signOfFace A W.val ir = 0 := by
  classical
  have hcent := isCentral_of_simple hsimple; let σ := signOfFace A C.val; let g := chamberDir A σ
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  obtain ⟨xr, hxrR⟩ := R.val.property.1
  have hxr_sign : signVector A xr = signOfFace A R.val := (signOfFace_eq_signVector hxrR).symm
  have hxr_zero : ∀ j : ι, signOfFace A R.val j = 0 ↔ j = i₀ ∨ j = ir := fun j ↦ by
    simpa using (show j ∈ Finset.univ.filter (fun k : ι ↦ signOfFace A R.val k = 0) ↔
      j ∈ ({i₀, ir} : Finset ι) by rw [hZR])
  obtain ⟨u, hu_ir, hu_i0⟩ : ∃ u : V, (A ir).1 u = 0 ∧ g i₀ u < 0 := by
    obtain ⟨u₀, hu₀_ir, hu₀_i0⟩ := exists_ker_ne hsimple hir0
    rcases lt_or_gt_of_ne ((chamberDir_eq_zero_iff A σ i₀ u₀).not.mpr hu₀_i0) with hlt | hgt
    · exact ⟨u₀, hu₀_ir, hlt⟩
    · exact ⟨-u₀, by rw [map_neg, hu₀_ir, neg_zero], by rw [map_neg]; linarith⟩
  obtain ⟨t, -, hpert⟩ := exists_perturb_signVector hcent xr u
  have hsign_w : signVector A (xr + t • u) = Function.update (signOfFace A C'.val) ir 0 := by
    funext j; rw [hpert j, hxr_sign]; by_cases hjr : j = ir
    · subst hjr; simp [(hxr_zero j).mpr (Or.inr rfl), hu_ir]
    · rw [Function.update_of_ne hjr, hC'_sign]; by_cases hj0 : j = i₀
      · subst hj0; simp only [Function.update_self, (hxr_zero j).mpr (Or.inl rfl), ↓reduceIte]
        exact sign_eq_neg_of_chamberDir_neg (hC_nz j) hu_i0
      · have hnzj : signOfFace A R.val j ≠ 0 := fun h0 ↦ by
          rcases (hxr_zero j).mp h0 with h | h <;> contradiction
        simp only [Function.update_of_ne hj0, hnzj, ↓reduceIte]; exact (hRC j hnzj).symm
  let W : FaceOfDim A 2 := ⟨faceAt A (xr + t • u), faceDim_faceAt_two_of_update_zero hdim hsimple
    (signOfFace_faceOfDim_three_ne_zero hdim hsimple C') hsign_w⟩
  exact ⟨W, (isAdjWall_def A C' W).mpr ⟨ir, by rw [show W.val = faceAt A (xr + t • u) from rfl,
    signOfFace_faceAt, hsign_w]⟩, by rw [show W.val = faceAt A (xr + t • u) from rfl,
    signOfFace_faceAt, hsign_w, Function.update_self]⟩

private lemma opp_chamber_defining_triple [Fintype ι] [DecidableEq ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A)
    (hsimp : ∀ C : FaceOfDim A 3, adjWallCount A C = 3) {C : FaceOfDim A 3}
    {i₀ i₁ i₂ : ι} (hi₁₀ : i₁ ≠ i₀) (hi₂₀ : i₂ ≠ i₀) (hi₁₂ : i₁ ≠ i₂)
    (hW₀_ex : ∃ W : FaceOfDim A 2, signOfFace A W.val = Function.update (signOfFace A C.val) i₀ 0)
    {R₁ R₂ : FaceOfDim A 1} (hR₁C : IsExtremalRay A R₁ C) (hR₂C : IsExtremalRay A R₂ C)
    (hZR₁ : (Finset.univ.filter fun j : ι ↦ signOfFace A R₁.val j = 0) = {i₀, i₁})
    (hZR₂ : (Finset.univ.filter fun j : ι ↦ signOfFace A R₂.val j = 0) = {i₀, i₂}) :
    ∃ C' : FaceOfDim A 3,
      signOfFace A C'.val = Function.update (signOfFace A C.val) i₀ (-signOfFace A C.val i₀) ∧
      ∀ x : V, (∀ k ∈ ({i₀, i₁, i₂} : Finset ι), 0 < chamberDir A (signOfFace A C'.val) k x) →
        ∀ j : ι, 0 < chamberDir A (signOfFace A C'.val) j x := by
  classical
  obtain ⟨W₀, hW₀⟩ := hW₀_ex
  obtain ⟨C', hC'_in, hC'C⟩ := Finset.exists_mem_ne
    (s := Finset.univ.filter fun D : FaceOfDim A 3 ↦ IsAdjWall A D W₀)
    (by rw [card_adj_chambers_eq_two hdim hsimple W₀]; omega) C
  have hC'W : IsAdjWall A C' W₀ := (Finset.mem_filter.mp hC'_in).2
  have hC'_sign : signOfFace A C'.val =
      Function.update (signOfFace A C.val) i₀ (-signOfFace A C.val i₀) := by
    obtain ⟨k, hk⟩ := (isAdjWall_def A C' W₀).mp hC'W
    obtain rfl : k = i₀ := by
      by_contra hne; have h0 : signOfFace A W₀.val i₀ = 0 := by rw [hW₀, Function.update_self]
      rw [hk, Function.update_of_ne (Ne.symm hne)] at h0
      exact signOfFace_faceOfDim_three_ne_zero hdim hsimple C' i₀ h0
    funext j; by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]
      have hne : signOfFace A C'.val j ≠ signOfFace A C.val j := fun hEq ↦ hC'C <| FaceOfDim.ext <|
        signOfFace_injective A <| funext fun m ↦ by
          by_cases hmj : m = j
          · exact hmj ▸ hEq
          · have hmW := congrFun hk m
            rw [hW₀, Function.update_of_ne hmj, Function.update_of_ne hmj] at hmW; exact hmW.symm
      have hnz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C j
      have hnz' := signOfFace_faceOfDim_three_ne_zero hdim hsimple C' j
      cases hσj : signOfFace A C.val j <;> cases hC'j : signOfFace A C'.val j <;>
        simp_all [SignType.pos_eq_one, SignType.neg_eq_neg_one]
    · rw [Function.update_of_ne hjk]; have hjW := congrFun hk j
      rw [hW₀, Function.update_of_ne hjk, Function.update_of_ne hjk] at hjW; exact hjW.symm
  obtain ⟨W₁, hW₁_adj, hW₁_0⟩ :=
    exists_wall_of_opp_chamber_from_ray hdim hsimple hi₁₀ hC'_sign hR₁C hZR₁
  obtain ⟨W₂, hW₂_adj, hW₂_0⟩ :=
    exists_wall_of_opp_chamber_from_ray hdim hsimple hi₂₀ hC'_sign hR₂C hZR₂
  have hW₀_0 : signOfFace A W₀.val i₀ = 0 := by rw [hW₀, Function.update_self]
  have hWne : ∀ {W W' : FaceOfDim A 2} {i i' : ι}, signOfFace A W.val i = 0 →
      signOfFace A W'.val i' = 0 → i ≠ i' → W ≠ W' := fun h1 h2 hne hEq ↦
    hne ((existsUnique_zero_of_faceDim_two hdim hsimple _).unique h1 (hEq ▸ h2))
  have hI_walls : {W₀, W₁, W₂} =
      Finset.univ.filter (fun W : FaceOfDim A 2 ↦ IsAdjWall A C' W) :=
    Finset.eq_of_subset_of_card_le (fun W hW ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hW
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hW with rfl | rfl | rfl <;> assumption)
      (by rw [Finset.card_insert_of_notMem (by simp [hWne hW₀_0 hW₁_0 hi₁₀.symm,
            hWne hW₀_0 hW₂_0 hi₂₀.symm]), Finset.card_pair (hWne hW₁_0 hW₂_0 hi₁₂),
          ← adjWallCount_def A C', hsimp C'])
  obtain ⟨I', hI'_ge3, -, hI'_def, -, hI'_walls⟩ := exists_minimal_defining_set hdim hsimple hess C'
  have hI'_eq : I' = {i₀, i₁, i₂} := Finset.eq_of_subset_of_card_le (fun k hkI' ↦ by
    obtain ⟨W, hWk⟩ := hI'_walls k hkI'
    have hW_adj : W ∈ ({W₀, W₁, W₂} : Finset (FaceOfDim A 2)) :=
      hI_walls.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isAdjWall_def A C' W).mpr ⟨k, hWk⟩⟩
    have hWk0 : signOfFace A W.val k = 0 := by rw [hWk, Function.update_self]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW_adj ⊢
    rcases hW_adj with rfl | rfl | rfl
    · exact Or.inl ((existsUnique_zero_of_faceDim_two hdim hsimple W).unique hWk0 hW₀_0)
    · exact Or.inr (Or.inl ((existsUnique_zero_of_faceDim_two hdim hsimple W).unique hWk0 hW₁_0))
    · exact Or.inr (Or.inr ((existsUnique_zero_of_faceDim_two hdim hsimple W).unique hWk0 hW₂_0)))
    (by rw [Finset.card_insert_of_notMem (by simp [hi₁₀.symm, hi₂₀.symm]), Finset.card_pair hi₁₂]
        exact hI'_ge3)
  exact ⟨C', hC'_sign, hI'_eq ▸ hI'_def⟩

private lemma line_le_ker_of_pos_on_opp_chambers [Finite ι] [DecidableEq ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A)
    {C C' : FaceOfDim A 3} {i₀ i₁ i₂ : ι} (hi₁₀ : i₁ ≠ i₀) (hi₂₀ : i₂ ≠ i₀) (hi₁₂ : i₁ ≠ i₂)
    (hC'_sign : signOfFace A C'.val =
        Function.update (signOfFace A C.val) i₀ (-signOfFace A C.val i₀))
    (hI_def : ∀ x : V, (∀ k ∈ ({i₀, i₁, i₂} : Finset ι), 0 < chamberDir A
        (signOfFace A C.val) k x) →
      ∀ j : ι, 0 < chamberDir A (signOfFace A C.val) j x)
    (hI'_def : ∀ x : V, (∀ k ∈ ({i₀, i₁, i₂} : Finset ι),
      0 < chamberDir A (signOfFace A C'.val) k x) →
      ∀ j : ι, 0 < chamberDir A (signOfFace A C'.val) j x)
    (hI_inf : (⨅ i ∈ ({i₀, i₁, i₂} : Finset ι),
      LinearMap.ker (chamberDir A (signOfFace A C.val) i) : Submodule ℝ V) = ⊥) :
    ∀ j : ι, j ≠ i₀ → LinearMap.ker (A i₁).1 ⊓ LinearMap.ker (A i₂).1 ≤ LinearMap.ker (A j).1 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let σ := signOfFace A C.val; let g := chamberDir A σ; let g' := chamberDir A (signOfFace A C'.val)
  have hC_nz := signOfFace_faceOfDim_three_ne_zero hdim hsimple C
  let L := LinearMap.ker (A i₁).1 ⊓ LinearMap.ker (A i₂).1
  have hL1 : Module.finrank ℝ L = 1 := finrank_inf_ker_dim_three hdim hsimple hi₁₂
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := L) fun hb ↦ by
    rw [hb, finrank_bot] at hL1; omega
  have hy_i0 : (A i₀).1 y ≠ 0 := fun h0 ↦ hy0 ((Submodule.mem_bot ℝ).mp <|
    (show LinearMap.ker (A i₀).1 ⊓ L = ⊥ by
      rw [← hI_inf]; ext v; simp [L, ker_chamberDir, Submodule.mem_iInf]) ▸ ⟨h0, hy⟩)
  obtain ⟨x₀, hx₀⟩ := C.val.property.1; have hx₀_pos : ∀ j, 0 < g j x₀ :=
      chamber_pos_of_mem hdim hsimple hx₀
  intro j hj0
  by_cases hj1 : j = i₁; · exact hj1 ▸ inf_le_left
  by_cases hj2 : j = i₂; · exact hj2 ▸ inf_le_right
  have hj_pos : ∀ t : ℝ, (A i₀).1 (x₀ + t • y) ≠ 0 → 0 < g j (x₀ + t • y) := fun t ht0 ↦ by
    have hi1 : 0 < g i₁ (x₀ + t • y) := by
      rw [map_add, map_smul, (chamberDir_eq_zero_iff A σ i₁ y).mpr hy.1, smul_zero, add_zero]
      exact hx₀_pos i₁
    have hi2 : 0 < g i₂ (x₀ + t • y) := by
      rw [map_add, map_smul, (chamberDir_eq_zero_iff A σ i₂ y).mpr hy.2, smul_zero, add_zero]
      exact hx₀_pos i₂
    by_cases hgt0 : 0 < g i₀ (x₀ + t • y)
    · exact hI_def (x₀ + t • y) (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption) j
    · have hlt0 : g i₀ (x₀ + t • y) < 0 := lt_of_le_of_ne (not_lt.mp hgt0) fun h0 ↦
        ht0 ((chamberDir_eq_zero_iff A σ i₀ _).mp h0)
      have hσ'0 : 0 < g' i₀ (x₀ + t • y) := by
        rw [show g' i₀ (x₀ + t • y) = -g i₀ (x₀ + t • y) from chamberDir_of_neg (hC_nz i₀)
          (by rw [hC'_sign, Function.update_self]) _]; linarith
      have hg'_eq : ∀ k, k ≠ i₀ → g' k = g k := fun k hk ↦ by
        dsimp only [g', g, chamberDir]; rw [hC'_sign, Function.update_of_ne hk]
      have hj' : 0 < g' j (x₀ + t • y) := hI'_def (x₀ + t • y) (fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h <;> rw [h]
        · exact hσ'0
        · change 0 < g' i₁ _; rwa [hg'_eq i₁ hi₁₀]
        · change 0 < g' i₂ _; rwa [hg'_eq i₂ hi₂₀]) j
      rwa [hg'_eq j hj0] at hj'
  have hgjy : g j y = 0 := by
    by_contra hjy_ne
    have hzero : ∀ c : ℝ, c < 0 → (A i₀).1 (x₀ + ((c - g j x₀) / g j y) • y) = 0 := fun c hc ↦ by
      by_contra hne; have hpos := hj_pos ((c - g j x₀) / g j y) hne
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjy_ne] at hpos; linarith
    have h1 := hzero (-1) (by norm_num); have h2 := hzero (-2) (by norm_num)
    rw [map_add, map_smul, smul_eq_mul] at h1 h2
    have hdiff : ((-1 - g j x₀) / g j y - (-2 - g j x₀) / g j y) * (A i₀).1 y = 0 := by linarith
    rw [show (-1 - g j x₀) / g j y - (-2 - g j x₀) / g j y = 1 / g j y by
      field_simp [hjy_ne]; ring] at hdiff
    exact mul_ne_zero (one_div_ne_zero hjy_ne) hy_i0 hdiff
  have hspan : ℝ ∙ y = L := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) (by rw [finrank_span_singleton hy0, hL1])
  exact hspan ▸ Submodule.span_singleton_le_iff_mem _ _ |>.mpr
    (LinearMap.mem_ker.mpr ((chamberDir_eq_zero_iff A σ j y).mp hgjy))

private lemma chamber_at_most_one_double_ray [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A)
    (hsimp : ∀ C : FaceOfDim A 3, adjWallCount A C = 3)
    (hnnp : ∀ L ∈ intersectionLines A, lineMultiplicity A L < Fintype.card ι - 1)
    (C : FaceOfDim A 3)
    [DecidablePred fun R : FaceOfDim A 1 ↦
      IsExtremalRay A R C ∧ lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2] :
    (Finset.univ.filter fun R : FaceOfDim A 1 ↦
      IsExtremalRay A R C ∧
        lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]; intro R₁ hR₁ R₂ hR₂
  rcases Finset.mem_filter.mp hR₁ with ⟨-, hR₁C, hR₁m⟩
  rcases Finset.mem_filter.mp hR₂ with ⟨-, hR₂C, hR₂m⟩; by_contra hRne
  obtain ⟨I, hI_ge3, hI_le, hI_def, hI_inf, hwall⟩ :=
    exists_minimal_defining_set hdim hsimple hess C
  have hI_card : I.card = 3 := by have := hsimp C; omega
  obtain ⟨J₁, hJ₁_card, hJ₁_sub, hJ₁_eq⟩ :=
    double_ray_zeros_subset_defining hdim hsimple hI_def hR₁C hR₁m
  obtain ⟨J₂, hJ₂_card, hJ₂_sub, hJ₂_eq⟩ :=
    double_ray_zeros_subset_defining hdim hsimple hI_def hR₂C hR₂m
  have hJ_ne : J₁ ≠ J₂ := fun hEq ↦ hRne <| FaceOfDim.ext <| signOfFace_injective A <|
      funext fun j ↦ by
    by_cases hj : j ∈ J₁
    · have h1 := (Finset.mem_filter.mp (hJ₁_eq.symm ▸ hj)).2
      have h2 := (Finset.mem_filter.mp (hJ₂_eq.symm ▸ hEq ▸ hj)).2
      rw [h1, h2]
    · rw [← hR₁C j fun h0 ↦ hj (hJ₁_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩),
        ← hR₂C j fun h0 ↦ hj (hEq ▸ hJ₂_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)]
  obtain ⟨i₀, hi₀⟩ : (J₁ ∩ J₂).Nonempty := by
    rw [← Finset.card_pos]; have := Finset.card_le_card (Finset.union_subset hJ₁_sub hJ₂_sub)
    have := Finset.card_union_add_card_inter J₁ J₂; omega
  have hi₀₁ := (Finset.mem_inter.mp hi₀).1; have hi₀₂ := (Finset.mem_inter.mp hi₀).2
  obtain ⟨i₁, hi₁_in, hi₁₀⟩ := Finset.exists_mem_ne (by omega : 1 < J₁.card) i₀
  obtain ⟨i₂, hi₂_in, hi₂₀⟩ := Finset.exists_mem_ne (by omega : 1 < J₂.card) i₀
  have hpair : ∀ {J : Finset ι} {b : ι}, J.card = 2 → i₀ ∈ J → b ∈ J → b ≠ i₀ → J = {i₀, b} :=
    fun hc h1 h2 hne ↦ (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      (by rw [Finset.card_pair hne.symm, hc])).symm
  have hJ₁_pair := hpair hJ₁_card hi₀₁ hi₁_in hi₁₀; have hJ₂_pair := hpair hJ₂_card hi₀₂ hi₂_in hi₂₀
  have hi₁₂ : i₁ ≠ i₂ := fun hEq ↦ hJ_ne (by rw [hJ₁_pair, hJ₂_pair, hEq])
  have hI_triple : I = {i₀, i₁, i₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset (hJ₁_sub hi₀₁) (Finset.insert_subset (hJ₁_sub hi₁_in)
      (Finset.singleton_subset_iff.mpr (hJ₂_sub hi₂_in))))
    (by rw [Finset.card_insert_of_notMem (by simp [hi₁₀.symm, hi₂₀.symm]),
      Finset.card_pair hi₁₂, hI_card])).symm
  obtain ⟨C', hC'_sign, hI'_def⟩ := opp_chamber_defining_triple hdim hsimple hess hsimp hi₁₀ hi₂₀
    hi₁₂ (hwall i₀ (hJ₁_sub hi₀₁)) hR₁C hR₂C (hJ₁_eq.trans hJ₁_pair) (hJ₂_eq.trans hJ₂_pair)
  have hall_ker := line_le_ker_of_pos_on_opp_chambers hdim hsimple hi₁₀ hi₂₀ hi₁₂ hC'_sign
    (hI_triple ▸ hI_def) hI'_def (hI_triple ▸ hI_inf)
  let L := LinearMap.ker (A i₁).1 ⊓ LinearMap.ker (A i₂).1
  have hLin : L ∈ intersectionLines A := intersectionLines_def A ▸ Finset.mem_image.mpr
    ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hi₁₂⟩, rfl⟩
  have hmult_ge : Fintype.card ι - 1 ≤ lineMultiplicity A L := by
    rw [lineMultiplicity_def]
    exact (Finset.card_erase_of_mem (Finset.mem_univ i₀)).symm.trans_le <| Finset.card_le_card
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_ker j (Finset.mem_erase.mp hj).1⟩
  have := hnnp L hLin; omega

/-- **Simplicial triple-point lower bound (central `ℝ³` form)**: if a finite simple essential
central arrangement `A` in `ℝ³` is simplicial (`adjWallCount A C = 3` for every chamber `C`) and
not a near-pencil (`lineMultiplicity A L < Fintype.card ι - 1` for every intersection line `L`),
then `4 + ∑ k ∈ Finset.Icc 5 (Fintype.card ι), (k - 4) * multiplicityCount A k ≤
multiplicityCount A 3`. -/
theorem simplicial_central_triple_point_lower_bound [Fintype ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ}
    (hdim : Module.finrank ℝ V = 3) (hsimple : IsSimpleCentral A) (hess : IsEssential A)
    (hsimp : ∀ C : FaceOfDim A 3, adjWallCount A C = 3)
    (hnnp : ∀ L ∈ intersectionLines A, lineMultiplicity A L < Fintype.card ι - 1) :
    4 + ∑ k ∈ Finset.Icc 5 (Fintype.card ι), (k - 4) * multiplicityCount A k ≤
      multiplicityCount A 3 := by
  classical
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let doubleRays : Finset (FaceOfDim A 1) := Finset.univ.filter fun R : FaceOfDim A 1 ↦
    lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2
  have h8t2 : 8 * multiplicityCount A 2 ≤ Fintype.card (FaceOfDim A 3) := by
    have hdouble_le : 2 * multiplicityCount A 2 ≤ doubleRays.card :=
      two_mul_mult2_le_card_doubleRays hdim hsimple hess
    have hlower : 4 * doubleRays.card ≤
        ∑ R ∈ doubleRays, (Finset.univ.filter fun C : FaceOfDim A 3 ↦ IsExtremalRay A R C).card :=
      (by simp [mul_comm] : 4 * doubleRays.card = ∑ _R ∈ doubleRays, 4).trans_le <|
        Finset.sum_le_sum fun R hR ↦ card_adj_chambers_of_double_ray hdim hsimple
          (Finset.mem_filter.mp hR).2
    have hcard_eq : ∀ C : FaceOfDim A 3,
        (doubleRays.filter fun R ↦ IsExtremalRay A R C).card =
          (Finset.univ.filter fun R : FaceOfDim A 1 ↦
            IsExtremalRay A R C ∧
              lineMultiplicity A (zeroSubspace A (signOfFace A R.val)) = 2).card := fun C ↦ by
      congr 1; ext R
      simp only [doubleRays, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hupper : ∑ C : FaceOfDim A 3,
        (doubleRays.filter fun R ↦ IsExtremalRay A R C).card ≤ Fintype.card (FaceOfDim A 3) :=
      (Finset.sum_le_sum fun C _ ↦ (hcard_eq C).trans_le
        (chamber_at_most_one_double_ray hdim hsimple hess hsimp hnnp C)).trans_eq (by simp)
    have hswap : ∑ R ∈ doubleRays,
        (Finset.univ.filter fun C : FaceOfDim A 3 ↦ IsExtremalRay A R C).card =
        ∑ C : FaceOfDim A 3, (doubleRays.filter fun R ↦ IsExtremalRay A R C).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    omega
  have ht2_le_f3 : 8 * (multiplicityCount A 2 : ℤ) ≤
      2 + 2 * ∑ k ∈ Finset.Icc 2 (Fintype.card ι), ((k : ℤ) - 1) * (multiplicityCount A k : ℤ) := by
    have hz : (8 * multiplicityCount A 2 : ℤ) ≤ (Fintype.card (FaceOfDim A 3) : ℤ) := by
      exact_mod_cast h8t2
    linarith [card_faceOfDim_three_int hdim hsimple hess]
  have hmel := (melchior_equality_central_iff hdim hsimple hess).mpr hsimp
  have hn_ge4 : 4 ≤ Fintype.card ι := by
    have h3 : 3 ≤ Fintype.card ι := by
      have hfin := finrank_le_finrank_iInf_ker_add_card (fun i : ι ↦ (A i).1) Finset.univ
      rw [show (⨅ i ∈ (Finset.univ : Finset ι), LinearMap.ker (A i).1 : Submodule ℝ V) = ⊥ by
        simpa using iInf_ker_eq_bot hess, finrank_bot, zero_add, Finset.card_univ, hdim] at hfin
      exact hfin
    by_contra hlt; push Not at hlt
    obtain ⟨a, _⟩ := Finset.card_pos.mp
      (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset ι).card)
    obtain ⟨b, _, hba⟩ := Finset.exists_mem_ne
      (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset ι).card) a
    have hL : LinearMap.ker (A a).1 ⊓ LinearMap.ker (A b).1 ∈ intersectionLines A :=
      intersectionLines_def A ▸ Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hba.symm⟩, rfl⟩
    have := two_le_lineMultiplicity_of_mem hL; have := hnnp _ hL; omega
  have hsplit : ∀ f : ℕ → ℤ, ∑ k ∈ Finset.Icc 2 (Fintype.card ι), f k =
      f 2 + f 3 + f 4 + ∑ k ∈ Finset.Icc 5 (Fintype.card ι), f k := fun f ↦ by
    rw [show Finset.Icc 2 (Fintype.card ι) =
        insert 2 (insert 3 (insert 4 (Finset.Icc 5 (Fintype.card ι)))) from
        Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  rw [hsplit (fun k ↦ (3 - (k : ℤ)) * (multiplicityCount A k : ℤ))] at hmel
  rw [hsplit (fun k ↦ ((k : ℤ) - 1) * (multiplicityCount A k : ℤ))] at ht2_le_f3
  norm_num at hmel ht2_le_f3
  have hsum_id :
      2 * ∑ k ∈ Finset.Icc 5 (Fintype.card ι), ((k : ℤ) - 1) * (multiplicityCount A k : ℤ) +
        6 * ∑ k ∈ Finset.Icc 5 (Fintype.card ι), (3 - (k : ℤ)) * (multiplicityCount A k : ℤ) =
        -(4 * ∑ k ∈ Finset.Icc 5 (Fintype.card ι),
          ((k : ℤ) - 4) * (multiplicityCount A k : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcombine : (4 : ℤ) + ∑ k ∈ Finset.Icc 5 (Fintype.card ι),
      ((k : ℤ) - 4) * (multiplicityCount A k : ℤ) ≤ (multiplicityCount A 3 : ℤ) := by
    have : (0 : ℤ) ≤ (multiplicityCount A 4 : ℤ) := Nat.cast_nonneg _
    linarith [hmel, ht2_le_f3, hsum_id]
  have hcast_goal :
      ((4 + ∑ k ∈ Finset.Icc 5 (Fintype.card ι), (k - 4) * multiplicityCount A k : ℕ) : ℤ) =
      (4 : ℤ) + ∑ k ∈ Finset.Icc 5 (Fintype.card ι),
        ((k : ℤ) - 4) * (multiplicityCount A k : ℤ) := by
    push_cast; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (by have := (Finset.mem_Icc.mp hk).1; omega)]; norm_num
  exact_mod_cast hcast_goal ▸ hcombine

end CentralSimplicial
end HyperplaneArrangement
