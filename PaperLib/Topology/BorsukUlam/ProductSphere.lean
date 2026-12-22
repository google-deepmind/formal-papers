/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BorsukUlam.AntipodalSphere

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.Manifold.Boundary.OneDimensional

/-!
# Multi-Sphere $(\mathbb{Z}/2\mathbb{Z})^S$-Equivariant Borsuk–Ulam and Walsh Balance Theorems

This module proves Guth's multi-sphere $(\mathbb{Z}/2\mathbb{Z})^S$-equivariant zero theorem on a
product of unit spheres $\prod_{j : \mathrm{Fin}\ S} S^{2^j}$
(`AntipodalSphere.exists_zero_of_zmod2_equivariant_prod_sphere`) and its Walsh–Fourier hypercube
equalization corollary (`AntipodalSphere.exists_walsh_balanced_prod_sphere`), together with the
single-factor base case and a dimension-sharpness counterexample.

## Main declarations

- `AntipodalSphere.boolToZMod2`: canonical map `Bool → Multiplicative (ZMod 2)` sending
  `false ↦ 1` and `true ↦ Multiplicative.ofAdd 1`.
- `AntipodalSphere.exists_zero_of_zmod2_equivariant_prod_sphere`: common zero theorem for
  $(\mathbb{Z}/2\mathbb{Z})^S$-equivariant maps on $\prod_{j : \mathrm{Fin}\ S} S^{2^j}$.
- `AntipodalSphere.exists_walsh_balanced_prod_sphere`: Walsh–Fourier hypercube equalization on
  $\prod_{j : \mathrm{Fin}\ S} S^{2^j}$.
- `AntipodalSphere.exists_zero_prod_sphere_one`: single-factor (`S = 1`) specialization.
- `AntipodalSphere.not_exists_zero_prod_sphere_lower_dim`: sharpness counterexample showing that
  lowering a sphere dimension from $S^1$ to $S^0$ invalidates the common zero property.

## References

* Conrad Crowley, Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*,
  arXiv:2301.06414 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff

namespace AntipodalSphere

/-! ### 1. Boolean Sign Bridge and Flattened Coordinate Space -/

/-- Map `Bool` into `Multiplicative (ZMod 2)` sending `false` to `1` and `true` to the antipodal
generator `Multiplicative.ofAdd 1`. -/
def boolToZMod2 (b : Bool) : Multiplicative (ZMod 2) :=
  if b then Multiplicative.ofAdd (1 : ZMod 2) else 1

/-- At `false`, `boolToZMod2 false = 1`. -/
@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 1 := rfl

/-- At `true`, `boolToZMod2 true = Multiplicative.ofAdd 1`. -/
@[simp]
theorem boolToZMod2_true : boolToZMod2 true = Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- Real sign character composed with `boolToZMod2` sends `true ↦ -1` and `false ↦ 1`. -/
@[simp]
theorem zmod2Sign_boolToZMod2 (b : Bool) :
    zmod2Sign (boolToZMod2 b) = if b then -1 else 1 := by
  cases b
  · exact SignCharacter.zmod2Sign_one
  · exact zmod2Sign_gen

section InternalHelpers

private abbrev FlatIdx (S : ℕ) : Type := Σ j : Fin S, Fin (2 ^ j.val + 1)

private abbrev FlatVec (S : ℕ) : Type := FlatIdx S → ℝ

private abbrev EqIdx (S : ℕ) : Type := Σ j : Fin S, Fin (2 ^ j.val)

private abbrev BlockChoice (S : ℕ) : Type := ∀ j : Fin S, Fin (2 ^ j.val + 1)

private abbrev ParamIdx (S : ℕ) : Type := Fin S ⊕ (EqIdx S × BlockChoice S)

private abbrev ParamSpace (S : ℕ) : Type := ParamIdx S → ℝ

private noncomputable def finTwoPowEquivBool (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private def subsetOfBool {S : ℕ} (j : Fin S) (b : Fin j.val → Bool) : Finset (Fin S) :=
  insert j (Finset.univ.filter fun i : Fin S ↦ ∃ hi : i.val < j.val, b ⟨i.val, hi⟩ = true)

private lemma mem_subsetOfBool_self {S : ℕ} (j : Fin S) (b : Fin j.val → Bool) :
    j ∈ subsetOfBool j b := Finset.mem_insert_self j _

private lemma subsetOfBool_nonempty {S : ℕ} (j : Fin S) (b : Fin j.val → Bool) :
    (subsetOfBool j b).Nonempty := ⟨j, mem_subsetOfBool_self j b⟩

private lemma le_of_mem_subsetOfBool {S : ℕ} {j i : Fin S} {b : Fin j.val → Bool}
    (hi : i ∈ subsetOfBool j b) : i ≤ j := by
  rcases Finset.mem_insert.mp hi with rfl | hmem
  · exact le_rfl
  · exact Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hmem).2.1.le

private lemma lt_of_mem_erase_subsetOfBool {S : ℕ} {j i : Fin S} {b : Fin j.val → Bool}
    (hi : i ∈ (subsetOfBool j b).erase j) : i < j :=
  lt_of_le_of_ne (le_of_mem_subsetOfBool (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)

private def boolOfSubset {S : ℕ} (A : Finset (Fin S)) (j : Fin S) : Fin j.val → Bool :=
  fun k ↦ decide (⟨k.val, k.isLt.trans j.isLt⟩ ∈ A)

private lemma subsetOfBool_boolOfSubset {S : ℕ} {A : Finset (Fin S)} (hA : A.Nonempty) :
    subsetOfBool (A.max' hA) (boolOfSubset A (A.max' hA)) = A := by
  ext i
  simp only [subsetOfBool, boolOfSubset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro (rfl | ⟨_, hmem⟩); exacts [Finset.max'_mem A hA, hmem]
  · exact (eq_or_lt_of_le (Finset.le_max' A i hi)).imp id fun hlt ↦ ⟨hlt, hi⟩

private noncomputable def subsetAt {S : ℕ} (p : EqIdx S) : Finset (Fin S) :=
  subsetOfBool p.1 (finTwoPowEquivBool p.1.val p.2)

private lemma subsetAt_nonempty {S : ℕ} (p : EqIdx S) : (subsetAt p).Nonempty :=
  subsetOfBool_nonempty _ _

private lemma exists_eqIdx_subsetAt_eq {S : ℕ} {A : Finset (Fin S)} (hA : A.Nonempty) :
    ∃ p : EqIdx S, subsetAt p = A :=
  ⟨⟨A.max' hA, (finTwoPowEquivBool (A.max' hA).val).symm (boolOfSubset A (A.max' hA))⟩,
    by simp [subsetAt, subsetOfBool_boolOfSubset hA]⟩

private def smulFlat {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S) : FlatVec S :=
  fun idx ↦ zmod2Sign (ε idx.1) * v idx

private lemma smulFlat_one {S : ℕ} (v : FlatVec S) : smulFlat 1 v = v := by
  ext idx; simp [smulFlat, SignCharacter.zmod2Sign_one]

private lemma smulFlat_mul {S : ℕ} (ε₁ ε₂ : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S) :
    smulFlat (ε₁ * ε₂) v = smulFlat ε₁ (smulFlat ε₂ v) := by
  ext idx
  change zmod2Sign (ε₁ idx.1 * ε₂ idx.1) * v idx =
    zmod2Sign (ε₁ idx.1) * (zmod2Sign (ε₂ idx.1) * v idx)
  rw [zmod2Sign_mul, mul_assoc]

private lemma smulFlat_self {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S) :
    smulFlat ε (smulFlat ε v) = v := by
  ext idx
  have hsq := zmod2Sign_sq (ε idx.1)
  change zmod2Sign (ε idx.1) * (zmod2Sign (ε idx.1) * v idx) = v idx
  linear_combination v idx * hsq

private lemma continuous_smulFlat {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2)) :
    Continuous (smulFlat ε : FlatVec S → FlatVec S) :=
  continuous_pi fun idx ↦ continuous_const.mul (continuous_apply idx)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def sphereProdSet (S : ℕ) : Set (FlatVec S) :=
  {v | ∀ j : Fin S, ∑ c : Fin (2 ^ j.val + 1), (v ⟨j, c⟩) ^ 2 = 1}

private lemma isCompact_sphereProdSet (S : ℕ) : IsCompact (sphereProdSet S) := by
  have hclosed : IsClosed (sphereProdSet S) := by
    simp only [sphereProdSet, Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
  have hsub : sphereProdSet S ⊆ Set.univ.pi fun _ : FlatIdx S ↦ Set.Icc (-1 : ℝ) 1 := by
    rintro v hv ⟨j, c₀⟩ _
    have hsq : (v ⟨j, c₀⟩) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun c : Fin (2 ^ j.val + 1) ↦ (v ⟨j, c⟩) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c₀)).trans_eq (hv j)
    exact abs_le.mp (by simpa using Real.sqrt_le_sqrt hsq)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private noncomputable def toProdSphere {S : ℕ} (v : FlatVec S) (hv : v ∈ sphereProdSet S) :
    ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1) :=
  fun j ↦ ⟨WithLp.toLp 2 (fun c ↦ v ⟨j, c⟩),
    (AntipodalSphere.mem_sphere_iff_sum_sq _).mpr (hv j)⟩

private lemma smulFlat_mem_sphereProdSet {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2))
    {v : FlatVec S} (hv : v ∈ sphereProdSet S) :
    smulFlat ε v ∈ sphereProdSet S := by
  intro j
  have hterm : ∀ c : Fin (2 ^ j.val + 1), (smulFlat ε v ⟨j, c⟩) ^ 2 = (v ⟨j, c⟩) ^ 2 := fun c ↦ by
    dsimp [smulFlat]; rw [mul_pow, zmod2Sign_sq, one_mul]
  simp_rw [hterm]; exact hv j

private lemma toProdSphere_smulFlat {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2))
    {v : FlatVec S} (hv : v ∈ sphereProdSet S) (hεv : smulFlat ε v ∈ sphereProdSet S) :
    toProdSphere (smulFlat ε v) hεv = fun j ↦ ε j • toProdSphere v hv j := by
  funext j; apply AntipodalSphere.ext; intro c
  rw [AntipodalSphere.val_smul_apply]; simp [toProdSphere, smulFlat]

private lemma continuous_toProdSphere {S : ℕ} :
    Continuous (fun v : sphereProdSet S ↦ toProdSphere v.val v.property) := by
  refine continuous_pi fun j ↦ Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun c ↦ (continuous_apply (⟨j, c⟩ : FlatIdx S)).comp continuous_subtypeVal)

/-! ### 2. Equivariant Stone–Weierstrass Polynomial Approximation -/

private lemma contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ∞ (fun v : σ → ℝ ↦ eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (fun v : σ → ℝ ↦ eval v (C r)) = fun _ ↦ r by ext; simp]
    exact contDiff_const
  | add p₁ p₂ h₁ h₂ =>
    rw [show (fun v : σ → ℝ ↦ eval v (p₁ + p₂)) = fun v ↦ eval v p₁ + eval v p₂ by ext; simp]
    exact h₁.add h₂
  | mul_X p₁ i h₁ =>
    rw [show (fun v : σ → ℝ ↦ eval v (p₁ * X i)) = fun v ↦ eval v p₁ * v i by ext; simp]
    exact h₁.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).contDiff

private lemma exists_equivariant_mvPolynomial_near {S : ℕ} (A : Finset (Fin S))
    (g : sphereProdSet S → ℝ) (hg_cont : Continuous g)
    (hg_equiv : ∀ (ε : Fin S → Multiplicative (ZMod 2)) (v : sphereProdSet S),
      g ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε v.property⟩ =
        (∏ j ∈ A, zmod2Sign (ε j)) * g v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : MvPolynomial (FlatIdx S) ℝ,
      (∀ (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S),
        eval (smulFlat ε v) p = (∏ j ∈ A, zmod2Sign (ε j)) * eval v p) ∧
      (∀ v : sphereProdSet S, |eval v.val p - g v| < δ) := by
  classical
  let φ : MvPolynomial (FlatIdx S) ℝ →ₐ[ℝ] C(sphereProdSet S, ℝ) :=
    { toFun := fun p ↦
        ⟨fun v ↦ eval v.val p, (MvPolynomial.continuous_eval p).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun p q ↦ by ext; simp
      commutes' := fun r ↦ by ext; simp }
  have hsep : φ.range.SeparatesPoints := fun v₁ v₂ hne ↦ by
    obtain ⟨idx, hidx⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hne)
    exact ⟨_, ⟨φ (X idx), ⟨X idx, rfl⟩, rfl⟩, by simpa [φ] using hidx⟩
  have _ : CompactSpace (sphereProdSet S) :=
    isCompact_iff_compactSpace.mp (isCompact_sphereProdSet S)
  obtain ⟨f_sub, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints φ.range hsep g hg_cont
      δ hδ
  obtain ⟨p₀, hp₀⟩ := f_sub.property
  let actPoly (ε : Fin S → Multiplicative (ZMod 2)) :
      MvPolynomial (FlatIdx S) ℝ →ₐ[ℝ] MvPolynomial (FlatIdx S) ℝ :=
    aeval fun idx : FlatIdx S ↦ C (zmod2Sign (ε idx.1)) * X idx
  have heval_act : ∀ (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S)
      (q : MvPolynomial (FlatIdx S) ℝ), eval v (actPoly ε q) = eval (smulFlat ε v) q := by
    intro ε v q
    induction q using MvPolynomial.induction_on with
    | C r => simp [actPoly]
    | add q₁ q₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X q₁ idx h₁ => simp [actPoly, smulFlat, h₁]
  let p : MvPolynomial (FlatIdx S) ℝ :=
    C ((2 : ℝ) ^ S)⁻¹ * ∑ ε : Fin S → Multiplicative (ZMod 2),
      C (∏ j ∈ A, zmod2Sign (ε j)) * actPoly ε p₀
  refine ⟨p, fun η v ↦ ?_, fun v ↦ ?_⟩
  · simp only [p, map_mul, eval_C, map_sum, heval_act]
    rw [← mul_assoc, mul_comm (∏ j ∈ A, zmod2Sign (η j)), mul_assoc]
    congr 1; rw [Finset.mul_sum]
    have hη_self : ∀ ε : Fin S → Multiplicative (ZMod 2), ε * η * η = ε := fun ε ↦ by
      ext j
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      simp [Pi.mul_apply, toAdd_mul, add_assoc, h2]
    let ePerm : (Fin S → Multiplicative (ZMod 2)) ≃ (Fin S → Multiplicative (ZMod 2)) :=
      { toFun := (· * η), invFun := (· * η), left_inv := hη_self, right_inv := hη_self }
    refine Fintype.sum_equiv ePerm
      (fun ε ↦ (∏ j ∈ A, zmod2Sign (ε j)) * eval (smulFlat ε (smulFlat η v)) p₀)
      (fun τ ↦ (∏ j ∈ A, zmod2Sign (η j)) *
        ((∏ j ∈ A, zmod2Sign (τ j)) * eval (smulFlat τ v) p₀)) fun ε ↦ ?_
    dsimp [ePerm]; rw [← smulFlat_mul]
    have hchi : (∏ j ∈ A, zmod2Sign (η j)) * (∏ j ∈ A, zmod2Sign (ε j * η j)) =
        ∏ j ∈ A, zmod2Sign (ε j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [zmod2Sign_mul]
      linear_combination zmod2Sign (ε j) * zmod2Sign_sq (η j)
    rw [← mul_assoc, hchi]
  · have hcard : (Fintype.card (Fin S → Multiplicative (ZMod 2)) : ℝ) = (2 : ℝ) ^ S := by
      have hc : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide
      simp [hc]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
    have hg_avg : g v = ((2 : ℝ) ^ S)⁻¹ * ∑ ε : Fin S → Multiplicative (ZMod 2),
        (∏ j ∈ A, zmod2Sign (ε j)) *
          g ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε v.property⟩ := by
      have hterm : ∀ ε : Fin S → Multiplicative (ZMod 2),
          (∏ j ∈ A, zmod2Sign (ε j)) *
            g ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε v.property⟩ = g v := fun ε ↦ by
        rw [hg_equiv ε v, ← mul_assoc, ← Finset.prod_mul_distrib]
        have h1 : (∏ j ∈ A, zmod2Sign (ε j) * zmod2Sign (ε j)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simpa [sq] using zmod2Sign_sq (ε j)
        rw [h1, one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      rw [inv_mul_cancel_left₀ hpos.ne']
    have heval_p : eval v.val p = ((2 : ℝ) ^ S)⁻¹ * ∑ ε : Fin S → Multiplicative (ZMod 2),
        (∏ j ∈ A, zmod2Sign (ε j)) * eval (smulFlat ε v.val) p₀ := by simp [p, heval_act]
    rw [heval_p, hg_avg, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      ← Finset.sum_sub_distrib]
    have hle_each : ∀ ε : Fin S → Multiplicative (ZMod 2),
        |(∏ j ∈ A, zmod2Sign (ε j)) * eval (smulFlat ε v.val) p₀ -
         (∏ j ∈ A, zmod2Sign (ε j)) *
           g ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε v.property⟩| < δ := fun ε ↦ by
      rw [← mul_sub, abs_mul, Finset.abs_prod,
        Finset.prod_eq_one fun j _ ↦ abs_zmod2Sign (ε j), one_mul]
      have hp₀_ap : eval (smulFlat ε v.val) p₀ =
          (f_sub : C(sphereProdSet S, ℝ)) ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε
              v.property⟩ := by
        rw [← hp₀]; rfl
      rw [hp₀_ap]
      simpa [Real.norm_eq_abs] using hnear ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε
          v.property⟩
    have hsum_lt : |∑ ε : Fin S → Multiplicative (ZMod 2),
        ((∏ j ∈ A, zmod2Sign (ε j)) * eval (smulFlat ε v.val) p₀ -
         (∏ j ∈ A, zmod2Sign (ε j)) *
           g ⟨smulFlat ε v.val, smulFlat_mem_sphereProdSet ε v.property⟩)| < (2 : ℝ) ^ S * δ :=
      (Finset.abs_sum_le_sum_abs _ _).trans_lt <|
        (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ε _ ↦ hle_each ε).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
    exact (mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hpos)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' δ)

/-! ### 3. Diagonal Model Map and Perturbed Homotopy System -/

private def baseFlat (S : ℕ) : FlatVec S := fun idx ↦ if idx.2 = 0 then 1 else 0

private lemma baseFlat_mem (S : ℕ) : baseFlat S ∈ sphereProdSet S := fun j ↦ by
  rw [Fin.sum_univ_succ]; simp [baseFlat]

private noncomputable def modelEq {S : ℕ} (v : FlatVec S) (p : EqIdx S) : ℝ :=
  (∏ i ∈ (subsetAt p).erase p.1, v ⟨i, 0⟩) * v ⟨p.1, p.2.succ⟩

private lemma modelEq_smulFlat {S : ℕ} (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S)
    (p : EqIdx S) :
    modelEq (smulFlat ε v) p = (∏ i ∈ subsetAt p, zmod2Sign (ε i)) * modelEq v p := by
  dsimp [modelEq, smulFlat]
  rw [Finset.prod_mul_distrib]
  have hprod := Finset.mul_prod_erase (subsetAt p) (fun i ↦ zmod2Sign (ε i))
    (mem_subsetOfBool_self _ _)
  calc ((∏ i ∈ (subsetAt p).erase p.1, zmod2Sign (ε i)) *
        ∏ i ∈ (subsetAt p).erase p.1, v ⟨i, 0⟩) * (zmod2Sign (ε p.1) * v ⟨p.1, p.2.succ⟩)
      = (zmod2Sign (ε p.1) * ∏ i ∈ (subsetAt p).erase p.1, zmod2Sign (ε i)) *
        ((∏ i ∈ (subsetAt p).erase p.1, v ⟨i, 0⟩) * v ⟨p.1, p.2.succ⟩) := by ring
    _ = (∏ i ∈ subsetAt p, zmod2Sign (ε i)) * modelEq v p := by rw [hprod]; rfl

private lemma eq_smulFlat_baseFlat_of_modelEq_zero {S : ℕ} {v : FlatVec S}
    (hv : v ∈ sphereProdSet S) (hz : ∀ p : EqIdx S, modelEq v p = 0) :
    ∃ ε : Fin S → Multiplicative (ZMod 2), v = smulFlat ε (baseFlat S) := by
  have hall : ∀ n : ℕ, ∀ j : Fin S, j.val = n →
      (∀ c : Fin (2 ^ j.val), v ⟨j, c.succ⟩ = 0) ∧ (v ⟨j, 0⟩) ^ 2 = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hjn
      have hsucc : ∀ c : Fin (2 ^ j.val), v ⟨j, c.succ⟩ = 0 := fun c ↦ by
        have hprod_ne : (∏ i ∈ (subsetAt ⟨j, c⟩).erase j, v ⟨i, 0⟩) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
            have hsq1 := (ih i.val (hjn ▸ lt_of_mem_erase_subsetOfBool hi) i rfl).2
            intro h0; rw [h0] at hsq1; norm_num at hsq1
        exact (mul_eq_zero.mp (hz ⟨j, c⟩)).resolve_left hprod_ne
      have hs := hv j; rw [Fin.sum_univ_succ] at hs
      exact ⟨hsucc, by simpa [hsucc] using hs⟩
  refine ⟨fun j ↦ realSignToZMod2 (v ⟨j, 0⟩), ?_⟩
  ext ⟨j, c⟩
  obtain ⟨hsucc, hsq⟩ := hall j.val j rfl
  refine Fin.cases ?_ (fun c' ↦ ?_) c
  · simp only [smulFlat, baseFlat, ↓reduceIte, mul_one]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · rw [h1, SignCharacter.realSignToZMod2_of_pos zero_lt_one, SignCharacter.zmod2Sign_one]
    · rw [h1, SignCharacter.realSignToZMod2_of_neg neg_one_lt_zero, zmod2Sign_gen]
  · simp [smulFlat, baseFlat, Fin.succ_ne_zero, hsucc c']

private noncomputable def homotopySys {S : ℕ} (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ)
    (param : ParamSpace S) (tv : ℝ × FlatVec S) : FlatIdx S → ℝ :=
  fun idx ↦ Fin.cases
    (((∑ c : Fin (2 ^ idx.1.val + 1), (tv.2 ⟨idx.1, c⟩) ^ 2) - 1) / 2 -
      tv.1 * (1 - tv.1) * param (Sum.inl idx.1))
    (fun c ↦
      (1 - tv.1) * modelEq tv.2 ⟨idx.1, c⟩ + tv.1 * eval tv.2 (q ⟨idx.1, c⟩) +
        tv.1 * (1 - tv.1) * ∑ γ : BlockChoice S,
          param (Sum.inr (⟨idx.1, c⟩, γ)) * ∏ i ∈ subsetAt ⟨idx.1, c⟩, tv.2 ⟨i, γ i⟩)
    idx.2

private lemma contDiff_finset_prod {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change ContDiff ℝ ∞ (fun _ : α ↦ (1 : ℝ))
    exact contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_flatCoord {S : ℕ} (idx : FlatIdx S) :
    ContDiff ℝ ∞ (fun v : FlatVec S ↦ v idx) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FlatIdx S ↦ ℝ) idx).contDiff

private lemma hasFDerivAt_apply_pi {α ι : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    [Finite ι] {f : α → ι → ℝ} {f' : α →L[ℝ] (ι → ℝ)} {x : α} (hf : HasFDerivAt f f' x) (i : ι) :
    HasFDerivAt (fun y ↦ f y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp f') x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
    (x := f x)).comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma contDiff_homotopySys {S : ℕ} (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ)
    (param : ParamSpace S) : ContDiff ℝ ∞ (homotopySys q param) := by
  refine contDiff_pi.mpr fun ⟨j, c₀⟩ ↦ Fin.cases ?_ (fun c ↦ ?_) c₀
  · dsimp only [homotopySys, Fin.cases_zero]; fun_prop
  · dsimp only [homotopySys, Fin.cases_succ]
    have hq_smooth : ContDiff ℝ ∞ (fun tv : ℝ × FlatVec S ↦ eval tv.2 (q ⟨j, c⟩)) :=
      (contDiff_eval_mvPolynomial (q ⟨j, c⟩)).comp contDiff_snd
    have hmod_smooth : ContDiff ℝ ∞ (fun tv : ℝ × FlatVec S ↦ modelEq tv.2 ⟨j, c⟩) :=
      (contDiff_finset_prod _ fun i _ ↦ (contDiff_flatCoord ⟨i, 0⟩).comp contDiff_snd).mul
        ((contDiff_flatCoord ⟨j, c.succ⟩).comp contDiff_snd)
    refine (((contDiff_const.sub contDiff_fst).mul hmod_smooth).add
      (contDiff_fst.mul hq_smooth)).add
      ((contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul
        (ContDiff.sum fun γ _ ↦ contDiff_const.mul
          (contDiff_finset_prod _ fun i _ ↦ (contDiff_flatCoord ⟨i, γ i⟩).comp contDiff_snd)))

private lemma homotopySys_smulFlat {S : ℕ} {q : EqIdx S → MvPolynomial (FlatIdx S) ℝ}
    (hq : ∀ (p : EqIdx S) (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S),
      eval (smulFlat ε v) (q p) = (∏ i ∈ subsetAt p, zmod2Sign (ε i)) * eval v (q p))
    (param : ParamSpace S) (ε : Fin S → Multiplicative (ZMod 2)) (t : ℝ) (v : FlatVec S) :
    homotopySys q param (t, smulFlat ε v) = 0 ↔ homotopySys q param (t, v) = 0 := by
  have hdir : ∀ (η : Fin S → Multiplicative (ZMod 2)) (w : FlatVec S),
      homotopySys q param (t, w) = 0 → homotopySys q param (t, smulFlat η w) = 0 := by
    intro η w hw
    ext ⟨j, c₀⟩
    refine Fin.cases ?_ (fun c ↦ ?_) c₀
    · have hw_idx := congrFun hw ⟨j, 0⟩
      simp only [homotopySys, Fin.cases_zero, Pi.zero_apply] at hw_idx ⊢
      have hsq : ∀ c : Fin (2 ^ j.val + 1), (smulFlat η w ⟨j, c⟩) ^ 2 = (w ⟨j, c⟩) ^ 2 := fun c ↦ by
        dsimp [smulFlat]; rw [mul_pow, zmod2Sign_sq, one_mul]
      simp_rw [hsq]; exact hw_idx
    · have hw_idx := congrFun hw ⟨j, c.succ⟩
      simp only [homotopySys, Fin.cases_succ, Pi.zero_apply] at hw_idx ⊢
      rw [modelEq_smulFlat, hq ⟨j, c⟩ η w]
      have hpert : (∑ γ : BlockChoice S,
          param (Sum.inr (⟨j, c⟩, γ)) * ∏ i ∈ subsetAt ⟨j, c⟩, smulFlat η w ⟨i, γ i⟩) =
          (∏ i ∈ subsetAt ⟨j, c⟩, zmod2Sign (η i)) * ∑ γ : BlockChoice S,
            param (Sum.inr (⟨j, c⟩, γ)) * ∏ i ∈ subsetAt ⟨j, c⟩, w ⟨i, γ i⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        dsimp [smulFlat]; rw [Finset.prod_mul_distrib]; ring
      rw [hpert]; linear_combination (∏ i ∈ subsetAt ⟨j, c⟩, zmod2Sign (η i)) * hw_idx
  exact ⟨fun h ↦ by simpa [smulFlat_self] using hdir ε (smulFlat ε v) h, hdir ε v⟩

private lemma fderiv_snd_homotopySys_zero_baseFlat {S : ℕ}
    (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ) (param : ParamSpace S) :
    HasFDerivAt (fun v : FlatVec S ↦ homotopySys q param (0, v))
      (ContinuousLinearMap.id ℝ (FlatVec S)) (baseFlat S) := by
  let proj : FlatIdx S → (FlatVec S →L[ℝ] ℝ) :=
    fun idx ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FlatIdx S ↦ ℝ) idx
  have hpi : HasFDerivAt (fun v : FlatVec S ↦ homotopySys q param (0, v))
      (ContinuousLinearMap.pi proj) (baseFlat S) := by
    refine hasFDerivAt_pi.mpr fun ⟨j, c₀⟩ ↦ Fin.cases ?_ (fun c ↦ ?_) c₀
    · have heq : (fun v : FlatVec S ↦ homotopySys q param (0, v) ⟨j, 0⟩) =
          fun v ↦ (1 / 2 : ℝ) * ((∑ c' : Fin (2 ^ j.val + 1), v ⟨j, c'⟩ * v ⟨j, c'⟩) - 1) := by
        ext v; simp [homotopySys, sq]; ring
      rw [heq]
      have h1 : HasFDerivAt
          (fun v : FlatVec S ↦ ∑ c' : Fin (2 ^ j.val + 1), v ⟨j, c'⟩ * v ⟨j, c'⟩)
          (∑ c' : Fin (2 ^ j.val + 1), (baseFlat S ⟨j, c'⟩ • proj ⟨j, c'⟩ +
            baseFlat S ⟨j, c'⟩ • proj ⟨j, c'⟩)) (baseFlat S) :=
        (HasFDerivAt.sum fun c' _ ↦
          ((proj ⟨j, c'⟩).hasFDerivAt (x := baseFlat S)).mul
            ((proj ⟨j, c'⟩).hasFDerivAt (x := baseFlat S))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v ↦ by simp [proj])
      exact ((h1.sub (hasFDerivAt_const (1 : ℝ) (baseFlat S))).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by
          simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, sub_zero]
          rw [Fin.sum_univ_succ]
          simp [proj, baseFlat, Fin.succ_ne_zero]; ring)
    · have heq : (fun v : FlatVec S ↦ homotopySys q param (0, v) ⟨j, c.succ⟩) =
          fun v ↦ (∏ i ∈ (subsetAt ⟨j, c⟩).erase j, v ⟨i, 0⟩) * v ⟨j, c.succ⟩ := by
        ext v; simp [homotopySys, modelEq]
      rw [heq]
      have hprod_val : (∏ i ∈ (subsetAt ⟨j, c⟩).erase j, baseFlat S ⟨i, 0⟩) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [baseFlat]
      have hv_val : baseFlat S ⟨j, c.succ⟩ = 0 := by simp [baseFlat, Fin.succ_ne_zero]
      have hdiff_prod : DifferentiableAt ℝ
          (fun v : FlatVec S ↦ ∏ i ∈ (subsetAt ⟨j, c⟩).erase j, v ⟨i, 0⟩) (baseFlat S) :=
        ((contDiff_finset_prod _ fun i _ ↦ contDiff_flatCoord ⟨i, 0⟩).contDiffAt
          |>.differentiableAt (by simp))
      exact (hdiff_prod.hasFDerivAt.mul (proj ⟨j, c.succ⟩).hasFDerivAt).congr_fderiv
        (by ext w; simp [proj, hprod_val, hv_val])
  exact hpi.congr_fderiv (by ext w idx; rfl)

/-! ### 4. Parametric Sard Regularity on `(0, 1)` -/

private lemma exists_regular_param {S : ℕ} (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ) :
    ∃ param : ParamSpace S,
      (∀ j : Fin S, |param (Sum.inl j)| < 1 / 4) ∧
      ∀ (t : ℝ) (v : FlatVec S), 0 < t → t < 1 → homotopySys q param (t, v) = 0 →
        Function.Surjective (fderiv ℝ (homotopySys q param) (t, v)) := by
  classical
  let RestIdx (γ₀ : BlockChoice S) := {pγ : EqIdx S × BlockChoice S // pγ.2 ≠ γ₀}
  let RestSpace (γ₀ : BlockChoice S) := RestIdx γ₀ → ℝ
  let Dom (γ₀ : BlockChoice S) := (ℝ × FlatVec S) × RestSpace γ₀
  let W (γ₀ : BlockChoice S) : Set (Dom γ₀) :=
    {x | x.1.1 * (1 - x.1.1) ≠ 0 ∧ ∀ j : Fin S, x.1.2 ⟨j, γ₀ j⟩ ≠ 0}
  let solveR (tv : ℝ × FlatVec S) (j : Fin S) : ℝ :=
    (((∑ c : Fin (2 ^ j.val + 1), (tv.2 ⟨j, c⟩) ^ 2) - 1) / 2) / (tv.1 * (1 - tv.1))
  let solveLam (γ₀ : BlockChoice S) (tv : ℝ × FlatVec S) (rest : RestSpace γ₀)
      (p : EqIdx S) : ℝ :=
    -((1 - tv.1) * modelEq tv.2 p + tv.1 * eval tv.2 (q p) +
        tv.1 * (1 - tv.1) * ∑ γ' : {γ : BlockChoice S // γ ≠ γ₀},
          rest ⟨(p, γ'.val), γ'.property⟩ * ∏ i ∈ subsetAt p, tv.2 ⟨i, γ'.val i⟩) /
      (tv.1 * (1 - tv.1) * ∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩)
  let solveMap (γ₀ : BlockChoice S) (x : Dom γ₀) : ParamSpace S := fun idx ↦
    match idx with
    | Sum.inl j => solveR x.1 j
    | Sum.inr pγ => if h : pγ.2 = γ₀ then solveLam γ₀ x.1 x.2 pγ.1 else x.2 ⟨pγ, h⟩
  have hsolve_smooth : ∀ (γ₀ : BlockChoice S), ∀ x ∈ W γ₀,
      ContDiffAt ℝ ∞ (solveMap γ₀) x := by
    intro γ₀ x ⟨ht_ne, hv_ne⟩
    have ht_cd : ContDiff ℝ ∞ (fun y : Dom γ₀ ↦ y.1.1) := contDiff_fst.comp contDiff_fst
    have hv_cd : ∀ idx : FlatIdx S, ContDiff ℝ ∞ (fun y : Dom γ₀ ↦ y.1.2 idx) :=
      fun idx ↦ (contDiff_flatCoord idx).comp (contDiff_snd.comp contDiff_fst)
    have hprod_ne : ∀ p : EqIdx S, (∏ i ∈ subsetAt p, x.1.2 ⟨i, γ₀ i⟩) ≠ 0 := fun p ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hv_ne i
    refine contDiffAt_pi.mpr fun idx ↦ ?_
    cases idx with
    | inl j =>
      exact (((ContDiff.sum fun c _ ↦ (hv_cd ⟨j, c⟩).pow 2).sub contDiff_const
        |>.div_const 2).contDiffAt).div
        (ht_cd.mul (contDiff_const.sub ht_cd)).contDiffAt ht_ne
    | inr pγ =>
      by_cases h : pγ.2 = γ₀
      · simp only [solveMap, h, ↓reduceDIte]
        have hq_cd : ContDiff ℝ ∞ (fun y : Dom γ₀ ↦ eval y.1.2 (q pγ.1)) :=
          (contDiff_eval_mvPolynomial (q pγ.1)).comp (contDiff_snd.comp contDiff_fst)
        have hmod_cd : ContDiff ℝ ∞ (fun y : Dom γ₀ ↦ modelEq y.1.2 pγ.1) :=
          (contDiff_finset_prod _ fun i _ ↦ hv_cd ⟨i, 0⟩).mul (hv_cd ⟨pγ.1.1, pγ.1.2.succ⟩)
        have hnum_cd : ContDiff ℝ ∞ (fun y : Dom γ₀ ↦
            -((1 - y.1.1) * modelEq y.1.2 pγ.1 + y.1.1 * eval y.1.2 (q pγ.1) +
              y.1.1 * (1 - y.1.1) * ∑ γ' : {γ : BlockChoice S // γ ≠ γ₀},
                y.2 ⟨(pγ.1, γ'.val), γ'.property⟩ * ∏ i ∈ subsetAt pγ.1, y.1.2 ⟨i, γ'.val i⟩)) :=
          (((contDiff_const.sub ht_cd).mul hmod_cd).add (ht_cd.mul hq_cd) |>.add
            ((ht_cd.mul (contDiff_const.sub ht_cd)).mul (ContDiff.sum fun γ' _ ↦
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RestIdx γ₀ ↦ ℝ)
                ⟨(pγ.1, γ'.val), γ'.property⟩).contDiff.comp contDiff_snd).mul
                (contDiff_finset_prod _ fun i _ ↦ hv_cd ⟨i, γ'.val i⟩)))).neg
        have hden_cd : ContDiff ℝ ∞ (fun y : Dom γ₀ ↦
            y.1.1 * (1 - y.1.1) * ∏ i ∈ subsetAt pγ.1, y.1.2 ⟨i, γ₀ i⟩) :=
          (ht_cd.mul (contDiff_const.sub ht_cd)).mul
            (contDiff_finset_prod _ fun i _ ↦ hv_cd ⟨i, γ₀ i⟩)
        exact hnum_cd.contDiffAt.div hden_cd.contDiffAt (mul_ne_zero ht_ne (hprod_ne pγ.1))
      · simp only [solveMap, h, ↓reduceDIte]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RestIdx γ₀ ↦ ℝ)
          ⟨pγ, h⟩).contDiff.comp contDiff_snd).contDiffAt
  let BadAll : Set (ParamSpace S) := ⋃ γ₀ : BlockChoice S,
    solveMap γ₀ '' (W γ₀ ∩ {x | ¬ Function.Surjective (fderiv ℝ (solveMap γ₀) x)})
  have hBadAll_null : volume BadAll = 0 := measure_iUnion_null fun γ₀ ↦
    TauCeti.addHaar_image_criticalPoints_eq_zero volume (hsolve_smooth γ₀) (by simp)
  let Box : Set (ParamSpace S) := Set.univ.pi fun idx ↦
    match idx with
    | Sum.inl _ => Set.Ioo (-1 / 4 : ℝ) (1 / 4)
    | Sum.inr _ => Set.univ
  have hBox_pos : volume Box ≠ 0 := by
    rw [volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_
    cases idx with
    | inl _ => rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    | inr _ => exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty
  have hne : (Box ∩ BadAllᶜ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hBox_pos (measure_mono_null (fun y hy ↦ by_contra fun hn ↦
      Set.notMem_empty y (hemp ▸ ⟨hy, hn⟩)) hBadAll_null)
  obtain ⟨param, hparam_box, hparam_good⟩ := hne
  have hr_lt : ∀ j : Fin S, |param (Sum.inl j)| < 1 / 4 := fun j ↦ by
    have hj : param (Sum.inl j) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
      hparam_box (Sum.inl j) (Set.mem_univ _)
    exact abs_lt.mpr ⟨by linarith [hj.1], hj.2⟩
  refine ⟨param, hr_lt, ?_⟩
  intro t v ht0 ht1 hzero
  have ht_ne : t * (1 - t) ≠ 0 := mul_ne_zero ht0.ne' (sub_pos.mpr ht1).ne'
  have hex_c : ∀ j : Fin S, ∃ c : Fin (2 ^ j.val + 1), v ⟨j, c⟩ ≠ 0 := fun j ↦ by
    by_contra hall0; push Not at hall0
    have h0 := congrFun hzero ⟨j, 0⟩
    simp only [homotopySys, Fin.cases_zero, hall0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, zero_sub, Pi.zero_apply] at h0
    have hrj := abs_lt.mp (hr_lt j)
    have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hprod_pos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    nlinarith
  choose γ₀ hγ₀ using hex_c
  let rest₀ : RestSpace γ₀ := fun idx ↦ param (Sum.inr idx.val)
  let x₀ : Dom γ₀ := ((t, v), rest₀)
  have hx₀_W : x₀ ∈ W γ₀ := ⟨ht_ne, hγ₀⟩
  have hsplit_sum : ∀ (p : EqIdx S) (w : FlatVec S),
      (∑ γ : BlockChoice S, param (Sum.inr (p, γ)) * ∏ i ∈ subsetAt p, w ⟨i, γ i⟩) =
        param (Sum.inr (p, γ₀)) * (∏ i ∈ subsetAt p, w ⟨i, γ₀ i⟩) +
        ∑ γ' : {γ : BlockChoice S // γ ≠ γ₀},
          param (Sum.inr (p, γ'.val)) * ∏ i ∈ subsetAt p, w ⟨i, γ'.val i⟩ := fun p w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ₀)]
    congr 1
    exact (Finset.sum_bij (fun (γ' : {γ : BlockChoice S // γ ≠ γ₀}) _ ↦ γ'.val)
      (fun γ' _ ↦ Finset.mem_erase.mpr ⟨γ'.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun γ hmem ↦ ⟨⟨γ, (Finset.mem_erase.mp hmem).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  have hprod_ne : ∀ p : EqIdx S, (∏ i ∈ subsetAt p, v ⟨i, γ₀ i⟩) ≠ 0 := fun p ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hγ₀ i
  have hsolve_eq : solveMap γ₀ x₀ = param := by
    ext idx; cases idx with
    | inl j =>
      have h0 := congrFun hzero ⟨j, 0⟩
      simp only [homotopySys, Fin.cases_zero, Pi.zero_apply] at h0
      dsimp [solveMap, solveR, x₀]; rw [div_eq_iff ht_ne]; linarith
    | inr pγ =>
      rcases pγ with ⟨p, γ⟩; dsimp [solveMap, x₀, rest₀]
      split_ifs with hγ
      · rw [hγ]
        have hp0 := congrFun hzero ⟨p.1, p.2.succ⟩
        simp only [homotopySys, Fin.cases_succ, Pi.zero_apply] at hp0
        rw [hsplit_sum p v] at hp0; dsimp [solveLam]
        rw [div_eq_iff (mul_ne_zero ht_ne (hprod_ne p))]; linarith
      · rfl
  have hsurj_solve : Function.Surjective (fderiv ℝ (solveMap γ₀) x₀) := fun y ↦ by
    by_contra hns; push Not at hns
    exact hparam_good (Set.mem_iUnion.mpr ⟨γ₀, x₀, ⟨hx₀_W, fun hs ↦ by
      obtain ⟨u, hu⟩ := hs y; exact hns u hu⟩, hsolve_eq⟩)
  intro b_target
  let target : ParamSpace S := fun idx ↦
    match idx with
    | Sum.inl j => b_target ⟨j, 0⟩ / (t * (1 - t))
    | Sum.inr pγ =>
        if pγ.2 = γ₀ then
          -b_target ⟨pγ.1.1, pγ.1.2.succ⟩ / (t * (1 - t) * ∏ i ∈ subsetAt pγ.1, v ⟨i, γ₀ i⟩)
        else 0
  obtain ⟨⟨dw, drest⟩, hdw⟩ := hsurj_solve target
  have hd_solve : HasFDerivAt (solveMap γ₀) (fderiv ℝ (solveMap γ₀) x₀) x₀ :=
    ((hsolve_smooth γ₀ x₀ hx₀_W).differentiableAt (by simp)).hasFDerivAt
  have hdrest_zero : drest = 0 := by
    ext ⟨pγ, hγ⟩
    have hcomp := hasFDerivAt_apply_pi hd_solve (Sum.inr pγ)
    have heq_proj : (fun x : Dom γ₀ ↦ solveMap γ₀ x (Sum.inr pγ)) = fun x ↦ x.2 ⟨pγ, hγ⟩ := by
      ext x; simp [solveMap, hγ]
    rw [heq_proj] at hcomp
    have hlin := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RestIdx γ₀ ↦ ℝ) ⟨pγ, hγ⟩).comp
      (ContinuousLinearMap.snd ℝ (ℝ × FlatVec S) (RestSpace γ₀))).hasFDerivAt (x := x₀)
    have hval := ContinuousLinearMap.ext_iff.mp (hcomp.unique hlin) (dw, drest)
    change (fderiv ℝ (solveMap γ₀) x₀ (dw, drest)) (Sum.inr pγ) = drest ⟨pγ, hγ⟩ at hval
    change drest ⟨pγ, hγ⟩ = 0
    rw [← hval, hdw]; simp [target, hγ]
  subst hdrest_zero
  let inlMap : (ℝ × FlatVec S) →L[ℝ] Dom γ₀ := (ContinuousLinearMap.id ℝ (ℝ × FlatVec S)).prod 0
  let slice : ℝ × FlatVec S → ParamSpace S := fun tv ↦ solveMap γ₀ (tv, rest₀)
  have hd_slice : HasFDerivAt slice ((fderiv ℝ (solveMap γ₀) x₀).comp inlMap) (t, v) := by
    have hinl : HasFDerivAt (fun tv : ℝ × FlatVec S ↦ (tv, rest₀)) inlMap (t, v) :=
      (hasFDerivAt_id (𝕜 := ℝ) (t, v)).prodMk (hasFDerivAt_const rest₀ (t, v))
    exact (hd_solve.comp (t, v) hinl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨dw, ?_⟩
  have hd_hom : HasFDerivAt (homotopySys q param) (fderiv ℝ (homotopySys q param) (t, v)) (t, v) :=
    ((contDiff_homotopySys q param).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hinl_dw : inlMap dw = (dw, 0) := rfl
  ext ⟨j, c₀⟩
  refine Fin.cases ?_ (fun c ↦ ?_) c₀
  · have hopen : IsOpen {tv : ℝ × FlatVec S | tv.1 * (1 - tv.1) ≠ 0} :=
      isOpen_ne_fun (by fun_prop : Continuous fun tv : ℝ × FlatVec S ↦ tv.1 * (1 - tv.1))
        continuous_const
    have hd_coord1 := hasFDerivAt_apply_pi hd_hom (⟨j, 0⟩ : FlatIdx S)
    have hd_sub := (hasFDerivAt_apply_pi hd_slice (Sum.inl j)).sub
      (hasFDerivAt_const (param (Sum.inl j)) (t, v))
    have hdiff_pre : DifferentiableAt ℝ (fun tv : ℝ × FlatVec S ↦ tv.1 * (1 - tv.1)) (t, v) := by
      fun_prop
    have hloc : (fun tv ↦ homotopySys q param tv ⟨j, 0⟩) =ᶠ[𝓝 (t, v)]
        ((fun tv : ℝ × FlatVec S ↦ tv.1 * (1 - tv.1)) *
          fun tv : ℝ × FlatVec S ↦ slice tv (Sum.inl j) - param (Sum.inl j)) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds ht_ne) fun tv htv_ne ↦ ?_
      have hne' : tv.1 * (1 - tv.1) ≠ 0 := htv_ne
      change ((∑ c', (tv.2 ⟨j, c'⟩) ^ 2) - 1) / 2 - tv.1 * (1 - tv.1) * param (Sum.inl j) =
        (tv.1 * (1 - tv.1)) *
          ((((∑ c', (tv.2 ⟨j, c'⟩) ^ 2) - 1) / 2) / (tv.1 * (1 - tv.1)) - param (Sum.inl j))
      have hcancel := mul_div_cancel₀ (((∑ c', (tv.2 ⟨j, c'⟩) ^ 2) - 1) / 2) hne'
      linear_combination -hcancel
    have hd_coord2 := (hdiff_pre.hasFDerivAt.mul hd_sub).congr_of_eventuallyEq hloc
    have hsub_zero : slice (t, v) (Sum.inl j) - param (Sum.inl j) = 0 := by
      rw [show slice (t, v) = param from hsolve_eq, sub_self]
    have hval := ContinuousLinearMap.ext_iff.mp (hd_coord1.unique hd_coord2) dw
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      smul_apply, Pi.sub_apply, sub_zero, hsub_zero, zero_mul, add_zero, hinl_dw, hdw, target,
      smul_eq_mul] at hval
    rw [hval, mul_div_cancel₀ _ ht_ne]
  · let p : EqIdx S := ⟨j, c⟩
    have hopen : IsOpen {tv : ℝ × FlatVec S |
        tv.1 * (1 - tv.1) ≠ 0 ∧ ∀ i : Fin S, tv.2 ⟨i, γ₀ i⟩ ≠ 0} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isOpen_ne_fun (by fun_prop : Continuous fun tv : ℝ × FlatVec S ↦ tv.1 * (1 - tv.1))
        continuous_const).inter (isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun
          ((continuous_apply (⟨i, γ₀ i⟩ : FlatIdx S)).comp continuous_snd) continuous_const)
    have hd_coord1 := hasFDerivAt_apply_pi hd_hom (⟨j, c.succ⟩ : FlatIdx S)
    have hd_sub := (hasFDerivAt_apply_pi hd_slice (Sum.inr (p, γ₀))).sub
      (hasFDerivAt_const (param (Sum.inr (p, γ₀))) (t, v))
    have hdiff_pre : DifferentiableAt ℝ
        (fun tv : ℝ × FlatVec S ↦ -(tv.1 * (1 - tv.1) * ∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩))
        (t, v) :=
      DifferentiableAt.neg (DifferentiableAt.mul
        (by fun_prop : DifferentiableAt ℝ (fun tv : ℝ × FlatVec S ↦ tv.1 * (1 - tv.1)) (t, v))
        (((contDiff_finset_prod _ fun i _ ↦ (contDiff_flatCoord ⟨i, γ₀ i⟩).comp contDiff_snd)
          |>.contDiffAt).differentiableAt (by simp)))
    have hloc : (fun tv ↦ homotopySys q param tv ⟨j, c.succ⟩) =ᶠ[𝓝 (t, v)]
        ((fun tv : ℝ × FlatVec S ↦ -(tv.1 * (1 - tv.1) * ∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩)) *
          fun tv : ℝ × FlatVec S ↦ slice tv (Sum.inr (p, γ₀)) - param (Sum.inr (p, γ₀))) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨ht_ne, hγ₀⟩) fun tv ⟨htv_ne, htv_γ⟩ ↦ ?_
      have hp_ne : (∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ htv_γ i
      have hden' : tv.1 * (1 - tv.1) * (∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩) ≠ 0 :=
        mul_ne_zero htv_ne hp_ne
      have hslice_ap : slice tv (Sum.inr (p, γ₀)) = solveLam γ₀ tv rest₀ p := by
        simp [slice, solveMap]
      change homotopySys q param tv ⟨j, c.succ⟩ =
        -(tv.1 * (1 - tv.1) * ∏ i ∈ subsetAt p, tv.2 ⟨i, γ₀ i⟩) *
          (slice tv (Sum.inr (p, γ₀)) - param (Sum.inr (p, γ₀)))
      rw [hslice_ap]
      dsimp [homotopySys, solveLam, rest₀, p] at hden' ⊢
      rw [hsplit_sum ⟨j, c⟩ tv.2]
      have hcancel := mul_div_cancel₀
        (-((1 - tv.1) * modelEq tv.2 ⟨j, c⟩ + tv.1 * eval tv.2 (q ⟨j, c⟩) +
            tv.1 * (1 - tv.1) * ∑ γ' : {γ : BlockChoice S // γ ≠ γ₀},
              param (Sum.inr (⟨j, c⟩, γ'.val)) * ∏ i ∈ subsetAt ⟨j, c⟩, tv.2 ⟨i, γ'.val i⟩)) hden'
      linear_combination hcancel
    have hd_coord2 := (hdiff_pre.hasFDerivAt.mul hd_sub).congr_of_eventuallyEq hloc
    have hsub_zero : slice (t, v) (Sum.inr (p, γ₀)) - param (Sum.inr (p, γ₀)) = 0 := by
      rw [show slice (t, v) = param from hsolve_eq, sub_self]
    have hval := ContinuousLinearMap.ext_iff.mp (hd_coord1.unique hd_coord2) dw
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      smul_apply, Pi.sub_apply, sub_zero, hsub_zero, zero_mul, add_zero, hinl_dw, hdw, target,
      ↓reduceIte, smul_eq_mul] at hval
    rw [hval]
    have hden_ne : t * (1 - t) * (∏ i ∈ subsetAt p, v ⟨i, γ₀ i⟩) ≠ 0 :=
      mul_ne_zero ht_ne (hprod_ne p)
    dsimp [p] at hden_ne ⊢
    have hcancel := mul_div_cancel₀ (-b_target ⟨j, c.succ⟩) hden_ne
    linear_combination -hcancel

/-! ### 5. Local Charts, Free $(\mathbb{Z}/2\mathbb{Z})^S$-Quotient, and Boundary Parity -/

private noncomputable def openPartialHomeoOfInjectiveFDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ψ : E → E} {DΨ : E →L[ℝ] E} {p₀ : E}
    (hstrict : HasStrictFDerivAt Ψ DΨ p₀) (hinj : Function.Injective DΨ) :
    {oph : OpenPartialHomeomorph E E // (oph : E → E) = Ψ ∧ p₀ ∈ oph.source} := by
  have hbij : Function.Bijective DΨ.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eL : E ≃L[ℝ] E := (LinearEquiv.ofBijective DΨ.toLinearMap hbij).toContinuousLinearEquiv
  have heL : (eL : E →L[ℝ] E) = DΨ := ContinuousLinearMap.ext fun _ ↦ rfl
  have hse : HasStrictFDerivAt Ψ (eL : E →L[ℝ] E) p₀ := heL.symm ▸ hstrict
  exact ⟨hse.toOpenPartialHomeomorph Ψ, hse.toOpenPartialHomeomorph_coe,
    hse.mem_toOpenPartialHomeomorph_source⟩

private lemma exists_boundary_chart_at_baseFlat {S : ℕ}
    (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ) (param : ParamSpace S)
    {W_pre : Set (ℝ × FlatVec S)} (hW_pre : IsOpen W_pre) (hz_pre : (0, baseFlat S) ∈ W_pre) :
    let M : Set (ℝ × FlatVec S) :=
      {tv | tv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ homotopySys q param tv = 0}
    homotopySys q param (0, baseFlat S) = 0 →
    ∃ W_open : Set (ℝ × FlatVec S), IsOpen W_open ∧ W_open ⊆ W_pre ∧ (0, baseFlat S) ∈ W_open ∧
      ∃ (ε : ℝ) (hε : 0 < ε) (e : Set.Ico (0 : ℝ) ε ≃ₜ ↥(M ∩ W_open)),
        (e ⟨0, Set.left_mem_Ico.mpr hε⟩).val = (0, baseFlat S) := by
  intro M hF0
  let F := homotopySys q param
  let Ψ : ℝ × FlatVec S → ℝ × FlatVec S := fun tv ↦ (tv.1, F tv)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (0, baseFlat S) :=
    contDiff_fst.contDiffAt.prodMk (contDiff_homotopySys q param).contDiffAt
  let DΨ : (ℝ × FlatVec S) →L[ℝ] (ℝ × FlatVec S) := fderiv ℝ Ψ (0, baseFlat S)
  have hΨ_strict : HasStrictFDerivAt Ψ DΨ (0, baseFlat S) :=
    hΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  have hDΨ_fst : ∀ w : ℝ × FlatVec S, (DΨ w).1 = w.1 := fun w ↦ by
    have h1 := (((ContinuousLinearMap.fst ℝ ℝ (FlatVec S)).hasFDerivAt
      (x := Ψ (0, baseFlat S))).comp (0, baseFlat S) hΨ_strict.hasFDerivAt)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ContinuousLinearMap.ext_iff.mp
      (h1.unique ((ContinuousLinearMap.fst ℝ ℝ (FlatVec S)).hasFDerivAt)) w
  have hDΨ_snd_zero : ∀ dv : FlatVec S, (DΨ (0, dv)).2 = dv := fun dv ↦ by
    let inrL : FlatVec S →L[ℝ] ℝ × FlatVec S := (0 : FlatVec S →L[ℝ] ℝ).prod (.id ℝ (FlatVec S))
    have hinr : HasFDerivAt (fun v : FlatVec S ↦ ((0 : ℝ), v)) inrL (baseFlat S) :=
      (hasFDerivAt_const (0 : ℝ) (baseFlat S)).prodMk (hasFDerivAt_id (baseFlat S))
    have h1 := ((((ContinuousLinearMap.snd ℝ ℝ (FlatVec S)).hasFDerivAt
      (x := Ψ (0, baseFlat S))).comp (0, baseFlat S) hΨ_strict.hasFDerivAt).comp
        (baseFlat S) hinr).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ContinuousLinearMap.ext_iff.mp
      (h1.unique (fderiv_snd_homotopySys_zero_baseFlat q param)) dv
  have hDΨ_inj : Function.Injective DΨ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨dt, dv⟩ h0
    have hdt : dt = 0 := by simpa [h0] using (hDΨ_fst (dt, dv)).symm
    subst hdt
    have hdv : dv = 0 := by simpa [h0] using (hDΨ_snd_zero dv).symm
    subst hdv; rfl
  obtain ⟨oph, hcoe, hmem_src⟩ := openPartialHomeoOfInjectiveFDeriv hΨ_strict hDΨ_inj
  have hΨ0 : Ψ (0, baseFlat S) = (0, 0) := by simp [Ψ, F, hF0]
  have hmem_tgt : ((0 : ℝ), (0 : FlatVec S)) ∈ oph.target := by
    rw [← hΨ0, ← hcoe]; exact oph.map_source hmem_src
  let f_line : ℝ → ℝ × FlatVec S := fun s ↦ (s, 0)
  have hf_line_cont : Continuous f_line := continuous_id.prodMk continuous_const
  let T_good : Set ℝ := f_line ⁻¹' oph.target ∩ (oph.symm ∘ f_line) ⁻¹' W_pre
  have hT_open : IsOpen T_good :=
    ContinuousOn.isOpen_inter_preimage
      (oph.continuousOn_symm.comp hf_line_cont.continuousOn fun _ hs ↦ hs)
      (oph.open_target.preimage hf_line_cont) hW_pre
  have h0_T : (0 : ℝ) ∈ T_good := ⟨hmem_tgt, by
    change oph.symm (0, 0) ∈ W_pre; rw [← hΨ0, ← hcoe, oph.left_inv hmem_src]; exact hz_pre⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hT_open 0 h0_T
  let ε : ℝ := min (r / 2) (1 / 2)
  have hε : 0 < ε := lt_min (half_pos hr_pos) (by norm_num)
  let W_open : Set (ℝ × FlatVec S) := (oph.source ∩ W_pre) ∩ {tv | tv.1 < ε}
  have hW_open : IsOpen W_open :=
    (oph.open_source.inter hW_pre).inter (isOpen_lt continuous_fst continuous_const)
  have hs_T : ∀ s : Set.Ico (0 : ℝ) ε, s.val ∈ T_good := fun s ↦ by
    apply hr_sub; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg s.property.1]
    exact lt_trans s.property.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
  have hs_mem : ∀ s : Set.Ico (0 : ℝ) ε, oph.symm (s.val, 0) ∈ M ∩ W_open := fun s ↦ by
    have hT := hs_T s
    have hright : Ψ (oph.symm (s.val, 0)) = (s.val, 0) := hcoe ▸ oph.right_inv hT.1
    have hfst : (oph.symm (s.val, 0)).1 = s.val := congrArg Prod.fst hright
    have hltε : (oph.symm (s.val, 0)).1 < ε := by rw [hfst]; exact s.property.2
    exact ⟨⟨⟨by rw [hfst]; exact s.property.1,
      by rw [hfst]; exact s.property.2.le.trans ((min_le_right _ _).trans (by norm_num))⟩,
      congrArg Prod.snd hright⟩, ⟨oph.map_target hT.1, hT.2⟩, hltε⟩
  let e : Set.Ico (0 : ℝ) ε ≃ₜ ↥(M ∩ W_open) :=
    { toFun := fun s ↦ ⟨oph.symm (s.val, 0), hs_mem s⟩
      invFun := fun y ↦ ⟨y.val.1, ⟨y.property.1.1.1, y.property.2.2⟩⟩
      left_inv := fun s ↦ Subtype.ext (congrArg Prod.fst (hcoe ▸ oph.right_inv (hs_T s).1))
      right_inv := fun y ↦ Subtype.ext <| by
        have hΨy : oph y.val = (y.val.1, 0) := by rw [hcoe]; simp [Ψ, F, y.property.1.2]
        change oph.symm (y.val.1, 0) = y.val
        rw [← hΨy]; exact oph.left_inv y.property.2.1.1
      continuous_toFun := Continuous.subtype_mk
        (oph.continuousOn_symm.comp_continuous
          (continuous_subtypeVal.prodMk continuous_const) fun s ↦ (hs_T s).1) _
      continuous_invFun := Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _ }
  refine ⟨W_open, hW_open, fun _ hy ↦ hy.1.2, ⟨⟨hmem_src, hz_pre⟩, hε⟩, ε, hε, e, ?_⟩
  change oph.symm (0, 0) = (0, baseFlat S)
  rw [← hΨ0, ← hcoe]; exact oph.left_inv hmem_src

private lemma exists_interior_chart_of_surjective {S : ℕ}
    (q : EqIdx S → MvPolynomial (FlatIdx S) ℝ) (param : ParamSpace S) :
    let M : Set (ℝ × FlatVec S) :=
      {tv | tv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ homotopySys q param tv = 0}
    ∀ {p₀ : ℝ × FlatVec S} {W_pre : Set (ℝ × FlatVec S)},
      IsOpen W_pre → p₀ ∈ W_pre → p₀ ∈ M → 0 < p₀.1 → p₀.1 < 1 →
      Function.Surjective (fderiv ℝ (homotopySys q param) p₀) →
      ∃ W_open : Set (ℝ × FlatVec S), IsOpen W_open ∧ W_open ⊆ W_pre ∧ p₀ ∈ W_open ∧
        ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ ↥(M ∩ W_open)) := by
  classical
  intro M p₀ W_pre hW_pre hp_pre hp₀ ht0 ht1 hsurj
  let F := homotopySys q param
  let DF := fderiv ℝ F p₀
  have hker_dim : Module.finrank ℝ (LinearMap.ker DF.toLinearMap) = 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker DF.toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi] at hr
    omega
  have _ : Nontrivial (LinearMap.ker DF.toLinearMap) :=
    Module.nontrivial_of_finrank_eq_succ hker_dim
  obtain ⟨⟨w₀, hw₀_ker⟩, hw₀_ne⟩ := exists_ne (0 : LinearMap.ker DF.toLinearMap)
  have hw₀_val_ne : w₀ ≠ 0 := Subtype.coe_ne_coe.mpr hw₀_ne
  let ℓ : (ℝ × FlatVec S) →L[ℝ] ℝ :=
    w₀.1 • ContinuousLinearMap.fst ℝ ℝ (FlatVec S) + ∑ idx : FlatIdx S, (w₀.2 idx) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : FlatIdx S ↦ ℝ) idx).comp
        (ContinuousLinearMap.snd ℝ ℝ (FlatVec S)))
  have hℓ_pos : 0 < ℓ w₀ := by
    have hval : ℓ w₀ = w₀.1 ^ 2 + ∑ idx : FlatIdx S, (w₀.2 idx) ^ 2 := by simp [ℓ, sq]
    rw [hval]; by_contra hle
    have hnn1 : 0 ≤ w₀.1 ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ∑ idx : FlatIdx S, (w₀.2 idx) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h0_1 : w₀.1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have h0_2 : ∀ idx : FlatIdx S, w₀.2 idx = 0 := fun idx ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (by linarith) idx (Finset.mem_univ idx))
    exact hw₀_val_ne (Prod.ext h0_1 (funext h0_2))
  let Ψ : ℝ × FlatVec S → ℝ × FlatVec S := fun tv ↦ (ℓ (tv - p₀), F tv)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ p₀ :=
    (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.prodMk
      (contDiff_homotopySys q param).contDiffAt
  let DΨ : (ℝ × FlatVec S) →L[ℝ] (ℝ × FlatVec S) := ℓ.prod DF
  have hΨ_fderiv : HasFDerivAt Ψ DΨ p₀ := by
    have h1 : HasFDerivAt (fun tv : ℝ × FlatVec S ↦ ℓ (tv - p₀)) ℓ p₀ := by
      have heq : (fun tv : ℝ × FlatVec S ↦ ℓ (tv - p₀)) = fun tv ↦ ℓ tv - ℓ p₀ := by
        ext tv; exact map_sub ℓ tv p₀
      rw [heq]
      exact (ℓ.hasFDerivAt.sub (hasFDerivAt_const (ℓ p₀) p₀)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ sub_zero _)
    exact h1.prodMk
      (((contDiff_homotopySys q param).contDiffAt.differentiableAt (by simp)).hasFDerivAt)
  have hΨ_strict : HasStrictFDerivAt Ψ DΨ p₀ := hΨ_cd.hasStrictFDerivAt hΨ_fderiv (by simp)
  have hDΨ_inj : Function.Injective DΨ := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hu_ℓ : ℓ u = 0 := congrArg Prod.fst hu
    have hu_ker : u ∈ LinearMap.ker DF.toLinearMap := congrArg Prod.snd hu
    have hspan : Submodule.span ℝ ({⟨w₀, hw₀_ker⟩} : Set (LinearMap.ker DF.toLinearMap)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀_ne).trans hker_dim.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : (⟨u, hu_ker⟩ : LinearMap.ker DF.toLinearMap) ∈ _)
    have hu_eq : u = c • w₀ := congrArg Subtype.val hc.symm
    rw [hu_eq, map_smul, smul_eq_mul] at hu_ℓ
    rw [hu_eq, (mul_eq_zero.mp hu_ℓ).resolve_right hℓ_pos.ne', zero_smul]
  obtain ⟨oph, hcoe, hmem_src⟩ := openPartialHomeoOfInjectiveFDeriv hΨ_strict hDΨ_inj
  let W_open : Set (ℝ × FlatVec S) := (oph.source ∩ W_pre) ∩ {tv | 0 < tv.1 ∧ tv.1 < 1}
  have hW_open : IsOpen W_open :=
    (oph.open_source.inter hW_pre).inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const))
  let f_line : ℝ → ℝ × FlatVec S := fun s ↦ (s, 0)
  have hf_line_cont : Continuous f_line := continuous_id.prodMk continuous_const
  let V : Set ℝ := f_line ⁻¹' oph.target ∩ (oph.symm ∘ f_line) ⁻¹' W_open
  have hV_open : IsOpen V :=
    ContinuousOn.isOpen_inter_preimage
      (oph.continuousOn_symm.comp hf_line_cont.continuousOn fun _ hs ↦ hs)
      (oph.open_target.preimage hf_line_cont) hW_open
  have hs_mem : ∀ s : V, oph.symm (s.val, 0) ∈ M ∩ W_open := fun s ↦ by
    have hright : Ψ (oph.symm (s.val, 0)) = (s.val, 0) := hcoe ▸ oph.right_inv s.property.1
    exact ⟨⟨⟨s.property.2.2.1.le, s.property.2.2.2.le⟩, congrArg Prod.snd hright⟩, s.property.2⟩
  have hy_mem : ∀ y : ↥(M ∩ W_open), ℓ (y.val - p₀) ∈ V := fun y ↦ by
    have hΨy : oph y.val = (ℓ (y.val - p₀), 0) := by rw [hcoe]; simp [Ψ, F, y.property.1.2]
    have htgt : (ℓ (y.val - p₀), (0 : FlatVec S)) ∈ oph.target := by
      rw [← hΨy]; exact oph.map_source y.property.2.1.1
    refine ⟨htgt, ?_⟩
    change oph.symm (ℓ (y.val - p₀), 0) ∈ W_open
    rw [← hΨy, oph.left_inv y.property.2.1.1]; exact y.property.2
  let e : V ≃ₜ ↥(M ∩ W_open) :=
    { toFun := fun s ↦ ⟨oph.symm (s.val, 0), hs_mem s⟩
      invFun := fun y ↦ ⟨ℓ (y.val - p₀), hy_mem y⟩
      left_inv := fun s ↦ Subtype.ext (congrArg Prod.fst (hcoe ▸ oph.right_inv s.property.1))
      right_inv := fun y ↦ Subtype.ext <| by
        have hΨy : oph y.val = (ℓ (y.val - p₀), 0) := by rw [hcoe]; simp [Ψ, F, y.property.1.2]
        change oph.symm (ℓ (y.val - p₀), 0) = y.val
        rw [← hΨy]; exact oph.left_inv y.property.2.1.1
      continuous_toFun := Continuous.subtype_mk
        (oph.continuousOn_symm.comp_continuous
          (continuous_subtypeVal.prodMk continuous_const) fun s ↦ s.property.1) _
      continuous_invFun := Continuous.subtype_mk
        (by fun_prop : Continuous fun y : ↥(M ∩ W_open) ↦ ℓ (y.val - p₀)) hy_mem }
  exact ⟨W_open, hW_open, fun _ hy ↦ hy.1.2, ⟨⟨hmem_src, hp_pre⟩, ht0, ht1⟩, V, hV_open, ⟨e⟩⟩

private lemma free_finite_quotient_t2_and_injOn {G α : Type*} [Group G] [Finite G]
    [TopologicalSpace α] [T2Space α] [MulAction G α] [ContinuousConstSMul G α]
    (hfree : ∀ (g : G) (x : α), g • x = x → g = 1) :
    let s : Setoid α := MulAction.orbitRel G α
    IsOpenMap (Quotient.mk s) ∧ T2Space (Quotient s) ∧
      ∀ x : α, ∃ U : Set α, IsOpen U ∧ x ∈ U ∧ Set.InjOn (Quotient.mk s) U := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  intro s
  let π : α → Quotient s := Quotient.mk s
  have hπ_open : IsOpenMap π := fun U hU ↦ by
    rw [isOpen_coinduced]
    have hpre : Quotient.mk' ⁻¹' (π '' U) = ⋃ g : G, (fun y ↦ g • y) ⁻¹' U := by
      ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      refine ⟨?_, fun ⟨g, hgU⟩ ↦ ⟨g • y, hgU, Quotient.sound ⟨g, rfl⟩⟩⟩
      rintro ⟨z, hzU, hEq⟩; obtain ⟨g, rfl⟩ := Quotient.exact hEq; exact ⟨g, hzU⟩
    rw [hpre]; exact isOpen_iUnion fun g ↦ hU.preimage (continuous_const_smul g)
  have ht2 : T2Space (Quotient s) := ⟨fun q₁ q₂ hne ↦ by
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    have hK₁ : IsCompact (Set.range fun g : G ↦ g • x₁) :=
      isCompact_range continuous_of_discreteTopology
    have hK₂ : IsCompact (Set.range fun g : G ↦ g • x₂) :=
      isCompact_range continuous_of_discreteTopology
    have hdisj : Disjoint (Set.range fun g : G ↦ g • x₁) (Set.range fun g : G ↦ g • x₂) := by
      rw [Set.disjoint_left]; rintro _ ⟨g₁, rfl⟩ ⟨g₂, hg⟩; apply hne; apply Quotient.sound
      refine ⟨g₁⁻¹ * g₂, ?_⟩
      change (g₁⁻¹ * g₂) • x₂ = x₁; have hg' : g₂ • x₂ = g₁ • x₁ := hg
      rw [mul_smul, hg', inv_smul_smul]
    obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hdisjU⟩ :=
      SeparatedNhds.of_isCompact_isCompact hK₁ hK₂ hdisj
    let V₁ : Set α := ⋂ g : G, (fun y ↦ g • y) ⁻¹' U₁
    let V₂ : Set α := ⋂ g : G, (fun y ↦ g • y) ⁻¹' U₂
    refine ⟨π '' V₁, π '' V₂,
      hπ_open V₁ (isOpen_iInter_of_finite fun g ↦ hU₁.preimage (continuous_const_smul g)),
      hπ_open V₂ (isOpen_iInter_of_finite fun g ↦ hU₂.preimage (continuous_const_smul g)),
      ⟨x₁, Set.mem_iInter.mpr fun g ↦ hsub₁ ⟨g, rfl⟩, rfl⟩,
      ⟨x₂, Set.mem_iInter.mpr fun g ↦ hsub₂ ⟨g, rfl⟩, rfl⟩, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    obtain ⟨g, hg⟩ := Quotient.exact hEq
    have hg' : g • y₁ = y₂ := hg
    have h1 : g • y₁ ∈ U₁ := Set.mem_iInter.mp hy₁ g
    have h2 : g • y₁ ∈ U₂ := by rw [hg']; simpa using Set.mem_iInter.mp hy₂ 1
    exact Set.disjoint_left.mp hdisjU h1 h2⟩
  refine ⟨hπ_open, ht2, fun x ↦ ?_⟩
  have hsep : ∀ g : G, g ≠ 1 → ∃ U₁ U₂ : Set α, IsOpen U₁ ∧ IsOpen U₂ ∧
      x ∈ U₁ ∧ g • x ∈ U₂ ∧ Disjoint U₁ U₂ := fun g hg ↦
    t2_separation (fun hEq ↦ hg (hfree g x hEq.symm))
  let U₁_of (g : G) : Set α := if hg : g = 1 then Set.univ else (hsep g hg).choose
  let U₂_of (g : G) : Set α := if hg : g = 1 then Set.univ else (hsep g hg).choose_spec.choose
  let U : Set α := ⋂ (g : G) (_ : g ≠ 1), (U₁_of g ∩ (fun y ↦ g • y) ⁻¹' U₂_of g)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun g ↦ isOpen_iInter_of_finite fun hg ↦ by
      simp only [U₁_of, U₂_of, hg, ↓reduceDIte]
      exact (hsep g hg).choose_spec.choose_spec.1.inter
        ((hsep g hg).choose_spec.choose_spec.2.1.preimage (continuous_const_smul g))
  have hxU : x ∈ U := Set.mem_iInter₂.mpr fun g hg ↦ by
    simp only [U₁_of, U₂_of, hg, ↓reduceDIte]
    exact ⟨(hsep g hg).choose_spec.choose_spec.2.2.1, (hsep g hg).choose_spec.choose_spec.2.2.2.1⟩
  refine ⟨U, hU_open, hxU, fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact hEq
  have hg' : g • y₂ = y₁ := hg
  by_cases hg1 : g = 1
  · rw [← hg', hg1, one_smul]
  · have hm₁ := Set.mem_iInter₂.mp hy₁ g hg1
    have hm₂ := Set.mem_iInter₂.mp hy₂ g hg1
    have hdisj : Disjoint (U₁_of g) (U₂_of g) := by
      simp only [U₁_of, U₂_of, hg1, ↓reduceDIte]
      exact (hsep g hg1).choose_spec.choose_spec.2.2.2.2
    rw [← hg'] at hm₁
    exact False.elim (Set.disjoint_left.mp hdisj hm₁.1 hm₂.2)

/-- Push a chart `I ≃ₜ ↥(M ∩ W_open)` into the quotient `Quotient sRel` when `Quotient.mk sRel`
is open and injective on `{x : M | x.1 ∈ W_open}`. -/
private noncomputable def chartToQuotient {E I : Type*} [TopologicalSpace E] [TopologicalSpace I]
    {M W_open : Set E} (hW_open : IsOpen W_open) {sRel : Setoid M}
    (hπ_open : IsOpenMap (Quotient.mk sRel))
    (hinj : Set.InjOn (Quotient.mk sRel) {x : M | x.val ∈ W_open})
    (e_M : I ≃ₜ ↥(M ∩ W_open)) :
    I ≃ₜ ↥(Quotient.mk sRel '' {x : M | x.val ∈ W_open}) := by
  let S_M : Set M := {x : M | x.val ∈ W_open}
  have hSM_open : IsOpen S_M := hW_open.preimage continuous_subtypeVal
  let hsub_homeo : ↥(M ∩ W_open) ≃ₜ S_M :=
    { toFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtypeVal _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp continuous_subtypeVal) _ }
  let g : I → M := fun i ↦ (hsub_homeo (e_M i)).val
  have hg_mem : ∀ i : I, g i ∈ S_M := fun i ↦ (hsub_homeo (e_M i)).property
  let f : I → ↥(Quotient.mk sRel '' S_M) := fun i ↦ ⟨Quotient.mk sRel (g i), g i, hg_mem i, rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i₁ i₂ hEq ↦ ?_, fun ⟨_, x, hxS, rfl⟩ ↦ ?_⟩
    · have hg_eq : g i₁ = g i₂ := hinj (hg_mem i₁) (hg_mem i₂) (congrArg Subtype.val hEq)
      have hval : (e_M i₁).val = (e_M i₂).val := congrArg (Subtype.val : M → E) hg_eq
      exact e_M.injective (Subtype.ext hval)
    · let i := e_M.symm ⟨x.val, x.property, hxS⟩
      have hval : (e_M i).val = x.val :=
        congrArg (Subtype.val : ↥(M ∩ W_open) → E) (e_M.apply_symm_apply ⟨x.val, x.property, hxS⟩)
      have hgx : g i = x := Subtype.ext hval
      exact ⟨i, Subtype.ext (congrArg (Quotient.mk sRel) hgx)⟩
  let e_eq : I ≃ ↥(Quotient.mk sRel '' S_M) := Equiv.ofBijective f hf_bij
  have hf_open : IsOpenMap f := fun V hV ↦ by
    rw [isOpen_induced_iff]
    let V_M : Set M := Subtype.val '' (hsub_homeo '' (e_M '' V))
    have hVM_open : IsOpen V_M :=
      hSM_open.isOpenMap_subtypeVal _ (hsub_homeo.isOpenMap _ (e_M.isOpenMap V hV))
    refine ⟨Quotient.mk sRel '' V_M, hπ_open V_M hVM_open, ?_⟩
    ext ⟨_, x, hxS, rfl⟩
    simp only [Set.mem_preimage, Set.mem_image, V_M]
    constructor
    · rintro ⟨z, ⟨u, ⟨y, ⟨i, hiV, rfl⟩, hyu⟩, hzu⟩, hzEq⟩
      have hgz : g i = z := by rw [← hzu, ← hyu]
      have hgx : g i = x := hinj (hg_mem i) hxS (by rw [hgz]; exact hzEq)
      exact ⟨i, hiV, Subtype.ext (congrArg (Quotient.mk sRel) hgx)⟩
    · rintro ⟨i, hiV, hEq⟩
      exact ⟨g i, ⟨hsub_homeo (e_M i), ⟨e_M i, ⟨i, hiV, rfl⟩, rfl⟩, rfl⟩,
        congrArg Subtype.val hEq⟩
  exact
    { toEquiv := e_eq
      continuous_toFun := Continuous.subtype_mk
        (continuous_quot_mk.comp (continuous_subtypeVal.comp
          (hsub_homeo.continuous.comp e_M.continuous))) _
      continuous_invFun := continuous_def.mpr fun V hV ↦ by
        change IsOpen (e_eq.symm ⁻¹' V)
        have heq : e_eq.symm ⁻¹' V = f '' V := by
          ext y; simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun hy ↦ ⟨e_eq.symm y, hy, e_eq.apply_symm_apply y⟩,
            fun ⟨z, hz, hzy⟩ ↦ by
              rw [← hzy]; change e_eq.symm (e_eq z) ∈ V; rwa [e_eq.symm_apply_apply]⟩
        rw [heq]; exact hf_open V hV }

private lemma exists_chart_of_open_homeomorph {X : Type*} [TopologicalSpace X]
    {U : Set X} {W : Set (EuclideanHalfSpace 1)} (hU : IsOpen U) (hW : IsOpen W)
    (e : U ≃ₜ W) (x₀ : U) : ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 1),
      x₀.val ∈ c.source ∧ c x₀.val = (e x₀).val := by
  let _ : Nonempty U := ⟨x₀⟩; let _ : Nonempty W := ⟨e x₀⟩
  let iU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  let iW := hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
  have hl : iU.symm x₀.val = x₀ := by simpa [iU] using iU.left_inv (Set.mem_univ x₀)
  exact ⟨(iU.symm.trans e.toOpenPartialHomeomorph).trans iW, by simp [iU, iW], by simp [iU, iW, hl]⟩

private lemma even_ncard_of_open_halfLine_charts {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {B : Set X}
    (hB : ∀ x ∈ B, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ (ε : ℝ) (hε : 0 < ε)
      (e : Set.Ico (0 : ℝ) ε ≃ₜ N), (e ⟨0, Set.left_mem_Ico.mpr hε⟩ : X) = x)
    (hX : ∀ x ∉ B, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N)) :
    Even B.ncard := by
  have htoE : Continuous (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hproj : Continuous (fun y : EuclideanHalfSpace 1 ↦ y.val 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_subtypeVal
  have hc : ∀ x : X, ∃ c : OpenPartialHomeomorph X (EuclideanHalfSpace 1),
      x ∈ c.source ∧ ((c x).val 0 = 0 ↔ x ∈ B) := fun x ↦ by
    by_cases hxB : x ∈ B
    · obtain ⟨N, hN, hxN, ε, hε, eN, he0⟩ := hB x hxB
      let W : Set (EuclideanHalfSpace 1) := { y | y.val 0 < ε }
      let eIco : Set.Ico (0 : ℝ) ε ≃ₜ W :=
        ⟨⟨fun t ↦ ⟨⟨WithLp.toLp 2 (fun _ ↦ t.val), t.property.1⟩, t.property.2⟩,
          fun y ↦ ⟨y.val.val 0, y.val.property, y.property⟩, fun _ ↦ rfl,
          fun y ↦ Subtype.ext (Subtype.ext (PiLp.ext fun i ↦ by fin_cases i; rfl))⟩,
          ((htoE.comp continuous_subtypeVal).subtype_mk _).subtype_mk _,
          (hproj.comp continuous_subtypeVal).subtype_mk _⟩
      obtain ⟨c, hxc, hcval⟩ := exists_chart_of_open_homeomorph hN
        (isOpen_lt hproj continuous_const) (eN.symm.trans eIco) ⟨x, hxN⟩
      have hsymm : eN.symm ⟨x, hxN⟩ = ⟨0, Set.left_mem_Ico.mpr hε⟩ :=
        eN.injective (by simpa [Subtype.ext_iff] using he0.symm)
      refine ⟨c, hxc, iff_of_true ?_ hxB⟩
      rw [hcval]; change (eIco (eN.symm ⟨x, hxN⟩)).val.val 0 = 0; rw [hsymm]; rfl
    · obtain ⟨N, hN, hxN, V, hV, ⟨eN⟩⟩ := hX x hxB
      let t₀ : ℝ := (eN.symm ⟨x, hxN⟩).val
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV t₀ (eN.symm ⟨x, hxN⟩).property
      have hIoo : Set.Ioo (t₀ - r) (t₀ + r) ⊆ V := by simpa [Real.ball_eq_Ioo] using hr_sub
      let S : Set N := { u : N | (eN.symm u).val ∈ Set.Ioo (t₀ - r) (t₀ + r) }
      let U : Set X := Subtype.val '' S
      have hU : IsOpen U := hN.isOpenMap_subtypeVal S
        (isOpen_Ioo.preimage (continuous_subtypeVal.comp eN.symm.continuous))
      have hxU : x ∈ U := ⟨⟨x, hxN⟩, ⟨by linarith, by linarith⟩, rfl⟩
      let W : Set (EuclideanHalfSpace 1) := { y | 0 < y.val 0 ∧ y.val 0 < 2 * r }
      have hs : ∀ u : U, u.val ∈ N := fun ⟨_, y, _, hy⟩ ↦ hy ▸ y.property
      have hm : ∀ u : U, (eN.symm ⟨u.val, hs u⟩).val ∈ Set.Ioo (t₀ - r) (t₀ + r) :=
        fun ⟨_, y, hyS, hy⟩ ↦ by rwa [show (⟨_, _⟩ : N) = y from Subtype.ext hy.symm]
      let eUW : U ≃ₜ W :=
        ⟨⟨fun u ↦ ⟨⟨WithLp.toLp 2 (fun _ ↦ (eN.symm ⟨u.val, hs u⟩).val - (t₀ - r)),
            by linarith [(hm u).1]⟩, ⟨by linarith [(hm u).1], by linarith [(hm u).2]⟩⟩,
          fun y ↦ let v : V := ⟨y.val.val 0 + (t₀ - r),
              hIoo ⟨by linarith [y.property.1], by linarith [y.property.2]⟩⟩
            ⟨(eN v).val, ⟨eN v, by
              simp only [S, Set.mem_ofPred_eq, Homeomorph.symm_apply_apply]
              exact ⟨by linarith [y.property.1], by linarith [y.property.2]⟩, rfl⟩⟩,
          fun u ↦ Subtype.ext <| by
            have harg : (⟨(eN.symm ⟨u.val, hs u⟩).val - (t₀ - r) + (t₀ - r),
                hIoo ⟨by linarith [(hm u).1], by linarith [(hm u).2]⟩⟩ : V) =
                eN.symm ⟨u.val, hs u⟩ := Subtype.ext (by ring)
            change (eN _).val = u.val; rw [harg, Homeomorph.apply_symm_apply],
          fun y ↦ Subtype.ext <| Subtype.ext <| PiLp.ext fun i ↦ by
            fin_cases i; change (eN.symm (eN ⟨y.val.val 0 + (t₀ - r), _⟩)).val - (t₀ - r) = _
            rw [Homeomorph.symm_apply_apply]; simp [Fin.zero_eta]⟩,
          ((htoE.comp ((continuous_subtypeVal.comp (eN.symm.continuous.comp
            (continuous_subtypeVal.subtype_mk hs))).sub continuous_const)).subtype_mk
            (fun u ↦ sub_nonneg.mpr (hm u).1.le)).subtype_mk _,
          (continuous_subtypeVal.comp (eN.continuous.comp (((hproj.comp
            continuous_subtypeVal).add continuous_const).subtype_mk _))).subtype_mk _⟩
      obtain ⟨c, hxc, hcval⟩ := exists_chart_of_open_homeomorph hU
        ((isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)) eUW ⟨x, hxU⟩
      exact ⟨c, hxc, iff_of_false (by rw [hcval]; change t₀ - (t₀ - r) ≠ 0; linarith) hxB⟩
  choose c hxc hcB using hc
  let _ : ChartedSpace (EuclideanHalfSpace 1) X := ⟨Set.range c, c, hxc, Set.mem_range_self⟩
  exact (Set.ext fun x ↦ (TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_one_iff
    (hxc x)).trans (hcB x)) ▸ TauCeti.ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

end InternalHelpers

/-! ### 6. Main Multi-Sphere Zero Theorem, Walsh Balance, and Sharpness -/

/-- **Multi-sphere $(\mathbb{Z}/2\mathbb{Z})^S$-equivariant zero theorem** (Guth 2015, Section 2):
for any $S \in \mathbb{N}$ and any family of continuous real-valued maps
`G : (∀ j : Fin S, AntipodalSphere (2 ^ j.1 + 1)) → Finset (Fin S) → ℝ` satisfying
`G (fun j ↦ ε j • x j) A = (∏ j ∈ A, zmod2Sign (ε j)) * G x A` for every
`ε : Fin S → Multiplicative (ZMod 2)` and every nonempty `A : Finset (Fin S)`, there exists
`x : ∀ j : Fin S, AntipodalSphere (2 ^ j.1 + 1)` such that `G x A = 0` for all nonempty `A`. -/
theorem exists_zero_of_zmod2_equivariant_prod_sphere {S : ℕ}
    (G : (∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)) → Finset (Fin S) → ℝ)
    (hcont : ∀ A : Finset (Fin S), A.Nonempty → Continuous (fun x ↦ G x A))
    (hequiv : ∀ (ε : Fin S → Multiplicative (ZMod 2))
      (x : ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)) (A : Finset (Fin S)),
      A.Nonempty →
        G (fun j ↦ ε j • x j) A = (∏ j ∈ A, zmod2Sign (ε j)) * G x A) :
    ∃ x : ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1),
      ∀ A : Finset (Fin S), A.Nonempty → G x A = 0 := by
  classical
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · refine ⟨fun j ↦ j.elim0, fun A ⟨j, _⟩ ↦ j.elim0⟩
  by_contra hno_zero; push Not at hno_zero
  let _ : Nonempty (EqIdx S) := ⟨⟨⟨0, hS_pos⟩, ⟨0, by positivity⟩⟩⟩
  let normSum : sphereProdSet S → ℝ := fun v ↦
    ∑ p : EqIdx S, |G (toProdSphere v.val v.property) (subsetAt p)|
  have hnorm_cont : Continuous normSum :=
    continuous_sum_finset Finset.univ fun p _ ↦
      ((hcont (subsetAt p) (subsetAt_nonempty p)).comp continuous_toProdSphere).abs
  have hnorm_pos : ∀ v : sphereProdSet S, 0 < normSum v := fun v ↦ by
    obtain ⟨A, hA_ne, hGA⟩ := hno_zero (toProdSphere v.val v.property)
    obtain ⟨p, rfl⟩ := exists_eqIdx_subsetAt_eq hA_ne
    exact lt_of_lt_of_le (abs_pos.mpr hGA)
      (Finset.single_le_sum (f :=
          fun p' : EqIdx S ↦ |G (toProdSphere v.val v.property) (subsetAt p')|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))
  have _ : CompactSpace (sphereProdSet S) :=
    isCompact_iff_compactSpace.mp (isCompact_sphereProdSet S)
  obtain ⟨v_min, -, hv_min⟩ := isCompact_univ.exists_isMinOn
    ⟨⟨baseFlat S, baseFlat_mem S⟩, trivial⟩ hnorm_cont.continuousOn
  let η : ℝ := normSum v_min
  have hη_pos : 0 < η := hnorm_pos v_min
  have hcard_eq : 0 < Fintype.card (EqIdx S) := Fintype.card_pos
  let δ : ℝ := η / (2 * (Fintype.card (EqIdx S) : ℝ))
  have hex_poly : ∀ p : EqIdx S, ∃ qp : MvPolynomial (FlatIdx S) ℝ,
      (∀ (ε : Fin S → Multiplicative (ZMod 2)) (v : FlatVec S),
        eval (smulFlat ε v) qp = (∏ j ∈ subsetAt p, zmod2Sign (ε j)) * eval v qp) ∧
      (∀ v : sphereProdSet S, |eval v.val qp -
          G (toProdSphere v.val v.property) (subsetAt p)| < δ) :=
    fun p ↦ exists_equivariant_mvPolynomial_near (subsetAt p)
      (fun v ↦ G (toProdSphere v.val v.property) (subsetAt p))
      ((hcont (subsetAt p) (subsetAt_nonempty p)).comp continuous_toProdSphere)
      (fun ε v ↦ by
        change G (toProdSphere (smulFlat ε v.val) _) (subsetAt p) = _
        rw [toProdSphere_smulFlat ε v.property]
        exact hequiv ε (toProdSphere v.val v.property) (subsetAt p) (subsetAt_nonempty p))
      (by positivity)
  choose q hq_equiv hq_near using hex_poly
  have hq_no_zero : ∀ v ∈ sphereProdSet S, ¬ (∀ p : EqIdx S, eval v (q p) = 0) := by
    intro v hv hall0
    let v_sp : sphereProdSet S := ⟨v, hv⟩
    have hsum_lt : normSum v_sp < η := by
      calc normSum v_sp
          = ∑ p : EqIdx S, |eval v (q p) - G (toProdSphere v hv) (subsetAt p)| :=
              Finset.sum_congr rfl fun p _ ↦ by rw [hall0 p, zero_sub, abs_neg]
        _ < ∑ _ : EqIdx S, δ :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ ↦ hq_near p v_sp
        _ = η / 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [δ]
              have hne_c : (Fintype.card (EqIdx S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_eq.ne'
              field_simp [hne_c]
        _ < η := half_lt_self hη_pos
    exact lt_irrefl _ (hsum_lt.trans_le (hv_min (Set.mem_univ v_sp)))
  obtain ⟨param, hparam_r, hparam_reg⟩ := exists_regular_param q
  let M : Set (ℝ × FlatVec S) := {tv | tv.1 ∈ Set.Icc (0 : ℝ) 1 ∧ homotopySys q param tv = 0}
  have hM_compact : IsCompact M := by
    have hclosed : IsClosed M := (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_eq (contDiff_homotopySys q param).continuous continuous_const)
    have hsub : M ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ.pi fun _ : FlatIdx S ↦ Set.Icc (-2 : ℝ) 2) := by
      rintro ⟨t, v⟩ ⟨ht, hF⟩; refine ⟨ht, fun ⟨j, c⟩ _ ↦ ?_⟩
      have h0 := congrFun hF ⟨j, 0⟩
      simp only [homotopySys, Fin.cases_zero, Pi.zero_apply] at h0
      have habs := abs_lt.mp (hparam_r j)
      have ht_prod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
        ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
      have hsq_le : (v ⟨j, c⟩) ^ 2 ≤ 4 :=
        (Finset.single_le_sum (f := fun c' : Fin (2 ^ j.val + 1) ↦ (v ⟨j, c'⟩) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)).trans (by nlinarith)
      exact abs_le.mp (by nlinarith [abs_nonneg (v ⟨j, c⟩), sq_abs (v ⟨j, c⟩)])
    exact (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset
      hclosed hsub
  have hM_not_one : ∀ tv ∈ M, tv.1 ≠ 1 := by
    rintro ⟨t, v⟩ ⟨_, hF⟩ rfl
    have hv_sp : v ∈ sphereProdSet S := fun j ↦ by
      have h0 := congrFun hF ⟨j, 0⟩
      simp only [homotopySys, Fin.cases_zero, sub_self, mul_zero, Pi.zero_apply] at h0; linarith
    exact hq_no_zero v hv_sp fun p ↦ by simpa [homotopySys] using congrFun hF ⟨p.1, p.2.succ⟩
  have hF0_base : homotopySys q param (0, baseFlat S) = 0 := by
    ext ⟨j, c₀⟩; refine Fin.cases ?_ (fun c ↦ ?_) c₀
    · simp [homotopySys, baseFlat_mem S j]
    · simp [homotopySys, modelEq, baseFlat, Fin.succ_ne_zero]
  have hM_zero_iff : ∀ v : FlatVec S, (0, v) ∈ M ↔
      ∃ ε : Fin S → Multiplicative (ZMod 2), v = smulFlat ε (baseFlat S) := fun v ↦
    ⟨fun ⟨_, hF⟩ ↦ eq_smulFlat_baseFlat_of_modelEq_zero
      (fun j ↦ by
        have h0 := congrFun hF ⟨j, 0⟩
        simp only [homotopySys, Fin.cases_zero, zero_mul, Pi.zero_apply] at h0; linarith)
      (fun p ↦ by simpa [homotopySys] using congrFun hF ⟨p.1, p.2.succ⟩),
     fun ⟨ε, hEq⟩ ↦ hEq ▸ ⟨⟨le_rfl, zero_le_one⟩,
       (homotopySys_smulFlat hq_equiv param ε 0 (baseFlat S)).mpr hF0_base⟩⟩
  let instActM : MulAction (Fin S → Multiplicative (ZMod 2)) M :=
    { smul := fun ε x ↦ ⟨(x.val.1, smulFlat ε x.val.2),
        ⟨x.property.1, (homotopySys_smulFlat hq_equiv param ε x.val.1 x.val.2).mpr x.property.2⟩⟩
      one_smul := fun x ↦ Subtype.ext (Prod.ext rfl (smulFlat_one x.val.2))
      mul_smul := fun ε₁ ε₂ x ↦ Subtype.ext (Prod.ext rfl (smulFlat_mul ε₁ ε₂ x.val.2)) }
  let _ := instActM
  have _ : ContinuousConstSMul (Fin S → Multiplicative (ZMod 2)) M :=
    ⟨fun ε ↦ Continuous.subtype_mk ((continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_smulFlat ε).comp (continuous_snd.comp continuous_subtypeVal))) _⟩
  have hfreeM : ∀ (ε : Fin S → Multiplicative (ZMod 2)) (x : M), ε • x = x → ε = 1 := by
    intro ε ⟨⟨t, v⟩, ht, hF⟩ hEq
    have hv_eq : smulFlat ε v = v := congrArg Prod.snd (congrArg Subtype.val hEq)
    ext j
    have hsum_pos : 0 < ∑ c : Fin (2 ^ j.val + 1), (v ⟨j, c⟩) ^ 2 := by
      have h0 := congrFun hF ⟨j, 0⟩
      simp only [homotopySys, Fin.cases_zero, Pi.zero_apply] at h0
      have habs := abs_lt.mp (hparam_r j)
      have ht_prod : 0 ≤ t * (1 - t) ∧ t * (1 - t) ≤ 1 / 4 :=
        ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), by nlinarith [sq_nonneg (t - 1 / 2)]⟩
      nlinarith
    obtain ⟨c, _, hc_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    have hc_ne : v ⟨j, c⟩ ≠ 0 := fun h0 ↦ hc_pos (by simp [h0])
    have h1 := congrFun hv_eq ⟨j, c⟩; dsimp [smulFlat] at h1
    exact zmod2Sign_injective
      ((mul_right_cancel₀ hc_ne (h1.trans (one_mul _).symm)).trans SignCharacter.zmod2Sign_one.symm)
  let sRel : Setoid M := MulAction.orbitRel (Fin S → Multiplicative (ZMod 2)) M
  let Q := Quotient sRel
  have _ : CompactSpace M := isCompact_iff_compactSpace.mp hM_compact
  have _ : CompactSpace Q := Quotient.compactSpace
  obtain ⟨hπ_open, ht2Q, hinjQ⟩ := free_finite_quotient_t2_and_injOn hfreeM
  let _ : T2Space Q := ht2Q
  let z₀ : M := ⟨(0, baseFlat S), ⟨⟨le_rfl, zero_le_one⟩, hF0_base⟩⟩
  let q₀ : Q := Quotient.mk sRel z₀
  let B : Set Q := {q₀}
  have hB_chart : ∀ q_pt ∈ B, ∃ N : Set Q, IsOpen N ∧ q_pt ∈ N ∧
      ∃ (ε : ℝ) (hε : 0 < ε) (e : Set.Ico (0 : ℝ) ε ≃ₜ N),
        (e ⟨0, Set.left_mem_Ico.mpr hε⟩ : Q) = q_pt := by
    intro q_pt hq_pt; rw [Set.mem_singleton_iff] at hq_pt; subst hq_pt
    obtain ⟨U_q, hU_q_open, hz₀_Uq, hinj_Uq⟩ := hinjQ z₀
    obtain ⟨W_pre, hW_pre, hW_pre_eq⟩ := isOpen_induced_iff.mp hU_q_open
    have hz₀_pre : (0, baseFlat S) ∈ W_pre := by
      change z₀ ∈ Subtype.val ⁻¹' W_pre; rwa [hW_pre_eq]
    obtain ⟨W_open, hW_open, hW_sub, hz₀_W, ε, hε, e_M, he_M0⟩ :=
      exists_boundary_chart_at_baseFlat q param hW_pre hz₀_pre hF0_base
    have hinj_W : Set.InjOn (Quotient.mk sRel) {x : M | x.val ∈ W_open} :=
      hinj_Uq.mono fun x hx ↦ by
        have : x ∈ Subtype.val ⁻¹' W_pre := hW_sub hx; rwa [← hW_pre_eq]
    let N : Set Q := Quotient.mk sRel '' {x : M | x.val ∈ W_open}
    have hN_open : IsOpen N := hπ_open _ (hW_open.preimage continuous_subtypeVal)
    let e_N : Set.Ico (0 : ℝ) ε ≃ₜ N := chartToQuotient hW_open hπ_open hinj_W e_M
    have he0_eq : (e_N ⟨0, Set.left_mem_Ico.mpr hε⟩ : Q) = q₀ := by
      change Quotient.mk sRel ⟨(e_M ⟨0, Set.left_mem_Ico.mpr hε⟩).val, _⟩ = Quotient.mk sRel z₀
      exact congrArg (Quotient.mk sRel) (Subtype.ext he_M0)
    exact ⟨N, hN_open, ⟨z₀, hz₀_W, rfl⟩, ε, hε, e_N, he0_eq⟩
  have hQ_int_chart : ∀ q_pt ∉ B, ∃ N : Set Q, IsOpen N ∧ q_pt ∈ N ∧
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
    intro q_pt hq_notB
    obtain ⟨x_pt, rfl⟩ := Quotient.exists_rep q_pt
    have ht0 : 0 < x_pt.val.1 := by
      rcases eq_or_lt_of_le x_pt.property.1.1 with ht_eq | ht_pos
      · exfalso; apply hq_notB; rw [Set.mem_singleton_iff]
        have hx_eq0 : x_pt.val = (0, x_pt.val.2) := Prod.ext ht_eq.symm rfl
        obtain ⟨ε, hε_eq⟩ := (hM_zero_iff x_pt.val.2).mp (hx_eq0 ▸ x_pt.property)
        exact Quotient.sound ⟨ε, Subtype.ext (Prod.ext ht_eq hε_eq.symm)⟩
      · exact ht_pos
    have ht1 : x_pt.val.1 < 1 :=
        lt_of_le_of_ne x_pt.property.1.2 (hM_not_one x_pt.val x_pt.property)
    obtain ⟨U_q, hU_q_open, hx_Uq, hinj_Uq⟩ := hinjQ x_pt
    obtain ⟨W_pre, hW_pre, hW_pre_eq⟩ := isOpen_induced_iff.mp hU_q_open
    have hx_pre : x_pt.val ∈ W_pre := by change x_pt ∈ Subtype.val ⁻¹' W_pre; rwa [hW_pre_eq]
    obtain ⟨W_open, hW_open, hW_sub, hx_W, V, hV_open, ⟨e_M⟩⟩ :=
      exists_interior_chart_of_surjective q param hW_pre hx_pre x_pt.property ht0 ht1
        (hparam_reg x_pt.val.1 x_pt.val.2 ht0 ht1 x_pt.property.2)
    have hinj_W : Set.InjOn (Quotient.mk sRel) {x : M | x.val ∈ W_open} :=
      hinj_Uq.mono fun x hx ↦ by
        have : x ∈ Subtype.val ⁻¹' W_pre := hW_sub hx; rwa [← hW_pre_eq]
    let N : Set Q := Quotient.mk sRel '' {x : M | x.val ∈ W_open}
    have hN_open : IsOpen N := hπ_open _ (hW_open.preimage continuous_subtypeVal)
    exact ⟨N, hN_open, ⟨x_pt, hx_W, rfl⟩, V, hV_open,
      ⟨chartToQuotient hW_open hπ_open hinj_W e_M⟩⟩
  have heven : Even B.ncard := even_ncard_of_open_halfLine_charts hB_chart hQ_int_chart
  rw [Set.ncard_singleton] at heven
  exact Nat.not_even_one heven

/-- Walsh–Fourier inversion on the Boolean hypercube `(Fin S → Bool)`: if every nonempty Walsh
moment vanishes, then `f` is constant and equal to its hypercube average. -/
private lemma eq_avg_of_forall_nonempty_walsh_eq_zero {S : ℕ} (f : (Fin S → Bool) → ℝ)
    (hzero : ∀ A : Finset (Fin S), A.Nonempty →
      (∑ σ : Fin S → Bool, (∏ j ∈ A, if σ j then (-1 : ℝ) else 1) * f σ) = 0)
    (σ₀ : Fin S → Bool) :
    f σ₀ = (∑ σ : Fin S → Bool, f σ) / (2 : ℝ) ^ S := by
  have hprod_sum : ∀ a : Fin S → ℝ,
      (∑ A : Finset (Fin S), ∏ j ∈ A, a j) = ∏ j : Fin S, (1 + a j) := fun a ↦ by
    have hp := (Finset.prod_add a (fun _ ↦ (1 : ℝ)) Finset.univ).symm
    have hpow : (Finset.univ : Finset (Fin S)).powerset = Finset.univ := by ext A; simp
    rw [hpow] at hp; simpa [add_comm] using hp
  let sgn (b : Bool) : ℝ := if b then -1 else 1
  have hlhs : (∑ A : Finset (Fin S),
      (∏ j ∈ A, sgn (σ₀ j)) * ∑ σ : Fin S → Bool, (∏ j ∈ A, sgn (σ j)) * f σ) =
      ∑ σ : Fin S → Bool, f σ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin S)))]
    have hrest : (∑ A ∈ Finset.univ.erase (∅ : Finset (Fin S)),
        (∏ j ∈ A, sgn (σ₀ j)) * ∑ σ : Fin S → Bool, (∏ j ∈ A, sgn (σ j)) * f σ) = 0 :=
      Finset.sum_eq_zero fun A hA ↦ by
        rw [hzero A (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hA).1), mul_zero]
    simp [hrest]
  have hrhs : (∑ A : Finset (Fin S),
      (∏ j ∈ A, sgn (σ₀ j)) * ∑ σ : Fin S → Bool, (∏ j ∈ A, sgn (σ j)) * f σ) =
      (2 : ℝ) ^ S * f σ₀ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm : ∀ σ : Fin S → Bool,
        (∑ A : Finset (Fin S), (∏ j ∈ A, sgn (σ₀ j)) * ((∏ j ∈ A, sgn (σ j)) * f σ)) =
          if σ = σ₀ then (2 : ℝ) ^ S * f σ₀ else 0 := fun σ ↦ by
      have h1 : (∑ A : Finset (Fin S), (∏ j ∈ A, sgn (σ₀ j)) * ((∏ j ∈ A, sgn (σ j)) * f σ)) =
          (∑ A : Finset (Fin S), ∏ j ∈ A, (sgn (σ₀ j) * sgn (σ j))) * f σ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun A _ ↦ by rw [← mul_assoc, ← Finset.prod_mul_distrib]
      rw [h1, hprod_sum]
      by_cases hEq : σ = σ₀
      · subst hEq
        have hsq : ∀ j : Fin S, 1 + sgn (σ j) * sgn (σ j) = 2 := fun j ↦ by
          cases σ j <;> norm_num [sgn]
        simp [hsq]
      · simp only [hEq, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hEq
        have h0 : 1 + sgn (σ₀ j₀) * sgn (σ j₀) = 0 := by
          cases h1b : σ₀ j₀ <;> cases h2b : σ j₀ <;> simp_all [sgn]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, zero_mul]
    simp_rw [hterm]; simp
  have h2pos : (2 : ℝ) ^ S ≠ 0 := by positivity
  rw [eq_div_iff h2pos, mul_comm]; linarith

/-- **Walsh–Fourier hypercube equalization on a product of spheres**: if
`w : (∀ j : Fin S, AntipodalSphere (2 ^ j.1 + 1)) → (Fin S → Bool) → ℝ` is continuous in `x` for
every `σ` and intertwines factorwise antipodal negation with coordinatewise Boolean `bne`, then
there exists `x` at which `w x σ` equals `(∑ τ, w x τ) / 2 ^ S` simultaneously for all `σ`. -/
theorem exists_walsh_balanced_prod_sphere {S : ℕ}
    (w : (∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)) → (Fin S → Bool) → ℝ)
    (hw_cont : ∀ σ : Fin S → Bool, Continuous (fun x ↦ w x σ))
    (hw_symm : ∀ (η σ : Fin S → Bool) (x : ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)),
      w (fun j ↦ boolToZMod2 (η j) • x j) σ = w x (fun j ↦ bne (η j) (σ j))) :
    ∃ x : ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1),
      ∀ σ₀ : Fin S → Bool, w x σ₀ = (∑ σ : Fin S → Bool, w x σ) / (2 : ℝ) ^ S := by
  let G : (∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)) → Finset (Fin S) → ℝ :=
    fun x A ↦ ∑ σ : Fin S → Bool, (∏ j ∈ A, if σ j then (-1 : ℝ) else 1) * w x σ
  have hG_cont : ∀ A : Finset (Fin S), A.Nonempty → Continuous (fun x ↦ G x A) := fun A _ ↦
    continuous_sum_finset Finset.univ fun σ _ ↦ continuous_const.mul (hw_cont σ)
  have hG_equiv : ∀ (ε : Fin S → Multiplicative (ZMod 2))
      (x : ∀ j : Fin S, AntipodalSphere (2 ^ j.val + 1)) (A : Finset (Fin S)),
      A.Nonempty →
        G (fun j ↦ ε j • x j) A = (∏ j ∈ A, zmod2Sign (ε j)) * G x A := by
    intro ε x A _
    let η : Fin S → Bool := fun j ↦ decide (ε j ≠ 1)
    have hε_eq : ∀ j : Fin S, boolToZMod2 (η j) = ε j := fun j ↦ by
      dsimp [η, boolToZMod2]
      rcases eq_or_ne (ε j) 1 with h1 | hne1
      · simp [h1]
      · simp [eq_ofAdd_one_of_ne_one hne1]
    have hx_eq : (fun j ↦ ε j • x j) = (fun j ↦ boolToZMod2 (η j) • x j) :=
      funext fun j ↦ by rw [hε_eq j]
    dsimp [G]; rw [hx_eq]; simp_rw [hw_symm η _ x]; rw [Finset.mul_sum]
    let eXor : (Fin S → Bool) ≃ (Fin S → Bool) :=
      { toFun := fun σ j ↦ bne (η j) (σ j)
        invFun := fun σ j ↦ bne (η j) (σ j)
        left_inv := fun σ ↦ funext fun j ↦ by dsimp; cases η j <;> cases σ j <;> rfl
        right_inv := fun σ ↦ funext fun j ↦ by dsimp; cases η j <;> cases σ j <;> rfl }
    refine Fintype.sum_equiv eXor
      (fun σ ↦ (∏ j ∈ A, if σ j then (-1 : ℝ) else 1) * w x (fun j ↦ bne (η j) (σ j)))
      (fun τ ↦ (∏ j ∈ A, zmod2Sign (ε j)) *
        ((∏ j ∈ A, if τ j then (-1 : ℝ) else 1) * w x τ)) fun σ ↦ ?_
    dsimp [eXor]; rw [← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← hε_eq j, zmod2Sign_boolToZMod2]
    rcases Bool.dichotomy (η j) with h1 | h1 <;> rcases Bool.dichotomy (σ j) with h2 | h2 <;>
      simp [h1, h2]
  obtain ⟨x, hx⟩ := exists_zero_of_zmod2_equivariant_prod_sphere G hG_cont hG_equiv
  exact ⟨x, eq_avg_of_forall_nonempty_walsh_eq_zero (w x) hx⟩

/-- Single-factor (`S = 1`) specialization of the multi-sphere zero theorem: every continuous odd
real-valued function on `AntipodalSphere 2` ($S^1$) vanishes at some point. -/
theorem exists_zero_prod_sphere_one
    (g : AntipodalSphere 2 → ℝ) (hg_cont : Continuous g)
    (hg_odd : ∀ (ε : Multiplicative (ZMod 2)) (u : AntipodalSphere 2),
      g (ε • u) = zmod2Sign ε * g u) :
    ∃ u : AntipodalSphere 2, g u = 0 := by
  let G : (∀ j : Fin 1, AntipodalSphere (2 ^ j.val + 1)) → Finset (Fin 1) → ℝ :=
    fun x A ↦ if (0 : Fin 1) ∈ A then g (x 0) else 0
  have hcont : ∀ A : Finset (Fin 1), A.Nonempty → Continuous (fun x ↦ G x A) := fun A _ ↦ by
    dsimp [G]; split_ifs
    · exact hg_cont.comp (continuous_apply (0 : Fin 1))
    · exact continuous_const
  have hequiv : ∀ (ε : Fin 1 → Multiplicative (ZMod 2))
      (x : ∀ j : Fin 1, AntipodalSphere (2 ^ j.val + 1)) (A : Finset (Fin 1)),
      A.Nonempty → G (fun j ↦ ε j • x j) A = (∏ j ∈ A, zmod2Sign (ε j)) * G x A := by
    intro ε x A ⟨j, hj⟩
    have hj0 : j = 0 := Fin.eq_zero j; subst hj0
    have hA_eq : A = {0} := by ext k; have hk0 : k = 0 := Fin.eq_zero k; subst hk0; simp [hj]
    subst hA_eq; simp [G, hg_odd]
  obtain ⟨x, hx⟩ := exists_zero_of_zmod2_equivariant_prod_sphere G hcont hequiv
  exact ⟨x 0, by simpa [G] using hx {0} (Finset.singleton_nonempty 0)⟩

/-- Dimension sharpness: replacing `AntipodalSphere (2 ^ 0 + 1) = AntipodalSphere 2` ($S^1$) by
`AntipodalSphere 1` ($S^0$) at `S = 1` invalidates the common zero theorem, since the coordinate
projection `u ↦ u.1 0` is continuous and odd on `AntipodalSphere 1` with no zeros. -/
theorem not_exists_zero_prod_sphere_lower_dim :
    ∃ g : AntipodalSphere 1 → ℝ, Continuous g ∧
      (∀ (ε : Multiplicative (ZMod 2)) (u : AntipodalSphere 1),
        g (ε • u) = zmod2Sign ε * g u) ∧
      ∀ u : AntipodalSphere 1, g u ≠ 0 :=
  ⟨fun u ↦ u.val 0, (PiLp.continuous_apply 2 _ 0).comp AntipodalSphere.continuous_val,
    fun ε u ↦ AntipodalSphere.val_smul_apply ε u 0,
    fun u ↦ AntipodalSphere.head_sphere_one_ne_zero u⟩

end AntipodalSphere
