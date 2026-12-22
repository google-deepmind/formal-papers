module

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Guruswami's Linear-Algebraic List Decoding of Folded Reed–Solomon Codes

This module formalizes Guruswami's (2011) linear-algebraic list-decoding theorem for `m`-folded
Reed–Solomon (`FRS`) codes over arbitrary and finite fields, together with affine-subspace
dimension extension and finite-field list-size bounds:

* `InformationTheory.frsOpenList`, `InformationTheory.frsOpenList_def`,
  `InformationTheory.mem_frsOpenList`: the open fractional block-Hamming ball
  `{f ∈ Polynomial.degreeLT F K | hammingDist (Enc f) g / N < η}` around a received word
  `g : Fin N → Fin m → F`.
* `InformationTheory.frsListEvalMap`, `InformationTheory.frsListEvalMap_def`,
  `InformationTheory.frsListEvalMap_apply`: the `F`-linear polynomial operator
  `f ↦ ∑ r : Fin k, A r * f(γ ^ r * X)` on `Polynomial.degreeLT F K` whose kernel captures
  differences of list-decoding solutions.
* `InformationTheory.exists_affineSubspace_frsOpenList_subset`: Guruswami's linear-algebraic
  list-decoding subspace containment theorem: for any `1 ≤ k ≤ m`, `1 ≤ N`, `K ≤ m * N`, and
  injective evaluation powers `t ↦ γ ^ t` on `Fin (m * N)`, every message polynomial in
  `frsOpenList γ m N K g η` for `η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))`
  lies in a nonempty affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` with
  `Module.finrank F H.direction ≤ k - 1`.
* `InformationTheory.exists_affineSubspace_finrank_eq_of_le`,
  `InformationTheory.exists_affineSubspace_frsOpenList_subset_finrank_eq`: finite-dimensional
  affine subspace extension to exact direction dimension `k - 1` whenever `k - 1 ≤ K`.
* `InformationTheory.exists_affineSubspace_frsCode_list_subset`,
  `InformationTheory.exists_affineSubspace_frsCode_list_subset_finrank_eq`: code-space image
  corollaries producing nonempty affine subspaces `H : AffineSubspace F (Fin N → Fin m → F)`
  contained in `frsCode γ m N K` of direction dimension at most `k - 1` (and equal to `k - 1`
  when `k - 1 ≤ K`).
* `InformationTheory.natCard_affineSubspace_eq`,
  `InformationTheory.natCard_affineSubspace_le_of_finrank_le`,
  `InformationTheory.exists_affineSubspace_frsOpenList_subset_natCard`,
  `InformationTheory.exists_affineSubspace_frsOpenList_subset_natCard_eq`,
  `InformationTheory.exists_affineSubspace_frsCode_list_subset_natCard`,
  `InformationTheory.exists_affineSubspace_frsCode_list_subset_natCard_eq`,
  `InformationTheory.natCard_frsOpenList_le`, `InformationTheory.natCard_frsCode_list_le`: exact
  affine-subspace cardinality formulas and finite-field list-size upper bounds
  `Fintype.card F ^ (k - 1)` (and `Fintype.card F ^ min (k - 1) K`).
* `InformationTheory.exists_frsCode_list_witness_zmod_thirtyseven`,
  `InformationTheory.finrank_ker_frsListEvalMap_sharpness_zmod_seven`: concrete non-vacuity and
  sharpness witnesses over `ZMod 37` (beyond unique decoding) and `ZMod 7` (exact dimension
  `k - 1`).

## References

* Shashank Srivastava, *Improved List Size for Folded Reed-Solomon Codes*, arXiv:2410.09031
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Open list-decoding balls and list-decoding evaluation operators -/

section ListDefinition

variable {F : Type*} [Field F]

/-- The open fractional block-Hamming ball of radius `η : ℝ` around `g : Fin N → Fin m → F`
inside the message space `Polynomial.degreeLT F K`. -/
def frsOpenList [DecidableEq F] (γ : F) (m N K : ℕ) (g : Fin N → Fin m → F) (η : ℝ) :
    Set (Polynomial.degreeLT F K) :=
  {f | (hammingDist (frsEncodeDegreeLT γ m N K f) g : ℝ) / N < η}

/-- Defining set comprehension for `frsOpenList`. -/
theorem frsOpenList_def [DecidableEq F] (γ : F) (m N K : ℕ) (g : Fin N → Fin m → F) (η : ℝ) :
    frsOpenList γ m N K g η =
      {f | (hammingDist (frsEncodeDegreeLT γ m N K f) g : ℝ) / N < η} := (rfl)

/-- Membership characterization for `frsOpenList`. -/
@[simp, grind =]
theorem mem_frsOpenList [DecidableEq F] {γ : F} {m N K : ℕ} {g : Fin N → Fin m → F} {η : ℝ}
    {f : Polynomial.degreeLT F K} :
    f ∈ frsOpenList γ m N K g η ↔
      (hammingDist (frsEncodeDegreeLT γ m N K f) g : ℝ) / N < η := Iff.rfl

/-- The `F`-linear polynomial operator `Polynomial.degreeLT F K →ₗ[F] F[X]` attached to
`γ : F` and coefficient polynomials `A : Fin k → F[X]`, mapping `f` to
`∑ r : Fin k, A r * f.1.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)`. -/
def frsListEvalMap (γ : F) (K k : ℕ) (A : Fin k → F[X]) :
    Polynomial.degreeLT F K →ₗ[F] F[X] where
  toFun f := ∑ r : Fin k, A r * f.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)
  map_add' f₁ f₂ := by
    simp only [Submodule.coe_add, Polynomial.add_comp, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- Defining linear-map formula for `frsListEvalMap`. -/
theorem frsListEvalMap_def (γ : F) (K k : ℕ) (A : Fin k → F[X]) :
    frsListEvalMap γ K k A =
      { toFun := fun f ↦
          ∑ r : Fin k, A r * f.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)
        map_add' := fun f₁ f₂ ↦ by
          simp only [Submodule.coe_add, Polynomial.add_comp, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          simp only [SetLike.val_smul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
            Polynomial.C_comp, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring } := (rfl)

/-- Pointwise evaluation formula for `frsListEvalMap`. -/
@[simp, grind =]
theorem frsListEvalMap_apply (γ : F) (K k : ℕ) (A : Fin k → F[X])
    (f : Polynomial.degreeLT F K) :
    frsListEvalMap γ K k A f =
      ∑ r : Fin k, A r * f.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) := (rfl)

end ListDefinition

section InternalHelpers

private theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (q : R[X]) (c : R) (n : ℕ) :
    (q.comp (Polynomial.C c * Polynomial.X)).coeff n = q.coeff n * c ^ n := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simp [Polynomial.add_comp, hp₁, hp₂, add_mul]
  | monomial k a =>
    nth_rw 1 [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

private theorem natDegree_comp_C_mul_X_le {R : Type*} [CommRing R] (q : R[X]) (c : R) :
    (q.comp (Polynomial.C c * Polynomial.X)).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

private theorem natDegree_le_sub_one_of_mem_degreeLT {F : Type*} [Field F] {K : ℕ}
    {f : F[X]} (hf : f ∈ Polynomial.degreeLT F K) : f.natDegree ≤ K - 1 := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · have hlt : f.natDegree < K :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    omega

private theorem injective_block_shift_eval {F : Type*} [Field F] {γ : F} {m N d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ)) :
    Function.Injective fun p : Fin N × Fin (m - d + 1) ↦ γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ)) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hp
  have hj₁m : (j₁ : ℕ) < m := by have := j₁.isLt; omega
  have hj₂m : (j₂ : ℕ) < m := by have := j₂.isLt; omega
  have hlt₁ : (i₁ : ℕ) * m + (j₁ : ℕ) < m * N := by nlinarith [i₁.isLt, hj₁m]
  have hlt₂ : (i₂ : ℕ) * m + (j₂ : ℕ) < m * N := by nlinarith [i₂.isLt, hj₂m]
  have heq : (i₁ : ℕ) * m + (j₁ : ℕ) = (i₂ : ℕ) * m + (j₂ : ℕ) :=
    Fin.mk.inj (hinj (by simpa using hp :
      γ ^ ((⟨(i₁ : ℕ) * m + (j₁ : ℕ), hlt₁⟩ : Fin (m * N)) : ℕ) =
      γ ^ ((⟨(i₂ : ℕ) * m + (j₂ : ℕ), hlt₂⟩ : Fin (m * N)) : ℕ)))
  have hi : (i₁ : ℕ) = (i₂ : ℕ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : ((i₁ : ℕ) + 1) * m ≤ (i₂ : ℕ) * m := Nat.mul_le_mul_right m hlt
      rw [add_mul, one_mul] at h1
      omega
    · have h1 : ((i₂ : ℕ) + 1) * m ≤ (i₁ : ℕ) * m := Nat.mul_le_mul_right m hlt
      rw [add_mul, one_mul] at h1
      omega
  have hj : (j₁ : ℕ) = (j₂ : ℕ) := by
    rw [hi] at heq
    omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private theorem exists_interpolation_ker_ne_zero {F : Type*} [Field F]
    (γ : F) (m N K k : ℕ) (hkm : k ≤ m)
    (hK_lt : K < (m - k + 1) * N) (g : Fin N → Fin m → F) :
    ∃ (A₀ : Polynomial.degreeLT F (((m - k + 1) * N - K + 1) / (k + 1) + 1 + K - 1))
      (A : Fin k → Polynomial.degreeLT F (((m - k + 1) * N - K + 1) / (k + 1) + 1)),
      (A₀ ≠ 0 ∨ A ≠ 0) ∧
      ∀ (i : Fin N) (j : Fin (m - k + 1)),
        A₀.val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) +
          ∑ r : Fin k, (A r).val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) *
            g i ⟨(j : ℕ) + (r : ℕ), by omega⟩ = 0 := by
  let M : ℕ := (m - k + 1) * N - K
  let D₁ : ℕ := (M + 1) / (k + 1) + 1
  let D₀ : ℕ := D₁ + K - 1
  let Φ : Polynomial.degreeLT F D₀ × (Fin k → Polynomial.degreeLT F D₁) →ₗ[F]
      (Fin N × Fin (m - k + 1) → F) :=
    { toFun := fun p x ↦
        p.1.val.eval (γ ^ ((x.1 : ℕ) * m + (x.2 : ℕ))) +
          ∑ r : Fin k, (p.2 r).val.eval (γ ^ ((x.1 : ℕ) * m + (x.2 : ℕ))) *
            g x.1 ⟨(x.2 : ℕ) + (r : ℕ), by omega⟩
      map_add' := fun p q ↦ by
        ext ⟨i, j⟩
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
          Polynomial.eval_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p ↦ by
        ext ⟨i, j⟩
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.smul_apply,
          Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum,
          ← mul_add] }
  have hfin₀ : Module.Finite F (Polynomial.degreeLT F D₀) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F D₀).symm
  have hfin₁ : Module.Finite F (Polynomial.degreeLT F D₁) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F D₁).symm
  have hdim_dom :
      Module.finrank F (Polynomial.degreeLT F D₀ × (Fin k → Polynomial.degreeLT F D₁)) =
        D₀ + k * D₁ := by
    rw [Module.finrank_prod, (Polynomial.degreeLTEquiv F D₀).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F D₁).finrank_eq, Module.finrank_fin_fun]
  have hdim_cod : Module.finrank F (Fin N × Fin (m - k + 1) → F) = N * (m - k + 1) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdiv_lt : M + 1 < (k + 1) * D₁ := Nat.lt_mul_div_succ (M + 1) (Nat.succ_pos k)
  rw [add_mul, one_mul] at hdiv_lt
  have hdim_lt :
      Module.finrank F (Fin N × Fin (m - k + 1) → F) <
        Module.finrank F (Polynomial.degreeLT F D₀ × (Fin k → Polynomial.degreeLT F D₁)) := by
    rw [hdim_dom, hdim_cod, mul_comm N (m - k + 1)]
    omega
  obtain ⟨⟨A₀, A⟩, hker, hne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim_lt)
  refine ⟨A₀, A, ?_, fun i j ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    exact hne (Prod.ext hboth.1 hboth.2)
  · have hmem : Φ (A₀, A) = 0 := LinearMap.mem_ker.mp hker
    exact congrFun hmem (i, j)

private theorem frsListEvalMap_eq_neg_of_mem_frsOpenList
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N)
    (hK1 : 1 ≤ K) (hK_lt : K < (m - k + 1) * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F)
    (A₀ : Polynomial.degreeLT F (((m - k + 1) * N - K + 1) / (k + 1) + 1 + K - 1))
    (A : Fin k → Polynomial.degreeLT F (((m - k + 1) * N - K + 1) / (k + 1) + 1))
    (hΦ : ∀ (i : Fin N) (j : Fin (m - k + 1)),
      A₀.val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) +
        ∑ r : Fin k, (A r).val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) *
          g i ⟨(j : ℕ) + (r : ℕ), by omega⟩ = 0)
    {f : Polynomial.degreeLT F K}
    (hf : f ∈ frsOpenList γ m N K g
      ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N))))) :
    frsListEvalMap γ K k (fun r ↦ (A r).val) f = -A₀.val := by
  let M : ℕ := (m - k + 1) * N - K
  let d : ℕ := (M + 1) / (k + 1)
  let D₁ : ℕ := d + 1
  let P : F[X] := A₀.val + frsListEvalMap γ K k (fun r ↦ (A r).val) f
  have hD₁ : 1 ≤ D₁ := Nat.succ_pos d
  have hP_deg : P.natDegree < D₁ + K - 1 := by
    have hA₀_deg : A₀.val.natDegree ≤ D₁ + K - 2 := by
      have h1 := natDegree_le_sub_one_of_mem_degreeLT A₀.property
      omega
    have hsum_deg :
        (∑ r : Fin k, (A r).val * f.val.comp (Polynomial.C (γ ^
            (r : ℕ)) * Polynomial.X)).natDegree ≤
          D₁ + K - 2 := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
      have hAr : (A r).val.natDegree ≤ D₁ - 1 := natDegree_le_sub_one_of_mem_degreeLT (A r).property
      have hfcomp : (f.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).natDegree ≤ K - 1 :=
        (natDegree_comp_C_mul_X_le _ _).trans (natDegree_le_sub_one_of_mem_degreeLT f.property)
      refine Polynomial.natDegree_mul_le.trans ?_
      omega
    have hle : P.natDegree ≤ D₁ + K - 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hA₀_deg hsum_deg)
    omega
  let I_agree : Finset (Fin N) :=
    Finset.univ.filter fun i : Fin N ↦ frsEncodeDegreeLT γ m N K f i = g i
  let t : ℕ := I_agree.card
  have hpart := (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not
    (fun i : Fin N ↦ frsEncodeDegreeLT γ m N K f i = g i)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change t + hammingDist (frsEncodeDegreeLT γ m N K f) g = N at hpart
  have ht_le : t ≤ N := by omega
  have hdist_eq : hammingDist (frsEncodeDegreeLT γ m N K f) g = N - t := by omega
  have h_real_ineq : (m - k + 1) * N + k * K < (k + 1) * (t * (m - k + 1)) := by
    have hf_lt := mem_frsOpenList.mp hf
    rw [hdist_eq, Nat.cast_sub ht_le] at hf_lt
    let u : ℝ := (m : ℝ) - (k : ℝ) + 1
    have hu_cast : u = ((m - k + 1 : ℕ) : ℝ) := by
      dsimp [u]
      rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
    have hu_pos : (0 : ℝ) < u := by
      rw [hu_cast]
      exact Nat.cast_pos.mpr (Nat.succ_pos _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hscale_pos : (0 : ℝ) < (N : ℝ) * ((k : ℝ) + 1) * u := by positivity
    have hmul_lt := mul_lt_mul_of_pos_right hf_lt hscale_pos
    have hlhs :
        (((N : ℝ) - (t : ℝ)) / (N : ℝ)) * ((N : ℝ) * ((k : ℝ) + 1) * u) =
          ((N : ℝ) - (t : ℝ)) * ((k : ℝ) + 1) * u := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      field_simp
    have hrhs :
        ((k : ℝ) / ((k : ℝ) + 1) *
          (1 - (m : ℝ) / u * ((K : ℝ) / ((m : ℝ) * (N : ℝ))))) *
          ((N : ℝ) * ((k : ℝ) + 1) * u) =
          (k : ℝ) * ((N : ℝ) * u - (K : ℝ)) := by
      have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := hk1_pos.ne'
      field_simp
    change (((N : ℝ) - (t : ℝ)) / (N : ℝ)) * ((N : ℝ) * ((k : ℝ) + 1) * u) <
      ((k : ℝ) / ((k : ℝ) + 1) *
        (1 - (m : ℝ) / u * ((K : ℝ) / ((m : ℝ) * (N : ℝ))))) *
        ((N : ℝ) * ((k : ℝ) + 1) * u) at hmul_lt
    rw [hlhs, hrhs] at hmul_lt
    have hreal_nat : (N : ℝ) * u + (k : ℝ) * (K : ℝ) < ((k : ℝ) + 1) * ((t : ℝ) * u) := by
      linarith
    rw [hu_cast] at hreal_nat
    have hnat_lt : N * (m - k + 1) + k * K < (k + 1) * (t * (m - k + 1)) := by
      exact_mod_cast hreal_nat
    rwa [mul_comm N (m - k + 1)] at hnat_lt
  have hD_le : D₁ + K - 1 ≤ t * (m - k + 1) := by
    have hdiv_le : (k + 1) * d ≤ M + 1 := Nat.mul_div_le (M + 1) (k + 1)
    have hMK : M + K = (m - k + 1) * N := Nat.sub_add_cancel hK_lt.le
    have hDK_eq : D₁ + K - 1 = d + K := by omega
    have hD_mul : (k + 1) * (D₁ + K - 1) ≤ (m - k + 1) * N + k * K + 1 := by
      calc (k + 1) * (D₁ + K - 1)
          = (k + 1) * d + k * K + K := by rw [hDK_eq]; ring
        _ ≤ (M + 1) + k * K + K := by omega
        _ = (M + K) + k * K + 1 := by ring
        _ = (m - k + 1) * N + k * K + 1 := by rw [hMK]
    exact Nat.le_of_mul_le_mul_left (le_trans hD_mul h_real_ineq) (Nat.succ_pos k)
  have hP_zero : P = 0 := by
    by_contra hP0
    let φ : Fin N × Fin (m - k + 1) → F := fun p ↦ γ ^ ((p.1 : ℕ) * m + (p.2 : ℕ))
    have hφ : Function.Injective φ := injective_block_shift_eval hk1 hkm hinj
    have hsub : (I_agree ×ˢ (Finset.univ : Finset (Fin (m - k + 1)))).image φ ⊆
        P.roots.toFinset := by
      intro a ha
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_product] at hij
      have hi_agree : frsEncodeDegreeLT γ m N K f i = g i := (Finset.mem_filter.mp hij.1).2
      have heval : P.eval (φ (i, j)) = 0 := by
        dsimp [P, frsListEvalMap, φ]
        rw [Polynomial.eval_add, Polynomial.eval_finsetSum]
        have hterm :
            (∑ r : Fin k, ((A r).val * f.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).eval
              (γ ^ ((i : ℕ) * m + (j : ℕ)))) =
            ∑ r : Fin k, (A r).val.eval (γ ^ ((i : ℕ) * m + (j : ℕ))) *
              g i ⟨(j : ℕ) + (r : ℕ), by omega⟩ := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          congr 1
          have hg_eq : g i ⟨(j : ℕ) + (r : ℕ), by omega⟩ =
              frsEncodeDegreeLT γ m N K f i ⟨(j : ℕ) + (r : ℕ), by omega⟩ :=
            congr_fun hi_agree.symm _
          rw [hg_eq, frsEncodeDegreeLT_apply, ← pow_add]
          congr 1
          ring
        rw [hterm]
        exact hΦ i j
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr heval)
    have hcard_le : t * (m - k + 1) ≤ P.natDegree := by
      calc t * (m - k + 1)
          = I_agree.card * (Finset.univ : Finset (Fin (m - k + 1))).card := by
            rw [Finset.card_univ, Fintype.card_fin]
        _ = (I_agree ×ˢ (Finset.univ : Finset (Fin (m - k + 1)))).card :=
            (Finset.card_product _ _).symm
        _ = ((I_agree ×ˢ (Finset.univ : Finset (Fin (m - k + 1)))).image φ).card :=
            (Finset.card_image_of_injective _ hφ).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  exact eq_neg_of_add_eq_zero_right hP_zero

private theorem finrank_ker_frsListEvalMap_le {F : Type*} [Field F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (A : Fin k → F[X]) (hA_ne : ∃ r : Fin k, A r ≠ 0) :
    Module.finrank F (LinearMap.ker (frsListEvalMap γ K k A)) ≤ k - 1 := by
  classical
  let R_nz : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦ A r ≠ 0
  have hR_nz : R_nz.Nonempty := by
    obtain ⟨r, hr⟩ := hA_ne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let s : ℕ := R_nz.inf' hR_nz fun r ↦ (A r).natTrailingDegree
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hR_nz fun r ↦ (A r).natTrailingDegree
  have hr₀_ne : A r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hdvd : ∀ r : Fin k, Polynomial.X ^ s ∣ A r := by
    intro r
    by_cases hr0 : A r = 0
    · simp [hr0]
    · have hs_le : s ≤ (A r).natTrailingDegree :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩)
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd hs_le)
  let A_tilde : Fin k → F[X] := fun r ↦ Classical.choose (hdvd r)
  have hA_eq : ∀ r : Fin k, A r = Polynomial.X ^ s * A_tilde r :=
    fun r ↦ Classical.choose_spec (hdvd r)
  have hAtilde_r₀ : (A_tilde r₀).coeff 0 ≠ 0 := by
    have hcoeff_eq : (A_tilde r₀).coeff 0 = (A r₀).coeff (A r₀).natTrailingDegree := by
      have h1 : (A_tilde r₀).coeff 0 = (A_tilde r₀ * Polynomial.X ^ s).coeff (0 + s) :=
        (Polynomial.coeff_mul_X_pow (A_tilde r₀) s 0).symm
      rw [h1, zero_add, mul_comm, ← hA_eq r₀]
      exact congrArg (A r₀).coeff hr₀_eq
    rw [hcoeff_eq]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hr₀_ne
  let B : F[X] := ∑ r : Fin k, Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)
  have hB0 : B ≠ 0 := by
    intro hB
    have hcoeff : B.coeff (r₀ : ℕ) = 0 := by rw [hB, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hsum :
        (∑ r : Fin k, (Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)).coeff
          (r₀ : ℕ)) = (A_tilde r₀).coeff 0 := by
      have hterm : ∀ r : Fin k,
          (Polynomial.C ((A_tilde r).coeff 0) * Polynomial.X ^ (r : ℕ)).coeff (r₀ : ℕ) =
            if r = r₀ then (A_tilde r).coeff 0 else 0 := by
        intro r
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hval hrr₀ hrr₀
        · rfl
        · exact False.elim (hrr₀ (Fin.ext hval.symm))
        · subst hrr₀
          exact False.elim (hval rfl)
        · rfl
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum] at hcoeff
    exact hAtilde_r₀ hcoeff
  have hB_deg : B.natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  let S : Finset (Fin K) := Finset.univ.filter fun d : Fin K ↦ B.eval (γ ^ (d : ℕ)) = 0
  have hS_card : S.card ≤ k - 1 := by
    let φ : Fin K → F := fun d ↦ γ ^ (d : ℕ)
    have hφ : Function.Injective φ := fun d₁ d₂ hd ↦
      Fin.ext (Fin.mk.inj (hinj (by simpa [φ] using hd :
        γ ^ ((Fin.castLE hK d₁ : Fin (m * N)) : ℕ) =
        γ ^ ((Fin.castLE hK d₂ : Fin (m * N)) : ℕ))))
    have hsub : S.image φ ⊆ B.roots.toFinset := by
      intro a ha
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hB0).mpr (Finset.mem_filter.mp hd).2)
    calc S.card
        = (S.image φ).card := (Finset.card_image_of_injective S hφ).symm
      _ ≤ B.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card B.roots := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := Polynomial.card_roots' B
      _ ≤ k - 1 := hB_deg
  let Θ : LinearMap.ker (frsListEvalMap γ K k A) →ₗ[F] (S → F) :=
    { toFun := fun f d ↦ f.val.val.coeff (d : ℕ)
      map_add' := fun f₁ f₂ ↦ by ext d; simp
      map_smul' := fun c f ↦ by ext d; simp }
  have hΘ_inj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hf0
    have hf1 : f.val.val ≠ 0 := Subtype.coe_injective.ne (Subtype.coe_injective.ne hf0)
    let n : ℕ := f.val.val.natTrailingDegree
    have hn_lt : n < K :=
      lt_of_le_of_lt (Polynomial.natTrailingDegree_le_natDegree _)
        ((Polynomial.natDegree_lt_iff_degree_lt hf1).mpr
            (Polynomial.mem_degreeLT.mp f.val.property))
    have hBeval : B.eval (γ ^ n) = 0 := by
      have hker : frsListEvalMap γ K k A f.val = 0 := LinearMap.mem_ker.mp f.property
      rw [frsListEvalMap_apply] at hker
      have hsum_X :
          Polynomial.X ^ s * ∑ r : Fin k,
            A_tilde r * f.val.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X) = 0 := by
        rw [Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) hker
        rw [← mul_assoc, ← hA_eq r]
      have hsum_zero :
          (∑ r : Fin k, A_tilde r * f.val.val.comp (Polynomial.C (γ ^
              (r : ℕ)) * Polynomial.X)) = 0 :=
        (mul_eq_zero.mp hsum_X).resolve_left (pow_ne_zero s Polynomial.X_ne_zero)
      have hcoeff_n :
          (∑ r : Fin k,
            A_tilde r * f.val.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).coeff n =
                0 := by
        rw [hsum_zero, Polynomial.coeff_zero]
      rw [Polynomial.finsetSum_coeff] at hcoeff_n
      have hterm_n : ∀ r : Fin k,
          (A_tilde r * f.val.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)).coeff n =
            f.val.val.coeff n * ((A_tilde r).coeff 0 * (γ ^ n) ^ (r : ℕ)) := by
        intro r
        let q := f.val.val.comp (Polynomial.C (γ ^ (r : ℕ)) * Polynomial.X)
        rw [Polynomial.coeff_mul]
        have hsingle :
            (∑ x ∈ Finset.antidiagonal n, (A_tilde r).coeff x.1 * q.coeff x.2) =
              (A_tilde r).coeff 0 * q.coeff n := by
          refine Finset.sum_eq_single (0, n) ?_ ?_
          · rintro ⟨x₁, x₂⟩ hx hne
            rw [Finset.mem_antidiagonal] at hx
            have hx₂_lt : x₂ < n := by
              by_contra hx₂_ge
              have hx_eq : (x₁, x₂) = (0, n) := Prod.ext (by omega) (by omega)
              exact hne hx_eq
            have hq0 : q.coeff x₂ = 0 := by
              rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hx₂_lt,
                zero_mul]
            rw [hq0, mul_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_antidiagonal.mpr (zero_add n)))
        rw [hsingle, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul, mul_comm (r : ℕ) n]
        ring
      simp_rw [hterm_n, ← Finset.mul_sum] at hcoeff_n
      have hB_eq : B.eval (γ ^ n) = ∑ r : Fin k, (A_tilde r).coeff 0 * (γ ^ n) ^ (r : ℕ) := by
        simp [B, Polynomial.eval_finsetSum]
      rw [← hB_eq] at hcoeff_n
      exact (mul_eq_zero.mp hcoeff_n).resolve_left
        (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf1)
    have hn_mem : (⟨n, hn_lt⟩ : Fin K) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBeval⟩
    have hzero : f.val.val.coeff n = 0 := congr_fun hf ⟨⟨n, hn_lt⟩, hn_mem⟩
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf1 hzero
  calc Module.finrank F (LinearMap.ker (frsListEvalMap γ K k A))
      ≤ Module.finrank F (S → F) := LinearMap.finrank_le_finrank_of_injective hΘ_inj
    _ = Fintype.card S := Module.finrank_fintype_fun_eq_card F
    _ = S.card := Fintype.card_coe S
    _ ≤ k - 1 := hS_card

private theorem exists_submodule_finrank_eq_of_le {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W₀ : Submodule F V) {d : ℕ} (hle : Module.finrank F W₀ ≤ d)
    (hd : d ≤ Module.finrank F V) :
    ∃ W : Submodule F V, W₀ ≤ W ∧ Module.finrank F W = d := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hle
  induction n generalizing W₀ with
  | zero =>
    rw [zero_add] at hn
    exact ⟨W₀, le_rfl, hn.symm⟩
  | succ n ih =>
    have hlt_V : Module.finrank F W₀ < Module.finrank F V := by omega
    have hW₀_ne_top : W₀ ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt_V
      exact lt_irrefl _ hlt_V
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W₀ := by
      by_contra hall
      push Not at hall
      exact hW₀_ne_top (Submodule.eq_top_iff'.mpr hall)
    let W₁ : Submodule F V := W₀ ⊔ Submodule.span F {v}
    have hW₁_dim : Module.finrank F W₁ = Module.finrank F W₀ + 1 :=
      Submodule.finrank_sup_span_singleton hv
    obtain ⟨W, hW₁W, hWdim⟩ := ih W₁ (by omega) (by omega)
    exact ⟨W, le_trans le_sup_left hW₁W, hWdim⟩

end InternalHelpers

/-! ### 2. Linear-algebraic list-decoding affine-subspace containment -/

section SubspaceContainment

/-- **Guruswami's linear-algebraic list-decoding theorem** for folded Reed–Solomon codes:
given `1 ≤ k ≤ m`, `1 ≤ N`, `K ≤ m * N`, and injective evaluation powers `t ↦ γ ^ t` on
`Fin (m * N)`, for every received word `g : Fin N → Fin m → F` there exists a nonempty affine
subspace `H : AffineSubspace F (Polynomial.degreeLT F K)` with
`Module.finrank F H.direction ≤ k - 1` containing `frsOpenList γ m N K g η`, where
`η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))`. -/
theorem exists_affineSubspace_frsOpenList_subset {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Polynomial.degreeLT F K),
      (H : Set (Polynomial.degreeLT F K)).Nonempty ∧
      Module.finrank F H.direction ≤ k - 1 ∧
      frsOpenList γ m N K g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Polynomial.degreeLT F K)) := by
  let η : ℝ :=
    (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))
  by_cases hK_ge : (m - k + 1) * N ≤ K
  · refine ⟨(⊥ : Submodule F (Polynomial.degreeLT F K)).toAffineSubspace,
      ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩, ?_, fun f hf ↦ ?_⟩
    · rw [Submodule.toAffineSubspace_direction, finrank_bot]
      exact Nat.zero_le _
    · exfalso
      have hf_lt : (hammingDist (frsEncodeDegreeLT γ m N K f) g : ℝ) / N < η :=
        mem_frsOpenList.mp hf
      have h_nonneg : (0 : ℝ) ≤ (hammingDist (frsEncodeDegreeLT γ m N K f) g : ℝ) / N := by
        positivity
      let u : ℝ := (m : ℝ) - (k : ℝ) + 1
      have hu_cast : u = ((m - k + 1 : ℕ) : ℝ) := by
        dsimp [u]
        rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
      have hu_pos : (0 : ℝ) < u := by
        rw [hu_cast]
        exact Nat.cast_pos.mpr (Nat.succ_pos _)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have huN_le_K : u * (N : ℝ) ≤ (K : ℝ) := by
        rw [hu_cast]
        exact_mod_cast hK_ge
      have hone_le : (1 : ℝ) ≤ (m : ℝ) / u * ((K : ℝ) / ((m : ℝ) * (N : ℝ))) := by
        have h_eq : (m : ℝ) / u * ((K : ℝ) / ((m : ℝ) * (N : ℝ))) = (K : ℝ) / (u * (N : ℝ)) := by
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
          have hu_ne : u ≠ 0 := hu_pos.ne'
          field_simp
        rw [h_eq]
        exact (one_le_div (mul_pos hu_pos hN_pos)).mpr huN_le_K
      have hη_nonpos : η ≤ 0 := by
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hk_nonneg (sub_nonpos.mpr hone_le)
      linarith
  · push Not at hK_ge
    rcases Nat.eq_zero_or_pos K with rfl | hK1
    · refine ⟨(⊥ : Submodule F (Polynomial.degreeLT F 0)).toAffineSubspace,
        ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩, ?_, fun f _ ↦ ?_⟩
      · rw [Submodule.toAffineSubspace_direction, finrank_bot]
        exact Nat.zero_le _
      · rw [SetLike.mem_coe, Submodule.mem_toAffineSubspace, Submodule.mem_bot]
        ext1
        have hfdeg := Polynomial.mem_degreeLT.mp f.property
        rw [Nat.cast_zero] at hfdeg
        cases hdeg : f.val.degree with
        | bot => exact Polynomial.degree_eq_bot.mp hdeg
        | coe d =>
          rw [hdeg] at hfdeg
          exact absurd hfdeg (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d)))
    · obtain ⟨A₀, A, hne, hΦ⟩ :=
        exists_interpolation_ker_ne_zero γ m N K k hkm hK_ge g
      let Ψ : Polynomial.degreeLT F K →ₗ[F] F[X] :=
        frsListEvalMap γ K k (fun r ↦ (A r).val)
      have hsol : ∀ f ∈ frsOpenList γ m N K g η, Ψ f = -A₀.val := fun f hf ↦
        frsListEvalMap_eq_neg_of_mem_frsOpenList γ m N K k hk1 hkm hN hK1 hK_ge hinj g
          A₀ A hΦ hf
      by_cases hlist : (frsOpenList γ m N K g η).Nonempty
      · obtain ⟨f₀, hf₀⟩ := hlist
        have hA_ne : ∃ r : Fin k, (A r).val ≠ 0 := by
          by_contra hA0
          push Not at hA0
          have hΨ0 : Ψ f₀ = 0 := by
            simp [Ψ, frsListEvalMap, hA0]
          have hsol_f₀ : Ψ f₀ = -A₀.val := hsol f₀ hf₀
          rw [hΨ0] at hsol_f₀
          have hA₀0 : A₀.val = 0 := neg_eq_zero.mp hsol_f₀.symm
          rcases hne with hne₀ | hneA
          · exact hne₀ (Subtype.ext hA₀0)
          · exact hneA (funext fun r ↦ Subtype.ext (hA0 r))
        refine ⟨AffineSubspace.mk' f₀ (LinearMap.ker Ψ),
          AffineSubspace.mk'_nonempty f₀ (LinearMap.ker Ψ), ?_, fun f hf ↦ ?_⟩
        · rw [AffineSubspace.direction_mk']
          exact finrank_ker_frsListEvalMap_le γ m N K k hk1 hK hinj (fun r ↦ (A r).val) hA_ne
        · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
            map_sub, hsol f hf, hsol f₀ hf₀, sub_self]
      · refine ⟨(⊥ : Submodule F (Polynomial.degreeLT F K)).toAffineSubspace,
          ⟨0, Submodule.mem_toAffineSubspace.mpr (Submodule.zero_mem _)⟩, ?_, fun f hf ↦ ?_⟩
        · rw [Submodule.toAffineSubspace_direction, finrank_bot]
          exact Nat.zero_le _
        · exact False.elim (hlist ⟨f, hf⟩)

/-- Any nonempty affine subspace `H₀` of a finite-dimensional `F`-vector space `V` with
`Module.finrank F H₀.direction ≤ d ≤ Module.finrank F V` extends to a nonempty affine subspace
`H ≥ H₀` of exact direction dimension `Module.finrank F H.direction = d`. -/
theorem exists_affineSubspace_finrank_eq_of_le {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {H₀ : AffineSubspace F V} (hH₀ : (H₀ : Set V).Nonempty)
    {d : ℕ} (hle : Module.finrank F H₀.direction ≤ d) (hd : d ≤ Module.finrank F V) :
    ∃ H : AffineSubspace F V,
      H₀ ≤ H ∧ (H : Set V).Nonempty ∧ Module.finrank F H.direction = d := by
  obtain ⟨p, hp⟩ := hH₀
  obtain ⟨W, hW₀W, hWdim⟩ := exists_submodule_finrank_eq_of_le H₀.direction hle hd
  refine ⟨AffineSubspace.mk' p W, fun q hq ↦ ?_, AffineSubspace.mk'_nonempty p W, ?_⟩
  · rw [AffineSubspace.mem_mk']
    exact hW₀W (AffineSubspace.vsub_mem_direction hq hp)
  · rw [AffineSubspace.direction_mk', hWdim]

/-- Exact-dimension variant of `exists_affineSubspace_frsOpenList_subset`: whenever additionally
`k - 1 ≤ K`, the capturing nonempty affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)`
can be chosen to have exact direction dimension `Module.finrank F H.direction = k - 1`. -/
theorem exists_affineSubspace_frsOpenList_subset_finrank_eq
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hkK : k - 1 ≤ K)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Polynomial.degreeLT F K),
      (H : Set (Polynomial.degreeLT F K)).Nonempty ∧
      Module.finrank F H.direction = k - 1 ∧
      frsOpenList γ m N K g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Polynomial.degreeLT F K)) := by
  obtain ⟨H₀, hH₀_ne, hH₀_dim, hH₀_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset γ m N K k hk1 hkm hN hK hinj g
  have hfin : Module.Finite F (Polynomial.degreeLT F K) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F K).symm
  have hdim_V : Module.finrank F (Polynomial.degreeLT F K) = K := by
    rw [(Polynomial.degreeLTEquiv F K).finrank_eq, Module.finrank_fin_fun]
  have hk_le : k - 1 ≤ Module.finrank F (Polynomial.degreeLT F K) := by
    rw [hdim_V]
    exact hkK
  obtain ⟨H, hH₀H, hH_ne, hH_dim⟩ :=
    exists_affineSubspace_finrank_eq_of_le hH₀_ne hH₀_dim hk_le
  exact ⟨H, hH_ne, hH_dim, Set.Subset.trans hH₀_sub hH₀H⟩

end SubspaceContainment

/-! ### 3. Code-space image corollaries and finite-field cardinality bounds -/

section CodeSpaceAndCardinality

private theorem mem_map_frsEncodeDegreeLT_of_mem {F : Type*} [Field F] [DecidableEq F]
    {γ : F} {m N K : ℕ} {g : Fin N → Fin m → F} {η : ℝ}
    {H : AffineSubspace F (Polynomial.degreeLT F K)}
    (hsub : frsOpenList γ m N K g η ⊆ (H : Set (Polynomial.degreeLT F K))) :
    {c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) | (hammingDist c g : ℝ) / N < η} ⊆
      ((H.map (frsEncodeDegreeLT γ m N K).toAffineMap :
        AffineSubspace F (Fin N → Fin m → F)) : Set (Fin N → Fin m → F)) := by
  rintro c ⟨hc_code, hc_dist⟩
  rw [SetLike.mem_coe, frsCode_def, LinearMap.mem_range] at hc_code
  obtain ⟨f, rfl⟩ := hc_code
  exact AffineSubspace.mem_map_of_mem _ (hsub (mem_frsOpenList.mpr hc_dist))

/-- Code-space image corollary of `exists_affineSubspace_frsOpenList_subset`: all codewords in
`frsCode γ m N K` within open fractional block-Hamming radius
`η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))` of `g` lie inside a nonempty
affine subspace `H : AffineSubspace F (Fin N → Fin m → F)` contained in `frsCode γ m N K` with
`Module.finrank F H.direction ≤ k - 1`. -/
theorem exists_affineSubspace_frsCode_list_subset
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Module.finrank F H.direction ≤ k - 1 ∧
      {c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
        (hammingDist c g : ℝ) / N <
          (k : ℝ) / (k + 1) *
            (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))} ⊆
        (H : Set (Fin N → Fin m → F)) := by
  obtain ⟨H₀, hH₀_ne, hH₀_dim, hH₀_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset γ m N K k hk1 hkm hN hK hinj g
  refine ⟨H₀.map (frsEncodeDegreeLT γ m N K).toAffineMap, ?_,
    coe_map_frsEncodeDegreeLT_subset γ m N K H₀, ?_, mem_map_frsEncodeDegreeLT_of_mem hH₀_sub⟩
  · exact Set.nonempty_coe_sort.mp
      ((nonempty_map_frsEncodeDegreeLT γ m N K H₀).mpr (Set.nonempty_coe_sort.mpr hH₀_ne))
  · rw [finrank_map_frsEncodeDegreeLT hinj hK H₀]
    exact hH₀_dim

/-- Exact-dimension code-space image corollary: whenever additionally `k - 1 ≤ K`, the capturing
nonempty affine subspace `H : AffineSubspace F (Fin N → Fin m → F)` contained in `frsCode γ m N K`
has exact direction dimension `Module.finrank F H.direction = k - 1`. -/
theorem exists_affineSubspace_frsCode_list_subset_finrank_eq
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hkK : k - 1 ≤ K)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Module.finrank F H.direction = k - 1 ∧
      {c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
        (hammingDist c g : ℝ) / N <
          (k : ℝ) / (k + 1) *
            (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))} ⊆
        (H : Set (Fin N → Fin m → F)) := by
  obtain ⟨H₀, hH₀_ne, hH₀_dim, hH₀_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset_finrank_eq γ m N K k hk1 hkm hN hK hkK hinj g
  refine ⟨H₀.map (frsEncodeDegreeLT γ m N K).toAffineMap, ?_,
    coe_map_frsEncodeDegreeLT_subset γ m N K H₀, ?_, mem_map_frsEncodeDegreeLT_of_mem hH₀_sub⟩
  · exact Set.nonempty_coe_sort.mp
      ((nonempty_map_frsEncodeDegreeLT γ m N K H₀).mpr (Set.nonempty_coe_sort.mpr hH₀_ne))
  · rw [finrank_map_frsEncodeDegreeLT hinj hK H₀]
    exact hH₀_dim

private noncomputable def affineSubspaceEquivFinFun {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {H : AffineSubspace F V} (hH : (H : Set V).Nonempty) :
    ↥H ≃ (Fin (Module.finrank F H.direction) → F) :=
  let p : V := hH.some
  have hp : p ∈ H := hH.some_mem
  let e₁ : ↥H ≃ H.direction :=
    { toFun := fun q ↦ ⟨q.val -ᵥ p, AffineSubspace.vsub_mem_direction q.property hp⟩
      invFun := fun v ↦ ⟨v.val +ᵥ p, AffineSubspace.vadd_mem_of_mem_direction v.property hp⟩
      left_inv := fun q ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }
  let b : Module.Basis (Fin (Module.finrank F H.direction)) F H.direction :=
    Module.finBasisOfFinrankEq F H.direction rfl
  e₁.trans b.equivFun.toEquiv

/-- Over a finite field `F`, any nonempty affine subspace `H` of a finite-dimensional `F`-vector
space has cardinality `Nat.card ↥H = Fintype.card F ^ Module.finrank F H.direction`. -/
theorem natCard_affineSubspace_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {H : AffineSubspace F V} (hH : (H : Set V).Nonempty) :
    Nat.card ↥H = Fintype.card F ^ Module.finrank F H.direction := by
  rw [Nat.card_congr (affineSubspaceEquivFinFun hH), Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin (Module.finrank F H.direction)), Fintype.card_fin,
    Nat.card_eq_fintype_card]

/-- Over a finite field `F`, any nonempty affine subspace `H` of a finite-dimensional `F`-vector
space with `Module.finrank F H.direction ≤ d` satisfies `Nat.card ↥H ≤ Fintype.card F ^ d`. -/
theorem natCard_affineSubspace_le_of_finrank_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    {H : AffineSubspace F V} (hH : (H : Set V).Nonempty) {d : ℕ}
    (hd : Module.finrank F H.direction ≤ d) :
    Nat.card ↥H ≤ Fintype.card F ^ d := by
  rw [natCard_affineSubspace_eq hH]
  exact Nat.pow_le_pow_right Fintype.card_pos hd

/-- Finite-field cardinality bound on the capturing message affine subspace: over a finite field
`F`, there exists a nonempty affine subspace `H : AffineSubspace F (Polynomial.degreeLT F K)`
with `Nat.card ↥H ≤ Fintype.card F ^ (k - 1)` containing `frsOpenList γ m N K g η`. -/
theorem exists_affineSubspace_frsOpenList_subset_natCard
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Polynomial.degreeLT F K),
      (H : Set (Polynomial.degreeLT F K)).Nonempty ∧
      Nat.card ↥H ≤ Fintype.card F ^ (k - 1) ∧
      frsOpenList γ m N K g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Polynomial.degreeLT F K)) := by
  obtain ⟨H, hH_ne, hH_dim, hH_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset γ m N K k hk1 hkm hN hK hinj g
  have hfin : Module.Finite F (Polynomial.degreeLT F K) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F K).symm
  exact ⟨H, hH_ne, natCard_affineSubspace_le_of_finrank_le hH_ne hH_dim, hH_sub⟩

/-- Exact finite-field cardinality formula on the capturing message affine subspace when
`k - 1 ≤ K`: there exists a nonempty affine subspace
`H : AffineSubspace F (Polynomial.degreeLT F K)` with `Nat.card ↥H = Fintype.card F ^ (k - 1)`
containing `frsOpenList γ m N K g η`. -/
theorem exists_affineSubspace_frsOpenList_subset_natCard_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hkK : k - 1 ≤ K)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Polynomial.degreeLT F K),
      (H : Set (Polynomial.degreeLT F K)).Nonempty ∧
      Nat.card ↥H = Fintype.card F ^ (k - 1) ∧
      frsOpenList γ m N K g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Polynomial.degreeLT F K)) := by
  obtain ⟨H, hH_ne, hH_dim, hH_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset_finrank_eq γ m N K k hk1 hkm hN hK hkK hinj g
  have hfin : Module.Finite F (Polynomial.degreeLT F K) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F K).symm
  refine ⟨H, hH_ne, ?_, hH_sub⟩
  rw [natCard_affineSubspace_eq hH_ne, hH_dim]

/-- Finite-field cardinality bound on the capturing code-space affine subspace: over a finite
field `F`, there exists a nonempty affine subspace `H : AffineSubspace F (Fin N → Fin m → F)`
contained in `frsCode γ m N K` with `Nat.card ↥H ≤ Fintype.card F ^ (k - 1)` containing all
codewords in the open fractional Hamming ball of radius
`η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))` around `g`. -/
theorem exists_affineSubspace_frsCode_list_subset_natCard
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Nat.card ↥H ≤ Fintype.card F ^ (k - 1) ∧
      {c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
        (hammingDist c g : ℝ) / N <
          (k : ℝ) / (k + 1) *
            (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))} ⊆
        (H : Set (Fin N → Fin m → F)) := by
  obtain ⟨H, hH_ne, hH_code, hH_dim, hH_sub⟩ :=
    exists_affineSubspace_frsCode_list_subset γ m N K k hk1 hkm hN hK hinj g
  exact ⟨H, hH_ne, hH_code, natCard_affineSubspace_le_of_finrank_le hH_ne hH_dim, hH_sub⟩

/-- Exact finite-field cardinality formula on the capturing code-space affine subspace when
`k - 1 ≤ K`: there exists a nonempty affine subspace `H : AffineSubspace F (Fin N → Fin m → F)`
contained in `frsCode γ m N K` with `Nat.card ↥H = Fintype.card F ^ (k - 1)` containing all
codewords in the open fractional Hamming ball around `g`. -/
theorem exists_affineSubspace_frsCode_list_subset_natCard_eq
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hkK : k - 1 ≤ K)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Nat.card ↥H = Fintype.card F ^ (k - 1) ∧
      {c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
        (hammingDist c g : ℝ) / N <
          (k : ℝ) / (k + 1) *
            (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))} ⊆
        (H : Set (Fin N → Fin m → F)) := by
  obtain ⟨H, hH_ne, hH_code, hH_dim, hH_sub⟩ :=
    exists_affineSubspace_frsCode_list_subset_finrank_eq γ m N K k hk1 hkm hN hK hkK hinj g
  refine ⟨H, hH_ne, hH_code, ?_, hH_sub⟩
  rw [natCard_affineSubspace_eq hH_ne, hH_dim]

/-- **Guruswami list-size upper bound** in message space: over a finite field `F`, the open
fractional Hamming ball `frsOpenList γ m N K g η` has cardinality at most
`Fintype.card F ^ (k - 1)`. -/
theorem natCard_frsOpenList_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    Nat.card ↥(frsOpenList γ m N K g
      ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N))))) ≤
      Fintype.card F ^ (k - 1) := by
  obtain ⟨H, hH_ne, hH_card, hH_sub⟩ :=
    exists_affineSubspace_frsOpenList_subset_natCard γ m N K k hk1 hkm hN hK hinj g
  have hfin : Module.Finite F (Polynomial.degreeLT F K) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F K).symm
  have hfinH : Finite ↥H := Finite.of_equiv _ (affineSubspaceEquivFinFun hH_ne).symm
  have hinj_inc :
      Function.Injective (fun x : ↥(frsOpenList γ m N K g _) ↦ (⟨x.val, hH_sub x.property⟩ : ↥H)) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥H ↦ (z : Polynomial.degreeLT F K)) h)
  exact (Nat.card_le_card_of_injective _ hinj_inc).trans hH_card

/-- **Guruswami list-size upper bound** in code space: over a finite field `F`, the number of
codewords `c ∈ frsCode γ m N K` within open fractional block-Hamming distance
`(k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))` of `g` is at most
`Fintype.card F ^ min (k - 1) K` (and hence at most `Fintype.card F ^ (k - 1)`). -/
theorem natCard_frsCode_list_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    Nat.card ↥{c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
      (hammingDist c g : ℝ) / N <
        (k : ℝ) / (k + 1) *
          (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))} ≤
      Fintype.card F ^ min (k - 1) K := by
  let η : ℝ :=
    (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))
  rcases le_total (k - 1) K with hkK | hKk
  · rw [min_eq_left hkK]
    obtain ⟨H, hH_ne, _, hH_card, hH_sub⟩ :=
      exists_affineSubspace_frsCode_list_subset_natCard_eq
        γ m N K k hk1 hkm hN hK hkK hinj g
    have hfinH : Finite ↥H := Finite.of_equiv _ (affineSubspaceEquivFinFun hH_ne).symm
    have hinj_inc :
        Function.Injective
          (fun x : ↥{c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
            (hammingDist c g : ℝ) / N < η} ↦ (⟨x.val, hH_sub x.property⟩ : ↥H)) :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥H ↦ (z : Fin N → Fin m → F)) h)
    exact (Nat.card_le_card_of_injective _ hinj_inc).trans hH_card.le
  · rw [min_eq_right hKk]
    have hfin_deg : Finite (Polynomial.degreeLT F K) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv F K).toEquiv.symm
    have hfin_code : Finite ↥(frsCode γ m N K) :=
      Finite.of_equiv _ (frsEncodingEquiv hinj hK).toEquiv
    have hinj_inc :
        Function.Injective
          (fun x : ↥{c ∈ (frsCode γ m N K : Set (Fin N → Fin m → F)) |
            (hammingDist c g : ℝ) / N < η} ↦ (⟨x.val, x.property.1⟩ : ↥(frsCode γ m N K))) :=
      fun _ _ h ↦
        Subtype.ext (congrArg (fun z : ↥(frsCode γ m N K) ↦ (z : Fin N → Fin m → F)) h)
    have hcard_code := Nat.card_le_card_of_injective _ hinj_inc
    rw [natCard_frsCode hinj hK, Nat.card_eq_fintype_card (α := F)] at hcard_code
    exact hcard_code

end CodeSpaceAndCardinality

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section ConcreteWitness

local instance instFactPrimeThirtySevenLinAlg : Fact (Nat.Prime 37) := ⟨by decide⟩

local instance instFactPrimeSevenLinAlg : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem injective_pow_fin_zmod_thirtyseven :
    Function.Injective (fun t : Fin (5 * 7) ↦ (2 : ZMod 37) ^ (t : ℕ)) := by
  decide

/-- Non-vacuity witness over `ZMod 37` (`γ = 2`, `m = 5`, `N = 7`, `K = 7`, `k = 3`): the code
`frsCode (2 : ZMod 37) 5 7 7` has minimum block distance `6` (unique decoding radius `≤ 2`), while
linear-algebraic list decoding at fractional radius `1 / 2` captures all codewords within `3` block
errors inside a `2`-dimensional affine subspace of `frsCode (2 : ZMod 37) 5 7 7` of cardinality
`37 ^ 2 = 1369`. -/
theorem exists_frsCode_list_witness_zmod_thirtyseven (g : Fin 7 → Fin 5 → ZMod 37) :
    (frsCode (2 : ZMod 37) 5 7 7 : Set (Fin 7 → Fin 5 → ZMod 37)).hammingMinDist = 6 ∧
    ∃ H : AffineSubspace (ZMod 37) (Fin 7 → Fin 5 → ZMod 37),
      (H : Set (Fin 7 → Fin 5 → ZMod 37)).Nonempty ∧
      (H : Set (Fin 7 → Fin 5 → ZMod 37)) ⊆ frsCode (2 : ZMod 37) 5 7 7 ∧
      Module.finrank (ZMod 37) H.direction = 2 ∧
      Nat.card ↥H = 37 ^ 2 ∧
      {c ∈ (frsCode (2 : ZMod 37) 5 7 7 : Set (Fin 7 → Fin 5 → ZMod 37)) |
        (hammingDist c g : ℝ) / 7 < 1 / 2} ⊆
        (H : Set (Fin 7 → Fin 5 → ZMod 37)) := by
  have hdmin :
      (frsCode (2 : ZMod 37) 5 7 7 : Set (Fin 7 → Fin 5 → ZMod 37)).hammingMinDist = 6 := by
    simpa using hammingMinDist_frsCode injective_pow_fin_zmod_thirtyseven (by omega) (by omega)
  obtain ⟨H, hH_ne, hH_code, hH_dim, hH_sub⟩ :=
    exists_affineSubspace_frsCode_list_subset_finrank_eq
      (2 : ZMod 37) 5 7 7 3 (by omega) (by omega) (by omega) (by omega) (by omega)
      injective_pow_fin_zmod_thirtyseven g
  have hsub_eq :
      {c ∈ (frsCode (2 : ZMod 37) 5 7 7 : Set (Fin 7 → Fin 5 → ZMod 37)) |
        (hammingDist c g : ℝ) / 7 < 1 / 2} =
      {c ∈ (frsCode (2 : ZMod 37) 5 7 7 : Set (Fin 7 → Fin 5 → ZMod 37)) |
        (hammingDist c g : ℝ) / 7 <
          (3 : ℝ) / (3 + 1) * (1 - (5 : ℝ) / (5 - 3 + 1) * ((7 : ℝ) / ((5 : ℝ) * 7)))} := by
    congr 1
    ext c
    norm_num
  rw [hsub_eq]
  have hcard : Nat.card ↥H = 37 ^ 2 := by
    rw [natCard_affineSubspace_eq hH_ne, hH_dim, ZMod.card]
  exact ⟨hdmin, H, hH_ne, hH_code, hH_dim, hcard, hH_sub⟩

/-- Sharpness witness for the affine dimension bound `k - 1` over `ZMod 7` (`γ = 3`, `m = 3`,
`N = 2`, `K = 4`, `k = 3`): the homogeneous operator
`f ↦ 3 * f(X) + 3 * f(3 X) + f(9 X)` on `Polynomial.degreeLT (ZMod 7) 4` has characteristic
polynomial `3 + 3 Z + Z^2 = (Z - 1)(Z - 3)` with roots `3^0` and `3^1`, yielding a kernel of
exact dimension `k - 1 = 2`. -/
theorem finrank_ker_frsListEvalMap_sharpness_zmod_seven :
    Module.finrank (ZMod 7) (LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1])) =
      2 := by
  have hinj : Function.Injective (fun t : Fin (3 * 2) ↦ (3 : ZMod 7) ^ (t : ℕ)) := by decide
  have hA0 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 0 ≠ 0 :=
    Polynomial.C_ne_zero.mpr (by decide : (3 : ZMod 7) ≠ 0)
  have hle :
      Module.finrank (ZMod 7) (LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1])) ≤
        2 :=
    finrank_ker_frsListEvalMap_le (3 : ZMod 7) 3 2 4 3 (by omega) (by omega) hinj ![3, 3, 1]
      ⟨0, hA0⟩
  let f₀ : Polynomial.degreeLT (ZMod 7) 4 := ⟨1, by simp [Polynomial.mem_degreeLT]⟩
  let f₁ : Polynomial.degreeLT (ZMod 7) 4 := ⟨Polynomial.X, by simp [Polynomial.mem_degreeLT]⟩
  have hf₀_ker : f₀ ∈ LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1]) := by
    rw [LinearMap.mem_ker]
    have h0 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 0 = 3 := rfl
    have h1 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 1 = 3 := rfl
    have h2 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 2 = 1 := rfl
    have hpoly : frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1] f₀ =
        Polynomial.C ((3 : ZMod 7) + 3 + 1) := by
      simp only [frsListEvalMap_apply, Fin.sum_univ_three, h0, h1, h2, f₀, Polynomial.one_comp,
        map_add, map_ofNat, map_one]
      ring
    have hscalar : (3 : ZMod 7) + 3 + 1 = 0 := by decide
    rw [hpoly, hscalar, map_zero]
  have hf₁_ker : f₁ ∈ LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1]) := by
    rw [LinearMap.mem_ker]
    have h0 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 0 = Polynomial.C 3 := rfl
    have h1 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 1 = Polynomial.C 3 := rfl
    have h2 : (![3, 3, 1] : Fin 3 → (ZMod 7)[X]) 2 = Polynomial.C 1 := rfl
    have hcoeff : (3 : ZMod 7) * (3 : ZMod 7) ^ 0 + (3 : ZMod 7) * (3 : ZMod 7) ^ 1 +
        (1 : ZMod 7) * (3 : ZMod 7) ^ 2 = 0 := by decide
    calc frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1] f₁
        = Polynomial.C ((3 : ZMod 7) * (3 : ZMod 7) ^ 0 + (3 : ZMod 7) * (3 : ZMod 7) ^ 1 +
            (1 : ZMod 7) * (3 : ZMod 7) ^ 2) * Polynomial.X := by
          simp only [frsListEvalMap_apply, Fin.sum_univ_three, h0, h1, h2, f₁, Polynomial.X_comp,
            Fin.val_zero, Fin.val_one, Fin.val_two, map_add, map_mul]
          ring
      _ = 0 := by rw [hcoeff, map_zero, zero_mul]
  let v : Fin 2 → LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1]) :=
    ![⟨f₀, hf₀_ker⟩, ⟨f₁, hf₁_ker⟩]
  have hv : LinearIndependent (ZMod 7) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have h0 : c 0 = 0 := by
      have hc0 := congrArg (fun x : LinearMap.ker _ ↦ x.val.val.coeff 0) hc
      simpa [v, f₀, f₁, Fin.sum_univ_two] using hc0
    have h1 : c 1 = 0 := by
      have hc1 := congrArg (fun x : LinearMap.ker _ ↦ x.val.val.coeff 1) hc
      simpa [v, f₀, f₁, Fin.sum_univ_two, Polynomial.coeff_one] using hc1
    fin_cases s <;> assumption
  have hfin : Module.Finite (ZMod 7) (Polynomial.degreeLT (ZMod 7) 4) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv (ZMod 7) 4).symm
  have hge :
      2 ≤ Module.finrank (ZMod 7)
        (LinearMap.ker (frsListEvalMap (3 : ZMod 7) 4 3 ![3, 3, 1])) := by
    simpa using hv.fintype_card_le_finrank
  omega

end ConcreteWitness

end InformationTheory
