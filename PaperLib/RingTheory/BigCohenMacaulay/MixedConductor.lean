/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.BigCohenMacaulay.FractionTower
public import PaperLib.RingTheory.BigCohenMacaulay.MonicSplitting
public import PaperLib.RingTheory.BigCohenMacaulay.PerfectoidTower
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Regular.Flat

/-!
# Regularity Transfer and Conductor Denominator Bounds in Mixed Characteristic

This module provides the auxiliary lemmas for `MixedBcm`:
- transitivity of `p`-complete faithful flatness and flat transfer of regular elements;
- persistence of `g`-regularity modulo `p ^ K` and in `p`-adically Hausdorff rings;
- weak regularity of `(p, X₀, …, X_{d-1})` in `MvPowerSeries (Fin d) W` and any
  `p`-completely flat algebra over it;
- `p`-adic Cauchy convergence for elements in `Ideal.span {c_B, p ^ M}` for all `M ≥ a + 1`;
- clearing conductor denominators using `exists_invert_g_perfectoid_with_mod_map` on a single
  fixed perfectoid ring `B₀` already splitting `minpoly A₀ θ`.

## References

* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Ideal IsLocalRing RingTheory.Sequence
open scoped nonZeroDivisors TensorProduct Pointwise

universe u

namespace BigCohenMacaulay

namespace MixedConductor

section RegularityAndFlat

/-- Transitivity of `p`-complete faithful flatness along `R → A₀ → A'`. -/
theorem faithfullyFlat_mod_p_pow_trans {R A₀ A' : Type u} [CommRing R] [CommRing A₀]
    [CommRing A'] [Algebra R A₀] [Algebra A₀ A'] [Algebra R A'] [IsScalarTower R A₀ A']
    {p : ℕ}
    (h1 : ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)))
    (h2 : ∀ N : ℕ, Module.FaithfullyFlat (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))) :
    ∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := by
  intro N
  have hmap1 :
      (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = Ideal.span {(p : A₀) ^ N} := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  have hmap2 : (Ideal.span {(p : R) ^ N}).map (algebraMap R A') =
      (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A') := by
    rw [← hmap1, Ideal.map_map, ← IsScalarTower.algebraMap_eq R A₀ A']
  let e1 : (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) ≃+*
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) := Ideal.quotEquivOfEq hmap1
  let e2 : (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) ≃+*
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A')) := Ideal.quotEquivOfEq hmap2.symm
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    (e1.toRingHom.comp (algebraMap _ _)).toAlgebra
  have h1' : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) :=
    _root_.DirectSummand.faithfullyFlat_of_ringEquiv (RingEquiv.refl _) e1 (fun _ ↦ rfl) (h1 N)
  let _ : Algebra (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    ((algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _).comp
      (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _)).toAlgebra
  have : IsScalarTower (R ⧸ Ideal.span {(p : R) ^ N}) (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h12 : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A')) :=
    Module.FaithfullyFlat.trans _ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
  refine _root_.DirectSummand.faithfullyFlat_of_ringEquiv
    (RingEquiv.refl _) e2 (fun r ↦ ?_) h12
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
  change e2 (algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N}) _
    (e1 (algebraMap (R ⧸ Ideal.span {(p : R) ^ N}) _ (Ideal.Quotient.mk _ x)))) = _
  have hstep1 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A₀, Ideal.Quotient.algebraMap_eq]
  have hstep2 : e1 (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A₀ x) := Ideal.quotEquivOfEq_mk hmap1 _
  have hstep3 : algebraMap (A₀ ⧸ Ideal.span {(p : A₀) ^ N})
      (A' ⧸ (Ideal.span {(p : A₀) ^ N}).map (algebraMap A₀ A'))
      (Ideal.Quotient.mk _ (algebraMap R A₀ x)) =
      Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply A₀ (A₀ ⧸ Ideal.span {(p : A₀) ^ N}),
      IsScalarTower.algebraMap_apply A₀ A', Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R A₀ A']
  have hstep4 : algebraMap (R ⧸ Ideal.span {(p : R) ^ N})
      (A' ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A'))
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A' x) := by
    rw [← Ideal.Quotient.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply R (R ⧸ Ideal.span {(p : R) ^ N}),
      IsScalarTower.algebraMap_apply R A', Ideal.Quotient.algebraMap_eq]
  rw [hstep1, hstep2, hstep3, RingEquiv.refl_apply, hstep4]
  exact Ideal.quotEquivOfEq_mk hmap2.symm _

/-- Flat algebras preserve regular elements. -/
theorem isSMulRegular_algebraMap_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] {g : A} (hg : IsSMulRegular A g) :
    IsSMulRegular B (algebraMap A B g) := by
  have hlin : Function.Injective (LinearMap.mulLeft A g) := hg
  have hlt : Function.Injective (LinearMap.lTensor B (LinearMap.mulLeft A g)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.mulLeft A g) hlin
  intro b₁ b₂ hb
  have h1 :
      (TensorProduct.rid A B) ((LinearMap.lTensor B (LinearMap.mulLeft A g)) (b₁ ⊗ₜ[A] 1)) =
      (TensorProduct.rid A B)
        ((LinearMap.lTensor B (LinearMap.mulLeft A g)) (b₂ ⊗ₜ[A] 1)) := by
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, mul_one,
      TensorProduct.rid_tmul, Algebra.smul_def]
    exact hb
  have h2 := (TensorProduct.rid A B).injective h1
  have h3 := hlt h2
  have h4 := congrArg (TensorProduct.rid A B) h3
  simpa only [TensorProduct.rid_tmul, one_smul] using h4

/-- If `p` is regular on `R` and `g` is regular on `R ⧸ (p)`, then `g` is regular on
`R ⧸ (p ^ K)` for all `K : ℕ`. -/
theorem isSMulRegular_mod_p_pow_of_isSMulRegular_mod_p {R : Type u} [CommRing R]
    {p : ℕ} (hp : IsSMulRegular R (p : R)) {g : R}
    (hg : IsSMulRegular (R ⧸ Ideal.span {(p : R)}) g) (K : ℕ) :
    IsSMulRegular (R ⧸ Ideal.span {(p : R) ^ K}) g := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (Ideal.span {(p : R) ^ K}) (g * x) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  induction K generalizing x with
  | zero =>
    rw [pow_zero]
    exact one_dvd x
  | succ K ih =>
    obtain ⟨y, hy⟩ := hq
    have hx_mem : (p : R) ∣ x := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      apply hg.right_eq_zero_of_smul
      change Ideal.Quotient.mk (Ideal.span {(p : R)}) (g * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hy, pow_succ']
      exact ⟨(p : R) ^ K * y, by ring⟩
    obtain ⟨x', rfl⟩ := hx_mem
    have hgx' : (p : R) ^ K ∣ g * x' := by
      refine ⟨y, hp ?_⟩
      change (p : R) * (g * x') = (p : R) * ((p : R) ^ K * y)
      calc (p : R) * (g * x') = g * ((p : R) * x') := by ring
        _ = (p : R) ^ (K + 1) * y := hy
        _ = (p : R) * ((p : R) ^ K * y) := by rw [pow_succ', mul_assoc]
    obtain ⟨z, rfl⟩ := ih x' hgx'
    exact ⟨z, by rw [pow_succ', mul_assoc]⟩

/-- If `B` is `(p)`-adically Hausdorff and `g` is regular modulo `p ^ K` for all `K : ℕ`, then `g`
is regular on `B`. -/
theorem isSMulRegular_of_isSMulRegular_mod_p_pow {B : Type u} [CommRing B] {p : ℕ}
    (hhaus : IsHausdorff (Ideal.span {(p : B)}) B) {g : B}
    (hg : ∀ K : ℕ, IsSMulRegular (B ⧸ Ideal.span {(p : B) ^ K}) g) :
    IsSMulRegular B g := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro b hb
  change g * b = 0 at hb
  apply hhaus.haus
  intro n
  rw [SModEq.zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self, Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (hg n).right_eq_zero_of_smul
  change Ideal.Quotient.mk (Ideal.span {(p : B) ^ n}) (g * b) = 0
  rw [hb, map_zero]

private noncomputable def projBelowOne {k : Type*} [CommRing k] {d : ℕ}
    (l : ℕ) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun α ↦ if ∀ j : Fin d, j.val < l → α j < 1 then MvPowerSeries.coeff α f else 0

private lemma coeff_projBelowOne {k : Type*} [CommRing k] {d : ℕ}
    (l : ℕ) (f : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (projBelowOne l f) =
      if ∀ j : Fin d, j.val < l → α j < 1 then MvPowerSeries.coeff α f else 0 :=
  rfl

private noncomputable def quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (f : MvPowerSeries (Fin d) k) : MvPowerSeries (Fin d) k :=
  fun β ↦
    if ∀ t : Fin d, t.val < j.val → β t < 1 then
      MvPowerSeries.coeff (β + Finsupp.single j 1) f
    else 0

private lemma coeff_quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (f : MvPowerSeries (Fin d) k) (β : Fin d →₀ ℕ) :
    MvPowerSeries.coeff β (quotXOne j f) =
      if ∀ t : Fin d, t.val < j.val → β t < 1 then
        MvPowerSeries.coeff (β + Finsupp.single j 1) f
      else 0 :=
  rfl

private lemma coeff_X_mul_one {k : Type*} [CommRing k] {d : ℕ}
    (j : Fin d) (g : MvPowerSeries (Fin d) k) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α ((MvPowerSeries.X j : MvPowerSeries (Fin d) k) * g) =
      if 1 ≤ α j then MvPowerSeries.coeff (α - Finsupp.single j 1) g else 0 := by
  have hX : (MvPowerSeries.X j : MvPowerSeries (Fin d) k) =
      MvPowerSeries.monomial (Finsupp.single j 1) (1 : k) := by
    rw [← pow_one (MvPowerSeries.X j : MvPowerSeries (Fin d) k), MvPowerSeries.X_pow_eq]
  rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hle : Finsupp.single j (1 : ℕ) ≤ α ↔ 1 ≤ α j := by
    constructor
    · intro h; simpa using h j
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · simp [hi]
  simp only [hle]

private lemma projBelowOne_add_sum_quotXOne {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (f : MvPowerSeries (Fin d) k) :
    f = projBelowOne l.val f +
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) *
          quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ f := by
  classical
  ext α
  rw [map_add, coeff_projBelowOne]
  simp_rw [map_sum, coeff_X_mul_one]
  by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < 1
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < 1 then MvPowerSeries.coeff α f else 0) =
          MvPowerSeries.coeff α f :=
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hzero : ∀ j : Fin l.val,
        (if 1 ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩ then
          MvPowerSeries.coeff (α - Finsupp.single ⟨j.val, lt_trans j.isLt l.isLt⟩ 1)
            (quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ f)
        else 0) = 0 := by
      intro j
      have hj : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < 1 := hlt _ j.isLt
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj)
    rw [hproj, Finset.sum_eq_zero (fun j _ ↦ hzero j), add_zero]
  · have hproj :
        (if ∀ j : Fin d, j.val < l.val → α j < 1 then MvPowerSeries.coeff α f else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hproj, zero_add]
    push Not at hlt
    obtain ⟨j₀, hj₀_lt, hj₀_le⟩ := hlt
    have hex : ∃ n : ℕ, n < l.val ∧ ∃ hn : n < d, 1 ≤ α ⟨n, hn⟩ :=
      ⟨j₀.val, hj₀_lt, j₀.isLt, hj₀_le⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    have hn₀_lt : n₀ < l.val := hn₀_spec.1
    obtain ⟨hn₀_d, hn₀_le⟩ := hn₀_spec.2
    let jstar : Fin l.val := ⟨n₀, hn₀_lt⟩
    let j₀' : Fin d := ⟨n₀, hn₀_d⟩
    let α' : Fin d →₀ ℕ := α - Finsupp.single j₀' (1 : ℕ)
    rw [Finset.sum_eq_single jstar]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
      symm
      change MvPowerSeries.coeff α' (quotXOne j₀' f) = MvPowerSeries.coeff α f
      rw [coeff_quotXOne]
      have hmin : ∀ t : Fin d, t.val < n₀ → α' t < 1 := by
        intro t ht
        have hne : t ≠ j₀' := fun h ↦ ne_of_lt ht (congrArg Fin.val h)
        have hcoord : α' t = α t := by
          dsimp only [α']
          simp [Finsupp.tsub_apply, hne.symm]
        rw [hcoord]
        by_contra hge
        exact Nat.find_min hex ht ⟨lt_trans ht hn₀_lt, t.isLt, not_lt.mp hge⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmin h)]
      have hadd : α' + Finsupp.single j₀' (1 : ℕ) = α := by
        ext i
        dsimp only [α']
        by_cases hi : i = j₀'
        · rw [hi, add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact Nat.sub_add_cancel hn₀_le
        · simp [hi]
      rw [hadd]
    · intro j _ hj_ne
      by_cases hM : 1 ≤ α ⟨j.val, lt_trans j.isLt l.isLt⟩
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hM h), coeff_quotXOne]
        have hj_gt : n₀ < j.val := by
          by_contra hle
          have hlt_j : j.val < n₀ := Nat.lt_of_le_of_ne (not_lt.mp hle)
            (fun h ↦ hj_ne (Fin.ext h))
          exact Nat.find_min hex hlt_j ⟨j.isLt, lt_trans j.isLt l.isLt, hM⟩
        rw [ite_eq_right_iff]
        intro hfalse
        let jd : Fin d := ⟨j.val, lt_trans j.isLt l.isLt⟩
        have hne : j₀' ≠ jd := fun h ↦ ne_of_lt hj_gt (congrArg Fin.val h)
        have hlt_n₀ := hfalse j₀' hj_gt
        have hsub : (α - Finsupp.single jd (1 : ℕ)) j₀' = α j₀' := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
        rw [hsub] at hlt_n₀
        exact absurd hn₀_le (not_le_of_gt hlt_n₀)
      · exact ite_eq_right_iff.mpr (fun h ↦ absurd h hM)
    · intro hmem
      exact absurd (Finset.mem_univ jstar) hmem

private lemma mvPowerSeries_X_regular {k : Type*} [CommRing k] {d : ℕ}
    (l : Fin d) (a : MvPowerSeries (Fin d) k)
    (r : Fin l.val → MvPowerSeries (Fin d) k)
    (hsyz : (MvPowerSeries.X l : MvPowerSeries (Fin d) k) * a =
      ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * r j) :
    ∃ q : Fin l.val → MvPowerSeries (Fin d) k,
      a = ∑ j : Fin l.val,
        (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * q j := by
  let a₀ := projBelowOne l.val a
  let q : Fin l.val → MvPowerSeries (Fin d) k :=
    fun j ↦ quotXOne ⟨j.val, lt_trans j.isLt l.isLt⟩ a
  refine ⟨q, ?_⟩
  have hdecomp : a = a₀ + ∑ j : Fin l.val,
      (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ : MvPowerSeries (Fin d) k) * q j :=
    projBelowOne_add_sum_quotXOne l a
  have ha₀_zero : a₀ = 0 := by
    ext α
    rw [coeff_projBelowOne]
    by_cases hlt : ∀ j : Fin d, j.val < l.val → α j < 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      have hL : MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))
          ((MvPowerSeries.X l : MvPowerSeries (Fin d) k) * a) =
          MvPowerSeries.coeff α a := by
        have hle : (1 : ℕ) ≤ (α + Finsupp.single l (1 : ℕ)) l := by simp
        rw [coeff_X_mul_one, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        simp
      have hR : MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))
          (∑ j : Fin l.val,
            (MvPowerSeries.X ⟨j.val, lt_trans j.isLt l.isLt⟩ :
              MvPowerSeries (Fin d) k) * r j) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_X_mul_one]
        have hj_lt : α ⟨j.val, lt_trans j.isLt l.isLt⟩ < 1 := hlt _ j.isLt
        have hne : (⟨j.val, lt_trans j.isLt l.isLt⟩ : Fin d) ≠ l := fun h ↦
          ne_of_lt j.isLt (congrArg Fin.val h)
        have hcoord : (α + Finsupp.single l (1 : ℕ)) ⟨j.val, lt_trans j.isLt l.isLt⟩ =
            α ⟨j.val, lt_trans j.isLt l.isLt⟩ := by
          rw [add_apply, Finsupp.single_eq_of_ne hne, add_zero]
        rw [hcoord]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hj_lt)
      have hcoeff := congrArg (MvPowerSeries.coeff (α + Finsupp.single l (1 : ℕ))) hsyz
      rw [hL, hR] at hcoeff
      exact hcoeff
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      simp
  rw [ha₀_zero, zero_add] at hdecomp
  exact hdecomp

private lemma mem_ofList_take_X_smul_top_iff {k : Type*} [CommRing k] {d : ℕ}
    (l : ℕ) (hl : l ≤ d) (f : MvPowerSeries (Fin d) k) :
    f ∈ Ideal.ofList ((List.ofFn (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) k)).take l) •
        (⊤ : Submodule (MvPowerSeries (Fin d) k) (MvPowerSeries (Fin d) k)) ↔
      ∃ r : Fin l → MvPowerSeries (Fin d) k,
        f = ∑ j : Fin l,
          (MvPowerSeries.X ⟨j.val, lt_of_lt_of_le j.isLt hl⟩ : MvPowerSeries (Fin d) k) * r j := by
  let v : Fin l → MvPowerSeries (Fin d) k :=
    fun j ↦ MvPowerSeries.X ⟨j.val, lt_of_lt_of_le j.isLt hl⟩
  have hset : {r : MvPowerSeries (Fin d) k |
      r ∈ (List.ofFn (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) k)).take l} =
      Set.range v := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_getElem, List.length_take,
      List.length_ofFn, min_eq_left hl, List.getElem_take, List.getElem_ofFn, v]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
    Submodule.restrictScalars_self, Ideal.ofList, hset, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r, Finset.sum_congr rfl fun j _ ↦ mul_comm _ _⟩

/-- Over any commutative ring `k`, `(X₀, …, X_{d-1})` is weakly regular on
`MvPowerSeries (Fin d) k`. -/
theorem isWeaklyRegular_mvPowerSeries_X (k : Type*) [CommRing k] (d : ℕ) :
    IsWeaklyRegular (MvPowerSeries (Fin d) k)
      (List.ofFn (MvPowerSeries.X : Fin d → MvPowerSeries (Fin d) k)) := by
  rw [isWeaklyRegular_iff_fin]
  intro l
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro q hq
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hl : l.val < d := by simpa [List.length_ofFn] using l.isLt
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    mem_ofList_take_X_smul_top_iff l.val (le_of_lt hl), Fin.getElem_fin, List.getElem_ofFn,
    smul_eq_mul] at hq
  obtain ⟨r, hr⟩ := hq
  obtain ⟨q', hq'⟩ := mvPowerSeries_X_regular ⟨l.val, hl⟩ a r hr
  rw [Submodule.Quotient.mk_eq_zero, mem_ofList_take_X_smul_top_iff l.val (le_of_lt hl)]
  exact ⟨q', hq'⟩

/-- Quotienting `MvPowerSeries (Fin d) W` by `(p)` yields `MvPowerSeries (Fin d) (W ⧸ (p))`. -/
noncomputable def mvPowerSeriesModPEquiv (W : Type u) [CommRing W] (d p : ℕ) :
    (MvPowerSeries (Fin d) W ⧸ Ideal.span {(p : MvPowerSeries (Fin d) W)}) ≃+*
      MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}) := by
  let π : W →+* (W ⧸ Ideal.span {(p : W)}) := Ideal.Quotient.mk _
  let φ : MvPowerSeries (Fin d) W →+* MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}) :=
    MvPowerSeries.map π
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    choose f hf using fun α ↦ Ideal.Quotient.mk_surjective (MvPowerSeries.coeff α g)
    refine ⟨f, MvPowerSeries.ext fun α ↦ ?_⟩
    exact hf α
  have hker : RingHom.ker φ = Ideal.span {(p : MvPowerSeries (Fin d) W)} := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hf
      have hdiv : ∀ α : Fin d →₀ ℕ, ∃ c : W, MvPowerSeries.coeff α f = (p : W) * c :=
        fun α ↦ by
        have hc0 : π (MvPowerSeries.coeff α f) = 0 := by
          have h := congrArg (MvPowerSeries.coeff α) hf
          simpa [φ] using h
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc0
        exact hc0
      choose c hc using hdiv
      let c' : MvPowerSeries (Fin d) W := c
      refine ⟨c', MvPowerSeries.ext fun α ↦ ?_⟩
      have hnat : (p : MvPowerSeries (Fin d) W) = MvPowerSeries.C (p : W) :=
        (map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)) p).symm
      rw [hnat, MvPowerSeries.coeff_C_mul]
      exact hc α
    · rintro ⟨g, rfl⟩
      ext α
      dsimp only [φ]
      rw [MvPowerSeries.coeff_zero, MvPowerSeries.coeff_map,
        ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)) p,
        MvPowerSeries.coeff_C_mul, map_mul]
      have hp0 : π (p : W) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (p : W)))
      rw [hp0, zero_mul]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)

/-- If `B₀` is an `MvPowerSeries (Fin d) W`-algebra such that `p` is regular on `B₀` and
`B₀ ⧸ (p)` is flat over `A₀ ⧸ (p)`, then `(p, X₀, …, X_{d-1})` is weakly regular
on `B₀`. -/
theorem isWeaklyRegular_cons_p_mvPowerSeries {W : Type u} [CommRing W] {d p : ℕ}
    {B₀ : Type u} [CommRing B₀] [Algebra (MvPowerSeries (Fin d) W) B₀]
    (hBp : IsSMulRegular B₀ (p : B₀))
    (hflat_modp :
      let A₀ := MvPowerSeries (Fin d) W
      let _ : Algebra (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
        (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A₀ B₀) fun r hr ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
          rw [Ideal.mem_comap, map_mul, map_natCast]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
      Module.Flat (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)})) :
    let A₀ := MvPowerSeries (Fin d) W
    IsWeaklyRegular B₀
      (((p : A₀) :: List.ofFn MvPowerSeries.X).map (algebraMap A₀ B₀)) := by
  intro A₀
  let xs : List A₀ := List.ofFn MvPowerSeries.X
  rw [List.map_cons, map_natCast, isWeaklyRegular_cons_iff']
  refine ⟨hBp, ?_⟩
  let eA := mvPowerSeriesModPEquiv W d p
  have hwA_k : IsWeaklyRegular (MvPowerSeries (Fin d) (W ⧸ Ideal.span {(p : W)}))
      (List.ofFn MvPowerSeries.X) := isWeaklyRegular_mvPowerSeries_X _ d
  have hwA_mod : IsWeaklyRegular (A₀ ⧸ Ideal.span {(p : A₀)})
      (xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))) := by
    refine (eA.symm.toAddEquiv.isWeaklyRegular_congr ?_).mp hwA_k
    have heA_X : ∀ i : Fin d, eA.symm (MvPowerSeries.X i) =
        Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i) := fun i ↦ by
      apply eA.injective
      rw [eA.apply_symm_apply]
      ext α
      change MvPowerSeries.coeff α (MvPowerSeries.X i) =
        MvPowerSeries.coeff α
          (eA (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i)))
      have happly : eA (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X i)) =
          MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {(p : W)})) (MvPowerSeries.X i) :=
        rfl
      rw [happly, MvPowerSeries.coeff_map, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
      split_ifs <;> simp
    rw [List.forall₂_iff_get]
    refine ⟨by simp [xs], fun n h1 h2 ↦ ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, xs]
    intro q
    let xn : Fin d := ⟨n, by simpa [xs] using h1⟩
    change eA.symm ((MvPowerSeries.X xn) • q) =
      (Ideal.Quotient.mk (Ideal.span {(p : A₀)}) (MvPowerSeries.X xn)) • eA.symm q
    rw [smul_eq_mul, smul_eq_mul, map_mul, heA_X xn]
  let _ : Algebra (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Ideal.quotientMap (Ideal.span {(p : B₀)}) (algebraMap A₀ B₀) fun r hr ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Ideal.mem_comap, map_mul, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
  have hflat : Module.Flat (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    hflat_modp
  have hwB_mod : IsWeaklyRegular (B₀ ⧸ Ideal.span {(p : B₀)})
      ((xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))).map
        (algebraMap (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)}))) :=
    IsWeaklyRegular.of_flat hwA_mod
  have heq_list :
      (xs.map (Ideal.Quotient.mk (Ideal.span {(p : A₀)}))).map
        (algebraMap (A₀ ⧸ Ideal.span {(p : A₀)}) (B₀ ⧸ Ideal.span {(p : B₀)})) =
      (xs.map (algebraMap A₀ B₀)).map (Ideal.Quotient.mk (Ideal.span {(p : B₀)})) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ ↦ rfl
  rw [heq_list] at hwB_mod
  have hspan_eq : ((p : B₀) • (⊤ : Submodule B₀ B₀)) = Ideal.span {(p : B₀)} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
      Ideal.map_id, Submodule.restrictScalars_self]
  let eQ : QuotSMulTop (p : B₀) B₀ ≃+ (B₀ ⧸ Ideal.span {(p : B₀)}) :=
    (Submodule.quotEquivOfEq _ _ hspan_eq).toAddEquiv
  refine (eQ.symm.isWeaklyRegular_congr ?_).mp hwB_mod
  rw [List.forall₂_iff_get]
  refine ⟨rfl, fun n h1 h2 ↦ ?_⟩
  intro q
  induction q using Submodule.Quotient.induction_on with | H b =>
  dsimp only [eQ, xs]
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
  rfl

end RegularityAndFlat

section CauchyDescent

/-- If `B` is `(p)`-adically complete, `p` is regular on `B`, `g` is regular modulo `p ^ K` for
all `K`, `c_B = p ^ a * g`, and `y ∈ Ideal.span {c_B, p ^ M}` for all `M ≥ a + 1`, then
`y ∈ Ideal.span {c_B}`. -/
theorem mem_span_of_forall_mem_span_add_p_pow {B : Type u} [CommRing B] {p : ℕ}
    [hcomp : IsAdicComplete (Ideal.span {(p : B)}) B]
    (hp : IsSMulRegular B (p : B)) {g : B}
    (hg : ∀ K : ℕ, IsSMulRegular (B ⧸ Ideal.span {(p : B) ^ K}) g)
    (a : ℕ) {y : B}
    (hmem : ∀ M : ℕ, a + 1 ≤ M → y ∈ Ideal.span {(p : B) ^ a * g, (p : B) ^ M}) :
    y ∈ Ideal.span {(p : B) ^ a * g} := by
  have hy_div : ∃ y' : B, y = (p : B) ^ a * y' := by
    have h1 := hmem (a + 1) (le_refl _)
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨u, v, huv⟩ := h1
    refine ⟨u * g + v * (p : B), ?_⟩
    calc y = u * ((p : B) ^ a * g) + v * (p : B) ^ (a + 1) := huv.symm
      _ = (p : B) ^ a * (u * g + v * (p : B)) := by rw [pow_succ]; ring
  obtain ⟨y', rfl⟩ := hy_div
  have hy'_mem : ∀ n : ℕ, ∃ d r : B, y' = g * d + (p : B) ^ n * r := by
    intro n
    have hn := hmem (a + max 1 n) (by omega)
    rw [Ideal.mem_span_pair] at hn
    obtain ⟨u, v, huv⟩ := hn
    have heq : (p : B) ^ a * y' = (p : B) ^ a * (g * u + (p : B) ^ max 1 n * v) := by
      calc (p : B) ^ a * y'
          = u * ((p : B) ^ a * g) + v * (p : B) ^ (a + max 1 n) := huv.symm
        _ = (p : B) ^ a * (g * u + (p : B) ^ max 1 n * v) := by rw [pow_add]; ring
    have hy'_eq := hp.pow a heq
    obtain ⟨r, hr⟩ := exists_add_of_le (le_max_right 1 n)
    refine ⟨u, (p : B) ^ r * v, ?_⟩
    rw [hy'_eq, hr, pow_add]
    ring
  choose d r hdr using hy'_mem
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      d m ≡ d n [SMOD (Ideal.span {(p : B)} ^ m • (⊤ : Submodule B B))] := by
    intro m n hmn
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow, SModEq.sub_mem,
      ← Ideal.Quotient.eq_zero_iff_mem]
    apply (hg m).right_eq_zero_of_smul
    change Ideal.Quotient.mk (Ideal.span {(p : B) ^ m}) (g * (d m - d n)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdiff : g * (d m - d n) = (p : B) ^ n * r n - (p : B) ^ m * r m := by
      linear_combination -(hdr m) + hdr n
    rw [hdiff]
    obtain ⟨k, hk⟩ := exists_add_of_le hmn
    refine ⟨(p : B) ^ k * r n - r m, ?_⟩
    rw [hk, pow_add]
    ring
  obtain ⟨d_inf, hd_inf⟩ := hcomp.prec hcauchy
  have hy'_eq : y' = g * d_inf := by
    rw [← sub_eq_zero]
    apply hcomp.haus
    intro m
    rw [SModEq.zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow]
    have hm := hd_inf m
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Submodule.restrictScalars_self, Ideal.span_singleton_pow, SModEq.sub_mem] at hm
    have heq : y' - g * d_inf = g * (d m - d_inf) + (p : B) ^ m * r m := by
      linear_combination hdr m
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ g hm)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  rw [hy'_eq, Ideal.mem_span_singleton]
  exact ⟨d_inf, by ring⟩

end CauchyDescent

section ConductorClearing

private noncomputable def adjoinQuotEquiv {A₀ R₁ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ}) :
    (Polynomial A₀ ⧸ Ideal.span {minpoly A₀ θ}) ≃+*
      Algebra.adjoin A₀ ({θ} : Set R₁) :=
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  let ι_Rθ : Polynomial A₀ →+* Rθ :=
    RingHom.codRestrict (Polynomial.aeval θ).toRingHom Rθ fun P ↦ by
      change Polynomial.aeval θ P ∈ Rθ
      dsimp only [Rθ]
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P, rfl⟩
  have hι_surj : Function.Surjective ι_Rθ := by
    intro ⟨y, hy⟩
    dsimp only [Rθ] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨P, hP⟩ := hy
    exact ⟨P, Subtype.ext hP⟩
  have hker_eq : RingHom.ker ι_Rθ = Ideal.span {minpoly A₀ θ} := by
    ext P
    rw [RingHom.mem_ker, ← hF_ker, RingHom.mem_ker]
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  (Ideal.quotEquivOfEq hker_eq.symm).trans (RingHom.quotientKerEquivOfSurjective hι_surj)

private noncomputable def adjoinQuotEv {A₀ B₀ : Type u} [CommRing A₀]
    [CommRing B₀] [Algebra A₀ B₀] (θ_min : Polynomial A₀)
    {α : B₀} (hα : Polynomial.aeval α θ_min = 0) :
    (Polynomial A₀ ⧸ Ideal.span {θ_min}) →+* B₀ :=
  Ideal.Quotient.lift (Ideal.span {θ_min}) (Polynomial.aeval α).toRingHom fun P hP ↦ by
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton.mp hP
    change Polynomial.aeval α (θ_min * Q) = 0
    rw [map_mul, hα, zero_mul]

private noncomputable def adjoinRootHom {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0) :
    Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀ :=
  (adjoinQuotEv (minpoly A₀ θ) hα).comp (adjoinQuotEquiv hF_ker).symm.toRingHom

private lemma adjoinRootHom_algebraMap {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁}
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0) (x : A₀) :
    adjoinRootHom hF_ker hα (algebraMap A₀ (Algebra.adjoin A₀ ({θ} : Set R₁)) x) =
      algebraMap A₀ B₀ x := by
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  have hmk : (adjoinQuotEquiv hF_ker)
      (Ideal.Quotient.mk (Ideal.span {minpoly A₀ θ}) (Polynomial.C x)) = algebraMap A₀ Rθ x :=
    Subtype.ext (Polynomial.aeval_C θ x)
  have hinv : (adjoinQuotEquiv hF_ker).symm (algebraMap A₀ Rθ x) =
      Ideal.Quotient.mk (Ideal.span {minpoly A₀ θ}) (Polynomial.C x) := by
    apply (adjoinQuotEquiv hF_ker).injective
    rw [(adjoinQuotEquiv hF_ker).apply_symm_apply, hmk]
  change adjoinQuotEv (minpoly A₀ θ) hα
      ((adjoinQuotEquiv hF_ker).symm (algebraMap A₀ Rθ x)) = algebraMap A₀ B₀ x
  rw [hinv, adjoinQuotEv, Ideal.Quotient.lift_mk]
  exact Polynomial.aeval_C α x

private noncomputable def condLocHom {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) :
    R₁ →+* L :=
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  let mkRθ (s : R₁) : Rθ := ⟨algebraMap A₀ R₁ c * s, hcond s⟩
  { toFun := fun s ↦ f (φθ (mkRθ s)) * (u_c⁻¹ : Lˣ)
    map_one' := by
      have h1 : mkRθ 1 = algebraMap A₀ Rθ c := Subtype.ext (mul_one _)
      rw [h1, hφθ, ← hu_c, Units.mul_inv]
    map_zero' := by
      have h0 : mkRθ 0 = 0 := Subtype.ext (mul_zero _)
      rw [h0, map_zero, map_zero, zero_mul]
    map_add' := fun s₁ s₂ ↦ by
      have ha' : mkRθ (s₁ + s₂) = mkRθ s₁ + mkRθ s₂ := Subtype.ext (mul_add _ _ _)
      rw [ha', map_add, map_add, add_mul]
    map_mul' := fun s₁ s₂ ↦ by
      apply u_c.isUnit.mul_left_cancel
      have hmul_sub : mkRθ s₁ * mkRθ s₂ = algebraMap A₀ Rθ c * mkRθ (s₁ * s₂) := by
        apply Subtype.ext
        change (algebraMap A₀ R₁ c * s₁) * (algebraMap A₀ R₁ c * s₂) =
          algebraMap A₀ R₁ c * (algebraMap A₀ R₁ c * (s₁ * s₂))
        ring
      have hφ : f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂)) =
          (u_c : L) * f (φθ (mkRθ (s₁ * s₂))) := by
        have h1 := congrArg (fun x ↦ f (φθ x)) hmul_sub
        have hcL : f (φθ (algebraMap A₀ Rθ c)) = (u_c : L) := by
          rw [hφθ]; exact hu_c.symm
        rw [map_mul, map_mul, map_mul, map_mul, hcL] at h1
        exact h1
      have hcancel : (u_c : L) * (u_c⁻¹ : Lˣ) = 1 := Units.mul_inv u_c
      calc (u_c : L) * (f (φθ (mkRθ (s₁ * s₂))) * (u_c⁻¹ : Lˣ))
          = ((u_c : L) * f (φθ (mkRθ (s₁ * s₂)))) * (u_c⁻¹ : Lˣ) := by ring
        _ = (f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂))) * (u_c⁻¹ : Lˣ) := by rw [← hφ]
        _ = ((u_c : L) * (u_c⁻¹ : Lˣ)) * f (φθ (mkRθ s₁)) * f (φθ (mkRθ s₂)) *
            (u_c⁻¹ : Lˣ) := by rw [hcancel, one_mul]
        _ = (u_c : L) * ((f (φθ (mkRθ s₁)) * (u_c⁻¹ : Lˣ)) *
            (f (φθ (mkRθ s₂)) * (u_c⁻¹ : Lˣ))) := by ring }

private lemma condLocHom_apply {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) (s : R₁) :
    (u_c : L) * condLocHom hcond φθ hφθ f u_c hu_c s =
      f (φθ ⟨algebraMap A₀ R₁ c * s, hcond s⟩) := by
  change (u_c : L) * (f (φθ ⟨algebraMap A₀ R₁ c * s, hcond s⟩) * (u_c⁻¹ : Lˣ)) = _
  rw [mul_comm (f (φθ _)), ← mul_assoc, Units.mul_inv, one_mul]

private lemma condLocHom_algebraMap {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [CommRing B₀] [Algebra A₀ B₀] {θ : R₁} {c : A₀}
    (hcond : ∀ s : R₁, algebraMap A₀ R₁ c * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {L : Type u} [CommRing L] (f : B₀ →+* L)
    (u_c : Lˣ) (hu_c : (u_c : L) = f (algebraMap A₀ B₀ c)) (x : A₀) :
    condLocHom hcond φθ hφθ f u_c hu_c (algebraMap A₀ R₁ x) =
      f (algebraMap A₀ B₀ x) := by
  let Rθ := Algebra.adjoin A₀ ({θ} : Set R₁)
  have hx : (⟨algebraMap A₀ R₁ c * algebraMap A₀ R₁ x,
      hcond (algebraMap A₀ R₁ x)⟩ : Rθ) = algebraMap A₀ Rθ (c * x) :=
    Subtype.ext (map_mul (algebraMap A₀ R₁) c x).symm
  change f (φθ ⟨algebraMap A₀ R₁ c * algebraMap A₀ R₁ x, _⟩) * (u_c⁻¹ : Lˣ) = _
  rw [hx, hφθ, map_mul (algebraMap A₀ B₀), map_mul f, ← hu_c,
    mul_comm (u_c : L), mul_assoc, Units.mul_inv, mul_one]

private lemma frob_symm_iterate_pow {K : Type*} [CommRing K] (p : ℕ) [Fact p.Prime]
    [CharP K p] [PerfectRing K p] (n : ℕ) (x : K) :
    ((_root_.frobeniusEquiv K p).symm^[n] x) ^ (p ^ n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, frobeniusEquiv_symm_pow_p, ih]

private lemma untilt_varpi_mem_Bm {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ B₀_m : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    {θ : R₁} {g : A₀} {a M r : ℕ} (hr : 1 ≤ r)
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {ξ : WittVector p (PreTilt B₀ p)}
    {g_tilt : PreTilt B₀ p} (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    {u_pg : B₀ˣ} (hu_pg : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀))
    [CommRing B₀_m] [Nontrivial B₀_m] [Algebra B₀ B₀_m]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀_m] [Fact ¬IsUnit (p : B₀_m)]
    (hBm_reg : IsSMulRegular B₀_m (p : B₀_m))
    (u₀ : B₀_m) (m : ℕ)
    (hu₀_eq : algebraMap B₀ B₀_m g_tilt.untilt * u₀ =
      algebraMap B₀ B₀_m (ξ.coeff 0).untilt ^ m)
    (s : R₁) :
    let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
    let ϖ_r : B₀ := ((_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[r] (ξ.coeff 0)).untilt
    let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
    algebraMap B₀ B₀_m (ϖ_r * b_s) ∈
      (Ideal.span {c_B, (p : B₀) ^ M}).map (algebraMap B₀ B₀_m) := by
  classical
  intro c_B ϖ_r b_s
  let _ : Algebra A₀ B₀_m := ((algebraMap B₀ B₀_m).comp (algebraMap A₀ B₀)).toAlgebra
  have htower : IsScalarTower A₀ B₀ B₀_m := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let L_m := Localization.Away (p : B₀_m)
  have hBm_nzd : Submonoid.powers (p : B₀_m) ≤ B₀_m⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      hBm_reg.pow n (by simpa only [smul_eq_mul, mul_zero] using hx)
  have hBm_inj : Function.Injective (algebraMap B₀_m L_m) :=
    IsLocalization.injective L_m hBm_nzd
  have hc_unit_Lm : IsUnit ((algebraMap B₀_m L_m).comp (algebraMap B₀ B₀_m) c_B) := by
    have hp_u : IsUnit (algebraMap B₀_m L_m (p : B₀_m)) :=
      IsLocalization.Away.algebraMap_isUnit (p : B₀_m)
    have hg_u : IsUnit (algebraMap B₀_m L_m (algebraMap B₀ B₀_m g_tilt.untilt)) := by
      have hmul : algebraMap B₀_m L_m (algebraMap B₀ B₀_m g_tilt.untilt) *
          algebraMap B₀_m L_m u₀ =
          (algebraMap B₀_m L_m (algebraMap B₀ B₀_m (ξ.coeff 0).untilt)) ^ m := by
        rw [← map_mul, hu₀_eq, map_pow]
      have hrhs_u :
          IsUnit ((algebraMap B₀_m L_m (algebraMap B₀ B₀_m (ξ.coeff 0).untilt)) ^ m) := by
        rw [hu_pg, map_mul (algebraMap B₀ B₀_m), map_natCast, map_mul (algebraMap B₀_m L_m)]
        exact ((u_pg.isUnit.map (algebraMap B₀ B₀_m)).map
          (algebraMap B₀_m L_m) |>.mul hp_u).pow m
      exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hrhs_u)
    dsimp only [c_B]
    rw [RingHom.comp_apply, map_mul (algebraMap A₀ B₀), map_pow (algebraMap A₀ B₀),
      map_natCast, map_mul (algebraMap B₀ B₀_m), map_pow (algebraMap B₀ B₀_m), map_natCast,
      map_mul (algebraMap B₀_m L_m), map_pow (algebraMap B₀_m L_m), ← hg_tilt]
    exact (hp_u.pow a).mul hg_u
  obtain ⟨u_cm, hu_cm⟩ := hc_unit_Lm
  let f_Bm : B₀ →+* L_m := (algebraMap B₀_m L_m).comp (algebraMap B₀ B₀_m)
  have hu_cm' : (u_cm : L_m) = f_Bm (algebraMap A₀ B₀ ((p : A₀) ^ a * g)) := hu_cm
  let ψ_m : R₁ →+* L_m := condLocHom hcond φθ hφθ f_Bm u_cm hu_cm'
  have hψ_m_alg : ∀ x : A₀, ψ_m (algebraMap A₀ R₁ x) = f_Bm (algebraMap A₀ B₀ x) :=
    condLocHom_algebraMap hcond φθ hφθ f_Bm u_cm hu_cm'
  obtain ⟨η, hη⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta
    (p := p) (A := B₀_m)
  let ϖ_η : B₀_m :=
    ((_root_.frobeniusEquiv (PreTilt B₀_m p) p).symm^[r] (η.coeff 0)).untilt
  have hϖ_η_dvd : ϖ_η ∣ algebraMap B₀ B₀_m ϖ_r := by
    have hη_dist : η.IsDistinguished :=
      TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hη
    obtain ⟨uη, huη⟩ := WittVector.isDistinguished_iff_exists_unit.mp hη_dist
    have hθη : WittVector.fontaineTheta B₀_m p η = 0 :=
      RingHom.mem_ker.mp (hη ▸ Ideal.mem_span_singleton_self η)
    have hϖ_η_pow : ϖ_η ^ (p ^ r) =
        -(WittVector.fontaineTheta B₀_m p (uη : WittVector p (PreTilt B₀_m p))) *
          (p : B₀_m) := by
      have h1 : ϖ_η ^ (p ^ r) = (η.coeff 0).untilt := by
        dsimp only [ϖ_η]; rw [← map_pow, frob_symm_iterate_pow]
      have h2 := congrArg (WittVector.fontaineTheta B₀_m p) huη
      rw [hθη, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
      rw [h1]; linear_combination -h2
    have hϖ_r_pow : (algebraMap B₀ B₀_m ϖ_r) ^ (p ^ r) =
        algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by
      have h1 : ϖ_r ^ (p ^ r) = (ξ.coeff 0).untilt := by
        dsimp only [ϖ_r]; rw [← map_pow, frob_symm_iterate_pow]
      rw [← map_pow, h1, hu_pg, map_mul, map_natCast]
    have huη_u : IsUnit
        (-(WittVector.fontaineTheta B₀_m p (uη : WittVector p (PreTilt B₀_m p)))) :=
      (uη.isUnit.map (WittVector.fontaineTheta B₀_m p)).neg
    obtain ⟨uη', huη'⟩ := huη_u
    have hdiv_pow : ϖ_η ^ (p ^ r * 1) ∣ (algebraMap B₀ B₀_m ϖ_r) ^ (p ^ r) := by
      rw [mul_one, hϖ_r_pow]
      refine ⟨(uη'⁻¹ : B₀_mˣ) * algebraMap B₀ B₀_m (u_pg : B₀), ?_⟩
      rw [hϖ_η_pow, ← huη']
      symm
      calc ((uη' : B₀_m) * (p : B₀_m)) *
            ((uη'⁻¹ : B₀_mˣ) * algebraMap B₀ B₀_m (u_pg : B₀))
          = ((uη' : B₀_m) * (uη'⁻¹ : B₀_mˣ)) *
              algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by ring
        _ = algebraMap B₀ B₀_m (u_pg : B₀) * (p : B₀_m) := by rw [Units.mul_inv, one_mul]
    have h1 :=
      _root_.DirectSummand.pow_p_pow_dvd_imp_dvd_of_perfectoid hBm_reg hη hr r hdiv_pow
    simpa only [pow_one] using h1
  obtain ⟨d_η, hd_η⟩ := hϖ_η_dvd
  have hs_int_A₀ : IsIntegral A₀ s := (Algebra.IsIntegral.of_finite A₀ R₁).isIntegral s
  obtain ⟨P, hP_monic, hP_eval⟩ := hs_int_A₀
  have hs_int_Bm : IsIntegral B₀_m (ψ_m s) := by
    refine ⟨P.map (algebraMap A₀ B₀_m), hP_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp :
        (algebraMap B₀_m L_m).comp (algebraMap A₀ B₀_m) =
          ψ_m.comp (algebraMap A₀ R₁) := by
      ext x
      rw [RingHom.comp_apply, RingHom.comp_apply, hψ_m_alg x]
      rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
  obtain ⟨b, hb⟩ := _root_.DirectSummand.untilt_mul_mem_of_isIntegral_away_p
    hBm_reg hη hr hs_int_Bm
  have hbs_Lm : (u_cm : L_m) * ψ_m s = algebraMap B₀_m L_m (algebraMap B₀ B₀_m b_s) :=
    condLocHom_apply hcond φθ hφθ f_Bm u_cm hu_cm' s
  have hmul_Bm : algebraMap B₀ B₀_m (ϖ_r * b_s) = algebraMap B₀ B₀_m c_B * (b * d_η) := by
    apply hBm_inj
    rw [map_mul, map_mul, map_mul, hd_η, map_mul]
    calc (algebraMap B₀_m L_m ϖ_η * algebraMap B₀_m L_m d_η) *
          algebraMap B₀_m L_m (algebraMap B₀ B₀_m b_s)
        = (algebraMap B₀_m L_m ϖ_η * algebraMap B₀_m L_m d_η) *
            ((u_cm : L_m) * ψ_m s) := by rw [hbs_Lm]
      _ = (u_cm : L_m) *
            ((algebraMap B₀_m L_m ϖ_η * ψ_m s) * algebraMap B₀_m L_m d_η) := by ring
      _ = (u_cm : L_m) * (algebraMap B₀_m L_m b * algebraMap B₀_m L_m d_η) := by rw [hb]
      _ = algebraMap B₀_m L_m (algebraMap B₀ B₀_m c_B) *
            (algebraMap B₀_m L_m b * algebraMap B₀_m L_m d_η) := by rw [hu_cm']; rfl
      _ = algebraMap B₀_m L_m (algebraMap B₀ B₀_m c_B) *
            algebraMap B₀_m L_m (b * d_η) := by rw [map_mul]
  rw [hmul_Bm]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))

private lemma ideal_map_mem_of_mod_p_pow {B₀ B₀_m C : Type u}
    [CommRing B₀] [CommRing B₀_m] [CommRing C]
    (f : B₀ →+* B₀_m) (ι_C : B₀ →+* C) (p M : ℕ)
    (ψ : B₀_m →+* (C ⧸ Ideal.span {(p : C)} ^ M))
    (hψ_eq : ∀ x : B₀, ψ (f x) = Ideal.Quotient.mk (Ideal.span {(p : C)} ^ M) (ι_C x))
    {J' : Ideal B₀} (hpM : (p : B₀) ^ M ∈ J') {y : B₀} (hy : f y ∈ J'.map f) :
    ι_C y ∈ J'.map ι_C := by
  let pM_C : Ideal C := Ideal.span {(p : C)} ^ M
  have hpM_le_C : pM_C ≤ J'.map ι_C := by
    dsimp only [pM_C]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have h1 : (p : C) ^ M = ι_C ((p : B₀) ^ M) := by rw [map_pow, map_natCast]
    rw [h1]
    exact Ideal.mem_map_of_mem _ hpM
  have hmem_mod : Ideal.Quotient.mk pM_C (ι_C y) ∈
      (J'.map ι_C).map (Ideal.Quotient.mk pM_C) := by
    have hψ_comp : ψ.comp f = (Ideal.Quotient.mk pM_C).comp ι_C :=
      RingHom.ext fun x ↦ hψ_eq x
    rw [Ideal.map_map, ← hψ_comp, ← Ideal.map_map, ← hψ_eq y]
    exact Ideal.mem_map_of_mem ψ hy
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_mod
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := hmem_mod
  have hdiff : ι_C y - w₀ ∈ pM_C :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw₀_eq, sub_self])
  have heq : ι_C y = w₀ + (ι_C y - w₀) := by ring
  rw [heq]
  exact Ideal.add_mem _ hw₀_mem (hpM_le_C hdiff)

private lemma fracLimit_elim_mem_ideal (p : ℕ) {A' : Type u} [CommRing A']
    (a_seq b_seq : ℕ → A') (ha_pow : ∀ k, a_seq (k + 1) ^ p = a_seq k)
    (hb_pow : ∀ k, b_seq (k + 1) ^ p = b_seq k)
    [DirectedSystem (_root_.DirectSummand.FracStage a_seq b_seq)
      (fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h)]
    (J' : Ideal A') (y_target : A') (r : ℕ) (hb_r_mem : b_seq r ∈ J')
    (hmem_Cinf :
      let ι_C : A' →+* Ring.DirectLimit (_root_.DirectSummand.FracStage a_seq b_seq)
          (fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h) :=
        (Ring.DirectLimit.of (_root_.DirectSummand.FracStage a_seq b_seq)
          (fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h) 0).comp
          ((Ideal.Quotient.mk _).comp Polynomial.C)
      ι_C y_target ∈ J'.map ι_C) :
    a_seq r * y_target ∈ J' := by
  let C_inf := Ring.DirectLimit (_root_.DirectSummand.FracStage a_seq b_seq)
    (fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h)
  let ofC (k : ℕ) : _root_.DirectSummand.FracStage a_seq b_seq k →+* C_inf :=
    Ring.DirectLimit.of _ _ k
  let ι_C : A' →+* C_inf := (ofC 0).comp ((Ideal.Quotient.mk _).comp Polynomial.C)
  have hι_C_stage : ∀ (k : ℕ) (x : A'),
      ofC k (Ideal.Quotient.mk _ (Polynomial.C x)) = ι_C x := fun k x ↦ by
    have h0k : (0 : ℕ) ≤ k := Nat.zero_le k
    dsimp only [ι_C, RingHom.comp_apply, ofC]
    rw [← Ring.DirectLimit.of_f (G := _root_.DirectSummand.FracStage a_seq b_seq)
      (f := fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h) h0k,
      _root_.DirectSummand.fracTrans_mk_C]
  have hmem_Cinf' : ι_C y_target ∈ J'.map ι_C := hmem_Cinf
  rw [Ideal.map, Submodule.mem_span_set] at hmem_Cinf'
  obtain ⟨cC, hcC_supp, hcC_sum⟩ := hmem_Cinf'
  have hex_stage : ∀ x : cC.support, ∃ (k : ℕ) (y : _root_.DirectSummand.FracStage a_seq b_seq k),
      ofC k y = cC x.val := fun x ↦ Ring.DirectLimit.exists_of (cC x.val)
  choose k_x y_x hy_x using hex_stage
  let k₀ : ℕ := max r (Finset.univ.sup k_x)
  have hr_k₀ : r ≤ k₀ := le_max_left _ _
  have hkx_le : ∀ x : cC.support, k_x x ≤ k₀ :=
    fun x ↦ le_trans (Finset.le_sup (Finset.mem_univ x)) (le_max_right _ _)
  let y_k₀ (x : cC.support) : _root_.DirectSummand.FracStage a_seq b_seq k₀ :=
    _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow (hkx_le x) (y_x x)
  have hy_k₀ : ∀ x : cC.support, ofC k₀ (y_k₀ x) = cC x.val := fun x ↦ by
    rw [← hy_x x]
    exact Ring.DirectLimit.of_f (G := _root_.DirectSummand.FracStage a_seq b_seq)
      (f := fun _ _ h ↦ _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow h)
      (hkx_le x) (y_x x)
  choose j_x hj_x hxj using fun x : cC.support ↦ hcC_supp x.property
  have hzero_Cinf : ofC k₀ (Ideal.Quotient.mk _ (Polynomial.C y_target) -
      ∑ x : cC.support, y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x))) = 0 := by
    rw [map_sub, hι_C_stage, map_sum]
    have hsum :
        (∑ x : cC.support, ofC k₀ (y_k₀ x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)))) =
        ι_C y_target := by
      rw [← hcC_sum, Finsupp.sum, ← Finset.sum_coe_sort cC.support]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hy_k₀ x, hι_C_stage, hxj x, smul_eq_mul]
    rw [hsum, sub_self]
  obtain ⟨k, hk₀k, hk_zero⟩ := Ring.DirectLimit.of.zero_exact hzero_Cinf
  have hrk : r ≤ k := hr_k₀.trans hk₀k
  let y_k (x : cC.support) : _root_.DirectSummand.FracStage a_seq b_seq k :=
    _root_.DirectSummand.fracTrans p a_seq b_seq ha_pow hb_pow hk₀k (y_k₀ x)
  have hk_eq : Ideal.Quotient.mk _ (Polynomial.C y_target) =
      ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
    rw [map_sub, _root_.DirectSummand.fracTrans_mk_C, map_sum, sub_eq_zero] at hk_zero
    rw [hk_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, _root_.DirectSummand.fracTrans_mk_C]
  choose P_x hP_x using fun x : cC.support ↦ Ideal.Quotient.mk_surjective (y_k x)
  let fPoly : Polynomial A' := ∑ x : cC.support, P_x x * Polynomial.C (j_x x)
  have hfPoly_coeff : ∀ i : ℕ, fPoly.coeff i ∈ J' := fun i ↦ by
    dsimp only [fPoly]
    rw [Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [Polynomial.coeff_mul_C]
    exact J'.mul_mem_left _ (hj_x x)
  have hdiff_mem : Polynomial.C y_target - fPoly ∈
      Ideal.span {Polynomial.C (a_seq k) * Polynomial.X - Polynomial.C (b_seq k)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hk_eq]
    dsimp only [fPoly]
    rw [map_sum]
    have hsum : (∑ x : cC.support,
        Ideal.Quotient.mk _ (P_x x * Polynomial.C (j_x x))) =
        ∑ x : cC.support, y_k x * Ideal.Quotient.mk _ (Polynomial.C (j_x x)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hP_x x]
    rw [hsum, sub_self]
  obtain ⟨qPoly, hqPoly⟩ := Ideal.mem_span_singleton.mp hdiff_mem
  let a_k : A' := a_seq k
  let b_k : A' := b_seq k
  have hpoly_eq : Polynomial.C y_target =
      fPoly + (Polynomial.C a_k * Polynomial.X - Polynomial.C b_k) * qPoly := by
    linear_combination hqPoly
  have hind : ∀ n : ℕ, a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n ∈ J' := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (fun P : Polynomial A' ↦ P.coeff 0) hpoly_eq
      simp only [Polynomial.coeff_C_zero, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, zero_sub] at h0
      have hrew : a_k ^ 0 * y_target + b_k ^ 1 * qPoly.coeff 0 = fPoly.coeff 0 := by
        rw [pow_zero, one_mul, pow_one]; linear_combination h0
      rw [hrew]
      exact hfPoly_coeff 0
    | succ n ih =>
      have hsucc := congrArg (fun P : Polynomial A' ↦ P.coeff (n + 1)) hpoly_eq
      have hC0 : (Polynomial.C y_target).coeff (n + 1) = 0 := Polynomial.coeff_C_succ
      rw [hC0, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hsucc
      have hstep : b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n = fPoly.coeff (n + 1) := by
        linear_combination hsucc
      have hcomb : a_k ^ (n + 1) * y_target + b_k ^ (n + 2) * qPoly.coeff (n + 1) =
          a_k * (a_k ^ n * y_target + b_k ^ (n + 1) * qPoly.coeff n) +
            b_k ^ (n + 1) * (b_k * qPoly.coeff (n + 1) - a_k * qPoly.coeff n) := by ring
      rw [hcomb, hstep]
      exact J'.add_mem (J'.mul_mem_left _ ih) (J'.mul_mem_left _ (hfPoly_coeff (n + 1)))
  have hspec := hind (p ^ (k - r))
  have ha_pow' : a_k ^ (p ^ (k - r)) = a_seq r :=
    _root_.DirectSummand.pow_p_iter_eq p a_seq ha_pow r k hrk
  have hb_pow_mem : b_k ^ (p ^ (k - r)) ∈ J' := by
    rw [_root_.DirectSummand.pow_p_iter_eq p b_seq hb_pow r k hrk]
    exact hb_r_mem
  have hb_succ_mem : b_k ^ (p ^ (k - r) + 1) * qPoly.coeff (p ^ (k - r)) ∈ J' := by
    rw [pow_succ, mul_assoc]
    exact J'.mul_mem_right _ hb_pow_mem
  have hfinal := J'.sub_mem hspec hb_succ_mem
  rwa [add_sub_cancel_right, ha_pow'] at hfinal

private lemma pi_mul_bs_mem_span_add_p_pow {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    (hBp : IsSMulRegular B₀ (p : B₀))
    {θ : R₁} {g : A₀} {a M r : ℕ} (hM_ge : a + 1 ≤ M) (hr : 1 ≤ r)
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    (φθ : Algebra.adjoin A₀ ({θ} : Set R₁) →+* B₀)
    (hφθ : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x)
    {ξ : WittVector p (PreTilt B₀ p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B₀ p) = Ideal.span {ξ})
    {g_tilt : PreTilt B₀ p} (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    (hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {u_pg : B₀ˣ} (hu_pg : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀))
    (s : R₁) :
    let w_k (k : ℕ) : PreTilt B₀ p :=
      (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] (ξ.coeff 0)
    let g_k (k : ℕ) : PreTilt B₀ p :=
      (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] g_tilt
    let π_r : B₀ := (g_k r).untilt * (w_k r).untilt
    let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
    let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
    π_r * b_s ∈ Ideal.span {c_B, (p : B₀) ^ M} := by
  intro w_k g_k π_r c_B b_s
  let ϖ_k (k : ℕ) : B₀ := (w_k k).untilt
  let g_r (k : ℕ) : B₀ := (g_k k).untilt
  have hM_pos : 1 ≤ M := le_trans (Nat.le_add_left 1 a) hM_ge
  let m : ℕ := M * p ^ r
  have hm_pos : 1 ≤ m := Nat.mul_pos hM_pos (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  obtain ⟨B₀_m, _, _, _, _, _, u₀, ψ, hBm_reg, hu₀_eq, hψ_eq⟩ :=
    _root_.DirectSummand.exists_invert_g_perfectoid_with_mod_map hBp hξ hg_mod hm_pos hM_pos
  have hmem_Bm : algebraMap B₀ B₀_m (ϖ_k r * b_s) ∈
      (Ideal.span {c_B, (p : B₀) ^ M}).map (algebraMap B₀ B₀_m) :=
    untilt_varpi_mem_Bm hr hcond φθ hφθ hg_tilt hu_pg hBm_reg u₀ m hu₀_eq s
  let J' : Ideal B₀ := Ideal.span {c_B, (p : B₀) ^ M}
  have hpM_J' : (p : B₀) ^ M ∈ J' := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hmem_C := ideal_map_mem_of_mod_p_pow (algebraMap B₀ B₀_m) _ p M ψ hψ_eq hpM_J' hmem_Bm
  have hb_r_mem : (ϖ_k r) ^ m ∈ J' := by
    have hm_eq : (ϖ_k r) ^ m = ((ϖ_k r) ^ (p ^ r)) ^ M := by
      dsimp only [m]; rw [mul_comm M (p ^ r), pow_mul]
    have h2 : (ϖ_k r) ^ (p ^ r) = (u_pg : B₀) * (p : B₀) := by
      dsimp only [ϖ_k, w_k]; rw [← map_pow, frob_symm_iterate_pow, hu_pg]
    rw [hm_eq, h2, mul_pow]
    exact Ideal.mul_mem_left _ _ hpM_J'
  have : DirectedSystem (_root_.DirectSummand.FracStage g_r (fun k ↦ (ϖ_k k) ^ m))
      (fun _ _ h ↦ _root_.DirectSummand.fracTrans p g_r (fun k ↦ (ϖ_k k) ^ m)
        (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
        (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m) h) :=
    _root_.DirectSummand.fracTrans_directed p g_r (fun k ↦ (ϖ_k k) ^ m)
      (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
      (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m)
  have hres := fracLimit_elim_mem_ideal p g_r (fun k ↦ (ϖ_k k) ^ m)
    (_root_.DirectSummand.untilt_frob_symm_pow g_tilt)
    (_root_.DirectSummand.untilt_frob_symm_pow_pow (ξ.coeff 0) m)
    J' (ϖ_k r * b_s) r hb_r_mem hmem_C
  simpa only [π_r, g_r, ϖ_k, mul_assoc] using hres

/-- **Conductor Denominator Clearing on a Fixed Perfectoid Base**:
given a regular domain `A₀ = MvPowerSeries (Fin d) W` with a primitive conductor `(p ^ a * g)`
into a module-finite domain extension `R₁`, a `p`-completely faithfully flat integral perfectoid
`A₀`-algebra `B₀` already containing a root `α` of `minpoly A₀ θ` and a tilt `g_tilt` of `g`
regular modulo `ξ.coeff 0`, for every `r ≥ 1` there exists `π_r : B₀` such that:
1. `π_r ^ (p ^ r) = unit * algebraMap A₀ B₀ ((p : A₀) * g)`, and
2. in `L₀ := Localization.Away (algebraMap A₀ B₀ ((p : A₀) * g))`, the canonical extension
   `ψ₀ : R₁ →+* L₀` satisfies
   `∀ s : R₁, ∃ d : B₀, algebraMap B₀ L₀ d = algebraMap B₀ L₀ π_r * ψ₀ s`. -/
theorem conductor_denominator_clear {p : ℕ} [Fact p.Prime]
    {A₀ R₁ B₀ : Type u} [CommRing A₀] [CommRing R₁]
    [Algebra A₀ R₁] [Module.Finite A₀ R₁]
    [CommRing B₀] [Algebra A₀ B₀]
    [TauCeti.Perfectoid.IsIntegralPerfectoid p B₀] [Fact ¬IsUnit (p : B₀)]
    (hBp : IsSMulRegular B₀ (p : B₀))
    {θ : R₁} {g : A₀} {a : ℕ}
    (hg_reg_pow :
      ∀ K : ℕ, IsSMulRegular (B₀ ⧸ Ideal.span {(p : B₀) ^ K}) (algebraMap A₀ B₀ g))
    (hF_ker : RingHom.ker ((Polynomial.aeval θ).toRingHom : Polynomial A₀ →+* R₁) =
      Ideal.span {minpoly A₀ θ})
    (hcond : ∀ s : R₁,
      algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s ∈ Algebra.adjoin A₀ ({θ} : Set R₁))
    {α : B₀} (hα : Polynomial.aeval α (minpoly A₀ θ) = 0)
    {ξ : WittVector p (PreTilt B₀ p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta B₀ p) = Ideal.span {ξ})
    {g_tilt : PreTilt B₀ p}
    (hg_tilt : g_tilt.untilt = algebraMap A₀ B₀ g)
    (hg_mod : IsSMulRegular (PreTilt B₀ p ⧸ Ideal.span {ξ.coeff 0})
      (Ideal.Quotient.mk (Ideal.span {ξ.coeff 0}) g_tilt))
    {r : ℕ} (hr : 1 ≤ r) :
    let L₀ := Localization.Away (algebraMap A₀ B₀ ((p : A₀) * g))
    ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
      π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A₀ B₀ ((p : A₀) * g) ∧
      (∀ x : A₀,
        ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x)) ∧
      (∀ s : R₁,
        ∃ d : B₀, algebraMap B₀ L₀ d = algebraMap B₀ L₀ π_r * ψ₀ s) := by
  classical
  intro L₀
  let φθ := adjoinRootHom hF_ker hα
  have hφθ_alg : ∀ x : A₀, φθ (algebraMap A₀ _ x) = algebraMap A₀ B₀ x :=
    adjoinRootHom_algebraMap hF_ker hα
  let c_B : B₀ := algebraMap A₀ B₀ ((p : A₀) ^ a * g)
  have hcB_eq : c_B = (p : B₀) ^ a * algebraMap A₀ B₀ g := by
    dsimp only [c_B]
    rw [map_mul, map_pow, map_natCast]
  have hc_unit_L₀ : IsUnit (algebraMap B₀ L₀ c_B) := by
    have hpg : IsUnit (algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) * g))) :=
      IsLocalization.Away.algebraMap_isUnit _
    have hmul : algebraMap B₀ L₀ (p : B₀) * algebraMap B₀ L₀ (algebraMap A₀ B₀ g) =
        algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) * g)) := by
      rw [← map_mul, ← map_natCast (algebraMap A₀ B₀) p, ← map_mul]
    have hp_u : IsUnit (algebraMap B₀ L₀ (p : B₀)) :=
      isUnit_of_mul_isUnit_left (hmul.symm ▸ hpg)
    have hg_u : IsUnit (algebraMap B₀ L₀ (algebraMap A₀ B₀ g)) :=
      isUnit_of_mul_isUnit_right (hmul.symm ▸ hpg)
    have hc_eq : algebraMap B₀ L₀ c_B =
        algebraMap B₀ L₀ (p : B₀) ^ a * algebraMap B₀ L₀ (algebraMap A₀ B₀ g) := by
      rw [← map_pow, ← map_mul, ← hcB_eq]
    rw [hc_eq]
    exact (hp_u.pow a).mul hg_u
  obtain ⟨u_c, hu_c⟩ := hc_unit_L₀
  have hu_c' :
      (u_c : L₀) = algebraMap B₀ L₀ (algebraMap A₀ B₀ ((p : A₀) ^ a * g)) := hu_c
  let ψ₀ : R₁ →+* L₀ := condLocHom hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c'
  have hψ₀_alg : ∀ x : A₀,
      ψ₀ (algebraMap A₀ R₁ x) = algebraMap B₀ L₀ (algebraMap A₀ B₀ x) :=
    condLocHom_algebraMap hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c'
  have hξ_dist : ξ.IsDistinguished :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ
  obtain ⟨uB, huB⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
  have hθξ : WittVector.fontaineTheta B₀ p ξ = 0 :=
    RingHom.mem_ker.mp (hξ ▸ Ideal.mem_span_singleton_self ξ)
  have hw_untilt_eq : (ξ.coeff 0).untilt =
      -(WittVector.fontaineTheta B₀ p (uB : WittVector p (PreTilt B₀ p))) * (p : B₀) := by
    have h2 := congrArg (WittVector.fontaineTheta B₀ p) huB
    rw [hθξ, map_add, WittVector.fontaineTheta_teichmuller, map_mul, map_natCast] at h2
    linear_combination -h2
  have huB_unit :
      IsUnit (-(WittVector.fontaineTheta B₀ p (uB : WittVector p (PreTilt B₀ p)))) :=
    (uB.isUnit.map (WittVector.fontaineTheta B₀ p)).neg
  obtain ⟨u_pg, hu_pg⟩ := huB_unit
  have hw_untilt_u : (ξ.coeff 0).untilt = (u_pg : B₀) * (p : B₀) := by
    rw [hw_untilt_eq, hu_pg]
  let w_k (k : ℕ) : PreTilt B₀ p :=
    (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] (ξ.coeff 0)
  let g_k (k : ℕ) : PreTilt B₀ p :=
    (_root_.frobeniusEquiv (PreTilt B₀ p) p).symm^[k] g_tilt
  let π_r : B₀ := (g_k r).untilt * (w_k r).untilt
  have hπ_pow : π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A₀ B₀ ((p : A₀) * g) := by
    have h1 : (g_k r).untilt ^ (p ^ r) = algebraMap A₀ B₀ g := by
      dsimp only [g_k]; rw [← map_pow, frob_symm_iterate_pow, hg_tilt]
    have h2 : (w_k r).untilt ^ (p ^ r) = (u_pg : B₀) * (p : B₀) := by
      dsimp only [w_k]; rw [← map_pow, frob_symm_iterate_pow, hw_untilt_u]
    dsimp only [π_r]
    rw [mul_pow, h1, h2, map_mul, map_natCast]
    ring
  refine ⟨π_r, u_pg, ψ₀, hπ_pow, hψ₀_alg, fun s ↦ ?_⟩
  let b_s : B₀ := φθ ⟨algebraMap A₀ R₁ ((p : A₀) ^ a * g) * s, hcond s⟩
  have hmem_all : ∀ M : ℕ, a + 1 ≤ M →
      π_r * b_s ∈ Ideal.span {(p : B₀) ^ a * algebraMap A₀ B₀ g, (p : B₀) ^ M} := by
    intro M hM_ge
    rw [← hcB_eq]
    exact pi_mul_bs_mem_span_add_p_pow hBp hM_ge hr hcond φθ hφθ_alg hξ hg_tilt hg_mod
      hw_untilt_u s
  have hmem_span : π_r * b_s ∈ Ideal.span {(p : B₀) ^ a * algebraMap A₀ B₀ g} :=
    @mem_span_of_forall_mem_span_add_p_pow B₀ _ p inferInstance hBp (algebraMap A₀ B₀ g)
      hg_reg_pow a (π_r * b_s) hmem_all
  rw [← hcB_eq, Ideal.mem_span_singleton] at hmem_span
  obtain ⟨d, hd⟩ := hmem_span
  refine ⟨d, u_c.isUnit.mul_left_cancel ?_⟩
  have hbs_L₀ : (u_c : L₀) * ψ₀ s = algebraMap B₀ L₀ b_s :=
    condLocHom_apply hcond φθ hφθ_alg (algebraMap B₀ L₀) u_c hu_c' s
  calc (u_c : L₀) * algebraMap B₀ L₀ d
      = algebraMap B₀ L₀ c_B * algebraMap B₀ L₀ d := by rw [hu_c]
    _ = algebraMap B₀ L₀ (π_r * b_s) := by rw [← map_mul, ← hd]
    _ = algebraMap B₀ L₀ π_r * algebraMap B₀ L₀ b_s := map_mul _ _ _
    _ = algebraMap B₀ L₀ π_r * ((u_c : L₀) * ψ₀ s) := by rw [hbs_L₀]
    _ = (u_c : L₀) * (algebraMap B₀ L₀ π_r * ψ₀ s) := by ring

end ConductorClearing

end MixedConductor

end BigCohenMacaulay
