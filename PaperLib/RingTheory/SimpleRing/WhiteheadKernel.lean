/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SimpleRing.PurelyInfinite
public import TauCeti.GroupTheory.Abelianization.Basic

import PaperLib.RingTheory.SimpleRing.ElementaryGeneration
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Whitehead Commutator Kernel and Unit Abelianization Isomorphism for Purely Infinite Simple Rings

For any unital purely infinite simple ring `R`, this module proves under standard Lean axioms the
second half of Theorem 2.4 of Ara, Goodearl, and Pardo (2002): the kernel of the `1 × 1` unit
stabilization homomorphism `TauCeti.AlgebraicK1.ofUnits R : Rˣ →* K₁(R)` coincides with the
commutator subgroup `commutator Rˣ`, and hence the induced homomorphism
`Group.Abelianization.lift (TauCeti.AlgebraicK1.ofUnits R) : Abelianization Rˣ →* K₁(R)` is
bijective.

## Main results

- `PaperLib.Ring.IsPurelyInfiniteSimple.ker_ofUnits_eq_commutator`: the kernel of
  `TauCeti.AlgebraicK1.ofUnits R` equals `commutator Rˣ`.
- `PaperLib.Ring.IsPurelyInfiniteSimple.bijective_lift_ofUnits`: the canonical homomorphism
  `Group.Abelianization Rˣ →* TauCeti.AlgebraicK1 R` is bijective.

## References

- P. Ara, K. R. Goodearl, and E. Pardo, *$K_0$ of purely infinite simple regular rings*,
  $K$-Theory **26** (2002), no. 1, 69–100, doi:10.1023/A:1016358107918, Theorem 2.4.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators commutatorElement
open Matrix Ring

namespace PaperLib.Ring

universe u

section PierceUnipotents

private def sqZeroUnit {R : Type u} [Ring R] (x : R) (hx : x * x = 0) : Rˣ where
  val := 1 + x
  inv := 1 - x
  val_inv := by
    have h1 : (1 + x) * (1 - x) = 1 - x * x := by noncomm_ring
    rw [h1, hx, sub_zero]
  inv_val := by
    have h1 : (1 - x) * (1 + x) = 1 - x * x := by noncomm_ring
    rw [h1, hx, sub_zero]

@[simp]
private theorem coe_sqZeroUnit {R : Type u} [Ring R] (x : R) (hx : x * x = 0) :
    (sqZeroUnit x hx : R) = 1 + x :=
  rfl

@[simp]
private theorem coe_inv_sqZeroUnit {R : Type u} [Ring R] (x : R) (hx : x * x = 0) :
    (↑(sqZeroUnit x hx)⁻¹ : R) = 1 - x :=
  rfl

private theorem sqZeroUnit_add_of_orthog {R : Type u} [Ring R] {x y : R}
    (hx : x * x = 0) (hy : y * y = 0) (hxy : x * y = 0) (hyx : y * x = 0) :
    sqZeroUnit (x + y) (by
      calc
        (x + y) * (x + y) = x * x + x * y + y * x + y * y := by noncomm_ring
        _ = 0 := by
          rw [hx, hxy, hyx, hy]
          abel) =
      sqZeroUnit x hx * sqZeroUnit y hy := by
  ext
  simp only [Units.val_mul, coe_sqZeroUnit]
  calc
    1 + (x + y) = 1 + x + y + x * y := by rw [hxy, add_zero, add_assoc]
    _ = (1 + x) * (1 + y) := by noncomm_ring

private theorem sqZeroUnit_mem_commutator_of_chain {R : Type u} [Ring R] {a b : R}
    (ha : a * a = 0) (hb : b * b = 0) (hba : b * a = 0)
    (haba : (a * b) * a = 0) (habb : (a * b) * b = 0) (hab2 : (a * b) * (a * b) = 0) :
    sqZeroUnit (a * b) hab2 ∈ commutator Rˣ := by
  have hcomm : ⁅sqZeroUnit a ha, sqZeroUnit b hb⁆ = sqZeroUnit (a * b) hab2 := by
    ext
    rw [commutatorElement_def]
    simp only [Units.val_mul, coe_sqZeroUnit, coe_inv_sqZeroUnit]
    have h1 : (1 + a) * (1 + b) = 1 + a + b + a * b := by noncomm_ring
    have h2 : (1 + a + b + a * b) * (1 - a) = 1 + b + a * b := by
      calc
        (1 + a + b + a * b) * (1 - a)
            = 1 + b + a * b - a * a - b * a - (a * b) * a := by noncomm_ring
        _ = 1 + b + a * b := by
          rw [ha, hba, haba]
          abel
    have h3 : (1 + b + a * b) * (1 - b) = 1 + a * b := by
      calc
        (1 + b + a * b) * (1 - b)
            = 1 + a * b - b * b - (a * b) * b := by noncomm_ring
        _ = 1 + a * b := by
          rw [hb, habb]
          abel
    rw [h1, h2, h3]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private theorem sqZeroUnit_factor_mem_commutator {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {p m q : R}
    (hm_idem : m * m = m) (hm_ne : m ≠ 0)
    (hmp : m * p = 0) (hqm : q * m = 0) (hqp : q * p = 0) (r : R)
    (hprq : (p * r * q) * (p * r * q) = 0) :
    sqZeroUnit (p * r * q) hprq ∈ commutator Rˣ := by
  obtain ⟨α, β, hαβ⟩ := h.exists_mul_mul_eq_one m hm_ne
  let a : R := p * α * m
  let b : R := m * β * r * q
  have hab : a * b = p * r * q := by
    calc
      (p * α * m) * (m * β * r * q) = p * α * (m * m) * β * r * q := by simp only [mul_assoc]
      _ = p * (α * m * β) * r * q := by
        rw [hm_idem]
        simp only [mul_assoc]
      _ = p * r * q := by rw [hαβ, mul_one]
  have ha2 : a * a = 0 := by
    calc
      (p * α * m) * (p * α * m) = p * α * (m * p) * α * m := by simp only [mul_assoc]
      _ = 0 := by rw [hmp, mul_zero, zero_mul, zero_mul]
  have hb2 : b * b = 0 := by
    calc
      (m * β * r * q) * (m * β * r * q) = m * β * r * (q * m) * β * r * q := by
        simp only [mul_assoc]
      _ = 0 := by rw [hqm, mul_zero, zero_mul, zero_mul, zero_mul]
  have hba : b * a = 0 := by
    calc
      (m * β * r * q) * (p * α * m) = m * β * r * (q * p) * α * m := by simp only [mul_assoc]
      _ = 0 := by rw [hqp, mul_zero, zero_mul, zero_mul]
  have haba : (a * b) * a = 0 := by
    rw [hab]
    calc
      (p * r * q) * (p * α * m) = p * r * (q * p) * α * m := by simp only [mul_assoc]
      _ = 0 := by rw [hqp, mul_zero, zero_mul, zero_mul]
  have habb : (a * b) * b = 0 := by
    rw [hab]
    calc
      (p * r * q) * (m * β * r * q) = p * r * (q * m) * β * r * q := by simp only [mul_assoc]
      _ = 0 := by rw [hqm, mul_zero, zero_mul, zero_mul, zero_mul]
  have hab2 : (a * b) * (a * b) = 0 := by
    rw [hab]
    exact hprq
  have hmem := sqZeroUnit_mem_commutator_of_chain ha2 hb2 hba haba habb hab2
  convert hmem using 1
  ext
  simp [hab]

private theorem sqZero_pierce {R : Type u} [Ring R] {a b : R} (hba : b * a = 0) (r : R) :
    (a * r * b) * (a * r * b) = 0 := by
  calc
    (a * r * b) * (a * r * b) = a * r * (b * a) * r * b := by simp only [mul_assoc]
    _ = 0 := by rw [hba, mul_zero, zero_mul, zero_mul]

private theorem pierce_idem_props {R : Type u} [Ring R] {s₀ t₀ : R} (hs₀ : t₀ * s₀ = 1) :
    (s₀ * t₀) * (s₀ * t₀) = s₀ * t₀ ∧
      (1 - s₀ * t₀) * (1 - s₀ * t₀) = 1 - s₀ * t₀ ∧
      (s₀ * t₀) * (1 - s₀ * t₀) = 0 ∧
      (1 - s₀ * t₀) * (s₀ * t₀) = 0 := by
  have he : (s₀ * t₀) * (s₀ * t₀) = s₀ * t₀ := by
    calc
      (s₀ * t₀) * (s₀ * t₀) = s₀ * (t₀ * s₀) * t₀ := by simp only [mul_assoc]
      _ = s₀ * t₀ := by rw [hs₀, mul_one]
  have hef : (s₀ * t₀) * (1 - s₀ * t₀) = 0 := by
    calc
      (s₀ * t₀) * (1 - s₀ * t₀) = s₀ * t₀ - (s₀ * t₀) * (s₀ * t₀) := by noncomm_ring
      _ = 0 := by rw [he, sub_self]
  have hfe : (1 - s₀ * t₀) * (s₀ * t₀) = 0 := by
    calc
      (1 - s₀ * t₀) * (s₀ * t₀) = s₀ * t₀ - (s₀ * t₀) * (s₀ * t₀) := by noncomm_ring
      _ = 0 := by rw [he, sub_self]
  have hf : (1 - s₀ * t₀) * (1 - s₀ * t₀) = 1 - s₀ * t₀ := by
    calc
      (1 - s₀ * t₀) * (1 - s₀ * t₀) = 1 - s₀ * t₀ - (s₀ * t₀) * (1 - s₀ * t₀) := by noncomm_ring
      _ = 1 - s₀ * t₀ := by rw [hef, sub_zero]
  exact ⟨he, hf, hef, hfe⟩

private theorem pierce_unipotents_mem_commutator {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {s₀ t₀ e f : R} (hs₀ : t₀ * s₀ = 1)
    (he_def : e = s₀ * t₀) (hf_def : f = 1 - e) (hfe : f * e = 0) (hef : e * f = 0) (r : R) :
    sqZeroUnit (e * r * f) (sqZero_pierce hfe r) ∈ commutator Rˣ ∧
      sqZeroUnit (f * r * e) (sqZero_pierce hef r) ∈ commutator Rˣ := by
  obtain ⟨e', he'_idem, he'0, he'1⟩ := h.exists_nontrivial_idempotent
  let q₁ : R := s₀ * e' * t₀
  let q₂ : R := s₀ * (1 - e') * t₀
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ he'0 <| by
    calc
      e' = (t₀ * s₀) * e' * (t₀ * s₀) := by rw [hs₀, one_mul, mul_one]
      _ = t₀ * q₁ * s₀ := by simp only [q₁, mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ he'1 <| by
    calc
      1 - e' = (t₀ * s₀) * (1 - e') * (t₀ * s₀) := by rw [hs₀, one_mul, mul_one]
      _ = t₀ * q₂ * s₀ := by simp only [q₂, mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hq₁₂ : q₁ * q₂ = 0 := by
    calc
      (s₀ * e' * t₀) * (s₀ * (1 - e') * t₀)
          = s₀ * e' * (t₀ * s₀) * (1 - e') * t₀ := by simp only [mul_assoc]
      _ = s₀ * (e' - e' * e') * t₀ := by
        rw [hs₀]
        noncomm_ring
      _ = 0 := by rw [he'_idem.eq, sub_self, mul_zero, zero_mul]
  have hq₂₁ : q₂ * q₁ = 0 := by
    calc
      (s₀ * (1 - e') * t₀) * (s₀ * e' * t₀)
          = s₀ * (1 - e') * (t₀ * s₀) * e' * t₀ := by simp only [mul_assoc]
      _ = s₀ * (e' - e' * e') * t₀ := by
        rw [hs₀]
        noncomm_ring
      _ = 0 := by rw [he'_idem.eq, sub_self, mul_zero, zero_mul]
  have hq₁_idem : q₁ * q₁ = q₁ := by
    calc
      (s₀ * e' * t₀) * (s₀ * e' * t₀) = s₀ * e' * (t₀ * s₀) * e' * t₀ := by simp only [mul_assoc]
      _ = s₀ * (e' * e') * t₀ := by rw [hs₀, mul_one, mul_assoc s₀ e' e']
      _ = q₁ := by rw [he'_idem.eq]
  have hq₂_idem : q₂ * q₂ = q₂ := by
    have h1e_idem : (1 - e') * (1 - e') = 1 - e' := by
      calc
        (1 - e') * (1 - e') = 1 - e' - e' + e' * e' := by noncomm_ring
        _ = 1 - e' := by
          rw [he'_idem.eq]
          abel
    calc
      (s₀ * (1 - e') * t₀) * (s₀ * (1 - e') * t₀)
          = s₀ * (1 - e') * (t₀ * s₀) * (1 - e') * t₀ := by simp only [mul_assoc]
      _ = s₀ * ((1 - e') * (1 - e')) * t₀ := by rw [hs₀, mul_one, mul_assoc s₀]
      _ = q₂ := by rw [h1e_idem]
  have hts₀ : t₀ * f = 0 := by
    rw [hf_def, he_def]
    calc
      t₀ * (1 - s₀ * t₀) = t₀ - (t₀ * s₀) * t₀ := by noncomm_ring
      _ = 0 := by rw [hs₀, one_mul, sub_self]
  have hfs₀ : f * s₀ = 0 := by
    rw [hf_def, he_def]
    calc
      (1 - s₀ * t₀) * s₀ = s₀ - s₀ * (t₀ * s₀) := by noncomm_ring
      _ = 0 := by rw [hs₀, mul_one, sub_self]
  have hfq₁ : f * q₁ = 0 := by
    dsimp only [q₁]
    rw [← mul_assoc, ← mul_assoc, hfs₀, zero_mul, zero_mul]
  have hfq₂ : f * q₂ = 0 := by
    dsimp only [q₂]
    rw [← mul_assoc, ← mul_assoc, hfs₀, zero_mul, zero_mul]
  have hq₁f : q₁ * f = 0 := by
    dsimp only [q₁]
    rw [mul_assoc, hts₀, mul_zero]
  have hq₂f : q₂ * f = 0 := by
    dsimp only [q₂]
    rw [mul_assoc, hts₀, mul_zero]
  have hq_sum : q₁ + q₂ = e := by
    rw [he_def]
    dsimp only [q₁, q₂]
    noncomm_ring
  refine ⟨?_, ?_⟩
  · have hm₁ := sqZeroUnit_factor_mem_commutator h hq₂_idem hq₂_ne hq₂₁ hfq₂ hfq₁ r
      (sqZero_pierce hfq₁ r)
    have hm₂ := sqZeroUnit_factor_mem_commutator h hq₁_idem hq₁_ne hq₁₂ hfq₁ hfq₂ r
      (sqZero_pierce hfq₂ r)
    have horth₁₂ : (q₁ * r * f) * (q₂ * r * f) = 0 := by
      calc
        (q₁ * r * f) * (q₂ * r * f) = q₁ * r * (f * q₂) * r * f := by simp only [mul_assoc]
        _ = 0 := by rw [hfq₂, mul_zero, zero_mul, zero_mul]
    have horth₂₁ : (q₂ * r * f) * (q₁ * r * f) = 0 := by
      calc
        (q₂ * r * f) * (q₁ * r * f) = q₂ * r * (f * q₁) * r * f := by simp only [mul_assoc]
        _ = 0 := by rw [hfq₁, mul_zero, zero_mul, zero_mul]
    have hprod := mul_mem hm₁ hm₂
    rw [← sqZeroUnit_add_of_orthog _ _ horth₁₂ horth₂₁] at hprod
    have hsum : q₁ * r * f + q₂ * r * f = e * r * f := by
      rw [← hq_sum]
      noncomm_ring
    convert hprod using 1
    ext
    simp [hsum]
  · have hm₁ := sqZeroUnit_factor_mem_commutator h hq₂_idem hq₂_ne hq₂f hq₁₂ hq₁f r
      (sqZero_pierce hq₁f r)
    have hm₂ := sqZeroUnit_factor_mem_commutator h hq₁_idem hq₁_ne hq₁f hq₂₁ hq₂f r
      (sqZero_pierce hq₂f r)
    have horth₁₂ : (f * r * q₁) * (f * r * q₂) = 0 := by
      calc
        (f * r * q₁) * (f * r * q₂) = f * r * (q₁ * f) * r * q₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hq₁f, mul_zero, zero_mul, zero_mul]
    have horth₂₁ : (f * r * q₂) * (f * r * q₁) = 0 := by
      calc
        (f * r * q₂) * (f * r * q₁) = f * r * (q₂ * f) * r * q₁ := by simp only [mul_assoc]
        _ = 0 := by rw [hq₂f, mul_zero, zero_mul, zero_mul]
    have hprod := mul_mem hm₁ hm₂
    rw [← sqZeroUnit_add_of_orthog _ _ horth₁₂ horth₂₁] at hprod
    have hsum : f * r * q₁ + f * r * q₂ = f * r * e := by
      rw [← hq_sum]
      noncomm_ring
    convert hprod using 1
    ext
    simp [hsum]

end PierceUnipotents

section CornerShiftReduction

private theorem cornerShift_mul_law {R : Type u} [Ring R] {s t : R} (hst : t * s = 1)
    (a b : R) :
    ((1 - s * t) + s * a * t) * ((1 - s * t) + s * b * t) = (1 - s * t) + s * (a * b) * t := by
  calc
    ((1 - s * t) + s * a * t) * ((1 - s * t) + s * b * t)
        = 1 - 2 • (s * t) + s * ((t * s) * t) + s * a * t - s * a * ((t * s) * t) +
            s * b * t - s * ((t * s) * (b * t)) + s * a * ((t * s) * (b * t)) := by noncomm_ring
    _ = (1 - s * t) + s * (a * b) * t := by
      rw [hst]
      noncomm_ring

private def cornerShiftHom {R : Type u} [Ring R] (s t : R) (hst : t * s = 1) : Rˣ →* Rˣ where
  toFun u :=
    { val := (1 - s * t) + s * (u : R) * t
      inv := (1 - s * t) + s * (↑u⁻¹ : R) * t
      val_inv := by
        rw [cornerShift_mul_law hst, u.mul_inv]
        noncomm_ring
      inv_val := by
        rw [cornerShift_mul_law hst, u.inv_mul]
        noncomm_ring }
  map_one' := by
    ext
    change (1 - s * t) + s * 1 * t = 1
    noncomm_ring
  map_mul' u v := by
    ext
    change (1 - s * t) + s * ((u : R) * (v : R)) * t =
      ((1 - s * t) + s * (u : R) * t) * ((1 - s * t) + s * (v : R) * t)
    exact (cornerShift_mul_law hst (u : R) (v : R)).symm

@[simp]
private theorem coe_cornerShiftHom {R : Type u} [Ring R] (s t : R) (hst : t * s = 1) (u : Rˣ) :
    (cornerShiftHom s t hst u : R) = (1 - s * t) + s * (u : R) * t :=
  rfl

private theorem finish_f_eq_f_of_left_inv {R : Type u} [Ring R] {e f : R}
    (hf : f * f = f) (hef : e * f = 0)
    (hlow : ∀ r : R, sqZeroUnit (f * r * e) (sqZero_pierce hef r) ∈ commutator Rˣ)
    (u' : Rˣ) (y : R) (hy : y * (e * (u' : R) * f) = f) :
    ∃ v ∈ commutator Rˣ, f * (((v * u' : Rˣ) : R)) * f = f := by
  let r : R := (f - f * (u' : R) * f) * y
  let v : Rˣ := sqZeroUnit (f * r * e) (sqZero_pierce hef r)
  refine ⟨v, hlow r, ?_⟩
  change f * ((1 + f * r * e) * (u' : R)) * f = f
  have hfr : f * (f * r * e) = (f - f * (u' : R) * f) * y * e := by
    dsimp only [r]
    calc
      f * (f * ((f - f * (u' : R) * f) * y) * e)
          = ((f * f) * f - (f * (f * f)) * (u' : R) * f) * y * e := by noncomm_ring
      _ = (f - f * (u' : R) * f) * y * e := by rw [hf, hf]
  calc
    f * ((1 + f * r * e) * (u' : R)) * f
        = f * (u' : R) * f + (f * (f * r * e)) * (u' : R) * f := by noncomm_ring
    _ = f * (u' : R) * f + (f - f * (u' : R) * f) * (y * (e * (u' : R) * f)) := by
      rw [hfr]
      simp only [mul_assoc]
    _ = f * (u' : R) * f + (f - f * (u' : R) * f) * f := by rw [hy]
    _ = f * (u' : R) * f + f * f - f * (u' : R) * (f * f) := by noncomm_ring
    _ = f := by
      rw [hf]
      abel

private theorem exists_commutator_mul_f_eq_f_abstract {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {e f : R}
    (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (hfe : f * e = 0) (hef1 : e + f = 1)
    (he_ne : e ≠ 0)
    (hupp : ∀ r : R, sqZeroUnit (e * r * f) (sqZero_pierce hfe r) ∈ commutator Rˣ)
    (hlow : ∀ r : R, sqZeroUnit (f * r * e) (sqZero_pierce hef r) ∈ commutator Rˣ)
    (u : Rˣ) :
    ∃ cL ∈ commutator Rˣ, ∃ cR ∈ commutator Rˣ,
      f * (((cL * u * cR : Rˣ) : R)) * f = f := by
  have := h.nontrivial
  obtain ⟨α₀, β₀, hαβ₀⟩ := h.exists_mul_mul_eq_one e he_ne
  let yf : R := f * α₀ * e
  let xf : R := e * β₀ * f
  have hyfxf : yf * xf = f := by
    calc
      (f * α₀ * e) * (e * β₀ * f) = f * α₀ * (e * e) * β₀ * f := by simp only [mul_assoc]
      _ = f * (α₀ * e * β₀) * f := by
        rw [he]
        simp only [mul_assoc]
      _ = f := by rw [hαβ₀, mul_one, hf]
  have he_xf : e * xf = xf := by
    dsimp only [xf]
    rw [← mul_assoc, ← mul_assoc, he]
  have hxf_f : xf * f = xf := by
    dsimp only [xf]
    rw [mul_assoc, hf]
  by_cases hc0 : e * (u : R) * f = 0
  · have hinv_f : (f * (↑u⁻¹ : R) * f) * (f * (u : R) * f) = f := by
      calc
        (f * (↑u⁻¹ : R) * f) * (f * (u : R) * f)
            = (f * (↑u⁻¹ : R) * e) * (e * (u : R) * f) +
                (f * (↑u⁻¹ : R) * f) * (f * (u : R) * f) := by rw [hc0, mul_zero, zero_add]
        _ = f * (↑u⁻¹ : R) * (e * e + f * f) * (u : R) * f := by noncomm_ring
        _ = f * ((↑u⁻¹ : R) * (u : R)) * f := by
          rw [he, hf, hef1, mul_one]
          simp only [mul_assoc]
        _ = f := by rw [u.inv_mul, mul_one, hf]
    let cL₁ : Rˣ := sqZeroUnit (e * (xf * (f * (↑u⁻¹ : R) * f)) * f) (sqZero_pierce hfe _)
    have hcL₁ : cL₁ ∈ commutator Rˣ := hupp _
    have hu₁_12 : e * ((cL₁ * u : Rˣ) : R) * f = xf := by
      change e * ((1 + e * (xf * (f * (↑u⁻¹ : R) * f)) * f) * (u : R)) * f = xf
      calc
        e * ((1 + e * (xf * (f * (↑u⁻¹ : R) * f)) * f) * (u : R)) * f
            = e * (u : R) * f +
                (e * e) * xf * (f * (↑u⁻¹ : R) * f) * (f * (u : R) * f) := by noncomm_ring
        _ = (e * xf) * ((f * (↑u⁻¹ : R) * f) * (f * (u : R) * f)) := by
          rw [hc0, zero_add, he]
          simp only [mul_assoc]
        _ = xf := by rw [he_xf, hinv_f, hxf_f]
    obtain ⟨v, hv, hfin⟩ :=
      finish_f_eq_f_of_left_inv hf hef hlow (cL₁ * u) yf (by rw [hu₁_12, hyfxf])
    refine ⟨v * cL₁, mul_mem hv hcL₁, 1, one_mem _, ?_⟩
    simpa [mul_assoc] using hfin
  · obtain ⟨p, q, -⟩ := h.exists_mul_mul_eq_one (e * (u : R) * f) hc0
    let p₁ : R := f * p * e
    let q₁ : R := f * q * f
    let ef : R := q₁ * p₁ * (e * (u : R) * f)
    by_cases h22 : (f * (u : R) * f) * (f - ef) = 0
    · have hu22_eq : f * (u : R) * f = (f * (u : R) * f * q₁ * p₁) * (e * (u : R) * f) := by
        have h1 : (f * (u : R) * f) * f - (f * (u : R) * f) * ef = 0 := by
          simpa only [mul_sub] using h22
        have h2 : (f * (u : R) * f) * f = (f * (u : R) * f) * ef := sub_eq_zero.mp h1
        calc
          f * (u : R) * f = (f * (u : R) * (f * f)) := by rw [hf]
          _ = (f * (u : R) * f) * f := by simp only [mul_assoc]
          _ = (f * (u : R) * f) * ef := h2
          _ = (f * (u : R) * f * q₁ * p₁) * (e * (u : R) * f) := by
            dsimp only [ef]
            simp only [mul_assoc]
      let r₁ : R := -(f * (u : R) * f * q₁ * p₁)
      let cL₁ : Rˣ := sqZeroUnit (f * r₁ * e) (sqZero_pierce hef r₁)
      have hcL₁ : cL₁ ∈ commutator Rˣ := hlow r₁
      let u₁ : Rˣ := cL₁ * u
      have hu₁_22 : f * (u₁ : R) * f = 0 := by
        change f * ((1 + f * r₁ * e) * (u : R)) * f = 0
        have hfr₁ : f * (f * r₁ * e) = -(f * (u : R) * f * q₁ * p₁) * e := by
          dsimp only [r₁]
          calc
            f * (f * -(f * (u : R) * f * q₁ * p₁) * e)
                = -((f * (f * f)) * (u : R) * f * q₁ * p₁) * e := by noncomm_ring
            _ = -(f * (u : R) * f * q₁ * p₁) * e := by rw [hf, hf]
        calc
          f * ((1 + f * r₁ * e) * (u : R)) * f
              = f * (u : R) * f + (f * (f * r₁ * e)) * (u : R) * f := by noncomm_ring
          _ = f * (u : R) * f - (f * (u : R) * f * q₁ * p₁) * (e * (u : R) * f) := by
            rw [hfr₁]
            noncomm_ring
          _ = 0 := by rw [← hu22_eq, sub_self]
      have hy_u₁ : (f * (↑u₁⁻¹ : R) * e) * (e * (u₁ : R) * f) = f := by
        calc
          (f * (↑u₁⁻¹ : R) * e) * (e * (u₁ : R) * f)
              = (f * (↑u₁⁻¹ : R) * e) * (e * (u₁ : R) * f) +
                  (f * (↑u₁⁻¹ : R) * f) * (f * (u₁ : R) * f) := by rw [hu₁_22, mul_zero, add_zero]
          _ = f * (↑u₁⁻¹ : R) * (e * e + f * f) * (u₁ : R) * f := by noncomm_ring
          _ = f * ((↑u₁⁻¹ : R) * (u₁ : R)) * f := by
            rw [he, hf, hef1, mul_one]
            simp only [mul_assoc]
          _ = f := by rw [u₁.inv_mul, mul_one, hf]
      obtain ⟨v, hv, hfin⟩ :=
        finish_f_eq_f_of_left_inv hf hef hlow u₁ (f * (↑u₁⁻¹ : R) * e) hy_u₁
      refine ⟨v * cL₁, mul_mem hv hcL₁, 1, one_mem _, ?_⟩
      simpa [u₁, mul_assoc] using hfin
    · obtain ⟨α, β, hαβ⟩ := h.exists_mul_mul_eq_one ((f * (u : R) * f) * (f - ef)) h22
      let x' : R := e * α * f
      let y' : R := f * ((f - ef) * β) * e
      have hx'y' : x' * (f * (u : R) * f) * y' = e := by
        calc
          x' * (f * (u : R) * f) * y'
              = e * α * (f * f) * (u : R) * (f * f) * ((f - ef) * β) * e := by
                dsimp only [x', y']
                simp only [mul_assoc]
          _ = e * (α * ((f * (u : R) * f) * (f - ef)) * β) * e := by
            rw [hf]
            simp only [mul_assoc]
          _ = e := by rw [hαβ, mul_one, he]
      have hy'_e : y' * e = y' := by
        dsimp only [y']
        rw [mul_assoc, he]
      have hxf' : x' * f = x' := by
        dsimp only [x']
        rw [mul_assoc, hf]
      let cL₁ : Rˣ :=
        sqZeroUnit (e * ((e - (e * (u : R) * f) * y') * x') * f) (sqZero_pierce hfe _)
      have hcL₁ : cL₁ ∈ commutator Rˣ := hupp _
      let u₁ : Rˣ := cL₁ * u
      have hu₁_y' : (e * (u₁ : R) * f) * y' = e := by
        change (e * ((1 + e * ((e - (e * (u : R) * f) * y') * x') * f) * (u : R)) * f) * y' = e
        have he_mid :
            e * (e * ((e - (e * (u : R) * f) * y') * x') * f) =
              (e - (e * (u : R) * f) * y') * x' := by
          calc
            e * (e * ((e - (e * (u : R) * f) * y') * x') * f)
                = ((e * (e * e)) - (e * (e * e)) * (u : R) * f * y') * (x' * f) := by noncomm_ring
            _ = (e - (e * (u : R) * f) * y') * x' := by rw [he, he, hxf']
        calc
          (e * ((1 + e * ((e - (e * (u : R) * f) * y') * x') * f) * (u : R)) * f) * y'
              = (e * (u : R) * f) * y' +
                  ((e * (e * ((e - (e * (u : R) * f) * y') * x') * f)) * (u : R) * f) * y' := by
                noncomm_ring
          _ = (e * (u : R) * f) * y' +
                (e - (e * (u : R) * f) * y') * ((x' * f) * (u : R) * f * y') := by
            rw [he_mid, hxf']
            noncomm_ring
          _ = (e * (u : R) * f) * y' +
                (e - (e * (u : R) * f) * y') * (x' * (f * (u : R) * f) * y') := by noncomm_ring
          _ = (e * (u : R) * f) * y' + e * e - (e * (u : R) * f) * (y' * e) := by
            rw [hx'y']
            noncomm_ring
          _ = e := by
            rw [he, hy'_e]
            abel
      let cR₁ : Rˣ :=
        sqZeroUnit (f * (y' * (e - e * (u₁ : R) * e)) * e) (sqZero_pierce hef _)
      have hcR₁ : cR₁ ∈ commutator Rˣ := hlow _
      let u₂ : Rˣ := u₁ * cR₁
      have hu₂_11 : e * (u₂ : R) * e = e := by
        change e * ((u₁ : R) * (1 + f * (y' * (e - e * (u₁ : R) * e)) * e)) * e = e
        have hfy : f * (y' * (e - e * (u₁ : R) * e)) * e =
            f * y' * ((e - e * (u₁ : R) * e) * e) := by
          simp only [mul_assoc]
        calc
          e * ((u₁ : R) * (1 + f * (y' * (e - e * (u₁ : R) * e)) * e)) * e
              = e * (u₁ : R) * e +
                  ((e * (u₁ : R) * f) * y') * ((e - e * (u₁ : R) * e) * (e * e)) := by
                rw [hfy]
                noncomm_ring
          _ = e * (u₁ : R) * e + (e * e) * (e * e) - (e * e) * (u₁ : R) * (e * (e * e)) := by
            rw [hu₁_y']
            noncomm_ring
          _ = e := by
            rw [he, he]
            abel
      let cR₂ : Rˣ := sqZeroUnit (e * (xf - e * (u₂ : R) * f) * f) (sqZero_pierce hfe _)
      have hcR₂ : cR₂ ∈ commutator Rˣ := hupp _
      let u₃ : Rˣ := u₂ * cR₂
      have hu₃_12 : e * (u₃ : R) * f = xf := by
        change e * ((u₂ : R) * (1 + e * (xf - e * (u₂ : R) * f) * f)) * f = xf
        calc
          e * ((u₂ : R) * (1 + e * (xf - e * (u₂ : R) * f) * f)) * f
              = e * (u₂ : R) * f + (e * (u₂ : R) * e) * xf * (f * f) -
                  (e * (u₂ : R) * e) * e * (u₂ : R) * (f * (f * f)) := by noncomm_ring
          _ = e * (u₂ : R) * f + (e * xf) * f - (e * e) * (u₂ : R) * f := by
            rw [hu₂_11, hf, hf]
          _ = xf := by
            rw [he_xf, hxf_f, he]
            abel
      obtain ⟨v, hv, hfin⟩ :=
        finish_f_eq_f_of_left_inv hf hef hlow u₃ yf (by rw [hu₃_12, hyfxf])
      refine ⟨v * cL₁, mul_mem hv hcL₁, cR₁ * cR₂, mul_mem hcR₁ hcR₂, ?_⟩
      have hassoc : (v * cL₁) * u * (cR₁ * cR₂) = v * u₃ := by
        dsimp only [u₃, u₂, u₁]
        group
      rw [hassoc]
      exact hfin

private theorem exists_of_eq_of_cornerShiftHom_abstract {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {s₀ t₀ e f : R} (hs₀ : t₀ * s₀ = 1)
    (he_def : e = s₀ * t₀) (hf_def : f = 1 - e)
    (he : e * e = e) (hf : f * f = f) (hef : e * f = 0) (hfe : f * e = 0) (hef1 : e + f = 1)
    (he_ne : e ≠ 0)
    (hupp : ∀ r : R, sqZeroUnit (e * r * f) (sqZero_pierce hfe r) ∈ commutator Rˣ)
    (hlow : ∀ r : R, sqZeroUnit (f * r * e) (sqZero_pierce hef r) ∈ commutator Rˣ)
    (u : Rˣ) :
    ∃ w : Rˣ,
      Group.Abelianization.of u = Group.Abelianization.of (cornerShiftHom s₀ t₀ hs₀ w) := by
  obtain ⟨cL, hcL, cR, hcR, hff⟩ :=
    exists_commutator_mul_f_eq_f_abstract h he hf hef hfe hef1 he_ne hupp hlow u
  let u₁ : Rˣ := cL * u * cR
  let cL' : Rˣ := sqZeroUnit (e * (-(e * (u₁ : R) * f)) * f) (sqZero_pierce hfe _)
  let cR' : Rˣ := sqZeroUnit (f * (-(f * (u₁ : R) * e)) * e) (sqZero_pierce hef _)
  have hcL' : cL' ∈ commutator Rˣ := hupp _
  have hcR' : cR' ∈ commutator Rˣ := hlow _
  let g : Rˣ := cL' * u₁ * cR'
  have h1 : f * (1 + e * (-(e * (u₁ : R) * f)) * f) = f := by
    calc
      f * (1 + e * (-(e * (u₁ : R) * f)) * f)
          = f + (f * e) * (-(e * (u₁ : R) * f)) * f := by noncomm_ring
      _ = f := by rw [hfe, zero_mul, zero_mul, add_zero]
  have h2 : (1 + f * (-(f * (u₁ : R) * e)) * e) * f = f := by
    calc
      (1 + f * (-(f * (u₁ : R) * e)) * e) * f
          = f + f * (-(f * (u₁ : R) * e)) * (e * f) := by noncomm_ring
      _ = f := by rw [hef, mul_zero, add_zero]
  have hg_ff : f * (g : R) * f = f := by
    change f * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
      (1 + f * (-(f * (u₁ : R) * e)) * e)) * f = f
    calc
      f * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
          (1 + f * (-(f * (u₁ : R) * e)) * e)) * f
          = (f * (1 + e * (-(e * (u₁ : R) * f)) * f)) * (u₁ : R) *
              ((1 + f * (-(f * (u₁ : R) * e)) * e) * f) := by simp only [mul_assoc]
      _ = f * (u₁ : R) * f := by rw [h1, h2]
      _ = f := hff
  have hg_ef : e * (g : R) * f = 0 := by
    change e * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
      (1 + f * (-(f * (u₁ : R) * e)) * e)) * f = 0
    calc
      e * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
          (1 + f * (-(f * (u₁ : R) * e)) * e)) * f
          = e * (1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
              ((1 + f * (-(f * (u₁ : R) * e)) * e) * f) := by simp only [mul_assoc]
      _ = e * (u₁ : R) * f - (e * (e * e)) * (u₁ : R) * (f * (f * (u₁ : R) * f)) := by
        rw [h2]
        noncomm_ring
      _ = e * (u₁ : R) * f - e * (u₁ : R) * (f * f) := by rw [he, he, hff]
      _ = 0 := by rw [hf, sub_self]
  have hg_fe : f * (g : R) * e = 0 := by
    change f * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
      (1 + f * (-(f * (u₁ : R) * e)) * e)) * e = 0
    calc
      f * ((1 + e * (-(e * (u₁ : R) * f)) * f) * (u₁ : R) *
          (1 + f * (-(f * (u₁ : R) * e)) * e)) * e
          = (f * (1 + e * (-(e * (u₁ : R) * f)) * f)) * (u₁ : R) *
              (1 + f * (-(f * (u₁ : R) * e)) * e) * e := by simp only [mul_assoc]
      _ = f * (u₁ : R) * e - ((f * (u₁ : R) * f) * f) * (u₁ : R) * (e * (e * e)) := by
        rw [h1]
        noncomm_ring
      _ = f * (u₁ : R) * e - (f * f) * (u₁ : R) * e := by rw [hff, he, he]
      _ = 0 := by rw [hf, sub_self]
  have hs₀e : e * s₀ = s₀ := by
    rw [he_def, mul_assoc, hs₀, mul_one]
  have het₀ : t₀ * e = t₀ := by
    rw [he_def, ← mul_assoc, hs₀, one_mul]
  have htes : t₀ * e * s₀ = 1 := by
    rw [het₀, hs₀]
  have hw_mul : (t₀ * (g : R) * s₀) * (t₀ * (↑g⁻¹ : R) * s₀) = 1 := by
    have hzero : (e * (g : R) * f) * (f * (↑g⁻¹ : R) * e) = 0 := by rw [hg_ef, zero_mul]
    have hmid : s₀ * t₀ = e * e := he_def.symm.trans he.symm
    calc
      (t₀ * (g : R) * s₀) * (t₀ * (↑g⁻¹ : R) * s₀)
          = (t₀ * e) * (g : R) * (s₀ * t₀) * (↑g⁻¹ : R) * (e * s₀) := by
            rw [het₀, hs₀e]
            simp only [mul_assoc]
      _ = t₀ * ((e * (g : R) * e) * (e * (↑g⁻¹ : R) * e) +
            (e * (g : R) * f) * (f * (↑g⁻¹ : R) * e)) * s₀ := by
        rw [hmid, hzero, add_zero]
        simp only [mul_assoc]
      _ = t₀ * (e * ((g : R) * (e * e + f * f) * (↑g⁻¹ : R)) * e) * s₀ := by noncomm_ring
      _ = 1 := by rw [he, hf, hef1, mul_one, g.mul_inv, mul_one, he, htes]
  have hw_inv : (t₀ * (↑g⁻¹ : R) * s₀) * (t₀ * (g : R) * s₀) = 1 := by
    have hzero : (e * (↑g⁻¹ : R) * f) * (f * (g : R) * e) = 0 := by rw [hg_fe, mul_zero]
    have hmid : s₀ * t₀ = e * e := he_def.symm.trans he.symm
    calc
      (t₀ * (↑g⁻¹ : R) * s₀) * (t₀ * (g : R) * s₀)
          = (t₀ * e) * (↑g⁻¹ : R) * (s₀ * t₀) * (g : R) * (e * s₀) := by
            rw [het₀, hs₀e]
            simp only [mul_assoc]
      _ = t₀ * ((e * (↑g⁻¹ : R) * e) * (e * (g : R) * e) +
            (e * (↑g⁻¹ : R) * f) * (f * (g : R) * e)) * s₀ := by
        rw [hmid, hzero, add_zero]
        simp only [mul_assoc]
      _ = t₀ * (e * ((↑g⁻¹ : R) * (e * e + f * f) * (g : R)) * e) * s₀ := by noncomm_ring
      _ = 1 := by rw [he, hf, hef1, mul_one, g.inv_mul, mul_one, he, htes]
  let w : Rˣ := ⟨t₀ * (g : R) * s₀, t₀ * (↑g⁻¹ : R) * s₀, hw_mul, hw_inv⟩
  have hg_eq : g = cornerShiftHom s₀ t₀ hs₀ w := by
    ext
    rw [coe_cornerShiftHom, ← he_def, ← hf_def]
    change (g : R) = f + s₀ * (t₀ * (g : R) * s₀) * t₀
    calc
      (g : R) = (e + f) * (g : R) * (e + f) := by rw [hef1, one_mul, mul_one]
      _ = e * (g : R) * e + e * (g : R) * f + f * (g : R) * e + f * (g : R) * f := by noncomm_ring
      _ = f + e * (g : R) * e := by
        rw [hg_ef, hg_fe, hg_ff]
        abel
      _ = f + s₀ * (t₀ * (g : R) * s₀) * t₀ := by
        rw [he_def]
        noncomm_ring
  refine ⟨w, ?_⟩
  have hof : Group.Abelianization.of g = Group.Abelianization.of u := by
    dsimp only [g, u₁]
    simp only [map_mul, Group.Abelianization.of_eq_one_iff.mpr hcL',
      Group.Abelianization.of_eq_one_iff.mpr hcL,
      Group.Abelianization.of_eq_one_iff.mpr hcR,
      Group.Abelianization.of_eq_one_iff.mpr hcR', one_mul, mul_one]
  rw [← hof, hg_eq]

private theorem exists_of_eq_of_cornerShiftHom {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {s₀ t₀ : R} (hs₀ : t₀ * s₀ = 1) (u : Rˣ) :
    ∃ w : Rˣ,
      Group.Abelianization.of u = Group.Abelianization.of (cornerShiftHom s₀ t₀ hs₀ w) := by
  have := h.nontrivial
  obtain ⟨he, hf, hef, hfe⟩ := pierce_idem_props hs₀
  have he_ne : s₀ * t₀ ≠ 0 := fun h0 ↦ one_ne_zero <| by
    calc
      (1 : R) = (t₀ * s₀) * (t₀ * s₀) := by rw [hs₀, mul_one]
      _ = t₀ * (s₀ * t₀) * s₀ := by simp only [mul_assoc]
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hef1 : s₀ * t₀ + (1 - s₀ * t₀) = 1 := by abel
  have hupp : ∀ r : R,
      sqZeroUnit ((s₀ * t₀) * r * (1 - s₀ * t₀)) (sqZero_pierce hfe r) ∈ commutator Rˣ :=
    fun r ↦ (pierce_unipotents_mem_commutator h hs₀ rfl rfl hfe hef r).1
  have hlow : ∀ r : R,
      sqZeroUnit ((1 - s₀ * t₀) * r * (s₀ * t₀)) (sqZero_pierce hef r) ∈ commutator Rˣ :=
    fun r ↦ (pierce_unipotents_mem_commutator h hs₀ rfl rfl hfe hef r).2
  exact exists_of_eq_of_cornerShiftHom_abstract h hs₀ rfl rfl he hf hef hfe hef1 he_ne hupp hlow u

end CornerShiftReduction

section CuntzMatrixEmbedding

private theorem orthog_word_pair {R : Type u} [Ring R] {x₀ x₁ y₀ y₁ : R}
    (hy₀x₀ : y₀ * x₀ = 1) (hy₁x₁ : y₁ * x₁ = 1) (hy₀x₁ : y₀ * x₁ = 0) (hy₁x₀ : y₁ * x₀ = 0)
    (i j : ℕ) :
    (y₁ * y₀ ^ i) * (x₀ ^ j * x₁) = if i = j then 1 else 0 := by
  have hcancel : ∀ (m : ℕ) (z : R), y₀ ^ m * (x₀ ^ m * z) = z := by
    intro m z
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        y₀ ^ (m + 1) * (x₀ ^ (m + 1) * z)
            = y₀ ^ m * ((y₀ * x₀) * (x₀ ^ m * z)) := by
              rw [pow_succ, pow_succ']
              simp only [mul_assoc]
        _ = z := by rw [hy₀x₀, one_mul, ih]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, mul_assoc, hcancel i x₁, hy₁x₁]
  · rw [ite_eq_right hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      calc
        (y₁ * y₀ ^ i) * (x₀ ^ (i + k + 1) * x₁)
            = y₁ * (y₀ ^ i * (x₀ ^ i * (x₀ ^ (k + 1) * x₁))) := by
              rw [Nat.add_assoc i k 1, pow_add x₀ i (k + 1)]
              simp only [mul_assoc]
        _ = y₁ * (x₀ ^ (k + 1) * x₁) := by rw [hcancel i]
        _ = (y₁ * x₀) * (x₀ ^ k * x₁) := by
          rw [pow_succ']
          simp only [mul_assoc]
        _ = 0 := by rw [hy₁x₀, zero_mul]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      calc
        (y₁ * y₀ ^ (j + k + 1)) * (x₀ ^ j * x₁)
            = (y₁ * y₀ ^ (k + 1)) * (y₀ ^ j * (x₀ ^ j * x₁)) := by
              rw [Nat.add_assoc j k 1, Nat.add_comm j (k + 1), pow_add y₀ (k + 1) j]
              simp only [mul_assoc]
        _ = (y₁ * y₀ ^ k) * (y₀ * x₁) := by
          rw [hcancel j x₁, pow_succ]
          simp only [mul_assoc]
        _ = 0 := by rw [hy₀x₁, mul_zero]

private def cuntzMatrixMulHom {R : Type u} [Ring R] (x₀ x₁ y₀ y₁ : R)
    (hy₀x₀ : y₀ * x₀ = 1) (hy₁x₁ : y₁ * x₁ = 1) (hy₀x₁ : y₀ * x₁ = 0) (hy₁x₀ : y₁ * x₀ = 0)
    (n : ℕ) : Matrix (Fin n) (Fin n) R →* R where
  toFun M :=
    (1 - ∑ i : Fin n, (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ))) +
      ∑ i : Fin n, ∑ j : Fin n, (x₀ ^ (i : ℕ) * x₁) * M i j * (y₁ * y₀ ^ (j : ℕ))
  map_one' := by
    have hdiag : ∀ i : Fin n,
        ∑ j : Fin n, (x₀ ^ (i : ℕ) * x₁) * (1 : Matrix (Fin n) (Fin n) R) i j *
          (y₁ * y₀ ^ (j : ℕ)) = (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ)) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Matrix.one_apply_ne (Ne.symm hji), mul_zero, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    abel
  map_mul' M N := by
    let s : Fin n → R := fun i ↦ x₀ ^ (i : ℕ) * x₁
    let t : Fin n → R := fun i ↦ y₁ * y₀ ^ (i : ℕ)
    let p : R := ∑ i : Fin n, s i * t i
    have hts : ∀ i j : Fin n, t i * s j = if i = j then 1 else 0 := by
      intro i j
      rw [orthog_word_pair hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ i.val j.val]
      by_cases hij : i = j
      · subst hij
        simp
      · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv)
        simp [hij, hval]
    have hps : ∀ k : Fin n, p * s k = s k := by
      intro k
      dsimp only [p]
      rw [Finset.sum_mul]
      have hterm : ∀ i ∈ Finset.univ, s i * t i * s k = if i = k then s k else 0 := by
        intro i _
        rw [mul_assoc, hts i k]
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ k]
      simp
    have htp : ∀ j : Fin n, t j * p = t j := by
      intro j
      dsimp only [p]
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.univ, t j * (s i * t i) = if j = i then t j else 0 := by
        intro i _
        rw [← mul_assoc, hts j i]
        by_cases hji : j = i
        · subst hji
          simp
        · simp [hji]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq Finset.univ j]
      simp
    have h1ps : ∀ k : Fin n, (1 - p) * s k = 0 := fun k ↦ by
      rw [sub_mul, one_mul, hps k, sub_self]
    have ht1p : ∀ j : Fin n, t j * (1 - p) = 0 := fun j ↦ by
      rw [mul_sub, mul_one, htp j, sub_self]
    have hp1p : p * (1 - p) = 0 := by
      dsimp only [p]
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, ht1p i, mul_zero]
    have h1p_idem : (1 - p) * (1 - p) = 1 - p := by
      calc
        (1 - p) * (1 - p) = (1 - p) - p * (1 - p) := by noncomm_ring
        _ = 1 - p := by rw [hp1p, sub_zero]
    change (1 - p) + ∑ i : Fin n, ∑ l : Fin n, s i * (M * N) i l * t l =
      ((1 - p) + ∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) *
        ((1 - p) + ∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l)
    have hcross₁ : (1 - p) * (∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← mul_assoc (1 - p) (s k * N k l) (t l), ← mul_assoc (1 - p) (s k) (N k l), h1ps k,
        zero_mul, zero_mul]
    have hcross₂ : (∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) * (1 - p) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_assoc, ht1p j, mul_zero]
    have hmain :
        (∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) *
            (∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) =
          ∑ i : Fin n, ∑ l : Fin n, s i * (M * N) i l * t l := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      have hinner : ∀ j : Fin n,
          (s i * M i j * t j) * (∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) =
            ∑ l : Fin n, s i * (M i j * N j l) * t l := by
        intro j
        rw [Finset.mul_sum, Finset.sum_eq_single j]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          calc
            (s i * M i j * t j) * (s j * N j l * t l)
                = s i * M i j * (t j * s j) * N j l * t l := by simp only [mul_assoc]
            _ = s i * (M i j * N j l) * t l := by
              rw [hts j j, ite_eq_left rfl, mul_one]
              simp only [mul_assoc]
        · intro k _ hkj
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          calc
            (s i * M i j * t j) * (s k * N k l * t l)
                = s i * M i j * (t j * s k) * N k l * t l := by simp only [mul_assoc]
            _ = 0 := by rw [hts j k, ite_eq_right hkj.symm, mul_zero, zero_mul, zero_mul]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    calc
      (1 - p) + ∑ i : Fin n, ∑ l : Fin n, s i * (M * N) i l * t l
          = (1 - p) * (1 - p) +
              (1 - p) * (∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) +
              (∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) * (1 - p) +
              (∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) *
                (∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) := by
            rw [h1p_idem, hcross₁, hcross₂, hmain, add_zero, add_zero]
      _ = ((1 - p) + ∑ i : Fin n, ∑ j : Fin n, s i * M i j * t j) *
            ((1 - p) + ∑ k : Fin n, ∑ l : Fin n, s k * N k l * t l) := by noncomm_ring

private theorem unitsMap_cuntzMatrixMulHom_stabilizeGL {R : Type u} [Ring R]
    {x₀ x₁ y₀ y₁ : R} (hy₀x₀ : y₀ * x₀ = 1) (hy₁x₁ : y₁ * x₁ = 1)
    (hy₀x₁ : y₀ * x₁ = 0) (hy₁x₀ : y₁ * x₀ = 0) {n : ℕ} (hn : 1 ≤ n) (u : Rˣ) :
    Units.map (cuntzMatrixMulHom x₀ x₁ y₀ y₁ hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ n)
        (TauCeti.stabilizeGL R hn (Matrix.GeneralLinearGroup.scalar (Fin 1) u)) =
      cornerShiftHom x₁ y₁ hy₁x₁ u := by
  ext
  rw [Units.coe_map, coe_cornerShiftHom]
  change cuntzMatrixMulHom x₀ x₁ y₀ y₁ hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ n
      (TauCeti.stabilizeGL R hn (Matrix.GeneralLinearGroup.scalar (Fin 1) u) :
        Matrix (Fin n) (Fin n) R) = (1 - x₁ * y₁) + x₁ * (u : R) * y₁
  dsimp only [cuntzMatrixMulHom, MonoidHom.coe_mk, OneHom.coe_mk]
  let i₀ : Fin n := ⟨0, hn⟩
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, (x₀ ^ (i : ℕ) * x₁) *
          (TauCeti.stabilizeGL R hn (Matrix.GeneralLinearGroup.scalar (Fin 1) u) :
            Matrix (Fin n) (Fin n) R) i j * (y₁ * y₀ ^ (j : ℕ)) =
        if i = i₀ then x₁ * (u : R) * y₁
        else (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [TauCeti.coe_stabilizeGL_apply]
      by_cases hi : i = i₀
      · subst hi
        have hlt : ((i₀ : ℕ) < 1 ∧ (i₀ : ℕ) < 1) := by simp [i₀]
        rw [ite_eq_left rfl, dite_eq_left hlt]
        simp [i₀]
      · have hnot : ¬ ((i : ℕ) < 1 ∧ (i : ℕ) < 1) := fun h ↦
          hi (Fin.ext (Nat.lt_one_iff.mp h.1))
        rw [ite_eq_right hi, dite_eq_right hnot, Matrix.one_apply_eq, mul_one]
    · intro j _ hji
      rw [TauCeti.coe_stabilizeGL_apply]
      have hnot : ¬ ((i : ℕ) < 1 ∧ (j : ℕ) < 1) := fun h ↦
        hji (Fin.ext ((Nat.lt_one_iff.mp h.2).trans (Nat.lt_one_iff.mp h.1).symm))
      rw [dite_eq_right hnot, Matrix.one_apply_ne (Ne.symm hji), mul_zero, zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow]
  have hsplit₁ :
      (∑ i : Fin n, (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ))) =
        x₁ * y₁ + ∑ i ∈ Finset.univ.erase i₀, (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp [i₀]
  have hsplit₂ :
      (∑ i : Fin n, if i = i₀ then x₁ * (u : R) * y₁
        else (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ))) =
        x₁ * (u : R) * y₁ +
          ∑ i ∈ Finset.univ.erase i₀, (x₀ ^ (i : ℕ) * x₁) * (y₁ * y₀ ^ (i : ℕ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hsplit₁, hsplit₂]
  abel

private theorem fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  by_cases h0 : (i : ℕ) = 0
  · exact Or.inl (Fin.ext h0)
  · refine Or.inr (Fin.ext ?_)
    have hlt : (i : ℕ) < 2 := i.isLt
    omega

private theorem of_cornerShiftHom_idempotent {R : Type u} [Ring R]
    {x₀ x₁ y₀ y₁ : R} (hy₀x₀ : y₀ * x₀ = 1) (hy₁x₁ : y₁ * x₁ = 1)
    (hy₀x₁ : y₀ * x₁ = 0) (hy₁x₀ : y₁ * x₀ = 0) (w : Rˣ) :
    Group.Abelianization.of
        (cornerShiftHom x₁ y₁ hy₁x₁ (cornerShiftHom x₁ y₁ hy₁x₁ w)) =
      Group.Abelianization.of (cornerShiftHom x₁ y₁ hy₁x₁ w) := by
  obtain ⟨_, hf₁_idem, _, _⟩ := pierce_idem_props hy₁x₁
  let f₁ : R := 1 - x₁ * y₁
  have hf₁x₁ : f₁ * x₁ = 0 := by
    dsimp only [f₁]
    calc
      (1 - x₁ * y₁) * x₁ = x₁ - x₁ * (y₁ * x₁) := by noncomm_ring
      _ = 0 := by rw [hy₁x₁, mul_one, sub_self]
  have hy₁f₁ : y₁ * f₁ = 0 := by
    dsimp only [f₁]
    calc
      y₁ * (1 - x₁ * y₁) = y₁ - (y₁ * x₁) * y₁ := by noncomm_ring
      _ = 0 := by rw [hy₁x₁, one_mul, sub_self]
  have h10_fin : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  let Pmat : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then x₁ else f₁)
    else (if (j : ℕ) = 0 then 0 else y₁)
  let Pinv : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
    if (i : ℕ) = 0 then (if (j : ℕ) = 0 then y₁ else 0)
    else (if (j : ℕ) = 0 then f₁ else x₁)
  have hP_mul : Pmat * Pinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rcases fin_two_eq_zero_or_one i with rfl | rfl
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          ↓reduceIte, f₁]
        rw [hf₁_idem]
        abel
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          Fin.zero_ne_one, ↓reduceIte, mul_zero, zero_add]
        exact hf₁x₁
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          h10_fin, ↓reduceIte, zero_mul, zero_add]
        exact hy₁f₁
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          ↓reduceIte, zero_mul, zero_add]
        exact hy₁x₁
  have hP_inv : Pinv * Pmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rcases fin_two_eq_zero_or_one i with rfl | rfl
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          ↓reduceIte, zero_mul, add_zero]
        exact hy₁x₁
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          Fin.zero_ne_one, ↓reduceIte, zero_mul, add_zero]
        exact hy₁f₁
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          h10_fin, ↓reduceIte, mul_zero, add_zero]
        exact hf₁x₁
      · simp only [Pmat, Pinv, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero,
          ↓reduceIte, f₁]
        rw [hf₁_idem]
        abel
  let P : GL (Fin 2) R := ⟨Pmat, Pinv, hP_mul, hP_inv⟩
  let Dw : GL (Fin 2) R :=
    TauCeti.stabilizeGL R (by omega : 1 ≤ 2) (Matrix.GeneralLinearGroup.scalar (Fin 1) w)
  let Dφw : GL (Fin 2) R :=
    TauCeti.stabilizeGL R (by omega : 1 ≤ 2)
      (Matrix.GeneralLinearGroup.scalar (Fin 1) (cornerShiftHom x₁ y₁ hy₁x₁ w))
  have hPD : P * Dw = Dφw * P := by
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    have hDw00 : (Dw : Matrix (Fin 2) (Fin 2) R) 0 0 = (w : R) := by
      simp [Dw, TauCeti.coe_stabilizeGL_apply]
    have hDw01 : (Dw : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
      simp [Dw, TauCeti.coe_stabilizeGL_apply]
    have hDw10 : (Dw : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
      simp [Dw, TauCeti.coe_stabilizeGL_apply]
    have hDw11 : (Dw : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
      simp [Dw, TauCeti.coe_stabilizeGL_apply]
    have hDφ00 : (Dφw : Matrix (Fin 2) (Fin 2) R) 0 0 = f₁ + x₁ * (w : R) * y₁ := by
      simp [Dφw, TauCeti.coe_stabilizeGL_apply, f₁]
    have hDφ01 : (Dφw : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
      simp [Dφw, TauCeti.coe_stabilizeGL_apply]
    have hDφ10 : (Dφw : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by
      simp [Dφw, TauCeti.coe_stabilizeGL_apply]
    have hDφ11 : (Dφw : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
      simp [Dφw, TauCeti.coe_stabilizeGL_apply]
    rcases fin_two_eq_zero_or_one i with rfl | rfl
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · change Pmat 0 0 * (Dw : Matrix (Fin 2) (Fin 2) R) 0 0 +
            Pmat 0 1 * (Dw : Matrix (Fin 2) (Fin 2) R) 1 0 =
          (Dφw : Matrix (Fin 2) (Fin 2) R) 0 0 * Pmat 0 0 +
            (Dφw : Matrix (Fin 2) (Fin 2) R) 0 1 * Pmat 1 0
        rw [hDw00, hDw10, hDφ00, hDφ01]
        simp only [Pmat, Matrix.of_apply, Fin.val_zero, ↓reduceIte, mul_zero, zero_mul, add_zero]
        calc
          x₁ * (w : R) = f₁ * x₁ + x₁ * (w : R) * (y₁ * x₁) := by
            rw [hf₁x₁, zero_add, hy₁x₁, mul_one]
          _ = (f₁ + x₁ * (w : R) * y₁) * x₁ := by noncomm_ring
      · change Pmat 0 0 * (Dw : Matrix (Fin 2) (Fin 2) R) 0 1 +
            Pmat 0 1 * (Dw : Matrix (Fin 2) (Fin 2) R) 1 1 =
          (Dφw : Matrix (Fin 2) (Fin 2) R) 0 0 * Pmat 0 1 +
            (Dφw : Matrix (Fin 2) (Fin 2) R) 0 1 * Pmat 1 1
        rw [hDw01, hDw11, hDφ00, hDφ01]
        simp only [Pmat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte,
          mul_zero, zero_mul, zero_add, add_zero, mul_one]
        calc
          f₁ = f₁ * f₁ + x₁ * (w : R) * (y₁ * f₁) := by
            rw [hy₁f₁, mul_zero, add_zero]
            exact hf₁_idem.symm
          _ = (f₁ + x₁ * (w : R) * y₁) * f₁ := by noncomm_ring
    · rcases fin_two_eq_zero_or_one j with rfl | rfl
      · change Pmat 1 0 * (Dw : Matrix (Fin 2) (Fin 2) R) 0 0 +
            Pmat 1 1 * (Dw : Matrix (Fin 2) (Fin 2) R) 1 0 =
          (Dφw : Matrix (Fin 2) (Fin 2) R) 1 0 * Pmat 0 0 +
            (Dφw : Matrix (Fin 2) (Fin 2) R) 1 1 * Pmat 1 0
        rw [hDw00, hDw10, hDφ10, hDφ11]
        simp [Pmat]
      · change Pmat 1 0 * (Dw : Matrix (Fin 2) (Fin 2) R) 0 1 +
            Pmat 1 1 * (Dw : Matrix (Fin 2) (Fin 2) R) 1 1 =
          (Dφw : Matrix (Fin 2) (Fin 2) R) 1 0 * Pmat 0 1 +
            (Dφw : Matrix (Fin 2) (Fin 2) R) 1 1 * Pmat 1 1
        rw [hDw01, hDw11, hDφ10, hDφ11]
        simp [Pmat]
  have hconj : P * Dw * P⁻¹ = Dφw := by
    rw [hPD, mul_inv_cancel_right]
  let Ψ₂ : GL (Fin 2) R →* Rˣ :=
    Units.map (cuntzMatrixMulHom x₀ x₁ y₀ y₁ hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ 2)
  have hΨ_conj : Group.Abelianization.of (Ψ₂ (P * Dw * P⁻¹)) =
      Group.Abelianization.of (Ψ₂ Dφw) :=
    congrArg (fun M ↦ Group.Abelianization.of (Ψ₂ M)) hconj
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at hΨ_conj
  have hΨ_Dw : Ψ₂ Dw = cornerShiftHom x₁ y₁ hy₁x₁ w :=
    unitsMap_cuntzMatrixMulHom_stabilizeGL hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ (by omega) w
  have hΨ_Dφw : Ψ₂ Dφw = cornerShiftHom x₁ y₁ hy₁x₁ (cornerShiftHom x₁ y₁ hy₁x₁ w) :=
    unitsMap_cuntzMatrixMulHom_stabilizeGL hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ (by omega)
      (cornerShiftHom x₁ y₁ hy₁x₁ w)
  rw [hΨ_Dw, hΨ_Dφw, mul_right_comm, mul_inv_cancel, one_mul] at hΨ_conj
  exact hΨ_conj.symm

private theorem of_cornerShiftHom_eq_of {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {x₀ x₁ y₀ y₁ : R}
    (hy₀x₀ : y₀ * x₀ = 1) (hy₁x₁ : y₁ * x₁ = 1) (hy₀x₁ : y₀ * x₁ = 0) (hy₁x₀ : y₁ * x₀ = 0)
    (u : Rˣ) :
    Group.Abelianization.of (cornerShiftHom x₁ y₁ hy₁x₁ u) = Group.Abelianization.of u := by
  obtain ⟨w, hw⟩ := exists_of_eq_of_cornerShiftHom h hy₁x₁ u
  let φbar : Group.Abelianization Rˣ →* Group.Abelianization Rˣ :=
    Group.Abelianization.lift (Group.Abelianization.of.comp (cornerShiftHom x₁ y₁ hy₁x₁))
  have hφ_of : ∀ z : Rˣ, φbar (Group.Abelianization.of z) =
      Group.Abelianization.of (cornerShiftHom x₁ y₁ hy₁x₁ z) := by
    intro z
    simp [φbar]
  rw [← hφ_of u, hw, hφ_of, of_cornerShiftHom_idempotent hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ w]

/-- For every purely infinite simple unital ring `R`, the kernel of the `1 × 1` unit stabilization
`TauCeti.AlgebraicK1.ofUnits R : Rˣ →* TauCeti.AlgebraicK1 R` is `commutator Rˣ`. -/
theorem IsPurelyInfiniteSimple.ker_ofUnits_eq_commutator {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) :
    (TauCeti.AlgebraicK1.ofUnits R).ker = commutator Rˣ := by
  refine le_antisymm ?_ ?_
  · intro u hu
    rw [MonoidHom.mem_ker, TauCeti.AlgebraicK1.ofUnits_apply,
      TauCeti.AlgebraicK1.mk_eq_one_iff] at hu
    obtain ⟨k, h1k, hk_mem⟩ := hu
    obtain ⟨x₀, x₁, y₀, y₁, hy₀x₀, hy₁x₁, hy₀x₁, hy₁x₀⟩ := h.exists_orthogonal_isometries
    let n : ℕ := max k 3
    have hkn : k ≤ n := le_max_left k 3
    have hn3 : 3 ≤ n := le_max_right k 3
    have h1n : 1 ≤ n := le_trans h1k hkn
    have hn_mem : TauCeti.stabilizeGL R h1n (Matrix.GeneralLinearGroup.scalar (Fin 1) u) ∈
        TauCeti.elementarySubgroup (Fin n) R := by
      have hstab : TauCeti.stabilizeGL R hkn
          (TauCeti.stabilizeGL R h1k (Matrix.GeneralLinearGroup.scalar (Fin 1) u)) =
          TauCeti.stabilizeGL R h1n (Matrix.GeneralLinearGroup.scalar (Fin 1) u) :=
        TauCeti.stabilizeGL_stabilizeGL h1k hkn _
      rw [← hstab]
      exact TauCeti.map_stabilizeGL_elementarySubgroup_le hkn ⟨_, hk_mem, rfl⟩
    have hcard : 3 ≤ Fintype.card (Fin n) := by simpa using hn3
    have hcomm_gl : TauCeti.stabilizeGL R h1n (Matrix.GeneralLinearGroup.scalar (Fin 1) u) ∈
        commutator (GL (Fin n) R) :=
      TauCeti.elementarySubgroup_le_commutator hcard hn_mem
    let Ψn : GL (Fin n) R →* Rˣ :=
      Units.map (cuntzMatrixMulHom x₀ x₁ y₀ y₁ hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ n)
    have hmap_comm :
        Ψn (TauCeti.stabilizeGL R h1n (Matrix.GeneralLinearGroup.scalar (Fin 1) u)) ∈
          commutator Rˣ := by
      have hle : commutator (GL (Fin n) R) ≤ (commutator Rˣ).comap Ψn :=
        Subgroup.commutator_le.mpr fun a _ b _ ↦ by
          rw [Subgroup.mem_comap, map_commutatorElement]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hle hcomm_gl
    rw [unitsMap_cuntzMatrixMulHom_stabilizeGL hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ h1n u] at hmap_comm
    rw [← Group.Abelianization.of_eq_one_iff,
      ← of_cornerShiftHom_eq_of h hy₀x₀ hy₁x₁ hy₀x₁ hy₁x₀ u,
      Group.Abelianization.of_eq_one_iff]
    exact hmap_comm
  · refine Subgroup.commutator_le.mpr fun a _ b _ ↦ ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- **Ara–Goodearl–Pardo Theorem (`K₁` isomorphism part).** For every purely infinite simple unital
ring `R`, the canonical homomorphism `Group.Abelianization Rˣ →* TauCeti.AlgebraicK1 R` descending
from `TauCeti.AlgebraicK1.ofUnits R` is bijective. -/
theorem IsPurelyInfiniteSimple.bijective_lift_ofUnits {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) :
    Function.Bijective (Group.Abelianization.lift (TauCeti.AlgebraicK1.ofUnits R)) := by
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro y hy
    obtain ⟨u, h_eq⟩ := QuotientGroup.mk_surjective y
    have h_of : Group.Abelianization.of u = y := h_eq
    rw [← h_of] at hy ⊢
    rw [MonoidHom.mem_ker, Group.Abelianization.lift_apply_of] at hy
    have hu : u ∈ (TauCeti.AlgebraicK1.ofUnits R).ker := hy
    rw [IsPurelyInfiniteSimple.ker_ofUnits_eq_commutator h] at hu
    rw [Subgroup.mem_bot]
    exact Group.Abelianization.of_eq_one_iff.mpr hu
  · intro x
    obtain ⟨u, rfl⟩ := IsPurelyInfiniteSimple.surjective_ofUnits h x
    exact ⟨Group.Abelianization.of u, Group.Abelianization.lift_apply_of _ u⟩

end CuntzMatrixEmbedding

end PaperLib.Ring

end
