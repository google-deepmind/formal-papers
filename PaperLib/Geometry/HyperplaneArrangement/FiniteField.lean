/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.AffineArrangement
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Athanasiadis's Finite-Field Point-Counting Method for Rational Arrangements

Formalization of Athanasiadis's finite-field method (1996) for finite rational affine hyperplane
arrangements in `EuclideanSpace ℝ (Fin n)`:
- **Rational hyperplanes and primitive integer defining equations**: every rational affine
  hyperplane `H` in `ℝⁿ` admits a primitive integer defining equation `(a, b) ∈ (ℤⁿ \ {0}) × ℤ`
  with `gcd(|b|, gcd_i |a_i|) = 1`, unique up to overall sign `±1`.
- **Well-defined mod-`F` reduction**: reducing a primitive integer equation modulo any commutative
  ring `F` yields an invariant subset `modHyperplane F H ⊆ Fin n → F` and arrangement complement
  `modComplement F A`.
- **Athanasiadis's Finite-Field Theorem**: for every finite rational arrangement `A` in `ℝⁿ`,
  there exists a characteristic threshold `P₀ : ℕ` such that `(charPolySet A).eval |F| =
  |modComplement F A|` for every finite field `F` with `P₀ ≤ ringChar F`; in particular, point
  counts over `ZMod p` for all sufficiently large primes `p` uniquely determine `charPolySet A`.
- **Prime-power sharpness**: for `A = {{x₀ = 0}, {x₀ = 2}}` in `ℝ¹`, `charPolySet A = X - 2`,
  whereas over every finite field `F` of characteristic `2` (including `GaloisField 2 r` of
  arbitrarily large cardinality `2 ^ r`), `|modComplement F A| = |F| - 1 ≠ |F| - 2`.

## Main declarations

- `HyperplaneArrangement.intLinearForm`, `HyperplaneArrangement.mkOfIntEq`,
  `HyperplaneArrangement.IsIntDefiningEq`, `HyperplaneArrangement.intEqGcd`,
  `HyperplaneArrangement.IsPrimitiveIntEq`, `HyperplaneArrangement.IsRationalHyperplane`,
  `HyperplaneArrangement.IsRationalArrangement`.
- `HyperplaneArrangement.IsRationalHyperplane.exists_isPrimitiveIntEq`,
  `HyperplaneArrangement.IsPrimitiveIntEq.eq_or_neg`.
- `HyperplaneArrangement.modHyperplane`, `HyperplaneArrangement.modComplement`,
  `HyperplaneArrangement.mem_modHyperplane_of_isPrimitiveIntEq`,
  `HyperplaneArrangement.mem_modHyperplane_of_isIntDefiningEq_of_isUnit`,
  `HyperplaneArrangement.natCard_modComplement_eq_card_filter`.
- `HyperplaneArrangement.exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge`,
  `HyperplaneArrangement.charPolySet_eq_of_forall_prime_ge`.
- `HyperplaneArrangement.twoPointOneArr`,
  `HyperplaneArrangement.isRationalArrangement_twoPointOneArr`,
  `HyperplaneArrangement.charPolySet_twoPointOneArr`,
  `HyperplaneArrangement.natCard_modComplement_twoPointOneArr_of_ringChar_two`,
  `HyperplaneArrangement.natCard_modComplement_twoPointOneArr_of_three_le_ringChar`,
  `HyperplaneArrangement.not_exists_card_threshold_charPolySet_eval`.

## References

* Ningxin Zhang, *Characteristic Polynomials of Deformations of Coxeter Arrangements via levels
  of regions*, arXiv:2411.03756 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped Finset
open Module (finrank)

/-! ### 1. Integer linear forms, rational hyperplanes, and primitive integer equations -/

section RationalHyperplanes
variable {n : ℕ}

/-- Real linear functional `x ↦ ∑ i, (a i : ℝ) * x i` on `EuclideanSpace ℝ (Fin n)` associated to
an integer coefficient vector `a : Fin n → ℤ`. -/
noncomputable def intLinearForm (a : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin n, (a i : ℝ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma intLinearForm_def (a : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    intLinearForm a x = ∑ i : Fin n, (a i : ℝ) * x i := by rfl

@[simp, grind =] theorem intLinearForm_apply (a : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    intLinearForm a x = ∑ i : Fin n, (a i : ℝ) * x i := by rfl

private lemma intLinearForm_single_one (a : Fin n → ℤ) (i : Fin n) :
    intLinearForm a (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = (a i : ℝ) := by
  let v : Fin n → ℝ := Pi.single i 1
  rw [intLinearForm_apply, Finset.sum_eq_single i]
  · change (a i : ℝ) * v i = (a i : ℝ); simp [v]
  · intro j _ hji; change (a j : ℝ) * v j = 0; simp [v, Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem intLinearForm_eq_zero_iff {a : Fin n → ℤ} : intLinearForm a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; ext x; simp⟩
  have hi := LinearMap.congr_fun h (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  rwa [intLinearForm_single_one, LinearMap.zero_apply, Int.cast_eq_zero] at hi

/-- `intLinearForm a` is nonzero if and only if `a ≠ 0`. -/
theorem intLinearForm_ne_zero_iff {a : Fin n → ℤ} : intLinearForm a ≠ 0 ↔ a ≠ 0 :=
  intLinearForm_eq_zero_iff.not

/-- Rational affine hyperplane `{x ∈ ℝⁿ | ∑ i, a i * x i = b}` cut out by a nonzero integer vector
`a : Fin n → ℤ` and integer right-hand side `b : ℤ`. -/
noncomputable def mkOfIntEq {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)) :=
  AffineHyperplane.mkOfDual (intLinearForm_ne_zero_iff.mpr ha) (b : ℝ)

lemma mkOfIntEq_def {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ) :
    mkOfIntEq ha b = AffineHyperplane.mkOfDual (intLinearForm_ne_zero_iff.mpr ha) (b : ℝ) := by
  rfl

@[simp, grind =] theorem mem_mkOfIntEq_iff {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ mkOfIntEq ha b ↔ ∑ i : Fin n, (a i : ℝ) * x i = (b : ℝ) := by
  rw [mkOfIntEq_def, AffineHyperplane.mem_mkOfDual_iff, intLinearForm_apply]

/-- Predicate that `(a, b) ∈ (ℤⁿ \ {0}) × ℤ` is an integer defining equation for `H`, i.e.,
`a ≠ 0` and `H = {x ∈ ℝⁿ | ∑ i, a i * x i = b}`. -/
def IsIntDefiningEq (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))
    (a : Fin n → ℤ) (b : ℤ) : Prop :=
  a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ ∑ i : Fin n, (a i : ℝ) * x i = (b : ℝ)

lemma isIntDefiningEq_def (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))
    (a : Fin n → ℤ) (b : ℤ) :
    IsIntDefiningEq H a b ↔
      a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ ∑ i : Fin n, (a i : ℝ) * x i = (b : ℝ) := by
  rfl

@[simp, grind =] theorem isIntDefiningEq_iff {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℤ} {b : ℤ} :
    IsIntDefiningEq H a b ↔
      a ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ∈ H ↔ ∑ i : Fin n, (a i : ℝ) * x i = (b : ℝ) := by
  rfl

/-- The coefficient vector of an integer defining equation is nonzero. -/
theorem IsIntDefiningEq.ne_zero {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℤ} {b : ℤ} (h : IsIntDefiningEq H a b) : a ≠ 0 := h.1

/-- `mkOfIntEq ha b` has `(a, b)` as an integer defining equation. -/
theorem isIntDefiningEq_mkOfIntEq {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ) :
    IsIntDefiningEq (mkOfIntEq ha b) a b := ⟨ha, fun _ ↦ mem_mkOfIntEq_iff ha b⟩

/-- An integer defining equation `(a, b)` for `H` identifies `H` with `mkOfIntEq h.ne_zero b`. -/
theorem IsIntDefiningEq.eq_mkOfIntEq {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℤ} {b : ℤ} (h : IsIntDefiningEq H a b) : H = mkOfIntEq h.ne_zero b :=
  AffineHyperplane.ext fun x ↦ (h.2 x).trans (mem_mkOfIntEq_iff h.ne_zero b).symm

/-- Greatest common divisor `gcd(|b|, gcd_i |a_i|)` of the coefficients of `(a, b)`. -/
def intEqGcd (a : Fin n → ℤ) (b : ℤ) : ℕ :=
  Nat.gcd b.natAbs (Finset.univ.gcd fun i : Fin n ↦ (a i).natAbs)

lemma intEqGcd_def (a : Fin n → ℤ) (b : ℤ) :
    intEqGcd a b = Nat.gcd b.natAbs (Finset.univ.gcd fun i : Fin n ↦ (a i).natAbs) := by rfl

private lemma exists_apply_ne_zero_of_ne_zero {a : Fin n → ℤ} (ha : a ≠ 0) :
    ∃ i : Fin n, a i ≠ 0 := by
  by_contra h; push Not at h; exact ha (funext h)

/-- When `a ≠ 0`, `intEqGcd a b` is strictly positive. -/
theorem intEqGcd_pos_of_ne_zero {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ) : 0 < intEqGcd a b := by
  obtain ⟨i, hi⟩ := exists_apply_ne_zero_of_ne_zero ha
  refine Nat.pos_of_ne_zero fun h0 ↦ hi ?_
  have hgcd0 : (Finset.univ.gcd fun j : Fin n ↦ (a j).natAbs) = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
  exact Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (hgcd0 ▸ Finset.gcd_dvd (Finset.mem_univ i)))

private lemma intEqGcd_dvd_coeff (a : Fin n → ℤ) (b : ℤ) (i : Fin n) : (intEqGcd a b : ℤ) ∣ a i :=
  Int.ofNat_dvd_left.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ i)))

private lemma intEqGcd_dvd_const (a : Fin n → ℤ) (b : ℤ) : (intEqGcd a b : ℤ) ∣ b :=
  Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)

private lemma intEqGcd_mul_left (k : ℤ) (a : Fin n → ℤ) (b : ℤ) :
    intEqGcd (fun i ↦ k * a i) (k * b) = k.natAbs * intEqGcd a b := by
  rw [intEqGcd_def, intEqGcd_def, Int.natAbs_mul]
  have hfgcd : (Finset.univ.gcd fun i : Fin n ↦ (k * a i).natAbs) =
      k.natAbs * Finset.univ.gcd (fun i : Fin n ↦ (a i).natAbs) := by
    simp_rw [Int.natAbs_mul]; rw [Finset.gcd_mul_left]; simp
  rw [hfgcd, Nat.gcd_mul_left]

/-- Predicate that `(a, b)` is a primitive integer defining equation for `H`, i.e.,
`IsIntDefiningEq H a b` and `intEqGcd a b = 1`. -/
def IsPrimitiveIntEq (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))
    (a : Fin n → ℤ) (b : ℤ) : Prop :=
  IsIntDefiningEq H a b ∧ intEqGcd a b = 1

lemma isPrimitiveIntEq_def (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))
    (a : Fin n → ℤ) (b : ℤ) :
    IsPrimitiveIntEq H a b ↔ IsIntDefiningEq H a b ∧ intEqGcd a b = 1 := by rfl

@[simp, grind =] theorem isPrimitiveIntEq_iff {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℤ} {b : ℤ} :
    IsPrimitiveIntEq H a b ↔ IsIntDefiningEq H a b ∧ intEqGcd a b = 1 := by rfl

/-- Negating `(a, b)` preserves `IsPrimitiveIntEq H`. -/
theorem IsPrimitiveIntEq.neg {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a : Fin n → ℤ} {b : ℤ} (h : IsPrimitiveIntEq H a b) : IsPrimitiveIntEq H (-a) (-b) :=
  ⟨⟨neg_ne_zero.mpr h.1.1, fun x ↦ (h.1.2 x).trans (by simp [neg_mul, Finset.sum_neg_distrib])⟩,
    by simpa [intEqGcd_def] using h.2⟩

private lemma IsIntDefiningEq.exists_primitive_div
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} {a : Fin n → ℤ} {b : ℤ}
    (h : IsIntDefiningEq H a b) :
    ∃ (a' : Fin n → ℤ) (b' : ℤ), IsPrimitiveIntEq H a' b' ∧
      (∀ i : Fin n, a i = (intEqGcd a b : ℤ) * a' i) ∧ b = (intEqGcd a b : ℤ) * b' := by
  let g : ℕ := intEqGcd a b
  have hg_pos : 0 < g := intEqGcd_pos_of_ne_zero h.1 b
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  let a' : Fin n → ℤ := fun i ↦ a i / (g : ℤ)
  let b' : ℤ := b / (g : ℤ)
  have ha_eq : ∀ i : Fin n, a i = (g : ℤ) * a' i := fun i ↦
    (Int.mul_ediv_cancel' (intEqGcd_dvd_coeff a b i)).symm
  have hb_eq : b = (g : ℤ) * b' := (Int.mul_ediv_cancel' (intEqGcd_dvd_const a b)).symm
  have ha'_ne : a' ≠ 0 := fun h0 ↦ h.1 (funext fun i ↦ by simp [ha_eq i, h0])
  have hscale : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ i : Fin n, (a i : ℝ) * x i = (g : ℝ) * ∑ i : Fin n, (a' i : ℝ) * x i := fun x ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (a i : ℝ) = (g : ℝ) * (a' i : ℝ) := by exact_mod_cast ha_eq i
    rw [hi, mul_assoc]
  have hbR : (b : ℝ) = (g : ℝ) * (b' : ℝ) := by exact_mod_cast hb_eq
  have hdef' : IsIntDefiningEq H a' b' := ⟨ha'_ne, fun x ↦ (h.2 x).trans <| by
    rw [hscale x, hbR, mul_eq_mul_left_iff]; exact ⟨fun hx ↦ hx.resolve_right hgR, Or.inl⟩⟩
  have ha_fun : a = fun i ↦ (g : ℤ) * a' i := funext ha_eq
  have hmul : g * intEqGcd a' b' = g * 1 := by
    calc g * intEqGcd a' b' = ((g : ℤ).natAbs) * intEqGcd a' b' := by simp
      _ = intEqGcd (fun i ↦ (g : ℤ) * a' i) ((g : ℤ) * b') :=
          (intEqGcd_mul_left (g : ℤ) a' b').symm
      _ = intEqGcd a b := by rw [← ha_fun, ← hb_eq]
      _ = g * 1 := (mul_one g).symm
  exact ⟨a', b', ⟨hdef', Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩, ha_eq, hb_eq⟩

/-- Predicate that an affine hyperplane `H` in `EuclideanSpace ℝ (Fin n)` admits an integer
defining equation. -/
def IsRationalHyperplane (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (a : Fin n → ℤ) (b : ℤ), IsIntDefiningEq H a b

lemma isRationalHyperplane_def (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :
    IsRationalHyperplane H ↔ ∃ (a : Fin n → ℤ) (b : ℤ), IsIntDefiningEq H a b := by rfl

@[simp, grind =] theorem isRationalHyperplane_iff
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalHyperplane H ↔ ∃ (a : Fin n → ℤ) (b : ℤ), IsIntDefiningEq H a b := by rfl

/-- Every hyperplane constructed by `mkOfIntEq` is rational. -/
theorem isRationalHyperplane_mkOfIntEq {a : Fin n → ℤ} (ha : a ≠ 0) (b : ℤ) :
    IsRationalHyperplane (mkOfIntEq ha b) := ⟨a, b, isIntDefiningEq_mkOfIntEq ha b⟩

/-- Every rational hyperplane in `ℝⁿ` admits a primitive integer defining equation. -/
theorem IsRationalHyperplane.exists_isPrimitiveIntEq
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (h : IsRationalHyperplane H) :
    ∃ (a : Fin n → ℤ) (b : ℤ), IsPrimitiveIntEq H a b := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨a', b', hprim, _, _⟩ := hab.exists_primitive_div
  exact ⟨a', b', hprim⟩

/-- Two primitive integer defining equations of the same hyperplane `H` agree up to a common sign
`±1`. -/
theorem IsPrimitiveIntEq.eq_or_neg {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ : Fin n → ℤ} {b₁ b₂ : ℤ}
    (h₁ : IsPrimitiveIntEq H a₁ b₁) (h₂ : IsPrimitiveIntEq H a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = -a₂ ∧ b₁ = -b₂) := by
  have hEq : mkOfIntEq h₁.1.ne_zero b₁ = mkOfIntEq h₂.1.ne_zero b₂ :=
    h₁.1.eq_mkOfIntEq.symm.trans h₂.1.eq_mkOfIntEq
  rw [mkOfIntEq_def, mkOfIntEq_def, AffineHyperplane.mkOfDual_eq_mkOfDual_iff] at hEq
  obtain ⟨u, hu, hb⟩ := hEq
  have ha_u : ∀ i : Fin n, (a₁ i : ℝ) = (u : ℝ) * (a₂ i : ℝ) := fun i ↦ by
    simpa [intLinearForm_single_one] using
      LinearMap.congr_fun hu (WithLp.toLp 2 (Pi.single i (1 : ℝ)))
  obtain ⟨i₀, hi₀⟩ := exists_apply_ne_zero_of_ne_zero h₂.1.1
  have hcross_a : ∀ i : Fin n, a₂ i₀ * a₁ i = a₁ i₀ * a₂ i := fun i ↦ Int.cast_injective
    (by push_cast; rw [ha_u i, ha_u i₀]; ring : ((a₂ i₀ * a₁ i : ℤ) : ℝ) = ((a₁ i₀ * a₂ i : ℤ) : ℝ))
  have hcross_b : a₂ i₀ * b₁ = a₁ i₀ * b₂ := Int.cast_injective
    (by push_cast; rw [hb, ha_u i₀]; ring : ((a₂ i₀ * b₁ : ℤ) : ℝ) = ((a₁ i₀ * b₂ : ℤ) : ℝ))
  have hnatAbs : (a₁ i₀).natAbs = (a₂ i₀).natAbs := by
    have hgcd := congrArg₂ intEqGcd (funext hcross_a) hcross_b
    rw [intEqGcd_mul_left, intEqGcd_mul_left, h₁.2, h₂.2, mul_one, mul_one] at hgcd
    exact hgcd.symm
  rcases Int.natAbs_eq_natAbs_iff.mp hnatAbs with hpos | hneg
  · exact Or.inl ⟨funext fun i ↦ mul_left_cancel₀ hi₀ (by rw [hcross_a i, hpos]),
      mul_left_cancel₀ hi₀ (by rw [hcross_b, hpos])⟩
  · exact Or.inr ⟨funext fun i ↦ mul_left_cancel₀ hi₀ (by rw [hcross_a i, hneg]; simp [mul_neg]),
      mul_left_cancel₀ hi₀ (by rw [hcross_b, hneg]; ring)⟩

/-- Predicate that every hyperplane in a finite arrangement `A` in `EuclideanSpace ℝ (Fin n)` is
rational. -/
def IsRationalArrangement (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ H ∈ A, IsRationalHyperplane H

lemma isRationalArrangement_def (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    IsRationalArrangement A ↔ ∀ H ∈ A, IsRationalHyperplane H := by rfl

@[simp, grind =] theorem isRationalArrangement_iff
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsRationalArrangement A ↔ ∀ H ∈ A, IsRationalHyperplane H := by rfl

/-- The empty arrangement in `EuclideanSpace ℝ (Fin n)` is vacuously rational. -/
theorem isRationalArrangement_empty :
    IsRationalArrangement (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :=
  fun _ h ↦ (Finset.notMem_empty _ h).elim

/-- A singleton arrangement `{H}` is rational if and only if `H` is rational. -/
theorem isRationalArrangement_singleton
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    IsRationalArrangement ({H} : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) ↔
      IsRationalHyperplane H := by simp [isRationalArrangement_def]

/-- Inserting `H` into `A` yields a rational arrangement iff `H` and `A` are both rational. -/
theorem isRationalArrangement_insert
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} :
    IsRationalArrangement (insert H A) ↔ IsRationalHyperplane H ∧ IsRationalArrangement A := by
  simp [isRationalArrangement_def]

/-- Rationality of arrangements is inherited by sub-arrangements. -/
theorem IsRationalArrangement.mono
    {A B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} (hAB : A ⊆ B)
    (hB : IsRationalArrangement B) : IsRationalArrangement A :=
  fun H hH ↦ hB H (hAB hH)

/-- Erasing a hyperplane preserves `IsRationalArrangement`. -/
theorem IsRationalArrangement.erase
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsRationalArrangement A) (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :
    IsRationalArrangement (A.erase H) :=
  hA.mono (Finset.erase_subset H A)

end RationalHyperplanes

/-! ### 2. Well-defined mod-`F` reduction of rational hyperplanes and complements -/

section ModReduction
variable (F : Type*) [CommRing F] {n : ℕ}

/-- Reduction `H_F ⊆ Fⁿ` of a rational affine hyperplane `H` in `ℝⁿ` over any commutative ring `F`
via a primitive integer defining equation (and `∅` if `H` is not rational). -/
noncomputable def modHyperplane
    (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) : Set (Fin n → F) := by
  classical
  exact if h : IsRationalHyperplane H then
    let p := h.exists_isPrimitiveIntEq
    {x : Fin n → F |
      ∑ i : Fin n, ((Classical.choose p i : ℤ) : F) * x i =
        ((Classical.choose (Classical.choose_spec p) : ℤ) : F)}
  else ∅

/-- If `H` is not rational, `modHyperplane F H` is empty. -/
theorem modHyperplane_eq_empty_of_not_isRationalHyperplane
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} (h : ¬ IsRationalHyperplane H) :
    modHyperplane F H = ∅ := by
  rw [modHyperplane, dite_eq_right_of_eq_false (eq_false h)]

/-- Membership in `modHyperplane F H` is computed by any primitive integer defining equation
`(a, b)` of `H`, independently of the sign choice `±(a, b)`. -/
theorem mem_modHyperplane_of_isPrimitiveIntEq
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} {a : Fin n → ℤ} {b : ℤ}
    (h : IsPrimitiveIntEq H a b) {x : Fin n → F} :
    x ∈ modHyperplane F H ↔ ∑ i : Fin n, (a i : F) * x i = (b : F) := by
  have hrat : IsRationalHyperplane H := ⟨a, b, h.1⟩
  let p := hrat.exists_isPrimitiveIntEq
  let a₀ : Fin n → ℤ := Classical.choose p
  let b₀ : ℤ := Classical.choose (Classical.choose_spec p)
  have h₀ : IsPrimitiveIntEq H a₀ b₀ := Classical.choose_spec (Classical.choose_spec p)
  have hmem : x ∈ modHyperplane F H ↔ ∑ i : Fin n, (a₀ i : F) * x i = (b₀ : F) := by
    rw [modHyperplane, dite_eq_left_of_eq_true (eq_true hrat)]; rfl
  rw [hmem]
  rcases h₀.eq_or_neg h with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
  · rw [ha0, hb0]
  · rw [ha0, hb0]; simp [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_inj]

/-- Whenever `(a, b)` is an integer defining equation for `H` whose coefficient gcd `intEqGcd a b`
is invertible in `F`, `(a, b)` directly cuts out `modHyperplane F H`. -/
theorem mem_modHyperplane_of_isIntDefiningEq_of_isUnit
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} {a : Fin n → ℤ} {b : ℤ}
    (h : IsIntDefiningEq H a b) (hu : IsUnit ((intEqGcd a b : ℕ) : F)) {x : Fin n → F} :
    x ∈ modHyperplane F H ↔ ∑ i : Fin n, (a i : F) * x i = (b : F) := by
  obtain ⟨a', b', hprim, ha_eq, hb_eq⟩ := h.exists_primitive_div
  rw [mem_modHyperplane_of_isPrimitiveIntEq F hprim]
  have hsum : ∑ i : Fin n, (a i : F) * x i =
      ((intEqGcd a b : ℕ) : F) * ∑ i : Fin n, (a' i : F) * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_eq i, Int.cast_mul, Int.cast_natCast, mul_assoc]
  have hrhs : (b : F) = ((intEqGcd a b : ℕ) : F) * (b' : F) := by
    conv_lhs => rw [hb_eq]
    rw [Int.cast_mul, Int.cast_natCast]
  rw [hsum, hrhs, hu.mul_right_inj]

/-- Mod-`F` arrangement complement `Fⁿ \ ⋃_{H ∈ A} H_F` of a finite arrangement `A` in `ℝⁿ`. -/
noncomputable def modComplement
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) : Set (Fin n → F) :=
  {x : Fin n → F | ∀ H ∈ A, x ∉ modHyperplane F H}

lemma modComplement_def (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    modComplement F A = {x : Fin n → F | ∀ H ∈ A, x ∉ modHyperplane F H} := by rfl

@[simp, grind =] theorem mem_modComplement_iff
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))} {x : Fin n → F} :
    x ∈ modComplement F A ↔ ∀ H ∈ A, x ∉ modHyperplane F H := by rfl

@[simp] theorem modComplement_empty :
    modComplement F (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) = Set.univ := by
  ext x; simp

@[simp] theorem modComplement_insert
    [DecidableEq (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))]
    (H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    modComplement F (insert H A) = modComplement F A \ modHyperplane F H := by
  ext x; simp only [mem_modComplement_iff, Finset.forall_mem_insert, Set.mem_sdiff, and_comm]

/-- Over any finite commutative ring `F`, `Nat.card ↥(modComplement F A)` equals the cardinality
of `Finset.univ.filter (· ∈ modComplement F A)`. -/
theorem natCard_modComplement_eq_card_filter [Fintype F]
    (A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))))
    [DecidablePred (· ∈ modComplement F A)] :
    Nat.card ↥(modComplement F A) =
      (Finset.univ.filter (fun x : Fin n → F ↦ x ∈ modComplement F A)).card := by
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _

end ModReduction

/-! ### 3. Coordinate elimination and Athanasiadis's Finite-Field Theorem -/

section FiniteFieldTheorem

private lemma isEmpty_affineHyperplane_zero :
    IsEmpty (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 0))) where
  false H := H.direction_ne_top (Submodule.eq_top_iff'.mpr fun x ↦
    Subsingleton.elim (0 : EuclideanSpace ℝ (Fin 0)) x ▸ H.direction.zero_mem)

private lemma charPolySet_eval_empty {n : ℕ} (F : Type*) [Field F] [Fintype F] :
    (charPolySet (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))))).eval
        (Fintype.card F : ℤ) =
      (Nat.card ↥(modComplement F
        (∅ : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))))) : ℤ) := by
  rw [charPolySet_empty, finrank_euclideanSpace_fin, Polynomial.eval_pow, Polynomial.eval_X,
    modComplement_empty, Nat.card_congr (Equiv.Set.univ (Fin n → F)), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

private lemma intCast_ne_zero_of_natAbs_lt_ringChar {F : Type*} [Field F] {z : ℤ}
    (hz : z ≠ 0) (hch : z.natAbs < ringChar F) : (z : F) ≠ 0 := by
  have hnat : ((z.natAbs : ℕ) : F) ≠ 0 := fun h0 ↦
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) hch
      ((CharP.cast_eq_zero_iff F (ringChar F) z.natAbs).mp h0)
  rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with h | h
  · rw [h, Int.cast_natCast]; exact hnat
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_ne_zero]; exact hnat

private lemma natCast_isUnit_of_pos_of_lt_ringChar {F : Type*} [Field F] {m : ℕ}
    (hm : 0 < m) (hch : m < ringChar F) : IsUnit ((m : ℕ) : F) :=
  isUnit_iff_ne_zero.mpr fun h0 ↦
    Nat.not_dvd_of_pos_of_lt hm hch ((CharP.cast_eq_zero_iff F (ringChar F) m).mp h0)

private def elimCoeff {n : ℕ} (a : Fin (n + 1) → ℤ) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℤ) : Fin n → ℤ :=
  fun j ↦ a k * c (k.succAbove j) - c k * a (k.succAbove j)

private def elimConst {n : ℕ} (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℤ) (d : ℤ) : ℤ :=
  a k * d - c k * b

private lemma mul_sum_sub_eq_elim {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1))
    (c : Fin (n + 1) → ℤ) (d : ℤ) (x : Fin (n + 1) → R)
    (hx : ∑ i : Fin (n + 1), (a i : R) * x i = (b : R)) :
    (a k : R) * ((∑ i : Fin (n + 1), (c i : R) * x i) - (d : R)) =
      (∑ j : Fin n, (elimCoeff a k c j : R) * x (k.succAbove j)) - (elimConst a b k c d : R) := by
  have hx0 : (c k : R) * ((∑ i : Fin (n + 1), (a i : R) * x i) - (b : R)) = 0 := by
    rw [hx, sub_self, mul_zero]
  have hsums : (a k : R) * (∑ i : Fin (n + 1), (c i : R) * x i) -
      (c k : R) * (∑ i : Fin (n + 1), (a i : R) * x i) =
      ∑ i : Fin (n + 1), ((a k : R) * (c i : R) - (c k : R) * (a i : R)) * x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc (a k : R) * ((∑ i : Fin (n + 1), (c i : R) * x i) - (d : R))
      = (a k : R) * ((∑ i : Fin (n + 1), (c i : R) * x i) - (d : R)) -
          (c k : R) * ((∑ i : Fin (n + 1), (a i : R) * x i) - (b : R)) := by rw [hx0, sub_zero]
    _ = ((a k : R) * (∑ i : Fin (n + 1), (c i : R) * x i) -
          (c k : R) * (∑ i : Fin (n + 1), (a i : R) * x i)) -
          ((a k : R) * (d : R) - (c k : R) * (b : R)) := by ring
    _ = (∑ i : Fin (n + 1), ((a k : R) * (c i : R) - (c k : R) * (a i : R)) * x i) -
          ((a k : R) * (d : R) - (c k : R) * (b : R)) := by rw [hsums]
    _ = (∑ j : Fin n, (elimCoeff a k c j : R) * x (k.succAbove j)) -
          (elimConst a b k c d : R) := by
        rw [Fin.sum_univ_succAbove _ k, mul_comm (c k : R) (a k : R), sub_self, zero_mul, zero_add]
        simp only [elimCoeff, elimConst, Int.cast_sub, Int.cast_mul]

private lemma sum_eq_iff_elim_of_isUnit {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1)) (hak : IsUnit ((a k : ℤ) : R))
    (c : Fin (n + 1) → ℤ) (d : ℤ) (x : Fin (n + 1) → R)
    (hx : ∑ i : Fin (n + 1), (a i : R) * x i = (b : R)) :
    (∑ i : Fin (n + 1), (c i : R) * x i = (d : R)) ↔
      (∑ j : Fin n, (elimCoeff a k c j : R) * x (k.succAbove j) = (elimConst a b k c d : R)) := by
  rw [← sub_eq_zero, ← hak.mul_right_eq_zero, mul_sum_sub_eq_elim a b k c d x hx, sub_eq_zero]

private noncomputable def liftCoord {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1)) (y : Fin n → K) : Fin (n + 1) → K :=
  k.insertNth (((b : K) - ∑ j : Fin n, (a (k.succAbove j) : K) * y j) / (a k : K)) y

private lemma sum_liftCoord_eq {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1)) (hak : (a k : K) ≠ 0) (y : Fin n → K) :
    ∑ i : Fin (n + 1), (a i : K) * liftCoord a b k y i = (b : K) := by
  rw [Fin.sum_univ_succAbove _ k]
  simp only [liftCoord, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mul_div_cancel₀ _ hak, sub_add_cancel]

private lemma liftCoord_removeNth_eq {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n + 1) → ℤ) (b : ℤ) (k : Fin (n + 1)) (hak : (a k : K) ≠ 0)
    (x : Fin (n + 1) → K) (hx : ∑ i : Fin (n + 1), (a i : K) * x i = (b : K)) :
    liftCoord a b k (fun j ↦ x (k.succAbove j)) = x := by
  rw [liftCoord, Fin.insertNth_eq_iff]; refine ⟨?_, rfl⟩
  rw [div_eq_iff hak]; rw [Fin.sum_univ_succAbove _ k] at hx
  exact (eq_sub_iff_add_eq.mpr hx).symm.trans (mul_comm _ _)

private noncomputable def coordOmitAffineEquiv {n : ℕ}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : Fin (n + 1) → ℤ} {b : ℤ} (hH₀ : IsIntDefiningEq H₀ a b)
    (k : Fin (n + 1)) (hak : a k ≠ 0) : ↥H₀ ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) := by
  have hakR : (a k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hak
  have hdir_mem : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
      v ∈ H₀.direction ↔ ∑ i : Fin (n + 1), (a i : ℝ) * v i = 0 := fun v ↦ by
    rw [hH₀.eq_mkOfIntEq, mkOfIntEq_def, AffineHyperplane.direction_mkOfDual, LinearMap.mem_ker,
      intLinearForm_apply]
  refine
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin n ↦ x.val (k.succAbove j))
      invFun := fun y ↦ ⟨WithLp.toLp 2 (liftCoord a b k (fun j ↦ y j)),
        (hH₀.2 _).mpr (sum_liftCoord_eq a b k hakR (fun j ↦ y j))⟩
      left_inv := fun x ↦ Subtype.ext <| PiLp.ext fun i ↦
        congrFun (liftCoord_removeNth_eq a b k hakR (fun j ↦ x.val j)
            ((hH₀.2 x.val).mp x.property)) i
      right_inv := fun y ↦ PiLp.ext fun j ↦ by simp [liftCoord]
      linear :=
        { toFun := fun v ↦ WithLp.toLp 2 (fun j : Fin n ↦ v.val (k.succAbove j))
          invFun := fun w ↦ ⟨WithLp.toLp 2 (liftCoord a 0 k (fun j ↦ w j)),
            (hdir_mem _).mpr (by simpa using sum_liftCoord_eq a 0 k hakR (fun j ↦ w j))⟩
          map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
          map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
          left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun i ↦ congrFun
            (liftCoord_removeNth_eq a 0 k hakR (fun j ↦ v.val j)
              (by simpa using (hdir_mem v.val).mp v.property)) i
          right_inv := fun w ↦ PiLp.ext fun j ↦ by simp [liftCoord] }
      map_vadd' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }

private noncomputable def modCoordOmitEquiv {F : Type*} [Field F] {n : ℕ}
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : Fin (n + 1) → ℤ} {b : ℤ} (hH₀ : IsPrimitiveIntEq H₀ a b)
    (k : Fin (n + 1)) (hakF : (a k : F) ≠ 0) : ↥(modHyperplane F H₀) ≃ (Fin n → F) where
  toFun x j := x.val (k.succAbove j)
  invFun y := ⟨liftCoord a b k y, (mem_modHyperplane_of_isPrimitiveIntEq F hH₀).mpr
    (sum_liftCoord_eq a b k hakF y)⟩
  left_inv x := Subtype.ext <| liftCoord_removeNth_eq a b k hakF x.val
    ((mem_modHyperplane_of_isPrimitiveIntEq F hH₀).mp x.property)
  right_inv y := funext fun j ↦ by simp [liftCoord]

private lemma elimConst_ne_zero_and_inter_empty_of_elimCoeff_eq_zero {n : ℕ}
    {H₀ H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a c : Fin (n + 1) → ℤ} {b d : ℤ}
    (hH₀ : IsIntDefiningEq H₀ a b) (hH : IsIntDefiningEq H c d) (hne : H ≠ H₀)
    {k : Fin (n + 1)} (hak : a k ≠ 0) (hc' : elimCoeff a k c = 0) :
    elimConst a b k c d ≠ 0 ∧
      ¬ ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ (H : Set _)).Nonempty := by
  have hakR : (a k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hak
  have hrel : ∀ i : Fin (n + 1), a k * c i = c k * a i :=
    (Fin.forall_iff_succAbove k).mpr ⟨mul_comm _ _, fun j ↦ sub_eq_zero.mp (congrFun hc' j)⟩
  have hd'_ne : elimConst a b k c d ≠ 0 := fun hd0 ↦ hne <| by
    have hd_rel : a k * d = c k * b := sub_eq_zero.mp hd0
    have hck_ne : c k ≠ 0 := fun hck0 ↦ hH.ne_zero <| funext fun i ↦
      mul_left_cancel₀ hak (by rw [hrel i, hck0, zero_mul, Pi.zero_apply, mul_zero])
    have hu_ne : (c k : ℝ) / (a k : ℝ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hck_ne) hakR
    rw [hH.eq_mkOfIntEq, hH₀.eq_mkOfIntEq, mkOfIntEq_def, mkOfIntEq_def,
      AffineHyperplane.mkOfDual_eq_mkOfDual_iff]
    refine ⟨Units.mk0 _ hu_ne, LinearMap.ext fun x ↦ ?_, ?_⟩
    · simp only [Units.val_mk0, LinearMap.smul_apply, smul_eq_mul, intLinearForm_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiR : (a k : ℝ) * (c i : ℝ) = (c k : ℝ) * (a i : ℝ) := by exact_mod_cast hrel i
      have hci : (c i : ℝ) = (c k : ℝ) / (a k : ℝ) * (a i : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hakR, mul_comm, hiR]
      rw [hci, mul_assoc]
    · simp only [Units.val_mk0]
      have hdR : (a k : ℝ) * (d : ℝ) = (c k : ℝ) * (b : ℝ) := by exact_mod_cast hd_rel
      rw [div_mul_eq_mul_div, eq_div_iff hakR, mul_comm, hdR]
  refine ⟨hd'_ne, fun ⟨x, hx₀, hx⟩ ↦ ?_⟩
  have helim := (sum_eq_iff_elim_of_isUnit a b k (isUnit_iff_ne_zero.mpr hakR) c d (fun i ↦ x i)
    ((hH₀.2 x).mp hx₀)).mp ((hH.2 x).mp hx)
  simp only [hc', Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero] at helim
  exact hd'_ne (Int.cast_eq_zero.mp helim.symm)

private lemma inter_nonempty_and_isIntDefiningEq_of_elimCoeff_ne_zero {n : ℕ}
    {H₀ H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a c : Fin (n + 1) → ℤ} {b d : ℤ}
    (hH₀ : IsIntDefiningEq H₀ a b) (hH : IsIntDefiningEq H c d) (hne : H ≠ H₀)
    {k : Fin (n + 1)} (hak : a k ≠ 0) (hc' : elimCoeff a k c ≠ 0) :
    ∃ hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ (H : Set _)).Nonempty,
      IsIntDefiningEq
        ((restrictHyperplane hne hinter).map (coordOmitAffineEquiv hH₀ k hak))
        (elimCoeff a k c) (elimConst a b k c d) := by
  let e := coordOmitAffineEquiv hH₀ k hak
  have hakR : (a k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hak
  have hsymm_mem : ∀ y : EuclideanSpace ℝ (Fin n),
      (e.symm y : EuclideanSpace ℝ (Fin (n + 1))) ∈ H ↔
        ∑ j : Fin n, (elimCoeff a k c j : ℝ) * y j = (elimConst a b k c d : ℝ) := fun y ↦ by
    have hy₀ : ∑ i : Fin (n + 1), (a i : ℝ) * (e.symm y).val i = (b : ℝ) :=
      (hH₀.2 (e.symm y).val).mp (e.symm y).property
    have hproj : ∀ j : Fin n, (e.symm y).val (k.succAbove j) = y j := fun j ↦ by
      change (e (e.symm y)) j = y j; rw [e.apply_symm_apply]
    rw [hH.2, sum_eq_iff_elim_of_isUnit a b k (isUnit_iff_ne_zero.mpr hakR) c d
      (fun i ↦ (e.symm y).val i) hy₀]
    simp_rw [hproj]
  obtain ⟨y₀, hy₀⟩ := (mkOfIntEq hc' (elimConst a b k c d)).nonempty_set
  rw [SetLike.mem_coe, mem_mkOfIntEq_iff] at hy₀
  have hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ (H : Set _)).Nonempty :=
    ⟨(e.symm y₀).val, (e.symm y₀).property, (hsymm_mem y₀).mpr hy₀⟩
  refine ⟨hinter, hc', fun y ↦ ?_⟩
  rw [AffineHyperplane.mem_map_iff, mem_restrictHyperplane_iff, hsymm_mem]

private lemma isRationalArrangement_restrictAlong_coordOmit {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hA : IsRationalArrangement A)
    {H₀ : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : Fin (n + 1) → ℤ} {b : ℤ} (hH₀ : IsIntDefiningEq H₀ a b)
    (k : Fin (n + 1)) (hak : a k ≠ 0) :
    IsRationalArrangement (restrictAlong A H₀ (coordOmitAffineEquiv hH₀ k hak)) := by
  let e := coordOmitAffineEquiv hH₀ k hak
  intro K' hK'
  rw [mem_restrictAlong_iff, mem_restrictAffine_iff] at hK'
  obtain ⟨H, hHA, hne, hinter, hEq⟩ := hK'
  have hK'Eq : (restrictHyperplane hne hinter).map e = K' :=
    (congrArg (AffineHyperplane.map e) hEq).trans
      (by rw [← AffineHyperplane.map_symm]; exact (AffineHyperplane.map e).apply_symm_apply K')
  obtain ⟨c, d, hH⟩ := hA H hHA
  by_cases hc' : elimCoeff a k c = 0
  · exact ((elimConst_ne_zero_and_inter_empty_of_elimCoeff_eq_zero hH₀ hH hne hak hc').2
      hinter).elim
  · obtain ⟨_, hdef⟩ :=
      inter_nonempty_and_isIntDefiningEq_of_elimCoeff_ne_zero hH₀ hH hne hak hc'
    exact hK'Eq ▸ ⟨elimCoeff a k c, elimConst a b k c d, hdef⟩

/-- Pairwise mod-`F` elimination compatibility for `H ≠ H₀` on `modHyperplane F H₀`. -/
private lemma mem_modHyperplane_iff_restrict_of_lt_ringChar {F : Type*} [Field F] {n : ℕ}
    {H₀ H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {a c : Fin (n + 1) → ℤ} {b d : ℤ}
    (hH₀ : IsPrimitiveIntEq H₀ a b) (hH : IsPrimitiveIntEq H c d) (hne : H ≠ H₀)
    {k : Fin (n + 1)} (hak : a k ≠ 0) (hakF : (a k : F) ≠ 0)
    (hpair : max (elimConst a b k c d).natAbs
      (intEqGcd (elimCoeff a k c) (elimConst a b k c d)) < ringChar F)
    (x : ↥(modHyperplane F H₀)) :
    x.val ∈ modHyperplane F H ↔
      ∃ hinter : ((H₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ (H : Set _)).Nonempty,
        modCoordOmitEquiv hH₀ k hakF x ∈ modHyperplane F
          ((restrictHyperplane hne hinter).map (coordOmitAffineEquiv hH₀.1 k hak)) := by
  have hx₀ : ∑ i : Fin (n + 1), (a i : F) * x.val i = (b : F) :=
    (mem_modHyperplane_of_isPrimitiveIntEq F hH₀).mp x.property
  rw [mem_modHyperplane_of_isPrimitiveIntEq F hH,
    sum_eq_iff_elim_of_isUnit a b k (isUnit_iff_ne_zero.mpr hakF) c d x.val hx₀]
  by_cases hc' : elimCoeff a k c = 0
  · obtain ⟨hd'_ne, hno_inter⟩ :=
      elimConst_ne_zero_and_inter_empty_of_elimCoeff_eq_zero hH₀.1 hH.1 hne hak hc'
    have hd'F : (elimConst a b k c d : F) ≠ 0 :=
      intCast_ne_zero_of_natAbs_lt_ringChar hd'_ne (lt_of_le_of_lt (le_max_left _ _) hpair)
    simp only [hc', Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero]
    exact ⟨fun h0 ↦ (hd'F h0.symm).elim, fun ⟨hinter, _⟩ ↦ (hno_inter hinter).elim⟩
  · obtain ⟨hinter, hdef⟩ :=
      inter_nonempty_and_isIntDefiningEq_of_elimCoeff_ne_zero hH₀.1 hH.1 hne hak hc'
    have hu_gcd : IsUnit ((intEqGcd (elimCoeff a k c) (elimConst a b k c d) : ℕ) : F) :=
      natCast_isUnit_of_pos_of_lt_ringChar (intEqGcd_pos_of_ne_zero hc' _)
        (lt_of_le_of_lt (le_max_right _ _) hpair)
    exact ⟨fun helim ↦ ⟨hinter,
        (mem_modHyperplane_of_isIntDefiningEq_of_isUnit F hdef hu_gcd).mpr helim⟩,
      fun ⟨_, hmem⟩ ↦ (mem_modHyperplane_of_isIntDefiningEq_of_isUnit F hdef hu_gcd).mp hmem⟩

/-- **Athanasiadis's Finite-Field Point-Counting Theorem**: for every finite rational affine
hyperplane arrangement `A` in `EuclideanSpace ℝ (Fin n)`, there exists a characteristic threshold
`P₀ : ℕ` such that for every finite field `F` with `P₀ ≤ ringChar F`, evaluating `charPolySet A`
at `|F|` counts the complement `modComplement F A` in `Fin n → F`. -/
theorem exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge.{u} {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsRationalArrangement A) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F], P₀ ≤ ringChar F →
      (charPolySet A).eval (Fintype.card F : ℤ) =
        (Nat.card ↥(modComplement F A) : ℤ) := by
  induction n with
  | zero =>
    have hEmpty : A = ∅ := @Finset.eq_empty_of_isEmpty _ isEmpty_affineHyperplane_zero A
    subst hEmpty; exact ⟨0, fun F _ _ _ ↦ charPolySet_eval_empty F⟩
  | succ n ih_dim =>
    classical
    induction A using Finset.induction with
    | empty => exact ⟨0, fun F _ _ _ ↦ charPolySet_eval_empty F⟩
    | insert H₀ A' hH₀_notMem ih_card =>
      obtain ⟨hH₀_rat, hA'_rat⟩ := isRationalArrangement_insert.mp hA
      obtain ⟨a, b, hH₀⟩ := hH₀_rat.exists_isPrimitiveIntEq
      obtain ⟨k, hak⟩ := exists_apply_ne_zero_of_ne_zero hH₀.1.1
      let e := coordOmitAffineEquiv hH₀.1 k hak
      let R := restrictAlong (insert H₀ A') H₀ e
      obtain ⟨P₁, hP₁⟩ := ih_card hA'_rat
      obtain ⟨P₂, hP₂⟩ := ih_dim (isRationalArrangement_restrictAlong_coordOmit hA hH₀.1 k hak)
      let primC : ∀ H ∈ A', Fin (n + 1) → ℤ := fun H hH ↦
        Classical.choose (hA'_rat H hH).exists_isPrimitiveIntEq
      let primD : ∀ H ∈ A', ℤ := fun H hH ↦
        Classical.choose (Classical.choose_spec (hA'_rat H hH).exists_isPrimitiveIntEq)
      have hprimCD : ∀ H (hH : H ∈ A'), IsPrimitiveIntEq H (primC H hH) (primD H hH) :=
        fun H hH ↦ Classical.choose_spec
          (Classical.choose_spec (hA'_rat H hH).exists_isPrimitiveIntEq)
      let pairBound : ↥A' → ℕ := fun H ↦
        max (elimConst a b k (primC H.val H.property) (primD H.val H.property)).natAbs
          (intEqGcd (elimCoeff a k (primC H.val H.property))
            (elimConst a b k (primC H.val H.property) (primD H.val H.property)))
      let M : ℕ := max (max P₁ P₂) (max (a k).natAbs (A'.attach.sup pairBound) + 1)
      refine ⟨M, fun F _ _ hch ↦ ?_⟩
      have hch₁ : P₁ ≤ ringChar F := le_trans (le_trans (le_max_left P₁ P₂) (le_max_left _ _)) hch
      have hch₂ : P₂ ≤ ringChar F := le_trans (le_trans (le_max_right P₁ P₂) (le_max_left _ _)) hch
      have hlt_bound : max (a k).natAbs (A'.attach.sup pairBound) < ringChar F :=
        Nat.lt_of_succ_le (le_trans (le_max_right _ _) hch)
      have hsup_lt : A'.attach.sup pairBound < ringChar F :=
        lt_of_le_of_lt (le_max_right _ _) hlt_bound
      have hakF : (a k : F) ≠ 0 := intCast_ne_zero_of_natAbs_lt_ringChar hak
        (lt_of_le_of_lt (le_max_left _ _) hlt_bound)
      let eF := modCoordOmitEquiv hH₀ k hakF
      have hslice_iff : ∀ x : ↥(modHyperplane F H₀),
          x.val ∈ modComplement F A' ↔ eF x ∈ modComplement F R := fun x ↦ by
        rw [mem_modComplement_iff, mem_modComplement_iff]
        constructor
        · intro hx K' hK'
          rw [show R = restrictAlong (insert H₀ A') H₀ e from rfl,
            mem_restrictAlong_iff, mem_restrictAffine_iff] at hK'
          obtain ⟨H, hH_ins, hne, hinter, hEq⟩ := hK'
          have hHA' : H ∈ A' := (Finset.mem_insert.mp hH_ins).resolve_left hne
          have hK'Eq : (restrictHyperplane hne hinter).map e = K' :=
            (congrArg (AffineHyperplane.map e) hEq).trans (by
              rw [← AffineHyperplane.map_symm]; exact (AffineHyperplane.map e).apply_symm_apply K')
          have hpair_lt : pairBound ⟨H, hHA'⟩ < ringChar F :=
            lt_of_le_of_lt (Finset.le_sup (f := pairBound) (Finset.mem_attach A' ⟨H, hHA'⟩)) hsup_lt
          have hiff := mem_modHyperplane_iff_restrict_of_lt_ringChar hH₀ (hprimCD H hHA') hne
            hak hakF hpair_lt x
          exact fun hy ↦ hx H hHA' (hiff.mpr ⟨hinter, hK'Eq ▸ hy⟩)
        · intro hy H hHA' hxH
          have hne : H ≠ H₀ := fun hEq ↦ hH₀_notMem (hEq ▸ hHA')
          have hpair_lt : pairBound ⟨H, hHA'⟩ < ringChar F :=
            lt_of_le_of_lt (Finset.le_sup (f := pairBound) (Finset.mem_attach A' ⟨H, hHA'⟩)) hsup_lt
          obtain ⟨hinter, hmem⟩ := (mem_modHyperplane_iff_restrict_of_lt_ringChar hH₀
            (hprimCD H hHA') hne hak hakF hpair_lt x).mp hxH
          refine hy ((restrictHyperplane hne hinter).map e) ?_ hmem
          rw [show R = restrictAlong (insert H₀ A') H₀ e from rfl,
            mem_restrictAlong_iff, mem_restrictAffine_iff]
          exact ⟨H, Finset.mem_insert_of_mem hHA', hne, hinter,
            by simp [← AffineHyperplane.map_symm]⟩
      let sliceEquiv : ↥(modComplement F A' ∩ modHyperplane F H₀) ≃ ↥(modComplement F R) :=
        { toFun := fun z ↦ ⟨eF ⟨z.val, z.property.2⟩,
            (hslice_iff ⟨z.val, z.property.2⟩).mp z.property.1⟩
          invFun := fun y ↦ ⟨(eF.symm y.val).val,
            ⟨(hslice_iff (eF.symm y.val)).mpr (by simp), (eF.symm y.val).property⟩⟩
          left_inv := fun z ↦ Subtype.ext <| by
            change (eF.symm (eF ⟨z.val, z.property.2⟩)).val = z.val; rw [eF.symm_apply_apply]
          right_inv := fun y ↦ Subtype.ext <| eF.apply_symm_apply y.val }
      let splitEquiv :
          (↥(modComplement F A' \ modHyperplane F H₀) ⊕
            ↥(modComplement F A' ∩ modHyperplane F H₀)) ≃ ↥(modComplement F A') :=
        { toFun := Sum.elim (fun z ↦ ⟨z.val, z.property.1⟩) (fun z ↦ ⟨z.val, z.property.1⟩)
          invFun := fun z ↦
            if hz : z.val ∈ modHyperplane F H₀ then Sum.inr ⟨z.val, z.property, hz⟩
            else Sum.inl ⟨z.val, z.property, hz⟩
          left_inv := fun z ↦ by rcases z with z | z <;> simp [z.property.2]
          right_inv := fun z ↦ by by_cases hz : z.val ∈ modHyperplane F H₀ <;> simp [hz] }
      have hcard_slice : Nat.card ↥(modComplement F A' ∩ modHyperplane F H₀) =
          Nat.card ↥(modComplement F R) := Nat.card_congr sliceEquiv
      have hpart : Nat.card ↥(modComplement F (insert H₀ A')) +
          Nat.card ↥(modComplement F A' ∩ modHyperplane F H₀) =
            Nat.card ↥(modComplement F A') := by
        rw [modComplement_insert, ← Nat.card_sum]; exact Nat.card_congr splitEquiv
      have hpoly := charPolySet_eq_sub_restrictAlong (Finset.mem_insert_self H₀ A') e
      rw [Finset.erase_insert hH₀_notMem] at hpoly
      rw [hpoly, Polynomial.eval_sub, hP₁ F hch₁, hP₂ F hch₂, ← hcard_slice]
      omega

/-- **Polynomial Determination via Large Primes**: if a polynomial `P : Polynomial ℤ` agrees with
the `ZMod p` complement counts `|modComplement (ZMod p) A|` for all primes `p ≥ N₀`, then
`charPolySet A = P`. -/
theorem charPolySet_eq_of_forall_prime_ge {n : ℕ}
    {A : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))}
    (hA : IsRationalArrangement A) {P : Polynomial ℤ} {N₀ : ℕ}
    (hP : ∀ (p : ℕ) [Fact p.Prime], N₀ ≤ p →
      (Nat.card ↥(modComplement (ZMod p) A) : ℤ) = P.eval (p : ℤ)) :
    charPolySet A = P := by
  obtain ⟨P₀, hP₀⟩ := exists_charPolySet_eval_eq_natCard_modComplement_of_ringChar_ge.{0} hA
  let M := max N₀ P₀
  let S : Set ℕ := {p : ℕ | p.Prime ∧ M ≤ p}
  have hS_inf : S.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max M (B + 1))
    have hp_le : p ≤ B := hB ⟨hp_prime, le_trans (le_max_left M (B + 1)) hp_ge⟩
    have hB_lt : B + 1 ≤ p := le_trans (le_max_right M (B + 1)) hp_ge
    omega
  refine Polynomial.eq_of_infinite_eval_eq (charPolySet A) P
    ((hS_inf.image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨p, ⟨hp_prime, hpM⟩, rfl⟩
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hch : P₀ ≤ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact le_trans (le_max_right N₀ P₀) hpM
  have heval := hP₀ (ZMod p) hch
  rw [ZMod.card] at heval
  exact heval.trans (hP p (le_trans (le_max_left N₀ P₀) hpM))

end FiniteFieldTheorem

/-! ### 4. Prime-power sharpness counterexample in `EuclideanSpace ℝ (Fin 1)` -/

section PrimePowerSharpness

private def oneVec1 : Fin 1 → ℤ := fun _ ↦ 1

private lemma oneVec1_ne_zero : oneVec1 ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)

private lemma intEqGcd_oneVec1 (b : ℤ) : intEqGcd oneVec1 b = 1 := by
  have hfgcd : (Finset.univ.gcd fun i : Fin 1 ↦ (oneVec1 i).natAbs) = 1 := by simp [oneVec1]
  rw [intEqGcd_def, hfgcd, Nat.gcd_one_right]

/-- Rational hyperplane `{x₀ = 0}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def pointZeroOne : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)) :=
  mkOfIntEq oneVec1_ne_zero 0

/-- Rational hyperplane `{x₀ = 2}` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def pointTwoOne : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1)) :=
  mkOfIntEq oneVec1_ne_zero 2

private lemma isPrimitiveIntEq_pointZeroOne : IsPrimitiveIntEq pointZeroOne oneVec1 0 :=
  ⟨isIntDefiningEq_mkOfIntEq oneVec1_ne_zero 0, intEqGcd_oneVec1 0⟩

private lemma isPrimitiveIntEq_pointTwoOne : IsPrimitiveIntEq pointTwoOne oneVec1 2 :=
  ⟨isIntDefiningEq_mkOfIntEq oneVec1_ne_zero 2, intEqGcd_oneVec1 2⟩

private lemma pointZeroOne_ne_pointTwoOne : pointZeroOne ≠ pointTwoOne := fun h ↦ by
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ pointZeroOne := by simp [pointZeroOne, oneVec1]
  rw [h] at h0; simp [pointTwoOne, oneVec1] at h0

private lemma disjoint_pointZeroOne_pointTwoOne :
    Disjoint (pointZeroOne : Set (EuclideanSpace ℝ (Fin 1)))
      (pointTwoOne : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [Set.disjoint_left]; intro x hx0 hx2
  simp only [SetLike.mem_coe, pointZeroOne, pointTwoOne, mem_mkOfIntEq_iff, oneVec1,
    Fin.sum_univ_one, Int.cast_one, one_mul, Int.cast_zero, Int.cast_ofNat] at hx0 hx2
  linarith

/-- Two-point rational arrangement `{{x₀ = 0}, {x₀ = 2}}` in `EuclideanSpace ℝ (Fin 1)` witnessing
that large prime-power cardinality alone does not suffice when `ringChar F = 2`. -/
noncomputable def twoPointOneArr : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 1))) := by
  classical exact {pointZeroOne, pointTwoOne}

/-- `twoPointOneArr` is a rational affine hyperplane arrangement in `ℝ¹`. -/
theorem isRationalArrangement_twoPointOneArr : IsRationalArrangement twoPointOneArr := by
  classical
  simp only [twoPointOneArr, isRationalArrangement_insert, isRationalArrangement_singleton]
  exact ⟨isRationalHyperplane_mkOfIntEq oneVec1_ne_zero 0,
    isRationalHyperplane_mkOfIntEq oneVec1_ne_zero 2⟩

/-- The characteristic polynomial of `twoPointOneArr` is `X - 2`. -/
theorem charPolySet_twoPointOneArr : charPolySet twoPointOneArr = Polynomial.X - 2 := by
  classical
  have hmem : pointZeroOne ∈ twoPointOneArr := by simp [twoPointOneArr]
  have herase : twoPointOneArr.erase pointZeroOne = {pointTwoOne} := by
    ext H; simp only [twoPointOneArr, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
      fun h ↦ ⟨h ▸ pointZeroOne_ne_pointTwoOne.symm, Or.inr h⟩⟩
  have hrest : restrictAffine twoPointOneArr pointZeroOne = ∅ := by
    ext K'; simp only [mem_restrictAffine_iff, twoPointOneArr, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_exists]
    rintro H ⟨rfl | rfl, hne, ⟨x, hx0, hx2⟩, _⟩
    · exact hne rfl
    · exact Set.disjoint_left.mp disjoint_pointZeroOne_pointTwoOne hx0 hx2
  have hdim : finrank ℝ pointZeroOne.direction = 0 := by
    have h := pointZeroOne.finrank_direction_add_one; rw [finrank_euclideanSpace_fin] at h; omega
  rw [charPolySet_eq_sub hmem, herase, hrest, charPolySet_singleton, charPolySet_empty,
    finrank_euclideanSpace_fin, hdim]
  ring

/-- Over every finite field `F` of characteristic `2`, both `{x₀ = 0}` and `{x₀ = 2}` reduce to
`{0}`, so `|modComplement F twoPointOneArr| = |F| - 1 ≠ |F| - 2 =
(charPolySet twoPointOneArr)(|F|)`. -/
theorem natCard_modComplement_twoPointOneArr_of_ringChar_two {F : Type*} [Field F] [Fintype F]
    (hch : ringChar F = 2) :
    (Nat.card ↥(modComplement F twoPointOneArr) : ℤ) = (Fintype.card F : ℤ) - 1 ∧
      (charPolySet twoPointOneArr).eval (Fintype.card F : ℤ) ≠
        (Nat.card ↥(modComplement F twoPointOneArr) : ℤ) := by
  classical
  have h2F : ((2 : ℤ) : F) = 0 := by
    have hnat : ((2 : ℕ) : F) = 0 := by rw [CharP.cast_eq_zero_iff F (ringChar F) 2, hch]
    exact_mod_cast hnat
  have hmem_iff : ∀ x : Fin 1 → F, x ∈ modComplement F twoPointOneArr ↔ x 0 ≠ 0 := fun x ↦ by
    rw [mem_modComplement_iff]
    simp only [twoPointOneArr, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_modHyperplane_of_isPrimitiveIntEq F isPrimitiveIntEq_pointZeroOne,
      mem_modHyperplane_of_isPrimitiveIntEq F isPrimitiveIntEq_pointTwoOne, oneVec1,
      Fin.sum_univ_one, Int.cast_one, one_mul, Int.cast_zero, h2F, and_self]
  let S : Finset F := Finset.univ.erase 0
  let e : ↥(modComplement F twoPointOneArr) ≃ ↥S :=
    { toFun := fun x ↦ ⟨x.val 0, Finset.mem_erase.mpr ⟨(hmem_iff x.val).mp x.property,
        Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.val, (hmem_iff _).mpr (Finset.mem_erase.mp y.property).1⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ congrArg x.val (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  have hcard : Nat.card ↥(modComplement F twoPointOneArr) = Fintype.card F - 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcardZ : (Nat.card ↥(modComplement F twoPointOneArr) : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [hcard]; omega
  refine ⟨hcardZ, ?_⟩
  rw [charPolySet_twoPointOneArr, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    hcardZ]
  omega

/-- Over every finite field `F` of characteristic `≥ 3`, `{x₀ = 0}` and `{x₀ = 2}` remain distinct
in `F¹`, so `(charPolySet twoPointOneArr).eval |F| = |modComplement F twoPointOneArr| = |F| - 2`. -/
theorem natCard_modComplement_twoPointOneArr_of_three_le_ringChar {F : Type*} [Field F] [Fintype F]
    (hch : 3 ≤ ringChar F) :
    (charPolySet twoPointOneArr).eval (Fintype.card F : ℤ) =
      (Nat.card ↥(modComplement F twoPointOneArr) : ℤ) := by
  classical
  have h2_ne : (2 : F) ≠ 0 := by
    simpa using intCast_ne_zero_of_natAbs_lt_ringChar (F := F) (z := 2) (by decide)
      (by change 2 < ringChar F; omega)
  have hmem_iff : ∀ x : Fin 1 → F,
      x ∈ modComplement F twoPointOneArr ↔ x 0 ≠ 0 ∧ x 0 ≠ 2 := fun x ↦ by
    rw [mem_modComplement_iff]
    simp only [twoPointOneArr, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, mem_modHyperplane_of_isPrimitiveIntEq F isPrimitiveIntEq_pointZeroOne,
      mem_modHyperplane_of_isPrimitiveIntEq F isPrimitiveIntEq_pointTwoOne, oneVec1,
      Fin.sum_univ_one, Int.cast_one, one_mul, Int.cast_zero, Int.cast_ofNat]
  let S : Finset F := Finset.univ \ {0, 2}
  let e : ↥(modComplement F twoPointOneArr) ≃ ↥S :=
    { toFun := fun x ↦ ⟨x.val 0, by have hx := (hmem_iff x.val).mp x.property; simp [S, hx.1, hx.2]⟩
      invFun := fun y ↦ ⟨fun _ ↦ y.val, by
        have hy : y.val ∈ S := y.property
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, not_or] at hy
        exact (hmem_iff _).mpr hy⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ congrArg x.val (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl }
  have hpair_card : ({0, 2} : Finset F).card = 2 := Finset.card_pair h2_ne.symm
  have hScard : S.card = Fintype.card F - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hpair_card]
  have hcard_ge : 2 ≤ Fintype.card F := by
    have hle := Finset.card_le_univ ({0, 2} : Finset F); rwa [hpair_card] at hle
  have hnatCard : Nat.card ↥(modComplement F twoPointOneArr) = Fintype.card F - 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  rw [charPolySet_twoPointOneArr, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_ofNat,
    hnatCard]
  omega

/-- **Failure of Cardinality-Only Thresholds**: there is no cardinality threshold `Q₀ : ℕ` such
that `Q₀ ≤ |F|` implies `(charPolySet twoPointOneArr).eval |F| = |modComplement F twoPointOneArr|`
for all finite fields `F`. -/
theorem not_exists_card_threshold_charPolySet_eval :
    ¬ ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F →
      (charPolySet twoPointOneArr).eval (Fintype.card F : ℤ) =
        (Nat.card ↥(modComplement F twoPointOneArr) : ℤ) := by
  rintro ⟨Q₀, hQ₀⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (Q₀ + 1)
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ (Q₀ + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (Q₀ + 1) (Nat.succ_ne_zero Q₀)
  have hge : Q₀ ≤ Fintype.card F := by
    rw [hcard]; exact le_of_lt (lt_trans (Nat.lt_succ_self Q₀) (Nat.lt_two_pow_self))
  exact (natCard_modComplement_twoPointOneArr_of_ringChar_two (F := F) (ringChar.eq F 2)).2
    (hQ₀ F hge)

end PrimePowerSharpness

end HyperplaneArrangement
