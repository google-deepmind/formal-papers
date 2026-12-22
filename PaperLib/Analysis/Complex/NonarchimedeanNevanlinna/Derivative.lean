module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Order
import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Entire.Basic

/-!
# Formal Derivatives and the Non-Archimedean Logarithmic Derivative Lemma

This module defines the formal derivative `entireDeriv` on `PowerSeries.IsEntire.subring K` and
its quotient-rule extension `deriv` to `MeromorphicFun K`. It establishes:

1. Standard algebraic differentiation rules (`deriv_add`, `deriv_mul`, `deriv_inv`, `deriv_div`,
   `deriv_pow`, `deriv_sum`, `deriv_smul`).
2. The **Non-Archimedean Logarithmic Derivative Lemma** (`gaussNorm_iterate_deriv_div_le` and
   `gaussNorm_deriv_div_le`): `|f⁽ᵏ⁾ / f|_r ≤ r⁻ᵏ` for every nonzero `f : MeromorphicFun K`
   and every radius `r > 0`.
3. Characteristic-zero order and constant-kernel theorems (`deriv_eq_zero_iff`,
   `divOrder_deriv_of_ne_zero`, `zeroOrder_deriv_of_pos`, `poleOrder_deriv_of_pos`,
   `poleOrder_deriv_le`, `poleOrder_deriv_div_self`).

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.entireDeriv`, `PaperLib.NonarchimedeanNevanlinna.deriv`:
  formal differentiation on entire series and meromorphic functions.
* `PaperLib.NonarchimedeanNevanlinna.gaussNorm_iterate_deriv_div_le`,
  `PaperLib.NonarchimedeanNevanlinna.gaussNorm_deriv_div_le`: Non-Archimedean Logarithmic
  Derivative Lemma.
* `PaperLib.NonarchimedeanNevanlinna.deriv_eq_zero_iff`: in characteristic zero over
  `[IsAlgClosed K]`, `deriv f = 0 ↔ f.IsConst`.
* `PaperLib.NonarchimedeanNevanlinna.divOrder_deriv_of_ne_zero`,
  `PaperLib.NonarchimedeanNevanlinna.poleOrder_deriv_le`,
  `PaperLib.NonarchimedeanNevanlinna.poleOrder_deriv_div_self`: divisor and pole order bounds for
  derivatives and logarithmic derivatives.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries
open scoped Topology

section EntireDeriv

variable {K : Type*} [NormedField K]

/-- Formal derivative of an entire power series, on `PowerSeries.IsEntire.subring K`. -/
noncomputable def entireDeriv (h : PowerSeries.IsEntire.subring K) :
    PowerSeries.IsEntire.subring K :=
  ⟨d⁄dX (h : K⟦X⟧), PowerSeries.IsEntire.mem_subring.mpr (isEntire_coe h).derivative⟩

@[simp]
theorem coe_entireDeriv (h : PowerSeries.IsEntire.subring K) :
    (entireDeriv h : K⟦X⟧) = d⁄dX (h : K⟦X⟧) := by
  rfl

@[simp]
theorem entireDeriv_zero : entireDeriv (0 : PowerSeries.IsEntire.subring K) = 0 := by
  ext n; simp

@[simp]
theorem entireDeriv_one : entireDeriv (1 : PowerSeries.IsEntire.subring K) = 0 := by
  ext n; simp

@[simp]
theorem entireDeriv_C (c : K) :
    entireDeriv ⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ = 0 := by
  ext n; simp

@[simp]
theorem entireDeriv_X :
    entireDeriv (⟨(PowerSeries.X : K⟦X⟧),
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
      PowerSeries.IsEntire.subring K) = 1 := by
  ext n; simp

theorem entireDeriv_add (h₁ h₂ : PowerSeries.IsEntire.subring K) :
    entireDeriv (h₁ + h₂) = entireDeriv h₁ + entireDeriv h₂ := by
  ext n; simp

theorem entireDeriv_neg (h : PowerSeries.IsEntire.subring K) :
    entireDeriv (-h) = -entireDeriv h := by
  ext n; simp

theorem entireDeriv_sub (h₁ h₂ : PowerSeries.IsEntire.subring K) :
    entireDeriv (h₁ - h₂) = entireDeriv h₁ - entireDeriv h₂ := by
  ext n; simp

theorem entireDeriv_mul (h₁ h₂ : PowerSeries.IsEntire.subring K) :
    entireDeriv (h₁ * h₂) = entireDeriv h₁ * h₂ + h₁ * entireDeriv h₂ := by
  apply Subtype.ext
  rw [coe_entireDeriv, Subring.coe_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_mul,
    coe_entireDeriv, coe_entireDeriv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end EntireDeriv

section DerivDef

variable {K : Type*} [NormedField K]

theorem deriv_lift_wd {h₁ h₂ : PowerSeries.IsEntire.subring K}
    {g₁ g₂ : nonZeroDivisors (PowerSeries.IsEntire.subring K)}
    (heq : Localization.r (nonZeroDivisors (PowerSeries.IsEntire.subring K))
      (h₁, g₁) (h₂, g₂)) :
    ofEntire K (entireDeriv h₁ * (g₁ : PowerSeries.IsEntire.subring K) -
        h₁ * entireDeriv (g₁ : PowerSeries.IsEntire.subring K)) /
      ofEntire K ((g₁ : PowerSeries.IsEntire.subring K) ^ 2) =
    ofEntire K (entireDeriv h₂ * (g₂ : PowerSeries.IsEntire.subring K) -
        h₂ * entireDeriv (g₂ : PowerSeries.IsEntire.subring K)) /
      ofEntire K ((g₂ : PowerSeries.IsEntire.subring K) ^ 2) := by
  obtain ⟨c, hmul⟩ := Localization.r_iff_exists.mp heq
  have hc0 : (c : PowerSeries.IsEntire.subring K) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hmul' : h₁ * (g₂ : PowerSeries.IsEntire.subring K) =
      h₂ * (g₁ : PowerSeries.IsEntire.subring K) := by
    simpa [mul_comm] using mul_left_cancel₀ hc0 hmul
  have hd := congrArg entireDeriv hmul'
  simp only [entireDeriv_mul] at hd
  have hg₁ : ofEntire K (g₁ : PowerSeries.IsEntire.subring K) ≠ 0 := by
    simp
  have hg₂ : ofEntire K (g₂ : PowerSeries.IsEntire.subring K) ≠ 0 := by
    simp
  simp only [map_pow, map_sub, map_mul]
  rw [div_eq_div_iff (pow_ne_zero 2 hg₁) (pow_ne_zero 2 hg₂)]
  have hm_mer : ofEntire K h₁ * ofEntire K (g₂ : PowerSeries.IsEntire.subring K) =
      ofEntire K h₂ * ofEntire K (g₁ : PowerSeries.IsEntire.subring K) := by
    rw [← map_mul, ← map_mul, hmul']
  have hd_mer :
      ofEntire K (entireDeriv h₁) * ofEntire K (g₂ : PowerSeries.IsEntire.subring K) +
        ofEntire K h₁ * ofEntire K (entireDeriv (g₂ : PowerSeries.IsEntire.subring K)) =
      ofEntire K (entireDeriv h₂) * ofEntire K (g₁ : PowerSeries.IsEntire.subring K) +
        ofEntire K h₂ * ofEntire K (entireDeriv (g₁ : PowerSeries.IsEntire.subring K)) := by
    rw [← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_add, hd]
  linear_combination
    (ofEntire K (g₁ : PowerSeries.IsEntire.subring K) *
      ofEntire K (g₂ : PowerSeries.IsEntire.subring K)) * hd_mer -
    (ofEntire K (entireDeriv (g₂ : PowerSeries.IsEntire.subring K)) *
      ofEntire K (g₁ : PowerSeries.IsEntire.subring K) +
     ofEntire K (entireDeriv (g₁ : PowerSeries.IsEntire.subring K)) *
      ofEntire K (g₂ : PowerSeries.IsEntire.subring K)) * hm_mer

/-- Formal derivative on `MeromorphicFun K`, defined via the quotient rule
`(h / g)' = (h' g - h g') / g²`. -/
noncomputable def deriv (f : MeromorphicFun K) : MeromorphicFun K :=
  Localization.liftOn (f : FractionRing (PowerSeries.IsEntire.subring K))
    (fun h g ↦
      ofEntire K (entireDeriv h * (g : PowerSeries.IsEntire.subring K) -
        h * entireDeriv (g : PowerSeries.IsEntire.subring K)) /
      ofEntire K ((g : PowerSeries.IsEntire.subring K) ^ 2))
    deriv_lift_wd

end DerivDef

section DerivAlg

variable {K : Type*} [NormedField K]

/-- Quotient rule for `deriv` on `ofEntire h / ofEntire g`. -/
theorem deriv_ofEntire_div (h g : PowerSeries.IsEntire.subring K) (hg : g ≠ 0) :
    deriv (ofEntire K h / ofEntire K g) =
      ofEntire K (entireDeriv h * g - h * entireDeriv g) / ofEntire K (g ^ 2) := by
  rw [deriv, ofEntire_div_eq_mk h g hg, Localization.liftOn_mk]

/-- Derivative of an entire function `ofEntire h`. -/
@[simp]
theorem deriv_ofEntire (h : PowerSeries.IsEntire.subring K) :
    deriv (ofEntire K h) = ofEntire K (entireDeriv h) := by
  have h1 : ofEntire K h = ofEntire K h / ofEntire K 1 := by simp
  rw [h1, deriv_ofEntire_div h 1 one_ne_zero]
  simp

@[simp]
theorem deriv_zero : deriv (0 : MeromorphicFun K) = 0 := by
  have h0 : (0 : MeromorphicFun K) = ofEntire K 0 := (map_zero _).symm
  rw [h0, deriv_ofEntire, entireDeriv_zero, map_zero]

@[simp]
theorem deriv_one : deriv (1 : MeromorphicFun K) = 0 := by
  have h1 : (1 : MeromorphicFun K) = ofEntire K 1 := (map_one _).symm
  rw [h1, deriv_ofEntire, entireDeriv_one, map_zero]

@[simp]
theorem deriv_algebraMap (c : K) : deriv (algebraMap K (MeromorphicFun K) c) = 0 := by
  rw [algebraMap_eq_ofEntire, deriv_ofEntire, entireDeriv_C, map_zero]

@[simp]
theorem deriv_coord : deriv (coord K) = 1 := by
  rw [coord_def, deriv_ofEntire, entireDeriv_X, map_one]

/-- Additivity of `deriv`. -/
theorem deriv_add (f g : MeromorphicFun K) : deriv (f + g) = deriv f + deriv g := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hg₁' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
      have hg₂' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
      have hsum : ofEntire K h₁ / ofEntire K g₁ + ofEntire K h₂ / ofEntire K g₂ =
          ofEntire K (h₁ * g₂ + h₂ * g₁) / ofEntire K (g₁ * g₂) := by
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp
      rw [hsum, deriv_ofEntire_div _ _ (mul_ne_zero hg₁ hg₂), deriv_ofEntire_div h₁ g₁ hg₁,
        deriv_ofEntire_div h₂ g₂ hg₂]
      simp only [entireDeriv_add, entireDeriv_mul, map_pow, map_sub, map_mul, map_add]
      field_simp
      ring

/-- Negation commutes with `deriv`. -/
@[simp]
theorem deriv_neg (f : MeromorphicFun K) : deriv (-f) = -deriv f := by
  rw [eq_neg_iff_add_eq_zero, ← deriv_add, neg_add_cancel, deriv_zero]

/-- Subtraction commutes with `deriv`. -/
theorem deriv_sub (f g : MeromorphicFun K) : deriv (f - g) = deriv f - deriv g := by
  rw [sub_eq_add_neg, deriv_add, deriv_neg, sub_eq_add_neg]

/-- Subtraction of a constant commutes with `deriv`. -/
@[simp]
theorem deriv_sub_algebraMap (f : MeromorphicFun K) (c : K) :
    deriv (f - algebraMap K (MeromorphicFun K) c) = deriv f := by
  rw [deriv_sub, deriv_algebraMap, sub_zero]

/-- Finite sums commute with `deriv`. -/
theorem deriv_sum {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) :
    deriv (∑ i ∈ s, u i) = ∑ i ∈ s, deriv (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, deriv_add, ih]

/-- Leibniz product rule for `deriv`. -/
theorem deriv_mul (f g : MeromorphicFun K) : deriv (f * g) = deriv f * g + f * deriv g := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hg₁' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
      have hg₂' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
      have hmul : (ofEntire K h₁ / ofEntire K g₁) * (ofEntire K h₂ / ofEntire K g₂) =
          ofEntire K (h₁ * h₂) / ofEntire K (g₁ * g₂) := by
        rw [map_mul, map_mul]
        ring
      rw [hmul, deriv_ofEntire_div _ _ (mul_ne_zero hg₁ hg₂), deriv_ofEntire_div h₁ g₁ hg₁,
        deriv_ofEntire_div h₂ g₂ hg₂]
      simp only [entireDeriv_mul, map_pow, map_sub, map_mul, map_add]
      field_simp
      ring

/-- Scalar multiplication commutes with `deriv`. -/
@[simp]
theorem deriv_smul (c : K) (f : MeromorphicFun K) : deriv (c • f) = c • deriv f := by
  rw [Algebra.smul_def, Algebra.smul_def, deriv_mul, deriv_algebraMap, zero_mul, zero_add]

/-- Derivative of an inverse `f⁻¹`. -/
theorem deriv_inv (f : MeromorphicFun K) : deriv f⁻¹ = -deriv f / f ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have h := deriv_mul f f⁻¹
    rw [mul_inv_cancel₀ hf, deriv_one] at h
    have hneg : f * deriv f⁻¹ = -(deriv f * f⁻¹) := eq_neg_of_add_eq_zero_right h.symm
    rw [eq_div_iff (pow_ne_zero 2 hf)]
    calc deriv f⁻¹ * f ^ 2 = (f * deriv f⁻¹) * f := by ring
      _ = -(deriv f * f⁻¹) * f := by rw [hneg]
      _ = -deriv f := by
        rw [neg_mul, mul_assoc, inv_mul_cancel₀ hf, mul_one]

/-- Quotient rule for `deriv` on `MeromorphicFun K`. -/
theorem deriv_div (f g : MeromorphicFun K) :
    deriv (f / g) = (deriv f * g - f * deriv g) / g ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [div_eq_mul_inv, deriv_mul, deriv_inv]
    field_simp
    ring

/-- Derivative of a natural-number power. -/
theorem deriv_pow (f : MeromorphicFun K) (n : ℕ) :
    deriv (f ^ n) = (n : MeromorphicFun K) * f ^ (n - 1) * deriv f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
      rw [pow_succ, deriv_mul, ih]
      push_cast
      ring

/-- Iterated `entireDeriv` agrees with iterated `PowerSeries.derivative`. -/
theorem coe_iterate_entireDeriv (h : PowerSeries.IsEntire.subring K) (k : ℕ) :
    ((entireDeriv^[k] h : PowerSeries.IsEntire.subring K) : K⟦X⟧) = (d⁄dX)^[k] (h : K⟦X⟧) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, coe_entireDeriv, ← Function.iterate_succ_apply]

/-- Iterated `deriv` commutes with `ofEntire`. -/
theorem iterate_deriv_ofEntire (h : PowerSeries.IsEntire.subring K) (k : ℕ) :
    deriv^[k] (ofEntire K h) = ofEntire K (entireDeriv^[k] h) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, deriv_ofEntire, ih, ← Function.iterate_succ_apply]

private theorem iterate_deriv_mul (f g : MeromorphicFun K) (k : ℕ) :
    deriv^[k] (f * g) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : MeromorphicFun K) * deriv^[j] f * deriv^[k - j] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, deriv_sum]
    have hterm_deriv : ∀ x : ℕ,
        deriv ((k.choose x : MeromorphicFun K) * deriv^[x] f * deriv^[k - x] g) =
          deriv ((k.choose x : MeromorphicFun K) * deriv^[x] f) * deriv^[k - x] g +
            (k.choose x : MeromorphicFun K) * deriv^[x] f * deriv (deriv^[k - x] g) :=
      fun x ↦ deriv_mul _ _
    simp_rw [hterm_deriv]
    have hsum1 : ∑ x ∈ Finset.range (k + 1),
        (deriv ((k.choose x : MeromorphicFun K) * deriv^[x] f) * deriv^[k - x] g) =
        ∑ x ∈ Finset.range (k + 1),
          (k.choose x : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hc : deriv (k.choose x : MeromorphicFun K) = 0 := by
        have hc' : (k.choose x : MeromorphicFun K) =
            algebraMap K (MeromorphicFun K) (k.choose x : K) := by simp
        rw [hc', deriv_algebraMap]
      rw [deriv_mul, hc, zero_mul, zero_add, Function.iterate_succ_apply']
    have hsum2 : ∑ x ∈ Finset.range (k + 1),
        ((k.choose x : MeromorphicFun K) * deriv^[x] f * deriv (deriv^[k - x] g)) =
        ∑ x ∈ Finset.range (k + 1),
          (k.choose x : MeromorphicFun K) * deriv^[x] f * deriv^[k + 1 - x] g := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [← Function.iterate_succ_apply' deriv (k - x) g, Nat.sub_add_comm hxle]
    rw [Finset.sum_add_distrib, hsum1, hsum2, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Function.iterate_zero_apply,
      Nat.choose_zero_right, Nat.sub_zero]
    rw [show ∑ j ∈ Finset.range (k + 1 + 1),
        ((k + 1).choose j : MeromorphicFun K) * deriv^[j] f * deriv^[k + 1 - j] g =
        (∑ j ∈ Finset.range (k + 1),
          ((k + 1).choose j : MeromorphicFun K) * deriv^[j] f * deriv^[k + 1 - j] g) +
          deriv^[k + 1] f * g by
      rw [Finset.sum_range_succ]
      simp]
    rw [show ∑ j ∈ Finset.range (k + 1),
        ((k + 1).choose j : MeromorphicFun K) * deriv^[j] f * deriv^[k + 1 - j] g =
        f * deriv^[k + 1] g + ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : MeromorphicFun K) * deriv^[j + 1] f *
            deriv^[k + 1 - (j + 1)] g by
      rw [Finset.sum_range_succ']
      simp [add_comm]]
    rw [show ∑ x ∈ Finset.range k,
        (k.choose (x + 1) : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k + 1 - (x + 1)] g =
        ∑ x ∈ Finset.range k,
          (k.choose (x + 1) : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g by
      refine Finset.sum_congr rfl fun x _ ↦ by rw [Nat.succ_sub_succ_eq_sub]]
    have hcomb :
        (∑ x ∈ Finset.range k,
          (k.choose x : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g) +
        (∑ x ∈ Finset.range k,
          (k.choose (x + 1) : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g) =
        ∑ j ∈ Finset.range k,
          ((k + 1).choose (j + 1) : MeromorphicFun K) * deriv^[j + 1] f *
            deriv^[k + 1 - (j + 1)] g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
      push_cast
      ring
    calc (∑ x ∈ Finset.range k,
            (k.choose x : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g +
            deriv^[k + 1] f * g) +
          (∑ x ∈ Finset.range k,
            (k.choose (x + 1) : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g +
            f * deriv^[k + 1] g)
        = (f * deriv^[k + 1] g +
            ((∑ x ∈ Finset.range k,
                (k.choose x : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g) +
              (∑ x ∈ Finset.range k,
                (k.choose (x + 1) : MeromorphicFun K) * deriv^[x + 1] f * deriv^[k - x] g))) +
            deriv^[k + 1] f * g := by ring
      _ = (f * deriv^[k + 1] g +
            ∑ j ∈ Finset.range k,
              ((k + 1).choose (j + 1) : MeromorphicFun K) * deriv^[j + 1] f *
                deriv^[k + 1 - (j + 1)] g) +
            deriv^[k + 1] f * g := by rw [hcomb]

end DerivAlg

section LogarithmicDerivative

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Non-Archimedean Logarithmic Derivative Lemma**: for any nonzero meromorphic function `f`,
any `k : ℕ`, and any `r > 0`, `|f⁽ᵏ⁾ / f|_r ≤ r⁻ᵏ`. -/
theorem gaussNorm_iterate_deriv_div_le {f : MeromorphicFun K} (hf : f ≠ 0) (k : ℕ) {r : ℝ}
    (hr : 0 < r) :
    gaussNorm (deriv^[k] f / f) r ≤ r⁻¹ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [div_self hf, gaussNorm_one hr]
    induction f using MeromorphicFun.induction_on with
    | H h g hg =>
      have hh : h ≠ 0 := by rintro rfl; exact hf (by simp)
      have hh' : ofEntire K h ≠ 0 := by simpa using hh
      have hg' : ofEntire K g ≠ 0 := by simpa using hg
      have hleib := iterate_deriv_mul (ofEntire K h / ofEntire K g) (ofEntire K g) k
      have hfg : (ofEntire K h / ofEntire K g) * ofEntire K g = ofEntire K h :=
        div_mul_cancel₀ _ hg'
      rw [hfg, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        Function.iterate_zero_apply] at hleib
      have hstep : deriv^[k] (ofEntire K h / ofEntire K g) * ofEntire K g =
          deriv^[k] (ofEntire K h) -
            ∑ j ∈ Finset.range k, (k.choose j : MeromorphicFun K) *
              deriv^[j] (ofEntire K h / ofEntire K g) * deriv^[k - j] (ofEntire K g) :=
        eq_sub_of_add_eq' hleib.symm
      have hdiv : deriv^[k] (ofEntire K h / ofEntire K g) / (ofEntire K h / ofEntire K g) =
          deriv^[k] (ofEntire K h) / ofEntire K h -
            ∑ j ∈ Finset.range k, (k.choose j : MeromorphicFun K) *
              (deriv^[j] (ofEntire K h / ofEntire K g) / (ofEntire K h / ofEntire K g)) *
              (deriv^[k - j] (ofEntire K g) / ofEntire K g) := by
        rw [div_eq_iff (div_ne_zero hh' hg')]
        apply mul_right_cancel₀ hg'
        rw [hstep, sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · calc deriv^[k] (ofEntire K h)
              = (deriv^[k] (ofEntire K h) / ofEntire K h) * ofEntire K h :=
                (div_mul_cancel₀ _ hh').symm
            _ = (deriv^[k] (ofEntire K h) / ofEntire K h) *
                  ((ofEntire K h / ofEntire K g) * ofEntire K g) := by rw [hfg]
            _ = (deriv^[k] (ofEntire K h) / ofEntire K h) *
                  (ofEntire K h / ofEntire K g) * ofEntire K g := by ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hterm1 : (deriv^[j] (ofEntire K h / ofEntire K g) / (ofEntire K h / ofEntire K g)) *
              (ofEntire K h / ofEntire K g) = deriv^[j] (ofEntire K h / ofEntire K g) :=
            div_mul_cancel₀ _ (div_ne_zero hh' hg')
          have hterm2 : (deriv^[k - j] (ofEntire K g) / ofEntire K g) * ofEntire K g =
              deriv^[k - j] (ofEntire K g) :=
            div_mul_cancel₀ _ hg'
          calc (k.choose j : MeromorphicFun K) *
                  deriv^[j] (ofEntire K h / ofEntire K g) *
                  deriv^[k - j] (ofEntire K g)
              = (k.choose j : MeromorphicFun K) *
                  ((deriv^[j] (ofEntire K h / ofEntire K g) / (ofEntire K h / ofEntire K g)) *
                    (ofEntire K h / ofEntire K g)) *
                  ((deriv^[k - j] (ofEntire K g) / ofEntire K g) * ofEntire K g) := by
                  rw [hterm1, hterm2]
            _ = (k.choose j : MeromorphicFun K) *
                  (deriv^[j] (ofEntire K h / ofEntire K g) / (ofEntire K h / ofEntire K g)) *
                  (deriv^[k - j] (ofEntire K g) / ofEntire K g) *
                  (ofEntire K h / ofEntire K g) * ofEntire K g := by ring
      rw [hdiv]
      refine (gaussNorm_sub_le _ _ hr).trans (max_le ?_ ?_)
      · rw [iterate_deriv_ofEntire, gaussNorm_div _ _ hr,
          gaussNorm_ofEntire (entireDeriv^[k] h) hr, gaussNorm_ofEntire h hr,
          div_le_iff₀ (entireGaussNorm_pos hh hr), entireGaussNorm_def, coe_iterate_entireDeriv]
        exact entireGaussNorm_iterate_derivative_le h k hr
      · refine gaussNorm_sum_le (Finset.range k) _ hr (by positivity) fun j hj ↦ ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [gaussNorm_mul _ _ hr, gaussNorm_mul _ _ hr]
        have hchoose : gaussNorm (k.choose j : MeromorphicFun K) r ≤ 1 := by
          have hc : (k.choose j : MeromorphicFun K) =
              algebraMap K (MeromorphicFun K) (k.choose j : K) := by
            simp
          rw [hc, gaussNorm_algebraMap _ hr]
          simpa [nsmul_eq_mul] using IsUltrametricDist.norm_nsmul_le (1 : K) (k.choose j)
        have hj_bound : gaussNorm (deriv^[j] (ofEntire K h / ofEntire K g) /
            (ofEntire K h / ofEntire K g)) r ≤ r⁻¹ ^ j := ih j hjlt
        have hkj_bound :
            gaussNorm (deriv^[k - j] (ofEntire K g) / ofEntire K g) r ≤ r⁻¹ ^ (k - j) := by
          rw [iterate_deriv_ofEntire, gaussNorm_div _ _ hr,
            gaussNorm_ofEntire (entireDeriv^[k - j] g) hr, gaussNorm_ofEntire g hr,
            div_le_iff₀ (entireGaussNorm_pos hg hr), entireGaussNorm_def, coe_iterate_entireDeriv]
          exact entireGaussNorm_iterate_derivative_le g (k - j) hr
        calc gaussNorm (k.choose j : MeromorphicFun K) r *
                gaussNorm (deriv^[j] (ofEntire K h / ofEntire K g) /
                  (ofEntire K h / ofEntire K g)) r *
                gaussNorm (deriv^[k - j] (ofEntire K g) / ofEntire K g) r
            ≤ 1 * r⁻¹ ^ j * r⁻¹ ^ (k - j) := by
              gcongr
              · exact gaussNorm_nonneg _ r
              · exact gaussNorm_nonneg _ r
          _ = r⁻¹ ^ k := by rw [one_mul, ← pow_add, Nat.add_sub_cancel' hjlt.le]

/-- First-derivative Logarithmic Derivative Lemma: `|f' / f|_r ≤ r⁻¹` for `f ≠ 0` and `r > 0`. -/
theorem gaussNorm_deriv_div_le {f : MeromorphicFun K} (hf : f ≠ 0) {r : ℝ} (hr : 0 < r) :
    gaussNorm (deriv f / f) r ≤ r⁻¹ := by
  simpa using gaussNorm_iterate_deriv_div_le hf 1 hr

/-- Logarithmic Derivative Lemma shifted by a constant `c : K`:
`|f' / (f - c)|_r ≤ r⁻¹` whenever `f ≠ algebraMap K (MeromorphicFun K) c` and `r > 0`. -/
theorem gaussNorm_deriv_div_sub_algebraMap_le {f : MeromorphicFun K} {c : K}
    (hfc : f ≠ algebraMap K (MeromorphicFun K) c) {r : ℝ} (hr : 0 < r) :
    gaussNorm (deriv f / (f - algebraMap K (MeromorphicFun K) c)) r ≤ r⁻¹ := by
  rw [← deriv_sub_algebraMap f c]
  exact gaussNorm_deriv_div_le (sub_ne_zero.mpr hfc) hr

/-- Gauss norm bound for a derivative: `|f'|_r ≤ r⁻¹ |f|_r` for all `f` and `r > 0`. -/
theorem gaussNorm_deriv_le (f : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    gaussNorm (deriv f) r ≤ r⁻¹ * gaussNorm f r := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hmul : deriv f = (deriv f / f) * f := (div_mul_cancel₀ _ hf).symm
    rw [hmul, gaussNorm_mul _ f hr]
    exact mul_le_mul_of_nonneg_right (gaussNorm_deriv_div_le hf hr) (gaussNorm_nonneg f r)

end LogarithmicDerivative

section CharZeroDerivative

variable {K : Type*} [NormedField K]

private theorem coeff_hasseDeriv_derivative (u : K⟦X⟧) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.hasseDeriv k (d⁄dX u)) =
      ((k + 1 : ℕ) : K) * PowerSeries.coeff n (PowerSeries.hasseDeriv (k + 1) u) := by
  rw [PowerSeries.coeff_hasseDeriv, PowerSeries.coeff_derivative, PowerSeries.coeff_hasseDeriv]
  have hnat := Nat.add_one_mul_choose_eq (n + k) k
  have hcast := congrArg (Nat.cast (R := K)) hnat
  push_cast at hcast ⊢
  calc ((n + k).choose k : K) * (PowerSeries.coeff (n + k + 1) u * ((n : K) + k + 1))
      = (((n : K) + k + 1) * ((n + k).choose k : K)) *
          PowerSeries.coeff (n + k + 1) u := by ring
    _ = ((n + k + 1).choose (k + 1) : K) * ((k : K) + 1) *
          PowerSeries.coeff (n + k + 1) u := by
        rw [hcast]
    _ = ((k : K) + 1) * (((n + (k + 1)).choose (k + 1) : K) *
        PowerSeries.coeff (n + (k + 1)) u) := by
        rw [show n + (k + 1) = n + k + 1 by ring]
        ring

private theorem hasseDeriv_derivative (u : K⟦X⟧) (k : ℕ) :
    PowerSeries.hasseDeriv k (d⁄dX u) =
      ((k + 1 : ℕ) : K) • PowerSeries.hasseDeriv (k + 1) u := by
  ext n
  rw [map_smul, smul_eq_mul, coeff_hasseDeriv_derivative]

private theorem taylor_derivative [CompleteSpace K] {u : K⟦X⟧} (hu : u.IsEntire) (z : K) :
    PowerSeries.taylor z (d⁄dX u) = d⁄dX (PowerSeries.taylor z u) := by
  ext k
  rw [PowerSeries.coeff_taylor, PowerSeries.coeff_derivative, PowerSeries.coeff_taylor,
    hasseDeriv_derivative, (hu.hasseDeriv (k + 1)).evalAt_smul ((k + 1 : ℕ) : K) z, smul_eq_mul]
  push_cast
  ring

private theorem derivative_eq_zero_iff_of_charZero [CharZero K] {u : K⟦X⟧} :
    d⁄dX u = 0 ↔ ∃ c : K, u = PowerSeries.C c := by
  refine ⟨fun h ↦ ⟨PowerSeries.constantCoeff u, ?_⟩,
    fun ⟨c, hc⟩ ↦ by rw [hc, PowerSeries.derivative_C]⟩
  ext n
  rcases n with _ | n
  · simp
  · have hn := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivative, map_zero, mul_eq_zero] at hn
    have hne : (((n : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simpa [PowerSeries.coeff_C] using hn.resolve_right hne

private theorem order_derivative_of_charZero [CharZero K] {u : K⟦X⟧} {m : ℕ}
    (hm : 0 < m) (hu : u.order = m) : (d⁄dX u).order = (m - 1 : ℕ) := by
  obtain ⟨hcm, hlt⟩ := PowerSeries.order_eq_nat.mp hu
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [PowerSeries.coeff_derivative]
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [hsub]
    have hne : (((m - 1 : ℕ) : K) + 1) ≠ 0 := by
      rw [← Nat.cast_add_one, hsub]
      exact Nat.cast_ne_zero.mpr hm.ne'
    exact mul_ne_zero hcm hne
  · rw [PowerSeries.coeff_derivative, hlt (j + 1) (by omega), zero_mul]

variable [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

/-- Over an algebraically closed complete ultrametric field of characteristic zero, a meromorphic
function has zero derivative if and only if it is constant. -/
theorem deriv_eq_zero_iff [IsAlgClosed K] (f : MeromorphicFun K) :
    deriv f = 0 ↔ f.IsConst := by
  refine ⟨fun hf ↦ ?_, fun hfc ↦ ?_⟩
  · obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
    rw [deriv_ofEntire_div h g hg] at hf
    have hg2 : ofEntire K (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg
    rw [div_eq_zero_iff] at hf
    have hnum : entireDeriv h * g - h * entireDeriv g = 0 :=
      ofEntire_injective (by simpa using hf.resolve_right hg2)
    have hmul : entireDeriv h * g = h * entireDeriv g := sub_eq_zero.mp hnum
    have hg_ne : ∀ z : K, (g : K⟦X⟧).evalAt z ≠ 0 := by
      intro z hgz
      obtain ⟨n, hnpos, hgn⟩ := (isEntire_coe g).exists_pos_isGoodZero_of_evalAt_eq_zero
        (Subtype.coe_ne_coe.mpr hg) hgz
      have hhz : (h : K⟦X⟧).evalAt z ≠ 0 := ((areCoprimeEntire_def h g).mp hc z).resolve_right
        (not_not.mpr hgz)
      have hord_g : (PowerSeries.taylor z (g : K⟦X⟧)).order = n :=
        PowerSeries.isGoodZero_iff_order_taylor_eq.mp hgn
      have hord_h : (PowerSeries.taylor z (h : K⟦X⟧)).order = 0 := by
        simpa using (PowerSeries.order_eq_nat (n := 0)).mpr
          ⟨by simpa using hhz, fun i hi ↦ absurd hi i.not_lt_zero⟩
      have hord_eq : (PowerSeries.taylor z (entireDeriv h : K⟦X⟧)).order +
            (PowerSeries.taylor z (g : K⟦X⟧)).order =
          (PowerSeries.taylor z (h : K⟦X⟧)).order +
            (PowerSeries.taylor z (entireDeriv g : K⟦X⟧)).order := by
        rw [← PowerSeries.order_mul, ← PowerSeries.order_mul,
          ← (isEntire_coe (entireDeriv h)).taylor_mul (isEntire_coe g) z,
          ← (isEntire_coe h).taylor_mul (isEntire_coe (entireDeriv g)) z]
        congr 2
        exact congrArg Subtype.val hmul
      rw [hord_g, hord_h, zero_add, coe_entireDeriv g, taylor_derivative (isEntire_coe g) z,
        order_derivative_of_charZero hnpos hord_g] at hord_eq
      have hle : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hord_eq ▸ le_add_self
      have hle' : n ≤ n - 1 := Nat.cast_le.mp hle
      omega
    obtain ⟨cg, hcg, hgeq⟩ :=
      exists_const_of_forall_evalAt_ne_zero (isEntire_coe g) (Subtype.coe_ne_coe.mpr hg) hg_ne
    have hdg : entireDeriv g = 0 := Subtype.ext <| by
      rw [coe_entireDeriv, hgeq, PowerSeries.derivative_C, ZeroMemClass.coe_zero]
    rw [hdg, mul_zero] at hmul
    have hdh : entireDeriv h = 0 := (mul_eq_zero.mp hmul).resolve_right hg
    obtain ⟨ch, hheq⟩ := derivative_eq_zero_iff_of_charZero.mp (congrArg Subtype.val hdh)
    rw [isConst_def]
    refine ⟨ch / cg, ?_⟩
    rw [map_div₀, algebraMap_eq_ofEntire, algebraMap_eq_ofEntire]
    have hh' : h = ⟨PowerSeries.C ch,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C ch)⟩ := Subtype.ext hheq
    have hg' : g = ⟨PowerSeries.C cg,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C cg)⟩ := Subtype.ext hgeq
    rw [hh', hg']
  · rcases isConst_def.mp hfc with ⟨c, rfl⟩
    exact deriv_algebraMap c

/-- In characteristic zero, if `ord_z(f) ≠ 0` (for nonzero `f`), then `ord_z(f') = ord_z(f) - 1`. -/
theorem divOrder_deriv_of_ne_zero [IsAlgClosed K] {f : MeromorphicFun K} {z : K}
    (hf : f ≠ 0) (hz : divOrder f z ≠ 0) :
    divOrder (deriv f) z = divOrder f z - 1 := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  have hh : h ≠ 0 := by rintro rfl; exact hf (by simp)
  rw [divOrder_ofEntire_div hh hg z] at hz ⊢
  set m := entireOrder h z
  set n := entireOrder g z
  have hm_eq : (PowerSeries.taylor z (h : K⟦X⟧)).order = m := (coe_entireOrder hh z).symm
  have hn_eq : (PowerSeries.taylor z (g : K⟦X⟧)).order = n := (coe_entireOrder hg z).symm
  have hmin : m = 0 ∨ n = 0 := by
    rcases (areCoprimeEntire_def h g).mp hc z with hhz | hgz
    · exact Or.inl ((entireOrder_eq_zero_iff hh z).mpr hhz)
    · exact Or.inr ((entireOrder_eq_zero_iff hg z).mpr hgz)
  have hnum_ord : (PowerSeries.taylor z
      ((entireDeriv h * g - h * entireDeriv g : PowerSeries.IsEntire.subring K) : K⟦X⟧)).order =
      (m + n - 1 : ℕ) := by
    have hadd_coe : ∀ u v : PowerSeries.IsEntire.subring K,
        ((u + v : PowerSeries.IsEntire.subring K) : K⟦X⟧) = (u : K⟦X⟧) + (v : K⟦X⟧) :=
      fun _ _ ↦ rfl
    have hneg_coe : ∀ u : PowerSeries.IsEntire.subring K,
        ((-u : PowerSeries.IsEntire.subring K) : K⟦X⟧) = -(u : K⟦X⟧) :=
      fun _ ↦ rfl
    have htay_sub : PowerSeries.taylor z
        ((entireDeriv h * g - h * entireDeriv g : PowerSeries.IsEntire.subring K) : K⟦X⟧) =
        PowerSeries.taylor z ((entireDeriv h * g : PowerSeries.IsEntire.subring K) : K⟦X⟧) +
          -(PowerSeries.taylor z
            ((h * entireDeriv g : PowerSeries.IsEntire.subring K) : K⟦X⟧)) := by
      rw [sub_eq_add_neg, hadd_coe, hneg_coe,
        ← neg_one_smul K ((h * entireDeriv g : PowerSeries.IsEntire.subring K) : K⟦X⟧),
        (isEntire_coe (entireDeriv h * g)).taylor_add
          ((isEntire_coe (h * entireDeriv g)).smul (-1)) z,
        (isEntire_coe (h * entireDeriv g)).taylor_smul (-1) z, neg_one_smul]
    rw [htay_sub, Subring.coe_mul, Subring.coe_mul,
      (isEntire_coe (entireDeriv h)).taylor_mul (isEntire_coe g) z,
      (isEntire_coe h).taylor_mul (isEntire_coe (entireDeriv g)) z,
      coe_entireDeriv h, coe_entireDeriv g, taylor_derivative (isEntire_coe h) z,
      taylor_derivative (isEntire_coe g) z]
    set th := PowerSeries.taylor z (h : K⟦X⟧)
    set tg := PowerSeries.taylor z (g : K⟦X⟧)
    rcases hmin with hm0 | hn0
    · have hn_pos : 0 < n := by omega
      have hdg_ord : (d⁄dX tg).order = (n - 1 : ℕ) := order_derivative_of_charZero hn_pos hn_eq
      have hterm1 : (n : ℕ∞) ≤ (d⁄dX th * tg).order := by
        rw [PowerSeries.order_mul, hn_eq]
        exact le_add_self
      have hterm2 : (th * d⁄dX tg).order = (n - 1 : ℕ) := by
        rw [PowerSeries.order_mul, hm_eq, hm0, Nat.cast_zero, zero_add, hdg_ord]
      have hlt : (d⁄dX th * tg).order ≠ (-(th * d⁄dX tg)).order := by
        rw [PowerSeries.order_neg, hterm2]
        exact (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hterm1).ne'
      rw [PowerSeries.order_add_of_order_ne _ _ hlt, PowerSeries.order_neg, hterm2, min_eq_right,
        hm0, zero_add]
      exact le_trans (Nat.cast_le.mpr (by omega)) hterm1
    · have hm_pos : 0 < m := by omega
      have hdh_ord : (d⁄dX th).order = (m - 1 : ℕ) := order_derivative_of_charZero hm_pos hm_eq
      have hterm1 : (d⁄dX th * tg).order = (m - 1 : ℕ) := by
        rw [PowerSeries.order_mul, hdh_ord, hn_eq, hn0, Nat.cast_zero, add_zero]
      have hterm2 : (m : ℕ∞) ≤ (th * d⁄dX tg).order := by
        rw [PowerSeries.order_mul, hm_eq]
        exact le_self_add
      have hlt : (d⁄dX th * tg).order ≠ (-(th * d⁄dX tg)).order := by
        rw [PowerSeries.order_neg, hterm1]
        exact (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hterm2).ne
      rw [PowerSeries.order_add_of_order_ne _ _ hlt, PowerSeries.order_neg, hterm1, min_eq_left,
        hn0, add_zero]
      exact le_trans (Nat.cast_le.mpr (by omega)) hterm2
  have hnum_ne : entireDeriv h * g - h * entireDeriv g ≠ 0 := by
    intro h0
    have htop : (PowerSeries.taylor z
        ((entireDeriv h * g - h * entireDeriv g : PowerSeries.IsEntire.subring K) : K⟦X⟧)).order =
        ⊤ := by
      have hz0 : (0 : K⟦X⟧) = (0 : K) • (0 : K⟦X⟧) := (zero_smul K (0 : K⟦X⟧)).symm
      rw [h0, ZeroMemClass.coe_zero, hz0, (PowerSeries.isEntire_zero (R := K)).taylor_smul 0 z,
        zero_smul, PowerSeries.order_zero]
    rw [htop] at hnum_ord
    exact ENat.top_ne_natCast _ hnum_ord
  rw [deriv_ofEntire_div h g hg, divOrder_ofEntire_div hnum_ne (pow_ne_zero 2 hg) z]
  have hnum_ent :
      (entireOrder (entireDeriv h * g - h * entireDeriv g) z : ℤ) = (m + n - 1 : ℕ) := by
    have hc : (entireOrder (entireDeriv h * g - h * entireDeriv g) z : ℕ∞) = (m + n - 1 : ℕ) := by
      rw [coe_entireOrder hnum_ne z, hnum_ord]
    exact_mod_cast hc
  have hg2_ent : (entireOrder (g ^ 2) z : ℤ) = 2 * (n : ℤ) := by
    rw [sq, entireOrder_mul hg hg z]
    push_cast
    ring
  rw [hnum_ent, hg2_ent]
  have hmn_pos : 1 ≤ m + n := by omega
  omega

/-- In characteristic zero, a zero of `f` of order `p ≥ 1` is a zero of `f'` of order `p - 1`
(and not a pole of `f'`). -/
theorem zeroOrder_deriv_of_pos [IsAlgClosed K] {f : MeromorphicFun K} {z : K}
    (hz : 0 < zeroOrder f z) :
    zeroOrder (deriv f) z = zeroOrder f z - 1 ∧ poleOrder (deriv f) z = 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hz
  have hdiv : divOrder f z = zeroOrder f z := by
    have h0 := zeroOrder_eq_zero_or_poleOrder_eq_zero f z
    have hp : poleOrder f z = 0 := h0.resolve_left hz.ne'
    rw [divOrder_eq_zeroOrder_sub_poleOrder, hp, Nat.cast_zero, sub_zero]
  have hne : divOrder f z ≠ 0 := by omega
  have hd := divOrder_deriv_of_ne_zero hf hne
  rw [zeroOrder_def, poleOrder_def]
  omega

/-- In characteristic zero, a pole of `f` of order `p ≥ 1` is a pole of `f'` of order `p + 1`
(and not a zero of `f'`). -/
theorem poleOrder_deriv_of_pos [IsAlgClosed K] {f : MeromorphicFun K} {z : K}
    (hz : 0 < poleOrder f z) :
    poleOrder (deriv f) z = poleOrder f z + 1 ∧ zeroOrder (deriv f) z = 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hz
  have hdiv : divOrder f z = -(poleOrder f z : ℤ) := by
    have h0 := zeroOrder_eq_zero_or_poleOrder_eq_zero f z
    have hz0 : zeroOrder f z = 0 := h0.resolve_right hz.ne'
    rw [divOrder_eq_zeroOrder_sub_poleOrder, hz0, Nat.cast_zero, zero_sub]
  have hne : divOrder f z ≠ 0 := by omega
  have hd := divOrder_deriv_of_ne_zero hf hne
  rw [zeroOrder_def, poleOrder_def]
  omega

/-- In characteristic zero, if `z` is not a pole of `f`, then `z` is not a pole of `deriv f`. -/
theorem poleOrder_deriv_of_poleOrder_eq_zero [IsAlgClosed K] {f : MeromorphicFun K} {z : K}
    (hz : poleOrder f z = 0) : poleOrder (deriv f) z = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases Nat.eq_zero_or_pos (zeroOrder f z) with hz0 | hzpos
  · obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
    have hh : h ≠ 0 := by rintro rfl; exact hf (by simp)
    have hgz : (g : K⟦X⟧).evalAt z ≠ 0 := by
      rw [← entireOrder_eq_zero_iff hg z, ← poleOrder_of_coprime hh hg hc z]
      exact hz
    have hg2 : (g ^ 2 : PowerSeries.IsEntire.subring K) ≠ 0 := pow_ne_zero 2 hg
    have hg2z : entireOrder (g ^ 2) z = 0 := by
      rw [sq, entireOrder_mul hg hg z, (entireOrder_eq_zero_iff hg z).mpr hgz]
    rw [deriv_ofEntire_div h g hg]
    rcases eq_or_ne (entireDeriv h * g - h * entireDeriv g) 0 with hnum0 | hnum0
    · simp [hnum0]
    · rw [poleOrder_def, divOrder_ofEntire_div hnum0 hg2 z, hg2z, Nat.cast_zero, sub_zero]
      omega
  · exact (zeroOrder_deriv_of_pos hzpos).2

/-- In characteristic zero, `poleOrder (deriv f) z ≤ 2 * poleOrder f z` at every point `z : K`. -/
theorem poleOrder_deriv_le [IsAlgClosed K] (f : MeromorphicFun K) (z : K) :
    poleOrder (deriv f) z ≤ 2 * poleOrder f z := by
  rcases Nat.eq_zero_or_pos (poleOrder f z) with hz | hz
  · rw [hz, poleOrder_deriv_of_poleOrder_eq_zero hz, mul_zero]
  · rw [(poleOrder_deriv_of_pos hz).1]
    omega

/-- In characteristic zero,
`poleOrder (deriv f) z ≤ poleOrder f z + (if poleOrder f z = 0 then 0 else 1)`. -/
theorem poleOrder_deriv_le_add_one [IsAlgClosed K] (f : MeromorphicFun K) (z : K) :
    poleOrder (deriv f) z ≤ poleOrder f z + (if poleOrder f z = 0 then 0 else 1) := by
  rcases Nat.eq_zero_or_pos (poleOrder f z) with hz | hz
  · rw [hz, ite_eq_left rfl, poleOrder_deriv_of_poleOrder_eq_zero hz]
  · rw [ite_eq_right hz.ne', (poleOrder_deriv_of_pos hz).1]

/-- In characteristic zero, `divOrder f z - 1 ≤ divOrder (deriv f) z` for every nonzero `f`. -/
theorem divOrder_deriv_ge [IsAlgClosed K] {f : MeromorphicFun K} (hf : f ≠ 0) (z : K) :
    divOrder f z - 1 ≤ divOrder (deriv f) z := by
  rcases eq_or_ne (divOrder f z) 0 with hz | hz
  · rw [hz, zero_sub]
    have hp : poleOrder f z = 0 := by rw [poleOrder_def, hz]; simp
    have hpd := poleOrder_deriv_of_poleOrder_eq_zero hp
    have hneg := neg_poleOrder_le_divOrder (deriv f) z
    omega
  · rw [divOrder_deriv_of_ne_zero hf hz]

/-- In characteristic zero, the logarithmic derivative `deriv f / f` has a simple pole at every
zero or pole of `f`, and is regular everywhere else. -/
theorem poleOrder_deriv_div_self [IsAlgClosed K] (f : MeromorphicFun K) (z : K) :
    poleOrder (deriv f / f) z = if divOrder f z = 0 then 0 else 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne (divOrder f z) 0 with hz | hz
  · rw [ite_eq_left hz]
    have hp : poleOrder f z = 0 := by rw [poleOrder_def, hz]; simp
    have hpd := poleOrder_deriv_of_poleOrder_eq_zero hp
    rcases eq_or_ne (deriv f) 0 with hd | hd
    · simp [hd]
    · rw [poleOrder_def, divOrder_div hd hf z, hz, sub_zero]
      rw [poleOrder_def] at hpd
      exact hpd
  · rw [ite_eq_right hz]
    have hd : deriv f ≠ 0 := by
      intro hd0
      obtain ⟨c, rfl⟩ := isConst_def.mp ((deriv_eq_zero_iff f).mp hd0)
      exact hz (divOrder_algebraMap c z)
    rw [poleOrder_def, divOrder_div hd hf z, divOrder_deriv_of_ne_zero hf hz]
    norm_num

/-- In characteristic zero, `poleOrder (deriv f / f) z ≤ 1` for every `f` and every `z : K`. -/
theorem poleOrder_deriv_div_self_le [IsAlgClosed K] (f : MeromorphicFun K) (z : K) :
    poleOrder (deriv f / f) z ≤ 1 := by
  rw [poleOrder_deriv_div_self]
  split_ifs <;> omega

end CharZeroDerivative

end PaperLib.NonarchimedeanNevanlinna
