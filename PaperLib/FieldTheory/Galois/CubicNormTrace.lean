module

public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Order-Three Galois Endomorphisms and Cubic Norm and Trace Identities

This module develops $r$-step cyclic traces and norms (`RingHom.cyclicTrace`, `RingHom.cyclicNorm`)
for ring endomorphisms $\sigma : E \to^{+\ast} E$, specializes to endomorphisms of order dividing
three (`RingHom.IsOrderThreeEndo`), and establishes fixed-subring/fixed-subfield invariants,
adjacent norm homomorphisms (`RingHom.adjNormHom`, `RingHom.conjAdjNormHom`), sum/translation/unit
identities for cubic norms and traces, Vandermonde linear independence, Lagrange trace duality,
power bases of degree $3$ over the fixed subfield, projective injectivity of the adjacent norm, and
concrete witnesses over $\mathbb{F}_{p^3}$ and $\mathbb{Q}[X]$.

## Main declarations

- `RingHom.cyclicTrace`, `RingHom.cyclicNorm`, `RingHom.IsOrderThreeEndo`,
  `RingHom.fixedSubring`, `RingHom.fixedSubfield`, `RingHom.adjNorm`, `RingHom.adjNormHom`,
  `RingHom.conjAdjNorm`, `RingHom.conjAdjNormHom`
- `RingHom.cyclicNorm_three_add`, `RingHom.cyclicNorm_three_sub_translation`,
  `RingHom.cyclicNorm_three_one_sub`,
  `RingHom.cyclicTrace_three_inv_sub_eq_cyclicNorm_three_one_sub`,
  `RingHom.cyclicTrace_three_mul_inv_eq_cyclicTrace_three_frobenius_sq_mul_adjNorm`
- `RingHom.frobeniusVandermonde`, `RingHom.lagrange_cyclicTrace_three_decomp`,
  `RingHom.lagrange_cyclicTrace_three_dual_decomp`, `RingHom.lagrange_cyclicTrace_three_mul`,
  `RingHom.linearIndependent_powers_of_notMem_fixedSubring`,
  `RingHom.linearIndependent_frobenius_adjNorm_of_notMem_fixedSubring`
- `RingHom.mem_fixedSubfield_of_adjNorm_mem_fixedSubfield`,
  `RingHom.div_mem_fixedSubfield_of_adjNorm_eq_mul`,
  `RingHom.powerBasisOfNotMemFixedSubfield`, `RingHom.finrank_fixedSubfield_eq_three`,
  `RingHom.exists_cyclicTrace_three_mul_ne_zero`,
  `RingHom.isOrderThreeEndo_frobenius_galoisField_three`,
  `RingHom.exists_notMem_fixedSubfield_frobenius_galoisField_three`,
  `RingHom.not_isOrderThreeEndo_comp_evalRingHom_zero`

## References

* Hassan Ou-azzou, Anna-Lena Horlemann, Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic
  Codes over Finite Fields*, arXiv:2507.17571 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace RingHom

/-! ### Cyclic traces, cyclic norms, order-three endomorphisms, and adjacent norms -/

section CommRing

variable {E : Type*} [CommRing E] (σ : E →+* E)

/-- The `r`-step cyclic trace `x ↦ ∑ i ∈ Finset.range r, (σ ^ i) x` bundled as `E →+ E`. -/
def cyclicTrace (r : ℕ) : E →+ E where
  toFun x := ∑ i ∈ Finset.range r, (σ ^ i) x
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- Evaluation formula for `RingHom.cyclicTrace`. -/
@[grind =]
lemma cyclicTrace_apply (r : ℕ) (x : E) :
    σ.cyclicTrace r x = ∑ i ∈ Finset.range r, (σ ^ i) x := rfl

/-- The `0`-step cyclic trace is the zero additive homomorphism. -/
@[simp, grind =]
lemma cyclicTrace_zero : σ.cyclicTrace 0 = 0 := by ext; simp [cyclicTrace_apply]

/-- The `1`-step cyclic trace is the identity additive homomorphism. -/
@[simp, grind =]
lemma cyclicTrace_one : σ.cyclicTrace 1 = AddMonoidHom.id E := by ext; simp [cyclicTrace_apply]

/-- Step recursion `cyclicTrace σ (r + 1) x = cyclicTrace σ r x + (σ ^ r) x`. -/
lemma cyclicTrace_succ (r : ℕ) (x : E) :
    σ.cyclicTrace (r + 1) x = σ.cyclicTrace r x + (σ ^ r) x :=
  Finset.sum_range_succ _ r

/-- Explicit `2`-step cyclic trace `cyclicTrace σ 2 x = x + σ x`. -/
lemma cyclicTrace_two (x : E) : σ.cyclicTrace 2 x = x + σ x := by
  rw [cyclicTrace_succ, cyclicTrace_one]; rfl

/-- Explicit `3`-step cyclic trace `cyclicTrace σ 3 x = x + σ x + σ (σ x)`. -/
lemma cyclicTrace_three (x : E) : σ.cyclicTrace 3 x = x + σ x + σ (σ x) := by
  rw [cyclicTrace_succ, cyclicTrace_two]; rfl

/-- If `(σ ^ r) x = x`, then `σ (σ.cyclicTrace r x) = σ.cyclicTrace r x`. -/
lemma apply_cyclicTrace_of_pow_apply_eq (r : ℕ) {x : E} (hx : (σ ^ r) x = x) :
    σ (σ.cyclicTrace r x) = σ.cyclicTrace r x := by
  have h1 : σ.cyclicTrace (r + 1) x = σ.cyclicTrace r x + x := by rw [cyclicTrace_succ, hx]
  have h2 : σ.cyclicTrace (r + 1) x = σ (σ.cyclicTrace r x) + x := by
    rw [cyclicTrace_apply, Finset.sum_range_succ', pow_zero, RingHom.one_def, RingHom.id_apply,
      cyclicTrace_apply, map_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; rfl
  exact add_right_cancel (h2.symm.trans h1)

/-- If `(σ ^ r) x = x`, then `σ.cyclicTrace r (σ x) = σ.cyclicTrace r x`. -/
lemma cyclicTrace_apply_of_pow_apply_eq (r : ℕ) {x : E} (hx : (σ ^ r) x = x) :
    σ.cyclicTrace r (σ x) = σ.cyclicTrace r x := by
  have h1 : σ.cyclicTrace (r + 1) x = σ.cyclicTrace r x + x := by rw [cyclicTrace_succ, hx]
  have h2 : σ.cyclicTrace (r + 1) x = σ.cyclicTrace r (σ x) + x := by
    rw [cyclicTrace_apply, Finset.sum_range_succ', pow_zero, RingHom.one_def, RingHom.id_apply,
      cyclicTrace_apply]; rfl
  exact add_right_cancel (h2.symm.trans h1)

/-- The `r`-step cyclic norm `x ↦ ∏ i ∈ Finset.range r, (σ ^ i) x` bundled as `E →* E`. -/
def cyclicNorm (r : ℕ) : E →* E where
  toFun x := ∏ i ∈ Finset.range r, (σ ^ i) x
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]

/-- Evaluation formula for `RingHom.cyclicNorm`. -/
@[grind =]
lemma cyclicNorm_apply (r : ℕ) (x : E) :
    σ.cyclicNorm r x = ∏ i ∈ Finset.range r, (σ ^ i) x := rfl

/-- The `0`-step cyclic norm is the constant-one monoid homomorphism. -/
@[simp, grind =]
lemma cyclicNorm_zero : σ.cyclicNorm 0 = 1 := by ext; simp [cyclicNorm_apply]

/-- The `1`-step cyclic norm is the identity monoid homomorphism. -/
@[simp, grind =]
lemma cyclicNorm_one : σ.cyclicNorm 1 = MonoidHom.id E := by ext; simp [cyclicNorm_apply]

/-- Step recursion `cyclicNorm σ (r + 1) x = cyclicNorm σ r x * (σ ^ r) x`. -/
lemma cyclicNorm_succ (r : ℕ) (x : E) :
    σ.cyclicNorm (r + 1) x = σ.cyclicNorm r x * (σ ^ r) x :=
  Finset.prod_range_succ _ r

/-- Explicit `2`-step cyclic norm `cyclicNorm σ 2 x = x * σ x`. -/
lemma cyclicNorm_two (x : E) : σ.cyclicNorm 2 x = x * σ x := by
  rw [cyclicNorm_succ, cyclicNorm_one]; rfl

/-- Explicit `3`-step cyclic norm `cyclicNorm σ 3 x = x * σ x * σ (σ x)`. -/
lemma cyclicNorm_three (x : E) : σ.cyclicNorm 3 x = x * σ x * σ (σ x) := by
  rw [cyclicNorm_succ, cyclicNorm_two]; rfl

/-- For `r ≠ 0`, `σ.cyclicNorm r 0 = 0`. -/
@[simp, grind =]
lemma cyclicNorm_map_zero {r : ℕ} (hr : r ≠ 0) : σ.cyclicNorm r 0 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [cyclicNorm_apply, Finset.prod_range_succ', pow_zero, RingHom.one_def, RingHom.id_apply,
    mul_zero]

/-- If `(σ ^ r) x = x`, then `σ (σ.cyclicNorm r x) = σ.cyclicNorm r x`. -/
lemma apply_cyclicNorm_of_pow_apply_eq (r : ℕ) {x : E} (hx : (σ ^ r) x = x) :
    σ (σ.cyclicNorm r x) = σ.cyclicNorm r x := by
  rcases r with _ | n
  · simp
  · rw [cyclicNorm_apply, map_prod]
    have hstep : ∏ i ∈ Finset.range (n + 1), σ ((σ ^ i) x) =
        (∏ i ∈ Finset.range n, (σ ^ (i + 1)) x) * (σ ^ (n + 1)) x := by
      rw [← Finset.prod_range_succ]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; rfl
    rw [hstep, hx, Finset.prod_range_succ']
    simp

/-- A ring endomorphism `σ : E →+* E` has order dividing `3` if `∀ x, σ (σ (σ x)) = x`. -/
def IsOrderThreeEndo : Prop :=
  ∀ x : E, σ (σ (σ x)) = x

/-- Definitional characterization of `RingHom.IsOrderThreeEndo`. -/
@[simp, grind =]
lemma isOrderThreeEndo_iff : σ.IsOrderThreeEndo ↔ ∀ x : E, σ (σ (σ x)) = x := Iff.rfl

/-- If `σ` has order dividing `3`, then `(σ ^ 3) x = x` for every `x : E`. -/
lemma IsOrderThreeEndo.pow_three_apply {σ : E →+* E} (hσ : σ.IsOrderThreeEndo) (x : E) :
    (σ ^ 3) x = x := by simpa [RingHom.coe_pow] using hσ x

/-- Characterization `σ.IsOrderThreeEndo ↔ σ ^ 3 = 1` in the endomorphism monoid of `E`. -/
lemma isOrderThreeEndo_iff_pow_three_eq_one : σ.IsOrderThreeEndo ↔ σ ^ 3 = 1 := by
  rw [isOrderThreeEndo_iff, RingHom.ext_iff]; simp [RingHom.coe_pow]

/-- `RingHom.id E` has order dividing `3`. -/
lemma isOrderThreeEndo_id : (RingHom.id E).IsOrderThreeEndo := fun _ ↦ rfl

/-- Conjugation of an order-`3` endomorphism by `e : E ≃+* F` preserves `IsOrderThreeEndo`. -/
lemma IsOrderThreeEndo.conj {F : Type*} [CommRing F] {σ : E →+* E}
    (hσ : σ.IsOrderThreeEndo) (e : E ≃+* F) :
    (e.toRingHom.comp (σ.comp e.symm.toRingHom)).IsOrderThreeEndo := fun y ↦ by
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    e.symm_apply_apply, hσ (e.symm y), e.apply_symm_apply]

/-- Equivalence invariance of `IsOrderThreeEndo` under conjugation by `e : E ≃+* F`. -/
lemma isOrderThreeEndo_conj_iff {F : Type*} [CommRing F] (e : E ≃+* F) :
    (e.toRingHom.comp (σ.comp e.symm.toRingHom)).IsOrderThreeEndo ↔ σ.IsOrderThreeEndo :=
  ⟨fun h ↦ by convert h.conj e.symm using 1; ext x; simp, fun h ↦ h.conj e⟩

/-- The fixed subring `{x : E | σ x = x}` defined via `RingHom.eqLocus`. -/
def fixedSubring : Subring E :=
  σ.eqLocus (RingHom.id E)

/-- Express `σ.fixedSubring` as the equalizer `σ.eqLocus (RingHom.id E)`. -/
@[grind =]
lemma fixedSubring_eq_eqLocus : σ.fixedSubring = σ.eqLocus (RingHom.id E) := rfl

/-- An element `x : E` lies in `σ.fixedSubring` if and only if `σ x = x`. -/
@[simp, grind =]
lemma mem_fixedSubring_iff {x : E} : x ∈ σ.fixedSubring ↔ σ x = x := Iff.rfl

/-- The adjacent norm `A_σ(x) = x * σ x`. -/
def adjNorm (x : E) : E := x * σ x

/-- Evaluation formula for `RingHom.adjNorm`. -/
@[grind =]
lemma adjNorm_apply (x : E) : σ.adjNorm x = x * σ x := rfl

/-- The conjugate adjacent norm `C_σ(x) = σ x * σ (σ x)`. -/
def conjAdjNorm (x : E) : E := σ x * σ (σ x)

/-- Evaluation formula for `RingHom.conjAdjNorm`. -/
@[grind =]
lemma conjAdjNorm_apply (x : E) : σ.conjAdjNorm x = σ x * σ (σ x) := rfl

/-- The adjacent norm coincides with the `2`-step cyclic norm. -/
@[grind =]
lemma adjNorm_eq_cyclicNorm_two (x : E) : σ.adjNorm x = σ.cyclicNorm 2 x :=
  (σ.cyclicNorm_two x).symm

/-- The conjugate adjacent norm is the `2`-step cyclic norm evaluated at `σ x`. -/
@[grind =]
lemma conjAdjNorm_eq_cyclicNorm_two_apply (x : E) : σ.conjAdjNorm x = σ.cyclicNorm 2 (σ x) :=
  (σ.cyclicNorm_two (σ x)).symm

/-- The adjacent norm maps `0` to `0`. -/
@[simp, grind =]
lemma adjNorm_zero : σ.adjNorm 0 = 0 := by simp [adjNorm_apply]

/-- The adjacent norm maps `1` to `1`. -/
@[simp, grind =]
lemma adjNorm_one : σ.adjNorm 1 = 1 := by simp [adjNorm_apply]

/-- Multiplicativity `σ.adjNorm (x * y) = σ.adjNorm x * σ.adjNorm y`. -/
lemma adjNorm_mul (x y : E) : σ.adjNorm (x * y) = σ.adjNorm x * σ.adjNorm y := by
  simp only [adjNorm_eq_cyclicNorm_two, map_mul]

/-- `RingHom.adjNorm` bundled as `E →*₀ E`. -/
def adjNormHom : E →*₀ E where
  toFun := σ.adjNorm
  map_zero' := σ.adjNorm_zero
  map_one' := σ.adjNorm_one
  map_mul' := σ.adjNorm_mul

/-- Evaluation of `σ.adjNormHom` agrees with `σ.adjNorm`. -/
@[simp, grind =]
lemma adjNormHom_apply (x : E) : σ.adjNormHom x = σ.adjNorm x := rfl

/-- The conjugate adjacent norm maps `0` to `0`. -/
@[simp, grind =]
lemma conjAdjNorm_zero : σ.conjAdjNorm 0 = 0 := by simp [conjAdjNorm_apply]

/-- The conjugate adjacent norm maps `1` to `1`. -/
@[simp, grind =]
lemma conjAdjNorm_one : σ.conjAdjNorm 1 = 1 := by simp [conjAdjNorm_apply]

/-- Multiplicativity `σ.conjAdjNorm (x * y) = σ.conjAdjNorm x * σ.conjAdjNorm y`. -/
lemma conjAdjNorm_mul (x y : E) : σ.conjAdjNorm (x * y) = σ.conjAdjNorm x * σ.conjAdjNorm y := by
  simp only [conjAdjNorm_eq_cyclicNorm_two_apply, map_mul]

/-- `RingHom.conjAdjNorm` bundled as `E →*₀ E`. -/
def conjAdjNormHom : E →*₀ E where
  toFun := σ.conjAdjNorm
  map_zero' := σ.conjAdjNorm_zero
  map_one' := σ.conjAdjNorm_one
  map_mul' := σ.conjAdjNorm_mul

/-- Evaluation of `σ.conjAdjNormHom` agrees with `σ.conjAdjNorm`. -/
@[simp, grind =]
lemma conjAdjNormHom_apply (x : E) : σ.conjAdjNormHom x = σ.conjAdjNorm x := rfl

/-- Factorization `x * σ.conjAdjNorm x = σ.cyclicNorm 3 x`. -/
lemma mul_conjAdjNorm (x : E) : x * σ.conjAdjNorm x = σ.cyclicNorm 3 x := by
  rw [cyclicNorm_three, conjAdjNorm]; ring

/-- Commuted factorization `σ.conjAdjNorm x * x = σ.cyclicNorm 3 x`. -/
lemma conjAdjNorm_mul_self (x : E) : σ.conjAdjNorm x * x = σ.cyclicNorm 3 x := by
  rw [mul_comm, mul_conjAdjNorm]

variable {σ}

/-- `σ (σ.adjNorm x) = σ.conjAdjNorm x`. -/
lemma apply_adjNorm (x : E) : σ (σ.adjNorm x) = σ.conjAdjNorm x := by
  simp [adjNorm_apply, conjAdjNorm_apply]

/-- For order-`3` `σ`, `σ (σ (σ.conjAdjNorm x)) = σ.adjNorm x`. -/
lemma apply_apply_conjAdjNorm (hσ : σ.IsOrderThreeEndo) (x : E) :
    σ (σ (σ.conjAdjNorm x)) = σ.adjNorm x := by
  simp only [conjAdjNorm_apply, adjNorm_apply, map_mul, hσ x]

/-- For order-`3` `σ`, `σ.cyclicTrace 3 x ∈ σ.fixedSubring`. -/
lemma cyclicTrace_three_mem_fixedSubring (hσ : σ.IsOrderThreeEndo) (x : E) :
    σ.cyclicTrace 3 x ∈ σ.fixedSubring :=
  σ.apply_cyclicTrace_of_pow_apply_eq 3 (hσ.pow_three_apply x)

/-- For order-`3` `σ`, `σ.cyclicNorm 3 x ∈ σ.fixedSubring`. -/
lemma cyclicNorm_three_mem_fixedSubring (hσ : σ.IsOrderThreeEndo) (x : E) :
    σ.cyclicNorm 3 x ∈ σ.fixedSubring :=
  σ.apply_cyclicNorm_of_pow_apply_eq 3 (hσ.pow_three_apply x)

/-- For order-`3` `σ`, `σ.cyclicTrace 3 (σ (σ x)) = σ.cyclicTrace 3 x`. -/
lemma cyclicTrace_three_apply_apply (hσ : σ.IsOrderThreeEndo) (x : E) :
    σ.cyclicTrace 3 (σ (σ x)) = σ.cyclicTrace 3 x :=
  (σ.cyclicTrace_apply_of_pow_apply_eq 3 (hσ.pow_three_apply (σ x))).trans
    (σ.cyclicTrace_apply_of_pow_apply_eq 3 (hσ.pow_three_apply x))

/-- On `σ.fixedSubring`, `σ.adjNorm a = a ^ 2`. -/
lemma adjNorm_of_mem_fixedSubring {a : E} (ha : a ∈ σ.fixedSubring) :
    σ.adjNorm a = a ^ 2 := by
  have ha' : σ a = a := ha
  simp only [adjNorm_apply, ha']; ring

/-- On `σ.fixedSubring`, `σ.conjAdjNorm a = a ^ 2`. -/
lemma conjAdjNorm_of_mem_fixedSubring {a : E} (ha : a ∈ σ.fixedSubring) :
    σ.conjAdjNorm a = a ^ 2 := by
  have ha' : σ a = a := ha
  simp only [conjAdjNorm_apply, ha']; ring

/-- Sum expansion of the `3`-step cyclic norm `σ.cyclicNorm 3 (x + y)`. -/
theorem cyclicNorm_three_add (hσ : σ.IsOrderThreeEndo) (x y : E) :
    σ.cyclicNorm 3 (x + y) =
      σ.cyclicNorm 3 x + σ.cyclicTrace 3 (σ (σ y) * σ.adjNorm x) +
        σ.cyclicTrace 3 (σ.conjAdjNorm y * x) + σ.cyclicNorm 3 y := by
  simp only [cyclicNorm_three, cyclicTrace_three, adjNorm_apply, conjAdjNorm_apply, map_add,
    map_mul, hσ x, hσ y]
  ring

/-- Translation identity under `x ↦ x - β` for `σ.cyclicNorm 3` and `σ.cyclicTrace 3`. -/
theorem cyclicNorm_three_sub_translation (hσ : σ.IsOrderThreeEndo) (x β γ δ : E) :
    σ.cyclicNorm 3 (x - β) + σ.cyclicTrace 3 (σ (σ β) * σ.adjNorm (x - β)) +
        σ.cyclicTrace 3 (γ * (x - β)) + δ =
      σ.cyclicNorm 3 x + σ.cyclicTrace 3 ((γ - σ.conjAdjNorm β) * x) +
        (δ + 2 * σ.cyclicNorm 3 β - σ.cyclicTrace 3 (γ * β)) := by
  simp only [cyclicNorm_three, cyclicTrace_three, adjNorm_apply, conjAdjNorm_apply, map_sub,
    map_mul, hσ x, hσ β]
  ring

/-- Expansion `σ.cyclicNorm 3 (1 - x) = 1 - Tr_3(x) + Tr_3(adjNorm x) - Norm_3(x)`. -/
theorem cyclicNorm_three_one_sub (hσ : σ.IsOrderThreeEndo) (x : E) :
    σ.cyclicNorm 3 (1 - x) =
      1 - σ.cyclicTrace 3 x + σ.cyclicTrace 3 (σ.adjNorm x) - σ.cyclicNorm 3 x := by
  simp only [cyclicNorm_three, cyclicTrace_three, adjNorm_apply, map_sub, map_one, map_mul, hσ x]
  ring

/-- When `σ.cyclicNorm 3 x = 1`, `σ.cyclicTrace 3 (σ.adjNorm x - x) = σ.cyclicNorm 3 (1 - x)`. -/
theorem cyclicTrace_three_adjNorm_sub_eq_cyclicNorm_three_one_sub (hσ : σ.IsOrderThreeEndo) {x : E}
    (hx : σ.cyclicNorm 3 x = 1) :
    σ.cyclicTrace 3 (σ.adjNorm x - x) = σ.cyclicNorm 3 (1 - x) := by
  rw [cyclicNorm_three_one_sub hσ x, hx, map_sub]; ring

/-- If `σ^3 = id` and `w ∉ σ.fixedSubring`, then `σ w ≠ σ (σ w)`. -/
lemma apply_ne_apply_apply_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubring) : σ w ≠ σ (σ w) := fun h ↦ hw <| by
  have h1 : σ (σ (σ w)) = σ (σ (σ (σ w))) := congr_arg (fun t ↦ σ (σ t)) h
  rw [hσ w] at h1; exact h1.symm

/-- If `σ^3 = id` and `w ∉ σ.fixedSubring`, then `σ (σ w) ≠ w`. -/
lemma apply_apply_ne_self_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubring) : σ (σ w) ≠ w := fun h ↦ hw <| by
  have h1 := congr_arg σ h
  rw [hσ w] at h1; exact h1.symm

/-- If `σ^3 = id` and `w ∉ σ.fixedSubring`, then `σ (σ w) ∉ σ.fixedSubring`. -/
lemma apply_apply_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubring) : σ (σ w) ∉ σ.fixedSubring := by
  rw [mem_fixedSubring_iff, hσ w]
  exact Ne.symm (apply_apply_ne_self_of_notMem_fixedSubring hσ hw)

/-- Multiplying `a + b * (z + σ z) + c * adjNorm z = 0` by `σ (σ z)` gives a quadratic relation. -/
lemma quad_frobenius_comb_eq_zero {z a b c : E}
    (h : a + b * (z + σ z) + c * σ.adjNorm z = 0) :
    -b * (σ (σ z)) ^ 2 + (a + b * σ.cyclicTrace 3 z) * σ (σ z) + c * σ.cyclicNorm 3 z = 0 := by
  calc -b * (σ (σ z)) ^ 2 + (a + b * σ.cyclicTrace 3 z) * σ (σ z) + c * σ.cyclicNorm 3 z
    _ = (a + b * (z + σ z) + c * σ.adjNorm z) * σ (σ z) := by
        simp only [cyclicTrace_three, cyclicNorm_three, adjNorm]; ring
    _ = 0 := by rw [h, zero_mul]

variable (σ) in
/-- Cubic Vandermonde determinant `(w - σ w) * (σ w - σ (σ w)) * (σ (σ w) - w)`. -/
def frobeniusVandermonde (w : E) : E :=
  (w - σ w) * (σ w - σ (σ w)) * (σ (σ w) - w)

variable (σ) in
/-- Evaluation formula for `RingHom.frobeniusVandermonde`. -/
@[grind =]
lemma frobeniusVandermonde_apply (w : E) :
    σ.frobeniusVandermonde w = (w - σ w) * (σ w - σ (σ w)) * (σ (σ w) - w) := rfl

/-- For order-`3` `σ`, `σ.frobeniusVandermonde w ∈ σ.fixedSubring`. -/
lemma frobeniusVandermonde_mem_fixedSubring (hσ : σ.IsOrderThreeEndo) (w : E) :
    σ.frobeniusVandermonde w ∈ σ.fixedSubring := by
  simp only [mem_fixedSubring_iff, frobeniusVandermonde, map_mul, map_sub, hσ w]; ring

/-- Lagrange trace-decomposition identity expressing `-Δ_σ(w) * x` in `{w^2, w, 1}`. -/
theorem lagrange_cyclicTrace_three_decomp (hσ : σ.IsOrderThreeEndo) (w x : E) :
    σ.cyclicTrace 3 (x * (σ w - σ (σ w))) * w ^ 2 +
        σ.cyclicTrace 3 (x * ((σ (σ w)) ^ 2 - (σ w) ^ 2)) * w +
        σ.cyclicTrace 3 (x * σ w * σ (σ w) * (σ w - σ (σ w))) =
      -σ.frobeniusVandermonde w * x := by
  simp only [cyclicTrace_three, frobeniusVandermonde, map_sub, map_mul, map_pow, hσ w]; ring

variable (σ) in
/-- Dual Lagrange identity expressing `-Δ_σ(w) * x` in the trace-dual basis to `{w^2, w, 1}`. -/
theorem lagrange_cyclicTrace_three_dual_decomp (w x : E) :
    σ.cyclicTrace 3 (x * w ^ 2) * (σ w - σ (σ w)) +
        σ.cyclicTrace 3 (x * w) * ((σ (σ w)) ^ 2 - (σ w) ^ 2) +
        σ.cyclicTrace 3 x * (σ w * σ (σ w) * (σ w - σ (σ w))) =
      -σ.frobeniusVandermonde w * x := by
  simp only [cyclicTrace_three, frobeniusVandermonde, map_mul, map_pow]; ring

/-- Bilinear Lagrange trace pairing identity on `a, b : E`. -/
theorem lagrange_cyclicTrace_three_mul (hσ : σ.IsOrderThreeEndo) (w a b : E) :
    σ.cyclicTrace 3 (a * (σ w - σ (σ w))) * σ.cyclicTrace 3 (b * w ^ 2) +
        σ.cyclicTrace 3 (a * ((σ (σ w)) ^ 2 - (σ w) ^ 2)) * σ.cyclicTrace 3 (b * w) +
        σ.cyclicTrace 3 (a * σ w * σ (σ w) * (σ w - σ (σ w))) * σ.cyclicTrace 3 b =
      -σ.frobeniusVandermonde w * σ.cyclicTrace 3 (a * b) := by
  simp only [cyclicTrace_three, frobeniusVandermonde, map_sub, map_mul, map_pow, hσ w]; ring

end CommRing

/-! ### Integral domain zero-divisor criteria and Vandermonde linear independence -/

section IsDomain

variable {E : Type*} [CommRing E] [IsDomain E] {σ : E →+* E}

/-- Over a domain with `σ` injective and `r ≠ 0`, `σ.cyclicNorm r x = 0 ↔ x = 0`. -/
@[simp, grind =]
lemma cyclicNorm_eq_zero_iff (hσ : Function.Injective σ) {r : ℕ} (hr : r ≠ 0) {x : E} :
    σ.cyclicNorm r x = 0 ↔ x = 0 := by
  have hpow (i : ℕ) (hi : (σ ^ i) x = 0) : x = 0 := by
    induction i with
    | zero => simpa using hi
    | succ i ih => rw [pow_succ'] at hi; exact ih ((map_eq_zero_iff σ hσ).mp hi)
  rw [cyclicNorm_apply, Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨i, _, hi⟩ ↦ hpow i hi,
    fun h0 ↦ ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hr), by simp [h0]⟩⟩

/-- Over a domain with `σ` injective, `σ.adjNorm x = 0 ↔ x = 0`. -/
@[simp, grind =]
lemma adjNorm_eq_zero_iff (hσ : Function.Injective σ) {x : E} :
    σ.adjNorm x = 0 ↔ x = 0 := by
  rw [adjNorm_eq_cyclicNorm_two, cyclicNorm_eq_zero_iff hσ (by decide)]

/-- Over a domain with `σ` injective, `σ.conjAdjNorm x = 0 ↔ x = 0`. -/
@[simp, grind =]
lemma conjAdjNorm_eq_zero_iff (hσ : Function.Injective σ) {x : E} :
    σ.conjAdjNorm x = 0 ↔ x = 0 := by
  rw [conjAdjNorm_eq_cyclicNorm_two_apply, cyclicNorm_eq_zero_iff hσ (by decide),
    map_eq_zero_iff σ hσ]

/-- Leading coefficient vanishing in `A * w^2 + B * w + C = 0` over `σ.fixedSubring` (`w ∉ E^σ`). -/
theorem quad_lead_eq_zero_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w A B C : E}
    (hw : w ∉ σ.fixedSubring) (hA : A ∈ σ.fixedSubring) (hB : B ∈ σ.fixedSubring)
    (hC : C ∈ σ.fixedSubring) (h0 : A * w ^ 2 + B * w + C = 0) : A = 0 := by
  have hA' : σ A = A := hA; have hB' : σ B = B := hB; have hC' : σ C = C := hC
  have h1 : A * (σ w) ^ 2 + B * σ w + C = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero, hA', hB', hC'] using congr_arg σ h0
  have h2 : A * (σ (σ w)) ^ 2 + B * σ (σ w) + C = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero, hA', hB', hC'] using congr_arg σ h1
  have hvand : -A * (w - σ w) * (σ w - σ (σ w)) * (σ (σ w) - w) = 0 := by
    calc -A * (w - σ w) * (σ w - σ (σ w)) * (σ (σ w) - w)
      _ = (A * w ^ 2 + B * w + C) * (σ w - σ (σ w)) +
            (A * (σ w) ^ 2 + B * σ w + C) * (σ (σ w) - w) +
            (A * (σ (σ w)) ^ 2 + B * σ (σ w) + C) * (w - σ w) := by ring
      _ = 0 := by rw [h0, h1, h2]; ring
  have hw01 : w - σ w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have hw12 : σ w - σ (σ w) ≠ 0 :=
    sub_ne_zero.mpr (apply_ne_apply_apply_of_notMem_fixedSubring hσ hw)
  have hw20 : σ (σ w) - w ≠ 0 :=
    sub_ne_zero.mpr (apply_apply_ne_self_of_notMem_fixedSubring hσ hw)
  have h1' := (mul_eq_zero.mp hvand).resolve_right hw20
  have h2' := (mul_eq_zero.mp h1').resolve_right hw12
  exact neg_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hw01)

/-- Linear coefficient vanishing in `A * w^2 + B * w + C = 0` over `σ.fixedSubring` (`w ∉ E^σ`). -/
theorem quad_linear_eq_zero_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w A B C : E}
    (hw : w ∉ σ.fixedSubring) (hA : A ∈ σ.fixedSubring) (hB : B ∈ σ.fixedSubring)
    (hC : C ∈ σ.fixedSubring) (h0 : A * w ^ 2 + B * w + C = 0) : B = 0 := by
  have hA0 := quad_lead_eq_zero_of_notMem_fixedSubring hσ hw hA hB hC h0
  have h0' : B * w + C = 0 := by rw [hA0, zero_mul, zero_add] at h0; exact h0
  have hB' : σ B = B := hB; have hC' : σ C = C := hC
  have h1 : B * σ w + C = 0 := by
    simpa only [map_add, map_mul, map_zero, hB', hC'] using congr_arg σ h0'
  have hdiff : B * (w - σ w) = 0 := by linear_combination h0' - h1
  exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr (Ne.symm hw))

/-- Constant coefficient vanishing in `A * w^2 + B * w + C = 0` over `σ.fixedSubring`. -/
theorem quad_const_eq_zero_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w A B C : E}
    (hw : w ∉ σ.fixedSubring) (hA : A ∈ σ.fixedSubring) (hB : B ∈ σ.fixedSubring)
    (hC : C ∈ σ.fixedSubring) (h0 : A * w ^ 2 + B * w + C = 0) : C = 0 := by
  have hA0 := quad_lead_eq_zero_of_notMem_fixedSubring hσ hw hA hB hC h0
  have hB0 := quad_linear_eq_zero_of_notMem_fixedSubring hσ hw hA hB hC h0
  linear_combination h0 - w ^ 2 * hA0 - w * hB0

/-- Over a domain, `![1, w, w ^ 2]` is `σ.fixedSubring`-linearly independent for `w ∉ E^σ`. -/
theorem linearIndependent_powers_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubring) : LinearIndependent σ.fixedSubring ![1, w, w ^ 2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_three] at hg
  have h0 : (g 2 : E) * w ^ 2 + (g 1 : E) * w + (g 0 : E) = 0 := by
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Subring.smul_def, smul_eq_mul, mul_one] at hg
    linear_combination hg
  fin_cases i
  · exact Subtype.ext (quad_const_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property
      (g 1).property (g 0).property h0)
  · exact Subtype.ext (quad_linear_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property
      (g 1).property (g 0).property h0)
  · exact Subtype.ext (quad_lead_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property (g 1).property
      (g 0).property h0)

/-- Vanishing of `b` in `a + b * (z + σ z) + c * adjNorm z = 0` over `σ.fixedSubring`. -/
theorem linear_eq_zero_of_linear_comb_frobenius_adjNorm (hσ : σ.IsOrderThreeEndo) {z a b c : E}
    (hz : z ∉ σ.fixedSubring) (ha : a ∈ σ.fixedSubring) (hb : b ∈ σ.fixedSubring)
    (hc : c ∈ σ.fixedSubring) (h : a + b * (z + σ z) + c * σ.adjNorm z = 0) : b = 0 :=
  neg_eq_zero.mp (quad_lead_eq_zero_of_notMem_fixedSubring hσ
    (apply_apply_notMem_fixedSubring hσ hz) (σ.fixedSubring.neg_mem hb)
    (σ.fixedSubring.add_mem ha
      (σ.fixedSubring.mul_mem hb (cyclicTrace_three_mem_fixedSubring hσ z)))
    (σ.fixedSubring.mul_mem hc (cyclicNorm_three_mem_fixedSubring hσ z))
    (quad_frobenius_comb_eq_zero h))

/-- Vanishing of `a` in `a + b * (z + σ z) + c * adjNorm z = 0` over `σ.fixedSubring`. -/
theorem const_eq_zero_of_linear_comb_frobenius_adjNorm (hσ : σ.IsOrderThreeEndo) {z a b c : E}
    (hz : z ∉ σ.fixedSubring) (ha : a ∈ σ.fixedSubring) (hb : b ∈ σ.fixedSubring)
    (hc : c ∈ σ.fixedSubring) (h : a + b * (z + σ z) + c * σ.adjNorm z = 0) : a = 0 := by
  have hb0 := linear_eq_zero_of_linear_comb_frobenius_adjNorm hσ hz ha hb hc h
  have hlin := quad_linear_eq_zero_of_notMem_fixedSubring hσ (apply_apply_notMem_fixedSubring hσ hz)
    (σ.fixedSubring.neg_mem hb)
    (σ.fixedSubring.add_mem ha
      (σ.fixedSubring.mul_mem hb (cyclicTrace_three_mem_fixedSubring hσ z)))
    (σ.fixedSubring.mul_mem hc (cyclicNorm_three_mem_fixedSubring hσ z))
    (quad_frobenius_comb_eq_zero h)
  rwa [hb0, zero_mul, add_zero] at hlin

/-- Vanishing of `c` in `a + b * (z + σ z) + c * adjNorm z = 0` over `σ.fixedSubring`. -/
theorem adjNorm_coeff_eq_zero_of_linear_comb_frobenius_adjNorm (hσ : σ.IsOrderThreeEndo)
    {z a b c : E} (hz : z ∉ σ.fixedSubring) (ha : a ∈ σ.fixedSubring) (hb : b ∈ σ.fixedSubring)
    (hc : c ∈ σ.fixedSubring) (h : a + b * (z + σ z) + c * σ.adjNorm z = 0) : c = 0 := by
  have hconst := quad_const_eq_zero_of_notMem_fixedSubring hσ
    (apply_apply_notMem_fixedSubring hσ hz) (σ.fixedSubring.neg_mem hb)
    (σ.fixedSubring.add_mem ha
      (σ.fixedSubring.mul_mem hb (cyclicTrace_three_mem_fixedSubring hσ z)))
    (σ.fixedSubring.mul_mem hc (cyclicNorm_three_mem_fixedSubring hσ z))
    (quad_frobenius_comb_eq_zero h)
  have hz0 : z ≠ 0 := fun h0 ↦ hz (h0 ▸ σ.fixedSubring.zero_mem)
  have hinj : Function.Injective σ :=
    Function.LeftInverse.injective (g := fun x ↦ σ (σ x)) fun x ↦ hσ x
  exact (mul_eq_zero.mp hconst).resolve_right
    ((σ.cyclicNorm_eq_zero_iff hinj (by decide)).not.mpr hz0)

/-- Over a domain, `![1, z + σ z, σ.adjNorm z]` is `σ.fixedSubring`-linearly independent
for `z ∉ E^σ`. -/
theorem linearIndependent_frobenius_adjNorm_of_notMem_fixedSubring (hσ : σ.IsOrderThreeEndo)
    {z : E} (hz : z ∉ σ.fixedSubring) :
    LinearIndependent σ.fixedSubring ![1, z + σ z, σ.adjNorm z] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_three] at hg
  have h0 : (g 0 : E) + (g 1 : E) * (z + σ z) + (g 2 : E) * σ.adjNorm z = 0 := by
    simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Subring.smul_def, smul_eq_mul, mul_one] using hg
  fin_cases i
  · exact Subtype.ext
      (const_eq_zero_of_linear_comb_frobenius_adjNorm hσ hz (g 0).property (g 1).property
        (g 2).property h0)
  · exact Subtype.ext
      (linear_eq_zero_of_linear_comb_frobenius_adjNorm hσ hz (g 0).property (g 1).property
        (g 2).property h0)
  · exact Subtype.ext
      (adjNorm_coeff_eq_zero_of_linear_comb_frobenius_adjNorm hσ hz (g 0).property (g 1).property
        (g 2).property h0)

/-- Over a domain, `σ.frobeniusVandermonde w ≠ 0` when `σ^3 = id` and `w ∉ σ.fixedSubring`. -/
lemma frobeniusVandermonde_ne_zero (hσ : σ.IsOrderThreeEndo) {w : E} (hw : w ∉ σ.fixedSubring) :
    σ.frobeniusVandermonde w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hw))
    (sub_ne_zero.mpr (apply_ne_apply_apply_of_notMem_fixedSubring hσ hw)))
    (sub_ne_zero.mpr (apply_apply_ne_self_of_notMem_fixedSubring hσ hw))

end IsDomain

/-! ### Field unit-norm inversion, projective injectivity, and degree-three power basis -/

section Field

variable {E : Type*} [Field E] {σ : E →+* E}

variable (σ) in
/-- The fixed subfield `{x : E | σ x = x}` defined via `RingHom.eqLocusField`. -/
def fixedSubfield : Subfield E :=
  σ.eqLocusField (RingHom.id E)

variable (σ) in
/-- Express `σ.fixedSubfield` as the equalizer `σ.eqLocusField (RingHom.id E)`. -/
@[grind =]
lemma fixedSubfield_eq_eqLocusField : σ.fixedSubfield = σ.eqLocusField (RingHom.id E) := rfl

/-- An element `x : E` lies in `σ.fixedSubfield` if and only if `σ x = x`. -/
@[simp, grind =]
lemma mem_fixedSubfield_iff {x : E} : x ∈ σ.fixedSubfield ↔ σ x = x := Iff.rfl

/-- Membership in `σ.fixedSubfield` coincides with membership in `σ.fixedSubring`. -/
lemma mem_fixedSubfield_iff_mem_fixedSubring {x : E} :
    x ∈ σ.fixedSubfield ↔ x ∈ σ.fixedSubring := Iff.rfl

variable (σ) in
/-- Over a field, `σ.adjNorm x⁻¹ = (σ.adjNorm x)⁻¹`. -/
@[simp, grind =]
lemma adjNorm_inv (x : E) : σ.adjNorm x⁻¹ = (σ.adjNorm x)⁻¹ := by
  simp only [adjNorm_apply, map_inv₀]; ring

variable (σ) in
/-- Over a field, `σ.conjAdjNorm x⁻¹ = (σ.conjAdjNorm x)⁻¹`. -/
@[simp, grind =]
lemma conjAdjNorm_inv (x : E) : σ.conjAdjNorm x⁻¹ = (σ.conjAdjNorm x)⁻¹ := by
  simp only [conjAdjNorm_apply, map_inv₀]; ring

/-- If `σ.cyclicNorm 3 x = 1`, then `x⁻¹ = σ.conjAdjNorm x`. -/
theorem inv_eq_conjAdjNorm_of_cyclicNorm_three_eq_one {x : E} (hx : σ.cyclicNorm 3 x = 1) :
    x⁻¹ = σ.conjAdjNorm x :=
  inv_eq_of_mul_eq_one_right ((σ.mul_conjAdjNorm x).trans hx)

/-- If `σ^3 = id` and `σ.cyclicNorm 3 x = 1`, then `σ (σ x⁻¹) = σ.adjNorm x`. -/
lemma apply_apply_inv_eq_adjNorm_of_cyclicNorm_three_eq_one (hσ : σ.IsOrderThreeEndo) {x : E}
    (hx : σ.cyclicNorm 3 x = 1) : σ (σ x⁻¹) = σ.adjNorm x := by
  rw [inv_eq_conjAdjNorm_of_cyclicNorm_three_eq_one hx, apply_apply_conjAdjNorm hσ]

/-- If `σ^3 = id` and `σ.cyclicNorm 3 x = 1`, then `Tr_3(x⁻¹) = Tr_3(adjNorm x)`. -/
lemma cyclicTrace_three_inv_eq_of_cyclicNorm_three_eq_one (hσ : σ.IsOrderThreeEndo) {x : E}
    (hx : σ.cyclicNorm 3 x = 1) : σ.cyclicTrace 3 x⁻¹ = σ.cyclicTrace 3 (σ.adjNorm x) := by
  rw [← apply_apply_inv_eq_adjNorm_of_cyclicNorm_three_eq_one hσ hx,
    cyclicTrace_three_apply_apply hσ]

/-- If `σ^3 = id` and `σ.cyclicNorm 3 x = 1`, then `Tr_3(x⁻¹ - x) = Norm_3(1 - x)`. -/
theorem cyclicTrace_three_inv_sub_eq_cyclicNorm_three_one_sub (hσ : σ.IsOrderThreeEndo) {x : E}
    (hx : σ.cyclicNorm 3 x = 1) : σ.cyclicTrace 3 (x⁻¹ - x) = σ.cyclicNorm 3 (1 - x) := by
  rw [map_sub, cyclicTrace_three_inv_eq_of_cyclicNorm_three_eq_one hσ hx, ← map_sub,
    cyclicTrace_three_adjNorm_sub_eq_cyclicNorm_three_one_sub hσ hx]

/-- If `σ^3 = id` and `σ.cyclicNorm 3 x = 1`, then `Tr_3(u * x⁻¹) = Tr_3(σ^2(u) * adjNorm x)`. -/
theorem cyclicTrace_three_mul_inv_eq_cyclicTrace_three_frobenius_sq_mul_adjNorm
    (hσ : σ.IsOrderThreeEndo) (u : E) {x : E} (hx : σ.cyclicNorm 3 x = 1) :
    σ.cyclicTrace 3 (u * x⁻¹) = σ.cyclicTrace 3 (σ (σ u) * σ.adjNorm x) := by
  rw [inv_eq_conjAdjNorm_of_cyclicNorm_three_eq_one hx,
    ← cyclicTrace_three_apply_apply hσ (u * σ.conjAdjNorm x)]
  simp only [map_mul, apply_apply_conjAdjNorm hσ]

/-- Over a field with `σ^3 = id`, `σ.adjNorm u ∈ σ.fixedSubfield` implies `u ∈ σ.fixedSubfield`. -/
theorem mem_fixedSubfield_of_adjNorm_mem_fixedSubfield (hσ : σ.IsOrderThreeEndo) {u : E}
    (hu : σ.adjNorm u ∈ σ.fixedSubfield) : u ∈ σ.fixedSubfield := by
  by_cases hu0 : u = 0
  · exact hu0 ▸ σ.fixedSubfield.zero_mem
  · have hu' : σ (σ.adjNorm u) = σ.adjNorm u := hu
    have hmul : u * σ.adjNorm u = σ.cyclicNorm 3 u := by
      rw [← hu', apply_adjNorm, σ.mul_conjAdjNorm]
    have hadj0 : σ.adjNorm u ≠ 0 := (adjNorm_eq_zero_iff σ.injective).not.mpr hu0
    rw [(eq_div_iff hadj0).mpr hmul]
    exact σ.fixedSubfield.div_mem (cyclicNorm_three_mem_fixedSubring hσ u) hu

/-- Projective injectivity of `σ.adjNorm`: if `v ≠ 0`, `c ∈ E^σ`, and `adjNorm u = c * adjNorm v`,
then `u / v ∈ σ.fixedSubfield`. -/
theorem div_mem_fixedSubfield_of_adjNorm_eq_mul (hσ : σ.IsOrderThreeEndo) {u v c : E}
    (hv : v ≠ 0) (hc : c ∈ σ.fixedSubfield) (h : σ.adjNorm u = c * σ.adjNorm v) :
    u / v ∈ σ.fixedSubfield := by
  refine mem_fixedSubfield_of_adjNorm_mem_fixedSubfield hσ ?_
  have hvadj : σ.adjNorm v ≠ 0 := (adjNorm_eq_zero_iff σ.injective).not.mpr hv
  have hdiv : σ.adjNorm (u / v) = c := by
    calc σ.adjNorm (u / v)
        = σ.adjNorm u / σ.adjNorm v := by simp only [adjNorm_apply, map_div₀]; ring
      _ = c := by rw [h, mul_div_cancel_right₀ c hvadj]
  exact hdiv ▸ hc

/-- Over a field, `![1, w, w ^ 2]` is `σ.fixedSubfield`-linearly independent for `w ∉ E^σ`. -/
theorem linearIndependent_powers_of_notMem_fixedSubfield (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) : LinearIndependent σ.fixedSubfield ![1, w, w ^ 2] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_three] at hg
  have h0 : (g 2 : E) * w ^ 2 + (g 1 : E) * w + (g 0 : E) = 0 := by
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Subfield.smul_def, smul_eq_mul, mul_one] at hg
    linear_combination hg
  fin_cases i
  · exact Subtype.ext (quad_const_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property
      (g 1).property (g 0).property h0)
  · exact Subtype.ext (quad_linear_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property
      (g 1).property (g 0).property h0)
  · exact Subtype.ext (quad_lead_eq_zero_of_notMem_fixedSubring hσ hw (g 2).property (g 1).property
      (g 0).property h0)

/-- Over a field, `{1, w, w^2}` spans `E` over `σ.fixedSubfield` when `σ^3 = id` and `w ∉ E^σ`. -/
theorem span_powers_eq_top_of_notMem_fixedSubfield (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) :
    Submodule.span σ.fixedSubfield (Set.range ![1, w, w ^ 2]) = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hΔ0 : σ.frobeniusVandermonde w ≠ 0 := frobeniusVandermonde_ne_zero hσ hw
  have hΔmem : σ.frobeniusVandermonde w ∈ σ.fixedSubfield :=
    frobeniusVandermonde_mem_fixedSubring hσ w
  let c0 : σ.fixedSubfield :=
    ⟨-(σ.cyclicTrace 3 (x * σ w * σ (σ w) * (σ w - σ (σ w))) / σ.frobeniusVandermonde w),
      σ.fixedSubfield.neg_mem
        (σ.fixedSubfield.div_mem (cyclicTrace_three_mem_fixedSubring hσ _) hΔmem)⟩
  let c1 : σ.fixedSubfield :=
    ⟨-(σ.cyclicTrace 3 (x * ((σ (σ w)) ^ 2 - (σ w) ^ 2)) / σ.frobeniusVandermonde w),
      σ.fixedSubfield.neg_mem
        (σ.fixedSubfield.div_mem (cyclicTrace_three_mem_fixedSubring hσ _) hΔmem)⟩
  let c2 : σ.fixedSubfield :=
    ⟨-(σ.cyclicTrace 3 (x * (σ w - σ (σ w))) / σ.frobeniusVandermonde w),
      σ.fixedSubfield.neg_mem
        (σ.fixedSubfield.div_mem (cyclicTrace_three_mem_fixedSubring hσ _) hΔmem)⟩
  have hx : x = c0 • (1 : E) + c1 • w + c2 • w ^ 2 := by
    have hlag := lagrange_cyclicTrace_three_decomp hσ w x
    simp only [c0, c1, c2, Subfield.smul_def, smul_eq_mul]
    field_simp [hΔ0]; linear_combination hlag
  rw [hx]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ c0 (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c1 (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ c2 (Submodule.subset_span ⟨2, rfl⟩))

variable (σ) in
/-- Power basis `(1, w, w^2)` of `E` over `σ.fixedSubfield` for `σ^3 = id` and `w ∉ E^σ`. -/
noncomputable def powerBasisOfNotMemFixedSubfield (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) : Module.Basis (Fin 3) σ.fixedSubfield E :=
  Module.Basis.mk (linearIndependent_powers_of_notMem_fixedSubfield hσ hw)
    (span_powers_eq_top_of_notMem_fixedSubfield hσ hw).ge

/-- The basis vectors of `σ.powerBasisOfNotMemFixedSubfield hσ hw` are `![1, w, w ^ 2]`. -/
@[simp, grind =]
lemma coe_powerBasisOfNotMemFixedSubfield (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) :
    ⇑(σ.powerBasisOfNotMemFixedSubfield hσ hw) = ![1, w, w ^ 2] :=
  Module.Basis.coe_mk _ _

/-- Over a field, `[E : σ.fixedSubfield] = 3` whenever `σ^3 = id` and `w ∉ σ.fixedSubfield`. -/
theorem finrank_fixedSubfield_eq_three (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) : Module.finrank σ.fixedSubfield E = 3 := by
  rw [Module.finrank_eq_card_basis (σ.powerBasisOfNotMemFixedSubfield hσ hw), Fintype.card_fin]

/-- Nondegeneracy of `σ.cyclicTrace 3`: for `c ≠ 0` and `w ∉ E^σ`, `∃ x, Tr_3(c * x) ≠ 0`. -/
theorem exists_cyclicTrace_three_mul_ne_zero (hσ : σ.IsOrderThreeEndo) {w : E}
    (hw : w ∉ σ.fixedSubfield) {c : E} (hc : c ≠ 0) :
    ∃ x : E, σ.cyclicTrace 3 (c * x) ≠ 0 := by
  by_contra! h
  have h1 := h (c⁻¹ * (σ w - σ (σ w)))
  have h2 := h (c⁻¹ * ((σ (σ w)) ^ 2 - (σ w) ^ 2))
  have h3 := h (c⁻¹ * (σ w * σ (σ w) * (σ w - σ (σ w))))
  rw [mul_inv_cancel_left₀ hc] at h1 h2 h3
  have hlag := lagrange_cyclicTrace_three_decomp hσ w 1
  simp only [one_mul, mul_one] at hlag
  have h3' : σ.cyclicTrace 3 (σ w * σ (σ w) * (σ w - σ (σ w))) = 0 := h3
  rw [h1, h2, h3'] at hlag; ring_nf at hlag
  exact frobeniusVandermonde_ne_zero hσ hw (neg_eq_zero.mp hlag.symm)

end Field

/-! ### Concrete GaloisField and polynomial ring witnesses -/

section ConcreteWitnesses

/-- The `p`-power Frobenius endomorphism on `GaloisField p 3` has order dividing `3`. -/
theorem isOrderThreeEndo_frobenius_galoisField_three (p : ℕ) [Fact p.Prime] :
    (frobenius (GaloisField p 3) p).IsOrderThreeEndo := by
  let _ : Fintype (GaloisField p 3) := Fintype.ofFinite (GaloisField p 3)
  have hcard : Fintype.card (GaloisField p 3) = p ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p 3 (by decide)
  intro x
  simp only [frobenius_def, ← pow_mul]
  have hpow : p * p * p = Fintype.card (GaloisField p 3) := by rw [hcard]; ring
  rw [hpow, FiniteField.pow_card]

/-- In `GaloisField p 3`, there exists `w` outside the fixed subfield of `frobenius _ p`. -/
theorem exists_notMem_fixedSubfield_frobenius_galoisField_three (p : ℕ) [Fact p.Prime] :
    ∃ w : GaloisField p 3, w ∉ (frobenius (GaloisField p 3) p).fixedSubfield := by
  by_contra! h
  have hbij : Function.Bijective (algebraMap (ZMod p) (GaloisField p 3)) :=
    ⟨(algebraMap (ZMod p) (GaloisField p 3)).injective, fun x ↦
      (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap x).mp
        (by simpa [ZMod.card, frobenius_def] using h x)⟩
  have hcard : Nat.card (ZMod p) = Nat.card (GaloisField p 3) :=
    Nat.card_congr (Equiv.ofBijective _ hbij)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [Nat.card_zmod, GaloisField.card p 3 (by decide)] at hcard
  have hlt : p < p ^ 3 := by
    calc p < p * p * p := by nlinarith
      _ = p ^ 3 := by ring
  omega

/-- Negative witness on `ℚ[X]`: constant-term evaluation `P ↦ C (P.eval 0)` does not satisfy
`IsOrderThreeEndo`. -/
theorem not_isOrderThreeEndo_comp_evalRingHom_zero :
    ¬ (Polynomial.C.comp (Polynomial.evalRingHom (0 : ℚ))).IsOrderThreeEndo := fun h ↦ by
  have hX : (0 : Polynomial ℚ) = Polynomial.X := by simpa using h Polynomial.X
  exact Polynomial.X_ne_zero hX.symm

end ConcreteWitnesses

end RingHom
