module

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy

import PaperLib.RingTheory.Jacobson.Quotient

/-!
# `α`-Compatible Rings, Prime Radicals, and Units of Skew Polynomial Extensions

We develop `α`-compatible rings (`Ring.IsCompatible`, following Annin 2002 and Hashemi–Moussavi
2005) and apply them to determine the Baer–McCoy prime radical, `2`-primality, reducedness, and
unit group of skew polynomial Ore extensions `R[X; σ]` (`TauCeti.OreExtension σ 0`), following
W. Chen (2015, Lemma 2.2 and Corollary 2.14).

1. **`α`-compatible rings (`Ring.IsCompatible`, Hashemi–Moussavi Lemma 2.1)**:
   a magma with zero `R` is `α`-compatible for `α : R → R` if `a * b = 0 ↔ a * α b = 0` for all
   `a, b : R`. Over a semiring `R` with an `α`-compatible ring endomorphism `α : R →+* R`, zero
   products and nilpotency are invariant under arbitrary `α`-twists (`mul_iterate_eq_zero_iff`,
   `map_mul_eq_zero_iff`, `iterate_mul_eq_zero_iff`, `mul_iterate_mul_eq_zero_iff`,
   `list_prod_map_iterate_eq_zero_iff`, `mul_pow_map_eq_zero_iff`,
   `mul_iterate_mul_iterate_eq_zero_iff`), and over a ring `R` every compatible endomorphism is
   injective (`IsCompatible.injective`). When `R` is `2`-primal and `α`-compatible, membership in
   `Ring.primeRadical R` is likewise twist-invariant and `α` descends to a compatible endomorphism
   `Ring.quotientPrimeRadicalHom α` on the reduced quotient `R ⧸ Ring.primeRadical R`.
2. **Prime radical of `OreExtension σ 0` (Chen Lemma 2.2)**:
   for any `σ : R →ₐ[k] R` with `[Ring.IsCompatible R (σ : R →+* R)]`, constant embeddings of
   strongly nilpotent elements stay in `Ring.primeRadical (OreExtension σ 0)` without any
   `2`-primal assumption (`C_mem_primeRadical_of_mem_primeRadical`,
   `mem_primeRadical_of_forall_coeff_mem`). If `R` is reduced, then `OreExtension σ 0` is reduced
   (`isReduced_of_isReduced_of_isCompatible`); if `R` is a `2`-primal ring, then
   `f ∈ Ring.primeRadical (OreExtension σ 0) ↔ ∀ i, f.coeff i ∈ Ring.primeRadical R`
   (`mem_primeRadical_iff_forall_coeff_mem`) and `OreExtension σ 0` is again `2`-primal
   (`isTwoPrimal_of_isTwoPrimal_of_isCompatible`).
3. **Units of `OreExtension σ 0` (Chen Corollary 2.14)**:
   when `R` is reduced and `σ`-compatible, `IsUnit f ↔ f.natDegree = 0 ∧ IsUnit (f.coeff 0)`
   (`isUnit_iff_natDegree_eq_zero_of_isReduced`); when `R` is a `2`-primal `σ`-compatible ring,
   `IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R`
   (`isUnit_iff_isTwoPrimal`).
4. **Nontrivial positive and negative sharpness witnesses**:
   `Int.isCompatible_id`, the unit/prime-radical witness `DualNumber.isUnit_one_add_C_eps_mul_X_iff`
   in `(DualNumber ℤ)[X; id, 0]`, a non-identity compatible automorphism on `DualNumber ℤ`, and the
   swap automorphism `Prod.not_isCompatible_swap_int` on `ℤ × ℤ` showing that reducedness,
   `2`-primality, and constant-plus-radical unit descriptions all fail without compatibility.

## Main declarations

- `Ring.IsCompatible`, `Ring.isCompatible_def`, `Ring.isCompatible_iff`,
  `Ring.IsCompatible.id`, `Ring.IsCompatible.of_noZeroDivisors`,
  `Ring.IsCompatible.injective`, `Ring.IsCompatible.mul_iterate_eq_zero_iff`,
  `Ring.IsCompatible.map_mul_eq_zero_iff`, `Ring.IsCompatible.iterate_mul_eq_zero_iff`,
  `Ring.IsCompatible.mul_iterate_mul_eq_zero_iff`,
  `Ring.IsCompatible.list_prod_map_iterate_eq_zero_iff`,
  `Ring.IsCompatible.mul_pow_map_eq_zero_iff`,
  `Ring.IsCompatible.mul_iterate_mul_iterate_eq_zero_iff`.
- `Ring.IsTwoPrimal.map_mem_primeRadical_iff_of_isCompatible`,
  `Ring.IsTwoPrimal.mul_map_mem_primeRadical_iff_of_isCompatible`,
  `Ring.quotientPrimeRadicalHom`, `Ring.isCompatible_quotientPrimeRadicalHom`.
- `TauCeti.OreExtension.C_mem_primeRadical_of_mem_primeRadical`,
  `TauCeti.OreExtension.mem_primeRadical_of_forall_coeff_mem`,
  `TauCeti.OreExtension.isReduced_of_isReduced_of_isCompatible`,
  `TauCeti.OreExtension.mem_primeRadical_iff_forall_coeff_mem`,
  `TauCeti.OreExtension.isTwoPrimal_of_isTwoPrimal_of_isCompatible`.
- `TauCeti.OreExtension.isUnit_iff_natDegree_eq_zero_of_isReduced`,
  `TauCeti.OreExtension.isUnit_iff_isTwoPrimal`.
- `Int.isCompatible_id`, `DualNumber.isUnit_one_add_C_eps_mul_X_iff`,
  `DualNumber.isCompatible_negEpsAlgHom`, `Prod.not_isCompatible_swap_int`,
  `Prod.not_isReduced_oreExtension_swap_int`, `Prod.not_isTwoPrimal_oreExtension_swap_int`.

## References

* Arash Javan, Ahmad Moussavi, Peter Danchev, *Generalizing Semi-$n$-Potent Rings*,
  arXiv:2501.14632 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. `α`-Compatible rings and zero-product invariance -/

namespace Ring

section MulZero

/-- A magma with zero `R` is *`α`-compatible* with respect to a map `α : R → R` if
`a * b = 0 ↔ a * α b = 0` for all `a, b : R`. -/
class IsCompatible (R : Type*) [Mul R] [Zero R] (α : R → R) : Prop where
  /-- Zero-product invariance under twisting the right factor by `α`:
  `a * b = 0 ↔ a * α b = 0`. -/
  mul_map_eq_zero_iff : ∀ ⦃a b : R⦄, a * b = 0 ↔ a * α b = 0

/-- Definitional characterization of `Ring.IsCompatible`. -/
theorem isCompatible_def {R : Type*} [Mul R] [Zero R] (α : R → R) :
    IsCompatible R α ↔ ∀ ⦃a b : R⦄, a * b = 0 ↔ a * α b = 0 :=
  ⟨fun h ↦ h.mul_map_eq_zero_iff, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Ring.IsCompatible R α`: `a * b = 0 ↔ a * α b = 0` for all `a, b : R`. -/
@[grind =]
theorem isCompatible_iff {R : Type*} [Mul R] [Zero R] {α : R → R} :
    IsCompatible R α ↔ ∀ ⦃a b : R⦄, a * b = 0 ↔ a * α b = 0 :=
  ⟨fun h ↦ h.mul_map_eq_zero_iff, fun h ↦ ⟨h⟩⟩

/-- Every magma with zero is compatible with the identity map `id`. -/
instance IsCompatible.id {R : Type*} [Mul R] [Zero R] : IsCompatible R id :=
  ⟨fun _ _ ↦ Iff.rfl⟩

/-- Transfer `Ring.IsCompatible` along a pointwise equality of maps `α = β`. -/
theorem IsCompatible.of_eq {R : Type*} [Mul R] [Zero R] {α β : R → R}
    (h : α = β) [IsCompatible R α] : IsCompatible R β :=
  h ▸ inferInstance

/-- Right-factor iteration invariance: `a * α^[m] b = 0 ↔ a * b = 0` for every `m : ℕ`. -/
@[simp, grind =]
theorem IsCompatible.mul_iterate_eq_zero_iff {R : Type*} [Mul R] [Zero R] {α : R → R}
    [IsCompatible R α] {a b : R} :
    ∀ {m : ℕ}, a * α^[m] b = 0 ↔ a * b = 0
  | 0 => Iff.rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', ← IsCompatible.mul_map_eq_zero_iff,
        IsCompatible.mul_iterate_eq_zero_iff]

end MulZero

section Semiring

variable {R : Type*} [Semiring R]

/-- Every semiring is compatible with the identity ring endomorphism `RingHom.id R`. -/
instance IsCompatible.ringHomId : IsCompatible R (RingHom.id R) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

/-- Every `k`-algebra semiring is compatible with the identity algebra endomorphism
`(AlgHom.id k R : R →+* R)`. -/
instance IsCompatible.algHomId {k : Type*} [CommSemiring k] [Algebra k R] :
    IsCompatible R (AlgHom.id k R : R →+* R) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

/-- An algebra endomorphism whose underlying ring homomorphism is compatible is compatible as a
bare function. -/
instance IsCompatible.of_algHom_toRingHom {k : Type*} [CommSemiring k] [Algebra k R]
    {σ : R →ₐ[k] R} [h : IsCompatible R (σ : R →+* R)] : IsCompatible R σ :=
  h

/-- Every injective ring endomorphism of a semiring without zero divisors is compatible. -/
theorem IsCompatible.of_noZeroDivisors [NoZeroDivisors R] (α : R →+* R)
    (hα : Function.Injective α) : IsCompatible R α where
  mul_map_eq_zero_iff {a b} := by
    simp only [mul_eq_zero, map_eq_zero_iff α hα]

private theorem iterate_map_mul (α : R →+* R) (a b : R) :
    ∀ m : ℕ, (α : R → R)^[m] (a * b) = (α : R → R)^[m] a * (α : R → R)^[m] b
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', iterate_map_mul α a b m, map_mul,
        ← Function.iterate_succ_apply' (f := (α : R → R)) m a,
        ← Function.iterate_succ_apply' (f := (α : R → R)) m b]

section CompatibleHom

variable {α : R →+* R} [IsCompatible R α]

/-- An `α`-compatible ring endomorphism `α : R →+* R` has trivial kernel on `0`:
`α a = 0 ↔ a = 0`. -/
@[simp, grind =]
theorem IsCompatible.map_eq_zero_iff {a : R} : α a = 0 ↔ a = 0 := by
  simpa only [one_mul] using
    (IsCompatible.mul_map_eq_zero_iff (R := R) (α := α) (a := 1) (b := a)).symm

/-- Left-factor compatibility: `α a * b = 0 ↔ a * b = 0` for an `α`-compatible endomorphism. -/
@[simp, grind =]
theorem IsCompatible.map_mul_eq_zero_iff {a b : R} : α a * b = 0 ↔ a * b = 0 := by
  calc
    α a * b = 0 ↔ α a * α b = 0 :=
      IsCompatible.mul_map_eq_zero_iff (R := R) (α := α) (a := α a) (b := b)
    _ ↔ α (a * b) = 0 := by rw [map_mul]
    _ ↔ a * b = 0 := IsCompatible.map_eq_zero_iff

/-- Left-factor iteration compatibility: `α^[m] a * b = 0 ↔ a * b = 0`. -/
@[simp, grind =]
theorem IsCompatible.iterate_mul_eq_zero_iff {a b : R} :
    ∀ {m : ℕ}, (α : R → R)^[m] a * b = 0 ↔ a * b = 0
  | 0 => Iff.rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', IsCompatible.map_mul_eq_zero_iff,
        IsCompatible.iterate_mul_eq_zero_iff]

/-- Middle-factor iteration compatibility: `u * α^[m] v * w = 0 ↔ u * v * w = 0`. -/
theorem IsCompatible.mul_iterate_mul_eq_zero_iff {u v w : R} {m : ℕ} :
    u * (α : R → R)^[m] v * w = 0 ↔ u * v * w = 0 := by
  calc
    u * (α : R → R)^[m] v * w = 0
      ↔ u * (α : R → R)^[m] v * (α : R → R)^[m] w = 0 :=
        IsCompatible.mul_iterate_eq_zero_iff.symm
    _ ↔ u * (α : R → R)^[m] (v * w) = 0 := by rw [mul_assoc, iterate_map_mul]
    _ ↔ u * (v * w) = 0 := IsCompatible.mul_iterate_eq_zero_iff
    _ ↔ u * v * w = 0 := by rw [mul_assoc]

private theorem list_prod_map_iterate_eq_zero_iff_aux :
    ∀ (L : List (ℕ × R)) (u : R),
      u * (L.map fun p ↦ (α : R → R)^[p.1] p.2).prod = 0 ↔ u * (L.map Prod.snd).prod = 0
  | [], _ => Iff.rfl
  | (m, a) :: tl, u => by
      simp only [List.map_cons, List.prod_cons]
      calc
        u * ((α : R → R)^[m] a * (tl.map fun p ↦ (α : R → R)^[p.1] p.2).prod) = 0
          ↔ (u * (α : R → R)^[m] a) * (tl.map fun p ↦ (α : R → R)^[p.1] p.2).prod = 0 := by
            rw [mul_assoc]
        _ ↔ (u * (α : R → R)^[m] a) * (tl.map Prod.snd).prod = 0 :=
            list_prod_map_iterate_eq_zero_iff_aux tl (u * (α : R → R)^[m] a)
        _ ↔ (u * a) * (tl.map Prod.snd).prod = 0 :=
            IsCompatible.mul_iterate_mul_eq_zero_iff
        _ ↔ u * (a * (tl.map Prod.snd).prod) = 0 := by rw [mul_assoc]

/-- Arbitrary twisted list-product invariance: for every `L : List (ℕ × R)`,
`(L.map fun p ↦ α^[p.1] p.2).prod = 0 ↔ (L.map Prod.snd).prod = 0`. -/
theorem IsCompatible.list_prod_map_iterate_eq_zero_iff (L : List (ℕ × R)) :
    (L.map fun p ↦ (α : R → R)^[p.1] p.2).prod = 0 ↔ (L.map Prod.snd).prod = 0 := by
  simpa only [one_mul] using list_prod_map_iterate_eq_zero_iff_aux L 1

private theorem list_prod_replicate_pair (x y : R) :
    ∀ k : ℕ, (List.replicate k [x, y]).flatten.prod = (x * y) ^ k
  | 0 => by simp
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, list_prod_replicate_pair x y k, pow_succ']

/-- Iterated product power invariance: `(a * α^[m] b) ^ k = 0 ↔ (a * b) ^ k = 0`. -/
theorem IsCompatible.mul_pow_iterate_eq_zero_iff {a b : R} {m k : ℕ} :
    (a * (α : R → R)^[m] b) ^ k = 0 ↔ (a * b) ^ k = 0 := by
  let L : List (ℕ × R) := (List.replicate k [(0, a), (m, b)]).flatten
  have hL1 : (L.map fun p ↦ (α : R → R)^[p.1] p.2).prod = (a * (α : R → R)^[m] b) ^ k := by
    simp only [L, List.map_flatten, List.map_replicate, List.map_cons, List.map_nil,
      Function.iterate_zero_apply]
    exact list_prod_replicate_pair a ((α : R → R)^[m] b) k
  have hL2 : (L.map Prod.snd).prod = (a * b) ^ k := by
    simp only [L, List.map_flatten, List.map_replicate, List.map_cons, List.map_nil]
    exact list_prod_replicate_pair a b k
  rw [← hL1, ← hL2]
  exact IsCompatible.list_prod_map_iterate_eq_zero_iff L

/-- Hashemi–Moussavi product power invariance: `(a * α b) ^ k = 0 ↔ (a * b) ^ k = 0`. -/
theorem IsCompatible.mul_pow_map_eq_zero_iff {a b : R} {k : ℕ} :
    (a * α b) ^ k = 0 ↔ (a * b) ^ k = 0 :=
  IsCompatible.mul_pow_iterate_eq_zero_iff (m := 1)

/-- Triple twisted cube invariance (Hashemi–Moussavi):
`e * α^[n] e * α^[2 * n] e = 0 ↔ e ^ 3 = 0`. -/
theorem IsCompatible.mul_iterate_mul_iterate_eq_zero_iff {e : R} {n : ℕ} :
    e * (α : R → R)^[n] e * (α : R → R)^[2 * n] e = 0 ↔ e ^ 3 = 0 := by
  have h := IsCompatible.list_prod_map_iterate_eq_zero_iff (R := R) (α := α)
    [(0, e), (n, e), (2 * n, e)]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    Function.iterate_zero_apply, mul_one, ← mul_assoc, pow_succ, pow_zero, one_mul] using h

/-- In an `α`-compatible semiring, `IsNilpotent (α a) ↔ IsNilpotent a`. -/
@[simp, grind =]
theorem IsCompatible.isNilpotent_map_iff {a : R} : IsNilpotent (α a) ↔ IsNilpotent a := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ha ↦ ha.map α⟩
  rw [← map_pow] at hk
  exact IsCompatible.map_eq_zero_iff.mp hk

/-- In an `α`-compatible semiring, `IsNilpotent (a * α b) ↔ IsNilpotent (a * b)`. -/
theorem IsCompatible.isNilpotent_mul_map_iff {a b : R} :
    IsNilpotent (a * α b) ↔ IsNilpotent (a * b) :=
  exists_congr fun _ ↦ IsCompatible.mul_pow_map_eq_zero_iff

end CompatibleHom

end Semiring

section Ring

/-- Viewing a compatible ring endomorphism `α : R →+* R` as a `ℤ`-algebra endomorphism
`α.toIntAlgHom` preserves compatibility on `(α.toIntAlgHom : R →+* R)`. -/
instance IsCompatible.toIntAlgHom {R : Type*} [Ring R] {α : R →+* R} [h : IsCompatible R α] :
    IsCompatible R (α.toIntAlgHom : R →+* R) :=
  h

/-- Every compatible ring endomorphism of a ring `R` is injective. -/
theorem IsCompatible.injective {R : Type*} [Ring R] (α : R →+* R) [IsCompatible R α] :
    Function.Injective α := by
  intro a b hab
  rw [← sub_eq_zero, ← IsCompatible.map_eq_zero_iff (R := R) (α := α), map_sub, hab, sub_self]

end Ring

section QuotientCompatibility

/-- In a `2`-primal `α`-compatible semiring `R`, `α` preserves and reflects membership in the
Baer–McCoy prime radical `Ring.primeRadical R`. -/
theorem IsTwoPrimal.map_mem_primeRadical_iff_of_isCompatible {R : Type*} [Semiring R]
    [IsTwoPrimal R] {α : R →+* R} [IsCompatible R α] {a : R} :
    α a ∈ Ring.primeRadical R ↔ a ∈ Ring.primeRadical R := by
  rw [IsTwoPrimal.mem_primeRadical_iff_isNilpotent, IsTwoPrimal.mem_primeRadical_iff_isNilpotent,
    IsCompatible.isNilpotent_map_iff]

/-- In a `2`-primal `α`-compatible semiring `R`, `a * α b ∈ Ring.primeRadical R` holds if and only
if `a * b ∈ Ring.primeRadical R`. -/
theorem IsTwoPrimal.mul_map_mem_primeRadical_iff_of_isCompatible {R : Type*} [Semiring R]
    [IsTwoPrimal R] {α : R →+* R} [IsCompatible R α] {a b : R} :
    a * α b ∈ Ring.primeRadical R ↔ a * b ∈ Ring.primeRadical R := by
  rw [IsTwoPrimal.mem_primeRadical_iff_isNilpotent, IsTwoPrimal.mem_primeRadical_iff_isNilpotent,
    IsCompatible.isNilpotent_mul_map_iff]

variable {R : Type*} [Ring R] [IsTwoPrimal R] (α : R →+* R)

/-- The ring endomorphism of `R ⧸ Ring.primeRadical R` induced by a ring endomorphism `α : R →+* R`
of a `2`-primal ring `R`. -/
def quotientPrimeRadicalHom : R ⧸ Ring.primeRadical R →+* R ⧸ Ring.primeRadical R :=
  Ideal.quotientMap (Ring.primeRadical R) α fun _ ha ↦
    IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mpr
      ((IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp ha).map α)

/-- Definitional description of `Ring.quotientPrimeRadicalHom`. -/
theorem quotientPrimeRadicalHom_def :
    quotientPrimeRadicalHom α =
      Ideal.quotientMap (Ring.primeRadical R) α fun _ ha ↦
        IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mpr
          ((IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp ha).map α) :=
  rfl

/-- Evaluation of `Ring.quotientPrimeRadicalHom α` on quotient classes modulo
`Ring.primeRadical R`. -/
@[simp, grind =]
theorem quotientPrimeRadicalHom_mk (a : R) :
    quotientPrimeRadicalHom α (Ideal.Quotient.mk (Ring.primeRadical R) a) =
      Ideal.Quotient.mk (Ring.primeRadical R) (α a) :=
  Ideal.quotientMap_mk

/-- When `R` is a `2`-primal `α`-compatible ring, the induced endomorphism
`quotientPrimeRadicalHom α` on `R ⧸ Ring.primeRadical R` is again compatible. -/
theorem isCompatible_quotientPrimeRadicalHom [IsCompatible R α] :
    IsCompatible (R ⧸ Ring.primeRadical R) (quotientPrimeRadicalHom α) where
  mul_map_eq_zero_iff {x y} := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [quotientPrimeRadicalHom_mk, ← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem]
    exact (IsTwoPrimal.mul_map_mem_primeRadical_iff_of_isCompatible (R := R) (α := α)).symm

end QuotientCompatibility

end Ring

/-! ### 2. Prime radical, reducedness, and `2`-primality of `OreExtension σ 0` -/

namespace TauCeti.OreExtension

noncomputable section

section ForwardPrimeRadical

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

private theorem iterate_algHom_mul (σ : R →ₐ[k] R) (a b : R) :
    ∀ m : ℕ, (σ : R → R)^[m] (a * b) = (σ : R → R)^[m] a * (σ : R → R)^[m] b
  | 0 => rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply', iterate_algHom_mul σ a b m, map_mul,
        ← Function.iterate_succ_apply' (f := (σ : R → R)) m a,
        ← Function.iterate_succ_apply' (f := (σ : R → R)) m b]

private theorem list_prod_map_iterate_shift (σ : R →ₐ[k] R) (m : ℕ) :
    ∀ L : List (ℕ × R),
      (L.map fun p ↦ (σ : R → R)^[m + p.1] p.2).prod =
        (σ : R → R)^[m] (L.map fun p ↦ (σ : R → R)^[p.1] p.2).prod
  | [] => by
      simp only [List.map_nil, List.prod_nil]
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ← ih, map_one]
  | (j, x) :: tl => by
      simp only [List.map_cons, List.prod_cons]
      rw [list_prod_map_iterate_shift σ m tl, Function.iterate_add_apply, iterate_algHom_mul]

private theorem C_mul_mul_C_eq_sum (b : R) (h : OreExtension σ 0) :
    C b * h * C b =
      ∑ i ∈ h.toFinsupp.support, C (b * coeff h i * (σ : R → R)^[i] b) * X ^ i := by
  conv_lhs => rw [← sum_monomial_eq h]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc (C b), ← C_mul, mul_assoc (C (b * coeff h i)),
    X_pow_mul_C_zero, ← mul_assoc (C (b * coeff h i)), ← C_mul]

private def twistedPrimeEscapeSeq {Q : Ideal (OreExtension σ 0)}
    (hstep : ∀ b : R, C (σ := σ) (δ := 0) b ∉ Q →
      ∃ rk : R × ℕ, C (σ := σ) (δ := 0) (b * rk.1 * (σ : R → R)^[rk.2] b) ∉ Q)
    (a : R) (ha : C (σ := σ) (δ := 0) a ∉ Q) :
    ℕ → { L : List (ℕ × R) //
      C (σ := σ) (δ := 0) ((L.map fun p ↦ (σ : R → R)^[p.1] p.2).prod) ∉ Q }
  | 0 => ⟨[(0, a)], by simpa using ha⟩
  | n + 1 =>
      let cur := twistedPrimeEscapeSeq hstep a ha n
      let b := (cur.val.map fun p ↦ (σ : R → R)^[p.1] p.2).prod
      let rk := Classical.choose (hstep b cur.property)
      let L' := cur.val ++ (0, rk.1) :: cur.val.map fun p ↦ (rk.2 + p.1, p.2)
      ⟨L', by
        have hprod : (L'.map fun p ↦ (σ : R → R)^[p.1] p.2).prod =
            b * rk.1 * (σ : R → R)^[rk.2] b := by
          simp only [L', List.map_append, List.prod_append, List.map_cons, List.prod_cons,
            Function.iterate_zero_apply, List.map_map, Function.comp_def,
            list_prod_map_iterate_shift, mul_assoc]
          rfl
        rw [hprod]
        exact Classical.choose_spec (hstep b cur.property)⟩

variable [Ring.IsCompatible R (σ : R →+* R)]

/-- **Forward prime-radical inclusion (`2`-primality not required)**: in `OreExtension σ 0` over an
`σ`-compatible semiring `R`, if `a ∈ Ring.primeRadical R`, then `C a ∈ Ring.primeRadical
(OreExtension σ 0)`. -/
theorem C_mem_primeRadical_of_mem_primeRadical {a : R} (ha : a ∈ Ring.primeRadical R) :
    C (σ := σ) (δ := 0) a ∈ Ring.primeRadical (OreExtension σ 0) := by
  classical
  rw [Ring.mem_primeRadical_iff]
  intro Q hQ
  by_contra haQ
  have hstep : ∀ b : R, C (σ := σ) (δ := 0) b ∉ Q →
      ∃ rk : R × ℕ, C (σ := σ) (δ := 0) (b * rk.1 * (σ : R → R)^[rk.2] b) ∉ Q := by
    intro b hbQ
    obtain ⟨h, hh⟩ := (Ideal.IsTwoSidedPrime.isMSystem_compl Q).exists_mul_mul_mem hbQ hbQ
    rw [C_mul_mul_C_eq_sum] at hh
    by_contra! hall
    apply hh
    exact Q.sum_mem fun i _ ↦
      @Ideal.mul_mem_right _ _ (X ^ i) _ Q hQ.toIsTwoSided (hall (coeff h i, i))
  let seq := twistedPrimeEscapeSeq hstep a haQ
  let f : ℕ → R := fun n ↦ ((seq n).val.map Prod.snd).prod
  have hf0 : f 0 = a := by simp [f, seq, twistedPrimeEscapeSeq]
  have hfM : Ring.IsMSequence f := by
    intro n
    let cur := seq n
    let b := (cur.val.map fun p ↦ (σ : R → R)^[p.1] p.2).prod
    refine ⟨(Classical.choose (hstep b cur.property)).1, ?_⟩
    simp only [f, seq, twistedPrimeEscapeSeq, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, List.map_map, Function.comp_def, mul_assoc]
  obtain ⟨n, hn⟩ :=
    (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp ha) f hf0 hfM
  have hb0 : ((seq n).val.map fun p ↦ (σ : R → R)^[p.1] p.2).prod = 0 :=
    (Ring.IsCompatible.list_prod_map_iterate_eq_zero_iff (R := R) (α := (σ : R →+* R))
      (seq n).val).mpr hn
  exact (seq n).property (by rw [hb0, map_zero]; exact Q.zero_mem)

/-- Any skew polynomial whose coefficients all belong to `Ring.primeRadical R` belongs to
`Ring.primeRadical (OreExtension σ 0)` when `R` is `σ`-compatible. -/
theorem mem_primeRadical_of_forall_coeff_mem {f : OreExtension σ 0}
    (hf : ∀ i : ℕ, f.coeff i ∈ Ring.primeRadical R) :
    f ∈ Ring.primeRadical (OreExtension σ 0) := by
  rw [← sum_monomial_eq f]
  refine (Ring.primeRadical (OreExtension σ 0)).sum_mem fun i _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial]
  exact @Ideal.mul_mem_right _ _ (X ^ i) _ (Ring.primeRadical (OreExtension σ 0))
    (Ring.instIsTwoSidedPrimeRadical _) (C_mem_primeRadical_of_mem_primeRadical (hf i))

end ForwardPrimeRadical

section Reduced

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}
  [IsReduced R] [Ring.IsCompatible R (σ : R →+* R)]

/-- Over a reduced `σ`-compatible semiring `R`, the skew polynomial extension `OreExtension σ 0` is
again reduced. -/
theorem isReduced_of_isReduced_of_isCompatible : IsReduced (OreExtension σ 0) := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro f hf2
  have hcoeff : coeff (f * f) (f.natDegree + f.natDegree) = 0 := by
    rw [← sq, hf2, coeff_zero]
  rw [coeff_mul_degree_add_degree, Ring.IsCompatible.mul_iterate_eq_zero_iff, ← sq] at hcoeff
  exact leadingCoeff_eq_zero.mp (IsReduced.eq_zero _ ⟨2, hcoeff⟩)

/-- Over a reduced `σ`-compatible semiring `R`, `OreExtension σ 0` is reduced. -/
instance instIsReducedZeroDerivation : IsReduced (OreExtension σ 0) :=
  isReduced_of_isReduced_of_isCompatible

end Reduced

section QuotientMap

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Ring.IsTwoPrimal R]

private def quotientPrimeRadicalOreHom (σ : R →ₐ[k] R) :
    OreExtension σ 0 →+*
      OreExtension (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom 0 :=
  mapRingHom (Ideal.Quotient.mk (Ring.primeRadical R))
    (fun _ ↦ rfl) (fun _ ↦ by simp)

private theorem quotientPrimeRadicalOreHom_coeff (σ : R →ₐ[k] R) (p : OreExtension σ 0) (i : ℕ) :
    coeff (quotientPrimeRadicalOreHom σ p) i =
      Ideal.Quotient.mk (Ring.primeRadical R) (coeff p i) :=
  coeff_mapRingHom _ _ _ p i

private theorem quotientPrimeRadicalOreHom_surjective (σ : R →ₐ[k] R) :
    Function.Surjective (quotientPrimeRadicalOreHom σ) := by
  intro q
  classical
  let s : ℕ → R := fun i ↦ Classical.choose (Ideal.Quotient.mk_surjective (coeff q i))
  refine ⟨∑ i ∈ q.toFinsupp.support, monomial i (s i), ?_⟩
  ext i
  rw [quotientPrimeRadicalOreHom_coeff, finsetSum_coeff, map_sum]
  by_cases hi : i ∈ q.toFinsupp.support
  · rw [Finset.sum_eq_single i]
    · simp only [coeff_monomial, ↓reduceIte]
      exact Classical.choose_spec (Ideal.Quotient.mk_surjective (coeff q i))
    · intro j _ hji
      simp [coeff_monomial, hji]
    · intro hmem
      exact absurd hi hmem
  · have hq0 : coeff q i = 0 := by
      simpa only [coeff_def] using Finsupp.notMem_support_iff.mp hi
    rw [hq0, Finset.sum_eq_zero]
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [coeff_monomial, hji]

end QuotientMap

section TwoPrimalPrimeRadical

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  [Ring.IsTwoPrimal R] [Ring.IsCompatible R (σ : R →+* R)]

private theorem isReduced_quotientPrimeRadicalOre :
    IsReduced (OreExtension (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom 0) := by
  have hredQ : IsReduced (R ⧸ Ring.primeRadical R) :=
    Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
  have hcompQ : Ring.IsCompatible (R ⧸ Ring.primeRadical R)
      ((Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom : R ⧸ Ring.primeRadical R →+* _) :=
    Ring.isCompatible_quotientPrimeRadicalHom (σ : R →+* R)
  exact isReduced_of_isReduced_of_isCompatible

/-- **Chen's Prime Radical Theorem (Lemma 2.2)**: when `R` is a `2`-primal `σ`-compatible ring,
`f ∈ Ring.primeRadical (OreExtension σ 0)` if and only if every coefficient of `f` lies in
`Ring.primeRadical R`. -/
theorem mem_primeRadical_iff_forall_coeff_mem {f : OreExtension σ 0} :
    f ∈ Ring.primeRadical (OreExtension σ 0) ↔ ∀ i : ℕ, f.coeff i ∈ Ring.primeRadical R := by
  refine ⟨fun hf i ↦ ?_, mem_primeRadical_of_forall_coeff_mem⟩
  have hred : IsReduced
      (OreExtension (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom 0) :=
    isReduced_quotientPrimeRadicalOre
  have hnil : IsNilpotent (quotientPrimeRadicalOreHom σ f) :=
    (Ring.mem_primeRadical_iff_isStronglyNilpotent.mp hf).isNilpotent.map _
  have hzero : quotientPrimeRadicalOreHom σ f = 0 := hred.eq_zero _ hnil
  have hci : coeff (quotientPrimeRadicalOreHom σ f) i = 0 := by rw [hzero, coeff_zero]
  rw [quotientPrimeRadicalOreHom_coeff, Ideal.Quotient.eq_zero_iff_mem] at hci
  exact hci

/-- Over a `2`-primal `σ`-compatible ring `R`, `OreExtension σ 0` is again `2`-primal. -/
theorem isTwoPrimal_of_isTwoPrimal_of_isCompatible : Ring.IsTwoPrimal (OreExtension σ 0) := by
  refine ⟨fun {f} hnil ↦ mem_primeRadical_iff_forall_coeff_mem.mpr fun i ↦ ?_⟩
  have hred : IsReduced
      (OreExtension (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom 0) :=
    isReduced_quotientPrimeRadicalOre
  have hzero : quotientPrimeRadicalOreHom σ f = 0 := hred.eq_zero _ (hnil.map _)
  have hci : coeff (quotientPrimeRadicalOreHom σ f) i = 0 := by rw [hzero, coeff_zero]
  rw [quotientPrimeRadicalOreHom_coeff, Ideal.Quotient.eq_zero_iff_mem] at hci
  exact hci

/-- Over a `2`-primal `σ`-compatible ring `R`, `OreExtension σ 0` is `2`-primal. -/
instance instIsTwoPrimalZeroDerivation : Ring.IsTwoPrimal (OreExtension σ 0) :=
  isTwoPrimal_of_isTwoPrimal_of_isCompatible

end TwoPrimalPrimeRadical

/-! ### 3. Units of `OreExtension σ 0` over reduced and `2`-primal compatible rings -/

section UnitsReduced

section ZeroCoeff
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

private theorem coeff_mul_zero_eq (p q : OreExtension σ 0) :
    coeff (p * q) 0 = coeff p 0 * coeff q 0 := by
  rw [coeff_mul_zero_derivation, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Function.iterate_zero_apply]
end ZeroCoeff

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}
  [IsReduced R] [Ring.IsCompatible R (σ : R →+* R)]

private theorem coeff_mul_coeff_eq_zero_of_mul_eq_one {f g : OreExtension σ 0}
    (hfg : f * g = 1) :
    ∀ d k : ℕ, 1 ≤ k → f.natDegree + g.natDegree + 1 ≤ k + d →
      ∀ i j : ℕ, i + j = k → coeff f i * coeff g j = 0 := by
  intro d
  induction d with
  | zero =>
      intro k _ hk i j hij
      by_cases hi : f.natDegree < i
      · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      · have hj : g.natDegree < j := by omega
        rw [coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  | succ d ih_outer =>
      intro k hk1 hk_bound i
      induction i using Nat.strong_induction_on with
      | ind i ih_inner =>
          intro j hij
          have hcoeff_k : coeff (f * g) k = 0 := by
            rw [hfg, ← C_one, coeff_C]
            simp [Nat.ne_of_gt hk1]
          have hsum_zero :
              (∑ uv ∈ Finset.antidiagonal k,
                coeff f uv.1 * (σ : R → R)^[uv.1] (coeff g uv.2)) * coeff g j = 0 := by
            rw [← coeff_mul_zero_derivation, hcoeff_k, zero_mul]
          rw [Finset.sum_mul, Finset.sum_eq_single (i, j)] at hsum_zero
          · dsimp only at hsum_zero
            have hsum_zero' :
                coeff f i * ((σ : R →+* R) : R → R)^[i] (coeff g j) * coeff g j = 0 :=
              hsum_zero
            rw [Ring.IsCompatible.mul_iterate_mul_eq_zero_iff] at hsum_zero'
            have hsq : (coeff f i * coeff g j) ^ 2 = 0 := by
              rw [sq, ← mul_assoc]
              exact Ring.IsSemicommutative.mul_zero_insert hsum_zero' (coeff f i)
            exact IsReduced.eq_zero _ ⟨2, hsq⟩
          · rintro ⟨u, v⟩ huv hne
            rw [Finset.mem_antidiagonal] at huv
            rcases lt_trichotomy u i with hui | rfl | hiu
            · have h0 : coeff f u * coeff g v = 0 := ih_inner u hui v huv
              rw [Ring.IsCompatible.mul_iterate_eq_zero_iff.mpr h0, zero_mul]
            · exact (hne (Prod.ext rfl (by omega))).elim
            · have hkl : k + 1 ≤ u + j := by
                have hiu1 : i + 1 ≤ u := hiu
                calc k + 1 = i + j + 1 := by rw [hij]
                  _ = (i + 1) + j := by ring
                  _ ≤ u + j := Nat.add_le_add_right hiu1 j
              have h1uj : 1 ≤ u + j := Nat.le_trans hk1 (Nat.le_trans (Nat.le_succ k) hkl)
              have hbound' : f.natDegree + g.natDegree + 1 ≤ u + j + d :=
                hk_bound.trans (by
                  calc k + (d + 1) = (k + 1) + d := by ring
                    _ ≤ u + j + d := Nat.add_le_add_right hkl d)
              have h0 : coeff f u * coeff g j = 0 :=
                ih_outer (u + j) h1uj hbound' u j rfl
              exact Ring.IsSemicommutative.mul_zero_insert h0 ((σ : R → R)^[u] (coeff g v))
          · intro hmem
            exact absurd (Finset.mem_antidiagonal.mpr hij) hmem

private theorem natDegree_eq_zero_of_mul_eq_one_of_isReduced {f g : OreExtension σ 0}
    (hfg : f * g = 1) : f.natDegree = 0 := by
  have h0 : coeff f 0 * coeff g 0 = 1 := by
    rw [← coeff_mul_zero_eq, hfg, ← C_one, coeff_C]
    simp
  refine Nat.eq_zero_of_le_zero (natDegree_le_iff.mpr fun i hi ↦ ?_)
  have hig : coeff f i * coeff g 0 = 0 :=
    coeff_mul_coeff_eq_zero_of_mul_eq_one hfg (f.natDegree + g.natDegree) i hi (by omega) i 0
      (add_zero i)
  have hgi : coeff g 0 * coeff f i = 0 := Ring.IsReversible.mul_zero_comm hig
  calc
    coeff f i = 1 * coeff f i := (one_mul _).symm
    _ = (coeff f 0 * coeff g 0) * coeff f i := by rw [h0]
    _ = coeff f 0 * (coeff g 0 * coeff f i) := mul_assoc _ _ _
    _ = 0 := by rw [hgi, mul_zero]

/-- **Units of reduced `σ`-compatible skew polynomial extensions**: over a reduced `σ`-compatible
semiring `R`, an element `f : OreExtension σ 0` is a unit if and only if `f.natDegree = 0` and
`IsUnit (f.coeff 0)`. -/
theorem isUnit_iff_natDegree_eq_zero_of_isReduced {f : OreExtension σ 0} :
    IsUnit f ↔ f.natDegree = 0 ∧ IsUnit (f.coeff 0) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hdeg, hu0⟩ ↦ ?_⟩
  · subst hu
    have hfg : (u : OreExtension σ 0) * ↑u⁻¹ = 1 := Units.mul_inv u
    have hgf : (↑u⁻¹ : OreExtension σ 0) * u = 1 := Units.inv_mul u
    have h01 : coeff (u : OreExtension σ 0) 0 * coeff (↑u⁻¹ : OreExtension σ 0) 0 = 1 := by
      rw [← coeff_mul_zero_eq, hfg, ← C_one, coeff_C]; simp
    have h02 : coeff (↑u⁻¹ : OreExtension σ 0) 0 * coeff (u : OreExtension σ 0) 0 = 1 := by
      rw [← coeff_mul_zero_eq, hgf, ← C_one, coeff_C]; simp
    exact ⟨natDegree_eq_zero_of_mul_eq_one_of_isReduced hfg, ⟨⟨_, _, h01, h02⟩, rfl⟩⟩
  · have hfC : f = C (coeff f 0) := by
      ext i
      cases i with
      | zero => simp
      | succ i => simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i + 1)]
    rw [hfC]
    simpa only [CRingHom_eq_C] using hu0.map (CRingHom (σ := σ) (δ := 0))

end UnitsReduced

section UnitsTwoPrimal

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  [Ring.IsTwoPrimal R] [Ring.IsCompatible R (σ : R →+* R)]

private theorem primeRadical_le_jacobson_ring (A : Type*) [Ring A] :
    Ring.primeRadical A ≤ Ring.jacobson A :=
  (Ring.primeRadical_le_levitzkiRadical A).trans
    ((Ring.levitzkiRadical_le_upperNilradical A).trans (Ring.upperNilradical_le_jacobson A))

/-- **Chen's Unit Theorem (Corollary 2.14)**: over a `2`-primal `σ`-compatible ring `R`,
`f : OreExtension σ 0` is a unit if and only if `f.coeff 0` is a unit in `R` and `f.coeff i ∈
Ring.primeRadical R` for every `i ≥ 1`. -/
theorem isUnit_iff_isTwoPrimal {f : OreExtension σ 0} :
    IsUnit f ↔ IsUnit (f.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R := by
  have hker : RingHom.ker (quotientPrimeRadicalOreHom σ) ≤ Ring.jacobson (OreExtension σ 0) := by
    refine le_trans (fun p hp ↦ ?_) (primeRadical_le_jacobson_ring (OreExtension σ 0))
    rw [RingHom.mem_ker] at hp
    refine mem_primeRadical_iff_forall_coeff_mem.mpr fun i ↦ ?_
    have hci : coeff (quotientPrimeRadicalOreHom σ p) i = 0 := by rw [hp, coeff_zero]
    rwa [quotientPrimeRadicalOreHom_coeff, Ideal.Quotient.eq_zero_iff_mem] at hci
  have hlocal : IsLocalHom (quotientPrimeRadicalOreHom σ) :=
    Ring.isLocalHom_of_surjective_of_ker_le_jacobson
      (quotientPrimeRadicalOreHom_surjective σ) hker
  have hredQ : IsReduced (R ⧸ Ring.primeRadical R) :=
    Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
  have hcompQ : Ring.IsCompatible (R ⧸ Ring.primeRadical R)
      ((Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom : R ⧸ Ring.primeRadical R →+* _) :=
    Ring.isCompatible_quotientPrimeRadicalHom (σ : R →+* R)
  rw [← isUnit_map_iff (quotientPrimeRadicalOreHom σ) f, isUnit_iff_natDegree_eq_zero_of_isReduced]
  have hdeg : (quotientPrimeRadicalOreHom σ f).natDegree = 0 ↔
      ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R := by
    rw [← Nat.le_zero, natDegree_le_iff]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hci : coeff (quotientPrimeRadicalOreHom σ f) i = 0 := h i (by omega)
      rwa [quotientPrimeRadicalOreHom_coeff, Ideal.Quotient.eq_zero_iff_mem] at hci
    · rw [quotientPrimeRadicalOreHom_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact h i (by omega)
  have h0 : IsUnit ((quotientPrimeRadicalOreHom σ f).coeff 0) ↔ IsUnit (f.coeff 0) := by
    rw [quotientPrimeRadicalOreHom_coeff]
    exact Ring.isUnit_quotient_mk_iff_of_le_jacobson (primeRadical_le_jacobson_ring R)
  rw [hdeg, h0, and_comm]

end UnitsTwoPrimal

end

end TauCeti.OreExtension

/-! ### 4. Nontrivial positive and negative sharpness witnesses -/

section Witnesses

/-- The integer ring `ℤ` is compatible with the identity map `id`. -/
theorem Int.isCompatible_id : Ring.IsCompatible ℤ id :=
  Ring.IsCompatible.id

namespace DualNumber

open TauCeti OreExtension

/-- In `DualNumber ℤ`, the nilpotent generator `DualNumber.eps` belongs to
`Ring.primeRadical (DualNumber ℤ)`. -/
theorem eps_mem_primeRadical_int :
    (DualNumber.eps : DualNumber ℤ) ∈ Ring.primeRadical (DualNumber ℤ) :=
  Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent ⟨2, DualNumber.eps_pow_two⟩

/-- Over `DualNumber ℤ`, `1 + C DualNumber.eps * X` in `(DualNumber ℤ)[X; id, 0]` is a unit if
and only if `DualNumber.eps ∈ Ring.primeRadical (DualNumber ℤ)` (and both hold). -/
theorem isUnit_one_add_C_eps_mul_X_iff :
    IsUnit ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X) ↔
      (DualNumber.eps : DualNumber ℤ) ∈ Ring.primeRadical (DualNumber ℤ) := by
  have hf_eq : (1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X =
      C 1 + monomial 1 DualNumber.eps := by
    rw [C_one, ← pow_one (X : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0),
      C_mul_X_pow_eq_monomial]
  have hf1 : ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X).coeff 1 =
      DualNumber.eps := by
    rw [hf_eq, coeff_add, coeff_C, coeff_monomial]
    simp
  rw [isUnit_iff_isTwoPrimal]
  refine ⟨fun ⟨_, h⟩ ↦ by simpa [hf1] using h 1 le_rfl, fun heps ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
  · have hf0 : ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X).coeff 0 =
        1 := by
      rw [hf_eq, coeff_add, coeff_C, coeff_monomial]
      simp
    rw [hf0]
    exact isUnit_one
  · rcases eq_or_lt_of_le hi with rfl | hgt
    · rwa [hf1]
    · have hfi : ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) +
          C DualNumber.eps * X).coeff i = 0 := by
        rw [hf_eq, coeff_add, coeff_C, coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h
          (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero]
      rw [hfi]
      exact (Ring.primeRadical (DualNumber ℤ)).zero_mem

/-- Both sides of `DualNumber.isUnit_one_add_C_eps_mul_X_iff` hold, and `1 + X` is not a unit in
`(DualNumber ℤ)[X; id, 0]` because `1 ∉ Ring.primeRadical (DualNumber ℤ)`. -/
theorem isUnit_one_add_C_eps_mul_X_and_not_isUnit_one_add_X :
    IsUnit ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + C DualNumber.eps * X) ∧
      ¬ IsUnit ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + X) := by
  refine ⟨isUnit_one_add_C_eps_mul_X_iff.mpr eps_mem_primeRadical_int, fun hu ↦ ?_⟩
  have h1mem : (1 : DualNumber ℤ) ∈ Ring.primeRadical (DualNumber ℤ) := by
    have hc1 : ((1 : OreExtension (AlgHom.id ℤ (DualNumber ℤ)) 0) + X).coeff 1 = 1 := by
      rw [coeff_add, ← C_one, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
        coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    simpa only [hc1] using (isUnit_iff_isTwoPrimal.mp hu).2 1 le_rfl
  exact not_isNilpotent_one (Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp h1mem)

/-- Non-identity compatible `ℤ`-algebra automorphism on `DualNumber ℤ` sending `ε ↦ -ε`. -/
noncomputable def negEpsAlgHom : DualNumber ℤ →ₐ[ℤ] DualNumber ℤ :=
  DualNumber.lift ⟨(Algebra.ofId ℤ (DualNumber ℤ), -DualNumber.eps),
    by simp, fun _ ↦ (DualNumber.commute_eps_left _).neg_left⟩

/-- Pointwise evaluation formula for `DualNumber.negEpsAlgHom`. -/
@[simp, grind =]
theorem negEpsAlgHom_apply (x : DualNumber ℤ) :
    negEpsAlgHom x = TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd := by
  have h : negEpsAlgHom x =
      TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inl x.snd * (-DualNumber.eps) := rfl
  rw [h, mul_neg, TrivSqZeroExt.inl_mul_eq_smul, ← DualNumber.inr_eq_smul_eps]
  rfl

/-- The sign-flipping involution `negEpsAlgHom` on `DualNumber ℤ` is compatible (`a * b = 0 ↔
a * negEpsAlgHom b = 0`), yielding a nontrivial noncommutative `2`-primal skew polynomial ring
`OreExtension negEpsAlgHom 0`. -/
theorem isCompatible_negEpsAlgHom :
    Ring.IsCompatible (DualNumber ℤ) (negEpsAlgHom : DualNumber ℤ →+* DualNumber ℤ) := by
  refine ⟨fun {a b} ↦ ?_⟩
  have hfst : ∀ x : DualNumber ℤ,
      ((negEpsAlgHom : DualNumber ℤ →+* DualNumber ℤ) x).fst = x.fst := fun x ↦ by
    change (negEpsAlgHom x).fst = x.fst; simp
  have hsnd : ∀ x : DualNumber ℤ,
      ((negEpsAlgHom : DualNumber ℤ →+* DualNumber ℤ) x).snd = -x.snd := fun x ↦ by
    change (negEpsAlgHom x).snd = -x.snd; simp
  constructor <;> intro h <;> apply TrivSqZeroExt.ext
  · have h1 := congrArg TrivSqZeroExt.fst h
    simpa [hfst] using h1
  · have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, mul_eq_zero] at h1
    rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero] at h2
    rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, hfst, hsnd, mul_neg]
    rcases h1 with ha0 | hb0
    · simp only [ha0, zero_mul, neg_zero, zero_add] at h2 ⊢
      exact h2
    · simp only [hb0, mul_zero, add_zero] at h2 ⊢
      exact neg_eq_zero.mpr h2
  · have h1 := congrArg TrivSqZeroExt.fst h
    simpa [hfst] using h1
  · have h1 := congrArg TrivSqZeroExt.fst h
    have h2 := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero, mul_eq_zero, hfst] at h1
    rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero, hfst, hsnd, mul_neg] at h2
    rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero]
    rcases h1 with ha0 | hb0
    · simp only [ha0, zero_mul, neg_zero, zero_add] at h2 ⊢
      exact h2
    · simp only [hb0, mul_zero, add_zero] at h2 ⊢
      exact neg_eq_zero.mp h2

/-- Because `DualNumber ℤ` is `2`-primal and `DualNumber.negEpsAlgHom`-compatible, the twisted
noncommutative skew polynomial ring `OreExtension DualNumber.negEpsAlgHom 0` is `2`-primal. -/
theorem isTwoPrimal_oreExtension_negEps : Ring.IsTwoPrimal (OreExtension negEpsAlgHom 0) := by
  have : Ring.IsCompatible (DualNumber ℤ) (negEpsAlgHom : DualNumber ℤ →+* DualNumber ℤ) :=
    isCompatible_negEpsAlgHom
  exact isTwoPrimal_of_isTwoPrimal_of_isCompatible

end DualNumber

namespace Prod

open TauCeti OreExtension

/-- Negative sharpness witness: on the reduced commutative ring `ℤ × ℤ`, the coordinate-swap ring
automorphism `RingEquiv.prodComm` is **not** compatible, since `(1, 0) * (0, 1) = 0` whereas
`(1, 0) * RingEquiv.prodComm (0, 1) = (1, 0) ≠ 0`. -/
theorem not_isCompatible_swap_int :
    ¬ Ring.IsCompatible (ℤ × ℤ) (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ) := by
  intro h
  have hmul : ((1 : ℤ), (0 : ℤ)) * (0, 1) = 0 := by ext <;> simp
  have hswap := (Ring.IsCompatible.mul_map_eq_zero_iff (R := ℤ × ℤ)
    (α := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ))).mp hmul
  simp at hswap

private noncomputable def swapIntAlgHom : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ :=
  (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom

private theorem C_one_zero_mul_X_sq_swap :
    (C (σ := swapIntAlgHom) (δ := 0) ((1 : ℤ), (0 : ℤ)) * X) ^ 2 = 0 := by
  have hX : X * C (σ := swapIntAlgHom) (δ := 0) ((1 : ℤ), (0 : ℤ)) = C (0, 1) * X := by
    rw [X_mul_C_zero]
    rfl
  have h0 : ((1 : ℤ), (0 : ℤ)) * (0, 1) = 0 := by ext <;> simp
  calc
    (C (σ := swapIntAlgHom) (δ := 0) ((1 : ℤ), (0 : ℤ)) * X) ^ 2
      = (C ((1 : ℤ), (0 : ℤ)) * X) * (C ((1 : ℤ), (0 : ℤ)) * X) := sq _
    _ = C ((1 : ℤ), (0 : ℤ)) * (X * C ((1 : ℤ), (0 : ℤ))) * X := by simp only [mul_assoc]
    _ = (C ((1 : ℤ), (0 : ℤ)) * C ((0 : ℤ), (1 : ℤ))) * (X * X) := by
        rw [hX]; simp only [mul_assoc]
    _ = 0 := by rw [← C_mul, h0, map_zero, zero_mul]

/-- Sharpness for reducedness: although `ℤ × ℤ` is reduced and `RingEquiv.prodComm` is an
automorphism, `OreExtension (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom 0` is
not reduced (`(C (1, 0) * X) ^ 2 = 0` while `C (1, 0) * X ≠ 0`), and `1 + C (1, 0) * X` is a
degree-`1` unit. -/
theorem not_isReduced_oreExtension_swap_int :
    let σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom
    ¬ IsReduced (OreExtension σ 0) ∧
      IsUnit ((1 : OreExtension σ 0) +
        C (σ := σ) (δ := 0) ((1 : ℤ), (0 : ℤ)) * (X : OreExtension σ 0)) := by
  intro σ
  set z : OreExtension σ 0 := C ((1 : ℤ), (0 : ℤ)) * (X : OreExtension σ 0)
  have hz2 : z ^ 2 = 0 := C_one_zero_mul_X_sq_swap
  have hzne : z ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p ↦ coeff p 1) h0
    simp [z] at h1
  refine ⟨fun hred ↦ hzne (hred.eq_zero z ⟨2, hz2⟩), ⟨⟨1 + z, 1 - z, ?_, ?_⟩, rfl⟩⟩
  · calc
      (1 + z) * (1 - z) = 1 - z * z := by
        rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, ← sq, hz2]
        simp
      _ = 1 := by rw [← sq, hz2, sub_zero]
  · calc
      (1 - z) * (1 + z) = 1 - z * z := by
        rw [sub_mul, mul_add, mul_add, one_mul, mul_one, ← sq, hz2]
        simp
      _ = 1 := by rw [← sq, hz2, sub_zero]

/-- Sharpness for `2`-primality:
`OreExtension (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom 0` is not `2`-primal
because `C (1, 0) * X` is nilpotent (`(C (1, 0) * X) ^ 2 = 0`) yet generates an `m`-sequence
`n ↦ C (1, 0) * X ^ (2 ^ (n + 1) - 1)` that never hits `0`. -/
theorem not_isTwoPrimal_oreExtension_swap_int :
    let σ : ℤ × ℤ →ₐ[ℤ] ℤ × ℤ := (RingEquiv.prodComm : ℤ × ℤ ≃+* ℤ × ℤ).toRingHom.toIntAlgHom
    ¬ Ring.IsTwoPrimal (OreExtension σ 0) := by
  intro σ h2p
  set z : OreExtension swapIntAlgHom 0 := C ((1 : ℤ), (0 : ℤ)) * X
  have hznil : IsNilpotent z := ⟨2, C_one_zero_mul_X_sq_swap⟩
  have hz_str : IsStronglyNilpotent z :=
    Ring.mem_primeRadical_iff_isStronglyNilpotent.mp (h2p.mem_primeRadical_of_isNilpotent hznil)
  let seq : ℕ → OreExtension swapIntAlgHom 0 :=
    fun n ↦ C ((1 : ℤ), (0 : ℤ)) * X ^ (2 ^ (n + 1) - 1)
  have hseq0 : seq 0 = z := by
    dsimp only [seq, z]
    rw [zero_add, pow_one, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  have hseqM : Ring.IsMSequence seq := by
    intro n
    refine ⟨X, ?_⟩
    have heven : ∃ m : ℕ, 2 ^ (n + 1) = 2 * m := ⟨2 ^ n, by ring⟩
    have hXpow : (X : OreExtension swapIntAlgHom 0) ^ (2 ^ (n + 1)) * C ((1 : ℤ), (0 : ℤ)) =
        C ((1 : ℤ), (0 : ℤ)) * X ^ (2 ^ (n + 1)) := by
      rw [X_pow_mul_C_zero]
      have h2iter : (swapIntAlgHom : ℤ × ℤ → ℤ × ℤ)^[2] ((1 : ℤ), (0 : ℤ)) = (1, 0) := rfl
      have hiter : ∀ m : ℕ, (swapIntAlgHom : ℤ × ℤ → ℤ × ℤ)^[2 * m] (1, 0) = (1, 0) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
            rw [Nat.mul_succ, Function.iterate_add_apply, h2iter, ih]
      obtain ⟨m, hm⟩ := heven
      rw [hm, hiter m]
    have hpow_pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow_succ : 2 ^ (n + 2) - 1 = (2 ^ (n + 1) - 1) + 2 ^ (n + 1) := by
      have : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
      omega
    have hcommX : (X : OreExtension swapIntAlgHom 0) ^ (2 ^ (n + 1) - 1) * X ^ (2 ^ (n + 1)) =
        X ^ (2 ^ (n + 1)) * X ^ (2 ^ (n + 1) - 1) := by
      rw [← pow_add, add_comm, pow_add]
    have hprod10 : ((1 : ℤ), (0 : ℤ)) * (1, 0) = (1, 0) := by ext <;> simp
    have hc : C (σ := swapIntAlgHom) (δ := 0) ((1 : ℤ), (0 : ℤ)) * C (1, 0) = C (1, 0) := by
      rw [← C_mul, hprod10]
    have hsplit : (X : OreExtension swapIntAlgHom 0) ^ (2 ^ (n + 1)) =
        X ^ (2 ^ (n + 1) - 1) * X := by
      rw [← pow_succ, Nat.sub_add_cancel hpow_pos]
    dsimp only [seq]
    calc
      C ((1 : ℤ), (0 : ℤ)) * X ^ (2 ^ (n + 2) - 1)
        = C ((1 : ℤ), (0 : ℤ)) * (X ^ (2 ^ (n + 1) - 1) * X ^ (2 ^ (n + 1))) := by
          rw [hpow_succ, pow_add]
      _ = (C ((1 : ℤ), (0 : ℤ)) * C (1, 0)) *
            (X ^ (2 ^ (n + 1)) * X ^ (2 ^ (n + 1) - 1)) := by
          rw [hcommX, hc]
      _ = C ((1 : ℤ), (0 : ℤ)) *
            (C (1, 0) * X ^ (2 ^ (n + 1))) * X ^ (2 ^ (n + 1) - 1) := by
          simp only [mul_assoc]
      _ = C ((1 : ℤ), (0 : ℤ)) *
            (X ^ (2 ^ (n + 1)) * C (1, 0)) * X ^ (2 ^ (n + 1) - 1) := by
          rw [hXpow]
      _ = (C ((1 : ℤ), (0 : ℤ)) * X ^ (2 ^ (n + 1) - 1)) * X *
            (C ((1 : ℤ), (0 : ℤ)) * X ^ (2 ^ (n + 1) - 1)) := by
          rw [hsplit]; simp only [mul_assoc]
  obtain ⟨n, hn⟩ := hz_str seq hseq0 hseqM
  have hc := congrArg (fun p ↦ coeff p (2 ^ (n + 1) - 1)) hn
  simp [seq, C_mul_X_pow_eq_monomial] at hc

end Prod

end Witnesses
