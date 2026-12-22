module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic

/-!
# Non-Archimedean Multiplicative Seminorms, Additive Valuations, and Convex Subgroups

This module develops the valuation-theoretic bridge between Berkovich non-Archimedean
multiplicative ring seminorms, Krull additive valuations, valuation subrings, order-convex
additive subgroups, and Archimedean classes:

1. **Berkovich Non-Archimedean Multiplicative Seminorms and Unit Balls**:
   `MulRingSeminorm.IsBerkovich` characterizes unital ultrametric multiplicative ring seminorms
   `v : MulRingSeminorm R` (`v 1 = 1 ∧ IsNonarchimedean v`), together with the ultrametric
   isosceles principle (`MulRingSeminorm.IsBerkovich.map_add_eq_max_of_ne`), the finite-sum unique
   strict-maximizer theorem (`MulRingSeminorm.IsBerkovich.map_sum_eq_of_lt`), the prime support
   ideal `MulRingSeminorm.suppIdeal`, the closed unit subring `MulRingSeminorm.closedUnitSubring`,
   the proper open unit ideal `MulRingSeminorm.openUnitIdeal`, functorial pullback
   `MulRingSeminorm.comap`, the tuple Gauss norm `MulRingSeminorm.gaussNorm`, and Weierstrass
   distinguished tuples `MulRingSeminorm.IsWeierstrassDistinguished`.
2. **Additive Valuations and Valuation Subrings**:
   For additive ring valuations `v : AddValuation R Γ₀`, `AddValuation.map_sum_eq_of_lt` proves
   that a finite sum with a unique strict valuation minimizer attains that minimum valuation. Over
   a field `K`, `AddValuation.valuationSubring` constructs the valuation subring
   `{x : K | 0 ≤ w x}` and identifies its maximal ideal with `{x | 0 < w (x : K)}`
   (`AddValuation.mem_maximalIdeal_valuationSubring_iff`).
3. **Order-Convex Additive Subgroups and Archimedean Classes**:
   `AddSubgroup.toConvexSubgroup` and `AddSubgroup.ordConnectedEquivConvexSubgroup` transport
   order-convex additive subgroups of `Γ` across `Multiplicative Γ` to `TauCeti.ConvexSubgroup`,
   deducing total inclusion ordering (`AddSubgroup.le_total_of_ordConnected`) from
   `TauCeti.ConvexSubgroup.le_total`, alongside the strict mutual natural-multiple characterization
   `ArchimedeanClass.mk_eq_mk_iff_lt` for nonzero elements.

## Main declarations

* `MulRingSeminorm.IsBerkovich`, `MulRingSeminorm.suppIdeal`,
  `MulRingSeminorm.closedUnitSubring`, `MulRingSeminorm.openUnitIdeal`,
  `MulRingSeminorm.comap`, `MulRingSeminorm.closedUnitSubringMap`,
  `MulRingSeminorm.gaussNorm`, `MulRingSeminorm.IsWeierstrassDistinguished`
* `MulRingSeminorm.IsBerkovich.map_add_eq_max_of_ne`,
  `MulRingSeminorm.IsBerkovich.map_sum_eq_of_lt`, `MulRingSeminorm.suppIdeal_isPrime`,
  `MulRingSeminorm.openUnitIdeal_ne_top`,
  `MulRingSeminorm.IsWeierstrassDistinguished.gaussNorm_eq_one`
* `AddValuation.map_sum_eq_of_lt`, `AddValuation.valuationSubring`,
  `AddValuation.mem_maximalIdeal_valuationSubring_iff`
* `AddSubgroup.toConvexSubgroup`, `AddSubgroup.ordConnectedEquivConvexSubgroup`,
  `AddSubgroup.le_total_of_ordConnected`, `ArchimedeanClass.mk_eq_mk_iff_lt`
* `MulRingSeminorm.exists_isBerkovich_and_not_isBerkovich_rat`,
  `MulRingSeminorm.exists_isWeierstrassDistinguished_and_not_rat`,
  `AddSubgroup.exists_ordConnected_and_not_ordConnected_lex_int`
-/

@[expose] public section

/-! ### Berkovich Non-Archimedean Multiplicative Ring Seminorms -/

namespace MulRingSeminorm

section NonAssocRing

variable {R : Type*} [NonAssocRing R]

/-- A multiplicative ring seminorm `v : MulRingSeminorm R` is a *Berkovich non-Archimedean
multiplicative seminorm* if `v 1 = 1` and `v` satisfies the ultrametric inequality
`∀ x y, v (x + y) ≤ max (v x) (v y)`. -/
def IsBerkovich (v : MulRingSeminorm R) : Prop :=
  v 1 = 1 ∧ IsNonarchimedean v

/-- Definitional unfolding of `MulRingSeminorm.IsBerkovich`. -/
theorem isBerkovich_def (v : MulRingSeminorm R) :
    v.IsBerkovich = (v 1 = 1 ∧ IsNonarchimedean v) :=
  rfl

/-- Characterization of `MulRingSeminorm.IsBerkovich` as `v 1 = 1` and `IsNonarchimedean v`. -/
@[grind =]
theorem isBerkovich_iff (v : MulRingSeminorm R) :
    v.IsBerkovich ↔ v 1 = 1 ∧ IsNonarchimedean v :=
  Iff.rfl

/-- Since every bundled `MulRingSeminorm` satisfies `v 1 = 1`, `IsBerkovich v` is equivalent to
`IsNonarchimedean v`. -/
theorem isBerkovich_iff_isNonarchimedean (v : MulRingSeminorm R) :
    v.IsBerkovich ↔ IsNonarchimedean v :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨map_one v, h⟩⟩

/-- Any ring admitting a `MulRingSeminorm` is nontrivial because `v 1 = 1 ≠ 0 = v 0`. -/
theorem nontrivial_of_mulRingSeminorm (v : MulRingSeminorm R) : Nontrivial R := by
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 : v 1 = 1 := map_one v
  rw [h10, map_zero] at h1
  exact zero_ne_one h1

namespace IsBerkovich

/-- Normalization `v 1 = 1` of a Berkovich multiplicative seminorm. -/
theorem map_one {v : MulRingSeminorm R} (hv : v.IsBerkovich) : v 1 = 1 :=
  hv.1

/-- Underlying `IsNonarchimedean` property of a Berkovich multiplicative seminorm. -/
theorem isNonarchimedean {v : MulRingSeminorm R} (hv : v.IsBerkovich) : IsNonarchimedean v :=
  hv.2

/-- Ultrametric triangle inequality `v (x + y) ≤ max (v x) (v y)`. -/
theorem map_add_le_max {v : MulRingSeminorm R} (hv : v.IsBerkovich) (x y : R) :
    v (x + y) ≤ max (v x) (v y) :=
  hv.2 x y

/-- Ultrametric subtraction inequality `v (x - y) ≤ max (v x) (v y)`. -/
theorem map_sub_le_max {v : MulRingSeminorm R} (hv : v.IsBerkovich) (x y : R) :
    v (x - y) ≤ max (v x) (v y) := by
  rw [sub_eq_add_neg, ← map_neg_eq_map v y]
  exact hv.2 x (-y)

/-- Strict right dominance in the ultrametric triangle inequality: `v x < v y → v (x + y) = v y`. -/
theorem map_add_eq_right_of_lt {v : MulRingSeminorm R} (hv : v.IsBerkovich) {x y : R}
    (hlt : v x < v y) : v (x + y) = v y :=
  hv.2.add_eq_right_of_lt (map_neg_eq_map v) hlt

/-- Strict left dominance in the ultrametric triangle inequality: `v y < v x → v (x + y) = v x`. -/
theorem map_add_eq_left_of_lt {v : MulRingSeminorm R} (hv : v.IsBerkovich) {x y : R}
    (hlt : v y < v x) : v (x + y) = v x :=
  hv.2.add_eq_left_of_lt (map_neg_eq_map v) hlt

/-- **Ultrametric isosceles principle**: whenever `v x ≠ v y`, `v (x + y) = max (v x) (v y)`. -/
theorem map_add_eq_max_of_ne {v : MulRingSeminorm R} (hv : v.IsBerkovich) {x y : R}
    (hne : v x ≠ v y) : v (x + y) = max (v x) (v y) :=
  hv.2.add_eq_max_of_ne (map_neg_eq_map v) hne

/-- Ultrametric isosceles principle for differences: `v x ≠ v y → v (x - y) = max (v x) (v y)`. -/
theorem map_sub_eq_max_of_ne {v : MulRingSeminorm R} (hv : v.IsBerkovich) {x y : R}
    (hne : v x ≠ v y) : v (x - y) = max (v x) (v y) := by
  rw [sub_eq_add_neg, hv.map_add_eq_max_of_ne (by rwa [map_neg_eq_map]), map_neg_eq_map]

/-- A Berkovich multiplicative seminorm is bounded by `1` on natural casts. -/
theorem apply_natCast_le_one {v : MulRingSeminorm R} (hv : v.IsBerkovich) (n : ℕ) :
    v n ≤ 1 :=
  hv.2.apply_natCast_le_one (by rw [map_zero, hv.1]; exact zero_le_one) hv.1

/-- A Berkovich multiplicative seminorm is bounded by `1` on integer casts. -/
theorem apply_intCast_le_one {v : MulRingSeminorm R} (hv : v.IsBerkovich) (n : ℤ) :
    v n ≤ 1 :=
  hv.2.apply_intCast_le_one (by rw [map_zero, hv.1]; exact zero_le_one) hv.1 (map_neg_eq_map v)

/-- Finite ultrametric inequality over a nonempty `Finset`. -/
theorem map_sum_le_sup' {ι : Type*} {v : MulRingSeminorm R} (hv : v.IsBerkovich)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    v (∑ i ∈ s, f i) ≤ s.sup' hs (fun i ↦ v (f i)) :=
  hv.2.apply_sum_le_sup hs

/-- **Finite-sum unique strict maximizer principle**: if `i₀ ∈ s` strictly dominates `v (f i)` for
every `i ∈ s \ {i₀}`, then `v (∑ i ∈ s, f i) = v (f i₀)`. -/
theorem map_sum_eq_of_lt {ι : Type*} {v : MulRingSeminorm R} (hv : v.IsBerkovich)
    {s : Finset ι} {f : ι → R} {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hmax : ∀ i ∈ s, i ≠ i₀ → v (f i) < v (f i₀)) :
    v (∑ i ∈ s, f i) = v (f i₀) :=
  hv.2.apply_sum_eq_of_lt f (map_neg_eq_map v) hi₀ hmax

end IsBerkovich

/-- The trivial norm `(1 : MulRingSeminorm R)` on a nontrivial ring without zero divisors is a
Berkovich non-Archimedean multiplicative seminorm. -/
theorem isBerkovich_one [DecidableEq R] [NoZeroDivisors R] [Nontrivial R] :
    (1 : MulRingSeminorm R).IsBerkovich := by
  refine ⟨by simp, fun x y ↦ ?_⟩
  by_cases hxy : x + y = 0
  · rw [apply_one (x + y), ite_eq_left hxy]
    exact le_max_of_le_left (apply_nonneg (1 : MulRingSeminorm R) x)
  · rw [apply_one (x + y), ite_eq_right hxy]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy0 ↦ hxy (by rw [hx, hy0, add_zero])
      rw [apply_one y, ite_eq_right hy]
      exact le_max_right _ _
    · rw [apply_one x, ite_eq_right hx]
      exact le_max_left _ _

end NonAssocRing

/-! ### Support Ideal, Closed Unit Subring, and Open Unit Ideal -/

section Ring

variable {R : Type*} [Ring R]

/-- The *support ideal* `{x : R | v x = 0}` of a multiplicative ring seminorm `v`. -/
def suppIdeal (v : MulRingSeminorm R) : Ideal R where
  carrier := {x : R | v x = 0}
  add_mem' {x y} hx hy :=
    le_antisymm ((map_add_le_add v x y).trans_eq (by rw [hx, hy, add_zero])) (apply_nonneg v _)
  zero_mem' := map_zero v
  smul_mem' r {x} hx := by
    change v (r * x) = 0
    rw [map_mul, hx, mul_zero]

/-- Membership characterization for `MulRingSeminorm.suppIdeal`. -/
@[simp, grind =]
theorem mem_suppIdeal_iff (v : MulRingSeminorm R) {x : R} :
    x ∈ v.suppIdeal ↔ v x = 0 :=
  Iff.rfl

/-- Carrier set of `MulRingSeminorm.suppIdeal`. -/
@[simp]
theorem coe_suppIdeal (v : MulRingSeminorm R) :
    (v.suppIdeal : Set R) = {x : R | v x = 0} :=
  rfl

/-- The identity `1` never belongs to `v.suppIdeal` because `v 1 = 1`. -/
theorem one_notMem_suppIdeal (v : MulRingSeminorm R) : (1 : R) ∉ v.suppIdeal := by
  rw [mem_suppIdeal_iff, map_one]
  exact one_ne_zero

/-- The support ideal `v.suppIdeal` is always a proper ideal. -/
theorem suppIdeal_ne_top (v : MulRingSeminorm R) : v.suppIdeal ≠ ⊤ :=
  fun htop ↦ v.one_notMem_suppIdeal (htop ▸ Submodule.mem_top)

/-- Adding an element of `v.suppIdeal` leaves `v` unchanged. -/
theorem map_add_eq_of_mem_suppIdeal (v : MulRingSeminorm R) (x : R) {s : R}
    (hs : s ∈ v.suppIdeal) : v (x + s) = v x := by
  have hs0 : v s = 0 := hs
  refine le_antisymm ((map_add_le_add v x s).trans_eq (by rw [hs0, add_zero])) ?_
  calc
    v x = v (x + s + -s) := by rw [add_neg_cancel_right]
    _ ≤ v (x + s) + v (-s) := map_add_le_add v (x + s) (-s)
    _ = v (x + s) := by rw [map_neg_eq_map, hs0, add_zero]

/-- The *closed unit subring* `R°(v) = {x : R | v x ≤ 1}` of a Berkovich non-Archimedean
multiplicative seminorm `v`. -/
def closedUnitSubring (v : MulRingSeminorm R) (hv : v.IsBerkovich) : Subring R where
  carrier := {x : R | v x ≤ 1}
  mul_mem' {x y} hx hy := by
    change v (x * y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg v y) hx).trans hy
  one_mem' := hv.map_one.le
  add_mem' {x y} hx hy := (hv.map_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by
    change v 0 ≤ 1
    rw [map_zero]
    exact zero_le_one
  neg_mem' {x} hx := by
    change v (-x) ≤ 1
    rwa [map_neg_eq_map]

/-- Membership characterization for `MulRingSeminorm.closedUnitSubring`. -/
@[simp, grind =]
theorem mem_closedUnitSubring_iff (v : MulRingSeminorm R) (hv : v.IsBerkovich) {x : R} :
    x ∈ v.closedUnitSubring hv ↔ v x ≤ 1 :=
  Iff.rfl

/-- Carrier set of `MulRingSeminorm.closedUnitSubring`. -/
@[simp]
theorem coe_closedUnitSubring (v : MulRingSeminorm R) (hv : v.IsBerkovich) :
    (v.closedUnitSubring hv : Set R) = {x : R | v x ≤ 1} :=
  rfl

/-- Every element of `v.suppIdeal` belongs to `v.closedUnitSubring hv`. -/
theorem mem_closedUnitSubring_of_mem_suppIdeal {v : MulRingSeminorm R} (hv : v.IsBerkovich)
    {x : R} (hx : x ∈ v.suppIdeal) : x ∈ v.closedUnitSubring hv := by
  rw [mem_closedUnitSubring_iff, (v.mem_suppIdeal_iff).mp hx]
  exact zero_le_one

/-- Every integer cast belongs to the closed unit subring `v.closedUnitSubring hv`. -/
theorem intCast_mem_closedUnitSubring (v : MulRingSeminorm R) (hv : v.IsBerkovich) (n : ℤ) :
    (n : R) ∈ v.closedUnitSubring hv :=
  hv.apply_intCast_le_one n

/-- The *open unit ideal* `R°°(v) = {x ∈ R°(v) | v x < 1}` of `v.closedUnitSubring hv`. -/
def openUnitIdeal (v : MulRingSeminorm R) (hv : v.IsBerkovich) :
    Ideal (v.closedUnitSubring hv) where
  carrier := {x : v.closedUnitSubring hv | v (x : R) < 1}
  add_mem' {x y} hx hy := (hv.map_add_le_max (x : R) (y : R)).trans_lt (max_lt hx hy)
  zero_mem' := by
    change v (0 : R) < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' r {x} hx := by
    change v ((r : R) * (x : R)) < 1
    rw [map_mul]
    rcases (apply_nonneg v (x : R)).eq_or_lt with hx0 | hxpos
    · rw [← hx0, mul_zero]
      exact zero_lt_one
    · exact (mul_le_of_le_one_left hxpos.le r.property).trans_lt hx

/-- Carrier set of `MulRingSeminorm.openUnitIdeal`. -/
theorem openUnitIdeal_def (v : MulRingSeminorm R) (hv : v.IsBerkovich) :
    (v.openUnitIdeal hv : Set (v.closedUnitSubring hv)) =
      {x : v.closedUnitSubring hv | v (x : R) < 1} :=
  rfl

/-- Membership characterization for `MulRingSeminorm.openUnitIdeal`. -/
@[simp, grind =]
theorem mem_openUnitIdeal_iff (v : MulRingSeminorm R) (hv : v.IsBerkovich)
    {x : v.closedUnitSubring hv} :
    x ∈ v.openUnitIdeal hv ↔ v (x : R) < 1 :=
  Iff.rfl

/-- The multiplicative identity `1` does not belong to `v.openUnitIdeal hv`. -/
theorem one_notMem_openUnitIdeal (v : MulRingSeminorm R) (hv : v.IsBerkovich) :
    (1 : v.closedUnitSubring hv) ∉ v.openUnitIdeal hv := by
  rw [mem_openUnitIdeal_iff, OneMemClass.coe_one, hv.map_one]
  exact lt_irrefl 1

/-- The open unit ideal `v.openUnitIdeal hv` is a proper ideal of `v.closedUnitSubring hv`. -/
theorem openUnitIdeal_ne_top (v : MulRingSeminorm R) (hv : v.IsBerkovich) :
    v.openUnitIdeal hv ≠ ⊤ :=
  fun htop ↦ v.one_notMem_openUnitIdeal hv (htop ▸ Submodule.mem_top)

/-- Every unit of `v.closedUnitSubring hv` has seminorm equal to `1`. -/
theorem eq_one_of_isUnit_closedUnitSubring {v : MulRingSeminorm R} (hv : v.IsBerkovich)
    {x : v.closedUnitSubring hv} (hx : IsUnit x) : v (x : R) = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hmul : v ((u : v.closedUnitSubring hv) : R) *
      v (((u⁻¹ : (v.closedUnitSubring hv)ˣ) : v.closedUnitSubring hv) : R) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, hv.map_one]
  have hle₁ : v ((u : v.closedUnitSubring hv) : R) ≤ 1 := (u : v.closedUnitSubring hv).property
  have hle₂ : v (((u⁻¹ : (v.closedUnitSubring hv)ˣ) : v.closedUnitSubring hv) : R) ≤ 1 :=
    ((u⁻¹ : (v.closedUnitSubring hv)ˣ) : v.closedUnitSubring hv).property
  by_contra hne
  have hlt₁ : v ((u : v.closedUnitSubring hv) : R) < 1 := lt_of_le_of_ne hle₁ hne
  rcases (apply_nonneg v
      (((u⁻¹ : (v.closedUnitSubring hv)ˣ) : v.closedUnitSubring hv) : R)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at hmul
    exact zero_ne_one hmul
  · exact ((mul_le_of_le_one_right (apply_nonneg v _) hle₂).trans_lt hlt₁).ne hmul

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, the support ideal `v.suppIdeal` of any multiplicative ring
seminorm `v : MulRingSeminorm R` is a prime ideal. -/
theorem suppIdeal_isPrime (v : MulRingSeminorm R) : v.suppIdeal.IsPrime := by
  refine ⟨v.suppIdeal_ne_top, fun {x y} hxy ↦ ?_⟩
  rw [mem_suppIdeal_iff, map_mul, mul_eq_zero] at hxy
  exact hxy

/-- Over a commutative ring `R`, `v.IsBerkovich` implies `v.suppIdeal.IsPrime` and
`v.openUnitIdeal hv ≠ ⊤`. -/
theorem IsBerkovich.suppIdeal_isPrime_and_openUnitIdeal_ne_top {v : MulRingSeminorm R}
    (hv : v.IsBerkovich) :
    v.suppIdeal.IsPrime ∧ v.openUnitIdeal hv ≠ ⊤ :=
  ⟨v.suppIdeal_isPrime, v.openUnitIdeal_ne_top hv⟩

end CommRing

/-! ### Functorial Pullback Along Ring Homomorphisms -/

section Comap

/-- Pullback `φ^* v = v ∘ φ` of a multiplicative ring seminorm along a ring homomorphism
`φ : A →+* B`. -/
def comap {A B : Type*} [NonAssocRing A] [NonAssocRing B] (φ : A →+* B)
    (v : MulRingSeminorm B) : MulRingSeminorm A where
  toFun a := v (φ a)
  map_zero' := by rw [map_zero, map_zero]
  add_le' a b := by
    rw [map_add]
    exact map_add_le_add v (φ a) (φ b)
  neg' a := by rw [map_neg, map_neg_eq_map]
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]

/-- Evaluation of the pullback seminorm `v.comap φ` at `a`. -/
@[simp, grind =]
theorem comap_apply {A B : Type*} [NonAssocRing A] [NonAssocRing B] (φ : A →+* B)
    (v : MulRingSeminorm B) (a : A) :
    v.comap φ a = v (φ a) :=
  rfl

/-- Pulling back a multiplicative ring seminorm along the identity homomorphism is the identity. -/
@[simp]
theorem comap_id {A : Type*} [NonAssocRing A] (v : MulRingSeminorm A) :
    v.comap (RingHom.id A) = v := by
  ext a
  rfl

/-- Contravariant functoriality of `MulRingSeminorm.comap` along a composition of ring
homomorphisms between non-associative rings. -/
theorem comap_comp {A B C : Type*} [NonAssocRing A] [NonAssocRing B] [NonAssocRing C]
    (ψ : B →+* C) (φ : A →+* B) (v : MulRingSeminorm C) :
    v.comap (ψ.comp φ) = (v.comap ψ).comap φ := by
  ext a
  rfl

/-- Pullback along a ring homomorphism preserves the Berkovich non-Archimedean condition. -/
theorem IsBerkovich.comap {A B : Type*} [NonAssocRing A] [NonAssocRing B] (φ : A →+* B)
    {v : MulRingSeminorm B} (hv : v.IsBerkovich) :
    (v.comap φ).IsBerkovich :=
  ⟨by rw [comap_apply, φ.map_one, hv.map_one], fun x y ↦ by
    rw [comap_apply, φ.map_add]
    exact hv.map_add_le_max (φ x) (φ y)⟩

/-- Along a surjective ring homomorphism, `v.comap φ` is Berkovich if and only if `v` is. -/
theorem isBerkovich_comap_iff_of_surjective {A B : Type*} [NonAssocRing A] [NonAssocRing B]
    {φ : A →+* B} (hφ : Function.Surjective φ) {v : MulRingSeminorm B} :
    (v.comap φ).IsBerkovich ↔ v.IsBerkovich := by
  refine ⟨fun h ↦ ⟨map_one v, fun x y ↦ ?_⟩, fun h ↦ h.comap φ⟩
  obtain ⟨a, rfl⟩ := hφ x
  obtain ⟨b, rfl⟩ := hφ y
  simpa only [comap_apply, map_add] using h.map_add_le_max a b

/-- Preimage compatibility for support ideals: `supp(φ^* v) = φ⁻¹(supp(v))`. -/
@[simp]
theorem suppIdeal_comap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (v : MulRingSeminorm B) :
    (v.comap φ).suppIdeal = v.suppIdeal.comap φ := by
  ext a
  rfl

/-- Preimage compatibility for closed unit subrings: `A°(φ^* v) = φ⁻¹(B°(v))`. -/
@[simp]
theorem closedUnitSubring_comap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {v : MulRingSeminorm B} (hv : v.IsBerkovich) :
    (v.comap φ).closedUnitSubring (hv.comap φ) = (v.closedUnitSubring hv).comap φ := by
  ext a
  rfl

/-- Induced ring homomorphism `A°(φ^* v) →+* B°(v)` restricting `φ : A →+* B` to closed unit
subrings. -/
def closedUnitSubringMap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {v : MulRingSeminorm B} (hv : v.IsBerkovich) :
    (v.comap φ).closedUnitSubring (hv.comap φ) →+* v.closedUnitSubring hv :=
  φ.restrict ((v.comap φ).closedUnitSubring (hv.comap φ)) (v.closedUnitSubring hv) fun _ ha ↦ ha

/-- Underlying value of `MulRingSeminorm.closedUnitSubringMap` in `B`. -/
@[simp, grind =]
theorem coe_closedUnitSubringMap_apply {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {v : MulRingSeminorm B} (hv : v.IsBerkovich)
    (x : (v.comap φ).closedUnitSubring (hv.comap φ)) :
    (closedUnitSubringMap φ hv x : B) = φ (x : A) :=
  rfl

/-- Preimage compatibility for open unit ideals: `A°°(φ^* v) = (φ|_{A°})⁻¹(B°°(v))`. -/
@[simp]
theorem openUnitIdeal_comap {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    {v : MulRingSeminorm B} (hv : v.IsBerkovich) :
    (v.comap φ).openUnitIdeal (hv.comap φ) =
      (v.openUnitIdeal hv).comap (closedUnitSubringMap φ hv) := by
  ext a
  rfl

/-- Ambient set-level preimage identity for open unit balls along `φ : A →+* B`. -/
theorem preimage_openUnitBall {A B : Type*} [NonAssocRing A] [NonAssocRing B] (φ : A →+* B)
    (v : MulRingSeminorm B) :
    {a : A | v.comap φ a < 1} = φ ⁻¹' {b : B | v b < 1} :=
  rfl

end Comap

/-! ### Tuple Gauss Norms and Weierstrass Distinguished Tuples -/

section GaussNorm

variable {R : Type*} [NonAssocRing R]

/-- The *Gauss norm* `max_{0 ≤ i ≤ N} v (c i)` of a coefficient tuple `c : Fin (N + 1) → R` with
respect to a multiplicative ring seminorm `v`. -/
def gaussNorm (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v (c i))

/-- Explicit supremum formula for `MulRingSeminorm.gaussNorm`. -/
theorem gaussNorm_def (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    v.gaussNorm c = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ v (c i)) :=
  rfl

/-- Each coefficient norm `v (c i)` is bounded above by `v.gaussNorm c`. -/
theorem le_gaussNorm (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) (i : Fin (N + 1)) :
    v (c i) ≤ v.gaussNorm c :=
  Finset.le_sup' (fun j ↦ v (c j)) (Finset.mem_univ i)

/-- Universal upper-bound property of `v.gaussNorm c`. -/
@[simp, grind =]
theorem gaussNorm_le_iff (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) {r : ℝ} :
    v.gaussNorm c ≤ r ↔ ∀ i : Fin (N + 1), v (c i) ≤ r := by
  simp only [gaussNorm, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

/-- Nonnegativity of the tuple Gauss norm. -/
theorem gaussNorm_nonneg (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    0 ≤ v.gaussNorm c :=
  (apply_nonneg v (c 0)).trans (v.le_gaussNorm c 0)

/-- The tuple Gauss norm is attained at some index `i : Fin (N + 1)`. -/
theorem exists_eq_gaussNorm (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R) :
    ∃ i : Fin (N + 1), v (c i) = v.gaussNorm c := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin (N + 1) ↦ v (c j))
  exact ⟨i, hi.symm⟩

/-- Pullback compatibility for tuple Gauss norms:
`(v.comap φ).gaussNorm c = v.gaussNorm (φ ∘ c)`. -/
@[simp]
theorem gaussNorm_comap {A B : Type*} [NonAssocRing A] [NonAssocRing B] (φ : A →+* B)
    (v : MulRingSeminorm B) {N : ℕ} (c : Fin (N + 1) → A) :
    (v.comap φ).gaussNorm c = v.gaussNorm (φ ∘ c) :=
  rfl

/-- A coefficient tuple `c : Fin (N + 1) → R` is *Weierstrass distinguished of degree `d`* with
respect to `v` if `v (c d) = 1`, `v (c i) ≤ 1` for `i < d`, and `v (c i) < 1` for `d < i`. -/
def IsWeierstrassDistinguished (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R)
    (d : Fin (N + 1)) : Prop :=
  v (c d) = 1 ∧ (∀ i : Fin (N + 1), i < d → v (c i) ≤ 1) ∧
    (∀ i : Fin (N + 1), d < i → v (c i) < 1)

/-- Definitional unfolding of `MulRingSeminorm.IsWeierstrassDistinguished`. -/
theorem isWeierstrassDistinguished_def (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R)
    (d : Fin (N + 1)) :
    v.IsWeierstrassDistinguished c d =
      (v (c d) = 1 ∧ (∀ i : Fin (N + 1), i < d → v (c i) ≤ 1) ∧
        (∀ i : Fin (N + 1), d < i → v (c i) < 1)) :=
  rfl

/-- Characterization of `MulRingSeminorm.IsWeierstrassDistinguished`. -/
@[simp, grind =]
theorem isWeierstrassDistinguished_iff (v : MulRingSeminorm R) {N : ℕ} (c : Fin (N + 1) → R)
    (d : Fin (N + 1)) :
    v.IsWeierstrassDistinguished c d ↔
      v (c d) = 1 ∧ (∀ i : Fin (N + 1), i < d → v (c i) ≤ 1) ∧
        (∀ i : Fin (N + 1), d < i → v (c i) < 1) :=
  Iff.rfl

namespace IsWeierstrassDistinguished

/-- At the distinguished degree `d`, `v (c d) = 1`. -/
theorem norm_eq_one {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R} {d : Fin (N + 1)}
    (hc : v.IsWeierstrassDistinguished c d) : v (c d) = 1 :=
  hc.1

/-- Below degree `d`, every coefficient has seminorm at most `1`. -/
theorem norm_le_one_of_lt {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R}
    {d i : Fin (N + 1)} (hc : v.IsWeierstrassDistinguished c d) (hi : i < d) :
    v (c i) ≤ 1 :=
  hc.2.1 i hi

/-- Above degree `d`, every coefficient has seminorm strictly less than `1`. -/
theorem norm_lt_one_of_gt {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R}
    {d i : Fin (N + 1)} (hc : v.IsWeierstrassDistinguished c d) (hi : d < i) :
    v (c i) < 1 :=
  hc.2.2 i hi

/-- Every coefficient of a Weierstrass distinguished tuple has seminorm at most `1`. -/
theorem norm_le_one {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R} {d : Fin (N + 1)}
    (hc : v.IsWeierstrassDistinguished c d) (i : Fin (N + 1)) :
    v (c i) ≤ 1 := by
  rcases lt_trichotomy i d with hlt | rfl | hgt
  · exact hc.norm_le_one_of_lt hlt
  · exact hc.norm_eq_one.le
  · exact (hc.norm_lt_one_of_gt hgt).le

/-- Every Weierstrass distinguished tuple has Gauss norm equal to `1`. -/
theorem gaussNorm_eq_one {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R} {d : Fin (N + 1)}
    (hc : v.IsWeierstrassDistinguished c d) :
    v.gaussNorm c = 1 :=
  le_antisymm ((v.gaussNorm_le_iff c).mpr hc.norm_le_one)
    (hc.norm_eq_one.symm.trans_le (v.le_gaussNorm c d))

/-- Uniqueness of the Weierstrass distinguished degree `d`. -/
theorem unique {v : MulRingSeminorm R} {N : ℕ} {c : Fin (N + 1) → R} {d₁ d₂ : Fin (N + 1)}
    (h₁ : v.IsWeierstrassDistinguished c d₁) (h₂ : v.IsWeierstrassDistinguished c d₂) :
    d₁ = d₂ := by
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact absurd h₂.norm_eq_one (h₁.norm_lt_one_of_gt hlt).ne
  · rfl
  · exact absurd h₁.norm_eq_one (h₂.norm_lt_one_of_gt hgt).ne

end IsWeierstrassDistinguished

/-- Pullback compatibility for Weierstrass distinguishedness along a ring homomorphism. -/
theorem isWeierstrassDistinguished_comap_iff {A B : Type*} [NonAssocRing A] [NonAssocRing B]
    (φ : A →+* B) (v : MulRingSeminorm B) {N : ℕ} (c : Fin (N + 1) → A) (d : Fin (N + 1)) :
    (v.comap φ).IsWeierstrassDistinguished c d ↔ v.IsWeierstrassDistinguished (φ ∘ c) d :=
  Iff.rfl

/-- Ultrametric Gauss bound on polynomial evaluation on the closed unit ball: if `v.IsBerkovich`
and `v x ≤ 1`, then `v (∑ i, c i * x ^ i) ≤ v.gaussNorm c`. -/
theorem IsBerkovich.map_eval_le_gaussNorm {R : Type*} [Ring R] {v : MulRingSeminorm R}
    (hv : v.IsBerkovich) {N : ℕ} (c : Fin (N + 1) → R) {x : R} (hx : v x ≤ 1) :
    v (∑ i : Fin (N + 1), c i * x ^ (i : ℕ)) ≤ v.gaussNorm c := by
  refine (hv.map_sum_le_sup' Finset.univ_nonempty
    (fun i : Fin (N + 1) ↦ c i * x ^ (i : ℕ))).trans ?_
  rw [Finset.sup'_le_iff]
  intro i _
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right (apply_nonneg v (c i))
    (pow_le_one₀ (apply_nonneg v x) hx)).trans (v.le_gaussNorm c i)

end GaussNorm

end MulRingSeminorm

/-! ### Additive Valuations, Finite Sums, and Valuation Subrings -/

namespace AddValuation

section FiniteSum

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- **Finite-sum unique strict minimizer principle for additive valuations**: if `i₀ ∈ s` satisfies
`v (f i₀) < v (f i)` for every `i ∈ s \ {i₀}`, then `v (∑ i ∈ s, f i) = v (f i₀)`. -/
theorem map_sum_eq_of_lt (v : AddValuation R Γ₀) {ι : Type*} {s : Finset ι} {f : ι → R}
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hmin : ∀ i ∈ s, i ≠ i₀ → v (f i₀) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f i₀) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  rcases (s.erase i₀).eq_empty_or_nonempty with hemp | ⟨j, hj⟩
  · rw [hemp, Finset.sum_empty, add_zero]
  · obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
    have hne_top : v (f i₀) ≠ ⊤ := (hmin j hj_mem hj_ne).ne_top
    have hlt_rest : v (f i₀) < v (∑ i ∈ s.erase i₀, f i) :=
      v.map_lt_sum hne_top fun i hi ↦
        hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    exact v.map_add_eq_of_lt_left hlt_rest

end FiniteSum

section ValuationSubring

variable {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- The *valuation subring* `𝒪_w = {x : K | 0 ≤ w x}` of a field `K` associated to an additive
valuation `w : AddValuation K Γ₀` (in particular `w : AddValuation K (WithTop Γ)` for any linearly
ordered additive commutative group `Γ`). -/
def valuationSubring (w : AddValuation K Γ₀) : ValuationSubring K where
  carrier := {x : K | 0 ≤ w x}
  mul_mem' {x y} hx hy := by
    change 0 ≤ w (x * y)
    rw [w.map_mul]
    exact add_nonneg hx hy
  one_mem' := by
    change 0 ≤ w 1
    rw [w.map_one]
  add_mem' {x y} hx hy := w.map_le_add hx hy
  zero_mem' := by
    change 0 ≤ w 0
    rw [w.map_zero]
    exact le_top
  neg_mem' {x} hx := by
    change 0 ≤ w (-x)
    rwa [w.map_neg]
  mem_or_inv_mem' x := by
    change 0 ≤ w x ∨ 0 ≤ w x⁻¹
    by_cases hx0 : x = 0
    · rw [hx0, w.map_zero]
      exact Or.inl le_top
    · have hsum : w x + w x⁻¹ = 0 := by
        rw [← w.map_mul, mul_inv_cancel₀ hx0, w.map_one]
      rcases le_total 0 (w x⁻¹) with hxi | hxi
      · exact Or.inr hxi
      · exact Or.inl (hsum ▸ add_le_of_nonpos_right hxi)

/-- Membership characterization for `AddValuation.valuationSubring`. -/
@[simp, grind =]
theorem mem_valuationSubring_iff (w : AddValuation K Γ₀) {x : K} :
    x ∈ w.valuationSubring ↔ 0 ≤ w x :=
  Iff.rfl

/-- Carrier set of `AddValuation.valuationSubring`. -/
@[simp]
theorem coe_valuationSubring (w : AddValuation K Γ₀) :
    (w.valuationSubring : Set K) = {x : K | 0 ≤ w x} :=
  rfl

/-- Pullback of additive valuations commutes with `AddValuation.valuationSubring`. -/
@[simp]
theorem valuationSubring_comap {L : Type*} [Field L] (φ : K →+* L) (w : AddValuation L Γ₀) :
    (w.comap φ).valuationSubring = w.valuationSubring.comap φ := by
  ext x
  rfl

/-- Over a nontrivial value monoid `Γ₀` (such as `WithTop Γ`), an element `x` of
`w.valuationSubring` is a unit if and only if `w (x : K) = 0`. -/
@[simp, grind =]
theorem isUnit_valuationSubring_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀)
    {x : w.valuationSubring} :
    IsUnit x ↔ w (x : K) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hsum : w ((u : w.valuationSubring) : K) +
        w (((u⁻¹ : w.valuationSubringˣ) : w.valuationSubring) : K) = 0 := by
      rw [← w.map_mul, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, w.map_one]
    exact le_antisymm
      (hsum ▸ le_add_of_nonneg_right ((u⁻¹ : w.valuationSubringˣ) : w.valuationSubring).property)
      (u : w.valuationSubring).property
  · intro hx0
    have hx_ne : (x : K) ≠ 0 := by
      intro h0
      have h1 : w (1 : K) = (⊤ : Γ₀) := by rw [w.map_one, ← hx0, h0, w.map_zero]
      exact one_ne_zero (w.top_iff.mp h1)
    have hinv_eq : w (x : K)⁻¹ = 0 := by
      have hsum : w (x : K) + w (x : K)⁻¹ = 0 := by
        rw [← w.map_mul, mul_inv_cancel₀ hx_ne, w.map_one]
      rwa [hx0, zero_add] at hsum
    refine IsUnit.of_mul_eq_one ⟨(x : K)⁻¹, hinv_eq.ge⟩ ?_
    ext
    exact mul_inv_cancel₀ hx_ne

/-- **Characterization of the maximal ideal of `w.valuationSubring`**: for any nontrivial value
monoid `Γ₀` (in particular `WithTop Γ`), `x ∈ 𝒪_w` lies in `𝔪_w` if and only if `0 < w (x : K)`. -/
@[grind =]
theorem mem_maximalIdeal_valuationSubring_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀)
    {x : w.valuationSubring} :
    x ∈ IsLocalRing.maximalIdeal w.valuationSubring ↔ 0 < w (x : K) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, w.isUnit_valuationSubring_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne x.property (Ne.symm hne), fun hlt ↦ hlt.ne'⟩

/-- Nonunits of `w.valuationSubring` inside `K` are precisely the elements of strictly positive
additive valuation. -/
@[simp]
theorem mem_nonunits_valuationSubring_iff [Nontrivial Γ₀] (w : AddValuation K Γ₀) {x : K} :
    x ∈ w.valuationSubring.nonunits ↔ 0 < w x := by
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  refine ⟨fun ⟨hx, hmax⟩ ↦ (w.mem_maximalIdeal_valuationSubring_iff (x := ⟨x, hx⟩)).mp hmax,
    fun hpos ↦ ⟨hpos.le, (w.mem_maximalIdeal_valuationSubring_iff (x := ⟨x, hpos.le⟩)).mpr hpos⟩⟩

end ValuationSubring

end AddValuation

/-! ### Order-Convex Additive Subgroups and Archimedean Classes -/

namespace AddSubgroup

section PartialOrder

variable {Γ : Type*} [AddGroup Γ] [PartialOrder Γ]

/-- Characterization of order-convexity (`Set.OrdConnected`) for an additive subgroup `H ≤ Γ`:
whenever `x, y ∈ H` and `x ≤ z ≤ y`, one has `z ∈ H`. -/
theorem ordConnected_iff (H : AddSubgroup Γ) :
    (H : Set Γ).OrdConnected ↔ ∀ ⦃x y z : Γ⦄, x ∈ H → y ∈ H → x ≤ z → z ≤ y → z ∈ H :=
  ⟨fun h _ _ _ hx hy hxz hzy ↦ h.out hx hy ⟨hxz, hzy⟩,
    fun h ↦ ⟨fun _ hx _ hy _ hz ↦ h hx hy hz.1 hz.2⟩⟩

/-- Transport an order-convex additive subgroup `H : AddSubgroup Γ` across `Multiplicative Γ` to a
bundled `TauCeti.ConvexSubgroup (Multiplicative Γ)`. -/
def toConvexSubgroup (H : AddSubgroup Γ) (hH : (H : Set Γ).OrdConnected) :
    TauCeti.ConvexSubgroup (Multiplicative Γ) where
  toSubgroup := AddSubgroup.toSubgroup H
  ordConnected' := ⟨fun _ ha _ hb _ hx ↦ hH.out ha hb hx⟩

/-- Underlying subgroup of `AddSubgroup.toConvexSubgroup`. -/
theorem toConvexSubgroup_def (H : AddSubgroup Γ) (hH : (H : Set Γ).OrdConnected) :
    (H.toConvexSubgroup hH).toSubgroup = AddSubgroup.toSubgroup H :=
  rfl

/-- Membership characterization for `AddSubgroup.toConvexSubgroup`. -/
@[simp, grind =]
theorem mem_toConvexSubgroup_iff (H : AddSubgroup Γ) (hH : (H : Set Γ).OrdConnected)
    {x : Multiplicative Γ} :
    x ∈ H.toConvexSubgroup hH ↔ x.toAdd ∈ H :=
  Iff.rfl

/-- Order inclusion characterization for `AddSubgroup.toConvexSubgroup`. -/
@[simp]
theorem toConvexSubgroup_le_iff {H₁ H₂ : AddSubgroup Γ}
    (h₁ : (H₁ : Set Γ).OrdConnected) (h₂ : (H₂ : Set Γ).OrdConnected) :
    H₁.toConvexSubgroup h₁ ≤ H₂.toConvexSubgroup h₂ ↔ H₁ ≤ H₂ :=
  Iff.rfl

/-- Order isomorphism identifying order-convex additive subgroups of `Γ` with
`TauCeti.ConvexSubgroup (Multiplicative Γ)`. -/
def ordConnectedEquivConvexSubgroup :
    {H : AddSubgroup Γ // (H : Set Γ).OrdConnected} ≃o
      TauCeti.ConvexSubgroup (Multiplicative Γ) where
  toFun H := H.val.toConvexSubgroup H.property
  invFun K :=
    ⟨AddSubgroup.toSubgroup.symm K.toSubgroup,
      ⟨fun _ ha _ hb _ hx ↦ K.ordConnected.out ha hb hx⟩⟩
  left_inv H := by
    ext x
    rfl
  right_inv K := by
    ext x
    rfl
  map_rel_iff' := Iff.rfl

/-- Forward application of `AddSubgroup.ordConnectedEquivConvexSubgroup`. -/
@[simp, grind =]
theorem ordConnectedEquivConvexSubgroup_apply
    (H : {H : AddSubgroup Γ // (H : Set Γ).OrdConnected}) :
    ordConnectedEquivConvexSubgroup H = H.val.toConvexSubgroup H.property :=
  rfl

/-- Underlying additive subgroup returned by `AddSubgroup.ordConnectedEquivConvexSubgroup.symm`. -/
@[simp, grind =]
theorem coe_ordConnectedEquivConvexSubgroup_symm_apply
    (K : TauCeti.ConvexSubgroup (Multiplicative Γ)) :
    (ordConnectedEquivConvexSubgroup.symm K).val = AddSubgroup.toSubgroup.symm K.toSubgroup :=
  rfl

end PartialOrder

section LinearOrder

variable {Γ : Type*} [AddGroup Γ] [LinearOrder Γ] [AddLeftMono Γ]

/-- **Total ordering of order-convex additive subgroups by inclusion**: in any linearly ordered
additive group `Γ` with monotone left addition, any two order-convex additive subgroups `H₁, H₂`
satisfy `H₁ ≤ H₂ ∨ H₂ ≤ H₁`. -/
theorem le_total_of_ordConnected {H₁ H₂ : AddSubgroup Γ}
    (h₁ : (H₁ : Set Γ).OrdConnected) (h₂ : (H₂ : Set Γ).OrdConnected) :
    H₁ ≤ H₂ ∨ H₂ ≤ H₁ := by
  have hmul : MulLeftMono (Multiplicative Γ) :=
    ⟨fun a b c (hbc : b.toAdd ≤ c.toAdd) ↦ add_le_add_right hbc a.toAdd⟩
  exact TauCeti.ConvexSubgroup.le_total (H₁.toConvexSubgroup h₁) (H₂.toConvexSubgroup h₂)

end LinearOrder

section OrderedAddCommGroup

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- In a linearly ordered additive commutative group, an additive subgroup `H` is order-convex if
and only if `y ∈ H` and `|x| ≤ |y|` imply `x ∈ H`. -/
theorem ordConnected_iff_abs_le {H : AddSubgroup Γ} :
    (H : Set Γ).OrdConnected ↔ ∀ ⦃x y : Γ⦄, y ∈ H → |x| ≤ |y| → x ∈ H := by
  rw [H.ordConnected_iff]
  constructor
  · intro h x y hy hxy
    have habs_mem : |y| ∈ H := abs_mem_iff.mpr hy
    obtain ⟨hlo, hhi⟩ := abs_le.mp hxy
    exact h (neg_mem habs_mem) habs_mem hlo hhi
  · intro h x y z hx hy hxz hzy
    rcases le_total 0 z with hz0 | hz0
    · have hy_abs : |z| ≤ |y| := by
        rw [abs_of_nonneg hz0]
        exact hzy.trans (le_abs_self y)
      exact h hy hy_abs
    · have hx_abs : |z| ≤ |x| := by
        rw [abs_of_nonpos hz0]
        exact (neg_le_neg hxz).trans (neg_le_abs x)
      exact h hx hx_abs

/-- Every closed Archimedean ball `ArchimedeanClass.closedBallAddSubgroup c` is an order-convex
additive subgroup of `Γ`. -/
theorem ordConnected_closedBallAddSubgroup (c : ArchimedeanClass Γ) :
    (ArchimedeanClass.closedBallAddSubgroup c : Set Γ).OrdConnected := by
  rw [ordConnected_iff_abs_le]
  intro x y hy hxy
  by_cases hc : c = ⊤
  · subst hc
    rw [ArchimedeanClass.closedBallAddSubgroup_top, mem_bot] at hy ⊢
    simpa [hy] using hxy
  · rw [ArchimedeanClass.mem_closedBallAddSubgroup_iff] at hy ⊢
    exact hy.trans (ArchimedeanClass.mk_le_mk_of_abs hxy)

/-- Every open Archimedean ball `ArchimedeanClass.ballAddSubgroup c` is an order-convex additive
subgroup of `Γ`. -/
theorem ordConnected_ballAddSubgroup (c : ArchimedeanClass Γ) :
    (ArchimedeanClass.ballAddSubgroup c : Set Γ).OrdConnected := by
  rw [ordConnected_iff_abs_le]
  intro x y hy hxy
  by_cases hc : c = ⊤
  · subst hc
    rw [ArchimedeanClass.ballAddSubgroup_top, mem_bot] at hy ⊢
    simpa [hy] using hxy
  · rw [ArchimedeanClass.mem_ballAddSubgroup_iff hc] at hy ⊢
    exact hy.trans_le (ArchimedeanClass.mk_le_mk_of_abs hxy)

end OrderedAddCommGroup

end AddSubgroup

namespace ArchimedeanClass

/-- **Strict mutual natural-multiple characterization of Archimedean equivalence**: two nonzero
elements `a, b ≠ 0` of a linearly ordered additive commutative group `Γ` belong to the same
`ArchimedeanClass` if and only if there exist `m, n : ℕ` with `|a| < m • |b|` and
`|b| < n • |a|`. -/
theorem mk_eq_mk_iff_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ArchimedeanClass.mk a = ArchimedeanClass.mk b ↔
      ∃ m n : ℕ, |a| < m • |b| ∧ |b| < n • |a| := by
  rw [le_antisymm_iff, mk_le_mk_iff_lt ha, mk_le_mk_iff_lt hb]
  exact ⟨fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ ↦ ⟨m, n, hm, hn⟩, fun ⟨m, n, hm, hn⟩ ↦ ⟨⟨n, hn⟩, ⟨m, hm⟩⟩⟩

end ArchimedeanClass

/-! ### Non-Vacuity and Non-Tautology Witnesses on `ℚ` and `ℤ ×ₗ ℤ` -/

namespace MulRingSeminorm

/-- The standard archimedean absolute value `q ↦ ((|q| : ℚ) : ℝ)` on `ℚ` as a bundled
`MulRingSeminorm ℚ`. -/
private def ratArchSeminorm : MulRingSeminorm ℚ where
  toFun q := ((|q| : ℚ) : ℝ)
  map_zero' := by simp
  add_le' p q := by exact_mod_cast abs_add_le p q
  neg' q := by simp
  map_one' := by simp
  map_mul' p q := by simp [abs_mul]

/-- Non-vacuity and non-tautology witness on the nontrivial field `ℚ`:
the trivial norm `(1 : MulRingSeminorm ℚ)` satisfies `IsBerkovich`, whereas the standard
archimedean absolute value on `ℚ` fails `IsBerkovich` (and its closed unit set
`{x : ℚ | v x ≤ 1}` fails to be closed under addition). -/
theorem exists_isBerkovich_and_not_isBerkovich_rat :
    (∃ v : MulRingSeminorm ℚ, v.IsBerkovich) ∧
      (∃ v : MulRingSeminorm ℚ, ¬ v.IsBerkovich ∧ v 1 ≤ 1 ∧ ¬ v (1 + 1) ≤ 1) := by
  refine ⟨⟨1, isBerkovich_one⟩, ⟨ratArchSeminorm, ?_, ?_, ?_⟩⟩
  · intro hv
    have h2 := hv.map_add_le_max 1 1
    change ((|(1 : ℚ) + 1| : ℚ) : ℝ) ≤ max ((|(1 : ℚ)| : ℚ) : ℝ) ((|(1 : ℚ)| : ℚ) : ℝ) at h2
    norm_num at h2
  · change ((|(1 : ℚ)| : ℚ) : ℝ) ≤ 1
    norm_num
  · change ¬ ((|(1 : ℚ) + 1| : ℚ) : ℝ) ≤ 1
    norm_num

/-- Non-vacuity and non-tautology witness for `IsWeierstrassDistinguished` on `ℚ` equipped with
`(1 : MulRingSeminorm ℚ)`: the quadratic coefficient tuple `![0, 1, 0]` is Weierstrass
distinguished of degree `1` (with Gauss norm `1`), whereas `![1, 1, 1]` also has Gauss norm `1`
but is not Weierstrass distinguished of degree `1` (only of top degree `2`), and `![0, 0, 0]` is
not Weierstrass distinguished of any degree. -/
theorem exists_isWeierstrassDistinguished_and_not_rat :
    let v : MulRingSeminorm ℚ := 1
    v.IsWeierstrassDistinguished ![0, 1, 0] 1 ∧
      v.gaussNorm ![1, 1, 1] = 1 ∧
      ¬ v.IsWeierstrassDistinguished ![1, 1, 1] 1 ∧
      ∀ d : Fin 3, ¬ v.IsWeierstrassDistinguished ![0, 0, 0] d := by
  dsimp only
  refine ⟨⟨by simp, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_, ?_, fun d hd ↦ ?_⟩
  · fin_cases i
    · simp
    · exact absurd hi (lt_irrefl _)
    · exact absurd hi (by decide)
  · fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (lt_irrefl _)
    · simp
  · refine le_antisymm ?_ ?_
    · rw [gaussNorm_le_iff]
      intro i
      fin_cases i <;> simp
    · simpa using le_gaussNorm (1 : MulRingSeminorm ℚ) (![(1 : ℚ), 1, 1]) 0
  · intro h
    have h2 := h.norm_lt_one_of_gt (i := 2) (by decide)
    simp at h2
  · have h1 := hd.norm_eq_one
    fin_cases d <;> simp at h1

end MulRingSeminorm

namespace AddSubgroup

/-- Non-vacuity and non-tautology witness on the lexicographically ordered additive group
`ℤ ×ₗ ℤ`: the vertical subgroup `{x | (ofLex x).1 = 0}` is a proper nontrivial order-convex
additive subgroup separating the Archimedean classes of `toLex (1, 0)` and `toLex (0, 1)`, whereas
the horizontal subgroup `{x | (ofLex x).2 = 0}` is not order-convex. -/
theorem exists_ordConnected_and_not_ordConnected_lex_int :
    (∃ H : AddSubgroup (ℤ ×ₗ ℤ), H ≠ ⊥ ∧ H ≠ ⊤ ∧ (H : Set (ℤ ×ₗ ℤ)).OrdConnected) ∧
      (∃ H : AddSubgroup (ℤ ×ₗ ℤ), ¬ (H : Set (ℤ ×ₗ ℤ)).OrdConnected) ∧
      ArchimedeanClass.mk (toLex ((1 : ℤ), (0 : ℤ))) <
        ArchimedeanClass.mk (toLex ((0 : ℤ), (1 : ℤ))) := by
  let Hvert : AddSubgroup (ℤ ×ₗ ℤ) :=
    { carrier := {x | (ofLex x).1 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (ofLex a).1 + (ofLex b).1 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      neg_mem' := fun {a} ha ↦ by
        change -(ofLex a).1 = 0
        rw [ha, neg_zero] }
  let Hhoriz : AddSubgroup (ℤ ×ₗ ℤ) :=
    { carrier := {x | (ofLex x).2 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        change (ofLex a).2 + (ofLex b).2 = 0
        rw [ha, hb, add_zero]
      zero_mem' := rfl
      neg_mem' := fun {a} ha ↦ by
        change -(ofLex a).2 = 0
        rw [ha, neg_zero] }
  refine ⟨⟨Hvert, ?_, ?_, ?_⟩, ⟨Hhoriz, ?_⟩, ?_⟩
  · intro hbot
    have hmem : toLex ((0 : ℤ), (1 : ℤ)) ∈ Hvert := rfl
    rw [hbot, mem_bot] at hmem
    have hpair := congrArg ofLex hmem
    simp at hpair
  · intro htop
    have hmem : toLex ((1 : ℤ), (0 : ℤ)) ∈ Hvert := htop ▸ AddSubgroup.mem_top _
    change ((1 : ℤ), (0 : ℤ)).1 = 0 at hmem
    omega
  · rw [Hvert.ordConnected_iff]
    intro x y z hx hy hxz hzy
    have h1 : (ofLex x).1 ≤ (ofLex z).1 := (Prod.Lex.le_iff.mp hxz).elim le_of_lt (fun h ↦ h.1.le)
    have h2 : (ofLex z).1 ≤ (ofLex y).1 := (Prod.Lex.le_iff.mp hzy).elim le_of_lt (fun h ↦ h.1.le)
    change (ofLex z).1 = 0
    have hx' : (ofLex x).1 = 0 := hx
    have hy' : (ofLex y).1 = 0 := hy
    omega
  · intro hconn
    have h0 : toLex ((0 : ℤ), (0 : ℤ)) ∈ Hhoriz := rfl
    have h1 : toLex ((1 : ℤ), (0 : ℤ)) ∈ Hhoriz := rfl
    have hle1 : toLex ((0 : ℤ), (0 : ℤ)) ≤ toLex ((0 : ℤ), (1 : ℤ)) :=
      Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, by decide⟩)
    have hle2 : toLex ((0 : ℤ), (1 : ℤ)) ≤ toLex ((1 : ℤ), (0 : ℤ)) :=
      Prod.Lex.le_iff.mpr (Or.inl (by decide))
    have hmid : toLex ((0 : ℤ), (1 : ℤ)) ∈ Hhoriz := hconn.out h0 h1 ⟨hle1, hle2⟩
    change ((0 : ℤ), (1 : ℤ)).2 = 0 at hmid
    omega
  · rw [ArchimedeanClass.mk_lt_mk]
    intro n
    have habs1 : |toLex ((0 : ℤ), (1 : ℤ))| = toLex ((0 : ℤ), (1 : ℤ)) :=
      abs_of_nonneg (Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, by decide⟩))
    have habs2 : |toLex ((1 : ℤ), (0 : ℤ))| = toLex ((1 : ℤ), (0 : ℤ)) :=
      abs_of_nonneg (Prod.Lex.le_iff.mpr (Or.inl (by decide)))
    rw [habs1, habs2]
    refine Prod.Lex.lt_iff.mpr (Or.inl ?_)
    have hfst : (ofLex (n • toLex ((0 : ℤ), (1 : ℤ)))).1 = 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [succ_nsmul]
        change (ofLex (k • toLex ((0 : ℤ), (1 : ℤ)))).1 + 0 = 0
        omega
    rw [hfst]
    exact zero_lt_one

end AddSubgroup
