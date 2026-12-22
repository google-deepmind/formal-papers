module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.SimpleRing.Matrix
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.Tactic.NoncommRing

/-!
# Herstein's Lie and Jordan Structure Theorems for Simple Associative Rings

This module develops I. N. Herstein's structure theory of Lie ideals, commutator generation, and
additive Jordan ideals in associative, prime, and simple rings, with characteristic-`2` sharpness:

- **Lie ideals, commutator normalizers, and additive Jordan ideals (`AddSubgroup`)**:
  `AddSubgroup.IsLieIdeal`, its order isomorphism `AddSubgroup.isLieIdealOrderIsoLieIdeal` with
  `LieIdeal ℤ R`, the commutator subgroup `AddSubgroup.lieCommutator` bridged to
  `TauCeti.commutatorSubmodule ℤ R`, Herstein's normalizer `AddSubgroup.commutatorNormalizer` and
  `AddSubgroup.IsLieIdeal.normalizerSubring`, and `AddSubgroup.IsAddJordanIdeal`.
- **Herstein's Lie ideal dichotomy and commutator generation**: characteristic-free normalizer
  and ideal-containment properties, double-commutator centrality in `2`-torsion-free prime rings,
  the Lie ideal dichotomy over simple unital rings with `(2 : R) ≠ 0`, perfectness of `[R, R]`,
  full non-unital subring generation `NonUnitalSubring.closure {⁅x, y⁆} = ⊤`, projective Lie
  simplicity of `[R, R]`, and active characteristic-`0` witnesses on `Matrix (Fin 2) (Fin 2) ℚ`.
- **Herstein's Jordan ideal simplicity and characteristic-`2` sharpness**: universal `2`-multiples
  in additive Jordan ideals over `[NonUnitalRing R]`, simplicity (`U = ⊥ ∨ U = ⊤`) over simple
  unital rings with `(2 : R) ≠ 0`, and the simultaneous counterexample
  `Matrix.charTwoBisymmetricSubgroup` in `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main declarations

* `AddSubgroup`: `IsLieIdeal`, `isLieIdealOrderIsoLieIdeal`, `lieCommutator`,
  `lieCommutator_top_top_eq_commutatorSubmodule`, `commutatorNormalizer`,
  `IsLieIdeal.normalizerSubring`, `IsAddJordanIdeal`; `TwoSidedIdeal.isAddJordanIdeal`.
* `AddSubgroup.IsLieIdeal`: `le_normalizerSubring`, `center_le_normalizerSubring`,
  `span_lie_normalizerSubring_subset`, `le_center_or_lieCommutator_top_le`,
  `subset_center_or_lieCommutator_top_le`; `LieIdeal.le_center_or_lieCommutator_top_le`.
* `Ring`: `mem_center_of_forall_lie_lie_eq_zero`, `mem_center_of_forall_lie_lie_eq_zero_nsmul`.
* `AddSubgroup`: `not_lieCommutator_top_subset_center`, `lieCommutator_lieCommutator_top_eq_self`,
  `le_inf_center_or_eq_lieCommutator_top`; `NonUnitalSubring.closure_commutators_eq_top`.
* `AddSubgroup.IsAddJordanIdeal`: `two_nsmul_mul_mul_self_mem`, `two_nsmul_mul_mul_add_mem`,
  `two_nsmul_mul_assoc_add_mem`, `two_nsmul_lie_mul_mem`, `two_nsmul_mul_lie_mem`,
  `eq_bot_or_eq_top`.
* `Matrix`: `charTwoBisymmetricSubgroup`, `charTwoBisymmetricSubgroup_isLieIdeal`,
  `not_charTwoBisymmetricSubgroup_subset_center`,
  `not_lieCommutator_top_le_charTwoBisymmetricSubgroup`,
  `charTwoBisymmetricSubgroup_isAddJordanIdeal`, `charTwoBisymmetricSubgroup_ne_bot`,
  `charTwoBisymmetricSubgroup_ne_top`, `closure_commutators_fin_two_rat_eq_top`.
-/

public section

/-! ### 1. Lie ideals, commutator subgroups, normalizers, and additive Jordan ideals -/

namespace AddSubgroup

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- An additive subgroup `L` of a (possibly non-unital, possibly non-associative) ring `R` is a
*Lie ideal* if it absorbs ring commutators `⁅r, u⁆ = r * u - u * r` for all `r : R` and
`u ∈ L`. -/
def IsLieIdeal (L : AddSubgroup R) : Prop := ∀ (r : R) {u : R}, u ∈ L → ⁅r, u⁆ ∈ L

/-- Definitional expansion of `AddSubgroup.IsLieIdeal`. -/
theorem isLieIdeal_def (L : AddSubgroup R) :
    L.IsLieIdeal = ∀ (r : R) {u : R}, u ∈ L → ⁅r, u⁆ ∈ L := by rfl

/-- Characterization of `AddSubgroup.IsLieIdeal`: `L` is a Lie ideal iff `⁅r, u⁆ ∈ L` for all
`r : R` and `u ∈ L`. -/
@[simp, grind =]
theorem isLieIdeal_iff {L : AddSubgroup R} :
    L.IsLieIdeal ↔ ∀ (r : R) {u : R}, u ∈ L → ⁅r, u⁆ ∈ L := Iff.rfl

/-- Right commutator absorption for a Lie ideal `L`: `u ∈ L → ⁅r, u⁆ ∈ L`. -/
theorem IsLieIdeal.lie_mem_right {L : AddSubgroup R} (hL : L.IsLieIdeal) (r : R) {u : R}
    (hu : u ∈ L) : ⁅r, u⁆ ∈ L := hL r hu

/-- Left commutator absorption for a Lie ideal `L`: `u ∈ L → ⁅u, r⁆ ∈ L`. -/
theorem IsLieIdeal.lie_mem_left {L : AddSubgroup R} (hL : L.IsLieIdeal) {u : R} (hu : u ∈ L)
    (r : R) : ⁅u, r⁆ ∈ L := by
  have hneg : -⁅r, u⁆ = ⁅u, r⁆ := by simp [Ring.lie_def]
  exact hneg ▸ L.neg_mem (hL r hu)

/-- The zero additive subgroup `⊥` is a Lie ideal. -/
theorem isLieIdeal_bot : (⊥ : AddSubgroup R).IsLieIdeal := by
  intro r u hu; rw [mem_bot] at hu ⊢; simp [hu, Ring.lie_def]

/-- The improper additive subgroup `⊤` is a Lie ideal. -/
theorem isLieIdeal_top : (⊤ : AddSubgroup R).IsLieIdeal := fun _ _ _ ↦ mem_top _

/-- Binary supremum of two Lie ideals is a Lie ideal. -/
theorem IsLieIdeal.sup {L₁ L₂ : AddSubgroup R} (h₁ : L₁.IsLieIdeal) (h₂ : L₂.IsLieIdeal) :
    (L₁ ⊔ L₂).IsLieIdeal := by
  intro r u hu; rw [AddSubgroup.mem_sup] at hu ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  refine ⟨⁅r, a⁆, h₁ r ha, ⁅r, b⁆, h₂ r hb, ?_⟩
  simp only [Ring.lie_def, mul_add, add_mul]; abel

/-- Binary infimum of two Lie ideals is a Lie ideal. -/
theorem IsLieIdeal.inf {L₁ L₂ : AddSubgroup R} (h₁ : L₁.IsLieIdeal) (h₂ : L₂.IsLieIdeal) :
    (L₁ ⊓ L₂).IsLieIdeal := fun r _ hu ↦ ⟨h₁ r hu.1, h₂ r hu.2⟩

/-- The *Lie commutator subgroup* `[L₁, L₂]` of two additive subgroups `L₁, L₂ : AddSubgroup R`,
defined as the additive subgroup generated by all ring commutators `⁅x, y⁆` (`x ∈ L₁`, `y ∈ L₂`). -/
def lieCommutator (L₁ L₂ : AddSubgroup R) : AddSubgroup R :=
  AddSubgroup.closure {z : R | ∃ x ∈ L₁, ∃ y ∈ L₂, ⁅x, y⁆ = z}

/-- Definitional expansion of `AddSubgroup.lieCommutator`. -/
theorem lieCommutator_def (L₁ L₂ : AddSubgroup R) :
    lieCommutator L₁ L₂ = AddSubgroup.closure {z : R | ∃ x ∈ L₁, ∃ y ∈ L₂, ⁅x, y⁆ = z} := by rfl

/-- Every commutator `⁅x, y⁆` with `x ∈ L₁` and `y ∈ L₂` lies in `lieCommutator L₁ L₂`. -/
theorem lie_mem_lieCommutator {L₁ L₂ : AddSubgroup R} {x y : R} (hx : x ∈ L₁) (hy : y ∈ L₂) :
    ⁅x, y⁆ ∈ lieCommutator L₁ L₂ := AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

/-- Universal property of `AddSubgroup.lieCommutator`: `lieCommutator L₁ L₂ ≤ K` iff `K` contains
all commutators `⁅x, y⁆` with `x ∈ L₁` and `y ∈ L₂`. -/
@[simp, grind =]
theorem lieCommutator_le_iff {L₁ L₂ K : AddSubgroup R} :
    lieCommutator L₁ L₂ ≤ K ↔ ∀ ⦃x : R⦄, x ∈ L₁ → ∀ ⦃y : R⦄, y ∈ L₂ → ⁅x, y⁆ ∈ K := by
  rw [lieCommutator_def, AddSubgroup.closure_le]
  constructor
  · intro h x hx y hy; exact h ⟨x, hx, y, hy, rfl⟩
  · rintro h z ⟨x, hx, y, hy, rfl⟩; exact h hx hy

/-- Bridge identifying the derived additive commutator subgroup `lieCommutator ⊤ ⊤` with the
underlying additive subgroup of `TauCeti.commutatorSubmodule ℤ R`. -/
theorem lieCommutator_top_top_eq_commutatorSubmodule :
    lieCommutator (⊤ : AddSubgroup R) ⊤ = (TauCeti.commutatorSubmodule ℤ R).toAddSubgroup := by
  refine le_antisymm (lieCommutator_le_iff.mpr fun x _ y _ ↦
    TauCeti.mul_sub_mul_mem_commutatorSubmodule ℤ R x y) fun z hz ↦ ?_
  have hker : TauCeti.commutatorSubmodule ℤ R ≤
      LinearMap.ker ((lieCommutator (⊤ : AddSubgroup R) ⊤).toIntSubmodule).mkQ := by
    rw [TauCeti.commutatorSubmodule_le_ker_iff]; intro x y
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact lie_mem_lieCommutator (mem_top x) (mem_top y)
  have h0 := LinearMap.mem_ker.mp (hker hz)
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0

/-- Herstein's *commutator normalizer* $T(L) = \{t \in R \mid \forall r \in R,\, [t, r] \in L\}$
of an additive subgroup `L : AddSubgroup R`, bundled as an `AddSubgroup R`. -/
def commutatorNormalizer (L : AddSubgroup R) : AddSubgroup R where
  carrier := {t : R | ∀ r : R, ⁅t, r⁆ ∈ L}
  zero_mem' r := by
    have h0 : ⁅(0 : R), r⁆ = 0 := by simp [Ring.lie_def]
    rw [h0]; exact L.zero_mem
  add_mem' {a b} ha hb r := by
    have hadd : ⁅a + b, r⁆ = ⁅a, r⁆ + ⁅b, r⁆ := by simp only [Ring.lie_def, add_mul, mul_add]; abel
    exact hadd ▸ L.add_mem (ha r) (hb r)
  neg_mem' {a} ha r := by
    have hneg : ⁅-a, r⁆ = -⁅a, r⁆ := by simp only [Ring.lie_def, neg_mul, mul_neg]; abel
    exact hneg ▸ L.neg_mem (ha r)

/-- Carrier-set characterization of `AddSubgroup.commutatorNormalizer`. -/
theorem commutatorNormalizer_def (L : AddSubgroup R) :
    (L.commutatorNormalizer : Set R) = {t : R | ∀ r : R, ⁅t, r⁆ ∈ L} := by rfl

/-- Membership criterion for `AddSubgroup.commutatorNormalizer`: `t` lies in
`L.commutatorNormalizer` iff `⁅t, r⁆ ∈ L` for all `r : R`. -/
@[simp, grind =]
theorem mem_commutatorNormalizer_iff {L : AddSubgroup R} {t : R} :
    t ∈ L.commutatorNormalizer ↔ ∀ r : R, ⁅t, r⁆ ∈ L := Iff.rfl

/-- Every Lie ideal `L` is contained in its commutator normalizer `L.commutatorNormalizer`. -/
theorem IsLieIdeal.le_commutatorNormalizer {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    L ≤ L.commutatorNormalizer := fun _ hu r ↦ hL.lie_mem_left hu r

/-- An additive subgroup `U` of a (possibly non-unital, possibly non-associative) ring `R` is an
*additive Jordan ideal* if `u * x + x * u ∈ U` for all `u ∈ U` and `x : R`. -/
def IsAddJordanIdeal (U : AddSubgroup R) : Prop := ∀ {u : R}, u ∈ U → ∀ x : R, u * x + x * u ∈ U

/-- Definitional expansion of `AddSubgroup.IsAddJordanIdeal`. -/
theorem isAddJordanIdeal_def (U : AddSubgroup R) :
    U.IsAddJordanIdeal = ∀ {u : R}, u ∈ U → ∀ x : R, u * x + x * u ∈ U := by rfl

/-- Characterization of `AddSubgroup.IsAddJordanIdeal`: `U` is an additive Jordan ideal iff
`u * x + x * u ∈ U` for all `u ∈ U` and `x : R`. -/
@[simp, grind =]
theorem isAddJordanIdeal_iff {U : AddSubgroup R} :
    U.IsAddJordanIdeal ↔ ∀ {u : R}, u ∈ U → ∀ x : R, u * x + x * u ∈ U := Iff.rfl

/-- The zero additive subgroup `⊥` is an additive Jordan ideal. -/
theorem isAddJordanIdeal_bot : (⊥ : AddSubgroup R).IsAddJordanIdeal := by
  intro u hu x; rw [mem_bot] at hu ⊢; simp [hu]

/-- The improper additive subgroup `⊤` is an additive Jordan ideal. -/
theorem isAddJordanIdeal_top : (⊤ : AddSubgroup R).IsAddJordanIdeal := fun _ _ ↦ mem_top _

/-- Binary supremum of two additive Jordan ideals is an additive Jordan ideal. -/
theorem IsAddJordanIdeal.sup {U₁ U₂ : AddSubgroup R} (h₁ : U₁.IsAddJordanIdeal)
    (h₂ : U₂.IsAddJordanIdeal) : (U₁ ⊔ U₂).IsAddJordanIdeal := by
  intro u hu x; rw [AddSubgroup.mem_sup] at hu ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  refine ⟨a * x + x * a, h₁ ha x, b * x + x * b, h₂ hb x, ?_⟩
  simp only [add_mul, mul_add]; abel

/-- Binary infimum of two additive Jordan ideals is an additive Jordan ideal. -/
theorem IsAddJordanIdeal.inf {U₁ U₂ : AddSubgroup R} (h₁ : U₁.IsAddJordanIdeal)
    (h₂ : U₂.IsAddJordanIdeal) : (U₁ ⊓ U₂).IsAddJordanIdeal :=
  fun hu x ↦ ⟨h₁ hu.1 x, h₂ hu.2 x⟩

end NonUnitalNonAssocRing

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R]

/-- Over an associative (possibly non-unital) ring `R`, the Lie commutator subgroup
`lieCommutator L₁ L₂` of two Lie ideals `L₁, L₂` is again a Lie ideal, by the Jacobi identity. -/
theorem isLieIdeal_lieCommutator {L₁ L₂ : AddSubgroup R} (h₁ : L₁.IsLieIdeal)
    (h₂ : L₂.IsLieIdeal) : (lieCommutator L₁ L₂).IsLieIdeal := by
  intro r u hu; rw [lieCommutator_def] at hu
  induction hu using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have hjac : ⁅r, ⁅x, y⁆⁆ = ⁅⁅r, x⁆, y⁆ + ⁅x, ⁅r, y⁆⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    exact hjac ▸ add_mem (lie_mem_lieCommutator (h₁ r hx) hy) (lie_mem_lieCommutator hx (h₂ r hy))
  | zero =>
    have h0 : ⁅r, (0 : R)⁆ = 0 := by simp [Ring.lie_def]
    rw [h0]; exact zero_mem _
  | add a b _ _ ha hb =>
    have hadd : ⁅r, a + b⁆ = ⁅r, a⁆ + ⁅r, b⁆ := by
      simp only [Ring.lie_def, mul_add, add_mul]; abel
    exact hadd ▸ add_mem ha hb
  | neg a _ ha =>
    have hneg : ⁅r, -a⁆ = -⁅r, a⁆ := by simp only [Ring.lie_def, mul_neg, neg_mul]; abel
    exact hneg ▸ neg_mem ha

/-- Over an associative (possibly non-unital) ring `R`, the derived commutator subgroup
`lieCommutator ⊤ ⊤` (`[R, R]`) is a Lie ideal of `R`. -/
theorem isLieIdeal_lieCommutator_top_top : (lieCommutator (⊤ : AddSubgroup R) ⊤).IsLieIdeal :=
  isLieIdeal_lieCommutator isLieIdeal_top isLieIdeal_top

end NonUnitalRing

end AddSubgroup

namespace TwoSidedIdeal

/-- Every two-sided ideal `I` of a (possibly non-unital, possibly non-associative) ring `R` is an
additive Jordan ideal via `I.toNonUnitalSubring.toAddSubgroup`. -/
theorem isAddJordanIdeal {R : Type*} [NonUnitalNonAssocRing R] (I : TwoSidedIdeal R) :
    I.toNonUnitalSubring.toAddSubgroup.IsAddJordanIdeal := fun {u} hu x ↦ by
  have huI : u ∈ I := I.mem_toNonUnitalSubring.mp hu
  exact I.mem_toNonUnitalSubring.mpr (I.add_mem (I.mul_mem_right u x huI) (I.mul_mem_left x u huI))

/-- Every two-sided ideal `I` of a (possibly non-unital, possibly non-associative) ring `R` is a
Lie ideal via `I.toNonUnitalSubring.toAddSubgroup`. -/
theorem isLieIdeal {R : Type*} [NonUnitalNonAssocRing R] (I : TwoSidedIdeal R) :
    I.toNonUnitalSubring.toAddSubgroup.IsLieIdeal := fun r {u} hu ↦ by
  have huI : u ∈ I := I.mem_toNonUnitalSubring.mp hu
  exact I.mem_toNonUnitalSubring.mpr (I.sub_mem (I.mul_mem_left r u huI) (I.mul_mem_right u r huI))

end TwoSidedIdeal

namespace AddSubgroup

section LieIdealBridge

variable {R : Type*} [Ring R]

attribute [local instance] LieRing.ofAssociativeRing

/-- Over an associative unital ring `R` (equipped with `LieRing.ofAssociativeRing`), Lie ideals of
`R` as additive subgroups (`{L : AddSubgroup R // L.IsLieIdeal}`) are canonically order-isomorphic
to `LieIdeal ℤ R`. -/
def isLieIdealOrderIsoLieIdeal :
    {L : AddSubgroup R // L.IsLieIdeal} ≃o LieIdeal ℤ R where
  toFun L := { AddSubgroup.toIntSubmodule L.val with lie_mem := fun {x _} hm ↦ L.property x hm }
  invFun I := ⟨I.toSubmodule.toAddSubgroup, fun _ {_} hu ↦ I.lie_mem hu⟩
  left_inv L := by ext x; rfl
  right_inv I := by ext x; rfl
  map_rel_iff' := Iff.rfl

/-- Membership in the `LieIdeal ℤ R` corresponding to a Lie ideal `L : AddSubgroup R`. -/
@[simp, grind =]
theorem mem_isLieIdealOrderIsoLieIdeal_iff (L : {L : AddSubgroup R // L.IsLieIdeal}) (x : R) :
    x ∈ isLieIdealOrderIsoLieIdeal L ↔ x ∈ L.val := Iff.rfl

/-- Membership in the `AddSubgroup R` corresponding to a `LieIdeal ℤ R`. -/
@[simp, grind =]
theorem mem_isLieIdealOrderIsoLieIdeal_symm_iff (I : LieIdeal ℤ R) (x : R) :
    x ∈ (isLieIdealOrderIsoLieIdeal.symm I).val ↔ x ∈ I := Iff.rfl

end LieIdealBridge

/-! ### 2. Herstein's subring-normalizer lemma, Lie ideal dichotomy, and commutator generation -/

section HersteinNormalizer

variable {R : Type*} [Ring R]

/-- **Herstein's commutator normalizer subring**: for a Lie ideal `L : AddSubgroup R` of an
associative unital ring `R`, its commutator normalizer $T(L) = \{t \in R \mid \forall r,\, [t, r]
\in L\}$ is a unital subring of `R` (without any characteristic restriction). -/
def IsLieIdeal.normalizerSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) : Subring R where
  carrier := L.commutatorNormalizer
  zero_mem' := hL.le_commutatorNormalizer L.zero_mem
  add_mem' := L.commutatorNormalizer.add_mem
  neg_mem' := L.commutatorNormalizer.neg_mem
  one_mem' r := by
    have h1 : ⁅(1 : R), r⁆ = 0 := by simp [Ring.lie_def]
    rw [h1]; exact L.zero_mem
  mul_mem' {t₁ t₂} ht₁ ht₂ r := by
    have hid : ⁅t₁ * t₂, r⁆ = ⁅t₁, t₂ * r⁆ + ⁅t₂, r * t₁⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    exact hid ▸ L.add_mem (ht₁ (t₂ * r)) (ht₂ (r * t₁))

/-- Carrier-set characterization of `AddSubgroup.IsLieIdeal.normalizerSubring`. -/
theorem IsLieIdeal.normalizerSubring_def {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (hL.normalizerSubring : Set R) = {t : R | ∀ r : R, ⁅t, r⁆ ∈ L} := by rfl

/-- Membership criterion for `AddSubgroup.IsLieIdeal.normalizerSubring`: `t` lies in
`hL.normalizerSubring` iff `⁅t, r⁆ ∈ L` for all `r : R`. -/
@[simp, grind =]
theorem IsLieIdeal.mem_normalizerSubring_iff {L : AddSubgroup R} (hL : L.IsLieIdeal) {t : R} :
    t ∈ hL.normalizerSubring ↔ ∀ r : R, ⁅t, r⁆ ∈ L := Iff.rfl

/-- Every Lie ideal `L` is contained in its commutator normalizer subring `hL.normalizerSubring`. -/
theorem IsLieIdeal.le_normalizerSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    L ≤ hL.normalizerSubring.toAddSubgroup := hL.le_commutatorNormalizer

/-- Set-level inclusion `(L : Set R) ⊆ hL.normalizerSubring` for a Lie ideal `L`. -/
theorem IsLieIdeal.subset_normalizerSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (L : Set R) ⊆ hL.normalizerSubring := hL.le_normalizerSubring

/-- The center `Subring.center R` is contained in `hL.normalizerSubring` for every Lie ideal `L`. -/
theorem IsLieIdeal.center_le_normalizerSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    Subring.center R ≤ hL.normalizerSubring := by
  intro z hz; rw [hL.mem_normalizerSubring_iff]; intro r
  have hcomm : z * r = r * z := (Subring.mem_center_iff.mp hz r).symm
  have h0 : ⁅z, r⁆ = 0 := by simp [Ring.lie_def, hcomm]
  rw [h0]; exact L.zero_mem

/-- Helper constructing a two-sided ideal inside an additive subgroup carrier `S : Set R` from its
right-multiplier core `{a ∈ S | ∀ x, a * x ∈ S}`. -/
private def rightMultiplierTwoSidedIdeal (S : Set R) (h0 : (0 : R) ∈ S)
    (hadd : ∀ {a b : R}, a ∈ S → b ∈ S → a + b ∈ S) (hneg : ∀ {a : R}, a ∈ S → -a ∈ S) :
    TwoSidedIdeal R :=
  let IR : Set R := {a : R | a ∈ S ∧ ∀ x : R, a * x ∈ S}
  have hIR_zero : (0 : R) ∈ IR := ⟨h0, fun x ↦ by rw [zero_mul]; exact h0⟩
  have hIR_add : ∀ {a b : R}, a ∈ IR → b ∈ IR → a + b ∈ IR := fun ha hb ↦
    ⟨hadd ha.1 hb.1, fun x ↦ by rw [add_mul]; exact hadd (ha.2 x) (hb.2 x)⟩
  have hIR_neg : ∀ {a : R}, a ∈ IR → -a ∈ IR := fun ha ↦
    ⟨hneg ha.1, fun x ↦ by rw [neg_mul]; exact hneg (ha.2 x)⟩
  have hIR_right : ∀ {a : R}, a ∈ IR → ∀ r : R, a * r ∈ IR := fun ha r ↦
    ⟨ha.2 r, fun x ↦ by rw [mul_assoc]; exact ha.2 (r * x)⟩
  TwoSidedIdeal.mk' {a : R | a ∈ IR ∧ ∀ r : R, r * a ∈ IR}
    ⟨hIR_zero, fun r ↦ by rw [mul_zero]; exact hIR_zero⟩
    (fun ha hb ↦ ⟨hIR_add ha.1 hb.1, fun r ↦ by rw [mul_add]; exact hIR_add (ha.2 r) (hb.2 r)⟩)
    (fun ha ↦ ⟨hIR_neg ha.1, fun r ↦ by rw [mul_neg]; exact hIR_neg (ha.2 r)⟩)
    (fun {a _} hb ↦ ⟨hb.2 a, fun r ↦ by rw [← mul_assoc]; exact hb.2 (r * a)⟩)
    (fun {_ b} ha ↦ ⟨hIR_right ha.1 b, fun r ↦ by rw [← mul_assoc]; exact hIR_right (ha.2 r) b⟩)

private theorem mem_rightMultiplierTwoSidedIdeal_iff {S : Set R} {h0} {hadd} {hneg} {a : R} :
    a ∈ rightMultiplierTwoSidedIdeal S h0 hadd hneg ↔
      (a ∈ S ∧ ∀ x : R, a * x ∈ S) ∧ ∀ r : R, r * a ∈ S ∧ ∀ x : R, r * a * x ∈ S := by
  rw [rightMultiplierTwoSidedIdeal, TwoSidedIdeal.mem_mk']; rfl

/-- **Herstein's characteristic-free ideal-containment lemma**: for any Lie ideal `L` of an
associative unital ring `R`, the two-sided ideal of `R` generated by
`{⁅t, u⁆ | t ∈ hL.normalizerSubring, u ∈ L}` is contained in `hL.normalizerSubring`. -/
theorem IsLieIdeal.span_lie_normalizerSubring_subset {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (TwoSidedIdeal.span {z : R | ∃ t ∈ hL.normalizerSubring, ∃ u ∈ L, ⁅t, u⁆ = z} : Set R) ⊆
      hL.normalizerSubring := by
  let J := rightMultiplierTwoSidedIdeal (hL.normalizerSubring : Set R)
    hL.normalizerSubring.zero_mem (fun ha hb ↦ hL.normalizerSubring.add_mem ha hb)
    (fun ha ↦ hL.normalizerSubring.neg_mem ha)
  have hgen : ∀ {t u : R}, t ∈ hL.normalizerSubring → u ∈ L →
      ⁅t, u⁆ ∈ hL.normalizerSubring ∧ ∀ x : R, ⁅t, u⁆ * x ∈ hL.normalizerSubring := by
    intro t u ht hu
    refine ⟨hL.le_normalizerSubring ((hL.mem_normalizerSubring_iff.mp ht) u), fun x ↦ ?_⟩
    have hder : ⁅t, u⁆ * x = ⁅t, u * x⁆ - u * ⁅t, x⁆ := by simp only [Ring.lie_def]; noncomm_ring
    exact hder ▸ hL.normalizerSubring.sub_mem
      (hL.le_normalizerSubring ((hL.mem_normalizerSubring_iff.mp ht) (u * x)))
      (hL.normalizerSubring.mul_mem (hL.le_normalizerSubring hu)
        (hL.le_normalizerSubring ((hL.mem_normalizerSubring_iff.mp ht) x)))
  have hle : TwoSidedIdeal.span {z : R | ∃ t ∈ hL.normalizerSubring, ∃ u ∈ L, ⁅t, u⁆ = z} ≤ J := by
    rw [TwoSidedIdeal.span_le]; rintro _ ⟨t, ht, u, hu, rfl⟩
    change ⁅t, u⁆ ∈ J; rw [mem_rightMultiplierTwoSidedIdeal_iff]
    refine ⟨hgen ht hu, fun r ↦ ?_⟩
    have hjac : r * ⁅t, u⁆ = ⁅t, u⁆ * r - (⁅t, ⁅u, r⁆⁆ - ⁅u, ⁅t, r⁆⁆) := by
      simp only [Ring.lie_def]; noncomm_ring
    have h1 := hgen ht hu
    have h2 := hgen ht (hL.lie_mem_left hu r)
    have h3 := hgen (hL.le_normalizerSubring hu) ((hL.mem_normalizerSubring_iff.mp ht) r)
    refine ⟨hjac ▸ hL.normalizerSubring.sub_mem (h1.2 r)
      (hL.normalizerSubring.sub_mem h2.1 h3.1), fun x ↦ ?_⟩
    have hjacx : r * ⁅t, u⁆ * x = ⁅t, u⁆ * (r * x) - (⁅t, ⁅u, r⁆⁆ * x - ⁅u, ⁅t, r⁆⁆ * x) := by
      rw [hjac]; noncomm_ring
    exact hjacx ▸ hL.normalizerSubring.sub_mem (h1.2 (r * x))
      (hL.normalizerSubring.sub_mem (h2.2 x) (h3.2 x))
  exact fun _ hz ↦ (mem_rightMultiplierTwoSidedIdeal_iff.mp (hle hz)).1.1

end HersteinNormalizer

end AddSubgroup

namespace Ring

section DoubleCommutator

variable {R : Type*} [Ring R]

/-- In a unital ring `R`, `2 * x = 0` is equivalent to `(2 : ℕ) • x = 0`. -/
theorem two_mul_eq_zero_iff_two_nsmul_eq_zero {x : R} : 2 * x = 0 ↔ (2 : ℕ) • x = 0 := by
  rw [two_nsmul, two_mul]

/-- In a unital ring `R`, `2`-torsion-freeness written via ring multiplication
`∀ x : R, 2 * x = 0 → x = 0` is equivalent to additive `2`-torsion-freeness
`∀ x : R, (2 : ℕ) • x = 0 → x = 0`. -/
theorem forall_two_mul_eq_zero_iff_forall_two_nsmul_eq_zero :
    (∀ x : R, 2 * x = 0 → x = 0) ↔ ∀ x : R, (2 : ℕ) • x = 0 → x = 0 := by
  simp only [two_nsmul, two_mul]

/-- **Herstein's double-commutator lemma in prime rings**: in a `2`-torsion-free prime unital ring
`R`, any element `b : R` satisfying `∀ r : R, ⁅b, ⁅b, r⁆⁆ = 0` lies in `Subring.center R`. -/
theorem mem_center_of_forall_lie_lie_eq_zero [IsPrimeRing R]
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {b : R} (hb : ∀ r : R, ⁅b, ⁅b, r⁆⁆ = 0) :
    b ∈ Subring.center R := by
  have hprod : ∀ x y : R, ⁅b, x⁆ * ⁅b, y⁆ = 0 := fun x y ↦ by
    have hleib : ⁅b, ⁅b, x * y⁆⁆ = ⁅b, ⁅b, x⁆⁆ * y + 2 * (⁅b, x⁆ * ⁅b, y⁆) + x * ⁅b, ⁅b, y⁆⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    have h0 := hb (x * y)
    rw [hleib, hb x, hb y, zero_mul, zero_add, mul_zero, add_zero] at h0
    exact h2 _ h0
  refine Subring.mem_center_iff.mpr fun x ↦ (sub_eq_zero.mp ?_).symm
  refine ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 _ _ fun z ↦ ?_).elim id id
  have hzx := hprod x (z * x)
  have hder : ⁅b, z * x⁆ = ⁅b, z⁆ * x + z * ⁅b, x⁆ := by simp only [Ring.lie_def]; noncomm_ring
  rwa [hder, mul_add, ← mul_assoc, hprod x z, zero_mul, zero_add, ← mul_assoc] at hzx

/-- Additive `2`-torsion-free form of `Ring.mem_center_of_forall_lie_lie_eq_zero` using
`(2 : ℕ) • x = 0 → x = 0`. -/
theorem mem_center_of_forall_lie_lie_eq_zero_nsmul [IsPrimeRing R]
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) {b : R} (hb : ∀ r : R, ⁅b, ⁅b, r⁆⁆ = 0) :
    b ∈ Subring.center R :=
  mem_center_of_forall_lie_lie_eq_zero (forall_two_mul_eq_zero_iff_forall_two_nsmul_eq_zero.mpr h2)
    hb

end DoubleCommutator

end Ring

namespace AddSubgroup

section SimpleRingLie

variable {R : Type*} [Ring R] [IsSimpleRing R]

private theorem exists_center_inv {c : R} (hc : c ∈ Subring.center R) (hc0 : c ≠ 0) :
    ∃ u ∈ Subring.center R, c * u = 1 ∧ u * c = 1 := by
  obtain ⟨u, hu⟩ := (IsSimpleRing.isField_center R).mul_inv_cancel
    (fun h0 : (⟨c, hc⟩ : Subring.center R) = 0 ↦ hc0 (congrArg Subtype.val h0))
  have hmul : c * (u : R) = 1 := congrArg Subtype.val hu
  exact ⟨u.val, u.property, hmul, (Subring.mem_center_iff.mp u.property c).symm.trans hmul⟩

private theorem two_mul_eq_zero_imp_of_isSimpleRing (h2 : (2 : R) ≠ 0) :
    ∀ x : R, 2 * x = 0 → x = 0 := fun x hx ↦
  ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 2 x fun r ↦ by
    rw [show (2 : R) * r = r * 2 by simp [two_mul, mul_two], mul_assoc, hx, mul_zero]).resolve_left
    h2

/-- **Herstein's Lie Ideal Dichotomy**: in a simple unital ring `R` with `(2 : R) ≠ 0`, every Lie
ideal `L : AddSubgroup R` either lies in the center `Subring.center R` or contains the derived
commutator subgroup `lieCommutator ⊤ ⊤` (`[R, R]`). -/
theorem IsLieIdeal.le_center_or_lieCommutator_top_le (h2 : (2 : R) ≠ 0)
    {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    L ≤ (Subring.center R).toAddSubgroup ∨ lieCommutator ⊤ ⊤ ≤ L := by
  set J := TwoSidedIdeal.span {z : R | ∃ t ∈ hL.normalizerSubring, ∃ u ∈ L, ⁅t, u⁆ = z}
  rcases IsSimpleOrder.eq_bot_or_eq_top J with hbot | htop
  · refine Or.inl fun b hb ↦ Ring.mem_center_of_forall_lie_lie_eq_zero
      (two_mul_eq_zero_imp_of_isSimpleRing h2) fun r ↦ ?_
    have hmem : ⁅b, ⁅b, r⁆⁆ ∈ J :=
      TwoSidedIdeal.subset_span ⟨b, hL.le_normalizerSubring hb, ⁅b, r⁆, hL.lie_mem_left hb r, rfl⟩
    rwa [hbot, TwoSidedIdeal.mem_bot] at hmem
  · refine Or.inr (lieCommutator_le_iff.mpr fun a _ r _ ↦ ?_)
    have haJ : a ∈ J := by rw [htop]; exact TwoSidedIdeal.mem_top R
    exact (hL.mem_normalizerSubring_iff.mp (hL.span_lie_normalizerSubring_subset haJ)) r

/-- Set-inclusion form of **Herstein's Lie Ideal Dichotomy**: `(L : Set R) ⊆ Subring.center R` or
`lieCommutator ⊤ ⊤ ≤ L`. -/
theorem IsLieIdeal.subset_center_or_lieCommutator_top_le (h2 : (2 : R) ≠ 0)
    {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (L : Set R) ⊆ Subring.center R ∨ lieCommutator ⊤ ⊤ ≤ L :=
  hL.le_center_or_lieCommutator_top_le h2

/-- In a noncommutative simple unital ring `R` with `(2 : R) ≠ 0`, the derived commutator subgroup
`[R, R]` is not contained in the center `Subring.center R`. -/
theorem not_lieCommutator_top_subset_center (hnc : ∃ x y : R, x * y ≠ y * x) (h2 : (2 : R) ≠ 0) :
    ¬ ((lieCommutator (⊤ : AddSubgroup R) ⊤ : Set R) ⊆ Subring.center R) := by
  intro hsub; obtain ⟨x, y, hxy⟩ := hnc
  have hx_center : x ∈ Subring.center R :=
    Ring.mem_center_of_forall_lie_lie_eq_zero (two_mul_eq_zero_imp_of_isSimpleRing h2) fun r ↦
      sub_eq_zero.mpr (Subring.mem_center_iff.mp
        (hsub (lie_mem_lieCommutator (mem_top x) (mem_top r))) x)
  exact hxy (Subring.mem_center_iff.mp hx_center y).symm

/-- In a noncommutative simple unital ring `R` with `(2 : R) ≠ 0`, the derived Lie ideal `[R, R]`
is perfect: `[[R, R], [R, R]] = [R, R]`. -/
theorem lieCommutator_lieCommutator_top_eq_self (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : (2 : R) ≠ 0) :
    lieCommutator (lieCommutator (⊤ : AddSubgroup R) ⊤) (lieCommutator ⊤ ⊤) =
      lieCommutator ⊤ ⊤ := by
  set L₀ : AddSubgroup R := lieCommutator ⊤ ⊤
  set L₁ : AddSubgroup R := lieCommutator L₀ L₀
  have hL₀ : L₀.IsLieIdeal := isLieIdeal_lieCommutator_top_top
  have hL₁ : L₁.IsLieIdeal := isLieIdeal_lieCommutator hL₀ hL₀
  have hL₁_le : L₁ ≤ L₀ := lieCommutator_le_iff.mpr fun u _ _ hv ↦ hL₀ u hv
  rcases hL₁.le_center_or_lieCommutator_top_le h2 with hcent | hge
  · exfalso
    by_cases hzero : ∀ a ∈ L₀, ∀ b ∈ L₀, ⁅a, b⁆ = 0
    · exact not_lieCommutator_top_subset_center hnc h2 fun b hb ↦
        Ring.mem_center_of_forall_lie_lie_eq_zero (two_mul_eq_zero_imp_of_isSimpleRing h2)
          fun r ↦ hzero b hb ⁅b, r⁆ (lie_mem_lieCommutator (mem_top b) (mem_top r))
    · push Not at hzero
      obtain ⟨a, ha, b, hb, hw_ne⟩ := hzero
      set w : R := ⁅a, b⁆
      have hw_center : w ∈ Subring.center R := hcent (lie_mem_lieCommutator ha hb)
      obtain ⟨winv, _, _, hwinv_mul⟩ := exists_center_inv hw_center hw_ne
      have hb_center : b ∈ Subring.center R := by
        refine Ring.mem_center_of_forall_lie_lie_eq_zero (two_mul_eq_zero_imp_of_isSimpleRing h2)
          fun r ↦ ?_
        have hbb : b * ⁅b, r⁆ = ⁅b, b * r⁆ := by simp only [Ring.lie_def]; noncomm_ring
        have hbbr_L₀ : b * ⁅b, r⁆ ∈ L₀ :=
          hbb ▸ lie_mem_lieCommutator (mem_top b) (mem_top (b * r))
        set z : R := ⁅a, b * ⁅b, r⁆⁆
        set c : R := ⁅a, ⁅b, r⁆⁆
        have hz_center : z ∈ Subring.center R := hcent (lie_mem_lieCommutator ha hbbr_L₀)
        have hc_center : c ∈ Subring.center R :=
          hcent (lie_mem_lieCommutator ha (lie_mem_lieCommutator (mem_top b) (mem_top r)))
        have hz_expand : z = w * ⁅b, r⁆ + b * c := by
          simp only [z, w, c, Ring.lie_def]; noncomm_ring
        have hbc_zero : ⁅b, b * c⁆ = 0 := by
          have hbc : b * c = c * b := Subring.mem_center_iff.mp hc_center b
          simp only [Ring.lie_def]
          calc b * (b * c) - b * c * b = b * (c * b) - b * c * b := by rw [hbc]
            _ = 0 := by noncomm_ring
        have hbw : ⁅b, w * ⁅b, r⁆⁆ = w * ⁅b, ⁅b, r⁆⁆ := by
          have hbw_comm : b * w = w * b := Subring.mem_center_iff.mp hw_center b
          simp only [Ring.lie_def]
          calc b * (w * ⁅b, r⁆) - w * ⁅b, r⁆ * b
              = (b * w) * ⁅b, r⁆ - w * (⁅b, r⁆ * b) := by noncomm_ring
            _ = (w * b) * ⁅b, r⁆ - w * (⁅b, r⁆ * b) := by rw [hbw_comm]
            _ = w * ⁅b, ⁅b, r⁆⁆ := by simp only [Ring.lie_def]; noncomm_ring
        have hadd : ⁅b, w * ⁅b, r⁆ + b * c⁆ = ⁅b, w * ⁅b, r⁆⁆ + ⁅b, b * c⁆ := by
          simp only [Ring.lie_def]; noncomm_ring
        have hw_prod : w * ⁅b, ⁅b, r⁆⁆ = 0 := by
          have hbz : ⁅b, z⁆ = 0 := sub_eq_zero.mpr (Subring.mem_center_iff.mp hz_center b)
          rwa [hz_expand, hadd, hbw, hbc_zero, add_zero] at hbz
        calc ⁅b, ⁅b, r⁆⁆ = 1 * ⁅b, ⁅b, r⁆⁆ := (one_mul _).symm
          _ = ((winv : R) * w) * ⁅b, ⁅b, r⁆⁆ := by rw [hwinv_mul]
          _ = (winv : R) * (w * ⁅b, ⁅b, r⁆⁆) := mul_assoc _ _ _
          _ = 0 := by rw [hw_prod, mul_zero]
      exact hw_ne (sub_eq_zero.mpr (Subring.mem_center_iff.mp hb_center a))
  · exact le_antisymm hL₁_le hge

/-- **Projective Lie simplicity of `[R, R]`**: in a simple unital ring `R` with `(2 : R) ≠ 0`,
every additive subgroup `K ≤ [R, R]` satisfying `[R, K] ⊆ K` is either contained in
`[R, R] ⊓ Z(R)` or equal to `[R, R]`. -/
theorem le_inf_center_or_eq_lieCommutator_top (h2 : (2 : R) ≠ 0)
    {K : AddSubgroup R} (hK_le : K ≤ lieCommutator ⊤ ⊤) (hK_lie : ∀ r : R, ∀ u ∈ K, ⁅r, u⁆ ∈ K) :
    K ≤ lieCommutator ⊤ ⊤ ⊓ (Subring.center R).toAddSubgroup ∨ K = lieCommutator ⊤ ⊤ := by
  have hK : K.IsLieIdeal := fun r {_} hu ↦ hK_lie r _ hu
  exact (hK.le_center_or_lieCommutator_top_le h2).imp (le_inf hK_le) (le_antisymm hK_le)

end SimpleRingLie

end AddSubgroup

namespace LieIdeal

section SimpleRingLieIdeal

variable {R : Type*} [Ring R] [IsSimpleRing R]

attribute [local instance] LieRing.ofAssociativeRing

/-- **Herstein's Lie Ideal Dichotomy for `LieIdeal ℤ R`**: equipping a simple unital ring `R` with
`(2 : R) ≠ 0` with its commutator Lie ring structure (`LieRing.ofAssociativeRing`), every
`I : LieIdeal ℤ R` satisfies either `(I : Set R) ⊆ Subring.center R` or
`AddSubgroup.lieCommutator ⊤ ⊤ ≤ I.toSubmodule.toAddSubgroup`. -/
theorem le_center_or_lieCommutator_top_le (h2 : (2 : R) ≠ 0) (I : LieIdeal ℤ R) :
    (I : Set R) ⊆ Subring.center R ∨
      AddSubgroup.lieCommutator ⊤ ⊤ ≤ I.toSubmodule.toAddSubgroup := by
  have hL : I.toSubmodule.toAddSubgroup.IsLieIdeal := fun _ {_} hu ↦ I.lie_mem hu
  exact hL.subset_center_or_lieCommutator_top_le h2

end SimpleRingLieIdeal

end LieIdeal

namespace NonUnitalSubring

/-- **Herstein's commutator subring generation theorem**: in any noncommutative simple unital ring
`R` with `(2 : R) ≠ 0`, the non-unital associative subring generated by all commutators
`{⁅x, y⁆ | x, y : R}` equals all of `R`. -/
theorem closure_commutators_eq_top {R : Type*} [Ring R] [IsSimpleRing R]
    (hnc : ∃ x y : R, x * y ≠ y * x) (h2 : (2 : R) ≠ 0) :
    NonUnitalSubring.closure {z : R | ∃ x y : R, ⁅x, y⁆ = z} = ⊤ := by
  set A : NonUnitalSubring R := NonUnitalSubring.closure {z : R | ∃ x y : R, ⁅x, y⁆ = z}
  set L₀ : AddSubgroup R := AddSubgroup.lieCommutator ⊤ ⊤
  have hL₀_le_A : L₀ ≤ A.toAddSubgroup :=
    AddSubgroup.lieCommutator_le_iff.mpr fun x _ y _ ↦ NonUnitalSubring.subset_closure ⟨x, y, rfl⟩
  let J := AddSubgroup.rightMultiplierTwoSidedIdeal (A : Set R) A.zero_mem
    (fun ha hb ↦ A.add_mem ha hb) (fun ha ↦ A.neg_mem ha)
  have hgen : ∀ {u v : R}, u ∈ L₀ → v ∈ L₀ → ⁅u, v⁆ ∈ A ∧ ∀ x : R, ⁅u, v⁆ * x ∈ A := by
    intro u v _ hv
    refine ⟨hL₀_le_A (AddSubgroup.isLieIdeal_lieCommutator_top_top u hv), fun x ↦ ?_⟩
    have hder : ⁅u, v⁆ * x = ⁅u, v * x⁆ - v * ⁅u, x⁆ := by simp only [Ring.lie_def]; noncomm_ring
    exact hder ▸ A.sub_mem
      (hL₀_le_A (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top u)
        (AddSubgroup.mem_top (v * x))))
      (A.mul_mem (hL₀_le_A hv)
        (hL₀_le_A (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top u)
          (AddSubgroup.mem_top x))))
  have hL₁_le_J : AddSubgroup.lieCommutator L₀ L₀ ≤ J.toNonUnitalSubring.toAddSubgroup := by
    rw [AddSubgroup.lieCommutator_le_iff]; intro u hu v hv
    change ⁅u, v⁆ ∈ J.toNonUnitalSubring
    rw [J.mem_toNonUnitalSubring, AddSubgroup.mem_rightMultiplierTwoSidedIdeal_iff]
    refine ⟨hgen hu hv, fun r ↦ ?_⟩
    have hjac : r * ⁅u, v⁆ = ⁅u, v⁆ * r - (⁅u, ⁅v, r⁆⁆ - ⁅v, ⁅u, r⁆⁆) := by
      simp only [Ring.lie_def]; noncomm_ring
    have h1 := hgen hu hv
    have h2 := hgen hu (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top v)
      (AddSubgroup.mem_top r))
    have h3 := hgen hv (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top u)
      (AddSubgroup.mem_top r))
    refine ⟨hjac ▸ A.sub_mem (h1.2 r) (A.sub_mem h2.1 h3.1), fun x ↦ ?_⟩
    have hjacx : r * ⁅u, v⁆ * x = ⁅u, v⁆ * (r * x) - (⁅u, ⁅v, r⁆⁆ * x - ⁅v, ⁅u, r⁆⁆ * x) := by
      rw [hjac]; noncomm_ring
    exact hjacx ▸ A.sub_mem (h1.2 (r * x)) (A.sub_mem (h2.2 x) (h3.2 x))
  have hL₀_le_J : L₀ ≤ J.toNonUnitalSubring.toAddSubgroup := by
    rwa [AddSubgroup.lieCommutator_lieCommutator_top_eq_self hnc h2] at hL₁_le_J
  have hJ_ne_bot : J ≠ ⊥ := by
    intro hbot; obtain ⟨x, y, hxy⟩ := hnc
    have hxy_J : ⁅x, y⁆ ∈ J := J.mem_toNonUnitalSubring.mp
      (hL₀_le_J (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top x)
        (AddSubgroup.mem_top y)))
    rw [hbot, TwoSidedIdeal.mem_bot, Ring.lie_def, sub_eq_zero] at hxy_J
    exact hxy hxy_J
  have hJ_top : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ_ne_bot
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hrJ : r ∈ J := by rw [hJ_top]; exact TwoSidedIdeal.mem_top R
  exact (AddSubgroup.mem_rightMultiplierTwoSidedIdeal_iff.mp hrJ).1.1

end NonUnitalSubring

/-! ### 3. Herstein's Jordan ideal simplicity theorem and universal identities -/

namespace AddSubgroup

section JordanNonUnital

variable {R : Type*} [NonUnitalRing R] {U : AddSubgroup R}

/-- In any associative (possibly non-unital) ring `R`, an additive Jordan ideal `U` contains
`(2 : ℕ) • (x * u * x)` for all `u ∈ U` and `x : R`. -/
theorem IsAddJordanIdeal.two_nsmul_mul_mul_self_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x : R) : (2 : ℕ) • (x * u * x) ∈ U := by
  have hid : (2 : ℕ) • (x * u * x) =
      ((u * x + x * u) * x + x * (u * x + x * u)) - (u * (x * x) + (x * x) * u) := by
    rw [two_nsmul]; noncomm_ring
  exact hid ▸ U.sub_mem (hU (hU hu x) x) (hU hu (x * x))

/-- Polarized Jordan sandwich identity: in any associative (possibly non-unital) ring `R`, an
additive Jordan ideal `U` contains `(2 : ℕ) • (x * u * y + y * u * x)` for all `u ∈ U` and
`x, y : R`. -/
theorem IsAddJordanIdeal.two_nsmul_mul_mul_add_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : (2 : ℕ) • (x * u * y + y * u * x) ∈ U := by
  have hid : (2 : ℕ) • (x * u * y + y * u * x) =
      (2 : ℕ) • ((x + y) * u * (x + y)) - (2 : ℕ) • (x * u * x) - (2 : ℕ) • (y * u * y) := by
    simp only [two_nsmul]; noncomm_ring
  exact hid ▸ U.sub_mem (U.sub_mem (hU.two_nsmul_mul_mul_self_mem hu (x + y))
    (hU.two_nsmul_mul_mul_self_mem hu x)) (hU.two_nsmul_mul_mul_self_mem hu y)

/-- Outer Jordan triple identity: in any associative (possibly non-unital) ring `R`, an additive
Jordan ideal `U` contains `(2 : ℕ) • (u * x * y + y * x * u)` for all `u ∈ U` and `x, y : R`. -/
theorem IsAddJordanIdeal.two_nsmul_mul_assoc_add_mem (hU : U.IsAddJordanIdeal) {u : R}
    (hu : u ∈ U) (x y : R) : (2 : ℕ) • (u * x * y + y * x * u) ∈ U := by
  have hid : (2 : ℕ) • (u * x * y + y * x * u) =
      (2 : ℕ) • ((u * x + x * u) * y + y * (u * x + x * u)) -
        (2 : ℕ) • (x * u * y + y * u * x) := by
    simp only [two_nsmul]; noncomm_ring
  exact hid ▸ U.sub_mem (U.nsmul_mem (hU (hU hu x) y) 2) (hU.two_nsmul_mul_mul_add_mem hu x y)

/-- Left commutator absorption up to `2`: in any associative (possibly non-unital) ring `R`, an
additive Jordan ideal `U` contains `(2 : ℕ) • (⁅x, y⁆ * u)` for all `u ∈ U` and `x, y : R`. -/
theorem IsAddJordanIdeal.two_nsmul_lie_mul_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : (2 : ℕ) • (⁅x, y⁆ * u) ∈ U := by
  have hid : (2 : ℕ) • (⁅x, y⁆ * u) =
      (2 : ℕ) • (u * (x * y) + (x * y) * u) - (2 : ℕ) • (u * x * y + y * x * u) := by
    simp only [two_nsmul, Ring.lie_def]; noncomm_ring
  exact hid ▸ U.sub_mem (U.nsmul_mem (hU hu (x * y)) 2) (hU.two_nsmul_mul_assoc_add_mem hu x y)

/-- Right commutator absorption up to `2`: in any associative (possibly non-unital) ring `R`, an
additive Jordan ideal `U` contains `(2 : ℕ) • (u * ⁅x, y⁆)` for all `u ∈ U` and `x, y : R`. -/
theorem IsAddJordanIdeal.two_nsmul_mul_lie_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : (2 : ℕ) • (u * ⁅x, y⁆) ∈ U := by
  have hid : (2 : ℕ) • (u * ⁅x, y⁆) =
      (2 : ℕ) • (u * ⁅x, y⁆ + ⁅x, y⁆ * u) - (2 : ℕ) • (⁅x, y⁆ * u) := by
    simp only [two_nsmul]; abel
  exact hid ▸ U.sub_mem (U.nsmul_mem (hU hu ⁅x, y⁆) 2) (hU.two_nsmul_lie_mul_mem hu x y)

end JordanNonUnital

section JordanUnital

variable {R : Type*} [Ring R] {U : AddSubgroup R}

/-- Unital `2 * ·` form of `IsAddJordanIdeal.two_nsmul_mul_mul_self_mem`: `2 * (x * u * x) ∈ U`. -/
theorem IsAddJordanIdeal.two_mul_mul_mul_self_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x : R) : 2 * (x * u * x) ∈ U := by
  rw [two_mul, ← two_nsmul]; exact hU.two_nsmul_mul_mul_self_mem hu x

/-- Unital `2 * ·` form of `IsAddJordanIdeal.two_nsmul_mul_mul_add_mem`:
`2 * (x * u * y + y * u * x) ∈ U`. -/
theorem IsAddJordanIdeal.two_mul_mul_mul_add_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : 2 * (x * u * y + y * u * x) ∈ U := by
  rw [two_mul, ← two_nsmul]; exact hU.two_nsmul_mul_mul_add_mem hu x y

/-- Unital `2 * ·` form of `IsAddJordanIdeal.two_nsmul_mul_assoc_add_mem`:
`2 * (u * x * y + y * x * u) ∈ U`. -/
theorem IsAddJordanIdeal.two_mul_mul_assoc_add_mem (hU : U.IsAddJordanIdeal) {u : R}
    (hu : u ∈ U) (x y : R) : 2 * (u * x * y + y * x * u) ∈ U := by
  rw [two_mul, ← two_nsmul]; exact hU.two_nsmul_mul_assoc_add_mem hu x y

/-- Unital `2 * ·` form of `IsAddJordanIdeal.two_nsmul_lie_mul_mem`: `2 * (⁅x, y⁆ * u) ∈ U`. -/
theorem IsAddJordanIdeal.two_mul_lie_mul_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : 2 * (⁅x, y⁆ * u) ∈ U := by
  rw [two_mul, ← two_nsmul]; exact hU.two_nsmul_lie_mul_mem hu x y

/-- Unital `2 * ·` form of `IsAddJordanIdeal.two_nsmul_mul_lie_mem`: `2 * (u * ⁅x, y⁆) ∈ U`. -/
theorem IsAddJordanIdeal.two_mul_mul_lie_mem (hU : U.IsAddJordanIdeal) {u : R} (hu : u ∈ U)
    (x y : R) : 2 * (u * ⁅x, y⁆) ∈ U := by
  rw [two_mul, ← two_nsmul]; exact hU.two_nsmul_mul_lie_mem hu x y

end JordanUnital

section JordanSimplicity

variable {R : Type*} [Ring R] [IsSimpleRing R]

/-- **Herstein's Jordan Ideal Simplicity Theorem**: in any simple unital ring `R` with
`(2 : R) ≠ 0`, every additive Jordan ideal `U : AddSubgroup R` satisfies `U = ⊥ ∨ U = ⊤`. -/
theorem IsAddJordanIdeal.eq_bot_or_eq_top (h2 : (2 : R) ≠ 0) {U : AddSubgroup R}
    (hU : U.IsAddJordanIdeal) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨h, hh_center, h2h, hh2⟩ := exists_center_inv (ofNat_mem (Subring.center R) 2) h2
  have hh_mem : ∀ {v : R}, v ∈ U → h * v ∈ U := fun {v} hv ↦ by
    have hc := Subring.mem_center_iff.mp hh_center v
    have hh_sq_comm : v * (h * h) = (h * h) * v := by
      calc v * (h * h) = (v * h) * h := (mul_assoc _ _ _).symm
        _ = (h * v) * h := by rw [← hc]
        _ = h * (v * h) := mul_assoc _ _ _
        _ = h * (h * v) := by rw [← hc]
        _ = (h * h) * v := (mul_assoc _ _ _).symm
    have heq : h * v = v * (h * h) + (h * h) * v := by
      rw [hh_sq_comm]
      calc h * v = (1 * h) * v := by rw [one_mul]
        _ = ((2 * h) * h) * v := by rw [h2h]
        _ = (h * h) * v + (h * h) * v := by simp only [two_mul]; noncomm_ring
    exact heq ▸ hU hv (h * h)
  have htwo_sided : (∀ r : R, ∀ u ∈ U, r * u ∈ U) ∧ (∀ r : R, ∀ u ∈ U, u * r ∈ U) := by
    by_cases hnc : ∃ x y : R, x * y ≠ y * x
    · let S_U : NonUnitalSubring R :=
        { carrier := {r : R | ∀ v ∈ U, r * v ∈ U ∧ v * r ∈ U}
          zero_mem' := fun v _ ↦ ⟨by rw [zero_mul]; exact U.zero_mem,
            by rw [mul_zero]; exact U.zero_mem⟩
          add_mem' := fun ha hb v hv ↦
            ⟨by rw [add_mul]; exact U.add_mem (ha v hv).1 (hb v hv).1,
             by rw [mul_add]; exact U.add_mem (ha v hv).2 (hb v hv).2⟩
          neg_mem' := fun ha v hv ↦
            ⟨by rw [neg_mul]; exact U.neg_mem (ha v hv).1,
             by rw [mul_neg]; exact U.neg_mem (ha v hv).2⟩
          mul_mem' := fun {a b} ha hb v hv ↦
            ⟨by rw [mul_assoc]; exact (ha (b * v) (hb v hv).1).1,
             by rw [← mul_assoc]; exact (hb (v * a) (ha v hv).2).2⟩ }
      have hcomm_le : NonUnitalSubring.closure {z : R | ∃ x y : R, ⁅x, y⁆ = z} ≤ S_U := by
        rw [NonUnitalSubring.closure_le]; rintro _ ⟨x, y, rfl⟩ v hv
        have hleft : ⁅x, y⁆ * v = h * (2 * (⁅x, y⁆ * v)) := by rw [← mul_assoc, hh2, one_mul]
        have hright : v * ⁅x, y⁆ = h * (2 * (v * ⁅x, y⁆)) := by rw [← mul_assoc, hh2, one_mul]
        exact ⟨hleft ▸ hh_mem (hU.two_mul_lie_mul_mem hv x y),
          hright ▸ hh_mem (hU.two_mul_mul_lie_mem hv x y)⟩
      rw [NonUnitalSubring.closure_commutators_eq_top hnc h2, top_le_iff] at hcomm_le
      have hmem_all : ∀ r : R, r ∈ S_U := fun r ↦ hcomm_le ▸ NonUnitalSubring.mem_top r
      exact ⟨fun r u hu ↦ (hmem_all r u hu).1, fun r u hu ↦ (hmem_all r u hu).2⟩
    · push Not at hnc
      have hleft : ∀ r : R, ∀ u ∈ U, r * u ∈ U := fun r u hu ↦ by
        have heq : r * u = h * (u * r + r * u) := by
          rw [hnc u r, ← two_mul, ← mul_assoc, hh2, one_mul]
        exact heq ▸ hh_mem (hU hu r)
      exact ⟨hleft, fun r u hu ↦ hnc u r ▸ hleft r u hu⟩
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' (U : Set R) U.zero_mem
    (fun ha hb ↦ U.add_mem ha hb) (fun ha ↦ U.neg_mem ha)
    (fun {a b} hb ↦ htwo_sided.1 a b hb) (fun {a b} ha ↦ htwo_sided.2 b a ha)
  rcases IsSimpleOrder.eq_bot_or_eq_top J with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun u hu ↦ ?_)
    have huJ : u ∈ J := by rw [TwoSidedIdeal.mem_mk']; exact hu
    rwa [hbot, TwoSidedIdeal.mem_bot, ← mem_bot] at huJ
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hxJ : x ∈ J := by rw [htop]; exact TwoSidedIdeal.mem_top R
    rwa [TwoSidedIdeal.mem_mk'] at hxJ

end JordanSimplicity

end AddSubgroup

/-! ### 4. Characteristic-`0` matrix witnesses and characteristic-`2` counterexample -/

namespace Matrix

section RatWitnesses

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, `(2 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0`. -/
theorem two_ne_zero_fin_two_rat : (2 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0 := by
  intro h0
  have h1 : (2 : Matrix (Fin 2) (Fin 2) ℚ) = (1 : Matrix (Fin 2) (Fin 2) ℚ) + 1 :=
    one_add_one_eq_two.symm
  have h00 : ((1 : Matrix (Fin 2) (Fin 2) ℚ) + 1) 0 0 = (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 :=
    congr($(h1.symm.trans h0) 0 0)
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply] at h00
  norm_num at h00

/-- `Matrix (Fin 2) (Fin 2) ℚ` is noncommutative (`E_{00} E_{01} ≠ E_{01} E_{00}`). -/
theorem exists_mul_ne_comm_fin_two_rat :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ, X * Y ≠ Y * X := by
  refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun hcomm ↦ ?_⟩
  have h01 := congr($hcomm 0 1)
  simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h01
  norm_num at h01

/-- `Matrix (Fin 2) (Fin 2) ℚ` is a simple unital ring. -/
theorem isSimpleRing_fin_two_rat : IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) := inferInstance

/-- Active characteristic-`0` witness for Herstein's commutator generation theorem: the non-unital
subring of `Matrix (Fin 2) (Fin 2) ℚ` generated by all commutators equals `⊤`. -/
theorem closure_commutators_fin_two_rat_eq_top :
    NonUnitalSubring.closure
      {Z : Matrix (Fin 2) (Fin 2) ℚ | ∃ X Y : Matrix (Fin 2) (Fin 2) ℚ, ⁅X, Y⁆ = Z} = ⊤ :=
  NonUnitalSubring.closure_commutators_eq_top exists_mul_ne_comm_fin_two_rat two_ne_zero_fin_two_rat

end RatWitnesses

section CharTwoCounterexample

/-- The bisymmetric additive subgroup
$U_2 = \{A \in M_2(\mathbb{F}_2) \mid A_{0,0} = A_{1,1} \land A_{0,1} = A_{1,0}\}$
of `Matrix (Fin 2) (Fin 2) (ZMod 2)`, furnishing Herstein's simultaneous characteristic-`2`
counterexample to both the Lie ideal dichotomy and Jordan ideal simplicity. -/
def charTwoBisymmetricSubgroup : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {A | A 0 0 = A 1 1 ∧ A 0 1 = A 1 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  neg_mem' ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Carrier-set characterization of `Matrix.charTwoBisymmetricSubgroup`. -/
theorem charTwoBisymmetricSubgroup_def :
    (charTwoBisymmetricSubgroup : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      {A | A 0 0 = A 1 1 ∧ A 0 1 = A 1 0} := by rfl

/-- Membership criterion for `Matrix.charTwoBisymmetricSubgroup`: `A` is bisymmetric iff
`A 0 0 = A 1 1` and `A 0 1 = A 1 0`. -/
@[simp, grind =]
theorem mem_charTwoBisymmetricSubgroup_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    A ∈ charTwoBisymmetricSubgroup ↔ A 0 0 = A 1 1 ∧ A 0 1 = A 1 0 := Iff.rfl

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is a simple unital ring. -/
theorem isSimpleRing_fin_two_zmod_two : IsSimpleRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  inferInstance

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` has characteristic `2` (`2 = 0`). -/
theorem two_eq_zero_fin_two_zmod_two : (2 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `Matrix.charTwoBisymmetricSubgroup` is an additive Jordan ideal of
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem charTwoBisymmetricSubgroup_isAddJordanIdeal :
    charTwoBisymmetricSubgroup.IsAddJordanIdeal := fun {A} hA X ↦ by
  rw [mem_charTwoBisymmetricSubgroup_iff] at hA ⊢
  obtain ⟨h00, h01⟩ := hA
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
  constructor
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [h00, h01]
    have hL : A 1 1 * X 0 0 + A 1 0 * X 1 0 + (X 0 0 * A 1 1 + X 0 1 * A 1 0) =
        (A 1 1 * X 0 0 + A 1 1 * X 0 0) + (A 1 0 * X 1 0 + A 1 0 * X 0 1) := by ring
    have hR : A 1 0 * X 0 1 + A 1 1 * X 1 1 + (X 1 0 * A 1 0 + X 1 1 * A 1 1) =
        (A 1 1 * X 1 1 + A 1 1 * X 1 1) + (A 1 0 * X 1 0 + A 1 0 * X 0 1) := by ring
    rw [hL, hR, h2z, h2z]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [h00, h01]
    have hL : A 1 1 * X 0 1 + A 1 0 * X 1 1 + (X 0 0 * A 1 0 + X 0 1 * A 1 1) =
        (A 1 1 * X 0 1 + A 1 1 * X 0 1) + (A 1 0 * X 1 1 + A 1 0 * X 0 0) := by ring
    have hR : A 1 0 * X 0 0 + A 1 1 * X 1 0 + (X 1 0 * A 1 1 + X 1 1 * A 1 0) =
        (A 1 1 * X 1 0 + A 1 1 * X 1 0) + (A 1 0 * X 1 1 + A 1 0 * X 0 0) := by ring
    rw [hL, hR, h2z, h2z]

/-- `Matrix.charTwoBisymmetricSubgroup` is a Lie ideal of `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem charTwoBisymmetricSubgroup_isLieIdeal : charTwoBisymmetricSubgroup.IsLieIdeal := by
  have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ by
    rw [neg_eq_iff_add_eq_zero]; change z + z = 0; fin_cases z <;> rfl
  intro X A hA
  have hsub : ⁅X, A⁆ = A * X + X * A := by
    ext i j; simp only [Ring.lie_def, Matrix.sub_apply, Matrix.add_apply]
    rw [sub_eq_add_neg, hneg, add_comm]
  exact hsub ▸ charTwoBisymmetricSubgroup_isAddJordanIdeal hA X

/-- `Matrix.charTwoBisymmetricSubgroup` is not contained in the center of
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem not_charTwoBisymmetricSubgroup_subset_center :
    ¬ ((charTwoBisymmetricSubgroup : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ⊆
      Subring.center (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
  intro hsub
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hJ : J ∈ charTwoBisymmetricSubgroup := by rw [mem_charTwoBisymmetricSubgroup_iff]; decide
  have h01 := congr($(Subring.mem_center_iff.mp (hsub hJ) E00) 0 1)
  simp only [J, E00, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h01
  exact one_ne_zero h01

/-- `Matrix.charTwoBisymmetricSubgroup` does not contain the derived commutator subgroup
`AddSubgroup.lieCommutator ⊤ ⊤` of `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem not_lieCommutator_top_le_charTwoBisymmetricSubgroup :
    ¬ (AddSubgroup.lieCommutator (⊤ : AddSubgroup (Matrix (Fin 2) (Fin 2) (ZMod 2))) ⊤ ≤
      charTwoBisymmetricSubgroup) := by
  intro hle
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hmem : ⁅E00, E01⁆ ∈ charTwoBisymmetricSubgroup :=
    hle (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top E00) (AddSubgroup.mem_top E01))
  have h01 : ⁅E00, E01⁆ 0 1 = 1 ∧ ⁅E00, E01⁆ 1 0 = 0 := by
    simp only [E00, E01, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue]; decide
  have heq := (mem_charTwoBisymmetricSubgroup_iff.mp hmem).2
  rw [h01.1, h01.2] at heq
  exact one_ne_zero heq

/-- `Matrix.charTwoBisymmetricSubgroup` is nonzero (`≠ ⊥`). -/
theorem charTwoBisymmetricSubgroup_ne_bot : charTwoBisymmetricSubgroup ≠ ⊥ := by
  intro hbot
  let J : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hJ : J ∈ charTwoBisymmetricSubgroup := by rw [mem_charTwoBisymmetricSubgroup_iff]; decide
  have hJ0 : J = 0 := AddSubgroup.mem_bot.mp (hbot ▸ hJ)
  exact one_ne_zero (congr($hJ0 0 1))

/-- `Matrix.charTwoBisymmetricSubgroup` is proper (`≠ ⊤`). -/
theorem charTwoBisymmetricSubgroup_ne_top : charTwoBisymmetricSubgroup ≠ ⊤ := by
  intro htop
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hmem : E00 ∈ charTwoBisymmetricSubgroup := htop.symm ▸ AddSubgroup.mem_top E00
  exact one_ne_zero (mem_charTwoBisymmetricSubgroup_iff.mp hmem).1

end CharTwoCounterexample

end Matrix
