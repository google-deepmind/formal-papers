module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic Additive Tilings, Periodicity, and Circulant/Polynomial Characterizations

This module develops foundational results on direct sum decompositions (additive tilings) of
finite additive commutative groups and cyclic groups `ZMod n`, periodicity and aperiodicity
reduction via maximal divisors `n / p`, and equivalent characterizations via circulant indicator
matrices and characteristic polynomials modulo `X ^ n - 1`.

## Main declarations

- `Finset.IsDirectSum`, `Finset.IsDirectSumTiling`, `Finset.isDirectSumTiling_neg_left_iff`:
  direct sum and tiling decompositions of additive groups by finite subsets, with symmetry,
  translation invariance, cardinality laws, and negation invariance.
- `Finset.IsPeriodicAt`, `Finset.IsPeriodicSet`, `Finset.IsAperiodicSet`: translational
  periodicity and aperiodicity of finite subsets.
- `Nat.maximalDivisors`: the set `{n / p | p prime factor of n}` of maximal proper divisors of
  `n`, and `Finset.isPeriodicSet_zmod_iff_exists_maximalDivisors` reducing periodicity in `ZMod n`
  to checks over `n.maximalDivisors`.
- `Finset.isPeriodicAt_natCast_iff_coset_const`: characterization of periodicity modulo a divisor
  `d ∣ n` via constancy on residue classes `i + k * d`.
- `Finset.zmodIndicatorVec`, `Finset.isDirectSumTiling_iff_circulant_mulVec`: circulant matrix
  characterization of additive tilings in `ZMod n`.
- `Finset.zmodCharPoly`, `Finset.isDirectSumTiling_iff_zmodCharPoly_modEq`: characteristic
  polynomial characterization `(p_A * p_B) %ₘ (X ^ n - 1) = ∑ k < n, X ^ k` of additive tilings
  in `ZMod n`.

## References

* Gennaro Auricchio, Luca Ferrarini, Stefano Gualandi, Greta Lanzarotto, Ludovico Pernazza, *A
  SAT Encoding to Compute Aperiodic Tiling Rhythmic Canons*, arXiv:2112.05249 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Polynomial Matrix

namespace Nat

/-- The finite set of maximal proper divisors `{n / p | p prime factor of n}` of `n`. -/
def maximalDivisors (n : ℕ) : Finset ℕ :=
  (Nat.primeFactors n).image (fun p ↦ n / p)

theorem maximalDivisors_def (n : ℕ) :
    n.maximalDivisors = (Nat.primeFactors n).image (fun p ↦ n / p) := rfl

@[simp]
theorem mem_maximalDivisors {n d : ℕ} :
    d ∈ n.maximalDivisors ↔ ∃ p, p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ n / p = d := by
  simp only [maximalDivisors, Finset.mem_image, Nat.mem_primeFactors]
  exact ⟨fun ⟨p, ⟨hp, hd, hn⟩, hdiv⟩ ↦ ⟨p, hp, hd, hn, hdiv⟩,
    fun ⟨p, hp, hd, hn, hdiv⟩ ↦ ⟨p, ⟨hp, hd, hn⟩, hdiv⟩⟩

/-- Every element of `n.maximalDivisors` divides `n`. -/
theorem dvd_of_mem_maximalDivisors {n d : ℕ} (hd : d ∈ n.maximalDivisors) : d ∣ n := by
  rcases mem_maximalDivisors.mp hd with ⟨p, _, hp_dvd, _, rfl⟩
  exact Nat.div_dvd_of_dvd hp_dvd

/-- Every element of `n.maximalDivisors` is strictly positive. -/
theorem pos_of_mem_maximalDivisors {n d : ℕ} (hd : d ∈ n.maximalDivisors) : 0 < d := by
  rcases mem_maximalDivisors.mp hd with ⟨p, hp, hp_dvd, hn, rfl⟩
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd) hp.pos

/-- Every element of `n.maximalDivisors` is strictly smaller than `n`. -/
theorem lt_of_mem_maximalDivisors {n d : ℕ} (hd : d ∈ n.maximalDivisors) : d < n := by
  rcases mem_maximalDivisors.mp hd with ⟨p, hp, _, hn, rfl⟩
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt

end Nat

namespace Finset

section DirectSum

variable {G : Type*} [AddCommGroup G]

/-- Two finite subsets `A, B : Finset G` are in direct sum if the addition map
`A × B → G, (a, b) ↦ a + b` is injective. -/
def IsDirectSum (A B : Finset G) : Prop :=
  Function.Injective (fun p : A × B ↦ (p.1 : G) + (p.2 : G))

theorem isDirectSum_def (A B : Finset G) :
    A.IsDirectSum B = Function.Injective (fun p : A × B ↦ (p.1 : G) + (p.2 : G)) := rfl

theorem isDirectSum_iff {A B : Finset G} :
    A.IsDirectSum B ↔ ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
      a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · have := @h (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩) heq
    exact ⟨congrArg Subtype.val (Prod.mk.inj this).1, congrArg Subtype.val (Prod.mk.inj this).2⟩
  · obtain ⟨h1, h2⟩ := h p.1 p.1.property p.2 p.2.property q.1 q.1.property q.2 q.2.property hpq
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- Two finite subsets `A, B : Finset G` form a direct sum tiling of an additive commutative
group `G` if the addition map `A × B → G, (a, b) ↦ a + b` is bijective. -/
def IsDirectSumTiling (A B : Finset G) : Prop :=
  Function.Bijective (fun p : A × B ↦ (p.1 : G) + (p.2 : G))

theorem isDirectSumTiling_def (A B : Finset G) :
    A.IsDirectSumTiling B = Function.Bijective (fun p : A × B ↦ (p.1 : G) + (p.2 : G)) := rfl

theorem isDirectSumTiling_iff {A B : Finset G} :
    A.IsDirectSumTiling B ↔ ∀ g : G, ∃! p : A × B, (p.1 : G) + (p.2 : G) = g :=
  Function.bijective_iff_existsUnique _

/-- A direct sum tiling `(A, B)` is in particular a direct sum. -/
theorem IsDirectSumTiling.isDirectSum {A B : Finset G}
    (h : A.IsDirectSumTiling B) : A.IsDirectSum B := h.1

/-- Symmetry of direct sum tilings in an additive commutative group. -/
theorem IsDirectSumTiling.symm {A B : Finset G}
    (h : A.IsDirectSumTiling B) : B.IsDirectSumTiling A := by
  rw [isDirectSumTiling_iff] at h ⊢
  intro g
  rcases h g with ⟨⟨a, b⟩, hab, huniq⟩
  refine ⟨⟨b, a⟩, by simpa [add_comm] using hab, ?_⟩
  rintro ⟨b', a'⟩ hab'
  have hpair := huniq ⟨a', b'⟩ (by simpa [add_comm] using hab')
  exact Prod.ext (Prod.mk.inj hpair).2 (Prod.mk.inj hpair).1

/-- Commutativity equivalence for direct sum tilings. -/
theorem isDirectSumTiling_comm (A B : Finset G) :
    A.IsDirectSumTiling B ↔ B.IsDirectSumTiling A :=
  ⟨IsDirectSumTiling.symm, IsDirectSumTiling.symm⟩

/-- Cardinality factorization `|A| * |B| = |G|` for a direct sum tiling of a finite group `G`. -/
theorem IsDirectSumTiling.card_mul_card [Fintype G] {A B : Finset G}
    (h : A.IsDirectSumTiling B) : A.card * B.card = Fintype.card G := by
  simpa [Fintype.card_prod] using Fintype.card_of_bijective h

/-- Direct sum tiling of a finite group `G` is equivalent to `A.IsDirectSum B` together with
`A + B = Finset.univ`. -/
theorem isDirectSumTiling_iff_isDirectSum_and_sum_eq_univ [Fintype G] [DecidableEq G]
    {A B : Finset G} :
    A.IsDirectSumTiling B ↔ A.IsDirectSum B ∧ A + B = Finset.univ := by
  constructor
  · intro h
    refine ⟨h.1, Finset.eq_univ_of_forall fun g ↦ ?_⟩
    rcases h.2 g with ⟨⟨a, b⟩, rfl⟩
    exact Finset.add_mem_add a.property b.property
  · rintro ⟨hinj, hsum⟩
    refine ⟨hinj, fun g ↦ ?_⟩
    have hg : g ∈ A + B := hsum ▸ Finset.mem_univ g
    rcases Finset.mem_add.mp hg with ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩

/-- Left translation invariance of direct sum tilings. -/
theorem IsDirectSumTiling.image_add_left [DecidableEq G] {A B : Finset G}
    (h : A.IsDirectSumTiling B) (z : G) :
    (A.image (· + z)).IsDirectSumTiling B := by
  rw [isDirectSumTiling_iff] at h ⊢
  intro g
  rcases h (g - z) with ⟨⟨a, b⟩, hab, huniq⟩
  have ha' : (a : G) + z ∈ A.image (· + z) := Finset.mem_image_of_mem _ a.property
  refine ⟨⟨⟨(a : G) + z, ha'⟩, b⟩, ?_, ?_⟩
  · dsimp only
    rw [add_right_comm, hab, sub_add_cancel]
  · rintro ⟨⟨a', ha'⟩, b'⟩ hab'
    rcases Finset.mem_image.mp ha' with ⟨a₀, ha₀, rfl⟩
    have h0 : a₀ + (b' : G) = g - z := by
      dsimp only at hab'
      rw [eq_sub_iff_add_eq]
      simpa [add_right_comm] using hab'
    have hpair := huniq ⟨⟨a₀, ha₀⟩, b'⟩ h0
    have ha_eq : a₀ = a := congrArg Subtype.val (Prod.mk.inj hpair).1
    have hb_eq : b' = b := (Prod.mk.inj hpair).2
    exact Prod.ext (Subtype.ext (by simp [ha_eq])) hb_eq

/-- Right translation invariance of direct sum tilings. -/
theorem IsDirectSumTiling.image_add_right [DecidableEq G] {A B : Finset G}
    (h : A.IsDirectSumTiling B) (z : G) :
    A.IsDirectSumTiling (B.image (· + z)) :=
  (h.symm.image_add_left z).symm

private lemma fourier_repCount_eq [Fintype G] [DecidableEq G]
    (A B : Finset G) (g : G) :
    (∑ ψ : AddChar G ℂ, (∑ a ∈ A, ψ a) * (∑ b ∈ B, ψ b) * ψ (-g)) =
      (Fintype.card G : ℂ) * (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card : ℂ) := by
  calc
    (∑ ψ : AddChar G ℂ, (∑ a ∈ A, ψ a) * (∑ b ∈ B, ψ b) * ψ (-g))
        = ∑ ψ : AddChar G ℂ, ∑ a ∈ A, ∑ b ∈ B, ψ (a + b - g) := by
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ ψ : AddChar G ℂ, ψ (a + b - g) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ B,
          (if a + b - g = 0 then (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          exact AddChar.sum_apply_eq_ite (a + b - g)
    _ = (Fintype.card G : ℂ) * (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card : ℂ) := by
          rw [Finset.card_filter, Finset.sum_product, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases h : a + b = g
          · simp [h]
          · have h0 : a + b - g ≠ 0 := sub_ne_zero.mpr h
            simp [h, h0]

private lemma isDirectSumTiling_neg_left [Finite G] [DecidableEq G] {A B : Finset G}
    (h : A.IsDirectSumTiling B) : (A.image (- ·)).IsDirectSumTiling B := by
  cases nonempty_fintype G
  have hvanish : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      (∑ a ∈ A, ψ a) * (∑ b ∈ B, ψ b) = 0 := by
    intro ψ hψ
    have hprod : (∑ a ∈ A, ψ a) * (∑ b ∈ B, ψ b) = ∑ g : G, ψ g := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← AddChar.map_add_eq_mul]
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        (fun _ _ ↦ rfl)
      · intro p₁ hp₁ p₂ hp₂ hp
        rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
        have hpair := @h.1 (⟨p₁.1, ha₁⟩, ⟨p₁.2, hb₁⟩) (⟨p₂.1, ha₂⟩, ⟨p₂.2, hb₂⟩) hp
        exact Prod.ext (congrArg Subtype.val (Prod.mk.inj hpair).1)
          (congrArg Subtype.val (Prod.mk.inj hpair).2)
      · intro g _
        rcases h.2 g with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
        exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    rw [hprod]
    exact (AddChar.sum_eq_ite ψ).trans (ite_eq_right_iff.mpr fun h0 ↦ False.elim (hψ h0))
  have hneg_vanish : ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
      (∑ a' ∈ A.image (- ·), ψ a') * (∑ b ∈ B, ψ b) = 0 := by
    intro ψ hψ
    have himg : (∑ a' ∈ A.image (- ·), ψ a') = starRingEnd ℂ (∑ a ∈ A, ψ a) := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ neg_injective hxy), map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
    rw [himg]
    rcases mul_eq_zero.mp (hvanish ψ hψ) with hA | hB
    · simp [hA]
    · simp [hB]
  rw [isDirectSumTiling_iff]
  intro g
  have hsum :
      (∑ ψ : AddChar G ℂ, (∑ a' ∈ A.image (- ·), ψ a') * (∑ b ∈ B, ψ b) * ψ (-g)) =
        (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single (0 : AddChar G ℂ)]
    · have hcardA : (A.image (- ·)).card = A.card :=
        Finset.card_image_of_injective _ neg_injective
      simp only [AddChar.zero_apply, Finset.sum_const, nsmul_eq_mul, mul_one, hcardA]
      exact_mod_cast h.card_mul_card
    · intro ψ _ hψ
      rw [hneg_vanish ψ hψ, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 0))
  have hcnt :
      (Fintype.card G : ℂ) *
          ((((A.image (- ·)) ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card : ℂ) =
        (Fintype.card G : ℂ) * (1 : ℂ) := by
    rw [← fourier_repCount_eq, hsum, mul_one]
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_one : (((A.image (- ·)) ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card = 1 := by
    exact_mod_cast mul_left_cancel₀ hcard_ne hcnt
  rcases Finset.card_eq_one.mp hcard_one with ⟨⟨a₀, b₀⟩, hset⟩
  have hmem0 : (a₀, b₀) ∈ ((A.image (- ·)) ×ˢ B).filter (fun p ↦ p.1 + p.2 = g) := by
    rw [hset]
    exact Finset.mem_singleton_self _
  rcases Finset.mem_filter.mp hmem0 with ⟨hab0, heq0⟩
  rcases Finset.mem_product.mp hab0 with ⟨ha0, hb0⟩
  refine ⟨(⟨a₀, ha0⟩, ⟨b₀, hb0⟩), heq0, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ heq'
  have hmem' : (a', b') ∈ ((A.image (- ·)) ×ˢ B).filter (fun p ↦ p.1 + p.2 = g) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, heq'⟩
  rw [hset, Finset.mem_singleton] at hmem'
  exact Prod.ext (Subtype.ext (Prod.mk.inj hmem').1) (Subtype.ext (Prod.mk.inj hmem').2)

/-- Negation invariance of direct sum tilings on the left factor in a finite additive commutative
group: `(-A, B)` is a direct sum tiling of `G` if and only if `(A, B)` is. -/
theorem isDirectSumTiling_neg_left_iff [Finite G] [DecidableEq G] (A B : Finset G) :
    (A.image (- ·)).IsDirectSumTiling B ↔ A.IsDirectSumTiling B := by
  constructor
  · intro h
    have himg : (A.image (- ·)).image (- ·) = A := by
      ext x
      simp
    simpa [himg] using isDirectSumTiling_neg_left h
  · exact isDirectSumTiling_neg_left

/-- Negation invariance of direct sum tilings on the right factor in a finite additive commutative
group: `(A, -B)` is a direct sum tiling of `G` if and only if `(A, B)` is. -/
theorem isDirectSumTiling_neg_right_iff [Finite G] [DecidableEq G] (A B : Finset G) :
    A.IsDirectSumTiling (B.image (- ·)) ↔ A.IsDirectSumTiling B := by
  rw [isDirectSumTiling_comm A (B.image (- ·)), isDirectSumTiling_neg_left_iff,
    isDirectSumTiling_comm]

end DirectSum

section Periodicity

variable {G : Type*} [AddGroup G] [DecidableEq G]

/-- A finite subset `A : Finset G` is periodic at `z : G` if `z ≠ 0` and `A + z = A`. -/
def IsPeriodicAt (A : Finset G) (z : G) : Prop :=
  z ≠ 0 ∧ A.image (· + z) = A

theorem isPeriodicAt_def (A : Finset G) (z : G) :
    A.IsPeriodicAt z = (z ≠ 0 ∧ A.image (· + z) = A) := rfl

@[simp]
theorem isPeriodicAt_iff {A : Finset G} {z : G} :
    A.IsPeriodicAt z ↔ z ≠ 0 ∧ A.image (· + z) = A := Iff.rfl

/-- A finite subset `A : Finset G` is periodic if it is periodic at some non-zero `z : G`. -/
def IsPeriodicSet (A : Finset G) : Prop :=
  ∃ z : G, A.IsPeriodicAt z

theorem isPeriodicSet_def (A : Finset G) :
    A.IsPeriodicSet = ∃ z : G, A.IsPeriodicAt z := rfl

theorem isPeriodicSet_iff {A : Finset G} :
    A.IsPeriodicSet ↔ ∃ z : G, z ≠ 0 ∧ A.image (· + z) = A := Iff.rfl

/-- A finite subset `A : Finset G` is aperiodic if it is not periodic at any non-zero element. -/
def IsAperiodicSet (A : Finset G) : Prop :=
  ¬ A.IsPeriodicSet

theorem isAperiodicSet_def (A : Finset G) :
    A.IsAperiodicSet = ¬ A.IsPeriodicSet := rfl

theorem isAperiodicSet_iff {A : Finset G} :
    A.IsAperiodicSet ↔ ∀ z : G, z ≠ 0 → A.image (· + z) ≠ A := by
  simp [IsAperiodicSet, IsPeriodicSet]

private theorem image_add_eq_self_iff_forall_mem {A : Finset G} {z : G} :
    A.image (· + z) = A ↔ ∀ a ∈ A, a + z ∈ A := by
  constructor
  · intro h a ha
    rw [← h]
    exact Finset.mem_image_of_mem _ ha
  · intro h
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact h a ha
    · rw [Finset.card_image_of_injective _ (add_left_injective z)]

/-- Shifting a member of a `z`-periodic set `A` by `+ z` stays in `A`. -/
theorem IsPeriodicAt.add_mem {A : Finset G} {z a : G} (hz : A.IsPeriodicAt z) (ha : a ∈ A) :
    a + z ∈ A :=
  (image_add_eq_self_iff_forall_mem.mp hz.2) a ha

/-- Shifting a member of a `z`-periodic set `A` by `- z` stays in `A`. -/
theorem IsPeriodicAt.sub_mem {A : Finset G} {z a : G} (hz : A.IsPeriodicAt z) (ha : a ∈ A) :
    a - z ∈ A := by
  have h1 : a ∈ A.image (· + z) := hz.2.symm ▸ ha
  rcases Finset.mem_image.mp h1 with ⟨b, hb, rfl⟩
  simpa using hb

/-- Non-zero natural multiples of a period `z` of `A` are also periods of `A`. -/
theorem IsPeriodicAt.nsmul {A : Finset G} {z : G} (hz : A.IsPeriodicAt z)
    {k : ℕ} (hk : k • z ≠ 0) : A.IsPeriodicAt (k • z) := by
  refine ⟨hk, image_add_eq_self_iff_forall_mem.mpr fun a ha ↦ ?_⟩
  suffices ∀ m : ℕ, a + m • z ∈ A from this k
  intro m
  induction m with
  | zero => simpa using ha
  | succ r ih =>
    rw [succ_nsmul, ← add_assoc]
    exact hz.add_mem ih

/-- The negation `-z` of a period `z` of `A` is also a period of `A`. -/
theorem IsPeriodicAt.neg {A : Finset G} {z : G} (hz : A.IsPeriodicAt z) :
    A.IsPeriodicAt (-z) := by
  refine ⟨neg_ne_zero.mpr hz.1, image_add_eq_self_iff_forall_mem.mpr fun a ha ↦ ?_⟩
  rw [← sub_eq_add_neg]
  exact hz.sub_mem ha

/-- Non-zero integer multiples of a period `z` of `A` are also periods of `A`. -/
theorem IsPeriodicAt.zsmul {A : Finset G} {z : G} (hz : A.IsPeriodicAt z)
    {k : ℤ} (hk : k • z ≠ 0) : A.IsPeriodicAt (k • z) := by
  cases k with
  | ofNat m =>
    simpa using hz.nsmul (by simpa using hk)
  | negSucc m =>
    have hneg_eq : (m + 1) • (-z) = Int.negSucc m • z := by simp [negSucc_zsmul]
    have hneg : (m + 1) • (-z) ≠ 0 := by rwa [hneg_eq]
    have hper := hz.neg.nsmul hneg
    rwa [hneg_eq] at hper

end Periodicity

section ZModPeriodicity

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma natCast_zmod_ne_zero_of_lt {d : ℕ} (hd0 : 0 < d) (hdn : d < n) :
    (d : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ d := (ZMod.natCast_eq_zero_iff d n).mp h
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hd0 hdvd) hdn

/-- Every non-zero period `z : ZMod n` of `A : Finset (ZMod n)` induces a strict divisor
`d = Nat.gcd z.val n` (`0 < d < n`, `d ∣ n`) at which `A` is also periodic. -/
theorem IsPeriodicAt.exists_strict_divisor {A : Finset (ZMod n)} {z : ZMod n}
    (hz : A.IsPeriodicAt z) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ A.IsPeriodicAt (d : ZMod n) := by
  have hz_val_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz.1 ((ZMod.val_eq_zero z).mp h0)
  have hz_val_lt : z.val < n := ZMod.val_lt z
  set d := Nat.gcd z.val n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hz_val_pos
  have hd_dvd_z : d ∣ z.val := Nat.gcd_dvd_left z.val n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right z.val n
  have hd_lt : d < n := lt_of_le_of_lt (Nat.le_of_dvd hz_val_pos hd_dvd_z) hz_val_lt
  have hd_ne : (d : ZMod n) ≠ 0 := natCast_zmod_ne_zero_of_lt hd_pos hd_lt
  have hbez : (d : ZMod n) = (Nat.gcdA z.val n) • z := by
    have h_int : (d : ℤ) = (z.val : ℤ) * Nat.gcdA z.val n + (n : ℤ) * Nat.gcdB z.val n :=
      Nat.gcd_eq_gcd_ab z.val n
    have h_zmod : ((d : ℤ) : ZMod n) =
        (((z.val : ℤ) * Nat.gcdA z.val n + (n : ℤ) * Nat.gcdB z.val n : ℤ) : ZMod n) :=
      congrArg (Int.cast : ℤ → ZMod n) h_int
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] at h_zmod
    simpa [zsmul_eq_mul, mul_comm] using h_zmod
  refine ⟨d, hd_pos, hd_lt, hd_dvd_n, ?_⟩
  rw [hbez] at hd_ne ⊢
  exact hz.zsmul hd_ne

/-- A subset `A : Finset (ZMod n)` is periodic if and only if it is periodic modulo at least one
maximal proper divisor `d ∈ n.maximalDivisors`. -/
theorem isPeriodicSet_zmod_iff_exists_maximalDivisors {A : Finset (ZMod n)} :
    A.IsPeriodicSet ↔ ∃ d ∈ n.maximalDivisors, A.IsPeriodicAt (d : ZMod n) := by
  constructor
  · rintro ⟨z, hz⟩
    rcases hz.exists_strict_divisor with ⟨d, hd0, hdn, hdvd, hper⟩
    rcases hdvd with ⟨q, rfl⟩
    have hq_gt_one : 1 < q := by
      by_contra hle
      have hq1 : q = 1 := by
        have hq0 : q ≠ 0 := fun h0 ↦ NeZero.ne (d * q) (by simp [h0])
        omega
      subst hq1
      simp at hdn
    obtain ⟨p, hp_prime, hp_dvd_q⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hq_gt_one)
    rcases hp_dvd_q with ⟨k, rfl⟩
    have hmem : d * k ∈ (d * (p * k)).maximalDivisors := by
      rw [Nat.mem_maximalDivisors]
      refine ⟨p, hp_prime, ⟨d * k, by ring⟩, NeZero.ne (d * (p * k)), ?_⟩
      have hmul : d * (p * k) = p * (d * k) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ hp_prime.pos]
    have hdk_pos : 0 < d * k := Nat.mul_pos hd0 (Nat.pos_of_ne_zero fun hk0 ↦
      NeZero.ne (d * (p * k)) (by simp [hk0]))
    have hdk_lt : d * k < d * (p * k) := by
      have : 1 * (d * k) < p * (d * k) :=
        Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hdk_pos
      linarith [show d * (p * k) = p * (d * k) by ring]
    have hdk_ne : ((d * k : ℕ) : ZMod (d * (p * k))) ≠ 0 :=
      natCast_zmod_ne_zero_of_lt hdk_pos hdk_lt
    have hcast : ((d * k : ℕ) : ZMod (d * (p * k))) = k • (d : ZMod (d * (p * k))) := by
      rw [nsmul_eq_mul, Nat.cast_mul]
      ring
    refine ⟨d * k, hmem, ?_⟩
    rw [hcast] at hdk_ne ⊢
    exact hper.nsmul hdk_ne
  · rintro ⟨d, _, hd⟩
    exact ⟨(d : ZMod n), hd⟩

/-- A subset `A : Finset (ZMod n)` is aperiodic if and only if it fails to be invariant under
translation by `d` for every maximal proper divisor `d ∈ n.maximalDivisors`. -/
theorem isAperiodicSet_zmod_iff_forall_maximalDivisors {A : Finset (ZMod n)} :
    A.IsAperiodicSet ↔ ∀ d ∈ n.maximalDivisors, A.image (· + (d : ZMod n)) ≠ A := by
  rw [IsAperiodicSet, isPeriodicSet_zmod_iff_exists_maximalDivisors]
  push Not
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ ?_⟩
  · have hne : (d : ZMod n) ≠ 0 :=
      natCast_zmod_ne_zero_of_lt (Nat.pos_of_mem_maximalDivisors hd)
        (Nat.lt_of_mem_maximalDivisors hd)
    intro heq
    exact h d hd ⟨hne, heq⟩
  · rintro ⟨_, heq⟩
    exact h d hd heq

/-- For a positive divisor `d ∣ n`, a subset `A : Finset (ZMod n)` is invariant under translation
by `(d : ZMod n)` if and only if on every residue class `i < d`, the elements
`((i + k * d : ℕ) : ZMod n)` (`0 ≤ k < n / d`) are either all in `A` or all outside `A`. -/
theorem isPeriodicAt_natCast_iff_coset_const {A : Finset (ZMod n)} {d : ℕ}
    (hd0 : 0 < d) (hdvd : d ∣ n) :
    A.image (· + (d : ZMod n)) = A ↔
      ∀ i < d, (∀ k < n / d, ((i + k * d : ℕ) : ZMod n) ∈ A) ∨
        (∀ k < n / d, ((i + k * d : ℕ) : ZMod n) ∉ A) := by
  have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  rw [image_add_eq_self_iff_forall_mem]
  constructor
  · intro hper i hi
    by_cases h0 : (i : ZMod n) ∈ A
    · left
      suffices ∀ k : ℕ, ((i + k * d : ℕ) : ZMod n) ∈ A from fun k _ ↦ this k
      intro k
      induction k with
      | zero => simpa using h0
      | succ m ih =>
        have hstep : ((i + (m + 1) * d : ℕ) : ZMod n) =
            ((i + m * d : ℕ) : ZMod n) + (d : ZMod n) := by
          push_cast
          ring
        rw [hstep]
        exact hper _ ih
    · right
      intro k hk hmem
      apply h0
      have htot : ∀ m, ((i + (k + m) * d : ℕ) : ZMod n) ∈ A := by
        intro m
        induction m with
        | zero => simpa using hmem
        | succ r ih =>
          have hstep : ((i + (k + (r + 1)) * d : ℕ) : ZMod n) =
              ((i + (k + r) * d : ℕ) : ZMod n) + (d : ZMod n) := by
            push_cast
            ring
          rw [hstep]
          exact hper _ ih
      have hwrap := htot (n / d - k)
      have hidx : k + (n / d - k) = n / d := Nat.add_sub_cancel' (Nat.le_of_lt hk)
      rw [hidx] at hwrap
      have hmod : ((i + n / d * d : ℕ) : ZMod n) = (i : ZMod n) := by
        have hmul : n / d * d = n := by rw [mul_comm, hn_eq]
        rw [hmul, Nat.cast_add, ZMod.natCast_self, add_zero]
      rwa [hmod] at hwrap
  · intro hcoset a ha
    set i := a.val % d
    set k := a.val / d
    have hi : i < d := Nat.mod_lt a.val hd0
    have ha_val_lt : a.val < n := ZMod.val_lt a
    have hk : k < n / d := by
      have hmul_lt : a.val < d * (n / d) := by
        calc
          a.val < n := ha_val_lt
          _ = d * (n / d) := hn_eq.symm
      exact Nat.div_lt_of_lt_mul hmul_lt
    have ha_decomp : ((i + k * d : ℕ) : ZMod n) = a := by
      have h1 : i + k * d = a.val := by
        simpa [i, k, mul_comm] using Nat.mod_add_div a.val d
      rw [h1, ZMod.natCast_zmod_val]
    have ha_mem : ((i + k * d : ℕ) : ZMod n) ∈ A := by rwa [ha_decomp]
    rcases hcoset i hi with hall | hnone
    · by_cases hk1 : k + 1 < n / d
      · have hnext := hall (k + 1) hk1
        have hstep : ((i + (k + 1) * d : ℕ) : ZMod n) = a + (d : ZMod n) := by
          rw [← ha_decomp]
          push_cast
          ring
        rwa [hstep] at hnext
      · have hk_eq : k + 1 = n / d := by omega
        have hzero := hall 0 (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdvd) hd0)
        have hstep : a + (d : ZMod n) = (i : ZMod n) := by
          rw [← ha_decomp]
          have h1 : ((i + k * d : ℕ) : ZMod n) + (d : ZMod n) =
              ((i + (k + 1) * d : ℕ) : ZMod n) := by
            push_cast
            ring
          rw [h1, hk_eq]
          have hmul : n / d * d = n := by rw [mul_comm, hn_eq]
          rw [hmul, Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hstep]
        simpa using hzero
    · exact False.elim (hnone k hk ha_mem)

end ZModPeriodicity

section CirculantAndPolynomial

variable {n : ℕ}

/-- The `0`-`1` indicator vector in `ZMod n → R` of a subset `A : Finset (ZMod n)`. -/
def zmodIndicatorVec (R : Type*) [Zero R] [One R] (A : Finset (ZMod n)) (i : ZMod n) : R :=
  if i ∈ A then 1 else 0

theorem zmodIndicatorVec_def (R : Type*) [Zero R] [One R] (A : Finset (ZMod n)) (i : ZMod n) :
    A.zmodIndicatorVec R i = if i ∈ A then 1 else 0 := rfl

@[simp]
theorem zmodIndicatorVec_apply (R : Type*) [Zero R] [One R] (A : Finset (ZMod n)) (i : ZMod n) :
    A.zmodIndicatorVec R i = if i ∈ A then 1 else 0 := rfl

/-- Two subsets `A, B : Finset (ZMod n)` form an additive tiling of `ZMod n` if and only if
the circulant matrix generated by the indicator vector of `A` multiplies the indicator vector
of `B` to the all-ones vector. -/
theorem isDirectSumTiling_iff_circulant_mulVec [NeZero n] {A B : Finset (ZMod n)} :
    A.IsDirectSumTiling B ↔
      ∀ j : ZMod n, (Matrix.circulant (A.zmodIndicatorVec ℕ) *ᵥ B.zmodIndicatorVec ℕ) j = 1 := by
  have hmul : ∀ j : ZMod n,
      (Matrix.circulant (A.zmodIndicatorVec ℕ) *ᵥ B.zmodIndicatorVec ℕ) j =
        ((A ×ˢ B).filter fun p ↦ p.1 + p.2 = j).card := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.circulant_apply, zmodIndicatorVec_apply]
    have hrewrite :
        ∑ i : ZMod n, (if j - i ∈ A then (1 : ℕ) else 0) * (if i ∈ B then 1 else 0) =
          ∑ i ∈ B, if j - i ∈ A then 1 else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ by simp [hi]).symm.trans ?_
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    rw [hrewrite, Finset.card_filter]
    have hprod :
        ∑ p ∈ A ×ˢ B, (if p.1 + p.2 = j then (1 : ℕ) else 0) =
          ∑ b ∈ B, ∑ a ∈ A, if a + b = j then 1 else 0 := by
      rw [Finset.sum_product_right]
    rw [hprod]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsingle : (∑ a ∈ A, if a + b = j then (1 : ℕ) else 0) = if j - b ∈ A then 1 else 0 := by
      have heq : ∀ a : ZMod n, (a + b = j) ↔ (a = j - b) := fun a ↦ eq_sub_iff_add_eq.symm
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
    exact hsingle.symm
  rw [isDirectSumTiling_iff]
  refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · rw [hmul j, Finset.card_eq_one]
    rcases h j with ⟨⟨a, b⟩, hab, huniq⟩
    refine ⟨(a.val, b.val), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
    · rintro ⟨a', b'⟩ hp'
      rcases Finset.mem_filter.mp hp' with ⟨hmem', heq'⟩
      rcases Finset.mem_product.mp hmem' with ⟨ha', hb'⟩
      have hpair := huniq ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ heq'
      exact Prod.ext (congrArg Subtype.val (Prod.mk.inj hpair).1)
        (congrArg Subtype.val (Prod.mk.inj hpair).2)
  · have hcard := h j
    rw [hmul j, Finset.card_eq_one] at hcard
    rcases hcard with ⟨⟨a₀, b₀⟩, hset⟩
    have hmem0 : (a₀, b₀) ∈ (A ×ˢ B).filter (fun p ↦ p.1 + p.2 = j) := by
      rw [hset]
      exact Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp hmem0 with ⟨hab0, heq0⟩
    rcases Finset.mem_product.mp hab0 with ⟨ha0, hb0⟩
    refine ⟨⟨⟨a₀, ha0⟩, ⟨b₀, hb0⟩⟩, heq0, ?_⟩
    rintro ⟨a', b'⟩ heq'
    have hmem' : (a'.val, b'.val) ∈ (A ×ˢ B).filter (fun p ↦ p.1 + p.2 = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a'.property, b'.property⟩, heq'⟩
    rw [hset, Finset.mem_singleton] at hmem'
    exact Prod.ext (Subtype.ext (Prod.mk.inj hmem').1) (Subtype.ext (Prod.mk.inj hmem').2)

/-- The characteristic polynomial `∑ a ∈ A, X ^ a.val` in `R[X]` of a subset
`A : Finset (ZMod n)`. -/
noncomputable def zmodCharPoly (R : Type*) [Semiring R] (A : Finset (ZMod n)) : R[X] :=
  ∑ a ∈ A, Polynomial.X ^ a.val

theorem zmodCharPoly_def (R : Type*) [Semiring R] (A : Finset (ZMod n)) :
    A.zmodCharPoly R = ∑ a ∈ A, Polynomial.X ^ a.val := rfl

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- Coefficients of `zmodCharPoly`: the `k`-th coefficient is `1` if `k < n` and `(k : ZMod n) ∈ A`,
and `0` otherwise. -/
theorem coeff_zmodCharPoly (R : Type*) [Semiring R] [NeZero n] (A : Finset (ZMod n)) (k : ℕ) :
    (A.zmodCharPoly R).coeff k =
      if k < n then (if (k : ZMod n) ∈ A then 1 else 0) else 0 := by
  rw [zmodCharPoly_def, coeff_finset_sum]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    by_cases hmem : (k : ZMod n) ∈ A
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (k : ZMod n)]
      · simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
      · intro a _ hne
        have hval : a.val ≠ k := fun hv ↦ hne (ZMod.val_injective n (by
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk] using hv))
        simp [Ne.symm hval]
      · intro hnot
        exact False.elim (hnot hmem)
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro a _
      have hval : a.val ≠ k := fun hv ↦ hmem (by
        have ha_eq : a = (k : ZMod n) := ZMod.val_injective n (by
          simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk] using hv)
        rwa [← ha_eq])
      simp [Ne.symm hval]
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro a _
    have hlt : a.val < n := ZMod.val_lt a
    simp [show k ≠ a.val by omega]

/-- Every coefficient of `A.zmodCharPoly ℤ` lies in `{0, 1}`. -/
theorem coeff_zmodCharPoly_mem_zero_one [NeZero n] (A : Finset (ZMod n)) (k : ℕ) :
    (A.zmodCharPoly ℤ).coeff k = 0 ∨ (A.zmodCharPoly ℤ).coeff k = 1 := by
  rw [coeff_zmodCharPoly]
  split_ifs <;> simp

private lemma X_pow_modByMonic_X_pow_sub_one [NeZero n] (m : ℕ) :
    (Polynomial.X ^ m : ℤ[X]) %ₘ (Polynomial.X ^ n - 1 : ℤ[X]) = Polynomial.X ^ (m % n) := by
  have hmonic : (Polynomial.X ^ n - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (NeZero.ne n)
  have hquot : ∃ Q : ℤ[X], (Polynomial.X ^ m : ℤ[X]) =
      (Polynomial.X ^ n - 1) * Q + Polynomial.X ^ (m % n) := by
    set q := m / n
    set r := m % n
    have hm : m = n * q + r := (Nat.div_add_mod m n).symm
    have hid : ∀ t : ℕ, ∃ Q : ℤ[X], (Polynomial.X ^ (n * t) : ℤ[X]) =
        (Polynomial.X ^ n - 1) * Q + 1 := by
      intro t
      induction t with
      | zero => exact ⟨0, by simp⟩
      | succ s ih =>
        rcases ih with ⟨Qs, hQs⟩
        refine ⟨Polynomial.X ^ (n * s) + Qs, ?_⟩
        have hp : (Polynomial.X ^ (n * (s + 1)) : ℤ[X]) =
            Polynomial.X ^ n * Polynomial.X ^ (n * s) := by
          rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
        rw [hp, hQs]
        ring
    rcases hid q with ⟨Qq, hQq⟩
    refine ⟨Qq * Polynomial.X ^ r, ?_⟩
    calc
      (Polynomial.X ^ m : ℤ[X]) = Polynomial.X ^ (n * q) * Polynomial.X ^ r := by
        rw [hm, pow_add]
      _ = ((Polynomial.X ^ n - 1) * Qq + 1) * Polynomial.X ^ r := by rw [hQq]
      _ = (Polynomial.X ^ n - 1) * (Qq * Polynomial.X ^ r) + Polynomial.X ^ r := by ring
  rcases hquot with ⟨Q, hQ⟩
  have hdeg_rhs : (Polynomial.X ^ n - 1 : ℤ[X]).degree = n := by
    simpa using Polynomial.degree_X_pow_sub_C (NeZero.pos n) (1 : ℤ)
  have hdeg : (Polynomial.X ^ (m % n) : ℤ[X]).degree < (Polynomial.X ^ n - 1 : ℤ[X]).degree := by
    rw [Polynomial.degree_X_pow, hdeg_rhs]
    exact WithBot.coe_lt_coe.mpr (Nat.mod_lt m (NeZero.pos n))
  have hdiv0 : ((Polynomial.X ^ n - 1 : ℤ[X]) * Q) %ₘ (Polynomial.X ^ n - 1 : ℤ[X]) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmonic).mpr (dvd_mul_right _ _)
  rw [hQ, Polynomial.add_modByMonic, hdiv0, zero_add,
    (Polynomial.modByMonic_eq_self_iff hmonic).mpr hdeg]

private lemma zmodCharPoly_mul_modByMonic_coeff [NeZero n] (A B : Finset (ZMod n)) (k : ℕ)
    (hk : k < n) :
    ((A.zmodCharPoly ℤ * B.zmodCharPoly ℤ) %ₘ (Polynomial.X ^ n - 1)).coeff k =
      (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = (k : ZMod n)).card : ℤ) := by
  rw [zmodCharPoly_def, zmodCharPoly_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add]
  rw [← Finset.sum_product']
  have hmod_sum :
      (∑ p ∈ A ×ˢ B, (Polynomial.X ^ (p.1.val + p.2.val) : ℤ[X])) %ₘ (Polynomial.X ^ n - 1) =
        ∑ p ∈ A ×ˢ B, (Polynomial.X ^ ((p.1.val + p.2.val) % n) : ℤ[X]) := by
    induction (A ×ˢ B) using Finset.cons_induction with
    | empty => simp [Polynomial.zero_modByMonic]
    | cons x s hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Polynomial.add_modByMonic, ih,
        X_pow_modByMonic_X_pow_sub_one]
  rw [hmod_sum, coeff_finset_sum]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hiff : (p.1.val + p.2.val) % n = k ↔ p.1 + p.2 = (k : ZMod n) := by
    rw [← (ZMod.val_injective n).eq_iff]
    simp [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  by_cases hp : p.1 + p.2 = (k : ZMod n)
  · have hmod : (p.1.val + p.2.val) % n = k := hiff.mpr hp
    simp [hp, hmod]
  · have hmod : (p.1.val + p.2.val) % n ≠ k := fun h ↦ hp (hiff.mp h)
    simp [hp, Ne.symm hmod]

/-- Characteristic polynomial equivalence for cyclic additive tilings: for `A, B : Finset (ZMod n)`,
`(p_A * p_B) %ₘ (X ^ n - 1) = ∑ k < n, X ^ k` holds in `ℤ[X]` if and only if `A` and `B` form a
direct sum tiling of `ZMod n`. -/
theorem isDirectSumTiling_iff_zmodCharPoly_modEq [NeZero n] {A B : Finset (ZMod n)} :
    (A.zmodCharPoly ℤ * B.zmodCharPoly ℤ) %ₘ (Polynomial.X ^ n - 1) =
      ∑ k ∈ Finset.range n, Polynomial.X ^ k ↔ A.IsDirectSumTiling B := by
  have hmonic : (Polynomial.X ^ n - 1 : ℤ[X]).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (NeZero.ne n)
  have hdeg_lhs :
      ((A.zmodCharPoly ℤ * B.zmodCharPoly ℤ) %ₘ (Polynomial.X ^ n - 1)).degree <
        (Polynomial.X ^ n - 1 : ℤ[X]).degree :=
    Polynomial.degree_modByMonic_lt _ hmonic
  have hrhs_coeff : ∀ k : ℕ,
      (∑ m ∈ Finset.range n, (Polynomial.X ^ m : ℤ[X])).coeff k = if k < n then 1 else 0 := by
    intro k
    rw [coeff_finset_sum]
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hm
        simp [Ne.symm hm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      simp [show k ≠ m by omega]
  constructor
  · intro heq
    rw [isDirectSumTiling_iff]
    intro j
    have hj_lt : j.val < n := ZMod.val_lt j
    have hcoeff := congrArg (fun P : ℤ[X] ↦ P.coeff j.val) heq
    rw [zmodCharPoly_mul_modByMonic_coeff A B j.val hj_lt, hrhs_coeff j.val] at hcoeff
    simp only [hj_lt, ↓reduceIte, Nat.cast_eq_one, ZMod.natCast_zmod_val] at hcoeff
    rw [Finset.card_eq_one] at hcoeff
    rcases hcoeff with ⟨⟨a₀, b₀⟩, hset⟩
    have hmem0 : (a₀, b₀) ∈ (A ×ˢ B).filter (fun p ↦ p.1 + p.2 = j) := by
      rw [hset]
      exact Finset.mem_singleton_self _
    rcases Finset.mem_filter.mp hmem0 with ⟨hab0, heq0⟩
    rcases Finset.mem_product.mp hab0 with ⟨ha0, hb0⟩
    refine ⟨⟨⟨a₀, ha0⟩, ⟨b₀, hb0⟩⟩, heq0, ?_⟩
    rintro ⟨a', b'⟩ heq'
    have hmem' : (a'.val, b'.val) ∈ (A ×ˢ B).filter (fun p ↦ p.1 + p.2 = j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a'.property, b'.property⟩, heq'⟩
    rw [hset, Finset.mem_singleton] at hmem'
    exact Prod.ext (Subtype.ext (Prod.mk.inj hmem').1) (Subtype.ext (Prod.mk.inj hmem').2)
  · intro htiling
    ext k
    by_cases hk : k < n
    · rw [zmodCharPoly_mul_modByMonic_coeff A B k hk, hrhs_coeff k]
      simp only [hk, ↓reduceIte, Nat.cast_eq_one]
      rw [Finset.card_eq_one]
      rcases isDirectSumTiling_iff.mp htiling (k : ZMod n) with ⟨⟨a, b⟩, hab, huniq⟩
      refine ⟨(a.val, b.val), Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
      · rintro ⟨a', b'⟩ hp'
        rcases Finset.mem_filter.mp hp' with ⟨hmem', heq'⟩
        rcases Finset.mem_product.mp hmem' with ⟨ha', hb'⟩
        have hpair := huniq ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ heq'
        exact Prod.ext (congrArg Subtype.val (Prod.mk.inj hpair).1)
          (congrArg Subtype.val (Prod.mk.inj hpair).2)
    · have hlhs0 :
          ((A.zmodCharPoly ℤ * B.zmodCharPoly ℤ) %ₘ (Polynomial.X ^ n - 1)).coeff k = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hne_zero : (A.zmodCharPoly ℤ * B.zmodCharPoly ℤ) %ₘ (Polynomial.X ^ n - 1) ≠ 0 := by
          intro hzero
          have hc0 := congrArg (fun P : ℤ[X] ↦ P.coeff 0) hzero
          rw [zmodCharPoly_mul_modByMonic_coeff A B 0 (NeZero.pos n),
            Polynomial.coeff_zero] at hc0
          have hcard0 : ((A ×ˢ B).filter fun p ↦ p.1 + p.2 = (0 : ZMod n)).card = 0 := by
            exact_mod_cast hc0
          rcases isDirectSumTiling_iff.mp htiling 0 with ⟨⟨a, b⟩, hab, _⟩
          have hmem : (a.val, b.val) ∈ (A ×ˢ B).filter fun p ↦ p.1 + p.2 = (0 : ZMod n) :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.property, b.property⟩, hab⟩
          exact Finset.card_ne_zero_of_mem hmem hcard0
        have hnd := Polynomial.natDegree_lt_natDegree hne_zero hdeg_lhs
        have hdeg_rhs : (Polynomial.X ^ n - 1 : ℤ[X]).natDegree = n := by
          simpa using Polynomial.natDegree_X_pow_sub_C (n := n) (R := ℤ) (1 : ℤ)
        rw [hdeg_rhs] at hnd
        omega
      rw [hlhs0, hrhs_coeff k]
      simp [hk]

end CirculantAndPolynomial

end Finset
