module

public import PaperLib.RingTheory.SimpleRing.Centroid
public import PaperLib.RingTheory.SimpleRing.Herstein
public import PaperLib.RingTheory.SimpleRing.Primitive

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Non-Unital Herstein Lie Structure and Double-Commutator Generation

Extends Herstein's Lie structure theory to arbitrary associative (possibly non-unital) simple rings
`[NonUnitalRing R] [IsSimpleRing R]` and proves double-commutator generation:

- **Primality and double-commutator centrality**: `isPrimeRing_iff_forall_mul_mul_eq_zero`,
  `mem_center_of_forall_lie_lie_eq_zero`, and `IsSimpleRing.isPrimeRing_of_exists_mul_ne_comm`.
- **Normalizer, Lie ideal dichotomy, and perfectness**: `IsLieIdeal.normalizerNonUnitalSubring`,
  `span_lie_normalizerNonUnitalSubring_subset`,
  `subset_center_or_lieCommutator_top_le_of_nonUnital`, and
  `lieCommutator_lieCommutator_top_eq_self_of_nonUnital` (via primality without `1`).
- **Commutator and double-commutator generation**: `closure_commutators_eq_top_of_nonUnital`,
  `closure_doubleCommutators_eq_top_of_nonUnital`, and
  `adjoin_doubleCommutators_eq_top_of_isSimpleRing` (plus `IsUnit (2 : k)`, `[Invertible (2 : k)]`,
  and `[Field F]` corollaries).
- **Finite-rank operators and witnesses**: `Module.End.isSimpleRing_finiteRankIdeal` and
  `not_exists_left_id_finiteRankIdeal` on `ℕ →₀ ℚ`, plus `Matrix (Fin 2) (Fin 2) ℚ`, `ℚ`, and
  `Matrix (Fin 2) (Fin 2) (ZMod 2)`.

## Main declarations

* `NonUnitalRing`: `eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero`,
  `isPrimeRing_iff_forall_mul_mul_eq_zero`, `mem_center_of_forall_lie_lie_eq_zero`; `IsSimpleRing`:
  `productIdeal_eq_top_of_exists_mul_ne_comm`, `isPrimeRing_of_exists_mul_ne_comm`.
* `AddSubgroup.IsLieIdeal`: `normalizerNonUnitalSubring`,
  `span_lie_normalizerNonUnitalSubring_subset`,
  `subset_center_or_lieCommutator_top_le_of_nonUnital`; `AddSubgroup`:
  `not_lieCommutator_top_subset_center_of_nonUnital`,
  `lieCommutator_lieCommutator_top_eq_self_of_nonUnital`,
  `le_inf_center_or_eq_lieCommutator_top_of_nonUnital`.
* `NonUnitalSubring`: `eq_top_of_lieCommutator_top_le`, `closure_commutators_eq_top_of_nonUnital`,
  `closure_doubleCommutators_eq_top_of_nonUnital`; `NonUnitalSubalgebra`:
  `adjoin_doubleCommutators_eq_top_of_isSimpleRing` (`_of_isUnit_two`, `_of_invertible_two`,
  `_of_two_ne_zero`).
* `Module.End`: `isSimpleRing_finiteRankIdeal`, `not_exists_left_id_finiteRankIdeal`,
  `closure_doubleCommutators_finiteRankIdeal_finsupp_rat_eq_top`; `Matrix`:
  `closure_doubleCommutators_fin_two_rat_eq_top`, `adjoin_doubleCommutators_fin_two_rat_eq_top`,
  `not_two_torsion_free_fin_two_zmod_two`, `closure_doubleCommutators_fin_two_zmod_two_ne_top`;
  `Rat.closure_doubleCommutators_ne_top`.

## References

* Cao Minh Nam, *Orthogonality of Defect Ideals for Jordan Homomorphisms*, arXiv:2610.17518
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace NonUnitalRing

variable {R : Type*} [NonUnitalRing R]

private lemma lie_mul_right (b x y : R) : ⁅b, x * y⁆ = ⁅b, x⁆ * y + x * ⁅b, y⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

private lemma lie_add_right (b x y : R) : ⁅b, x + y⁆ = ⁅b, x⁆ + ⁅b, y⁆ := by
  simp only [Ring.lie_def, mul_add, add_mul]; abel

private lemma lie_lie_mul (b x y : R) :
    ⁅b, ⁅b, x * y⁆⁆ = ⁅b, ⁅b, x⁆⁆ * y + (2 : ℕ) • (⁅b, x⁆ * ⁅b, y⁆) + x * ⁅b, ⁅b, y⁆⁆ := by
  rw [lie_mul_right, lie_add_right, lie_mul_right, lie_mul_right, two_nsmul]; abel

/-- Elementwise McCoy primality in an associative (possibly non-unital) prime ring `R`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero [IsPrimeRing R] {a b : R}
    (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 := by
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' {v : R | ∀ r : R, a * r * v = 0}
    (fun r ↦ mul_zero (a * r)) (fun hx hy r ↦ by rw [mul_add, hx r, hy r, add_zero])
    (fun hx r ↦ by rw [mul_neg, hx r, neg_zero])
    (fun {c _} hx r ↦ by rw [← mul_assoc, mul_assoc a r c, hx (r * c)])
    (fun hx r ↦ by rw [← mul_assoc, hx r, zero_mul])
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {u : R | ∀ r : R, ∀ v ∈ J, u * r * v = 0}
    (fun _ _ _ ↦ by rw [zero_mul, zero_mul])
    (fun hx hy r v hv ↦ by rw [add_mul, add_mul, hx r v hv, hy r v hv, add_zero])
    (fun hx r v hv ↦ by rw [neg_mul, neg_mul, hx r v hv, neg_zero])
    (fun {_ x} hx r v hv ↦ by rw [mul_assoc, mul_assoc, ← mul_assoc x r v, hx r v hv, mul_zero])
    (fun {x c} hx r v hv ↦ by rw [mul_assoc x c r, hx (c * r) v hv])
  have hprod : I * ⊤ * J ≤ ⊥ := TwoSidedIdeal.mul_le.mpr fun w hw v hv ↦
    (TwoSidedIdeal.mem_bot R).mpr <| TwoSidedIdeal.mul_induction_on hw
      (fun u hu r _ ↦ (show ∀ r, ∀ v ∈ J, u * r * v = 0 by simpa [I] using hu) r v hv) (zero_mul v)
      (fun _ _ hx hy ↦ by rw [add_mul, hx, hy, add_zero]) (fun _ hx ↦ by rw [neg_mul, hx, neg_zero])
  have hP : (⊥ : TwoSidedIdeal R).IsPrime := IsPrimeRing.isPrime_bot
  exact (hP.le_or_le hprod).imp
    (fun hItop ↦ (TwoSidedIdeal.mem_bot R).mp <| ((hP.le_or_le hItop).resolve_right
      fun htop ↦ hP.ne_top (eq_top_iff.mpr htop)) (by simpa [I, J] using fun r _ hv ↦ hv r))
    (fun hJ ↦ (TwoSidedIdeal.mem_bot R).mp (hJ (by simpa [J] using hab)))

/-- Elementwise characterization of associative (possibly non-unital) prime rings. -/
theorem isPrimeRing_iff_forall_mul_mul_eq_zero :
    IsPrimeRing R ↔ Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0 := by
  refine ⟨fun _ ↦ ⟨inferInstance, fun _ _ hab ↦
    eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hab⟩, fun ⟨hnt, h⟩ ↦ ⟨⟨?_, ?_⟩⟩⟩
  · intro hbot; obtain ⟨x, hx⟩ := exists_ne (0 : R)
    exact hx ((TwoSidedIdeal.mem_bot R).mp (hbot.symm ▸ TwoSidedIdeal.mem_top R))
  · intro I J hIJ; by_cases hI : I ≤ ⊥
    · exact Or.inl hI
    · obtain ⟨a, haI, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
        by_contra! hle; exact hI fun x hx ↦ (TwoSidedIdeal.mem_bot R).mpr (hle x hx)
      exact Or.inr fun b hbJ ↦ (TwoSidedIdeal.mem_bot R).mpr <| (h a b fun r ↦
        (TwoSidedIdeal.mem_bot R).mp (hIJ (TwoSidedIdeal.mul_mem_mul (I.mul_mem_right a r haI)
          hbJ))).resolve_left ha0

/-- **Non-unital Herstein double-commutator lemma**: in a `2`-torsion-free associative (possibly
non-unital) prime ring `R`, `(∀ r : R, ⁅b, ⁅b, r⁆⁆ = 0) → b ∈ Set.center R`. -/
theorem mem_center_of_forall_lie_lie_eq_zero [IsPrimeRing R]
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) {b : R} (hb : ∀ r : R, ⁅b, ⁅b, r⁆⁆ = 0) :
    b ∈ Set.center R := by
  have hprod : ∀ x y : R, ⁅b, x⁆ * ⁅b, y⁆ = 0 := fun x y ↦ by
    have h0 := hb (x * y)
    rw [lie_lie_mul, hb x, hb y, zero_mul, zero_add, mul_zero, add_zero] at h0; exact h2 _ h0
  refine Semigroup.mem_center_iff.mpr fun x ↦ (sub_eq_zero.mp ?_).symm
  refine (eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero fun z ↦ ?_).elim id id
  have hzx := hprod x (z * x)
  rwa [lie_mul_right, mul_add, ← mul_assoc, hprod x z, zero_mul, zero_add, ← mul_assoc] at hzx

end NonUnitalRing

namespace IsSimpleRing

private lemma exists_mul_ne_zero_of_exists_mul_ne_comm {R : Type*} [NonUnitalRing R]
    (hnc : ∃ x y : R, x * y ≠ y * x) : ∃ x y : R, x * y ≠ 0 := by
  obtain ⟨x, y, hxy⟩ := hnc; by_contra! h0; exact hxy ((h0 x y).trans (h0 y x).symm)

variable {R : Type*} [NonUnitalRing R] [IsSimpleRing R]

/-- Every noncommutative associative (possibly non-unital) simple ring has `productIdeal R = ⊤`. -/
theorem productIdeal_eq_top_of_exists_mul_ne_comm (hnc : ∃ x y : R, x * y ≠ y * x) :
    TwoSidedIdeal.productIdeal R = ⊤ :=
  productIdeal_eq_top_iff_exists_mul_ne_zero.mpr (exists_mul_ne_zero_of_exists_mul_ne_comm hnc)

/-- Every noncommutative associative (possibly non-unital) simple ring `R` is a prime ring. -/
theorem isPrimeRing_of_exists_mul_ne_comm (hnc : ∃ x y : R, x * y ≠ y * x) : IsPrimeRing R :=
  isPrimeRing_of_exists_mul_ne_zero (exists_mul_ne_zero_of_exists_mul_ne_comm hnc)

end IsSimpleRing

namespace AddSubgroup

section NonUnitalNormalizer

variable {R : Type*} [NonUnitalRing R]

private lemma lie_mul_left_comm (t₁ t₂ r : R) : ⁅t₁ * t₂, r⁆ = ⁅t₁, t₂ * r⁆ + ⁅t₂, r * t₁⁆ := by
  simp only [Ring.lie_def, mul_assoc]; abel

private lemma lie_mul_right_sub (t u x : R) : ⁅t, u⁆ * x = ⁅t, u * x⁆ - u * ⁅t, x⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]; abel

private lemma mul_lie_eq_sub_jacobi (r t u : R) :
    r * ⁅t, u⁆ = ⁅t, u⁆ * r - (⁅t, ⁅u, r⁆⁆ - ⁅u, ⁅t, r⁆⁆) := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel

/-- **Non-unital Herstein commutator normalizer subring** $\{t \in R \mid [t, R] \subseteq L\}$. -/
def IsLieIdeal.normalizerNonUnitalSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    NonUnitalSubring R where
  carrier := {t : R | ∀ r : R, ⁅t, r⁆ ∈ L}
  zero_mem' := mem_commutatorNormalizer_iff.mp (hL.le_commutatorNormalizer L.zero_mem)
  add_mem' ha hb r := mem_commutatorNormalizer_iff.mp
    (L.commutatorNormalizer.add_mem (mem_commutatorNormalizer_iff.mpr ha)
      (mem_commutatorNormalizer_iff.mpr hb)) r
  neg_mem' ha r := mem_commutatorNormalizer_iff.mp
    (L.commutatorNormalizer.neg_mem (mem_commutatorNormalizer_iff.mpr ha)) r
  mul_mem' {t₁ t₂} ht₁ ht₂ r := lie_mul_left_comm t₁ t₂ r ▸ L.add_mem (ht₁ (t₂ * r)) (ht₂ (r * t₁))

/-- Carrier-set characterization of `AddSubgroup.IsLieIdeal.normalizerNonUnitalSubring`. -/
theorem IsLieIdeal.normalizerNonUnitalSubring_def {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (hL.normalizerNonUnitalSubring : Set R) = {t : R | ∀ r : R, ⁅t, r⁆ ∈ L} := by rfl

/-- Membership criterion for `AddSubgroup.IsLieIdeal.normalizerNonUnitalSubring`. -/
@[simp, grind =]
theorem IsLieIdeal.mem_normalizerNonUnitalSubring_iff {L : AddSubgroup R} (hL : L.IsLieIdeal)
    {t : R} : t ∈ hL.normalizerNonUnitalSubring ↔ ∀ r : R, ⁅t, r⁆ ∈ L := Iff.rfl

/-- Every Lie ideal `L` is contained in `hL.normalizerNonUnitalSubring`. -/
theorem IsLieIdeal.le_normalizerNonUnitalSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    L ≤ hL.normalizerNonUnitalSubring.toAddSubgroup := fun _ hu r ↦ hL.lie_mem_left hu r

/-- The center `NonUnitalSubring.center R` is contained in `hL.normalizerNonUnitalSubring`. -/
theorem IsLieIdeal.center_le_normalizerNonUnitalSubring {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    NonUnitalSubring.center R ≤ hL.normalizerNonUnitalSubring := fun z hz ↦ by
  rw [hL.mem_normalizerNonUnitalSubring_iff]; intro r
  rw [show ⁅z, r⁆ = 0 by simp [Ring.lie_def, (NonUnitalSubring.mem_center_iff.mp hz r).symm]]
  exact L.zero_mem

private def nonUnitalSubringCoreIdeal (A : NonUnitalSubring R) : TwoSidedIdeal R :=
  let IR : Set R := {a : R | a ∈ A ∧ ∀ x : R, a * x ∈ A}
  have h0 : (0 : R) ∈ IR := ⟨A.zero_mem, fun x ↦ (zero_mul x).symm ▸ A.zero_mem⟩
  have hadd : ∀ {a b : R}, a ∈ IR → b ∈ IR → a + b ∈ IR := fun ha hb ↦
    ⟨A.add_mem ha.1 hb.1, fun x ↦ (add_mul _ _ x).symm ▸ A.add_mem (ha.2 x) (hb.2 x)⟩
  have hneg : ∀ {a : R}, a ∈ IR → -a ∈ IR := fun ha ↦
    ⟨A.neg_mem ha.1, fun x ↦ (neg_mul _ x).symm ▸ A.neg_mem (ha.2 x)⟩
  have hright : ∀ {a : R}, a ∈ IR → ∀ r : R, a * r ∈ IR := fun ha r ↦
    ⟨ha.2 r, fun x ↦ (mul_assoc _ r x).symm ▸ ha.2 (r * x)⟩
  TwoSidedIdeal.mk' {a : R | a ∈ IR ∧ ∀ r : R, r * a ∈ IR} ⟨h0, fun r ↦ (mul_zero r).symm ▸ h0⟩
    (fun ha hb ↦ ⟨hadd ha.1 hb.1, fun r ↦ (mul_add r _ _).symm ▸ hadd (ha.2 r) (hb.2 r)⟩)
    (fun ha ↦ ⟨hneg ha.1, fun r ↦ (mul_neg r _).symm ▸ hneg (ha.2 r)⟩)
    (fun {a _} hb ↦ ⟨hb.2 a, fun r ↦ mul_assoc r a _ ▸ hb.2 (r * a)⟩)
    (fun {_ b} ha ↦ ⟨hright ha.1 b, fun r ↦ mul_assoc r _ b ▸ hright (ha.2 r) b⟩)

private theorem mem_nonUnitalSubringCoreIdeal_iff {A : NonUnitalSubring R} {a : R} :
    a ∈ nonUnitalSubringCoreIdeal A ↔
      (a ∈ A ∧ ∀ x : R, a * x ∈ A) ∧ ∀ r : R, r * a ∈ A ∧ ∀ x : R, r * a * x ∈ A := by
  rw [nonUnitalSubringCoreIdeal, TwoSidedIdeal.mem_mk']; rfl

private theorem lie_mem_nonUnitalSubringCoreIdeal {A : NonUnitalSubring R} {L : AddSubgroup R}
    (hL : L.IsLieIdeal) (hLA : L ≤ A.toAddSubgroup) {t u : R} (ht : ∀ r : R, ⁅t, r⁆ ∈ L)
    (hu : u ∈ L) : ⁅t, u⁆ ∈ nonUnitalSubringCoreIdeal A := by
  have hgen : ∀ {s v : R}, (∀ r : R, ⁅s, r⁆ ∈ L) → v ∈ L →
      ⁅s, v⁆ ∈ A ∧ ∀ x : R, ⁅s, v⁆ * x ∈ A := fun {s v} hs hv ↦
    ⟨hLA (hs v), fun x ↦ lie_mul_right_sub s v x ▸
      A.sub_mem (hLA (hs (v * x))) (A.mul_mem (hLA hv) (hLA (hs x)))⟩
  rw [mem_nonUnitalSubringCoreIdeal_iff]; refine ⟨hgen ht hu, fun r ↦ ?_⟩
  have h1 := hgen ht hu; have h2 := hgen ht (hL.lie_mem_left hu r)
  have h3 := hgen (fun x ↦ hL.lie_mem_left hu x) (ht r)
  refine ⟨mul_lie_eq_sub_jacobi r t u ▸ A.sub_mem (h1.2 r) (A.sub_mem h2.1 h3.1), fun x ↦ ?_⟩
  rw [mul_lie_eq_sub_jacobi r t u, sub_mul, sub_mul, mul_assoc]
  exact A.sub_mem (h1.2 (r * x)) (A.sub_mem (h2.2 x) (h3.2 x))

/-- **Non-unital Herstein ideal-containment lemma**: the two-sided ideal generated by
`{⁅t, u⁆ | t ∈ hL.normalizerNonUnitalSubring, u ∈ L}` lies in `hL.normalizerNonUnitalSubring`. -/
theorem IsLieIdeal.span_lie_normalizerNonUnitalSubring_subset {L : AddSubgroup R}
    (hL : L.IsLieIdeal) :
    (TwoSidedIdeal.span
      {z : R | ∃ t ∈ hL.normalizerNonUnitalSubring, ∃ u ∈ L, ⁅t, u⁆ = z} : Set R) ⊆
      hL.normalizerNonUnitalSubring := by
  have hle : TwoSidedIdeal.span
      {z : R | ∃ t ∈ hL.normalizerNonUnitalSubring, ∃ u ∈ L, ⁅t, u⁆ = z} ≤
      nonUnitalSubringCoreIdeal hL.normalizerNonUnitalSubring := by
    rw [TwoSidedIdeal.span_le]; rintro _ ⟨t, ht, u, hu, rfl⟩
    exact lie_mem_nonUnitalSubringCoreIdeal hL hL.le_normalizerNonUnitalSubring
      (hL.mem_normalizerNonUnitalSubring_iff.mp ht) hu
  exact fun _ hz ↦ (mem_nonUnitalSubringCoreIdeal_iff.mp (hle hz)).1.1

end NonUnitalNormalizer

section NonUnitalSimpleLie

variable {R : Type*} [NonUnitalRing R] [IsSimpleRing R]

/-- **Non-unital Herstein Lie Ideal Dichotomy**: in any `2`-torsion-free associative (possibly
non-unital) simple ring `R`, every Lie ideal `L` satisfies `L ⊆ Set.center R` or `[R, R] ≤ L`. -/
theorem IsLieIdeal.subset_center_or_lieCommutator_top_le_of_nonUnital
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) {L : AddSubgroup R} (hL : L.IsLieIdeal) :
    (L : Set R) ⊆ Set.center R ∨ lieCommutator ⊤ ⊤ ≤ L := by
  by_cases hnc : ∃ x y : R, x * y ≠ y * x
  · have : IsPrimeRing R := IsSimpleRing.isPrimeRing_of_exists_mul_ne_comm hnc
    set J := TwoSidedIdeal.span
      {z : R | ∃ t ∈ hL.normalizerNonUnitalSubring, ∃ u ∈ L, ⁅t, u⁆ = z}
    rcases IsSimpleOrder.eq_bot_or_eq_top J with hbot | htop
    · refine Or.inl fun b hb ↦ NonUnitalRing.mem_center_of_forall_lie_lie_eq_zero h2 fun r ↦ ?_
      have hmem : ⁅b, ⁅b, r⁆⁆ ∈ J := TwoSidedIdeal.subset_span
        ⟨b, hL.le_normalizerNonUnitalSubring hb, ⁅b, r⁆, hL.lie_mem_left hb r, rfl⟩
      rwa [hbot, TwoSidedIdeal.mem_bot] at hmem
    · refine Or.inr (lieCommutator_le_iff.mpr fun a _ r _ ↦ ?_)
      have haJ : a ∈ J := htop.symm ▸ TwoSidedIdeal.mem_top R
      exact (hL.mem_normalizerNonUnitalSubring_iff.mp
        (hL.span_lie_normalizerNonUnitalSubring_subset haJ)) r
  · push Not at hnc; exact Or.inl fun b _ ↦ Semigroup.mem_center_iff.mpr fun g ↦ hnc g b

/-- In a noncommutative `2`-torsion-free associative (possibly non-unital) simple ring `R`, `[R, R]`
is not contained in `Set.center R`. -/
theorem not_lieCommutator_top_subset_center_of_nonUnital (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) :
    ¬ ((lieCommutator (⊤ : AddSubgroup R) ⊤ : Set R) ⊆ Set.center R) := by
  have : IsPrimeRing R := IsSimpleRing.isPrimeRing_of_exists_mul_ne_comm hnc
  intro hsub; obtain ⟨x, y, hxy⟩ := hnc
  have hx_center : x ∈ Set.center R := NonUnitalRing.mem_center_of_forall_lie_lie_eq_zero h2
    fun r ↦ sub_eq_zero.mpr (Semigroup.mem_center_iff.mp
      (hsub (lie_mem_lieCommutator (mem_top x) (mem_top r))) x)
  exact hxy (Semigroup.mem_center_iff.mp hx_center y).symm

/-- **Perfectness of `[R, R]` in non-unital simple rings**: `[[R, R], [R, R]] = [R, R]`. -/
theorem lieCommutator_lieCommutator_top_eq_self_of_nonUnital (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) :
    lieCommutator (lieCommutator (⊤ : AddSubgroup R) ⊤) (lieCommutator ⊤ ⊤) =
      lieCommutator ⊤ ⊤ := by
  have : IsPrimeRing R := IsSimpleRing.isPrimeRing_of_exists_mul_ne_comm hnc
  set L₀ : AddSubgroup R := lieCommutator ⊤ ⊤
  have hL₀ : L₀.IsLieIdeal := isLieIdeal_lieCommutator_top_top
  have hle : lieCommutator L₀ L₀ ≤ L₀ :=
    lieCommutator_le_iff.mpr fun u _ _ hv ↦ hL₀.lie_mem_right u hv
  rcases (isLieIdeal_lieCommutator hL₀ hL₀).subset_center_or_lieCommutator_top_le_of_nonUnital h2
      with hcent | hge
  · exfalso
    by_cases hzero : ∀ a ∈ L₀, ∀ b ∈ L₀, ⁅a, b⁆ = 0
    · exact not_lieCommutator_top_subset_center_of_nonUnital hnc h2 fun b hb ↦
        NonUnitalRing.mem_center_of_forall_lie_lie_eq_zero h2
          fun r ↦ hzero b hb ⁅b, r⁆ (lie_mem_lieCommutator (mem_top b) (mem_top r))
    · push Not at hzero; obtain ⟨a, ha, b, hb, hw_ne⟩ := hzero
      set w : R := ⁅a, b⁆
      have hw_center : w ∈ Set.center R := hcent (lie_mem_lieCommutator ha hb)
      have hb_center : b ∈ Set.center R := by
        refine NonUnitalRing.mem_center_of_forall_lie_lie_eq_zero h2 fun r ↦ ?_
        have hbb : b * ⁅b, r⁆ = ⁅b, b * r⁆ := by simp only [Ring.lie_def, mul_sub, mul_assoc]
        set c : R := ⁅a, ⁅b, r⁆⁆
        have hz_center : ⁅a, b * ⁅b, r⁆⁆ ∈ Set.center R :=
          hcent (lie_mem_lieCommutator ha (hbb ▸ lie_mem_lieCommutator (mem_top b) (mem_top _)))
        have hc_center : c ∈ Set.center R :=
          hcent (lie_mem_lieCommutator ha (lie_mem_lieCommutator (mem_top b) (mem_top r)))
        have hbc_zero : ⁅b, b * c⁆ = 0 := by
          simp only [Ring.lie_def, mul_assoc, ← Semigroup.mem_center_iff.mp hc_center b, sub_self]
        have hbw : ⁅b, w * ⁅b, r⁆⁆ = w * ⁅b, ⁅b, r⁆⁆ := by
          simp only [Ring.lie_def, mul_sub, ← mul_assoc, Semigroup.mem_center_iff.mp hw_center b]
        have hw_prod : w * ⁅b, ⁅b, r⁆⁆ = 0 := by
          have hbz : ⁅b, ⁅a, b * ⁅b, r⁆⁆⁆ = 0 :=
            sub_eq_zero.mpr (Semigroup.mem_center_iff.mp hz_center b)
          rwa [NonUnitalRing.lie_mul_right, NonUnitalRing.lie_add_right, hbw, hbc_zero,
            add_zero] at hbz
        refine (NonUnitalRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero (a := w) fun s ↦ ?_)
          |>.resolve_left hw_ne
        rw [← Semigroup.mem_center_iff.mp hw_center s, mul_assoc, hw_prod, mul_zero]
      exact hw_ne (sub_eq_zero.mpr (Semigroup.mem_center_iff.mp hb_center a))
  · exact le_antisymm hle hge

/-- **Projective Lie simplicity of `[R, R]`** in `2`-torsion-free non-unital simple rings. -/
theorem le_inf_center_or_eq_lieCommutator_top_of_nonUnital
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) {K : AddSubgroup R}
    (hK_le : K ≤ lieCommutator ⊤ ⊤) (hK_lie : ∀ r : R, ∀ u ∈ K, ⁅r, u⁆ ∈ K) :
    K ≤ lieCommutator ⊤ ⊤ ⊓ (NonUnitalSubring.center R).toAddSubgroup ∨
      K = lieCommutator ⊤ ⊤ := by
  have hK : K.IsLieIdeal := isLieIdeal_iff.mpr fun r {u} hu ↦ hK_lie r u hu
  exact (hK.subset_center_or_lieCommutator_top_le_of_nonUnital h2).imp
    (le_inf hK_le) (le_antisymm hK_le)

end NonUnitalSimpleLie

end AddSubgroup

namespace NonUnitalSubring

variable {R : Type*} [NonUnitalRing R] [IsSimpleRing R]

private def lieBilinearHom : R →+ R →+ R :=
  AddMonoidHom.mk' (fun u ↦ AddMonoidHom.mk' (fun v ↦ ⁅u, v⁆) (NonUnitalRing.lie_add_right u))
    fun x y ↦ by ext v; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Ring.lie_def,
      add_mul, mul_add]; abel

/-- Any non-unital subring `A` containing `[R, R]` equals `⊤`. -/
theorem eq_top_of_lieCommutator_top_le (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) {A : NonUnitalSubring R}
    (hL₀_le_A : AddSubgroup.lieCommutator ⊤ ⊤ ≤ A.toAddSubgroup) : A = ⊤ := by
  set L₀ : AddSubgroup R := AddSubgroup.lieCommutator ⊤ ⊤
  let J := AddSubgroup.nonUnitalSubringCoreIdeal A
  have hL₁_le_J : AddSubgroup.lieCommutator L₀ L₀ ≤ J.toNonUnitalSubring.toAddSubgroup := by
    rw [AddSubgroup.lieCommutator_le_iff]; intro u _ v hv
    exact J.mem_toNonUnitalSubring.mpr <| AddSubgroup.lie_mem_nonUnitalSubringCoreIdeal
      AddSubgroup.isLieIdeal_lieCommutator_top_top hL₀_le_A
      (fun r ↦ AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top u) (AddSubgroup.mem_top r)) hv
  have hL₀_le_J : L₀ ≤ J.toNonUnitalSubring.toAddSubgroup := by
    rwa [AddSubgroup.lieCommutator_lieCommutator_top_eq_self_of_nonUnital hnc h2] at hL₁_le_J
  have hJ_top : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left fun hbot ↦ by
    obtain ⟨x, y, hxy⟩ := hnc
    have hxy_J : ⁅x, y⁆ ∈ J := J.mem_toNonUnitalSubring.mp
      (hL₀_le_J (AddSubgroup.lie_mem_lieCommutator (AddSubgroup.mem_top x) (AddSubgroup.mem_top y)))
    rw [hbot, TwoSidedIdeal.mem_bot, Ring.lie_def, sub_eq_zero] at hxy_J; exact hxy hxy_J
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hrJ : r ∈ J := by rw [hJ_top]; exact TwoSidedIdeal.mem_top R
  exact (AddSubgroup.mem_nonUnitalSubringCoreIdeal_iff.mp hrJ).1.1

/-- **Non-unital Herstein commutator generation**: `NonUnitalSubring.closure {⁅x, y⁆} = ⊤`. -/
theorem closure_commutators_eq_top_of_nonUnital (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) :
    NonUnitalSubring.closure {z : R | ∃ x y : R, ⁅x, y⁆ = z} = ⊤ :=
  eq_top_of_lieCommutator_top_le hnc h2 <|
    AddSubgroup.lieCommutator_le_iff.mpr fun x _ y _ ↦ subset_closure ⟨x, y, rfl⟩

/-- **Double-commutator subring generation**: `NonUnitalSubring.closure {⁅⁅a, b⁆, ⁅c, d⁆⁆} = ⊤`. -/
theorem closure_doubleCommutators_eq_top_of_nonUnital (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) :
    NonUnitalSubring.closure {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ := by
  set A := NonUnitalSubring.closure {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z}
  have hL₁_le : AddSubgroup.lieCommutator (AddSubgroup.lieCommutator (⊤ : AddSubgroup R) ⊤)
      (AddSubgroup.lieCommutator ⊤ ⊤) ≤ A.toAddSubgroup := by
    refine AddSubgroup.lieCommutator_le_iff.mpr fun u hu v hv ↦ ?_
    have hv' : ∀ a b : R, v ∈ A.toAddSubgroup.comap (lieBilinearHom ⁅a, b⁆) := fun a b ↦ by
      have hsub : AddSubgroup.lieCommutator (⊤ : AddSubgroup R) ⊤ ≤
          A.toAddSubgroup.comap (lieBilinearHom ⁅a, b⁆) := by
        rw [AddSubgroup.lieCommutator_def, AddSubgroup.closure_le]
        rintro _ ⟨c, _, d, _, rfl⟩; exact subset_closure ⟨a, b, c, d, rfl⟩
      exact hsub hv
    have hu' : AddSubgroup.lieCommutator (⊤ : AddSubgroup R) ⊤ ≤
        A.toAddSubgroup.comap (lieBilinearHom.flip v) := by
      rw [AddSubgroup.lieCommutator_def, AddSubgroup.closure_le]
      rintro _ ⟨a, _, b, _, rfl⟩; exact hv' a b
    exact hu' hu
  rw [AddSubgroup.lieCommutator_lieCommutator_top_eq_self_of_nonUnital hnc h2] at hL₁_le
  exact eq_top_of_lieCommutator_top_le hnc h2 hL₁_le

end NonUnitalSubring

namespace NonUnitalSubalgebra

variable {k R : Type*} [CommSemiring k] [NonUnitalRing R] [Module k R]
  [IsScalarTower k R R] [SMulCommClass k R R] [IsSimpleRing R]

/-- **Double-commutator non-unital subalgebra generation**: over any commutative semiring `k`,
`NonUnitalAlgebra.adjoin k {⁅⁅a, b⁆, ⁅c, d⁆⁆} = ⊤`. -/
theorem adjoin_doubleCommutators_eq_top_of_isSimpleRing (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : ∀ x : R, (2 : ℕ) • x = 0 → x = 0) :
    NonUnitalAlgebra.adjoin k {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ := by
  set S : Set R := {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z}
  set B : NonUnitalSubalgebra k R := NonUnitalAlgebra.adjoin k S
  have hneg : ∀ {x : R}, x ∈ B → -x ∈ B := fun hx ↦ by
    induction hx using NonUnitalAlgebra.adjoin_induction with
    | mem _ hz =>
      obtain ⟨a, b, c, d, rfl⟩ := hz
      rw [show -⁅⁅a, b⁆, ⁅c, d⁆⁆ = ⁅⁅c, d⁆, ⁅a, b⁆⁆ by simp [Ring.lie_def]]
      exact NonUnitalAlgebra.subset_adjoin k ⟨c, d, a, b, rfl⟩
    | zero => simp
    | add x y _ _ ihx ihy => exact neg_add x y ▸ B.add_mem ihx ihy
    | mul x y _ hy ihx _ => exact (neg_mul x y).symm ▸ B.mul_mem ihx hy
    | smul c x _ ihx => exact (smul_neg c x).symm ▸ SMulMemClass.smul_mem c ihx
  let B' : NonUnitalSubring R :=
    { carrier := B, zero_mem' := B.zero_mem, add_mem' := B.add_mem, neg_mem' := hneg,
      mul_mem' := B.mul_mem }
  have hle : NonUnitalSubring.closure S ≤ B' :=
    NonUnitalSubring.closure_le.mpr (NonUnitalAlgebra.subset_adjoin k)
  rw [NonUnitalSubring.closure_doubleCommutators_eq_top_of_nonUnital hnc h2] at hle
  exact eq_top_iff.mpr fun r _ ↦ hle (NonUnitalSubring.mem_top r)

/-- Double-commutator non-unital subalgebra generation when `2` is a unit in `k`. -/
theorem adjoin_doubleCommutators_eq_top_of_isUnit_two (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : IsUnit (2 : k)) :
    NonUnitalAlgebra.adjoin k {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ := by
  refine adjoin_doubleCommutators_eq_top_of_isSimpleRing hnc fun x hx ↦ ?_
  obtain ⟨u, hu⟩ := h2
  have hux : (u : k) • x = 0 := by
    rw [hu, show (2 : k) • x = (2 : ℕ) • x by
      rw [two_nsmul, ← one_add_one_eq_two, add_smul, one_smul], hx]
  rw [← one_smul k x, ← Units.inv_mul u, mul_smul, hux, smul_zero]

/-- Double-commutator non-unital subalgebra generation when `[Invertible (2 : k)]`. -/
theorem adjoin_doubleCommutators_eq_top_of_invertible_two [Invertible (2 : k)]
    (hnc : ∃ x y : R, x * y ≠ y * x) :
    NonUnitalAlgebra.adjoin k {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ :=
  adjoin_doubleCommutators_eq_top_of_isUnit_two hnc (isUnit_of_invertible 2)

/-- Double-commutator non-unital subalgebra generation over a field `F` with `(2 : F) ≠ 0`. -/
theorem adjoin_doubleCommutators_eq_top_of_two_ne_zero {F : Type*} [Field F] [Module F R]
    [IsScalarTower F R R] [SMulCommClass F R R] (hnc : ∃ x y : R, x * y ≠ y * x)
    (h2 : (2 : F) ≠ 0) :
    NonUnitalAlgebra.adjoin F {z : R | ∃ a b c d : R, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ :=
  adjoin_doubleCommutators_eq_top_of_isUnit_two hnc h2.isUnit

end NonUnitalSubalgebra

namespace Module.End

variable {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module D V]

private def rankOneSub (φ : V →ₗ[D] D) (w : V) : (finiteRankIdeal D V).toNonUnitalSubring :=
  ⟨(LinearMap.toSpanSingleton D V w).comp φ, (finiteRankIdeal D V).mem_toNonUnitalSubring.mpr <| by
    rw [mem_finiteRankIdeal_iff]
    have hle : LinearMap.range ((LinearMap.toSpanSingleton D V w).comp φ) ≤ D ∙ w :=
      (LinearMap.range_comp_le_range φ _).trans (by rw [LinearMap.span_singleton_eq_range])
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩

/-- **Simplicity of finite-rank operators**: `(Module.End.finiteRankIdeal D V).toNonUnitalSubring`
is simple for every division ring `D` and nontrivial `D`-vector space `V`. -/
theorem isSimpleRing_finiteRankIdeal [Nontrivial V] :
    IsSimpleRing (finiteRankIdeal D V).toNonUnitalSubring := by
  have hnt : Nontrivial (finiteRankIdeal D V).toNonUnitalSubring := by
    obtain ⟨f, hf, hf0⟩ : ∃ f ∈ finiteRankIdeal D V, f ≠ 0 := by
      by_contra! h0; exact finiteRankIdeal_ne_bot D V
        (le_bot_iff.mp fun x hx ↦ (TwoSidedIdeal.mem_bot _).mpr (h0 x hx))
    exact ⟨⟨⟨f, (finiteRankIdeal D V).mem_toNonUnitalSubring.mpr hf⟩, 0,
      fun h ↦ hf0 (congrArg Subtype.val h)⟩⟩
  refine @IsSimpleRing.of_eq_bot_or_eq_top _ _ hnt fun I ↦ ?_
  rw [or_iff_not_imp_left]; intro hI
  obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra! h0; exact hI (le_bot_iff.mp fun x hx ↦ (TwoSidedIdeal.mem_bot _).mpr (h0 x hx))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, f.val v₀ ≠ 0 := by
    by_contra! h0; exact hf0 (Subtype.ext (LinearMap.ext h0))
  obtain ⟨ψ, _, hψ⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Submodule D V) →ₗ[D] D) (by simp [hv₀] : f.val v₀ ∉ (⊥ : Submodule D V)) (1 : D)
  have hrankOne : ∀ (φ : V →ₗ[D] D) (w : V), rankOneSub φ w ∈ I := fun φ w ↦ by
    have hEq : rankOneSub ψ w * f * rankOneSub φ v₀ = rankOneSub φ w := by
      ext x; change ψ (f.val (φ x • v₀)) • w = φ x • w
      rw [map_smul, map_smul, smul_eq_mul, hψ, mul_one]
    exact hEq ▸ I.mul_mem_right _ _ (I.mul_mem_left _ f hfI)
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have : Module.Finite D (LinearMap.range g.val) :=
    mem_finiteRankIdeal_iff.mp ((finiteRankIdeal D V).mem_toNonUnitalSubring.mp g.property)
  let b := Module.Free.chooseBasis D (LinearMap.range g.val)
  have : Finite (Module.Free.ChooseBasisIndex D (LinearMap.range g.val)) :=
    Module.Finite.finite_basis b
  cases nonempty_fintype (Module.Free.ChooseBasisIndex D (LinearMap.range g.val))
  have hsum : g = ∑ i, rankOneSub
      ((FunLike.evalLinearMap D _ i).comp (b.repr.toLinearMap.comp g.val.rangeRestrict))
      (b i : V) := by
    ext x
    have hrepr := congrArg (Submodule.subtype (LinearMap.range g.val))
      (b.sum_repr (g.val.rangeRestrict x))
    rw [map_sum] at hrepr
    have hcoe : ((∑ i, rankOneSub
        ((FunLike.evalLinearMap D _ i).comp (b.repr.toLinearMap.comp g.val.rangeRestrict))
        (b i : V)).val : Module.End D V) =
        ∑ i, ((LinearMap.toSpanSingleton D V (b i : V)).comp
          ((FunLike.evalLinearMap D _ i).comp (b.repr.toLinearMap.comp g.val.rangeRestrict))) :=
      map_sum (finiteRankIdeal D V).toNonUnitalSubring.subtype _ _
    rw [hcoe]; simpa [LinearMap.sum_apply] using hrepr.symm
  exact hsum ▸ sum_mem fun i _ ↦ hrankOne _ _

/-- When `¬ Module.Finite D V`, `(finiteRankIdeal D V).toNonUnitalSubring` has no left identity. -/
theorem not_exists_left_id_finiteRankIdeal (hinf : ¬ Module.Finite D V) :
    ¬ ∃ e : (finiteRankIdeal D V).toNonUnitalSubring, ∀ x, e * x = x := by
  rintro ⟨e, he⟩
  have he_id : e.val = 1 := by
    ext v; by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨φ, _, hφ⟩ := LinearMap.exists_extend_of_notMem
        (0 : (⊥ : Submodule D V) →ₗ[D] D) (by simp [hv] : v ∉ (⊥ : Submodule D V)) (1 : D)
      have hep : e.val ((rankOneSub φ v).val v) = (rankOneSub φ v).val v :=
        congrArg (fun f : _ ↦ f.val v) (he (rankOneSub φ v))
      have hpv : (rankOneSub φ v).val v = v := by change φ v • v = v; rw [hφ, one_smul]
      simpa [hpv] using hep
  have h1 : (1 : Module.End D V) ∈ finiteRankIdeal D V :=
    he_id ▸ (finiteRankIdeal D V).mem_toNonUnitalSubring.mp e.property
  exact finiteRankIdeal_ne_top D V hinf (eq_top_iff.mpr fun f _ ↦ by
    simpa using (finiteRankIdeal D V).mul_mem_left f 1 h1)

/-- Genuine non-unital simple noncommutative witness on `ℕ →₀ ℚ`: simple, without left identity,
and generated as a non-unital subring by its double commutators. -/
theorem closure_doubleCommutators_finiteRankIdeal_finsupp_rat_eq_top :
    let F := (finiteRankIdeal ℚ (ℕ →₀ ℚ)).toNonUnitalSubring
    IsSimpleRing F ∧ (¬ ∃ e : F, ∀ x, e * x = x) ∧
      NonUnitalSubring.closure {z : F | ∃ a b c d : F, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} = ⊤ := by
  intro F
  have hinf : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := by
    rw [Module.finite_finsupp_self_iff]; rintro (hsub | _)
    · exact not_subsingleton ℚ hsub
    · exact not_finite ℕ
  have : IsSimpleRing F := isSimpleRing_finiteRankIdeal
  have hnc : ∃ x y : F, x * y ≠ y * x :=
    ⟨rankOneSub (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 0) (Finsupp.single 0 (1 : ℚ)),
      rankOneSub (FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) 1) (Finsupp.single 0 (1 : ℚ)), fun h ↦ by
        have hval := congrArg (fun f : F ↦ (f.val (Finsupp.single 1 (1 : ℚ))) 0) h
        simp [rankOneSub] at hval⟩
  have h2 : ∀ x : F, (2 : ℕ) • x = 0 → x = 0 := fun x hx ↦ Subtype.ext <| LinearMap.ext fun v ↦ by
    ext n
    have hvn : ((x.val v) n : ℚ) + (x.val v) n = 0 := by
      simpa [two_nsmul] using congrArg (fun f : F ↦ (f.val v) n) hx
    simpa using (show (x.val v) n = (0 : ℚ) by linarith)
  exact ⟨inferInstance, not_exists_left_id_finiteRankIdeal hinf,
    NonUnitalSubring.closure_doubleCommutators_eq_top_of_nonUnital hnc h2⟩

end Module.End

namespace Matrix

/-- Positive witness for double-commutator subring generation on `Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem closure_doubleCommutators_fin_two_rat_eq_top :
    NonUnitalSubring.closure
      {Z : Matrix (Fin 2) (Fin 2) ℚ | ∃ A B C D : Matrix (Fin 2) (Fin 2) ℚ,
        ⁅⁅A, B⁆, ⁅C, D⁆⁆ = Z} = ⊤ := by
  refine NonUnitalSubring.closure_doubleCommutators_eq_top_of_nonUnital
    exists_mul_ne_comm_fin_two_rat fun X hX ↦ ?_
  ext i j
  have hij : (X i j : ℚ) + X i j = 0 := by
    simpa [two_nsmul, Matrix.zero_apply] using congr($hX i j)
  exact show X i j = (0 : ℚ) by linarith

/-- Positive witness for double-commutator non-unital `ℚ`-subalgebra generation on
`Matrix (Fin 2) (Fin 2) ℚ`. -/
theorem adjoin_doubleCommutators_fin_two_rat_eq_top :
    NonUnitalAlgebra.adjoin ℚ
      {Z : Matrix (Fin 2) (Fin 2) ℚ | ∃ A B C D : Matrix (Fin 2) (Fin 2) ℚ,
        ⁅⁅A, B⁆, ⁅C, D⁆⁆ = Z} = ⊤ :=
  NonUnitalSubalgebra.adjoin_doubleCommutators_eq_top_of_two_ne_zero
    exists_mul_ne_comm_fin_two_rat (by norm_num)

/-- Characteristic-`2` witness: `Matrix (Fin 2) (Fin 2) (ZMod 2)` has nonzero `2`-torsion. -/
theorem not_two_torsion_free_fin_two_zmod_two :
    ∃ X : Matrix (Fin 2) (Fin 2) (ZMod 2), X ≠ 0 ∧ (2 : ℕ) • X = 0 :=
  ⟨1, one_ne_zero, by rw [two_nsmul, one_add_one_eq_two, two_eq_zero_fin_two_zmod_two]⟩

/-- Sharpness of `2`-torsion-freeness: in `Matrix (Fin 2) (Fin 2) (ZMod 2)`, every double
commutator is central, so double commutators do not generate `⊤`. -/
theorem closure_doubleCommutators_fin_two_zmod_two_ne_top :
    NonUnitalSubring.closure
      {Z : Matrix (Fin 2) (Fin 2) (ZMod 2) | ∃ A B C D : Matrix (Fin 2) (Fin 2) (ZMod 2),
        ⁅⁅A, B⁆, ⁅C, D⁆⁆ = Z} ≠ ⊤ := by
  have h2z : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
  have hneg : ∀ z : ZMod 2, -z = z := fun z ↦ neg_eq_iff_add_eq_zero.mpr (h2z z)
  have hdiag : ∀ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), ⁅X, Y⁆ 0 0 = ⁅X, Y⁆ 1 1 := fun X Y ↦ by
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      sub_eq_add_neg, hneg]
    rw [show X 0 0 * Y 0 0 + X 0 1 * Y 1 0 + (Y 0 0 * X 0 0 + Y 0 1 * X 1 0) =
        (X 0 0 * Y 0 0 + X 0 0 * Y 0 0) + (X 0 1 * Y 1 0 + Y 0 1 * X 1 0) by ring,
      show X 1 0 * Y 0 1 + X 1 1 * Y 1 1 + (Y 1 0 * X 0 1 + Y 1 1 * X 1 1) =
        (X 1 1 * Y 1 1 + X 1 1 * Y 1 1) + (X 0 1 * Y 1 0 + Y 0 1 * X 1 0) by ring, h2z, h2z]
  have hoff : ∀ {P Q : Matrix (Fin 2) (Fin 2) (ZMod 2)}, P 0 0 = P 1 1 → Q 0 0 = Q 1 1 →
      ⁅P, Q⁆ 0 1 = 0 ∧ ⁅P, Q⁆ 1 0 = 0 := fun {P Q} hP hQ ↦ by
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      sub_eq_add_neg, hneg, hP, hQ]
    exact ⟨by rw [show P 1 1 * Q 0 1 + P 0 1 * Q 1 1 + (Q 1 1 * P 0 1 + Q 0 1 * P 1 1) =
      (P 1 1 * Q 0 1 + P 1 1 * Q 0 1) + (P 0 1 * Q 1 1 + P 0 1 * Q 1 1) by ring, h2z, h2z,
      add_zero], by rw [show P 1 0 * Q 1 1 + P 1 1 * Q 1 0 + (Q 1 0 * P 1 1 + Q 1 1 * P 1 0) =
      (P 1 0 * Q 1 1 + P 1 0 * Q 1 1) + (P 1 1 * Q 1 0 + P 1 1 * Q 1 0) by ring, h2z, h2z,
      add_zero]⟩
  have hsub : {Z : Matrix (Fin 2) (Fin 2) (ZMod 2) |
      ∃ A B C D : Matrix (Fin 2) (Fin 2) (ZMod 2), ⁅⁅A, B⁆, ⁅C, D⁆⁆ = Z} ⊆
      (NonUnitalSubring.center (Matrix (Fin 2) (Fin 2) (ZMod 2)) : Set _) := by
    rintro _ ⟨A, B, C, D, rfl⟩; obtain ⟨hW01, hW10⟩ := hoff (hdiag A B) (hdiag C D)
    rw [SetLike.mem_coe, NonUnitalSubring.mem_center_iff]; intro M; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        hW01, hW10, hdiag ⁅A, B⁆ ⁅C, D⁆] <;> ring
  intro htop; have hle := htop ▸ NonUnitalSubring.closure_le.mpr hsub
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have h01 := congr($(NonUnitalSubring.mem_center_iff.mp
    (hle (NonUnitalSubring.mem_top E00)) E01) 0 1)
  simp only [E00, E01, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue] at h01
  exact zero_ne_one h01

end Matrix

namespace Rat

/-- Sharpness of noncommutativity: in `ℚ`, `NonUnitalSubring.closure {⁅⁅a, b⁆, ⁅c, d⁆⁆} = ⊥ ≠ ⊤`. -/
theorem closure_doubleCommutators_ne_top :
    NonUnitalSubring.closure {z : ℚ | ∃ a b c d : ℚ, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} ≠ ⊤ := by
  have hle : NonUnitalSubring.closure {z : ℚ | ∃ a b c d : ℚ, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = z} ≤ ⊥ := by
    rw [NonUnitalSubring.closure_le]; rintro _ ⟨a, b, c, d, rfl⟩
    rw [SetLike.mem_coe, NonUnitalSubring.mem_bot, Ring.lie_def, mul_comm, sub_self]
  exact fun htop ↦ one_ne_zero (NonUnitalSubring.mem_bot.mp
    (hle (htop ▸ NonUnitalSubring.mem_top (1 : ℚ))))

end Rat
