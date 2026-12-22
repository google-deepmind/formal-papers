module

public import PaperLib.Combinatorics.BooleanFunction.CyclicSubgroupRigidity
public import Mathlib.FieldTheory.Finite.Trace

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Linear Structures of Monomial Trace Boolean Functions over Finite Fields

This module establishes Charpin and Kyureghyan's classification of linear structures of monomial
trace Boolean functions $f(x) = \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ over finite fields $F$
of cardinality $2^m$ (Charpin and Kyureghyan 2010, *Contemporary Mathematics*, vol. 518,
pp. 99–111) under standard Lean axioms:

1. **Higher binary Hamming weight ($\mathrm{wt}_2(s) \ge 3$)**: for any finite field $F$ of
   cardinality $2^m$, any exponent $1 \le s \le 2^m - 2$ with `3 ≤ s.popcount`, and any
   $\delta \in F$ such that $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ is not
   identically zero on $F$, no nonzero $\alpha \in F$ is a linear structure
   (`BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three`).
2. **Quadratic monomial classification ($\mathrm{wt}_2(s) = 2$, $s = 2^j(2^i + 1)$)**:
   - when $2i = m$ and $f$ is not identically zero, $f$ has no nonzero linear structures
     (`BooleanFunction.trace_monomial_quad_half_no_nonzero_linearStructure`);
   - when $\delta \ne 0$ and $\alpha \ne 0$, $\alpha$ is a linear structure of $f$ if and only if
     $(\delta^{2^{m-j}} \alpha^{2^i + 1})^{2^i - 1} + 1 = 0$
     (`BooleanFunction.trace_monomial_quad_linearStructure_iff_pow_eq_one`);
   - when $1 \le i$ and $\delta \ne 0$ is not a $(2^i + 1)$-th power in $F$, $f$ has no nonzero
     linear structures (`BooleanFunction.trace_monomial_quad_linearSpace_eq_zero_of_not_pow`);
   - when $\delta = \beta^{2^j(2^i + 1)}$ with $\beta \ne 0$, $\alpha \in F$ is a linear
     structure of $f$ if and only if $(\beta \alpha)^{2^{\gcd(m, 2i)}} = \beta \alpha$
     (`BooleanFunction.trace_monomial_quad_linearSpace_eq_mul_subfield`).
3. **Additivity and sharpness witnesses**: weight-one Frobenius monomials $\delta x^{2^j}$ admit
   every $\alpha \in F$ as a linear structure
   (`BooleanFunction.trace_monomial_two_pow_all_linearStructure`), half-degree power coefficients
   $\beta^{2^j(2^i + 1)}$ produce identically zero trace maps when $2i = m$
   (`BooleanFunction.trace_monomial_quad_half_pow_eq_zero`), and over odd-degree extensions $m$
   every nonzero $\beta \in F$ yields a nonzero quadratic trace monomial admitting the nonzero
   linear structure $\beta^{-1}$
   (`BooleanFunction.trace_monomial_quad_exists_nonzero_linearStructure_of_odd`).

## Main declarations

- `BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three`: absence of
  nonzero linear structures for nonzero trace monomials with `3 ≤ s.popcount` and
  $1 \le s \le 2^m - 2$.
- `BooleanFunction.trace_monomial_quad_half_no_nonzero_linearStructure`,
  `BooleanFunction.trace_monomial_quad_linearStructure_iff_pow_eq_one`,
  `BooleanFunction.trace_monomial_quad_linearSpace_eq_zero_of_not_pow`,
  `BooleanFunction.trace_monomial_quad_linearSpace_eq_mul_subfield`: full classification of
  linear structures of quadratic trace monomials $x \mapsto \mathrm{Tr}(\delta x^{2^j(2^i + 1)})$.
- `BooleanFunction.trace_monomial_two_pow_all_linearStructure`,
  `BooleanFunction.trace_monomial_quad_half_pow_eq_zero`,
  `BooleanFunction.trace_monomial_quad_exists_nonzero_linearStructure_of_odd`: weight-one
  additivity, half-degree vanishing, and odd-degree sharpness witnesses.

## References

* Alexandr Polujan, Enes Pasalic, Sadmir Kudin, Fengrong Zhang, *Bent functions satisfying the
  dual bent condition and permutations with the $(\mathcal{A}_m)$ property*, arXiv:2310.10162
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

open Finset

/-! ### 1. Absence of Nonzero Linear Structures for `3 ≤ s.popcount` -/

section PopcountGeThree

private lemma finrank_zmod2_of_card_eq_two_pow {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) :
    Module.finrank (ZMod 2) F = m := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [ZMod.card, hcard] at h1
  exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm

private lemma sum_pow_two_pow_char_two {ι R : Type*} [CommRing R] [CharP R 2]
    (I : Finset ι) (k : ℕ) (f : ι → R) :
    (∑ a ∈ I, f a) ^ (2 ^ k) = ∑ a ∈ I, (f a) ^ (2 ^ k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow _ _ 2 k, ih]

private lemma sum_eq_zero_of_punctured_coset_vanishing {Q F : Type*} [AddCommGroup Q]
    [Fintype Q] [DecidableEq Q] [Field F] [CharP F 2]
    {Bq : Finset Q} {bBound : ℕ} (hBq3 : 3 ≤ Bq.card) (hBq_le : Bq.card ≤ bBound)
    {K : AddSubgroup Q} {g y : Q} (hyK : y ∈ K)
    (hBq_eq : ∀ z : Q, z ∈ Bq ↔ z - g ∈ K ∧ z ≠ g + y)
    {w : Q → F}
    (hvan_Q : ∀ C : Finset Q, 1 ≤ C.card → C.card < bBound →
      (∑ t : Q, if C ⊆ Bq.image (· + t) then w t else 0) = 0) :
    w 0 = 0 := by
  classical
  let Kfin : Finset Q := Finset.univ.filter (· ∈ K)
  have hw_const_K : ∀ u : Q, u ∈ K → w u = w 0 := by
    intro u huK
    by_cases hu0 : u = 0
    · rw [hu0]
    · have hgu_mem : g + y + u ∈ Bq := by
        rw [hBq_eq]
        refine ⟨(show g + y + u - g = y + u by abel) ▸ K.add_mem hyK huK, fun h ↦
          hu0 (add_left_cancel (h.trans (add_zero (g + y)).symm))⟩
      let C : Finset Q := Bq.erase (g + y + u)
      have hC_card : C.card = Bq.card - 1 := Finset.card_erase_of_mem hgu_mem
      have h0 := hvan_Q C (by omega) (by omega)
      have hC_sub_iff : ∀ t : Q, C ⊆ Bq.image (· + t) ↔ t = 0 ∨ t = u := by
        intro t
        constructor
        · intro hsub
          obtain ⟨z, hzC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
          have hzBq : z ∈ Bq := Finset.mem_of_mem_erase hzC
          rcases Finset.mem_image.mp (hsub hzC) with ⟨b, hbBq, rfl⟩
          have htK : t ∈ K := (show t = (b + t - g) - (b - g) by abel) ▸
            K.sub_mem (((hBq_eq _).mp hzBq).1) (((hBq_eq _).mp hbBq).1)
          by_contra hne
          push Not at hne
          have hmemC : g + y + t ∈ C := by
            rw [Finset.mem_erase, hBq_eq]
            refine ⟨fun heq ↦ hne.2 (add_left_cancel heq),
              (show g + y + t - g = y + t by abel) ▸ K.add_mem hyK htK,
              fun heq ↦ hne.1 (add_left_cancel (heq.trans (add_zero _).symm))⟩
          rcases Finset.mem_image.mp (hsub hmemC) with ⟨b', hb'Bq, hb'eq⟩
          exact ((hBq_eq b').mp hb'Bq).2 (add_right_cancel hb'eq)
        · rintro (rfl | rfl)
          · exact fun z hzC ↦ Finset.mem_image.mpr ⟨z, Finset.mem_of_mem_erase hzC, add_zero z⟩
          · intro z hzC
            refine Finset.mem_image.mpr ⟨z - t, ?_, sub_add_cancel z t⟩
            rw [hBq_eq]
            refine ⟨(show z - t - g = (z - g) - t by abel) ▸
                K.sub_mem (((hBq_eq z).mp (Finset.mem_of_mem_erase hzC)).1) huK,
              fun heq ↦ (Finset.mem_erase.mp hzC).1 (eq_add_of_sub_eq heq)⟩
      simp_rw [hC_sub_iff] at h0
      have hsum_pair : (∑ t : Q, if t = 0 ∨ t = u then w t else 0) = w 0 + w u := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun t : Q ↦ t = 0 ∨ t = u) = {0, u} := by ext t; simp
        rw [hfilt, Finset.sum_pair (Ne.symm hu0)]
      rw [hsum_pair] at h0
      have hadd := congrArg (· + w 0) h0
      rw [zero_add, add_comm (w 0) (w u), add_assoc, CharTwo.add_self_eq_zero, add_zero] at hadd
      exact hadd
  have hcount_van : ∀ C : Finset Q, 1 ≤ C.card → C ⊆ Bq → C.card < bBound →
      (Kfin.card - C.card) • w 0 = 0 := by
    intro C hC1 hCBq hCB
    have h0 := hvan_Q C hC1 hCB
    obtain ⟨z₀, hz₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    let Cshift : Finset Q := C.image (fun z ↦ z - (g + y))
    have hCshift_sub : Cshift ⊆ Kfin := fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨z, hzC, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (show z - (g + y) = (z - g) - y by abel) ▸ K.sub_mem (((hBq_eq z).mp (hCBq hzC)).1) hyK⟩
    have hsub_iff : ∀ t : Q, C ⊆ Bq.image (· + t) ↔ t ∈ Kfin \ Cshift := by
      intro t
      rw [Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · intro hsub
        rcases Finset.mem_image.mp (hsub hz₀C) with ⟨b, hbBq, hb_eq⟩
        have htK : t ∈ K := (show t = (z₀ - g) - (b - g) by rw [← hb_eq]; abel) ▸
          K.sub_mem (((hBq_eq z₀).mp (hCBq hz₀C)).1) (((hBq_eq b).mp hbBq).1)
        refine ⟨⟨Finset.mem_univ _, htK⟩, fun htC ↦ ?_⟩
        rcases Finset.mem_image.mp htC with ⟨z, hzC, hzt⟩
        rcases Finset.mem_image.mp (hsub hzC) with ⟨b', hb'Bq, hb'eq⟩
        have hb'_eq : b' = g + y := by
          have h1 : b' + z - (g + y) = z := by rw [add_sub_assoc, hzt, hb'eq]
          have h2 : b' + z = (g + y) + z := by rw [eq_add_of_sub_eq h1, add_comm]
          exact add_right_cancel h2
        exact ((hBq_eq b').mp hb'Bq).2 hb'_eq
      · rintro ⟨⟨_, htK⟩, htnot⟩ z hzC
        refine Finset.mem_image.mpr ⟨z - t, ?_, sub_add_cancel z t⟩
        rw [hBq_eq]
        refine ⟨(show z - t - g = (z - g) - t by abel) ▸ K.sub_mem (((hBq_eq z).mp (hCBq hzC)).1)
          htK, fun heq ↦ htnot (Finset.mem_image.mpr ⟨z, hzC, by rw [← heq]; abel⟩)⟩
    simp_rw [hsub_iff] at h0
    rw [← Finset.sum_filter] at h0
    have hfilt_eq : Finset.univ.filter (fun t : Q ↦ t ∈ Kfin \ Cshift) = Kfin \ Cshift := by
      ext t; simp
    rw [hfilt_eq] at h0
    have hsum_const : (∑ t ∈ Kfin \ Cshift, w t) = (Kfin \ Cshift).card • w 0 := by
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun t ht ↦
        hw_const_K t (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
    have hcard_cshift : Cshift.card = C.card :=
      Finset.card_image_of_injective C fun _ _ h ↦ sub_left_injective h
    rwa [hsum_const, Finset.card_sdiff_of_subset hCshift_sub, hcard_cshift] at h0
  have hBq_sdiff : Bq = (Kfin.image (g + ·)).erase (g + y) := by
    ext z
    simp only [hBq_eq, Finset.mem_erase, Finset.mem_image, Kfin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hzK, hzne⟩ ↦ ⟨hzne, z - g, hzK, by abel⟩,
      by rintro ⟨hzne, u, huK, rfl⟩; exact ⟨by simpa using huK, hzne⟩⟩
  have hK_card : Kfin.card = Bq.card + 1 := by
    have hmem : g + y ∈ Kfin.image (g + ·) :=
      Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩, rfl⟩
    have h1 := Finset.card_erase_of_mem hmem
    rw [← hBq_sdiff, Finset.card_image_of_injective _ (add_right_injective g)] at h1
    have hpos : 1 ≤ Kfin.card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK⟩⟩
    omega
  obtain ⟨x₁, hx₁Bq⟩ := Finset.card_pos.mp (by omega : 0 < Bq.card)
  obtain ⟨x₂, hx₂Bq⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hx₁Bq]; omega : 0 < (Bq.erase x₁).card)
  have hx₂_ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂Bq).1
  have h1 := hcount_van {x₁} (by simp) (Finset.singleton_subset_iff.mpr hx₁Bq) (by simp; omega)
  have h2 := hcount_van {x₁, x₂} (by rw [Finset.card_pair hx₂_ne.symm]; decide)
    (Finset.insert_subset hx₁Bq (Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hx₂Bq)))
    (by rw [Finset.card_pair hx₂_ne.symm]; omega)
  rw [Finset.card_singleton] at h1
  rw [Finset.card_pair hx₂_ne.symm] at h2
  rw [show Kfin.card - 1 = (Kfin.card - 2) + 1 by omega, add_nsmul, one_nsmul, h2, zero_add] at h1
  exact h1

private lemma sum_eq_zero_of_subset_zmod_cyclic {m : ℕ} [NeZero m] {F : Type*} [Field F]
    [CharP F 2] {B : Finset (ZMod m)} (hB3 : 3 ≤ B.card)
    {v : ZMod m → F}
    (hvan : ∀ A : Finset (ZMod m), 1 ≤ A.card → A.card < B.card →
      (∑ r : ZMod m, if A ⊆ B.image (· + r) then v r else 0) = 0) :
    (∑ r : ZMod m, if B ⊆ B.image (· + r) then v r else 0) = 0 := by
  classical
  let H₀ : AddSubgroup (ZMod m) :=
    { carrier := { r : ZMod m | B.image (· + r) = B }
      zero_mem' := by change B.image (· + 0) = B; ext x; simp
      add_mem' := fun {a b} ha hb ↦ by
        change B.image (· + (a + b)) = B
        have : B.image (· + (a + b)) = (B.image (· + a)).image (· + b) := by
          rw [Finset.image_image]; congr 1; ext x; dsimp; abel
        rw [this, ha, hb]
      neg_mem' := fun {a} ha ↦ by
        change B.image (· + (-a)) = B
        conv_lhs => rw [← ha]
        rw [Finset.image_image]
        ext x
        simp only [Finset.mem_image, Function.comp_apply]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show y = x by rw [← hyx]; abel) ▸ hy,
          fun hx ↦ ⟨x, hx, by abel⟩⟩ }
  have hB_sub_iff : ∀ r : ZMod m, B ⊆ B.image (· + r) ↔ r ∈ H₀ := fun r ↦
    ⟨fun hsub ↦ (Finset.eq_of_subset_of_card_le hsub
        (le_of_eq (Finset.card_image_of_injective B (add_left_injective r)))).symm,
      fun hr ↦ by change B.image (· + r) = B at hr; rw [hr]⟩
  let S : Finset (ZMod m) → F := fun A ↦ ∑ r : ZMod m, if A ⊆ B.image (· + r) then v r else 0
  change S B = 0
  let H₀fin : Finset (ZMod m) := Finset.univ.filter (· ∈ H₀)
  have hSB_eq : S B = ∑ r ∈ H₀fin, v r := by
    simp only [S, hB_sub_iff, H₀fin, Finset.sum_filter]
  let Q := ZMod m ⧸ H₀
  let q : ZMod m →+ Q := QuotientAddGroup.mk' H₀
  have hq_surj : Function.Surjective q := QuotientAddGroup.mk'_surjective H₀
  let Bq : Finset Q := B.image q
  let w : Q → F := fun x ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ q r = x), v r
  have hB_union_H0 : ∀ x : ZMod m, x ∈ B ↔ q x ∈ Bq := fun x ↦ by
    refine ⟨fun hx ↦ Finset.mem_image_of_mem q hx, fun hqx ↦ ?_⟩
    rcases Finset.mem_image.mp hqx with ⟨b, hb, hqb⟩
    have hdiff : x - b ∈ H₀ := (show -(-x + b) = x - b by abel) ▸
      H₀.neg_mem (QuotientAddGroup.eq.mp hqb.symm)
    have him : b + (x - b) ∈ B.image (· + (x - b)) := Finset.mem_image_of_mem _ hb
    have hinv : B.image (· + (x - b)) = B := hdiff
    rwa [hinv, add_sub_cancel] at him
  have hSB_w0 : S B = w 0 := by
    rw [hSB_eq]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [H₀fin, Finset.mem_filter, Finset.mem_univ, true_and, q]
    exact (QuotientAddGroup.eq_zero_iff r).symm
  rw [hSB_w0]
  have hsub_iff_q : ∀ (A : Finset (ZMod m)) (r : ZMod m),
      A ⊆ B.image (· + r) ↔ A.image q ⊆ Bq.image (· + q r) := fun A r ↦ by
    constructor
    · intro hsub x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (hsub ha) with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨q b, Finset.mem_image_of_mem q hb, (map_add q b r).symm⟩
    · intro hsub a ha
      rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem q ha)) with ⟨qb, hqb, hqeq⟩
      have hdiff_mem : q (a - r) ∈ Bq := by rw [map_sub, ← hqeq, add_sub_cancel_right]; exact hqb
      exact Finset.mem_image.mpr ⟨a - r, (hB_union_H0 (a - r)).mpr hdiff_mem, sub_add_cancel a r⟩
  have hS_eq_w : ∀ A : Finset (ZMod m),
      S A = ∑ t : Q, if A.image q ⊆ Bq.image (· + t) then w t else 0 := fun A ↦ by
    simp only [S, hsub_iff_q]
    rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hsub
    · exact Finset.sum_congr rfl fun r hr ↦ by
        rw [(Finset.mem_filter.mp hr).2]; simp only [hsub, ↓reduceIte]
    · exact Finset.sum_eq_zero fun r hr ↦ by
        rw [(Finset.mem_filter.mp hr).2]; simp only [hsub, ↓reduceIte]
  have hvan_Q : ∀ C : Finset Q, 1 ≤ C.card → C.card < B.card →
      (∑ t : Q, if C ⊆ Bq.image (· + t) then w t else 0) = 0 := by
    intro C hC1 hCB
    let f : Q → ZMod m := fun x ↦ (hq_surj x).choose
    have hf : ∀ x : Q, q (f x) = x := fun x ↦ (hq_surj x).choose_spec
    let A : Finset (ZMod m) := C.image f
    have hA_im : A.image q = C := by
      ext x
      simp only [A, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ (hf y ▸ h) ▸ hy, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hf x⟩⟩
    have hA_card : A.card = C.card := Finset.card_image_of_injective C
      (Function.LeftInverse.injective hf)
    have hSA : S A = 0 := hvan A (by omega) (by omega)
    rwa [hS_eq_w, hA_im] at hSA
  have hBq_stab : ∀ t : Q, Bq.image (· + t) = Bq → t = 0 := by
    intro t ht
    obtain ⟨r, rfl⟩ := hq_surj t
    have hBr : B.image (· + r) = B := by
      ext z
      rw [hB_union_H0]
      constructor
      · intro hz
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        rw [map_add, ← ht]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem q hb)
      · intro hqz
        rw [← ht] at hqz
        rcases Finset.mem_image.mp hqz with ⟨qb, hqb, hqeq⟩
        have hzr : q (z - r) ∈ Bq := by rw [map_sub, ← hqeq, add_sub_cancel_right]; exact hqb
        exact Finset.mem_image.mpr ⟨z - r, (hB_union_H0 _).mpr hzr, sub_add_cancel z r⟩
    exact (QuotientAddGroup.eq_zero_iff r).mpr hBr
  have hBq_le_B : Bq.card ≤ B.card := Finset.card_image_le
  have hBq_pos : 1 ≤ Bq.card := Finset.card_pos.mpr ((Finset.card_pos.mp (by omega)).image q)
  by_cases hBq_le2 : Bq.card ≤ 2
  · have h0 := hvan_Q Bq hBq_pos (by omega)
    rw [Finset.sum_eq_single (0 : Q)] at h0
    · simpa using h0
    · intro t _ ht0
      have hnot : ¬ (Bq ⊆ Bq.image (· + t)) := fun hsub ↦ ht0 (hBq_stab t
        ((Finset.eq_of_subset_of_card_le hsub
          (le_of_eq (Finset.card_image_of_injective Bq (add_left_injective t)))).symm))
      simp only [hnot, ↓reduceIte]
    · exact fun h ↦ absurd (Finset.mem_univ 0) h
  · have hBq3 : 3 ≤ Bq.card := by omega
    by_cases hex_uniq : ∃ x ∈ Bq, ∀ t : Q, t ≠ 0 → ¬ (Bq.erase x ⊆ Bq.image (· + t))
    · rcases hex_uniq with ⟨x, hxBq, hx_uniq⟩
      have hC_card : (Bq.erase x).card = Bq.card - 1 := Finset.card_erase_of_mem hxBq
      have h0 := hvan_Q (Bq.erase x) (by omega) (by omega)
      rw [Finset.sum_eq_single (0 : Q)] at h0
      · have hsub0 : Bq.erase x ⊆ Bq.image (· + (0 : Q)) := fun z hz ↦
          Finset.mem_image.mpr ⟨z, Finset.mem_of_mem_erase hz, add_zero z⟩
        simpa only [hsub0, ↓reduceIte] using h0
      · exact fun t _ ht0 ↦ by simp only [hx_uniq t ht0, ↓reduceIte]
      · exact fun h ↦ absurd (Finset.mem_univ 0) h
    · push Not at hex_uniq
      have hQ_cyc : IsAddCyclic Q := isAddCyclic_of_surjective q hq_surj
      obtain ⟨K, g, y, hyK, hBq_eq⟩ :=
        exists_addSubgroup_sdiff_singleton_of_stepOne hBq3 hBq_stab hex_uniq
      exact sum_eq_zero_of_punctured_coset_vanishing hBq3 hBq_le_B hyK hBq_eq hvan_Q

/-- Over any finite field $F$ of cardinality $2^m$ and any exponent $1 \le s \le 2^m - 2$ with
`3 ≤ s.popcount`, if $f(x) = \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ is not identically zero on
$F$, then no nonzero $\alpha \in F$ is a linear structure of $f$. -/
theorem trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ m - 2)
    (hwt : 3 ≤ s.popcount) {δ : F}
    (hnonzero : ∃ x : F, Algebra.trace (ZMod 2) F (δ * x ^ s) ≠ 0)
    {α : F} (hα : α ≠ 0) :
    ¬ ∃ d : ZMod 2, ∀ x : F,
      Algebra.trace (ZMod 2) F (δ * (x + α) ^ s) +
        Algebra.trace (ZMod 2) F (δ * x ^ s) = d := by
  rintro ⟨d, hd⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    rw [show m = 0 by omega] at hs2; simp at hs2; omega
  have : NeZero m := ⟨by omega⟩
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfinrank : Module.finrank (ZMod 2) F = m := finrank_zmod2_of_card_eq_two_pow hcard
  have htrace_eq : ∀ y : F,
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F y) =
        ∑ r : Fin m, y ^ (2 ^ r.val) := fun y ↦ by
    have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F y
    rwa [hfinrank, Nat.card_eq_fintype_card, ZMod.card, Finset.sum_range] at h1
  have hs_lt : s < 2 ^ m := by
    have : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm_pos
    omega
  have hd0 : d = Algebra.trace (ZMod 2) F (δ * α ^ s) := by
    have h0 := hd 0
    rw [zero_add, zero_pow (by omega : s ≠ 0), mul_zero, map_zero, add_zero] at h0
    exact h0.symm
  let c : F := δ * α ^ s
  have htr_zero : ∀ y : F,
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (c * ((y + 1) ^ s + y ^ s + 1))) = 0 := by
    intro y
    have h1 := hd (α * y)
    rw [hd0, show α * y + α = α * (y + 1) by ring, mul_pow, mul_pow] at h1
    have h2 : Algebra.trace (ZMod 2) F (c * (y + 1) ^ s) +
        Algebra.trace (ZMod 2) F (c * y ^ s) = Algebra.trace (ZMod 2) F c := by
      simpa [c, mul_assoc, mul_left_comm] using h1
    have h3 : Algebra.trace (ZMod 2) F (c * ((y + 1) ^ s + y ^ s + 1)) = 0 := by
      rw [show c * ((y + 1) ^ s + y ^ s + 1) = c * (y + 1) ^ s + c * y ^ s + c by ring,
        map_add, map_add, h2, CharTwo.add_self_eq_zero]
    rw [h3, map_zero]
  let eFin : Fin m ≃ ZMod m := ZMod.finEquiv m
  let B : Finset (ZMod m) := (bitSupport m s).image eFin
  have hB_card : B.card = s.popcount := by
    rw [Finset.card_image_of_injective _ eFin.injective, card_bitSupport_eq_popcount hs_lt]
  have hB_lt : B.card < m := by
    by_contra! hge
    have hcard_univ : (bitSupport m s).card = m := by
      have hle : (bitSupport m s).card ≤ m := by simpa using Finset.card_le_univ (bitSupport m s)
      rw [card_bitSupport_eq_popcount hs_lt] at hle ⊢
      omega
    have hsupp_univ : bitSupport m s = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard_univ)
    have hs_eq : s = 2 ^ m - 1 := by
      rw [← sum_two_pow_bitSupport hs_lt, hsupp_univ, ← bitSupport_two_pow_sub_one m]
      exact sum_two_pow_bitSupport (Nat.sub_lt (Nat.two_pow_pos m) one_pos)
    omega
  have hfrob_m : ∀ x : F, x ^ (2 ^ m) = x := fun x ↦ by
    rw [← hcard]; exact FiniteField.pow_card x
  have hfrob_mod : ∀ (x : F) (k : ℕ), x ^ (2 ^ k) = x ^ (2 ^ (k % m)) := fun x k ↦ by
    have hk : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hk, pow_add, pow_mul, pow_mul]
    have hpow_q : ∀ q : ℕ, x ^ ((2 ^ m) ^ q) = x := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [pow_succ, pow_mul, ih, hfrob_m]
    rw [hpow_q]
  have hfrob_eFin : ∀ (x : F) (a r : Fin m),
      (x ^ (2 ^ a.val)) ^ (2 ^ r.val) = x ^ (2 ^ (eFin.symm (eFin a + eFin r)).val) :=
    fun x a r ↦ by
    rw [← pow_mul, ← pow_add, hfrob_mod]
    congr 2
    have h1 : ∀ z : ZMod m, (eFin.symm z).val = z.val := fun z ↦ by
      cases m with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ _ => rfl
    have h2 : ∀ k : Fin m, eFin k = (k.val : ZMod m) := fun k ↦ by
      cases m with
      | zero => exact absurd rfl (NeZero.ne 0)
      | succ _ =>
        have hv : (eFin k).val = k.val := by
          have := h1 (eFin k); rwa [eFin.symm_apply_apply] at this
        rw [← hv, ZMod.natCast_zmod_val]
    rw [h1, h2 a, h2 r, ← Nat.cast_add, ZMod.val_natCast]
  let v : ZMod m → F := fun r ↦ c ^ (2 ^ (eFin.symm r).val)
  let coeff : Finset (Fin m) → F := fun A ↦
    if 1 ≤ A.card ∧ A.card < B.card then
      ∑ r : ZMod m, if A.image eFin ⊆ B.image (· + r) then v r else 0
    else 0
  have hcoeff_eval : ∀ y : F,
      (∑ A : Finset (Fin m), coeff A * ∏ b ∈ A, y ^ (2 ^ b.val)) = 0 := by
    intro y
    have htr := htr_zero y
    rw [htrace_eq] at htr
    rw [← htr]
    have hbin : (y + 1) ^ s + y ^ s + 1 =
        ∑ A ∈ ((bitSupport m s).powerset.erase ∅).erase (bitSupport m s),
          ∏ b ∈ A, y ^ (2 ^ b.val) := by
      rw [add_one_pow_eq_sum_powerset_bitSupport hs_lt y]
      have hne_full : bitSupport m s ≠ ∅ := fun hemp ↦ by
        have := congrArg Finset.card hemp
        rw [card_bitSupport_eq_popcount hs_lt] at this; simp at this; omega
      have hmem_empty : ∅ ∈ (bitSupport m s).powerset := Finset.empty_mem_powerset _
      have hmem_full' : bitSupport m s ∈ (bitSupport m s).powerset.erase ∅ :=
        Finset.mem_erase.mpr ⟨hne_full, Finset.mem_powerset_self _⟩
      rw [← Finset.add_sum_erase _ _ hmem_empty, ← Finset.add_sum_erase _ _ hmem_full']
      have hprod_full : ∏ b ∈ bitSupport m s, y ^ (2 ^ b.val) = y ^ s := by
        rw [Finset.prod_pow_eq_pow_sum, sum_two_pow_bitSupport hs_lt]
      simp only [Finset.prod_empty, hprod_full]
      rw [show ∀ p q : F, (1 + (p + q)) + p + 1 = q + (p + p) + (1 + 1) from fun _ _ ↦ by ring,
        CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    have hexp :
        (∑ r : Fin m, (c * ((y + 1) ^ s + y ^ s + 1)) ^ (2 ^ r.val)) =
          ∑ r : ZMod m, ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).filter
              (fun A ↦ 1 ≤ A.card ∧ A.card < B.card ∧ A.image eFin ⊆ B.image (· + r)),
            v r * ∏ b ∈ A, y ^ (2 ^ b.val) := by
      rw [← Equiv.sum_comp eFin.symm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, hbin, sum_pow_two_pow_char_two, Finset.mul_sum]
      let shift : Fin m ≃ Fin m :=
        { toFun := fun b ↦ eFin.symm (eFin b + r)
          invFun := fun b ↦ eFin.symm (eFin b - r)
          left_inv := fun b ↦ by simp
          right_inv := fun b ↦ by simp }
      refine Finset.sum_bij (fun A _ ↦ A.image shift) ?_ ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset] at hA
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ shift.injective]
          exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hA.2.1)
        · rw [Finset.card_image_of_injective _ shift.injective, hB_card,
            ← card_bitSupport_eq_popcount hs_lt]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA.2.2, hA.1⟩)
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
          exact Finset.mem_image.mpr ⟨eFin a, Finset.mem_image_of_mem eFin (hA.2.2 ha),
            by simp [shift]⟩
      · intro A₁ _ A₂ _ heq
        ext a
        simpa [Finset.mem_image, shift.injective.eq_iff] using Finset.ext_iff.mp heq (shift a)
      · intro A' hA'
        rw [Finset.mem_filter] at hA'
        refine ⟨A'.image shift.symm, ?_, ?_⟩
        · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_powerset]
          have hsub : A'.image shift.symm ⊆ bitSupport m s := fun a ha ↦ by
            rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
            rcases Finset.mem_image.mp (hA'.2.2.2 (Finset.mem_image_of_mem eFin hb)) with
              ⟨x, hxB, hxr⟩
            rcases Finset.mem_image.mp hxB with ⟨a', ha', rfl⟩
            have ha_eq : shift.symm b = a' := eFin.injective (by
              simp only [shift, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
              rw [← hxr, add_sub_cancel_right])
            exact ha_eq ▸ ha'
          have hcard_sh : (A'.image shift.symm).card = A'.card :=
            Finset.card_image_of_injective _ shift.symm.injective
          have hcard_bs : (bitSupport m s).card = B.card := by
            rw [card_bitSupport_eq_popcount hs_lt, hB_card]
          refine ⟨fun heq ↦ ?_, fun hemp ↦ ?_, hsub⟩
          · have h1 := congrArg Finset.card heq; rw [hcard_sh, hcard_bs] at h1
            have := hA'.2.2.1; omega
          · have h1 := congrArg Finset.card hemp; rw [hcard_sh, Finset.card_empty] at h1
            have := hA'.2.1; omega
        · ext b
          simp only [Finset.mem_image]
          exact ⟨by rintro ⟨a, ⟨d, hd, rfl⟩, rfl⟩; simpa [shift] using hd,
            fun hb ↦ ⟨shift.symm b, ⟨b, hb, rfl⟩, shift.apply_symm_apply b⟩⟩
      · intro A _
        congr 1
        rw [← Finset.prod_pow, Finset.prod_image (fun _ _ _ _ h ↦ shift.injective h)]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [hfrob_eFin y b (eFin.symm r), eFin.apply_symm_apply]
        rfl
    rw [hexp]
    symm
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [coeff]
    split_ifs with hcardA
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1.2.2 h2
      · exact absurd ⟨hcardA.1, hcardA.2, h2⟩ h1
      · simp
    · rw [zero_mul]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h1
      · exact absurd ⟨h1.1, h1.2.1⟩ hcardA
      · rfl
  have hcoeff_univ : coeff Finset.univ = 0 := by
    have hnot : ¬ (1 ≤ (Finset.univ : Finset (Fin m)).card ∧
        (Finset.univ : Finset (Fin m)).card < B.card) := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    change (if 1 ≤ (Finset.univ : Finset (Fin m)).card ∧
        (Finset.univ : Finset (Fin m)).card < B.card then _ else 0) = 0
    simp only [hnot, ↓reduceIte]
  have hcoeff_zero := eq_zero_of_sum_pow_bitSum_eq_zero hcard hcoeff_univ hcoeff_eval
  have hvan : ∀ A : Finset (ZMod m), 1 ≤ A.card → A.card < B.card →
      (∑ r : ZMod m, if A ⊆ B.image (· + r) then v r else 0) = 0 := by
    intro A hA1 hAB
    let A' : Finset (Fin m) := A.image eFin.symm
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A eFin.symm.injective
    have hA'_im : A'.image eFin = A := by
      ext x; simp only [A', Finset.mem_image]
      exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ (by simpa using h) ▸ hy,
        fun hx ↦ ⟨eFin.symm x, ⟨x, hx, rfl⟩, eFin.apply_symm_apply x⟩⟩
    have h0 := hcoeff_zero A'
    simpa only [coeff, hA'_card, hA1, hAB, and_self, ↓reduceIte, hA'_im] using h0
  have hSB0 := sum_eq_zero_of_subset_zmod_cyclic (by omega : 3 ≤ B.card) hvan
  rcases hnonzero with ⟨x₀, hx₀⟩
  apply hx₀
  have hy_eq : Algebra.trace (ZMod 2) F (δ * x₀ ^ s) =
      Algebra.trace (ZMod 2) F (c * (α⁻¹ * x₀) ^ s) := by
    congr 1; rw [mul_pow, inv_pow]; dsimp only [c]; field_simp [hα]
  rw [hy_eq]
  apply (algebraMap (ZMod 2) F).injective
  rw [map_zero, htrace_eq]
  set y₀ := α⁻¹ * x₀
  rw [← Equiv.sum_comp eFin.symm]
  have hterm : ∀ r : ZMod m, (c * y₀ ^ s) ^ (2 ^ (eFin.symm r).val) =
      v r * ∏ b ∈ B.image (· + r), y₀ ^ (2 ^ (eFin.symm b).val) := fun r ↦ by
    rw [mul_pow, ← sum_two_pow_bitSupport hs_lt, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← Finset.prod_pow, Finset.prod_image (fun _ _ _ _ h ↦ add_right_cancel h),
      Finset.prod_image (fun _ _ _ _ h ↦ eFin.injective h)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hfrob_eFin y₀ b (eFin.symm r), eFin.apply_symm_apply]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : ZMod m ↦ B.image (· + r))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  have hconst_prod :
      (∑ i ∈ Finset.univ.filter (fun r : ZMod m ↦ B.image (· + r) = T),
          v i * ∏ b ∈ B.image (· + i), y₀ ^ (2 ^ (eFin.symm b).val)) =
        (∑ i ∈ Finset.univ.filter (fun r : ZMod m ↦ B.image (· + r) = T), v i) *
          ∏ b ∈ T, y₀ ^ (2 ^ (eFin.symm b).val) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hconst_prod]
  by_cases hT : (Finset.univ.filter fun r : ZMod m ↦ B.image (· + r) = T).Nonempty
  · rcases hT with ⟨r₀, hr₀⟩
    have hr₀_eq : B.image (· + r₀) = T := (Finset.mem_filter.mp hr₀).2
    have hsum_shift :
        (∑ r ∈ Finset.univ.filter (fun r : ZMod m ↦ B.image (· + r) = T), v r) =
          (∑ t : ZMod m, if B ⊆ B.image (· + t) then v t else 0) ^ (2 ^ (eFin.symm r₀).val) := by
      rw [← Finset.sum_filter, sum_pow_two_pow_char_two]
      refine Finset.sum_bij (fun r _ ↦ r - r₀) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have him : B.image (· + (r - r₀)) = (B.image (· + r)).image (· + (-r₀)) := by
          ext x; simp only [Finset.mem_image]
          exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a + r, ⟨a, ha, rfl⟩, by abel⟩,
            by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by abel⟩⟩
        have h1 : B.image (· + (r - r₀)) = B := by
          rw [him, hr.2, ← hr₀_eq]
          ext x; simp only [Finset.mem_image]
          exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [show a + r₀ + -r₀ = a by abel],
            fun hx ↦ ⟨x + r₀, ⟨x, hx, rfl⟩, by abel⟩⟩
        rw [h1]
      · exact fun _ _ _ _ h ↦ sub_left_injective h
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨t + r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right t r₀⟩
        have hBt : B.image (· + t) = B := (Finset.eq_of_subset_of_card_le ht.2
          (le_of_eq (Finset.card_image_of_injective B (add_left_injective t)))).symm
        have him : B.image (· + (t + r₀)) = (B.image (· + t)).image (· + r₀) := by
          ext x; simp only [Finset.mem_image]
          exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a + t, ⟨a, ha, rfl⟩, by abel⟩,
            by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by abel⟩⟩
        rw [him, hBt, hr₀_eq]
      · intro r _
        dsimp only [v]
        have h1 := hfrob_eFin c (eFin.symm (r - r₀)) (eFin.symm r₀)
        rw [eFin.apply_symm_apply, eFin.apply_symm_apply, sub_add_cancel] at h1
        exact h1.symm
    rw [hsum_shift, hSB0, zero_pow (Nat.two_pow_pos _).ne', zero_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.sum_empty, zero_mul]

end PopcountGeThree

/-! ### 2. Quadratic Monomial Linear-Structure Classification (Charpin–Kyureghyan) -/

section QuadraticLinearStructure

private lemma two_pow_mul_quad_mul_sub {m i j : ℕ} (hjm : j < m) :
    2 ^ j * (2 ^ i + 1) * 2 ^ (m - j) = 2 ^ m * (2 ^ i + 1) := by
  calc 2 ^ j * (2 ^ i + 1) * 2 ^ (m - j)
      = (2 ^ j * 2 ^ (m - j)) * (2 ^ i + 1) := by ring
    _ = 2 ^ (j + (m - j)) * (2 ^ i + 1) := by rw [pow_add]
    _ = 2 ^ m * (2 ^ i + 1) := by rw [Nat.add_sub_cancel' hjm.le]

private lemma trace_sq_zmod2 {m : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfinrank : Module.finrank (ZMod 2) F = m := finrank_zmod2_of_card_eq_two_pow hcard
  apply (algebraMap (ZMod 2) F).injective
  rw [FiniteField.algebraMap_trace_eq_sum_pow, FiniteField.algebraMap_trace_eq_sum_pow,
    hfinrank, Nat.card_eq_fintype_card, ZMod.card]
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · have hfrob_m : x ^ (2 ^ m) = x := by rw [← hcard]; exact FiniteField.pow_card x
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hmpos).symm
    have hsplit_lhs :
        (∑ i ∈ Finset.range m, (x ^ 2) ^ (2 ^ i)) =
          (∑ i ∈ Finset.range (m - 1), x ^ (2 ^ (i + 1))) + x ^ (2 ^ m) := by
      conv_lhs => rw [hm1, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm 2, ← pow_succ]
      · rw [← pow_mul, mul_comm 2, ← pow_succ, ← hm1]
    have hsplit_rhs :
        (∑ i ∈ Finset.range m, x ^ (2 ^ i)) =
          x + ∑ i ∈ Finset.range (m - 1), x ^ (2 ^ (i + 1)) := by
      conv_lhs => rw [hm1, Finset.sum_range_succ']
      rw [pow_zero, pow_one, add_comm]
    rw [hsplit_lhs, hsplit_rhs, hfrob_m, add_comm]

private lemma trace_pow_two_pow_zmod2 {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) (k : ℕ) (x : F) :
    Algebra.trace (ZMod 2) F (x ^ (2 ^ k)) = Algebra.trace (ZMod 2) F x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_sq_zmod2 hcard, ih]

private lemma trace_quad_shift_zmod2 {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hjm : j < m)
    (δ z : F) :
    Algebra.trace (ZMod 2) F (δ * z ^ (2 ^ j * (2 ^ i + 1))) =
      Algebra.trace (ZMod 2) F (δ ^ (2 ^ (m - j)) * z ^ (2 ^ i + 1)) := by
  rw [← trace_pow_two_pow_zmod2 hcard (m - j), mul_pow, ← pow_mul,
    two_pow_mul_quad_mul_sub hjm, pow_mul, show z ^ (2 ^ m) = z by
      rw [← hcard]; exact FiniteField.pow_card z]

private lemma trace_quad_linearStructure_iff_eq {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m)
    {i j : ℕ} (hjm : j < m) (δ α : F) :
    (∃ d : ZMod 2, ∀ x : F,
        Algebra.trace (ZMod 2) F (δ * (x + α) ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) = d) ↔
      δ ^ (2 ^ (m - j)) * α + (δ ^ (2 ^ (m - j))) ^ (2 ^ i) * α ^ (2 ^ (2 * i)) = 0 := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  simp_rw [trace_quad_shift_zmod2 hcard hjm]
  set δ' : F := δ ^ (2 ^ (m - j))
  have hlin_id : ∀ x : F,
      Algebra.trace (ZMod 2) F (δ' * (x + α) ^ (2 ^ i + 1)) +
        Algebra.trace (ZMod 2) F (δ' * x ^ (2 ^ i + 1)) =
      Algebra.trace (ZMod 2) F (δ' * α ^ (2 ^ i + 1)) +
        Algebra.trace (ZMod 2) F
          ((δ' * α + δ' ^ (2 ^ i) * α ^ (2 ^ (2 * i))) * x ^ (2 ^ i)) := by
    intro x
    have hexp : (x + α) ^ (2 ^ i + 1) =
        x ^ (2 ^ i + 1) + α ^ (2 ^ i + 1) + x ^ (2 ^ i) * α + x * α ^ (2 ^ i) := by
      rw [pow_succ, add_pow_char_pow x α 2 i]; ring
    rw [hexp, ← map_add]
    have hsum :
        δ' * (x ^ (2 ^ i + 1) + α ^ (2 ^ i + 1) + x ^ (2 ^ i) * α + x * α ^ (2 ^ i)) +
            δ' * x ^ (2 ^ i + 1) =
          δ' * α ^ (2 ^ i + 1) + δ' * (x ^ (2 ^ i) * α) + δ' * (x * α ^ (2 ^ i)) := by
      rw [show δ' * (x ^ (2 ^ i + 1) + α ^ (2 ^ i + 1) + x ^ (2 ^ i) * α + x * α ^ (2 ^ i)) +
          δ' * x ^ (2 ^ i + 1) = (δ' * x ^ (2 ^ i + 1) + δ' * x ^ (2 ^ i + 1)) +
          (δ' * α ^ (2 ^ i + 1) + δ' * (x ^ (2 ^ i) * α) + δ' * (x * α ^ (2 ^ i))) by ring,
        CharTwo.add_self_eq_zero, zero_add]
    rw [hsum, map_add, map_add]
    have hterm2 :
        Algebra.trace (ZMod 2) F (δ' * (x * α ^ (2 ^ i))) =
          Algebra.trace (ZMod 2) F (δ' ^ (2 ^ i) * α ^ (2 ^ (2 * i)) * x ^ (2 ^ i)) := by
      rw [← trace_pow_two_pow_zmod2 hcard i (δ' * (x * α ^ (2 ^ i)))]
      congr 1
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_add, two_mul]
      ring
    rw [hterm2, add_assoc, ← map_add]
    congr 2
    ring
  simp_rw [hlin_id]
  have hsurj_frob : Function.Surjective (fun x : F ↦ x ^ (2 ^ i)) :=
    Finite.injective_iff_surjective.mp fun x y hxy ↦ by
      have hsub : (x - y) ^ (2 ^ i) = 0 := by
        rw [sub_eq_add_neg, add_pow_char_pow _ _ 2 i, CharTwo.neg_eq, hxy,
          CharTwo.add_self_eq_zero]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  constructor
  · rintro ⟨d, hd⟩
    have hd0 : d = Algebra.trace (ZMod 2) F (δ' * α ^ (2 ^ i + 1)) := by
      have h0 := hd 0
      rw [zero_pow (Nat.two_pow_pos i).ne', mul_zero, map_zero, add_zero] at h0
      exact h0.symm
    have htr0 : ∀ y : F,
        Algebra.trace (ZMod 2) F ((δ' * α + δ' ^ (2 ^ i) * α ^ (2 ^ (2 * i))) * y) = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj_frob y
      have h1 := hd x
      rw [hd0] at h1
      have h2 := congrArg (Algebra.trace (ZMod 2) F (δ' * α ^ (2 ^ i + 1)) + ·) h1
      rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h2
    exact (traceForm_nondegenerate (ZMod 2) F).1
      (δ' * α + δ' ^ (2 ^ i) * α ^ (2 ^ (2 * i))) fun y ↦ by
        rw [Algebra.traceForm_apply]; exact htr0 y
  · intro heq
    refine ⟨Algebra.trace (ZMod 2) F (δ' * α ^ (2 ^ i + 1)), fun x ↦ ?_⟩
    rw [heq, zero_mul, map_zero, add_zero]

private lemma trace_eq_zero_of_pow_two_pow_eq {m i : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) (hi : 2 * i = m)
    {z : F} (hz_fix : z ^ (2 ^ i) = z) :
    Algebra.trace (ZMod 2) F z = 0 := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  apply (algebraMap (ZMod 2) F).injective
  rw [map_zero, FiniteField.algebraMap_trace_eq_sum_pow, finrank_zmod2_of_card_eq_two_pow hcard,
    Nat.card_eq_fintype_card, ZMod.card, ← hi, two_mul, Finset.sum_range_add]
  have hshift :
      (∑ k ∈ Finset.range i, z ^ (2 ^ (i + k))) = ∑ k ∈ Finset.range i, z ^ (2 ^ k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, pow_mul, hz_fix]
  rw [hshift, CharTwo.add_self_eq_zero]

/-- Half-exponent obstruction for quadratic trace monomials (Charpin and Kyureghyan 2010): for
$s = 2^j (2^i + 1)$ with $2i = m$ and $j < m$, any nonzero trace monomial
$x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ over a finite field $F$ of cardinality $2^m$
has no nonzero linear structures. -/
theorem trace_monomial_quad_half_no_nonzero_linearStructure {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hi : 2 * i = m) (hjm : j < m)
    {δ : F} (hnonzero : ∃ x : F, Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) ≠ 0)
    {α : F} (hα : α ≠ 0) :
    ¬ ∃ d : ZMod 2, ∀ x : F,
      Algebra.trace (ZMod 2) F (δ * (x + α) ^ (2 ^ j * (2 ^ i + 1))) +
        Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) = d := by
  rw [trace_quad_linearStructure_iff_eq hcard hjm]
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfrob_m : ∀ z : F, z ^ (2 ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
  set δ' : F := δ ^ (2 ^ (m - j))
  intro heq
  rw [hi, hfrob_m] at heq
  have h0 : δ' + δ' ^ (2 ^ i) = 0 :=
    (mul_eq_zero.mp (by linear_combination heq : (δ' + δ' ^ (2 ^ i)) * α = 0)).resolve_right hα
  have hδ'_fix : δ' ^ (2 ^ i) = δ' := by
    have h1 := congrArg (· + δ') h0
    rwa [zero_add, add_comm δ' (δ' ^ (2 ^ i)), add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
  rcases hnonzero with ⟨x₀, hx₀⟩
  apply hx₀
  rw [trace_quad_shift_zmod2 hcard hjm]
  refine trace_eq_zero_of_pow_two_pow_eq hcard hi ?_
  rw [mul_pow, hδ'_fix, ← pow_mul,
    show (2 ^ i + 1) * 2 ^ i = 2 ^ m + 2 ^ i by rw [add_mul, one_mul, ← pow_add, ← two_mul, hi],
    pow_add, hfrob_m, mul_comm x₀, ← pow_succ]

/-- Algebraic root criterion for nonzero linear structures of quadratic trace monomials
(Charpin and Kyureghyan 2010): for $s = 2^j (2^i + 1)$ with $j < m$ and $\delta, \alpha \ne 0$,
$\alpha$ is a linear structure of $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ if and
only if $(\delta^{2^{m-j}} \alpha^{2^i + 1})^{2^i - 1} + 1 = 0$. -/
theorem trace_monomial_quad_linearStructure_iff_pow_eq_one {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hjm : j < m)
    {δ : F} (hδ : δ ≠ 0) {α : F} (hα : α ≠ 0) :
    (∃ d : ZMod 2, ∀ x : F,
        Algebra.trace (ZMod 2) F (δ * (x + α) ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) = d) ↔
      (δ ^ (2 ^ (m - j)) * α ^ (2 ^ i + 1)) ^ (2 ^ i - 1) + 1 = 0 := by
  rw [trace_quad_linearStructure_iff_eq hcard hjm]
  set δ' : F := δ ^ (2 ^ (m - j))
  have hδ' : δ' ≠ 0 := pow_ne_zero _ hδ
  have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hfac :
      δ' * α + δ' ^ (2 ^ i) * α ^ (2 ^ (2 * i)) =
        (δ' * α) * ((δ' * α ^ (2 ^ i + 1)) ^ (2 ^ i - 1) + 1) := by
    rw [mul_add, mul_one, mul_pow, ← pow_mul α,
      show δ' * α * (δ' ^ (2 ^ i - 1) * α ^ ((2 ^ i + 1) * (2 ^ i - 1))) =
        (δ' * δ' ^ (2 ^ i - 1)) * (α * α ^ ((2 ^ i + 1) * (2 ^ i - 1))) by ring,
      ← pow_succ', Nat.sub_add_cancel h2i_pos, ← pow_succ']
    have hexp : (2 ^ i + 1) * (2 ^ i - 1) + 1 = 2 ^ (2 * i) := by
      rw [two_mul, pow_add]; zify [h2i_pos]; ring
    rw [hexp, add_comm]
  rw [hfac, mul_eq_zero]
  simp [hδ', hα]

/-- Non-power obstruction for quadratic trace monomials (Charpin and Kyureghyan 2010): if
$s = 2^j (2^i + 1)$ with $1 \le i$, $j < m$, and $\delta \ne 0$ is not a $(2^i + 1)$-th power in
$F$, then $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^s)$ has no nonzero linear structures. -/
theorem trace_monomial_quad_linearSpace_eq_zero_of_not_pow {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hi0 : 1 ≤ i) (hjm : j < m)
    {δ : F} (hδ : δ ≠ 0) (hnotpow : ¬ ∃ β : F, δ = β ^ (2 ^ i + 1)) {α : F} (hα : α ≠ 0) :
    ¬ ∃ d : ZMod 2, ∀ x : F,
      Algebra.trace (ZMod 2) F (δ * (x + α) ^ (2 ^ j * (2 ^ i + 1))) +
        Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j * (2 ^ i + 1))) = d := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfrob_m : ∀ z : F, z ^ (2 ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
  rw [trace_monomial_quad_linearStructure_iff_pow_eq_one hcard hjm hδ hα]
  intro h0
  set δ' : F := δ ^ (2 ^ (m - j))
  set u : F := δ' * α ^ (2 ^ i + 1)
  have hu_pow : u ^ (2 ^ i - 1) = 1 := by
    have h1 := congrArg (· + 1) h0
    rwa [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
  have h2i : 2 ≤ 2 ^ i := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hi0
  have hcop : Nat.Coprime (2 ^ i + 1) (2 ^ i - 1) := by
    rw [show 2 ^ i + 1 = 2 + (2 ^ i - 1) by omega, Nat.coprime_add_self_left]
    have heven : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hu_is_pow : ∃ w : F, u = w ^ (2 ^ i + 1) := by
    by_cases h1 : 2 ^ i - 1 = 1
    · rw [h1, pow_one] at hu_pow
      exact ⟨1, by rw [hu_pow, one_pow]⟩
    · have : Fact (1 < 2 ^ i - 1) := ⟨by omega⟩
      let k := ((2 ^ i + 1 : ZMod (2 ^ i - 1))⁻¹).val
      have hmod : k * (2 ^ i + 1) % (2 ^ i - 1) = 1 := by
        have hunit : IsUnit ((2 ^ i + 1 : ℕ) : ZMod (2 ^ i - 1)) :=
          (ZMod.isUnit_iff_coprime _ _).mpr hcop
        have hmul : ((k : ℕ) : ZMod (2 ^ i - 1)) * ((2 ^ i + 1 : ℕ) : ZMod (2 ^ i - 1)) = 1 := by
          dsimp only [k]
          have hcast : ((2 ^ i + 1 : ℕ) : ZMod (2 ^ i - 1)) = (2 ^ i + 1 : ZMod (2 ^ i - 1)) := by
            push_cast; rfl
          rw [ZMod.natCast_zmod_val, ← hcast]
          exact ZMod.inv_mul_of_unit _ hunit
        have hval := congrArg ZMod.val hmul
        rwa [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_one] at hval
      refine ⟨u ^ k, ?_⟩
      rw [← pow_mul]
      have hdiv := Nat.div_add_mod (k * (2 ^ i + 1)) (2 ^ i - 1)
      rw [hmod] at hdiv
      conv_rhs => rw [← hdiv, pow_add, pow_mul, hu_pow, one_pow, one_mul, pow_one]
  rcases hu_is_pow with ⟨w, hw⟩
  apply hnotpow
  refine ⟨(w * α⁻¹) ^ (2 ^ j), ?_⟩
  rw [← pow_mul, mul_comm (2 ^ j), pow_mul, mul_pow, inv_pow, ← hw]
  dsimp only [u, δ']
  rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hα), mul_one, ← pow_mul, ← pow_add,
    Nat.sub_add_cancel hjm.le, hfrob_m]

private lemma gcd_two_pow_sub_one_step {a b : ℕ} (hba : b ≤ a) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = Nat.gcd (2 ^ (a - b) - 1) (2 ^ b - 1) := by
  have h1 : 1 ≤ 2 ^ (a - b) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h3 : 2 ^ (a - b) * 2 ^ b = 2 ^ a := by rw [← pow_add, Nat.sub_add_cancel hba]
  have h4 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hsub : 2 ^ a - 1 = (2 ^ (a - b) - 1) * 2 ^ b + (2 ^ b - 1) := by
    zify [h1, h2, h4]
    have h3z : ((2 : ℤ) ^ (a - b)) * ((2 : ℤ) ^ b) = (2 : ℤ) ^ a := by exact_mod_cast h3
    linarith
  rw [hsub, Nat.gcd_add_self_left]
  have hcop2 : Nat.Coprime (2 ^ b) (2 ^ b - 1) := by
    rw [(Nat.sub_add_cancel h2).symm]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.gcd_mul_right_cancel (2 ^ (a - b) - 1) hcop2

private lemma gcd_two_pow_sub_one (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ Nat.gcd a b - 1 := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | _ _ ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hb : b = 0
      · subst hb; simp
      · rcases le_or_gt b a with hba | hab
        · rw [gcd_two_pow_sub_one_step hba, ih (a - b + b) (by omega) (a - b) b rfl,
            Nat.gcd_sub_self_left hba]
        · rw [Nat.gcd_comm, Nat.gcd_comm a b, gcd_two_pow_sub_one_step hab.le,
            ih (b - a + a) (by omega) (b - a) a rfl, Nat.gcd_sub_self_left hab.le]

/-- Power-coset linear-space formula for quadratic trace monomials (Charpin and Kyureghyan 2010):
when $\delta = \beta^{2^j (2^i + 1)}$ with $\beta \ne 0$ and $j < m$, an element $\alpha \in F$
is a linear structure of $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^{2^j (2^i + 1)})$ if
and only if $(\beta \alpha)^{2^{\gcd(m, 2i)}} = \beta \alpha$. -/
theorem trace_monomial_quad_linearSpace_eq_mul_subfield {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) {i j : ℕ} (hjm : j < m)
    {β : F} (hβ : β ≠ 0) (α : F) :
    (∃ d : ZMod 2, ∀ x : F,
        Algebra.trace (ZMod 2) F (β ^ (2 ^ j * (2 ^ i + 1)) * (x + α) ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F (β ^ (2 ^ j * (2 ^ i + 1)) * x ^ (2 ^ j * (2 ^ i + 1))) = d) ↔
      (β * α) ^ (2 ^ Nat.gcd m (2 * i)) = β * α := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hfrob_m : ∀ z : F, z ^ (2 ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
  rw [trace_quad_linearStructure_iff_eq hcard hjm]
  have hδ'_eq : (β ^ (2 ^ j * (2 ^ i + 1))) ^ (2 ^ (m - j)) = β ^ (2 ^ i + 1) := by
    rw [← pow_mul, two_pow_mul_quad_mul_sub hjm, pow_mul, hfrob_m]
  rw [hδ'_eq]
  have hfac :
      β ^ (2 ^ i + 1) * α + (β ^ (2 ^ i + 1)) ^ (2 ^ i) * α ^ (2 ^ (2 * i)) =
        β ^ (2 ^ i) * (β * α + (β * α) ^ (2 ^ (2 * i))) := by
    rw [mul_add, mul_pow, ← pow_mul, show β ^ (2 ^ i) * (β * α) = β ^ (2 ^ i + 1) * α by
      rw [pow_succ]; ring]
    congr 1
    rw [← mul_assoc, ← pow_add, show 2 ^ i + 2 ^ (2 * i) = (2 ^ i + 1) * 2 ^ i by
      rw [add_mul, one_mul, ← pow_add, ← two_mul, add_comm]]
  rw [hfac, mul_eq_zero]
  simp only [pow_ne_zero _ hβ, false_or]
  set z : F := β * α
  have hz_add : z + z ^ (2 ^ (2 * i)) = 0 ↔ z ^ (2 ^ (2 * i)) = z :=
    ⟨fun h ↦ by
      have h1 := congrArg (· + z) h
      rwa [zero_add, add_comm z (z ^ (2 ^ (2 * i))), add_assoc, CharTwo.add_self_eq_zero,
        add_zero] at h1,
      fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩
  rw [hz_add]
  by_cases hz0 : z = 0
  · rw [hz0, zero_pow (Nat.two_pow_pos _).ne', zero_pow (Nat.two_pow_pos _).ne']
  · have hpow_eq_iff : ∀ k : ℕ, z ^ (2 ^ k) = z ↔ orderOf z ∣ 2 ^ k - 1 := fun k ↦ by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      exact ⟨fun hk ↦ mul_right_cancel₀ hz0
          (by rw [← pow_succ, Nat.sub_add_cancel hpos, hk, one_mul]),
        fun hk ↦ by rw [← Nat.sub_add_cancel hpos, pow_succ, hk, one_mul]⟩
    rw [hpow_eq_iff (2 * i), hpow_eq_iff (Nat.gcd m (2 * i))]
    have hord_m : orderOf z ∣ 2 ^ m - 1 := (hpow_eq_iff m).mp (hfrob_m z)
    rw [← gcd_two_pow_sub_one m (2 * i)]
    exact ⟨fun h2i ↦ Nat.dvd_gcd hord_m h2i, fun hg ↦ hg.trans (Nat.gcd_dvd_right _ _)⟩

end QuadraticLinearStructure

/-! ### 3. Weight-One Additivity, Half-Degree Vanishing, and Odd-Degree Sharpness Witnesses -/

section SharpnessWitnesses

/-- Weight-one Frobenius monomials $x \mapsto \mathrm{Tr}_{F/\mathbb{F}_2}(\delta x^{2^j})$ are
additive in characteristic $2$, so every $\alpha \in F$ is a linear structure with constant
directional derivative $\mathrm{Tr}_{F/\mathbb{F}_2}(\delta \alpha^{2^j})$. -/
theorem trace_monomial_two_pow_all_linearStructure {F : Type*} [Field F]
    [Algebra (ZMod 2) F] (j : ℕ) (δ α x : F) :
    Algebra.trace (ZMod 2) F (δ * (x + α) ^ (2 ^ j)) +
      Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j)) =
      Algebra.trace (ZMod 2) F (δ * α ^ (2 ^ j)) := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  rw [add_pow_char_pow x α 2 j, mul_add, map_add,
    add_comm (Algebra.trace (ZMod 2) F (δ * x ^ (2 ^ j))), add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- In the half-degree case $2i = m$ with $j < m$, any $(2^i + 1)$-th power coefficient
$\delta = \beta^{2^j(2^i + 1)}$ yields an identically zero trace monomial on $F$, explaining why
`BooleanFunction.trace_monomial_quad_linearSpace_eq_mul_subfield` is compatible with
`BooleanFunction.trace_monomial_quad_half_no_nonzero_linearStructure`. -/
theorem trace_monomial_quad_half_pow_eq_zero {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hcard : Fintype.card F = 2 ^ m) {i j : ℕ}
    (hi : 2 * i = m) (hjm : j < m) (β x : F) :
    Algebra.trace (ZMod 2) F (β ^ (2 ^ j * (2 ^ i + 1)) * x ^ (2 ^ j * (2 ^ i + 1))) = 0 := by
  have hfrob_m : ∀ z : F, z ^ (2 ^ m) = z := fun z ↦ by rw [← hcard]; exact FiniteField.pow_card z
  rw [trace_quad_shift_zmod2 hcard hjm, ← pow_mul, two_pow_mul_quad_mul_sub hjm, pow_mul,
    hfrob_m, ← mul_pow]
  refine trace_eq_zero_of_pow_two_pow_eq hcard hi ?_
  rw [← pow_mul,
    show (2 ^ i + 1) * 2 ^ i = 2 ^ m + 2 ^ i by rw [add_mul, one_mul, ← pow_add, ← two_mul, hi],
    pow_add, hfrob_m, mul_comm (β * x), ← pow_succ]

/-- Over odd-degree extensions $m$ ($|F| = 2^m$), for any $j < m$, any $i \in \mathbb{N}$, and
any $\beta \ne 0$, the quadratic trace monomial with $\delta = \beta^{2^j(2^i + 1)}$ evaluates to
$1 \ne 0$ at $x = \beta^{-1}$ and admits $\alpha = \beta^{-1} \ne 0$ as a nonzero linear
structure, witnessing sharpness of `3 ≤ s.popcount` and $2i = m$. -/
theorem trace_monomial_quad_exists_nonzero_linearStructure_of_odd {m : ℕ} {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ m) (hodd : Odd m) {i j : ℕ} (hjm : j < m)
    {β : F} (hβ : β ≠ 0) :
    Algebra.trace (ZMod 2) F
        (β ^ (2 ^ j * (2 ^ i + 1)) * (β⁻¹) ^ (2 ^ j * (2 ^ i + 1))) = 1 ∧
      β⁻¹ ≠ 0 ∧
      ∃ d : ZMod 2, ∀ x : F,
        Algebra.trace (ZMod 2) F
            (β ^ (2 ^ j * (2 ^ i + 1)) * (x + β⁻¹) ^ (2 ^ j * (2 ^ i + 1))) +
          Algebra.trace (ZMod 2) F
            (β ^ (2 ^ j * (2 ^ i + 1)) * x ^ (2 ^ j * (2 ^ i + 1))) = d := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  refine ⟨?_, inv_ne_zero hβ, ?_⟩
  · rw [← mul_pow, mul_inv_cancel₀ hβ, one_pow]
    apply (algebraMap (ZMod 2) F).injective
    rw [FiniteField.algebraMap_trace_eq_sum_pow, (algebraMap (ZMod 2) F).map_one,
      finrank_zmod2_of_card_eq_two_pow hcard]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rcases hodd with ⟨q, rfl⟩
    rw [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul, zero_add, Nat.cast_one]
  · rw [trace_monomial_quad_linearSpace_eq_mul_subfield hcard hjm hβ β⁻¹,
      mul_inv_cancel₀ hβ, one_pow]

end SharpnessWitnesses

end BooleanFunction
