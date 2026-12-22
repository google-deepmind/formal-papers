module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import TauCeti.RingTheory.Ideal.Primitive

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Ideal.Int

/-!
# Noncommutative `m`-Systems and the Baer–McCoy Prime Radical

This module develops noncommutative `m`-systems (`Ring.IsMSystem`) and the Baer–McCoy prime radical
(`TwoSidedIdeal.primeRadical`) of two-sided ideals, building on
`PaperLib.RingTheory.TwoSidedIdeal.Prime` and `TauCeti.RingTheory.Ideal.Primitive`:

- `Ring.IsMSystem` over `[Mul R]`, multiplicative submonoid (`Submonoid.isMSystem`) and
  prime-complement (`isPrime_iff_isMSystem_compl`) characterizations over unital rings.
- `TwoSidedIdeal.primeRadical` over `[NonUnitalRing R]`, semiprimality, and radical identities for
  ideal products and binary intersections.
- The Krull–McCoy separation lemma (`exists_isPrime_le_and_disjoint_of_isMSystem`), McCoy's
  elementwise `m`-system theorem (`mem_primeRadical_iff_forall_isMSystem`), and semiprime radical
  duality (`isSemiprime_iff_primeRadical_eq_self`, `primeRadical_idem`).
- Radical calculus for powers and nilpotent ideals, inclusion into `TwoSidedIdeal.jacobson` and
  `Ring.jacobson`, commutative radical compatibility (`asIdeal_primeRadical`), Morita matrix
  compatibility (`primeRadical_matrix`) for arbitrary finite index types `n` (including empty `n`),
  and concrete `2 × 2` integer matrix witnesses.

## Main declarations

* `Ring.IsMSystem`, `Submonoid.isMSystem`, `TwoSidedIdeal.isPrime_iff_isMSystem_compl`.
* `TwoSidedIdeal.primeRadical`, `TwoSidedIdeal.exists_isPrime_le_and_disjoint_of_isMSystem`,
  `TwoSidedIdeal.mem_primeRadical_iff_forall_isMSystem`.
* `TwoSidedIdeal.isSemiprime_iff_primeRadical_eq_self`,
  `isSemiprimeRing_iff_primeRadical_bot_eq_bot`, `TwoSidedIdeal.primeRadical_idem`.
* `TwoSidedIdeal.primeRadical_mul`, `TwoSidedIdeal.primeRadical_inf`,
  `TwoSidedIdeal.primeRadical_pow`, `TwoSidedIdeal.le_primeRadical_of_pow_le`,
  `TwoSidedIdeal.le_primeRadical_bot_of_isNilpotent`, `TwoSidedIdeal.primeRadical_le_jacobson`,
  `TwoSidedIdeal.asIdeal_primeRadical`, `TwoSidedIdeal.primeRadical_matrix`.
* `Ring.isMSystem_singleton_single_zero_one_matrix_int`,
  `Ring.not_isMSystem_singleton_two_matrix_int`,
  `TwoSidedIdeal.primeRadical_matrix_span_four_int`.

## References

* Piotr Krylov, Askar Tuganbaev, *Formal Matrix Rings: Isomorphism Problem*, arXiv:2301.03219
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Noncommutative `m`-systems -/

namespace Ring

section Mul

variable {R : Type*} [Mul R]

/-- A subset `S` of a multiplicative type `R` is an *`m`-system* if for all `a, b ∈ S`, there
exists `r : R` such that `(a * r) * b ∈ S`. -/
def IsMSystem (S : Set R) : Prop :=
  ∀ ⦃a : R⦄, a ∈ S → ∀ ⦃b : R⦄, b ∈ S → ∃ r : R, a * r * b ∈ S

/-- Equivalence characterization of `Ring.IsMSystem`. -/
@[grind =]
theorem isMSystem_iff {S : Set R} :
    IsMSystem S ↔ ∀ ⦃a : R⦄, a ∈ S → ∀ ⦃b : R⦄, b ∈ S → ∃ r : R, a * r * b ∈ S :=
  Iff.rfl

/-- Elimination rule for `Ring.IsMSystem`: any `a, b ∈ S` admit a sandwich witness `r` with
`a * r * b ∈ S`. -/
theorem IsMSystem.exists_mul_mul_mem {S : Set R} (hS : IsMSystem S) {a b : R}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ r : R, a * r * b ∈ S :=
  hS ha hb

/-- The empty subset of `R` is vacuously an `m`-system. -/
@[simp]
theorem isMSystem_empty : IsMSystem (∅ : Set R) :=
  fun _ ha ↦ False.elim ha

end Mul

section MulOneClass

variable {R : Type*} [MulOneClass R]

/-- In a multiplicative type with identity `1`, `Set.univ` is an `m`-system. -/
@[simp]
theorem isMSystem_univ : IsMSystem (Set.univ : Set R) :=
  fun _ _ _ _ ↦ ⟨1, trivial⟩

end MulOneClass

end Ring

/-- Every multiplicative submonoid of a monoid `R` is an `m`-system. -/
theorem Submonoid.isMSystem {R : Type*} [Monoid R] (M : Submonoid R) :
    Ring.IsMSystem (M : Set R) :=
  fun _ ha _ hb ↦ ⟨1, by rw [mul_one]; exact M.mul_mem ha hb⟩

/-! ### 2. The Baer–McCoy prime radical and Krull–McCoy theory -/

namespace TwoSidedIdeal

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R]

/-- The *prime radical* (or *Baer–McCoy lower nilradical*) of a two-sided ideal `I` in an
associative ring `R` is the intersection of all prime two-sided ideals containing `I`. -/
def primeRadical (I : TwoSidedIdeal R) : TwoSidedIdeal R :=
  sInf {P : TwoSidedIdeal R | P.IsPrime ∧ I ≤ P}

/-- Definitional expansion of `TwoSidedIdeal.primeRadical` as an infimum of prime ideals. -/
theorem primeRadical_def (I : TwoSidedIdeal R) :
    I.primeRadical = sInf {P : TwoSidedIdeal R | P.IsPrime ∧ I ≤ P} := by
  rfl

/-- An element `x` lies in `I.primeRadical` iff it lies in every prime two-sided ideal above `I`. -/
@[simp, grind =]
theorem mem_primeRadical_iff {I : TwoSidedIdeal R} {x : R} :
    x ∈ I.primeRadical ↔ ∀ P : TwoSidedIdeal R, P.IsPrime → I ≤ P → x ∈ P := by
  rw [primeRadical_def, mem_sInf]
  exact ⟨fun h P hP hIP ↦ h P ⟨hP, hIP⟩, fun h P ⟨hP, hIP⟩ ↦ h P hP hIP⟩

/-- Every two-sided ideal is contained in its prime radical. -/
theorem le_primeRadical (I : TwoSidedIdeal R) : I ≤ I.primeRadical :=
  fun _ hx ↦ mem_primeRadical_iff.mpr fun _ _ hIP ↦ hIP hx

/-- If `P` is a prime two-sided ideal containing `I`, then `I.primeRadical ≤ P`. -/
theorem primeRadical_le_of_isPrime {I P : TwoSidedIdeal R} (hP : P.IsPrime) (hIP : I ≤ P) :
    I.primeRadical ≤ P :=
  sInf_le ⟨hP, hIP⟩

/-- Every prime two-sided ideal equals its own prime radical. -/
theorem primeRadical_eq_self_of_isPrime {P : TwoSidedIdeal R} (hP : P.IsPrime) :
    P.primeRadical = P :=
  le_antisymm (primeRadical_le_of_isPrime hP le_rfl) (le_primeRadical P)

/-- The prime radical operator is monotone with respect to inclusion of two-sided ideals. -/
theorem primeRadical_mono {I J : TwoSidedIdeal R} (h : I ≤ J) :
    I.primeRadical ≤ J.primeRadical :=
  sInf_le_sInf fun _ ⟨hP, hJP⟩ ↦ ⟨hP, h.trans hJP⟩

/-- The prime radical of the improper ideal `⊤` is `⊤`. -/
@[simp]
theorem primeRadical_top : (⊤ : TwoSidedIdeal R).primeRadical = ⊤ :=
  eq_top_iff.mpr (le_primeRadical ⊤)

/-- The prime radical of any two-sided ideal is semiprime. -/
instance instIsSemiprimePrimeRadical (I : TwoSidedIdeal R) : I.primeRadical.IsSemiprime :=
  isSemiprime_sInf fun _ ⟨hP, _⟩ ↦ hP.isSemiprime

/-- The prime radical of a product of two-sided ideals equals the intersection of their prime
radicals. -/
theorem primeRadical_mul (I J : TwoSidedIdeal R) :
    (I * J).primeRadical = I.primeRadical ⊓ J.primeRadical := by
  refine le_antisymm
    (le_inf (primeRadical_mono (mul_le_inf.trans inf_le_left))
      (primeRadical_mono (mul_le_inf.trans inf_le_right))) ?_
  refine le_sInf fun P ⟨hP, hIJP⟩ ↦ ?_
  rcases hP.le_or_le hIJP with hIP | hJP
  · exact inf_le_left.trans (primeRadical_le_of_isPrime hP hIP)
  · exact inf_le_right.trans (primeRadical_le_of_isPrime hP hJP)

/-- The prime radical of the intersection of two two-sided ideals equals the intersection of
their prime radicals. -/
theorem primeRadical_inf (I J : TwoSidedIdeal R) :
    (I ⊓ J).primeRadical = I.primeRadical ⊓ J.primeRadical := by
  refine le_antisymm
    (le_inf (primeRadical_mono inf_le_left) (primeRadical_mono inf_le_right)) ?_
  rw [← primeRadical_mul]
  exact primeRadical_mono mul_le_inf

/-- Ideal multiplication and intersection have the same prime radical. -/
theorem primeRadical_mul_eq_primeRadical_inf (I J : TwoSidedIdeal R) :
    (I * J).primeRadical = (I ⊓ J).primeRadical := by
  rw [primeRadical_mul, primeRadical_inf]

end NonUnitalRing

section Ring

variable {R : Type*} [Ring R]

/-- Over a unital ring `R`, a two-sided ideal `P` is prime if and only if `P ≠ ⊤` and its
set-theoretic complement `(P : Set R)ᶜ` is an `m`-system. -/
theorem isPrime_iff_isMSystem_compl {P : TwoSidedIdeal R} :
    P.IsPrime ↔ P ≠ ⊤ ∧ Ring.IsMSystem (P : Set R)ᶜ := by
  rw [isPrime_iff_forall_mul_mul_mem, Ring.isMSystem_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb ↦ ?_, fun h a b hab ↦ ?_⟩
  · by_contra! hall
    exact (h a b fun r ↦ Set.notMem_compl_iff.mp (hall r)).elim ha hb
  · by_contra! hnot
    obtain ⟨r, hr⟩ := h hnot.1 hnot.2
    exact hr (hab r)

/-- **Krull–McCoy Lemma**: if `S ⊆ R` is a nonempty `m`-system disjoint from a two-sided ideal
`I`, then there exists a prime two-sided ideal `P` containing `I` and disjoint from `S`. -/
theorem exists_isPrime_le_and_disjoint_of_isMSystem {I : TwoSidedIdeal R} {S : Set R}
    (hSne : S.Nonempty) (hS : Ring.IsMSystem S) (hdisj : Disjoint (I : Set R) S) :
    ∃ P : TwoSidedIdeal R, P.IsPrime ∧ I ≤ P ∧ Disjoint (P : Set R) S := by
  let ℱ : Set (TwoSidedIdeal R) := {Q : TwoSidedIdeal R | I ≤ Q ∧ Disjoint (Q : Set R) S}
  have hIℱ : I ∈ ℱ := ⟨le_rfl, hdisj⟩
  have hchain : ∀ c ⊆ ℱ, IsChain (· ≤ ·) c → ∀ Q₀ ∈ c, ∃ ub ∈ ℱ, ∀ Q ∈ c, Q ≤ ub := by
    intro c hcℱ hc Q₀ hQ₀
    let U : TwoSidedIdeal R := mk' (⋃ Q ∈ c, (Q : Set R))
      (Set.mem_iUnion₂.mpr ⟨Q₀, hQ₀, Q₀.zero_mem⟩)
      (fun {x y} hx hy ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨Q₁, hQ₁, hx₁⟩
        rcases Set.mem_iUnion₂.mp hy with ⟨Q₂, hQ₂, hy₂⟩
        rcases hc.total hQ₁ hQ₂ with h12 | h21
        · exact Set.mem_iUnion₂.mpr ⟨Q₂, hQ₂, Q₂.add_mem (h12 hx₁) hy₂⟩
        · exact Set.mem_iUnion₂.mpr ⟨Q₁, hQ₁, Q₁.add_mem hx₁ (h21 hy₂)⟩)
      (fun {x} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨Q, hQ, hxQ⟩
        exact Set.mem_iUnion₂.mpr ⟨Q, hQ, Q.neg_mem hxQ⟩)
      (fun {r x} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨Q, hQ, hxQ⟩
        exact Set.mem_iUnion₂.mpr ⟨Q, hQ, Q.mul_mem_left r x hxQ⟩)
      (fun {x r} hx ↦ by
        rcases Set.mem_iUnion₂.mp hx with ⟨Q, hQ, hxQ⟩
        exact Set.mem_iUnion₂.mpr ⟨Q, hQ, Q.mul_mem_right x r hxQ⟩)
    refine ⟨U, ⟨(hcℱ hQ₀).1.trans fun x hx ↦
      (mem_mk' _ _ _ _ _ _ x).mpr (Set.mem_iUnion₂.mpr ⟨Q₀, hQ₀, hx⟩),
      Set.disjoint_left.mpr fun x hxU hxS ↦ ?_⟩,
      fun Q hQ x hx ↦ (mem_mk' _ _ _ _ _ _ x).mpr (Set.mem_iUnion₂.mpr ⟨Q, hQ, hx⟩)⟩
    have hxU' : x ∈ ⋃ Q ∈ c, (Q : Set R) := (mem_mk' _ _ _ _ _ _ x).mp hxU
    rcases Set.mem_iUnion₂.mp hxU' with ⟨Q, hQ, hxQ⟩
    exact Set.disjoint_left.mp (hcℱ hQ).2 hxQ hxS
  obtain ⟨P, _, hMax⟩ := zorn_le_nonempty₀ ℱ hchain I hIℱ
  refine ⟨P, ⟨?_, fun {J₁ J₂} hJ ↦ ?_⟩, hMax.prop.1, hMax.prop.2⟩
  · intro htop
    obtain ⟨s, hs⟩ := hSne
    exact Set.disjoint_left.mp hMax.prop.2 (htop ▸ mem_top R) hs
  · by_contra! hnot
    have hn₁ : ¬ Disjoint ((P ⊔ J₁ : TwoSidedIdeal R) : Set R) S := fun hd₁ ↦
      hnot.1 (le_sup_right.trans (hMax.le_of_ge ⟨hMax.prop.1.trans le_sup_left, hd₁⟩ le_sup_left))
    have hn₂ : ¬ Disjoint ((P ⊔ J₂ : TwoSidedIdeal R) : Set R) S := fun hd₂ ↦
      hnot.2 (le_sup_right.trans (hMax.le_of_ge ⟨hMax.prop.1.trans le_sup_left, hd₂⟩ le_sup_left))
    rw [Set.not_disjoint_iff] at hn₁ hn₂
    obtain ⟨s₁, hs₁PJ, hs₁S⟩ := hn₁
    obtain ⟨s₂, hs₂PJ, hs₂S⟩ := hn₂
    obtain ⟨p₁, hp₁, x₁, hx₁, rfl⟩ := mem_sup.mp hs₁PJ
    obtain ⟨p₂, hp₂, x₂, hx₂, rfl⟩ := mem_sup.mp hs₂PJ
    obtain ⟨r, hrS⟩ := hS.exists_mul_mul_mem hs₁S hs₂S
    have hrP : (p₁ + x₁) * r * (p₂ + x₂) ∈ P := by
      have hexp : (p₁ + x₁) * r * (p₂ + x₂) =
          p₁ * r * (p₂ + x₂) + x₁ * r * p₂ + (x₁ * r) * x₂ := by
        rw [add_mul, add_mul, mul_add (x₁ * r), add_assoc]
      rw [hexp]
      refine P.add_mem (P.add_mem ?_ ?_) (hJ (mul_mem_mul (J₁.mul_mem_right x₁ r hx₁) hx₂))
      · exact P.mul_mem_right (p₁ * r) (p₂ + x₂) (P.mul_mem_right p₁ r hp₁)
      · exact P.mul_mem_left (x₁ * r) p₂ hp₂
    exact Set.disjoint_left.mp hMax.prop.2 hrP hrS

/-- **McCoy's Theorem**: an element `x : R` belongs to `I.primeRadical` if and only if every
`m`-system `S ⊆ R` containing `x` meets `I`. -/
theorem mem_primeRadical_iff_forall_isMSystem {I : TwoSidedIdeal R} {x : R} :
    x ∈ I.primeRadical ↔ ∀ S : Set R, Ring.IsMSystem S → x ∈ S → (S ∩ (I : Set R)).Nonempty := by
  refine ⟨fun hx S hS hxS ↦ ?_, fun h ↦ mem_primeRadical_iff.mpr fun P hP hIP ↦ ?_⟩
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
    obtain ⟨P, hP, hIP, hdisj⟩ :=
      exists_isPrime_le_and_disjoint_of_isMSystem ⟨x, hxS⟩ hS hne.symm
    exact Set.disjoint_left.mp hdisj (mem_primeRadical_iff.mp hx P hP hIP) hxS
  · by_contra hxP
    have hS : Ring.IsMSystem (P : Set R)ᶜ := (isPrime_iff_isMSystem_compl.mp hP).2
    obtain ⟨y, hyP, hyI⟩ := h (P : Set R)ᶜ hS hxP
    exact hyP (hIP hyI)

private noncomputable def semiprimeEscapeSeq {I : TwoSidedIdeal R} (hI : I.IsSemiprime)
    (x₀ : R) (hx₀ : x₀ ∉ I) : ∀ _ : ℕ, {x : R // x ∉ I}
  | 0 => ⟨x₀, hx₀⟩
  | m + 1 =>
    let xm := semiprimeEscapeSeq hI x₀ hx₀ m
    have hex : ∃ r : R, xm.val * r * xm.val ∉ I := by
      by_contra! hall
      exact xm.property ((isSemiprime_iff_forall_mul_mul_mem.mp hI) xm.val hall)
    ⟨xm.val * Classical.choose hex * xm.val, Classical.choose_spec hex⟩

private lemma semiprimeEscapeSeq_step {I : TwoSidedIdeal R} (hI : I.IsSemiprime)
    (x₀ : R) (hx₀ : x₀ ∉ I) (m : ℕ) :
    ∃ r : R, (semiprimeEscapeSeq hI x₀ hx₀ (m + 1)).val =
      (semiprimeEscapeSeq hI x₀ hx₀ m).val * r * (semiprimeEscapeSeq hI x₀ hx₀ m).val := by
  dsimp only [semiprimeEscapeSeq]
  exact ⟨_, rfl⟩

private lemma semiprimeEscapeSeq_factor {I : TwoSidedIdeal R} (hI : I.IsSemiprime)
    (x₀ : R) (hx₀ : x₀ ∉ I) {m : ℕ} :
    ∀ {t : ℕ}, m ≤ t →
      (∃ w : R, (semiprimeEscapeSeq hI x₀ hx₀ (t + 1)).val =
        (semiprimeEscapeSeq hI x₀ hx₀ m).val * w) ∧
      (∃ u : R, (semiprimeEscapeSeq hI x₀ hx₀ (t + 1)).val =
        u * (semiprimeEscapeSeq hI x₀ hx₀ m).val) := by
  intro t hmt
  induction t, hmt using Nat.le_induction with
  | base =>
    obtain ⟨r, hr⟩ := semiprimeEscapeSeq_step hI x₀ hx₀ m
    exact ⟨⟨r * (semiprimeEscapeSeq hI x₀ hx₀ m).val, by rw [hr, _root_.mul_assoc]⟩,
      ⟨(semiprimeEscapeSeq hI x₀ hx₀ m).val * r, hr⟩⟩
  | succ t _ ih =>
    obtain ⟨⟨w, hw⟩, ⟨u, hu⟩⟩ := ih
    obtain ⟨r, hr⟩ := semiprimeEscapeSeq_step hI x₀ hx₀ (t + 1)
    refine ⟨⟨w * r * (semiprimeEscapeSeq hI x₀ hx₀ (t + 1)).val, ?_⟩,
      ⟨(semiprimeEscapeSeq hI x₀ hx₀ (t + 1)).val * r * u, ?_⟩⟩
    · nth_rw 1 [hr, hw]
      simp only [_root_.mul_assoc]
    · rw [hr]; nth_rw 2 [hu]; simp only [_root_.mul_assoc]

/-- **Semiprime radical duality**: over a unital ring `R`, a two-sided ideal `I` is semiprime if
and only if `I.primeRadical = I`. -/
theorem isSemiprime_iff_primeRadical_eq_self {I : TwoSidedIdeal R} :
    I.IsSemiprime ↔ I.primeRadical = I := by
  refine ⟨fun hI ↦ le_antisymm (fun x₀ hx₀ ↦ ?_) (le_primeRadical I),
    fun hEq ↦ hEq ▸ inferInstance⟩
  by_contra hx₀I
  let seq := fun m : ℕ ↦ (semiprimeEscapeSeq hI x₀ hx₀I m).val
  let S : Set R := Set.range seq
  have hS : Ring.IsMSystem S := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    let k := max i j
    obtain ⟨w, hw⟩ := (semiprimeEscapeSeq_factor hI x₀ hx₀I (le_max_left i j)).1
    obtain ⟨u, hu⟩ := (semiprimeEscapeSeq_factor hI x₀ hx₀I (le_max_right i j)).2
    obtain ⟨r, hr⟩ := semiprimeEscapeSeq_step hI x₀ hx₀I (k + 1)
    refine ⟨w * r * u, k + 2, ?_⟩
    dsimp only [seq]
    symm
    calc
      (semiprimeEscapeSeq hI x₀ hx₀I i).val * (w * r * u) *
          (semiprimeEscapeSeq hI x₀ hx₀I j).val
        = ((semiprimeEscapeSeq hI x₀ hx₀I i).val * w) * r *
            (u * (semiprimeEscapeSeq hI x₀ hx₀I j).val) := by
          simp only [_root_.mul_assoc]
      _ = (semiprimeEscapeSeq hI x₀ hx₀I (k + 1)).val * r *
            (semiprimeEscapeSeq hI x₀ hx₀I (k + 1)).val := by
          rw [← hw, ← hu]
      _ = (semiprimeEscapeSeq hI x₀ hx₀I (k + 2)).val := hr.symm
  have hx₀S : x₀ ∈ S := ⟨0, rfl⟩
  obtain ⟨_, ⟨m, rfl⟩, hmI⟩ :=
    (mem_primeRadical_iff_forall_isMSystem.mp hx₀) S hS hx₀S
  exact (semiprimeEscapeSeq hI x₀ hx₀I m).property hmI

/-- A unital ring `R` is semiprime if and only if `(⊥ : TwoSidedIdeal R).primeRadical = ⊥`. -/
theorem _root_.isSemiprimeRing_iff_primeRadical_bot_eq_bot :
    IsSemiprimeRing R ↔ (⊥ : TwoSidedIdeal R).primeRadical = ⊥ :=
  isSemiprimeRing_iff_isSemiprime_bot.trans isSemiprime_iff_primeRadical_eq_self

/-- The prime radical operator is idempotent: `I.primeRadical.primeRadical = I.primeRadical`. -/
@[simp]
theorem primeRadical_idem (I : TwoSidedIdeal R) :
    I.primeRadical.primeRadical = I.primeRadical :=
  isSemiprime_iff_primeRadical_eq_self.mp inferInstance

/-- For every `k ≠ 0`, `(I ^ k).primeRadical = I.primeRadical`. -/
theorem primeRadical_pow (I : TwoSidedIdeal R) {k : ℕ} (hk : k ≠ 0) :
    (I ^ k).primeRadical = I.primeRadical := by
  induction k with
  | zero => exact absurd rfl hk
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [pow_succ, primeRadical_mul, ih hn, inf_idem]

/-- If `K ^ k ≤ I` for some `k ≠ 0`, then `K ≤ I.primeRadical`. -/
theorem le_primeRadical_of_pow_le {I K : TwoSidedIdeal R} {k : ℕ} (hk : k ≠ 0)
    (h : K ^ k ≤ I) : K ≤ I.primeRadical :=
  (le_primeRadical K).trans ((primeRadical_pow K hk).symm.trans_le (primeRadical_mono h))

/-- Every nilpotent two-sided ideal of `R` is contained in `(⊥ : TwoSidedIdeal R).primeRadical`. -/
theorem le_primeRadical_bot_of_isNilpotent {K : TwoSidedIdeal R} (hK : IsNilpotent K) :
    K ≤ (⊥ : TwoSidedIdeal R).primeRadical := by
  obtain ⟨k, hk⟩ := hK
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero, one_eq_top, zero_eq_bot] at hk
    rw [← hk, primeRadical_top]
    exact le_top
  · exact le_primeRadical_of_pow_le hk0 (zero_eq_bot (R := R) ▸ hk).le

/-- Over a unital ring `R`, the prime radical of any two-sided ideal `I` is contained in its
Jacobson radical `I.jacobson`. -/
theorem primeRadical_le_jacobson (I : TwoSidedIdeal R) :
    I.primeRadical ≤ I.jacobson := by
  intro x hx
  rw [← mem_asIdeal, asIdeal_jacobson, Ideal.jacobson, Submodule.mem_sInf]
  rintro (m : Ideal R) ⟨hIm, hm⟩
  let P0 : Ideal R := Module.annihilator R (R ⧸ m)
  have hprim : P0.IsPrimitive := (Ideal.isPrimitive_iff_exists_isMaximal P0).mpr ⟨m, hm, rfl⟩
  let := hprim.isTwoSided
  have hP : P0.toTwoSided.IsPrime := isPrime_of_isPrimitive (by simpa using hprim)
  have hIP : I ≤ P0.toTwoSided := by
    intro a ha
    rw [Ideal.mem_toTwoSided]
    change a ∈ Module.annihilator R (R ⧸ m)
    rw [Submodule.annihilator_quotient, Submodule.mem_colon]
    intro r _
    exact hIm (mem_asIdeal.mpr (I.mul_mem_right a r ha))
  have hxP : x ∈ Module.annihilator R (R ⧸ m) :=
    Ideal.mem_toTwoSided.mp (mem_primeRadical_iff.mp hx P0.toTwoSided hP hIP)
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at hxP
  simpa using hxP 1 (Set.mem_univ 1)

/-- The prime radical of `(⊥ : TwoSidedIdeal R)`, viewed as a left ideal, is contained in the
Jacobson radical `Ring.jacobson R`. -/
theorem asIdeal_primeRadical_bot_le_jacobson :
    (⊥ : TwoSidedIdeal R).primeRadical.asIdeal ≤ Ring.jacobson R := by
  calc
    (⊥ : TwoSidedIdeal R).primeRadical.asIdeal
      ≤ (⊥ : TwoSidedIdeal R).jacobson.asIdeal := asIdeal.monotone (primeRadical_le_jacobson ⊥)
    _ = (⊥ : Ideal R).jacobson := by rw [asIdeal_jacobson, bot_asIdeal]
    _ = Ring.jacobson R := Ideal.jacobson_bot

/-- The prime radical of `(⊥ : TwoSidedIdeal R)` is contained in `(Ring.jacobson R).toTwoSided`. -/
theorem primeRadical_bot_le_jacobson_toTwoSided :
    (⊥ : TwoSidedIdeal R).primeRadical ≤ (Ring.jacobson R).toTwoSided :=
  fun _ hx ↦ Ideal.mem_toTwoSided.mpr (asIdeal_primeRadical_bot_le_jacobson (mem_asIdeal.mpr hx))

/-- **Morita compatibility of the prime radical**: for any finite index type `n` (possibly empty),
`(I.matrix n).primeRadical = I.primeRadical.matrix n`. -/
theorem primeRadical_matrix (n : Type*) [Fintype n] (I : TwoSidedIdeal R) :
    (I.matrix n).primeRadical = I.primeRadical.matrix n := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · have : Subsingleton (Matrix n n R) := inferInstance
    have htop : ∀ J : TwoSidedIdeal (Matrix n n R), J = ⊤ := fun J ↦
      eq_top_iff.mpr fun M _ ↦ by rw [Subsingleton.elim M 0]; exact J.zero_mem
    rw [htop (I.matrix n).primeRadical, htop (I.primeRadical.matrix n)]
  · classical
    let e : TwoSidedIdeal R ≃o TwoSidedIdeal (Matrix n n R) := orderIsoMatrix
    have he : ∀ J : TwoSidedIdeal R, e J = J.matrix n := fun _ ↦ rfl
    refine le_antisymm ?_ ?_
    · rw [← he]
      change (I.matrix n).primeRadical ≤ e (sInf {P : TwoSidedIdeal R | P.IsPrime ∧ I ≤ P})
      rw [map_sInf]
      refine le_sInf ?_
      rintro _ ⟨P, ⟨hP, hIP⟩, rfl⟩
      exact primeRadical_le_of_isPrime (matrix_isPrime_iff.mpr hP) (matrix_monotone n hIP)
    · refine le_sInf fun Q ⟨hQ, hIQ⟩ ↦ ?_
      have hQ' : (e.symm Q).IsPrime := by
        rw [← matrix_isPrime_iff (n := n)]
        change (e (e.symm Q)).IsPrime
        rwa [e.apply_symm_apply]
      have hIQ' : I ≤ e.symm Q := e.le_symm_apply.mpr hIQ
      calc
        I.primeRadical.matrix n = e I.primeRadical := rfl
        _ ≤ e (e.symm Q) := e.monotone (primeRadical_le_of_isPrime hQ' hIQ')
        _ = Q := e.apply_symm_apply Q

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring `R`, `(I.primeRadical).asIdeal = I.asIdeal.radical`. -/
theorem asIdeal_primeRadical (I : TwoSidedIdeal R) :
    I.primeRadical.asIdeal = I.asIdeal.radical := by
  ext x
  rw [mem_asIdeal, mem_primeRadical_iff, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  refine ⟨fun h (P : Ideal R) ⟨hIP, hP⟩ ↦ ?_, fun h P hP hIP ↦ ?_⟩
  · exact Ideal.mem_toTwoSided.mp <|
      h P.toTwoSided (isPrime_iff_asIdeal_isPrime.mpr (by simpa using hP))
        fun y hy ↦ Ideal.mem_toTwoSided.mpr (hIP (mem_asIdeal.mpr hy))
  · exact mem_asIdeal.mp <|
      h P.asIdeal ⟨asIdeal.monotone hIP, isPrime_iff_asIdeal_isPrime.mp hP⟩

/-- Over a commutative ring `R`, `I.primeRadical = I.asIdeal.radical.toTwoSided`. -/
theorem primeRadical_eq_radical_toTwoSided (I : TwoSidedIdeal R) :
    I.primeRadical = I.asIdeal.radical.toTwoSided :=
  asIdeal_injective (by rw [asIdeal_primeRadical, Ideal.asIdeal_toTwoSided])

end CommRing

end TwoSidedIdeal

/-! ### 3. Non-vacuity and non-tautology witnesses in `M₂(ℤ)` -/

section Witnesses

/-- The singleton `{E_{01}}` in `Matrix (Fin 2) (Fin 2) ℤ` is not closed under multiplication,
since `E_{01} * E_{01} = 0 ≠ E_{01}`. -/
theorem Ring.single_zero_one_mul_self_notMem :
    Matrix.single (0 : Fin 2) 1 (1 : ℤ) * Matrix.single 0 1 1 ∉
      ({Matrix.single (0 : Fin 2) 1 (1 : ℤ)} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [Set.mem_singleton_iff]
  intro hEq
  have h01 := congr($hEq 0 1)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Positive non-submonoid witness for `Ring.IsMSystem` in `Matrix (Fin 2) (Fin 2) ℤ`:
`{E_{01}}` is an `m`-system because `E_{01} * E_{10} * E_{01} = E_{01}`. -/
theorem Ring.isMSystem_singleton_single_zero_one_matrix_int :
    Ring.IsMSystem ({Matrix.single (0 : Fin 2) 1 (1 : ℤ)} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  rintro _ rfl _ rfl
  refine ⟨Matrix.single 1 0 1, Set.mem_singleton_iff.mpr ?_⟩
  simp [Matrix.single_mul_single_same]

/-- Negative `[Nontrivial]` witness for `Ring.IsMSystem` in `Matrix (Fin 2) (Fin 2) ℤ`:
`{(2 : Matrix (Fin 2) (Fin 2) ℤ)}` is **not** an `m`-system because `2 * r * 2 = 4 • r` has all
entries divisible by `4`. -/
theorem Ring.not_isMSystem_singleton_two_matrix_int :
    ¬ Ring.IsMSystem ({(2 : Matrix (Fin 2) (Fin 2) ℤ)} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let twoM : Matrix (Fin 2) (Fin 2) ℤ := 2
  change ¬ Ring.IsMSystem ({twoM} : Set (Matrix (Fin 2) (Fin 2) ℤ))
  intro h
  obtain ⟨r, hr⟩ := h (Set.mem_singleton _) (Set.mem_singleton _)
  rw [Set.mem_singleton_iff] at hr
  have h00 : (twoM * r * twoM) 0 0 = twoM 0 0 := congr($hr 0 0)
  have two_eq : twoM = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    dsimp only [twoM]
    rw [two_smul, one_add_one_eq_two]
  rw [two_eq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
  omega

namespace TwoSidedIdeal

/-- Explicit prime radical computation in `Matrix (Fin 2) (Fin 2) ℤ`:
`primeRadical (M₂(4ℤ)) = M₂(2ℤ)`. -/
theorem primeRadical_matrix_span_four_int :
    ((Ideal.span {(4 : ℤ)}).toTwoSided.matrix (Fin 2)).primeRadical =
      (Ideal.span {(2 : ℤ)}).toTwoSided.matrix (Fin 2) := by
  rw [primeRadical_matrix, primeRadical_eq_radical_toTwoSided, Ideal.asIdeal_toTwoSided]
  congr 1
  apply asIdeal_injective
  rw [Ideal.asIdeal_toTwoSided, Ideal.asIdeal_toTwoSided]
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
    rw [Ideal.mem_span_singleton] at hn ⊢
    exact Int.prime_two.dvd_of_dvd_pow (dvd_trans ⟨2, by ring⟩ hn)
  · intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨k, rfl⟩ := hx
    exact Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨k ^ 2, by ring⟩⟩

end TwoSidedIdeal

end Witnesses
