module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.OreLocalization.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Ideal.Maps

/-!
# Noncommutative Left and Right Ore Localizations

This module develops regular submonoids, left and right Ore conditions, left and right Ore
localizations, universal ring isomorphisms for left Ore localizations, preservation of domains and
left Noetherianity, simultaneous left and right Ore localizations, common denominator clearing for
finite families, and multiplicative-opposite regular Ore duality.

## Main declarations

- `OreLocalization.IsRegularSubmonoid`, `OreLocalization.SatisfiesLeftOre`,
  `OreLocalization.SatisfiesRightOre`: regular submonoids ($S \le A^0$) and the left and right Ore
  common-multiple conditions on a multiplicative submonoid $S \subseteq A$.
- `OreLocalization.IsLeftOreLocalization`, `OreLocalization.IsRightOreLocalization`: predicate
  characterizations of left and right Ore localization homomorphisms $h : A \to T$.
- `OreLocalization.oreSetOfRegularAndLeftOre`,
  `OreLocalization.isLeftOreLocalization_numeratorRingHom`: canonical `OreLocalization.OreSet`
  construction from a regular left Ore submonoid and proof that `OreLocalization.numeratorRingHom`
  is a left Ore localization whenever $S \le \mathrm{nonZeroDivisorsLeft}(A)$.
- `OreLocalization.IsLeftOreLocalization.ringEquiv`: universal ring isomorphism
  $A[S^{-1}] \simeq+* T$ for any left Ore localization $h : A \to T$, with evaluation and inverse
  (`symm`) simplification lemmas.
- `OreLocalization.IsLeftOreLocalization.isDomain`,
  `OreLocalization.isDomain_of_isRegularSubmonoid`, `OreLocalization.isDomain_of_zero_notMem`,
  `OreLocalization.IsLeftOreLocalization.isNoetherianRing`,
  `OreLocalization.instIsNoetherianRing`: preservation of `IsDomain` and `IsNoetherianRing` under
  left Ore localization.
- `OreLocalization.IsLeftOreLocalization.isRightOreLocalization`,
  `OreLocalization.IsLeftOreLocalization.exists_common_left_denom`,
  `OreLocalization.IsLeftOreLocalization.exists_common_left_denom_finset`,
  `OreLocalization.IsRightOreLocalization.exists_common_right_denom`,
  `OreLocalization.IsRightOreLocalization.exists_common_right_denom_finset`: simultaneous left/right
  Ore localizations and common denominator clearing over `Fin n` and `Finset`.
- `OreLocalization.mem_nonZeroDivisors_mulOpposite_iff`,
  `OreLocalization.satisfiesRightOre_nonZeroDivisors_iff_satisfiesLeftOre_op`: preservation of
  two-sided regular elements under `MulOpposite.op` and equivalence between `SatisfiesRightOre A⁰`
  and `SatisfiesLeftOre (Aᵐᵒᵖ)⁰`.

## References

* Vitor O. Ferreira, Érica Z. Fornaroli, Javier Sánchez, *Algebraic aspects of general free skew
  extensions of rings*, arXiv:2502.21058 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OreLocalization

open scoped nonZeroDivisors

section SubmonoidPredicates

variable {A : Type*} [Ring A]

/-- A multiplicative submonoid $S \subseteq A$ of a ring $A$ is regular if every element $s \in S$
is a two-sided non-zero-divisor ($S \le A^0$). -/
def IsRegularSubmonoid (S : Submonoid A) : Prop :=
  S ≤ nonZeroDivisors A

/-- Definitional unfolding of `OreLocalization.IsRegularSubmonoid`. -/
lemma isRegularSubmonoid_def (S : Submonoid A) :
    IsRegularSubmonoid S = (S ≤ nonZeroDivisors A) :=
  rfl

/-- Characterization of `OreLocalization.IsRegularSubmonoid` as $S \le A^0$. -/
@[simp, grind =]
lemma isRegularSubmonoid_iff {S : Submonoid A} :
    IsRegularSubmonoid S ↔ S ≤ nonZeroDivisors A :=
  Iff.rfl

/-- Every regular submonoid consists of left non-zero-divisors. -/
lemma IsRegularSubmonoid.le_nonZeroDivisorsLeft {S : Submonoid A} (hreg : IsRegularSubmonoid S) :
    S ≤ nonZeroDivisorsLeft A :=
  fun _ hs ↦ (mem_nonZeroDivisorsLeft_iff A).mpr (mem_nonZeroDivisors_iff.mp (hreg hs)).1

/-- Every regular submonoid consists of right non-zero-divisors. -/
lemma IsRegularSubmonoid.le_nonZeroDivisorsRight {S : Submonoid A} (hreg : IsRegularSubmonoid S) :
    S ≤ nonZeroDivisorsRight A :=
  fun _ hs ↦ (mem_nonZeroDivisorsRight_iff A).mpr (mem_nonZeroDivisors_iff.mp (hreg hs)).2

/-- A multiplicative submonoid $S \subseteq A$ satisfies the left Ore condition if for every
$a \in A$ and $s \in S$ there exist $a' \in A$ and $s' \in S$ such that $s' a = a' s$. -/
def SatisfiesLeftOre (S : Submonoid A) : Prop :=
  ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), (s' : A) * a = a' * (s : A)

/-- Definitional unfolding of `OreLocalization.SatisfiesLeftOre`. -/
lemma satisfiesLeftOre_def (S : Submonoid A) :
    SatisfiesLeftOre S = ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), (s' : A) * a = a' * (s : A) :=
  rfl

/-- Characterization of `OreLocalization.SatisfiesLeftOre` via common left multiples. -/
@[grind =]
lemma satisfiesLeftOre_iff {S : Submonoid A} :
    SatisfiesLeftOre S ↔
      ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), (s' : A) * a = a' * (s : A) :=
  Iff.rfl

/-- A multiplicative submonoid $S \subseteq A$ satisfies the right Ore condition if for every
$a \in A$ and $s \in S$ there exist $a' \in A$ and $s' \in S$ such that $a s' = s a'$. -/
def SatisfiesRightOre (S : Submonoid A) : Prop :=
  ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), a * (s' : A) = (s : A) * a'

/-- Definitional unfolding of `OreLocalization.SatisfiesRightOre`. -/
lemma satisfiesRightOre_def (S : Submonoid A) :
    SatisfiesRightOre S = ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), a * (s' : A) = (s : A) * a' :=
  rfl

/-- Characterization of `OreLocalization.SatisfiesRightOre` via common right multiples. -/
@[grind =]
lemma satisfiesRightOre_iff {S : Submonoid A} :
    SatisfiesRightOre S ↔
      ∀ (a : A) (s : S), ∃ (a' : A) (s' : S), a * (s' : A) = (s : A) * a' :=
  Iff.rfl

end SubmonoidPredicates

section SubmonoidWitnesses

/-- The submonoid of non-zero-divisors $\mathbb{Z}^0$ of $\mathbb{Z}$ is nontrivial. -/
lemma nontrivial_nonZeroDivisors_int : Nontrivial ↥(nonZeroDivisors ℤ) :=
  ⟨⟨⟨1, one_mem (nonZeroDivisors ℤ)⟩, ⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, by decide⟩⟩

/-- The submonoid $\mathbb{Z}^0$ of non-zero-divisors of $\mathbb{Z}$ is regular. -/
lemma isRegularSubmonoid_int : IsRegularSubmonoid (nonZeroDivisors ℤ) :=
  le_rfl

/-- Positive non-vacuity witness for `OreLocalization.IsRegularSubmonoid` on $\mathbb{Z}$. -/
lemma exists_isRegularSubmonoid :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), IsRegularSubmonoid S :=
  ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int, isRegularSubmonoid_int⟩

/-- The full submonoid $\top \subseteq \mathbb{Z}$ is not regular because $0 \in \top$. -/
lemma not_isRegularSubmonoid_top_int : ¬ IsRegularSubmonoid (⊤ : Submonoid ℤ) := by
  intro h
  have h0 : (0 : ℤ) ∈ nonZeroDivisors ℤ := h (Submonoid.mem_top 0)
  exact one_ne_zero ((mem_nonZeroDivisors_iff.mp h0).1 1 (zero_mul 1))

/-- Negative non-tautology witness for `OreLocalization.IsRegularSubmonoid` on $\mathbb{Z}$. -/
lemma exists_not_isRegularSubmonoid :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), ¬ IsRegularSubmonoid S :=
  ⟨⊤, ⟨⟨⟨0, Submonoid.mem_top 0⟩, ⟨1, Submonoid.mem_top 1⟩, by decide⟩⟩,
    not_isRegularSubmonoid_top_int⟩

/-- The nontrivial regular submonoid $\mathbb{Z}^0 \subseteq \mathbb{Z}$ satisfies the left Ore
condition. -/
lemma satisfiesLeftOre_int : SatisfiesLeftOre (nonZeroDivisors ℤ) :=
  fun a s ↦ ⟨a, s, mul_comm (s : ℤ) a⟩

/-- Positive non-vacuity witness for `OreLocalization.SatisfiesLeftOre` on $\mathbb{Z}$. -/
lemma exists_satisfiesLeftOre :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), SatisfiesLeftOre S :=
  ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int, satisfiesLeftOre_int⟩

/-- In $M_2(\mathbb{Z})$, the nontrivial multiplicative submonoid generated by $E_{00}$ fails the
left Ore condition with respect to $E_{01}$. -/
lemma exists_not_satisfiesLeftOre_matrix :
    ∃ (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (_ : Nontrivial S), ¬ SatisfiesLeftOre S := by
  let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hnt : Nontrivial ↥(Submonoid.powers e) := by
    refine ⟨⟨⟨1, 0, pow_zero e⟩, ⟨e, 1, pow_one e⟩, fun h ↦ ?_⟩⟩
    have h11 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1
    simp [e] at h11
  refine ⟨Submonoid.powers e, hnt, fun h ↦ ?_⟩
  rcases h a ⟨e, 1, pow_one e⟩ with ⟨a', ⟨_, n, rfl⟩, heq⟩
  have hea : ∀ k : ℕ, (e ^ k * a) 0 1 = 1 := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [pow_succ', mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
      simp [e, ih]
  have ha'e : (a' * e) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [e]
  have h01 := congr_fun (congr_fun heq 0) 1
  rw [hea n, ha'e] at h01
  exact one_ne_zero h01

/-- Negative non-tautology witness for `OreLocalization.SatisfiesLeftOre` on a nontrivial ring. -/
lemma exists_not_satisfiesLeftOre :
    ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (S : Submonoid A) (_ : Nontrivial S),
      ¬ SatisfiesLeftOre S := by
  obtain ⟨S, hS, hnot⟩ := exists_not_satisfiesLeftOre_matrix
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, S, hS, hnot⟩

/-- The nontrivial regular submonoid $\mathbb{Z}^0 \subseteq \mathbb{Z}$ satisfies the right Ore
condition. -/
lemma satisfiesRightOre_int : SatisfiesRightOre (nonZeroDivisors ℤ) :=
  fun a s ↦ ⟨a, s, mul_comm a (s : ℤ)⟩

/-- Positive non-vacuity witness for `OreLocalization.SatisfiesRightOre` on $\mathbb{Z}$. -/
lemma exists_satisfiesRightOre :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S), SatisfiesRightOre S :=
  ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int, satisfiesRightOre_int⟩

/-- In $M_2(\mathbb{Z})$, the nontrivial multiplicative submonoid generated by $E_{00}$ fails the
right Ore condition with respect to $E_{10}$. -/
lemma exists_not_satisfiesRightOre_matrix :
    ∃ (S : Submonoid (Matrix (Fin 2) (Fin 2) ℤ)) (_ : Nontrivial S), ¬ SatisfiesRightOre S := by
  let e : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hnt : Nontrivial ↥(Submonoid.powers e) := by
    refine ⟨⟨⟨1, 0, pow_zero e⟩, ⟨e, 1, pow_one e⟩, fun h ↦ ?_⟩⟩
    have h11 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1
    simp [e] at h11
  refine ⟨Submonoid.powers e, hnt, fun h ↦ ?_⟩
  rcases h a ⟨e, 1, pow_one e⟩ with ⟨a', ⟨_, n, rfl⟩, heq⟩
  have hae : ∀ k : ℕ, (a * e ^ k) 1 0 = 1 := by
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
      simp [e, ih]
  have hea' : (e * a') 1 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [e]
  have h10 := congr_fun (congr_fun heq 1) 0
  rw [hae n, hea'] at h10
  exact one_ne_zero h10

/-- Negative non-tautology witness for `OreLocalization.SatisfiesRightOre` on a nontrivial ring. -/
lemma exists_not_satisfiesRightOre :
    ∃ (A : Type) (_ : Ring A) (_ : Nontrivial A) (S : Submonoid A) (_ : Nontrivial S),
      ¬ SatisfiesRightOre S := by
  obtain ⟨S, hS, hnot⟩ := exists_not_satisfiesRightOre_matrix
  exact ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, S, hS, hnot⟩

end SubmonoidWitnesses

section LocalizationPredicates

variable {A T : Type*} [Ring A] [Ring T]

/-- A ring homomorphism $h : A \to T$ is a left Ore localization of $A$ at a multiplicative
submonoid $S \subseteq A$ if $h$ is injective, $h(s)$ is a unit in $T$ for every $s \in S$, and
every $t \in T$ satisfies $h(s) t = h(a)$ for some $a \in A$ and $s \in S$. -/
def IsLeftOreLocalization (S : Submonoid A) (h : A →+* T) : Prop :=
  Function.Injective h ∧
    (∀ s : S, IsUnit (h s)) ∧
    ∀ t : T, ∃ (a : A) (s : S), h s * t = h a

/-- Definitional unfolding of `OreLocalization.IsLeftOreLocalization`. -/
lemma isLeftOreLocalization_def (S : Submonoid A) (h : A →+* T) :
    IsLeftOreLocalization S h =
      (Function.Injective h ∧
        (∀ s : S, IsUnit (h s)) ∧
        ∀ t : T, ∃ (a : A) (s : S), h s * t = h a) :=
  rfl

/-- Characterization of `OreLocalization.IsLeftOreLocalization`. -/
@[grind =]
lemma isLeftOreLocalization_iff {S : Submonoid A} {h : A →+* T} :
    IsLeftOreLocalization S h ↔
      Function.Injective h ∧
        (∀ s : S, IsUnit (h s)) ∧
        ∀ t : T, ∃ (a : A) (s : S), h s * t = h a :=
  Iff.rfl

namespace IsLeftOreLocalization

variable {S : Submonoid A} {h : A →+* T}

/-- A left Ore localization homomorphism $h : A \to T$ is injective. -/
lemma injective (hh : IsLeftOreLocalization S h) : Function.Injective h :=
  hh.1

/-- Every element $s \in S$ maps to a unit $h(s)$ under a left Ore localization $h$. -/
lemma isUnit (hh : IsLeftOreLocalization S h) (s : S) : IsUnit (h s) :=
  hh.2.1 s

/-- Every element $t \in T$ in a left Ore localization satisfies $h(s) t = h(a)$ for some
$a \in A$ and $s \in S$. -/
lemma exists_mul_eq (hh : IsLeftOreLocalization S h) (t : T) :
    ∃ (a : A) (s : S), h s * t = h a :=
  hh.2.2 t

end IsLeftOreLocalization

/-- A ring homomorphism $h : A \to T$ is a right Ore localization of $A$ at a multiplicative
submonoid $S \subseteq A$ if $h$ is injective, $h(s)$ is a unit in $T$ for every $s \in S$, and
every $t \in T$ satisfies $t h(s) = h(a)$ for some $a \in A$ and $s \in S$. -/
def IsRightOreLocalization (S : Submonoid A) (h : A →+* T) : Prop :=
  Function.Injective h ∧
    (∀ s : S, IsUnit (h s)) ∧
    ∀ t : T, ∃ (a : A) (s : S), t * h s = h a

/-- Definitional unfolding of `OreLocalization.IsRightOreLocalization`. -/
lemma isRightOreLocalization_def (S : Submonoid A) (h : A →+* T) :
    IsRightOreLocalization S h =
      (Function.Injective h ∧
        (∀ s : S, IsUnit (h s)) ∧
        ∀ t : T, ∃ (a : A) (s : S), t * h s = h a) :=
  rfl

/-- Characterization of `OreLocalization.IsRightOreLocalization`. -/
@[grind =]
lemma isRightOreLocalization_iff {S : Submonoid A} {h : A →+* T} :
    IsRightOreLocalization S h ↔
      Function.Injective h ∧
        (∀ s : S, IsUnit (h s)) ∧
        ∀ t : T, ∃ (a : A) (s : S), t * h s = h a :=
  Iff.rfl

namespace IsRightOreLocalization

variable {S : Submonoid A} {h : A →+* T}

/-- A right Ore localization homomorphism $h : A \to T$ is injective. -/
lemma injective (hh : IsRightOreLocalization S h) : Function.Injective h :=
  hh.1

/-- Every element $s \in S$ maps to a unit $h(s)$ under a right Ore localization $h$. -/
lemma isUnit (hh : IsRightOreLocalization S h) (s : S) : IsUnit (h s) :=
  hh.2.1 s

/-- Every element $t \in T$ in a right Ore localization satisfies $t h(s) = h(a)$ for some
$a \in A$ and $s \in S$. -/
lemma exists_mul_eq (hh : IsRightOreLocalization S h) (t : T) :
    ∃ (a : A) (s : S), t * h s = h a :=
  hh.2.2 t

end IsRightOreLocalization

end LocalizationPredicates

section CanonicalOreLocalization

variable {A : Type*} [Ring A]

/-- A regular multiplicative submonoid $S \subseteq A$ satisfying the left Ore condition forms an
`OreLocalization.OreSet` in $A$. -/
@[instance_reducible]
noncomputable def oreSetOfRegularAndLeftOre {S : Submonoid A}
    (hreg : IsRegularSubmonoid S) (hore : SatisfiesLeftOre S) :
    OreSet S where
  ore_right_cancel r₁ r₂ s h := by
    refine ⟨1, ?_⟩
    have hs := (mem_nonZeroDivisors_iff.mp (hreg s.property)).2
    have hsub : (r₁ - r₂) * (s : A) = 0 := by rw [sub_mul, h, sub_self]
    rw [sub_eq_zero.mp (hs (r₁ - r₂) hsub)]
  oreNum r s := (hore r s).choose
  oreDenom r s := (hore r s).choose_spec.choose
  ore_eq r s := (hore r s).choose_spec.choose_spec

section WithOreSet

variable {S : Submonoid A} [OreSet S]

private lemma numeratorRingHom_mul_oreDiv (a : A) (s : S) :
    numeratorRingHom (S := S) (s : A) * (a /ₒ s) = numeratorRingHom (S := S) a := by
  rw [numeratorRingHom_apply, numeratorRingHom_apply,
    oreDiv_mul_char (s : A) a 1 s 1 1 (by simp)]
  simp

/-- When $S \le \mathrm{nonZeroDivisorsLeft}(A)$, the canonical ring homomorphism
`OreLocalization.numeratorRingHom` ($A \to A[S^{-1}]$) is a left Ore localization of $A$ at $S$. -/
theorem isLeftOreLocalization_numeratorRingHom (hS : S ≤ nonZeroDivisorsLeft A) :
    IsLeftOreLocalization S (numeratorRingHom (S := S)) :=
  ⟨numeratorHom_inj hS,
    fun s ↦ by rw [numeratorRingHom_apply]; exact ⟨numeratorUnit s, rfl⟩,
    OreLocalization.ind fun a s ↦ ⟨a, s, numeratorRingHom_mul_oreDiv a s⟩⟩

end WithOreSet

/-- The identity homomorphism on $\mathbb{Z}$ is not a left Ore localization at $\top$ because
$0 \in \top$ is not a unit. -/
lemma not_isLeftOreLocalization_top_id_int :
    ¬ IsLeftOreLocalization (⊤ : Submonoid ℤ) (RingHom.id ℤ) :=
  fun hh ↦ not_isUnit_zero (hh.isUnit ⟨0, Submonoid.mem_top 0⟩)

/-- Negative non-tautology witness for `OreLocalization.IsLeftOreLocalization` on $\mathbb{Z}$. -/
lemma exists_not_isLeftOreLocalization :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S) (h : ℤ →+* ℤ), ¬ IsLeftOreLocalization S h :=
  ⟨⊤, ⟨⟨⟨0, Submonoid.mem_top 0⟩, ⟨1, Submonoid.mem_top 1⟩, by decide⟩⟩, RingHom.id ℤ,
    not_isLeftOreLocalization_top_id_int⟩

/-- Positive non-vacuity witness for `OreLocalization.IsLeftOreLocalization` on $\mathbb{Z}$ at
$\mathbb{Z}^0$. -/
lemma exists_isLeftOreLocalization :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S) (T : Type) (_ : Ring T) (_ : Nontrivial T)
      (h : ℤ →+* T), IsLeftOreLocalization S h := by
  let _ : OreSet (nonZeroDivisors ℤ) :=
    oreSetOfRegularAndLeftOre isRegularSubmonoid_int satisfiesLeftOre_int
  refine ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int,
    ℤ[(nonZeroDivisors ℤ)⁻¹], inferInstance, inferInstance,
    numeratorRingHom (S := nonZeroDivisors ℤ), ?_⟩
  exact isLeftOreLocalization_numeratorRingHom isRegularSubmonoid_int.le_nonZeroDivisorsLeft

/-- The identity homomorphism on $\mathbb{Z}$ is not a right Ore localization at $\top$ because
$0 \in \top$ is not a unit. -/
lemma not_isRightOreLocalization_top_id_int :
    ¬ IsRightOreLocalization (⊤ : Submonoid ℤ) (RingHom.id ℤ) :=
  fun hh ↦ not_isUnit_zero (hh.isUnit ⟨0, Submonoid.mem_top 0⟩)

/-- Negative non-tautology witness for `OreLocalization.IsRightOreLocalization` on $\mathbb{Z}$. -/
lemma exists_not_isRightOreLocalization :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S) (h : ℤ →+* ℤ), ¬ IsRightOreLocalization S h :=
  ⟨⊤, ⟨⟨⟨0, Submonoid.mem_top 0⟩, ⟨1, Submonoid.mem_top 1⟩, by decide⟩⟩, RingHom.id ℤ,
    not_isRightOreLocalization_top_id_int⟩

end CanonicalOreLocalization

section UniversalAndPreservation

private lemma isNoetherianRing_of_forall_exists_unit_mul {A T : Type*} [Semiring A] [Semiring T]
    [IsNoetherianRing A] (f : A →+* T)
    (hf : ∀ t : T, ∃ (a : A) (u : Tˣ), (u : T) * t = f a) :
    IsNoetherianRing T := by
  have hle : ∀ I J : Ideal T, Ideal.comap f I ≤ Ideal.comap f J ↔ I ≤ J := by
    intro I J
    refine ⟨fun h t htI ↦ ?_, Ideal.comap_mono⟩
    rcases hf t with ⟨a, u, hut⟩
    have haJ : a ∈ Ideal.comap f J := h (by
      rw [Ideal.mem_comap, ← hut]
      exact I.mul_mem_left (u : T) htI)
    have ht_eq : t = ↑u⁻¹ * f a := by rw [← hut, ← mul_assoc, Units.inv_mul, one_mul]
    rw [ht_eq]
    exact J.mul_mem_left _ haJ
  rw [isNoetherianRing_iff, isNoetherian_iff]
  exact (OrderEmbedding.ofMapLEIff (Ideal.comap f) hle).wellFoundedGT

namespace IsLeftOreLocalization

section WithoutOreSet

variable {A T : Type*} [Ring A] [Ring T] {S : Submonoid A} {h : A →+* T}

/-- The monoid homomorphism $S \to T^\times$ induced by a left Ore localization $h : A \to T$. -/
noncomputable def unitMonoidHom (hh : IsLeftOreLocalization S h) : S →* Tˣ where
  toFun s := (hh.isUnit s).unit
  map_one' := Units.ext h.map_one
  map_mul' s₁ s₂ := Units.ext (h.map_mul s₁ s₂)

/-- Definitional unfolding of `OreLocalization.IsLeftOreLocalization.unitMonoidHom`. -/
lemma unitMonoidHom_def (hh : IsLeftOreLocalization S h) :
    hh.unitMonoidHom =
      { toFun := fun s ↦ (hh.isUnit s).unit
        map_one' := Units.ext h.map_one
        map_mul' := fun s₁ s₂ ↦ Units.ext (h.map_mul s₁ s₂) } :=
  rfl

/-- Evaluating `unitMonoidHom` at $s \in S$ yields `(hh.isUnit s).unit` in $T^\times$. -/
lemma unitMonoidHom_apply (hh : IsLeftOreLocalization S h) (s : S) :
    hh.unitMonoidHom s = (hh.isUnit s).unit :=
  rfl

/-- Coercing `unitMonoidHom` at $s \in S$ to $T$ recovers $h(s)$. -/
@[simp, grind =]
lemma coe_unitMonoidHom (hh : IsLeftOreLocalization S h) (s : S) :
    ((hh.unitMonoidHom s : Tˣ) : T) = h s :=
  (hh.isUnit s).unit_spec

/-- Domain preservation under left Ore localization: if $A$ is a domain and $h : A \to T$ is a
left Ore localization of $A$ at $S$, then $T$ is a domain. -/
theorem isDomain [IsDomain A] (hh : IsLeftOreLocalization S h) : IsDomain T := by
  have : Nontrivial T := ⟨⟨0, 1, fun h01 ↦
    zero_ne_one (hh.injective (by rw [map_zero, map_one, h01]))⟩⟩
  have : NoZeroDivisors T := ⟨by
    intro t₁ t₂ ht
    rcases hh.exists_mul_eq t₁ with ⟨a₁, s₁, hs₁⟩
    rcases hh.exists_mul_eq t₂ with ⟨a₂, s₂, hs₂⟩
    rcases hh.exists_mul_eq (h a₁ * ↑(hh.unitMonoidHom s₂)⁻¹) with ⟨a', s', hs'⟩
    have hcomm : h s' * h a₁ = h a' * h s₂ := by
      have := congr_arg (· * (hh.unitMonoidHom s₂ : T)) hs'
      rw [mul_assoc (h s'), mul_assoc (h a₁), Units.inv_mul, mul_one,
        hh.coe_unitMonoidHom s₂] at this
      exact this
    have ha₁t₂ : h a₁ * t₂ = 0 := by
      rw [← hs₁, mul_assoc, ht, mul_zero]
    have ha'a₂ : h (a' * a₂) = 0 := by
      rw [map_mul, ← hs₂, ← mul_assoc, ← hcomm, mul_assoc, ha₁t₂, mul_zero]
    rcases mul_eq_zero.mp (hh.injective (ha'a₂.trans h.map_zero.symm)) with ha' | ha₂
    · left
      have hsa₁ : h s' * h a₁ = 0 := by rw [hcomm, ha', map_zero, zero_mul]
      have ha₁ : h a₁ = 0 := (hh.isUnit s').mul_right_eq_zero.mp hsa₁
      exact (hh.isUnit s₁).mul_right_eq_zero.mp (hs₁.trans ha₁)
    · right
      have hst₂ : h s₂ * t₂ = 0 := by rw [hs₂, ha₂, map_zero]
      exact (hh.isUnit s₂).mul_right_eq_zero.mp hst₂⟩
  exact {}

/-- Left Noetherian preservation under left Ore localization: if $A$ is a left Noetherian ring and
$h : A \to T$ is a left Ore localization of $A$ at $S$, then $T$ is a left Noetherian ring. -/
theorem isNoetherianRing [IsNoetherianRing A] (hh : IsLeftOreLocalization S h) :
    IsNoetherianRing T :=
  isNoetherianRing_of_forall_exists_unit_mul h fun t ↦ by
    rcases hh.exists_mul_eq t with ⟨a, s, hst⟩
    exact ⟨a, hh.unitMonoidHom s, by rw [hh.coe_unitMonoidHom, hst]⟩

/-- Simultaneous left and right Ore localization: any left Ore localization $h : A \to T$ at a
submonoid $S \subseteq A$ that also satisfies `SatisfiesRightOre S` is simultaneously a right Ore
localization of $A$ at $S$. -/
theorem isRightOreLocalization (hh : IsLeftOreLocalization S h) (hore : SatisfiesRightOre S) :
    IsRightOreLocalization S h := by
  refine ⟨hh.injective, hh.isUnit, fun t ↦ ?_⟩
  obtain ⟨a, s, hst⟩ := hh.exists_mul_eq t
  obtain ⟨a', s', has⟩ := hore a s
  refine ⟨a', s', (hh.isUnit s).mul_left_cancel ?_⟩
  calc
    h s * (t * h s') = (h s * t) * h s' := (mul_assoc _ _ _).symm
    _ = h a * h s' := by rw [hst]
    _ = h s * h a' := by rw [← map_mul, has, map_mul]

/-- Common left denominator clearing for finite tuples `Fin n → T` in a left Ore localization. -/
theorem exists_common_left_denom (hh : IsLeftOreLocalization S h) :
    ∀ {n : ℕ} (w : Fin n → T), ∃ (s : S) (a : Fin n → A), ∀ i, h s * w i = h (a i)
  | 0, _ => ⟨1, Fin.elim0, fun i ↦ i.elim0⟩
  | n + 1, w => by
    obtain ⟨s₁, a₁, ha₁⟩ := hh.exists_common_left_denom (fun i : Fin n ↦ w i.castSucc)
    obtain ⟨b, s₂, hb⟩ := hh.exists_mul_eq (h s₁ * w (Fin.last n))
    refine ⟨s₂ * s₁, Fin.snoc (fun i ↦ (s₂ : A) * a₁ i) b, Fin.lastCases ?_ fun i ↦ ?_⟩
    · simp only [Fin.snoc_last, Submonoid.coe_mul, map_mul, mul_assoc, hb]
    · simp only [Fin.snoc_castSucc, Submonoid.coe_mul, map_mul, mul_assoc, ha₁ i]

/-- Common left denominator clearing over an arbitrary `Finset` in a left Ore localization. -/
theorem exists_common_left_denom_finset {ι : Type*} (hh : IsLeftOreLocalization S h)
    (I : Finset ι) (w : ι → T) :
    ∃ (s : S) (a : ι → A), ∀ i ∈ I, h s * w i = h (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ 0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert j J hj ih =>
    obtain ⟨s₁, a₁, ha₁⟩ := ih
    obtain ⟨b, s₂, hb⟩ := hh.exists_mul_eq (h s₁ * w j)
    refine ⟨s₂ * s₁, fun i ↦ if i = j then b else (s₂ : A) * a₁ i, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiJ
    · simp only [↓reduceIte, Submonoid.coe_mul, map_mul, mul_assoc, hb]
    · have hij : i ≠ j := fun heq ↦ hj (heq ▸ hiJ)
      simp only [hij, ↓reduceIte, Submonoid.coe_mul, map_mul, mul_assoc, ha₁ i hiJ]

end WithoutOreSet

section WithOreSet

variable {A T : Type*} [Ring A] [Ring T] {S : Submonoid A} [OreSet S] {h : A →+* T}

/-- The canonical ring homomorphism $A[S^{-1}] \to T$ induced by the universal property of left Ore
localization for any left Ore localization $h : A \to T$ of $A$ at $S$. -/
noncomputable def toTargetHom (hh : IsLeftOreLocalization S h) : A[S⁻¹] →+* T :=
  universalHom h hh.unitMonoidHom fun s ↦ (hh.coe_unitMonoidHom s).symm

/-- Definitional unfolding of `OreLocalization.IsLeftOreLocalization.toTargetHom` in terms of
`OreLocalization.universalHom`. -/
lemma toTargetHom_def (hh : IsLeftOreLocalization S h) :
    hh.toTargetHom =
      universalHom h hh.unitMonoidHom (fun s ↦ (hh.coe_unitMonoidHom s).symm) :=
  rfl

/-- Evaluating `toTargetHom` on a left Ore fraction $a /_{\mathrm{o}} s$ yields
$h(s)^{-1} h(a)$. -/
@[simp, grind =]
lemma toTargetHom_oreDiv (hh : IsLeftOreLocalization S h) (a : A) (s : S) :
    hh.toTargetHom (a /ₒ s) = ↑(hh.unitMonoidHom s)⁻¹ * h a :=
  universalHom_apply h hh.unitMonoidHom (fun s ↦ (hh.coe_unitMonoidHom s).symm)

/-- Evaluating `toTargetHom` on `numeratorRingHom a` recovers $h(a)$ for all $a \in A$. -/
lemma toTargetHom_numeratorRingHom (hh : IsLeftOreLocalization S h) (a : A) :
    hh.toTargetHom (numeratorRingHom a) = h a := by
  rw [numeratorRingHom_apply, toTargetHom_oreDiv, map_one, inv_one, Units.val_one, one_mul]

/-- Universal isomorphism of left Ore localizations: any left Ore localization $h : A \to T$ of $A$
at $S$ is canonically ring-isomorphic to $A[S^{-1}]$. -/
noncomputable def ringEquiv (hh : IsLeftOreLocalization S h) : A[S⁻¹] ≃+* T :=
  RingEquiv.ofBijective hh.toTargetHom ⟨by
    refine (injective_iff_map_eq_zero hh.toTargetHom).mpr (OreLocalization.ind fun a s h0 ↦ ?_)
    rw [toTargetHom_oreDiv] at h0
    have ha : h a = 0 := (Units.isUnit _).mul_right_eq_zero.mp h0
    rw [hh.injective (ha.trans h.map_zero.symm), zero_oreDiv],
    fun t ↦ by
      rcases hh.exists_mul_eq t with ⟨a, s, hst⟩
      refine ⟨a /ₒ s, ?_⟩
      rw [toTargetHom_oreDiv, ← hst, ← hh.coe_unitMonoidHom s, ← mul_assoc,
        Units.inv_mul, one_mul]⟩

/-- Definitional characterization of the underlying ring homomorphism of `ringEquiv`. -/
lemma ringEquiv_def (hh : IsLeftOreLocalization S h) :
    (hh.ringEquiv : A[S⁻¹] →+* T) = hh.toTargetHom :=
  rfl

/-- The underlying ring homomorphism of `ringEquiv` is `toTargetHom`. -/
lemma toRingHom_ringEquiv (hh : IsLeftOreLocalization S h) :
    hh.ringEquiv.toRingHom = hh.toTargetHom :=
  rfl

/-- Evaluating `ringEquiv` at $q \in A[S^{-1}]$ agrees with `toTargetHom` at $q$. -/
lemma ringEquiv_apply (hh : IsLeftOreLocalization S h) (q : A[S⁻¹]) :
    hh.ringEquiv q = hh.toTargetHom q :=
  rfl

/-- Evaluating `ringEquiv` on a left Ore fraction $a /_{\mathrm{o}} s$ yields $h(s)^{-1} h(a)$. -/
@[simp, grind =]
lemma ringEquiv_oreDiv (hh : IsLeftOreLocalization S h) (a : A) (s : S) :
    hh.ringEquiv (a /ₒ s) = ↑(hh.unitMonoidHom s)⁻¹ * h a :=
  hh.toTargetHom_oreDiv a s

/-- Evaluating `ringEquiv` on `numeratorRingHom a` recovers $h(a)$ for all $a \in A$. -/
lemma ringEquiv_numeratorRingHom (hh : IsLeftOreLocalization S h) (a : A) :
    hh.ringEquiv (numeratorRingHom a) = h a :=
  hh.toTargetHom_numeratorRingHom a

/-- Applying `ringEquiv.symm` to `toTargetHom q` recovers $q$. -/
@[simp, grind =]
lemma ringEquiv_symm_toTargetHom (hh : IsLeftOreLocalization S h) (q : A[S⁻¹]) :
    hh.ringEquiv.symm (hh.toTargetHom q) = q :=
  hh.ringEquiv.symm_apply_apply q

/-- Applying `ringEquiv.symm` to $h(a)$ recovers `numeratorRingHom a` in $A[S^{-1}]$. -/
@[simp, grind =]
lemma ringEquiv_symm_map (hh : IsLeftOreLocalization S h) (a : A) :
    hh.ringEquiv.symm (h a) = numeratorRingHom a := by
  rw [← hh.toTargetHom_numeratorRingHom a, hh.ringEquiv_symm_toTargetHom]

/-- Evaluating `ringEquiv.symm` on $h(s)^{-1} h(a)$ recovers the left Ore fraction
$a /_{\mathrm{o}} s$. -/
@[simp, grind =]
lemma ringEquiv_symm_inv_unitMonoidHom_mul (hh : IsLeftOreLocalization S h) (a : A) (s : S) :
    hh.ringEquiv.symm (↑(hh.unitMonoidHom s)⁻¹ * h a) = a /ₒ s := by
  rw [← hh.toTargetHom_oreDiv a s, hh.ringEquiv_symm_toTargetHom]

/-- If $h(s) t = h(a)$ in a left Ore localization, then `ringEquiv.symm` maps $t$ to
$a /_{\mathrm{o}} s$. -/
lemma ringEquiv_symm_eq_oreDiv (hh : IsLeftOreLocalization S h) {t : T} {a : A} {s : S}
    (hst : h s * t = h a) :
    hh.ringEquiv.symm t = a /ₒ s := by
  apply hh.ringEquiv.injective
  rw [RingEquiv.apply_symm_apply, hh.ringEquiv_oreDiv, ← hst, ← hh.coe_unitMonoidHom s,
    ← mul_assoc, Units.inv_mul, one_mul]

end WithOreSet

end IsLeftOreLocalization

namespace IsRightOreLocalization

variable {A T : Type*} [Ring A] [Ring T] {S : Submonoid A} {h : A →+* T}

/-- Common right denominator clearing for finite tuples `Fin n → T` in a right Ore localization. -/
theorem exists_common_right_denom (hh : IsRightOreLocalization S h) :
    ∀ {n : ℕ} (w : Fin n → T), ∃ (s : S) (a : Fin n → A), ∀ i, w i * h s = h (a i)
  | 0, _ => ⟨1, Fin.elim0, fun i ↦ i.elim0⟩
  | n + 1, w => by
    obtain ⟨s₁, a₁, ha₁⟩ := hh.exists_common_right_denom (fun i : Fin n ↦ w i.castSucc)
    obtain ⟨b, s₂, hb⟩ := hh.exists_mul_eq (w (Fin.last n) * h s₁)
    refine ⟨s₁ * s₂, Fin.snoc (fun i ↦ a₁ i * (s₂ : A)) b, Fin.lastCases ?_ fun i ↦ ?_⟩
    · simp only [Fin.snoc_last, Submonoid.coe_mul, map_mul, ← mul_assoc, hb]
    · simp only [Fin.snoc_castSucc, Submonoid.coe_mul, map_mul, ← mul_assoc, ha₁ i]

/-- Common right denominator clearing over an arbitrary `Finset` in a right Ore localization. -/
theorem exists_common_right_denom_finset {ι : Type*} (hh : IsRightOreLocalization S h)
    (I : Finset ι) (w : ι → T) :
    ∃ (s : S) (a : ι → A), ∀ i ∈ I, w i * h s = h (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ 0, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | @insert j J hj ih =>
    obtain ⟨s₁, a₁, ha₁⟩ := ih
    obtain ⟨b, s₂, hb⟩ := hh.exists_mul_eq (w j * h s₁)
    refine ⟨s₁ * s₂, fun i ↦ if i = j then b else a₁ i * (s₂ : A), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiJ
    · simp only [↓reduceIte, Submonoid.coe_mul, map_mul, ← mul_assoc, hb]
    · have hij : i ≠ j := fun heq ↦ hj (heq ▸ hiJ)
      simp only [hij, ↓reduceIte, Submonoid.coe_mul, map_mul, ← mul_assoc, ha₁ i hiJ]

end IsRightOreLocalization

/-- Positive non-vacuity witness for `OreLocalization.IsRightOreLocalization` on $\mathbb{Z}$ at
$\mathbb{Z}^0$. -/
lemma exists_isRightOreLocalization :
    ∃ (S : Submonoid ℤ) (_ : Nontrivial S) (T : Type) (_ : Ring T) (_ : Nontrivial T)
      (h : ℤ →+* T), IsRightOreLocalization S h := by
  let _ : OreSet (nonZeroDivisors ℤ) :=
    oreSetOfRegularAndLeftOre isRegularSubmonoid_int satisfiesLeftOre_int
  refine ⟨nonZeroDivisors ℤ, nontrivial_nonZeroDivisors_int,
    ℤ[(nonZeroDivisors ℤ)⁻¹], inferInstance, inferInstance,
    numeratorRingHom (S := nonZeroDivisors ℤ), ?_⟩
  exact (isLeftOreLocalization_numeratorRingHom
    isRegularSubmonoid_int.le_nonZeroDivisorsLeft).isRightOreLocalization satisfiesRightOre_int

section OreLocalizationRingProperties

variable {A : Type*} [Ring A]

/-- In a domain $A$, any submonoid $S \subseteq A$ with $0 \notin S$ is a regular submonoid. -/
lemma isRegularSubmonoid_of_zero_notMem {S : Submonoid A} [IsDomain A] (h0 : (0 : A) ∉ S) :
    IsRegularSubmonoid S :=
  fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun (hx0 : x = 0) ↦ h0 (hx0 ▸ hx)

section WithOreSet

variable {S : Submonoid A} [OreSet S]

/-- Domain preservation for `OreLocalization`: if $A$ is a domain and $S \subseteq A$ is a regular
left Ore submonoid, then $A[S^{-1}]$ is a domain. -/
theorem isDomain_of_isRegularSubmonoid [IsDomain A] (hreg : IsRegularSubmonoid S) :
    IsDomain A[S⁻¹] :=
  (isLeftOreLocalization_numeratorRingHom hreg.le_nonZeroDivisorsLeft).isDomain

/-- Domain preservation for `OreLocalization`: if $A$ is a domain and $S \subseteq A$ is a left Ore
submonoid with $0 \notin S$, then $A[S^{-1}]$ is a domain. -/
theorem isDomain_of_zero_notMem [IsDomain A] (h0 : (0 : A) ∉ S) :
    IsDomain A[S⁻¹] :=
  isDomain_of_isRegularSubmonoid (isRegularSubmonoid_of_zero_notMem h0)

/-- Left Noetherian preservation for `OreLocalization`: if $A$ is a left Noetherian ring and
$S \subseteq A$ satisfies `OreLocalization.OreSet`, then $A[S^{-1}]$ is a left Noetherian ring. -/
instance instIsNoetherianRing [IsNoetherianRing A] : IsNoetherianRing A[S⁻¹] :=
  isNoetherianRing_of_forall_exists_unit_mul (numeratorRingHom (S := S)) <|
    OreLocalization.ind fun a s ↦ ⟨a, numeratorUnit s, numeratorRingHom_mul_oreDiv a s⟩

end WithOreSet

/-- Two-sided non-zero-divisors are preserved and reflected under `MulOpposite.op`. -/
@[simp, grind =]
theorem mem_nonZeroDivisors_mulOpposite_iff {x : A} :
    MulOpposite.op x ∈ (Aᵐᵒᵖ)⁰ ↔ x ∈ A⁰ := by
  simp only [mem_nonZeroDivisors_iff, MulOpposite.forall, ← MulOpposite.op_mul,
    MulOpposite.op_eq_zero_iff]
  exact and_comm

/-- The regular submonoid $A^0$ satisfies the right Ore condition in $A$ if and only if
$(A^{\mathrm{op}})^0$ satisfies the left Ore condition in $A^{\mathrm{op}}$. -/
theorem satisfiesRightOre_nonZeroDivisors_iff_satisfiesLeftOre_op :
    SatisfiesRightOre A⁰ ↔ SatisfiesLeftOre (Aᵐᵒᵖ)⁰ := by
  refine ⟨fun h a s ↦ ?_, fun h a s ↦ ?_⟩
  · obtain ⟨a', s', heq⟩ := h a.unop ⟨s.val.unop, mem_nonZeroDivisors_mulOpposite_iff.mp s.property⟩
    exact ⟨MulOpposite.op a', ⟨MulOpposite.op s'.val,
      mem_nonZeroDivisors_mulOpposite_iff.mpr s'.property⟩,
      MulOpposite.unop_injective (by simpa using heq)⟩
  · obtain ⟨a', s', heq⟩ := h (MulOpposite.op a)
      ⟨MulOpposite.op s.val, mem_nonZeroDivisors_mulOpposite_iff.mpr s.property⟩
    exact ⟨a'.unop, ⟨s'.val.unop, mem_nonZeroDivisors_mulOpposite_iff.mp s'.property⟩,
      by simpa using congr_arg MulOpposite.unop heq⟩

end OreLocalizationRingProperties

end UniversalAndPreservation

end OreLocalization
