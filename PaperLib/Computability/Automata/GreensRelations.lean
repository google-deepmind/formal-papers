/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Positive Semigroup Powers, Idempotent Power, Division, and Green's Relations

Under standard Lean axioms, this module develops the foundational semigroup and monoid structure
theory underlying algebraic automata theory (Eilenberg, 1976; Pin, 1986; Tesson–Thérien, 2002):

1. **Positive semigroup powers and the idempotent power (`PaperLib.Semigroup.powSucc`,
   `PaperLib.Semigroup.idempotentPower`, `PaperLib.Semigroup.Corner`)**: for every finite semigroup
   `S`, there exists a smallest positive integer `ω = idempotentPower S` such that `s ^ ω` is
   idempotent for every `s : S`, any positive idempotent power of `s` equals `s ^ ω`, and every
   idempotent `e : S` defines a local corner monoid `e S e`.
2. **Semigroup and monoid division (`PaperLib.SemigroupDivides`, `PaperLib.MonoidDivides`)**:
   reflexivity, transitivity, homomorphism criteria, and preservation under direct products.
3. **Green's preorders and equivalences (`PaperLib.Monoid.LeR`, `LeL`, `LeJ`, `EqR`, `EqL`, `EqJ`,
   `EqH`) and equational classes `A`, `DA`, `J`**: proves Green's stability lemma in finite monoids
   (`LeR u v → EqJ u v → EqR u v` and its left dual), `H`-triviality of aperiodic finite monoids,
   the `DA` absorption identities `(x * y) ^ ω = (x * y) ^ ω * y * (x * y) ^ ω` and
   `(x * y * z) ^ ω = (x * y * z) ^ ω * y * (x * y * z) ^ ω`, `R`/`L`-class stability in `DA`, and
   equivalence of `IsJTrivial` with `J`-triviality.

## Main definitions

* `PaperLib.Semigroup.powSucc`, `PaperLib.Semigroup.idempotentPower`,
  `PaperLib.Semigroup.Corner`: positive powers `s ^ (n + 1)`, minimum universal idempotent exponent
  `ω ≥ 1`, and local corner monoid `e S e`.
* `PaperLib.SemigroupDivides`, `PaperLib.MonoidDivides`: semigroup and monoid division relations.
* `PaperLib.Monoid.LeR`, `PaperLib.Monoid.LeL`, `PaperLib.Monoid.LeJ`, `PaperLib.Monoid.EqR`,
  `PaperLib.Monoid.EqL`, `PaperLib.Monoid.EqJ`, `PaperLib.Monoid.EqH`: Green's preorders and
  equivalence relations.
* `PaperLib.Monoid.IsAperiodic`, `PaperLib.Monoid.IsDA`, `PaperLib.Monoid.IsJTrivial`: equational
  predicates defining aperiodic, `DA`, and `J`-trivial finite monoids.

## Main results

* `PaperLib.Semigroup.isIdempotentElem_powSucc_idempotentPower`,
  `PaperLib.Semigroup.idempotentPower_le`, `PaperLib.Monoid.pow_eq_pow_idempotentPower`: existence,
  minimality, and uniqueness of the idempotent power.
* `PaperLib.Monoid.eqR_of_leR_of_eqJ`, `PaperLib.Monoid.eqL_of_leL_of_eqJ`: Green's stability
  lemma in finite monoids.
* `PaperLib.Monoid.IsDA.pow_mul_mid`, `PaperLib.Monoid.eqR_mul_right_of_isDA`,
  `PaperLib.Monoid.eqL_mul_left_of_isDA`: middle-factor absorption and `R`/`L`-stability in `DA`.
* `PaperLib.Monoid.isJTrivial_iff_eq_of_eqJ`: equational characterization of `J`-trivial monoids.

## References

* S. Eilenberg, *Automata, Languages, and Machines*, Vol. B, Academic Press, 1976.
* J.-É. Pin, *Varieties of Formal Languages*, Plenum Press, 1986, ISBN 978-0-306-42294-2.
* P. Tesson and D. Thérien, *Diamonds are forever: the variety DA*, in *Semigroups, Algorithms,
  Automata and Languages*, World Scientific, 2002, pp. 475–499,
  `doi:10.1142/9789812776884_0021`.
* Nathan Grosshans, Pierre McKenzie, Luc Segoufin, *Tameness and the power of programs over
  monoids in DA*, arXiv:2101.07495 (2022) (source licensed under CC BY 4.0).

## Tags

idempotent power, semigroup division, monoid division, Green's relations, aperiodic monoid, DA
-/

public section

namespace PaperLib

/-! ### 1. Positive Semigroup Powers and Idempotent Power -/

namespace Semigroup

section Powers

variable {S T : Type*} [Semigroup S] [Semigroup T]

/-- Positive power `s ^ (n + 1)` in a semigroup, indexed so `powSucc s 0 = s` and
`powSucc s (n + 1) = powSucc s n * s`. -/
@[expose]
def powSucc (s : S) : ℕ → S
  | 0 => s
  | n + 1 => powSucc s n * s

@[simp]
theorem powSucc_zero (s : S) : powSucc s 0 = s :=
  rfl

@[simp]
theorem powSucc_succ (s : S) (n : ℕ) : powSucc s (n + 1) = powSucc s n * s :=
  rfl

/-- `s * powSucc s n = powSucc s n * s` in any semigroup. -/
theorem mul_powSucc_comm (s : S) : ∀ n : ℕ, s * powSucc s n = powSucc s n * s
  | 0 => rfl
  | n + 1 => by rw [powSucc_succ, ← mul_assoc, mul_powSucc_comm s n]

/-- Addition law `s ^ ((m + 1) + (n + 1)) = s ^ (m + 1) * s ^ (n + 1)` for `powSucc`. -/
theorem powSucc_add (s : S) (m : ℕ) : ∀ n : ℕ, powSucc s (m + n + 1) = powSucc s m * powSucc s n
  | 0 => rfl
  | n + 1 => by
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, powSucc_succ, powSucc_add s m n,
      mul_assoc, ← powSucc_succ]

/-- Iterated positive power `(s ^ (a + 1)) ^ (b + 1) = s ^ ((a + 1) * (b + 1))`. -/
theorem powSucc_powSucc (s : S) (a : ℕ) :
    ∀ b : ℕ, powSucc (powSucc s a) b = powSucc s ((a + 1) * (b + 1) - 1)
  | 0 => by simp
  | b + 1 => by
    rw [powSucc_succ, powSucc_powSucc s a b, ← powSucc_add]
    congr 1
    have hpos : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
    have hmul : (a + 1) * (b + 1 + 1) = (a + 1) * (b + 1) + (a + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- In a monoid, `powSucc x n` coincides with `x ^ (n + 1)`. -/
@[simp]
theorem powSucc_eq_pow {M : Type*} [Monoid M] (x : M) : ∀ n : ℕ, powSucc x n = x ^ (n + 1)
  | 0 => (pow_one x).symm
  | n + 1 => by rw [powSucc_succ, powSucc_eq_pow x n, ← pow_succ]

/-- Multiplicative homomorphisms preserve `powSucc`. -/
theorem map_powSucc {F : Type*} [FunLike F S T] [MulHomClass F S T] (f : F) (s : S) :
    ∀ n : ℕ, f (powSucc s n) = powSucc (f s) n
  | 0 => rfl
  | n + 1 => by rw [powSucc_succ, map_mul, map_powSucc f s n, powSucc_succ]

/-- Positive powers of an idempotent element equal the element itself. -/
theorem powSucc_eq_self_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    ∀ n : ℕ, powSucc e n = e
  | 0 => rfl
  | n + 1 => by
    rw [powSucc_succ, powSucc_eq_self_of_isIdempotentElem he n]
    exact he

private lemma powSucc_period {s : S} {i p : ℕ} (h : powSucc s i = powSucc s (i + p)) :
    ∀ {n : ℕ}, i ≤ n → powSucc s (n + p) = powSucc s n := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simpa using h.symm
  | succ d ih =>
    have hle : i ≤ i + d := Nat.le_add_right i d
    calc
      powSucc s (i + (d + 1) + p) = powSucc s (i + d + p) * s := by
        rw [show i + (d + 1) + p = (i + d + p) + 1 by omega, powSucc_succ]
      _ = powSucc s (i + d) * s := by rw [ih hle]
      _ = powSucc s (i + (d + 1)) := by
        rw [show i + (d + 1) = (i + d) + 1 by omega, powSucc_succ]

private lemma powSucc_mul_period {s : S} {i p : ℕ} (h : powSucc s i = powSucc s (i + p))
    {n : ℕ} (hn : i ≤ n) : ∀ q : ℕ, powSucc s (n + q * p) = powSucc s n
  | 0 => by simp
  | q + 1 => by
    have hstep : n + (q + 1) * p = (n + q * p) + p := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    rw [hstep, powSucc_period h (Nat.le_add_right_of_le hn), powSucc_mul_period h hn q]

end Powers

section IdempotentPower

variable (S : Type*) [Semigroup S] [Finite S]

private lemma exists_idempotentPower :
    ∃ k : ℕ, 0 < k ∧ ∀ s : S, IsIdempotentElem (powSucc s (k - 1)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let m := Fintype.card S
  refine ⟨m.factorial, Nat.factorial_pos m, fun s ↦ ?_⟩
  have hlt : Fintype.card S < Fintype.card (Fin (m + 1)) := by simp [m]
  obtain ⟨a, b, hab, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (m + 1) ↦ powSucc s j) hlt
  have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
  obtain ⟨i, j, hij, hjm, hijEq⟩ :
      ∃ i j : ℕ, i < j ∧ j ≤ m ∧ powSucc s i = powSucc s j := by
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact ⟨a, b, hlt', Nat.lt_succ_iff.mp b.isLt, hEq⟩
    · exact ⟨b, a, hgt', Nat.lt_succ_iff.mp a.isLt, hEq.symm⟩
  let p := j - i
  have hp_pos : 0 < p := by omega
  have hp_le : p ≤ m := by omega
  have hper : powSucc s i = powSucc s (i + p) := by
    simpa [p, Nat.add_sub_of_le (Nat.le_of_lt hij)] using hijEq
  let ω := m.factorial
  have hω_pos : 0 < ω := Nat.factorial_pos m
  have hm_le : m ≤ ω := Nat.self_le_factorial m
  have hi_le : i ≤ ω - 1 := by omega
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hp_pos hp_le
  have hω_eq : ω = q * p := by
    dsimp [ω]
    rw [hq, Nat.mul_comm]
  change powSucc s (ω - 1) * powSucc s (ω - 1) = powSucc s (ω - 1)
  rw [← powSucc_add, show (ω - 1) + (ω - 1) + 1 = (ω - 1) + q * p by omega]
  exact powSucc_mul_period hper hi_le q

/-- The **idempotent power** `ω` of a finite semigroup `S`: the minimum positive integer `k > 0`
such that `s ^ k` (`powSucc s (k - 1)`) is idempotent for every `s : S`. -/
noncomputable def idempotentPower : ℕ := by
  classical
  exact Nat.find (exists_idempotentPower S)

/-- The idempotent power of any finite semigroup is strictly positive. -/
theorem idempotentPower_pos : 0 < idempotentPower S := by
  classical
  unfold idempotentPower
  exact (Nat.find_spec (exists_idempotentPower S)).1

/-- Raising any element `s : S` to `idempotentPower S` yields an idempotent element. -/
theorem isIdempotentElem_powSucc_idempotentPower (s : S) :
    IsIdempotentElem (powSucc s (idempotentPower S - 1)) := by
  classical
  unfold idempotentPower
  exact (Nat.find_spec (exists_idempotentPower S)).2 s

/-- `idempotentPower S` is minimal among all positive universal idempotent exponents of `S`. -/
theorem idempotentPower_le {k : ℕ} (hk : 0 < k)
    (h : ∀ s : S, IsIdempotentElem (powSucc s (k - 1))) : idempotentPower S ≤ k := by
  classical
  unfold idempotentPower
  exact Nat.find_min' (exists_idempotentPower S) ⟨hk, h⟩

variable {S}

/-- Any positive power of `s` that is idempotent equals the canonical idempotent power
`powSucc s (idempotentPower S - 1)`. -/
theorem powSucc_eq_powSucc_idempotentPower {k : ℕ} (hk : 0 < k) (s : S)
    (hs : IsIdempotentElem (powSucc s (k - 1))) :
    powSucc s (k - 1) = powSucc s (idempotentPower S - 1) := by
  have hω : 0 < idempotentPower S := idempotentPower_pos S
  have he₂ : IsIdempotentElem (powSucc s (idempotentPower S - 1)) :=
    isIdempotentElem_powSucc_idempotentPower S s
  have h1 : powSucc (powSucc s (k - 1)) (idempotentPower S - 1) = powSucc s (k - 1) :=
    powSucc_eq_self_of_isIdempotentElem hs _
  have h2 : powSucc (powSucc s (idempotentPower S - 1)) (k - 1) =
      powSucc s (idempotentPower S - 1) :=
    powSucc_eq_self_of_isIdempotentElem he₂ _
  rw [powSucc_powSucc, Nat.sub_add_cancel hk, Nat.sub_add_cancel hω] at h1
  rw [powSucc_powSucc, Nat.sub_add_cancel hω, Nat.sub_add_cancel hk, Nat.mul_comm] at h2
  exact h1.symm.trans h2

/-- The corner subsemigroup `e S e = {x : S // e * x = x ∧ x * e = x}` attached to an idempotent
`e` in a semigroup `S`, which forms a monoid with identity `e`. -/
@[ext]
structure Corner {T : Type*} [Semigroup T] (e : T) (_he : IsIdempotentElem e) where
  /-- Underlying element of `T`. -/
  val : T
  /-- Left absorption `e * val = val`. -/
  mul_left : e * val = val
  /-- Right absorption `val * e = val`. -/
  mul_right : val * e = val

namespace Corner

variable {T : Type*} [Semigroup T] {e : T} {he : IsIdempotentElem e}

instance instMonoid : Monoid (Corner e he) where
  mul a b := ⟨a.val * b.val, by rw [← mul_assoc, a.mul_left], by rw [mul_assoc, b.mul_right]⟩
  one := ⟨e, he, he⟩
  mul_assoc a b c := by ext; exact mul_assoc a.val b.val c.val
  one_mul a := by ext; exact a.mul_left
  mul_one a := by ext; exact a.mul_right

@[simp]
theorem val_one : (1 : Corner e he).val = e := by
  change (⟨e, he, he⟩ : Corner e he).val = e
  rfl

@[simp]
theorem val_mul (a b : Corner e he) : (a * b).val = a.val * b.val :=
  rfl

instance instFinite [Finite T] : Finite (Corner e he) :=
  Finite.of_injective (fun x : Corner e he ↦ x.val) fun _ _ h ↦ Corner.ext h

/-- Projecting `x : T` into the corner monoid `e T e` via `x ↦ e * x * e`. -/
@[expose]
def compress (he : IsIdempotentElem e) (x : T) : Corner e he where
  val := e * x * e
  mul_left := by
    have he' : e * e = e := he
    rw [← mul_assoc, ← mul_assoc, he']
  mul_right := by
    have he' : e * e = e := he
    rw [mul_assoc, he']

@[simp]
theorem val_compress (he : IsIdempotentElem e) (x : T) : (compress he x).val = e * x * e :=
  rfl

end Corner

end IdempotentPower

end Semigroup

/-! ### 2. Semigroup and Monoid Division -/

/-- A semigroup `S` **divides** a semigroup `T` if `S` is a surjective multiplicative image of a
subsemigroup of `T`. -/
@[expose]
def SemigroupDivides (S T : Type*) [Semigroup S] [Semigroup T] : Prop :=
  ∃ (U : Subsemigroup T) (f : U →ₙ* S), Function.Surjective f

/-- A monoid `M` **divides** a monoid `N` if `M` is a surjective monoid-homomorphic image of a
submonoid of `N`. -/
@[expose]
def MonoidDivides (M N : Type*) [Monoid M] [Monoid N] : Prop :=
  ∃ (U : Submonoid N) (f : U →* M), Function.Surjective f

namespace SemigroupDivides

/-- Semigroup division is reflexive. -/
theorem refl (S : Type*) [Semigroup S] : SemigroupDivides S S :=
  ⟨⊤, { toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl }, fun s ↦ ⟨⟨s, trivial⟩, rfl⟩⟩

variable {S T W : Type*} [Semigroup S] [Semigroup T] [Semigroup W]

/-- Semigroup division is transitive. -/
theorem trans (h₁ : SemigroupDivides S T) (h₂ : SemigroupDivides T W) :
    SemigroupDivides S W := by
  rcases h₁ with ⟨U₁, f₁, hf₁⟩
  rcases h₂ with ⟨U₂, f₂, hf₂⟩
  let U₃ : Subsemigroup W :=
    { carrier := {w : W | ∃ hw : w ∈ U₂, f₂ ⟨w, hw⟩ ∈ U₁}
      mul_mem' := by
        rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
        refine ⟨U₂.mul_mem ha hb, ?_⟩
        change f₂ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ U₁
        rw [map_mul]
        exact U₁.mul_mem hfa hfb }
  let f₃ : U₃ →ₙ* S :=
    { toFun := fun w ↦ f₁ ⟨f₂ ⟨w.val, w.property.1⟩, w.property.2⟩
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        congr 1
        ext
        exact map_mul f₂ ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩ }
  refine ⟨U₃, f₃, fun s ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hf₁ s
  obtain ⟨w, hw⟩ := hf₂ t.val
  refine ⟨⟨w.val, w.property, ?_⟩, ?_⟩
  · rw [hw]; exact t.property
  · simp only [f₃, MulHom.coe_mk]
    congr 1
    ext
    exact hw

/-- A surjective semigroup homomorphism `T →ₙ* S` witnesses `SemigroupDivides S T`. -/
theorem of_surjective (f : T →ₙ* S) (hf : Function.Surjective f) : SemigroupDivides S T :=
  ⟨⊤, { toFun := fun t ↦ f t.val, map_mul' := fun a b ↦ map_mul f a.val b.val }, fun s ↦
    let ⟨t, ht⟩ := hf s
    ⟨⟨t, trivial⟩, ht⟩⟩

/-- An injective semigroup homomorphism `S →ₙ* T` witnesses `SemigroupDivides S T`. -/
theorem of_injective (f : S →ₙ* T) (hf : Function.Injective f) : SemigroupDivides S T := by
  classical
  let U : Subsemigroup T :=
    { carrier := Set.range f
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, map_mul f a b⟩ }
  let g : U →ₙ* S :=
    { toFun := fun u ↦ Classical.choose u.property
      map_mul' := fun u v ↦ hf <| by
        rw [map_mul, Classical.choose_spec (U.mul_mem u.property v.property),
          Classical.choose_spec u.property, Classical.choose_spec v.property] }
  refine ⟨U, g, fun s ↦
    ⟨⟨f s, s, rfl⟩, hf (Classical.choose_spec (⟨s, rfl⟩ : f s ∈ Set.range f))⟩⟩

/-- Isomorphic semigroups divide each other. -/
theorem of_mulEquiv (e : S ≃* T) : SemigroupDivides S T :=
  of_injective e.toMulHom e.injective

/-- Semigroup division is preserved by binary direct products. -/
theorem prodMap {S₁ T₁ S₂ T₂ : Type*} [Semigroup S₁] [Semigroup T₁] [Semigroup S₂]
    [Semigroup T₂] (h₁ : SemigroupDivides S₁ T₁) (h₂ : SemigroupDivides S₂ T₂) :
    SemigroupDivides (S₁ × S₂) (T₁ × T₂) := by
  rcases h₁ with ⟨U₁, f₁, hf₁⟩
  rcases h₂ with ⟨U₂, f₂, hf₂⟩
  let U : Subsemigroup (T₁ × T₂) :=
    { carrier := {p | p.1 ∈ U₁ ∧ p.2 ∈ U₂}
      mul_mem' := fun ha hb ↦ ⟨U₁.mul_mem ha.1 hb.1, U₂.mul_mem ha.2 hb.2⟩ }
  let f : U →ₙ* S₁ × S₂ :=
    { toFun := fun p ↦ (f₁ ⟨p.val.1, p.property.1⟩, f₂ ⟨p.val.2, p.property.2⟩)
      map_mul' := fun a b ↦ by
        ext
        · exact map_mul f₁ ⟨a.val.1, a.property.1⟩ ⟨b.val.1, b.property.1⟩
        · exact map_mul f₂ ⟨a.val.2, a.property.2⟩ ⟨b.val.2, b.property.2⟩ }
  refine ⟨U, f, fun ⟨s₁, s₂⟩ ↦ ?_⟩
  obtain ⟨t₁, rfl⟩ := hf₁ s₁
  obtain ⟨t₂, rfl⟩ := hf₂ s₂
  exact ⟨⟨(t₁.val, t₂.val), t₁.property, t₂.property⟩, rfl⟩

end SemigroupDivides

namespace MonoidDivides

/-- Monoid division is reflexive. -/
theorem refl (M : Type*) [Monoid M] : MonoidDivides M M :=
  ⟨⊤, { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl },
    fun m ↦ ⟨⟨m, trivial⟩, rfl⟩⟩

section
variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]

/-- Monoid division implies underlying semigroup division. -/
theorem toSemigroupDivides (h : MonoidDivides M N) : SemigroupDivides M N := by
  rcases h with ⟨U, f, hf⟩
  exact ⟨U.toSubsemigroup, f.toMulHom, hf⟩

/-- Monoid division is transitive. -/
theorem trans (h₁ : MonoidDivides M N) (h₂ : MonoidDivides N P) : MonoidDivides M P := by
  rcases h₁ with ⟨U₁, f₁, hf₁⟩
  rcases h₂ with ⟨U₂, f₂, hf₂⟩
  let U₃ : Submonoid P :=
    { carrier := {p : P | ∃ hp : p ∈ U₂, f₂ ⟨p, hp⟩ ∈ U₁}
      one_mem' := ⟨U₂.one_mem, by change f₂ 1 ∈ U₁; rw [map_one]; exact U₁.one_mem⟩
      mul_mem' := by
        rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
        refine ⟨U₂.mul_mem ha hb, ?_⟩
        change f₂ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ U₁
        rw [map_mul]
        exact U₁.mul_mem hfa hfb }
  let f₃ : U₃ →* M :=
    { toFun := fun p ↦ f₁ ⟨f₂ ⟨p.val, p.property.1⟩, p.property.2⟩
      map_one' := by
        rw [← map_one f₁]
        congr 1
        ext
        exact map_one f₂
      map_mul' := fun a b ↦ by
        rw [← map_mul]
        congr 1
        ext
        exact map_mul f₂ ⟨a.val, a.property.1⟩ ⟨b.val, b.property.1⟩ }
  refine ⟨U₃, f₃, fun m ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hf₁ m
  obtain ⟨p, hp⟩ := hf₂ n.val
  refine ⟨⟨p.val, p.property, ?_⟩, ?_⟩
  · rw [hp]; exact n.property
  · simp only [f₃, MonoidHom.coe_mk, OneHom.coe_mk]
    congr 1
    ext
    exact hp

/-- A surjective monoid homomorphism `N →* M` witnesses `MonoidDivides M N`. -/
theorem of_surjective (f : N →* M) (hf : Function.Surjective f) : MonoidDivides M N :=
  ⟨⊤,
    { toFun := fun n ↦ f n.val, map_one' := map_one f, map_mul' :=
      fun a b ↦ map_mul f a.val b.val },
    fun m ↦ let ⟨n, hn⟩ := hf m; ⟨⟨n, trivial⟩, hn⟩⟩

/-- An injective monoid homomorphism `M →* N` witnesses `MonoidDivides M N`. -/
theorem of_injective (f : M →* N) (hf : Function.Injective f) : MonoidDivides M N := by
  classical
  let U : Submonoid N :=
    { carrier := Set.range f
      one_mem' := ⟨1, map_one f⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, map_mul f a b⟩ }
  let g : U →* M :=
    { toFun := fun u ↦ Classical.choose u.property
      map_one' := hf <| by rw [Classical.choose_spec U.one_mem, map_one]
      map_mul' := fun u v ↦ hf <| by
        rw [map_mul, Classical.choose_spec (U.mul_mem u.property v.property),
          Classical.choose_spec u.property, Classical.choose_spec v.property] }
  exact ⟨U, g, fun m ↦ ⟨⟨f m, m, rfl⟩, hf (Classical.choose_spec (⟨m, rfl⟩ : f m ∈ Set.range f))⟩⟩

/-- Isomorphic monoids divide each other. -/
theorem of_mulEquiv (e : M ≃* N) : MonoidDivides M N :=
  of_injective e.toMonoidHom e.injective

end

/-- Every subsingleton monoid divides any monoid `N`. -/
theorem of_subsingleton {M : Type*} [Monoid M] [Subsingleton M] (N : Type*) [Monoid N] :
    MonoidDivides M N :=
  of_surjective (1 : N →* M) fun m ↦ ⟨1, Subsingleton.elim _ m⟩

/-- Monoid division is preserved by binary direct products. -/
theorem prodMap {M₁ N₁ M₂ N₂ : Type*} [Monoid M₁] [Monoid N₁] [Monoid M₂] [Monoid N₂]
    (h₁ : MonoidDivides M₁ N₁) (h₂ : MonoidDivides M₂ N₂) :
    MonoidDivides (M₁ × M₂) (N₁ × N₂) := by
  rcases h₁ with ⟨U₁, f₁, hf₁⟩
  rcases h₂ with ⟨U₂, f₂, hf₂⟩
  let U : Submonoid (N₁ × N₂) :=
    { carrier := {p | p.1 ∈ U₁ ∧ p.2 ∈ U₂}
      one_mem' := ⟨U₁.one_mem, U₂.one_mem⟩
      mul_mem' := fun ha hb ↦ ⟨U₁.mul_mem ha.1 hb.1, U₂.mul_mem ha.2 hb.2⟩ }
  let f : U →* M₁ × M₂ :=
    { toFun := fun p ↦ (f₁ ⟨p.val.1, p.property.1⟩, f₂ ⟨p.val.2, p.property.2⟩)
      map_one' := Prod.ext (map_one f₁) (map_one f₂)
      map_mul' := fun a b ↦ by
        ext
        · exact map_mul f₁ ⟨a.val.1, a.property.1⟩ ⟨b.val.1, b.property.1⟩
        · exact map_mul f₂ ⟨a.val.2, a.property.2⟩ ⟨b.val.2, b.property.2⟩ }
  refine ⟨U, f, fun ⟨m₁, m₂⟩ ↦ ?_⟩
  obtain ⟨n₁, rfl⟩ := hf₁ m₁
  obtain ⟨n₂, rfl⟩ := hf₂ m₂
  exact ⟨⟨(n₁.val, n₂.val), n₁.property, n₂.property⟩, rfl⟩

end MonoidDivides

/-! ### 3. Green's Preorders, Equivalences, and Equational Classes `A`, `DA`, `J` -/

namespace Monoid

section IdempotentPower

variable {M : Type*} [Monoid M] [Finite M]

/-- In a finite monoid `M`, raising any element `x` to `Semigroup.idempotentPower M` produces an
idempotent element. -/
theorem isIdempotentElem_pow_idempotentPower (x : M) :
    IsIdempotentElem (x ^ Semigroup.idempotentPower M) := by
  have hω : 0 < Semigroup.idempotentPower M := Semigroup.idempotentPower_pos M
  have h := Semigroup.isIdempotentElem_powSucc_idempotentPower M x
  rwa [Semigroup.powSucc_eq_pow, Nat.sub_add_cancel hω] at h

/-- Positive powers of an idempotent element `e` in a monoid equal `e`. -/
theorem pow_eq_self_of_isIdempotentElem {N : Type*} [Monoid N] {e : N}
    (he : IsIdempotentElem e) {k : ℕ} (hk : 0 < k) : e ^ k = e := by
  have h := Semigroup.powSucc_eq_self_of_isIdempotentElem he (k - 1)
  rwa [Semigroup.powSucc_eq_pow, Nat.sub_add_cancel hk] at h

/-- Any positive power of `x` that is idempotent equals `x ^ Semigroup.idempotentPower M`. -/
theorem pow_eq_pow_idempotentPower {k : ℕ} (hk : 0 < k) (x : M)
    (hx : IsIdempotentElem (x ^ k)) : x ^ k = x ^ Semigroup.idempotentPower M := by
  have hω : 0 < Semigroup.idempotentPower M := Semigroup.idempotentPower_pos M
  have h := Semigroup.powSucc_eq_powSucc_idempotentPower hk x
    (by rwa [Semigroup.powSucc_eq_pow, Nat.sub_add_cancel hk])
  rwa [Semigroup.powSucc_eq_pow, Semigroup.powSucc_eq_pow,
    Nat.sub_add_cancel hk, Nat.sub_add_cancel hω] at h

end IdempotentPower

section GreensRelations

variable {M : Type*} [Monoid M]

/-- Green's right-ideal preorder `u ≤_R u'` (`∃ v, u' = u * v`, i.e., `u' M ⊆ u M`). -/
@[expose]
def LeR (u u' : M) : Prop :=
  ∃ v : M, u' = u * v

/-- Green's left-ideal preorder `u ≤_L u'` (`∃ v, u' = v * u`, i.e., `M u' ⊆ M u`). -/
@[expose]
def LeL (u u' : M) : Prop :=
  ∃ v : M, u' = v * u

/-- Green's two-sided-ideal preorder `u ≤_J u'` (`∃ v v', u' = v * u * v'`, i.e.,
`M u' M ⊆ M u M`). -/
@[expose]
def LeJ (u u' : M) : Prop :=
  ∃ v v' : M, u' = v * u * v'

/-- Green's `R`-equivalence `u ~_R u'` (`u ≤_R u' ∧ u' ≤_R u`). -/
@[expose]
def EqR (u u' : M) : Prop :=
  LeR u u' ∧ LeR u' u

/-- Green's `L`-equivalence `u ~_L u'` (`u ≤_L u' ∧ u' ≤_L u`). -/
@[expose]
def EqL (u u' : M) : Prop :=
  LeL u u' ∧ LeL u' u

/-- Green's `J`-equivalence `u ~_J u'` (`u ≤_J u' ∧ u' ≤_J u`). -/
@[expose]
def EqJ (u u' : M) : Prop :=
  LeJ u u' ∧ LeJ u' u

/-- Green's `H`-equivalence `u ~_H u'` (`u ~_R u' ∧ u ~_L u'`). -/
@[expose]
def EqH (u u' : M) : Prop :=
  EqR u u' ∧ EqL u u'

/-- `LeR` is reflexive. -/
theorem leR_refl (u : M) : LeR u u := ⟨1, (mul_one u).symm⟩

/-- `LeR` is transitive. -/
theorem leR_trans {u v w : M} (h₁ : LeR u v) (h₂ : LeR v w) : LeR u w := by
  rcases h₁ with ⟨a, rfl⟩
  rcases h₂ with ⟨b, rfl⟩
  exact ⟨a * b, mul_assoc u a b⟩

/-- Right multiplication satisfies `u ≤_R u * r`. -/
theorem leR_mul_right (u r : M) : LeR u (u * r) := ⟨r, rfl⟩

/-- `LeL` is reflexive. -/
theorem leL_refl (u : M) : LeL u u := ⟨1, (one_mul u).symm⟩

/-- `LeL` is transitive. -/
theorem leL_trans {u v w : M} (h₁ : LeL u v) (h₂ : LeL v w) : LeL u w := by
  rcases h₁ with ⟨a, rfl⟩
  rcases h₂ with ⟨b, rfl⟩
  exact ⟨b * a, (mul_assoc b a u).symm⟩

/-- Left multiplication satisfies `u ≤_L l * u`. -/
theorem leL_mul_left (l u : M) : LeL u (l * u) := ⟨l, rfl⟩

/-- `LeJ` is reflexive. -/
theorem leJ_refl (u : M) : LeJ u u := ⟨1, 1, by simp⟩

/-- `LeJ` is transitive. -/
theorem leJ_trans {u v w : M} (h₁ : LeJ u v) (h₂ : LeJ v w) : LeJ u w := by
  rcases h₁ with ⟨a, b, rfl⟩
  rcases h₂ with ⟨c, d, rfl⟩
  exact ⟨c * a, b * d, by simp [mul_assoc]⟩

/-- `u ≤_R v` implies `u ≤_J v`. -/
theorem leJ_of_leR {u v : M} (h : LeR u v) : LeJ u v := by
  rcases h with ⟨a, rfl⟩
  exact ⟨1, a, by simp⟩

/-- `u ≤_L v` implies `u ≤_J v`. -/
theorem leJ_of_leL {u v : M} (h : LeL u v) : LeJ u v := by
  rcases h with ⟨a, rfl⟩
  exact ⟨a, 1, by simp⟩

/-- `EqR` is reflexive. -/
theorem eqR_refl (u : M) : EqR u u := ⟨leR_refl u, leR_refl u⟩

/-- `EqR` is symmetric. -/
theorem eqR_symm {u v : M} (h : EqR u v) : EqR v u := ⟨h.2, h.1⟩

/-- `EqR` is transitive. -/
theorem eqR_trans {u v w : M} (h₁ : EqR u v) (h₂ : EqR v w) : EqR u w :=
  ⟨leR_trans h₁.1 h₂.1, leR_trans h₂.2 h₁.2⟩

/-- `EqR` is a left congruence: `u ~_R u' → l * u ~_R l * u'`. -/
theorem eqR_mul_left {u u' : M} (l : M) (h : EqR u u') : EqR (l * u) (l * u') := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨a, by rw [ha, mul_assoc]⟩, ⟨b, by rw [hb, mul_assoc]⟩⟩

/-- `EqL` is reflexive. -/
theorem eqL_refl (u : M) : EqL u u := ⟨leL_refl u, leL_refl u⟩

/-- `EqL` is symmetric. -/
theorem eqL_symm {u v : M} (h : EqL u v) : EqL v u := ⟨h.2, h.1⟩

/-- `EqL` is transitive. -/
theorem eqL_trans {u v w : M} (h₁ : EqL u v) (h₂ : EqL v w) : EqL u w :=
  ⟨leL_trans h₁.1 h₂.1, leL_trans h₂.2 h₁.2⟩

/-- `EqL` is a right congruence: `u ~_L u' → u * r ~_L u' * r`. -/
theorem eqL_mul_right {u u' : M} (r : M) (h : EqL u u') : EqL (u * r) (u' * r) := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨⟨a, by rw [ha, mul_assoc]⟩, ⟨b, by rw [hb, mul_assoc]⟩⟩

/-- `EqJ` is reflexive. -/
theorem eqJ_refl (u : M) : EqJ u u := ⟨leJ_refl u, leJ_refl u⟩

/-- `EqJ` is symmetric. -/
theorem eqJ_symm {u v : M} (h : EqJ u v) : EqJ v u := ⟨h.2, h.1⟩

/-- `EqJ` is transitive. -/
theorem eqJ_trans {u v w : M} (h₁ : EqJ u v) (h₂ : EqJ v w) : EqJ u w :=
  ⟨leJ_trans h₁.1 h₂.1, leJ_trans h₂.2 h₁.2⟩

private lemma sandwich_pow {x u y : M} (h : u = x * u * y) :
    ∀ n : ℕ, u = x ^ n * u * y ^ n
  | 0 => by simp
  | n + 1 => by
    calc
      u = x ^ n * u * y ^ n := sandwich_pow h n
      _ = x ^ n * (x * u * y) * y ^ n := by nth_rw 1 [h]
      _ = (x ^ n * x) * u * (y * y ^ n) := by simp [mul_assoc]
      _ = x ^ (n + 1) * u * y ^ (n + 1) := by rw [← pow_succ, ← pow_succ']

/-- **Green's stability lemma (right)**: in a finite monoid `M`, `u ≤_R v` and `u ~_J v` imply
`u ~_R v` (Pin, 1986, Chapter 3, Proposition 1.4). -/
theorem eqR_of_leR_of_eqJ [Finite M] {u v : M} (hR : LeR u v) (hJ : EqJ u v) : EqR u v := by
  refine ⟨hR, ?_⟩
  rcases hR with ⟨a, rfl⟩
  rcases hJ.2 with ⟨x, y, hxy⟩
  have hsand : u = x * u * (a * y) := by simpa [mul_assoc] using hxy
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  have hu : u = x ^ ω * u * (a * y) ^ ω := sandwich_pow hsand ω
  have he : (a * y) ^ ω * (a * y) ^ ω = (a * y) ^ ω :=
    isIdempotentElem_pow_idempotentPower (a * y)
  have hue : u * (a * y) ^ ω = u := by
    calc
      u * (a * y) ^ ω = x ^ ω * u * ((a * y) ^ ω * (a * y) ^ ω) := by
        nth_rw 1 [hu]; simp [mul_assoc]
      _ = x ^ ω * u * (a * y) ^ ω := by rw [he]
      _ = u := hu.symm
  refine ⟨y * (a * y) ^ (ω - 1), ?_⟩
  calc
    u = u * (a * y) ^ ω := hue.symm
    _ = u * ((a * y) * (a * y) ^ (ω - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel hω]
    _ = (u * a) * (y * (a * y) ^ (ω - 1)) := by simp [mul_assoc]

/-- **Green's stability lemma (left)**: in a finite monoid `M`, `u ≤_L v` and `u ~_J v` imply
`u ~_L v` (Pin, 1986, Chapter 3, Proposition 1.4). -/
theorem eqL_of_leL_of_eqJ [Finite M] {u v : M} (hL : LeL u v) (hJ : EqJ u v) : EqL u v := by
  refine ⟨hL, ?_⟩
  rcases hL with ⟨a, rfl⟩
  rcases hJ.2 with ⟨x, y, hxy⟩
  have hsand : u = (x * a) * u * y := by simpa [mul_assoc] using hxy
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  have hu : u = (x * a) ^ ω * u * y ^ ω := sandwich_pow hsand ω
  have he : (x * a) ^ ω * (x * a) ^ ω = (x * a) ^ ω :=
    isIdempotentElem_pow_idempotentPower (x * a)
  have heu : (x * a) ^ ω * u = u := by
    calc
      (x * a) ^ ω * u = ((x * a) ^ ω * (x * a) ^ ω) * u * y ^ ω := by
        nth_rw 1 [hu]; simp [mul_assoc]
      _ = (x * a) ^ ω * u * y ^ ω := by rw [he]
      _ = u := hu.symm
  refine ⟨(x * a) ^ (ω - 1) * x, ?_⟩
  calc
    u = (x * a) ^ ω * u := heu.symm
    _ = ((x * a) ^ (ω - 1) * (x * a)) * u := by
      rw [← pow_succ, Nat.sub_add_cancel hω]
    _ = ((x * a) ^ (ω - 1) * x) * (a * u) := by simp [mul_assoc]

end GreensRelations

section EquationalClasses

variable (M : Type*) [Monoid M] [Finite M]

/-- A finite monoid `M` is **aperiodic** (`M ∈ A`) if `x ^ ω = x ^ (ω + 1)` for all `x : M`, where
`ω = Semigroup.idempotentPower M`. -/
@[expose]
def IsAperiodic : Prop :=
  ∀ x : M, x ^ Semigroup.idempotentPower M = x ^ (Semigroup.idempotentPower M + 1)

/-- A finite monoid `M` lies in **`DA`** if `(x * y) ^ ω = (x * y) ^ ω * x * (x * y) ^ ω` for all
`x, y : M`. -/
@[expose]
def IsDA : Prop :=
  ∀ x y : M, (x * y) ^ Semigroup.idempotentPower M =
    (x * y) ^ Semigroup.idempotentPower M * x * (x * y) ^ Semigroup.idempotentPower M

/-- A finite monoid `M` lies in **`J`** (`J`-trivial monoids) if
`(x * y) ^ ω = (x * y) ^ ω * x` and `(x * y) ^ ω = y * (x * y) ^ ω` for all `x, y : M`. -/
@[expose]
def IsJTrivial : Prop :=
  ∀ x y : M,
    (x * y) ^ Semigroup.idempotentPower M = (x * y) ^ Semigroup.idempotentPower M * x ∧
      (x * y) ^ Semigroup.idempotentPower M = y * (x * y) ^ Semigroup.idempotentPower M

variable {M}

/-- `M` is aperiodic if and only if every element eventually stabilizes under powers
(`∀ x, ∃ n, x ^ n = x ^ (n + 1)`). -/
theorem isAperiodic_iff_exists_pow_eq_pow_succ :
    IsAperiodic M ↔ ∀ x : M, ∃ n : ℕ, x ^ n = x ^ (n + 1) := by
  refine ⟨fun h x ↦ ⟨Semigroup.idempotentPower M, h x⟩, fun h x ↦ ?_⟩
  obtain ⟨n, hn⟩ := h x
  have hstab : ∀ k : ℕ, n ≤ k → x ^ k = x ^ (k + 1) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hn
    | succ d ih =>
      calc
        x ^ (n + (d + 1)) = x ^ (n + d) * x := by
          rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ]
        _ = x ^ (n + d + 1) * x := by rw [ih (Nat.le_add_right n d)]
        _ = x ^ (n + (d + 1) + 1) := by
          rw [← pow_succ, show n + d + 1 + 1 = n + (d + 1) + 1 by omega]
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  have he : IsIdempotentElem (x ^ ω) := isIdempotentElem_pow_idempotentPower x
  have hpow : x ^ (ω * (n + 1)) = x ^ ω := by
    rw [pow_mul]
    exact pow_eq_self_of_isIdempotentElem he (Nat.succ_pos n)
  have hle : n ≤ ω * (n + 1) := by
    calc
      n ≤ 1 * (n + 1) := by omega
      _ ≤ ω * (n + 1) := Nat.mul_le_mul_right (n + 1) hω
  calc
    x ^ ω = x ^ (ω * (n + 1)) := hpow.symm
    _ = x ^ (ω * (n + 1) + 1) := hstab _ hle
    _ = x ^ (ω * (n + 1)) * x := pow_succ x _
    _ = x ^ ω * x := by rw [hpow]
    _ = x ^ (ω + 1) := (pow_succ x ω).symm

/-- Every aperiodic finite monoid is `H`-trivial (`u ~_H v → u = v`). -/
theorem eq_of_eqH_of_isAperiodic (hA : IsAperiodic M) {u v : M} (hH : EqH u v) : u = v := by
  rcases hH.1.1 with ⟨a, rfl⟩
  rcases hH.2.2 with ⟨c, hc⟩
  have hsand : u = c * u * a := by simpa [mul_assoc] using hc
  let ω := Semigroup.idempotentPower M
  have hu : u = c ^ ω * u * a ^ ω := sandwich_pow hsand ω
  calc
    u = c ^ ω * u * a ^ ω := hu
    _ = c ^ ω * u * a ^ (ω + 1) := by rw [← hA a]
    _ = (c ^ ω * u * a ^ ω) * a := by rw [pow_succ, ← mul_assoc]
    _ = u * a := by rw [← hu]

/-- Every monoid in `DA` is aperiodic (`DA ⊆ A`). -/
theorem IsDA.isAperiodic (hDA : IsDA M) : IsAperiodic M := by
  intro x
  let ω := Semigroup.idempotentPower M
  have h := hDA x 1
  simp only [mul_one] at h
  have he : x ^ ω * x ^ ω = x ^ ω := isIdempotentElem_pow_idempotentPower x
  calc
    x ^ ω = x ^ ω * x * x ^ ω := h
    _ = x ^ ω * (x ^ ω * x) := by
      rw [mul_assoc, show x * x ^ ω = x ^ ω * x by rw [← pow_succ', ← pow_succ]]
    _ = (x ^ ω * x ^ ω) * x := by rw [mul_assoc]
    _ = x ^ (ω + 1) := by rw [he, pow_succ]

/-- Right-factor absorption in `DA`: `(x * y) ^ ω = (x * y) ^ ω * y * (x * y) ^ ω`. -/
theorem IsDA.pow_mul_right (hDA : IsDA M) (x y : M) :
    (x * y) ^ Semigroup.idempotentPower M =
      (x * y) ^ Semigroup.idempotentPower M * y * (x * y) ^ Semigroup.idempotentPower M := by
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  let e := (x * y) ^ ω
  have he : e * e = e := isIdempotentElem_pow_idempotentPower (x * y)
  have he_mul : e * (x * y) = e := by
    dsimp [e]; rw [← pow_succ, ← hDA.isAperiodic (x * y)]
  have hmul_e : (x * y) * e = e := by
    dsimp [e]; rw [← pow_succ', ← hDA.isAperiodic (x * y)]
  have hyex_idem : IsIdempotentElem (y * e * x) := by
    change (y * e * x) * (y * e * x) = y * e * x
    calc
      (y * e * x) * (y * e * x) = y * (e * (x * y)) * (e * x) := by simp [mul_assoc]
      _ = y * e * (e * x) := by rw [he_mul]
      _ = y * (e * e) * x := by simp [mul_assoc]
      _ = y * e * x := by rw [he]
  have hyex_pow : ((y * e) * x) ^ ω = y * e * x :=
    pow_eq_self_of_isIdempotentElem hyex_idem hω
  have hkey := hDA (y * e) x
  rw [hyex_pow] at hkey
  calc
    e = e * (x * y) := he_mul.symm
    _ = ((x * y) * e) * (x * y) := by rw [hmul_e]
    _ = x * (y * e * x) * y := by simp [mul_assoc]
    _ = x * ((y * e * x) * (y * e) * (y * e * x)) * y := by nth_rw 1 [hkey]
    _ = ((x * y) * e) * ((x * y) * e) * y * (e * (x * y)) := by simp [mul_assoc]
    _ = e * y * e := by rw [hmul_e, he_mul, he]

/-- Middle-factor absorption in `DA`: `(x * y * z) ^ ω = (x * y * z) ^ ω * y * (x * y * z) ^ ω`
(Tesson–Thérien, 2002, Theorem 2). -/
theorem IsDA.pow_mul_mid (hDA : IsDA M) (x y z : M) :
    (x * y * z) ^ Semigroup.idempotentPower M =
      (x * y * z) ^ Semigroup.idempotentPower M * y *
        (x * y * z) ^ Semigroup.idempotentPower M := by
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  let e := ((x * y) * z) ^ ω
  have he : e * e = e := isIdempotentElem_pow_idempotentPower ((x * y) * z)
  have hxy : e = e * (x * y) * e := hDA (x * y) z
  have huv_pow : ((e * x) * (y * e)) ^ ω = e := by
    have hEq : (e * x) * (y * e) = e := by simpa [mul_assoc] using hxy.symm
    rw [hEq]
    exact pow_eq_self_of_isIdempotentElem he hω
  have hmid := hDA.pow_mul_right (e * x) (y * e)
  rw [huv_pow] at hmid
  calc
    (x * y * z) ^ ω = e := rfl
    _ = e * (y * e) * e := hmid
    _ = e * y * (e * e) := by simp [mul_assoc]
    _ = e * y * e := by rw [he]

/-- **Right `R`-class stability in `DA`**: if `M ∈ DA`, `u ~_R u'`, and `u * r ~_R u`, then
`u' * r ~_R u`. -/
theorem eqR_mul_right_of_isDA (hDA : IsDA M) {u u' r : M} (hu : EqR u u')
    (hur : EqR (u * r) u) : EqR (u' * r) u := by
  rcases hu with ⟨⟨v, huv⟩, ⟨v', huv'⟩⟩
  rcases hur.1 with ⟨s, hrs⟩
  let ω := Semigroup.idempotentPower M
  have hstep : u' = u' * (v' * r * (s * v)) := by
    calc
      u' = u * v := huv
      _ = (u * r * s) * v := by rw [← hrs]
      _ = (u' * v') * r * s * v := by rw [← huv']
      _ = u' * (v' * r * (s * v)) := by simp [mul_assoc]
  have hiter : ∀ n : ℕ, u' = u' * (v' * r * (s * v)) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        u' = u' * (v' * r * (s * v)) ^ n := ih
        _ = (u' * (v' * r * (s * v))) * (v' * r * (s * v)) ^ n := by nth_rw 1 [hstep]
        _ = u' * ((v' * r * (s * v)) * (v' * r * (s * v)) ^ n) := by simp [mul_assoc]
        _ = u' * (v' * r * (s * v)) ^ (n + 1) := by rw [← pow_succ']
  let e := (v' * r * (s * v)) ^ ω
  have hu'e : u' = u' * e := hiter ω
  have he_mid : e = e * r * e := hDA.pow_mul_mid v' r (s * v)
  refine ⟨⟨e * v', ?_⟩, ⟨v * r, ?_⟩⟩
  · calc
      u = u' * v' := huv'
      _ = (u' * e) * v' := by nth_rw 1 [hu'e]
      _ = (u' * (e * r * e)) * v' := by rw [← he_mid]
      _ = ((u' * e) * r) * (e * v') := by simp [mul_assoc]
      _ = (u' * r) * (e * v') := by rw [← hu'e]
  · rw [huv, mul_assoc]

/-- **Left `L`-class stability in `DA`**: if `M ∈ DA`, `u ~_L u'`, and `l * u ~_L u`, then
`l * u' ~_L u`. -/
theorem eqL_mul_left_of_isDA (hDA : IsDA M) {u u' l : M} (hu : EqL u u')
    (hlu : EqL (l * u) u) : EqL (l * u') u := by
  rcases hu with ⟨⟨v, huv⟩, ⟨v', huv'⟩⟩
  rcases hlu.1 with ⟨s, hls⟩
  let ω := Semigroup.idempotentPower M
  have hstep : u' = ((v * s) * l * v') * u' := by
    calc
      u' = v * u := huv
      _ = v * (s * (l * u)) := by rw [← hls]
      _ = v * (s * (l * (v' * u'))) := by rw [← huv']
      _ = ((v * s) * l * v') * u' := by simp [mul_assoc]
  have hiter : ∀ n : ℕ, u' = ((v * s) * l * v') ^ n * u' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        u' = ((v * s) * l * v') ^ n * u' := ih
        _ = ((v * s) * l * v') ^ n * (((v * s) * l * v') * u') := by nth_rw 1 [hstep]
        _ = (((v * s) * l * v') ^ n * ((v * s) * l * v')) * u' := by simp [mul_assoc]
        _ = ((v * s) * l * v') ^ (n + 1) * u' := by rw [← pow_succ]
  let e := ((v * s) * l * v') ^ ω
  have heu' : u' = e * u' := hiter ω
  have he_mid : e = e * l * e := hDA.pow_mul_mid (v * s) l v'
  refine ⟨⟨v' * e, ?_⟩, ⟨l * v, ?_⟩⟩
  · calc
      u = v' * u' := huv'
      _ = v' * (e * u') := by nth_rw 1 [heu']
      _ = v' * ((e * l * e) * u') := by rw [← he_mid]
      _ = (v' * e) * (l * (e * u')) := by simp [mul_assoc]
      _ = (v' * e) * (l * u') := by rw [← heu']
  · rw [huv, ← mul_assoc]

/-- Every `J`-trivial finite monoid lies in `DA` (`J ⊆ DA`). -/
theorem IsJTrivial.isDA (hJ : IsJTrivial M) : IsDA M := by
  intro x y
  let ω := Semigroup.idempotentPower M
  have he : (x * y) ^ ω * (x * y) ^ ω = (x * y) ^ ω := isIdempotentElem_pow_idempotentPower (x * y)
  rw [← (hJ x y).1, he]

/-- A finite monoid satisfies the equational identity `IsJTrivial` if and only if Green's
`J`-equivalence is equality (`∀ u v, u ~_J v → u = v`). -/
theorem isJTrivial_iff_eq_of_eqJ : IsJTrivial M ↔ ∀ u v : M, EqJ u v → u = v := by
  let ω := Semigroup.idempotentPower M
  have hω : 0 < ω := Semigroup.idempotentPower_pos M
  refine ⟨fun hJ u v huv ↦ ?_, fun hEq x y ↦ ?_⟩
  · rcases huv with ⟨⟨a, b, rfl⟩, ⟨c, d, hcd⟩⟩
    have hsand : u = (c * a) * u * (b * d) := by simpa [mul_assoc] using hcd
    have hu : u = (c * a) ^ ω * u * (b * d) ^ ω := sandwich_pow hsand ω
    calc
      u = (c * a) ^ ω * u * (b * d) ^ ω := hu
      _ = (a * (c * a) ^ ω) * u * ((b * d) ^ ω * b) := by
        rw [← (hJ c a).2, ← (hJ b d).1]
      _ = a * ((c * a) ^ ω * u * (b * d) ^ ω) * b := by simp [mul_assoc]
      _ = a * u * b := by rw [← hu]
  · let e := (x * y) ^ ω
    have he : e * e = e := isIdempotentElem_pow_idempotentPower (x * y)
    have hex : EqJ e (e * x) := by
      refine ⟨⟨1, x, by simp⟩, ⟨1, y * (x * y) ^ (ω - 1), ?_⟩⟩
      calc
        e = e * e := he.symm
        _ = e * ((x * y) * (x * y) ^ (ω - 1)) := by
          dsimp [e]; rw [← pow_succ', Nat.sub_add_cancel hω]
        _ = 1 * (e * x) * (y * (x * y) ^ (ω - 1)) := by simp [mul_assoc]
    have hye : EqJ e (y * e) := by
      refine ⟨⟨y, 1, by simp⟩, ⟨(x * y) ^ (ω - 1) * x, 1, ?_⟩⟩
      calc
        e = e * e := he.symm
        _ = ((x * y) ^ (ω - 1) * (x * y)) * e := by
          dsimp [e]; rw [← pow_succ, Nat.sub_add_cancel hω]
        _ = ((x * y) ^ (ω - 1) * x) * (y * e) * 1 := by simp [mul_assoc]
    exact ⟨hEq e (e * x) hex, hEq e (y * e) hye⟩

end EquationalClasses

private example :
    @IsJTrivial Bool
      { mul := Bool.and
        one := true
        mul_assoc := Bool.and_assoc
        one_mul := Bool.true_and
        mul_one := Bool.and_true }
      inferInstance := by
  let instB : Monoid Bool :=
    { mul := Bool.and
      one := true
      mul_assoc := Bool.and_assoc
      one_mul := Bool.true_and
      mul_one := Bool.and_true }
  let _ : Monoid Bool := instB
  rw [isJTrivial_iff_eq_of_eqJ]
  intro u v ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩
  cases u <;> cases v <;> cases a <;> cases b <;> cases c <;> cases d <;>
    revert hab hcd <;> decide

end Monoid

end PaperLib
