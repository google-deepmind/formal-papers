module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import PaperLib.RingTheory.Flat.IdealIntersection
import PaperLib.RingTheory.FrobeniusSplitting.BracketPower
import TauCeti.Algebra.CharP.Frobenius.Flat

/-!
# Frobenius Bracket Powers, Frobenius Closure, and Flat Frobenius Commutation

Let `R` be a commutative semiring or ring of exponential characteristic `p`. Extending `I : Ideal R`
along `iterateFrobenius R p e` (`x ↦ x ^ p ^ e`) produces the `e`-th *Frobenius bracket power*
`I.frobeniusBracketPow p e` (`I^[p^e]`), contracting back gives `I.frobeniusContraction p e`, and
taking the directed supremum over `e : ℕ` yields the *Frobenius closure* `I.frobeniusClosure p`
(`I^F`) and `I.IsFrobeniusClosed p`.

This module develops the characteristic-`p` and `p = 1` algebraic calculus of Frobenius bracket
powers, the pigeonhole power bound, idempotence and global one-step characterization of Frobenius
closure, and commutation of bracket powers with intersections and finitely generated colons under
flat Frobenius.

## Main declarations

- `Ideal.frobeniusBracketPow`, `Ideal.frobeniusContraction`, `Ideal.frobeniusClosure`,
  `Ideal.IsFrobeniusClosed`.
- `Ideal.frobeniusBracketPow_frobeniusBracketPow`, `Ideal.frobeniusBracketPow_span`,
  `Ideal.pow_le_frobeniusBracketPow_span_finset`, `Ideal.exists_pow_le_frobeniusBracketPow`,
  `Ideal.radical_frobeniusBracketPow`.
- `Ideal.frobeniusClosure_frobeniusClosure`, `Ideal.forall_isFrobeniusClosed_iff`,
  `RingHom.faithfullyFlat_iterateFrobenius_iff_flat`, `Ideal.inf_frobeniusBracketPow_of_flat`,
  `Ideal.colon_frobeniusBracketPow_of_flat`, `Ideal.isFrobeniusClosed_of_flat`,
  `Ideal.frobeniusClosure_eq_self_of_flat`.
-/

@[expose] public section

/-! ### 1. Frobenius bracket powers, contractions, and Frobenius closure -/

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The `e`-th *Frobenius bracket power* `I^[p^e]` of an ideal `I` in a commutative semiring `R`
of exponential characteristic `p`, defined as `I.map (iterateFrobenius R p e)`. -/
def frobeniusBracketPow (I : Ideal R) (p e : ℕ) [ExpChar R p] : Ideal R :=
  I.map (iterateFrobenius R p e)

/-- Definitional formula for `Ideal.frobeniusBracketPow`. -/
theorem frobeniusBracketPow_def (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    I.frobeniusBracketPow p e = I.map (iterateFrobenius R p e) := rfl

/-- The `e`-th *Frobenius contraction* `(I^[p^e])^{1/p^e}` of an ideal `I` in a commutative
semiring `R` of exponential characteristic `p`. -/
def frobeniusContraction (I : Ideal R) (p e : ℕ) [ExpChar R p] : Ideal R :=
  (I.frobeniusBracketPow p e).comap (iterateFrobenius R p e)

/-- Definitional formula for `Ideal.frobeniusContraction`. -/
theorem frobeniusContraction_def (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    I.frobeniusContraction p e = (I.frobeniusBracketPow p e).comap (iterateFrobenius R p e) := rfl

/-- Membership criterion for `Ideal.frobeniusContraction`: `x ∈ (I^[p^e])^{1/p^e}` iff
`x ^ p ^ e ∈ I^[p^e]`. -/
@[simp, grind =]
theorem mem_frobeniusContraction_iff {I : Ideal R} (p e : ℕ) [ExpChar R p] {x : R} :
    x ∈ I.frobeniusContraction p e ↔ x ^ p ^ e ∈ I.frobeniusBracketPow p e := Iff.rfl

/-- The `0`-th Frobenius bracket power of any ideal is the ideal itself: `I^[p^0] = I`. -/
@[simp, grind =] theorem frobeniusBracketPow_zero (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.frobeniusBracketPow p 0 = I := by
  rw [frobeniusBracketPow_def, iterateFrobenius_zero, Ideal.map_id]

/-- Every Frobenius bracket power of the zero ideal is the zero ideal: `⊥^[p^e] = ⊥`. -/
@[simp, grind =] theorem bot_frobeniusBracketPow (p e : ℕ) [ExpChar R p] :
    (⊥ : Ideal R).frobeniusBracketPow p e = ⊥ := Ideal.map_bot

/-- Every Frobenius bracket power of the unit ideal is the unit ideal: `⊤^[p^e] = ⊤`. -/
@[simp, grind =] theorem top_frobeniusBracketPow (p e : ℕ) [ExpChar R p] :
    (⊤ : Ideal R).frobeniusBracketPow p e = ⊤ := Ideal.map_top (iterateFrobenius R p e)

/-- Iterating Frobenius bracket powers adds exponents: `(I^[p^e])^[p^{e'}] = I^[p^{e + e'}]`. -/
theorem frobeniusBracketPow_frobeniusBracketPow (I : Ideal R) (p e e' : ℕ) [ExpChar R p] :
    (I.frobeniusBracketPow p e).frobeniusBracketPow p e' = I.frobeniusBracketPow p (e + e') := by
  rw [frobeniusBracketPow_def, frobeniusBracketPow_def, frobeniusBracketPow_def, Ideal.map_map,
    ← iterateFrobenius_add, add_comm]

/-- Frobenius bracket powers are monotone in the ideal argument. -/
theorem frobeniusBracketPow_mono {I J : Ideal R} (p e : ℕ) [ExpChar R p] (hIJ : I ≤ J) :
    I.frobeniusBracketPow p e ≤ J.frobeniusBracketPow p e := Ideal.map_mono hIJ

/-- The `0`-th Frobenius contraction of any ideal is the ideal itself. -/
@[simp, grind =] theorem frobeniusContraction_zero (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.frobeniusContraction p 0 = I := by
  rw [frobeniusContraction_def, frobeniusBracketPow_zero, iterateFrobenius_zero, Ideal.comap_id]

/-- Frobenius contractions form a monotone sequence in the exponent `e : ℕ`. -/
theorem frobeniusContraction_mono_right (I : Ideal R) (p : ℕ) [ExpChar R p] {e₁ e₂ : ℕ}
    (he : e₁ ≤ e₂) : I.frobeniusContraction p e₁ ≤ I.frobeniusContraction p e₂ := fun x hx ↦ by
  rw [mem_frobeniusContraction_iff] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [← frobeniusBracketPow_frobeniusBracketPow, frobeniusBracketPow_def, pow_add, pow_mul]
  exact Ideal.mem_map_of_mem (iterateFrobenius R p k) hx

/-- Frobenius contractions are monotone in the ideal argument. -/
theorem frobeniusContraction_mono {I J : Ideal R} (p e : ℕ) [ExpChar R p] (hIJ : I ≤ J) :
    I.frobeniusContraction p e ≤ J.frobeniusContraction p e :=
  Ideal.comap_mono (frobeniusBracketPow_mono p e hIJ)

/-- Every ideal is contained in each of its Frobenius contractions. -/
theorem le_frobeniusContraction (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    I ≤ I.frobeniusContraction p e := Ideal.le_comap_map

/-- The *Frobenius closure* `I^F` of an ideal `I` in a commutative semiring `R` of exponential
characteristic `p`, defined as `⨆ e : ℕ, I.frobeniusContraction p e`. -/
def frobeniusClosure (I : Ideal R) (p : ℕ) [ExpChar R p] : Ideal R :=
  ⨆ e : ℕ, I.frobeniusContraction p e

/-- Definitional formula for `Ideal.frobeniusClosure`. -/
theorem frobeniusClosure_def (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.frobeniusClosure p = ⨆ e : ℕ, I.frobeniusContraction p e := rfl

/-- Membership criterion for `Ideal.frobeniusClosure`: `x ∈ I^F` iff `∃ e : ℕ, x ^ p ^ e ∈ I^[p^e]`.
-/
@[grind =]
theorem mem_frobeniusClosure_iff {I : Ideal R} (p : ℕ) [ExpChar R p] {x : R} :
    x ∈ I.frobeniusClosure p ↔ ∃ e : ℕ, x ^ p ^ e ∈ I.frobeniusBracketPow p e := by
  rw [frobeniusClosure_def, Submodule.mem_iSup_of_directed]
  · simp only [mem_frobeniusContraction_iff]
  · exact Monotone.directed_le fun _ _ he ↦ I.frobeniusContraction_mono_right p he

/-- An ideal `I` of `R` is *Frobenius closed* (at `p`) if `I.frobeniusClosure p = I`. -/
def IsFrobeniusClosed (I : Ideal R) (p : ℕ) [ExpChar R p] : Prop := I.frobeniusClosure p = I

/-- Definitional characterization of `Ideal.IsFrobeniusClosed`. -/
theorem isFrobeniusClosed_def (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.IsFrobeniusClosed p ↔ I.frobeniusClosure p = I := Iff.rfl

/-- Every ideal is contained in its Frobenius closure: `I ≤ I^F`. -/
theorem le_frobeniusClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I ≤ I.frobeniusClosure p := fun _ hx ↦ (mem_frobeniusClosure_iff p).mpr ⟨0, by simpa using hx⟩

/-- Elementwise characterization of `Ideal.IsFrobeniusClosed`: `I` is Frobenius closed iff
`x ^ p ^ e ∈ I^[p^e]` implies `x ∈ I` for all `e : ℕ` and `x : R`. -/
@[grind =]
theorem isFrobeniusClosed_iff {I : Ideal R} (p : ℕ) [ExpChar R p] :
    I.IsFrobeniusClosed p ↔ ∀ (e : ℕ) (x : R), x ^ p ^ e ∈ I.frobeniusBracketPow p e → x ∈ I := by
  rw [isFrobeniusClosed_def, le_antisymm_iff, and_iff_left (I.le_frobeniusClosure p)]
  exact ⟨fun h e x hx ↦ h ((mem_frobeniusClosure_iff p).mpr ⟨e, hx⟩),
    fun h x hx ↦ let ⟨e, he⟩ := (mem_frobeniusClosure_iff p).mp hx; h e x he⟩

/-! ### 2. Exponential characteristic `p = 1` and algebraic calculus of bracket powers -/

/-- In exponential characteristic `1` (`CharZero`), every Frobenius bracket power `I^[1^e]`
coincides with `I`. -/
@[simp]
theorem frobeniusBracketPow_one_char (I : Ideal R) (e : ℕ) [ExpChar R 1] :
    I.frobeniusBracketPow 1 e = I := by
  have hid : iterateFrobenius R 1 e = RingHom.id R := by ext x; simp [iterateFrobenius_def]
  rw [frobeniusBracketPow_def, hid, Ideal.map_id]

/-- In exponential characteristic `1`, every Frobenius contraction of `I` equals `I`. -/
@[simp] theorem frobeniusContraction_one_char (I : Ideal R) (e : ℕ) [ExpChar R 1] :
    I.frobeniusContraction 1 e = I := by ext x; simp

/-- In exponential characteristic `1`, the Frobenius closure of any ideal `I` equals `I`. -/
@[simp] theorem frobeniusClosure_one_char (I : Ideal R) [ExpChar R 1] :
    I.frobeniusClosure 1 = I := by ext x; simp [mem_frobeniusClosure_iff]

/-- In exponential characteristic `1`, every ideal `I` is Frobenius closed. -/
theorem isFrobeniusClosed_one_char (I : Ideal R) [ExpChar R 1] :
    I.IsFrobeniusClosed 1 := by rw [isFrobeniusClosed_def, frobeniusClosure_one_char]

/-- Pushing forward a generating set `S` along `x ↦ x ^ p ^ e` generates `(Ideal.span S)^[p^e]`. -/
theorem frobeniusBracketPow_span (S : Set R) (p e : ℕ) [ExpChar R p] :
    (Ideal.span S).frobeniusBracketPow p e = Ideal.span ((fun x : R ↦ x ^ p ^ e) '' S) := by
  rw [frobeniusBracketPow_def, Ideal.map_span]; rfl

/-- The `e`-th Frobenius bracket power of a principal ideal `(a)` is `(a ^ p ^ e)`. -/
@[simp]
theorem frobeniusBracketPow_span_singleton (a : R) (p e : ℕ) [ExpChar R p] :
    (Ideal.span {a}).frobeniusBracketPow p e = Ideal.span {a ^ p ^ e} := by
  rw [frobeniusBracketPow_span, Set.image_singleton]

/-- Frobenius bracket powers commute with binary ideal sums: `(I ⊔ J)^[p^e] = I^[p^e] ⊔ J^[p^e]`. -/
theorem sup_frobeniusBracketPow (I J : Ideal R) (p e : ℕ) [ExpChar R p] :
    (I ⊔ J).frobeniusBracketPow p e = I.frobeniusBracketPow p e ⊔ J.frobeniusBracketPow p e :=
  Ideal.map_sup I J (iterateFrobenius R p e)

/-- Frobenius bracket powers commute with ideal products: `(I * J)^[p^e] = I^[p^e] * J^[p^e]`. -/
theorem mul_frobeniusBracketPow (I J : Ideal R) (p e : ℕ) [ExpChar R p] :
    (I * J).frobeniusBracketPow p e = I.frobeniusBracketPow p e * J.frobeniusBracketPow p e :=
  Ideal.map_mul (iterateFrobenius R p e) I J

/-- Every Frobenius bracket power is contained in the ordinary power: `I^[p^e] ≤ I ^ p ^ e`. -/
theorem frobeniusBracketPow_le_pow (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    I.frobeniusBracketPow p e ≤ I ^ p ^ e := by
  rw [frobeniusBracketPow_def, Ideal.map_le_iff_le_comap]
  exact fun _ hx ↦ Ideal.pow_mem_pow hx (p ^ e)

/-- Every Frobenius bracket power of an ideal is contained in the ideal itself: `I^[p^e] ≤ I`. -/
theorem frobeniusBracketPow_le_self (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    I.frobeniusBracketPow p e ≤ I :=
  (I.frobeniusBracketPow_le_pow p e).trans (Ideal.pow_le_self (expChar_pow_pos R p e).ne')

/-- **Pigeonhole power bound for Frobenius bracket powers**: for any finite generating set
`s : Finset R` (including `s = ∅`), `(Ideal.span s) ^ (s.card * (p ^ e - 1) + 1)` is contained in
`(Ideal.span s).frobeniusBracketPow p e`. -/
theorem pow_le_frobeniusBracketPow_span_finset (s : Finset R) (p e : ℕ) [ExpChar R p] :
    Ideal.span (s : Set R) ^ (s.card * (p ^ e - 1) + 1) ≤
      (Ideal.span (s : Set R)).frobeniusBracketPow p e := by
  have hbr : (Ideal.span (s : Set R)).frobeniusBracketPow p e =
      (Ideal.span (s : Set R)).bracketPow (p ^ e) := by
    rw [frobeniusBracketPow_def, Ideal.map, Ideal.bracketPow_def]; rfl
  exact hbr ▸ Ideal.pow_le_bracketPow_of_span_finset s (expChar_pow_pos R p e).ne'

/-- For any finitely generated ideal `I`, some positive power of `I` is contained in
`I.frobeniusBracketPow p e`. -/
theorem exists_pow_le_frobeniusBracketPow {I : Ideal R} (hI : I.FG) (p e : ℕ) [ExpChar R p] :
    ∃ N : ℕ, 0 < N ∧ I ^ N ≤ I.frobeniusBracketPow p e := by
  rcases hI with ⟨s, rfl⟩
  exact ⟨s.card * (p ^ e - 1) + 1, Nat.succ_pos _, pow_le_frobeniusBracketPow_span_finset s p e⟩

/-- Taking Frobenius bracket powers preserves the radical of any ideal `I`:
`(I^[p^e]).radical = I.radical`. -/
@[simp]
theorem radical_frobeniusBracketPow (I : Ideal R) (p e : ℕ) [ExpChar R p] :
    (I.frobeniusBracketPow p e).radical = I.radical :=
  le_antisymm (Ideal.radical_mono (I.frobeniusBracketPow_le_self p e)) fun x ⟨k, hxk⟩ ↦
    ⟨k * p ^ e, pow_mul x k (p ^ e) ▸ Ideal.mem_map_of_mem (iterateFrobenius R p e) hxk⟩

/-! ### 3. Frobenius closure calculus and flat Frobenius commutation -/

/-- The Frobenius closure of any ideal is contained in its radical: `I^F ≤ √I`. -/
theorem frobeniusClosure_le_radical (I : Ideal R) (p : ℕ) [ExpChar R p] :
    I.frobeniusClosure p ≤ I.radical := fun _ hx ↦
  let ⟨e, he⟩ := (mem_frobeniusClosure_iff p).mp hx
  ⟨p ^ e, I.frobeniusBracketPow_le_self p e he⟩

/-- Frobenius closure is monotone with respect to ideal inclusion. -/
theorem frobeniusClosure_mono {I J : Ideal R} (p : ℕ) [ExpChar R p] (hIJ : I ≤ J) :
    I.frobeniusClosure p ≤ J.frobeniusClosure p :=
  iSup_mono fun e ↦ frobeniusContraction_mono p e hIJ

/-- The Frobenius closure of an intersection is contained in the intersection of Frobenius
closures: `(I ⊓ J)^F ≤ I^F ⊓ J^F`. -/
theorem frobeniusClosure_inf_le (I J : Ideal R) (p : ℕ) [ExpChar R p] :
    (I ⊓ J).frobeniusClosure p ≤ I.frobeniusClosure p ⊓ J.frobeniusClosure p :=
  le_inf (frobeniusClosure_mono p inf_le_left) (frobeniusClosure_mono p inf_le_right)

/-- Frobenius closure is idempotent: `(I^F)^F = I^F`. -/
@[simp]
theorem frobeniusClosure_frobeniusClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.frobeniusClosure p).frobeniusClosure p = I.frobeniusClosure p := by
  refine le_antisymm (fun x hx ↦ ?_) ((I.frobeniusClosure p).le_frobeniusClosure p)
  rw [mem_frobeniusClosure_iff] at hx ⊢
  rcases hx with ⟨e, he⟩
  have h1 : ∀ z : R, z ∈ (I.frobeniusClosure p).frobeniusBracketPow p e →
      ∃ e' : ℕ, z ^ p ^ e' ∈ I.frobeniusBracketPow p (e + e') := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨y, hy, rfl⟩
      rcases (mem_frobeniusClosure_iff p).mp hy with ⟨e', he'⟩
      refine ⟨e', ?_⟩
      rw [iterateFrobenius_def, ← pow_mul, mul_comm (p ^ e), pow_mul, add_comm e e',
        ← frobeniusBracketPow_frobeniusBracketPow, frobeniusBracketPow_def]
      exact Ideal.mem_map_of_mem (iterateFrobenius R p e) he'
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨e₁, he₁⟩
      rcases ihv with ⟨e₂, he₂⟩
      refine ⟨max e₁ e₂, ?_⟩
      rw [add_pow_expChar_pow]
      have hlift : ∀ {w : R} {m : ℕ}, m ≤ max e₁ e₂ → w ^ p ^ m ∈ I.frobeniusBracketPow p (e + m) →
          w ^ p ^ max e₁ e₂ ∈ I.frobeniusBracketPow p (e + max e₁ e₂) := fun hm hw ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
        rw [hk, pow_add, pow_mul, ← add_assoc, ← frobeniusBracketPow_frobeniusBracketPow,
          frobeniusBracketPow_def]
        exact Ideal.mem_map_of_mem (iterateFrobenius R p k) hw
      exact add_mem (hlift (le_max_left e₁ e₂) he₁) (hlift (le_max_right e₁ e₂) he₂)
    | smul r u _ ihu =>
      rcases ihu with ⟨e', he'⟩
      exact ⟨e', by rw [smul_eq_mul, mul_pow]; exact Ideal.mul_mem_left _ _ he'⟩
  rcases h1 (x ^ p ^ e) he with ⟨e', he'⟩
  exact ⟨e + e', by rwa [← pow_mul, ← pow_add] at he'⟩

/-- For every ideal `I`, its Frobenius closure `I.frobeniusClosure p` is Frobenius closed. -/
theorem isFrobeniusClosed_frobeniusClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.frobeniusClosure p).IsFrobeniusClosed p := I.frobeniusClosure_frobeniusClosure p

/-- Every radical ideal is Frobenius closed. -/
theorem IsRadical.isFrobeniusClosed {I : Ideal R} (hI : I.IsRadical) (p : ℕ) [ExpChar R p] :
    I.IsFrobeniusClosed p :=
  le_antisymm ((I.frobeniusClosure_le_radical p).trans hI.radical.le) (I.le_frobeniusClosure p)

/-- Every prime ideal is Frobenius closed. -/
theorem IsPrime.isFrobeniusClosed {I : Ideal R} (hI : I.IsPrime) (p : ℕ) [ExpChar R p] :
    I.IsFrobeniusClosed p := hI.isRadical.isFrobeniusClosed p

/-- Taking the Frobenius closure of an ideal preserves its radical: `(I^F).radical = I.radical`. -/
@[simp]
theorem radical_frobeniusClosure (I : Ideal R) (p : ℕ) [ExpChar R p] :
    (I.frobeniusClosure p).radical = I.radical :=
  le_antisymm
    ((Ideal.radical_mono (I.frobeniusClosure_le_radical p)).trans (Ideal.radical_idem I).le)
    (Ideal.radical_mono (I.le_frobeniusClosure p))

/-- **Global one-step contraction criterion**: every ideal of `R` is Frobenius closed if and only
if every ideal satisfies `K.frobeniusContraction p 1 = K`. -/
theorem forall_isFrobeniusClosed_iff (p : ℕ) [ExpChar R p] :
    (∀ K : Ideal R, K.IsFrobeniusClosed p) ↔ ∀ K : Ideal R, K.frobeniusContraction p 1 = K := by
  refine ⟨fun h K ↦ le_antisymm (fun x hx ↦ ?_) (K.le_frobeniusContraction p 1), fun h K ↦ ?_⟩
  · exact (h K).le ((mem_frobeniusClosure_iff p).mpr ⟨1, hx⟩)
  · have hiter : ∀ (e : ℕ) (L : Ideal R), L.frobeniusContraction p e = L := fun e ↦ by
      induction e with
      | zero => exact fun L ↦ L.frobeniusContraction_zero p
      | succ e ih =>
        intro L
        have hstep : iterateFrobenius R p (e + 1) =
            (iterateFrobenius R p 1).comp (iterateFrobenius R p e) := by
          rw [← iterateFrobenius_add, add_comm]
        rw [frobeniusContraction_def, ← frobeniusBracketPow_frobeniusBracketPow, hstep,
          ← Ideal.comap_comap, ← frobeniusContraction_def, h (L.frobeniusBracketPow p e),
          ← frobeniusContraction_def, ih L]
    exact (isFrobeniusClosed_iff p).mpr fun e x hx ↦ (hiter e K).le hx

end CommSemiring

section FlatFrobenius

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R` of exponential characteristic `p`, `iterateFrobenius R p e` is
faithfully flat if and only if it is flat, since `PrimeSpectrum.comap (iterateFrobenius R p e)`
fixes every prime ideal. -/
theorem _root_.RingHom.faithfullyFlat_iterateFrobenius_iff_flat (p : ℕ) [ExpChar R p] (e : ℕ) :
    (iterateFrobenius R p e).FaithfullyFlat ↔ (iterateFrobenius R p e).Flat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  exact ⟨And.left, fun h ↦ ⟨h, fun P ↦ ⟨P, PrimeSpectrum.ext <| Ideal.ext fun _ ↦
    P.isPrime.pow_mem_iff_mem (p ^ e) (expChar_pow_pos R p e)⟩⟩⟩

/-- Over a commutative ring `R` with flat Frobenius endomorphism, Frobenius bracket powers commute
with binary intersections: `(I ⊓ J)^[p^e] = I^[p^e] ⊓ J^[p^e]`. -/
theorem inf_frobeniusBracketPow_of_flat {p : ℕ} [ExpChar R p] (hF : (frobenius R p).Flat)
    (I J : Ideal R) (e : ℕ) :
    (I ⊓ J).frobeniusBracketPow p e = I.frobeniusBracketPow p e ⊓ J.frobeniusBracketPow p e :=
  (TauCeti.flat_iterateFrobenius p hF e).map_inf I J

/-- Over a commutative ring `R` with flat Frobenius endomorphism, Frobenius bracket powers commute
with colon ideals by finitely generated ideals `J`: `(I :_R J)^[p^e] = (I^[p^e] :_R J^[p^e])`. -/
theorem colon_frobeniusBracketPow_of_flat {p : ℕ} [ExpChar R p] (hF : (frobenius R p).Flat)
    (I : Ideal R) {J : Ideal R} (hJ : J.FG) (e : ℕ) :
    (I.colon (J : Set R)).frobeniusBracketPow p e =
      (I.frobeniusBracketPow p e).colon (J.frobeniusBracketPow p e : Set R) :=
  @Ideal.map_colon_of_flat R R _ _ (iterateFrobenius R p e).toAlgebra
    (TauCeti.flat_iterateFrobenius p hF e) I J hJ

/-- Over a commutative ring `R` whose Frobenius endomorphism is flat, every ideal `I` is Frobenius
closed (`I^F = I`). -/
theorem isFrobeniusClosed_of_flat {p : ℕ} [ExpChar R p] (hF : (frobenius R p).Flat)
    (I : Ideal R) : I.IsFrobeniusClosed p := by
  refine (forall_isFrobeniusClosed_iff p).mpr (fun K ↦ ?_) I
  have hff : (frobenius R p).FaithfullyFlat := by
    rwa [← iterateFrobenius_one (R := R) p, RingHom.faithfullyFlat_iterateFrobenius_iff_flat,
      iterateFrobenius_one]
  rw [frobeniusContraction_def, frobeniusBracketPow_def, iterateFrobenius_one]
  exact @Ideal.comap_map_eq_self_of_faithfullyFlat R R _ _ (frobenius R p).toAlgebra hff K

/-- Over a commutative ring `R` with flat Frobenius endomorphism, `I.frobeniusClosure p = I`. -/
theorem frobeniusClosure_eq_self_of_flat {p : ℕ} [ExpChar R p] (hF : (frobenius R p).Flat)
    (I : Ideal R) : I.frobeniusClosure p = I := isFrobeniusClosed_of_flat hF I

end FlatFrobenius

end Ideal
