module

public import PaperLib.Algebra.Lie.LyndonShirshov.ShirshovWords
public import PaperLib.RingTheory.Groebner.DiamondLemma.Shirshov
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Algebra.Lie.Free.Grading

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Order.RelClasses

/-!
# Lyndon–Shirshov Basis of Free Lie Algebras and Associative Embedding

This module constructs the Lyndon–Shirshov `R`-module basis of `FreeLieAlgebra R X` over an
arbitrary commutative ring `R` and linearly ordered alphabet `X`, proves injectivity of the
canonical associative embedding into `MonoidAlgebra R (FreeMonoid X)`, and establishes the
associative Lyndon–Shirshov leading-word theorem:

1. **Associative embedding (`FreeLieAlgebra.toMonoidAlgebra`)**: the canonical `R`-Lie algebra
   homomorphism `FreeLieAlgebra R X →ₗ⁅R⁆ MonoidAlgebra R (FreeMonoid X)` induced by
   `x ↦ MonoidAlgebra.single (FreeMonoid.of x) 1`, together with commutator evaluation
   `FreeMagma.commutatorEval` and word-length homogeneity.
2. **Upper-triangularity (`FreeMagma.IsLexDescending`)**: for every lex-descending magma tree `t`
   (including every `FreeMagma.IsNLSW`, every `FreeMonoid.stdBracket w hw`, and every Shirshov
   special bracketing `FreeMonoid.shirshovSpecialBracket`), the associative image of
   `TauCeti.FreeLieAlgebra.word R t` is homogeneous of length `t.yield.toList.length`, has
   coefficient `1` at `t.yield`, and has all other support words strictly below `t.yield` in both
   `FreeMonoid.ShirshovLex` and `FreeMonoid.DegLex` (hence is monic with leading word `t.yield`
   when `R` is nontrivial).
3. **Lyndon–Shirshov basis and associative embedding**: `R`-linear independence via maximal
   `DegLex` support terms, `R`-spanning via Jacobi induction on finite subalphabets and reverse
   `ShirshovLex` rank, the resulting bases `FreeLieAlgebra.lyndonShirshovBasis` and
   `FreeLieAlgebra.nlswBasis`, injectivity `FreeLieAlgebra.toMonoidAlgebra_injective`, and the
   leading-word theorem (`FreeLieAlgebra.isALSW_leadingWord_toMonoidAlgebra`,
   `FreeLieAlgebra.leadingCoeff_toMonoidAlgebra`).

## Main declarations

- `FreeMagma.commutatorEval`, `FreeLieAlgebra.toMonoidAlgebra`,
  `FreeLieAlgebra.toMonoidAlgebra_of`, `FreeLieAlgebra.toMonoidAlgebra_lie`,
  `FreeLieAlgebra.toMonoidAlgebra_word`,
  `FreeLieAlgebra.length_eq_of_mem_support_toMonoidAlgebra_word`.
- `FreeLieAlgebra.lyndonShirshovWord`, `FreeLieAlgebra.lyndonShirshovWord_of`,
  `FreeMagma.IsLexDescending`, `FreeMagma.IsNLSW.isLexDescending`,
  `FreeMonoid.IsShirshovCtx.isLexDescending_plugCtx`,
  `FreeMonoid.isLexDescending_shirshovSpecialBracket`.
- `FreeLieAlgebra.coeff_lie_eq_one_and_degLex_le`,
  `FreeLieAlgebra.coeff_toMonoidAlgebra_word_self`,
  `FreeLieAlgebra.toShirshovLex_lt_of_mem_support_toMonoidAlgebra_word`,
  `FreeLieAlgebra.leadingWord_toMonoidAlgebra_word`,
  `FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_word`,
  `FreeLieAlgebra.coeff_toMonoidAlgebra_lyndonShirshovWord`,
  `FreeLieAlgebra.toShirshovLex_lt_of_mem_support_toMonoidAlgebra_lyndonShirshovWord`,
  `FreeLieAlgebra.leadingWord_toMonoidAlgebra_lyndonShirshovWord`,
  `FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_lyndonShirshovWord`,
  `FreeLieAlgebra.leadingWord_toMonoidAlgebra_shirshovSpecialBracket`,
  `FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_shirshovSpecialBracket`.
- `FreeLieAlgebra.linearIndependent_toMonoidAlgebra_lyndonShirshovWord`,
  `FreeLieAlgebra.linearIndependent_lyndonShirshovWord`,
  `FreeLieAlgebra.span_range_lyndonShirshovWord`,
  `FreeMagma.nlswEquivAlsw`, `FreeLieAlgebra.lyndonShirshovBasis`, `FreeLieAlgebra.nlswBasis`,
  `FreeLieAlgebra.toMonoidAlgebra_injective`,
  `FreeLieAlgebra.isALSW_leadingWord_toMonoidAlgebra`,
  `FreeLieAlgebra.leadingCoeff_toMonoidAlgebra`.

## References

* Yuqun Chen, Yu Li, Qingyan Tang, *Gröbner-Shirshov bases for some Lie algebras*,
  arXiv:1305.4546 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

/-! ### Associative embedding and magma commutator evaluation -/

namespace FreeMagma

section CommutatorEval

/-- Commutator evaluation of a magma tree `t : FreeMagma X` in an associative ring `A` along a
map `f : X → A`, sending `u * v` to `eval u * eval v - eval v * eval u`. -/
def commutatorEval {X A : Type*} [Ring A] (f : X → A) : FreeMagma X → A
  | .of x => f x
  | .mul u v => commutatorEval f u * commutatorEval f v - commutatorEval f v * commutatorEval f u

/-- Definitional unfolding of `FreeMagma.commutatorEval`. -/
lemma commutatorEval_def {X A : Type*} [Ring A] (f : X → A) (t : FreeMagma X) :
    t.commutatorEval f = match t with
      | .of x => f x
      | .mul u v => u.commutatorEval f * v.commutatorEval f -
          v.commutatorEval f * u.commutatorEval f := by
  cases t <;> rfl

@[simp] lemma commutatorEval_of {X A : Type*} [Ring A] (f : X → A) (x : X) :
    (of x).commutatorEval f = f x := rfl

@[simp] lemma commutatorEval_mul {X A : Type*} [Ring A] (f : X → A) (u v : FreeMagma X) :
    (u * v).commutatorEval f =
      u.commutatorEval f * v.commutatorEval f - v.commutatorEval f * u.commutatorEval f := rfl

end CommutatorEval

end FreeMagma

namespace FreeLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section ToMonoidAlgebra

/-- Canonical `R`-Lie algebra homomorphism from `FreeLieAlgebra R X` into the associative
monoid algebra `MonoidAlgebra R (FreeMonoid X)` endowed with the commutator bracket, sending
`FreeLieAlgebra.of R x` to `MonoidAlgebra.single (FreeMonoid.of x) 1`. -/
noncomputable def toMonoidAlgebra (R : Type*) [CommRing R] {X : Type*} :
    FreeLieAlgebra R X →ₗ⁅R⁆ MonoidAlgebra R (FreeMonoid X) :=
  FreeLieAlgebra.lift R fun x ↦ MonoidAlgebra.single (FreeMonoid.of x) 1

/-- Definitional unfolding of `FreeLieAlgebra.toMonoidAlgebra`. -/
lemma toMonoidAlgebra_def (R : Type*) [CommRing R] {X : Type*} :
    toMonoidAlgebra R (X := X) =
      FreeLieAlgebra.lift R fun x ↦ MonoidAlgebra.single (FreeMonoid.of x) 1 := rfl

@[simp] lemma toMonoidAlgebra_of (R : Type*) [CommRing R] {X : Type*} (x : X) :
    toMonoidAlgebra R (FreeLieAlgebra.of R x) = MonoidAlgebra.single (FreeMonoid.of x) 1 :=
  FreeLieAlgebra.lift_of_apply _ x

/-- Compatibility of `FreeLieAlgebra.toMonoidAlgebra` with Lie brackets as associative ring
commutators. -/
theorem toMonoidAlgebra_lie (R : Type*) [CommRing R] {X : Type*}
    (a b : FreeLieAlgebra R X) :
    toMonoidAlgebra R ⁅a, b⁆ =
      toMonoidAlgebra R a * toMonoidAlgebra R b - toMonoidAlgebra R b * toMonoidAlgebra R a := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]

/-- Evaluating `FreeLieAlgebra.toMonoidAlgebra` on `TauCeti.FreeLieAlgebra.word R t` equals
commutator evaluation in `MonoidAlgebra R (FreeMonoid X)`. -/
theorem toMonoidAlgebra_word (R : Type*) [CommRing R] {X : Type*} (t : FreeMagma X) :
    toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t) =
      t.commutatorEval (fun x ↦ MonoidAlgebra.single (FreeMonoid.of x) 1) := by
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    rw [TauCeti.FreeLieAlgebra.word_of, toMonoidAlgebra_of, FreeMagma.commutatorEval_of]
  | ih2 u v ihu ihv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, toMonoidAlgebra_lie, ihu, ihv,
      FreeMagma.commutatorEval_mul]

/-- Every word in the support of `toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)` has the
same length as `t.yield`. -/
theorem length_eq_of_mem_support_toMonoidAlgebra_word (R : Type*) [CommRing R] {X : Type*}
    (t : FreeMagma X) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support) :
    z.toList.length = t.yield.toList.length := by
  classical
  induction t using FreeMagma.recOnMul generalizing z with
  | ih1 x =>
    rw [TauCeti.FreeLieAlgebra.word_of, toMonoidAlgebra_of] at hz
    have hzx : z = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    simp [hzx]
  | ih2 u v ihu ihv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, toMonoidAlgebra_lie] at hz
    rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz1 | hz2
    · obtain ⟨a, ha, b, hb, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz1)
      simp [ihu ha, ihv hb]
    · obtain ⟨b, hb, a, ha, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz2)
      simp [ihu ha, ihv hb, Nat.add_comm]

end ToMonoidAlgebra

end FreeLieAlgebra

/-! ### Lyndon–Shirshov Lie elements and lex-descending magma trees -/

namespace FreeMagma

section LexDescending

variable {X : Type*} [LinearOrder X]

/-- A magma tree `t : FreeMagma X` is lex-descending if at every internal node `l * r`, both
subtrees are lex-descending, `l.yield` and `r.yield` are `FreeMonoid.IsALSW`, and
`toShirshovLex r.yield < toShirshovLex l.yield`. -/
def IsLexDescending : FreeMagma X → Prop
  | .of _ => True
  | .mul l r => l.IsLexDescending ∧ r.IsLexDescending ∧
      FreeMonoid.IsALSW l.yield ∧ FreeMonoid.IsALSW r.yield ∧
      FreeMonoid.toShirshovLex r.yield < FreeMonoid.toShirshovLex l.yield

/-- Definitional unfolding of `FreeMagma.IsLexDescending`. -/
lemma isLexDescending_def (t : FreeMagma X) :
    t.IsLexDescending = match t with
      | .of _ => True
      | .mul l r => l.IsLexDescending ∧ r.IsLexDescending ∧
          FreeMonoid.IsALSW l.yield ∧ FreeMonoid.IsALSW r.yield ∧
          FreeMonoid.toShirshovLex r.yield < FreeMonoid.toShirshovLex l.yield := by
  cases t <;> rfl

@[simp] lemma isLexDescending_of (x : X) : (of x).IsLexDescending := trivial

@[simp] lemma isLexDescending_mul (l r : FreeMagma X) :
    (l * r).IsLexDescending ↔ l.IsLexDescending ∧ r.IsLexDescending ∧
      FreeMonoid.IsALSW l.yield ∧ FreeMonoid.IsALSW r.yield ∧
      FreeMonoid.toShirshovLex r.yield < FreeMonoid.toShirshovLex l.yield :=
  Iff.rfl

/-- The associative yield of any lex-descending magma tree is an `IsALSW`. -/
theorem IsLexDescending.isALSW {t : FreeMagma X} (ht : t.IsLexDescending) :
    FreeMonoid.IsALSW t.yield := by
  cases t with
  | of x => exact FreeMonoid.isALSW_of x
  | mul l r => exact FreeMonoid.isALSW_mul_of_lt ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2

/-- Every non-associative Lyndon–Shirshov word is lex-descending. -/
theorem IsNLSW.isLexDescending {t : FreeMagma X} (ht : t.IsNLSW) : t.IsLexDescending := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => exact isLexDescending_of x
  | ih2 l r ihl ihr =>
    exact ⟨ihl ht.left, ihr ht.right, ht.left.isALSW, ht.right.isALSW, ht.right_lt_left⟩

end LexDescending

end FreeMagma

namespace FreeMonoid

section LexDescending

variable {X : Type*} [LinearOrder X]

/-- Plugging a lex-descending tree `t` with yield `u` into a Shirshov context
`IsShirshovCtx u ctx` produces a lex-descending magma tree. -/
theorem IsShirshovCtx.isLexDescending_plugCtx {u : FreeMonoid X}
    {ctx : List (Bool × FreeMagma X)} (hctx : IsShirshovCtx u ctx)
    {t : FreeMagma X} (ht : t.IsLexDescending) (hy : t.yield = u) :
    (plugCtx ctx t).IsLexDescending := by
  induction ctx with
  | nil => simpa only [plugCtx_nil] using ht
  | cons p rest ih =>
    rcases p with ⟨dir, sib⟩
    cases dir
    · rw [isShirshovCtx_cons_false] at hctx
      rcases hctx with ⟨hsib, hrest, hlt⟩
      rw [plugCtx_cons_false, FreeMagma.isLexDescending_mul]
      have hplug := ih hrest
      have hy_plug : (plugCtx rest t).yield = (ctxYield rest).1 * u * (ctxYield rest).2 := by
        rw [yield_plugCtx, hy]
      exact ⟨hsib.isLexDescending, hplug, hsib.isALSW, hplug.isALSW, hy_plug ▸ hlt⟩
    · rw [isShirshovCtx_cons_true] at hctx
      rcases hctx with ⟨hsib, hrest, hlt⟩
      rw [plugCtx_cons_true, FreeMagma.isLexDescending_mul]
      have hplug := ih hrest
      have hy_plug : (plugCtx rest t).yield = (ctxYield rest).1 * u * (ctxYield rest).2 := by
        rw [yield_plugCtx, hy]
      exact ⟨hplug, hsib.isLexDescending, hplug.isALSW, hsib.isALSW, hy_plug ▸ hlt⟩

/-- Shirshov's special bracketing `[a * u * b]_u` is lex-descending whenever `a * u * b` and `u`
are `IsALSW`. -/
theorem isLexDescending_shirshovSpecialBracket {a u b : FreeMonoid X}
    (hw : IsALSW (a * u * b)) (hu : IsALSW u) :
    (shirshovSpecialBracket a u b hu.ne_one).IsLexDescending := by
  rw [shirshovSpecialBracket_def]
  exact (isShirshovCtx_shirshovSpecialCtx hw hu).isLexDescending_plugCtx
    (isNLSW_stdBracket hu).isLexDescending (yield_stdBracket hu.ne_one)

end LexDescending

end FreeMonoid

namespace FreeLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section LyndonShirshovWord

/-- The Lyndon–Shirshov Lie element `[w]_{\mathrm{Lie}}` in `FreeLieAlgebra R X`, defined as the
Lie evaluation of the standard bracketing `FreeMonoid.stdBracket w hw`. -/
noncomputable def lyndonShirshovWord (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (w : FreeMonoid X) (hw : w ≠ 1) : FreeLieAlgebra R X :=
  TauCeti.FreeLieAlgebra.word R (FreeMonoid.stdBracket w hw)

/-- Definitional unfolding of `FreeLieAlgebra.lyndonShirshovWord`. -/
lemma lyndonShirshovWord_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (w : FreeMonoid X) (hw : w ≠ 1) :
    lyndonShirshovWord R w hw = TauCeti.FreeLieAlgebra.word R (FreeMonoid.stdBracket w hw) := rfl

@[simp] lemma lyndonShirshovWord_of (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (x : X) :
    lyndonShirshovWord R (FreeMonoid.of x) (FreeMonoid.of_ne_one x) = FreeLieAlgebra.of R x := by
  rw [lyndonShirshovWord_def, FreeMonoid.stdBracket_of, TauCeti.FreeLieAlgebra.word_of]

/-- Congruence for `FreeLieAlgebra.lyndonShirshovWord` with respect to equality of words. -/
lemma lyndonShirshovWord_congr (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {u v : FreeMonoid X} (hu : u ≠ 1) (hv : v ≠ 1) (h : u = v) :
    lyndonShirshovWord R u hu = lyndonShirshovWord R v hv := by
  subst h; rfl

/-- Evaluation of any `IsNLSW` tree `t` in `FreeLieAlgebra R X` equals `lyndonShirshovWord` of
its yield. -/
lemma lyndonShirshovWord_yield_eq_word (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {t : FreeMagma X} (ht : t.IsNLSW) :
    lyndonShirshovWord R t.yield t.yield_ne_one = TauCeti.FreeLieAlgebra.word R t := by
  rw [lyndonShirshovWord_def, ← FreeMonoid.eq_stdBracket_of_isNLSW ht]

end LyndonShirshovWord

/-! ### Upper-triangularity in `MonoidAlgebra R (FreeMonoid X)` -/

section UpperTriangular

section

variable {R X : Type*} [CommRing R] [LinearOrder X]

private lemma toDegLex_mul_le_mul {u u' v v' : FreeMonoid X}
    (hu : FreeMonoid.toDegLex u ≤ FreeMonoid.toDegLex u')
    (hv : FreeMonoid.toDegLex v ≤ FreeMonoid.toDegLex v') :
    FreeMonoid.toDegLex (u * v) ≤ FreeMonoid.toDegLex (u' * v') := by
  have h1 : FreeMonoid.toDegLex (u * v) ≤ FreeMonoid.toDegLex (u' * v) := by
    rcases hu.eq_or_lt with heq | hlt
    · rw [FreeMonoid.toDegLex.injective heq]
    · simpa only [map_mul] using
        (FreeMonoid.DegLex.mul_lt_mul_right hlt (FreeMonoid.toDegLex v)).le
  have h2 : FreeMonoid.toDegLex (u' * v) ≤ FreeMonoid.toDegLex (u' * v') := by
    rcases hv.eq_or_lt with heq | hlt
    · rw [FreeMonoid.toDegLex.injective heq]
    · simpa only [map_mul] using
        (FreeMonoid.DegLex.mul_lt_mul_left hlt (FreeMonoid.toDegLex u')).le
  exact h1.trans h2

/-- Commutator leading-term engine: if `P` and `Q` in `MonoidAlgebra R (FreeMonoid X)` have
coefficient `1` at `y₁, y₂ : FreeMonoid X` and all support words `≤ y₁, y₂` in `FreeMonoid.DegLex`,
where `y₁, y₂` are `IsALSW` with `toShirshovLex y₂ < toShirshovLex y₁`, then `P * Q - Q * P` has
coefficient `1` at `y₁ * y₂` and all support words `≤ y₁ * y₂` in `FreeMonoid.DegLex`. -/
theorem coeff_lie_eq_one_and_degLex_le {P Q : MonoidAlgebra R (FreeMonoid X)}
    {y₁ y₂ : FreeMonoid X} (hy₁ : FreeMonoid.IsALSW y₁) (hy₂ : FreeMonoid.IsALSW y₂)
    (hlt : FreeMonoid.toShirshovLex y₂ < FreeMonoid.toShirshovLex y₁)
    (hP1 : P.coeff y₁ = 1)
    (hP2 : ∀ z ∈ P.coeff.support, FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex y₁)
    (hQ1 : Q.coeff y₂ = 1)
    (hQ2 : ∀ z ∈ Q.coeff.support, FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex y₂) :
    (P * Q - Q * P).coeff (y₁ * y₂) = 1 ∧
      ∀ z ∈ (P * Q - Q * P).coeff.support,
        FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex (y₁ * y₂) := by
  classical
  have hy_al : FreeMonoid.IsALSW (y₁ * y₂) := FreeMonoid.isALSW_mul_of_lt hy₁ hy₂ hlt
  have hswap_lt : FreeMonoid.toDegLex (y₂ * y₁) < FreeMonoid.toDegLex (y₁ * y₂) :=
    (FreeMonoid.isALSW_iff.mp hy_al).2 y₁ y₂ hy₁.ne_one hy₂.ne_one rfl
  have hQP_lt : ∀ z ∈ (Q * P).coeff.support,
      FreeMonoid.toDegLex z < FreeMonoid.toDegLex (y₁ * y₂) := by
    intro z hz
    obtain ⟨v, hv, u, hu, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset Q P hz)
    exact (toDegLex_mul_le_mul (hQ2 v hv) (hP2 u hu)).trans_lt hswap_lt
  have hQP_zero : (Q * P).coeff (y₁ * y₂) = 0 := by
    by_contra hne
    exact lt_irrefl _ (hQP_lt (y₁ * y₂) (Finsupp.mem_support_iff.mpr hne))
  have huniq : UniqueMul P.coeff.support Q.coeff.support y₁ y₂ := by
    intro u v hu hv heq
    have hu_eq : u = y₁ := by
      by_contra hne
      have hult : FreeMonoid.toDegLex u < FreeMonoid.toDegLex y₁ :=
        lt_of_le_of_ne (hP2 u hu) fun h ↦ hne (FreeMonoid.toDegLex.injective h)
      have hlt_prod : FreeMonoid.toDegLex (u * v) < FreeMonoid.toDegLex (y₁ * y₂) := by
        have hmul1 : FreeMonoid.toDegLex (u * v) < FreeMonoid.toDegLex (y₁ * v) := by
          simpa only [map_mul] using
            FreeMonoid.DegLex.mul_lt_mul_right hult (FreeMonoid.toDegLex v)
        have hmul2 : FreeMonoid.toDegLex (y₁ * v) ≤ FreeMonoid.toDegLex (y₁ * y₂) :=
          toDegLex_mul_le_mul le_rfl (hQ2 v hv)
        exact hmul1.trans_le hmul2
      rw [heq] at hlt_prod
      exact lt_irrefl _ hlt_prod
    subst hu_eq
    exact ⟨rfl, mul_left_cancel heq⟩
  have hPQ_one : (P * Q).coeff (y₁ * y₂) = 1 := by
    rw [MonoidAlgebra.coeff_mul_mul_of_uniqueMul huniq, hP1, hQ1, mul_one]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [MonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply, hPQ_one, hQP_zero, sub_zero]
  · rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz1 | hz2
    · obtain ⟨u, hu, v, hv, rfl⟩ :=
        Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset P Q hz1)
      exact toDegLex_mul_le_mul (hP2 u hu) (hQ2 v hv)
    · exact (hQP_lt z hz2).le

end

private lemma toMonoidAlgebra_word_degLex_aux (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {t : FreeMagma X} (ht : t.IsLexDescending) :
    (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff t.yield = 1 ∧
      ∀ z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support,
        FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex t.yield := by
  classical
  induction t using FreeMagma.recOnMul with
  | ih1 x =>
    rw [TauCeti.FreeLieAlgebra.word_of, toMonoidAlgebra_of, FreeMagma.yield_of]
    refine ⟨by simp, fun z hz ↦ ?_⟩
    have hzx : z = FreeMonoid.of x := Finset.mem_singleton.mp (Finsupp.support_single_subset hz)
    simp [hzx]
  | ih2 l r ihl ihr =>
    rw [FreeMagma.isLexDescending_mul] at ht
    rcases ihl ht.1 with ⟨hl1, hl2⟩
    rcases ihr ht.2.1 with ⟨hr1, hr2⟩
    rw [TauCeti.FreeLieAlgebra.word_mul, toMonoidAlgebra_lie, FreeMagma.yield_mul]
    exact coeff_lie_eq_one_and_degLex_le ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2 hl1 hl2 hr1 hr2

/-- For any lex-descending magma tree `t`, `toMonoidAlgebra R (word R t)` has coefficient `1` at
`t.yield`. -/
theorem coeff_toMonoidAlgebra_word_self (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {t : FreeMagma X} (ht : t.IsLexDescending) :
    (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff t.yield = 1 :=
  (toMonoidAlgebra_word_degLex_aux R ht).1

/-- For any lex-descending magma tree `t`, every word in the support of
`toMonoidAlgebra R (word R t)` is `≤ t.yield` in `FreeMonoid.DegLex`. -/
theorem toDegLex_le_of_mem_support_toMonoidAlgebra_word (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] {t : FreeMagma X} (ht : t.IsLexDescending) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support) :
    FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex t.yield :=
  (toMonoidAlgebra_word_degLex_aux R ht).2 z hz

/-- For any lex-descending magma tree `t`, every word `z ≠ t.yield` in the support of
`toMonoidAlgebra R (word R t)` satisfies `toShirshovLex z < toShirshovLex t.yield`. -/
theorem toShirshovLex_lt_of_mem_support_toMonoidAlgebra_word (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] {t : FreeMagma X} (ht : t.IsLexDescending) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support)
    (hne : z ≠ t.yield) :
    FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex t.yield := by
  have hlen := length_eq_of_mem_support_toMonoidAlgebra_word R t hz
  have hlt : FreeMonoid.toDegLex z < FreeMonoid.toDegLex t.yield :=
    lt_of_le_of_ne (toDegLex_le_of_mem_support_toMonoidAlgebra_word R ht hz)
      fun h ↦ hne (FreeMonoid.toDegLex.injective h)
  exact (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen).mp hlt

/-- For any lex-descending magma tree `t`, every word in the support of
`toMonoidAlgebra R (word R t)` is `≤ t.yield` in `FreeMonoid.ShirshovLex`. -/
theorem toShirshovLex_le_of_mem_support_toMonoidAlgebra_word (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] {t : FreeMagma X} (ht : t.IsLexDescending) {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).coeff.support) :
    FreeMonoid.toShirshovLex z ≤ FreeMonoid.toShirshovLex t.yield := by
  by_cases hne : z = t.yield
  · rw [hne]
  · exact (toShirshovLex_lt_of_mem_support_toMonoidAlgebra_word R ht hz hne).le

section DegLexLeading

variable {R X : Type*} [CommRing R] [LinearOrder X]

open scoped FreeMonoid.DegLex

private lemma degLex_lt_iff_toDegLex_lt {u v : FreeMonoid X} :
    u < v ↔ FreeMonoid.toDegLex u < FreeMonoid.toDegLex v := by
  rw [FreeMonoid.DegLex.freeMonoid_lt_iff, FreeMonoid.DegLex.lt_iff]
  simp only [FreeMonoid.ofDegLex_toDegLex]

/-- Over a nontrivial ring `R`, `toMonoidAlgebra R (word R t)` is nonzero for every lex-descending
tree `t`. -/
theorem toMonoidAlgebra_word_ne_zero [Nontrivial R] {t : FreeMagma X} (ht : t.IsLexDescending) :
    toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t) ≠ 0 := by
  intro h0
  have h1 := coeff_toMonoidAlgebra_word_self R ht
  rw [h0, MonoidAlgebra.coeff_zero, zero_apply] at h1
  exact one_ne_zero h1.symm

/-- Over a nontrivial ring `R`, the `DegLex` leading word of `toMonoidAlgebra R (word R t)` for a
lex-descending tree `t` is `t.yield`. -/
theorem leadingWord_toMonoidAlgebra_word [Nontrivial R] {t : FreeMagma X}
    (ht : t.IsLexDescending)
    (hne : toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t) ≠ 0 :=
      toMonoidAlgebra_word_ne_zero ht) :
    (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).leadingWord hne = t.yield := by
  rw [MonoidAlgebra.leadingWord_eq_iff]
  refine ⟨Finsupp.mem_support_iff.mpr
      (by rw [coeff_toMonoidAlgebra_word_self R ht]; exact one_ne_zero),
    fun z hz ↦ ?_⟩
  rw [← not_lt, degLex_lt_iff_toDegLex_lt]
  exact (toDegLex_le_of_mem_support_toMonoidAlgebra_word R ht hz).not_gt

/-- Over a nontrivial ring `R`, the `DegLex` leading coefficient of
`toMonoidAlgebra R (word R t)` for a lex-descending tree `t` is `1`. -/
theorem leadingCoeff_toMonoidAlgebra_word [Nontrivial R] {t : FreeMagma X}
    (ht : t.IsLexDescending)
    (hne : toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t) ≠ 0 :=
      toMonoidAlgebra_word_ne_zero ht) :
    (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).leadingCoeff hne = 1 := by
  rw [MonoidAlgebra.leadingCoeff_def, leadingWord_toMonoidAlgebra_word ht hne,
    coeff_toMonoidAlgebra_word_self R ht]

/-- Over a nontrivial ring `R`, `toMonoidAlgebra R (word R t)` is `DegLex`-monic for every
lex-descending tree `t`. -/
theorem isMonicPoly_toMonoidAlgebra_word [Nontrivial R] {t : FreeMagma X}
    (ht : t.IsLexDescending) :
    (toMonoidAlgebra R (TauCeti.FreeLieAlgebra.word R t)).IsMonicPoly :=
  MonoidAlgebra.isMonicPoly_iff.mpr
    ⟨toMonoidAlgebra_word_ne_zero ht, leadingCoeff_toMonoidAlgebra_word ht _⟩

end DegLexLeading

/-- For every `w` with `IsALSW w`, `toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)` has
coefficient `1` at `w`. -/
theorem coeff_toMonoidAlgebra_lyndonShirshovWord (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] {w : FreeMonoid X} (hw : FreeMonoid.IsALSW w) :
    (toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)).coeff w = 1 := by
  rw [lyndonShirshovWord_def]
  simpa only [FreeMonoid.yield_stdBracket] using
    coeff_toMonoidAlgebra_word_self R (FreeMonoid.isNLSW_stdBracket hw).isLexDescending

/-- For every `w` with `IsALSW w`, every word `z ≠ w` in the support of
`toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)` satisfies
`toShirshovLex z < toShirshovLex w`. -/
theorem toShirshovLex_lt_of_mem_support_toMonoidAlgebra_lyndonShirshovWord (R : Type*)
    [CommRing R] {X : Type*} [LinearOrder X] {w : FreeMonoid X} (hw : FreeMonoid.IsALSW w)
    {z : FreeMonoid X}
    (hz : z ∈ (toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)).coeff.support)
    (hne : z ≠ w) :
    FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex w := by
  rw [lyndonShirshovWord_def] at hz
  simpa only [FreeMonoid.yield_stdBracket] using
    toShirshovLex_lt_of_mem_support_toMonoidAlgebra_word R
      (FreeMonoid.isNLSW_stdBracket hw).isLexDescending hz
      (by simpa only [FreeMonoid.yield_stdBracket] using hne)

section SpecializationsDegLex

variable {R X : Type*} [CommRing R] [LinearOrder X]

open scoped FreeMonoid.DegLex

/-- Over a nontrivial ring `R`, `toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)` has
`DegLex` leading word `w`. -/
theorem leadingWord_toMonoidAlgebra_lyndonShirshovWord [Nontrivial R] {w : FreeMonoid X}
    (hw : FreeMonoid.IsALSW w)
    (hne : toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one) ≠ 0 := by
      simpa only [lyndonShirshovWord_def] using
        toMonoidAlgebra_word_ne_zero (R := R)
          (FreeMonoid.isNLSW_stdBracket hw).isLexDescending) :
    (toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)).leadingWord hne = w := by
  simpa only [lyndonShirshovWord_def, FreeMonoid.yield_stdBracket] using
    leadingWord_toMonoidAlgebra_word (R := R) (FreeMonoid.isNLSW_stdBracket hw).isLexDescending

/-- Over a nontrivial ring `R`, `toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)` is
`DegLex`-monic. -/
theorem isMonicPoly_toMonoidAlgebra_lyndonShirshovWord [Nontrivial R] {w : FreeMonoid X}
    (hw : FreeMonoid.IsALSW w) :
    (toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)).IsMonicPoly :=
  isMonicPoly_toMonoidAlgebra_word (R := R) (FreeMonoid.isNLSW_stdBracket hw).isLexDescending

/-- Over a nontrivial ring `R`, evaluating Shirshov's special bracketing `[a * u * b]_u` inside
`MonoidAlgebra R (FreeMonoid X)` has `DegLex` leading word `a * u * b`. -/
theorem leadingWord_toMonoidAlgebra_shirshovSpecialBracket [Nontrivial R] {a u b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * u * b)) (hu : FreeMonoid.IsALSW u)
    (hne : toMonoidAlgebra R
      (TauCeti.FreeLieAlgebra.word R
        (FreeMonoid.shirshovSpecialBracket a u b hu.ne_one)) ≠ 0 :=
      toMonoidAlgebra_word_ne_zero (R := R)
        (FreeMonoid.isLexDescending_shirshovSpecialBracket hw hu)) :
    (toMonoidAlgebra R
      (TauCeti.FreeLieAlgebra.word R
        (FreeMonoid.shirshovSpecialBracket a u b hu.ne_one))).leadingWord hne = a * u * b := by
  simpa only [FreeMonoid.yield_shirshovSpecialBracket hw hu] using
    leadingWord_toMonoidAlgebra_word (R := R)
      (FreeMonoid.isLexDescending_shirshovSpecialBracket hw hu)

/-- Over a nontrivial ring `R`, evaluating Shirshov's special bracketing `[a * u * b]_u` inside
`MonoidAlgebra R (FreeMonoid X)` produces a `DegLex`-monic polynomial. -/
theorem isMonicPoly_toMonoidAlgebra_shirshovSpecialBracket [Nontrivial R] {a u b : FreeMonoid X}
    (hw : FreeMonoid.IsALSW (a * u * b)) (hu : FreeMonoid.IsALSW u) :
    (toMonoidAlgebra R
      (TauCeti.FreeLieAlgebra.word R
        (FreeMonoid.shirshovSpecialBracket a u b hu.ne_one))).IsMonicPoly :=
  isMonicPoly_toMonoidAlgebra_word (R := R)
    (FreeMonoid.isLexDescending_shirshovSpecialBracket hw hu)

end SpecializationsDegLex

end UpperTriangular

/-! ### Linear independence via maximal `DegLex` support terms -/

section LinearIndependence

private lemma linearCombination_coeff_max_degLex {ι R X : Type*} [CommRing R] [LinearOrder X]
    {v : ι → MonoidAlgebra R (FreeMonoid X)} {lead : ι → FreeMonoid X}
    (hlead_inj : Function.Injective lead)
    (hlead_one : ∀ i, (v i).coeff (lead i) = 1)
    (hlead_max : ∀ i z, z ∈ (v i).coeff.support →
      FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex (lead i))
    {l : ι →₀ R} (hl : l ≠ 0) :
    ∃ i₀ ∈ l.support,
      (Finsupp.linearCombination R v l).coeff (lead i₀) = l i₀ ∧
      ∀ z ∈ (Finsupp.linearCombination R v l).coeff.support,
        FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex (lead i₀) := by
  have hsupp_ne : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl
  obtain ⟨i₀, hi₀, hi₀_max⟩ :=
    Finset.exists_max_image l.support (fun i ↦ FreeMonoid.toDegLex (lead i)) hsupp_ne
  refine ⟨i₀, hi₀, ?_, ?_⟩
  · have hsum_coeff : (Finsupp.linearCombination R v l).coeff (lead i₀) =
        ∑ i ∈ l.support, l i * (v i).coeff (lead i₀) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, MonoidAlgebra.coeff_sum,
        sum_apply]
      simp only [MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_coeff, Finset.sum_eq_single i₀]
    · rw [hlead_one i₀, mul_one]
    · intro i hi hne
      have hlt : FreeMonoid.toDegLex (lead i) < FreeMonoid.toDegLex (lead i₀) :=
        lt_of_le_of_ne (hi₀_max i hi) fun heq ↦
          hne (hlead_inj (FreeMonoid.toDegLex.injective heq))
      have hzero : (v i).coeff (lead i₀) = 0 := by
        by_contra hc
        exact hlt.not_ge (hlead_max i (lead i₀) (Finsupp.mem_support_iff.mpr hc))
      rw [hzero, mul_zero]
    · intro hnot; exact False.elim (hnot hi₀)
  · intro z hz
    rw [Finsupp.linearCombination_apply, Finsupp.sum, MonoidAlgebra.coeff_sum] at hz
    have hcoeff_ne : (∑ i ∈ l.support, (l i • v i).coeff) z ≠ 0 := Finsupp.mem_support_iff.mp hz
    rw [sum_apply] at hcoeff_ne
    simp only [MonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hcoeff_ne
    obtain ⟨i, hi, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    have hvi_ne : (v i).coeff z ≠ 0 := fun h0 ↦ hi_ne (by rw [h0, mul_zero])
    exact (hlead_max i z (Finsupp.mem_support_iff.mpr hvi_ne)).trans (hi₀_max i hi)

/-- Over any commutative ring `R`, the images `toMonoidAlgebra R (lyndonShirshovWord R w hw.ne_one)`
for `w` ranging over associative Lyndon–Shirshov words are `R`-linearly independent in
`MonoidAlgebra R (FreeMonoid X)`. -/
theorem linearIndependent_toMonoidAlgebra_lyndonShirshovWord (R : Type*) [CommRing R] (X : Type*)
    [LinearOrder X] :
    LinearIndependent R (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
      toMonoidAlgebra R (lyndonShirshovWord R w.val w.property.ne_one)) := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl_ne
  obtain ⟨w₀, hw₀, hcoeff, _⟩ := linearCombination_coeff_max_degLex
    (v := fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
      toMonoidAlgebra R (lyndonShirshovWord R w.val w.property.ne_one))
    (lead := Subtype.val) Subtype.val_injective
    (fun w ↦ coeff_toMonoidAlgebra_lyndonShirshovWord R w.property)
    (fun w z hz ↦ by
      rw [lyndonShirshovWord_def] at hz
      simpa only [FreeMonoid.yield_stdBracket] using
        toDegLex_le_of_mem_support_toMonoidAlgebra_word R
          (FreeMonoid.isNLSW_stdBracket w.property).isLexDescending hz)
    hl_ne
  rw [hl, MonoidAlgebra.coeff_zero, zero_apply] at hcoeff
  exact Finsupp.mem_support_iff.mp hw₀ hcoeff.symm

/-- Over any commutative ring `R`, the Lyndon–Shirshov Lie elements
`lyndonShirshovWord R w hw.ne_one` (`IsALSW w`) are `R`-linearly independent in
`FreeLieAlgebra R X`. -/
theorem linearIndependent_lyndonShirshovWord (R : Type*) [CommRing R] (X : Type*)
    [LinearOrder X] :
    LinearIndependent R (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
      lyndonShirshovWord R w.val w.property.ne_one) :=
  (linearIndependent_toMonoidAlgebra_lyndonShirshovWord R X).of_comp
    (toMonoidAlgebra R).toLinearMap

end LinearIndependence

/-! ### Spanning via Jacobi induction on finite subalphabets -/

section Spanning

private lemma toShirshovLex_mul_le_mul_right_of_length_eq {X : Type*} [LinearOrder X]
    {u v : FreeMonoid X} (hle : FreeMonoid.toShirshovLex u ≤ FreeMonoid.toShirshovLex v)
    (hlen : u.toList.length = v.toList.length) (c : FreeMonoid X) :
    FreeMonoid.toShirshovLex (u * c) ≤ FreeMonoid.toShirshovLex (v * c) := by
  have hdeg : FreeMonoid.toDegLex u ≤ FreeMonoid.toDegLex v :=
    (FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen).mpr hle
  have hdeg_mul : FreeMonoid.toDegLex (u * c) ≤ FreeMonoid.toDegLex (v * c) := by
    rcases hdeg.eq_or_lt with heq | hlt
    · rw [FreeMonoid.toDegLex.injective heq]
    · simpa only [map_mul] using
        (FreeMonoid.DegLex.mul_lt_mul_right hlt (FreeMonoid.toDegLex c)).le
  have hlen_mul : (u * c).toList.length = (v * c).toList.length := by simp [hlen]
  exact (FreeMonoid.toDegLex_le_iff_toShirshovLex_le_of_length_eq hlen_mul).mp hdeg_mul

private lemma toShirshovLex_mul_lt_mul_right_of_length_eq {X : Type*} [LinearOrder X]
    {u v : FreeMonoid X} (hlt : FreeMonoid.toShirshovLex u < FreeMonoid.toShirshovLex v)
    (hlen : u.toList.length = v.toList.length) (c : FreeMonoid X) :
    FreeMonoid.toShirshovLex (u * c) < FreeMonoid.toShirshovLex (v * c) := by
  have hdeg : FreeMonoid.toDegLex u < FreeMonoid.toDegLex v :=
    (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen).mpr hlt
  have hdeg_mul : FreeMonoid.toDegLex (u * c) < FreeMonoid.toDegLex (v * c) := by
    simpa only [map_mul] using
      FreeMonoid.DegLex.mul_lt_mul_right hdeg (FreeMonoid.toDegLex c)
  have hlen_mul : (u * c).toList.length = (v * c).toList.length := by simp [hlen]
  exact (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq hlen_mul).mp hdeg_mul

private def wordsOfLen {X : Type*} [LinearOrder X] (A : Finset X) : ℕ → Finset (FreeMonoid X)
  | 0 => {1}
  | n + 1 => (A ×ˢ wordsOfLen A n).image fun p ↦ FreeMonoid.of p.1 * p.2

private lemma mem_wordsOfLen {X : Type*} [LinearOrder X] {A : Finset X} :
    ∀ {n : ℕ} {w : FreeMonoid X},
      w ∈ wordsOfLen A n ↔ w.toList.length = n ∧ ∀ x ∈ w.toList, x ∈ A
  | 0, w => by
    simp only [wordsOfLen, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hw, _⟩; exact FreeMonoid.ext (List.length_eq_zero_iff.mp hw)
  | n + 1, w => by
    simp only [wordsOfLen, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨x, u, ⟨hxA, hu⟩, rfl⟩
      obtain ⟨hul, huA⟩ := (mem_wordsOfLen (n := n)).mp hu
      refine ⟨by simp [hul], fun y hy ↦ ?_⟩
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact hxA
      · exact huA y hy'
    · rintro ⟨hwl, hwA⟩
      cases hlist : w.toList with
      | nil => simp [hlist] at hwl
      | cons x xs =>
        have hxs_len : xs.length = n := by
          rw [hlist, List.length_cons, Nat.succ_inj] at hwl
          exact hwl
        have hxA : x ∈ A := hwA x (by simp [hlist])
        have hxsA : ∀ y ∈ xs, y ∈ A := fun y hy ↦ hwA y (by simp [hlist, hy])
        refine ⟨x, FreeMonoid.ofList xs, ⟨hxA, (mem_wordsOfLen (n := n)).mpr
          ⟨hxs_len, by simpa using hxsA⟩⟩, ?_⟩
        exact FreeMonoid.ext (by simp [hlist])

private def wordsUpToLen {X : Type*} [LinearOrder X] (A : Finset X) (n : ℕ) :
    Finset (FreeMonoid X) :=
  (Finset.range (n + 1)).biUnion (wordsOfLen A)

private lemma mem_wordsUpToLen {X : Type*} [LinearOrder X] {A : Finset X} {n : ℕ}
    {w : FreeMonoid X} :
    w ∈ wordsUpToLen A n ↔ w.toList.length ≤ n ∧ ∀ x ∈ w.toList, x ∈ A := by
  simp only [wordsUpToLen, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen]
  constructor
  · rintro ⟨k, hk, rfl, hwA⟩; exact ⟨Nat.lt_succ_iff.mp hk, hwA⟩
  · rintro ⟨hle, hwA⟩; exact ⟨w.toList.length, Nat.lt_succ_of_le hle, rfl, hwA⟩

private lemma rank_lt_of_lt {X : Type*} [LinearOrder X] {A : Finset X} {n : ℕ}
    {b b' : FreeMonoid X} (hb'A : b' ∈ wordsUpToLen A n)
    (hbb' : FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex b') :
    ((wordsUpToLen A n).filter (fun w ↦
      FreeMonoid.toShirshovLex b' < FreeMonoid.toShirshovLex w)).card <
      ((wordsUpToLen A n).filter (fun w ↦
        FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex w)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hbb'.trans hw.2⟩
  · intro heq
    have hmem : b' ∈ (wordsUpToLen A n).filter (fun w ↦
        FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex w) :=
      Finset.mem_filter.mpr ⟨hb'A, hbb'⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact lt_irrefl _ hmem.2

private noncomputable def jacobiSpan (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (A : Finset X) (n : ℕ) (a b : FreeMonoid X) : Submodule R (FreeLieAlgebra R X) :=
  Submodule.span R { f : FreeLieAlgebra R X | ∃ (w : FreeMonoid X) (hw : FreeMonoid.IsALSW w),
    (∀ x ∈ w.toList, x ∈ A) ∧ w.toList.length = n ∧
    FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex w ∧
    FreeMonoid.toShirshovLex w ≤ FreeMonoid.toShirshovLex (a * b) ∧
    f = lyndonShirshovWord R w hw.ne_one }

private lemma jacobiSpan_mono (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {A : Finset X} {n : ℕ} {a b a' b' : FreeMonoid X}
    (hlo : FreeMonoid.toShirshovLex b ≤ FreeMonoid.toShirshovLex b')
    (hhi : FreeMonoid.toShirshovLex (a' * b') ≤ FreeMonoid.toShirshovLex (a * b)) :
    jacobiSpan R A n a' b' ≤ jacobiSpan R A n a b := by
  rw [jacobiSpan, jacobiSpan, Submodule.span_le]
  rintro _ ⟨w, hw, hwA, hwl, hwlo, hwhi, rfl⟩
  exact Submodule.subset_span ⟨w, hw, hwA, hwl, hlo.trans_lt hwlo, hwhi.trans hhi, rfl⟩

private lemma jacobiSpan_le_alswSpan (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (A : Finset X) (n : ℕ) (a b : FreeMonoid X) :
    jacobiSpan R A n a b ≤ Submodule.span R (Set.range
      (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
        lyndonShirshovWord R w.val w.property.ne_one)) := by
  rw [jacobiSpan, Submodule.span_le]
  rintro _ ⟨w, hw, _, _, _, _, rfl⟩
  exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩

private lemma bracket_mem_jacobiSpan_of_isNLSW (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {A : Finset X} {n : ℕ} {a b : FreeMonoid X} (ha : FreeMonoid.IsALSW a)
    (hb : FreeMonoid.IsALSW b) (haA : ∀ x ∈ a.toList, x ∈ A) (hbA : ∀ x ∈ b.toList, x ∈ A)
    (hlen : a.toList.length + b.toList.length = n)
    (hba : FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a)
    (hnl : (FreeMonoid.stdBracket a ha.ne_one * FreeMonoid.stdBracket b hb.ne_one).IsNLSW) :
    ⁅lyndonShirshovWord R a ha.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
      jacobiSpan R A n a b := by
  have hab_al : FreeMonoid.IsALSW (a * b) := FreeMonoid.isALSW_mul_of_lt ha hb hba
  have hy_eq : (FreeMonoid.stdBracket a ha.ne_one * FreeMonoid.stdBracket b hb.ne_one).yield =
      a * b := by
    rw [FreeMagma.yield_mul, FreeMonoid.yield_stdBracket, FreeMonoid.yield_stdBracket]
  have htree : FreeMonoid.stdBracket a ha.ne_one * FreeMonoid.stdBracket b hb.ne_one =
      FreeMonoid.stdBracket (a * b) hab_al.ne_one := by
    calc FreeMonoid.stdBracket a ha.ne_one * FreeMonoid.stdBracket b hb.ne_one
        = FreeMonoid.stdBracket _ _ := FreeMonoid.eq_stdBracket_of_isNLSW hnl
      _ = FreeMonoid.stdBracket (a * b) hab_al.ne_one := by congr 1
  have hlie : ⁅lyndonShirshovWord R a ha.ne_one, lyndonShirshovWord R b hb.ne_one⁆ =
      lyndonShirshovWord R (a * b) hab_al.ne_one := by
    rw [lyndonShirshovWord_def, lyndonShirshovWord_def, lyndonShirshovWord_def,
      ← TauCeti.FreeLieAlgebra.word_mul, htree]
  rw [hlie]
  refine Submodule.subset_span ⟨a * b, hab_al, fun x hx ↦ ?_, by simpa using hlen,
    hab_al.lt_self_of_suffix ha.ne_one hb.ne_one rfl, le_rfl, rfl⟩
  simp only [FreeMonoid.toList_mul, List.mem_append] at hx
  rcases hx with hxa | hxb
  · exact haA x hxa
  · exact hbA x hxb

private lemma jacobi_term_right (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {A : Finset X} {n : ℕ} {a₁ a₂ b : FreeMonoid X}
    (ha₁ : FreeMonoid.IsALSW a₁) (ha₂ : FreeMonoid.IsALSW a₂) (hb : FreeMonoid.IsALSW b)
    (ha₁A : ∀ x ∈ a₁.toList, x ∈ A)
    (hlen : a₁.toList.length + (a₂.toList.length + b.toList.length) = n)
    (ha₂a₁ : FreeMonoid.toShirshovLex a₂ < FreeMonoid.toShirshovLex a₁)
    (hsub : ⁅lyndonShirshovWord R a₂ ha₂.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
      jacobiSpan R A (a₂.toList.length + b.toList.length) a₂ b)
    (hrank : ∀ (a' b' : FreeMonoid X) (ha' : FreeMonoid.IsALSW a')
      (hb' : FreeMonoid.IsALSW b'), (∀ x ∈ a'.toList, x ∈ A) → (∀ x ∈ b'.toList, x ∈ A) →
      a'.toList.length + b'.toList.length = n →
      FreeMonoid.toShirshovLex b' < FreeMonoid.toShirshovLex a' →
      b' ∈ wordsUpToLen A n → FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex b' →
      ⁅lyndonShirshovWord R a' ha'.ne_one, lyndonShirshovWord R b' hb'.ne_one⁆ ∈
        jacobiSpan R A n a' b') :
    ⁅lyndonShirshovWord R a₁ ha₁.ne_one,
      ⁅lyndonShirshovWord R a₂ ha₂.ne_one, lyndonShirshovWord R b hb.ne_one⁆⁆ ∈
      jacobiSpan R A n (a₁ * a₂) b := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [lie_add]; exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [lie_smul]; exact Submodule.smul_mem _ r hx) hsub
  rintro _ ⟨z, hz, hzA, hzl, hbz, hza₂b, rfl⟩
  have ha₂b_lt : FreeMonoid.toShirshovLex (a₂ * b) < FreeMonoid.toShirshovLex a₂ :=
    FreeMonoid.toShirshovLex_mul_lt_left a₂ hb.ne_one
  have hza₁ : FreeMonoid.toShirshovLex z < FreeMonoid.toShirshovLex a₁ :=
    (hza₂b.trans_lt ha₂b_lt).trans ha₂a₁
  have hz_mem : z ∈ wordsUpToLen A n := mem_wordsUpToLen.mpr ⟨by omega, hzA⟩
  have hrec := hrank a₁ z ha₁ hz ha₁A hzA (by omega) hza₁ hz_mem hbz
  have hmono : jacobiSpan R A n a₁ z ≤ jacobiSpan R A n (a₁ * a₂) b :=
    jacobiSpan_mono R hbz.le (by
      rw [mul_assoc a₁ a₂ b]
      exact (FreeMonoid.toShirshovLex_mul_le_mul_left_iff a₁).mpr hza₂b)
  exact hmono hrec

private lemma jacobi_term_left (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {A : Finset X} {n : ℕ} {a₁ a₂ b : FreeMonoid X}
    (ha₁ : FreeMonoid.IsALSW a₁) (ha₂ : FreeMonoid.IsALSW a₂) (hb : FreeMonoid.IsALSW b)
    (ha : FreeMonoid.IsALSW (a₁ * a₂)) (ha₂A : ∀ x ∈ a₂.toList, x ∈ A)
    (hlen : a₁.toList.length + (a₂.toList.length + b.toList.length) = n)
    (hba₂ : FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a₂)
    (hsub : ⁅lyndonShirshovWord R a₁ ha₁.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
      jacobiSpan R A (a₁.toList.length + b.toList.length) a₁ b)
    (hrank : ∀ (a' b' : FreeMonoid X) (ha' : FreeMonoid.IsALSW a')
      (hb' : FreeMonoid.IsALSW b'), (∀ x ∈ a'.toList, x ∈ A) → (∀ x ∈ b'.toList, x ∈ A) →
      a'.toList.length + b'.toList.length = n →
      FreeMonoid.toShirshovLex b' < FreeMonoid.toShirshovLex a' →
      b' ∈ wordsUpToLen A n → FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex b' →
      ⁅lyndonShirshovWord R a' ha'.ne_one, lyndonShirshovWord R b' hb'.ne_one⁆ ∈
        jacobiSpan R A n a' b') :
    ⁅⁅lyndonShirshovWord R a₁ ha₁.ne_one, lyndonShirshovWord R b hb.ne_one⁆,
      lyndonShirshovWord R a₂ ha₂.ne_one⁆ ∈ jacobiSpan R A n (a₁ * a₂) b := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [add_lie]; exact add_mem hx hy)
    (fun r x _ hx ↦ by rw [smul_lie]; exact Submodule.smul_mem _ r hx) hsub
  rintro _ ⟨y, hy, hyA, hyl, hby, hya₁b, rfl⟩
  rcases lt_trichotomy (FreeMonoid.toShirshovLex y) (FreeMonoid.toShirshovLex a₂) with
    hlt | heq | hgt
  · have hy_mem : y ∈ wordsUpToLen A n := mem_wordsUpToLen.mpr ⟨by omega, hyA⟩
    have hrec := hrank a₂ y ha₂ hy ha₂A hyA (by omega) hlt hy_mem hby
    have ha₂a₁_lt : FreeMonoid.toShirshovLex (a₂ * a₁) < FreeMonoid.toShirshovLex (a₁ * a₂) :=
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by simp [Nat.add_comm])).mp
        ((FreeMonoid.isALSW_iff.mp ha).2 a₁ a₂ ha₁.ne_one ha₂.ne_one rfl)
    have hmono : jacobiSpan R A n a₂ y ≤ jacobiSpan R A n (a₁ * a₂) b :=
      jacobiSpan_mono R hby.le (by
        have h1 : FreeMonoid.toShirshovLex (a₂ * y) ≤ FreeMonoid.toShirshovLex (a₂ * (a₁ * b)) :=
          (FreeMonoid.toShirshovLex_mul_le_mul_left_iff a₂).mpr hya₁b
        have h2 : FreeMonoid.toShirshovLex (a₂ * a₁ * b) <
            FreeMonoid.toShirshovLex (a₁ * a₂ * b) :=
          toShirshovLex_mul_lt_mul_right_of_length_eq ha₂a₁_lt (by simp [Nat.add_comm]) b
        have h2' : FreeMonoid.toShirshovLex (a₂ * (a₁ * b)) <
            FreeMonoid.toShirshovLex (a₁ * (a₂ * b)) := by
          simpa only [mul_assoc] using h2
        exact by simpa only [mul_assoc] using (h1.trans_lt h2').le)
    rw [← lie_skew]
    exact neg_mem (hmono hrec)
  · have hy_eq : y = a₂ := FreeMonoid.toShirshovLex.injective heq
    subst hy_eq
    rw [lie_self]
    exact zero_mem _
  · have ha₂_mem : a₂ ∈ wordsUpToLen A n := mem_wordsUpToLen.mpr ⟨by omega, ha₂A⟩
    have hrec := hrank y a₂ hy ha₂ hyA ha₂A (by omega) hgt ha₂_mem hba₂
    have ha₂b_al : FreeMonoid.IsALSW (a₂ * b) := FreeMonoid.isALSW_mul_of_lt ha₂ hb hba₂
    have hba₂_lt : FreeMonoid.toShirshovLex (b * a₂) < FreeMonoid.toShirshovLex (a₂ * b) :=
      (FreeMonoid.toDegLex_lt_iff_toShirshovLex_lt_of_length_eq (by simp [Nat.add_comm])).mp
        ((FreeMonoid.isALSW_iff.mp ha₂b_al).2 a₂ b ha₂.ne_one hb.ne_one rfl)
    have hmono : jacobiSpan R A n y a₂ ≤ jacobiSpan R A n (a₁ * a₂) b :=
      jacobiSpan_mono R hba₂.le (by
        have h1 : FreeMonoid.toShirshovLex (y * a₂) ≤ FreeMonoid.toShirshovLex (a₁ * b * a₂) :=
          toShirshovLex_mul_le_mul_right_of_length_eq hya₁b (by simpa using hyl) a₂
        have h2 : FreeMonoid.toShirshovLex (a₁ * (b * a₂)) <
            FreeMonoid.toShirshovLex (a₁ * (a₂ * b)) :=
          (FreeMonoid.toShirshovLex_mul_lt_mul_left_iff a₁).mpr hba₂_lt
        exact h1.trans_lt (by simpa only [mul_assoc] using h2) |>.le)
    exact hmono hrec

private lemma jacobi_bracket_mem (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (A : Finset X) :
    ∀ n : ℕ, ∀ (a b : FreeMonoid X) (ha : FreeMonoid.IsALSW a) (hb : FreeMonoid.IsALSW b),
      (∀ x ∈ a.toList, x ∈ A) → (∀ x ∈ b.toList, x ∈ A) →
      a.toList.length + b.toList.length = n →
      FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a →
      ⁅lyndonShirshovWord R a ha.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
        jacobiSpan R A n a b := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_len =>
    have hrank_ind : ∀ m : ℕ, ∀ (a b : FreeMonoid X) (ha : FreeMonoid.IsALSW a)
        (hb : FreeMonoid.IsALSW b), (∀ x ∈ a.toList, x ∈ A) → (∀ x ∈ b.toList, x ∈ A) →
        a.toList.length + b.toList.length = n →
        FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a →
        ((wordsUpToLen A n).filter (fun w ↦
          FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex w)).card = m →
        ⁅lyndonShirshovWord R a ha.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
          jacobiSpan R A n a b := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih_rank =>
        intro a b ha hb haA hbA hlen hba hm
        have hrank_cb : ∀ (a' b' : FreeMonoid X) (ha' : FreeMonoid.IsALSW a')
            (hb' : FreeMonoid.IsALSW b'), (∀ x ∈ a'.toList, x ∈ A) → (∀ x ∈ b'.toList, x ∈ A) →
            a'.toList.length + b'.toList.length = n →
            FreeMonoid.toShirshovLex b' < FreeMonoid.toShirshovLex a' →
            b' ∈ wordsUpToLen A n → FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex b' →
            ⁅lyndonShirshovWord R a' ha'.ne_one, lyndonShirshovWord R b' hb'.ne_one⁆ ∈
              jacobiSpan R A n a' b' := by
          intro a' b' ha' hb' ha'A hb'A hlen' hb'a' hb'mem hbb'
          have hlt_card := hm ▸ rank_lt_of_lt hb'mem hbb'
          exact ih_rank _ hlt_card a' b' ha' hb' ha'A hb'A hlen' hb'a' rfl
        by_cases ha1 : a.toList.length = 1
        · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ha1
          have hax : a = FreeMonoid.of x := FreeMonoid.ext (by simp [hx])
          have hnl :
              (FreeMonoid.stdBracket a ha.ne_one * FreeMonoid.stdBracket b hb.ne_one).IsNLSW := by
            have heq : FreeMonoid.stdBracket a ha.ne_one = FreeMagma.of x := by
              subst hax; exact FreeMonoid.stdBracket_of x
            rw [heq, FreeMagma.isNLSW_mul_of]
            refine ⟨?_, FreeMonoid.isNLSW_stdBracket hb⟩
            rw [FreeMonoid.yield_stdBracket, ← hax]
            exact FreeMonoid.isALSW_mul_of_lt ha hb hba
          exact bracket_mem_jacobiSpan_of_isNLSW R ha hb haA hbA hlen hba hnl
        · have ha_pos := ha.length_pos
          have ha_gt : 1 < a.toList.length := by omega
          have hta_nl := FreeMonoid.isNLSW_stdBracket ha
          cases hta : FreeMonoid.stdBracket a ha.ne_one with
          | of x =>
            have hya : a = FreeMonoid.of x := by
              simpa [hta] using (FreeMonoid.yield_stdBracket ha.ne_one).symm
            simp [hya] at ha_gt
          | mul l r =>
            have hta' : FreeMonoid.stdBracket a ha.ne_one = l * r := hta
            have hnl_lr : (l * r).IsNLSW := hta' ▸ hta_nl
            set a₁ := l.yield
            set a₂ := r.yield
            have ha₁ : FreeMonoid.IsALSW a₁ := hnl_lr.left.isALSW
            have ha₂ : FreeMonoid.IsALSW a₂ := hnl_lr.right.isALSW
            have ha_eq : a = a₁ * a₂ := by
              have h1 := congrArg FreeMagma.yield hta'
              rw [FreeMonoid.yield_stdBracket, FreeMagma.yield_mul] at h1
              exact h1
            have ha₁A : ∀ x ∈ a₁.toList, x ∈ A := fun x hx ↦
              haA x (by simp [ha_eq, hx])
            have ha₂A : ∀ x ∈ a₂.toList, x ∈ A := fun x hx ↦
              haA x (by simp [ha_eq, hx])
            have ha₂_lt_a₁ : FreeMonoid.toShirshovLex a₂ < FreeMonoid.toShirshovLex a₁ :=
              hnl_lr.right_lt_left
            by_cases hle : FreeMonoid.toShirshovLex a₂ ≤ FreeMonoid.toShirshovLex b
            · have hnl : (FreeMonoid.stdBracket a ha.ne_one *
                  FreeMonoid.stdBracket b hb.ne_one).IsNLSW := by
                rw [hta', FreeMagma.isNLSW_mul_mul]
                refine ⟨?_, hnl_lr, FreeMonoid.isNLSW_stdBracket hb, ?_⟩
                · rw [← hta', FreeMonoid.yield_stdBracket, FreeMonoid.yield_stdBracket]
                  exact FreeMonoid.isALSW_mul_of_lt ha hb hba
                · simpa only [FreeMonoid.yield_stdBracket] using hle
              exact bracket_mem_jacobiSpan_of_isNLSW R ha hb haA hbA hlen hba hnl
            · have hba₂ : FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a₂ :=
                lt_of_not_ge hle
              have hba₁ : FreeMonoid.toShirshovLex b < FreeMonoid.toShirshovLex a₁ :=
                hba₂.trans ha₂_lt_a₁
              have hlen_a : a.toList.length = a₁.toList.length + a₂.toList.length := by
                simp [ha_eq]
              have ha₁_pos := ha₁.length_pos
              have ha₂_pos := ha₂.length_pos
              have hlen_sum : a₁.toList.length + (a₂.toList.length + b.toList.length) = n := by
                omega
              have hsub2 := ih_len (a₂.toList.length + b.toList.length) (by omega)
                a₂ b ha₂ hb ha₂A hbA rfl hba₂
              have hsub1 := ih_len (a₁.toList.length + b.toList.length) (by omega)
                a₁ b ha₁ hb ha₁A hbA rfl hba₁
              have hta_split : lyndonShirshovWord R a ha.ne_one =
                  ⁅lyndonShirshovWord R a₁ ha₁.ne_one, lyndonShirshovWord R a₂ ha₂.ne_one⁆ := by
                rw [lyndonShirshovWord_def, hta', TauCeti.FreeLieAlgebra.word_mul,
                  ← lyndonShirshovWord_yield_eq_word R hnl_lr.left,
                  ← lyndonShirshovWord_yield_eq_word R hnl_lr.right]
              have hjac : ⁅⁅lyndonShirshovWord R a₁ ha₁.ne_one, lyndonShirshovWord R a₂ ha₂.ne_one⁆,
                    lyndonShirshovWord R b hb.ne_one⁆ =
                  ⁅⁅lyndonShirshovWord R a₁ ha₁.ne_one, lyndonShirshovWord R b hb.ne_one⁆,
                    lyndonShirshovWord R a₂ ha₂.ne_one⁆ +
                  ⁅lyndonShirshovWord R a₁ ha₁.ne_one,
                    ⁅lyndonShirshovWord R a₂ ha₂.ne_one, lyndonShirshovWord R b hb.ne_one⁆⁆ := by
                rw [lie_lie, sub_eq_add_neg, lie_skew, add_comm]
              have ha_al : FreeMonoid.IsALSW (a₁ * a₂) := ha_eq ▸ ha
              have hmem1 := jacobi_term_left R ha₁ ha₂ hb ha_al ha₂A hlen_sum hba₂ hsub1 hrank_cb
              have hmem2 := jacobi_term_right R ha₁ ha₂ hb ha₁A hlen_sum ha₂_lt_a₁
                hsub2 hrank_cb
              have htot : ⁅lyndonShirshovWord R a ha.ne_one, lyndonShirshovWord R b hb.ne_one⁆ ∈
                  jacobiSpan R A n (a₁ * a₂) b := by
                rw [hta_split, hjac]
                exact add_mem hmem1 hmem2
              simpa only [← ha_eq] using htot
    exact fun a b ha hb haA hbA hlen hba ↦ hrank_ind _ a b ha hb haA hbA hlen hba rfl

/-- Over any commutative ring `R`, the Lyndon–Shirshov Lie elements
`lyndonShirshovWord R w hw.ne_one` (`IsALSW w`) span `FreeLieAlgebra R X` as an `R`-module. -/
theorem span_range_lyndonShirshovWord (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    Submodule.span R (Set.range (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
      lyndonShirshovWord R w.val w.property.ne_one)) = ⊤ := by
  let P := Submodule.span R (Set.range (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
    lyndonShirshovWord R w.val w.property.ne_one))
  have hlie (x : FreeLieAlgebra R X) (hx : x ∈ P) (y : FreeLieAlgebra R X) (hy : y ∈ P) :
      ⁅x, y⁆ ∈ P := by
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span P _ _
      (LieAlgebra.ad R (FreeLieAlgebra R X)).toLinearMap ?_ x y hx hy
    rintro _ ⟨⟨u, hu⟩, rfl⟩ _ ⟨⟨v, hv⟩, rfl⟩
    rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply]
    let A : Finset X := u.toList.toFinset ∪ v.toList.toFinset
    have huA : ∀ c ∈ u.toList, c ∈ A := fun c hc ↦
      Finset.mem_union_left _ (List.mem_toFinset.mpr hc)
    have hvA : ∀ c ∈ v.toList, c ∈ A := fun c hc ↦
      Finset.mem_union_right _ (List.mem_toFinset.mpr hc)
    rcases lt_trichotomy (FreeMonoid.toShirshovLex u) (FreeMonoid.toShirshovLex v) with
      hlt | heq | hgt
    · rw [← lie_skew]
      exact neg_mem (jacobiSpan_le_alswSpan R A (v.toList.length + u.toList.length) v u
        (jacobi_bracket_mem R A _ v u hv hu hvA huA rfl hlt))
    · have huv : u = v := FreeMonoid.toShirshovLex.injective heq
      subst huv
      rw [lie_self]
      exact zero_mem P
    · exact jacobiSpan_le_alswSpan R A (u.toList.length + v.toList.length) u v
        (jacobi_bracket_mem R A _ u v hu hv huA hvA rfl hgt)
  let K : LieSubalgebra R (FreeLieAlgebra R X) :=
    { P with lie_mem' := fun {x y} hx hy ↦ hlie x hx y hy }
  have hK : LieSubalgebra.lieSpan R (FreeLieAlgebra R X) (Set.range (FreeLieAlgebra.of R)) ≤ K := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨x, rfl⟩
    rw [← lyndonShirshovWord_of R x]
    exact Submodule.subset_span ⟨⟨FreeMonoid.of x, FreeMonoid.isALSW_of x⟩, rfl⟩
  rw [TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top] at hK
  exact top_unique fun x _ ↦ hK (LieSubalgebra.mem_top x)

end Spanning

end FreeLieAlgebra

/-! ### Lyndon–Shirshov bases, associative embedding injectivity, and leading words -/

namespace FreeMagma

/-- Canonical bijection between non-associative Lyndon–Shirshov trees
`{t : FreeMagma X // t.IsNLSW}` and associative Lyndon–Shirshov words
`{w : FreeMonoid X // FreeMonoid.IsALSW w}`. -/
def nlswEquivAlsw (X : Type*) [LinearOrder X] :
    {t : FreeMagma X // t.IsNLSW} ≃ {w : FreeMonoid X // FreeMonoid.IsALSW w} where
  toFun t := ⟨t.val.yield, t.property.isALSW⟩
  invFun w := ⟨FreeMonoid.stdBracket w.val w.property.ne_one, FreeMonoid.isNLSW_stdBracket
      w.property⟩
  left_inv t := Subtype.ext (FreeMonoid.eq_stdBracket_of_isNLSW t.property).symm
  right_inv w := Subtype.ext (FreeMonoid.yield_stdBracket w.property.ne_one)

@[simp] lemma nlswEquivAlsw_apply {X : Type*} [LinearOrder X]
    (t : {t : FreeMagma X // t.IsNLSW}) :
    (nlswEquivAlsw X t).val = t.val.yield := rfl

@[simp] lemma nlswEquivAlsw_symm_apply {X : Type*} [LinearOrder X]
    (w : {w : FreeMonoid X // FreeMonoid.IsALSW w}) :
    ((nlswEquivAlsw X).symm w).val = FreeMonoid.stdBracket w.val w.property.ne_one := rfl

end FreeMagma

namespace FreeLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section BasisAndEmbedding

/-- The Lyndon–Shirshov `R`-module basis of `FreeLieAlgebra R X` indexed by associative
Lyndon–Shirshov words `{w : FreeMonoid X // FreeMonoid.IsALSW w}`. -/
noncomputable def lyndonShirshovBasis (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    Module.Basis {w : FreeMonoid X // FreeMonoid.IsALSW w} R (FreeLieAlgebra R X) :=
  Module.Basis.mk (linearIndependent_lyndonShirshovWord R X)
    (span_range_lyndonShirshovWord R X).ge

/-- Definitional unfolding of `FreeLieAlgebra.lyndonShirshovBasis`. -/
lemma lyndonShirshovBasis_def (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    lyndonShirshovBasis R X =
      Module.Basis.mk (linearIndependent_lyndonShirshovWord R X)
        (span_range_lyndonShirshovWord R X).ge := rfl

@[simp] lemma lyndonShirshovBasis_apply {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (w : {w : FreeMonoid X // FreeMonoid.IsALSW w}) :
    lyndonShirshovBasis R X w = lyndonShirshovWord R w.val w.property.ne_one :=
  Module.Basis.mk_apply _ _ w

/-- The non-associative Lyndon–Shirshov `R`-module basis of `FreeLieAlgebra R X` indexed by
`{t : FreeMagma X // t.IsNLSW}`, sending `t` to `TauCeti.FreeLieAlgebra.word R t.1`. -/
noncomputable def nlswBasis (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    Module.Basis {t : FreeMagma X // t.IsNLSW} R (FreeLieAlgebra R X) :=
  (lyndonShirshovBasis R X).reindex (FreeMagma.nlswEquivAlsw X).symm

/-- Definitional unfolding of `FreeLieAlgebra.nlswBasis`. -/
lemma nlswBasis_def (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    nlswBasis R X = (lyndonShirshovBasis R X).reindex (FreeMagma.nlswEquivAlsw X).symm := rfl

@[simp] lemma nlswBasis_apply {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (t : {t : FreeMagma X // t.IsNLSW}) :
    nlswBasis R X t = TauCeti.FreeLieAlgebra.word R t.val := by
  rw [nlswBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm, lyndonShirshovBasis_apply]
  change lyndonShirshovWord R t.val.yield t.property.isALSW.ne_one =
      TauCeti.FreeLieAlgebra.word R t.val
  exact lyndonShirshovWord_yield_eq_word R t.property

/-- Over any commutative ring `R` and linearly ordered alphabet `X`, `FreeLieAlgebra R X` is a
free `R`-module. -/
instance instModuleFree (R : Type*) [CommRing R] (X : Type*) [LinearOrder X] :
    Module.Free R (FreeLieAlgebra R X) :=
  Module.Free.of_basis (lyndonShirshovBasis R X)

private lemma toMonoidAlgebra_linearCombination_repr {R X : Type*} [CommRing R] [LinearOrder X]
    (f : FreeLieAlgebra R X) :
    toMonoidAlgebra R f = Finsupp.linearCombination R
      (fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
        toMonoidAlgebra R (lyndonShirshovWord R w.val w.property.ne_one))
      ((lyndonShirshovBasis R X).repr f) := by
  conv_lhs => rw [← (lyndonShirshovBasis R X).linearCombination_repr f]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    lyndonShirshovBasis_apply]

private lemma toMonoidAlgebra_injective_of_linearOrder (R : Type*) [CommRing R] {X : Type*}
    [LinearOrder X] : Function.Injective (toMonoidAlgebra R (X := X)) := by
  intro f g hfg
  rw [← sub_eq_zero]
  have hsub : toMonoidAlgebra R (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  rw [toMonoidAlgebra_linearCombination_repr] at hsub
  have hrepr : (lyndonShirshovBasis R X).repr (f - g) = 0 :=
    (linearIndependent_toMonoidAlgebra_lyndonShirshovWord R X).finsuppLinearCombination_injective
      (hsub.trans (map_zero _).symm)
  exact (lyndonShirshovBasis R X).repr.injective (hrepr.trans (map_zero _).symm)

/-- Over any commutative ring `R` and arbitrary alphabet `X`, the canonical Lie homomorphism
`FreeLieAlgebra.toMonoidAlgebra R` into `MonoidAlgebra R (FreeMonoid X)` is injective. -/
theorem toMonoidAlgebra_injective (R : Type*) [CommRing R] {X : Type*} :
    Function.Injective (toMonoidAlgebra R (X := X)) := by
  classical
  let instLO : LinearOrder X := linearOrderOfSTO WellOrderingRel
  exact @toMonoidAlgebra_injective_of_linearOrder R _ X instLO

@[simp] lemma toMonoidAlgebra_eq_zero_iff (R : Type*) [CommRing R] {X : Type*}
    {f : FreeLieAlgebra R X} :
    toMonoidAlgebra R f = 0 ↔ f = 0 :=
  toMonoidAlgebra_injective R |>.eq_iff' (map_zero _)

section LeadingWordTheorem

open scoped FreeMonoid.DegLex

private lemma exists_leading_alsw_of_ne_zero {R X : Type*} [CommRing R] [LinearOrder X]
    {f : FreeLieAlgebra R X} (hf : f ≠ 0) :
    ∃ w₀ : {w : FreeMonoid X // FreeMonoid.IsALSW w},
      w₀ ∈ ((lyndonShirshovBasis R X).repr f).support ∧
      (toMonoidAlgebra R f).coeff w₀.val = (lyndonShirshovBasis R X).repr f w₀ ∧
      ∀ z ∈ (toMonoidAlgebra R f).coeff.support, z ≤ w₀.val := by
  have hrepr_ne : (lyndonShirshovBasis R X).repr f ≠ 0 := fun h0 ↦
    hf ((lyndonShirshovBasis R X).repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨w₀, hw₀, hcoeff, hmax⟩ := linearCombination_coeff_max_degLex
    (v := fun w : {w : FreeMonoid X // FreeMonoid.IsALSW w} ↦
      toMonoidAlgebra R (lyndonShirshovWord R w.val w.property.ne_one))
    (lead := Subtype.val) Subtype.val_injective
    (fun w ↦ coeff_toMonoidAlgebra_lyndonShirshovWord R w.property)
    (fun w z hz ↦ by
      rw [lyndonShirshovWord_def] at hz
      simpa only [FreeMonoid.yield_stdBracket] using
        toDegLex_le_of_mem_support_toMonoidAlgebra_word R
          (FreeMonoid.isNLSW_stdBracket w.property).isLexDescending hz)
    hrepr_ne
  rw [← toMonoidAlgebra_linearCombination_repr] at hcoeff hmax
  refine ⟨w₀, hw₀, hcoeff, fun z hz ↦ ?_⟩
  rw [← not_lt, degLex_lt_iff_toDegLex_lt]
  exact (hmax z hz).not_gt

/-- For any nonzero element `f : FreeLieAlgebra R X`, its associative image
`toMonoidAlgebra R f` is nonzero. -/
theorem toMonoidAlgebra_ne_zero {R X : Type*} [CommRing R] {f : FreeLieAlgebra R X}
    (hf : f ≠ 0) :
    toMonoidAlgebra R f ≠ 0 :=
  (toMonoidAlgebra_injective R).ne hf

/-- For any nonzero element `f : FreeLieAlgebra R X`, the `DegLex` leading word of
`toMonoidAlgebra R f` is an associative Lyndon–Shirshov word (`FreeMonoid.IsALSW`). -/
theorem isALSW_leadingWord_toMonoidAlgebra {R X : Type*} [CommRing R] [LinearOrder X]
    {f : FreeLieAlgebra R X} (hf : f ≠ 0)
    (hne : toMonoidAlgebra R f ≠ 0 := toMonoidAlgebra_ne_zero hf) :
    FreeMonoid.IsALSW ((toMonoidAlgebra R f).leadingWord hne) := by
  obtain ⟨w₀, hw₀, hcoeff, hmax⟩ := exists_leading_alsw_of_ne_zero hf
  have hmem : w₀.val ∈ (toMonoidAlgebra R f).coeff.support :=
    Finsupp.mem_support_iff.mpr (hcoeff ▸ Finsupp.mem_support_iff.mp hw₀)
  have hlw : (toMonoidAlgebra R f).leadingWord hne = w₀.val :=
    (MonoidAlgebra.leadingWord_eq_iff hne).mpr ⟨hmem, hmax⟩
  exact hlw ▸ w₀.property

/-- For any nonzero element `f : FreeLieAlgebra R X`, the `DegLex` leading coefficient of
`toMonoidAlgebra R f` equals the coordinate of `f` at `(toMonoidAlgebra R f).leadingWord hne` in
the Lyndon–Shirshov basis `lyndonShirshovBasis R X`. -/
theorem leadingCoeff_toMonoidAlgebra {R X : Type*} [CommRing R] [LinearOrder X]
    {f : FreeLieAlgebra R X} (hf : f ≠ 0)
    (hne : toMonoidAlgebra R f ≠ 0 := toMonoidAlgebra_ne_zero hf) :
    (toMonoidAlgebra R f).leadingCoeff hne =
      (lyndonShirshovBasis R X).repr f
        ⟨(toMonoidAlgebra R f).leadingWord hne, isALSW_leadingWord_toMonoidAlgebra hf hne⟩ := by
  obtain ⟨w₀, hw₀, hcoeff, hmax⟩ := exists_leading_alsw_of_ne_zero hf
  have hmem : w₀.val ∈ (toMonoidAlgebra R f).coeff.support :=
    Finsupp.mem_support_iff.mpr (hcoeff ▸ Finsupp.mem_support_iff.mp hw₀)
  have hlw : (toMonoidAlgebra R f).leadingWord hne = w₀.val :=
    (MonoidAlgebra.leadingWord_eq_iff hne).mpr ⟨hmem, hmax⟩
  have hsub : (⟨(toMonoidAlgebra R f).leadingWord hne,
      isALSW_leadingWord_toMonoidAlgebra hf hne⟩ :
      {w : FreeMonoid X // FreeMonoid.IsALSW w}) = w₀ := Subtype.ext hlw
  rw [hsub, ← hcoeff]
  conv_lhs => rw [MonoidAlgebra.leadingCoeff_def, hlw]

end LeadingWordTheorem

end BasisAndEmbedding

/-! ### Concrete witnesses on `Bool` and `Fin 3` -/

section Witnesses

open scoped FreeMonoid.DegLex

/-- Concrete `Bool` witness: `2 • [1, 0] + 3 • [[1, 0], 0]` in `FreeLieAlgebra ℤ Bool` has
`DegLex`-leading ALSW word `[true, false, false]` and leading coefficient `3`. -/
theorem leadingWord_witness_bool :
    let w₁ := FreeMonoid.ofList [true, false]
    let w₂ := FreeMonoid.ofList [true, false, false]
    have hw₁ : FreeMonoid.IsALSW w₁ := by decide
    have hw₂ : FreeMonoid.IsALSW w₂ := by decide
    let f : FreeLieAlgebra ℤ Bool :=
      (2 : ℤ) • lyndonShirshovWord ℤ w₁ hw₁.ne_one +
      (3 : ℤ) • lyndonShirshovWord ℤ w₂ hw₂.ne_one
    f ≠ 0 ∧ ∃ hne : toMonoidAlgebra ℤ f ≠ 0,
      (toMonoidAlgebra ℤ f).leadingWord hne = w₂ ∧
      (toMonoidAlgebra ℤ f).leadingCoeff hne = 3 := by
  have hw₁ : FreeMonoid.IsALSW (FreeMonoid.ofList [true, false]) := by decide
  have hw₂ : FreeMonoid.IsALSW (FreeMonoid.ofList [true, false, false]) := by decide
  set w₁ := FreeMonoid.ofList [true, false]
  set w₂ := FreeMonoid.ofList [true, false, false]
  let b₁ : FreeLieAlgebra ℤ Bool := lyndonShirshovBasis ℤ Bool ⟨w₁, hw₁⟩
  let b₂ : FreeLieAlgebra ℤ Bool := lyndonShirshovBasis ℤ Bool ⟨w₂, hw₂⟩
  let f : FreeLieAlgebra ℤ Bool := (2 : ℤ) • b₁ + (3 : ℤ) • b₂
  have hf_eq : f = (2 : ℤ) • lyndonShirshovWord ℤ w₁ hw₁.ne_one +
      (3 : ℤ) • lyndonShirshovWord ℤ w₂ hw₂.ne_one := by
    simp only [f, b₁, b₂, lyndonShirshovBasis_apply]
  have hne12 : (⟨w₁, hw₁⟩ : {w : FreeMonoid Bool // FreeMonoid.IsALSW w}) ≠ ⟨w₂, hw₂⟩ := by
    intro heq
    have hdec : w₁ ≠ w₂ := by decide
    exact hdec (congrArg Subtype.val heq)
  have hrepr_w₂ : (lyndonShirshovBasis ℤ Bool).repr f ⟨w₂, hw₂⟩ = 3 := by
    change (lyndonShirshovBasis ℤ Bool).repr ((2 : ℤ) • b₁ + (3 : ℤ) • b₂) ⟨w₂, hw₂⟩ = 3
    rw [map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    simp [hne12]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_apply] at hrepr_w₂
    omega
  have hne : toMonoidAlgebra ℤ f ≠ 0 := toMonoidAlgebra_ne_zero hf_ne
  have hw₁_lt : FreeMonoid.toDegLex w₁ < FreeMonoid.toDegLex w₂ := by
    rw [FreeMonoid.DegLex.lt_iff]
    left
    decide
  have hw₂_zero₁ :
      (toMonoidAlgebra ℤ (lyndonShirshovWord ℤ w₁ hw₁.ne_one)).coeff w₂ = 0 := by
    refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
    have hle : FreeMonoid.toDegLex w₂ ≤ FreeMonoid.toDegLex w₁ := by
      rw [lyndonShirshovWord_def] at hmem
      simpa only [FreeMonoid.yield_stdBracket] using
        toDegLex_le_of_mem_support_toMonoidAlgebra_word ℤ
          (FreeMonoid.isNLSW_stdBracket hw₁).isLexDescending hmem
    exact hw₁_lt.not_ge hle
  have hma_f : toMonoidAlgebra ℤ f =
      (2 : ℤ) • toMonoidAlgebra ℤ (lyndonShirshovWord ℤ w₁ hw₁.ne_one) +
      (3 : ℤ) • toMonoidAlgebra ℤ (lyndonShirshovWord ℤ w₂ hw₂.ne_one) := by
    rw [hf_eq, map_add, map_smul, map_smul]
  have hcoeff_w₂ : (toMonoidAlgebra ℤ f).coeff w₂ = 3 := by
    rw [hma_f, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
      FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, hw₂_zero₁, mul_zero, zero_add,
      coeff_toMonoidAlgebra_lyndonShirshovWord ℤ hw₂, mul_one]
  have hlw : (toMonoidAlgebra ℤ f).leadingWord hne = w₂ := by
    rw [MonoidAlgebra.leadingWord_eq_iff hne]
    refine ⟨Finsupp.mem_support_iff.mpr (by rw [hcoeff_w₂]; decide), fun z hz ↦ ?_⟩
    rw [hma_f] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz1 | hz2
    · have hz1' := Finsupp.support_smul hz1
      have hle : FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex w₁ := by
        rw [lyndonShirshovWord_def] at hz1'
        simpa only [FreeMonoid.yield_stdBracket] using
          toDegLex_le_of_mem_support_toMonoidAlgebra_word ℤ
            (FreeMonoid.isNLSW_stdBracket hw₁).isLexDescending hz1'
      rw [← not_lt, degLex_lt_iff_toDegLex_lt]
      exact (hle.trans_lt hw₁_lt).not_gt
    · have hz2' := Finsupp.support_smul hz2
      have hle : FreeMonoid.toDegLex z ≤ FreeMonoid.toDegLex w₂ := by
        rw [lyndonShirshovWord_def] at hz2'
        simpa only [FreeMonoid.yield_stdBracket] using
          toDegLex_le_of_mem_support_toMonoidAlgebra_word ℤ
            (FreeMonoid.isNLSW_stdBracket hw₂).isLexDescending hz2'
      rw [← not_lt, degLex_lt_iff_toDegLex_lt]
      exact hle.not_gt
  refine ⟨hf_eq ▸ hf_ne, ?_⟩
  have hne' : toMonoidAlgebra ℤ
      ((2 : ℤ) • lyndonShirshovWord ℤ w₁ hw₁.ne_one +
        (3 : ℤ) • lyndonShirshovWord ℤ w₂ hw₂.ne_one) ≠ 0 := hf_eq ▸ hne
  refine ⟨hne', ?_, ?_⟩
  · simpa only [hf_eq] using hlw
  · have hlc : (toMonoidAlgebra ℤ f).leadingCoeff hne = 3 := by
      rw [MonoidAlgebra.leadingCoeff_def, hlw, hcoeff_w₂]
    simpa only [hf_eq] using hlc

/-- Concrete 3-letter (`Fin 3`) Jacobi expansion witness: `⁅⁅of ℤ 2, of ℤ 1⁆, of ℤ 0⁆` expands
in `lyndonShirshovBasis ℤ (Fin 3)` as `[2, 0, 1] + [2, 1, 0]` and is nonzero with leading word
`[2, 1, 0]`. -/
theorem jacobi_expansion_witness_fin3 :
    let w₂₀₁ := FreeMonoid.ofList ([2, 0, 1] : List (Fin 3))
    let w₂₁₀ := FreeMonoid.ofList ([2, 1, 0] : List (Fin 3))
    have hw₂₀₁ : FreeMonoid.IsALSW w₂₀₁ := by decide
    have hw₂₁₀ : FreeMonoid.IsALSW w₂₁₀ := by decide
    let g : FreeLieAlgebra ℤ (Fin 3) :=
      ⁅⁅FreeLieAlgebra.of ℤ (2 : Fin 3), FreeLieAlgebra.of ℤ (1 : Fin 3)⁆,
        FreeLieAlgebra.of ℤ (0 : Fin 3)⁆
    g = lyndonShirshovWord ℤ w₂₀₁ hw₂₀₁.ne_one + lyndonShirshovWord ℤ w₂₁₀ hw₂₁₀.ne_one ∧
      g ≠ 0 ∧ (lyndonShirshovBasis ℤ (Fin 3)).repr g ⟨w₂₀₁, hw₂₀₁⟩ = 1 := by
  have hw₂₀₁ : FreeMonoid.IsALSW (FreeMonoid.ofList ([2, 0, 1] : List (Fin 3))) := by decide
  have hw₂₁₀ : FreeMonoid.IsALSW (FreeMonoid.ofList ([2, 1, 0] : List (Fin 3))) := by decide
  have ht₂₀₁ :
      ((FreeMagma.of (2 : Fin 3) * FreeMagma.of (0 : Fin 3)) * FreeMagma.of (1 : Fin 3)).IsNLSW :=
    by decide
  have ht₂₁₀ :
      (FreeMagma.of (2 : Fin 3) * (FreeMagma.of (1 : Fin 3) * FreeMagma.of (0 : Fin 3))).IsNLSW :=
    by decide
  set w₂₀₁ := FreeMonoid.ofList ([2, 0, 1] : List (Fin 3))
  set w₂₁₀ := FreeMonoid.ofList ([2, 1, 0] : List (Fin 3))
  have h1 : lyndonShirshovWord ℤ w₂₀₁ hw₂₀₁.ne_one =
      ⁅⁅FreeLieAlgebra.of ℤ (2 : Fin 3), FreeLieAlgebra.of ℤ (0 : Fin 3)⁆,
        FreeLieAlgebra.of ℤ (1 : Fin 3)⁆ := by
    have heq := lyndonShirshovWord_yield_eq_word ℤ ht₂₀₁
    rw [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_of,
      TauCeti.FreeLieAlgebra.word_of] at heq
    exact (lyndonShirshovWord_congr ℤ hw₂₀₁.ne_one _ (by decide)).trans heq
  have h2 : lyndonShirshovWord ℤ w₂₁₀ hw₂₁₀.ne_one =
      ⁅FreeLieAlgebra.of ℤ (2 : Fin 3),
        ⁅FreeLieAlgebra.of ℤ (1 : Fin 3), FreeLieAlgebra.of ℤ (0 : Fin 3)⁆⁆ := by
    have heq := lyndonShirshovWord_yield_eq_word ℤ ht₂₁₀
    rw [TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_mul,
      TauCeti.FreeLieAlgebra.word_of, TauCeti.FreeLieAlgebra.word_of,
      TauCeti.FreeLieAlgebra.word_of] at heq
    exact (lyndonShirshovWord_congr ℤ hw₂₁₀.ne_one _ (by decide)).trans heq
  have hjac : ⁅⁅FreeLieAlgebra.of ℤ (2 : Fin 3), FreeLieAlgebra.of ℤ (1 : Fin 3)⁆,
        FreeLieAlgebra.of ℤ (0 : Fin 3)⁆ =
      lyndonShirshovWord ℤ w₂₀₁ hw₂₀₁.ne_one + lyndonShirshovWord ℤ w₂₁₀ hw₂₁₀.ne_one := by
    rw [h1, h2, lie_lie, sub_eq_add_neg, lie_skew, add_comm]
  have hne : (⟨w₂₁₀, hw₂₁₀⟩ : {w : FreeMonoid (Fin 3) // FreeMonoid.IsALSW w}) ≠
      ⟨w₂₀₁, hw₂₀₁⟩ := by
    intro heq
    have hdec : w₂₁₀ ≠ w₂₀₁ := by decide
    exact hdec (congrArg Subtype.val heq)
  have hrepr : (lyndonShirshovBasis ℤ (Fin 3)).repr
      ⁅⁅FreeLieAlgebra.of ℤ (2 : Fin 3), FreeLieAlgebra.of ℤ (1 : Fin 3)⁆,
        FreeLieAlgebra.of ℤ (0 : Fin 3)⁆ ⟨w₂₀₁, hw₂₀₁⟩ = 1 := by
    rw [hjac, map_add, ← lyndonShirshovBasis_apply ⟨w₂₀₁, hw₂₀₁⟩,
      ← lyndonShirshovBasis_apply ⟨w₂₁₀, hw₂₁₀⟩, Module.Basis.repr_self, Module.Basis.repr_self]
    simp [hne]
  refine ⟨hjac, ?_, hrepr⟩
  intro h0
  rw [h0, map_zero, zero_apply] at hrepr
  exact one_ne_zero hrepr.symm

/-- Concrete Shirshov special bracketing witness on `Bool` for `w = 1100`, `a = 1`, `u = 10`,
`b = 0`: `a * u * b` is ALSW and its associative Lie image is monic with leading word
`a * u * b`. -/
theorem shirshovSpecialBracket_witness_1100 :
    let a := FreeMonoid.of true
    let u := FreeMonoid.ofList [true, false]
    let b := FreeMonoid.of false
    have hu : FreeMonoid.IsALSW u := by decide
    let p := toMonoidAlgebra ℤ
      (TauCeti.FreeLieAlgebra.word ℤ (FreeMonoid.shirshovSpecialBracket a u b hu.ne_one))
    FreeMonoid.IsALSW (a * u * b) ∧ p.IsMonicPoly ∧
      ∃ hne : p ≠ 0, p.leadingWord hne = a * u * b := by
  have hw : FreeMonoid.IsALSW (FreeMonoid.of true * FreeMonoid.ofList [true, false] *
      FreeMonoid.of false) := by decide
  have hu : FreeMonoid.IsALSW (FreeMonoid.ofList [true, false]) := by decide
  exact ⟨hw, isMonicPoly_toMonoidAlgebra_shirshovSpecialBracket hw hu,
    toMonoidAlgebra_word_ne_zero (R := ℤ) (FreeMonoid.isLexDescending_shirshovSpecialBracket hw hu),
    leadingWord_toMonoidAlgebra_shirshovSpecialBracket hw hu _⟩

end Witnesses

end FreeLieAlgebra
