/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Derivation.Ideal
public import PaperLib.RingTheory.Derivation.RingDerivation.Basic
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import TauCeti.RingTheory.Derivation.Bimodule
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Product and Matrix Constructions, Differential Ideals, Bridges, and Separations

This module develops functorial product and matrix constructions for `RingDerivation`, differential
two-sided ideals and quotient descent, canonical module-derivation equivalences and comparison
bridges with commutative differential ideals (`Ideal.IsDifferential` in
`PaperLib.RingTheory.Derivation.Ideal`), and concrete separation witnesses on $\mathbb{Q}$,
$M_2(\mathbb{Q})$, and $\mathbb{Q}[X]$ under standard Lean axioms:

1. **Direct-product and matrix constructions**: injective componentwise homomorphism
   `RingDerivation.prodHom` over `[NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]` and
   unital equivalence `RingDerivation.prodEquiv` over `[NonAssocSemiring R] [NonAssocSemiring S]`;
   entrywise matrix extension `RingDerivation.mapMatrix` over `[NonUnitalNonAssocSemiring R]` with
   injectivity for `[Nonempty n]`; and Lie-bracket compatibility (`prodHom_lie`, `prodEquiv_lie`,
   `mapMatrix_lie`).
2. **Differential two-sided ideals and quotient descent**: `TwoSidedIdeal.IsDifferential` over
   `[NonUnitalNonAssocRing R]` with closure under `⊥`, `⊤`, binary/arbitrary intersections (`inf`,
   `sInf`, `iInf`), binary/arbitrary sums (`sup`, `sSup`, `iSup`), and ideal products (`mul`), plus
   unconditional ideal-square stability $d(I^2) \subseteq I$ (`apply_mem_of_mem_mul_self`); over
   `[NonUnitalRing R]`, quotient derivation `RingDerivation.quotient`, uniqueness `quotient_unique`,
   and descent converse `TwoSidedIdeal.isDifferential_of_exists_comp_mk`. Unlike
   `Ideal.IsDifferential` (`PaperLib.RingTheory.Derivation.Ideal`), which operates on ideals of
   commutative unital associative $S$-algebras under $S$-linear `Derivation S A A` (without needing
   additive inverses), `TwoSidedIdeal.IsDifferential` applies to possibly non-unital,
   non-associative, non-commutative rings; the two notions coincide canonically on their common
   overlap of commutative unital rings and algebras.
3. **Canonical bridges and concrete separations**: `RingDerivation.equivBimoduleDerivation`,
   `RingDerivation.equivDerivation` (with `equivDerivation_lie`), the forgetful homomorphism
   `RingDerivation.ofDerivation` from `Derivation S A A`, the differential-ideal comparison bridges
   `TwoSidedIdeal.isDifferential_iff_asIdeal_isDifferential`,
   `TwoSidedIdeal.isDifferential_ofDerivation_iff_asIdeal_isDifferential`,
   `TwoSidedIdeal.isDifferential_toTwoSided_iff`, and
   `TwoSidedIdeal.isDifferential_toTwoSided_ofDerivation_iff`, and
   `RingDerivation.polynomialDerivative`; vanishing $\mathrm{Der}(\mathbb{Q}) = \{0\}$
   (`instSubsingletonRat`) and non-surjectivity `not_surjective_mapMatrix_fin_two_rat`;
   non-commuting and non-centralizing inner derivations, Leibniz failure of $D \circ D$ at
   $E_{1,0}^2 = 0$ (`comp_self_inner_single_not_leibniz_rat`), nonvanishing inner bracket
   `lie_inner_single_rat`, and one-sided left-ideal sharpness
   `exists_left_ideal_sq_eq_self_not_mapsTo_rat` on $M_2(\mathbb{Q})$; and outer/non-differential
   polynomial witnesses on $\mathbb{Q}[X]$.

## Main definitions

- `RingDerivation.prodHom`, `RingDerivation.prodEquiv`, `RingDerivation.mapMatrix`,
  `TwoSidedIdeal.IsDifferential`, `RingDerivation.quotient`,
  `RingDerivation.equivBimoduleDerivation`, `RingDerivation.equivDerivation`,
  `RingDerivation.ofDerivation`, `RingDerivation.polynomialDerivative`.

## Main results

- `RingDerivation.prodHom_injective`, `RingDerivation.prodHom_lie`,
  `RingDerivation.coe_prodEquiv`, `RingDerivation.prodEquiv_lie`,
  `RingDerivation.mapMatrix_injective`, `RingDerivation.mapMatrix_lie`.
- `TwoSidedIdeal.IsDifferential.inf`, `TwoSidedIdeal.IsDifferential.sup`,
  `TwoSidedIdeal.isDifferential_sInf`, `TwoSidedIdeal.isDifferential_iInf`,
  `TwoSidedIdeal.isDifferential_sSup`, `TwoSidedIdeal.isDifferential_iSup`,
  `TwoSidedIdeal.IsDifferential.mul`, `TwoSidedIdeal.apply_mul_mem_of_mem`,
  `TwoSidedIdeal.apply_mem_of_mem_mul_self`, `RingDerivation.quotient_mk`,
  `RingDerivation.quotient_unique`, `TwoSidedIdeal.isDifferential_of_exists_comp_mk`.
- `RingDerivation.equivBimoduleDerivation_toLinearMap_zero`,
  `RingDerivation.equivBimoduleDerivation_toLinearMap_add`, `RingDerivation.equivDerivation_lie`,
  `RingDerivation.ofDerivation_injective`, `RingDerivation.ofDerivation_lie`,
  `RingDerivation.ofDerivation_int_eq_equivDerivation_symm`,
  `RingDerivation.ofDerivation_equivDerivation`,
  `TwoSidedIdeal.isDifferential_iff_asIdeal_isDifferential`,
  `TwoSidedIdeal.isDifferential_ofDerivation_iff_asIdeal_isDifferential`,
  `TwoSidedIdeal.isDifferential_toTwoSided_iff`,
  `TwoSidedIdeal.isDifferential_toTwoSided_ofDerivation_iff`.
- `RingDerivation.eq_zero_rat`, `RingDerivation.instSubsingletonRat`,
  `RingDerivation.not_surjective_mapMatrix_fin_two_rat`,
  `RingDerivation.not_isCentralizingOn_inner_single_rat`,
  `RingDerivation.not_isCommutingOn_inner_single_rat`,
  `RingDerivation.comp_self_inner_single_not_leibniz_rat`,
  `RingDerivation.lie_inner_single_rat`,
  `RingDerivation.exists_left_ideal_sq_eq_self_not_mapsTo_rat`,
  `RingDerivation.not_exists_inner_eq_polynomialDerivative_rat`,
  `RingDerivation.not_isDifferential_span_X_polynomialDerivative_rat`.

## References

- I. N. Herstein, *Noncommutative Rings*, Carus Mathematical Monographs, MAA, 1994,
  doi:10.5948/upo9781614440154.
- T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics,
  Springer-Verlag, 1991, doi:10.1007/978-1-4684-0406-7.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, AMS, 2001, doi:10.1090/gsm/030.
- E. C. Posner, *Derivations in prime rings*, Proc. Amer. Math. Soc. 8 (1957), 1093–1100,
  doi:10.1090/s0002-9939-1957-0095863-0.
* Gurninder Singh Sandhu, Nadeem Ur Rehman, *On derivations and semiprime ideal of rings*,
  arXiv:2502.17965 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

/-! ### Direct-product and entrywise matrix constructions -/

namespace RingDerivation

section ProdNonUnital
variable {R S : Type*} [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]

/-- Componentwise additive monoid homomorphism $\mathrm{Der}(R) \times \mathrm{Der}(S) \to+
\mathrm{Der}(R \times S)$ over possibly non-unital, possibly non-associative semirings, sending
$(d_R, d_S)$ to $(r, s) \mapsto (d_R(r), d_S(s))$. -/
@[expose] def prodHom : RingDerivation R × RingDerivation S →+ RingDerivation (R × S) where
  toFun p :=
    { toAddMonoidHom :=
        { toFun := fun z ↦ (p.1 z.1, p.2 z.2), map_zero' := by simp
          map_add' := fun u v ↦ by ext <;> simp }
      map_mul' := fun u v ↦ by ext <;> simp }
  map_zero' := by ext z <;> rfl
  map_add' _ _ := by ext z <;> rfl

@[simp, grind =]
theorem prodHom_apply (p : RingDerivation R × RingDerivation S) (x : R × S) :
    prodHom p x = (p.1 x.1, p.2 x.2) := rfl

/-- First coordinate of `RingDerivation.prodHom p x`. -/
@[grind =]
theorem prodHom_apply_fst (p : RingDerivation R × RingDerivation S) (x : R × S) :
    (prodHom p x).1 = p.1 x.1 := rfl

/-- Second coordinate of `RingDerivation.prodHom p x`. -/
@[grind =]
theorem prodHom_apply_snd (p : RingDerivation R × RingDerivation S) (x : R × S) :
    (prodHom p x).2 = p.2 x.2 := rfl

/-- Componentwise product action `RingDerivation.prodHom` is injective over arbitrary possibly
non-unital, possibly non-associative semirings $R$ and $S$. -/
theorem prodHom_injective : Function.Injective (prodHom (R := R) (S := S)) := by
  intro p q hpq
  refine Prod.ext (ext fun r ↦ ?_) (ext fun s ↦ ?_)
  · exact congrArg Prod.fst (congr_fun hpq (r, 0))
  · exact congrArg Prod.snd (congr_fun hpq (0, s))

end ProdNonUnital

section ProdNonUnitalRing
variable {R S : Type*} [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S]

/-- `RingDerivation.prodHom` preserves the commutator Lie bracket of derivations. -/
@[grind =]
theorem prodHom_lie (p q : RingDerivation R × RingDerivation S) :
    prodHom ⁅p, q⁆ = ⁅prodHom p, prodHom q⁆ := by
  ext z <;> rfl

end ProdNonUnitalRing

section ProdUnital
variable {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]

/-- Over unital (possibly non-associative) semirings $R$ and $S$, derivations of $R \times S$
decompose canonically as pairs of derivations on $R$ and $S$ via $(1, 0)$ and $(0, 1)$. -/
@[expose] def prodEquiv : RingDerivation R × RingDerivation S ≃+ RingDerivation (R × S) where
  toFun := prodHom
  invFun d :=
    ({ toAddMonoidHom :=
         { toFun := fun x ↦ (d (x, 0)).1
           map_zero' := by change (d 0).1 = 0; rw [map_zero]; rfl
           map_add' := fun x₁ x₂ ↦ by
             have h := congrArg Prod.fst (map_add d (x₁, 0) (x₂, 0))
             rwa [Prod.mk_add_mk, add_zero] at h }
       map_mul' := fun x₁ x₂ ↦ by
         simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
         have h := congrArg Prod.fst (d.leibniz (x₁, 0) (x₂, 0))
         simpa only [Prod.mk_mul_mk, zero_mul, Prod.fst_add, Prod.fst_mul] using h },
     { toAddMonoidHom :=
         { toFun := fun y ↦ (d (0, y)).2
           map_zero' := by change (d 0).2 = 0; rw [map_zero]; rfl
           map_add' := fun y₁ y₂ ↦ by
             have h := congrArg Prod.snd (map_add d (0, y₁) (0, y₂))
             rwa [Prod.mk_add_mk, add_zero] at h }
       map_mul' := fun y₁ y₂ ↦ by
         simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
         have h := congrArg Prod.snd (d.leibniz (0, y₁) (0, y₂))
         simpa only [Prod.mk_mul_mk, zero_mul, Prod.snd_add, Prod.snd_mul] using h })
  left_inv p := by ext <;> rfl
  right_inv d := by
    ext ⟨x, y⟩
    · have h0y : (d (0, y)).1 = 0 := by
        have h := congrArg Prod.fst (d.leibniz (0, y) (0, 1))
        simpa only [Prod.mk_mul_mk, zero_mul, mul_zero, mul_one, Prod.fst_add, Prod.fst_mul,
          add_zero] using h
      have hxy := congrArg Prod.fst (map_add d (x, 0) (0, y))
      rw [Prod.mk_add_mk, add_zero, zero_add, Prod.fst_add, h0y, add_zero] at hxy
      exact hxy.symm
    · have hx0 : (d (x, 0)).2 = 0 := by
        have h := congrArg Prod.snd (d.leibniz (x, 0) (1, 0))
        simpa only [Prod.mk_mul_mk, mul_one, zero_mul, mul_zero, Prod.snd_add, Prod.snd_mul,
          add_zero] using h
      have hxy := congrArg Prod.snd (map_add d (x, 0) (0, y))
      rw [Prod.mk_add_mk, add_zero, zero_add, Prod.snd_add, hx0, zero_add] at hxy
      exact hxy.symm
  map_add' _ _ := by ext z <;> rfl

/-- The forward map of `RingDerivation.prodEquiv` agrees with `RingDerivation.prodHom`. -/
theorem coe_prodEquiv :
    (prodEquiv : RingDerivation R × RingDerivation S → RingDerivation (R × S)) = prodHom := rfl

@[simp, grind =] theorem prodEquiv_apply (p : RingDerivation R × RingDerivation S) (x : R × S) :
    prodEquiv p x = (p.1 x.1, p.2 x.2) := rfl

/-- First coordinate of `RingDerivation.prodEquiv p x`. -/
@[grind =] theorem prodEquiv_apply_fst (p : RingDerivation R × RingDerivation S) (x : R × S) :
    (prodEquiv p x).1 = p.1 x.1 := rfl

/-- Second coordinate of `RingDerivation.prodEquiv p x`. -/
@[grind =] theorem prodEquiv_apply_snd (p : RingDerivation R × RingDerivation S) (x : R × S) :
    (prodEquiv p x).2 = p.2 x.2 := rfl

@[simp, grind =] theorem prodEquiv_symm_fst_apply (d : RingDerivation (R × S)) (x : R) :
    (prodEquiv.symm d).1 x = (d (x, 0)).1 := rfl

@[simp, grind =] theorem prodEquiv_symm_snd_apply (d : RingDerivation (R × S)) (y : S) :
    (prodEquiv.symm d).2 y = (d (0, y)).2 := rfl

end ProdUnital

section ProdUnitalRing
variable {R S : Type*} [NonAssocRing R] [NonAssocRing S]

/-- `RingDerivation.prodEquiv` preserves the commutator Lie bracket of derivations. -/
@[grind =]
theorem prodEquiv_lie (p q : RingDerivation R × RingDerivation S) :
    prodEquiv ⁅p, q⁆ = ⁅prodEquiv p, prodEquiv q⁆ := by
  ext z <;> rfl

end ProdUnitalRing

section MatrixSemiring
variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- Entrywise extension of a ring derivation $d : R \to R$ on a possibly non-unital, possibly
non-associative semiring to $n \times n$ matrices $M_n(R)$ ($n$ finite), sending $M$ to
$M.\mathrm{map}(d)$. -/
@[expose] def mapMatrix (n : Type*) [Fintype n] :
    RingDerivation R →+ RingDerivation (Matrix n n R) where
  toFun d :=
    { toAddMonoidHom :=
        { toFun := fun M ↦ M.map d, map_zero' := by ext i j; simp
          map_add' := fun M N ↦ by ext i j; simp }
      map_mul' := fun M N ↦ by
        ext i k
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.map_apply, Matrix.add_apply,
          Matrix.mul_apply, map_sum, leibniz, Finset.sum_add_distrib] }
  map_zero' := by ext M i j; rfl
  map_add' _ _ := by ext M i j; rfl

@[simp, grind =]
theorem mapMatrix_apply (n : Type*) [Fintype n] (d : RingDerivation R) (M : Matrix n n R) :
    mapMatrix n d M = M.map d := rfl

/-- Entrywise extension `RingDerivation.mapMatrix n` is injective whenever the finite index type
`n` is nonempty. -/
theorem mapMatrix_injective (n : Type*) [Fintype n] [Nonempty n] :
    Function.Injective (mapMatrix (R := R) n) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  intro d₁ d₂ h
  ext r
  have hentry := congrArg (fun M : Matrix n n R ↦ M i₀ i₀) (congr_fun h (Matrix.single i₀ i₀ r))
  simpa only [mapMatrix_apply, Matrix.map_apply, Matrix.single_apply_same] using hentry

end MatrixSemiring

section MatrixRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- Entrywise extension `RingDerivation.mapMatrix n` preserves the commutator Lie bracket of
derivations. -/
@[simp, grind =]
theorem mapMatrix_lie (n : Type*) [Fintype n] (d₁ d₂ : RingDerivation R) :
    mapMatrix n ⁅d₁, d₂⁆ = ⁅mapMatrix n d₁, mapMatrix n d₂⁆ := by
  ext M i j
  rfl

end MatrixRing

end RingDerivation

/-! ### Differential two-sided ideals and quotient descent -/

namespace TwoSidedIdeal

section NonUnitalNonAssocRing
variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A two-sided ideal $I$ of a possibly non-unital, possibly non-associative ring $R$ is
$d$-differential for $d : \mathrm{RingDerivation}\;R$ if $d(x) \in I$ for all $x \in I$.

This predicate is genuinely distinct from `Ideal.IsDifferential`
(`PaperLib.RingTheory.Derivation.Ideal`), which requires a commutative unital associative
$S$-algebra and an $S$-linear `Derivation S A A` (without requiring negation), whereas
`TwoSidedIdeal.IsDifferential` applies to non-commutative, non-unital, and non-associative rings.
On their common overlap of commutative unital rings and algebras, the two notions coincide
canonically via `TwoSidedIdeal.isDifferential_iff_asIdeal_isDifferential` and
`TwoSidedIdeal.isDifferential_ofDerivation_iff_asIdeal_isDifferential`. -/
@[expose] def IsDifferential (I : TwoSidedIdeal R) (d : RingDerivation R) : Prop :=
  ∀ ⦃x : R⦄, x ∈ I → d x ∈ I

/-- Definitional unfolding of `TwoSidedIdeal.IsDifferential`. -/
theorem isDifferential_def (I : TwoSidedIdeal R) (d : RingDerivation R) :
    I.IsDifferential d = ∀ ⦃x : R⦄, x ∈ I → d x ∈ I := rfl

@[simp low, grind =] theorem isDifferential_iff {I : TwoSidedIdeal R} {d : RingDerivation R} :
    I.IsDifferential d ↔ ∀ ⦃x : R⦄, x ∈ I → d x ∈ I := Iff.rfl

/-- The bottom two-sided ideal $\bot = \{0\}$ is differential under every ring derivation. -/
@[simp] theorem isDifferential_bot (d : RingDerivation R) :
    (⊥ : TwoSidedIdeal R).IsDifferential d := by
  intro x hx; rw [TwoSidedIdeal.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The top two-sided ideal $\top = R$ is differential under every ring derivation. -/
@[simp] theorem isDifferential_top (d : RingDerivation R) :
    (⊤ : TwoSidedIdeal R).IsDifferential d := fun _ _ ↦ TwoSidedIdeal.mem_top R

/-- The intersection $I \sqcap J$ of two $d$-differential two-sided ideals is $d$-differential. -/
theorem IsDifferential.inf {I J : TwoSidedIdeal R} {d : RingDerivation R}
    (hI : I.IsDifferential d) (hJ : J.IsDifferential d) : (I ⊓ J).IsDifferential d :=
  fun _ hx ↦ ⟨hI hx.1, hJ hx.2⟩

/-- The sum $I \sqcup J$ of two $d$-differential two-sided ideals is $d$-differential. -/
theorem IsDifferential.sup {I J : TwoSidedIdeal R} {d : RingDerivation R}
    (hI : I.IsDifferential d) (hJ : J.IsDifferential d) : (I ⊔ J).IsDifferential d := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
  rw [map_add]
  exact (I ⊔ J).add_mem (mem_sup_left (hI hy)) (mem_sup_right (hJ hz))

/-- Arbitrary infima `sInf S` of $d$-differential two-sided ideals are $d$-differential. -/
theorem isDifferential_sInf {S : Set (TwoSidedIdeal R)} {d : RingDerivation R}
    (hS : ∀ I ∈ S, I.IsDifferential d) : (sInf S).IsDifferential d := fun _ hx ↦
  (mem_sInf R).mpr fun I hIS ↦ hS I hIS ((mem_sInf R).mp hx I hIS)

/-- Indexed infima `⨅ i, I i` of $d$-differential two-sided ideals are $d$-differential. -/
theorem isDifferential_iInf {ι : Type*} {I : ι → TwoSidedIdeal R} {d : RingDerivation R}
    (hI : ∀ i, (I i).IsDifferential d) : (⨅ i, I i).IsDifferential d := fun _ hx ↦
  (mem_iInf R).mpr fun i ↦ hI i ((mem_iInf R).mp hx i)

private def differentialSubideal (K : TwoSidedIdeal R) (d : RingDerivation R) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {z : R | z ∈ K ∧ d z ∈ K}
    ⟨K.zero_mem, by rw [map_zero]; exact K.zero_mem⟩
    (fun hx hy ↦ ⟨K.add_mem hx.1 hy.1, by rw [map_add]; exact K.add_mem hx.2 hy.2⟩)
    (fun hx ↦ ⟨K.neg_mem hx.1, by rw [map_neg]; exact K.neg_mem hx.2⟩)
    (fun {r z} hz ↦ ⟨K.mul_mem_left r z hz.1, by
      rw [d.leibniz]
      exact K.add_mem (K.mul_mem_left (d r) z hz.1) (K.mul_mem_left r (d z) hz.2)⟩)
    (fun {z r} hz ↦ ⟨K.mul_mem_right z r hz.1, by
      rw [d.leibniz]
      exact K.add_mem (K.mul_mem_right (d z) r hz.2) (K.mul_mem_right z (d r) hz.1)⟩)

/-- Arbitrary suprema `sSup S` of $d$-differential two-sided ideals are $d$-differential. -/
theorem isDifferential_sSup {S : Set (TwoSidedIdeal R)} {d : RingDerivation R}
    (hS : ∀ I ∈ S, I.IsDifferential d) : (sSup S).IsDifferential d := by
  have hle : sSup S ≤ differentialSubideal (sSup S) d := sSup_le fun I hIS x hx ↦
    (TwoSidedIdeal.mem_mk' ..).mpr ⟨le_sSup hIS hx, le_sSup hIS (hS I hIS hx)⟩
  exact fun _ hz ↦ ((TwoSidedIdeal.mem_mk' ..).mp (hle hz)).2

/-- Indexed suprema `⨆ i, I i` of $d$-differential two-sided ideals are $d$-differential. -/
theorem isDifferential_iSup {ι : Type*} {I : ι → TwoSidedIdeal R} {d : RingDerivation R}
    (hI : ∀ i, (I i).IsDifferential d) : (⨆ i, I i).IsDifferential d := by
  rw [iSup]
  exact isDifferential_sSup (by rintro _ ⟨i, rfl⟩; exact hI i)

/-- The ideal product $I \cdot J$ of two $d$-differential two-sided ideals is $d$-differential. -/
theorem IsDifferential.mul {I J : TwoSidedIdeal R} {d : RingDerivation R}
    (hI : I.IsDifferential d) (hJ : J.IsDifferential d) : (I * J).IsDifferential d := by
  have hle : I * J ≤ differentialSubideal (I * J) d := mul_le.mpr fun x hx y hy ↦
    (TwoSidedIdeal.mem_mk' ..).mpr ⟨mul_mem_mul hx hy, by
      rw [d.leibniz]
      exact (I * J).add_mem (mul_mem_mul (hI hx) hy) (mul_mem_mul hx (hJ hy))⟩
  exact fun _ hz ↦ ((TwoSidedIdeal.mem_mk' ..).mp (hle hz)).2

/-- Unconditional product-into-ideal stability: for any two-sided ideal $I$ (not necessarily
differential) and any $x, y \in I$, $d(xy) = d(x)y + xd(y) \in I$. -/
theorem apply_mul_mem_of_mem {I : TwoSidedIdeal R} (d : RingDerivation R) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I) : d (x * y) ∈ I := by
  rw [d.leibniz]; exact I.add_mem (I.mul_mem_left (d x) y hy) (I.mul_mem_right x (d y) hx)

/-- Unconditional ideal-square stability $d(I^2) \subseteq I$: for every two-sided ideal $I$ of a
possibly non-unital, possibly non-associative ring $R$ (whether $d$-differential or not) and every
$z \in I \cdot I$, $d(z) \in I$. -/
theorem apply_mem_of_mem_mul_self (d : RingDerivation R) (I : TwoSidedIdeal R) {z : R}
    (hz : z ∈ I * I) : d z ∈ I := by
  have hle : I * I ≤ differentialSubideal I d := mul_le.mpr fun x hx y hy ↦
    (TwoSidedIdeal.mem_mk' ..).mpr ⟨I.mul_mem_left x y hy, apply_mul_mem_of_mem d hx hy⟩
  exact ((TwoSidedIdeal.mem_mk' ..).mp (hle hz)).2

end NonUnitalNonAssocRing

section NonUnitalRing
variable {R : Type*} [NonUnitalRing R]

/-- Converse criterion for quotient descent: if a two-sided ideal $I$ of an associative (possibly
non-unital) ring $R$ admits any map $g : R / I \to R / I$ satisfying $g(\pi_I(x)) = \pi_I(d(x))$
for all $x \in R$, then $I$ is $d$-differential. -/
theorem isDifferential_of_exists_comp_mk {d : RingDerivation R} {I : TwoSidedIdeal R}
    (h : ∃ g : R ⧸ I → R ⧸ I,
      ∀ x : R, g (TwoSidedIdeal.Quotient.mk I x) = TwoSidedIdeal.Quotient.mk I (d x)) :
    I.IsDifferential d := by
  obtain ⟨g, hg⟩ := h
  intro x hx
  have hx0 : TwoSidedIdeal.Quotient.mk I x = TwoSidedIdeal.Quotient.mk I 0 := by
    rw [map_zero, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact hx
  rw [← TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← hg x, hx0, hg 0, map_zero, map_zero]

end NonUnitalRing

end TwoSidedIdeal

namespace RingDerivation

section QuotientAndBridges

/-- Descend a derivation $d$ of a possibly non-unital associative ring $R$ across a
$d$-differential two-sided ideal $I$ to a derivation of the quotient ring $R / I$. -/
@[expose] def quotient {R : Type*} [NonUnitalRing R] (d : RingDerivation R) (I : TwoSidedIdeal R)
    (hI : I.IsDifferential d) : RingDerivation (R ⧸ I) where
  toAddMonoidHom :=
    QuotientAddGroup.lift (AddSubgroup.ofClass I)
      ((TwoSidedIdeal.Quotient.mk I).toAddMonoidHom.comp (d : R →+ R))
      fun x hx ↦ AddMonoidHom.mem_ker.mpr <| (TwoSidedIdeal.Quotient.eq_zero_iff_mem (a := d x)).mpr
        ((TwoSidedIdeal.isDifferential_iff.mp hI) hx)
  map_mul' x y := by
    let f : (R ⧸ I) →+ (R ⧸ I) :=
      QuotientAddGroup.lift (AddSubgroup.ofClass I)
        ((TwoSidedIdeal.Quotient.mk I).toAddMonoidHom.comp (d : R →+ R))
        fun w hw ↦ AddMonoidHom.mem_ker.mpr <|
          (TwoSidedIdeal.Quotient.eq_zero_iff_mem (a := d w)).mpr
            ((TwoSidedIdeal.isDifferential_iff.mp hI) hw)
    have hmk (z : R) : f (TwoSidedIdeal.Quotient.mk I z) = TwoSidedIdeal.Quotient.mk I (d z) := by
      rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl
    induction x using TwoSidedIdeal.Quotient.induction_on with
    | h a =>
      induction y using TwoSidedIdeal.Quotient.induction_on with
      | h b =>
        change f (TwoSidedIdeal.Quotient.mk I a * TwoSidedIdeal.Quotient.mk I b) =
          f (TwoSidedIdeal.Quotient.mk I a) * TwoSidedIdeal.Quotient.mk I b +
            TwoSidedIdeal.Quotient.mk I a * f (TwoSidedIdeal.Quotient.mk I b)
        rw [← map_mul (TwoSidedIdeal.Quotient.mk I), hmk, hmk, hmk, d.leibniz, map_add, map_mul,
          map_mul]

@[simp, grind =]
theorem quotient_mk {R : Type*} [NonUnitalRing R] (d : RingDerivation R) (I : TwoSidedIdeal R)
    (hI : I.IsDifferential d) (x : R) :
    d.quotient I hI (TwoSidedIdeal.Quotient.mk I x) = TwoSidedIdeal.Quotient.mk I (d x) := by
  change (d.quotient I hI).toAddMonoidHom (TwoSidedIdeal.Quotient.mk I x) = _
  rw [← TwoSidedIdeal.Quotient.quotientAddGroupMk_eq_mk]; rfl

/-- Uniqueness of the quotient derivation `RingDerivation.quotient`: any derivation $\delta$ of
$R / I$ satisfying $\delta(\pi_I(x)) = \pi_I(d(x))$ for all $x \in R$ equals `d.quotient I hI`. -/
theorem quotient_unique {R : Type*} [NonUnitalRing R] {d : RingDerivation R}
    {I : TwoSidedIdeal R} (hI : I.IsDifferential d) {δ : RingDerivation (R ⧸ I)}
    (hδ : ∀ x : R, δ (TwoSidedIdeal.Quotient.mk I x) = TwoSidedIdeal.Quotient.mk I (d x)) :
    δ = d.quotient I hI := by
  ext y
  obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective I y
  rw [hδ x, d.quotient_mk I hI x]

/-- Over a unital associative ring $R$, `RingDerivation R` is canonically equivalent to
$\mathbb{Z}$-linear bimodule derivations `TauCeti.BimoduleDerivation ℤ R R`. -/
@[expose] def equivBimoduleDerivation {R : Type*} [Ring R] :
    RingDerivation R ≃ TauCeti.BimoduleDerivation ℤ R R where
  toFun d :=
    { toLinearMap := (d : R →+ R).toIntLinearMap, map_one_eq_zero' := d.map_one
      leibniz' := fun a b ↦ by
        change d (a * b) = a • d b + MulOpposite.op b • d a
        simp only [d.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        exact add_comm (d a * b) (a * d b) }
  invFun D :=
    { toAddMonoidHom := (D : R →ₗ[ℤ] R).toAddMonoidHom
      map_mul' := fun a b ↦ by
        change D (a * b) = D a * b + a * D b
        rw [TauCeti.BimoduleDerivation.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op, add_comm] }
  left_inv d := by ext x; rfl
  right_inv D := by ext x; rfl

@[simp, grind =] theorem equivBimoduleDerivation_apply {R : Type*} [Ring R] (d : RingDerivation R)
    (x : R) : equivBimoduleDerivation d x = d x := rfl

@[simp, grind =] theorem equivBimoduleDerivation_symm_apply {R : Type*} [Ring R]
    (D : TauCeti.BimoduleDerivation ℤ R R) (x : R) : equivBimoduleDerivation.symm D x = D x := rfl

/-- `RingDerivation.equivBimoduleDerivation` sends $0$ to the zero $\mathbb{Z}$-linear map. -/
@[simp, grind =] theorem equivBimoduleDerivation_toLinearMap_zero {R : Type*} [Ring R] :
    (equivBimoduleDerivation (0 : RingDerivation R) : R →ₗ[ℤ] R) = 0 := by
  ext x; rfl

/-- `RingDerivation.equivBimoduleDerivation` preserves pointwise addition on underlying
$\mathbb{Z}$-linear maps. -/
@[simp, grind =] theorem equivBimoduleDerivation_toLinearMap_add {R : Type*} [Ring R]
    (d₁ d₂ : RingDerivation R) :
    (equivBimoduleDerivation (d₁ + d₂) : R →ₗ[ℤ] R) =
      (equivBimoduleDerivation d₁ : R →ₗ[ℤ] R) + (equivBimoduleDerivation d₂ : R →ₗ[ℤ] R) := by
  ext x; rfl

/-- Over a commutative ring $R$, `RingDerivation R` is canonically additively isomorphic to
Mathlib's $\mathbb{Z}$-linear derivations `Derivation ℤ R R`. -/
@[expose] def equivDerivation {R : Type*} [CommRing R] : RingDerivation R ≃+ Derivation ℤ R R where
  toFun d :=
    { toLinearMap := (d : R →+ R).toIntLinearMap, map_one_eq_zero' := d.map_one
      leibniz' := fun a b ↦ by
        change d (a * b) = a • d b + b • d a
        rw [d.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (d a), add_comm] }
  invFun D :=
    { toAddMonoidHom := (D : R →ₗ[ℤ] R).toAddMonoidHom
      map_mul' := fun a b ↦ by
        change D (a * b) = D a * b + a * D b
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a), add_comm] }
  left_inv d := by ext x; rfl
  right_inv D := by ext x; rfl
  map_add' _ _ := by ext x; rfl

@[simp, grind =] theorem equivDerivation_apply {R : Type*} [CommRing R] (d : RingDerivation R)
    (x : R) : equivDerivation d x = d x := rfl

@[simp, grind =] theorem equivDerivation_symm_apply {R : Type*} [CommRing R]
    (D : Derivation ℤ R R) (x : R) : equivDerivation.symm D x = D x := rfl

/-- Over a commutative unital ring $R$, `RingDerivation.equivDerivation` preserves the commutator
Lie bracket of derivations. -/
@[simp, grind =]
theorem equivDerivation_lie {R : Type*} [CommRing R] (d₁ d₂ : RingDerivation R) :
    equivDerivation ⁅d₁, d₂⁆ = ⁅equivDerivation d₁, equivDerivation d₂⁆ := by
  ext x
  rfl

/-- Forget $S$-linearity from a commutative $S$-algebra derivation `Derivation S A A` to obtain an
additive ring derivation `RingDerivation A`. -/
@[expose] def ofDerivation {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A] :
    Derivation S A A →+ RingDerivation A where
  toFun D :=
    { toAddMonoidHom := (D : A →ₗ[S] A).toAddMonoidHom
      map_mul' := fun a b ↦ by
        change D (a * b) = D a * b + a * D b
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a), add_comm] }
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl

@[simp, grind =] theorem ofDerivation_apply {S A : Type*} [CommSemiring S] [CommSemiring A]
    [Algebra S A] (D : Derivation S A A) (a : A) : ofDerivation D a = D a := rfl

/-- Forgetting $S$-linearity via `RingDerivation.ofDerivation` is injective. -/
theorem ofDerivation_injective {S A : Type*} [CommSemiring S] [CommSemiring A] [Algebra S A] :
    Function.Injective (ofDerivation (S := S) (A := A)) := fun _ _ h ↦
  Derivation.ext fun a ↦ congr_fun h a

/-- Over a commutative unital $S$-algebra $A$, `RingDerivation.ofDerivation` preserves the
commutator Lie bracket of derivations. -/
@[simp, grind =]
theorem ofDerivation_lie {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (D₁ D₂ : Derivation S A A) :
    ofDerivation ⁅D₁, D₂⁆ = ⁅ofDerivation D₁, ofDerivation D₂⁆ := by
  ext a
  rfl

/-- Over a commutative unital ring $A$ viewed as a $\mathbb{Z}$-algebra,
`RingDerivation.ofDerivation` agrees with `RingDerivation.equivDerivation.symm`. -/
theorem ofDerivation_int_eq_equivDerivation_symm {A : Type*} [CommRing A]
    (D : Derivation ℤ A A) : ofDerivation D = equivDerivation.symm D := rfl

/-- Composing `RingDerivation.equivDerivation` with `RingDerivation.ofDerivation` recovers the
original additive ring derivation. -/
@[simp, grind =]
theorem ofDerivation_equivDerivation {A : Type*} [CommRing A] (d : RingDerivation A) :
    ofDerivation (equivDerivation d) = d := by
  ext a
  rfl

/-- Formal polynomial differentiation $p \mapsto p'$ on $R[X]$ viewed as a `RingDerivation R[X]`
over any commutative semiring $R$. -/
@[expose] noncomputable def polynomialDerivative (R : Type*) [CommSemiring R] :
    RingDerivation R[X] where
  toAddMonoidHom := (Polynomial.derivative : R[X] →ₗ[R] R[X]).toAddMonoidHom
  map_mul' f g := Polynomial.derivative_mul (f := f) (g := g)

@[simp, grind =] theorem polynomialDerivative_apply {R : Type*} [CommSemiring R] (p : R[X]) :
    polynomialDerivative R p = Polynomial.derivative p := rfl

end QuotientAndBridges

end RingDerivation

namespace TwoSidedIdeal

/-- Comparison bridge with `Ideal.IsDifferential` (`PaperLib.RingTheory.Derivation.Ideal`):
over a commutative unital ring $R$, a two-sided ideal $I$ is differential for
$d : \mathrm{RingDerivation}\;R$ if and only if its underlying ideal `I.asIdeal` is differential
for `RingDerivation.equivDerivation d : Derivation ℤ R R`. -/
theorem isDifferential_iff_asIdeal_isDifferential {R : Type*} [CommRing R]
    {I : TwoSidedIdeal R} {d : RingDerivation R} :
    I.IsDifferential d ↔ I.asIdeal.IsDifferential (RingDerivation.equivDerivation d) := by
  simp only [TwoSidedIdeal.isDifferential_iff, Ideal.isDifferential_iff,
    TwoSidedIdeal.mem_asIdeal, RingDerivation.equivDerivation_apply]

/-- Comparison bridge with `Ideal.IsDifferential` for an arbitrary commutative $S$-algebra
derivation $D : \mathrm{Derivation}\;S\;A\;A$: a two-sided ideal $I$ of a commutative unital
$S$-algebra $A$ is differential for `RingDerivation.ofDerivation D` if and only if `I.asIdeal` is
$D$-differential in the sense of `Ideal.IsDifferential`. -/
theorem isDifferential_ofDerivation_iff_asIdeal_isDifferential {S A : Type*}
    [CommSemiring S] [CommRing A] [Algebra S A]
    {I : TwoSidedIdeal A} {D : Derivation S A A} :
    I.IsDifferential (RingDerivation.ofDerivation D) ↔ I.asIdeal.IsDifferential D := by
  simp only [TwoSidedIdeal.isDifferential_iff, Ideal.isDifferential_iff,
    TwoSidedIdeal.mem_asIdeal, RingDerivation.ofDerivation_apply]

/-- Inverse comparison bridge from `Ideal.IsDifferential` to `TwoSidedIdeal.IsDifferential`: over a
commutative unital ring $R$, an ideal $I$ is differential for
$D : \mathrm{Derivation}\;\mathbb{Z}\;R\;R$ if and only if `I.toTwoSided` is differential for
`RingDerivation.equivDerivation.symm D`. -/
theorem isDifferential_toTwoSided_iff {R : Type*} [CommRing R]
    {I : Ideal R} {D : Derivation ℤ R R} :
    I.toTwoSided.IsDifferential (RingDerivation.equivDerivation.symm D) ↔ I.IsDifferential D := by
  simp only [TwoSidedIdeal.isDifferential_iff, Ideal.isDifferential_iff,
    Ideal.mem_toTwoSided, RingDerivation.equivDerivation_symm_apply]

/-- Inverse comparison bridge for an arbitrary commutative $S$-algebra derivation
$D : \mathrm{Derivation}\;S\;A\;A$: an ideal $I$ of $A$ is $D$-differential in the sense of
`Ideal.IsDifferential` if and only if `I.toTwoSided` is differential for
`RingDerivation.ofDerivation D`. -/
theorem isDifferential_toTwoSided_ofDerivation_iff {S A : Type*}
    [CommSemiring S] [CommRing A] [Algebra S A]
    {I : Ideal A} {D : Derivation S A A} :
    I.toTwoSided.IsDifferential (RingDerivation.ofDerivation D) ↔ I.IsDifferential D := by
  simp only [TwoSidedIdeal.isDifferential_iff, Ideal.isDifferential_iff,
    Ideal.mem_toTwoSided, RingDerivation.ofDerivation_apply]

end TwoSidedIdeal

namespace RingDerivation

/-! ### Concrete benchmark separations on $\mathbb{Q}$, $M_2(\mathbb{Q})$, and $\mathbb{Q}[X]$ -/

/-- Every additive ring derivation of $\mathbb{Q}$ is the zero derivation. -/
theorem eq_zero_rat (d : RingDerivation ℚ) : d = 0 := by
  ext q
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnum : (q.den : ℚ) * q = (q.num : ℚ) := by
    have hdiv : (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) = (q.num : ℚ) :=
      mul_div_cancel₀ _ hden
    rwa [q.num_div_den] at hdiv
  have hd : (q.den : ℚ) * d q = 0 := by
    simpa only [d.leibniz, d.map_natCast, zero_mul, zero_add, d.map_intCast] using
      congrArg d hnum
  exact (mul_eq_zero.mp hd).resolve_left hden

/-- $\mathrm{Der}(\mathbb{Q}) = \{0\}$: `RingDerivation ℚ` is a subsingleton. -/
instance instSubsingletonRat : Subsingleton (RingDerivation ℚ) :=
  ⟨fun d₁ d₂ ↦ (eq_zero_rat d₁).trans (eq_zero_rat d₂).symm⟩

/-- The inner derivation of $M_2(\mathbb{Q})$ generated by the elementary matrix $E_{0,1}$ is not
centralizing on `Set.univ`. -/
theorem not_isCentralizingOn_inner_single_rat :
    ¬ Ring.IsCentralizingOn (inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) Set.univ := by
  intro h
  let e₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let e₁₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have he₁₀_e₀₁ : e₁₀ * e₀₁ = e₁₁ := by simp [e₁₀, e₀₁, e₁₁]
  have he₀₁_e₁₀ : e₀₁ * e₁₀ = e₀₀ := by simp [e₀₁, e₁₀, e₀₀]
  have hd : inner e₀₁ e₁₀ = e₁₁ - e₀₀ := by rw [inner_def, he₁₀_e₀₁, he₀₁_e₁₀]
  have hc_comm : e₀₀ * ⁅inner e₀₁ e₁₀, e₁₀⁆ = ⁅inner e₀₁ e₁₀, e₁₀⁆ * e₀₀ :=
    (Semigroup.mem_center_iff.mp (h e₁₀ (Set.mem_univ e₁₀))) e₀₀
  have h_e₁₁_e₁₀ : e₁₁ * e₁₀ = e₁₀ := by simp [e₁₁, e₁₀]
  have h_e₀₀_e₁₀ : e₀₀ * e₁₀ = 0 := by simp [e₀₀, e₁₀, h01]
  have h_e₁₀_e₁₁ : e₁₀ * e₁₁ = 0 := by simp [e₁₀, e₁₁, h01]
  have h_e₁₀_e₀₀ : e₁₀ * e₀₀ = e₁₀ := by simp [e₁₀, e₀₀]
  have hbr : ⁅inner e₀₁ e₁₀, e₁₀⁆ = e₁₀ + e₁₀ := by
    rw [hd, Ring.lie_def, sub_mul, mul_sub, h_e₁₁_e₁₀, h_e₀₀_e₁₀, h_e₁₀_e₁₁, h_e₁₀_e₀₀, sub_zero,
      zero_sub, sub_neg_eq_add]
  rw [hbr, mul_add, add_mul, h_e₀₀_e₁₀, h_e₁₀_e₀₀, add_zero] at hc_comm
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hc_comm
  simp only [Matrix.zero_apply, Matrix.add_apply, e₁₀, Matrix.single_apply_same] at hentry
  norm_num at hentry

/-- The inner derivation of $M_2(\mathbb{Q})$ generated by $E_{0,1}$ is not commuting on
`Set.univ`. -/
theorem not_isCommutingOn_inner_single_rat :
    ¬ Ring.IsCommutingOn (inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))) Set.univ :=
  fun h ↦ not_isCentralizingOn_inner_single_rat h.isCentralizingOn

/-- Entrywise extension `RingDerivation.mapMatrix (Fin 2)` on $\mathbb{Q}$ is not surjective onto
`RingDerivation (Matrix (Fin 2) (Fin 2) ℚ)` because $\mathrm{Der}(\mathbb{Q}) = \{0\}$ whereas
`inner E_{0,1}` is nonzero. -/
theorem not_surjective_mapMatrix_fin_two_rat :
    ¬ Function.Surjective (mapMatrix (R := ℚ) (Fin 2)) := by
  intro hsurj
  obtain ⟨d, hd⟩ := hsurj (inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)))
  rw [Subsingleton.elim d 0, map_zero] at hd
  exact not_isCommutingOn_inner_single_rat (hd ▸ Ring.isCommutingOn_zero Set.univ)

/-- On $M_2(\mathbb{Q})$, the self-composite $D \circ D$ of $D = \mathrm{inner}(E_{0,1})$ fails the
Leibniz rule at $E_{1,0}^2 = 0$, so $D \circ D$ is not a ring derivation. -/
theorem comp_self_inner_single_not_leibniz_rat :
    let D := inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ))
    let e₁₀ := Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ)
    e₁₀ * e₁₀ = 0 ∧
      D (D (e₁₀ * e₁₀)) ≠ D (D e₁₀) * e₁₀ + e₁₀ * D (D e₁₀) ∧
      ¬ ∃ δ : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ), ∀ M, δ M = D (D M) := by
  let e₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let e₁₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  let D : RingDerivation (Matrix (Fin 2) (Fin 2) ℚ) := inner e₀₁
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsq : e₁₀ * e₁₀ = 0 := by simp [e₁₀]
  have he₁₀_e₀₁ : e₁₀ * e₀₁ = e₁₁ := by simp [e₁₀, e₀₁, e₁₁]
  have he₀₁_e₁₀ : e₀₁ * e₁₀ = e₀₀ := by simp [e₀₁, e₁₀, e₀₀]
  have hDe₁₀ : D e₁₀ = e₁₁ - e₀₀ := by rw [inner_def, he₁₀_e₀₁, he₀₁_e₁₀]
  have hDDe₁₀ : D (D e₁₀) = -(e₀₁ + e₀₁) := by
    have h1 : e₁₁ * e₀₁ = 0 := by simp [e₁₁, e₀₁, h01.symm]
    have h2 : e₀₀ * e₀₁ = e₀₁ := by simp [e₀₀, e₀₁]
    have h3 : e₀₁ * e₁₁ = e₀₁ := by simp [e₀₁, e₁₁]
    have h4 : e₀₁ * e₀₀ = 0 := by simp [e₀₁, e₀₀, h01.symm]
    rw [hDe₁₀, inner_def, sub_mul, mul_sub, h1, h2, h3, h4]
    abel
  have hne : D (D (e₁₀ * e₁₀)) ≠ D (D e₁₀) * e₁₀ + e₁₀ * D (D e₁₀) := by
    intro heq
    rw [hsq, map_zero, map_zero, hDDe₁₀, neg_mul, mul_neg, add_mul, mul_add, he₀₁_e₁₀,
      he₁₀_e₀₁] at heq
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) heq
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.neg_apply, e₀₀, e₁₁,
      Matrix.single_apply] at hentry
    norm_num at hentry
  refine ⟨hsq, hne, ?_⟩
  rintro ⟨δ, hδ⟩
  have hleib := δ.leibniz e₁₀ e₁₀
  rw [hδ (e₁₀ * e₁₀), hδ e₁₀] at hleib
  exact hne hleib

/-- In $M_2(\mathbb{Q})$, the commutator bracket of $\mathrm{inner}(E_{0,1})$ and
$\mathrm{inner}(E_{1,0})$ equals $\mathrm{inner}(E_{1,1} - E_{0,0})$ and is nonzero. -/
theorem lie_inner_single_rat :
    ⁅inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)),
      inner (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))⁆ =
        inner (Matrix.single 1 1 1 - Matrix.single 0 0 1) ∧
    ⁅inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)),
      inner (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ))⁆ ≠ 0 := by
  let e₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  let e₁₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 1 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hbr : ⁅inner e₀₁, inner e₁₀⁆ = inner (e₁₁ - e₀₀) := by
    rw [inner_lie_inner]
    congr 1
    simp [Ring.lie_def, e₀₀, e₀₁, e₁₀, e₁₁]
  refine ⟨hbr, fun h0 ↦ ?_⟩
  rw [hbr] at h0
  have heval := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) (congr_fun h0 e₀₁)
  have h1 : e₀₁ * e₁₁ = e₀₁ := by simp [e₀₁, e₁₁]
  have h2 : e₀₁ * e₀₀ = 0 := by simp [e₀₁, e₀₀, h01.symm]
  have h3 : e₁₁ * e₀₁ = 0 := by simp [e₁₁, e₀₁, h01.symm]
  have h4 : e₀₀ * e₀₁ = e₀₁ := by simp [e₀₀, e₀₁]
  have hval : inner (e₁₁ - e₀₀) e₀₁ = e₀₁ + e₀₁ := by
    rw [inner_def, mul_sub, sub_mul, h1, h2, h3, h4]
    abel
  rw [hval] at heval
  simp only [zero_apply, Matrix.zero_apply, Matrix.add_apply, e₀₁,
    Matrix.single_apply_same] at heval
  norm_num at heval

/-- One-sided sharpness for `TwoSidedIdeal.apply_mem_of_mem_mul_self`: the left ideal
$L = M_2(\mathbb{Q}) E_{0,0}$ of $M_2(\mathbb{Q})$ satisfies $L^2 = L$, yet
$\mathrm{inner}(E_{0,1})$ does not map $L^2$ into $L$. -/
theorem exists_left_ideal_sq_eq_self_not_mapsTo_rat :
    let L : Ideal (Matrix (Fin 2) (Fin 2) ℚ) :=
      Ideal.span {Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)}
    L ^ 2 = L ∧
      ∃ x ∈ L ^ 2, inner (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ)) x ∉ L := by
  let e₀₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 0 1
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let L : Ideal (Matrix (Fin 2) (Fin 2) ℚ) := Ideal.span {e₀₀}
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have he₀₀_sq : e₀₀ ^ 2 = e₀₀ := by rw [sq]; simp [e₀₀]
  have hL_sq : L ^ 2 = L := by
    refine le_antisymm ?_ ?_
    · change L ^ (1 + 1) ≤ L
      rw [Submodule.pow_succ, Submodule.pow_one]
      exact Submodule.smul_le_right
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← he₀₀_sq]
      exact Submodule.pow_mem_pow L (Ideal.subset_span rfl) 2
  have hcol1 : ∀ M ∈ L, ∀ i : Fin 2, M i 1 = 0 := by
    intro M hM
    refine Submodule.span_induction
      (p := fun M _ ↦ ∀ i : Fin 2, M i 1 = 0)
      (fun X hX i ↦ by
        rw [Set.mem_singleton_iff.mp hX]
        simp [e₀₀])
      (fun _ ↦ rfl)
      (fun X Y _ _ hX hY i ↦ by simp [hX i, hY i])
      (fun A X _ hX i ↦ by
        change (A * X) i 1 = 0
        simp [Matrix.mul_apply, hX]) hM
  refine ⟨hL_sq, e₀₀, hL_sq ▸ Ideal.subset_span rfl, fun hmem ↦ ?_⟩
  have hDe₀₀ : inner e₀₁ e₀₀ = e₀₁ := by
    have h1 : e₀₀ * e₀₁ = e₀₁ := by simp [e₀₀, e₀₁]
    have h2 : e₀₁ * e₀₀ = 0 := by simp [e₀₁, e₀₀, h01.symm]
    rw [inner_def, h1, h2, sub_zero]
  have hentry := hcol1 (inner e₀₁ e₀₀) hmem 0
  rw [hDe₀₀] at hentry
  simp only [e₀₁, Matrix.single_apply_same, one_ne_zero] at hentry

/-- Formal differentiation on $\mathbb{Q}[X]$ is an outer derivation: it is not equal to
`RingDerivation.inner a` for any $a \in \mathbb{Q}[X]$. -/
theorem not_exists_inner_eq_polynomialDerivative_rat :
    ¬ ∃ a : ℚ[X], inner a = polynomialDerivative ℚ := by
  rintro ⟨a, ha⟩
  have hX := congr_fun ha Polynomial.X
  simp [Ring.lie_def, mul_comm] at hX

/-- The principal two-sided ideal $(X) \subseteq \mathbb{Q}[X]$ is not differential with respect
to formal differentiation `RingDerivation.polynomialDerivative ℚ`. -/
theorem not_isDifferential_span_X_polynomialDerivative_rat :
    ¬ (TwoSidedIdeal.span {(Polynomial.X : ℚ[X])}).IsDifferential (polynomialDerivative ℚ) := by
  intro hI
  have h1 : (1 : ℚ[X]) ∈ TwoSidedIdeal.span {(Polynomial.X : ℚ[X])} := by
    simpa using hI (TwoSidedIdeal.subset_span (Set.mem_singleton (Polynomial.X : ℚ[X])))
  let ev0 : ℚ[X] →ₙ+* ℚ := (Polynomial.evalRingHom 0).toNonUnitalRingHom
  have hle : TwoSidedIdeal.span {(Polynomial.X : ℚ[X])} ≤ TwoSidedIdeal.ker ev0 := by
    rw [TwoSidedIdeal.span_le]
    rintro p hp; rw [Set.mem_singleton_iff] at hp; subst hp
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change Polynomial.eval 0 (Polynomial.X : ℚ[X]) = 0
    exact Polynomial.eval_X
  have hker : Polynomial.eval 0 (1 : ℚ[X]) = 0 := (TwoSidedIdeal.mem_ker ev0).mp (hle h1)
  rw [Polynomial.eval_one] at hker
  exact one_ne_zero hker

end RingDerivation
