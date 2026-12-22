module

public import PaperLib.NumberTheory.Padics.MoritaProduct
public import PaperLib.NumberTheory.Padics.GrossKoblitz.Multiplication
public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.Padics.Complex.RootsOfUnity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Dwork's Uniformizer, the `ℂ_[p]`-Valued Teichmüller Character, and `ZMod p` Roots of Unity

Canonical embedding of `ℤ_[p]` and the Teichmüller multiplicative character into `ℂ_[p]`, primitive
`p`-th roots of unity and additive characters on `ZMod p` valued in `ℂ_[p]`, and existence,
uniqueness, norm, and cyclotomic-field membership of Dwork's uniformizer `π` (`π ^ (p - 1) + p = 0`,
`‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`).

## Main declarations

* `PaperLib.PadicInt.toPadicComplex`: canonical isometric ring embedding `ℤ_[p] →+* ℂ_[p]`.
* `PaperLib.PadicComplex.teichmullerMulChar`: the `ℂ_[p]`-valued Teichmüller character on `ZMod p`,
  with norms, order `p - 1`, quadratic-character half-power law, and cyclic enumeration of
  `MulChar (ZMod p) ℂ_[p]`.
* `PaperLib.PadicComplex.exists_isPrimitiveRoot_prime`,
  `PaperLib.PadicComplex.isPrimitive_zmodChar`, `PaperLib.PadicComplex.zmodChar_ne_one`,
  `PaperLib.PadicComplex.zmodChar_natCast`, `PaperLib.PadicComplex.gaussSum_one_zmodChar`:
  primitive `p`-th roots of unity and primitive additive characters on `ZMod p` in `ℂ_[p]`.
* `PaperLib.PadicComplex.IsDworkUniformizer`,
  `PaperLib.PadicComplex.existsUnique_isDworkUniformizer`,
  `PaperLib.PadicComplex.dworkUniformizer`, `PaperLib.PadicComplex.dworkUniformizer_mem_adjoin`,
  `PaperLib.PadicComplex.norm_dworkUniformizer`: Dwork's uniformizer `π ∈ ℚ_[p](ζ)` attached to a
  primitive `p`-th root of unity `ζ ∈ ℂ_[p]`.

## References

* Neelam Saikia, *Values of $p$-adic hypergeometric functions, and $p$-adic analogue of Kummer's
  linear identity*, arXiv:2301.10661 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Canonical Embedding `ℤ_[p] →+* ℂ_[p]` -/

namespace PaperLib.PadicInt

open _root_.PadicInt

section ToPadicComplex

variable (p : ℕ) [hp : Fact p.Prime]

/-- Canonical isometric ring homomorphism embedding `ℤ_[p]` into `ℂ_[p]`. -/
noncomputable def toPadicComplex : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

/-- Definitional unfolding of `PaperLib.PadicInt.toPadicComplex`. -/
theorem toPadicComplex_def :
    toPadicComplex p = (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom := by
  rfl

variable {p}

@[simp, grind =]
theorem toPadicComplex_apply (z : ℤ_[p]) :
    toPadicComplex p z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := by
  rfl

/-- `PaperLib.PadicInt.toPadicComplex p` preserves the `p`-adic norm. -/
theorem norm_toPadicComplex (z : ℤ_[p]) : ‖toPadicComplex p z‖ = ‖z‖ := by
  rw [toPadicComplex_apply, norm_algebraMap', PadicInt.norm_coe]

/-- Every image of `ℤ_[p]` under `PaperLib.PadicInt.toPadicComplex p` lies in the closed unit disk
of `ℂ_[p]`. -/
theorem norm_toPadicComplex_le_one (z : ℤ_[p]) : ‖toPadicComplex p z‖ ≤ 1 :=
  (norm_toPadicComplex z).trans_le z.norm_le_one

/-- `PaperLib.PadicInt.toPadicComplex p` is injective. -/
theorem toPadicComplex_injective : Function.Injective (toPadicComplex p) :=
  (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective

/-- `PaperLib.PadicInt.toPadicComplex p` is continuous for the `p`-adic topologies on `ℤ_[p]` and
`ℂ_[p]`. -/
theorem continuous_toPadicComplex : Continuous (toPadicComplex p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtypeVal

namespace GrossKoblitz

/-- `PaperLib.PadicInt.toPadicComplex p` maps `PaperLib.PadicInt.GrossKoblitz.ofRat q hq` to
`(q : ℂ_[p])`. -/
@[grind =]
theorem toPadicComplex_ofRat (q : ℚ) (hq : ¬ p ∣ q.den) :
    toPadicComplex p (ofRat q hq) = (q : ℂ_[p]) := by
  rw [toPadicComplex_apply, coe_ofRat, map_ratCast]

end GrossKoblitz

end ToPadicComplex

end PaperLib.PadicInt

/-! ### 2. The `ℂ_[p]`-Valued Teichmüller Multiplicative Character -/

namespace PaperLib.PadicComplex

open _root_.PadicComplex

section Teichmuller

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Teichmüller multiplicative character `ω_p : MulChar (ZMod p) ℂ_[p]`, obtained by composing
`PadicInt.teichmullerMulChar p` with `PadicInt.toPadicComplex p`. -/
noncomputable def teichmullerMulChar : MulChar (ZMod p) ℂ_[p] :=
  (PadicInt.teichmullerMulChar p).ringHomComp (PadicInt.toPadicComplex p)

/-- Definitional unfolding of `PadicComplex.teichmullerMulChar`. -/
theorem teichmullerMulChar_def :
    teichmullerMulChar p =
      (PadicInt.teichmullerMulChar p).ringHomComp (PadicInt.toPadicComplex p) := by
  rfl

variable {p}

@[simp, grind =]
theorem teichmullerMulChar_apply (x : ZMod p) :
    teichmullerMulChar p x = PadicInt.toPadicComplex p (PadicInt.teichmullerMulChar p x) := by
  rfl

/-- At `0 : ZMod p`, `teichmullerMulChar p 0 = 0`. -/
@[grind =]
theorem teichmullerMulChar_zero : teichmullerMulChar p 0 = 0 := by
  rw [teichmullerMulChar_apply, PadicInt.teichmullerMulChar_zero, map_zero]

/-- At any nonzero residue `x : ZMod p`, `teichmullerMulChar p x` has `p`-adic norm `1`. -/
theorem norm_teichmullerMulChar_of_ne_zero {x : ZMod p} (hx : x ≠ 0) :
    ‖teichmullerMulChar p x‖ = 1 := by
  rw [teichmullerMulChar_apply, PadicInt.norm_toPadicComplex,
    PadicInt.teichmullerMulChar_of_ne_zero hx, PadicInt.isUnit_iff.mp (Units.isUnit _)]

/-- Every value of `teichmullerMulChar p` has `p`-adic norm at most `1`. -/
theorem norm_teichmullerMulChar_le_one (x : ZMod p) : ‖teichmullerMulChar p x‖ ≤ 1 := by
  rw [teichmullerMulChar_apply]
  exact PadicInt.norm_toPadicComplex_le_one _

/-- Every value of `teichmullerMulChar p` equals its own `p`-th power in `ℂ_[p]`. -/
theorem teichmullerMulChar_pow_prime (x : ZMod p) :
    teichmullerMulChar p x ^ p = teichmullerMulChar p x := by
  rw [teichmullerMulChar_apply, ← map_pow, PadicInt.teichmullerMulChar_pow_prime]

/-- On any nonzero residue `x : ZMod p`, `teichmullerMulChar p x ^ (p - 1) = 1`. -/
theorem teichmullerMulChar_pow_sub_one {x : ZMod p} (hx : x ≠ 0) :
    teichmullerMulChar p x ^ (p - 1) = 1 := by
  rw [teichmullerMulChar_apply, ← map_pow, PadicInt.teichmullerMulChar_pow_sub_one hx, map_one]

/-- For an odd prime `p ≠ 2`, `teichmullerMulChar p (-1) = -1`. -/
theorem teichmullerMulChar_neg_one (hp2 : p ≠ 2) : teichmullerMulChar p (-1) = -1 := by
  rw [teichmullerMulChar_apply, PadicInt.teichmullerMulChar_neg_one hp2, map_neg, map_one]

/-- **Quadratic character bridge in `ℂ_[p]`**: for an odd prime `p ≠ 2`, the half-power character
`teichmullerMulChar p ^ ((p - 1) / 2)` coincides with the Legendre quadratic character cast to
`ℂ_[p]`. -/
theorem teichmullerMulChar_pow_half (hp2 : p ≠ 2) :
    teichmullerMulChar p ^ ((p - 1) / 2) =
      (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ_[p]) := by
  have hgt2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  have hpos : (p - 1) / 2 ≠ 0 := by omega
  ext x
  rw [MulChar.pow_apply' _ hpos, MulChar.ringHomComp_apply, Int.coe_castRingHom,
    teichmullerMulChar_apply, ← map_pow, ← MulChar.pow_apply' _ hpos,
    PadicInt.teichmullerMulChar_pow_half hp2, map_intCast]

variable (p) in
/-- `teichmullerMulChar p` has exact multiplicative order `p - 1` in `MulChar (ZMod p) ℂ_[p]`. -/
theorem orderOf_teichmullerMulChar : orderOf (teichmullerMulChar p) = p - 1 := by
  rw [teichmullerMulChar_def, MulChar.orderOf_ringHomComp PadicInt.toPadicComplex_injective,
    PadicInt.orderOf_teichmullerMulChar]

variable (p) in
/-- The powers `j ↦ teichmullerMulChar p ^ (j : ℕ)` (`j : Fin (p - 1)`) biject onto
`MulChar (ZMod p) ℂ_[p]`. -/
theorem bijective_teichmullerMulChar_pow :
    Function.Bijective (fun j : Fin (p - 1) ↦ teichmullerMulChar p ^ (j : ℕ)) :=
  PadicInt.bijective_teichmullerMulChar_pow PadicInt.toPadicComplex_injective

variable (p) in
/-- The inverse powers `j ↦ (teichmullerMulChar p)⁻¹ ^ (j : ℕ)` (`j : Fin (p - 1)`) biject onto
`MulChar (ZMod p) ℂ_[p]`. -/
theorem bijective_teichmullerMulChar_inv_pow :
    Function.Bijective (fun j : Fin (p - 1) ↦ (teichmullerMulChar p)⁻¹ ^ (j : ℕ)) :=
  PadicInt.bijective_teichmullerMulChar_inv_pow PadicInt.toPadicComplex_injective

/-- Reindexing a sum over `MulChar (ZMod p) ℂ_[p]` along powers of `teichmullerMulChar p`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_pow
    [Fintype (MulChar (ZMod p) ℂ_[p])] {M : Type*} [AddCommMonoid M]
    (F : MulChar (ZMod p) ℂ_[p] → M) :
    ∑ χ : MulChar (ZMod p) ℂ_[p], F χ =
      ∑ j ∈ Finset.range (p - 1), F (teichmullerMulChar p ^ j) :=
  PadicInt.sum_univ_mulChar_eq_sum_range_teichmuller_pow PadicInt.toPadicComplex_injective F

/-- Reindexing a sum over `MulChar (ZMod p) ℂ_[p]` along inverse powers
`(teichmullerMulChar p)⁻¹ ^ j`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow
    [Fintype (MulChar (ZMod p) ℂ_[p])] {M : Type*} [AddCommMonoid M]
    (F : MulChar (ZMod p) ℂ_[p] → M) :
    ∑ χ : MulChar (ZMod p) ℂ_[p], F χ =
      ∑ j ∈ Finset.range (p - 1), F ((teichmullerMulChar p)⁻¹ ^ j) :=
  PadicInt.sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow PadicInt.toPadicComplex_injective F

end Teichmuller

/-! ### 3. Primitive `p`-th Roots of Unity and Additive Characters on `ZMod p` in `ℂ_[p]` -/

section PrimitiveRoots

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- `ℂ_[p]` contains a primitive `p`-th root of unity. -/
theorem exists_isPrimitiveRoot_prime : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ p := by
  have hdeg : (Polynomial.cyclotomic p ℂ_[p]).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos p ℂ_[p] hp.out.pos).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.mp hζ⟩

/-- For any primitive `p`-th root of unity `ζ : ℂ_[p]`, the additive character
`AddChar.zmodChar p hζ.pow_eq_one : AddChar (ZMod p) ℂ_[p]` is primitive. -/
theorem isPrimitive_zmodChar {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    (AddChar.zmodChar p hζ.pow_eq_one).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p hζ

/-- For any primitive `p`-th root of unity `ζ : ℂ_[p]`, `AddChar.zmodChar p hζ.pow_eq_one` is
nontrivial. -/
theorem zmodChar_ne_one {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    AddChar.zmodChar p hζ.pow_eq_one ≠ 1 := by
  rw [AddChar.zmod_char_ne_one_iff]
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  exact mt ((isPrimitive_zmodChar hζ).zmod_char_eq_one_iff p 1).mp h1

/-- Evaluation of `AddChar.zmodChar p hζ.pow_eq_one` on `(a : ZMod p)` (`a : ℕ`) equals `ζ ^ a`. -/
@[simp, grind =]
theorem zmodChar_natCast {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) (a : ℕ) :
    (AddChar.zmodChar p hζ.pow_eq_one) (a : ZMod p) = ζ ^ a :=
  AddChar.zmodChar_apply' hζ.pow_eq_one a

/-- The Gauss sum of the trivial multiplicative character `(1 : MulChar (ZMod p) ℂ_[p])` against
`AddChar.zmodChar p hζ.pow_eq_one` equals `-1`. -/
theorem gaussSum_one_zmodChar {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    gaussSum (1 : MulChar (ZMod p) ℂ_[p]) (AddChar.zmodChar p hζ.pow_eq_one) = -1 :=
  gaussSum_one_left (zmodChar_ne_one hζ)

end PrimitiveRoots

/-! ### 4. Dwork's Uniformizer in `ℂ_[p]` -/

section DworkUniformizer

variable {p : ℕ} [hp : Fact p.Prime]

/-- `IsDworkUniformizer ζ π` states that `π : ℂ_[p]` is Dwork's uniformizer attached to `ζ : ℂ_[p]`:
`π ^ (p - 1) + p = 0` and `‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`. -/
def IsDworkUniformizer (ζ π : ℂ_[p]) : Prop :=
  π ^ (p - 1) + (p : ℂ_[p]) = 0 ∧ ‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2

/-- Definitional unfolding of `PadicComplex.IsDworkUniformizer`. -/
theorem isDworkUniformizer_def (ζ π : ℂ_[p]) :
    IsDworkUniformizer ζ π ↔ π ^ (p - 1) + (p : ℂ_[p]) = 0 ∧ ‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem isDworkUniformizer_iff {ζ π : ℂ_[p]} :
    IsDworkUniformizer ζ π ↔ π ^ (p - 1) + (p : ℂ_[p]) = 0 ∧ ‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 := by
  rfl

private lemma norm_sub_le_max_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_teichmullerMulChar_sub_eq_one {u v : (ZMod p)ˣ} (huv : u ≠ v) :
    ‖teichmullerMulChar p (u : ZMod p) - teichmullerMulChar p (v : ZMod p)‖ = 1 := by
  set z : ℤ_[p] := PadicInt.teichmullerMulChar p u - PadicInt.teichmullerMulChar p v
  have hz_mod : z.toZMod ≠ 0 := by
    rw [map_sub, PadicInt.toZMod_teichmullerMulChar, PadicInt.toZMod_teichmullerMulChar,
      sub_ne_zero]
    exact mt Units.ext huv
  have hz_unit : IsUnit z := by
    by_contra hnu
    exact hz_mod ((PadicInt.toZMod_eq_zero_iff_dvd z).mpr (PadicInt.not_isUnit_iff_dvd.mp hnu))
  rw [teichmullerMulChar_apply, teichmullerMulChar_apply, ← map_sub,
    PadicInt.norm_toPadicComplex, PadicInt.isUnit_iff.mp hz_unit]

private lemma prod_sub_teichmullerMulChar_units (w : ℂ_[p]) :
    ∏ u : (ZMod p)ˣ, (w - teichmullerMulChar p (u : ZMod p)) = w ^ (p - 1) - 1 := by
  classical
  let ξ : (ZMod p)ˣ → ℂ_[p] := fun u ↦ teichmullerMulChar p (u : ZMod p)
  have hξ_inj : Function.Injective ξ := fun u v h ↦ by
    by_contra huv
    have h1 := norm_teichmullerMulChar_sub_eq_one huv
    rw [show teichmullerMulChar p (u : ZMod p) - teichmullerMulChar p (v : ZMod p) = ξ u - ξ v
      from rfl, h, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  let S : Finset ℂ_[p] := Finset.univ.image ξ
  have hS_card : S.card = p - 1 := by
    rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  let P : Polynomial ℂ_[p] := Polynomial.X ^ (p - 1) - 1
  let Q : Polynomial ℂ_[p] := ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
  have hp1_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hPm : P.Monic := by
    simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : ℂ_[p]) hp1_ne
  have hPd : P.natDegree = p - 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := p - 1) (a := (1 : ℂ_[p]))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hQd : Q.natDegree = p - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
    simp [hS_card]
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hroots : S ⊆ (P - Q).roots.toFinset := fun a ha ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub]
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ha
      have hPa : P.eval (ξ u) = 0 := by
        dsimp only [P, ξ]
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          teichmullerMulChar_pow_sub_one u.ne_zero, sub_self]
      have hQa : Q.eval (ξ u) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero ha (by simp)
      rw [hPa, hQa, sub_self]
    have hcard_le : p - 1 ≤ (P - Q).natDegree := by
      calc p - 1 = S.card := hS_card.symm
        _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ Multiset.card (P - Q).roots := Multiset.toFinset_card_le _
        _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
    have hdeg_lt : (P - Q).degree < P.degree :=
      Polynomial.degree_sub_lt_left (by rw [P.degree_eq_natDegree hPm.ne_zero,
        Q.degree_eq_natDegree hQm.ne_zero, hPd, hQd]) hPm.ne_zero
        (by rw [hPm.leadingCoeff, hQm.leadingCoeff])
    rw [P.degree_eq_natDegree hPm.ne_zero, (P - Q).degree_eq_natDegree hsub_ne, hPd,
      Nat.cast_lt] at hdeg_lt
    omega
  have heval := congrArg (Polynomial.eval w) hPQ
  simp only [P, Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at heval
  rw [heval]
  exact (Finset.prod_image (s := Finset.univ) (g := ξ) (f := fun x ↦ w - x)
    (fun x _ y _ h ↦ hξ_inj h)).symm

private lemma norm_neg_natCast_div_pow_sub_one_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖-(p : ℂ_[p]) / (ζ - 1) ^ (p - 1) - 1‖ ≤ ‖ζ - 1‖ := by
  set lam : ℂ_[p] := ζ - 1
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)
  have hlam_lt : ‖lam‖ < 1 := hζ.norm_sub_one_padicComplex_lt_one
  have hζ_norm : ‖ζ‖ = 1 := (hζ.isOfFinOrder hp.out.ne_zero).norm_eq_one
  have hζ_m : IsPrimitiveRoot ζ ((p - 1) + 1) := by
    rwa [Nat.sub_add_cancel hp.out.one_lt.le]
  have hprod_order :
      (-1 : ℂ_[p]) ^ (p - 1) * ∏ k ∈ Finset.range (p - 1), (ζ ^ (k + 1) - 1) = (p : ℂ_[p]) := by
    simpa only [← Nat.cast_add_one, Nat.sub_add_cancel hp.out.one_lt.le] using
      hζ_m.prod_pow_sub_one_eq_order
  let g : ℕ → ℂ_[p] := fun k ↦ ∑ i ∈ Finset.range (k + 1), ζ ^ i
  have hg_mul (k : ℕ) : g k * lam = ζ ^ (k + 1) - 1 := geom_sum_mul ζ (k + 1)
  have hg_norm (k : ℕ) : ‖g k‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
      rw [norm_pow, hζ_norm, one_pow]
  have hg_approx (k : ℕ) : ‖g k - ((k + 1 : ℕ) : ℂ_[p])‖ ≤ ‖lam‖ := by
    have hsub : g k - ((k + 1 : ℕ) : ℂ_[p]) = ∑ i ∈ Finset.range (k + 1), (ζ ^ i - 1) := by
      simp [g, Finset.sum_sub_distrib]
    rw [hsub]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg lam) fun i _ ↦
      TauCeti.norm_pow_sub_one_le_norm_sub_one hζ_norm.le i
  have hprod_diff :
      ‖(∏ k ∈ Finset.range (p - 1), g k) -
          ∏ k ∈ Finset.range (p - 1), ((k + 1 : ℕ) : ℂ_[p])‖ ≤ ‖lam‖ := by
    simpa using TauCeti.norm_prod_sub_prod_le (s := Finset.range (p - 1))
      (f := g) (g := fun k ↦ ((k + 1 : ℕ) : ℂ_[p])) (M := 1) (norm_nonneg lam)
      (fun k _ ↦ hg_norm k)
      (fun k _ ↦ IsUltrametricDist.norm_natCast_le_one ℂ_[p] (k + 1))
      (fun k _ ↦ hg_approx k)
  have hsign_sq : ((-1 : ℂ_[p]) ^ (p - 1)) * ((-1 : ℂ_[p]) ^ (p - 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set u : ℂ_[p] := -(p : ℂ_[p]) / lam ^ (p - 1)
  have hprod_g : ∏ k ∈ Finset.range (p - 1), g k = -((-1 : ℂ_[p]) ^ (p - 1) * u) := by
    apply mul_right_cancel₀ (pow_ne_zero (p - 1) hlam_ne)
    have h1 : (∏ k ∈ Finset.range (p - 1), g k) * lam ^ (p - 1) =
        ∏ k ∈ Finset.range (p - 1), (ζ ^ (k + 1) - 1) := by
      rw [show lam ^ (p - 1) = ∏ _k ∈ Finset.range (p - 1), lam by
        rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ hg_mul k
    have h2 : -((-1 : ℂ_[p]) ^ (p - 1) * u) * lam ^ (p - 1) =
        (-1 : ℂ_[p]) ^ (p - 1) * (p : ℂ_[p]) := by
      dsimp only [u]
      rw [neg_div, mul_neg, neg_neg, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam_ne)]
    rw [h1, h2, ← hprod_order, ← mul_assoc, hsign_sq, one_mul]
  have hprod_fac : ∏ k ∈ Finset.range (p - 1), ((k + 1 : ℕ) : ℂ_[p]) =
      ((p - 1).factorial : ℂ_[p]) := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial (p - 1)
  have hwilson_dvd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma p, neg_add_cancel]
  obtain ⟨q, hq⟩ := hwilson_dvd
  have hwilson_norm : ‖(((p - 1).factorial : ℂ_[p]) + 1)‖ ≤ ‖lam‖ := by
    have hcast : (((p - 1).factorial : ℂ_[p]) + 1) = (p : ℂ_[p]) * (q : ℂ_[p]) := by
      exact_mod_cast hq
    rw [hcast, norm_mul, ← hζ.norm_sub_one_pow_prime_sub_one]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg lam) _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] q)).trans
      (pow_le_of_le_one (norm_nonneg lam) hlam_lt.le hp1_pos.ne')
  have hsu : ‖(-1 : ℂ_[p]) ^ (p - 1) * u - 1‖ ≤ ‖lam‖ := by
    rw [hprod_fac] at hprod_diff
    have hrew : (-1 : ℂ_[p]) ^ (p - 1) * u - 1 =
        -(((∏ k ∈ Finset.range (p - 1), g k) - ((p - 1).factorial : ℂ_[p])) +
          (((p - 1).factorial : ℂ_[p]) + 1)) := by
      rw [hprod_g]; ring
    rw [hrew, norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hprod_diff hwilson_norm)
  have hsign_norm : ‖(-1 : ℂ_[p]) ^ (p - 1) - 1‖ ≤ ‖lam‖ := by
    by_cases hp2 : p = 2
    · subst hp2
      have hpow1 := hζ.norm_sub_one_pow_prime_sub_one
      simpa [lam, show (-1 : ℂ_[2]) - 1 = -(2 : ℂ_[2]) by norm_num] using hpow1.ge
    · rw [(Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).neg_one_pow, sub_self,
        norm_zero]
      exact norm_nonneg lam
  have hu_decomp : u - 1 =
      (-1 : ℂ_[p]) ^ (p - 1) * ((-1 : ℂ_[p]) ^ (p - 1) * u - 1) +
        ((-1 : ℂ_[p]) ^ (p - 1) - 1) := by
    linear_combination -u * hsign_sq
  rw [hu_decomp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hsign_norm)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hsu

private lemma eq_of_pow_sub_one_of_norm_sub_lt {ζ π₀ π : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (hπ₀_pow : π₀ ^ (p - 1) = -(p : ℂ_[p])) (hπ₀_lt : ‖π₀ - (ζ - 1)‖ < ‖ζ - 1‖)
    (hπ_pow : π ^ (p - 1) = -(p : ℂ_[p])) (hπ_lt : ‖π - (ζ - 1)‖ < ‖ζ - 1‖) :
    π = π₀ := by
  classical
  set lam : ℂ_[p] := ζ - 1
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hπ₀_ne : π₀ ≠ 0 := fun h0 ↦ by
    have hp0 : -(p : ℂ_[p]) = 0 := by rw [← hπ₀_pow, h0, zero_pow hp1_pos.ne']
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero (neg_eq_zero.mp hp0)
  have hπ₀_norm : ‖π₀‖ = ‖lam‖ := by
    rw [show π₀ = lam + (π₀ - lam) by abel,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hπ₀_lt.ne', max_eq_left hπ₀_lt.le]
  set w : ℂ_[p] := π / π₀
  have hw_pow : w ^ (p - 1) - 1 = 0 := by
    rw [div_pow, hπ_pow, hπ₀_pow,
      div_self (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)), sub_self]
  rw [← prod_sub_teichmullerMulChar_units w, Finset.prod_eq_zero_iff] at hw_pow
  obtain ⟨x, -, hx_eq⟩ := hw_pow
  have hw_eq : w = teichmullerMulChar p (x : ZMod p) := sub_eq_zero.mp hx_eq
  have hw_lt : ‖w - 1‖ < 1 := by
    have hdiff : w - 1 = ((π - lam) - (π₀ - lam)) / π₀ := by
      dsimp only [w]; field_simp [hπ₀_ne]; ring
    rw [hdiff, norm_div, hπ₀_norm, div_lt_one hlam_pos]
    exact (norm_sub_le_max_ultra _ _).trans_lt (max_lt hπ_lt hπ₀_lt)
  have hx1 : x = 1 := by
    by_contra hx1
    have h1 := norm_teichmullerMulChar_sub_eq_one hx1
    rw [Units.val_one, map_one, ← hw_eq] at h1
    exact hw_lt.ne h1
  rw [hx1, Units.val_one, map_one] at hw_eq
  exact (div_eq_one_iff_eq hπ₀_ne).mp hw_eq

/-- **Existence and uniqueness of Dwork's uniformizer** in `ℂ_[p]` attached to a primitive `p`-th
root of unity `ζ`. -/
theorem existsUnique_isDworkUniformizer {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ∃! π : ℂ_[p], IsDworkUniformizer ζ π := by
  classical
  set lam : ℂ_[p] := ζ - 1
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hlam_lt : ‖lam‖ < 1 := hζ.norm_sub_one_padicComplex_lt_one
  set u : ℂ_[p] := -(p : ℂ_[p]) / lam ^ (p - 1)
  have hu_le : ‖u - 1‖ ≤ ‖lam‖ := norm_neg_natCast_div_pow_sub_one_le hζ
  obtain ⟨y₁, hy₁⟩ := IsAlgClosed.exists_pow_nat_eq u hp1_pos
  have hprod_norm :
      ∏ x : (ZMod p)ˣ, ‖y₁ - teichmullerMulChar p (x : ZMod p)‖ = ‖u - 1‖ := by
    rw [← norm_prod, prod_sub_teichmullerMulChar_units y₁, hy₁]
  have hex_lt : ∃ x₀ : (ZMod p)ˣ, ‖y₁ - teichmullerMulChar p (x₀ : ZMod p)‖ < 1 := by
    by_contra! hge
    have h1 : (1 : ℝ) ≤ ∏ x : (ZMod p)ˣ, ‖y₁ - teichmullerMulChar p (x : ZMod p)‖ := by
      calc (1 : ℝ) = ∏ _x : (ZMod p)ˣ, (1 : ℝ) := by simp
        _ ≤ ∏ x : (ZMod p)ˣ, ‖y₁ - teichmullerMulChar p (x : ZMod p)‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun x _ ↦ hge x
    linarith [hu_le.trans_lt hlam_lt]
  obtain ⟨x₀, hx₀⟩ := hex_lt
  have hother (x : (ZMod p)ˣ) (hx : x ≠ x₀) :
      ‖y₁ - teichmullerMulChar p (x : ZMod p)‖ = 1 := by
    have hdiff : y₁ - teichmullerMulChar p (x : ZMod p) =
        (teichmullerMulChar p (x₀ : ZMod p) - teichmullerMulChar p (x : ZMod p)) +
          (y₁ - teichmullerMulChar p (x₀ : ZMod p)) := by ring
    have h1 : ‖teichmullerMulChar p (x₀ : ZMod p) - teichmullerMulChar p (x : ZMod p)‖ = 1 :=
      norm_teichmullerMulChar_sub_eq_one hx.symm
    rw [hdiff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith), h1,
      max_eq_left hx₀.le]
  have hx₀_eq : ‖y₁ - teichmullerMulChar p (x₀ : ZMod p)‖ = ‖u - 1‖ := by
    rw [← hprod_norm, Finset.prod_eq_single x₀ (fun x _ hx ↦ hother x hx) (by simp)]
  set ξ₀ : ℂ_[p] := teichmullerMulChar p (x₀ : ZMod p)
  have hξ₀_norm : ‖ξ₀‖ = 1 := norm_teichmullerMulChar_of_ne_zero x₀.ne_zero
  have hξ₀_ne : ξ₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ₀_norm]; exact one_ne_zero)
  set y₀ : ℂ_[p] := y₁ * ξ₀⁻¹
  have hy₀_pow : y₀ ^ (p - 1) = u := by
    rw [mul_pow, hy₁, inv_pow, teichmullerMulChar_pow_sub_one x₀.ne_zero, inv_one, mul_one]
  have hy₀_le : ‖y₀ - 1‖ ≤ ‖lam‖ := by
    have hsub : y₀ - 1 = (y₁ - ξ₀) * ξ₀⁻¹ := by
      dsimp only [y₀]; rw [sub_mul, mul_inv_cancel₀ hξ₀_ne]
    rw [hsub, norm_mul, norm_inv, hξ₀_norm, inv_one, mul_one, hx₀_eq]
    exact hu_le
  set π₀ : ℂ_[p] := lam * y₀
  have hπ₀ : IsDworkUniformizer ζ π₀ := by
    refine ⟨?_, ?_⟩
    · dsimp only [π₀, u] at hy₀_pow ⊢
      rw [mul_pow, hy₀_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam_ne), neg_add_cancel]
    · have hsub : π₀ - lam = lam * (y₀ - 1) := by dsimp only [π₀]; ring
      rw [hsub, norm_mul, sq]
      exact mul_le_mul_of_nonneg_left hy₀_le (norm_nonneg lam)
  refine ⟨π₀, hπ₀, fun π ⟨hπ_pow, hπ_norm⟩ ↦ ?_⟩
  have hπ₀_lt : ‖π₀ - lam‖ < ‖lam‖ :=
    hπ₀.2.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right hlam_pos hlam_lt)
  have hπ_lt : ‖π - lam‖ < ‖lam‖ :=
    hπ_norm.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right hlam_pos hlam_lt)
  exact eq_of_pow_sub_one_of_norm_sub_lt hζ (eq_neg_of_add_eq_zero_left hπ₀.1) hπ₀_lt
    (eq_neg_of_add_eq_zero_left hπ_pow) hπ_lt

/-- **Dwork's uniformizer** `π : ℂ_[p]` attached to a primitive `p`-th root of unity `ζ : ℂ_[p]`:
the unique root of `π ^ (p - 1) + p = 0` satisfying `‖π - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`. -/
noncomputable def dworkUniformizer {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) : ℂ_[p] :=
  (existsUnique_isDworkUniformizer hζ).choose

/-- Definitional unfolding of `PadicComplex.dworkUniformizer`. -/
theorem dworkUniformizer_def {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkUniformizer hζ = (existsUnique_isDworkUniformizer hζ).choose := by
  rfl

/-- `dworkUniformizer hζ` satisfies `IsDworkUniformizer ζ (dworkUniformizer hζ)`. -/
theorem dworkUniformizer_spec {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    IsDworkUniformizer ζ (dworkUniformizer hζ) :=
  (existsUnique_isDworkUniformizer hζ).choose_spec.1

/-- Any `π : ℂ_[p]` satisfying `IsDworkUniformizer ζ π` equals `dworkUniformizer hζ`. -/
theorem eq_dworkUniformizer_of_isDworkUniformizer {ζ π : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (hπ : IsDworkUniformizer ζ π) : π = dworkUniformizer hζ :=
  (existsUnique_isDworkUniformizer hζ).choose_spec.2 π hπ

@[simp, grind =]
theorem dworkUniformizer_pow_sub_one {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkUniformizer hζ ^ (p - 1) = -(p : ℂ_[p]) :=
  eq_neg_of_add_eq_zero_left (dworkUniformizer_spec hζ).1

/-- `dworkUniformizer hζ ^ p = -(p : ℂ_[p]) * dworkUniformizer hζ`. -/
theorem dworkUniformizer_pow_prime {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkUniformizer hζ ^ p = -(p : ℂ_[p]) * dworkUniformizer hζ := by
  calc dworkUniformizer hζ ^ p
      = dworkUniformizer hζ ^ ((p - 1) + 1) :=
          congrArg (dworkUniformizer hζ ^ ·) (Nat.sub_add_cancel hp.out.one_lt.le).symm
    _ = -(p : ℂ_[p]) * dworkUniformizer hζ := by rw [pow_succ, dworkUniformizer_pow_sub_one]

/-- First-order cyclotomic congruence `‖dworkUniformizer hζ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2`. -/
theorem norm_dworkUniformizer_sub_le {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖dworkUniformizer hζ - (ζ - 1)‖ ≤ ‖ζ - 1‖ ^ 2 :=
  (dworkUniformizer_spec hζ).2

/-- Strict first-order distance bound `‖dworkUniformizer hζ - (ζ - 1)‖ < ‖ζ - 1‖`. -/
theorem norm_dworkUniformizer_sub_lt {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖dworkUniformizer hζ - (ζ - 1)‖ < ‖ζ - 1‖ := by
  have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt))
  exact (norm_dworkUniformizer_sub_le hζ).trans_lt
    (by rw [sq]; exact mul_lt_of_lt_one_right hpos hζ.norm_sub_one_padicComplex_lt_one)

/-- Any `π : ℂ_[p]` satisfying `π ^ (p - 1) = -(p : ℂ_[p])` and `‖π - (ζ - 1)‖ < ‖ζ - 1‖`
equals `dworkUniformizer hζ`. -/
theorem eq_dworkUniformizer_of_pow_sub_one_of_norm_sub_lt {ζ π : ℂ_[p]}
    (hζ : IsPrimitiveRoot ζ p) (hpow : π ^ (p - 1) = -(p : ℂ_[p]))
    (hlt : ‖π - (ζ - 1)‖ < ‖ζ - 1‖) : π = dworkUniformizer hζ :=
  eq_of_pow_sub_one_of_norm_sub_lt hζ (dworkUniformizer_pow_sub_one hζ)
    (norm_dworkUniformizer_sub_lt hζ) hpow hlt

/-- Exact `p`-adic norm of `dworkUniformizer hζ` equals `‖ζ - 1‖`. -/
theorem norm_dworkUniformizer_eq_norm_sub_one {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖dworkUniformizer hζ‖ = ‖ζ - 1‖ := by
  have hlt := norm_dworkUniformizer_sub_lt hζ
  rw [show dworkUniformizer hζ = (ζ - 1) + (dworkUniformizer hζ - (ζ - 1)) by abel,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

/-- Exact `p`-adic norm of Dwork's uniformizer: `‖dworkUniformizer hζ‖ = p ^ (-1 / (p - 1))`. -/
@[simp, grind =]
theorem norm_dworkUniformizer {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    ‖dworkUniformizer hζ‖ = (p : ℝ) ^ (-1 / ((p : ℝ) - 1)) :=
  (norm_dworkUniformizer_eq_norm_sub_one hζ).trans hζ.norm_sub_one_padicComplex

/-- `dworkUniformizer hζ` is nonzero. -/
theorem dworkUniformizer_ne_zero {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkUniformizer hζ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dworkUniformizer]
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).ne'

/-- Dwork's uniformizer `dworkUniformizer hζ` lies in the cyclotomic subfield
`ℚ_[p](ζ) ⊆ ℂ_[p]`. -/
theorem dworkUniformizer_mem_adjoin {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ p) :
    dworkUniformizer hζ ∈ IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p]) := by
  let K := IntermediateField.adjoin ℚ_[p] ({ζ} : Set ℂ_[p])
  have hζ_int : IsIntegral ℚ_[p] ζ :=
    ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.out.ne_zero,
      by simp [hζ.pow_eq_one]⟩
  have hfin : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional hζ_int
  have hclosed : IsClosed (K : Set ℂ_[p]) :=
    Submodule.isClosed_of_finiteDimensional K.toSubalgebra.toSubmodule
  set lam : ℂ_[p] := ζ - 1
  set π : ℂ_[p] := dworkUniformizer hζ
  have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.out.one_lt)
  have hlam_lt : ‖lam‖ < 1 := hζ.norm_sub_one_padicComplex_lt_one
  have hlam_mem : lam ∈ K := K.sub_mem (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ) K.one_mem
  set u : ℂ_[p] := -(p : ℂ_[p]) / lam ^ (p - 1)
  have hu_mem : u ∈ K :=
    K.div_mem (K.neg_mem (K.natCast_mem p)) (K.toSubfield.pow_mem hlam_mem (p - 1))
  set y₀ : ℂ_[p] := π / lam
  have hπ_eq : π = lam * y₀ := (mul_div_cancel₀ π hlam_ne).symm
  suffices hy₀_mem : y₀ ∈ K from hπ_eq ▸ K.mul_mem hlam_mem hy₀_mem
  have hy₀_pow : y₀ ^ (p - 1) = u := by
    rw [div_pow, dworkUniformizer_pow_sub_one]
  have hy₀_le : ‖y₀ - 1‖ ≤ ‖lam‖ := by
    have hsub : y₀ - 1 = (π - lam) / lam := by dsimp only [y₀]; field_simp [hlam_ne]
    rw [hsub, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hlam_ne)).mpr
      (by simpa [sq] using norm_dworkUniformizer_sub_le hζ)
  have hy₀_norm : ‖y₀‖ ≤ 1 := by
    rw [show y₀ = 1 + (y₀ - 1) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le norm_one.le (hy₀_le.trans hlam_lt.le))
  set m : ℕ := p - 1
  by_cases hp2 : p = 2
  · have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hy₀_pow
    exact hy₀_pow ▸ hu_mem
  · have hm2 : 2 ≤ m := by have := hp.out.two_le; omega
    have hm_ndvd : ¬ p ∣ m := fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hm_norm : ‖(m : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (PadicInt.toPadicComplex p) m, PadicInt.norm_toPadicComplex]
      exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_natCast_iff.mpr hm_ndvd)
    let x : ℕ → ℂ_[p] := fun k ↦ Nat.rec 1
      (fun _ xk ↦ xk - (xk ^ m - u) / ((m : ℂ_[p]) * xk ^ (m - 1))) k
    have hx_step (k : ℕ) : x k ∈ K ∧ ‖x k - y₀‖ ≤ ‖lam‖ ^ (k + 1) := by
      induction k with
      | zero =>
        refine ⟨K.one_mem, ?_⟩
        rw [pow_one, norm_sub_rev]
        exact hy₀_le
      | succ k ih =>
        obtain ⟨hxk_mem, hxk_le⟩ := ih
        have hmem_succ : x (k + 1) ∈ K :=
          K.sub_mem hxk_mem (K.div_mem (K.sub_mem (K.toSubfield.pow_mem hxk_mem m) hu_mem)
            (K.mul_mem (K.natCast_mem m) (K.toSubfield.pow_mem hxk_mem (m - 1))))
        refine ⟨hmem_succ, ?_⟩
        have hxk_sub1 : ‖x k - 1‖ < 1 := by
          rw [show x k - 1 = (x k - y₀) + (y₀ - 1) by abel]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
            (hxk_le.trans_lt (pow_lt_one₀ (norm_nonneg lam) hlam_lt (Nat.succ_ne_zero k)))
            (hy₀_le.trans_lt hlam_lt))
        have hxk_norm : ‖x k‖ = 1 :=
          TauCeti.norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
        have hden_norm : ‖(m : ℂ_[p]) * x k ^ (m - 1)‖ = 1 := by
          rw [norm_mul, hm_norm, norm_pow, hxk_norm, one_pow, mul_one]
        have hden_ne : (m : ℂ_[p]) * x k ^ (m - 1) ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [hden_norm]; exact one_ne_zero)
        have hnum_eq : x (k + 1) - y₀ =
            ((x k - y₀) * ∑ i ∈ Finset.range m,
              x k ^ i * (x k ^ (m - 1 - i) - y₀ ^ (m - 1 - i))) /
              ((m : ℂ_[p]) * x k ^ (m - 1)) := by
          change (x k - (x k ^ m - u) / ((m : ℂ_[p]) * x k ^ (m - 1))) - y₀ = _
          rw [← hy₀_pow, sub_div' hden_ne, div_sub' hden_ne]
          congr 1
          have hgeom := geom_sum₂_mul (x k) y₀ m
          have hconst : (m : ℂ_[p]) * x k ^ (m - 1) = ∑ i ∈ Finset.range m, x k ^ (m - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hsplit (i : ℕ) (hi : i ∈ Finset.range m) :
              x k ^ (m - 1) - x k ^ i * y₀ ^ (m - 1 - i) =
                x k ^ i * (x k ^ (m - 1 - i) - y₀ ^ (m - 1 - i)) := by
            rw [mul_sub, ← pow_add, show i + (m - 1 - i) = m - 1 by
              have := Finset.mem_range.mp hi; omega]
          calc x k * ((m : ℂ_[p]) * x k ^ (m - 1)) - (x k ^ m - y₀ ^ m) -
                (m : ℂ_[p]) * x k ^ (m - 1) * y₀
              = ((m : ℂ_[p]) * x k ^ (m - 1)) * (x k - y₀) -
                  (∑ i ∈ Finset.range m, x k ^ i * y₀ ^ (m - 1 - i)) * (x k - y₀) := by
                rw [← hgeom]; ring
            _ = (x k - y₀) * ∑ i ∈ Finset.range m,
                  (x k ^ (m - 1) - x k ^ i * y₀ ^ (m - 1 - i)) := by
                rw [hconst, ← sub_mul, ← Finset.sum_sub_distrib, mul_comm]
            _ = (x k - y₀) * ∑ i ∈ Finset.range m,
                  x k ^ i * (x k ^ (m - 1 - i) - y₀ ^ (m - 1 - i)) := by
                rw [Finset.sum_congr rfl hsplit]
        rw [hnum_eq, norm_div, hden_norm, div_one, norm_mul]
        have hsum_le : ‖∑ i ∈ Finset.range m,
            x k ^ i * (x k ^ (m - 1 - i) - y₀ ^ (m - 1 - i))‖ ≤ ‖x k - y₀‖ := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ ↦ ?_
          rw [norm_mul, norm_pow, hxk_norm, one_pow, one_mul, ← geom_sum₂_mul, norm_mul]
          refine mul_le_of_le_one_left (norm_nonneg _)
            (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_)
          rw [norm_mul, norm_pow, hxk_norm, one_pow, one_mul, norm_pow]
          exact pow_le_one₀ (norm_nonneg _) hy₀_norm
        calc ‖x k - y₀‖ * ‖∑ i ∈ Finset.range m,
              x k ^ i * (x k ^ (m - 1 - i) - y₀ ^ (m - 1 - i))‖
            ≤ ‖x k - y₀‖ * ‖x k - y₀‖ :=
              mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
          _ ≤ ‖lam‖ ^ (k + 1) * ‖lam‖ ^ (k + 1) :=
              mul_le_mul hxk_le hxk_le (norm_nonneg _) (pow_nonneg (norm_nonneg lam) _)
          _ = ‖lam‖ ^ (2 * (k + 1)) := by rw [← pow_add, two_mul]
          _ ≤ ‖lam‖ ^ (k + 2) :=
              pow_le_pow_of_le_one (norm_nonneg lam) hlam_lt.le (by omega)
    have htend : Filter.Tendsto x Filter.atTop (nhds y₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hx_step k).2)
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam_lt).comp
          (Filter.tendsto_add_atTop_nat 1))
    exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ (hx_step k).1)

end DworkUniformizer

end PaperLib.PadicComplex
