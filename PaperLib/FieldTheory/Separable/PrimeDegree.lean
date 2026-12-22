/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Exponent

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.PurelyInseparable.Exponent
import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.FieldTheory.Separable.PrimeDegree

/-!
# Prime-Degree Field Extensions: Separability Dichotomy and Subfield Rigidity

For a field extension `L / K` whose vector-space dimension `Module.finrank K L = p` is prime, the
multiplicativity identity `[L : K] = [L : K]_s [L : K]_i` leaves no strictly intermediate
factorization: `L / K` is either separable (`[L : K]_s = p` and `[L : K]_i = 1`) or purely
inseparable (`[L : K]_s = 1` and `[L : K]_i = p`). Building on
`TauCeti.FieldTheory.Separable.PrimeDegree` and `TauCeti.FieldTheory.PurelyInseparable.Exponent`,
this module establishes the full separability dichotomy, degree-pair classification, base and top
characteristic forcing (`CharP K p` and `CharP L p`), pure-inseparability exponent equality
(`IsPurelyInseparable.exponent K L = 1`), `p`-th power characterizations in characteristic `p`,
and quadratic specializations.

On the subfield-lattice side, any element `x ∉ (algebraMap K L).range` of a prime-degree extension
generates `L / K` (`K⟮x⟯ = ⊤`), has minimal polynomial of degree `[L : K]`, and detects
separability of `L / K` via `IsSeparable K x` and nonvanishing of
`Polynomial.derivative (minpoly K x)`. Moreover, for any prime `p`, every intermediate field `E` of
`L / K` of prime index `[L : E] = p` over which `L` is inseparable contains all `p`-th powers of
`L`, satisfies `E ⊔ K⟮t⟯ = ⊤` whenever `L` is separable over `K⟮t⟯`, and is unique whenever such a
`t` exists.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Algebra.isSeparable_or_isPurelyInseparable_of_finrank_prime`: a prime-degree field
  extension is either separable or purely inseparable.
* `PaperLib.Algebra.isSeparable_iff_not_isPurelyInseparable_of_finrank_prime`: a prime-degree field
  extension is separable if and only if it is not purely inseparable.
* `PaperLib.Field.finSepDegree_and_finInsepDegree_of_finrank_prime`: in prime degree `p`, either
  `([L : K]_s, [L : K]_i) = (p, 1)` or `([L : K]_s, [L : K]_i) = (1, p)`.
* `PaperLib.Algebra.charP_of_finrank_prime_of_not_isSeparable`,
  `PaperLib.Algebra.charP_top_of_finrank_prime_of_not_isSeparable`,
  `PaperLib.Algebra.isSeparable_of_finrank_prime_of_charP_ne`: an inseparable extension of prime
  degree `p` forces characteristic `p` on both `K` and `L`, so any prime-degree extension in
  characteristic `q ≠ p` (including `q = 0`) is separable.
* `PaperLib.IsPurelyInseparable.exponent_eq_one_of_finrank_prime`: a finite purely inseparable
  extension of prime degree has exponent equal to `1`.
* `PaperLib.Algebra.not_isSeparable_iff_forall_pow_mem_of_finrank_eq_prime`,
  `PaperLib.Algebra.isSeparable_iff_exists_pow_notMem_of_finrank_eq_prime`: in prime characteristic
  `p`, an extension of degree `p` is inseparable iff every `p`-th power lies in `K`, and separable
  iff some `p`-th power lies outside `K`.
* `PaperLib.Algebra.finrank_eq_two_and_charP_two_of_finrank_le_two_of_not_isSeparable`,
  `PaperLib.Algebra.not_isSeparable_iff_forall_sq_mem_of_finrank_eq_two`,
  `PaperLib.Algebra.isSeparable_iff_exists_sq_notMem_of_finrank_eq_two`: quadratic inseparability
  forces degree `2`, characteristic `2`, and squares in `K`, with sharp characteristic-`2`
  equivalences.
* `PaperLib.IntermediateField.adjoin_simple_eq_top_of_finrank_prime`,
  `PaperLib.minpoly.natDegree_eq_finrank_of_finrank_prime`,
  `PaperLib.Algebra.isSeparable_iff_isSeparable_of_finrank_prime`,
  `PaperLib.Algebra.isSeparable_iff_derivative_minpoly_ne_zero_of_finrank_prime`: primitive
  generation, minimal-polynomial degree, and derivative separability criteria for any element
  outside `K` in a prime-degree extension.
* `PaperLib.IntermediateField.adjoin_range_pow_le_of_finrank_eq_prime_of_not_isSeparable`,
  `PaperLib.IntermediateField.sup_adjoin_simple_eq_top_of_finrank_eq_prime_of_not_isSeparable`,
  `PaperLib.IntermediateField.subsingleton_setOf_finrank_eq_prime_and_not_isSeparable`: containment
  of `p`-th powers, compositum triviality with a separating simple subfield, and subsingleton
  uniqueness of inseparable prime-index intermediate fields.

## References

* E. Steinitz, *Algebraische Theorie der Körper*, J. Reine Angew. Math. **137** (1910), 167–309,
  DOI `10.1515/crll.1910.137.167`.
* N. Jacobson, *Basic Algebra. II*, 2nd ed., W. H. Freeman and Company, New York (1989), Ch. 4,
  ISBN `0-7167-1933-9`, MR1009787.
* N. Bourbaki, *Algebra. II. Chapters 4–7*, Springer-Verlag, Berlin (1990), Ch. V, §§7–8,
  ISBN `3-540-19375-8`, MR1080964.
* S. Lang, *Algebra*, Revised 3rd ed., Graduate Texts in Mathematics 211, Springer (2002),
  Ch. V, §§4–6, DOI `10.1007/978-1-4613-0041-0`, ISBN `978-0-387-95385-4`.
* Francesca Balestrieri, *Degrees of closed points on hypersurfaces*, arXiv:2304.04562 (2023)
  (source licensed under CC BY 4.0).

## Tags

field extension, prime degree, separable extension, purely inseparable extension, minimal polynomial
-/

public section

open scoped IntermediateField
open Polynomial

namespace PaperLib

namespace Algebra

section Dichotomy

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A field extension `L / K` of prime vector-space dimension is either separable or purely
inseparable. -/
theorem isSeparable_or_isPurelyInseparable_of_finrank_prime
    (hp : (Module.finrank K L).Prime) :
    Algebra.IsSeparable K L ∨ IsPurelyInseparable K L :=
  or_iff_not_imp_left.mpr (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable hp).mpr

/-- A field extension `L / K` of prime vector-space dimension is separable if and only if it is not
purely inseparable. -/
theorem isSeparable_iff_not_isPurelyInseparable_of_finrank_prime
    (hp : (Module.finrank K L).Prime) :
    Algebra.IsSeparable K L ↔ ¬ IsPurelyInseparable K L :=
  (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable hp).not_left.symm

/-- If a field extension `L / K` of prime degree `p = Module.finrank K L` is not separable, then
the base field `K` has characteristic `p`. -/
theorem charP_of_finrank_prime_of_not_isSeparable
    (hp : (Module.finrank K L).Prime) (hs : ¬ Algebra.IsSeparable K L) :
    CharP K (Module.finrank K L) :=
  (CharP.charP_iff_prime_eq_zero hp).mpr
    (not_not.mp (mt TauCeti.Algebra.isSeparable_of_cast_finrank_ne_zero hs))

/-- If a field extension `L / K` of prime degree `p = Module.finrank K L` is not separable, then
the top field `L` has characteristic `p`. -/
theorem charP_top_of_finrank_prime_of_not_isSeparable
    (hp : (Module.finrank K L).Prime) (hs : ¬ Algebra.IsSeparable K L) :
    CharP L (Module.finrank K L) := by
  have := charP_of_finrank_prime_of_not_isSeparable hp hs
  exact charP_of_injective_algebraMap' K (Module.finrank K L)

/-- If the base field `K` has characteristic `q` distinct from the prime degree `Module.finrank K L`
(in particular when `q = 0` or `q` is a prime distinct from `Module.finrank K L`), then `L / K` is
separable. -/
theorem isSeparable_of_finrank_prime_of_charP_ne {q : ℕ} [CharP K q]
    (hp : (Module.finrank K L).Prime) (hq : q ≠ Module.finrank K L) :
    Algebra.IsSeparable K L := by
  by_contra hs
  exact hq (CharP.eq K ‹CharP K q› (charP_of_finrank_prime_of_not_isSeparable hp hs))

/-- Over a field `K` of prime characteristic `p`, an extension `L / K` of degree `p` is not
separable if and only if `a ^ p` belongs to the image of `K → L` for every `a : L`. -/
theorem not_isSeparable_iff_forall_pow_mem_of_finrank_eq_prime {p : ℕ} [CharP K p]
    (hp : p.Prime) (hfin : Module.finrank K L = p) :
    ¬ Algebra.IsSeparable K L ↔ ∀ a : L, a ^ p ∈ (algebraMap K L).range := by
  refine ⟨fun hs a ↦ hfin ▸
    TauCeti.Algebra.pow_finrank_mem_range_algebraMap_of_not_isSeparable (hfin ▸ hp) hs a,
    fun hpow ↦ ?_⟩
  have : ExpChar K p := .prime hp
  have : IsPurelyInseparable K L :=
    (isPurelyInseparable_iff_pow_mem K p).mpr fun a ↦ ⟨1, by simpa only [pow_one] using hpow a⟩
  exact (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable (hfin ▸ hp)).mp this

/-- Over a field `K` of prime characteristic `p`, an extension `L / K` of degree `p` is separable
if and only if there exists `a : L` with `a ^ p` outside the image of `K → L`. -/
theorem isSeparable_iff_exists_pow_notMem_of_finrank_eq_prime {p : ℕ} [CharP K p]
    (hp : p.Prime) (hfin : Module.finrank K L = p) :
    Algebra.IsSeparable K L ↔ ∃ a : L, a ^ p ∉ (algebraMap K L).range := by
  rw [← not_iff_not, not_isSeparable_iff_forall_pow_mem_of_finrank_eq_prime hp hfin]
  push Not
  rfl

/-- If a finite-dimensional field extension `L / K` of degree at most `2` is not separable, then
`[L : K] = 2`, `K` has characteristic `2`, and `a ^ 2` lies in the image of `K → L` for every
`a : L`. -/
theorem finrank_eq_two_and_charP_two_of_finrank_le_two_of_not_isSeparable
    [FiniteDimensional K L] (hle : Module.finrank K L ≤ 2) (hs : ¬ Algebra.IsSeparable K L) :
    Module.finrank K L = 2 ∧ CharP K 2 ∧ ∀ a : L, a ^ 2 ∈ (algebraMap K L).range := by
  have hfin : Module.finrank K L = 2 := TauCeti.Algebra.finrank_eq_two_of_not_isSeparable hle hs
  have hp : (Module.finrank K L).Prime := hfin ▸ Nat.prime_two
  exact ⟨hfin, hfin ▸ charP_of_finrank_prime_of_not_isSeparable hp hs, fun a ↦ hfin ▸
    TauCeti.Algebra.pow_finrank_mem_range_algebraMap_of_not_isSeparable hp hs a⟩

/-- In characteristic `2`, a quadratic field extension `L / K` is not separable if and only if
every square in `L` lies in the image of `K → L`. -/
theorem not_isSeparable_iff_forall_sq_mem_of_finrank_eq_two [CharP K 2]
    (hfin : Module.finrank K L = 2) :
    ¬ Algebra.IsSeparable K L ↔ ∀ a : L, a ^ 2 ∈ (algebraMap K L).range :=
  not_isSeparable_iff_forall_pow_mem_of_finrank_eq_prime Nat.prime_two hfin

/-- In characteristic `2`, a quadratic field extension `L / K` is separable if and only if some
element of `L` has square outside the image of `K → L`. -/
theorem isSeparable_iff_exists_sq_notMem_of_finrank_eq_two [CharP K 2]
    (hfin : Module.finrank K L = 2) :
    Algebra.IsSeparable K L ↔ ∃ a : L, a ^ 2 ∉ (algebraMap K L).range :=
  isSeparable_iff_exists_pow_notMem_of_finrank_eq_prime Nat.prime_two hfin

end Dichotomy

end Algebra

namespace Field

/-- For a field extension `L / K` of prime degree `p = Module.finrank K L`, either the finite
separable degree is `p` and the finite inseparable degree is `1`, or the finite separable degree is
`1` and the finite inseparable degree is `p`. -/
theorem finSepDegree_and_finInsepDegree_of_finrank_prime
    {K L : Type*} [Field K] [Field L] [Algebra K L] (hp : (Module.finrank K L).Prime) :
    (Field.finSepDegree K L = Module.finrank K L ∧ Field.finInsepDegree K L = 1) ∨
      (Field.finSepDegree K L = 1 ∧ Field.finInsepDegree K L = Module.finrank K L) := by
  rcases Algebra.isSeparable_or_isPurelyInseparable_of_finrank_prime hp with hsep | hinsep
  · exact Or.inl ⟨Field.finSepDegree_eq_finrank_of_isSeparable K L,
      Algebra.IsSeparable.finInsepDegree_eq K L⟩
  · exact Or.inr ⟨IsPurelyInseparable.finSepDegree_eq_one K L,
      IsPurelyInseparable.finInsepDegree_eq K L⟩

end Field

namespace IsPurelyInseparable

/-- A finite-dimensional purely inseparable field extension `L / K` of prime degree has pure
inseparability exponent equal to `1`. -/
theorem exponent_eq_one_of_finrank_prime
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsPurelyInseparable K L] (hp : (Module.finrank K L).Prime) :
    IsPurelyInseparable.exponent K L = 1 := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow K L q
  obtain ⟨_, hm1⟩ := hp.pow_eq_iff.mp hm.symm
  have hle : IsPurelyInseparable.exponent K L ≤ 1 :=
    TauCeti.IsPurelyInseparable.exponent_le_of_finrank_le_pow K L q (by rw [hm, hm1])
  have hne : IsPurelyInseparable.exponent K L ≠ 0 := by
    intro h0
    have htop : (⊥ : IntermediateField K L) = ⊤ := by
      refine eq_top_iff.mpr fun a _ ↦ IntermediateField.mem_bot.mpr ?_
      simpa [h0] using IsPurelyInseparable.exponent_def K a
    exact hp.ne_one (IntermediateField.bot_eq_top_iff_finrank_eq_one.mp htop)
  omega

end IsPurelyInseparable

namespace IntermediateField

section PrimitiveAndRigidity

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In a field extension `L / K` of prime degree, every element `x : L` outside the image of
`K → L` generates `L` over `K` (`K⟮x⟯ = ⊤`). -/
theorem adjoin_simple_eq_top_of_finrank_prime
    (hp : (Module.finrank K L).Prime) {x : L} (hx : x ∉ (algebraMap K L).range) :
    K⟮x⟯ = ⊤ := by
  have := IntermediateField.isSimpleOrder_of_finrank_prime K L hp
  refine (eq_bot_or_eq_top K⟮x⟯).resolve_left fun hbot ↦ hx ?_
  exact IntermediateField.mem_bot.mp (IntermediateField.adjoin_simple_eq_bot_iff.mp hbot)

/-- For any prime `p` and any intermediate field `E` of `L / K` such that `[L : E] = p` and
`L / E` is not separable, the intermediate field generated over `K` by all `p`-th powers of
elements of `L` is contained in `E`. -/
theorem adjoin_range_pow_le_of_finrank_eq_prime_of_not_isSeparable
    {p : ℕ} (hp : p.Prime) {E : IntermediateField K L}
    (hfin : Module.finrank E L = p) (hs : ¬ Algebra.IsSeparable E L) :
    IntermediateField.adjoin K (Set.range fun a : L ↦ a ^ p) ≤ E := by
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨a, rfl⟩
  dsimp only
  obtain ⟨c, hc⟩ :=
    TauCeti.Algebra.pow_finrank_mem_range_algebraMap_of_not_isSeparable (hfin ▸ hp) hs a
  rw [← hfin, ← hc]
  exact c.property

/-- If `L` is separable over the simple intermediate field `K⟮t⟯` and `E` is an intermediate field
of `L / K` of prime index `[L : E] = p` over which `L` is not separable, then the compositum
`E ⊔ K⟮t⟯` equals `⊤`. -/
theorem sup_adjoin_simple_eq_top_of_finrank_eq_prime_of_not_isSeparable
    (t : L) [Algebra.IsSeparable K⟮t⟯ L] {p : ℕ} (hp : p.Prime)
    {E : IntermediateField K L} (hfin : Module.finrank E L = p)
    (hs : ¬ Algebra.IsSeparable E L) :
    E ⊔ K⟮t⟯ = ⊤ := by
  set F : IntermediateField K L := E ⊔ K⟮t⟯
  let : Algebra K⟮t⟯ F := (IntermediateField.inclusion le_sup_right).toAlgebra
  have : IsScalarTower K⟮t⟯ F L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsSeparable F L := Algebra.isSeparable_tower_top_of_isSeparable K⟮t⟯ F L
  let : Algebra E F := (IntermediateField.inclusion le_sup_left).toAlgebra
  have : IsScalarTower E F L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsPurelyInseparable E L :=
    (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable (hfin ▸ hp)).mpr hs
  have : IsPurelyInseparable F L := IsPurelyInseparable.tower_top E F L
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨b, rfl⟩ := IsPurelyInseparable.surjective_algebraMap_of_isSeparable F L a
  exact b.property

/-- If `L` is separable over some simple intermediate field `K⟮t⟯` of `L / K`, then for any prime
`p` there is at most one intermediate field `E` of `L / K` with `[L : E] = p` and `L / E`
inseparable. -/
theorem subsingleton_setOf_finrank_eq_prime_and_not_isSeparable
    {p : ℕ} (hp : p.Prime) (ht : ∃ t : L, Algebra.IsSeparable K⟮t⟯ L) :
    {E : IntermediateField K L |
      Module.finrank E L = p ∧ ¬ Algebra.IsSeparable E L}.Subsingleton := by
  obtain ⟨t, hsep⟩ := ht
  have : Algebra.IsSeparable K⟮t⟯ L := hsep
  rintro E₁ ⟨h₁, hs₁⟩ E₂ ⟨h₂, hs₂⟩
  exact TauCeti.IntermediateField.eq_of_finrank_eq_of_not_isSeparable t hp h₁ hs₁ h₂ hs₂

end PrimitiveAndRigidity

end IntermediateField

namespace minpoly

/-- In a field extension `L / K` of prime degree, the minimal polynomial over `K` of any element
`x : L` outside the image of `K → L` has natural degree equal to `Module.finrank K L`. -/
theorem natDegree_eq_finrank_of_finrank_prime
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hp : (Module.finrank K L).Prime) {x : L} (hx : x ∉ (algebraMap K L).range) :
    (minpoly K x).natDegree = Module.finrank K L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos hp.pos
  have hint : IsIntegral K x := IsIntegral.of_finite K x
  rw [← IntermediateField.adjoin.finrank hint,
    IntermediateField.adjoin_simple_eq_top_of_finrank_prime hp hx,
    IntermediateField.finrank_top']

end minpoly

namespace Algebra

section PrimitiveCriteriaAndWitnesses

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In a field extension `L / K` of prime degree, `L / K` is separable if and only if any fixed
element `x : L` outside the image of `K → L` is separable over `K`. -/
theorem isSeparable_iff_isSeparable_of_finrank_prime
    (hp : (Module.finrank K L).Prime) {x : L} (hx : x ∉ (algebraMap K L).range) :
    Algebra.IsSeparable K L ↔ _root_.IsSeparable K x := by
  let e : K⟮x⟯ ≃ₐ[K] L :=
    (IntermediateField.equivOfEq
      (IntermediateField.adjoin_simple_eq_top_of_finrank_prime hp hx)).trans
      IntermediateField.topEquiv
  rw [← AlgEquiv.Algebra.isSeparable_iff e,
    IntermediateField.isSeparable_adjoin_simple_iff_isSeparable]

/-- In a field extension `L / K` of prime degree, `L / K` is separable if and only if the formal
derivative of `minpoly K x` is nonzero for any fixed `x : L` outside the image of `K → L`. -/
theorem isSeparable_iff_derivative_minpoly_ne_zero_of_finrank_prime
    (hp : (Module.finrank K L).Prime) {x : L} (hx : x ∉ (algebraMap K L).range) :
    Algebra.IsSeparable K L ↔ Polynomial.derivative (minpoly K x) ≠ 0 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos hp.pos
  have hint : _root_.IsIntegral K x := _root_.IsIntegral.of_finite K x
  rw [isSeparable_iff_isSeparable_of_finrank_prime hp hx]
  exact Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)

private lemma ratFunc_X_notMem_range {K₀ : Type*} [Field K₀]
    (K : IntermediateField K₀ (RatFunc K₀)) (hfin : Module.finrank K (RatFunc K₀) = 2) :
    (RatFunc.X : RatFunc K₀) ∉ (algebraMap K (RatFunc K₀)).range := by
  intro hx
  have h1 : Module.finrank K (RatFunc K₀) = 1 :=
    TauCeti.IntermediateField.finrank_eq_one_of_adjoin_eq_top_of_mem_bot
      (RatFunc.IntermediateField.adjoin_X K) (IntermediateField.mem_bot.mpr hx)
  omega

/-- Concrete `[Nontrivial]` finite-field witness realizing the separable branch of the prime-degree
dichotomy: `AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])` over `ZMod 3` has prime degree `2`, is separable,
and is not purely inseparable. -/
private theorem isSeparable_adjoinRoot_zMod_three_witness :
    Nontrivial (ZMod 3) ∧
      Nontrivial (AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) ∧
      Module.finrank (ZMod 3) (AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) = 2 ∧
      Algebra.IsSeparable (ZMod 3) (AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) ∧
      ¬ IsPurelyInseparable (ZMod 3) (AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])) := by
  set f : (ZMod 3)[X] := X ^ 2 + 1 with hf
  have hdeg : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hmonic : f.Monic := by rw [hf]; monicity!
  have hirr : Irreducible f := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) ?_
    intro a
    rw [Polynomial.IsRoot, hf]
    simp only [eval_add, eval_pow, eval_X, eval_one]
    fin_cases a <;> decide
  let : Fact (Irreducible f) := ⟨hirr⟩
  have hfin : Module.finrank (ZMod 3) (AdjoinRoot f) = 2 := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hmonic.ne_zero),
      AdjoinRoot.powerBasis_dim, hdeg]
  have hp : (Module.finrank (ZMod 3) (AdjoinRoot f)).Prime := by
    rw [hfin]
    exact Nat.prime_two
  have hsep : Algebra.IsSeparable (ZMod 3) (AdjoinRoot f) :=
    isSeparable_of_finrank_prime_of_charP_ne (q := 3) hp (by omega)
  have hnpi : ¬ IsPurelyInseparable (ZMod 3) (AdjoinRoot f) :=
    (isSeparable_iff_not_isPurelyInseparable_of_finrank_prime hp).mp hsep
  exact ⟨inferInstance, inferInstance, hfin, hsep, hnpi⟩

/-- Concrete `[Nontrivial]` rational-function witness realizing the separable prime-degree branch
along with degree-pair and derivative-nonvanishing properties: `RatFunc (ZMod 3)` over
`(ZMod 3)⟮X ^ 2⟯` has prime degree `2`, separable degree `2`, inseparable degree `1`, and nonzero
minimal-polynomial derivative at `RatFunc.X`. -/
private theorem isSeparable_ratFunc_zMod_three_adjoin_X_sq_witness :
    Nontrivial (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ ∧
      Nontrivial (RatFunc (ZMod 3)) ∧
      Module.finrank (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ (RatFunc (ZMod 3)) = 2 ∧
      Algebra.IsSeparable (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ (RatFunc (ZMod 3)) ∧
      ¬ IsPurelyInseparable (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ (RatFunc (ZMod 3)) ∧
      Field.finSepDegree (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ (RatFunc (ZMod 3)) = 2 ∧
      Field.finInsepDegree (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯ (RatFunc (ZMod 3)) = 1 ∧
      Polynomial.derivative
        (minpoly (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯
          (RatFunc.X : RatFunc (ZMod 3))) ≠ 0 := by
  set K := (ZMod 3)⟮(RatFunc.X : RatFunc (ZMod 3)) ^ 2⟯
  set L := RatFunc (ZMod 3)
  have hfin : Module.finrank K L = 2 := TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 3) 2
  have hp : (Module.finrank K L).Prime := by
    rw [hfin]
    exact Nat.prime_two
  have : CharP K 3 := charP_of_injective_algebraMap' (ZMod 3) 3
  have hsep : Algebra.IsSeparable K L :=
    isSeparable_of_finrank_prime_of_charP_ne (q := 3) hp (by omega)
  have hnpi : ¬ IsPurelyInseparable K L :=
    (isSeparable_iff_not_isPurelyInseparable_of_finrank_prime hp).mp hsep
  have hx : (RatFunc.X : L) ∉ (algebraMap K L).range := ratFunc_X_notMem_range K hfin
  have hderiv : Polynomial.derivative (minpoly K (RatFunc.X : L)) ≠ 0 :=
    (isSeparable_iff_derivative_minpoly_ne_zero_of_finrank_prime hp hx).mp hsep
  refine ⟨inferInstance, inferInstance, hfin, hsep, hnpi, ?_,
    Algebra.IsSeparable.finInsepDegree_eq K L, hderiv⟩
  rw [Field.finSepDegree_eq_finrank_of_isSeparable K L, hfin]

/-- Concrete `[Nontrivial]` rational-function witness realizing the purely inseparable branch of the
prime-degree dichotomy: `RatFunc (ZMod 2)` over `(ZMod 2)⟮X ^ 2⟯` is finite-dimensional of prime
degree `2`, purely inseparable (hence not separable), has separable degree `1` and inseparable
degree `2`, and has vanishing minimal-polynomial derivative at `RatFunc.X`. -/
private theorem isPurelyInseparable_ratFunc_zMod_two_adjoin_X_sq_witness :
    Nontrivial (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ ∧
      Nontrivial (RatFunc (ZMod 2)) ∧
      FiniteDimensional (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) ∧
      Module.finrank (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) = 2 ∧
      IsPurelyInseparable (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) ∧
      ¬ Algebra.IsSeparable (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) ∧
      Field.finSepDegree (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) = 1 ∧
      Field.finInsepDegree (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯ (RatFunc (ZMod 2)) = 2 ∧
      Polynomial.derivative
        (minpoly (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯
          (RatFunc.X : RatFunc (ZMod 2))) = 0 := by
  set K := (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 2⟯
  set L := RatFunc (ZMod 2)
  have hfin : Module.finrank K L = 2 := TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 2) 2
  have hp : (Module.finrank K L).Prime := by
    rw [hfin]
    exact Nat.prime_two
  have hfd : FiniteDimensional K L := Module.finite_of_finrank_pos hp.pos
  have hpi : IsPurelyInseparable K L := inferInstance
  have hnsep : ¬ Algebra.IsSeparable K L :=
    (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable hp).mp hpi
  have hx : (RatFunc.X : L) ∉ (algebraMap K L).range := ratFunc_X_notMem_range K hfin
  have hderiv : Polynomial.derivative (minpoly K (RatFunc.X : L)) = 0 := by
    by_contra hne
    exact hnsep ((isSeparable_iff_derivative_minpoly_ne_zero_of_finrank_prime hp hx).mpr hne)
  refine ⟨inferInstance, inferInstance, hfd, hfin, hpi, hnsep,
    IsPurelyInseparable.finSepDegree_eq_one K L, ?_, hderiv⟩
  rw [IsPurelyInseparable.finInsepDegree_eq K L, hfin]

end PrimitiveCriteriaAndWitnesses

end Algebra

namespace IntermediateField

/-- Active `[Nontrivial]` non-vacuity witness for
`PaperLib.IntermediateField.subsingleton_setOf_finrank_eq_prime_and_not_isSeparable`: over
`K = (ZMod 2)⟮X ^ 4⟯` inside `L = RatFunc (ZMod 2)`, `L` is separable over `K⟮X⟯` and possesses a
unique intermediate field `E` of prime index `[L : E] = 2` over which `L` is inseparable. -/
private theorem existsUnique_finrank_eq_two_and_not_isSeparable_ratFunc_witness :
    (∃ t : RatFunc (ZMod 2),
      Algebra.IsSeparable
        (IntermediateField.adjoin (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 4⟯ {t})
        (RatFunc (ZMod 2))) ∧
    ∃! E : IntermediateField (ZMod 2)⟮(RatFunc.X : RatFunc (ZMod 2)) ^ 4⟯ (RatFunc (ZMod 2)),
      Module.finrank E (RatFunc (ZMod 2)) = 2 ∧
        ¬ Algebra.IsSeparable E (RatFunc (ZMod 2)) := by
  set L := RatFunc (ZMod 2)
  set K : IntermediateField (ZMod 2) L := (ZMod 2)⟮(RatFunc.X : L) ^ 4⟯
  have ht : Algebra.IsSeparable K⟮(RatFunc.X : L)⟯ L := by
    have h1 : Module.finrank K⟮(RatFunc.X : L)⟯ L = 1 :=
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (RatFunc.IntermediateField.adjoin_X K)
    have : FiniteDimensional K⟮(RatFunc.X : L)⟯ L := Module.finite_of_finrank_pos (by omega)
    by_contra hs
    have h2 : Module.finrank K⟮(RatFunc.X : L)⟯ L = 2 :=
      TauCeti.Algebra.finrank_eq_two_of_not_isSeparable (by omega) hs
    omega
  set E : IntermediateField K L := IntermediateField.adjoin K {(RatFunc.X : L) ^ 2}
  have hE_eq : E.restrictScalars (ZMod 2) = (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯ := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right,
      IntermediateField.adjoin_simple_le_iff]
    rw [show (RatFunc.X : L) ^ 4 = ((RatFunc.X : L) ^ 2) ^ 2 by ring]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) 2
  have hEfin : Module.finrank E L = 2 := by
    change Module.finrank (E.restrictScalars (ZMod 2)) L = 2
    rw [hE_eq]
    exact TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 2) 2
  have hEnsep : ¬ Algebra.IsSeparable E L := by
    change ¬ Algebra.IsSeparable (E.restrictScalars (ZMod 2)) L
    rw [hE_eq]
    have hfin2 : Module.finrank (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯ L = 2 :=
      TauCeti.RatFunc.finrank_adjoin_X_pow (ZMod 2) 2
    have hp2 : (Module.finrank (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯ L).Prime := by
      rw [hfin2]
      exact Nat.prime_two
    have hpi : IsPurelyInseparable (ZMod 2)⟮(RatFunc.X : L) ^ 2⟯ L := inferInstance
    exact (TauCeti.Algebra.isPurelyInseparable_iff_not_isSeparable hp2).mp hpi
  have hex : ∃ t : L, Algebra.IsSeparable K⟮t⟯ L := ⟨RatFunc.X, ht⟩
  refine ⟨hex, E, ⟨hEfin, hEnsep⟩, fun E' hE' ↦ ?_⟩
  exact subsingleton_setOf_finrank_eq_prime_and_not_isSeparable Nat.prime_two hex hE'
    ⟨hEfin, hEnsep⟩

end IntermediateField

end PaperLib

end
