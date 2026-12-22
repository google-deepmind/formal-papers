module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Set.MulAntidiagonal

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Artinian-Narrow Subsets, Strict Multiplication Antidiagonals, and Skew Power Series Rings

Given an associative unital semiring or ring `R`, a partially ordered monoid `S`, and a monoid
homomorphism `ω : S →* (R →+* R)` into the composition monoid of unital ring endomorphisms of `R`,
the Ribenboim–Mazurek–Ziembowski *skew generalized power series* carrier
`PaperLib.SkewPowerSeries R S ω` (`R[[S, ω, ≤]]`) consists of all coefficient maps `f : S → R`
whose support is partially well-ordered (`Set.IsPWO`), equivalently both artinian
(`PaperLib.Set.IsArtinian`, no infinite strictly descending chain) and narrow
(`PaperLib.Set.IsNarrow`, every antichain is finite).

When `(S, ≤)` has strictly monotone left and right multiplication
(`[MulLeftStrictMono S] [MulRightStrictMono S]`, with no commutativity hypothesis on `S`), the
pointwise product of partially well-ordered subsets remains partially well-ordered and every
multiplication antidiagonal `Set.mulAntidiagonal U V a` is finite
(`PaperLib.Finset.mulAntidiagonalStrict`). Twisted convolution
`(f * g).coeff s = ∑ uv ∈ f.mulAntidiagonal g s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2)`
equips `PaperLib.SkewPowerSeries R S ω` with full `Semiring` and `Ring` structures, canonical
constant and monoid embeddings `PaperLib.SkewPowerSeries.C : R →+* PaperLib.SkewPowerSeries R S ω`
and `PaperLib.SkewPowerSeries.monomialOne : S →* PaperLib.SkewPowerSeries R S ω`, the skew
commutation law `monomialOne s * C r = C (ω s r) * monomialOne s`, and the Ribenboim
subset/coefficient-set operations `PaperLib.SkewPowerSeries.subsetSeries`,
`PaperLib.SkewPowerSeries.setCoeffs`, and `PaperLib.SkewPowerSeries.supportCoeffs`.

## Main definitions

* `PaperLib.Set.IsArtinian`, `PaperLib.Set.IsNarrow`: artinian (well-founded under `<`) and narrow
  (no infinite antichain) subsets of a preordered type.
* `PaperLib.Finset.mulAntidiagonalStrict`: finite multiplication antidiagonal `Finset` for
  partially well-ordered subsets in a noncommutative strictly ordered magma.
* `PaperLib.SkewPowerSeries`: carrier structure of skew generalized power series `R[[S, ω, ≤]]`
  with `Semiring` and `Ring` instances (`PaperLib.SkewPowerSeries.instSemiring`,
  `PaperLib.SkewPowerSeries.instRing`) under twisted convolution.
* `PaperLib.SkewPowerSeries.support`, `PaperLib.SkewPowerSeries.mulAntidiagonal`,
  `PaperLib.SkewPowerSeries.single`, `PaperLib.SkewPowerSeries.C`,
  `PaperLib.SkewPowerSeries.monomialOne`: series support, multiplication antidiagonal, monomials,
  and canonical constant and monoid embeddings.
* `PaperLib.SkewPowerSeries.subsetSeries`, `PaperLib.SkewPowerSeries.setCoeffs`,
  `PaperLib.SkewPowerSeries.supportCoeffs`: subset series `X[[S, ω, ≤]]` and coefficient sets
  `C_Y`, `C_f`.

## Main results

* `PaperLib.Set.isArtinian_iff_isWF`, `PaperLib.Set.isPWO_iff_isArtinian_and_isNarrow`,
  `PaperLib.Set.isArtinian_and_isNarrow_iff_minimal`, `PaperLib.Finset.isArtinian_biUnion`,
  `PaperLib.Finset.isNarrow_biUnion`: equivalence of artinian-narrow with `Set.IsPWO` and
  finiteness/nonemptiness of minimal-element sets, permanence under subsets and finite unions, and
  concrete separation witnesses (`PaperLib.Set.isArtinian_and_isNarrow_univ_nat`,
  `PaperLib.Set.isNarrow_and_not_isArtinian_univ_int`,
  `PaperLib.Set.isArtinian_and_not_isNarrow_intProdAntidiagonal`) over `ℕ`, `ℤ`, and `ℤ × ℤ`.
* `PaperLib.Set.IsPWO.mul_of_strictMono`,
  `PaperLib.Set.MulAntidiagonal.finite_of_isPWO_of_strictMono`,
  `PaperLib.Finset.isPWO_support_mulAntidiagonalStrict`,
  `PaperLib.Finset.mulAntidiagonalStrict_min_mul_min`: pointwise products and finite
  multiplication antidiagonals for partially well-ordered subsets of noncommutative strictly ordered
  magmas.
* `PaperLib.SkewPowerSeries.coeff_mul_of_subset`, `PaperLib.SkewPowerSeries.support_mul_subset`,
  `PaperLib.SkewPowerSeries.single_mul_single`, `PaperLib.SkewPowerSeries.C_injective`,
  `PaperLib.SkewPowerSeries.coeff_C_mul`, `PaperLib.SkewPowerSeries.coeff_mul_C`,
  `PaperLib.SkewPowerSeries.monomialOne_injective`,
  `PaperLib.SkewPowerSeries.monomialOne_mul_C`, `PaperLib.SkewPowerSeries.C_mul_monomialOne`,
  `PaperLib.SkewPowerSeries.supportCoeffs_subset_iff`: twisted convolution calculus, injectivity
  of canonical embeddings, skew commutation law, and coefficient-set identities.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 1995.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Springer-Verlag, New
  York, 1999. DOI `10.1007/978-1-4612-0525-8`.
* P. Ribenboim, *Noetherian rings of generalized power series*, Journal of Pure and Applied
  Algebra (1992). DOI `10.1016/0022-4049(92)90056-l`.
* R. Mazurek and M. Ziembowski, *On Von Neumann Regular Rings of Skew Generalized Power Series*,
  Communications in Algebra (2008). DOI `10.1080/00927870801941150`.
* G. Higman, *Ordering by Divisibility in Abstract Algebras*, Proceedings of the London
  Mathematical Society (1952). DOI `10.1112/plms/s3-2.1.326`.
* Peter Danchev, M. Zahiri, S. Zahiri, *Skew Generalized Power Series Rings With the McCoy
  Property*, arXiv:2504.19241 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped Pointwise

/-! ### Artinian and narrow subsets of preorders and partial orders -/

namespace Set

section Preorder

variable {α : Type*} [Preorder α] {s t : Set α}

/-- A subset `s` of a preordered type `α` is *artinian* if there is no strictly antitone sequence
`f : ℕ → α` whose values all lie in `s`. -/
@[expose]
def IsArtinian (s : Set α) : Prop := ∀ f : ℕ → α, StrictAnti f → ¬ ∀ n, f n ∈ s

/-- Unfolded characterization of `PaperLib.Set.IsArtinian`. -/
theorem isArtinian_def : IsArtinian s ↔ ∀ f : ℕ → α, StrictAnti f → ¬ ∀ n, f n ∈ s := Iff.rfl

/-- A subset of a preorder is artinian if and only if `<` is well-founded on it (`Set.IsWF`). -/
@[grind =]
theorem isArtinian_iff_isWF : IsArtinian s ↔ s.IsWF := _root_.Set.isWF_iff_no_descending_seq.symm

/-- The empty subset of a preorder is artinian. -/
@[simp] theorem isArtinian_empty : IsArtinian (∅ : Set α) := isArtinian_iff_isWF.2 (by simp)

/-- Every singleton subset of a preorder is artinian. -/
@[simp] theorem isArtinian_singleton (a : α) : IsArtinian ({a} : Set α) :=
  isArtinian_iff_isWF.2 (by simp)

/-- Any subset of an artinian set is artinian. -/
theorem IsArtinian.mono (ht : IsArtinian t) (hst : s ⊆ t) : IsArtinian s :=
  isArtinian_iff_isWF.2 ((isArtinian_iff_isWF.1 ht).mono hst)

/-- The union of two artinian subsets of a preorder is artinian. -/
protected theorem IsArtinian.union (hs : IsArtinian s) (ht : IsArtinian t) :
    IsArtinian (s ∪ t) :=
  isArtinian_iff_isWF.2 ((isArtinian_iff_isWF.1 hs).union (isArtinian_iff_isWF.1 ht))

/-- A subset `s` of a preordered type `α` is *narrow* if every antichain contained in `s` is
finite. -/
@[expose]
def IsNarrow (s : Set α) : Prop := ∀ ⦃t : Set α⦄, t ⊆ s → IsAntichain (· ≤ ·) t → t.Finite

/-- Unfolded characterization of `PaperLib.Set.IsNarrow`. -/
theorem isNarrow_def :
    IsNarrow s ↔ ∀ ⦃t : Set α⦄, t ⊆ s → IsAntichain (· ≤ ·) t → t.Finite := Iff.rfl

/-- Explicit-quantifier characterization of `PaperLib.Set.IsNarrow`. -/
theorem isNarrow_iff : IsNarrow s ↔ ∀ t ⊆ s, IsAntichain (· ≤ ·) t → t.Finite := Iff.rfl

/-- The empty subset of a preorder is narrow. -/
@[simp] theorem isNarrow_empty : IsNarrow (∅ : Set α) :=
  fun _ ht _ ↦ _root_.Set.finite_empty.subset ht

/-- Every singleton subset of a preorder is narrow. -/
@[simp] theorem isNarrow_singleton (a : α) : IsNarrow ({a} : Set α) :=
  fun _ ht _ ↦ (_root_.Set.finite_singleton a).subset ht

/-- Any subset of a narrow set is narrow. -/
theorem IsNarrow.mono (ht : IsNarrow t) (hst : s ⊆ t) : IsNarrow s :=
  fun _ hu hanti ↦ ht (hu.trans hst) hanti

/-- The union of two narrow subsets of a preorder is narrow. -/
protected theorem IsNarrow.union (hs : IsNarrow s) (ht : IsNarrow t) : IsNarrow (s ∪ t) := by
  intro u hus hanti
  have heq : u = u ∩ s ∪ u ∩ t := by
    rw [← _root_.Set.inter_union_distrib_left, _root_.Set.inter_eq_self_of_subset_left hus]
  exact heq ▸ (hs _root_.Set.inter_subset_right (hanti.subset _root_.Set.inter_subset_left)).union
    (ht _root_.Set.inter_subset_right (hanti.subset _root_.Set.inter_subset_left))

@[simp, grind =]
theorem isNarrow_union : IsNarrow (s ∪ t) ↔ IsNarrow s ∧ IsNarrow t :=
  ⟨fun h ↦ ⟨h.mono _root_.Set.subset_union_left, h.mono _root_.Set.subset_union_right⟩,
    fun h ↦ h.1.union h.2⟩

private lemma isNarrow_iff_subtype :
    IsNarrow s ↔ ∀ u : Set s, IsAntichain (· ≤ ·) u → u.Finite := by
  refine ⟨fun hs u hu ↦ ?_, fun hs t hts ht ↦ ?_⟩
  · have himg : IsAntichain (· ≤ ·) ((↑) '' u : Set α) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
      exact hu hx hy (fun hxy ↦ hne (congrArg Subtype.val hxy)) hle
    exact (hs (_root_.Set.image_subset_iff.2 fun x _ ↦ x.property) himg).of_finite_image
      Subtype.val_injective.injOn
  · have hpre : IsAntichain (· ≤ ·) ((↑) ⁻¹' t : Set s) :=
      fun x hx y hy hne hle ↦ ht hx hy (Subtype.coe_ne_coe.2 hne) hle
    have himg : ((↑) '' ((↑) ⁻¹' t : Set s) : Set α) = t :=
      _root_.Set.image_preimage_eq_iff.2 (by simpa [Subtype.range_coe_subtype] using hts)
    exact himg ▸ (hs _ hpre).image Subtype.val

/-- In any preordered type, a subset is partially well-ordered (`Set.IsPWO`) if and only if it is
both artinian and narrow. -/
theorem isPWO_iff_isArtinian_and_isNarrow : s.IsPWO ↔ IsArtinian s ∧ IsNarrow s := by
  have hsub : s.IsPWO ↔ WellQuasiOrderedLE s := (wellQuasiOrderedLE_def s).symm
  have hwf : WellFoundedLT s ↔ IsArtinian s := isArtinian_iff_isWF.symm
  rw [hsub, wellQuasiOrderedLE_iff, hwf, isNarrow_iff_subtype]

end Preorder

/-- In a linearly ordered type, every subset is narrow since every antichain is a subsingleton. -/
theorem isNarrow_of_linearOrder {α : Type*} [LinearOrder α] (s : Set α) : IsNarrow s :=
  fun _ _ hanti ↦ hanti.subsingleton.finite

/-- In a partially ordered type, a subset `s` is artinian and narrow if and only if every nonempty
subset `t ⊆ s` has at least one minimal element and only finitely many minimal elements. -/
theorem isArtinian_and_isNarrow_iff_minimal {α : Type*} [PartialOrder α] {s : Set α} :
    IsArtinian s ∧ IsNarrow s ↔
      ∀ t ⊆ s, t.Nonempty →
        ({x ∈ t | Minimal (· ∈ t) x}.Nonempty ∧ {x ∈ t | Minimal (· ∈ t) x}.Finite) := by
  refine ⟨?_, fun hmin ↦ ⟨isArtinian_def.2 fun f hf hmem ↦ ?_, fun t hts hanti ↦ ?_⟩⟩
  · rintro ⟨ha, hn⟩ t hts htne
    obtain ⟨m, hm⟩ :=
      _root_.Set.WellFoundedOn.exists_minimal ((isArtinian_iff_isWF.1 ha).mono hts) htne
    refine ⟨⟨m, hm.prop, hm⟩, hn (fun x hx ↦ hts hx.1) fun x hx y hy hne hle ↦ hne ?_⟩
    exact le_antisymm hle (hy.2.2 hx.1 hle)
  · obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
      (hmin (_root_.Set.range f) (_root_.Set.range_subset_iff.2 hmem)
        (_root_.Set.range_nonempty f)).1
    have hlt : f (n + 1) < f n := hf (Nat.lt_succ_self n)
    exact hlt.not_ge (hn.2 ⟨n + 1, rfl⟩ hlt.le)
  · rcases t.eq_empty_or_nonempty with rfl | htne
    · exact _root_.Set.finite_empty
    · refine (hmin t hts htne).2.subset fun x hx ↦ ⟨hx, hx, fun y hy hle ↦ ?_⟩
      by_cases hxy : y = x
      · exact hxy ▸ le_rfl
      · exact (hanti hy hx hxy hle).elim

/-! ### Arithmetic separation witnesses for artinian and narrow sets -/

/-- `(Set.univ : Set ℕ)` is artinian under the standard order on `ℕ`. -/
theorem isArtinian_univ_nat : IsArtinian (_root_.Set.univ : Set ℕ) :=
  isArtinian_iff_isWF.2 (_root_.Set.IsWF.of_wellFoundedLT _)

/-- `(Set.univ : Set ℕ)` is narrow under the standard order on `ℕ`. -/
theorem isNarrow_univ_nat : IsNarrow (_root_.Set.univ : Set ℕ) := isNarrow_of_linearOrder _

/-- `(Set.univ : Set ℕ)` is both artinian and narrow. -/
theorem isArtinian_and_isNarrow_univ_nat :
    IsArtinian (_root_.Set.univ : Set ℕ) ∧ IsNarrow (_root_.Set.univ : Set ℕ) :=
  ⟨isArtinian_univ_nat, isNarrow_univ_nat⟩

/-- `(Set.univ : Set ℤ)` is narrow under the standard linear order on `ℤ`. -/
theorem isNarrow_univ_int : IsNarrow (_root_.Set.univ : Set ℤ) := isNarrow_of_linearOrder _

/-- `(Set.univ : Set ℤ)` is not artinian, witnessed by `n ↦ -(n : ℤ)`. -/
theorem not_isArtinian_univ_int : ¬ IsArtinian (_root_.Set.univ : Set ℤ) := by
  rw [isArtinian_def]; push Not
  exact ⟨fun n : ℕ ↦ -(n : ℤ), fun m n hmn ↦ by dsimp; omega, fun _ ↦ _root_.Set.mem_univ _⟩

/-- `(Set.univ : Set ℤ)` separates narrowness from artinianness: it is narrow and not artinian. -/
theorem isNarrow_and_not_isArtinian_univ_int :
    IsNarrow (_root_.Set.univ : Set ℤ) ∧ ¬ IsArtinian (_root_.Set.univ : Set ℤ) :=
  ⟨isNarrow_univ_int, not_isArtinian_univ_int⟩

/-- The anti-diagonal `{p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)}` in `ℤ × ℤ` is well-founded (`IsWF`). -/
theorem isWF_intProdAntidiagonal : {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)}.IsWF := by
  rw [_root_.Set.isWF_iff_no_descending_seq]
  rintro f hf hmem
  obtain ⟨m, hm⟩ := hmem 0; obtain ⟨n, hn⟩ := hmem 1
  have hlt : f 1 < f 0 := hf Nat.zero_lt_one
  rw [hm, hn, Prod.lt_iff] at hlt; omega

/-- The anti-diagonal `{p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)}` in `ℤ × ℤ` is artinian. -/
theorem isArtinian_intProdAntidiagonal : IsArtinian {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)} :=
  isArtinian_iff_isWF.2 isWF_intProdAntidiagonal

/-- The anti-diagonal `{p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)}` in `ℤ × ℤ` is not narrow. -/
theorem not_isNarrow_intProdAntidiagonal : ¬ IsNarrow {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)} := by
  intro hn
  have hanti : IsAntichain (· ≤ ·) {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)} := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
    rw [Prod.mk_le_mk] at hle
    have hmn : m = n := by omega
    exact hne (by simp [hmn])
  have hfin := hn _root_.Set.Subset.rfl hanti
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℤ), -(n : ℤ))) :=
    fun m n h ↦ by injection h with h1 _; omega
  exact _root_.Set.infinite_range_of_injective hinj (hfin.subset fun _ ⟨n, hn'⟩ ↦ ⟨n, hn'.symm⟩)

/-- The anti-diagonal `{p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)}` separates artinianness from narrowness
in `ℤ × ℤ`: it is artinian and not narrow. -/
theorem isArtinian_and_not_isNarrow_intProdAntidiagonal :
    IsArtinian {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)} ∧
      ¬ IsNarrow {p : ℤ × ℤ | ∃ n : ℕ, p = (↑n, -↑n)} :=
  ⟨isArtinian_intProdAntidiagonal, not_isNarrow_intProdAntidiagonal⟩

end Set

namespace Finset

/-- A finite indexed union of subsets of a preorder is artinian if and only if each piece is
artinian. -/
theorem isArtinian_biUnion {α ι : Type*} [Preorder α] (s : Finset ι) {f : ι → Set α} :
    Set.IsArtinian (⋃ i ∈ s, f i) ↔ ∀ i ∈ s, Set.IsArtinian (f i) := by
  simp only [Set.isArtinian_iff_isWF, s.isWF_bUnion]

/-- A finite indexed union of subsets of a preorder is narrow if and only if each piece is
narrow. -/
@[simp] theorem isNarrow_biUnion {α ι : Type*} [Preorder α] (s : Finset ι) {f : ι → Set α} :
    Set.IsNarrow (⋃ i ∈ s, f i) ↔ ∀ i ∈ s, Set.IsNarrow (f i) := by
  classical
  induction s using _root_.Finset.induction with
  | empty => simp
  | insert a s _ ih => simp [Set.isNarrow_union, ih]

end Finset

/-! ### Noncommutative strictly ordered multiplication antidiagonals -/

namespace Set

/-- In any (not necessarily commutative or associative) partially ordered magma `S` with strictly
monotone left and right multiplication, the pointwise product `s * t` of partially well-ordered
subsets is partially well-ordered. -/
theorem IsPWO.mul_of_strictMono {S : Type*} [Mul S] [PartialOrder S]
    [MulLeftStrictMono S] [MulRightStrictMono S] {s t : Set S}
    (hs : s.IsPWO) (ht : t.IsPWO) : (s * t).IsPWO := by
  have := mulLeftMono_of_mulLeftStrictMono S
  have := mulRightMono_of_mulRightStrictMono S
  rw [← _root_.Set.image_mul_prod]
  exact (hs.prod ht).image_of_monotone fun _ _ h ↦ mul_le_mul' h.1 h.2

namespace MulAntidiagonal

/-- In any (not necessarily commutative or associative) partially ordered magma `S` with strictly
monotone left and right multiplication, the multiplication antidiagonal `Set.mulAntidiagonal s t a`
of partially well-ordered subsets `s, t` is finite for every `a : S`. -/
theorem finite_of_isPWO_of_strictMono {S : Type*} [Mul S] [PartialOrder S]
    [MulLeftStrictMono S] [MulRightStrictMono S] {s t : Set S}
    (hs : s.IsPWO) (ht : t.IsPWO) (a : S) : (_root_.Set.mulAntidiagonal s t a).Finite := by
  by_contra! hinf
  let e := hinf.natEmbedding _
  obtain ⟨g, hg⟩ :=
    hs.exists_monotone_subseq fun n ↦ (_root_.Set.mem_mulAntidiagonal.1 (e n).property).1
  obtain ⟨m, n, hmn, hle₂⟩ :=
    ht.exists_lt fun n ↦ (_root_.Set.mem_mulAntidiagonal.1 (e (g n)).property).2.1
  have hmul : (e (g m)).val.1 * (e (g m)).val.2 = (e (g n)).val.1 * (e (g n)).val.2 :=
    (_root_.Set.mem_mulAntidiagonal.1 (e (g m)).property).2.2.trans
      (_root_.Set.mem_mulAntidiagonal.1 (e (g n)).property).2.2.symm
  have heq := (mul_eq_mul_iff_eq_and_eq (hg hmn.le) hle₂).1 hmul
  exact hmn.ne (g.injective (e.injective (Subtype.ext (Prod.ext heq.1 heq.2))))

end MulAntidiagonal

end Set

namespace Finset

section PartialOrder

variable {S : Type*} [Mul S] [PartialOrder S] [MulLeftStrictMono S] [MulRightStrictMono S]
  {s t u : Set S}

/-- The finite multiplication antidiagonal `{(x, y) ∈ s × t | x * y = a}` as a `Finset` in a
noncommutative partially ordered magma `S` with strictly monotone left and right multiplication. -/
@[expose]
noncomputable def mulAntidiagonalStrict (hs : s.IsPWO) (ht : t.IsPWO) (a : S) : Finset (S × S) :=
  (Set.MulAntidiagonal.finite_of_isPWO_of_strictMono hs ht a).toFinset

/-- Unfolded definition of `PaperLib.Finset.mulAntidiagonalStrict`. -/
theorem mulAntidiagonalStrict_def (hs : s.IsPWO) (ht : t.IsPWO) (a : S) :
    mulAntidiagonalStrict hs ht a =
      (Set.MulAntidiagonal.finite_of_isPWO_of_strictMono hs ht a).toFinset := rfl

@[simp, grind =]
theorem mem_mulAntidiagonalStrict {hs : s.IsPWO} {ht : t.IsPWO} {a : S} {x : S × S} :
    x ∈ mulAntidiagonalStrict hs ht a ↔ x.1 ∈ s ∧ x.2 ∈ t ∧ x.1 * x.2 = a := by
  simp [mulAntidiagonalStrict_def]

/-- Monotonicity of `PaperLib.Finset.mulAntidiagonalStrict` in the left subset. -/
theorem mulAntidiagonalStrict_mono_left {hs : s.IsPWO} {ht : t.IsPWO} {hu : u.IsPWO} {a : S}
    (h : u ⊆ s) : mulAntidiagonalStrict hu ht a ⊆ mulAntidiagonalStrict hs ht a :=
  _root_.Set.Finite.toFinset_mono (_root_.Set.mulAntidiagonal_mono_left h)

/-- Monotonicity of `PaperLib.Finset.mulAntidiagonalStrict` in the right subset. -/
theorem mulAntidiagonalStrict_mono_right {hs : s.IsPWO} {ht : t.IsPWO} {hu : u.IsPWO} {a : S}
    (h : u ⊆ t) : mulAntidiagonalStrict hs hu a ⊆ mulAntidiagonalStrict hs ht a :=
  _root_.Set.Finite.toFinset_mono (_root_.Set.mulAntidiagonal_mono_right h)

/-- The set of products `a` with nonempty `PaperLib.Finset.mulAntidiagonalStrict` lies in
`s * t`. -/
theorem support_mulAntidiagonalStrict_subset_mul (hs : s.IsPWO) (ht : t.IsPWO) :
    {a : S | (mulAntidiagonalStrict hs ht a).Nonempty} ⊆ s * t := by
  rintro a ⟨⟨x, y⟩, hxy⟩
  rw [mem_mulAntidiagonalStrict] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

/-- The nonemptiness locus `{a | (mulAntidiagonalStrict hs ht a).Nonempty}` is partially
well-ordered. -/
theorem isPWO_support_mulAntidiagonalStrict (hs : s.IsPWO) (ht : t.IsPWO) :
    {a : S | (mulAntidiagonalStrict hs ht a).Nonempty}.IsPWO :=
  (Set.IsPWO.mul_of_strictMono hs ht).mono (support_mulAntidiagonalStrict_subset_mul hs ht)

end PartialOrder

/-- In a linearly ordered strictly ordered magma `S`, the multiplication antidiagonal at
`hs.min hns * ht.min hnt` is the singleton `{(hs.min hns, ht.min hnt)}`. -/
theorem mulAntidiagonalStrict_min_mul_min {S : Type*} [Mul S] [LinearOrder S]
    [MulLeftStrictMono S] [MulRightStrictMono S] {s t : Set S}
    (hs : s.IsWF) (ht : t.IsWF) (hns : s.Nonempty) (hnt : t.Nonempty) :
    mulAntidiagonalStrict hs.isPWO ht.isPWO (hs.min hns * ht.min hnt) =
      {(hs.min hns, ht.min hnt)} := by
  ext ⟨x, y⟩
  simp only [mem_mulAntidiagonalStrict, _root_.Finset.mem_singleton, Prod.ext_iff]
  refine ⟨fun ⟨hx, hy, hxy⟩ ↦ ?_, ?_⟩
  · have heq := (mul_eq_mul_iff_eq_and_eq (hs.min_le hns hx) (ht.min_le hnt hy)).1 hxy.symm
    exact ⟨heq.1.symm, heq.2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hs.min_mem hns, ht.min_mem hnt, rfl⟩

end Finset

/-! ### Skew generalized power series rings -/

/-- A *skew generalized power series* `f ∈ R[[S, ω, ≤]]` over a semiring `R`, partially ordered
monoid `S`, and twisting monoid homomorphism `ω : S →* (R →+* R)` is a coefficient map `S → R`
whose support `{s : S | coeff s ≠ 0}` is partially well-ordered in `(S, ≤)`. -/
@[ext]
structure SkewPowerSeries (R S : Type*) [Semiring R] [Monoid S] [PartialOrder S]
    (ω : S →* (R →+* R)) where
  /-- The coefficient function `S → R` of a skew generalized power series. -/
  coeff : S → R
  /-- The support `Function.support coeff` is partially well-ordered in `(S, ≤)`. -/
  isPWO_support' : (Function.support coeff).IsPWO

namespace SkewPowerSeries

section AdditiveSemiring

variable {R S : Type*} [Semiring R] [Monoid S] [PartialOrder S] {ω : S →* (R →+* R)}

/-- Two skew generalized power series are equal when their coefficient maps agree. -/
theorem coeff_injective : Function.Injective (coeff : SkewPowerSeries R S ω → S → R) :=
  fun _ _ ↦ SkewPowerSeries.ext

@[simp, grind =]
theorem coeff_inj {f g : SkewPowerSeries R S ω} : f.coeff = g.coeff ↔ f = g :=
  coeff_injective.eq_iff

/-- The support `{s : S | f.coeff s ≠ 0}` of a skew generalized power series `f`. -/
@[expose]
def support (f : SkewPowerSeries R S ω) : Set S := Function.support f.coeff

/-- Unfolded definition of `PaperLib.SkewPowerSeries.support`. -/
theorem support_def (f : SkewPowerSeries R S ω) : f.support = Function.support f.coeff := rfl

@[simp, grind =]
theorem mem_support {f : SkewPowerSeries R S ω} {s : S} : s ∈ f.support ↔ f.coeff s ≠ 0 := Iff.rfl

/-- The support of any `f : SkewPowerSeries R S ω` is partially well-ordered. -/
@[simp] theorem isPWO_support (f : SkewPowerSeries R S ω) : f.support.IsPWO := f.isPWO_support'

/-- The support of any `f : SkewPowerSeries R S ω` is well-founded under `<`. -/
@[simp] theorem isWF_support (f : SkewPowerSeries R S ω) : f.support.IsWF := f.isPWO_support.isWF

/-- The support of any `f : SkewPowerSeries R S ω` is artinian. -/
theorem isArtinian_support (f : SkewPowerSeries R S ω) : Set.IsArtinian f.support :=
  (Set.isPWO_iff_isArtinian_and_isNarrow.1 f.isPWO_support).1

/-- The support of any `f : SkewPowerSeries R S ω` is narrow. -/
@[simp] theorem isNarrow_support (f : SkewPowerSeries R S ω) : Set.IsNarrow f.support :=
  (Set.isPWO_iff_isArtinian_and_isNarrow.1 f.isPWO_support).2

/-- The zero skew generalized power series. -/
instance instZero : Zero (SkewPowerSeries R S ω) where zero := ⟨0, by simp⟩

/-- Default inhabitant `0` of `SkewPowerSeries R S ω`. -/
instance instInhabited : Inhabited (SkewPowerSeries R S ω) := ⟨0⟩

/-- When `R` is a subsingleton, `SkewPowerSeries R S ω` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (SkewPowerSeries R S ω) :=
  ⟨fun _ _ ↦ SkewPowerSeries.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩

@[simp, grind =] theorem coeff_zero (s : S) : (0 : SkewPowerSeries R S ω).coeff s = 0 := rfl

@[simp, grind =] theorem support_zero : (0 : SkewPowerSeries R S ω).support = ∅ :=
  Function.support_zero

@[simp, grind =] theorem support_eq_empty_iff {f : SkewPowerSeries R S ω} :
    f.support = ∅ ↔ f = 0 := by rw [support_def, Function.support_eq_empty_iff, ← coeff_inj]; rfl

@[simp, grind =] theorem support_nonempty_iff {f : SkewPowerSeries R S ω} :
    f.support.Nonempty ↔ f ≠ 0 := by
  rw [← _root_.Set.ne_empty_iff_nonempty, Ne, support_eq_empty_iff]

/-- Pointwise addition of skew generalized power series. -/
instance instAdd : Add (SkewPowerSeries R S ω) where
  add f g :=
    { coeff := f.coeff + g.coeff
      isPWO_support' := (f.isPWO_support'.union g.isPWO_support').mono
        (Function.support_add f.coeff g.coeff) }

@[simp, grind =] theorem coeff_add (f g : SkewPowerSeries R S ω) (s : S) :
    (f + g).coeff s = f.coeff s + g.coeff s := rfl

/-- The support of `f + g` is contained in `f.support ∪ g.support`. -/
theorem support_add_subset (f g : SkewPowerSeries R S ω) :
    (f + g).support ⊆ f.support ∪ g.support := Function.support_add f.coeff g.coeff

/-- Pointwise `ℕ`-scalar multiplication on `SkewPowerSeries R S ω`. -/
instance instSMulNat : SMul ℕ (SkewPowerSeries R S ω) where
  smul n f :=
    { coeff := n • f.coeff
      isPWO_support' := f.isPWO_support'.mono fun x ↦
        mt fun h0 : f.coeff x = 0 ↦ by rw [Pi.smul_apply, h0, nsmul_zero] }

@[simp, grind =] theorem coeff_nsmul (n : ℕ) (f : SkewPowerSeries R S ω) (s : S) :
    (n • f).coeff s = n • f.coeff s := rfl

/-- Pointwise commutative additive monoid structure on `SkewPowerSeries R S ω`. -/
instance instAddCommMonoid : AddCommMonoid (SkewPowerSeries R S ω) where
  add_assoc f g h := by ext s; exact add_assoc (f.coeff s) (g.coeff s) (h.coeff s)
  zero_add f := by ext s; exact zero_add (f.coeff s)
  add_zero f := by ext s; exact add_zero (f.coeff s)
  nsmul := (· • ·)
  nsmul_zero f := by ext s; exact zero_nsmul (f.coeff s)
  nsmul_succ n f := by ext s; exact succ_nsmul (f.coeff s) n
  add_comm f g := by ext s; exact add_comm (f.coeff s) (g.coeff s)

/-- The monomial series `single s r` with coefficient `r` at `s` and `0` elsewhere. -/
@[expose]
noncomputable def single (s : S) (r : R) : SkewPowerSeries R S ω where
  coeff t := @ite _ (t = s) (Classical.propDecidable _) r 0
  isPWO_support' := (_root_.Set.isPWO_singleton s).mono fun t ht ↦ by
    classical
    rw [_root_.Set.mem_singleton_iff]
    by_contra hts
    exact ht (ite_eq_right_iff.2 fun h ↦ (hts h).elim)

/-- Unfolded coefficient formula for `PaperLib.SkewPowerSeries.single` under decidable equality
at `s`. -/
theorem coeff_single (s : S) (r : R) (t : S) [Decidable (t = s)] :
    (single s r : SkewPowerSeries R S ω).coeff t = if t = s then r else 0 := by
  change @ite _ (t = s) (Classical.propDecidable _) r 0 = if t = s then r else 0; congr

@[simp, grind =] theorem coeff_single_same (s : S) (r : R) :
    (single s r : SkewPowerSeries R S ω).coeff s = r := by classical simp [coeff_single]

@[simp, grind =] theorem coeff_single_of_ne {s t : S} (h : t ≠ s) (r : R) :
    (single s r : SkewPowerSeries R S ω).coeff t = 0 := by classical simp [coeff_single, h]

/-- `PaperLib.SkewPowerSeries.single s` is injective for every `s : S`. -/
theorem single_injective (s : S) : Function.Injective (single s : R → SkewPowerSeries R S ω) :=
  fun r r' h ↦ by rw [← coeff_single_same (ω := ω) s r, h, coeff_single_same]

@[simp, grind =] theorem single_zero (s : S) : (single s 0 : SkewPowerSeries R S ω) = 0 := by
  ext t; classical simp [coeff_single]

@[simp, grind =] theorem single_eq_zero_iff {s : S} {r : R} :
    (single s r : SkewPowerSeries R S ω) = 0 ↔ r = 0 :=
  ⟨fun h ↦ single_injective s (h.trans (single_zero s).symm), fun h ↦ h ▸ single_zero s⟩

/-- `PaperLib.SkewPowerSeries.single s` preserves addition. -/
theorem single_add (s : S) (r r' : R) :
    (single s (r + r') : SkewPowerSeries R S ω) = single s r + single s r' := by
  ext t; classical by_cases h : t = s <;> simp [h]

/-- The support of `single s r` is contained in `{s}`. -/
theorem support_single_subset (s : S) (r : R) :
    (single s r : SkewPowerSeries R S ω).support ⊆ {s} := by
  intro t ht
  rw [_root_.Set.mem_singleton_iff]
  by_contra hts
  exact ht (coeff_single_of_ne hts r)

@[simp, grind =] theorem support_single_of_ne {s : S} {r : R} (hr : r ≠ 0) :
    (single s r : SkewPowerSeries R S ω).support = {s} :=
  _root_.Set.Subset.antisymm (support_single_subset s r)
    (_root_.Set.singleton_subset_iff.2 (by simpa using hr))

/-- Multiplicative identity `1 = single 1 1` on `SkewPowerSeries R S ω`. -/
noncomputable instance instOne : One (SkewPowerSeries R S ω) where one := single 1 1

/-- Unfolded definition of `1 : SkewPowerSeries R S ω`. -/
theorem one_def : (1 : SkewPowerSeries R S ω) = single 1 1 := rfl

/-- Coefficient formula for `1 : SkewPowerSeries R S ω`. -/
theorem coeff_one (s : S) [Decidable (s = 1)] :
    (1 : SkewPowerSeries R S ω).coeff s = if s = 1 then 1 else 0 := coeff_single 1 1 s

@[simp, grind =] theorem coeff_one_one : (1 : SkewPowerSeries R S ω).coeff 1 = 1 :=
  coeff_single_same 1 1

@[simp, grind =] theorem coeff_one_of_ne {s : S} (hs : s ≠ 1) :
    (1 : SkewPowerSeries R S ω).coeff s = 0 := coeff_single_of_ne hs 1

/-- Canonical `ℕ`-cast `n ↦ single 1 (n : R)` on `SkewPowerSeries R S ω`. -/
noncomputable instance instNatCast : NatCast (SkewPowerSeries R S ω) where
  natCast n := single 1 (n : R)

/-- Unfolded definition of `(↑n : SkewPowerSeries R S ω)`. -/
theorem natCast_def (n : ℕ) : (↑n : SkewPowerSeries R S ω) = single 1 (n : R) := rfl

/-- `AddCommMonoidWithOne` structure on `SkewPowerSeries R S ω`. -/
noncomputable instance instAddCommMonoidWithOne : AddCommMonoidWithOne (SkewPowerSeries R S ω) where
  natCast_zero := by
    change (single 1 ((0 : ℕ) : R) : SkewPowerSeries R S ω) = 0
    rw [Nat.cast_zero, single_zero]
  natCast_succ n := by
    change (single 1 ((n + 1 : ℕ) : R) : SkewPowerSeries R S ω) = single 1 (n : R) + 1
    rw [Nat.cast_succ, single_add, one_def]

/-! ### Subset series and coefficient sets -/

/-- For `X : Set R`, `subsetSeries X` (`X[[S, ω, ≤]]`) is the set of series in
`SkewPowerSeries R S ω` whose coefficients all belong to `X ∪ {0}`. -/
@[expose]
def subsetSeries (X : Set R) : Set (SkewPowerSeries R S ω) := {f | ∀ s, f.coeff s ∈ X ∪ {0}}

/-- Unfolded definition of `PaperLib.SkewPowerSeries.subsetSeries`. -/
theorem subsetSeries_def (X : Set R) :
    (subsetSeries X : Set (SkewPowerSeries R S ω)) = {f | ∀ s, f.coeff s ∈ X ∪ {0}} := rfl

@[simp, grind =] theorem mem_subsetSeries {X : Set R} {f : SkewPowerSeries R S ω} :
    f ∈ subsetSeries X ↔ ∀ s, f.coeff s ∈ X ∪ {0} := Iff.rfl

/-- For `Y : Set (SkewPowerSeries R S ω)`, `setCoeffs Y` (`C_Y`) is the set of all coefficients
attained by elements of `Y`. -/
@[expose]
def setCoeffs (Y : Set (SkewPowerSeries R S ω)) : Set R := {r | ∃ g ∈ Y, ∃ s : S, g.coeff s = r}

/-- Unfolded definition of `PaperLib.SkewPowerSeries.setCoeffs`. -/
theorem setCoeffs_def (Y : Set (SkewPowerSeries R S ω)) :
    setCoeffs Y = {r | ∃ g ∈ Y, ∃ s : S, g.coeff s = r} := rfl

@[simp, grind =] theorem mem_setCoeffs {Y : Set (SkewPowerSeries R S ω)} {r : R} :
    r ∈ setCoeffs Y ↔ ∃ g ∈ Y, ∃ s : S, g.coeff s = r := Iff.rfl

/-- For `f : SkewPowerSeries R S ω`, `supportCoeffs f` (`C_f`) is `f.coeff '' f.support`, the set
of nonzero coefficients of `f`. -/
@[expose]
def supportCoeffs (f : SkewPowerSeries R S ω) : Set R := f.coeff '' f.support

/-- Unfolded definition of `PaperLib.SkewPowerSeries.supportCoeffs`. -/
theorem supportCoeffs_def (f : SkewPowerSeries R S ω) : f.supportCoeffs = f.coeff '' f.support :=
  rfl

@[simp, grind =] theorem mem_supportCoeffs {f : SkewPowerSeries R S ω} {r : R} :
    r ∈ f.supportCoeffs ↔ ∃ s ∈ f.support, f.coeff s = r := Iff.rfl

@[simp, grind =] theorem supportCoeffs_zero : (0 : SkewPowerSeries R S ω).supportCoeffs = ∅ := by
  simp [supportCoeffs_def]

/-- Whenever `0 ∈ M`, `f.supportCoeffs ⊆ M` holds if and only if every coefficient `f.coeff s`
belongs to `M`. -/
theorem supportCoeffs_subset_iff {f : SkewPowerSeries R S ω} {M : Set R} (h0 : 0 ∈ M) :
    f.supportCoeffs ⊆ M ↔ ∀ s : S, f.coeff s ∈ M := by
  constructor
  · intro hsub s
    by_cases hs : f.coeff s = 0
    · exact hs ▸ h0
    · exact hsub ⟨s, hs, rfl⟩
  · intro hall _ hr
    rcases hr with ⟨s, _, rfl⟩
    exact hall s

end AdditiveSemiring

section AdditiveRing

variable {R S : Type*} [Ring R] [Monoid S] [PartialOrder S] {ω : S →* (R →+* R)}

/-- Pointwise negation on `SkewPowerSeries R S ω` when `R` is a ring. -/
instance instNeg : Neg (SkewPowerSeries R S ω) where
  neg f :=
    { coeff := -f.coeff
      isPWO_support' := by simpa only [Function.support_neg] using f.isPWO_support' }

/-- Pointwise subtraction on `SkewPowerSeries R S ω` when `R` is a ring. -/
instance instSub : Sub (SkewPowerSeries R S ω) where
  sub f g :=
    { coeff := f.coeff - g.coeff
      isPWO_support' := (f.isPWO_support'.union g.isPWO_support').mono
        (Function.support_sub f.coeff g.coeff) }

/-- Pointwise `ℤ`-scalar multiplication on `SkewPowerSeries R S ω` when `R` is a ring. -/
instance instSMulInt : SMul ℤ (SkewPowerSeries R S ω) where
  smul z f :=
    { coeff := z • f.coeff
      isPWO_support' := f.isPWO_support'.mono fun x ↦
        mt fun h0 : f.coeff x = 0 ↦ by rw [Pi.smul_apply, h0, zsmul_zero] }

@[simp, grind =]
theorem coeff_neg (f : SkewPowerSeries R S ω) (s : S) : (-f).coeff s = -f.coeff s := rfl

@[simp, grind =] theorem coeff_sub (f g : SkewPowerSeries R S ω) (s : S) :
    (f - g).coeff s = f.coeff s - g.coeff s := rfl

@[simp, grind =] theorem coeff_zsmul (z : ℤ) (f : SkewPowerSeries R S ω) (s : S) :
    (z • f).coeff s = z • f.coeff s := rfl

@[simp, grind =] theorem support_neg (f : SkewPowerSeries R S ω) : (-f).support = f.support :=
  Function.support_neg f.coeff

/-- Pointwise commutative additive group structure on `SkewPowerSeries R S ω` when `R` is a ring. -/
instance instAddCommGroup : AddCommGroup (SkewPowerSeries R S ω) where
  zsmul := (· • ·)
  zsmul_zero' f := by ext s; exact zero_zsmul (f.coeff s)
  zsmul_succ' n f := by ext s; exact SubNegMonoid.zsmul_succ' n (f.coeff s)
  zsmul_neg' n f := by ext s; exact SubNegMonoid.zsmul_neg' n (f.coeff s)
  sub_eq_add_neg f g := by ext s; exact sub_eq_add_neg (f.coeff s) (g.coeff s)
  neg_add_cancel f := by ext s; exact neg_add_cancel (f.coeff s)

/-- `PaperLib.SkewPowerSeries.single s` commutes with negation when `R` is a ring. -/
@[simp, grind =] theorem single_neg (s : S) (r : R) :
    (single s (-r) : SkewPowerSeries R S ω) = -single s r := by
  ext t; classical by_cases h : t = s <;> simp [h]

/-- Canonical `ℤ`-cast `z ↦ single 1 (z : R)` on `SkewPowerSeries R S ω` when `R` is a ring. -/
noncomputable instance instIntCast : IntCast (SkewPowerSeries R S ω) where
  intCast z := single 1 (z : R)

/-- Unfolded definition of `(↑z : SkewPowerSeries R S ω)`. -/
theorem intCast_def (z : ℤ) : (↑z : SkewPowerSeries R S ω) = single 1 (z : R) := rfl

/-- `AddCommGroupWithOne` structure on `SkewPowerSeries R S ω` when `R` is a ring. -/
noncomputable instance instAddCommGroupWithOne : AddCommGroupWithOne (SkewPowerSeries R S ω) where
  intCast_ofNat n := by
    change (single 1 ((Int.ofNat n : ℤ) : R) : SkewPowerSeries R S ω) = single 1 (n : R)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  intCast_negSucc n := by
    change (single 1 ((Int.negSucc n : ℤ) : R) : SkewPowerSeries R S ω) =
      -single 1 ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, single_neg]

end AdditiveRing

/-! ### Twisted convolution, semiring and ring structures, and canonical embeddings -/

section ConvolutionSemiring

variable {R S : Type*} [Semiring R] [Monoid S] [PartialOrder S]
  [MulLeftStrictMono S] [MulRightStrictMono S] {ω : S →* (R →+* R)}

/-- The finite multiplication antidiagonal of the supports of `f` and `g` over `s : S`. -/
@[expose]
noncomputable def mulAntidiagonal (f g : SkewPowerSeries R S ω) (s : S) : Finset (S × S) :=
  Finset.mulAntidiagonalStrict f.isPWO_support g.isPWO_support s

/-- Unfolded definition of `PaperLib.SkewPowerSeries.mulAntidiagonal`. -/
theorem mulAntidiagonal_def (f g : SkewPowerSeries R S ω) (s : S) :
    f.mulAntidiagonal g s = Finset.mulAntidiagonalStrict f.isPWO_support g.isPWO_support s := rfl

@[simp, grind =] theorem mem_mulAntidiagonal {f g : SkewPowerSeries R S ω} {s : S} {x : S × S} :
    x ∈ f.mulAntidiagonal g s ↔ x.1 ∈ f.support ∧ x.2 ∈ g.support ∧ x.1 * x.2 = s := by
  simp [mulAntidiagonal_def]

/-- Twisted convolution multiplication on `SkewPowerSeries R S ω`. -/
noncomputable instance instMul : Mul (SkewPowerSeries R S ω) where
  mul f g :=
    { coeff s := ∑ uv ∈ f.mulAntidiagonal g s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2)
      isPWO_support' := by
        refine (Finset.isPWO_support_mulAntidiagonalStrict
          f.isPWO_support g.isPWO_support).mono fun s hs ↦ ?_
        rw [Function.mem_support] at hs
        rw [_root_.Set.mem_ofPred_eq, ← _root_.Finset.ne_empty_iff_nonempty]
        rintro hempty
        rw [mulAntidiagonal_def, hempty, _root_.Finset.sum_empty] at hs
        exact hs rfl }

/-- Coefficient formula for the twisted convolution product `f * g`. -/
theorem coeff_mul (f g : SkewPowerSeries R S ω) (s : S) :
    (f * g).coeff s = ∑ uv ∈ f.mulAntidiagonal g s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2) := rfl

/-- The support of `f * g` is contained in the pointwise product `f.support * g.support`. -/
theorem support_mul_subset (f g : SkewPowerSeries R S ω) :
    (f * g).support ⊆ f.support * g.support := by
  refine _root_.Set.Subset.trans ?_
    (Finset.support_mulAntidiagonalStrict_subset_mul f.isPWO_support g.isPWO_support)
  intro s hs
  rw [mem_support, coeff_mul] at hs
  rw [_root_.Set.mem_ofPred_eq, ← _root_.Finset.ne_empty_iff_nonempty]
  rintro hempty
  rw [← mulAntidiagonal_def] at hempty
  exact hs (by simp [hempty])

/-- Expanding `(f * g).coeff s` over `PaperLib.Finset.mulAntidiagonalStrict hU hV s` for any
partially well-ordered supersets `f.support ⊆ U` and `g.support ⊆ V`. -/
theorem coeff_mul_of_subset {f g : SkewPowerSeries R S ω} {U V : Set S}
    (hU : U.IsPWO) (hV : V.IsPWO) (hfU : f.support ⊆ U) (hgV : g.support ⊆ V) (s : S) :
    (f * g).coeff s =
      ∑ uv ∈ Finset.mulAntidiagonalStrict hU hV s, f.coeff uv.1 * ω uv.1 (g.coeff uv.2) := by
  rw [coeff_mul, mulAntidiagonal_def]
  refine _root_.Finset.sum_subset
    (_root_.Finset.Subset.trans (Finset.mulAntidiagonalStrict_mono_left hfU)
      (Finset.mulAntidiagonalStrict_mono_right hgV)) fun uv huv hnot ↦ ?_
  rw [Finset.mem_mulAntidiagonalStrict] at huv hnot
  by_cases hfu : f.coeff uv.1 = 0
  · simp [hfu]
  · have hgv : g.coeff uv.2 = 0 := by by_contra hgv'; exact hnot ⟨hfu, hgv', huv.2.2⟩
    simp [hgv]

/-- Twisted multiplication of monomials:
`single s r * single t r' = single (s * t) (r * ω s r')`. -/
@[simp, grind =] theorem single_mul_single (s t : S) (r r' : R) :
    (single s r : SkewPowerSeries R S ω) * single t r' = single (s * t) (r * ω s r') := by
  ext a
  rw [coeff_mul_of_subset (_root_.Set.isPWO_singleton s) (_root_.Set.isPWO_singleton t)
    (support_single_subset s r) (support_single_subset t r') a]
  classical
  by_cases ha : a = s * t
  · subst ha
    have hset :
        Finset.mulAntidiagonalStrict
          (_root_.Set.isPWO_singleton s) (_root_.Set.isPWO_singleton t) (s * t) = {(s, t)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
        _root_.Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, by rw [hu, hv]⟩⟩
    rw [hset, _root_.Finset.sum_singleton, coeff_single_same, coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne ha]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
      _root_.Set.mem_singleton_iff] at huv
    rcases huv with ⟨rfl, rfl, hmul⟩
    exact (ha hmul.symm).elim

private lemma coeff_single_one_mul (r : R) (f : SkewPowerSeries R S ω) (s : S) :
    ((single 1 r : SkewPowerSeries R S ω) * f).coeff s = r * f.coeff s := by
  rw [coeff_mul_of_subset (_root_.Set.isPWO_singleton 1) f.isPWO_support
    (support_single_subset 1 r) _root_.Set.Subset.rfl s]
  by_cases hfs : f.coeff s = 0
  · rw [hfs, mul_zero]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff, mem_support] at huv
    rcases huv with ⟨rfl, hvf, hmul⟩
    rw [one_mul] at hmul; exact (hvf (hmul ▸ hfs)).elim
  · have hset :
        Finset.mulAntidiagonalStrict
          (_root_.Set.isPWO_singleton (1 : S)) f.isPWO_support s = {(1, s)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff, mem_support,
        _root_.Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨hu, _, hmul⟩ ↦ ⟨hu, by simpa [hu] using hmul⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hfs, one_mul _⟩⟩
    rw [hset, _root_.Finset.sum_singleton, coeff_single_same, map_one, RingHom.coe_one, id_eq]

private lemma coeff_mul_single_one (f : SkewPowerSeries R S ω) (r : R) (s : S) :
    (f * (single 1 r : SkewPowerSeries R S ω)).coeff s = f.coeff s * ω s r := by
  rw [coeff_mul_of_subset f.isPWO_support (_root_.Set.isPWO_singleton 1)
    _root_.Set.Subset.rfl (support_single_subset 1 r) s]
  by_cases hfs : f.coeff s = 0
  · rw [hfs, zero_mul]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff, mem_support] at huv
    rcases huv with ⟨huf, rfl, hmul⟩
    rw [mul_one] at hmul; exact (huf (hmul ▸ hfs)).elim
  · have hset :
        Finset.mulAntidiagonalStrict
          f.isPWO_support (_root_.Set.isPWO_singleton (1 : S)) s = {(s, 1)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff, mem_support,
        _root_.Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨_, hv, hmul⟩ ↦ ⟨by simpa [hv] using hmul, hv⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨hfs, rfl, mul_one _⟩⟩
    rw [hset, _root_.Finset.sum_singleton, coeff_single_same]

private theorem left_distrib' (f g h : SkewPowerSeries R S ω) : f * (g + h) = f * g + f * h := by
  ext s
  have hGH := g.isPWO_support.union h.isPWO_support
  rw [coeff_mul_of_subset f.isPWO_support hGH _root_.Set.Subset.rfl (support_add_subset g h) s,
    coeff_add,
    coeff_mul_of_subset f.isPWO_support hGH _root_.Set.Subset.rfl _root_.Set.subset_union_left s,
    coeff_mul_of_subset f.isPWO_support hGH _root_.Set.Subset.rfl _root_.Set.subset_union_right s,
    ← _root_.Finset.sum_add_distrib]
  refine _root_.Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [coeff_add, map_add, mul_add]

private theorem right_distrib' (f g h : SkewPowerSeries R S ω) : (f + g) * h = f * h + g * h := by
  ext s
  have hFG := f.isPWO_support.union g.isPWO_support
  rw [coeff_mul_of_subset hFG h.isPWO_support (support_add_subset f g) _root_.Set.Subset.rfl s,
    coeff_add,
    coeff_mul_of_subset hFG h.isPWO_support _root_.Set.subset_union_left _root_.Set.Subset.rfl s,
    coeff_mul_of_subset hFG h.isPWO_support _root_.Set.subset_union_right _root_.Set.Subset.rfl s,
    ← _root_.Finset.sum_add_distrib]
  refine _root_.Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [coeff_add, add_mul]

private theorem zero_mul' (f : SkewPowerSeries R S ω) : 0 * f = 0 := by
  ext s
  rw [coeff_zero,
    coeff_mul_of_subset _root_.Set.isPWO_empty f.isPWO_support (by simp) _root_.Set.Subset.rfl s]
  exact _root_.Finset.sum_eq_zero fun _ _ ↦ by simp

private theorem mul_zero' (f : SkewPowerSeries R S ω) : f * 0 = 0 := by
  ext s
  rw [coeff_zero,
    coeff_mul_of_subset f.isPWO_support _root_.Set.isPWO_empty _root_.Set.Subset.rfl (by simp) s]
  exact _root_.Finset.sum_eq_zero fun _ _ ↦ by simp

private theorem mul_assoc' (f g h : SkewPowerSeries R S ω) : f * g * h = f * (g * h) := by
  ext s
  have hUV : (f.support * g.support).IsPWO :=
    Set.IsPWO.mul_of_strictMono f.isPWO_support g.isPWO_support
  have hVW : (g.support * h.support).IsPWO :=
    Set.IsPWO.mul_of_strictMono g.isPWO_support h.isPWO_support
  rw [coeff_mul_of_subset hUV h.isPWO_support (support_mul_subset f g) _root_.Set.Subset.rfl s,
    coeff_mul_of_subset f.isPWO_support hVW _root_.Set.Subset.rfl (support_mul_subset g h) s]
  simp only [coeff_mul, _root_.Finset.sum_mul, map_sum, _root_.Finset.mul_sum,
    _root_.Finset.sum_sigma']
  refine _root_.Finset.sum_nbij'
    (fun ⟨⟨_p, w⟩, ⟨u, v⟩⟩ ↦ ⟨(u, v * w), (v, w)⟩)
    (fun ⟨⟨u, _q⟩, ⟨v, w⟩⟩ ↦ ⟨(u * v, w), (u, v)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [_root_.Finset.mem_sigma, Finset.mem_mulAntidiagonalStrict,
      mem_mulAntidiagonal] at hpuv ⊢
    rcases hpuv with ⟨⟨_, hw, hpw⟩, ⟨hu, hv, huv⟩⟩
    exact ⟨⟨hu, ⟨v, hv, w, hw, rfl⟩, by rw [← mul_assoc, huv, hpw]⟩, ⟨hv, hw, trivial⟩⟩
  · rintro ⟨⟨u, q⟩, ⟨v, w⟩⟩ huqw
    simp only [_root_.Finset.mem_sigma, Finset.mem_mulAntidiagonalStrict,
      mem_mulAntidiagonal] at huqw ⊢
    rcases huqw with ⟨⟨hu, _, huq⟩, ⟨hv, hw, hvw⟩⟩
    exact ⟨⟨⟨u, hu, v, hv, rfl⟩, hw, by rw [mul_assoc, hvw, huq]⟩, ⟨hu, hv, trivial⟩⟩
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [_root_.Finset.mem_sigma, Finset.mem_mulAntidiagonalStrict,
      mem_mulAntidiagonal] at hpuv
    rcases hpuv with ⟨_, _, _, huv⟩; simp [huv]
  · rintro ⟨⟨u, q⟩, ⟨v, w⟩⟩ huqw
    simp only [_root_.Finset.mem_sigma, Finset.mem_mulAntidiagonalStrict,
      mem_mulAntidiagonal] at huqw
    rcases huqw with ⟨_, _, _, hvw⟩; simp [hvw]
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [_root_.Finset.mem_sigma, Finset.mem_mulAntidiagonalStrict,
      mem_mulAntidiagonal] at hpuv
    rcases hpuv with ⟨_, _, _, huv⟩
    subst huv
    rw [map_mul, RingHom.coe_mul, Function.comp_apply, mul_assoc, ← map_mul]

private theorem one_mul' (f : SkewPowerSeries R S ω) : 1 * f = f := by
  ext s; rw [one_def, coeff_single_one_mul, one_mul]

private theorem mul_one' (f : SkewPowerSeries R S ω) : f * 1 = f := by
  ext s; rw [one_def, coeff_mul_single_one, map_one, mul_one]

/-- Distributivity of twisted convolution over pointwise addition on `SkewPowerSeries R S ω`. -/
noncomputable instance instDistrib : Distrib (SkewPowerSeries R S ω) where
  left_distrib := private left_distrib'
  right_distrib := private right_distrib'

/-- Non-unital non-associative semiring structure on `SkewPowerSeries R S ω`. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (SkewPowerSeries R S ω) where
  zero_mul := private zero_mul'
  mul_zero := private mul_zero'

/-- Associative non-unital semiring structure on `SkewPowerSeries R S ω`. -/
noncomputable instance instNonUnitalSemiring : NonUnitalSemiring (SkewPowerSeries R S ω) where
  mul_assoc := private mul_assoc'

/-- Unital non-associative semiring structure on `SkewPowerSeries R S ω`. -/
noncomputable instance instNonAssocSemiring : NonAssocSemiring (SkewPowerSeries R S ω) where
  one_mul := private one_mul'
  mul_one := private mul_one'

/-- Associative unital semiring structure on `SkewPowerSeries R S ω` under twisted convolution. -/
noncomputable instance instSemiring : Semiring (SkewPowerSeries R S ω) where

/-- The canonical constant-series semiring homomorphism `C : R →+* SkewPowerSeries R S ω` sending
`r ↦ single 1 r`. -/
@[expose]
noncomputable def C : R →+* SkewPowerSeries R S ω where
  toFun := single 1
  map_one' := rfl
  map_mul' r r' := by simp
  map_zero' := single_zero 1
  map_add' r r' := single_add 1 r r'

/-- Evaluation of `PaperLib.SkewPowerSeries.C` as `single 1 r`. -/
theorem C_apply (r : R) : (C r : SkewPowerSeries R S ω) = single 1 r := rfl

/-- Coefficient formula for `C r : SkewPowerSeries R S ω`. -/
theorem coeff_C (r : R) (s : S) [Decidable (s = 1)] :
    (C r : SkewPowerSeries R S ω).coeff s = if s = 1 then r else 0 := by
  rw [C_apply, coeff_single]

@[simp, grind =] theorem coeff_C_one (r : R) : (C r : SkewPowerSeries R S ω).coeff 1 = r := by
  rw [C_apply, coeff_single_same]

@[simp, grind =] theorem coeff_C_of_ne (r : R) {s : S} (hs : s ≠ 1) :
    (C r : SkewPowerSeries R S ω).coeff s = 0 := by
  rw [C_apply, coeff_single_of_ne hs]

/-- The constant embedding `C : R →+* SkewPowerSeries R S ω` is injective. -/
theorem C_injective : Function.Injective (C : R →+* SkewPowerSeries R S ω) :=
  fun _ _ h ↦ single_injective (ω := ω) 1 (by simpa only [C_apply] using h)

/-- When `R` is nontrivial, `SkewPowerSeries R S ω` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (SkewPowerSeries R S ω) :=
  ⟨⟨C 0, C 1, fun h ↦ zero_ne_one (C_injective h)⟩⟩

@[simp, grind =] theorem coeff_C_mul (r : R) (f : SkewPowerSeries R S ω) (s : S) :
    (C r * f).coeff s = r * f.coeff s := coeff_single_one_mul r f s

@[simp, grind =] theorem coeff_mul_C (f : SkewPowerSeries R S ω) (r : R) (s : S) :
    (f * C r).coeff s = f.coeff s * ω s r := coeff_mul_single_one f r s

/-- The canonical monoid homomorphism `monomialOne : S →* SkewPowerSeries R S ω` sending
`s ↦ single s 1`. -/
@[expose]
noncomputable def monomialOne : S →* SkewPowerSeries R S ω where
  toFun s := single s 1
  map_one' := rfl
  map_mul' s t := by simp

/-- Evaluation of `PaperLib.SkewPowerSeries.monomialOne` as `single s 1`. -/
theorem monomialOne_apply (s : S) : (monomialOne s : SkewPowerSeries R S ω) = single s 1 := rfl

/-- Coefficient formula for `monomialOne s : SkewPowerSeries R S ω`. -/
theorem coeff_monomialOne (s t : S) [Decidable (t = s)] :
    (monomialOne s : SkewPowerSeries R S ω).coeff t = if t = s then 1 else 0 := by
  rw [monomialOne_apply, coeff_single]

@[simp, grind =] theorem coeff_monomialOne_same (s : S) :
    (monomialOne s : SkewPowerSeries R S ω).coeff s = 1 := by
  rw [monomialOne_apply, coeff_single_same]

@[simp, grind =] theorem coeff_monomialOne_of_ne {s t : S} (h : t ≠ s) :
    (monomialOne s : SkewPowerSeries R S ω).coeff t = 0 := by
  rw [monomialOne_apply, coeff_single_of_ne h]

/-- When `R` is nontrivial, the monoid embedding `monomialOne : S →* SkewPowerSeries R S ω` is
injective. -/
theorem monomialOne_injective [Nontrivial R] :
    Function.Injective (monomialOne : S →* SkewPowerSeries R S ω) := by
  intro s t hst; by_contra hne
  have h1 : (1 : R) = 0 := by
    have h := congrArg (fun f : SkewPowerSeries R S ω ↦ f.coeff s) hst
    rwa [coeff_monomialOne_same, coeff_monomialOne_of_ne hne] at h
  exact one_ne_zero h1

/-- Monomial factorization `C r * monomialOne s = single s r`. -/
@[simp, grind =] theorem C_mul_monomialOne (r : R) (s : S) :
    (C r : SkewPowerSeries R S ω) * monomialOne s = single s r := by
  rw [C_apply, monomialOne_apply, single_mul_single, one_mul, map_one, mul_one]

/-- The fundamental skew commutation law `monomialOne s * C r = C (ω s r) * monomialOne s`. -/
theorem monomialOne_mul_C (s : S) (r : R) :
    (monomialOne s : SkewPowerSeries R S ω) * C r = C (ω s r) * monomialOne s := by
  rw [C_mul_monomialOne, monomialOne_apply, C_apply, single_mul_single, mul_one, one_mul]

end ConvolutionSemiring

section ConvolutionRing

variable {R S : Type*} [Ring R] [Monoid S] [PartialOrder S]
  [MulLeftStrictMono S] [MulRightStrictMono S] {ω : S →* (R →+* R)}

/-- Associative unital ring structure on `SkewPowerSeries R S ω` when `R` is a ring. -/
noncomputable instance instRing : Ring (SkewPowerSeries R S ω) where

end ConvolutionRing

end SkewPowerSeries

end PaperLib
