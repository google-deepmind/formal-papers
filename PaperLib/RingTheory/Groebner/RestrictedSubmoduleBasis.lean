module

public import PaperLib.RingTheory.Groebner.ComputableElimination
public import PaperLib.RingTheory.Groebner.SubmoduleElimination
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent
public import Mathlib.Computability.Partrec

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Computability.Primrec.List
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.MvPolynomial.Groebner.Elimination
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Computable Bases for Coordinate-Restricted Polynomial Submodules

Bridges lexicographic block elimination on `Fin (m₁ + m₂)`, submodule elimination via degree-1
linearization, field base change of Gröbner bases, and computable rational Gröbner basis completion
to compute a finite basis (in monomial-list representation) for the coordinate-restricted submodule
`MvPolynomial.restrictedSubmodule` over `ℚ` and over any field extension `φ : ℚ →+* K` (in
particular `ℝ`).

All results use standard Lean axioms only.

## Main declarations

* `MonomialOrder.lex_finAdd_le_iff`: block-lexicographic characterization of `MonomialOrder.lex`
  on `Fin (m₁ + m₂)`.
* `MonomialOrder.mapDomain_finNatAdd_lex_le_iff`,
  `MonomialOrder.coe_support_subset_range_finNatAdd_of_lex_le`,
  `MonomialOrder.IsGroebnerBasis.comap_rename_finNatAdd`,
  `MonomialOrder.IsGroebnerBasis.comap_rename_finNatAdd_eq_span`:
  lexicographic elimination theorem for `Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂)`.
* `MvPolynomial.elimIndices`, `MvPolynomial.keptIndices`, `MvPolynomial.maskEquiv`:
  canonical coordinate partition `Fin n ≃ Fin m₁ ⊕ Fin m₂` induced by a Boolean mask.
* `MvPolynomial.computeRestrictedBasisLists`,
  `MvPolynomial.computable_computeRestrictedBasisLists`:
  total computable function producing monomial-list generators for the coordinate-restricted
  submodule.
* `MvPolynomial.span_map_computeRestrictedBasisLists_eq_restrictedSubmodule`,
  `MvPolynomial.span_computeRestrictedBasisLists_eq_restrictedSubmodule`,
  `MvPolynomial.span_real_computeRestrictedBasisLists_eq_restrictedSubmodule`:
  correctness of the computed basis over any field `K` receiving `ℚ` (in particular `ℚ` and `ℝ`).

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open BigOperators

private lemma finsupp_mapDomain_apply_of_inj {α β M : Type*} [AddCommMonoid M] {f : α → β}
    (hf : Function.Injective f) (c : α →₀ M) (a : α) : (c.mapDomain f) (f a) = c a := by
  simpa using congrArg (· a) (Finsupp.comapDomain_mapDomain (f := f) hf c)

/-! ### 1. Lexicographic Block Elimination on `Fin (m₁ + m₂)` -/

namespace MonomialOrder

section FinLexElimination

open Finsupp

private lemma lex_finAdd_lt_iff {m₁ m₂ : ℕ} {c d : Fin (m₁ + m₂) →₀ ℕ} :
    c ≺[MonomialOrder.lex] d ↔
      c.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ≺[MonomialOrder.lex]
          d.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ∨
        c.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn =
            d.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ∧
          c.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn ≺[MonomialOrder.lex]
            d.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff,
    MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨x, hlt_eq, hlt⟩
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective x
    · refine Or.inl ⟨i, fun i' hi' ↦ ?_, ?_⟩
      · have hcast : Fin.castAdd m₂ i' < Fin.castAdd m₂ i := by
          change i'.val < i.val; exact hi'
        simpa only [ofLex_toLex, comapDomain_apply] using hlt_eq (Fin.castAdd m₂ i') hcast
      · simpa only [ofLex_toLex, comapDomain_apply, finSumFinEquiv_apply_left] using hlt
    · refine Or.inr ⟨?_, ⟨j, fun j' hj' ↦ ?_, ?_⟩⟩
      · ext i
        have hi : Fin.castAdd m₂ i < Fin.natAdd m₁ j := by
          change i.val < m₁ + j.val; omega
        simpa only [ofLex_toLex, comapDomain_apply] using hlt_eq (Fin.castAdd m₂ i) hi
      · have hnat : Fin.natAdd m₁ j' < Fin.natAdd m₁ j := by
          change m₁ + j'.val < m₁ + j.val; have : j'.val < j.val := hj'; omega
        simpa only [ofLex_toLex, comapDomain_apply] using hlt_eq (Fin.natAdd m₁ j') hnat
      · simpa only [ofLex_toLex, comapDomain_apply, finSumFinEquiv_apply_right] using hlt
  · rintro (⟨i, hi_eq, hi_lt⟩ | ⟨hcast_eq, ⟨j, hj_eq, hj_lt⟩⟩)
    · refine ⟨Fin.castAdd m₂ i, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective y
        · have hi' : i' < i := by
            change i'.val < i.val
            have hy' : i'.val < i.val := hy
            exact hy'
          simpa only [ofLex_toLex, comapDomain_apply, finSumFinEquiv_apply_left] using hi_eq i' hi'
        · exfalso
          have hy' : m₁ + j'.val < i.val := hy
          omega
      · simpa only [ofLex_toLex, comapDomain_apply] using hi_lt
    · refine ⟨Fin.natAdd m₁ j, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨i' | j', rfl⟩ := finSumFinEquiv.surjective y
        · simpa only [ofLex_toLex, comapDomain_apply, finSumFinEquiv_apply_left] using
            congrArg (· i') hcast_eq
        · have hj' : j' < j := by
            change j'.val < j.val
            have hy' : m₁ + j'.val < m₁ + j.val := hy
            omega
          simpa only [ofLex_toLex, comapDomain_apply, finSumFinEquiv_apply_right] using hj_eq j' hj'
      · simpa only [ofLex_toLex, comapDomain_apply] using hj_lt

/-- Block-lexicographic characterization of `MonomialOrder.lex` on `Fin (m₁ + m₂)`: compare the
first `m₁` coordinates lexicographically, breaking ties by the last `m₂` coordinates. -/
theorem lex_finAdd_le_iff {m₁ m₂ : ℕ} {c d : Fin (m₁ + m₂) →₀ ℕ} :
    c ≼[MonomialOrder.lex] d ↔
      c.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ≺[MonomialOrder.lex]
          d.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ∨
        c.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn =
            d.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn ∧
          c.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn ≼[MonomialOrder.lex]
            d.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn := by
  rw [← not_lt, lex_finAdd_lt_iff]
  set c₁ := c.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn
  set d₁ := d.comapDomain (Fin.castAdd m₂) (Fin.castAdd_injective m₁ m₂).injOn
  set c₂ := c.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn
  set d₂ := d.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn
  rcases lt_trichotomy (MonomialOrder.lex.toSyn c₁) (MonomialOrder.lex.toSyn d₁) with
    hlt | heq | hgt
  · constructor
    · intro _; exact Or.inl hlt
    · rintro _ (hgt | ⟨heq, _⟩)
      · exact not_lt_of_gt hlt hgt
      · rw [heq] at hlt; exact lt_irrefl _ hlt
  · have h1 : c₁ = d₁ := MonomialOrder.lex.toSyn.injective heq
    rw [h1]
    simp [not_lt]
  · constructor
    · intro h; exact absurd (Or.inl hgt) h
    · rintro (hlt | ⟨heq, _⟩)
      · exact absurd hlt (not_lt_of_gt hgt)
      · rw [heq] at hgt; exact absurd hgt (lt_irrefl _)

private lemma isUpperSet_range_finNatAdd (m₁ m₂ : ℕ) :
    IsUpperSet (Set.range (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂))) := by
  rintro x y hxy ⟨j, rfl⟩
  have hle : m₁ + j.val ≤ y.val := hxy
  refine ⟨⟨y.val - m₁, by omega⟩, Fin.ext ?_⟩
  dsimp only [Fin.val_natAdd]
  omega

/-- Restricting `MonomialOrder.lex` on `Fin (m₁ + m₂)` along `Fin.natAdd m₁` recovers
`MonomialOrder.lex` on `Fin m₂`. -/
theorem mapDomain_finNatAdd_lex_le_iff {m₁ m₂ : ℕ} {a b : Fin m₂ →₀ ℕ} :
    a.mapDomain (Fin.natAdd m₁) ≼[MonomialOrder.lex] b.mapDomain (Fin.natAdd m₁) ↔
      a ≼[MonomialOrder.lex] b :=
  MonomialOrder.lex_le_iff.trans <|
    (Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff
      (f := Fin.natAdd m₁) fun _ _ h ↦ Nat.add_lt_add_left h m₁).trans
      MonomialOrder.lex_le_iff.symm

/-- Downward support-containment for `MonomialOrder.lex` on `Fin (m₁ + m₂)`: any exponent below an
exponent supported in `Set.range (Fin.natAdd m₁)` is itself supported in
`Set.range (Fin.natAdd m₁)`. -/
theorem coe_support_subset_range_finNatAdd_of_lex_le {m₁ m₂ : ℕ} {a b : Fin (m₁ + m₂) →₀ ℕ}
    (hab : a ≼[MonomialOrder.lex] b)
    (hb : (b.support : Set (Fin (m₁ + m₂))) ⊆ Set.range (Fin.natAdd m₁)) :
    (a.support : Set (Fin (m₁ + m₂))) ⊆ Set.range (Fin.natAdd m₁) :=
  MonomialOrder.coe_support_subset_of_lex_le (isUpperSet_range_finNatAdd m₁ m₂) hab hb

/-- Lexicographic elimination theorem on `Fin (m₁ + m₂)`: intersecting a `MonomialOrder.lex`-Gröbner
basis `G` of `I` with `rename (Fin.natAdd m₁)` yields a `MonomialOrder.lex`-Gröbner basis of
`I.comap (rename (Fin.natAdd m₁))`. -/
theorem IsGroebnerBasis.comap_rename_finNatAdd {R : Type*} [CommSemiring R] {m₁ m₂ : ℕ}
    {G : Set (MvPolynomial (Fin (m₁ + m₂)) R)} {I : Ideal (MvPolynomial (Fin (m₁ + m₂)) R)}
    (h : MonomialOrder.lex.IsGroebnerBasis G I) :
    MonomialOrder.lex.IsGroebnerBasis (MvPolynomial.rename (Fin.natAdd m₁) ⁻¹' G)
      (I.comap (MvPolynomial.rename (R := R) (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂)))) :=
  h.comap_rename_lex (fun _ _ hlt ↦ Nat.add_lt_add_left hlt m₁) (isUpperSet_range_finNatAdd m₁ m₂)

/-- Over any commutative ring, the elements of a `MonomialOrder.lex`-Gröbner basis `G` of `I`
involving only variables `Fin.natAdd m₁` generate `I.comap (rename (Fin.natAdd m₁))`. -/
theorem IsGroebnerBasis.comap_rename_finNatAdd_eq_span {R : Type*} [CommRing R] {m₁ m₂ : ℕ}
    {G : Set (MvPolynomial (Fin (m₁ + m₂)) R)} {I : Ideal (MvPolynomial (Fin (m₁ + m₂)) R)}
    (h : MonomialOrder.lex.IsGroebnerBasis G I) :
    I.comap (MvPolynomial.rename (R := R) (Fin.natAdd m₁ : Fin m₂ → Fin (m₁ + m₂))) =
      Ideal.span (MvPolynomial.rename (Fin.natAdd m₁) ⁻¹' G) :=
  h.comap_rename_finNatAdd.ideal_eq_span

end FinLexElimination

end MonomialOrder

/-! ### 2. Mask Coordinate Partitions and Computable Restricted Submodule Bases -/

namespace MvPolynomial

section MaskPartition

/-- Indices in `0, ..., n - 1` eliminated by `mask` (where `mask.getD i false = false`). -/
def elimIndices (n : ℕ) (mask : List Bool) : List ℕ :=
  (List.range n).filter fun i ↦ !mask.getD i false

theorem elimIndices_def (n : ℕ) (mask : List Bool) :
    elimIndices n mask = (List.range n).filter fun i ↦ !mask.getD i false := by
  rfl

/-- Indices in `0, ..., n - 1` kept by `mask` (where `mask.getD i false = true`). -/
def keptIndices (n : ℕ) (mask : List Bool) : List ℕ :=
  (List.range n).filter fun i ↦ mask.getD i false

theorem keptIndices_def (n : ℕ) (mask : List Bool) :
    keptIndices n mask = (List.range n).filter fun i ↦ mask.getD i false := by
  rfl

private lemma length_filter_add_length_filter_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter fun x ↦ !p x).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

/-- The eliminated and kept index counts sum to `n`. -/
theorem length_elimIndices_add_length_keptIndices (n : ℕ) (mask : List Bool) :
    (elimIndices n mask).length + (keptIndices n mask).length = n := by
  simpa only [elimIndices_def, keptIndices_def, List.length_range] using
    length_filter_add_length_filter_not (List.range n) (fun i ↦ mask.getD i false)

private lemma mem_elimIndices_iff {n i : ℕ} {mask : List Bool} :
    i ∈ elimIndices n mask ↔ i < n ∧ mask.getD i false = false := by
  simp [elimIndices_def]

private lemma mem_keptIndices_iff {n i : ℕ} {mask : List Bool} :
    i ∈ keptIndices n mask ↔ i < n ∧ mask.getD i false = true := by
  simp [keptIndices_def]

private lemma nodup_elimIndices (n : ℕ) (mask : List Bool) : (elimIndices n mask).Nodup :=
  List.Nodup.filter _ List.nodup_range

private lemma nodup_keptIndices (n : ℕ) (mask : List Bool) : (keptIndices n mask).Nodup :=
  List.Nodup.filter _ List.nodup_range

private def maskEquivInv (n : ℕ) (mask : List Bool) :
    Fin (elimIndices n mask).length ⊕ Fin (keptIndices n mask).length → Fin n
  | Sum.inl j₁ =>
    ⟨(elimIndices n mask)[j₁.val]'j₁.isLt, (mem_elimIndices_iff.1 (List.getElem_mem j₁.isLt)).1⟩
  | Sum.inr j₂ =>
    ⟨(keptIndices n mask)[j₂.val]'j₂.isLt, (mem_keptIndices_iff.1 (List.getElem_mem j₂.isLt)).1⟩

private lemma maskEquivInv_bijective (n : ℕ) (mask : List Bool) :
    Function.Bijective (maskEquivInv n mask) := by
  constructor
  · intro x y hxy
    cases x with
    | inl i₁ =>
      cases y with
      | inl j₁ =>
        have hval : (elimIndices n mask)[i₁.val]'i₁.isLt = (elimIndices n mask)[j₁.val]'j₁.isLt :=
          congrArg Fin.val hxy
        exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff
          (nodup_elimIndices n mask)).1 hval))
      | inr j₂ =>
        have hval : (elimIndices n mask)[i₁.val]'i₁.isLt = (keptIndices n mask)[j₂.val]'j₂.isLt :=
          congrArg Fin.val hxy
        have h1 := (mem_elimIndices_iff.1 (List.getElem_mem i₁.isLt)).2
        have h2 := (mem_keptIndices_iff.1 (List.getElem_mem j₂.isLt)).2
        rw [hval] at h1
        exact absurd (h1.symm.trans h2) (by decide)
    | inr i₂ =>
      cases y with
      | inl j₁ =>
        have hval : (keptIndices n mask)[i₂.val]'i₂.isLt = (elimIndices n mask)[j₁.val]'j₁.isLt :=
          congrArg Fin.val hxy
        have h1 := (mem_keptIndices_iff.1 (List.getElem_mem i₂.isLt)).2
        have h2 := (mem_elimIndices_iff.1 (List.getElem_mem j₁.isLt)).2
        rw [hval] at h1
        exact absurd (h1.symm.trans h2) (by decide)
      | inr j₂ =>
        have hval : (keptIndices n mask)[i₂.val]'i₂.isLt = (keptIndices n mask)[j₂.val]'j₂.isLt :=
          congrArg Fin.val hxy
        exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff
          (nodup_keptIndices n mask)).1 hval))
  · intro i
    cases hm : mask.getD i.val false with
    | false =>
      have hmem : i.val ∈ elimIndices n mask := mem_elimIndices_iff.2 ⟨i.isLt, hm⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨Sum.inl ⟨j, hj⟩, Fin.ext hjeq⟩
    | true =>
      have hmem : i.val ∈ keptIndices n mask := mem_keptIndices_iff.2 ⟨i.isLt, hm⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨Sum.inr ⟨j, hj⟩, Fin.ext hjeq⟩

/-- Canonical coordinate partition `Fin n ≃ Fin m₁ ⊕ Fin m₂` placing coordinates with
`mask.getD i false = false` in `Sum.inl` (eliminated) and coordinates with
`mask.getD i false = true` in `Sum.inr` (kept). -/
noncomputable def maskEquiv (n : ℕ) (mask : List Bool) :
    Fin n ≃ Fin (elimIndices n mask).length ⊕ Fin (keptIndices n mask).length :=
  (Equiv.ofBijective (maskEquivInv n mask) (maskEquivInv_bijective n mask)).symm

@[simp]
theorem maskEquiv_symm_inl_val (n : ℕ) (mask : List Bool)
    (j : Fin (elimIndices n mask).length) :
    ((maskEquiv n mask).symm (Sum.inl j)).val = (elimIndices n mask)[j.val]'j.isLt := by
  rfl

@[simp]
theorem maskEquiv_symm_inr_val (n : ℕ) (mask : List Bool)
    (j : Fin (keptIndices n mask).length) :
    ((maskEquiv n mask).symm (Sum.inr j)).val = (keptIndices n mask)[j.val]'j.isLt := by
  rfl

/-- A coordinate `i : Fin n` maps to `Sum.inr` under `maskEquiv n mask` if and only if
`mask.getD i.val false = true`. -/
theorem exists_maskEquiv_eq_inr_iff (n : ℕ) (mask : List Bool) (i : Fin n) :
    (∃ j, maskEquiv n mask i = Sum.inr j) ↔ mask.getD i.val false = true := by
  constructor
  · rintro ⟨j, hj⟩
    have hi : i = (maskEquiv n mask).symm (Sum.inr j) := (Equiv.eq_symm_apply _).2 hj
    rw [hi, maskEquiv_symm_inr_val]
    exact (mem_keptIndices_iff.1 (List.getElem_mem j.isLt)).2
  · intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 (mem_keptIndices_iff.2 ⟨i.isLt, hm⟩)
    exact ⟨⟨j, hj⟩, (Equiv.eq_symm_apply _).1 (Fin.ext hjeq.symm)⟩

/-- A coordinate `i : Fin n` maps to `Sum.inl` under `maskEquiv n mask` if and only if
`mask.getD i.val false = false`. -/
theorem exists_maskEquiv_eq_inl_iff (n : ℕ) (mask : List Bool) (i : Fin n) :
    (∃ j, maskEquiv n mask i = Sum.inl j) ↔ mask.getD i.val false = false := by
  constructor
  · rintro ⟨j, hj⟩
    have hi : i = (maskEquiv n mask).symm (Sum.inl j) := (Equiv.eq_symm_apply _).2 hj
    rw [hi, maskEquiv_symm_inl_val]
    exact (mem_elimIndices_iff.1 (List.getElem_mem j.isLt)).2
  · intro hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 (mem_elimIndices_iff.2 ⟨i.isLt, hm⟩)
    exact ⟨⟨j, hj⟩, (Equiv.eq_symm_apply _).1 (Fin.ext hjeq.symm)⟩

end MaskPartition

section ComputableRestrictedBasis

private noncomputable def ofExp (N : ℕ) (e : List ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j : Fin N ↦ e.getD j.val 0

private def padExp (N : ℕ) (e : List ℕ) : List ℕ :=
  (List.range N).map fun i ↦ e.getD i 0

private lemma ofExp_padExp (N : ℕ) (e : List ℕ) : ofExp N (padExp N e) = ofExp N e := by
  ext j; simp [ofExp, padExp, List.getD_eq_getElem?_getD]

private lemma padExp_eq_iff (N : ℕ) (u v : List ℕ) :
    padExp N u = padExp N v ↔ ofExp N u = ofExp N v := by
  refine ⟨fun h ↦ by rw [← ofExp_padExp, h, ofExp_padExp], fun h ↦
    List.ext_getElem (by simp [padExp]) fun i hi _ ↦ ?_⟩
  have hlt : i < N := by simpa [padExp] using hi
  simpa [ofExp, padExp, hlt] using congrArg (· ⟨i, hlt⟩) h

private def polyCoeff (N : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) : ℚ :=
  (p.map fun t ↦ if padExp N t.1 = padExp N e then t.2 else 0).sum

private lemma polyCoeff_eq_coeff (N : ℕ) (p : List (List ℕ × ℚ)) (e : List ℕ) :
    polyCoeff N p e = (ofMonomialList N p).coeff (ofExp N e) := by
  induction p with
  | nil => simp [polyCoeff]
  | cons t p ih =>
    simp only [polyCoeff, List.map_cons, List.sum_cons, ofMonomialList_cons,
      AddMonoidAlgebra.coeff_add, add_apply] at ih ⊢
    rw [ih, coeff_monomial]
    exact congrArg (· + _) (if_congr ((padExp_eq_iff N t.1 e).trans eq_comm) rfl rfl)

private lemma coeff_ofMonomialList_eq_zero_of_forall_ne (N : ℕ) (p : List (List ℕ × ℚ))
    (d : Fin N →₀ ℕ) (h : ∀ t ∈ p, ofExp N t.1 ≠ d) : (ofMonomialList N p).coeff d = 0 := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [ofMonomialList_cons, AddMonoidAlgebra.coeff_add, add_apply]
    have hne : ofExp N t.1 ≠ d := h t List.mem_cons_self
    change (monomial (ofExp N t.1) t.2).coeff d + (ofMonomialList N p).coeff d = 0
    rw [coeff_monomial, ite_eq_right hne.symm, zero_add]
    exact ih fun s hs ↦ h s (List.mem_cons_of_mem t hs)

private def linearizeTupleList (n : ℕ) (mask : List Bool) (t : List (List (List ℕ × ℚ))) :
    List (List ℕ × ℚ) :=
  let idxs := elimIndices n mask ++ keptIndices n mask
  (List.range idxs.length).flatMap fun r ↦
    (t.getD (idxs.getD r 0) []).map fun term ↦
      ((List.range idxs.length).map (fun j ↦ if j == r then 1 else 0) ++ term.1, term.2)

private def elimFilter (m₁ N : ℕ) (p : List (List ℕ × ℚ)) : Bool :=
  p.all fun t ↦ decide (polyCoeff N p t.1 = 0) || (List.range m₁).all fun j ↦ t.1.getD j 0 == 0

private def dropElimVars (m₁ : ℕ) (p : List (List ℕ × ℚ)) : List (List ℕ × ℚ) :=
  (p.filter fun t ↦ (List.range m₁).all fun j ↦ t.1.getD j 0 == 0).map
    fun t ↦ (t.1.drop m₁, t.2)

private def extractLinearCoordList (m₂ : ℕ) (q : List (List ℕ × ℚ)) (i₂ : ℕ) :
    List (List ℕ × ℚ) :=
  (q.filter fun t ↦
    (List.range m₂).all fun j ↦ t.1.getD j 0 == if j == i₂ then 1 else 0).map
    fun t ↦ (t.1.drop m₂, t.2)

private def extractLinearList (m₂ : ℕ) (q : List (List ℕ × ℚ)) : List (List (List ℕ × ℚ)) :=
  (List.range m₂).map (extractLinearCoordList m₂ q)

/-- Monomial-list encoding of a rational polynomial as `(exponent, coefficient)` pairs. -/
abbrev RatMonomialList : Type := List (List ℕ × ℚ)

/-- Monomial-list encoding of a tuple of rational polynomials. -/
abbrev RatPolyTupleList : Type := List RatMonomialList

/-- Input encoding `(k, n, mask, G)` for `MvPolynomial.computeRestrictedBasisLists`. -/
abbrev RestrictedBasisInput : Type := ℕ × ℕ × List Bool × List RatPolyTupleList

/-- Total computable function taking `(k, n, mask, G)` (where `G` is a list of `n`-tuples of
`k`-variable rational polynomials in monomial-list form and `mask` selects the kept coordinates)
and returning a monomial-list basis for the coordinate-restricted submodule
`restrictedSubmodule (maskEquiv n mask) (polySpanOfList G)`. -/
noncomputable def computeRestrictedBasisLists
    (x : RestrictedBasisInput) : List RatPolyTupleList :=
  let k := x.1
  let n := x.2.1
  let mask := x.2.2.1
  let G := x.2.2.2
  let m₁ := (elimIndices n mask).length
  let m₂ := (keptIndices n mask).length
  let N := m₁ + (m₂ + k)
  let H := computeGroebnerBasis (N, G.map (linearizeTupleList n mask))
  (H.filter (elimFilter m₁ N)).map fun p ↦ extractLinearList m₂ (dropElimVars m₁ p)

/-! #### Computability of `computeRestrictedBasisLists` -/

private lemma comp₂ {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] {f : β → γ → δ} (hf : Computable₂ f)
    {g₁ : α → β} {g₂ : α → γ} (h₁ : Computable g₁) (h₂ : Computable g₂) :
    Computable fun a ↦ f (g₁ a) (g₂ a) :=
  Computable.of_eq (Computable₂.comp hf h₁ h₂) fun _ ↦ rfl

private lemma comp₃ {α β₁ β₂ β₃ δ : Type*} [Primcodable α] [Primcodable β₁] [Primcodable β₂]
    [Primcodable β₃] [Primcodable δ] {f : β₁ → β₂ → β₃ → δ}
    (hf : Computable fun p : (β₁ × β₂) × β₃ ↦ f p.1.1 p.1.2 p.2)
    {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (h₁ : Computable g₁) (h₂ : Computable g₂) (h₃ : Computable g₃) :
    Computable fun a ↦ f (g₁ a) (g₂ a) (g₃ a) :=
  Computable.of_eq (hf.comp ((h₁.pair h₂).pair h₃)) fun _ ↦ rfl

private lemma comp_getD {α β : Type*} [Primcodable α] [Primcodable β] (d : β)
    {l : α → List β} {i : α → ℕ} (hl : Computable l) (hi : Computable i) :
    Computable fun a ↦ (l a).getD (i a) d :=
  comp₂ (f := fun (x : List β) (n : ℕ) ↦ x.getD n d) (Primrec.list_getD d).to_comp hl hi

private lemma comp_list_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → γ} (hl : Computable l)
    (hf : Computable fun p : α × β ↦ f p.1 p.2) :
    Computable fun a ↦ (l a).map (f a) :=
  Computable.list_map hl hf

private lemma comp_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Computable l)
    (hp : Computable fun q : α × β ↦ p q.1 q.2) :
    Computable fun a ↦ (l a).filter (p a) := by
  have hsingle : Computable fun q : α × β ↦ cond (p q.1 q.2) [q.2] [] :=
    Computable.cond hp
      (comp₂ Primrec.list_cons.to_comp Computable.snd (Computable.const ([] : List β)))
      (Computable.const ([] : List β))
  have hmap : Computable fun a ↦ (l a).map fun b ↦ cond (p a b) [b] [] :=
    comp_list_map hl hsingle
  refine (Primrec.list_flatten.to_comp.comp hmap).of_eq fun a ↦ ?_
  induction l a with
  | nil => rfl
  | cons b bs ih =>
    cases h : p a b
    · simp only [List.map_cons, h, Bool.cond_false, List.flatten_cons, List.nil_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [List.map_cons, h, Bool.cond_true, List.flatten_cons, List.cons_append,
        List.nil_append, List.filter_cons, ↓reduceIte, ih]

private lemma comp_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α → β → Bool} (hl : Computable l)
    (hp : Computable fun q : α × β ↦ p q.1 q.2) :
    Computable fun a ↦ (l a).all (p a) := by
  classical
  have hpred : ComputablePred fun a ↦ ∀ b ∈ l a, p a b = true :=
    ComputablePred.forall_mem_list hl
      (Computable.computablePred_eq hp (Computable.const true))
  exact (computablePred_iff_computable_decide.1 hpred).of_eq fun a ↦
    Bool.eq_iff_iff.2 (by simp)

private lemma computable_elimIndices : Computable₂ elimIndices := by
  have hnot : Computable fun q : (ℕ × List Bool) × ℕ ↦ !(q.1.2.getD q.2 false) :=
    (Computable.cond
      (comp_getD false (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const false) (Computable.const true)).of_eq fun q ↦ by
        cases q.1.2.getD q.2 false <;> rfl
  exact (comp_list_filter (p := fun (a : ℕ × List Bool) (i : ℕ) ↦ !a.2.getD i false)
    (Primrec.list_range.to_comp.comp Computable.fst) hnot).of_eq fun _ ↦ rfl

private lemma computable_keptIndices : Computable₂ keptIndices :=
  (comp_list_filter (p := fun (a : ℕ × List Bool) (i : ℕ) ↦ a.2.getD i false)
    (Primrec.list_range.to_comp.comp Computable.fst)
    (comp_getD false (Computable.snd.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl

private lemma computable_padExp : Computable₂ padExp :=
  (comp_list_map (f := fun (p : ℕ × List ℕ) (i : ℕ) ↦ p.2.getD i 0)
    (Primrec.list_range.to_comp.comp Computable.fst)
    (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl

private lemma computable_polyCoeff :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × List ℕ ↦ polyCoeff p.1.1 p.1.2 p.2 := by
  classical
  refine (Computable.list_sum (comp_list_map (Computable.snd.comp Computable.fst) ?_)).of_eq
    fun _ ↦ rfl
  have heq : ComputablePred fun q : ((ℕ × List (List ℕ × ℚ)) × List ℕ) × (List ℕ × ℚ) ↦
      padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 :=
    Computable.computablePred_eq
      (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (comp₂ computable_padExp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.snd.comp Computable.fst))
  exact (Computable.cond (computablePred_iff_computable_decide.1 heq)
    (Computable.snd.comp Computable.snd) (Computable.const (0 : ℚ))).of_eq fun q ↦ by
      by_cases h : padExp q.1.1.1 q.2.1 = padExp q.1.1.1 q.1.2 <;> simp [h]

private lemma computable_unitExp :
    Computable fun p : ℕ × ℕ ↦ (List.range p.1).map fun j ↦ if j == p.2 then 1 else 0 := by
  classical
  refine comp_list_map (Primrec.list_range.to_comp.comp Computable.fst) ?_
  have heq : ComputablePred fun z : (ℕ × ℕ) × ℕ ↦ z.2 = z.1.2 :=
    Computable.computablePred_eq Computable.snd (Computable.snd.comp Computable.fst)
  exact (Computable.cond (computablePred_iff_computable_decide.1 heq)
    (Computable.const 1) (Computable.const 0)).of_eq fun z ↦ by
      by_cases h : z.2 = z.1.2 <;> simp [h]

private lemma computable_linearizeTupleList :
    Computable fun p : (ℕ × List Bool) × List (List (List ℕ × ℚ)) ↦
      linearizeTupleList p.1.1 p.1.2 p.2 := by
  have hidxs : Computable fun p : (ℕ × List Bool) × List (List (List ℕ × ℚ)) ↦
      elimIndices p.1.1 p.1.2 ++ keptIndices p.1.1 p.1.2 :=
    comp₂ Primrec.list_append.to_comp
      (comp₂ computable_elimIndices (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
      (comp₂ computable_keptIndices (Computable.fst.comp Computable.fst)
        (Computable.snd.comp Computable.fst))
  have hlen : Computable fun p : (ℕ × List Bool) × List (List (List ℕ × ℚ)) ↦
      (elimIndices p.1.1 p.1.2 ++ keptIndices p.1.1 p.1.2).length :=
    Primrec.list_length.to_comp.comp hidxs
  have hunit : Computable fun q : ((ℕ × List Bool) × List (List (List ℕ × ℚ))) × ℕ ↦
      (List.range (elimIndices q.1.1.1 q.1.1.2 ++ keptIndices q.1.1.1 q.1.1.2).length).map
        fun j ↦ if j == q.2 then 1 else 0 :=
    (computable_unitExp.comp ((hlen.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl
  have hinner : Computable fun q : ((ℕ × List Bool) × List (List (List ℕ × ℚ))) × ℕ ↦
      (q.1.2.getD ((elimIndices q.1.1.1 q.1.1.2 ++ keptIndices q.1.1.1 q.1.1.2).getD q.2 0)
        []).map fun term ↦
          ((List.range (elimIndices q.1.1.1 q.1.1.2 ++ keptIndices q.1.1.1 q.1.1.2).length).map
            (fun j ↦ if j == q.2 then 1 else 0) ++ term.1, term.2) := by
    refine comp_list_map
      (comp_getD ([] : List (List ℕ × ℚ)) (Computable.snd.comp Computable.fst)
        (comp_getD (0 : ℕ) (hidxs.comp Computable.fst) Computable.snd)) ?_
    exact (Computable.pair
      (comp₂ Primrec.list_append.to_comp (hunit.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).of_eq fun _ ↦ rfl
  have houter : Computable fun p : (ℕ × List Bool) × List (List (List ℕ × ℚ)) ↦
      (List.range (elimIndices p.1.1 p.1.2 ++ keptIndices p.1.1 p.1.2).length).map fun r ↦
        (p.2.getD ((elimIndices p.1.1 p.1.2 ++ keptIndices p.1.1 p.1.2).getD r 0) []).map
          fun term ↦
            ((List.range (elimIndices p.1.1 p.1.2 ++ keptIndices p.1.1 p.1.2).length).map
              (fun j ↦ if j == r then 1 else 0) ++ term.1, term.2) :=
    comp_list_map (Primrec.list_range.to_comp.comp hlen) hinner
  exact (Primrec.list_flatten.to_comp.comp houter).of_eq fun p ↦ by
    dsimp only [linearizeTupleList, Function.comp_apply]
    have hfm : ∀ (f : ℕ → List (List ℕ × ℚ)) (L : List ℕ),
        (L.map f).flatten = L.flatMap f := fun f L ↦ by
      induction L with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]
    exact hfm _ _

private lemma computable_allZeroPrefix :
    Computable fun p : ℕ × List ℕ ↦ (List.range p.1).all fun j ↦ p.2.getD j 0 == 0 := by
  classical
  refine comp_list_all (Primrec.list_range.to_comp.comp Computable.fst) ?_
  have heq : ComputablePred fun z : (ℕ × List ℕ) × ℕ ↦ z.1.2.getD z.2 0 = 0 :=
    Computable.computablePred_eq
      (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const (0 : ℕ))
  exact (computablePred_iff_computable_decide.1 heq).of_eq fun z ↦
    Bool.eq_iff_iff.2 (by simp)

private lemma computable_elimFilter :
    Computable fun p : (ℕ × ℕ) × List (List ℕ × ℚ) ↦ elimFilter p.1.1 p.1.2 p.2 := by
  classical
  have hzero : Computable fun q : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦
      decide (polyCoeff q.1.1.2 q.1.2 q.2.1 = 0) :=
    computablePred_iff_computable_decide.1 <|
      Computable.computablePred_eq
        (comp₃ computable_polyCoeff
          (Computable.snd.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (Computable.const (0 : ℚ))
  have hallj : Computable fun q : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦
      (List.range q.1.1.1).all fun j ↦ q.2.1.getD j 0 == 0 :=
    (computable_allZeroPrefix.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ rfl
  have hor : Computable fun q : ((ℕ × ℕ) × List (List ℕ × ℚ)) × (List ℕ × ℚ) ↦
      decide (polyCoeff q.1.1.2 q.1.2 q.2.1 = 0) ||
        (List.range q.1.1.1).all fun j ↦ q.2.1.getD j 0 == 0 :=
    (Computable.cond hzero (Computable.const true) hallj).of_eq fun q ↦ by
      cases decide (polyCoeff q.1.1.2 q.1.2 q.2.1 = 0) <;> rfl
  exact (comp_list_all (p := fun (p : (ℕ × ℕ) × List (List ℕ × ℚ)) (t : List ℕ × ℚ) ↦
    decide (polyCoeff p.1.2 p.2 t.1 = 0) || (List.range p.1.1).all fun j ↦ t.1.getD j 0 == 0)
    Computable.snd hor).of_eq fun _ ↦ rfl

private lemma computable_dropElimVars : Computable₂ dropElimVars := by
  have hfilt : Computable fun p : ℕ × List (List ℕ × ℚ) ↦
      p.2.filter fun t ↦ (List.range p.1).all fun j ↦ t.1.getD j 0 == 0 := by
    refine comp_list_filter Computable.snd ?_
    exact (computable_allZeroPrefix.comp
      ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))).of_eq
      fun _ ↦ rfl
  exact (comp_list_map (f := fun (p : ℕ × List (List ℕ × ℚ)) (t : List ℕ × ℚ) ↦
      (t.1.drop p.1, t.2))
    hfilt
    (Computable.pair
      (comp₂ Primrec.list_drop.to_comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_isUnitPrefix :
    Computable fun p : (ℕ × ℕ) × List ℕ ↦
      (List.range p.1.1).all fun j ↦ p.2.getD j 0 == if j == p.1.2 then 1 else 0 := by
  classical
  refine comp_list_all (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) ?_
  have hji : ComputablePred fun z : ((ℕ × ℕ) × List ℕ) × ℕ ↦ z.2 = z.1.1.2 :=
    Computable.computablePred_eq Computable.snd
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have htarget : Computable fun z : ((ℕ × ℕ) × List ℕ) × ℕ ↦ if z.2 == z.1.1.2 then 1 else 0 :=
    (Computable.cond (computablePred_iff_computable_decide.1 hji)
      (Computable.const 1) (Computable.const 0)).of_eq fun z ↦ by
        by_cases h : z.2 = z.1.1.2 <;> simp [h]
  have heq : ComputablePred fun z : ((ℕ × ℕ) × List ℕ) × ℕ ↦
      z.1.2.getD z.2 0 = if z.2 == z.1.1.2 then 1 else 0 :=
    Computable.computablePred_eq
      (comp_getD (0 : ℕ) (Computable.snd.comp Computable.fst) Computable.snd)
      htarget
  exact (computablePred_iff_computable_decide.1 heq).of_eq fun z ↦
    Bool.eq_iff_iff.2 (by simp)

private lemma computable_extractLinearCoordList :
    Computable fun p : (ℕ × List (List ℕ × ℚ)) × ℕ ↦
      extractLinearCoordList p.1.1 p.1.2 p.2 := by
  have hfilt : Computable fun p : (ℕ × List (List ℕ × ℚ)) × ℕ ↦
      p.1.2.filter fun t ↦
        (List.range p.1.1).all fun j ↦ t.1.getD j 0 == if j == p.2 then 1 else 0 := by
    refine comp_list_filter (Computable.snd.comp Computable.fst) ?_
    exact (computable_isUnitPrefix.comp
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)).pair
        (Computable.fst.comp Computable.snd))).of_eq fun _ ↦ rfl
  exact (comp_list_map (f := fun (p : (ℕ × List (List ℕ × ℚ)) × ℕ) (t : List ℕ × ℚ) ↦
      (t.1.drop p.1.1, t.2))
    hfilt
    (Computable.pair
      (comp₂ Primrec.list_drop.to_comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_extractLinearList : Computable₂ extractLinearList :=
  (comp_list_map (f := fun (p : ℕ × List (List ℕ × ℚ)) (i₂ : ℕ) ↦
      extractLinearCoordList p.1 p.2 i₂)
    (Primrec.list_range.to_comp.comp Computable.fst)
    (comp₃ computable_extractLinearCoordList (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst) Computable.snd)).of_eq fun _ ↦ rfl

/-- `MvPolynomial.computeRestrictedBasisLists` is computable on `RestrictedBasisInput`. -/
theorem computable_computeRestrictedBasisLists : Computable computeRestrictedBasisLists := by
  let X := RestrictedBasisInput
  have hk : Computable fun x : X ↦ x.1 := Computable.fst
  have hn : Computable fun x : X ↦ x.2.1 := Computable.fst.comp Computable.snd
  have hmask : Computable fun x : X ↦ x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hG : Computable fun x : X ↦ x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hm₁ : Computable fun x : X ↦ (elimIndices x.2.1 x.2.2.1).length :=
    Primrec.list_length.to_comp.comp (comp₂ computable_elimIndices hn hmask)
  have hm₂ : Computable fun x : X ↦ (keptIndices x.2.1 x.2.2.1).length :=
    Primrec.list_length.to_comp.comp (comp₂ computable_keptIndices hn hmask)
  have hN : Computable fun x : X ↦
      (elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1) :=
    comp₂ Primrec.nat_add.to_comp hm₁ (comp₂ Primrec.nat_add.to_comp hm₂ hk)
  have hGlin : Computable fun x : X ↦ x.2.2.2.map (linearizeTupleList x.2.1 x.2.2.1) := by
    refine comp_list_map hG ?_
    exact comp₃ computable_linearizeTupleList (hn.comp Computable.fst)
      (hmask.comp Computable.fst) Computable.snd
  have hH : Computable fun x : X ↦
      computeGroebnerBasis
        ((elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1),
          x.2.2.2.map (linearizeTupleList x.2.1 x.2.2.1)) :=
    (computable_computeGroebnerBasis.comp (hN.pair hGlin)).of_eq fun _ ↦ rfl
  have hHelim : Computable fun x : X ↦
      (computeGroebnerBasis
        ((elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1),
          x.2.2.2.map (linearizeTupleList x.2.1 x.2.2.1))).filter
        (elimFilter (elimIndices x.2.1 x.2.2.1).length
          ((elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1))) := by
    refine comp_list_filter hH ?_
    exact comp₃ computable_elimFilter (hm₁.comp Computable.fst) (hN.comp Computable.fst)
      Computable.snd
  have hres : Computable fun x : X ↦
      ((computeGroebnerBasis
        ((elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1),
          x.2.2.2.map (linearizeTupleList x.2.1 x.2.2.1))).filter
        (elimFilter (elimIndices x.2.1 x.2.2.1).length
          ((elimIndices x.2.1 x.2.2.1).length + ((keptIndices x.2.1 x.2.2.1).length + x.1)))).map
        fun p ↦ extractLinearList (keptIndices x.2.1 x.2.2.1).length
          (dropElimVars (elimIndices x.2.1 x.2.2.1).length p) := by
    refine comp_list_map hHelim ?_
    exact comp₂ computable_extractLinearList (hm₂.comp Computable.fst)
      (comp₂ computable_dropElimVars (hm₁.comp Computable.fst) Computable.snd)
  exact hres.of_eq fun _ ↦ rfl

/-! #### Algebraic Correctness over `ℚ` and Arbitrary Field Extensions `φ : ℚ →+* K` -/

private def varBlockEquiv (m₁ m₂ k : ℕ) :
    Fin m₁ ⊕ (Fin m₂ ⊕ Fin k) ≃ Fin (m₁ + (m₂ + k)) :=
  (Equiv.sumCongr (Equiv.refl (Fin m₁)) (finSumFinEquiv (m := m₂) (n := k))).trans
    (finSumFinEquiv (m := m₁) (n := m₂ + k))

private lemma varBlockEquiv_inr (m₁ m₂ k : ℕ) (x : Fin m₂ ⊕ Fin k) :
    varBlockEquiv m₁ m₂ k (Sum.inr x) = Fin.natAdd m₁ (finSumFinEquiv x) :=
  rfl

private lemma ofMonomialList_flatMap_aux {α : Type*} (N : ℕ) (l : List α)
    (f : α → List (List ℕ × ℚ)) :
    ofMonomialList N (l.flatMap f) = (l.map fun a ↦ ofMonomialList N (f a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma list_range_map_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) (j : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + j) d = l₂.getD j d := by
  have hle : l₁.length ≤ l₁.length + j := Nat.le_add_right _ _
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]

private lemma list_getD_drop_nat (u : List ℕ) (m r : ℕ) :
    (u.drop m).getD r 0 = u.getD (m + r) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma ofMonomialList_linearize_term (m₁ m₂ k r : ℕ) (hr : r < m₁ + m₂)
    (p : List (List ℕ × ℚ)) :
    ofMonomialList (m₁ + (m₂ + k))
      (p.map fun term ↦
        ((List.range (m₁ + m₂)).map (fun j ↦ if j == r then 1 else 0) ++ term.1, term.2)) =
      rename (fun s : Fin k ↦ Fin.natAdd m₁ (Fin.natAdd m₂ s)) (ofMonomialList k p) *
        X ⟨r, by omega⟩ := by
  induction p with
  | nil => simp
  | cons term p ih =>
    simp only [List.map_cons, ofMonomialList_cons, map_add, add_mul, ih]
    congr 1
    rw [rename_monomial, X, monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ monomial d term.2) ?_
    ext x
    change ((List.range (m₁ + m₂)).map (fun j ↦ if j == r then 1 else 0) ++ term.1).getD x.val 0 =
      ((Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ term.1.getD j.val 0).mapDomain
        (fun s : Fin k ↦ Fin.natAdd m₁ (Fin.natAdd m₂ s))) x +
        Finsupp.single (⟨r, by omega⟩ : Fin (m₁ + (m₂ + k))) 1 x
    by_cases hx : x.val < m₁ + m₂
    · have hnot : x ∉ Set.range (fun s : Fin k ↦ Fin.natAdd m₁ (Fin.natAdd m₂ s)) := by
        rintro ⟨s, hs⟩
        have hv := congrArg Fin.val hs
        dsimp only [Fin.val_natAdd] at hv
        omega
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add, Finsupp.single_apply]
      have hlen : ((List.range (m₁ + m₂)).map fun j ↦ if j == r then 1 else 0).length = m₁ + m₂ :=
        by simp
      rw [list_getD_append_left _ _ _ (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx,
        Option.map_some, Option.getD_some]
      by_cases hxr : x.val = r
      · have hfin : x = (⟨r, by omega⟩ : Fin (m₁ + (m₂ + k))) := Fin.ext hxr
        simp [hfin]
      · have hfin : x ≠ (⟨r, by omega⟩ : Fin (m₁ + (m₂ + k))) := fun h ↦
          hxr (congrArg Fin.val h)
        simp [hxr, hfin]
    · set s : Fin k := ⟨x.val - (m₁ + m₂), by omega⟩
      have hxeq : x = Fin.natAdd m₁ (Fin.natAdd m₂ s) := by
        ext; dsimp only [Fin.val_natAdd, s]; omega
      have hfin : x ≠ (⟨r, by omega⟩ : Fin (m₁ + (m₂ + k))) := fun h ↦ by
        have hv := congrArg Fin.val h
        dsimp only at hv; omega
      have hinj : Function.Injective (fun s : Fin k ↦ Fin.natAdd m₁ (Fin.natAdd m₂ s)) :=
        (Fin.natAdd_injective _ _).comp (Fin.natAdd_injective _ _)
      rw [Finsupp.single_apply, ite_eq_right hfin, add_zero, hxeq,
        finsupp_mapDomain_apply_of_inj hinj]
      have hlen : ((List.range (m₁ + m₂)).map fun j ↦ if j == r then 1 else 0).length = m₁ + m₂ :=
        by simp
      have hval : (Fin.natAdd m₁ (Fin.natAdd m₂ s)).val =
          ((List.range (m₁ + m₂)).map fun j ↦ if j == r then 1 else 0).length + s.val := by
        rw [hlen]; dsimp only [Fin.val_natAdd]; omega
      rw [hval, list_getD_append_right]
      rfl

private lemma ofMonomialList_linearizeTupleList (k n : ℕ) (mask : List Bool)
    (t : List (List (List ℕ × ℚ))) :
    ofMonomialList ((elimIndices n mask).length + ((keptIndices n mask).length + k))
      (linearizeTupleList n mask t) =
      rename (varBlockEquiv (elimIndices n mask).length (keptIndices n mask).length k)
        (rename (partitionVarEquiv (σ := Fin k) (maskEquiv n mask))
          (linearize (tupleOfMonomialLists k n t))) := by
  set m₁ := (elimIndices n mask).length
  set m₂ := (keptIndices n mask).length
  set idxs := elimIndices n mask ++ keptIndices n mask
  have hidxs_len : idxs.length = m₁ + m₂ := List.length_append
  have hren : ∀ p : MvPolynomial (Fin k) ℚ,
      rename (varBlockEquiv m₁ m₂ k)
        (rename (partitionVarEquiv (σ := Fin k) (maskEquiv n mask)) (rename Sum.inr p)) =
      rename (fun s : Fin k ↦ Fin.natAdd m₁ (Fin.natAdd m₂ s)) p := fun p ↦ by
    rw [rename_rename, rename_rename]
    refine congrArg (fun f ↦ rename f p) ?_
    funext s
    simp [varBlockEquiv, partitionVarEquiv_def]
  rw [linearizeTupleList, ofMonomialList_flatMap_aux, list_range_map_sum, hidxs_len,
    Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    linearize_def, map_sum, map_sum, ← Equiv.sum_comp (maskEquiv n mask).symm, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [ofMonomialList_linearize_term m₁ m₂ k j₁.val (by omega), map_mul, map_mul, rename_X,
      rename_X, hren, tupleOfMonomialLists_apply]
    have hidx : idxs.getD j₁.val 0 = ((maskEquiv n mask).symm (Sum.inl j₁)).val := by
      rw [list_getD_append_left _ _ _ j₁.isLt, maskEquiv_symm_inl_val,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₁.isLt]
      rfl
    have hvar : varBlockEquiv m₁ m₂ k
        (partitionVarEquiv (σ := Fin k) (maskEquiv n mask)
          (Sum.inl ((maskEquiv n mask).symm (Sum.inl j₁)))) = ⟨j₁.val, by omega⟩ := by
      ext; simp [varBlockEquiv, partitionVarEquiv_def]
    rw [hidx, hvar]
  · refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [ofMonomialList_linearize_term m₁ m₂ k (m₁ + j₂.val) (by omega), map_mul, map_mul, rename_X,
      rename_X, hren, tupleOfMonomialLists_apply]
    have hidx : idxs.getD (m₁ + j₂.val) 0 = ((maskEquiv n mask).symm (Sum.inr j₂)).val := by
      rw [show m₁ + j₂.val = (elimIndices n mask).length + j₂.val from rfl,
        list_getD_append_right, maskEquiv_symm_inr_val,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₂.isLt]
      rfl
    have hvar : varBlockEquiv m₁ m₂ k
        (partitionVarEquiv (σ := Fin k) (maskEquiv n mask)
          (Sum.inl ((maskEquiv n mask).symm (Sum.inr j₂)))) = ⟨m₁ + j₂.val, by omega⟩ := by
      ext; simp [varBlockEquiv, partitionVarEquiv_def]
    rw [hidx, hvar]

private lemma coeff_dropElimVars_eq (m₁ m₂ : ℕ) (p : List (List ℕ × ℚ)) (d₂ : Fin m₂ →₀ ℕ) :
    (ofMonomialList m₂ (dropElimVars m₁ p)).coeff d₂ =
      (ofMonomialList (m₁ + m₂) p).coeff (d₂.mapDomain (Fin.natAdd m₁)) := by
  rw [dropElimVars]
  induction p with
  | nil => simp
  | cons t p ih =>
    by_cases ht : ((List.range m₁).all fun j ↦ t.1.getD j 0 == 0) = true
    · simp only [List.filter_cons, ht, ↓reduceIte, List.map_cons, ofMonomialList_cons,
        AddMonoidAlgebra.coeff_add, add_apply]
      rw [ih, coeff_monomial, coeff_monomial]
      congr 1
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        ext x
        obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective x
        · change (d₂.mapDomain (Fin.natAdd m₁)) (Fin.castAdd m₂ i₁) = t.1.getD i₁.val 0
          rw [Finsupp.mapDomain_of_notMem_range]
          · exact (beq_iff_eq.1 (List.all_eq_true.1 ht i₁.val (List.mem_range.2 i₁.isLt))).symm
          · rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        · change (d₂.mapDomain (Fin.natAdd m₁)) (Fin.natAdd m₁ i₂) = t.1.getD (m₁ + i₂.val) 0
          rw [finsupp_mapDomain_apply_of_inj (Fin.natAdd_injective m₂ m₁)]
          have := congrArg (· i₂) h
          simpa [list_getD_drop_nat] using this
      · intro h
        ext i₂
        have := congrArg (· (Fin.natAdd m₁ i₂)) h
        rw [finsupp_mapDomain_apply_of_inj (Fin.natAdd_injective m₂ m₁)] at this
        simpa [list_getD_drop_nat] using this
    · have htfalse : ((List.range m₁).all fun j ↦ t.1.getD j 0 == 0) = false :=
        Bool.eq_false_iff.2 ht
      simp only [List.filter_cons, htfalse, Bool.false_eq_true, ↓reduceIte,
        ofMonomialList_cons, AddMonoidAlgebra.coeff_add, add_apply]
      rw [ih, coeff_monomial, ite_eq_right_iff.mpr, zero_add]
      intro heq
      exfalso
      apply ht
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
      intro j hj
      have hstep := congrArg (· (Fin.castAdd m₂ ⟨j, hj⟩)) heq
      rw [Finsupp.mapDomain_of_notMem_range] at hstep
      · simpa using hstep.symm
      · rintro ⟨r, hr⟩
        have hv := congrArg Fin.val hr
        dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega

private lemma rename_natAdd_dropElimVars_of_elimFilter (m₁ m₂ : ℕ) (p : List (List ℕ × ℚ))
    (hp : elimFilter m₁ (m₁ + m₂) p = true) :
    rename (Fin.natAdd m₁) (ofMonomialList m₂ (dropElimVars m₁ p)) =
      ofMonomialList (m₁ + m₂) p := by
  have hall : ∀ t ∈ p, polyCoeff (m₁ + m₂) p t.1 ≠ 0 → ∀ j < m₁, t.1.getD j 0 = 0 := by
    simp only [elimFilter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_range, beq_iff_eq] at hp
    intro t ht hne j hj
    exact (hp t ht).resolve_left hne j hj
  ext d
  by_cases hd : ∀ j : Fin m₁, d (Fin.castAdd m₂ j) = 0
  · set d₂ : Fin m₂ →₀ ℕ :=
      d.comapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁).injOn
    have hd_eq : d = d₂.mapDomain (Fin.natAdd m₁) := by
      ext x
      obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective x
      · change d (Fin.castAdd m₂ i₁) = (d₂.mapDomain (Fin.natAdd m₁)) (Fin.castAdd m₂ i₁)
        rw [hd i₁, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨j, hj⟩
        have hv := congrArg Fin.val hj
        dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      · change d (Fin.natAdd m₁ i₂) = (d₂.mapDomain (Fin.natAdd m₁)) (Fin.natAdd m₁ i₂)
        rw [finsupp_mapDomain_apply_of_inj (Fin.natAdd_injective m₂ m₁)]
        rfl
    rw [hd_eq, coeff_rename_mapDomain (Fin.natAdd m₁) (Fin.natAdd_injective m₂ m₁),
      coeff_dropElimVars_eq]
  · push Not at hd
    obtain ⟨j₁, hj₁⟩ := hd
    have hnot : d ∉ Set.range (Finsupp.mapDomain (Fin.natAdd m₁)) := by
      rintro ⟨d₂, rfl⟩
      apply hj₁
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨j, hj⟩
      have hv := congrArg Fin.val hj
      dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    rw [coeff_rename_eq_zero _ _ _ fun u hu ↦ (hnot ⟨u, hu⟩).elim]
    symm
    by_contra hcoeff
    have hex : ∃ t ∈ p, ofExp (m₁ + m₂) t.1 = d := by
      by_contra hno
      push Not at hno
      exact hcoeff (coeff_ofMonomialList_eq_zero_of_forall_ne (m₁ + m₂) p d hno)
    obtain ⟨t, ht, htd⟩ := hex
    have hpc : polyCoeff (m₁ + m₂) p t.1 ≠ 0 := by
      rw [polyCoeff_eq_coeff, htd]; exact hcoeff
    have ht0 := hall t ht hpc j₁.val j₁.isLt
    have hd0 : d (Fin.castAdd m₂ j₁) = 0 := by
      rw [← htd]; simpa [ofExp] using ht0
    exact hj₁ hd0

private lemma elimFilter_eq_true_iff (m₁ m₂ : ℕ) (p : List (List ℕ × ℚ)) :
    elimFilter m₁ (m₁ + m₂) p = true ↔
      ofMonomialList (m₁ + m₂) p ∈ Set.range (rename (R := ℚ) (Fin.natAdd m₁)) := by
  constructor
  · intro hp
    exact ⟨ofMonomialList m₂ (dropElimVars m₁ p),
      rename_natAdd_dropElimVars_of_elimFilter m₁ m₂ p hp⟩
  · rintro ⟨q, hq⟩
    simp only [elimFilter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_range, beq_iff_eq]
    intro t ht
    by_cases hpc : polyCoeff (m₁ + m₂) p t.1 = 0
    · exact Or.inl hpc
    · refine Or.inr fun j hj ↦ ?_
      rw [polyCoeff_eq_coeff, ← hq] at hpc
      by_contra hne
      apply hpc
      refine coeff_rename_eq_zero _ _ _ fun u hu ↦ ?_
      exfalso
      have hstep := congrArg (· (Fin.castAdd m₂ ⟨j, hj⟩)) hu
      rw [Finsupp.mapDomain_of_notMem_range] at hstep
      · exact hne (by simpa [ofExp] using hstep.symm)
      · rintro ⟨r, hr⟩
        have hv := congrArg Fin.val hr
        dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega

private lemma extractLinearCoordList_cons (m₂ : ℕ) (term : List ℕ × ℚ)
    (q : List (List ℕ × ℚ)) (i₂ : ℕ) :
    extractLinearCoordList m₂ (term :: q) i₂ =
      if (List.range m₂).all (fun j ↦ term.1.getD j 0 == if j == i₂ then 1 else 0) then
        (term.1.drop m₂, term.2) :: extractLinearCoordList m₂ q i₂
      else
        extractLinearCoordList m₂ q i₂ := by
  simp only [extractLinearCoordList, List.filter_cons]
  cases h : (List.range m₂).all (fun j ↦ term.1.getD j 0 == if j == i₂ then 1 else 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, List.map_cons]

private lemma ofMonomialList_extractLinearCoordList (k m₂ : ℕ) (q : List (List ℕ × ℚ))
    (i₂ : Fin m₂) :
    ofMonomialList k (extractLinearCoordList m₂ q i₂.val) =
      extractLinear (rename finSumFinEquiv.symm (ofMonomialList (m₂ + k) q)) i₂ := by
  induction q with
  | nil => simp [extractLinearCoordList, extractLinear_zero]
  | cons term q ih =>
    rw [extractLinearCoordList_cons, ofMonomialList_cons, map_add, extractLinear_add, Pi.add_apply]
    split_ifs with ht
    · rw [ofMonomialList_cons, ih]
      congr 1
      ext m
      rw [coeff_monomial, coeff_extractLinear, rename_monomial, coeff_monomial]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        ext u
        cases u with
        | inl j =>
          have hj : term.1.getD j.val 0 = if j.val = i₂.val then 1 else 0 := by
            have h0 := beq_iff_eq.1 (List.all_eq_true.1 ht j.val (List.mem_range.2 j.isLt))
            simpa only [beq_iff_eq] using h0
          have hmap : ((Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦
              term.1.getD x.val 0).mapDomain finSumFinEquiv.symm) (Sum.inl j) =
              term.1.getD j.val 0 := by
            have := finsupp_mapDomain_apply_of_inj finSumFinEquiv.symm.injective
              (Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦ term.1.getD x.val 0)
              (Fin.castAdd k j)
            simpa only [finSumFinEquiv_symm_apply_castAdd,
              Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_castAdd] using this
          rw [hmap, hj, add_apply, Finsupp.single_apply,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
          by_cases hji : j = i₂
          · subst hji; simp
          · have hval : j.val ≠ i₂.val := fun h' ↦ hji (Fin.ext h')
            have hij : (Sum.inl j : Fin m₂ ⊕ Fin k) ≠ Sum.inl i₂ := fun h' ↦
              hji (Sum.inl.inj h')
            simp only [hval, hij, ↓reduceIte]
        | inr s =>
          have hmap : ((Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦
              term.1.getD x.val 0).mapDomain finSumFinEquiv.symm) (Sum.inr s) =
              term.1.getD (m₂ + s.val) 0 := by
            have := finsupp_mapDomain_apply_of_inj finSumFinEquiv.symm.injective
              (Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦ term.1.getD x.val 0)
              (Fin.natAdd m₂ s)
            simpa only [finSumFinEquiv_symm_apply_natAdd,
              Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_natAdd] using this
          rw [hmap, add_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr (by simp), zero_add,
            finsupp_mapDomain_apply_of_inj Sum.inr_injective]
          have hs := congrArg (· s) h
          simpa [list_getD_drop_nat] using hs
      · intro h
        ext s
        have hs := congrArg (· (Sum.inr s)) h
        have hmap : ((Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦
            term.1.getD x.val 0).mapDomain finSumFinEquiv.symm) (Sum.inr s) =
            term.1.getD (m₂ + s.val) 0 := by
          have := finsupp_mapDomain_apply_of_inj finSumFinEquiv.symm.injective
            (Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦ term.1.getD x.val 0)
            (Fin.natAdd m₂ s)
          simpa only [finSumFinEquiv_symm_apply_natAdd,
            Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_natAdd] using this
        rw [hmap, add_apply, Finsupp.single_apply,
          ite_eq_right_iff.mpr (by simp), zero_add,
          finsupp_mapDomain_apply_of_inj Sum.inr_injective] at hs
        simpa [list_getD_drop_nat] using hs
    · rw [ih]
      have hzero : extractLinear (rename finSumFinEquiv.symm
          (monomial (Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦ term.1.getD x.val 0)
            term.2)) i₂ = 0 := by
        ext m
        rw [coeff_extractLinear, rename_monomial, coeff_monomial, AddMonoidAlgebra.coeff_zero,
          FunLike.coe_zero, Pi.zero_apply, ite_eq_right_iff.mpr]
        intro heq
        exfalso
        apply ht
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
        intro j hj
        have hmap : ((Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦
            term.1.getD x.val 0).mapDomain finSumFinEquiv.symm) (Sum.inl ⟨j, hj⟩) =
            term.1.getD j 0 := by
          have := finsupp_mapDomain_apply_of_inj finSumFinEquiv.symm.injective
            (Finsupp.equivFunOnFinite.symm fun x : Fin (m₂ + k) ↦ term.1.getD x.val 0)
            (Fin.castAdd k ⟨j, hj⟩)
          simpa only [finSumFinEquiv_symm_apply_castAdd,
            Finsupp.equivFunOnFinite_symm_apply_apply, Fin.val_castAdd] using this
        have hstep := congrArg (· (Sum.inl ⟨j, hj⟩)) heq
        rw [hmap, add_apply, Finsupp.single_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero] at hstep
        by_cases hji : j = i₂.val
        · simp only [hji, ↓reduceIte] at hstep ⊢
          exact hstep.symm
        · have hfin : (Sum.inl ⟨j, hj⟩ : Fin m₂ ⊕ Fin k) ≠ Sum.inl i₂ := fun h' ↦
            hji (congrArg Fin.val (Sum.inl.inj h'))
          simp only [hji, hfin, ↓reduceIte] at hstep ⊢
          exact hstep.symm
      rw [hzero, zero_add]

private lemma tupleOfMonomialLists_extractLinearList (k m₂ : ℕ) (q : List (List ℕ × ℚ)) :
    tupleOfMonomialLists k m₂ (extractLinearList m₂ q) =
      extractLinear (rename finSumFinEquiv.symm (ofMonomialList (m₂ + k) q)) := by
  funext i₂
  rw [tupleOfMonomialLists_apply, extractLinearList]
  have hget : ((List.range m₂).map (extractLinearCoordList m₂ q)).getD i₂.val [] =
      extractLinearCoordList m₂ q i₂.val := by
    simp [List.getD_eq_getElem?_getD, i₂.isLt]
  rw [hget, ofMonomialList_extractLinearCoordList]

private lemma comap_rename_equiv_span {σ τ R : Type*} [CommRing R] (e : σ ≃ τ)
    (B : Set (MvPolynomial τ R)) :
    (Ideal.span B).comap (rename (R := R) e) = Ideal.span (rename (R := R) e.symm '' B) := by
  apply le_antisymm
  · intro f hf
    have hmem : rename e f ∈ Ideal.span B := Ideal.mem_comap.1 hf
    have hmap := Ideal.mem_map_of_mem (RingHomClass.toRingHom (rename (R := R) e.symm)) hmem
    rw [RingHom.coe_coe, rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply,
      Ideal.map_span] at hmap
    simpa only [RingHom.coe_coe] using hmap
  · rw [Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.coe_coe, rename_rename, Equiv.self_comp_symm,
      rename_id, AlgHom.id_apply]
    exact Ideal.subset_span hb

private lemma comap_rename_inr_eq_comap_varBlock {m₁ m₂ k : ℕ} {K : Type*} [CommRing K]
    (A : Set (MvPolynomial (Fin m₁ ⊕ (Fin m₂ ⊕ Fin k)) K)) :
    (Ideal.span A).comap (rename (R := K) (Sum.inr : Fin m₂ ⊕ Fin k → Fin m₁ ⊕ (Fin m₂ ⊕ Fin k))) =
      ((Ideal.span (rename (varBlockEquiv m₁ m₂ k) '' A)).comap
        (rename (R := K) (Fin.natAdd m₁ : Fin (m₂ + k) → Fin (m₁ + (m₂ + k))))).comap
          (RingHomClass.toRingHom (rename (R := K) (finSumFinEquiv (m := m₂) (n := k)))) := by
  have hmap_span : Ideal.span (rename (varBlockEquiv m₁ m₂ k) '' A) =
      (Ideal.span A).map (rename (R := K) (varBlockEquiv m₁ m₂ k)) := by
    rw [Ideal.map_span]
    simp only [RingHom.coe_coe]
  have hcomp : varBlockEquiv m₁ m₂ k ∘ Sum.inr = Fin.natAdd m₁ ∘ finSumFinEquiv :=
    funext (varBlockEquiv_inr m₁ m₂ k)
  ext q
  simp only [Ideal.mem_comap, hmap_span, RingHom.coe_coe]
  constructor
  · intro hq
    have hmem :=
      Ideal.mem_map_of_mem (RingHomClass.toRingHom (rename (R := K) (varBlockEquiv m₁ m₂ k))) hq
    rw [RingHom.coe_coe] at hmem
    rwa [rename_rename, hcomp, ← rename_rename] at hmem
  · intro hq
    have hmem : rename (varBlockEquiv m₁ m₂ k) (rename Sum.inr q) ∈
        (Ideal.span A).map (rename (R := K) (varBlockEquiv m₁ m₂ k)) := by
      rwa [rename_rename, hcomp, ← rename_rename]
    obtain ⟨f, hf, hfeq⟩ :=
      (Ideal.mem_map_iff_of_surjective _
        (rename_surjective _ (varBlockEquiv m₁ m₂ k).surjective)).1 hmem
    have heq : f = rename Sum.inr q :=
      rename_injective _ (varBlockEquiv m₁ m₂ k).injective hfeq
    rwa [← heq]

/-- Over any field `K` receiving a ring homomorphism `φ : ℚ →+* K`, the tuples produced by
`computeRestrictedBasisLists (k, n, mask, G)` (mapped into `K`) span the coordinate-restricted
submodule `restrictedSubmodule (maskEquiv n mask)` of the `K`-submodule spanned by `G`. -/
theorem span_map_computeRestrictedBasisLists_eq_restrictedSubmodule {K : Type*} [Field K]
    (φ : ℚ →+* K) (k n : ℕ) (mask : List Bool) (G : List (List (List (List ℕ × ℚ)))) :
    polySpanOfList
      ((computeRestrictedBasisLists (k, n, mask, G)).map fun t i ↦
        MvPolynomial.map φ (tupleOfMonomialLists k (keptIndices n mask).length t i)) =
      restrictedSubmodule (maskEquiv n mask)
        (polySpanOfList (G.map fun t i ↦ MvPolynomial.map φ (tupleOfMonomialLists k n t i))) := by
  set m₁ := (elimIndices n mask).length
  set m₂ := (keptIndices n mask).length
  set N := m₁ + (m₂ + k)
  set G_lin := G.map (linearizeTupleList n mask)
  set H := computeGroebnerBasis (N, G_lin)
  set H_elim := H.filter (elimFilter m₁ N)
  set S_K : Set (Fin n → MvPolynomial (Fin k) K) :=
    {g | g ∈ G.map fun t i ↦ MvPolynomial.map φ (tupleOfMonomialLists k n t i)}
  have hGB_rat : MonomialOrder.lex.IsGroebnerBasis
      (ofMonomialList N '' {h | h ∈ H})
      (Ideal.span (ofMonomialList N '' {g | g ∈ G_lin})) :=
    isGroebnerBasis_computeGroebnerBasis N G_lin
  have hspan_rat : Ideal.span (ofMonomialList N '' {g | g ∈ G_lin}) =
      Ideal.span (ofMonomialList N '' {h | h ∈ H}) :=
    hGB_rat.ideal_eq_span
  have hspan_K : Ideal.span (MvPolynomial.map φ '' (ofMonomialList N '' {g | g ∈ G_lin})) =
      Ideal.span (MvPolynomial.map φ '' (ofMonomialList N '' {h | h ∈ H})) := by
    rw [← Ideal.map_span, ← Ideal.map_span, hspan_rat]
  have hGB_H_rat : MonomialOrder.lex.IsGroebnerBasis
      (ofMonomialList N '' {h | h ∈ H})
      (Ideal.span (ofMonomialList N '' {h | h ∈ H})) := by
    rwa [hspan_rat] at hGB_rat
  have hGB_K : MonomialOrder.lex.IsGroebnerBasis
      (MvPolynomial.map φ '' (ofMonomialList N '' {h | h ∈ H}))
      (Ideal.span (MvPolynomial.map φ '' (ofMonomialList N '' {g | g ∈ G_lin}))) := by
    rw [hspan_K]
    exact isGroebnerBasis_map_of_field MonomialOrder.lex φ hGB_H_rat
  have helim_K :
      (Ideal.span (MvPolynomial.map φ '' (ofMonomialList N '' {g | g ∈ G_lin}))).comap
        (rename (R := K) (Fin.natAdd m₁ : Fin (m₂ + k) → Fin (m₁ + (m₂ + k)))) =
      Ideal.span (rename (Fin.natAdd m₁) ⁻¹'
        (MvPolynomial.map φ '' (ofMonomialList N '' {h | h ∈ H}))) :=
    hGB_K.comap_rename_finNatAdd_eq_span
  have hpre :
      rename (Fin.natAdd m₁) ⁻¹' (MvPolynomial.map φ '' (ofMonomialList N '' {h | h ∈ H})) =
      (fun p ↦ MvPolynomial.map φ (ofMonomialList (m₂ + k) (dropElimVars m₁ p))) ''
        {p | p ∈ H_elim} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, H_elim, List.mem_filter]
    constructor
    · rintro ⟨_, ⟨p, hpH, rfl⟩, hq⟩
      have hrat_mem : ofMonomialList N p ∈ Set.range (rename (R := ℚ) (Fin.natAdd m₁)) := by
        rw [← elimFilter_eq_true_iff m₁ (m₂ + k) p]
        by_contra hfalse
        have hnot : ¬ ∀ t ∈ p, polyCoeff N p t.1 ≠ 0 → ∀ j < m₁, t.1.getD j 0 = 0 := by
          intro hall; apply hfalse
          simp only [elimFilter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
            List.mem_range, beq_iff_eq]
          intro t ht
          by_cases h0 : polyCoeff N p t.1 = 0
          · exact Or.inl h0
          · exact Or.inr (hall t ht h0)
        push Not at hnot
        obtain ⟨t, ht, hpc, j, hj, htj⟩ := hnot
        have hcoeff_ne : (ofMonomialList N p).coeff (ofExp N t.1) ≠ 0 := by
          rwa [← polyCoeff_eq_coeff]
        have hmap_ne : (MvPolynomial.map φ (ofMonomialList N p)).coeff (ofExp N t.1) ≠ 0 := by
          rw [coeff_map]
          exact fun h0 ↦ hcoeff_ne (φ.injective (h0.trans (map_zero φ).symm))
        rw [hq] at hmap_ne
        apply hmap_ne
        refine coeff_rename_eq_zero _ _ _ fun u hu ↦ ?_
        exfalso
        have hstep := congrArg (· (Fin.castAdd (m₂ + k) ⟨j, hj⟩)) hu
        rw [Finsupp.mapDomain_of_notMem_range] at hstep
        · exact htj (by simpa [ofExp] using hstep.symm)
        · rintro ⟨r, hr⟩
          have hv := congrArg Fin.val hr
          dsimp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
      have hp_filt : elimFilter m₁ N p = true :=
        (elimFilter_eq_true_iff m₁ (m₂ + k) p).2 hrat_mem
      refine ⟨p, ⟨hpH, hp_filt⟩, ?_⟩
      apply rename_injective _ (Fin.natAdd_injective (m₂ + k) m₁)
      rw [← map_rename, rename_natAdd_dropElimVars_of_elimFilter m₁ (m₂ + k) p hp_filt, hq]
    · rintro ⟨p, ⟨hpH, hp_filt⟩, rfl⟩
      refine ⟨ofMonomialList N p, ⟨p, hpH, rfl⟩, ?_⟩
      rw [← map_rename, rename_natAdd_dropElimVars_of_elimFilter m₁ (m₂ + k) p hp_filt]
  have hGset : MvPolynomial.map φ '' (ofMonomialList N '' {g | g ∈ G_lin}) =
      rename (varBlockEquiv m₁ m₂ k) ''
        (rename (partitionVarEquiv (σ := Fin k) (maskEquiv n mask)) '' (linearize '' S_K)) := by
    ext F
    simp only [Set.mem_image, Set.mem_ofPred_eq, G_lin, S_K, List.mem_map]
    constructor
    · rintro ⟨_, ⟨_, ⟨t, htG, rfl⟩, rfl⟩, rfl⟩
      refine ⟨rename (partitionVarEquiv (σ := Fin k) (maskEquiv n mask))
          (linearize fun i ↦ MvPolynomial.map φ (tupleOfMonomialLists k n t i)),
        ⟨linearize fun i ↦ MvPolynomial.map φ (tupleOfMonomialLists k n t i),
          ⟨fun i ↦ MvPolynomial.map φ (tupleOfMonomialLists k n t i), ⟨t, htG, rfl⟩, rfl⟩, rfl⟩,
        ?_⟩
      rw [ofMonomialList_linearizeTupleList, map_rename, map_rename, map_linearize]
    · rintro ⟨_, ⟨_, ⟨_, ⟨t, htG, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨ofMonomialList N (linearizeTupleList n mask t),
        ⟨linearizeTupleList n mask t, ⟨t, htG, rfl⟩, rfl⟩, ?_⟩
      rw [ofMonomialList_linearizeTupleList, map_rename, map_rename, map_linearize]
  have hcomap_sum :
      (Ideal.span
        (rename (partitionVarEquiv (σ := Fin k) (maskEquiv n mask)) '' (linearize '' S_K))).comap
        (rename (R := K) (Sum.inr : Fin m₂ ⊕ Fin k → Fin m₁ ⊕ (Fin m₂ ⊕ Fin k))) =
      Ideal.span
        ((fun p ↦ rename finSumFinEquiv.symm
          (MvPolynomial.map φ (ofMonomialList (m₂ + k) (dropElimVars m₁ p)))) ''
          {p | p ∈ H_elim}) := by
    rw [comap_rename_inr_eq_comap_varBlock, ← hGset, helim_K, hpre, comap_rename_equiv_span,
      ← Set.image_comp]
    rfl
  have hmain := restrictedSubmodule_span_eq_span_extractLinear (maskEquiv n mask) S_K _ hcomap_sum
  change Submodule.span (MvPolynomial (Fin k) K) _ =
    restrictedSubmodule (maskEquiv n mask) (Submodule.span (MvPolynomial (Fin k) K) S_K)
  rw [hmain]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, computeRestrictedBasisLists, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨rename finSumFinEquiv.symm
        (MvPolynomial.map φ (ofMonomialList (m₂ + k) (dropElimVars m₁ p))),
      ⟨p, hp, rfl⟩, ?_⟩
    funext i₂
    rw [← map_rename, extractLinear_map, ← tupleOfMonomialLists_extractLinearList]
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨extractLinearList m₂ (dropElimVars m₁ p), ⟨p, hp, rfl⟩, ?_⟩
    funext i₂
    rw [← map_rename, extractLinear_map, ← tupleOfMonomialLists_extractLinearList]

/-- Over `ℚ`, the submodule spanned by the tuples returned by
`computeRestrictedBasisLists (k, n, mask, G)` equals
`restrictedSubmodule (maskEquiv n mask) (polySpanOfList (G.map (tupleOfMonomialLists k n)))`. -/
theorem span_computeRestrictedBasisLists_eq_restrictedSubmodule (k n : ℕ) (mask : List Bool)
    (G : List (List (List (List ℕ × ℚ)))) :
    Submodule.span (MvPolynomial (Fin k) ℚ)
      (tupleOfMonomialLists k (keptIndices n mask).length ''
        {t | t ∈ computeRestrictedBasisLists (k, n, mask, G)}) =
      restrictedSubmodule (maskEquiv n mask)
        (polySpanOfList (G.map (tupleOfMonomialLists k n))) := by
  have h := span_map_computeRestrictedBasisLists_eq_restrictedSubmodule (RingHom.id ℚ) k n mask G
  simp only [MvPolynomial.map_id] at h
  rw [polySpanOfList_def] at h
  convert h using 2
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]

/-- Over `ℝ`, the submodule `polySpanRealOfLists` generated by
`computeRestrictedBasisLists (k, n, mask, G)` equals
`restrictedSubmodule (maskEquiv n mask) (polySpanRealOfLists k n G)`. -/
theorem span_real_computeRestrictedBasisLists_eq_restrictedSubmodule (k n : ℕ) (mask : List Bool)
    (G : List (List (List (List ℕ × ℚ)))) :
    polySpanRealOfLists k (keptIndices n mask).length
      (computeRestrictedBasisLists (k, n, mask, G)) =
      restrictedSubmodule (maskEquiv n mask) (polySpanRealOfLists k n G) :=
  span_map_computeRestrictedBasisLists_eq_restrictedSubmodule (algebraMap ℚ ℝ) k n mask G

end ComputableRestrictedBasis

end MvPolynomial
