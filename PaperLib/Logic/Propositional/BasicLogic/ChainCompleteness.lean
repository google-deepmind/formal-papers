module

public import PaperLib.Logic.Propositional.BasicLogic.ChangEmbedding
public import PaperLib.Logic.Propositional.BasicLogic.Filter
public import PaperLib.Logic.Propositional.BasicLogic.LindenbaumAlgebra
public import PaperLib.Logic.Propositional.BasicLogic.PosetProduct

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Zorn

/-!
# Prime Filters, BL-Chain Completeness, Wajsberg Decomposition, and Finite Poset Completeness

This module completes the algebraic and poset-product completeness theory of Hájek's Basic Logic
(`BLAlgebra`, `BLFormula`, and `BLProvable`). We introduce prime filters `BLAlgebra.IsPrimeFilter`
and filter adjunction `BLAlgebra.filterAdjoin`, characterize totally ordered filter quotients via
implicative prelinearity (`BLAlgebra.IsFilter.filterQuotient_total_iff`), prove the prime filter
extension theorem (`BLAlgebra.exists_primeFilter_notMem`) via Zorn's lemma, and deduce BL-chain
completeness (`BLProvable.iff_forall_blChain_evalBL_eq_one` and its universe-lifted variant).

We then develop the Aglianò–Montagna Wajsberg component decomposition on any BL-chain `C` via the
BL-chain residuation dichotomy (`BLAlgebra.resid_eq_or_resid_resid_eq`) and equational convexity
(`BLAlgebra.resid_eq_of_le_of_resid_eq`). The Wajsberg equivalence relation `BLAlgebra.wajsbergRel`
induces a linearly ordered quotient `BLAlgebra.WajsbergComponent C` whose components behave as an
ordinal sum under multiplication and residuation, and each `z < 1` determines a bounded
sub-MV-chain `BLAlgebra.WajsbergInterval C z`. Combining syntactic compactness, finite Wajsberg
decomposition, Chang's finite embedding (`BLAlgebra.exists_unitInterval_embedding_of_finset`),
and order congruence (`PosetProduct.orderCongrConst`), we establish the Busaniche–Montagna finite
linear poset product completeness theorem over `TAlgebra TNorm.lukasiewicz`.

## Main declarations

- `BLAlgebra.IsPrimeFilter`, `BLAlgebra.isPrimeFilter_def`, `BLAlgebra.isPrimeFilter_iff`,
  `BLAlgebra.IsPrimeFilter.isProperFilter`, `BLAlgebra.IsPrimeFilter.sup_mem_iff`: prime filter
  predicate and characterization.
- `BLAlgebra.IsFilter.filterQuotient_total_iff`, `BLAlgebra.sup_pow_eq_one`,
  `BLAlgebra.filterAdjoin`, `BLAlgebra.exists_primeFilter_notMem`: totality criterion on filter
  quotients, power-join preservation, and the prime filter theorem.
- `BLProvable.iff_forall_blChain_evalBL_eq_one`,
  `BLProvable.iff_forall_blChain_evalBL_eq_one_ulift`: soundness and completeness of `BLProvable`
  with respect to nontrivial BL-chains.
- `BLAlgebra.resid_eq_or_resid_resid_eq`, `BLAlgebra.resid_eq_of_le_of_resid_eq`: BL-chain
  residuation dichotomy and equational convexity.
- `BLAlgebra.wajsbergRel`, `BLAlgebra.wajsbergSetoid`, `BLAlgebra.WajsbergComponent`,
  `BLAlgebra.WajsbergComponent.instLinearOrder`, `BLAlgebra.WajsbergComponent.mk_mul`: Wajsberg
  equivalence classes, linear order on components, and ordinal-sum multiplication/residuation laws.
- `BLAlgebra.WajsbergInterval`, `BLAlgebra.WajsbergInterval.instBLAlgebra`,
  `BLAlgebra.WajsbergInterval.isMVAlgebra`: bounded sub-MV-chain intervals inside a BL-chain.
- `BLFormula.subformulas`, `BLProvable.exists_finset_subset`,
  `BLProvable.exists_finite_posetProduct_lukasiewicz_countermodel`,
  `BLProvable.iff_forall_finite_posetProduct_lukasiewicz`,
  `BLProvable.iff_forall_posetProduct_lukasiewicz`,
  `BLProvable.iff_forall_empty_finite_posetProduct_lukasiewicz`,
  `BLProvable.iff_forall_empty_posetProduct_lukasiewicz`: syntactic compactness and finite linear
  poset-product completeness over `TAlgebra TNorm.lukasiewicz`.

## References

* Andrew Lewis-Smith, *A Kripke Semantics for Hajek's BL*, arXiv:2308.04518 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section PrimeFiltersAndChainCompleteness

namespace BLAlgebra

section PrimeFilters

variable {L : Type*} [BLAlgebra L]

/-- A subset `F` of a BL-algebra `L` is a prime filter if `F` is a proper filter and whenever
`a ⊔ b ∈ F`, either `a ∈ F` or `b ∈ F`. -/
@[expose]
def IsPrimeFilter (F : Set L) : Prop :=
  IsProperFilter F ∧ ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F

/-- Definitional unfolding of `BLAlgebra.IsPrimeFilter`. -/
lemma isPrimeFilter_def (F : Set L) :
    IsPrimeFilter F = (IsProperFilter F ∧ ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F) := rfl

/-- Characterization of `BLAlgebra.IsPrimeFilter` via properness and join-primality. -/
@[grind =]
lemma isPrimeFilter_iff {F : Set L} :
    IsPrimeFilter F ↔ IsProperFilter F ∧ ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F := Iff.rfl

/-- Every prime filter of a BL-algebra is a proper filter. -/
lemma IsPrimeFilter.isProperFilter {F : Set L} (hF : IsPrimeFilter F) : IsProperFilter F := hF.1

/-- Every prime filter of a BL-algebra is a filter. -/
lemma IsPrimeFilter.isFilter {F : Set L} (hF : IsPrimeFilter F) : IsFilter F := hF.1.isFilter

/-- In a prime filter `F` of a BL-algebra, `a ⊔ b ∈ F` if and only if `a ∈ F ∨ b ∈ F`. -/
lemma IsPrimeFilter.sup_mem_iff {F : Set L} (hF : IsPrimeFilter F) (a b : L) :
    a ⊔ b ∈ F ↔ a ∈ F ∨ b ∈ F :=
  ⟨hF.2 a b, fun h ↦ h.elim (fun ha ↦ hF.isFilter.sup_mem_left ha b)
    (fun hb ↦ hF.isFilter.sup_mem_right a hb)⟩

/-- For any filter `F` of a BL-algebra `L`, the quotient `FilterQuotient F hF` is totally ordered
if and only if `(a ↠ b) ∈ F ∨ (b ↠ a) ∈ F` for all `a, b : L`. -/
theorem IsFilter.filterQuotient_total_iff {F : Set L} (hF : IsFilter F) :
    Std.Total (α := FilterQuotient F hF) (· ≤ ·) ↔ ∀ a b : L, (a ↠ b) ∈ F ∨ (b ↠ a) ∈ F := by
  constructor
  · intro htot a b
    have h := htot.total (FilterQuotient.mk F hF a) (FilterQuotient.mk F hF b)
    rwa [FilterQuotient.mk_le_mk_iff, FilterQuotient.mk_le_mk_iff] at h
  · exact fun h ↦ ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦ h a b⟩

private lemma pow_sup_eq_one {x y : L} (h : x ⊔ y = 1) (m : ℕ) : x ^ m ⊔ y = 1 := by
  induction m with
  | zero => rw [pow_zero, one_eq_top, top_sup_eq]
  | succ k ih =>
    have hmul : (x ^ k ⊔ y) * (x ⊔ y) = 1 := by rw [ih, h, one_mul]
    have hle : (x ^ k ⊔ y) * (x ⊔ y) ≤ x ^ (k + 1) ⊔ y := by
      rw [sup_mul, mul_sup, mul_sup, pow_succ]
      refine sup_le (sup_le le_sup_left ((mul_le_right (x ^ k) y).trans le_sup_right))
        (sup_le ((mul_le_left y x).trans le_sup_right) ((mul_le_left y y).trans le_sup_right))
    exact one_le_iff.mp (hmul ▸ hle)

/-- In any BL-algebra, if `x ⊔ y = 1`, then `x ^ n ⊔ y ^ n = 1` for every `n : ℕ`. -/
theorem sup_pow_eq_one {x y : L} (h : x ⊔ y = 1) (n : ℕ) : x ^ n ⊔ y ^ n = 1 := by
  have h₁ : y ⊔ x ^ n = 1 := (sup_comm y (x ^ n)).trans (pow_sup_eq_one h n)
  exact (sup_comm (x ^ n) (y ^ n)).trans (pow_sup_eq_one h₁ n)

private lemma pow_add_le_pow_left (x : L) (n m : ℕ) : x ^ (n + m) ≤ x ^ n := by
  rw [pow_add]; exact mul_le_left (x ^ n) (x ^ m)

/-- Filter adjunction `filterAdjoin P x`: the set of elements above `p * x ^ n` for some `p ∈ P`
and `n : ℕ`. -/
@[expose]
def filterAdjoin (P : Set L) (x : L) : Set L :=
  {z : L | ∃ p ∈ P, ∃ n : ℕ, p * x ^ n ≤ z}

/-- Definitional unfolding of `BLAlgebra.filterAdjoin`. -/
lemma filterAdjoin_def (P : Set L) (x : L) :
    filterAdjoin P x = {z : L | ∃ p ∈ P, ∃ n : ℕ, p * x ^ n ≤ z} := rfl

/-- Membership characterization for `BLAlgebra.filterAdjoin`. -/
@[grind =]
lemma mem_filterAdjoin_iff {P : Set L} {x z : L} :
    z ∈ filterAdjoin P x ↔ ∃ p ∈ P, ∃ n : ℕ, p * x ^ n ≤ z := Iff.rfl

/-- If `P` is a filter of `L`, then `BLAlgebra.filterAdjoin P x` is also a filter of `L`. -/
theorem isFilter_filterAdjoin {P : Set L} (hP : IsFilter P) (x : L) :
    IsFilter (filterAdjoin P x) := by
  refine ⟨⟨1, hP.one_mem, 0, by rw [pow_zero, mul_one]⟩, ?_, ?_⟩
  · rintro a b ⟨p, hp, n, hpa⟩ ⟨q, hq, m, hqb⟩
    refine ⟨p * q, hP.mul_mem hp hq, n + m, ?_⟩
    calc
      p * q * x ^ (n + m) = (p * x ^ n) * (q * x ^ m) := by rw [pow_add, mul_mul_mul_comm]
      _ ≤ a * b := mul_le_mul hpa hqb
  · exact fun _ _ ⟨p, hp, n, hpa⟩ hab ↦ ⟨p, hp, n, hpa.trans hab⟩

/-- Every set `P` is contained in `BLAlgebra.filterAdjoin P x`. -/
lemma subset_filterAdjoin (P : Set L) (x : L) : P ⊆ filterAdjoin P x := fun p hp ↦
  ⟨p, hp, 0, by rw [pow_zero, mul_one]⟩

/-- For any filter `P` of `L`, the adjoined element `x` belongs to `BLAlgebra.filterAdjoin P x`. -/
lemma mem_filterAdjoin {P : Set L} (hP : IsFilter P) (x : L) : x ∈ filterAdjoin P x :=
  ⟨1, hP.one_mem, 1, by rw [pow_one, one_mul]⟩

/-- **Prime Filter Theorem**: for any filter `F` of a BL-algebra `L` and any `a ∉ F`, there exists
a prime filter `P` extending `F` with `a ∉ P` and `(x ↠ y) ∈ P ∨ (y ↠ x) ∈ P` for all `x, y : L`
(so `FilterQuotient P hP` is a nontrivial BL-chain). -/
theorem exists_primeFilter_notMem (F : Set L) (hF : IsFilter F) (a : L) (ha : a ∉ F) :
    ∃ P : Set L, F ⊆ P ∧ a ∉ P ∧ IsPrimeFilter P ∧ ∀ x y : L, (x ↠ y) ∈ P ∨ (y ↠ x) ∈ P := by
  let S : Set (Set L) := {G : Set L | IsFilter G ∧ F ⊆ G ∧ a ∉ G}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch ⟨G₀, hG₀⟩
    refine ⟨⋃₀ c, ⟨⟨⟨G₀, hG₀, (hcS hG₀).1.one_mem⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · rintro x y ⟨G₁, hG₁, hx⟩ ⟨G₂, hG₂, hy⟩
      rcases hch.total hG₁ hG₂ with h₁₂ | h₂₁
      · exact ⟨G₂, hG₂, (hcS hG₂).1.mul_mem (h₁₂ hx) hy⟩
      · exact ⟨G₁, hG₁, (hcS hG₁).1.mul_mem hx (h₂₁ hy)⟩
    · exact fun _ _ ⟨G, hG, hx⟩ hxy ↦ ⟨G, hG, (hcS hG).1.mem_of_le hx hxy⟩
    · exact fun _ hx ↦ ⟨G₀, hG₀, (hcS hG₀).2.1 hx⟩
    · exact fun ⟨G, hG, haG⟩ ↦ (hcS hG).2.2 haG
    · exact fun _ hs ↦ Set.subset_sUnion_of_mem hs
  obtain ⟨P, hFP, hmax⟩ := zorn_subset_nonempty S hchain F ⟨hF, Set.Subset.rfl, ha⟩
  have hP_filt : IsFilter P := hmax.prop.1
  have haP : a ∉ P := hmax.prop.2.2
  have hpre : ∀ x y : L, (x ↠ y) ∈ P ∨ (y ↠ x) ∈ P := by
    intro x y
    by_contra hnot
    rw [not_or] at hnot
    have hadj_a : ∀ z : L, z ∉ P → a ∈ filterAdjoin P z := fun z hz ↦ by
      by_contra ha_not
      have hsub : P ⊆ filterAdjoin P z := subset_filterAdjoin P z
      exact hz (hmax.le_of_ge ⟨isFilter_filterAdjoin hP_filt z, hFP.trans hsub, ha_not⟩ hsub
        (mem_filterAdjoin hP_filt z))
    obtain ⟨p, hp, n, hpn⟩ := hadj_a (x ↠ y) hnot.1
    obtain ⟨q, hq, m, hqm⟩ := hadj_a (y ↠ x) hnot.2
    have hsup : (x ↠ y) ^ (n + m) ⊔ (y ↠ x) ^ (n + m) = 1 :=
      sup_pow_eq_one (resid_sup_resid x y) (n + m)
    have hle₁ : (p * q) * (x ↠ y) ^ (n + m) ≤ a :=
      (mul_le_mul (mul_le_left p q) (pow_add_le_pow_left (x ↠ y) n m)).trans hpn
    have hle₂ : (p * q) * (y ↠ x) ^ (n + m) ≤ a :=
      (mul_le_mul (mul_le_right p q)
        (Nat.add_comm n m ▸ pow_add_le_pow_left (y ↠ x) m n)).trans hqm
    have hpq_le : p * q ≤ a := by
      calc
        p * q = (p * q) * 1 := (mul_one (p * q)).symm
        _ = (p * q) * ((x ↠ y) ^ (n + m) ⊔ (y ↠ x) ^ (n + m)) := by rw [hsup]
        _ = (p * q) * (x ↠ y) ^ (n + m) ⊔ (p * q) * (y ↠ x) ^ (n + m) := mul_sup _ _ _
        _ ≤ a := sup_le hle₁ hle₂
    exact haP (hP_filt.mem_of_le (hP_filt.mul_mem hp hq) hpq_le)
  refine ⟨P, hFP, haP, ⟨⟨hP_filt, fun h0 ↦ haP (hP_filt.mem_of_le h0 (zero_le a))⟩,
    fun x y hxy ↦ ?_⟩, hpre⟩
  rcases hpre x y with h1 | h2
  · exact Or.inr (hP_filt.mem_of_le (hP_filt.mul_mem hxy h1)
      (by rw [sup_mul]; exact sup_le (mul_resid_le x y) (mul_le_left y (x ↠ y))))
  · exact Or.inl (hP_filt.mem_of_le (hP_filt.mul_mem hxy h2)
      (by rw [sup_mul]; exact sup_le (mul_le_left x (y ↠ x)) (mul_resid_le y x)))

/-- Non-vacuity witness: there exists a nontrivial BL-algebra carrying a prime filter. -/
theorem exists_isPrimeFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L), IsPrimeFilter F :=
  ⟨Bool, inferInstance, inferInstance, {true}, by
    refine ⟨⟨isFilter_singleton_one, fun h ↦ by cases h⟩, fun a b h ↦ ?_⟩
    cases a <;> cases b <;> simp at h ⊢⟩

/-- Non-tautology witness: there exists a proper filter on a nontrivial BL-algebra that is not
prime. -/
theorem exists_not_isPrimeFilter :
    ∃ (L : Type) (_ : BLAlgebra L) (_ : Nontrivial L) (F : Set L),
      IsProperFilter F ∧ ¬ IsPrimeFilter F :=
  ⟨Bool × Bool, inferInstance, inferInstance, {(true, true)},
    ⟨isFilter_singleton_one, fun h ↦ by cases h⟩, fun h ↦ by
      rcases h.2 (true, false) (false, true) rfl with h1 | h1 <;> simp at h1⟩

end PrimeFilters

end BLAlgebra

section ChainCompletenessTheorems

open BLAlgebra BLFormula

/-- **BL-Chain Completeness**: `Γ ⊢ φ` holds if and only if `φ` evaluates to `1` in every
nontrivial BL-chain `C` (in the same universe as `P`) under every atomic valuation modeling `Γ`. -/
theorem BLProvable.iff_forall_blChain_evalBL_eq_one.{u} {P : Type u} {Γ : Set (BLFormula P)}
    {φ : BLFormula P} :
    BLProvable Γ φ ↔
      ∀ (C : Type u) [BLAlgebra C] [Std.Total (α := C) (· ≤ ·)] [Nontrivial C] (v : P → C),
        (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h _ _ _ _ v hΓ ↦ h.evalBL_eq_one v hΓ, fun h ↦ ?_⟩
  by_contra hnot
  have hnot1 : LindenbaumAlgebra.mk Γ φ ∉ ({1} : Set (LindenbaumAlgebra Γ)) := fun h1 ↦
    hnot (LindenbaumAlgebra.mk_eq_one_iff.mp (Set.mem_singleton_iff.mp h1))
  obtain ⟨Q, _, hφQ, hQprime, hQtot⟩ :=
    exists_primeFilter_notMem ({1} : Set (LindenbaumAlgebra Γ)) isFilter_singleton_one
      (LindenbaumAlgebra.mk Γ φ) hnot1
  let _ : Std.Total (α := FilterQuotient Q hQprime.isFilter) (· ≤ ·) :=
    hQprime.isFilter.filterQuotient_total_iff.mpr hQtot
  let _ : Nontrivial (FilterQuotient Q hQprime.isFilter) :=
    hQprime.isProperFilter.nontrivial_filterQuotient
  let qHom := FilterQuotient.mkHom Q hQprime.isFilter
  let v : P → FilterQuotient Q hQprime.isFilter := fun p ↦ qHom (LindenbaumAlgebra.mk Γ (.atom p))
  have hmod : ∀ ψ ∈ Γ, evalBL v ψ = 1 := fun ψ hψ ↦ by
    rw [← qHom.map_evalBL (fun p ↦ LindenbaumAlgebra.mk Γ (.atom p)) ψ,
      LindenbaumAlgebra.evalBL_mk_atom, LindenbaumAlgebra.mk_eq_one_iff.mpr (BLProvable.ax_mem hψ),
      qHom.map_one]
  have hφ1 := h (FilterQuotient Q hQprime.isFilter) v hmod
  rw [← qHom.map_evalBL (fun p ↦ LindenbaumAlgebra.mk Γ (.atom p)) φ,
    LindenbaumAlgebra.evalBL_mk_atom, FilterQuotient.mkHom_apply, FilterQuotient.mk_eq_one_iff]
    at hφ1
  exact hφQ hφ1

/-- Universe-polymorphic BL-chain soundness and completeness across nontrivial BL-chains in
`Type (max u w)`. -/
theorem BLProvable.iff_forall_blChain_evalBL_eq_one_ulift.{u, w} {P : Type u}
    {Γ : Set (BLFormula P)} {φ : BLFormula P} :
    BLProvable Γ φ ↔
      ∀ (C : Type (max u w)) [BLAlgebra C] [Std.Total (α := C) (· ≤ ·)] [Nontrivial C]
        (v : P → C), (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h _ _ _ _ v hΓ ↦ h.evalBL_eq_one v hΓ, fun h ↦ ?_⟩
  rw [BLProvable.iff_forall_blChain_evalBL_eq_one]
  intro C _ _ _ v hΓ
  let _ : Std.Total (α := ULift.{w, u} C) (· ≤ ·) :=
    ⟨fun a b ↦ total_of (· ≤ ·) a.down b.down⟩
  let upHom := ULift.upBLHom.{w, u} C
  have hmod : ∀ ψ ∈ Γ, evalBL (fun p ↦ upHom (v p)) ψ = 1 := fun ψ hψ ↦ by
    rw [← upHom.map_evalBL v ψ, hΓ ψ hψ, upHom.map_one]
  have hφ := h (ULift.{w, u} C) (fun p ↦ upHom (v p)) hmod
  rw [← upHom.map_evalBL v φ] at hφ
  exact congrArg ULift.down hφ

end ChainCompletenessTheorems

end PrimeFiltersAndChainCompleteness

section WajsbergDecomposition

namespace BLAlgebra

section ChainDichotomyAndConvexity

/-- **BL-Chain Residuation Dichotomy**: in any totally ordered BL-algebra `C`, if `x ≤ y`, then
either `y ↠ x = x` or `(y ↠ x) ↠ x = y`. -/
theorem resid_eq_or_resid_resid_eq {C : Type*} [BLAlgebra C] [Std.Total (α := C) (· ≤ ·)]
    {x y : C} (hxy : x ≤ y) : (y ↠ x) = x ∨ ((y ↠ x) ↠ x) = y := by
  set a := y ↠ x
  set b := a ↠ x
  set c := b ↠ y
  have hyb : y ≤ b := (le_resid_iff a x y).mpr (by rw [mul_comm]; exact (resid_mul_eq_of_le hxy).le)
  have hbx : (b ↠ x) = a :=
    le_antisymm (resid_le_resid_left hyb x) ((le_resid_iff b x a).mpr (mul_resid_le a x))
  have hca : (c ↠ a) = a := by
    conv_lhs => rw [← hbx, resid_resid_eq_mul_resid, resid_mul_eq_of_le hyb]
  have hac : a ≤ c := (le_resid_iff b y a).mpr ((mul_resid_le a x).trans hxy)
  have hca_mul : c * a = a := by
    rw [mul_comm]; conv_lhs => rw [← hca]; exact resid_mul_eq_of_le hac
  rcases total_of (· ≤ ·) c b with hcb | hbc
  · exact Or.inl (le_antisymm (hca_mul ▸ (mul_le_mul_right hcb a).trans (resid_mul_le a x))
      (le_resid x y))
  · right
    have hbc_eq : b = (c ↠ b) := by
      change (a ↠ x) = c ↠ (a ↠ x)
      rw [resid_resid_eq_mul_resid, hca_mul]
    have hcb_mul : c * b = b := by
      calc
        c * b = c * (c ↠ b) := by rw [← hbc_eq]
        _ = c ⊓ b := (inf_eq_mul_resid c b).symm
        _ = b := inf_eq_right.mpr hbc
    rw [← hcb_mul]
    exact resid_mul_eq_of_le hyb

/-- **Equational Convexity**: in any BL-algebra, if `x ≤ u ≤ y` and `y ↠ u = u`, then
`y ↠ x = x`. -/
theorem resid_eq_of_le_of_resid_eq {C : Type*} [BLAlgebra C] {x u y : C}
    (hxu : x ≤ u) (huy : u ≤ y) (hru : (y ↠ u) = u) : (y ↠ x) = x := by
  have huy_mul : u * y = u := by conv_lhs => rw [← hru]; exact resid_mul_eq_of_le huy
  have hzxu : (y ↠ x) ≤ u := hru ▸ resid_le_resid_right hxu y
  calc
    (y ↠ x) = u ⊓ (y ↠ x) := (inf_eq_right.mpr hzxu).symm
    _ = u * (u ↠ (y ↠ x)) := inf_eq_mul_resid u (y ↠ x)
    _ = u * ((u * y) ↠ x) := by rw [resid_resid_eq_mul_resid]
    _ = u * (u ↠ x) := by rw [huy_mul]
    _ = u ⊓ x := (inf_eq_mul_resid u x).symm
    _ = x := inf_eq_right.mpr hxu

end ChainDichotomyAndConvexity

section WajsbergEquivalence

variable {C : Type*} [BLAlgebra C]

/-- Two elements `x, y` of a BL-algebra `C` are Wajsberg-equivalent (`wajsbergRel x y`) if
neither strict inequality has a fixed residuum: `x < y → (y ↠ x) ≠ x` and
`y < x → (x ↠ y) ≠ y`. -/
@[expose]
def wajsbergRel (x y : C) : Prop :=
  (x < y → (y ↠ x) ≠ x) ∧ (y < x → (x ↠ y) ≠ y)

/-- Definitional unfolding of `BLAlgebra.wajsbergRel`. -/
lemma wajsbergRel_def (x y : C) :
    wajsbergRel x y = ((x < y → (y ↠ x) ≠ x) ∧ (y < x → (x ↠ y) ≠ y)) := rfl

/-- Characterization of `BLAlgebra.wajsbergRel x y`. -/
@[grind =]
lemma wajsbergRel_iff {x y : C} :
    wajsbergRel x y ↔ (x < y → (y ↠ x) ≠ x) ∧ (y < x → (x ↠ y) ≠ y) := Iff.rfl

/-- `BLAlgebra.wajsbergRel` is reflexive on any BL-algebra. -/
lemma wajsbergRel_refl (x : C) : wajsbergRel x x :=
  ⟨fun h ↦ (lt_irrefl x h).elim, fun h ↦ (lt_irrefl x h).elim⟩

/-- `BLAlgebra.wajsbergRel` is symmetric on any BL-algebra. -/
lemma wajsbergRel_symm {x y : C} (h : wajsbergRel x y) : wajsbergRel y x :=
  ⟨h.2, h.1⟩

/-- Every element related to `1` by `wajsbergRel` equals `1`. -/
@[simp, grind =]
theorem wajsbergRel_one_iff {x : C} : wajsbergRel x 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ wajsbergRel_refl (1 : C)⟩
  by_contra hx
  exact h.1 (lt_of_le_of_ne (le_one x) hx) (one_resid x)

/-- Left-hand variant of `wajsbergRel_one_iff`: `wajsbergRel 1 x ↔ x = 1`. -/
@[simp, grind =]
theorem wajsbergRel_one_left_iff {x : C} : wajsbergRel 1 x ↔ x = 1 :=
  ⟨fun h ↦ wajsbergRel_one_iff.mp (wajsbergRel_symm h), fun h ↦ h ▸ wajsbergRel_refl (1 : C)⟩

private lemma wajsbergRel_mono_left {x u y : C} (hxu : x ≤ u) (huy : u ≤ y)
    (hxy : wajsbergRel x y) : wajsbergRel x u := by
  refine ⟨fun hx hux ↦ ?_, fun hux ↦ (lt_irrefl x (hxu.trans_lt hux)).elim⟩
  have hle : (y ↠ x) ≤ (u ↠ x) := resid_le_resid_left huy x
  exact hxy.1 (hx.trans_le huy) (le_antisymm (hle.trans hux.le) (le_resid x y))

private lemma wajsbergRel_mono_right {x u y : C} (hxu : x ≤ u) (huy : u ≤ y)
    (hxy : wajsbergRel x y) : wajsbergRel u y := by
  refine ⟨fun hu hyu ↦ ?_, fun hyu ↦ (lt_irrefl u (huy.trans_lt hyu)).elim⟩
  exact hxy.1 (hxu.trans_lt hu) (resid_eq_of_le_of_resid_eq hxu huy hyu)

/-- Order-convexity of Wajsberg equivalence classes: if `x ≤ u ≤ v ≤ y` and `wajsbergRel x y`,
then `wajsbergRel u v`. -/
theorem wajsbergRel_of_le_of_le {x u v y : C} (hxu : x ≤ u) (huv : u ≤ v) (hvy : v ≤ y)
    (hxy : wajsbergRel x y) : wajsbergRel u v :=
  wajsbergRel_mono_left huv hvy (wajsbergRel_mono_right hxu (huv.trans hvy) hxy)

private lemma wajsbergRel_trans_lt [Std.Total (α := C) (· ≤ ·)] {x y z : C}
    (hxy : x < y) (hyz : y < z) (h1 : wajsbergRel x y) (h2 : wajsbergRel y z) :
    (z ↠ x) ≠ x := by
  intro hzx
  set u := y ↠ x
  set w := z ↠ y
  have hux_eq : (u ↠ x) = y := (resid_eq_or_resid_resid_eq hxy.le).resolve_left (h1.1 hxy)
  have hzu : (z ↠ u) = u := by change z ↠ (y ↠ x) = u; rw [resid_comm, hzx]
  rcases total_of (· ≤ ·) z u with hzu_le | huz_le
  · have hyx : y ≤ x := calc
      y = (u ↠ x) := hux_eq.symm
      _ ≤ (z ↠ x) := resid_le_resid_left hzu_le x
      _ = x := hzx
    exact hxy.not_ge hyx
  · have huz_mul : u * z = u := by conv_lhs => rw [← hzu]; exact resid_mul_eq_of_le huz_le
    have hwu_mul : w * u = x := by
      calc
        w * u = w * (u * z) := by rw [huz_mul]
        _ = u * (w * z) := mul_left_comm w u z
        _ = u * y := by rw [resid_mul_eq_of_le hyz.le]
        _ = x := resid_mul_eq_of_le hxy.le
    have hwy : w ≤ y := hux_eq ▸ (le_resid_iff u x w).mpr hwu_mul.le
    exact h2.1 hyz (le_antisymm hwy (le_resid y z))

private lemma wajsbergRel_trans_half [Std.Total (α := C) (· ≤ ·)] {x y z : C}
    (hxy : wajsbergRel x y) (hyz : wajsbergRel y z) (hxz : x < z) : (z ↠ x) ≠ x := by
  rcases total_of (· ≤ ·) y x with hyx | hxy'
  · exact (wajsbergRel_of_le_of_le hyx hxz.le le_rfl hyz).1 hxz
  · rcases eq_or_lt_of_le hxy' with rfl | hxy_lt
    · exact hyz.1 hxz
    · rcases total_of (· ≤ ·) z y with hzy | hyz'
      · exact (wajsbergRel_of_le_of_le le_rfl hxz.le hzy hxy).1 hxz
      · rcases eq_or_lt_of_le hyz' with rfl | hyz_lt
        · exact hxy.1 hxz
        · exact wajsbergRel_trans_lt hxy_lt hyz_lt hxy hyz

/-- `BLAlgebra.wajsbergRel` is transitive on any BL-chain. -/
theorem wajsbergRel_trans [Std.Total (α := C) (· ≤ ·)] {x y z : C}
    (hxy : wajsbergRel x y) (hyz : wajsbergRel y z) : wajsbergRel x z :=
  ⟨fun hxz ↦ wajsbergRel_trans_half hxy hyz hxz,
    fun hzx ↦ wajsbergRel_trans_half (wajsbergRel_symm hyz) (wajsbergRel_symm hxy) hzx⟩

variable (C) in
/-- Equivalence relation (`Setoid`) on a BL-chain `C` induced by `BLAlgebra.wajsbergRel`. -/
@[expose]
def wajsbergSetoid [Std.Total (α := C) (· ≤ ·)] : Setoid C where
  r := wajsbergRel
  iseqv := ⟨wajsbergRel_refl, fun h ↦ wajsbergRel_symm h, fun h₁ h₂ ↦ wajsbergRel_trans h₁ h₂⟩

/-- Definitional unfolding of `BLAlgebra.wajsbergSetoid`. -/
lemma wajsbergSetoid_def [Std.Total (α := C) (· ≤ ·)] :
    (wajsbergSetoid C).r = wajsbergRel := rfl

variable (C) in
/-- Quotient of a BL-chain `C` by Wajsberg equivalence `wajsbergSetoid C` (its chain of
Wajsberg components). -/
@[expose]
def WajsbergComponent [Std.Total (α := C) (· ≤ ·)] : Type _ :=
  Quotient (wajsbergSetoid C)

namespace WajsbergComponent

variable [Std.Total (α := C) (· ≤ ·)]

/-- Canonical quotient map sending an element `x : C` to its Wajsberg component `[x]`. -/
@[expose]
def mk (x : C) : WajsbergComponent C :=
  Quotient.mk (wajsbergSetoid C) x

/-- Definitional unfolding of `WajsbergComponent.mk`. -/
lemma mk_def (x : C) : mk x = Quotient.mk (wajsbergSetoid C) x := rfl

/-- Two Wajsberg components `mk x` and `mk y` are equal if and only if `wajsbergRel x y`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {x y : C} : mk x = mk y ↔ wajsbergRel x y := Quotient.eq

/-- The canonical projection `WajsbergComponent.mk` is surjective. -/
theorem surjective_mk : Function.Surjective (mk : C → WajsbergComponent C) :=
  Quotient.mk_surjective

/-- Top Wajsberg component `mk 1` (the singleton `{1}`). -/
@[expose]
def top : WajsbergComponent C := mk 1

/-- Definitional unfolding of `WajsbergComponent.top`. -/
lemma top_def : (top : WajsbergComponent C) = mk 1 := rfl

private lemma wajsbergLt_resp {x x' y y' : C} (hx : wajsbergRel x x') (hy : wajsbergRel y y')
    (h : x < y ∧ (y ↠ x) = x) : x' < y' ∧ (y' ↠ x') = x' := by
  have hnxy : ¬ wajsbergRel x y := fun hrel ↦ hrel.1 h.1 h.2
  have hnx'y' : ¬ wajsbergRel x' y' := fun hrel ↦
    hnxy (wajsbergRel_trans hx (wajsbergRel_trans hrel (wajsbergRel_symm hy)))
  have hx'y' : x' < y' := by
    by_contra hnot
    have hy'x' : y' ≤ x' := (total_of (· ≤ ·) x' y').resolve_left fun hle ↦
      hnot (lt_of_le_of_ne hle fun heq ↦ hnx'y' (heq ▸ wajsbergRel_refl x'))
    have hx'y : x' < y := by
      by_contra hnot'
      have hyx' : y ≤ x' := (total_of (· ≤ ·) x' y).resolve_left fun hle ↦
        hnot' (lt_of_le_of_ne hle fun heq ↦
          hnxy (wajsbergRel_trans hx (heq ▸ wajsbergRel_refl y)))
      exact hnxy (wajsbergRel_of_le_of_le le_rfl h.1.le hyx' hx)
    exact hnx'y' (wajsbergRel_symm
      (wajsbergRel_of_le_of_le le_rfl hy'x' hx'y.le (wajsbergRel_symm hy)))
  refine ⟨hx'y', ?_⟩
  by_contra hne
  exact hnx'y' ⟨fun _ ↦ hne, fun hlt ↦ (lt_asymm hx'y' hlt).elim⟩

private lemma wajsbergLt_eqv {x x' y y' : C} (hx : wajsbergRel x x')
    (hy : wajsbergRel y y') : (x < y ∧ (y ↠ x) = x) = (x' < y' ∧ (y' ↠ x') = x') :=
  propext ⟨wajsbergLt_resp hx hy, wajsbergLt_resp (wajsbergRel_symm hx) (wajsbergRel_symm hy)⟩

/-- Canonical linear order on `WajsbergComponent C` in which `mk x < mk y ↔ x < y ∧ y ↠ x = x`. -/
noncomputable instance instLinearOrder : LinearOrder (WajsbergComponent C) where
  le := Quotient.lift₂ (fun x y ↦ ¬ (y < x ∧ (x ↠ y) = y)) fun _ _ _ _ hx hy ↦ by
    exact congrArg Not (wajsbergLt_eqv hy hx)
  lt := Quotient.lift₂ (fun x y ↦ x < y ∧ (y ↠ x) = x) fun _ _ _ _ hx hy ↦ by
    exact wajsbergLt_eqv hx hy
  le_refl q := Quotient.inductionOn q fun x h ↦ lt_irrefl x h.1
  le_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z h₁ h₂ h₃ ↦ by
    have hyx : x ≤ y ∨ wajsbergRel x y := by
      rcases total_of (· ≤ ·) x y with hxy | hyx
      · exact Or.inl hxy
      · rcases eq_or_lt_of_le hyx with rfl | hyx_lt
        · exact Or.inl le_rfl
        · exact Or.inr ⟨fun hlt ↦ (lt_asymm hyx_lt hlt).elim, fun _ hres ↦ h₁ ⟨hyx_lt, hres⟩⟩
    have hzy : y ≤ z ∨ wajsbergRel y z := by
      rcases total_of (· ≤ ·) y z with hyz | hzy
      · exact Or.inl hyz
      · rcases eq_or_lt_of_le hzy with rfl | hzy_lt
        · exact Or.inl le_rfl
        · exact Or.inr ⟨fun hlt ↦ (lt_asymm hzy_lt hlt).elim, fun _ hres ↦ h₂ ⟨hzy_lt, hres⟩⟩
    have hxz : ¬ wajsbergRel z x := fun hrel ↦ hrel.1 h₃.1 h₃.2
    rcases hyx with hxy | hxy <;> rcases hzy with hyz | hyz
    · exact h₃.1.not_ge (hxy.trans hyz)
    · exact hxz (wajsbergRel_of_le_of_le le_rfl h₃.1.le hxy (wajsbergRel_symm hyz))
    · exact hxz (wajsbergRel_of_le_of_le hyz h₃.1.le le_rfl (wajsbergRel_symm hxy))
    · exact hxz (wajsbergRel_symm (wajsbergRel_trans hxy hyz))
  le_antisymm q₁ q₂ := by
    rcases surjective_mk q₁ with ⟨x, rfl⟩
    rcases surjective_mk q₂ with ⟨y, rfl⟩
    intro h₁ h₂
    exact Quotient.sound ⟨fun hxy hres ↦ h₂ ⟨hxy, hres⟩, fun hyx hres ↦ h₁ ⟨hyx, hres⟩⟩
  lt_iff_le_not_ge q₁ q₂ := by
    rcases surjective_mk q₁ with ⟨x, rfl⟩
    rcases surjective_mk q₂ with ⟨y, rfl⟩
    exact ⟨fun h ↦ ⟨fun h' ↦ lt_asymm h.1 h'.1, fun hnot ↦ hnot h⟩,
      fun ⟨_, hnot⟩ ↦ by_contra fun hnot' ↦ hnot hnot'⟩
  le_total q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ by
    by_cases h : y < x ∧ (x ↠ y) = y
    · right; intro h'; exact lt_asymm h.1 h'.1
    · left; exact h
  toDecidableLE := Classical.decRel _

/-- Strict order characterization in `WajsbergComponent C`: `mk x < mk y ↔ x < y ∧ (y ↠ x) = x`. -/
@[simp, grind =]
lemma mk_lt_mk_iff {x y : C} : mk x < mk y ↔ x < y ∧ (y ↠ x) = x := Iff.rfl

/-- Weak order characterization in `WajsbergComponent C`:
`mk x ≤ mk y ↔ x ≤ y ∨ wajsbergRel x y`. -/
lemma mk_le_mk_iff {x y : C} : mk x ≤ mk y ↔ x ≤ y ∨ wajsbergRel x y := by
  constructor
  · intro h
    rcases total_of (· ≤ ·) x y with hxy | hyx
    · exact Or.inl hxy
    · rcases eq_or_lt_of_le hyx with rfl | hyx_lt
      · exact Or.inl le_rfl
      · exact Or.inr ⟨fun hlt ↦ (lt_asymm hyx_lt hlt).elim, fun _ hres ↦ h ⟨hyx_lt, hres⟩⟩
  · rintro (hxy | hrel) hlt
    · exact hxy.not_gt hlt.1
    · exact hrel.2 hlt.1 hlt.2

/-- The canonical projection `WajsbergComponent.mk : C → WajsbergComponent C` is monotone. -/
theorem monotone_mk : Monotone (mk : C → WajsbergComponent C) := fun _ _ hxy ↦
  mk_le_mk_iff.mpr (Or.inl hxy)

/-- Every Wajsberg component lies below `WajsbergComponent.top`. -/
lemma le_top (K : WajsbergComponent C) : K ≤ top := by
  obtain ⟨x, rfl⟩ := surjective_mk K
  exact monotone_mk (BLAlgebra.le_one x)

/-- A component `mk x` is strictly below `WajsbergComponent.top` if and only if `x < 1`. -/
@[simp, grind =]
theorem mk_lt_top_iff {x : C} : mk x < top ↔ x < 1 := by
  rw [top_def, mk_lt_mk_iff, one_resid, and_iff_left rfl]

/-- A component `mk x` equals `WajsbergComponent.top` if and only if `x = 1`. -/
@[simp, grind =]
theorem mk_eq_top_iff {x : C} : mk x = top ↔ x = 1 := by
  rw [top_def, mk_eq_mk_iff, wajsbergRel_one_iff]

/-- If `mk x < mk y` in `WajsbergComponent C`, then `x < y`. -/
lemma lt_of_mk_lt {x y : C} (h : mk x < mk y) : x < y := (mk_lt_mk_iff.mp h).1

/-- Ordinal-sum residuation from a higher component to a lower component: `mk x < mk y` implies
`y ↠ x = x`. -/
lemma resid_eq_of_mk_lt {x y : C} (h : mk x < mk y) : (y ↠ x) = x := (mk_lt_mk_iff.mp h).2

/-- Ordinal-sum multiplication between distinct components: `mk x < mk y` implies `x * y = x`. -/
theorem mul_eq_left_of_mk_lt {x y : C} (h : mk x < mk y) : x * y = x := by
  calc
    x * y = (y ↠ x) * y := by rw [resid_eq_of_mk_lt h]
    _ = x := resid_mul_eq_of_le (lt_of_mk_lt h).le

/-- Commuted ordinal-sum multiplication between distinct components: `mk x < mk y` implies
`y * x = x`. -/
theorem mul_eq_right_of_mk_lt {x y : C} (h : mk x < mk y) : y * x = x := by
  rw [mul_comm, mul_eq_left_of_mk_lt h]

/-- Ordinal-sum residuation from a lower component to a higher component: `mk x < mk y` implies
`x ↠ y = 1`. -/
lemma resid_eq_one_of_mk_lt {x y : C} (h : mk x < mk y) : (x ↠ y) = 1 :=
  resid_eq_one_iff.mpr (lt_of_mk_lt h).le

/-- **Component Closedness of Multiplication**: for all `a, b : C`, the Wajsberg component of
`a * b` equals `min (mk a) (mk b)`. -/
theorem mk_mul (a b : C) : mk (a * b) = min (mk a) (mk b) := by
  rcases lt_trichotomy (mk a) (mk b) with hab | heq | hba
  · rw [mul_eq_left_of_mk_lt hab, min_eq_left hab.le]
  · rw [heq, min_self]
    refine le_antisymm (heq ▸ monotone_mk (mul_le_left a b)) ?_
    by_contra hnot
    have hlt : mk (a * b) < mk a := heq ▸ lt_of_not_ge hnot
    have hba_le : b ≤ a * b := (resid_eq_of_mk_lt hlt) ▸ le_resid_mul' b a
    have hab_eq : a * b = b := le_antisymm (mul_le_right a b) hba_le
    rw [hab_eq, heq] at hlt
    exact lt_irrefl (mk b) hlt
  · rw [mul_eq_right_of_mk_lt hba, min_eq_right hba.le]

/-- Within a Wajsberg component (`mk x = mk y`) with `y < x`, the residuum `x ↠ y` lies in the
same component (`mk (x ↠ y) = mk x`). -/
theorem mk_resid_of_mk_eq {x y : C} (hyx : y < x) (hmk : mk x = mk y) : mk (x ↠ y) = mk x := by
  have hrel : wajsbergRel y x := mk_eq_mk_iff.mp hmk.symm
  have hres_eq : ((x ↠ y) ↠ y) = x :=
    (resid_eq_or_resid_resid_eq hyx.le).resolve_left (hrel.1 hyx)
  rcases eq_or_lt_of_le (le_resid y x) with hy_eq | hy_lt
  · rw [← hy_eq, hmk]
  · have hrel' : wajsbergRel y (x ↠ y) :=
      ⟨fun _ ↦ by rw [hres_eq]; exact hyx.ne', fun hlt ↦ (lt_asymm hy_lt hlt).elim⟩
    exact (mk_eq_mk_iff.mpr hrel').symm.trans hmk.symm

end WajsbergComponent

end WajsbergEquivalence

section BoundedSubMVChain

/-- Bounded Wajsberg interval `WajsbergInterval C z` associated with `z : C`, consisting of `1`
together with all elements `x ≥ z` in the Wajsberg component of `z`. -/
@[ext]
structure WajsbergInterval (C : Type*) [BLAlgebra C] (z : C) where
  /-- Underlying element of the BL-chain `C`. -/
  val : C
  /-- Membership invariant: either `1` or in the Wajsberg component of `z` with `z ≤ val`. -/
  mem' : val = 1 ∨ (wajsbergRel val z ∧ z ≤ val)

namespace WajsbergInterval

section ZeroAndNontrivial

variable {C : Type*} [BLAlgebra C] {z : C}

/-- Every element `a : WajsbergInterval C z` satisfies `z ≤ a.val`. -/
lemma le_val (a : WajsbergInterval C z) : z ≤ a.val := by
  rcases a.mem' with h1 | ⟨_, hz⟩
  · exact h1 ▸ le_one z
  · exact hz

/-- Zero element `0 := z` in `WajsbergInterval C z`. -/
instance instZero : Zero (WajsbergInterval C z) where
  zero := ⟨z, Or.inr ⟨wajsbergRel_refl z, le_rfl⟩⟩

/-- The underlying value of `0 : WajsbergInterval C z` is `z`. -/
@[simp, grind =]
lemma val_zero : (0 : WajsbergInterval C z).val = z := rfl

/-- Whenever `z < 1`, the bounded Wajsberg interval `WajsbergInterval C z` is nontrivial. -/
theorem nontrivial_of_lt_one (hz : z < 1) : Nontrivial (WajsbergInterval C z) :=
  ⟨⟨0, ⟨1, Or.inl rfl⟩, fun h ↦ hz.ne (congrArg val h)⟩⟩

end ZeroAndNontrivial

section AlgebraicInstances

variable {C : Type*} [BLAlgebra C] [Std.Total (α := C) (· ≤ ·)] {z : C}

private lemma mem_sup (a b : WajsbergInterval C z) :
    (a.val ⊔ b.val) = 1 ∨ (wajsbergRel (a.val ⊔ b.val) z ∧ z ≤ a.val ⊔ b.val) := by
  rcases total_of (· ≤ ·) a.val b.val with hab | hba
  · rw [sup_eq_right.mpr hab]; exact b.mem'
  · rw [sup_eq_left.mpr hba]; exact a.mem'

private lemma mem_inf (a b : WajsbergInterval C z) :
    (a.val ⊓ b.val) = 1 ∨ (wajsbergRel (a.val ⊓ b.val) z ∧ z ≤ a.val ⊓ b.val) := by
  rcases total_of (· ≤ ·) a.val b.val with hab | hba
  · rw [inf_eq_left.mpr hab]; exact a.mem'
  · rw [inf_eq_right.mpr hba]; exact b.mem'

/-- Lattice structure on `WajsbergInterval C z` inherited from `C`. -/
instance instLattice : Lattice (WajsbergInterval C z) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := WajsbergInterval.ext (le_antisymm h₁ h₂)
  sup a b := ⟨a.val ⊔ b.val, by exact mem_sup a b⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.val ⊓ b.val, by exact mem_inf a b⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- Bounded-order structure on `WajsbergInterval C z` with bottom `z` and top `1`. -/
instance instBoundedOrder : BoundedOrder (WajsbergInterval C z) where
  top := ⟨1, Or.inl rfl⟩
  le_top a := BLAlgebra.le_one a.val
  bot := ⟨z, Or.inr ⟨wajsbergRel_refl z, le_rfl⟩⟩
  bot_le a := a.le_val

private lemma mem_mul (a b : WajsbergInterval C z) :
    ((a.val * b.val) ⊔ z) = 1 ∨
      (wajsbergRel ((a.val * b.val) ⊔ z) z ∧ z ≤ (a.val * b.val) ⊔ z) := by
  rcases total_of (· ≤ ·) (a.val * b.val) z with hle | hge
  · rw [sup_eq_right.mpr hle]; exact Or.inr ⟨wajsbergRel_refl z, le_rfl⟩
  · rw [sup_eq_left.mpr hge]
    rcases a.mem' with ha1 | ⟨ha_rel, _⟩
    · rw [ha1, one_mul]; exact b.mem'
    · rcases b.mem' with hb1 | ⟨hb_rel, _⟩
      · rw [hb1, mul_one]; exact Or.inr ⟨ha_rel, a.le_val⟩
      · have hmk : WajsbergComponent.mk (a.val * b.val) = WajsbergComponent.mk z := by
          rw [WajsbergComponent.mk_mul, WajsbergComponent.mk_eq_mk_iff.mpr ha_rel,
            WajsbergComponent.mk_eq_mk_iff.mpr hb_rel, min_self]
        exact Or.inr ⟨WajsbergComponent.mk_eq_mk_iff.mp hmk, hge⟩

/-- Commutative monoid structure on `WajsbergInterval C z` with truncated multiplication
`(a.val * b.val) ⊔ z` and identity `1`. -/
instance instCommMonoid : CommMonoid (WajsbergInterval C z) where
  mul a b := ⟨(a.val * b.val) ⊔ z, by exact mem_mul a b⟩
  mul_assoc a b c := by
    apply WajsbergInterval.ext
    change (((a.val * b.val) ⊔ z) * c.val) ⊔ z = (a.val * ((b.val * c.val) ⊔ z)) ⊔ z
    rw [sup_mul, mul_sup, sup_assoc, sup_assoc,
      sup_eq_right.mpr (mul_le_left z c.val), sup_eq_right.mpr (mul_le_right a.val z),
      _root_.mul_assoc]
  one := ⟨1, Or.inl rfl⟩
  one_mul a := WajsbergInterval.ext <| by
    change (1 * a.val) ⊔ z = a.val; rw [one_mul, sup_eq_left.mpr a.le_val]
  mul_one a := WajsbergInterval.ext <| by
    change (a.val * 1) ⊔ z = a.val; rw [mul_one, sup_eq_left.mpr a.le_val]
  mul_comm a b := WajsbergInterval.ext <| by
    change (a.val * b.val) ⊔ z = (b.val * a.val) ⊔ z; rw [_root_.mul_comm a.val b.val]

private lemma mem_resid (a b : WajsbergInterval C z) :
    (a.val ↠ b.val) = 1 ∨ (wajsbergRel (a.val ↠ b.val) z ∧ z ≤ a.val ↠ b.val) := by
  have hzr : z ≤ a.val ↠ b.val := b.le_val.trans (le_resid b.val a.val)
  rcases total_of (· ≤ ·) a.val b.val with hab | hba
  · exact Or.inl (resid_eq_one_iff.mpr hab)
  · rcases eq_or_lt_of_le hba with heq | hba_lt
    · exact Or.inl (heq ▸ resid_self a.val)
    · have hb1 : b.val ≠ 1 := fun hb ↦ hba_lt.not_ge (hb ▸ BLAlgebra.le_one a.val)
      have hb_rel : wajsbergRel b.val z := (b.mem'.resolve_left hb1).1
      rcases eq_or_lt_of_le (BLAlgebra.le_one a.val) with ha1 | ha_lt
      · rw [ha1, one_resid]; exact Or.inr ⟨hb_rel, b.le_val⟩
      · have ha_rel : wajsbergRel a.val z := (a.mem'.resolve_left ha_lt.ne).1
        have hmk : WajsbergComponent.mk a.val = WajsbergComponent.mk b.val :=
          (WajsbergComponent.mk_eq_mk_iff.mpr ha_rel).trans
            (WajsbergComponent.mk_eq_mk_iff.mpr hb_rel).symm
        have hres_mk : WajsbergComponent.mk (a.val ↠ b.val) = WajsbergComponent.mk z :=
          (WajsbergComponent.mk_resid_of_mk_eq hba_lt hmk).trans
            (WajsbergComponent.mk_eq_mk_iff.mpr ha_rel)
        exact Or.inr ⟨WajsbergComponent.mk_eq_mk_iff.mp hres_mk, hzr⟩

/-- Canonical `BLAlgebra` structure on `WajsbergInterval C z` with truncated multiplication and
inherited residuation `a.val ↠ b.val`. -/
instance instBLAlgebra : BLAlgebra (WajsbergInterval C z) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid a b := ⟨a.val ↠ b.val, by exact mem_resid a b⟩
  le_resid_iff a b c := by
    change c.val ≤ a.val ↠ b.val ↔ (c.val * a.val) ⊔ z ≤ b.val
    rw [sup_le_iff, and_iff_left b.le_val, le_resid_iff]
  inf_eq_mul_resid a b := WajsbergInterval.ext <| by
    change a.val ⊓ b.val = (a.val * (a.val ↠ b.val)) ⊔ z
    rw [← inf_eq_mul_resid, sup_eq_left.mpr (le_inf a.le_val b.le_val)]
  resid_sup_resid a b := WajsbergInterval.ext <| by
    change (a.val ↠ b.val) ⊔ (b.val ↠ a.val) = 1
    exact resid_sup_resid a.val b.val

/-- Underlying-value characterization of `≤` in `WajsbergInterval C z`. -/
@[simp, grind =]
lemma val_le_val_iff {a b : WajsbergInterval C z} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

/-- Underlying-value characterization of `<` in `WajsbergInterval C z`. -/
@[simp, grind =]
lemma val_lt_val_iff {a b : WajsbergInterval C z} : a.val < b.val ↔ a < b := Iff.rfl

/-- The underlying value of `1 : WajsbergInterval C z` is `1`. -/
@[simp, grind =]
lemma val_one : (1 : WajsbergInterval C z).val = 1 := rfl

/-- The underlying value of `⊥ : WajsbergInterval C z` is `z`. -/
@[simp, grind =]
lemma val_bot : (⊥ : WajsbergInterval C z).val = z := rfl

/-- The underlying value of `⊤ : WajsbergInterval C z` is `1`. -/
@[simp, grind =]
lemma val_top : (⊤ : WajsbergInterval C z).val = 1 := rfl

/-- The underlying value of `a ⊓ b` in `WajsbergInterval C z` is `a.val ⊓ b.val`. -/
@[simp, grind =]
lemma val_inf (a b : WajsbergInterval C z) : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- The underlying value of `a ⊔ b` in `WajsbergInterval C z` is `a.val ⊔ b.val`. -/
@[simp, grind =]
lemma val_sup (a b : WajsbergInterval C z) : (a ⊔ b).val = a.val ⊔ b.val := rfl

/-- The underlying value of `a * b` in `WajsbergInterval C z` is `(a.val * b.val) ⊔ z`. -/
@[simp, grind =]
lemma val_mul (a b : WajsbergInterval C z) : (a * b).val = (a.val * b.val) ⊔ z := rfl

/-- The underlying value of `a ↠ b` in `WajsbergInterval C z` is `a.val ↠ b.val`. -/
@[simp, grind =]
lemma val_resid (a b : WajsbergInterval C z) : (a ↠ b).val = (a.val ↠ b.val) := rfl

/-- The underlying value of `BLAlgebra.neg a` in `WajsbergInterval C z` is `a.val ↠ z`. -/
@[simp, grind =]
lemma val_neg (a : WajsbergInterval C z) : (neg a).val = (a.val ↠ z) := rfl

/-- Every bounded Wajsberg interval `WajsbergInterval C z` is totally ordered. -/
instance instIsTotal : Std.Total (α := WajsbergInterval C z) (· ≤ ·) :=
  ⟨fun a b ↦ total_of (· ≤ ·) a.val b.val⟩

/-- Every bounded Wajsberg interval `WajsbergInterval C z` is an involutive BL-algebra
(an MV-chain). -/
theorem isMVAlgebra : IsMVAlgebra (WajsbergInterval C z) := fun a ↦ by
  apply WajsbergInterval.ext
  rw [val_neg, val_neg]
  rcases a.mem' with ha1 | ⟨ha_rel, ha_le⟩
  · rw [ha1, one_resid, resid_self]
  · rcases eq_or_lt_of_le ha_le with hza | hza
    · rw [← hza, resid_self, one_resid]
    · exact (resid_eq_or_resid_resid_eq hza.le).resolve_left (ha_rel.2 hza)

end AlgebraicInstances

end WajsbergInterval

end BoundedSubMVChain

section WajsbergWitnesses

private def finTwoMidSection :
    PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz) :=
  ⟨fun i ↦ if i = 0 then 0 else 1, fun i j hij _ ↦ by
    change (if j = 0 then (0 : TAlgebra TNorm.lukasiewicz) else 1) = 1
    have hj0 : j ≠ 0 := fun hj ↦ by simp [hj] at hij
    simp [hj0]⟩

/-- Concrete multi-component witness: `PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)`
has at least three distinct Wajsberg components (`mk 0 < mk finTwoMidSection < top`). -/
theorem exists_distinct_wajsbergComponent :
    ∃ (C : Type) (_ : BLAlgebra C) (_ : Std.Total (α := C) (· ≤ ·)),
      ∃ x y : C, WajsbergComponent.mk x < WajsbergComponent.mk y ∧
        WajsbergComponent.mk y < WajsbergComponent.top := by
  let C := PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)
  have hm1 : finTwoMidSection 1 = 1 := rfl
  have hz1 : (0 : C) 1 = 0 := rfl
  refine ⟨C, inferInstance, inferInstance, 0, finTwoMidSection, ?_, ?_⟩
  · rw [WajsbergComponent.mk_lt_mk_iff]
    refine ⟨⟨fun i ↦ zero_le _, fun hle ↦ ?_⟩, ?_⟩
    · have h1 := hle 1
      rw [hm1, hz1, le_zero_iff] at h1
      exact zero_ne_one_of_nontrivial h1.symm
    · ext i
      by_cases hi : i = 0
      · subst hi
        rw [PosetProduct.blResid_apply, slopingInf_of_exists]
        · rfl
        · refine ⟨1, by decide, ?_⟩
          rw [hm1, hz1, one_resid]
          exact zero_ne_one_of_nontrivial
      · have hi1 : i = 1 :=
          Fin.ext (by have := i.isLt; have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
        subst hi1
        rw [PosetProduct.blResid_apply, slopingInf_of_forall]
        · rw [hm1, hz1, one_resid]
        · intro v hv
          exfalso; have hv1 : 1 < v.val := hv; have hv2 : v.val < 2 := v.isLt; omega
  · rw [WajsbergComponent.mk_lt_top_iff]
    refine ⟨fun i ↦ le_one _, fun h ↦ ?_⟩
    have h0 := h 0
    change (1 : TAlgebra TNorm.lukasiewicz) ≤ 0 at h0
    exact zero_ne_one_of_nontrivial (le_zero_iff.mp h0).symm

/-- Non-vacuity witness: `WajsbergInterval` at the proper intermediate component
`finTwoMidSection` (`0 < z < 1`) of `PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)`
is a nontrivial MV-chain. -/
theorem exists_nontrivial_wajsbergInterval :
    ∃ (C : Type) (_ : BLAlgebra C) (_ : Std.Total (α := C) (· ≤ ·)) (z : C),
      0 < z ∧ z < 1 ∧ Nontrivial (WajsbergInterval C z) ∧
        IsMVAlgebra (WajsbergInterval C z) := by
  let C := PosetProduct (Fin 2) (fun _ ↦ TAlgebra TNorm.lukasiewicz)
  have hlt1 : finTwoMidSection < (1 : C) := ⟨fun i ↦ le_one _, fun h ↦ by
    have h0 := h 0; change (1 : TAlgebra TNorm.lukasiewicz) ≤ 0 at h0
    exact zero_ne_one_of_nontrivial (le_zero_iff.mp h0).symm⟩
  have h0lt : (0 : C) < finTwoMidSection := ⟨fun i ↦ zero_le _, fun h ↦ by
    have h1 := h 1; change (1 : TAlgebra TNorm.lukasiewicz) ≤ 0 at h1
    exact zero_ne_one_of_nontrivial (le_zero_iff.mp h1).symm⟩
  exact ⟨C, inferInstance, inferInstance, finTwoMidSection, h0lt, hlt1,
    WajsbergInterval.nontrivial_of_lt_one hlt1, WajsbergInterval.isMVAlgebra⟩

end WajsbergWitnesses

end BLAlgebra

end WajsbergDecomposition

section CompactnessAndFinitePosetCompleteness

section SubformulasAndCompactness

namespace BLFormula

variable {P : Type*} [DecidableEq P]

/-- Finite set of all syntactic subformulas of a `BLFormula P`. -/
@[expose]
def subformulas : BLFormula P → Finset (BLFormula P)
  | atom p => {atom p}
  | bot => {bot}
  | conj φ ψ => insert (conj φ ψ) (subformulas φ ∪ subformulas ψ)
  | impl φ ψ => insert (impl φ ψ) (subformulas φ ∪ subformulas ψ)

/-- Subformulas of `atom p` are `{atom p}`. -/
@[simp, grind =]
lemma subformulas_atom (p : P) : (atom p).subformulas = {atom p} := rfl

/-- Subformulas of `bot` are `{bot}`. -/
@[simp, grind =]
lemma subformulas_bot : (bot : BLFormula P).subformulas = {bot} := rfl

/-- Subformulas of `conj φ ψ` are `insert (conj φ ψ) (φ.subformulas ∪ ψ.subformulas)`. -/
@[simp, grind =]
lemma subformulas_conj (φ ψ : BLFormula P) :
    (conj φ ψ).subformulas = insert (conj φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Subformulas of `impl φ ψ` are `insert (impl φ ψ) (φ.subformulas ∪ ψ.subformulas)`. -/
@[simp, grind =]
lemma subformulas_impl (φ ψ : BLFormula P) :
    (impl φ ψ).subformulas = insert (impl φ ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Every formula belongs to its own finset of subformulas. -/
@[simp]
lemma self_mem_subformulas (φ : BLFormula P) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Transitivity of syntactic subformula membership. -/
lemma subformulas_trans {φ ψ χ : BLFormula P} (h₁ : ψ ∈ φ.subformulas)
    (h₂ : χ ∈ ψ.subformulas) : χ ∈ φ.subformulas := by
  induction φ with
  | atom _ | bot =>
    simp only [subformulas_atom, subformulas_bot, Finset.mem_singleton] at h₁
    subst h₁; exact h₂
  | conj _ _ ih₁ ih₂ | impl _ _ ih₁ ih₂ =>
    simp only [subformulas_conj, subformulas_impl, Finset.mem_insert, Finset.mem_union] at h₁
    rcases h₁ with rfl | hL | hR
    · exact h₂
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ih₁ hL))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ih₂ hR))

/-- Left conjunct of a conjunction inside `χ.subformulas` lies in `χ.subformulas`. -/
lemma mem_subformulas_conj_left {φ ψ χ : BLFormula P} (h : conj φ ψ ∈ χ.subformulas) :
    φ ∈ χ.subformulas :=
  subformulas_trans h (Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas φ)))

/-- Right conjunct of a conjunction inside `χ.subformulas` lies in `χ.subformulas`. -/
lemma mem_subformulas_conj_right {φ ψ χ : BLFormula P} (h : conj φ ψ ∈ χ.subformulas) :
    ψ ∈ χ.subformulas :=
  subformulas_trans h (Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas ψ)))

/-- Antecedent of an implication inside `χ.subformulas` lies in `χ.subformulas`. -/
lemma mem_subformulas_impl_left {φ ψ χ : BLFormula P} (h : impl φ ψ ∈ χ.subformulas) :
    φ ∈ χ.subformulas :=
  subformulas_trans h (Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_subformulas φ)))

/-- Consequent of an implication inside `χ.subformulas` lies in `χ.subformulas`. -/
lemma mem_subformulas_impl_right {φ ψ χ : BLFormula P} (h : impl φ ψ ∈ χ.subformulas) :
    ψ ∈ χ.subformulas :=
  subformulas_trans h (Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_subformulas ψ)))

end BLFormula

namespace BLProvable

open BLFormula

/-- **Syntactic Compactness**: every derivation `Γ ⊢ φ` uses only finitely many hypotheses from
`Γ`. -/
theorem exists_finset_subset {P : Type*} {Γ : Set (BLFormula P)} {φ : BLFormula P}
    (h : BLProvable Γ φ) :
    ∃ Δ : Finset (BLFormula P), (Δ : Set (BLFormula P)) ⊆ Γ ∧
      BLProvable (Δ : Set (BLFormula P)) φ := by
  classical
  induction h with
  | @ax_mem ψ hmem => exact ⟨{ψ}, by simpa using hmem, ax_mem (by simp)⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂,
      mp (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | impl_refl α => exact ⟨∅, by simp, impl_refl α⟩
  | impl_trans _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂,
      impl_trans (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | bot_impl α => exact ⟨∅, by simp, bot_impl α⟩
  | impl_top α => exact ⟨∅, by simp, impl_top α⟩
  | conj_comm α β => exact ⟨∅, by simp, conj_comm α β⟩
  | conj_assoc_left α β γ => exact ⟨∅, by simp, conj_assoc_left α β γ⟩
  | conj_assoc_right α β γ => exact ⟨∅, by simp, conj_assoc_right α β γ⟩
  | top_conj α => exact ⟨∅, by simp, top_conj α⟩
  | conj_top_intro α => exact ⟨∅, by simp, conj_top_intro α⟩
  | resid_to_conj _ ih =>
    obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, resid_to_conj hp⟩
  | conj_to_resid _ ih =>
    obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, conj_to_resid hp⟩
  | meet_le_left α β => exact ⟨∅, by simp, meet_le_left α β⟩
  | meet_le_right α β => exact ⟨∅, by simp, meet_le_right α β⟩
  | le_meet _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂,
      le_meet (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | le_join_left α β => exact ⟨∅, by simp, le_join_left α β⟩
  | le_join_right α β => exact ⟨∅, by simp, le_join_right α β⟩
  | join_le _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂,
      join_le (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | prelin α β => exact ⟨∅, by simp, prelin α β⟩
  | iff_intro _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, hΔ₁, hp₁⟩ := ih₁; obtain ⟨Δ₂, hΔ₂, hp₂⟩ := ih₂
    exact ⟨Δ₁ ∪ Δ₂, by rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂,
      iff_intro (hp₁.mono (by simp)) (hp₂.mono (by simp))⟩
  | iff_elim_left _ ih =>
    obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, iff_elim_left hp⟩
  | iff_elim_right _ ih =>
    obtain ⟨Δ, hΔ, hp⟩ := ih; exact ⟨Δ, hΔ, iff_elim_right hp⟩

/-- Syntactic compactness characterization of `BLProvable`: `Γ ⊢ φ` if and only if `Δ ⊢ φ` for
some finite subtheory `Δ ⊆ Γ`. -/
theorem iff_exists_finset_subset {P : Type*} {Γ : Set (BLFormula P)} {φ : BLFormula P} :
    BLProvable Γ φ ↔
      ∃ Δ : Finset (BLFormula P), (Δ : Set (BLFormula P)) ⊆ Γ ∧
        BLProvable (Δ : Set (BLFormula P)) φ :=
  ⟨exists_finset_subset, fun ⟨_, hsub, hp⟩ ↦ hp.mono hsub⟩

end BLProvable

end SubformulasAndCompactness

section FinitePosetCompleteness

open BLAlgebra BLFormula

/-- **Busaniche–Montagna Countermodel Theorem**: every non-provable sequent `Γ ⊬ φ` (for finite
`Γ : Finset (BLFormula P)`) is refuted in a finite linear poset product
`PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz)` with `0 < n`. -/
theorem BLProvable.exists_finite_posetProduct_lukasiewicz_countermodel {P : Type*}
    (Γ : Finset (BLFormula P)) (φ : BLFormula P)
    (hnot : ¬ BLProvable (Γ : Set (BLFormula P)) φ) :
    ∃ n : ℕ, 0 < n ∧
      ∃ v : P → PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz),
        (∀ ψ ∈ Γ, evalBL v ψ = 1) ∧ evalBL v φ ≠ 1 := by
  classical
  have hchain : ∃ (C : Type _) (_ : BLAlgebra C) (_ : Std.Total (α := C) (· ≤ ·))
      (_ : Nontrivial C) (v₀ : P → C),
      (∀ ψ ∈ Γ, evalBL v₀ ψ = 1) ∧ evalBL v₀ φ ≠ 1 := by
    by_contra hnone
    push Not at hnone
    apply hnot
    rw [BLProvable.iff_forall_blChain_evalBL_eq_one]
    exact fun C _ _ _ v₀ hΓ ↦ hnone C inferInstance inferInstance inferInstance v₀ hΓ
  obtain ⟨C, _, _, _, v₀, hv₀Γ, hv₀φ⟩ := hchain
  let Fsub : Finset (BLFormula P) := φ.subformulas ∪ Γ.biUnion BLFormula.subformulas
  let S : Finset C := insert 0 (insert 1 (Fsub.image (evalBL v₀)))
  have h0S : (0 : C) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : C) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hevalS : ∀ ψ ∈ Fsub, evalBL v₀ ψ ∈ S := fun ψ hψ ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hψ))
  let Ks : Finset (WajsbergComponent C) := (S.filter (· < 1)).image WajsbergComponent.mk
  have hKs_ne : Ks.Nonempty := ⟨WajsbergComponent.mk 0,
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h0S, zero_lt_one_of_nontrivial⟩)⟩
  let m : ℕ := Ks.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hKs_ne
  let e : Fin m ≃o Ks := Ks.orderIsoOfFin rfl
  let linC : LinearOrder C := Lattice.toLinearOrder C
  let Sk : Fin m → Finset C := fun k ↦ S.filter (fun x ↦ WajsbergComponent.mk x = (e k).val)
  have hSk_ne : ∀ k : Fin m, (Sk k).Nonempty := fun k ↦ by
    obtain ⟨x, hx, hmk⟩ := Finset.mem_image.mp (e k).property
    exact ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hmk⟩⟩
  let z : Fin m → C := fun k ↦ @Finset.min' C linC (Sk k) (hSk_ne k)
  have hz_mk : ∀ k : Fin m, WajsbergComponent.mk (z k) = (e k).val := fun k ↦
    (Finset.mem_filter.mp (@Finset.min'_mem C linC (Sk k) (hSk_ne k))).2
  have hz_le : ∀ {k : Fin m} {x : C}, x ∈ S → WajsbergComponent.mk x = (e k).val → z k ≤ x :=
    fun {k x} hx hmk ↦ @Finset.min'_le C linC (Sk k) x (Finset.mem_filter.mpr ⟨hx, hmk⟩)
  have he_lt_top : ∀ k : Fin m, (e k).val < WajsbergComponent.top := fun k ↦ by
    obtain ⟨x, hx, hmk⟩ := Finset.mem_image.mp (e k).property
    rw [← hmk, WajsbergComponent.mk_lt_top_iff]
    exact (Finset.mem_filter.mp hx).2
  have hz_lt : ∀ k : Fin m, z k < 1 := fun k ↦
    WajsbergComponent.mk_lt_top_iff.mp ((hz_mk k).symm ▸ he_lt_top k)
  let mkInt (k : Fin m) {x : C} (hmk : WajsbergComponent.mk x = (e k).val) (hx : z k ≤ x) :
      WajsbergInterval C (z k) :=
    ⟨x, Or.inr ⟨WajsbergComponent.mk_eq_mk_iff.mp (hmk.trans (hz_mk k).symm), hx⟩⟩
  let Tk : ∀ k : Fin m, Finset (WajsbergInterval C (z k)) := fun k ↦
    insert ⊤ ((Sk k).attach.image fun x : {y : C // y ∈ Sk k} ↦
      have hx : x.val ∈ S ∧ WajsbergComponent.mk x.val = (e k).val :=
          Finset.mem_filter.mp x.property
      mkInt k hx.2 (@Finset.min'_le C linC (Sk k) x.val x.property))
  have hEmbEx : ∀ k : Fin m, ∃ f : WajsbergInterval C (z k) → TAlgebra TNorm.lukasiewicz,
      f 0 = 0 ∧ f 1 = 1 ∧
      (∀ a ∈ Tk k, ∀ b ∈ Tk k, a < b → f a < f b) ∧
      (∀ a ∈ Tk k, ∀ b ∈ Tk k, f (a ⊓ b) = f a ⊓ f b ∧ f (a ⊔ b) = f a ⊔ f b) ∧
      (∀ a ∈ Tk k, ∀ b ∈ Tk k, f (a * b) = f a * f b ∧ f (a ↠ b) = (f a ↠ f b)) := by
    intro k
    let _ : Nontrivial (WajsbergInterval C (z k)) := WajsbergInterval.nontrivial_of_lt_one (hz_lt k)
    exact exists_unitInterval_embedding_of_finset WajsbergInterval.isMVAlgebra (Tk k)
  let emb : ∀ k : Fin m, WajsbergInterval C (z k) → TAlgebra TNorm.lukasiewicz :=
    fun k ↦ Classical.choose (hEmbEx k)
  have hemb_spec : ∀ k : Fin m,
      emb k 0 = 0 ∧ emb k 1 = 1 ∧
      (∀ a ∈ Tk k, ∀ b ∈ Tk k, a < b → emb k a < emb k b) ∧
      (∀ a ∈ Tk k, ∀ b ∈ Tk k,
        emb k (a * b) = emb k a * emb k b ∧ emb k (a ↠ b) = (emb k a ↠ emb k b)) := fun k ↦
    let hs := Classical.choose_spec (hEmbEx k)
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.2⟩
  have hemb_mono : ∀ k : Fin m, ∀ a ∈ Tk k, ∀ b ∈ Tk k, a ≤ b → emb k a ≤ emb k b :=
    fun k a ha b hb hab ↦ (eq_or_lt_of_le hab).elim (fun h ↦ h ▸ le_rfl)
      fun hlt ↦ ((hemb_spec k).2.2.1 a ha b hb hlt).le
  have hmem_Tk : ∀ (k : Fin m) {x : C} (hx : x ∈ S) (hmk : WajsbergComponent.mk x = (e k).val),
      mkInt k hmk (hz_le hx hmk) ∈ Tk k := fun k x hx hmk ↦
    Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨⟨x, Finset.mem_filter.mpr ⟨hx, hmk⟩⟩, Finset.mem_attach _ _, WajsbergInterval.ext rfl⟩)
  let toFun (x : C) (w : (Fin m)ᵒᵈ) : TAlgebra TNorm.lukasiewicz :=
    let k := OrderDual.ofDual w
    if hlt : WajsbergComponent.mk x < (e k).val then 0
    else if hgt : (e k).val < WajsbergComponent.mk x then 1
    else if hz : z k ≤ x then
      emb k (mkInt k (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) hz)
    else 0
  have hSloping : ∀ x : C, IsSloping (toFun x) := fun x w₁ w₂ hw hne ↦ by
    change toFun x w₁ ≠ 0 at hne
    change toFun x w₂ = 1
    have he_lt : (e (OrderDual.ofDual w₂)).val < (e (OrderDual.ofDual w₁)).val :=
      Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr (hw : OrderDual.ofDual w₂ < OrderDual.ofDual w₁))
    have hge : (e (OrderDual.ofDual w₁)).val ≤ WajsbergComponent.mk x := by
      by_contra hnot
      have hlt : WajsbergComponent.mk x < (e (OrderDual.ofDual w₁)).val := lt_of_not_ge hnot
      exact hne (by dsimp only [toFun]; split_ifs; rfl)
    have hgt : (e (OrderDual.ofDual w₂)).val < WajsbergComponent.mk x := he_lt.trans_le hge
    dsimp only [toFun]; split_ifs
    · exact (lt_asymm hgt ‹_›).elim
    · rfl
  let toPoset (x : C) : PosetProduct (Fin m)ᵒᵈ (fun _ ↦ TAlgebra TNorm.lukasiewicz) :=
    ⟨toFun x, hSloping x⟩
  have hto_lt : ∀ {x : C} {w : (Fin m)ᵒᵈ},
      WajsbergComponent.mk x < (e (OrderDual.ofDual w)).val → toPoset x w = 0 := fun hlt ↦ by
    change toFun _ _ = 0; dsimp only [toFun]; split_ifs; rfl
  have hto_gt : ∀ {x : C} {w : (Fin m)ᵒᵈ},
      (e (OrderDual.ofDual w)).val < WajsbergComponent.mk x → toPoset x w = 1 := fun hgt ↦ by
    change toFun _ _ = 1; dsimp only [toFun]; split_ifs
    · exact (lt_asymm hgt ‹_›).elim
    · rfl
  have hto_eq : ∀ {x : C} {w : (Fin m)ᵒᵈ} (hx : x ∈ S)
      (hmk : WajsbergComponent.mk x = (e (OrderDual.ofDual w)).val),
      toPoset x w = emb (OrderDual.ofDual w) (mkInt (OrderDual.ofDual w) hmk (hz_le hx hmk)) :=
    fun hx hmk ↦ by
      change toFun _ _ = _; dsimp only [toFun]
      split_ifs with h1 h2 h3
      · exact (hmk.not_lt h1).elim
      · exact (hmk.symm.not_lt h2).elim
      · exact congrArg (emb _) (WajsbergInterval.ext rfl)
      · exact (h3 (hz_le hx hmk)).elim
  have hto_zero : toPoset 0 = 0 := by
    apply PosetProduct.ext; intro w; rw [PosetProduct.apply_zero]
    let k := OrderDual.ofDual w
    rcases lt_or_eq_of_le (WajsbergComponent.monotone_mk (zero_le (z k))) with hlt | heq
    · exact hto_lt ((hz_mk k) ▸ hlt)
    · have hmk : WajsbergComponent.mk (0 : C) = (e k).val := heq.trans (hz_mk k)
      rw [hto_eq h0S hmk]
      have h0eq : mkInt k hmk (hz_le h0S hmk) = (0 : WajsbergInterval C (z k)) :=
        WajsbergInterval.ext (by simp [mkInt, BLAlgebra.le_zero_iff.mp (hz_le h0S hmk)])
      rw [h0eq, (hemb_spec k).1]
  have hto_one : toPoset 1 = 1 := by
    apply PosetProduct.ext; intro w; rw [PosetProduct.apply_one]
    exact hto_gt (WajsbergComponent.top_def (C := C) ▸ he_lt_top (OrderDual.ofDual w))
  have hto_le : ∀ {x y : C}, x ∈ S → y ∈ S → x ≤ y → toPoset x ≤ toPoset y :=
    fun {x y} hx hy hxy w ↦ by
    let k := OrderDual.ofDual w
    have hmk_le := WajsbergComponent.monotone_mk hxy
    rcases lt_or_ge (WajsbergComponent.mk x) (e k).val with hxk | hkx
    · rw [hto_lt hxk]; exact zero_le _
    · rcases lt_or_ge (e k).val (WajsbergComponent.mk y) with hky | hyk
      · rw [hto_gt hky]; exact le_one _
      · have hmkx : WajsbergComponent.mk x = (e k).val := le_antisymm (hmk_le.trans hyk) hkx
        have hmky : WajsbergComponent.mk y = (e k).val := le_antisymm hyk (hkx.trans hmk_le)
        rw [hto_eq hx hmkx, hto_eq hy hmky]
        exact hemb_mono k _ (hmem_Tk k hx hmkx) _ (hmem_Tk k hy hmky) hxy
  have hk_of_lt_one : ∀ {x : C}, x ∈ S → x < 1 →
      ∃ k : Fin m, (e k).val = WajsbergComponent.mk x := fun {x} hx hx1 ↦
    ⟨e.symm ⟨WajsbergComponent.mk x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hx1⟩)⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hto_lt_of_lt : ∀ {x y : C}, x ∈ S → y ∈ S → x < y → toPoset x < toPoset y := by
    intro x y hx hy hxy
    refine lt_of_le_not_ge (hto_le hx hy hxy.le) fun hge ↦ ?_
    obtain ⟨k, hkx⟩ := hk_of_lt_one hx (hxy.trans_le (le_one y))
    have hle_w := hge (OrderDual.toDual k)
    rcases lt_or_eq_of_le (WajsbergComponent.monotone_mk hxy.le) with hmk_lt | hmk_eq
    · rw [hto_gt (w := OrderDual.toDual k) (hkx.symm ▸ hmk_lt),
        hto_eq (w := OrderDual.toDual k) hx hkx.symm] at hle_w
      have h1_lt : emb k (mkInt k hkx.symm (hz_le hx hkx.symm)) < emb k 1 :=
        (hemb_spec k).2.2.1 _ (hmem_Tk k hx hkx.symm) ⊤ (Finset.mem_insert_self ⊤ _)
          (hxy.trans_le (le_one y))
      rw [(hemb_spec k).2.1] at h1_lt
      exact h1_lt.not_ge hle_w
    · have hky : WajsbergComponent.mk y = (e k).val := hmk_eq.symm.trans hkx.symm
      rw [hto_eq (w := OrderDual.toDual k) hy hky,
        hto_eq (w := OrderDual.toDual k) hx hkx.symm] at hle_w
      exact ((hemb_spec k).2.2.1 _ (hmem_Tk k hx hkx.symm) _ (hmem_Tk k hy hky) hxy).not_ge hle_w
  have hto_mul : ∀ {x y : C}, x ∈ S → y ∈ S → x * y ∈ S →
      toPoset (x * y) = toPoset x * toPoset y := by
    intro x y hx hy hxy
    apply PosetProduct.ext; intro w; rw [PosetProduct.apply_mul]
    let k := OrderDual.ofDual w
    have hmk_mul := WajsbergComponent.mk_mul x y
    rcases lt_trichotomy (WajsbergComponent.mk x) (e k).val with hxk | hxk | hkx
    · rw [hto_lt (hmk_mul.symm ▸ (min_le_left _ _).trans_lt hxk), hto_lt hxk, BLAlgebra.zero_mul]
    · rcases lt_trichotomy (WajsbergComponent.mk y) (e k).val with hyk | hyk | hky
      · rw [hto_lt (hmk_mul.symm ▸ (min_le_right _ _).trans_lt hyk), hto_lt hyk,
          BLAlgebra.mul_zero]
      · have hmkxy : WajsbergComponent.mk (x * y) = (e k).val := by rw [hmk_mul, hxk, hyk, min_self]
        rw [hto_eq hxy hmkxy, hto_eq hx hxk, hto_eq hy hyk]
        have hmul_eq : mkInt k hxk (hz_le hx hxk) * mkInt k hyk (hz_le hy hyk) =
            mkInt k hmkxy (hz_le hxy hmkxy) :=
          WajsbergInterval.ext
            (by rw [WajsbergInterval.val_mul]; exact sup_eq_left.mpr (hz_le hxy hmkxy))
        rw [← hmul_eq]
        exact (hemb_spec k).2.2.2 _ (hmem_Tk k hx hxk) _ (hmem_Tk k hy hyk) |>.1
      · rw [WajsbergComponent.mul_eq_left_of_mk_lt (hxk.symm ▸ hky), hto_gt hky, mul_one]
    · rcases lt_trichotomy (WajsbergComponent.mk y) (e k).val with hyk | hyk | hky
      · rw [hto_lt (hmk_mul.symm ▸ (min_le_right _ _).trans_lt hyk), hto_lt hyk,
          BLAlgebra.mul_zero]
      · rw [WajsbergComponent.mul_eq_right_of_mk_lt (hyk.symm ▸ hkx), hto_gt hkx, one_mul]
      · rw [hto_gt (hmk_mul.symm ▸ lt_min hkx hky), hto_gt hkx, hto_gt hky, one_mul]
  have hto_resid : ∀ {x y : C}, x ∈ S → y ∈ S → (x ↠ y) ∈ S →
      toPoset (x ↠ y) = (toPoset x ↠ toPoset y) := by
    intro x y hx hy hxy
    rcases total_of (· ≤ ·) x y with hle | hlt
    · rw [resid_eq_one_iff.mpr hle, hto_one, resid_eq_one_iff.mpr (hto_le hx hy hle)]
    · rcases eq_or_lt_of_le hlt with rfl | hyx
      · rw [resid_self, hto_one, resid_self]
      · apply PosetProduct.ext; intro w
        let k := OrderDual.ofDual w
        rcases eq_or_lt_of_le (WajsbergComponent.monotone_mk hyx.le) with hmk_eq | hmk_lt
        · have hres_mk := WajsbergComponent.mk_resid_of_mk_eq hyx hmk_eq.symm
          have hx1 : x < 1 := by
            rw [← WajsbergComponent.mk_lt_top_iff, ← hmk_eq, WajsbergComponent.mk_lt_top_iff]
            exact hyx.trans_le (le_one x)
          rcases lt_trichotomy (WajsbergComponent.mk x) (e k).val with hxk | hxk | hkx
          · rw [hto_lt (hres_mk ▸ hxk)]
            obtain ⟨kx, hkx_eq⟩ := hk_of_lt_one hx hx1
            have hwvx : w < OrderDual.toDual kx := by
              change kx < k; rw [← e.lt_iff_lt]
              exact Subtype.coe_lt_coe.mp (hkx_eq.symm ▸ hxk)
            have hne1 :
                (toPoset x (OrderDual.toDual kx) ↠ toPoset y (OrderDual.toDual kx)) ≠ 1 := by
              intro h1
              have hle_kx := resid_eq_one_iff.mp h1
              have hykx : WajsbergComponent.mk y = (e kx).val := hmk_eq.trans hkx_eq.symm
              rw [hto_eq (w := OrderDual.toDual kx) hy hykx,
                hto_eq (w := OrderDual.toDual kx) hx hkx_eq.symm] at hle_kx
              exact ((hemb_spec kx).2.2.1 _ (hmem_Tk kx hy hykx) _
                (hmem_Tk kx hx hkx_eq.symm) hyx).not_ge hle_kx
            rw [PosetProduct.blResid_apply, slopingInf_of_exists ⟨OrderDual.toDual kx, hwvx, hne1⟩]
          · have hall : ∀ v : (Fin m)ᵒᵈ, w < v → (toPoset x v ↠ toPoset y v) = 1 := fun v hwv ↦ by
              have hlt1 : (e (OrderDual.ofDual v)).val < WajsbergComponent.mk x :=
                (Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hwv)).trans_eq hxk.symm
              rw [hto_gt hlt1, hto_gt (hlt1.trans_eq hmk_eq.symm), resid_self]
            rw [PosetProduct.blResid_apply, slopingInf_of_forall hall,
              hto_eq hxy (hres_mk.trans hxk), hto_eq hx hxk, hto_eq hy (hmk_eq.trans hxk)]
            exact (hemb_spec k).2.2.2 _ (hmem_Tk k hx hxk) _ (hmem_Tk k hy (hmk_eq.trans hxk)) |>.2
          · have hall : ∀ v : (Fin m)ᵒᵈ, w < v → (toPoset x v ↠ toPoset y v) = 1 := fun v hwv ↦ by
              have hlt1 : (e (OrderDual.ofDual v)).val < WajsbergComponent.mk x :=
                (Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hwv)).trans hkx
              rw [hto_gt hlt1, hto_gt (hlt1.trans_eq hmk_eq.symm), resid_self]
            rw [PosetProduct.blResid_apply, slopingInf_of_forall hall,
              hto_gt (hres_mk ▸ hkx), hto_gt hkx, hto_gt (hmk_eq.symm ▸ hkx), resid_self]
        · rw [WajsbergComponent.resid_eq_of_mk_lt hmk_lt]
          rcases lt_or_ge (WajsbergComponent.mk y) (e k).val with hyk | hky
          · rw [hto_lt hyk]
            have hy1 : y < 1 := hyx.trans_le (le_one x)
            obtain ⟨ky, hky_eq⟩ := hk_of_lt_one hy hy1
            have hwvy : w < OrderDual.toDual ky := by
              change ky < k; rw [← e.lt_iff_lt]
              exact Subtype.coe_lt_coe.mp (hky_eq.symm ▸ hyk)
            have hne1 :
                (toPoset x (OrderDual.toDual ky) ↠ toPoset y (OrderDual.toDual ky)) ≠ 1 := by
              rw [hto_gt (w := OrderDual.toDual ky) (hky_eq.symm ▸ hmk_lt), one_resid,
                hto_eq (w := OrderDual.toDual ky) hy hky_eq.symm]
              have h1_lt : emb ky (mkInt ky hky_eq.symm (hz_le hy hky_eq.symm)) < emb ky 1 :=
                (hemb_spec ky).2.2.1 _ (hmem_Tk ky hy hky_eq.symm) ⊤ (Finset.mem_insert_self ⊤ _)
                  hy1
              rw [(hemb_spec ky).2.1] at h1_lt; exact h1_lt.ne
            rw [PosetProduct.blResid_apply, slopingInf_of_exists ⟨OrderDual.toDual ky, hwvy, hne1⟩]
          · have hall : ∀ v : (Fin m)ᵒᵈ, w < v → (toPoset x v ↠ toPoset y v) = 1 := fun v hwv ↦ by
              have hlt2 : (e (OrderDual.ofDual v)).val < WajsbergComponent.mk y :=
                (Subtype.coe_lt_coe.mpr (e.lt_iff_lt.mpr hwv)).trans_le hky
              rw [hto_gt (hlt2.trans hmk_lt), hto_gt hlt2, resid_self]
            rw [PosetProduct.blResid_apply, slopingInf_of_forall hall,
              hto_gt (hky.trans_lt hmk_lt), one_resid]
  have hFsub_conj : ∀ {α β}, conj α β ∈ Fsub → α ∈ Fsub ∧ β ∈ Fsub := fun h ↦ by
    rcases Finset.mem_union.mp h with hφ | hΓ
    · exact ⟨Finset.mem_union_left _ (mem_subformulas_conj_left hφ),
        Finset.mem_union_left _ (mem_subformulas_conj_right hφ)⟩
    · obtain ⟨χ, hχΓ, hχsub⟩ := Finset.mem_biUnion.mp hΓ
      exact ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨χ, hχΓ, mem_subformulas_conj_left hχsub⟩),
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨χ, hχΓ, mem_subformulas_conj_right hχsub⟩)⟩
  have hFsub_impl : ∀ {α β}, impl α β ∈ Fsub → α ∈ Fsub ∧ β ∈ Fsub := fun h ↦ by
    rcases Finset.mem_union.mp h with hφ | hΓ
    · exact ⟨Finset.mem_union_left _ (mem_subformulas_impl_left hφ),
        Finset.mem_union_left _ (mem_subformulas_impl_right hφ)⟩
    · obtain ⟨χ, hχΓ, hχsub⟩ := Finset.mem_biUnion.mp hΓ
      exact ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨χ, hχΓ, mem_subformulas_impl_left hχsub⟩),
        Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨χ, hχΓ, mem_subformulas_impl_right hχsub⟩)⟩
  let v₁ : P → PosetProduct (Fin m)ᵒᵈ (fun _ ↦ TAlgebra TNorm.lukasiewicz) :=
    fun p ↦ toPoset (v₀ p)
  have heval_eq : ∀ ψ : BLFormula P, ψ ∈ Fsub → evalBL v₁ ψ = toPoset (evalBL v₀ ψ) := by
    intro ψ hψ
    induction ψ with
    | atom _ => rfl
    | bot => rw [evalBL_bot, evalBL_bot, hto_zero]
    | conj α β ihα ihβ =>
      obtain ⟨hα, hβ⟩ := hFsub_conj hψ
      rw [evalBL_conj, evalBL_conj, ihα hα, ihβ hβ]
      exact (hto_mul (hevalS α hα) (hevalS β hβ) (hevalS (conj α β) hψ)).symm
    | impl α β ihα ihβ =>
      obtain ⟨hα, hβ⟩ := hFsub_impl hψ
      rw [evalBL_impl, evalBL_impl, ihα hα, ihβ hβ]
      exact (hto_resid (hevalS α hα) (hevalS β hβ) (hevalS (impl α β) hψ)).symm
  let iso := PosetProduct.orderCongrConst (TAlgebra TNorm.lukasiewicz) (Fin.revOrderIso (n := m))
  refine ⟨m, hm_pos, fun p ↦ iso (v₁ p), fun ψ hψΓ ↦ ?_, fun hφ1 ↦ ?_⟩
  · have hψF : ψ ∈ Fsub :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ψ, hψΓ, self_mem_subformulas ψ⟩)
    change evalBL (fun p ↦ iso (v₁ p)) ψ = 1
    rw [← iso.map_evalBL v₁ ψ, heval_eq ψ hψF, hv₀Γ ψ hψΓ, hto_one, iso.map_one]
  · have hφF : φ ∈ Fsub := Finset.mem_union_left _ (self_mem_subformulas φ)
    change evalBL (fun p ↦ iso (v₁ p)) φ = 1 at hφ1
    rw [← iso.map_evalBL v₁ φ, heval_eq φ hφF] at hφ1
    have h1 : toPoset (evalBL v₀ φ) = 1 := iso.toEquiv.injective (hφ1.trans iso.map_one.symm)
    have hlt_poset := hto_lt_of_lt (hevalS φ hφF) h1S (lt_of_le_of_ne (le_one _) hv₀φ)
    rw [hto_one, h1] at hlt_poset
    exact lt_irrefl 1 hlt_poset

/-- **Busaniche–Montagna Finite Linear Poset-Product Completeness**: for any finite theory
`Γ : Finset (BLFormula P)` and formula `φ`, `Γ ⊢ φ` holds if and only if `φ` evaluates to `1` in
every nonempty finite linear poset product
`PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz)` under every valuation modeling `Γ`. -/
theorem BLProvable.iff_forall_finite_posetProduct_lukasiewicz {P : Type*}
    {Γ : Finset (BLFormula P)} {φ : BLFormula P} :
    BLProvable (Γ : Set (BLFormula P)) φ ↔
      ∀ (n : ℕ), 0 < n →
        ∀ v : P → PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz),
          (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h n _ v hΓ ↦ h.evalBL_eq_one v fun ψ hψ ↦ hΓ ψ hψ, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨n, hn, v, hvΓ, hvφ⟩ :=
    BLProvable.exists_finite_posetProduct_lukasiewicz_countermodel Γ φ hnot
  exact hvφ (h n hn v hvΓ)

/-- **Busaniche–Montagna Linear Poset-Product Completeness**: for any finite theory
`Γ : Finset (BLFormula P)` and formula `φ`, `Γ ⊢ φ` holds if and only if `φ` evaluates to `1` in
every linear poset product `PosetProduct W (fun _ ↦ TAlgebra TNorm.lukasiewicz)` under every
valuation modeling `Γ`. -/
theorem BLProvable.iff_forall_posetProduct_lukasiewicz.{u, v} {P : Type u}
    {Γ : Finset (BLFormula P)} {φ : BLFormula P} :
    BLProvable (Γ : Set (BLFormula P)) φ ↔
      ∀ (W : Type v) [LinearOrder W]
        (v : P → PosetProduct W (fun _ ↦ TAlgebra TNorm.lukasiewicz)),
        (∀ ψ ∈ Γ, evalBL v ψ = 1) → evalBL v φ = 1 := by
  refine ⟨fun h W _ v hΓ ↦ h.evalBL_eq_one v fun ψ hψ ↦ hΓ ψ hψ, fun h ↦ ?_⟩
  rw [BLProvable.iff_forall_finite_posetProduct_lukasiewicz]
  intro n _ v hΓ
  let _ : LinearOrder (ULift.{v, 0} (Fin n)) := LinearOrder.lift' Equiv.ulift Equiv.ulift.injective
  let e : Fin n ≃o ULift.{v, 0} (Fin n) := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  let iso := PosetProduct.orderCongrConst (TAlgebra TNorm.lukasiewicz) e
  have h1 := h (ULift.{v, 0} (Fin n)) (fun p ↦ iso (v p)) fun ψ hψ ↦ by
    change evalBL (fun p ↦ iso (v p)) ψ = 1
    rw [← iso.map_evalBL v ψ, hΓ ψ hψ, iso.map_one]
  change evalBL (fun p ↦ iso (v p)) φ = 1 at h1
  rw [← iso.map_evalBL v φ] at h1
  exact iso.toEquiv.injective (h1.trans iso.map_one.symm)

/-- Tautological completeness over finite linear poset products of the Łukasiewicz `t`-algebra:
`∅ ⊢ φ` holds if and only if `φ` evaluates to `1` under every valuation into every nonempty
`PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz)`. -/
theorem BLProvable.iff_forall_empty_finite_posetProduct_lukasiewicz {P : Type*}
    {φ : BLFormula P} :
    BLProvable (∅ : Set (BLFormula P)) φ ↔
      ∀ (n : ℕ), 0 < n →
        ∀ v : P → PosetProduct (Fin n) (fun _ ↦ TAlgebra TNorm.lukasiewicz),
          evalBL v φ = 1 := by
  simpa only [Finset.coe_empty, Finset.notMem_empty, IsEmpty.forall_iff, forall_const] using
    (BLProvable.iff_forall_finite_posetProduct_lukasiewicz (Γ := (∅ : Finset (BLFormula P)))
      (φ := φ))

/-- Tautological completeness over linear poset products of the Łukasiewicz `t`-algebra:
`∅ ⊢ φ` holds if and only if `φ` evaluates to `1` under every valuation into every
`PosetProduct W (fun _ ↦ TAlgebra TNorm.lukasiewicz)` with `[LinearOrder W]`. -/
theorem BLProvable.iff_forall_empty_posetProduct_lukasiewicz.{u, v} {P : Type u}
    {φ : BLFormula P} :
    BLProvable (∅ : Set (BLFormula P)) φ ↔
      ∀ (W : Type v) [LinearOrder W]
        (v : P → PosetProduct W (fun _ ↦ TAlgebra TNorm.lukasiewicz)),
        evalBL v φ = 1 := by
  simpa only [Finset.coe_empty, Finset.notMem_empty, IsEmpty.forall_iff, forall_const] using
    (BLProvable.iff_forall_posetProduct_lukasiewicz.{u, v}
      (Γ := (∅ : Finset (BLFormula P))) (φ := φ))

end FinitePosetCompleteness

end CompactnessAndFinitePosetCompleteness

end PaperLib
