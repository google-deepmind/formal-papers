module

public import PaperLib.FieldTheory.Galois.BoundedExponent
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import TauCeti.NumberTheory.Height.Absolute

import PaperLib.NumberTheory.Height.PolyEval
import PaperLib.NumberTheory.NumberField.NormValuation
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.RamifiedPrimes

/-!
# The Northcott Property, Relative Extensions, and the Bombieri–Zannier Question

This module develops the general theory of the Northcott property (**Property (N)**) for subsets
and algebraic extensions of $\mathbb{Q}$, extending `TauCeti.NumberTheory.Height.Absolute` and
`PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic`:

1. `Field.HasPropertyN`: Bombieri–Zannier's Property (N) for any subset $S$ of algebraic numbers
   in a field $F$ of characteristic zero, bridged to `Northcott`, `Filter.Tendsto`, `Filter.liminf`,
   and `IntermediateField` / `Subfield` subextensions.
2. `Projectivization.algAbsMulHeight`: absolute multiplicative Weil height on projective spaces
   $\mathbb{P}^n(F)$ over arbitrary algebraic extensions $F / \mathbb{Q}$, extending
   `Projectivization.absMulHeight` from number fields and establishing Northcott's equivalence
   between $\mathbb{P}^n(F)$ ($n \ge 1$) and $n = 1$ (equivalently scalar `Field.HasPropertyN`).
3. Northcott's bounded-degree theorem (`Field.hasPropertyN_bounded_degree_rat`), the
   construction of an infinite quadratic tower over $\mathbb{Q}$ with Property (N)
   (`IntermediateField.exists_infinite_hasPropertyN`), and Dvornicich–Zannier's relative Northcott
   theorem (`Field.hasPropertyN_bounded_degree_over`) together with invariance under finite
   extensions (`Field.hasPropertyN_of_finiteDimensional`) over algebraic extensions of $\mathbb{Q}$.
4. `Field.BombieriZannierQuestionFor` and `Field.BombieriZannierQuestion`: the canonical `Prop`
   predicates formalizing Bombieri–Zannier's open question on whether $K^{(d)}$ (and
   $\mathbb{Q}^{(d)}$) satisfy Property (N) for algebraic $K / \mathbb{Q}$, accompanied by positive
   (`ℚ`) and negative (`IsAlgClosed`) witnesses.

## Main declarations

* `Field.HasPropertyN`, `Field.hasPropertyN_def`, `Field.hasPropertyN_iff`,
  `Field.hasPropertyN_iff_forall`, `Field.HasPropertyN.isAlgebraic_of_mem`,
  `Field.HasPropertyN.finite_le`, `Field.HasPropertyN.subset`,
  `Field.hasPropertyN_univ_iff_northcott`, `Field.hasPropertyN_univ_iff_tendsto`,
  `Field.hasPropertyN_univ_iff_liminf_eq_top`, `Field.hasPropertyN_intermediateField_iff`,
  `Field.hasPropertyN_numberField`: Property (N) and its order/filter characterizations.
* `Projectivization.algAbsMulHeight`, `Projectivization.algAbsMulHeight_mk`,
  `Projectivization.algAbsMulHeight_eq_absMulHeight`, `Field.northcott_1950_numberField`,
  `Field.hasPropertyN_univ_iff_projectivization_fin_two`,
  `Field.hasPropertyN_univ_iff_forall_projectivization`: projective absolute height and Northcott's
  $\mathbb{P}^n \leftrightarrow n = 1$ equivalence.
* `Field.hasPropertyN_bounded_degree_rat`,
  `IntermediateField.exists_quadratic_extension_absMulHeight₁_gt`,
  `IntermediateField.exists_infinite_hasPropertyN`: Northcott's bounded-degree theorem and
  infinite quadratic Property (N) tower.
* `Field.hasPropertyN_bounded_degree_over`, `Field.hasPropertyN_of_finiteDimensional`:
  Dvornicich–Zannier's relative Northcott theorem and preservation under finite extensions.
* `Field.BombieriZannierQuestionFor`, `Field.BombieriZannierQuestion`,
  `Field.hasPropertyN_rat_witness`, `Field.not_hasPropertyN_of_isAlgClosed`: Bombieri–Zannier's
  open question and positive/negative witnesses.

*
:
  * Northcott (1950), *An inequality in the theory of arithmetic on algebraic varieties*,
    Proc. Cambridge Philos. Soc. 46, Theorem 1.
  * Bombieri and Zannier (2001), *A note on heights in certain infinite extensions of $\mathbb{Q}$*,
    Atti Accad. Naz. Lincei (9) Mat. Appl. 12, 5–14, Definition 1 and Problem 1.
  * Dvornicich and Zannier (2008), *On the properties of Northcott and of Narkiewicz for fields of
    algebraic numbers*, Funct. Approx. Comment. Math. 39, 163–173.
  * Bombieri and Gubler (2006), *Heights in Diophantine Geometry*, Theorem 1.6.8.

## References

* Martin Widmer, *On the Northcott property for infinite extensions*, arXiv:2310.11337 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Height IntermediateField Module NumberField Polynomial
open scoped Polynomial

/-! ### 1. Bombieri–Zannier Property (N) and Filter Characterizations -/

namespace Field

section HasPropertyN

variable {F : Type*} [Field F] [CharZero F]

/-- A subset `S` of a field `F` of characteristic zero has the **Northcott property**
(**Property (N)**) if every `α ∈ S` is algebraic over `ℚ` and `{α ∈ S | H(α) ≤ X}` is finite for
every `X ≥ 1`. -/
def HasPropertyN (S : Set F) : Prop :=
  (∀ α ∈ S, IsAlgebraic ℚ α) ∧
    ∀ X : ℝ, 1 ≤ X → {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X}.Finite

/-- Unfolding lemma for `Field.HasPropertyN`. -/
theorem hasPropertyN_def (S : Set F) :
    HasPropertyN S = ((∀ α ∈ S, IsAlgebraic ℚ α) ∧
      ∀ X : ℝ, 1 ≤ X → {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X}.Finite) := by
  rw [HasPropertyN]

/-- Definitional characterization of `Field.HasPropertyN`. -/
@[simp, grind =]
theorem hasPropertyN_iff {S : Set F} :
    HasPropertyN S ↔ (∀ α ∈ S, IsAlgebraic ℚ α) ∧
      ∀ X : ℝ, 1 ≤ X → {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X}.Finite := by
  rw [hasPropertyN_def]

/-- Since `1 ≤ absMulHeight₁ α` everywhere, `Field.HasPropertyN S` is equivalent to algebraicity
over `ℚ` on `S` together with finiteness of `{α ∈ S | H(α) ≤ X}` for all real thresholds `X`. -/
theorem hasPropertyN_iff_forall {S : Set F} :
    HasPropertyN S ↔ (∀ α ∈ S, IsAlgebraic ℚ α) ∧
      ∀ X : ℝ, {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X}.Finite := by
  refine ⟨fun ⟨halg, h⟩ ↦ ⟨halg, fun X ↦ ?_⟩, fun ⟨halg, h⟩ ↦ ⟨halg, fun X _ ↦ h X⟩⟩
  by_cases hX : 1 ≤ X
  · exact h X hX
  · exact Set.finite_empty.subset fun α hα ↦
      False.elim (hX ((NumberField.one_le_absMulHeight₁ α).trans hα.2))

/-- Every element of a set satisfying Property (N) is algebraic over `ℚ`. -/
theorem HasPropertyN.isAlgebraic_of_mem {S : Set F} (h : HasPropertyN S) {α : F} (hα : α ∈ S) :
    IsAlgebraic ℚ α :=
  h.1 α hα

/-- Finiteness of height sublevel sets on `S` for any real threshold `X` under Property (N). -/
theorem HasPropertyN.finite_le {S : Set F} (h : HasPropertyN S) (X : ℝ) :
    {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X}.Finite :=
  (hasPropertyN_iff_forall.mp h).2 X

/-- Property (N) is hereditary under subset inclusion. -/
theorem HasPropertyN.subset {S₁ S₂ : Set F} (hsub : S₁ ⊆ S₂) (h : HasPropertyN S₂) :
    HasPropertyN S₁ :=
  ⟨fun α hα ↦ h.1 α (hsub hα), fun X hX ↦ (h.2 X hX).subset fun _ ⟨ha, hle⟩ ↦ ⟨hsub ha, hle⟩⟩

/-- The empty set satisfies Property (N). -/
theorem hasPropertyN_empty : HasPropertyN (∅ : Set F) :=
  ⟨fun _ h ↦ False.elim h, fun _ _ ↦ by simp⟩

/-- Any finite subset of algebraic numbers over `ℚ` satisfies Property (N). -/
theorem hasPropertyN_finite {S : Set F} (halg : ∀ α ∈ S, IsAlgebraic ℚ α) (hS : S.Finite) :
    HasPropertyN S :=
  ⟨halg, fun _ _ ↦ hS.subset fun _ h ↦ h.1⟩

/-- Union of two sets with Property (N) has Property (N). -/
theorem hasPropertyN_union {S₁ S₂ : Set F} (h₁ : HasPropertyN S₁) (h₂ : HasPropertyN S₂) :
    HasPropertyN (S₁ ∪ S₂) := by
  refine ⟨?_, fun X hX ↦ ?_⟩
  · rintro α (hα | hα)
    · exact h₁.1 α hα
    · exact h₂.1 α hα
  · rw [show {α : F | α ∈ S₁ ∪ S₂ ∧ NumberField.absMulHeight₁ α ≤ X} =
        {α : F | α ∈ S₁ ∧ NumberField.absMulHeight₁ α ≤ X} ∪
          {α : F | α ∈ S₂ ∧ NumberField.absMulHeight₁ α ≤ X} by
      ext α; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto]
    exact (h₁.2 X hX).union (h₂.2 X hX)

/-- For an algebraic extension `F / ℚ`, `HasPropertyN Set.univ` coincides with Mathlib's
`Northcott NumberField.absMulHeight₁`. -/
theorem hasPropertyN_univ_iff_northcott [Algebra.IsAlgebraic ℚ F] :
    HasPropertyN (Set.univ : Set F) ↔ Northcott (NumberField.absMulHeight₁ : F → ℝ) := by
  rw [hasPropertyN_iff_forall]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨fun B ↦ by simpa using h B⟩,
    fun ⟨h⟩ ↦ ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun B ↦ by simpa using h B⟩⟩

/-- For an algebraic extension `F / ℚ`, `HasPropertyN (Set.univ : Set F)` holds iff
`absMulHeight₁ → ∞` along `Filter.cofinite`. -/
theorem hasPropertyN_univ_iff_tendsto [Algebra.IsAlgebraic ℚ F] :
    HasPropertyN (Set.univ : Set F) ↔
      Filter.Tendsto (NumberField.absMulHeight₁ : F → ℝ) Filter.cofinite Filter.atTop := by
  rw [hasPropertyN_univ_iff_northcott, northcott_iff_tendsto]

/-- For an algebraic extension `F / ℚ`, `HasPropertyN (Set.univ : Set F)` holds iff `liminf` of
`absMulHeight₁` along `cofinite` equals `⊤` in `EReal`. -/
theorem hasPropertyN_univ_iff_liminf_eq_top [Algebra.IsAlgebraic ℚ F] :
    HasPropertyN (Set.univ : Set F) ↔
      Filter.liminf (fun α : F ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine top_unique ((Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_)
    intro b hb
    cases b with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
    | top => exact absurd hb (not_lt_of_ge le_top)
    | coe r =>
      have hfin : {α : F | NumberField.absMulHeight₁ α ≤ r}.Finite := by
        simpa using h.finite_le r
      filter_upwards [hfin.compl_mem_cofinite] with α hα
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hα
      exact EReal.coe_le_coe hα.le
  · rw [hasPropertyN_iff]
    refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X _ ↦ ?_⟩
    have hlt : (X : EReal) <
        Filter.liminf (fun α : F ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite := by
      rw [h]; exact EReal.coe_lt_top X
    have hev := Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
    rw [Filter.eventually_cofinite] at hev
    exact hev.subset fun α hα ↦ by
      simp only [Set.mem_ofPred_eq, not_lt]
      exact EReal.coe_le_coe hα.2

/-- Property (N) is preserved and reflected under field homomorphisms `f : F →+* F'`. -/
theorem hasPropertyN_image_iff {F' : Type*} [Field F'] [CharZero F'] (f : F →+* F')
    (S : Set F) : HasPropertyN (f '' S) ↔ HasPropertyN S := by
  have halg_map : ∀ α : F, IsAlgebraic ℚ (f α) ↔ IsAlgebraic ℚ α := fun α ↦ by
    refine ⟨?_, fun ⟨P, hP0, hP⟩ ↦ ⟨P, hP0, ?_⟩⟩
    · rintro ⟨P, hP0, hP⟩
      refine ⟨P, hP0, f.injective ?_⟩
      rw [map_zero]
      exact (Polynomial.aeval_algHom_apply f.toRatAlgHom α P).symm.trans hP
    · rw [show f α = f.toRatAlgHom α from rfl, Polynomial.aeval_algHom_apply, hP, map_zero]
  simp only [hasPropertyN_iff]
  refine ⟨fun ⟨halg, h⟩ ↦ ⟨fun α hα ↦ (halg_map α).mp (halg (f α) ⟨α, hα, rfl⟩),
      fun X hX ↦ ?_⟩,
    fun ⟨halg, h⟩ ↦ ⟨by rintro _ ⟨α, hα, rfl⟩; exact (halg_map α).mpr (halg α hα),
      fun X hX ↦ ?_⟩⟩
  · have hpre : {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X} ⊆
        f ⁻¹' {β : F' | β ∈ f '' S ∧ NumberField.absMulHeight₁ β ≤ X} := by
      rintro α ⟨hα, hle⟩
      exact ⟨Set.mem_image_of_mem f hα,
        (NumberField.absMulHeight₁_map f α).symm ▸ hle⟩
    exact ((h X hX).preimage f.injective.injOn).subset hpre
  · have him : {β : F' | β ∈ f '' S ∧ NumberField.absMulHeight₁ β ≤ X} ⊆
        f '' {α : F | α ∈ S ∧ NumberField.absMulHeight₁ α ≤ X} := by
      rintro β ⟨⟨α, hα, rfl⟩, hle⟩
      exact ⟨α, ⟨hα, (NumberField.absMulHeight₁_map f α) ▸ hle⟩, rfl⟩
    exact ((h X hX).image f).subset him

/-- An intermediate field `L : IntermediateField ℚ F` satisfies `HasPropertyN (L : Set F)` iff
the field `L` itself satisfies `HasPropertyN Set.univ`. -/
theorem hasPropertyN_intermediateField_iff (L : IntermediateField ℚ F) :
    HasPropertyN (L : Set F) ↔ HasPropertyN (Set.univ : Set L) := by
  have him : (L.val : L →+* F) '' Set.univ = (L : Set F) := by
    ext x; simp
  rw [← him]
  exact hasPropertyN_image_iff L.val.toRingHom Set.univ

/-- A subfield `L : Subfield F` satisfies `HasPropertyN (L : Set F)` iff `L` itself satisfies
`HasPropertyN Set.univ`. -/
theorem hasPropertyN_subfield_iff (L : Subfield F) :
    HasPropertyN (L : Set F) ↔ HasPropertyN (Set.univ : Set L) := by
  have him : L.subtype '' Set.univ = (L : Set F) := by
    ext x; simp
  rw [← him]
  exact hasPropertyN_image_iff L.subtype Set.univ

/-- Every number field `K` satisfies Property (N). -/
theorem hasPropertyN_numberField (K : Type*) [Field K] [NumberField K] :
    HasPropertyN (Set.univ : Set K) := by
  refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X hX ↦ ?_⟩
  have hsub : {α : K | α ∈ (Set.univ : Set K) ∧ NumberField.absMulHeight₁ α ≤ X} ⊆
      {α : K | Height.mulHeight₁ α ≤ X ^ Module.finrank ℚ K} := by
    rintro α ⟨-, hα⟩
    rw [NumberField.absMulHeight₁_eq_rpow] at hα
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Height.mulHeight₁_nonneg α) _) hα
      (Module.finrank ℚ K)
    rwa [Real.rpow_inv_natCast_pow (Height.mulHeight₁_nonneg α) Module.finrank_pos.ne'] at hpow
  exact (NumberField.finite_setOfPred_mulHeight₁_le K (X ^ Module.finrank ℚ K)).subset hsub

end HasPropertyN

end Field

/-! ### 2. Projective Absolute Height and $\mathbb{P}^n \leftrightarrow n = 1$ Equivalence -/

namespace Projectivization

section AlgAbsMulHeight

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
  {ι : Type*} [Finite ι]

private lemma algAbsMulHeight_aux (a b : {v : ι → F // v ≠ 0}) (t : F) (h : a.val = t • b.val) :
    TauCeti.absoluteProjectiveTupleHeight a.val =
      TauCeti.absoluteProjectiveTupleHeight b.val := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact a.prop (by simpa using h)
  rw [h, TauCeti.absoluteProjectiveTupleHeight_smul b.val ht (Algebra.IsAlgebraic.isAlgebraic t)]

/-- The absolute multiplicative Weil height of a projective point `P : Projectivization F (ι → F)`
over an algebraic extension `F / ℚ`, defined via `TauCeti.absoluteProjectiveTupleHeight` on
representatives. -/
noncomputable def algAbsMulHeight (P : Projectivization F (ι → F)) : ℝ :=
  P.lift (fun r ↦ TauCeti.absoluteProjectiveTupleHeight r.val) algAbsMulHeight_aux

/-- Unfolding lemma for `Projectivization.algAbsMulHeight` on representatives. -/
@[simp]
theorem algAbsMulHeight_mk {x : ι → F} (hx : x ≠ 0) :
    (mk F x hx).algAbsMulHeight = TauCeti.absoluteProjectiveTupleHeight x := by
  rw [algAbsMulHeight, Projectivization.lift_mk]

/-- On any number field `K`, `Projectivization.algAbsMulHeight` coincides with
`Projectivization.absMulHeight`. -/
theorem algAbsMulHeight_eq_absMulHeight {K : Type*} [Field K] [NumberField K]
    (P : Projectivization K (ι → K)) : P.algAbsMulHeight = P.absMulHeight := by
  induction P using Projectivization.ind with | h x hx => ?_
  rw [algAbsMulHeight_mk, absMulHeight_mk]

/-- `P.algAbsMulHeight` is at least `1`. -/
theorem one_le_algAbsMulHeight (P : Projectivization F (ι → F)) : 1 ≤ P.algAbsMulHeight := by
  induction P using Projectivization.ind with | h x hx => ?_
  exact TauCeti.one_le_absoluteProjectiveTupleHeight x

/-- `P.algAbsMulHeight` is strictly positive. -/
theorem algAbsMulHeight_pos (P : Projectivization F (ι → F)) : 0 < P.algAbsMulHeight :=
  zero_lt_one.trans_le P.one_le_algAbsMulHeight

/-- For any nonzero representative tuple `x : ι → F` with `x j ≠ 0`, the scalar absolute height of
each ratio `x i / x j` is bounded by `algAbsMulHeight (mk F x hx)`. -/
theorem absMulHeight₁_div_le_algAbsMulHeight (x : ι → F) (hx : x ≠ 0) {i j : ι}
    (hj : x j ≠ 0) :
    NumberField.absMulHeight₁ (x i / x j) ≤ (mk F x hx).algAbsMulHeight := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨K, _, y, hy⟩ :=
    TauCeti.exists_numberField_comp (fun k : ι ↦ Algebra.IsAlgebraic.isAlgebraic (x k))
  have hyk (k : ι) : algebraMap K F (y k) = x k := congrFun hy k
  have hyj : y j ≠ 0 := fun h0 ↦ hj (by rw [← hyk j, h0, map_zero])
  have hdiv : x i / x j = algebraMap K F (y i / y j) := by rw [map_div₀, hyk, hyk]
  rw [algAbsMulHeight_mk, hdiv, NumberField.absMulHeight₁_map, NumberField.absMulHeight₁_eq_rpow,
    ← hy, TauCeti.absoluteProjectiveTupleHeight_comp, TauCeti.absoluteProjectiveTupleHeight_eq]
  exact Real.rpow_le_rpow (Height.mulHeight₁_nonneg _)
    (Height.mulHeight₁_div_le_mulHeight y i j) (by positivity)

end AlgAbsMulHeight

end Projectivization

namespace Field

/-- **Northcott (1950)**: for any number field `K`, `n : ℕ`, and `X ≥ 1`, there are only finitely
many points `P` in `ℙ^n(K)` (`Projectivization K (Fin (n + 1) → K)`) with `P.absMulHeight ≤ X`. -/
theorem northcott_1950_numberField (K : Type*) [Field K] [NumberField K] (n : ℕ) (X : ℝ) :
    {P : Projectivization K (Fin (n + 1) → K) | P.absMulHeight ≤ X}.Finite :=
  Projectivization.finite_absMulHeight_le X

/-- An algebraic extension `F / ℚ` has Property (N) iff `ℙ¹(F)` has only finitely many points of
`algAbsMulHeight` at most `X` for every `X ≥ 1`. -/
theorem hasPropertyN_univ_iff_projectivization_fin_two
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    HasPropertyN (Set.univ : Set F) ↔
      ∀ X : ℝ, 1 ≤ X →
        {P : Projectivization F (Fin 2 → F) | P.algAbsMulHeight ≤ X}.Finite := by
  refine ⟨fun hF X hX ↦ ?_, fun hP ↦ ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X hX ↦ ?_⟩⟩
  · have ht : {α : F | NumberField.absMulHeight₁ α ≤ X}.Finite :=
      (hF.finite_le X).subset fun α hα ↦ ⟨Set.mem_univ α, hα⟩
    have hpi : {v : Fin 2 → F | ∀ i : Fin 2, NumberField.absMulHeight₁ (v i) ≤ X}.Finite :=
      Set.Finite.pi' (t := fun _ : Fin 2 ↦ {α : F | NumberField.absMulHeight₁ α ≤ X}) fun _ ↦ ht
    have hsub : (Subtype.val ⁻¹'
        {v : Fin 2 → F | ∀ i : Fin 2, NumberField.absMulHeight₁ (v i) ≤ X} :
        Set {w : Fin 2 → F // w ≠ 0}).Finite :=
      hpi.preimage Subtype.val_injective.injOn
    refine (hsub.image (Projectivization.mk' F)).subset fun P hP ↦ ?_
    obtain ⟨v, hv, j₀, hj₀, -, rfl⟩ := Projectivization.exists_rep_apply_eq_one P
    refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
    have hdiv := Projectivization.absMulHeight₁_div_le_algAbsMulHeight v hv
      (i := i) (j := j₀) (by rw [hj₀]; exact one_ne_zero)
    rw [hj₀, div_one] at hdiv
    exact hdiv.trans hP
  · let emb : F → Projectivization F (Fin 2 → F) := fun α ↦
      Projectivization.mk F ![α, 1] (fun h0 ↦ one_ne_zero (congrFun h0 1))
    have hemb_inj : Function.Injective emb := fun α β h ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
      have hc1 : (1 : F) = (c : F) * 1 := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun hc 1).symm
      have hc0 : α = (c : F) * β := by
        simpa [Units.smul_def, smul_eq_mul] using (congrFun hc 0).symm
      have hc_one : (c : F) = 1 := by simpa using hc1.symm
      simpa [hc_one] using hc0
    have hsub : {α : F | α ∈ (Set.univ : Set F) ∧ NumberField.absMulHeight₁ α ≤ X} ⊆
        emb ⁻¹' {P : Projectivization F (Fin 2 → F) | P.algAbsMulHeight ≤ X} := by
      rintro α ⟨-, hα⟩
      change (emb α).algAbsMulHeight ≤ X
      dsimp only [emb]
      rwa [Projectivization.algAbsMulHeight_mk,
        ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]
    exact ((hP X hX).preimage hemb_inj.injOn).subset hsub

/-- **Northcott $\mathbb{P}^n \leftrightarrow n = 1$ equivalence**: an algebraic extension `F / ℚ`
has Property (N) iff for every `n ≥ 1` and `X ≥ 1`, there are only finitely many points in
`ℙ^n(F)` of absolute height at most `X`. -/
theorem hasPropertyN_univ_iff_forall_projectivization
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    HasPropertyN (Set.univ : Set F) ↔
      ∀ n : ℕ, 1 ≤ n → ∀ X : ℝ, 1 ≤ X →
        {P : Projectivization F (Fin (n + 1) → F) | P.algAbsMulHeight ≤ X}.Finite := by
  refine ⟨fun hF n _ X hX ↦ ?_, fun hP ↦ ?_⟩
  · have ht : {α : F | NumberField.absMulHeight₁ α ≤ X}.Finite :=
      (hF.finite_le X).subset fun α hα ↦ ⟨Set.mem_univ α, hα⟩
    have hpi : {v : Fin (n + 1) → F |
        ∀ i : Fin (n + 1), NumberField.absMulHeight₁ (v i) ≤ X}.Finite :=
      Set.Finite.pi'
        (t := fun _ : Fin (n + 1) ↦ {α : F | NumberField.absMulHeight₁ α ≤ X}) fun _ ↦ ht
    have hsub : (Subtype.val ⁻¹'
        {v : Fin (n + 1) → F |
          ∀ i : Fin (n + 1), NumberField.absMulHeight₁ (v i) ≤ X} :
        Set {w : Fin (n + 1) → F // w ≠ 0}).Finite :=
      hpi.preimage Subtype.val_injective.injOn
    refine (hsub.image (Projectivization.mk' F)).subset fun P hP ↦ ?_
    obtain ⟨v, hv, j₀, hj₀, -, rfl⟩ := Projectivization.exists_rep_apply_eq_one P
    refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
    have hdiv := Projectivization.absMulHeight₁_div_le_algAbsMulHeight v hv
      (i := i) (j := j₀) (by rw [hj₀]; exact one_ne_zero)
    rw [hj₀, div_one] at hdiv
    exact hdiv.trans hP
  · exact (hasPropertyN_univ_iff_projectivization_fin_two F).mpr (fun X hX ↦ hP 1 le_rfl X hX)

end Field

/-! ### 3. Northcott's Bounded-Degree Theorem and Infinite Quadratic Property (N) Tower -/

namespace Field

/-- **Northcott's Theorem**: for any algebraic extension `F / ℚ` and `d : ℕ`, the set
`{α : F | [ℚ(α) : ℚ] ≤ d}` has Property (N). -/
theorem hasPropertyN_bounded_degree_rat (F : Type*) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (d : ℕ) :
    HasPropertyN {α : F | Module.finrank ℚ ℚ⟮α⟯ ≤ d} := by
  refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X _ ↦ ?_⟩
  have hsub : {α : F | α ∈ {x : F | Module.finrank ℚ ℚ⟮x⟯ ≤ d} ∧
        NumberField.absMulHeight₁ α ≤ X} ⊆
      {α : F | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d ∧
        NumberField.absMulHeight₁ α ≤ X} := by
    rintro α ⟨hdeg, hle⟩
    have halg : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
    refine ⟨halg, ?_, hle⟩
    simp only [Set.mem_ofPred_eq] at hdeg
    rwa [IntermediateField.adjoin.finrank halg.isIntegral] at hdeg
  exact (TauCeti.finite_setOf_absMulHeight₁_le d X).subset hsub

/-- **Northcott's Theorem** stated via minimal polynomial degree over `ℚ`. -/
theorem hasPropertyN_bounded_degree_rat_minpoly (F : Type*) [Field F] [CharZero F] (d : ℕ) :
    HasPropertyN {α : F | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ d} := by
  refine ⟨fun _ ⟨halg, _⟩ ↦ halg, fun X _ ↦ ?_⟩
  exact (TauCeti.finite_setOf_absMulHeight₁_le d X).subset fun α ⟨⟨halg, hdeg⟩, hle⟩ ↦
    ⟨halg, hdeg, hle⟩

end Field

namespace IntermediateField

section QuadraticTower

private lemma notMem_of_unramified_sq {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) [NumberField K]
    {p : ℕ} (hp : p.Prime) (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K)
    {r : Ω} (hr : r ^ 2 = (p : Ω)) : r ∉ K := by
  have : Fact p.Prime := ⟨hp⟩
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hp_dvd
  obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat K p
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  have hram : ramificationIdxNat K p v = 1 := by
    rw [ramificationIdxNat_of_mem hv]
    exact Algebra.IsUnramifiedIn.ramificationIdx_eq_one hunr hv_lies
  have hval_p : idealVal v (p : 𝓞 K) = 1 :=
    (idealVal_natCast_eq_ramificationIdxNat v p).trans hram
  rintro hrK
  let rK : K := ⟨r, hrK⟩
  obtain ⟨u, d, hd_mem, hrd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) rK
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hu_ne : u ≠ 0 := by
    rintro rfl
    have hr0 : rK = 0 := by simp [← hrd]
    have hp0 : (p : Ω) = 0 := by
      calc (p : Ω) = r ^ 2 := hr.symm
        _ = (rK : Ω) ^ 2 := rfl
        _ = 0 := by simp [hr0]
    exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
  have heq_K : rK * (d : K) = (u : K) := by
    have hdK0 : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
    rw [← hrd, div_mul_cancel₀ _ hdK0]
  have heq_sq : (p : 𝓞 K) * d ^ 2 = u ^ 2 := by
    apply RingOfIntegers.ext
    have hK_sq : rK ^ 2 = (p : K) := Subtype.ext hr
    calc ((p : 𝓞 K) * d ^ 2 : K)
        = (p : K) * (d : K) ^ 2 := by push_cast; rfl
      _ = (rK * (d : K)) ^ 2 := by rw [← hK_sq]; ring
      _ = (u : K) ^ 2 := by rw [heq_K]
      _ = ((u ^ 2 : 𝓞 K) : K) := by push_cast; rfl
  have hval := congrArg (idealVal v) heq_sq
  have hp_ok : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [idealVal_mul v hp_ok (pow_ne_zero 2 hd0), hval_p, idealVal_pow, idealVal_pow] at hval
  omega

private lemma adjoin_sqrt_ne_of_primes {Ω : Type*} [Field Ω] [CharZero Ω]
    [Algebra.IsAlgebraic ℚ Ω] (K : IntermediateField ℚ Ω) [NumberField K]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp_dvd : ¬ (p : ℤ) ∣ NumberField.discr K) (hq_dvd : ¬ (q : ℤ) ∣ NumberField.discr K)
    {rp rq : Ω} (hrp : rp ^ 2 = (p : Ω)) (hrq : rq ^ 2 = (q : Ω)) :
    K⟮rp⟯ ≠ K⟮rq⟯ := by
  have : Fact p.Prime := ⟨hp⟩
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
      (Nat.prime_iff_prime_int.mp hp)).mp hp_dvd
  obtain ⟨v, hv⟩ := NumberField.nonempty_primesOverNat K p
  have hv_lies : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := mem_primesOverNat_iff.mp hv
  have hram : ramificationIdxNat K p v = 1 := by
    rw [ramificationIdxNat_of_mem hv]
    exact Algebra.IsUnramifiedIn.ramificationIdx_eq_one hunr hv_lies
  have hval_p : idealVal v (p : 𝓞 K) = 1 :=
    (idealVal_natCast_eq_ramificationIdxNat v p).trans hram
  have hval_q : idealVal v (q : 𝓞 K) = 0 := by
    by_contra h0
    have h1 : 1 ≤ idealVal v (q : 𝓞 K) := Nat.pos_of_ne_zero h0
    have hq_mem : (q : 𝓞 K) ∈ v.asIdeal := by
      rw [← _root_.pow_one v.asIdeal]
      exact (mem_pow_iff_le_idealVal v (Nat.cast_ne_zero.mpr hq.ne_zero) 1).mpr h1
    have hq_under : (q : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      have hcomp := hv_lies.over
      rw [hcomp, Ideal.mem_comap]
      simpa using hq_mem
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hq_under
    have hdvd_nat : p ∣ q := Int.natCast_dvd_natCast.mp ⟨m, hm⟩
    exact hpq ((hq.eq_one_or_self_of_dvd p hdvd_nat).resolve_left hp.ne_one)
  have hrp_not : rp ∉ K := notMem_of_unramified_sq K hp hp_dvd hrp
  have hrq_not : rq ∉ K := notMem_of_unramified_sq K hq hq_dvd hrq
  intro heq
  have hrp_mem : rp ∈ K⟮rq⟯ := by
    rw [← heq]; exact mem_adjoin_simple_self K rp
  have hrq_int : IsIntegral K rq :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) rq).isIntegral.tower_top
  let pb : PowerBasis K ↥K⟮rq⟯ := IntermediateField.adjoin.powerBasis hrq_int
  have hmin_dvd : minpoly K rq ∣ Polynomial.X ^ 2 - Polynomial.C (q : K) := by
    refine minpoly.dvd K rq ?_
    simp [hrq]
  have hdeg_le : (minpoly K rq).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hmin_dvd
      (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)).trans (by compute_degree!)
  have hdeg_gt1 : 1 < (minpoly K rq).natDegree := by
    by_contra hle
    have hdeg1 : (minpoly K rq).natDegree = 1 :=
      le_antisymm (not_lt.mp hle) (minpoly.natDegree_pos hrq_int)
    have hfin1 : Module.finrank K ↥K⟮rq⟯ = 1 := by
      rw [adjoin.finrank hrq_int, hdeg1]
    have hbot : K⟮rq⟯ = (⊥ : IntermediateField K Ω) :=
      IntermediateField.finrank_eq_one_iff.mp hfin1
    obtain ⟨c, hc⟩ := mem_bot.mp (hbot ▸ mem_adjoin_simple_self K rq)
    exact hrq_not (hc ▸ c.property)
  have hdeg2 : (minpoly K rq).natDegree = 2 := by omega
  have hpb_dim : pb.dim = 2 := by rw [← pb.finrank, adjoin.finrank hrq_int, hdeg2]
  let rpK : K⟮rq⟯ := ⟨rp, hrp_mem⟩
  let a : K := pb.basis.repr rpK ⟨0, by rw [hpb_dim]; norm_num⟩
  let b : K := pb.basis.repr rpK ⟨1, by rw [hpb_dim]; norm_num⟩
  have hrepr : rp = (a : Ω) + (b : Ω) * rq := by
    have hsum := pb.basis.sum_repr rpK
    have hsum2 : (pb.basis.repr rpK ⟨0, by rw [hpb_dim]; omega⟩) •
          pb.basis ⟨0, by rw [hpb_dim]; omega⟩ +
        (pb.basis.repr rpK ⟨1, by rw [hpb_dim]; omega⟩) •
          pb.basis ⟨1, by rw [hpb_dim]; omega⟩ = rpK := by
      have hs := (Fintype.sum_equiv (finCongr hpb_dim)
        (fun i ↦ (pb.basis.repr rpK i) • pb.basis i)
        (fun i : Fin 2 ↦ (pb.basis.repr rpK ⟨i.val, by rw [hpb_dim]; exact i.isLt⟩) •
          pb.basis ⟨i.val, by rw [hpb_dim]; exact i.isLt⟩)
        (fun _ ↦ rfl)).symm.trans hsum
      simpa [Fin.sum_univ_two] using hs
    have hsum' := congrArg (fun x : K⟮rq⟯ ↦ (x : Ω)) hsum2
    have h0 : (pb.basis ⟨0, by rw [hpb_dim]; omega⟩ : Ω) = 1 := by
      rw [pb.basis_eq_pow]
      simp
    have h1 : (pb.basis ⟨1, by rw [hpb_dim]; omega⟩ : Ω) = rq := by
      rw [pb.basis_eq_pow, pow_one]
      rfl
    change (rpK : Ω) = _
    rw [← hsum']
    simp only [IntermediateField.coe_add, IntermediateField.coe_smul]
    rw [Algebra.smul_def, Algebra.smul_def, h0, h1]
    simp [a, b]
  have hsq : (p : Ω) = (a : Ω) ^ 2 + (b : Ω) ^ 2 * (q : Ω) + 2 * (a : Ω) * (b : Ω) * rq := by
    calc (p : Ω) = rp ^ 2 := hrp.symm
      _ = ((a : Ω) + (b : Ω) * rq) ^ 2 := by rw [hrepr]
      _ = (a : Ω) ^ 2 + (b : Ω) ^ 2 * rq ^ 2 + 2 * (a : Ω) * (b : Ω) * rq := by ring
      _ = (a : Ω) ^ 2 + (b : Ω) ^ 2 * (q : Ω) + 2 * (a : Ω) * (b : Ω) * rq := by rw [hrq]
  have hab0 : (2 : K) * a * b = 0 := by
    by_contra hne
    have hneΩ : (2 : Ω) * (a : Ω) * (b : Ω) ≠ 0 := by
      intro h0
      apply hne
      apply Subtype.ext
      simpa using h0
    let val : K := (p - (a ^ 2 + b ^ 2 * q)) / (2 * a * b)
    have hval_coe : (val : Ω) = ((p : Ω) - ((a : Ω) ^ 2 + (b : Ω) ^ 2 * (q : Ω))) /
        ((2 : Ω) * (a : Ω) * (b : Ω)) := by
      change K.val ((p - (a ^ 2 + b ^ 2 * q)) / (2 * a * b)) = _
      simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat]
      rfl
    have hrq_mem : rq = (val : Ω) := by
      rw [hval_coe, eq_div_iff hneΩ]
      linear_combination -hsq
    exact hrq_not (hrq_mem ▸ val.property)
  rcases mul_eq_zero.mp hab0 with ha2 | hb0
  · have ha0 : a = 0 := (mul_eq_zero.mp ha2).resolve_left two_ne_zero
    have heq_b : (p : Ω) = (b : Ω) ^ 2 * (q : Ω) := by
      simpa [ha0] using hsq
    have heq_K : (p : K) = b ^ 2 * q := by
      apply Subtype.ext
      simpa using heq_b
    obtain ⟨u, d, hd_mem, hbd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
    have heq_sq : (p : 𝓞 K) * d ^ 2 = (q : 𝓞 K) * u ^ 2 := by
      apply RingOfIntegers.ext
      have hdK0 : (d : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hd0
      have hb_mul : b * (d : K) = (u : K) := by rw [← hbd, div_mul_cancel₀ _ hdK0]
      calc ((p : 𝓞 K) * d ^ 2 : K) = (p : K) * (d : K) ^ 2 := by push_cast; rfl
        _ = (b * (d : K)) ^ 2 * (q : K) := by rw [heq_K]; ring
        _ = (u : K) ^ 2 * (q : K) := by rw [hb_mul]
        _ = ((q : 𝓞 K) * u ^ 2 : K) := by push_cast; ring
    have hu0 : u ≠ 0 := by
      rintro rfl
      have : (p : 𝓞 K) * d ^ 2 = 0 := by simpa using heq_sq
      rcases mul_eq_zero.mp this with hp0 | hd2
      · exact hp.ne_zero (Nat.cast_eq_zero.mp hp0)
      · exact hd0 (eq_zero_of_pow_eq_zero hd2)
    have hval := congrArg (idealVal v) heq_sq
    rw [idealVal_mul v (Nat.cast_ne_zero.mpr hp.ne_zero) (pow_ne_zero 2 hd0),
      idealVal_mul v (Nat.cast_ne_zero.mpr hq.ne_zero) (pow_ne_zero 2 hu0)] at hval
    rw [hval_p, hval_q, idealVal_pow, idealVal_pow] at hval
    omega
  · have hrp_mem_K : rp = (a : Ω) := by rw [hrepr, hb0]; simp
    exact hrp_not (hrp_mem_K ▸ a.property)

private lemma inf_eq_of_finrank_two {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M₁ M₂ : IntermediateField ℚ Ω} (hKM₁ : K ≤ M₁) (hKM₂ : K ≤ M₂)
    (hdeg₁ : Module.finrank K (IntermediateField.extendScalars hKM₁) = 2)
    (hdeg₂ : Module.finrank K (IntermediateField.extendScalars hKM₂) = 2) (hne : M₁ ≠ M₂) :
    M₁ ⊓ M₂ = K := by
  let E₁ := IntermediateField.extendScalars hKM₁
  let E₂ := IntermediateField.extendScalars hKM₂
  have hfin₁ : FiniteDimensional K E₁ := Module.finite_of_finrank_pos (by
    change 0 < Module.finrank K (IntermediateField.extendScalars hKM₁); omega)
  let I : IntermediateField K E₁ :=
    { carrier := {x : E₁ | (x : Ω) ∈ M₁ ⊓ M₂}
      mul_mem' := fun hx hy ↦ (M₁ ⊓ M₂).mul_mem hx hy
      one_mem' := (M₁ ⊓ M₂).one_mem
      add_mem' := fun hx hy ↦ (M₁ ⊓ M₂).add_mem hx hy
      zero_mem' := (M₁ ⊓ M₂).zero_mem
      algebraMap_mem' := fun x ↦ ⟨hKM₁ x.property, hKM₂ x.property⟩
      inv_mem' := fun {_} hx ↦ (M₁ ⊓ M₂).inv_mem hx }
  let _ : IsScalarTower ↥K ↥I ↥E₁ :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  let _ : Module.Free ↥K ↥I := Module.Free.of_divisionRing ↥K ↥I
  let _ : Module.Free ↥I ↥E₁ := Module.Free.of_divisionRing ↥I ↥E₁
  have hmul : Module.finrank K I * Module.finrank I E₁ = 2 := by
    rw [Module.finrank_mul_finrank K I E₁]
    exact hdeg₁
  have hdvd : Module.finrank K I ∣ 2 := ⟨Module.finrank I E₁, hmul.symm⟩
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd with hI1 | hI2
  · have hbot : I = ⊥ := IntermediateField.finrank_eq_one_iff.mp hI1
    refine le_antisymm (fun x hx ↦ ?_) (le_inf hKM₁ hKM₂)
    have hxI : (⟨x, hx.1⟩ : E₁) ∈ I := hx
    rw [hbot, IntermediateField.mem_bot] at hxI
    obtain ⟨c, hc⟩ := hxI
    have hcx : (c : Ω) = x := congrArg (fun y : E₁ ↦ (y : Ω)) hc
    exact hcx ▸ c.property
  · have hsub_top : I.toSubalgebra.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hI2.trans hdeg₁.symm)
    have hM₁M₂ : M₁ ≤ M₂ := fun x hx ↦ by
      have hxI : (⟨x, hx⟩ : E₁) ∈ I := by
        change (⟨x, hx⟩ : E₁) ∈ I.toSubalgebra.toSubmodule
        rw [hsub_top]
        trivial
      exact hxI.2
    let f : E₁ →ₗ[K] E₂ :=
      { toFun := fun x ↦ ⟨x.val, hM₁M₂ x.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hf_inj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : E₂ ↦ (z : Ω)) h)
    have hf_surj : Function.Surjective f := by
      have hfin₂ : FiniteDimensional K E₂ := Module.finite_of_finrank_pos (by
        change 0 < Module.finrank K (IntermediateField.extendScalars hKM₂); omega)
      have hrange : LinearMap.range f = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((LinearMap.finrank_range_of_inj hf_inj).trans (hdeg₁.trans hdeg₂.symm))
      intro y
      have hy : y ∈ LinearMap.range f := by rw [hrange]; trivial
      exact hy
    have hM₂M₁ : M₂ ≤ M₁ := fun x hx ↦ by
      obtain ⟨y, hy⟩ := hf_surj ⟨x, hx⟩
      have hyx : (y : Ω) = x := congrArg (fun z : E₂ ↦ (z : Ω)) hy
      exact hyx ▸ y.property
    exact absurd (le_antisymm hM₁M₂ hM₂M₁) hne

end QuadraticTower

/-- Given a finite subextension `K / ℚ` inside an algebraically closed algebraic extension `Ω / ℚ`
and a height bound `X : ℝ`, there exists a quadratic extension `K' / K` in `Ω` (`[K' : K] = 2`,
`[K' : ℚ] = 2 * [K : ℚ]`) whose elements outside `K` all satisfy `X < absMulHeight₁ α`. -/
theorem exists_quadratic_extension_absMulHeight₁_gt
    {Ω : Type*} [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω]
    (K : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] (X : ℝ) :
    ∃ K' : IntermediateField ℚ Ω,
      K < K' ∧ FiniteDimensional ℚ K' ∧
        Module.finrank ℚ K' = 2 * Module.finrank ℚ K ∧
        ∀ α ∈ K', α ∉ K → X < NumberField.absMulHeight₁ α := by
  classical
  have : NumberField K := {}
  let N₀ : ℕ := max 2 (NumberField.discr K).natAbs
  let P_good : Set ℕ := {p : ℕ | p.Prime ∧ N₀ < p}
  have hP_inf : P_good.Infinite :=
    (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat N₀)).mono fun p hp ↦ by
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hp
      exact ⟨hp.1, not_le.mp hp.2⟩
  have hnot_dvd : ∀ p ∈ P_good, ¬ (p : ℤ) ∣ NumberField.discr K := by
    rintro p ⟨hp, hNp⟩ hdvd
    have hdiscr_ne : (NumberField.discr K).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K)
    have hdvd_nat : p ∣ (NumberField.discr K).natAbs :=
      Int.natCast_dvd.mp hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiscr_ne) hdvd_nat
    have : N₀ ≥ (NumberField.discr K).natAbs := le_max_right _ _
    omega
  let mkRoot : ∀ p ∈ P_good, {r : Ω // r ^ 2 = (p : Ω)} := fun p _ ↦ by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C (p : Ω)).degree ≠ 0 := by
      have h2 : (Polynomial.X ^ 2 - Polynomial.C (p : Ω)).natDegree = 2 := by compute_degree!
      rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _), h2]
      simp
    let r := Classical.choose
      (IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (p : Ω)) hdeg)
    have hr := Classical.choose_spec
      (IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C (p : Ω)) hdeg)
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact ⟨r, hr⟩
  let extField : ∀ p ∈ P_good, IntermediateField ℚ Ω := fun p hp ↦
    (K⟮(mkRoot p hp).val⟯).restrictScalars ℚ
  have hext_le : ∀ p (hp : p ∈ P_good), K ≤ extField p hp := fun p hp x hx ↦
    (K⟮(mkRoot p hp).val⟯).algebraMap_mem ⟨x, hx⟩
  have hext_deg : ∀ p (hp : p ∈ P_good),
      Module.finrank K (IntermediateField.extendScalars (hext_le p hp)) = 2 := by
    intro p hp
    let r : Ω := (mkRoot p hp).val
    have hr : r ^ 2 = (p : Ω) := (mkRoot p hp).property
    have hr_not : r ∉ K := notMem_of_unramified_sq K hp.1 (hnot_dvd p hp) hr
    have hr_int : IsIntegral K r :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) r).isIntegral.tower_top
    have hmin_dvd : minpoly K r ∣ Polynomial.X ^ 2 - Polynomial.C (p : K) := by
      refine minpoly.dvd K r ?_
      simp [hr]
    have hdeg_le : (minpoly K r).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd hmin_dvd
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _)).trans (by compute_degree!)
    have hdeg_gt1 : 1 < (minpoly K r).natDegree := by
      by_contra hle
      have hdeg1 : (minpoly K r).natDegree = 1 :=
        le_antisymm (not_lt.mp hle) (minpoly.natDegree_pos hr_int)
      have hfin1 : Module.finrank K K⟮r⟯ = 1 := by rw [adjoin.finrank hr_int, hdeg1]
      have hbot : K⟮r⟯ = (⊥ : IntermediateField K Ω) :=
        IntermediateField.finrank_eq_one_iff.mp hfin1
      obtain ⟨c, hc⟩ := mem_bot.mp (hbot ▸ mem_adjoin_simple_self K r)
      exact hr_not (hc ▸ c.property)
    have hdeg2 : (minpoly K r).natDegree = 2 := by omega
    have hfin_adjoin : Module.finrank K K⟮r⟯ = 2 := by rw [adjoin.finrank hr_int, hdeg2]
    let e : K⟮r⟯ ≃ₐ[K] IntermediateField.extendScalars (hext_le p hp) :=
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.symm.toLinearEquiv.finrank_eq.trans hfin_adjoin
  have hext_fin : ∀ p (hp : p ∈ P_good),
      FiniteDimensional ℚ (extField p hp) ∧
        Module.finrank ℚ (extField p hp) = 2 * Module.finrank ℚ K := by
    intro p hp
    let E := IntermediateField.extendScalars (hext_le p hp)
    have hfin_E : FiniteDimensional K E := Module.finite_of_finrank_pos (by
      change 0 < Module.finrank K (IntermediateField.extendScalars (hext_le p hp))
      rw [hext_deg p hp]
      omega)
    let _ : IsScalarTower ℚ ↥K ↥E :=
      IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
    let _ : Module.Free ↥K ↥E := Module.Free.of_divisionRing ↥K ↥E
    have hfin_ext : FiniteDimensional ℚ (extField p hp) := by
      let e : E ≃ₗ[ℚ] extField p hp :=
        { toFun := fun x ↦ ⟨x.val, x.property⟩
          invFun := fun x ↦ ⟨x.val, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have : FiniteDimensional ℚ E := Module.Finite.trans (R := ℚ) K E
      exact e.finiteDimensional
    refine ⟨hfin_ext, ?_⟩
    have hmul : Module.finrank ℚ K * Module.finrank K E = Module.finrank ℚ E :=
      Module.finrank_mul_finrank ℚ K E
    have hfin_eq : Module.finrank ℚ E = Module.finrank ℚ (extField p hp) := by
      let e : E ≃ₗ[ℚ] extField p hp :=
        { toFun := fun x ↦ ⟨x.val, x.property⟩
          invFun := fun x ↦ ⟨x.val, x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.finrank_eq
    rw [← hfin_eq, ← hmul, hext_deg p hp, mul_comm]
  by_contra hbad
  push Not at hbad
  have hbad' : ∀ p : P_good, ∃ α : Ω, α ∈ extField p.val p.property ∧ α ∉ K ∧
      NumberField.absMulHeight₁ α ≤ X := by
    rintro ⟨p, hp⟩
    exact hbad (extField p hp)
      (lt_of_le_of_ne (hext_le p hp) fun hEq ↦ by
        have := (hext_fin p hp).2
        rw [← hEq] at this
        have : 0 < Module.finrank ℚ K := Module.finrank_pos
        omega)
      (hext_fin p hp).1 (hext_fin p hp).2
  choose α_of hα_mem hα_not hα_le using hbad'
  let Bad : Set Ω :=
    {α : Ω | α ∈ {x : Ω | Module.finrank ℚ ℚ⟮x⟯ ≤ 2 * Module.finrank ℚ K} ∧
      NumberField.absMulHeight₁ α ≤ X}
  have hBad_fin : Bad.Finite :=
    ((Field.hasPropertyN_bounded_degree_rat Ω (2 * Module.finrank ℚ K)).finite_le X)
  have hα_in_Bad : ∀ p : P_good, α_of p ∈ Bad := by
    intro p
    refine ⟨?_, hα_le p⟩
    have hle_ext : (ℚ⟮α_of p⟯ : IntermediateField ℚ Ω) ≤ extField p.val p.property :=
      adjoin_simple_le_iff.mpr (hα_mem p)
    have : FiniteDimensional ℚ (extField p.val p.property) := (hext_fin p.val p.property).1
    have hle_lin := LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle_ext).toLinearMap)
      (IntermediateField.inclusion_injective hle_ext)
    exact hle_lin.trans_eq (hext_fin p.val p.property).2
  have : Infinite P_good := hP_inf.to_subtype
  have : Finite Bad := hBad_fin
  obtain ⟨p₁, p₂, hpne, heq_α⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun p : P_good ↦ (⟨α_of p, hα_in_Bad p⟩ : Bad))
  have hα_eq : α_of p₁ = α_of p₂ := congrArg Subtype.val heq_α
  have hsub_ne : K⟮(mkRoot p₁.val p₁.property).val⟯ ≠ K⟮(mkRoot p₂.val p₂.property).val⟯ :=
    adjoin_sqrt_ne_of_primes K p₁.property.1 p₂.property.1 (Subtype.coe_ne_coe.mpr hpne)
      (hnot_dvd p₁.val p₁.property) (hnot_dvd p₂.val p₂.property)
      (mkRoot p₁.val p₁.property).property (mkRoot p₂.val p₂.property).property
  have hext_ne : extField p₁.val p₁.property ≠ extField p₂.val p₂.property := fun heq ↦ hsub_ne (by
    ext x
    change x ∈ extField p₁.val p₁.property ↔ x ∈ extField p₂.val p₂.property
    rw [heq])
  have hinf : extField p₁.val p₁.property ⊓ extField p₂.val p₂.property = K :=
    inf_eq_of_finrank_two (hext_le p₁.val p₁.property) (hext_le p₂.val p₂.property)
      (hext_deg p₁.val p₁.property) (hext_deg p₂.val p₂.property) hext_ne
  have hmem_inf : α_of p₁ ∈ extField p₁.val p₁.property ⊓ extField p₂.val p₂.property :=
    ⟨hα_mem p₁, hα_eq ▸ hα_mem p₂⟩
  rw [hinf] at hmem_inf
  exact hα_not p₁ hmem_inf

/-- **Infinite quadratic Property (N) tower**: every algebraically closed algebraic extension
`Ω / ℚ` (such as `AlgebraicClosure ℚ`) contains an intermediate field `L` of infinite degree over
`ℚ` satisfying Property (N). -/
theorem exists_infinite_hasPropertyN
    (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω] :
    ∃ L : IntermediateField ℚ Ω, ¬ FiniteDimensional ℚ L ∧ Field.HasPropertyN (L : Set Ω) := by
  classical
  let step : ∀ (S : {K : IntermediateField ℚ Ω // FiniteDimensional ℚ K}) (n : ℕ),
      {K' : IntermediateField ℚ Ω // FiniteDimensional ℚ K'} := fun S n ↦
    let _ : FiniteDimensional ℚ S.val := S.property
    let h := exists_quadratic_extension_absMulHeight₁_gt S.val ((n + 1 : ℕ) : ℝ)
    ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩
  have hstep_spec : ∀ S n, S.val < (step S n).val ∧
      (∀ α ∈ (step S n).val, α ∉ S.val → ((n + 1 : ℕ) : ℝ) < NumberField.absMulHeight₁ α) := by
    intro S n
    let _ : FiniteDimensional ℚ S.val := S.property
    have h := Classical.choose_spec
      (exists_quadratic_extension_absMulHeight₁_gt S.val ((n + 1 : ℕ) : ℝ))
    exact ⟨h.1, h.2.2.2⟩
  let tower : ℕ → {K : IntermediateField ℚ Ω // FiniteDimensional ℚ K} :=
    Nat.rec ⟨⊥, inferInstance⟩ fun n S ↦ step S n
  have hlt : ∀ n, (tower n).val < (tower (n + 1)).val := fun n ↦ (hstep_spec (tower n) n).1
  have hmono : Monotone fun n ↦ (tower n).val := monotone_nat_of_le_succ fun n ↦ (hlt n).le
  let L : IntermediateField ℚ Ω := ⨆ n : ℕ, (tower n).val
  refine ⟨L, fun hfin ↦ ?_, fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X hX ↦ ?_⟩
  · have hdim : ∀ n, n < Module.finrank ℚ (tower n).val := by
      intro n
      induction n with
      | zero =>
        have := (tower 0).property
        exact Module.finrank_pos
      | succ k ih =>
        have : FiniteDimensional ℚ (tower (k + 1)).val := (tower (k + 1)).property
        have hsub_lt : ((tower k).val.toSubalgebra.toSubmodule : Submodule ℚ Ω) <
            (tower (k + 1)).val.toSubalgebra.toSubmodule :=
          lt_of_le_of_ne (hlt k).le fun heq ↦ (hlt k).ne (by
            ext x
            change x ∈ (tower k).val.toSubalgebra.toSubmodule ↔
              x ∈ (tower (k + 1)).val.toSubalgebra.toSubmodule
            rw [heq])
        have hlt_dim : Module.finrank ℚ (tower k).val < Module.finrank ℚ (tower (k + 1)).val :=
          Submodule.finrank_lt_finrank_of_lt hsub_lt
        omega
    have hle_L : ∀ n, Module.finrank ℚ (tower n).val ≤ Module.finrank ℚ L := fun n ↦
      have hle : (tower n).val ≤ L := le_iSup (fun m ↦ (tower m).val) n
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.inclusion hle).toLinearMap)
        (IntermediateField.inclusion_injective hle)
    have hcontra := hdim (Module.finrank ℚ L + 1)
    have hbound := hle_L (Module.finrank ℚ L + 1)
    omega
  · obtain ⟨N, hXN⟩ := exists_nat_ge X
    have hdown : ∀ m, N ≤ m → ∀ α ∈ (tower m).val,
        NumberField.absMulHeight₁ α ≤ X → α ∈ (tower N).val := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro α hα _; exact hα
      | succ k hk ih =>
        intro α hα hle
        by_cases hαk : α ∈ (tower k).val
        · exact ih α hαk hle
        · have hgt := (hstep_spec (tower k) k).2 α hα hαk
          have hNk : ((N : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (hk.trans (Nat.le_succ k))
          linarith
    have hmem_L : ∀ α ∈ L, ∃ m, α ∈ (tower m).val := fun α hα ↦ by
      have hdir : Directed (· ≤ ·) (fun n ↦ (tower n).val) := hmono.directed_le
      have hmem : α ∈ ((⨆ n : ℕ, (tower n).val : IntermediateField ℚ Ω) : Set Ω) := hα
      rw [IntermediateField.coe_iSup_of_directed hdir] at hmem
      simpa using hmem
    have hsub : {α : Ω | α ∈ (L : Set Ω) ∧ NumberField.absMulHeight₁ α ≤ X} ⊆
        {α : Ω | α ∈ ((tower N).val : Set Ω) ∧ NumberField.absMulHeight₁ α ≤ X} := by
      rintro α ⟨hαL, hle⟩
      refine ⟨?_, hle⟩
      obtain ⟨m, hm⟩ := hmem_L α hαL
      rcases le_total N m with hNm | hmN
      · exact hdown m hNm α hm hle
      · exact hmono hmN hm
    have : FiniteDimensional ℚ (tower N).val := (tower N).property
    have : NumberField (tower N).val := {}
    have hN_prop : Field.HasPropertyN ((tower N).val : Set Ω) :=
      (Field.hasPropertyN_intermediateField_iff (tower N).val).mpr
        (Field.hasPropertyN_numberField (tower N).val)
    exact (hN_prop.finite_le X).subset hsub

end IntermediateField

/-! ### 4. Dvornicich–Zannier Relative Northcott Theorem and Finite Extensions -/

namespace Field

section DvornicichZannier

private noncomputable def dvornicichBound (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 2 * B * (dvornicichBound B m) ^ 2

private lemma one_le_dvornicichBound {B : ℝ} (hB : 1 ≤ B) (m : ℕ) :
    1 ≤ dvornicichBound B m := by
  induction m with
  | zero => exact le_rfl
  | succ k ih =>
    dsimp only [dvornicichBound]
    nlinarith

private lemma dvornicichBound_mono {B : ℝ} (hB : 1 ≤ B) : Monotone (dvornicichBound B) :=
  monotone_nat_of_le_succ fun m ↦ by
    dsimp only [dvornicichBound]
    have h1 := one_le_dvornicichBound hB m
    nlinarith

private lemma absMulHeight₁_coeff_prod_le {E : Type*} [Field E] [CharZero E]
    [Algebra.IsAlgebraic ℚ E] {B : ℝ} (hB : 1 ≤ B) (s : Multiset E)
    (hs : ∀ r ∈ s, NumberField.absMulHeight₁ r ≤ B) (k : ℕ) :
    NumberField.absMulHeight₁ ((s.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod.coeff k) ≤
      dvornicichBound B s.card := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, dvornicichBound]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [Polynomial.coeff_one, hk]
  | cons r t ih =>
    have hrt : ∀ x ∈ t, NumberField.absMulHeight₁ x ≤ B := fun x hx ↦
      hs x (Multiset.mem_cons_of_mem hx)
    have hr : NumberField.absMulHeight₁ r ≤ B := hs r (Multiset.mem_cons_self r t)
    have hcard : (r ::ₘ t).card = t.card + 1 := Multiset.card_cons r t
    rw [Multiset.map_cons, Multiset.prod_cons, hcard]
    let Q := (t.map (fun x ↦ Polynomial.X - Polynomial.C x)).prod
    have hQ : ∀ j, NumberField.absMulHeight₁ (Q.coeff j) ≤ dvornicichBound B t.card := fun j ↦
      ih hrt j
    have h1C := one_le_dvornicichBound hB t.card
    dsimp only [dvornicichBound]
    rw [sub_mul]
    change NumberField.absMulHeight₁ ((Polynomial.X * Q - Polynomial.C r * Q).coeff k) ≤
      2 * B * dvornicichBound B t.card ^ 2
    cases k with
    | zero =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub]
      rw [NumberField.absMulHeight₁_neg]
      have hmul := (NumberField.absMulHeight₁_mul_le_of_isAlgebraic r (Q.coeff 0)).trans
        (mul_le_mul hr (hQ 0) (zero_le_one.trans (NumberField.one_le_absMulHeight₁ _))
          (by positivity))
      have hC_le : dvornicichBound B t.card ≤ 2 * dvornicichBound B t.card ^ 2 := by nlinarith
      exact hmul.trans (by
        have := mul_le_mul_of_nonneg_left hC_le (zero_le_one.trans hB)
        linarith)
    | succ j =>
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hsub := NumberField.absMulHeight₁_sub_le_of_isAlgebraic (Q.coeff j) (r * Q.coeff (j + 1))
      have hmul := (NumberField.absMulHeight₁_mul_le_of_isAlgebraic r (Q.coeff (j + 1))).trans
        (mul_le_mul hr (hQ (j + 1)) (zero_le_one.trans (NumberField.one_le_absMulHeight₁ _))
          (by positivity))
      have hsub2 : 2 * NumberField.absMulHeight₁ (Q.coeff j) *
            NumberField.absMulHeight₁ (r * Q.coeff (j + 1)) ≤
          2 * dvornicichBound B t.card * (B * dvornicichBound B t.card) := by
        have hpos1 : 0 ≤ NumberField.absMulHeight₁ (Q.coeff j) :=
          zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
        have hpos2 : 0 ≤ NumberField.absMulHeight₁ (r * Q.coeff (j + 1)) :=
          zero_le_one.trans (NumberField.one_le_absMulHeight₁ _)
        gcongr
        exact hQ j
      nlinarith

/-- **Dvornicich–Zannier Relative Northcott Theorem**: if `L` satisfies Property (N) (so in
particular `L / ℚ` is algebraic) and `F / L` is algebraic over `ℚ` (`[Algebra.IsAlgebraic ℚ F]`),
then for every `d : ℕ`, the set `{α : F | [L(α) : L] ≤ d}` satisfies Property (N). -/
theorem hasPropertyN_bounded_degree_over {L F : Type*} [Field L] [CharZero L]
    [Field F] [CharZero F] [Algebra L F] [Algebra.IsAlgebraic ℚ F]
    (hL : HasPropertyN (Set.univ : Set L)) (d : ℕ) :
    HasPropertyN {α : F | Module.finrank L L⟮α⟯ ≤ d} := by
  classical
  refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun B hB ↦ ?_⟩
  let M : ℝ := dvornicichBound B d
  let CoeffSet : Set L := {c : L | c ∈ (Set.univ : Set L) ∧ NumberField.absMulHeight₁ c ≤ M}
  have hCoeff_fin : CoeffSet.Finite := hL.finite_le M
  let _ : Fintype CoeffSet := hCoeff_fin.fintype
  let PolySet : Set L[X] :=
    {P : L[X] | P ≠ 0 ∧ P.natDegree ≤ d ∧ ∀ k : ℕ, P.coeff k ∈ CoeffSet}
  let toTuple : PolySet → (Fin (d + 1) → CoeffSet) := fun P i ↦
    ⟨P.val.coeff (i : ℕ), P.property.2.2 i⟩
  have htoTuple_inj : Function.Injective toTuple := by
    rintro ⟨P, hP0, hPdeg, hPc⟩ ⟨Q, hQ0, hQdeg, hQc⟩ hPQ
    apply Subtype.ext
    ext k
    by_cases hk : k < d + 1
    · exact congrArg Subtype.val (congrFun hPQ ⟨k, hk⟩)
    · have hkP : P.natDegree < k := lt_of_le_of_lt hPdeg (not_lt.mp hk)
      have hkQ : Q.natDegree < k := lt_of_le_of_lt hQdeg (not_lt.mp hk)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkP,
        Polynomial.coeff_eq_zero_of_natDegree_lt hkQ]
  have hPoly_fin : PolySet.Finite := Finite.of_injective toTuple htoTuple_inj
  let RootsUnion : Set F :=
    ⋃ P ∈ PolySet, {α : F | Polynomial.aeval α P = 0}
  have hRoots_fin : RootsUnion.Finite := by
    refine hPoly_fin.biUnion fun P hP ↦ ?_
    have hPmap_ne : P.map (algebraMap L F) ≠ 0 := Polynomial.map_ne_zero hP.1
    have hset : {α : F | Polynomial.aeval α P = 0} =
        ((P.map (algebraMap L F)).roots.toFinset : Set F) := by
      ext α
      rw [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hPmap_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
    rw [hset]
    exact Finset.finite_toSet _
  refine hRoots_fin.subset fun α ⟨hdeg_le, hH_le⟩ ↦ ?_
  let P : L[X] := minpoly L α
  have hα_intQ : IsIntegral ℚ α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hα_intL : IsIntegral L α := hα_intQ.tower_top
  have hP0 : P ≠ 0 := minpoly.ne_zero hα_intL
  have hPdeg : P.natDegree ≤ d := by
    rw [← IntermediateField.adjoin.finrank hα_intL]
    exact hdeg_le
  let E := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ F E
  have hsplits : ((P.map (algebraMap L F)).map (algebraMap F E)).Splits := IsAlgClosed.splits _
  have hmap_eq : (P.map (algebraMap L F)).map (algebraMap F E) = P.map (algebraMap L E) := by
    rw [Polynomial.map_map, IsScalarTower.algebraMap_eq L F E]
  rw [hmap_eq] at hsplits
  have hP_prod : P.map (algebraMap L E) =
      ((P.map (algebraMap L E)).roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod :=
    hsplits.eq_prod_roots_of_monic ((minpoly.monic hα_intL).map (algebraMap L E))
  have hroots_bound : ∀ r ∈ (P.map (algebraMap L E)).roots, NumberField.absMulHeight₁ r ≤ B := by
    intro r hr
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hP0), Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    have hQ_dvd : P ∣ (minpoly ℚ α).map (algebraMap ℚ L) := by
      refine minpoly.dvd L α ?_
      have : Polynomial.aeval α ((minpoly ℚ α).map (algebraMap ℚ L)) =
          Polynomial.aeval α (minpoly ℚ α) := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [this, minpoly.aeval]
    have hQE_dvd : P.map (algebraMap L E) ∣ (minpoly ℚ α).map (algebraMap ℚ E) := by
      rw [show (minpoly ℚ α).map (algebraMap ℚ E) =
          ((minpoly ℚ α).map (algebraMap ℚ L)).map (algebraMap L E) by
        rw [Polynomial.map_map, IsScalarTower.algebraMap_eq ℚ L E]]
      exact Polynomial.map_dvd (algebraMap L E) hQ_dvd
    have hr_Q : Polynomial.aeval r (minpoly ℚ α) = 0 := by
      obtain ⟨Q, hQ⟩ := hQE_dvd
      have := congrArg (Polynomial.eval r) hQ
      simp only [Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
        hr, zero_mul] at this
      exact this
    have hmin_eq : minpoly ℚ r = minpoly ℚ α :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα_intQ) hr_Q
        (minpoly.monic hα_intQ)).symm
    rw [NumberField.absMulHeight₁_eq_of_minpoly_eq hmin_eq]
    exact hH_le
  have hcard_le : (P.map (algebraMap L E)).roots.card ≤ d :=
    hsplits.natDegree_eq_card_roots.symm.le.trans
      ((Polynomial.natDegree_map_le).trans hPdeg)
  have hPc : ∀ k : ℕ, P.coeff k ∈ CoeffSet := fun k ↦ by
    refine ⟨Set.mem_univ _, ?_⟩
    have hcoeff_eq : NumberField.absMulHeight₁ (P.coeff k) =
        NumberField.absMulHeight₁ ((P.map (algebraMap L E)).coeff k) := by
      rw [Polynomial.coeff_map, NumberField.absMulHeight₁_map]
    rw [hcoeff_eq, hP_prod]
    exact (absMulHeight₁_coeff_prod_le hB _ hroots_bound k).trans
      (dvornicichBound_mono hB hcard_le)
  exact Set.mem_biUnion ⟨hP0, hPdeg, hPc⟩ (minpoly.aeval L α)

/-- **Invariance under finite extensions**: if `L / ℚ` is algebraic with Property (N) and
`F / L` is a finite field extension, then `F` (which is automatically algebraic over `ℚ`) has
Property (N). -/
theorem hasPropertyN_of_finiteDimensional {L F : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [Field F] [CharZero F] [Algebra L F] [FiniteDimensional L F]
    (hL : HasPropertyN (Set.univ : Set L)) :
    HasPropertyN (Set.univ : Set F) := by
  have : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ L F
  refine (hasPropertyN_bounded_degree_over hL (Module.finrank L F)).subset fun α _ ↦ ?_
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (L⟮α⟯).val.toLinearMap) (L⟮α⟯).val.injective

end DvornicichZannier

/-! ### 5. The Bombieri–Zannier Open Question and Canonical Witnesses -/

section BombieriZannier

/-- **Bombieri–Zannier Question over a characteristic-zero base field `K`**: does `K^{(d)}`
(represented canonically on `AlgebraicClosure K` via
`IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d`) satisfy Property (N)? -/
def BombieriZannierQuestionFor (K : Type*) [Field K] [CharZero K]
    (d : ℕ) : Prop :=
  HasPropertyN
    (IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d : Set (AlgebraicClosure K))

/-- Unfolding lemma for `Field.BombieriZannierQuestionFor`. -/
theorem bombieriZannierQuestionFor_def (K : Type*) [Field K] [CharZero K]
    (d : ℕ) :
    BombieriZannierQuestionFor K d =
      HasPropertyN (IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d :
        Set (AlgebraicClosure K)) := by
  rw [BombieriZannierQuestionFor]

/-- **Bombieri–Zannier Question (2001)** over `ℚ`: does `ℚ^{(d)}` have Property (N)? -/
def BombieriZannierQuestion (d : ℕ) : Prop :=
  BombieriZannierQuestionFor ℚ d

/-- Unfolding lemma for `Field.BombieriZannierQuestion`. -/
theorem bombieriZannierQuestion_def (d : ℕ) :
    BombieriZannierQuestion d = BombieriZannierQuestionFor ℚ d := by
  rw [BombieriZannierQuestion]

/-- Invariance of `Field.BombieriZannierQuestionFor K d` across any algebraically closed
extension `Ω / K` of characteristic zero. -/
theorem bombieriZannierQuestionFor_iff (K : Type*) [Field K] [CharZero K]
    (d : ℕ) (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω]
    [IsAlgClosed Ω] :
    BombieriZannierQuestionFor K d ↔
      HasPropertyN (IntermediateField.boundedDegreeCompositum K Ω d : Set Ω) := by
  let φ : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  have him : φ '' (IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d :
        Set (AlgebraicClosure K)) =
      (IntermediateField.boundedDegreeCompositum K Ω d : Set Ω) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmap : (IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d).map φ ≤
          IntermediateField.boundedDegreeCompositum K Ω d := by
        rw [IntermediateField.boundedDegreeCompositum_def]
        refine IntermediateField.map_le_iff_le_comap.mpr (sSup_le fun E ⟨hEfin, hEdeg⟩ ↦ ?_)
        let e : E ≃ₐ[K] E.map φ := E.equivMap φ
        have : FiniteDimensional K (E.map φ) := e.toLinearEquiv.finiteDimensional
        have hdeg' : Module.finrank K (E.map φ) ≤ d :=
          e.symm.toLinearEquiv.finrank_eq.trans_le hEdeg
        exact IntermediateField.map_le_iff_le_comap.mp
          (IntermediateField.le_boundedDegreeCompositum (E.map φ) hdeg')
      exact hmap ⟨x, hx, rfl⟩
    · intro hy
      have hsub : IntermediateField.boundedDegreeCompositum K Ω d ≤
          (IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d).map φ := by
        rw [IntermediateField.boundedDegreeCompositum_def]
        refine sSup_le fun E ⟨hEfin, hEdeg⟩ z hz ↦ ?_
        have hle_range : E ≤ φ.fieldRange := fun w hw ↦ by
          have hw_int : IsIntegral K w :=
            ((Algebra.IsIntegral.isIntegral (R := K) (⟨w, hw⟩ : E)).map E.val)
          let P : K[X] := minpoly K w
          have hsplits : (P.map (algebraMap K (AlgebraicClosure K))).Splits :=
            IsAlgClosed.splits _
          have hprod : P.map (algebraMap K (AlgebraicClosure K)) =
              ((P.map (algebraMap K (AlgebraicClosure K))).roots.map
                (fun r ↦ Polynomial.X - Polynomial.C r)).prod :=
            hsplits.eq_prod_roots_of_monic ((minpoly.monic hw_int).map _)
          have hprodΩ : P.map (algebraMap K Ω) =
              ((P.map (algebraMap K (AlgebraicClosure K))).roots.map
                (fun r ↦ Polynomial.X - Polynomial.C (φ r))).prod := by
            have hmp := congrArg (Polynomial.map φ.toRingHom) hprod
            have hcomp : φ.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = algebraMap K Ω :=
              φ.comp_algebraMap
            rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod,
              Multiset.map_map] at hmp
            simpa [Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C] using hmp
          have heval : Polynomial.eval w (P.map (algebraMap K Ω)) = 0 := by
            rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval K w
          rw [hprodΩ, Polynomial.eval_multiset_prod, Multiset.map_map,
            Multiset.prod_eq_zero_iff] at heval
          obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp heval
          simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hr
          exact AlgHom.mem_fieldRange.mpr ⟨r, hr.symm⟩
        let E₀ : IntermediateField K (AlgebraicClosure K) := E.comap φ
        have hmap_E₀ : E₀.map φ = E := by
          ext w
          refine ⟨?_, fun hw ↦ ?_⟩
          · rintro ⟨r, hr, rfl⟩; exact hr
          · obtain ⟨r, hr⟩ := hle_range hw
            exact ⟨r, by change φ.toRingHom r ∈ E; rw [hr]; exact hw, hr⟩
        let e₀ : E₀ ≃ₐ[K] E :=
          (E₀.equivMap φ).trans (IntermediateField.equivOfEq hmap_E₀)
        have : FiniteDimensional K E₀ := e₀.symm.toLinearEquiv.finiteDimensional
        have hdeg₀ : Module.finrank K E₀ ≤ d :=
          e₀.toLinearEquiv.finrank_eq.trans_le hEdeg
        have hE₀_le : E₀ ≤ IntermediateField.boundedDegreeCompositum K (AlgebraicClosure K) d :=
          IntermediateField.le_boundedDegreeCompositum E₀ hdeg₀
        obtain ⟨r, hr⟩ := hle_range hz
        have hr_mem : r ∈ E₀ := by change φ.toRingHom r ∈ E; rw [hr]; exact hz
        exact ⟨r, hE₀_le hr_mem, hr⟩
      exact hsub hy
  rw [bombieriZannierQuestionFor_def, ← him]
  exact (hasPropertyN_image_iff φ.toRingHom _).symm

/-- Positive witness: `ℚ` satisfies Property (N). -/
theorem hasPropertyN_rat_witness : HasPropertyN (Set.univ : Set ℚ) :=
  hasPropertyN_numberField ℚ

/-- Trivial base case of Bombieri–Zannier's question: `ℚ^{(1)} = ℚ` satisfies Property (N). -/
theorem bombieriZannierQuestion_one : BombieriZannierQuestion 1 := by
  have hbot : IntermediateField.boundedDegreeCompositum ℚ (AlgebraicClosure ℚ) 1 = ⊥ := by
    refine le_antisymm ?_ (IntermediateField.le_boundedDegreeCompositum ⊥ (by simp))
    rw [IntermediateField.boundedDegreeCompositum_def]
    refine sSup_le fun E ⟨_, hdeg⟩ ↦ ?_
    have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
    have h1 : Module.finrank ℚ E = 1 := by omega
    exact (IntermediateField.finrank_eq_one_iff.mp h1).le
  rw [bombieriZannierQuestion_def, bombieriZannierQuestionFor_def, hbot]
  let _ : NumberField ↥(⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := {}
  exact (hasPropertyN_intermediateField_iff _).mpr (hasPropertyN_numberField _)

/-- Negative witness: no algebraically closed field `Ω` of characteristic zero satisfies
Property (N), since it contains infinitely many prime-order roots of unity `ζ_p`,
all of height `1`. -/
theorem not_hasPropertyN_of_isAlgClosed (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] :
    ¬ HasPropertyN (Set.univ : Set Ω) := by
  intro hN
  have hroot : ∀ p : {p : ℕ // p.Prime}, ∃ ζ : Ω, IsPrimitiveRoot ζ p.val := by
    rintro ⟨p, hp⟩
    have hpos : 0 < p := hp.pos
    have hdeg : (Polynomial.cyclotomic p Ω).degree ≠ 0 := by
      have hnat : (Polynomial.cyclotomic p Ω).natDegree = Nat.totient p :=
        Polynomial.natDegree_cyclotomic p Ω
      have htot : 0 < Nat.totient p := Nat.totient_pos.mpr hpos
      have htot_gt : 1 ≤ Nat.totient p := by
        rw [Nat.totient_prime hp]
        exact Nat.sub_le_sub_right hp.two_le 1
      have hne : (Polynomial.cyclotomic p Ω) ≠ 0 := Polynomial.cyclotomic_ne_zero p Ω
      rw [Polynomial.degree_eq_natDegree hne, hnat]
      exact_mod_cast (show Nat.totient p ≠ 0 by omega)
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Ω) hdeg
    have : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := p)).mp hζ⟩
  choose ζ hζ using hroot
  have hζ_inj : Function.Injective ζ := fun ⟨p, hp⟩ ⟨q, hq⟩ hEq ↦ by
    have h1 := (hζ ⟨p, hp⟩).pow_eq_one
    have hord_p : orderOf (ζ ⟨p, hp⟩) = p := (hζ ⟨p, hp⟩).eq_orderOf.symm
    have hord_q : orderOf (ζ ⟨q, hq⟩) = q := (hζ ⟨q, hq⟩).eq_orderOf.symm
    have hpq : p = q := by rw [← hord_p, hEq, hord_q]
    exact Subtype.ext hpq
  have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
  have hinf : (Set.range ζ).Infinite := Set.infinite_range_of_injective hζ_inj
  have hsub : Set.range ζ ⊆ {x : Ω | x ∈ (Set.univ : Set Ω) ∧ NumberField.absMulHeight₁ x ≤ 1} := by
    rintro _ ⟨p, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    have hfin : IsOfFinOrder (ζ p) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val, p.property.pos, (hζ p).pow_eq_one⟩
    have hint : IsIntegral ℚ (ζ p) :=
      IsIntegral.of_pow p.property.pos ((hζ p).pow_eq_one ▸ isIntegral_one)
    rw [(NumberField.absMulHeight₁_eq_one_iff hint).mpr (Or.inr hfin)]
  exact hinf ((hN.finite_le 1).subset hsub)

end BombieriZannier

end Field

