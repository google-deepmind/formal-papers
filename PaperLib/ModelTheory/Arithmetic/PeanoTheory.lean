module

public import PaperLib.ModelTheory.Arithmetic.GalaxyOrder
public import PaperLib.ModelTheory.Arithmetic.RobinsonSemiring

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.ModelTheory.Semantics

/-!
# First-Order Peano Arithmetic $\mathsf{PA}$, Definable Extremal Principles, and Overspill

This module completes the sharpness analysis of parity division on Kaye's nonstandard polynomial
semiring `NonnegIntPoly` ($\mathbb{Z}[X]_{\ge 0}$), axiomatizes first-order Peano arithmetic
`FirstOrder.Arithmetic.peanoTheory` ($\mathsf{PA}$) by adjoining the parametric first-order
induction schema to `paMinusTheory`, proves soundness on `ℕ` and parity division across all models
of `peanoTheory` (separating `peanoTheory` from `paMinusTheory`), and establishes definable
induction, the definable least-number and bounded-maximum principles, Robinson's strong overspill,
undefinability of the standard cut over arbitrary parameter sets, and sharp underspill.

## Main declarations

- `FirstOrder.Arithmetic.NonnegIntPoly.XElem`, `FirstOrder.Arithmetic.NonnegIntPoly.XGalaxy`,
  `FirstOrder.Arithmetic.NonnegIntPoly.XGalaxy_le`,
  `FirstOrder.Arithmetic.NonnegIntPoly.isLeast_XGalaxy`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_noMinOrder_nonstandardGalaxy`,
  `FirstOrder.Arithmetic.NonnegIntPoly.isEmpty_henkin_orderIso`: `[X]_arch` is the least
  nonstandard galaxy of `NonnegIntPoly`, ruling out `NoMinOrder` and `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`.
- `FirstOrder.Language.BoundedFormula.substBound`, `FirstOrder.Arithmetic.substLastZero`,
  `FirstOrder.Arithmetic.substLastSucc`, `FirstOrder.Arithmetic.inductionSentence`,
  `FirstOrder.Arithmetic.peanoInductionSchema`, `FirstOrder.Arithmetic.peanoTheory`,
  `FirstOrder.Arithmetic.instModelsPaMinusOfPeano`: bound-variable substitution, parametric
  induction sentences, induction schema, and first-order Peano arithmetic $\mathsf{PA}$.
- `Nat.models_peanoTheory`, `FirstOrder.Arithmetic.realize_paritySentence_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.hasParityDivision_of_models_paritySentence`,
  `FirstOrder.Arithmetic.hasParityDivision_of_models_peanoTheory`,
  `FirstOrder.Arithmetic.hasParityDivision_of_structure_peanoTheory`,
  `FirstOrder.Arithmetic.NonnegIntPoly.not_models_peanoTheory`,
  `FirstOrder.Arithmetic.peanoTheory_ne_paMinusTheory`,
  `FirstOrder.Arithmetic.not_entails_peanoTheory_paMinusTheory`: soundness of `peanoTheory` on
  `ℕ`, provability of `paritySentence`, and strict separation from `paMinusTheory`.
- `FirstOrder.Arithmetic.definable₁_induction`, `FirstOrder.Arithmetic.definable₁_eq_univ`,
  `FirstOrder.Arithmetic.definable₁_induction_of_structure`,
  `FirstOrder.Arithmetic.definable₁_exists_least`,
  `FirstOrder.Arithmetic.definable₁_exists_isLeast`,
  `FirstOrder.Arithmetic.definable₁_exists_least_of_structure`,
  `FirstOrder.Arithmetic.definable₁_exists_greatest_of_bddAbove`,
  `FirstOrder.Arithmetic.definable₁_exists_isGreatest_of_bddAbove`,
  `FirstOrder.Arithmetic.definable₁_exists_greatest_of_bddAbove_of_structure`: definable
  induction, least-number, and bounded-maximum principles over arbitrary parameter sets `A : Set M`.
- `FirstOrder.Arithmetic.finite_of_definable₁_subset_standard`,
  `FirstOrder.Arithmetic.finite_of_definable₁_subset_range_natCast`,
  `FirstOrder.Arithmetic.exists_nonstandard_of_definable₁_infinite`,
  `FirstOrder.Arithmetic.exists_nonstandard_of_definable₁_infinite_preimage`,
  `FirstOrder.Arithmetic.exists_nonstandard_of_definable₁_eventually`,
  `FirstOrder.Arithmetic.not_definable₁_range_standardEmbedding`,
  `FirstOrder.Arithmetic.not_definable₁_compl_range_standardEmbedding`,
  `FirstOrder.Arithmetic.underspill_of_definable₁`,
  `FirstOrder.Arithmetic.underspill_of_definable₁_compl_subset`: strong overspill, undefinability
  of the standard cut, and sharp underspill in nonstandard models of `peanoTheory`.
-/

@[expose] public section

namespace FirstOrder.Language.BoundedFormula

/-- Simultaneously substitutes terms `σ : Fin n → L.Term (α ⊕ Fin m)` for the `n` bound variables
of `φ : L.BoundedFormula α n`, leaving free variables in `α` unchanged. -/
def substBound {L : Language} {α : Type*} {m : ℕ} :
    ∀ {n : ℕ}, L.BoundedFormula α n → (Fin n → L.Term (α ⊕ Fin m)) → L.BoundedFormula α m
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, σ =>
      .equal (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .rel R ts, σ => .rel R (fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
  | _, .imp φ₁ φ₂, σ => (substBound φ₁ σ).imp (substBound φ₂ σ)
  | n, .all φ, σ =>
      (substBound φ
        (Fin.snoc (fun i : Fin n ↦ (σ i).relabel (Sum.map id Fin.castSucc))
          (Term.var (.inr (Fin.last m))))).all

/-- Realization equivalence for simultaneous substitution `BoundedFormula.substBound`. -/
@[simp, grind =] theorem realize_substBound {L : Language} {M : Type*} [L.Structure M]
    {α : Type*} {n m : ℕ} (φ : L.BoundedFormula α n) (σ : Fin n → L.Term (α ⊕ Fin m))
    (v : α → M) (xs : Fin m → M) :
    (φ.substBound σ).Realize v xs ↔
      φ.Realize v (fun i ↦ (σ i).realize (Sum.elim v xs)) := by
  induction φ generalizing m with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [substBound, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : α ⊕ Fin _ ↦ (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
        Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | rel R ts =>
    simp only [substBound, BoundedFormula.Realize, Term.realize_subst]
    rw [show (fun x : α ⊕ Fin _ ↦ (Sum.elim (Term.var ∘ Sum.inl) σ x).realize (Sum.elim v xs)) =
        Sum.elim v (fun i ↦ (σ i).realize (Sum.elim v xs)) by ext (_ | _) <;> rfl]
  | imp φ₁ φ₂ ih₁ ih₂ => simp only [substBound, BoundedFormula.Realize, ih₁, ih₂]
  | @all l φ ih =>
    simp only [substBound, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ (ih _ _).trans (iff_of_eq (congrArg (φ.Realize v) ?_))
    refine funext (Fin.lastCases (by simp) fun i ↦ ?_)
    simp only [Fin.snoc_castSucc, Term.realize_relabel]
    exact congrArg (Term.realize · (σ i)) (funext fun | .inl _ => rfl | .inr _ => by simp)

end FirstOrder.Language.BoundedFormula

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Sharpness of Parity Division on Kaye's Semiring `NonnegIntPoly` -/

namespace NonnegIntPoly

/-- The indeterminate `NonnegIntPoly.X` packaged as a nonstandard element of `NonnegIntPoly`. -/
noncomputable def XElem : NonstandardElem NonnegIntPoly :=
  ⟨NonnegIntPoly.X, NonnegIntPoly.X_notMem_range_natCast⟩

/-- Definitional equation unfolding `NonnegIntPoly.XElem`. -/
theorem XElem_def : XElem = ⟨NonnegIntPoly.X, NonnegIntPoly.X_notMem_range_natCast⟩ := rfl

/-- Underlying `NonnegIntPoly` value of `NonnegIntPoly.XElem`. -/
@[simp, grind =] theorem coe_XElem : (XElem : NonnegIntPoly) = NonnegIntPoly.X := rfl

/-- The archimedean galaxy `[X]_arch` of the indeterminate `X` in `NonnegIntPoly`. -/
noncomputable def XGalaxy : NonstandardGalaxy NonnegIntPoly := galaxyMk XElem

/-- Definitional equation unfolding `NonnegIntPoly.XGalaxy`. -/
theorem XGalaxy_def : XGalaxy = galaxyMk XElem := rfl

/-- Quotient representative equation `galaxyMk XElem = XGalaxy`. -/
@[simp, grind =] theorem galaxyMk_XElem : galaxyMk XElem = XGalaxy := rfl

private lemma archimedeanEquiv_or_forall_add_lt_of_nonstandard
    (p : NonstandardElem NonnegIntPoly) :
    ArchimedeanEquiv NonnegIntPoly.X p.val ∨
      ∀ n : ℕ, NonnegIntPoly.X + (n : NonnegIntPoly) < p.val := by
  have hp_mem : (p.val : Polynomial ℤ) = 0 ∨ 0 < (p.val : Polynomial ℤ).leadingCoeff :=
    mem_nonnegIntPolySubsemiring_iff.mp p.val.property
  have hp_ne : (p.val : Polynomial ℤ) ≠ 0 := fun h0 ↦
    p.property ⟨0, Subtype.ext (by rw [NonnegIntPoly.val_natCast, h0, Nat.cast_zero])⟩
  have hp_lc : 0 < (p.val : Polynomial ℤ).leadingCoeff := hp_mem.resolve_left hp_ne
  have hp_deg_pos : 0 < (p.val : Polynomial ℤ).natDegree := by
    by_contra h0
    have hdeg0 : (p.val : Polynomial ℤ).natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have hc_pos : 0 < c := by rw [← hc, Polynomial.leadingCoeff_C] at hp_lc; exact hp_lc
    refine p.property ⟨c.toNat, Subtype.ext ?_⟩
    rw [NonnegIntPoly.val_natCast, ← hc, ← Polynomial.C_eq_natCast]
    exact congrArg Polynomial.C (Int.toNat_of_nonneg hc_pos.le)
  by_cases h1 : (p.val : Polynomial ℤ).natDegree = 1 ∧ (p.val : Polynomial ℤ).leadingCoeff = 1
  · left
    have hdeg_le : (p.val : Polynomial ℤ).degree ≤ 1 :=
      Polynomial.degree_le_of_natDegree_le h1.1.le
    have hcoeff1 : (p.val : Polynomial ℤ).coeff 1 = 1 := by
      rw [← h1.1, ← Polynomial.leadingCoeff, h1.2]
    have hp_eq :
        (p.val : Polynomial ℤ) = Polynomial.X + Polynomial.C ((p.val : Polynomial ℤ).coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
      rw [hcoeff1, map_one, one_mul] at h; exact h
    let c0 := (p.val : Polynomial ℤ).coeff 0
    refine archimedeanEquiv_iff.mpr ⟨c0.natAbs, ?_, ?_⟩
    · rw [NonnegIntPoly.le_iff, Subsemiring.coe_add, NonnegIntPoly.val_X,
        NonnegIntPoly.val_natCast, hp_eq, ← Polynomial.C_eq_natCast]
      have hsub : Polynomial.X + Polynomial.C c0 + Polynomial.C (c0.natAbs : ℤ) - Polynomial.X =
          Polynomial.C (c0 + (c0.natAbs : ℤ)) := by rw [Polynomial.C_add]; ring
      rw [hsub, mem_nonnegIntPolySubsemiring_iff, Polynomial.C_eq_zero, Polynomial.leadingCoeff_C]
      have habs := Int.le_natAbs (a := -c0); simp only [Int.natAbs_neg] at habs; omega
    · rw [NonnegIntPoly.le_iff, Subsemiring.coe_add, NonnegIntPoly.val_X,
        NonnegIntPoly.val_natCast, hp_eq, ← Polynomial.C_eq_natCast]
      have hsub : Polynomial.X + Polynomial.C (c0.natAbs : ℤ) - (Polynomial.X + Polynomial.C c0) =
          Polynomial.C ((c0.natAbs : ℤ) - c0) := by rw [Polynomial.C_sub]; ring
      rw [hsub, mem_nonnegIntPolySubsemiring_iff, Polynomial.C_eq_zero, Polynomial.leadingCoeff_C]
      have habs := Int.le_natAbs (a := c0); omega
  · right; intro n
    rw [NonnegIntPoly.lt_iff, Subsemiring.coe_add, NonnegIntPoly.val_X, NonnegIntPoly.val_natCast]
    have hdeg_xn : (Polynomial.X + (n : Polynomial ℤ)).degree = 1 := by
      by_cases hn : n = 0
      · subst hn; simp
      · rw [Polynomial.degree_add_eq_left_of_degree_lt]
        · exact Polynomial.degree_X
        · exact (Polynomial.degree_natCast_le n).trans_lt (by rw [Polynomial.degree_X]; decide)
    by_cases hd : (p.val : Polynomial ℤ).natDegree = 1
    · have hne1 : (p.val : Polynomial ℤ).leadingCoeff ≠ 1 := fun hc1 ↦ h1 ⟨hd, hc1⟩
      have hsub : (p.val : Polynomial ℤ) - (Polynomial.X + (n : Polynomial ℤ)) =
          Polynomial.C ((p.val : Polynomial ℤ).coeff 1 - 1) * Polynomial.X +
            Polynomial.C ((p.val : Polynomial ℤ).coeff 0 - (n : ℤ)) := by
        have hdeg_le : (p.val : Polynomial ℤ).degree ≤ 1 :=
          Polynomial.degree_le_of_natDegree_le hd.le
        conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg_le]
        rw [← Polynomial.C_eq_natCast, Polynomial.C_sub, Polynomial.C_sub, Polynomial.C_1]; ring
      rw [hsub]
      have hc1 : (p.val : Polynomial ℤ).coeff 1 = (p.val : Polynomial ℤ).leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd]
      have hc1_pos : 0 < (p.val : Polynomial ℤ).coeff 1 - 1 := by omega
      by_cases hc0 : (p.val : Polynomial ℤ).coeff 0 - (n : ℤ) = 0
      · rw [hc0, map_zero, add_zero, Polynomial.leadingCoeff_C_mul_X]; exact hc1_pos
      · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
        · rw [Polynomial.leadingCoeff_C_mul_X]; exact hc1_pos
        · rw [Polynomial.degree_C hc0, Polynomial.degree_C_mul_X hc1_pos.ne']; decide
    · have hd2 : 1 < (p.val : Polynomial ℤ).natDegree := by omega
      have hdeg_lt :
          (-(Polynomial.X + (n : Polynomial ℤ))).degree < (p.val : Polynomial ℤ).degree := by
        rw [Polynomial.degree_neg, hdeg_xn, Polynomial.degree_eq_natDegree hp_ne]
        exact WithBot.coe_lt_coe.mpr hd2
      rw [sub_eq_add_neg, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt]; exact hp_lc

/-- In Kaye's polynomial semiring `NonnegIntPoly`, `XGalaxy` is less than or equal to every
nonstandard galaxy. -/
theorem XGalaxy_le (g : NonstandardGalaxy NonnegIntPoly) : XGalaxy ≤ g := by
  obtain ⟨p, rfl⟩ := galaxyMk_surjective g
  rw [XGalaxy_def, galaxyMk_le_galaxyMk_iff, coe_XElem]
  exact (archimedeanEquiv_or_forall_add_lt_of_nonstandard p).elim Or.inr fun hlt ↦
    Or.inl (by simpa using (hlt 0).le)

/-- `XGalaxy` is the least element of `Set.univ : Set (NonstandardGalaxy NonnegIntPoly)`. -/
theorem isLeast_XGalaxy : IsLeast (Set.univ : Set (NonstandardGalaxy NonnegIntPoly)) XGalaxy :=
  ⟨trivial, fun g _ ↦ XGalaxy_le g⟩

/-- `NonstandardGalaxy NonnegIntPoly` does not satisfy `NoMinOrder`, because `XGalaxy` is its
minimum element. -/
theorem not_noMinOrder_nonstandardGalaxy : ¬ NoMinOrder (NonstandardGalaxy NonnegIntPoly) :=
  fun hnm ↦ let ⟨g, hg⟩ := hnm.exists_lt XGalaxy; not_lt_of_ge (XGalaxy_le g) hg

/-- Kaye's polynomial semiring `NonnegIntPoly` is not order-isomorphic to Henkin's countable order
type `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem isEmpty_henkin_orderIso : IsEmpty (NonnegIntPoly ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  isEmpty_henkin_orderIso_of_exists_isLeast_galaxy ⟨XGalaxy, isLeast_XGalaxy⟩

end NonnegIntPoly

/-! ### 2. Parametric First-Order Induction Schema and `peanoTheory` -/

/-- Substitutes the constant `0` for the last bound variable `v_k` of a bounded
`Language.arithmetic`-formula `φ` of bound arity `k + 1`, keeping `v_0, …, v_{k-1}` unchanged. -/
def substLastZero {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.BoundedFormula Empty k :=
  φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) 0)

/-- Definitional equation unfolding `substLastZero`. -/
theorem substLastZero_def {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substLastZero φ = φ.substBound (Fin.snoc (fun i : Fin k ↦ &i) 0) := rfl

/-- Substitutes `v_k + 1` for the last bound variable `v_k` of a bounded
`Language.arithmetic`-formula `φ` of bound arity `k + 1`, keeping `v_0, …, v_{k-1}` unchanged. -/
def substLastSucc {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.BoundedFormula Empty (k + 1) :=
  φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i)) (&(Fin.last k) + 1))

/-- Definitional equation unfolding `substLastSucc`. -/
theorem substLastSucc_def {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    substLastSucc φ =
      φ.substBound (Fin.snoc (fun i : Fin k ↦ &(Fin.castSucc i)) (&(Fin.last k) + 1)) := rfl

/-- The parametric induction sentence `Ind_φ` in `Language.arithmetic` associated to a bounded
formula `φ` of bound arity `k + 1`, universally quantifying the `k` parameter variables and
asserting `(φ(u, 0) ∧ ∀ x, φ(u, x) → φ(u, x + 1)) → ∀ x, φ(u, x)`. -/
def inductionSentence {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    Language.arithmetic.Sentence :=
  ((substLastZero φ ⊓ ∀' (φ ⟹ substLastSucc φ)) ⟹ ∀' φ).alls

/-- Definitional equation unfolding `inductionSentence`. -/
theorem inductionSentence_def {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    inductionSentence φ =
      (((substLastZero φ ⊓ ∀' (φ ⟹ substLastSucc φ)) ⟹ ∀' φ).alls) := rfl

section RealizeInductionSentence
variable {M : Type*} [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]

/-- Semantics of `substLastZero φ` in a compatible arithmetic structure: evaluates `φ` with last
bound variable set to `0`. -/
@[simp, grind =] theorem realize_substLastZero {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (v : Empty → M) (u : Fin k → M) :
    (substLastZero φ).Realize v u ↔ φ.Realize v (Fin.snoc u 0) := by
  rw [substLastZero_def, realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize v) (funext (Fin.lastCases (by simp) fun i ↦ by simp)))

/-- Semantics of `substLastSucc φ` in a compatible arithmetic structure: evaluates `φ` with last
bound variable incremented by `1`. -/
@[simp, grind =] theorem realize_substLastSucc {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (v : Empty → M)
    (xs : Fin (k + 1) → M) :
    (substLastSucc φ).Realize v xs ↔
      φ.Realize v (Fin.snoc (Fin.init xs) (xs (Fin.last k) + 1)) := by
  rw [substLastSucc_def, realize_substBound]
  exact iff_of_eq
    (congrArg (φ.Realize v) (funext (Fin.lastCases (by simp) fun i ↦ by simp [Fin.init])))

/-- Semantics of `inductionSentence φ` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_inductionSentence {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    M ⊨ inductionSentence φ ↔
      ∀ u : Fin k → M,
        (φ.Realize default (Fin.snoc u 0) ∧
          ∀ x : M, φ.Realize default (Fin.snoc u x) →
            φ.Realize default (Fin.snoc u (x + 1))) →
          ∀ x : M, φ.Realize default (Fin.snoc u x) := by
  rw [inductionSentence_def, Sentence.realize_alls]
  have hemp : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  simp [hemp]

end RealizeInductionSentence

/-- The first-order parametric induction schema consisting of `inductionSentence φ` for all
bound arities `k : ℕ` and bounded `Language.arithmetic`-formulas `φ` of bound arity `k + 1`. -/
def peanoInductionSchema : Language.arithmetic.Theory :=
  {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
    σ = inductionSentence φ}

/-- Definitional equation unfolding `peanoInductionSchema`. -/
theorem peanoInductionSchema_def :
    peanoInductionSchema =
      {σ | ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
        σ = inductionSentence φ} := rfl

/-- Membership characterization for `peanoInductionSchema`. -/
@[simp, grind =] theorem mem_peanoInductionSchema_iff {σ : Language.arithmetic.Sentence} :
    σ ∈ peanoInductionSchema ↔
      ∃ (k : ℕ) (φ : Language.arithmetic.BoundedFormula Empty (k + 1)),
        σ = inductionSentence φ := Iff.rfl

/-- Every parametric induction sentence belongs to `peanoInductionSchema`. -/
theorem inductionSentence_mem_peanoInductionSchema {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    inductionSentence φ ∈ peanoInductionSchema := ⟨k, φ, rfl⟩

/-- First-order Peano arithmetic `peanoTheory` ($\mathsf{PA}$): the union of Robinson's finite
discrete ordered semiring theory `paMinusTheory` and `peanoInductionSchema`. -/
def peanoTheory : Language.arithmetic.Theory := paMinusTheory ∪ peanoInductionSchema

/-- Definitional equation unfolding `peanoTheory`. -/
theorem peanoTheory_def : peanoTheory = paMinusTheory ∪ peanoInductionSchema := rfl

/-- `paMinusTheory` is a subtheory of `peanoTheory`. -/
theorem paMinusTheory_subset_peanoTheory : paMinusTheory ⊆ peanoTheory := Set.subset_union_left

/-- `peanoInductionSchema` is a subtheory of `peanoTheory`. -/
theorem peanoInductionSchema_subset_peanoTheory : peanoInductionSchema ⊆ peanoTheory :=
  Set.subset_union_right

/-- Every parametric induction sentence belongs to `peanoTheory`. -/
theorem inductionSentence_mem_peanoTheory {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) :
    inductionSentence φ ∈ peanoTheory :=
  peanoInductionSchema_subset_peanoTheory (inductionSentence_mem_peanoInductionSchema φ)

/-- Every model of `peanoTheory` is canonically a model of `paMinusTheory`. -/
instance instModelsPaMinusOfPeano (M : Type*) [Language.arithmetic.Structure M]
    [h : M ⊨ peanoTheory] : M ⊨ paMinusTheory :=
  h.mono paMinusTheory_subset_peanoTheory

/-! ### 3. Soundness on `ℕ`, Parity Division, and Separation from `paMinusTheory` -/

end FirstOrder.Arithmetic

namespace Nat

/-- Standard arithmetic `ℕ` models full first-order Peano arithmetic
`FirstOrder.Arithmetic.peanoTheory`. -/
instance models_peanoTheory : ℕ ⊨ FirstOrder.Arithmetic.peanoTheory := by
  rw [FirstOrder.Arithmetic.peanoTheory_def, FirstOrder.Language.Theory.model_union_iff]
  refine ⟨inferInstance, FirstOrder.Language.Theory.model_iff _ |>.mpr ?_⟩
  rintro _ ⟨k, φ, rfl⟩; rw [FirstOrder.Arithmetic.realize_inductionSentence]
  intro u ⟨h0, hstep⟩ x
  induction x with | zero => exact h0 | succ n ih => exact hstep n ih

end Nat

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-- Every model `M ⊨ peanoTheory` satisfies `paritySentence`
`∀ x, ∃ q, x = (1 + 1) * q ∨ x = (1 + 1) * q + 1`. -/
theorem realize_paritySentence_of_models_peanoTheory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory] :
    M ⊨ paritySentence := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  let φ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' ((&0 =' ((1 + 1) * &1)) ⊔ (&0 =' ((1 + 1) * &1 + 1)))
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at hind
  have hreal : ∀ u : Fin 0 → M, ∀ x : M,
      φ.Realize default (Fin.snoc u x) ↔ ∃ q : M, x = (1 + 1) * q ∨ x = (1 + 1) * q + 1 :=
    fun u x ↦ by simp [φ, Fin.snoc]
  rw [realize_paritySentence]; intro x
  refine (hreal default x).mp (hind default ⟨?_, ?_⟩ x)
  · rw [hreal]; exact ⟨0, Or.inl (mul_zero _).symm⟩
  · intro y hy; rw [hreal] at hy ⊢
    rcases hy with ⟨q, rfl | rfl⟩
    · exact ⟨q, Or.inr rfl⟩
    · exact ⟨q + 1, Or.inl (by ring)⟩

/-- Every compatible commutative semiring `M` modelling `paritySentence` satisfies
`HasParityDivision M`. -/
theorem hasParityDivision_of_models_paritySentence {M : Type*}
    [CommSemiring M] [LE M] [CompatibleArithmetic M]
    (hpar : M ⊨ paritySentence) : HasParityDivision M := by
  rw [hasParityDivision_iff]
  intro x
  obtain ⟨q, hq⟩ := realize_paritySentence.mp hpar x
  exact ⟨q, by simpa only [one_add_one_eq_two] using hq⟩

/-- Every compatible commutative semiring equipped with a linear order that models `peanoTheory`
satisfies `HasParityDivision`. -/
theorem hasParityDivision_of_models_peanoTheory (M : Type*)
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] :
    HasParityDivision M :=
  hasParityDivision_of_models_paritySentence (realize_paritySentence_of_models_peanoTheory M)

/-- On any abstract `Language.arithmetic.Structure` modelling `peanoTheory`, the induced
commutative semiring `commSemiringOfPaMinus M` satisfies `HasParityDivision`. -/
theorem hasParityDivision_of_structure_peanoTheory (M : Type*)
    [Language.arithmetic.Structure M] [M ⊨ peanoTheory] :
    @HasParityDivision M (commSemiringOfPaMinus M).toSemiring := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  exact hasParityDivision_of_models_peanoTheory M

/-- Kaye's polynomial semiring `NonnegIntPoly` does not model `peanoTheory`. -/
theorem NonnegIntPoly.not_models_peanoTheory : ¬ (NonnegIntPoly ⊨ peanoTheory) := fun h ↦
  NonnegIntPoly.not_realize_paritySentence_nonnegIntPoly
    (@realize_paritySentence_of_models_peanoTheory NonnegIntPoly _ h)

/-- `peanoTheory` is strictly stronger than `paMinusTheory` as a set of sentences. -/
theorem peanoTheory_ne_paMinusTheory : peanoTheory ≠ paMinusTheory := fun heq ↦
  NonnegIntPoly.not_models_peanoTheory (heq ▸ NonnegIntPoly.models_paMinusTheory)

/-- Semantic separation of `peanoTheory` from `paMinusTheory`: `ℕ` models `peanoTheory`, whereas
`NonnegIntPoly` is a nontrivial model of `paMinusTheory` that refutes `peanoTheory`. -/
theorem not_entails_peanoTheory_paMinusTheory :
    ℕ ⊨ peanoTheory ∧
      (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
        ¬ (NonnegIntPoly ⊨ peanoTheory)) :=
  ⟨inferInstance, inferInstance, inferInstance, NonnegIntPoly.not_models_peanoTheory⟩

/-! ### 4. Definable Induction, Least-Number, and Bounded-Maximum Principles -/

section DefinableHelpers

private lemma exists_boundedFormula_of_definable₁ {L : Language} {M : Type*} [L.Structure M]
    {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    ∃ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) (u : Fin k → M),
      (∀ i : Fin k, u i ∈ A) ∧ ∀ x : M, x ∈ S ↔ φ.Realize default (Fin.snoc u x) := by
  classical
  rw [Set.Definable₁, Set.definable_iff_finitely_definable] at hS
  obtain ⟨A0, hA0_sub, hA0_def⟩ := hS
  rw [Set.definable_iff_exists_formula_sum] at hA0_def
  obtain ⟨ψ, hψ⟩ := hA0_def
  let k := A0.card
  let e : (A0 : Set M) ≃ Fin k := A0.equivFin
  let g : (A0 : Set M) ⊕ Fin 1 → Empty ⊕ Fin (k + 1) := fun
    | .inl a => .inr (Fin.castSucc (e a))
    | .inr _ => .inr (Fin.last k)
  let φ : L.BoundedFormula Empty (k + 1) :=
    (BoundedFormula.relabel g ψ).castLE (Nat.add_zero (k + 1)).le
  let u : Fin k → M := fun i ↦ (e.symm i : M)
  refine ⟨k, φ, u, fun i ↦ hA0_sub (e.symm i).property, fun x ↦ ?_⟩
  have hx : (![x] ∈ ({v : Fin 1 → M | v 0 ∈ S} : Set (Fin 1 → M))) ↔ x ∈ S := by simp
  rw [← hx, hψ]
  simp only [Set.mem_ofPred_eq, Formula.Realize, φ,
    BoundedFormula.realize_castLE_of_eq (Nat.add_zero (k + 1)), BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize ψ) ?_ (Subsingleton.elim _ _))
  ext (a | j); · simp [g, u]
  · fin_cases j; simp [g]

private lemma definable₁_lower_notMem {L : Language} [L.IsOrdered] {M : Type*} [L.Structure M]
    [LE M] [L.OrderedStructure M] {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L {x : M | ∀ y ≤ x, y ∉ S} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hS ⊢
  obtain ⟨φ, hφ⟩ := hS
  let ψ : L.BoundedFormula (A ⊕ Fin 1) 1 :=
    (BoundedFormula.relabel
      (fun | .inl a => .inl (.inl a) | .inr _ => .inr (Fin.last 0)) φ).castLE
      (Nat.add_zero 1).le
  refine ⟨BoundedFormula.bdAllLe (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))) ψ.not, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_bdAllLe,
    BoundedFormula.realize_not, Term.realize_var, Sum.elim_inl, Sum.elim_inr, ψ,
    BoundedFormula.realize_castLE_of_eq (Nat.add_zero 1), BoundedFormula.realize_relabel]
  refine forall₂_congr fun y _ ↦ not_congr ?_
  have hy : y ∈ S ↔ ![y] ∈ ({w : Fin 1 → M | w 0 ∈ S} : Set (Fin 1 → M)) := by simp
  rw [hy, hφ]; simp only [Set.mem_ofPred_eq, Formula.Realize]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  ext (a | i); · rfl
  · fin_cases i; exact (@Fin.snoc_last 0 (fun _ ↦ M) y default).symm

private lemma definable₁_upperBounds {L : Language} [L.IsOrdered] {M : Type*} [L.Structure M]
    [LE M] [L.OrderedStructure M] {A : Set M} {S : Set M} (hS : A.Definable₁ L S) :
    A.Definable₁ L {z : M | ∀ x ∈ S, x ≤ z} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hS ⊢
  obtain ⟨φ, hφ⟩ := hS
  let ψ : L.BoundedFormula (A ⊕ Fin 1) 1 :=
    (BoundedFormula.relabel
      (fun | .inl a => .inl (.inl a) | .inr _ => .inr (Fin.last 0)) φ).castLE
      (Nat.add_zero 1).le
  refine ⟨∀' (ψ ⟹
    (Term.var (Sum.inr (Fin.last 0))).le (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_le, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    Fin.snoc_last, ψ, BoundedFormula.realize_castLE_of_eq (Nat.add_zero 1),
    BoundedFormula.realize_relabel]
  refine forall_congr' fun x ↦ imp_congr ?_ Iff.rfl
  have hx : x ∈ S ↔ ![x] ∈ ({w : Fin 1 → M | w 0 ∈ S} : Set (Fin 1 → M)) := by simp
  rw [hx, hφ]; simp only [Set.mem_ofPred_eq, Formula.Realize]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) ?_ (Subsingleton.elim _ _))
  ext (a | i); · rfl
  · fin_cases i; exact (@Fin.snoc_last 0 (fun _ ↦ M) x default).symm

private lemma definable₁_Iic {L : Language} [L.IsOrdered] {M : Type*} [L.Structure M]
    [LE M] [L.OrderedStructure M] (A : Set M) {c : M} (hc : c ∈ A) :
    A.Definable₁ L {y : M | y ≤ c} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨(Term.var (Sum.inl (Sum.inr (0 : Fin 1)))).le
    (Term.var (Sum.inl (Sum.inl (⟨c, hc⟩ : A)))), ?_⟩
  ext v; simp [Formula.Realize]

private lemma eq_zero_or_exists_add_one {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] (m : M) (hm : m ≠ 0) :
    ∃ m' : M, m = m' + 1 := by
  have h1m : 1 ≤ m := by
    simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hm.symm)
  obtain ⟨m', hm'⟩ := exists_add_of_le h1m
  exact ⟨m', hm'.trans (add_comm 1 m')⟩

end DefinableHelpers

section DefinablePrinciplesCompatible
variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

/-- **Definable Induction Principle** (elementwise form): for any parameter set `A : Set M` in a
compatible model `M ⊨ peanoTheory` and any `A`-definable subset `S : Set M`, if `0 ∈ S` and
`∀ x ∈ S, x + 1 ∈ S`, then every element of `M` belongs to `S`. -/
theorem definable₁_induction {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (h0 : (0 : M) ∈ S) (hstep : ∀ x ∈ S, x + 1 ∈ S) (x : M) : x ∈ S := by
  obtain ⟨k, φ, u, _, hu⟩ := exists_boundedFormula_of_definable₁ hS
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at hind
  exact (hu x).mpr
    (hind u ⟨(hu 0).mp h0, fun y hy ↦ (hu (y + 1)).mp (hstep y ((hu y).mpr hy))⟩ x)

/-- **Definable Induction Principle** (set-equality form): if `S` is `A`-definable in
`Language.arithmetic`, `0 ∈ S`, and `∀ x ∈ S, x + 1 ∈ S`, then `S = Set.univ`. -/
theorem definable₁_eq_univ {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (h0 : (0 : M) ∈ S) (hstep : ∀ x ∈ S, x + 1 ∈ S) : S = Set.univ :=
  Set.eq_univ_of_forall (definable₁_induction hS h0 hstep)

/-- **Definable Least-Number Principle**: every nonempty `A`-definable subset `S : Set M` in a
compatible model `M ⊨ peanoTheory` possesses a minimum element `m ∈ S`. -/
theorem definable₁_exists_least {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, m ≤ x := by
  obtain ⟨hstrict, hcan, ⟨hsucc⟩⟩ :=
    models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_contra hno_min; push Not at hno_min
  let Lset : Set M := {x : M | ∀ y ≤ x, y ∉ S}
  have hL_def : A.Definable₁ Language.arithmetic Lset := definable₁_lower_notMem hS
  have h0L : (0 : M) ∈ Lset := fun y hy0 hyS ↦ by
    have hy_eq : y = 0 := le_antisymm hy0 zero_le; subst hy_eq
    obtain ⟨z, _, hz0⟩ := hno_min 0 hyS; exact not_lt_of_ge zero_le hz0
  have hstepL : ∀ x ∈ Lset, x + 1 ∈ Lset := fun x hxL y hy hyS ↦ by
    rcases lt_or_eq_of_le hy with hlt | rfl
    · exact hxL y (Order.lt_add_one_iff.mp hlt) hyS
    · obtain ⟨z, hzS, hzx1⟩ := hno_min (x + 1) hyS
      exact hxL z (Order.lt_add_one_iff.mp hzx1) hzS
  obtain ⟨x₀, hx₀⟩ := hne
  exact definable₁_induction hL_def h0L hstepL x₀ x₀ le_rfl hx₀

/-- `IsLeast` formulation of the definable least-number principle over `peanoTheory`. -/
theorem definable₁_exists_isLeast {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty) :
    ∃ m : M, IsLeast S m :=
  let ⟨m, hmS, hmle⟩ := definable₁_exists_least hS hne; ⟨m, hmS, hmle⟩

/-- **Definable Bounded-Maximum Principle**: every nonempty `A`-definable subset `S : Set M`
bounded above by some `b : M` in a compatible model `M ⊨ peanoTheory` possesses a greatest element
`m ∈ S`. -/
theorem definable₁_exists_greatest_of_bddAbove {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty)
    (hbdd : ∃ b : M, ∀ x ∈ S, x ≤ b) :
    ∃ m ∈ S, ∀ x ∈ S, x ≤ m := by
  obtain ⟨hstrict, hcan, ⟨hsucc⟩⟩ :=
    models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨b, hb⟩ := hbdd
  let U : Set M := {z : M | ∀ x ∈ S, x ≤ z}
  obtain ⟨m, hmU, hm_min⟩ := definable₁_exists_least (definable₁_upperBounds hS) ⟨b, hb⟩
  refine ⟨m, ?_, hmU⟩
  by_contra hm_notS
  obtain ⟨x₀, hx₀S⟩ := hne
  have hm_ne_zero : m ≠ 0 := fun hm0 ↦
    hm_notS ((hm0.trans (le_antisymm (hm0 ▸ hmU x₀ hx₀S) zero_le).symm) ▸ hx₀S)
  obtain ⟨m', rfl⟩ := eq_zero_or_exists_add_one m hm_ne_zero
  have hm'U : m' ∈ U := fun x hxS ↦
    Order.lt_add_one_iff.mp (lt_of_le_of_ne (hmU x hxS) fun h ↦ hm_notS (h ▸ hxS))
  exact not_lt_of_ge (hm_min m' hm'U) (lt_add_of_pos_right m' zero_lt_one)

/-- `BddAbove` / `IsGreatest` formulation of the definable bounded-maximum principle over
`peanoTheory`. -/
theorem definable₁_exists_isGreatest_of_bddAbove {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty) (hbdd : BddAbove S) :
    ∃ m : M, IsGreatest S m :=
  let ⟨m, hmS, hmge⟩ := definable₁_exists_greatest_of_bddAbove hS hne hbdd; ⟨m, hmS, hmge⟩

end DefinablePrinciplesCompatible

section DefinablePrinciplesAbstract
variable {M : Type*} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]

/-- Abstract-structure form of definable induction on any `Language.arithmetic.Structure M`
modelling `peanoTheory`, expressed via `zeroOfStructure M`, `addOfStructure M`, and
`oneOfStructure M`. -/
theorem definable₁_induction_of_structure {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S)
    (h0 : @Zero.zero M (zeroOfStructure M) ∈ S)
    (hstep : ∀ x ∈ S,
      @Add.add M (addOfStructure M) x (@One.one M (oneOfStructure M)) ∈ S) :
    S = Set.univ := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let hcompat : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  let _ : CompatibleArithmetic M := hcompat
  let hstruct := compatibleArithmeticOfStructure M
  have hzero_eq : @Zero.zero M (zeroOfStructure M) = (0 : M) :=
    (hstruct.funMap_zero ![]).symm.trans (hcompat.funMap_zero ![])
  have hone_eq : @One.one M (oneOfStructure M) = (1 : M) :=
    (hstruct.funMap_one ![]).symm.trans (hcompat.funMap_one ![])
  have hadd_eq : ∀ x y : M, @Add.add M (addOfStructure M) x y = x + y := fun x y ↦
    (hstruct.funMap_add ![x, y]).symm.trans (hcompat.funMap_add ![x, y])
  refine definable₁_eq_univ hS (hzero_eq ▸ h0) fun x hx ↦ ?_
  have hs := hstep x hx; rw [hone_eq, hadd_eq] at hs; exact hs

/-- Abstract-structure form of the definable least-number principle on any
`Language.arithmetic.Structure M` modelling `peanoTheory`, expressed via `leOfStructure M`. -/
theorem definable₁_exists_least_of_structure {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, @LE.le M (leOfStructure M) m x := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨m, hmS, hmle⟩ := definable₁_exists_least hS hne
  exact ⟨m, hmS, fun x hx ↦ by rw [leOfStructure_le_iff, relMap_le]; exact hmle x hx⟩

/-- Abstract-structure form of the definable bounded-maximum principle on any
`Language.arithmetic.Structure M` modelling `peanoTheory`, expressed via `leOfStructure M`. -/
theorem definable₁_exists_greatest_of_bddAbove_of_structure {A : Set M} {S : Set M}
    (hS : A.Definable₁ Language.arithmetic S) (hne : S.Nonempty)
    (hbdd : ∃ b : M, ∀ x ∈ S, @LE.le M (leOfStructure M) x b) :
    ∃ m ∈ S, ∀ x ∈ S, @LE.le M (leOfStructure M) x m := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨b, hb⟩ := hbdd
  have hb' : ∀ x ∈ S, x ≤ b := fun x hx ↦ by
    have h := hb x hx; rw [leOfStructure_le_iff, relMap_le] at h; exact h
  obtain ⟨m, hmS, hmge⟩ := definable₁_exists_greatest_of_bddAbove hS hne ⟨b, hb'⟩
  exact ⟨m, hmS, fun x hx ↦ by rw [leOfStructure_le_iff, relMap_le]; exact hmge x hx⟩

end DefinablePrinciplesAbstract

/-! ### 5. Strong Overspill, Undefinability of the Standard Cut, and Sharp Underspill -/

section OverspillUnderspillAbstract
variable {M : Type*} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]

/-- In any nonstandard model `M ⊨ peanoTheory` (`¬ Function.Surjective (standardEmbedding M)`),
every `A`-definable subset `S ⊆ Set.range (standardEmbedding M)` is finite. -/
theorem finite_of_definable₁_subset_standard
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hsub : S ⊆ Set.range (standardEmbedding M)) :
    S.Finite := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Set.finite_empty
  · have hex_ns : ∃ c : M, c ∉ Set.range (standardEmbedding M) := by
      by_contra hall; push Not at hall; exact hns fun x ↦ hall x
    obtain ⟨c, hc⟩ := hex_ns
    have hbdd : ∃ b : M, ∀ x ∈ S, x ≤ b := ⟨c, fun x hx ↦ by
      obtain ⟨n, rfl⟩ := hsub hx; exact (standardEmbedding_lt_of_notMem_range hc n).le⟩
    obtain ⟨m, hmS, hm_max⟩ := definable₁_exists_greatest_of_bddAbove hS hne hbdd
    obtain ⟨N, rfl⟩ := hsub hmS
    refine ((Set.finite_Iic N).image (standardEmbedding M)).subset fun x hxS ↦ ?_
    have hx_le : x ≤ standardEmbedding M N := hm_max x hxS
    obtain ⟨n, rfl⟩ := isEndExtension_standardEmbedding M hx_le
    rw [standardEmbedding_apply, standardEmbedding_apply] at hx_le
    have hstrict := isStrictOrderedRingOfPaMinus M
    exact ⟨n, Nat.cast_le.mp hx_le, rfl⟩

/-- **Strong Overspill**: in any nonstandard model `M ⊨ peanoTheory`, every infinite `A`-definable
subset `S : Set M` contains a nonstandard element `c ∉ Set.range (standardEmbedding M)`. -/
theorem exists_nonstandard_of_definable₁_infinite
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S) (hinf : S.Infinite) :
    ∃ c ∈ S, c ∉ Set.range (standardEmbedding M) := by
  by_contra hall; push Not at hall
  exact hinf (finite_of_definable₁_subset_standard hns hS fun x hx ↦ hall x hx)

/-- Overspill from an infinite set of standard numerals: if
`{n : ℕ | standardEmbedding M n ∈ S}` is infinite for an `A`-definable set `S` in a nonstandard
model `M ⊨ peanoTheory`, then `S` contains a nonstandard element. -/
theorem exists_nonstandard_of_definable₁_infinite_preimage
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hinf : {n : ℕ | standardEmbedding M n ∈ S}.Infinite) :
    ∃ c ∈ S, c ∉ Set.range (standardEmbedding M) :=
  exists_nonstandard_of_definable₁_infinite hns hS
    ((hinf.image (standardEmbedding M).injective.injOn).mono (by rintro _ ⟨n, hn, rfl⟩; exact hn))

/-- **Classical Robinson Overspill**: if an `A`-definable set `S` in a nonstandard model
`M ⊨ peanoTheory` contains `standardEmbedding M n` for all `n ≥ n₀`, then `S` contains a
nonstandard element `c ∉ Set.range (standardEmbedding M)`. -/
theorem exists_nonstandard_of_definable₁_eventually
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hev : ∃ n₀ : ℕ, ∀ n ≥ n₀, standardEmbedding M n ∈ S) :
    ∃ c ∈ S, c ∉ Set.range (standardEmbedding M) :=
  let ⟨n₀, hn₀⟩ := hev
  exists_nonstandard_of_definable₁_infinite_preimage hns hS
    ((Set.Ici_infinite n₀).mono fun n hn ↦ hn₀ n hn)

/-- **Undefinability of the Standard Cut**: in any nonstandard model `M ⊨ peanoTheory` and for any
parameter set `A : Set M`, the standard initial segment `Set.range (standardEmbedding M)` is not
`A`-definable in `Language.arithmetic`. -/
theorem not_definable₁_range_standardEmbedding
    (hns : ¬ Function.Surjective (standardEmbedding M)) (A : Set M) :
    ¬ A.Definable₁ Language.arithmetic (Set.range (standardEmbedding M)) := fun hdef ↦
  (Set.infinite_range_of_injective (standardEmbedding M).injective)
    (finite_of_definable₁_subset_standard hns hdef Set.Subset.rfl)

/-- **Undefinability of the Nonstandard Complement**: in any nonstandard model `M ⊨ peanoTheory`
and for any parameter set `A : Set M`, `(Set.range (standardEmbedding M))ᶜ` is not
`A`-definable in `Language.arithmetic`. -/
theorem not_definable₁_compl_range_standardEmbedding
    (hns : ¬ Function.Surjective (standardEmbedding M)) (A : Set M) :
    ¬ A.Definable₁ Language.arithmetic (Set.range (standardEmbedding M))ᶜ := fun hdef ↦
  not_definable₁_range_standardEmbedding hns A <| by
    have h : A.Definable₁ Language.arithmetic (Set.range (standardEmbedding M))ᶜᶜ :=
      Set.Definable.compl hdef
    rwa [compl_compl] at h

/-- **Sharp Underspill** (abstract-structure form via `leOfStructure M`): if `S` is `A`-definable
in a nonstandard model `M ⊨ peanoTheory` and there exists a nonstandard element `c` such that
every nonstandard `x` below `c` belongs to `S`, then `S` contains `standardEmbedding M n` for all
sufficiently large `n : ℕ`. -/
theorem underspill_of_definable₁_of_structure
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hc : ∃ c ∉ Set.range (standardEmbedding M),
      ∀ x ∉ Set.range (standardEmbedding M), @LE.le M (leOfStructure M) x c → x ∈ S) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, standardEmbedding M n ∈ S := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  obtain ⟨c, hc_ns, hc_mem⟩ := hc
  let T : Set M := {y : M | y ≤ c} ∩ Sᶜ
  have hT_def : (A ∪ {c}).Definable₁ Language.arithmetic T :=
    Set.Definable.inter
      (definable₁_Iic (A ∪ {c}) (Set.mem_union_right A (Set.mem_singleton c)))
      (Set.Definable.mono (Set.Definable.compl hS) Set.subset_union_left)
  have hT_sub : T ⊆ Set.range (standardEmbedding M) := fun y ⟨hyc, hynS⟩ ↦ by
    by_contra hy_ns
    have hyc' : @LE.le M (leOfStructure M) y c := by
      rw [leOfStructure_le_iff, relMap_le]; exact hyc
    exact hynS (hc_mem y hy_ns hyc')
  have hpre_fin : (standardEmbedding M ⁻¹' T).Finite :=
    (finite_of_definable₁_subset_standard hns hT_def hT_sub).preimage
      (standardEmbedding M).injective.injOn
  obtain ⟨k, hk⟩ := hpre_fin.bddAbove
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  by_contra hnS
  have hn_le : n ≤ k := hk ⟨(standardEmbedding_lt_of_notMem_range hc_ns n).le, hnS⟩
  omega

/-- Global nonstandard-inclusion corollary of underspill: if `S` is `A`-definable in a
nonstandard model `M ⊨ peanoTheory` and contains all nonstandard elements
`(Set.range (standardEmbedding M))ᶜ`, then `standardEmbedding M n ∈ S` for all sufficiently large
`n : ℕ`. -/
theorem underspill_of_definable₁_compl_subset
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hsub : (Set.range (standardEmbedding M))ᶜ ⊆ S) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, standardEmbedding M n ∈ S := by
  have hex_ns : ∃ c : M, c ∉ Set.range (standardEmbedding M) := by
    by_contra hall; push Not at hall; exact hns fun x ↦ hall x
  obtain ⟨c, hc_ns⟩ := hex_ns
  exact underspill_of_definable₁_of_structure hns hS ⟨c, hc_ns, fun _ hx_ns _ ↦ hsub hx_ns⟩

end OverspillUnderspillAbstract

section OverspillUnderspillCompatible
variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

private lemma range_standardEmbedding_eq_range_natCast :
    Set.range (standardEmbedding M) = Set.range (Nat.cast : ℕ → M) := by ext x; simp

private lemma not_surjective_standardEmbedding_of_range_natCast_ne_univ
    (hns : Set.range (Nat.cast : ℕ → M) ≠ Set.univ) :
    ¬ Function.Surjective (standardEmbedding M) := by
  rw [← Set.range_eq_univ, range_standardEmbedding_eq_range_natCast]; exact hns

/-- Compatible-semiring form of `finite_of_definable₁_subset_standard`: in a nonstandard model
`M ⊨ peanoTheory` (`Set.range (Nat.cast : ℕ → M) ≠ Set.univ`), every `A`-definable subset of
`Set.range (Nat.cast : ℕ → M)` is finite. -/
theorem finite_of_definable₁_subset_range_natCast
    (hns : Set.range (Nat.cast : ℕ → M) ≠ Set.univ)
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hsub : S ⊆ Set.range (Nat.cast : ℕ → M)) :
    S.Finite := by
  rw [← range_standardEmbedding_eq_range_natCast] at hsub
  exact finite_of_definable₁_subset_standard
    (not_surjective_standardEmbedding_of_range_natCast_ne_univ hns) hS hsub

/-- Compatible-semiring form of undefinability of the standard cut
`Set.range (Nat.cast : ℕ → M)` over arbitrary parameters `A : Set M`. -/
theorem not_definable₁_range_natCast
    (hns : Set.range (Nat.cast : ℕ → M) ≠ Set.univ) (A : Set M) :
    ¬ A.Definable₁ Language.arithmetic (Set.range (Nat.cast : ℕ → M)) := by
  rw [← range_standardEmbedding_eq_range_natCast]
  exact not_definable₁_range_standardEmbedding
    (not_surjective_standardEmbedding_of_range_natCast_ne_univ hns) A

/-- Compatible-semiring form of undefinability of the nonstandard complement
`(Set.range (Nat.cast : ℕ → M))ᶜ` over arbitrary parameters `A : Set M`. -/
theorem not_definable₁_compl_range_natCast
    (hns : Set.range (Nat.cast : ℕ → M) ≠ Set.univ) (A : Set M) :
    ¬ A.Definable₁ Language.arithmetic (Set.range (Nat.cast : ℕ → M))ᶜ := by
  rw [← range_standardEmbedding_eq_range_natCast]
  exact not_definable₁_compl_range_standardEmbedding
    (not_surjective_standardEmbedding_of_range_natCast_ne_univ hns) A

/-- **Sharp Underspill** on a compatible nonstandard model `M ⊨ peanoTheory`: if `S` is
`A`-definable and contains every nonstandard `x ≤ c` for some nonstandard `c`, then there exists
`N₀ : ℕ` such that `standardEmbedding M n ∈ S` for all `n ≥ N₀`. -/
theorem underspill_of_definable₁
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hc : ∃ c ∉ Set.range (standardEmbedding M),
      ∀ x ∉ Set.range (standardEmbedding M), x ≤ c → x ∈ S) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, standardEmbedding M n ∈ S := by
  obtain ⟨c, hc_ns, hc_mem⟩ := hc
  refine underspill_of_definable₁_of_structure hns hS ⟨c, hc_ns, fun x hx_ns hxc ↦ ?_⟩
  rw [leOfStructure_le_iff, relMap_le] at hxc; exact hc_mem x hx_ns hxc

/-- Infinite standard-preimage consequence of sharp underspill on a compatible nonstandard model
`M ⊨ peanoTheory`. -/
theorem underspill_infinite_of_definable₁
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hc : ∃ c ∉ Set.range (standardEmbedding M),
      ∀ x ∉ Set.range (standardEmbedding M), x ≤ c → x ∈ S) :
    {n : ℕ | standardEmbedding M n ∈ S}.Infinite := by
  obtain ⟨N₀, hN₀⟩ := underspill_of_definable₁ hns hS hc
  exact (Set.Ici_infinite N₀).mono fun n hn ↦ hN₀ n hn

/-- `Nat.cast` formulation of sharp underspill on a compatible nonstandard model `M ⊨ peanoTheory`
(`Set.range (Nat.cast : ℕ → M) ≠ Set.univ`). -/
theorem underspill_of_definable₁_natCast
    (hns : Set.range (Nat.cast : ℕ → M) ≠ Set.univ)
    {A : Set M} {S : Set M} (hS : A.Definable₁ Language.arithmetic S)
    (hc : ∃ c ∉ Set.range (Nat.cast : ℕ → M),
      ∀ x ∉ Set.range (Nat.cast : ℕ → M), x ≤ c → x ∈ S) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : M) ∈ S := by
  have hns' := not_surjective_standardEmbedding_of_range_natCast_ne_univ hns
  rw [← range_standardEmbedding_eq_range_natCast] at hc
  obtain ⟨N₀, hN₀⟩ := underspill_of_definable₁ hns' hS hc
  exact ⟨N₀, fun n hn ↦ by simpa only [standardEmbedding_apply] using hN₀ n hn⟩

end OverspillUnderspillCompatible

end FirstOrder.Arithmetic
