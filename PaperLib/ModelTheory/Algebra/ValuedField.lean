module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.ModelTheory.Algebra.Field.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.ModelTheory.Complexity
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring

public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import PaperLib.ModelTheory.Algebra.IsAlgClosed
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# First-Order Language and Theories of Valued Fields and Henselian Valued Fields

This module develops the first-order language $\mathcal{L}_{\mathrm{val}}$ of valued rings
(extending $\mathcal{L}_{\mathrm{ring}}$ by a single unary predicate for the valuation subring),
elementary equivalence of fields (`RingElemEquiv`) and valued fields (`ValElemEquiv`), and the
first-order theories of valued fields and henselian valued fields.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.valRelLang`, `FirstOrder.Language.valuedRing`,
  `FirstOrder.Language.valuedRing.ringLHom`, `FirstOrder.Language.valuedRing.valRel`.
- `FirstOrder.ValuedField.valStructure`, `FirstOrder.ValuedField.RingElemEquiv`,
  `FirstOrder.ValuedField.ValElemEquiv`.
- `FirstOrder.Language.Theory.valuedField`, `FirstOrder.Language.Theory.henselianValuedField`,
  `FirstOrder.ValuedField.fieldOfModelValuedField`,
  `FirstOrder.ValuedField.valuationSubringOfModel`, `FirstOrder.ValuedField.model_valuedField`,
  `FirstOrder.ValuedField.model_henselianValuedField_iff`,
  `FirstOrder.ValuedField.henselianLocalRing_of_valElemEquiv`,
  `FirstOrder.ValuedField.exists_valuationSubring_eq_valStructure`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u v w

open Filter FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Polynomial

/-! ### 1. The Language of Valued Rings and Elementary Equivalence -/

namespace FirstOrder.Language

/-- The language consisting of no function symbols and a single unary relation symbol. -/
def valRelLang : Language.{0, 0} where
  Functions := fun _ ↦ Empty
  Relations := fun
    | 1 => Unit
    | _ => Empty

/-- The function symbols of `valRelLang` are empty at every arity. -/
@[simp]
theorem valRelLang_functions (n : ℕ) : valRelLang.Functions n = Empty := rfl

/-- The unary relation symbols of `valRelLang` form `Unit`. -/
@[simp]
theorem valRelLang_relations_one : valRelLang.Relations 1 = Unit := rfl

/-- The first-order language of valued rings $\mathcal{L}_{\mathrm{val}}$, extending
$\mathcal{L}_{\mathrm{ring}}$ by a single unary predicate for the valuation subring. -/
abbrev valuedRing : Language.{0, 0} :=
  Language.ring.sum valRelLang

namespace valuedRing

/-- The canonical inclusion $\mathcal{L}_{\mathrm{ring}} \to \mathcal{L}_{\mathrm{val}}$. -/
def ringLHom : Language.ring →ᴸ Language.valuedRing :=
  LHom.sumInl

/-- Definitional equality for `FirstOrder.Language.valuedRing.ringLHom`. -/
theorem ringLHom_def : ringLHom = LHom.sumInl := rfl

/-- The unary valuation-subring predicate symbol in $\mathcal{L}_{\mathrm{val}}$. -/
def valRel : Language.valuedRing.Relations 1 :=
  Sum.inr ()

/-- Definitional equality for `FirstOrder.Language.valuedRing.valRel`. -/
theorem valRel_def : valRel = (Sum.inr () : Language.valuedRing.Relations 1) := rfl

end valuedRing

end FirstOrder.Language

namespace FirstOrder.ValuedField

/-- The $\mathcal{L}_{\mathrm{val}}$-structure on a field $K$ determined by a valuation subring
$A \subseteq K$, interpreting $\mathcal{L}_{\mathrm{ring}}$ via `Ring.compatibleRingOfRing K` and
the unary predicate `valRel` as membership in $A$. -/
@[instance_reducible]
def valStructure {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    Language.valuedRing.Structure K where
  funMap := fun {_} f ↦
    match f with
    | Sum.inl g => (FirstOrder.Ring.compatibleRingOfRing K).funMap g
    | Sum.inr g => Empty.elim g
  RelMap := fun {n} r ↦
    match n, r with
    | 0, Sum.inl r => Empty.elim r
    | 0, Sum.inr r => Empty.elim r
    | 1, Sum.inl r => Empty.elim r
    | 1, Sum.inr _ => fun x ↦ x 0 ∈ A
    | _ + 2, Sum.inl r => Empty.elim r
    | _ + 2, Sum.inr r => Empty.elim r

/-- Evaluation of ring function symbols in `valStructure A`. -/
@[simp]
theorem valStructure_funMap_inl {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → K) :
    @Language.Structure.funMap _ _ (valStructure A) n (Sum.inl f) x =
      @Language.Structure.funMap _ _ (FirstOrder.Ring.compatibleRingOfRing K).toStructure n f x :=
  rfl

/-- Evaluation of the valuation predicate `valRel` in `valStructure A`. -/
@[simp]
theorem valStructure_relMap_valRel {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (x : Fin 1 → K) :
    @Language.Structure.RelMap _ _ (valStructure A) 1 Language.valuedRing.valRel x ↔ x 0 ∈ A :=
  Iff.rfl

/-- `valStructure A` is an expansion of `Ring.compatibleRingOfRing K` along `ringLHom`. -/
theorem valStructure_isExpansionOn {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    @LHom.IsExpansionOn _ _ Language.valuedRing.ringLHom K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure (valStructure A) := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  exact { map_onFunction := fun _ _ ↦ rfl, map_onRelation := fun r _ ↦ Empty.elim r }

/-- Realization of a lifted $\mathcal{L}_{\mathrm{ring}}$-sentence in `valStructure A`. -/
@[simp]
theorem realize_ringLHom_onSentence {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    (σ : Language.ring.Sentence) :
    @Language.Sentence.Realize _ K (valStructure A)
        (Language.valuedRing.ringLHom.onSentence σ) ↔
      @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure σ := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  exact Language.valuedRing.ringLHom.realize_onSentence K σ

/-- Realization of a lifted $\mathcal{L}_{\mathrm{ring}}$-formula in `valStructure A`. -/
@[simp]
theorem realize_ringLHom_onFormula {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} (φ : Language.ring.Formula α) (v : α → K) :
    @Language.Formula.Realize _ K (valStructure A) _
        (Language.valuedRing.ringLHom.onFormula φ) v ↔
      @Language.Formula.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ v := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  exact Language.valuedRing.ringLHom.realize_onFormula φ

/-- Two fields $K$ and $L$ are elementarily equivalent in $\mathcal{L}_{\mathrm{ring}}$. -/
def RingElemEquiv (K : Type u) (L : Type v) [_root_.Field K] [_root_.Field L] : Prop :=
  @Language.ElementarilyEquivalent Language.ring K L
    (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    (FirstOrder.Ring.compatibleRingOfRing L).toStructure

/-- Definitional equality for `FirstOrder.ValuedField.RingElemEquiv`. -/
theorem ringElemEquiv_def (K : Type u) (L : Type v) [_root_.Field K] [_root_.Field L] :
    RingElemEquiv K L =
      @Language.ElementarilyEquivalent Language.ring K L
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        (FirstOrder.Ring.compatibleRingOfRing L).toStructure :=
  rfl

/-- Sentence-wise characterization of `RingElemEquiv`. -/
theorem ringElemEquiv_iff {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L] :
    RingElemEquiv K L ↔
      ∀ σ : Language.ring.Sentence,
        @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure σ ↔
          @Language.Sentence.Realize _ L
            (FirstOrder.Ring.compatibleRingOfRing L).toStructure σ := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  exact Language.elementarilyEquivalent_iff

/-- Helper constructing the generic monic polynomial of degree `n` over
`FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))`. -/
noncomputable def sepGenericMonicPoly (n : ℕ) :
    Polynomial (FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))) :=
  Polynomial.X ^ n + ∑ i : Fin n,
    Polynomial.C (FreeCommRing.of (Sum.inl i)) * Polynomial.X ^ (i : ℕ)

/-- Helper constructing a generic polynomial of degree `< n` in the second or third block of
variables of `FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))`. -/
noncomputable def sepGenericPoly (n : ℕ)
    (ι : Fin n → Fin n ⊕ (Fin n ⊕ Fin n)) :
    Polynomial (FreeCommRing (Fin n ⊕ (Fin n ⊕ Fin n))) :=
  ∑ i : Fin n, Polynomial.C (FreeCommRing.of (ι i)) * Polynomial.X ^ (i : ℕ)

/-- Sentence asserting that every monic polynomial of degree `n` admitting a Bézout witness
`u * p + v * p' = 1` with `deg u, deg v < n` has a root. -/
noncomputable def sepClosedSentence (n : ℕ) : Language.ring.Sentence :=
  let P := sepGenericMonicPoly n
  let U := sepGenericPoly n (fun i ↦ Sum.inr (Sum.inl i))
  let V := sepGenericPoly n (fun i ↦ Sum.inr (Sum.inr i))
  let R := U * P + V * Polynomial.derivative P - 1
  let eqs : Language.ring.Formula (Fin n ⊕ (Fin n ⊕ Fin n)) :=
    Formula.iInf fun k : Fin (2 * n) ↦
      Term.equal (FirstOrder.Ring.termOfFreeCommRing (R.coeff k)) 0
  let hasBezout : Language.ring.Formula (Fin n) :=
    Formula.iExs (Fin n ⊕ Fin n) eqs
  let hasRoot : Language.ring.Formula (Fin n) :=
    Formula.iExs (Fin 1)
      (Term.equal
        ((FirstOrder.Ring.termOfFreeCommRing (FirstOrder.Field.genericMonicPoly n)).relabel
          (Fin.lastCases (Sum.inr 0) Sum.inl)) 0)
  _root_.FirstOrder.Language.Formula.iAlls (Fin n)
    (_root_.FirstOrder.Language.Formula.relabel Sum.inr (hasBezout ⟹ hasRoot))

private lemma natDegree_sepGenericMonicPoly_map {K : Type*} [_root_.Field K] {n : ℕ}
    (v : Fin n ⊕ (Fin n ⊕ Fin n) → K) :
    (sepGenericMonicPoly n).map (FreeCommRing.lift v) =
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (v (Sum.inl i)) * Polynomial.X ^ (i : ℕ) := by
  simp [sepGenericMonicPoly, Polynomial.map_sum]

private lemma map_sepGenericPoly {K : Type*} [_root_.Field K] {n : ℕ}
    (ι : Fin n → Fin n ⊕ (Fin n ⊕ Fin n)) (v : Fin n ⊕ (Fin n ⊕ Fin n) → K) :
    (sepGenericPoly n ι).map (FreeCommRing.lift v) =
      ∑ i : Fin n, Polynomial.C (v (ι i)) * Polynomial.X ^ (i : ℕ) := by
  simp [sepGenericPoly, Polynomial.map_sum]

private lemma degree_sum_fin_lt {K : Type*} [_root_.Field K] {n : ℕ} (c : Fin n → K) :
    (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have him : m ≠ (i : ℕ) := ne_of_gt (lt_of_lt_of_le i.isLt hm)
  simp [him]

private lemma sepGenericMonicPoly_map_monic_and_deg {K : Type*} [_root_.Field K] {n : ℕ}
    (a : Fin n → K) :
    let p : K[X] := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
    p.Monic ∧ p.natDegree = n := by
  intro p
  have hdeg : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ n : K[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_sum_fin_lt a
  have hmon : p.Monic := by
    simpa [p] using (Polynomial.monic_X_pow n).add_of_left hdeg
  have hnd : p.natDegree = n := by
    have h1 : p.degree = (Polynomial.X ^ n : K[X]).degree := by
      simpa [p] using Polynomial.degree_add_eq_left_of_degree_lt hdeg
    rw [Polynomial.degree_X_pow] at h1
    exact Polynomial.natDegree_eq_of_degree_eq_some h1
  exact ⟨hmon, hnd⟩

private lemma poly_eq_sum_of_natDegree_lt {K : Type*} [_root_.Field K] {n : ℕ}
    (q : K[X]) (hq : q.degree < (n : WithBot ℕ)) :
    q = ∑ i : Fin n, Polynomial.C (q.coeff i) * Polynomial.X ^ (i : ℕ) := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hkj : k ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      simp [hkj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · push Not at hk
    have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hq (WithBot.coe_le_coe.mpr hk))
    rw [hq0, Finset.sum_eq_zero]
    intro j _
    have hkj : k ≠ (j : ℕ) := ne_of_gt (lt_of_lt_of_le j.isLt hk)
    simp [hkj]

private lemma exists_bezout_lt_of_separable {K : Type*} [_root_.Field K] {n : ℕ} (hn : 0 < n)
    {p : K[X]} (hmon : p.Monic) (hdeg : p.natDegree = n) (hsep : p.Separable) :
    ∃ u v : K[X], u.degree < (n : WithBot ℕ) ∧ v.degree < (n : WithBot ℕ) ∧
      u * p + v * p.derivative = 1 := by
  obtain ⟨a, b, hab⟩ := hsep
  let q := b /ₘ p
  let v := b %ₘ p
  let u := a + q * p.derivative
  have hvp : v.degree < p.degree := Polynomial.degree_modByMonic_lt b hmon
  have hpdeg : p.degree = (n : WithBot ℕ) := by
    rw [← hdeg, Polynomial.degree_eq_natDegree hmon.ne_zero]
  have hvlt : v.degree < (n : WithBot ℕ) := hpdeg ▸ hvp
  have huv : u * p + v * p.derivative = 1 := by
    have hb : v + p * q = b := Polynomial.modByMonic_add_div b p
    calc
      u * p + v * p.derivative = a * p + (v + p * q) * p.derivative := by ring
      _ = a * p + b * p.derivative := by rw [hb]
      _ = 1 := hab
  have hup : u * p = 1 - v * p.derivative := by
    calc
      u * p = u * p + v * p.derivative - v * p.derivative := by ring
      _ = 1 - v * p.derivative := by rw [huv]
  have hult : u.degree < (n : WithBot ℕ) := by
    by_cases hu0 : u = 0
    · rw [hu0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe n
    · have hv_nd : v.natDegree < n := by
        by_cases hv0 : v = 0
        · simp [hv0, hn]
        · rw [Polynomial.degree_eq_natDegree hv0] at hvlt
          exact Nat.cast_lt.mp hvlt
      have hp'_le := Polynomial.natDegree_derivative_le p
      rw [hdeg] at hp'_le
      have hp'_nd : p.derivative.natDegree < n := by omega
      have hvp'_lt : (v * p.derivative).degree < ((2 * n : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        have hmul_le := Polynomial.natDegree_mul_le (p := v) (q := p.derivative)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1_lt : (1 : K[X]).degree < ((2 * n : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_one]
        exact Nat.cast_pos.mpr (by omega)
      have hrhs : (u * p).degree < ((2 * n : ℕ) : WithBot ℕ) := by
        rw [hup]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt h1_lt hvp'_lt)
      have hnd : (u * p).natDegree = u.natDegree + n := by
        rw [Polynomial.natDegree_mul hu0 hmon.ne_zero, hdeg]
      have hup_nd : (u * p).natDegree < 2 * n := by
        by_contra hge
        push Not at hge
        have h0 := (Polynomial.degree_lt_iff_coeff_zero _ _).mp hrhs (u * p).natDegree hge
        exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hu0 hmon.ne_zero) h0
      rw [Polynomial.degree_eq_natDegree hu0]
      exact Nat.cast_lt.mpr (by omega)
  exact ⟨u, v, hult, hvlt, huv⟩

private lemma realize_sepClosedSentence_iff {K : Type*} [_root_.Field K] {n : ℕ} (hn : 0 < n) :
    @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        (sepClosedSentence n) ↔
      ∀ p : K[X], p.Monic → p.natDegree = n → p.Separable → ∃ x : K, p.eval x = 0 := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  have hreal :
      K ⊨ sepClosedSentence n ↔
        ∀ a : Fin n → K,
          (∃ uv : Fin n ⊕ Fin n → K,
            ∀ k : Fin (2 * n),
              (((sepGenericPoly n (fun i ↦ Sum.inr (Sum.inl i))) * (sepGenericMonicPoly n) +
                (sepGenericPoly n (fun i ↦ Sum.inr (Sum.inr i))) *
                  Polynomial.derivative (sepGenericMonicPoly n) - 1).map
                (FreeCommRing.lift (Sum.elim a uv))).coeff k = 0) →
          ∃ x : K,
            (Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)).eval x
              = 0 := by
    simp only [sepClosedSentence, Language.Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_relabel, Formula.realize_imp, Formula.realize_iExs, Formula.realize_iInf,
      Formula.realize_equal, FirstOrder.Ring.realize_zero,
      FirstOrder.Ring.realize_termOfFreeCommRing, Polynomial.coeff_map]
    refine forall_congr' fun a ↦ imp_congr ?_ ?_
    · refine exists_congr fun uv ↦ forall_congr' fun k ↦ ?_
      have hfun :
          Sum.elim ((fun x ↦ Sum.elim (default : Empty → K) a x) ∘ Sum.inr) uv =
            Sum.elim a uv := by
        ext x; cases x <;> rfl
      rw [hfun]
    · constructor
      · rintro ⟨x, hx⟩
        refine ⟨x 0, ?_⟩
        rw [Term.realize_relabel, FirstOrder.Ring.realize_termOfFreeCommRing] at hx
        simpa [FirstOrder.Field.genericMonicPoly, Polynomial.eval_finsetSum, Fin.lastCases] using hx
      · rintro ⟨x, hx⟩
        refine ⟨![x], ?_⟩
        rw [Term.realize_relabel, FirstOrder.Ring.realize_termOfFreeCommRing]
        simpa [FirstOrder.Field.genericMonicPoly, Polynomial.eval_finsetSum, Fin.lastCases] using hx
  rw [hreal]
  constructor
  · intro h p hmon hdeg hsep
    let a : Fin n → K := fun i ↦ p.coeff i
    have hp_eq : p = Polynomial.X ^ n +
        ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) := by
      have hlt : (p - Polynomial.X ^ n).degree < (n : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le hm with rfl | hgt
        · simp [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
        · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt)]
      have hsub := poly_eq_sum_of_natDegree_lt (p - Polynomial.X ^ n) hlt
      have hcoeff : ∀ i : Fin n, (p - Polynomial.X ^ n).coeff i = a i := by
        intro i
        simp [a, Polynomial.coeff_X_pow, ne_of_lt i.isLt]
      simp_rw [hcoeff] at hsub
      exact eq_add_of_sub_eq' hsub
    rw [hp_eq]
    refine h a ?_
    obtain ⟨u, v, hu, hv, huv⟩ := exists_bezout_lt_of_separable hn hmon hdeg hsep
    refine ⟨Sum.elim (fun i ↦ u.coeff i) (fun i ↦ v.coeff i), fun k ↦ ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_one, ← Polynomial.derivative_map,
      natDegree_sepGenericMonicPoly_map, map_sepGenericPoly, map_sepGenericPoly]
    have hu_eq : ∑ i : Fin n, Polynomial.C (u.coeff i) * Polynomial.X ^ (i : ℕ) = u :=
      (poly_eq_sum_of_natDegree_lt u hu).symm
    have hv_eq : ∑ i : Fin n, Polynomial.C (v.coeff i) * Polynomial.X ^ (i : ℕ) = v :=
      (poly_eq_sum_of_natDegree_lt v hv).symm
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hu_eq, hv_eq, ← hp_eq, huv, sub_self, Polynomial.coeff_zero]
  · intro h a ⟨uv, hcoeff⟩
    let p : K[X] := Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)
    obtain ⟨hmon, hdeg⟩ := sepGenericMonicPoly_map_monic_and_deg a
    have hdeg_p : p.natDegree = n := hdeg
    let u : K[X] := ∑ i : Fin n, Polynomial.C (uv (Sum.inl i)) * Polynomial.X ^ (i : ℕ)
    let v : K[X] := ∑ i : Fin n, Polynomial.C (uv (Sum.inr i)) * Polynomial.X ^ (i : ℕ)
    have hu_lt : u.degree < (n : WithBot ℕ) := degree_sum_fin_lt _
    have hv_lt : v.degree < (n : WithBot ℕ) := degree_sum_fin_lt _
    have hR_lt : (u * p + v * p.derivative - 1).degree < ((2 * n : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      have hu_nd : u.natDegree < n := by
        by_cases hu0 : u = 0
        · simp [hu0, hn]
        · rw [Polynomial.degree_eq_natDegree hu0] at hu_lt
          exact Nat.cast_lt.mp hu_lt
      have hv_nd : v.natDegree < n := by
        by_cases hv0 : v = 0
        · simp [hv0, hn]
        · rw [Polynomial.degree_eq_natDegree hv0] at hv_lt
          exact Nat.cast_lt.mp hv_lt
      have hp'_le := Polynomial.natDegree_derivative_le p
      rw [hdeg_p] at hp'_le
      have hp'_nd : p.derivative.natDegree < n := by omega
      have h1 : (u * p).coeff m = 0 := by
        have hmul1 := Polynomial.natDegree_mul_le (p := u) (q := p)
        rw [hdeg_p] at hmul1
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (v * p.derivative).coeff m = 0 := by
        have hmul2 := Polynomial.natDegree_mul_le (p := v) (q := p.derivative)
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h3 : (1 : K[X]).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simp; omega)
      simp [h1, h2, h3]
    have hR0 : u * p + v * p.derivative - 1 = 0 := by
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < 2 * n
      · have hk' := hcoeff ⟨k, hk⟩
        rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
          Polynomial.map_one, ← Polynomial.derivative_map,
          natDegree_sepGenericMonicPoly_map, map_sepGenericPoly, map_sepGenericPoly] at hk'
        simpa [p, u, v] using hk'
      · push Not at hk
        exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hR_lt (WithBot.coe_le_coe.mpr hk))
    have hsep : p.Separable := ⟨u, v, sub_eq_zero.mp hR0⟩
    exact h p hmon hdeg hsep

private lemma isSepClosed_iff_forall_sepClosedSentence (F : Type*) [_root_.Field F] :
    IsSepClosed F ↔
      ∀ n : ℕ, 0 < n →
        @Language.Sentence.Realize _ F (FirstOrder.Ring.compatibleRingOfRing F).toStructure
          (sepClosedSentence n) := by
  constructor
  · intro _ n hn
    rw [realize_sepClosedSentence_iff hn]
    intro p hmon hdeg hsep
    have hne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
      exact mod_cast hn.ne'
    exact IsSepClosed.exists_root p hne hsep
  · intro hF
    refine IsSepClosed.of_exists_root F fun p hmon hirr hsep ↦ ?_
    have hn : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_irreducible hirr)
    exact (realize_sepClosedSentence_iff hn).mp (hF p.natDegree hn) p hmon rfl hsep

namespace RingElemEquiv

variable {K : Type u} {L : Type v} {M : Type w}

/-- Reflexivity of `RingElemEquiv`. -/
@[refl]
theorem refl (K : Type u) [_root_.Field K] : RingElemEquiv K K := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  exact (ElementaryEmbedding.refl Language.ring K).elementarilyEquivalent

variable [_root_.Field K] [_root_.Field L] [_root_.Field M]

/-- Symmetry of `RingElemEquiv`. -/
@[symm]
theorem symm (h : RingElemEquiv K L) : RingElemEquiv L K := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  exact Language.ElementarilyEquivalent.symm h

/-- Transitivity of `RingElemEquiv`. -/
@[trans]
theorem trans (h₁ : RingElemEquiv K L) (h₂ : RingElemEquiv L M) : RingElemEquiv K M := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  let _ := FirstOrder.Ring.compatibleRingOfRing M
  exact Language.ElementarilyEquivalent.trans h₁ h₂

/-- Isomorphic fields are elementarily equivalent in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem of_ringEquiv (e : K ≃+* L) : RingElemEquiv K L := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  exact (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e).toElementaryEmbedding
    |>.elementarilyEquivalent

/-- Characteristic $p$ is preserved by `RingElemEquiv`. -/
theorem charP_iff (h : RingElemEquiv K L) (p : ℕ) : CharP K p ↔ CharP L p := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  rw [← FirstOrder.Field.charP_iff_model_fieldOfChar (K := K) (p := p),
    ← FirstOrder.Field.charP_iff_model_fieldOfChar (K := L) (p := p)]
  exact h.theory_model_iff

/-- Characteristic $0$ is preserved by `RingElemEquiv`. -/
theorem charZero_iff (h : RingElemEquiv K L) : CharZero K ↔ CharZero L := by
  rw [← CharP.charP_zero_iff_charZero (R := K), ← CharP.charP_zero_iff_charZero (R := L)]
  exact h.charP_iff 0

/-- Finiteness is preserved by `RingElemEquiv`. -/
theorem finite_iff (h : RingElemEquiv K L) : Finite K ↔ Finite L := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  rw [← not_infinite_iff_finite, ← not_infinite_iff_finite]
  exact not_congr h.infinite_iff

/-- Algebraic closure is preserved by `RingElemEquiv`. -/
theorem isAlgClosed_iff (h : RingElemEquiv K L) : IsAlgClosed K ↔ IsAlgClosed L := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  rw [← FirstOrder.Field.model_algClosed_iff (K := K),
    ← FirstOrder.Field.model_algClosed_iff (K := L)]
  exact h.theory_model_iff

/-- Separable closure is preserved by `RingElemEquiv`. -/
theorem isSepClosed_iff (h : RingElemEquiv K L) : IsSepClosed K ↔ IsSepClosed L := by
  rw [isSepClosed_iff_forall_sepClosedSentence K, isSepClosed_iff_forall_sepClosedSentence L]
  exact forall₂_congr fun n _ ↦ (ringElemEquiv_iff.mp h) (sepClosedSentence n)

/-- Any two algebraically closed fields of the same characteristic are elementarily equivalent in
$\mathcal{L}_{\mathrm{ring}}$. -/
theorem of_isAlgClosed_same_char [IsAlgClosed K] [IsAlgClosed L]
    (p : ℕ) [CharP K p] [CharP L p] : RingElemEquiv K L := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  have hp : p.Prime ∨ p = 0 := CharP.char_is_prime_or_zero K p
  have hcomp : (Theory.ACF p).IsComplete := FirstOrder.Field.ACF_isComplete hp
  rw [ringElemEquiv_iff]
  intro σ
  have _ : K ⊨ Theory.ACF p := inferInstance
  have _ : L ⊨ Theory.ACF p := inferInstance
  exact (hcomp.realize_sentence_iff σ K).trans (hcomp.realize_sentence_iff σ L).symm

end RingElemEquiv

/-- Two valued fields $(K, A)$ and $(L, B)$ are elementarily equivalent in
$\mathcal{L}_{\mathrm{val}}$. -/
def ValElemEquiv {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L) : Prop :=
  @Language.ElementarilyEquivalent Language.valuedRing K L (valStructure A) (valStructure B)

/-- Definitional equality for `FirstOrder.ValuedField.ValElemEquiv`. -/
theorem valElemEquiv_def {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    (A : ValuationSubring K) (B : ValuationSubring L) :
    ValElemEquiv A B =
      @Language.ElementarilyEquivalent Language.valuedRing K L
        (valStructure A) (valStructure B) :=
  rfl

/-- Sentence-wise characterization of `ValElemEquiv`. -/
theorem valElemEquiv_iff {K : Type u} {L : Type v} [_root_.Field K] [_root_.Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} :
    ValElemEquiv A B ↔
      ∀ σ : Language.valuedRing.Sentence,
        @Language.Sentence.Realize _ K (valStructure A) σ ↔
          @Language.Sentence.Realize _ L (valStructure B) σ := by
  let _ := valStructure A
  let _ := valStructure B
  exact Language.elementarilyEquivalent_iff

/-- The $\mathcal{L}_{\mathrm{val}}$-sentence asserting that the valuation subring is proper. -/
def neTopSentence : Language.valuedRing.Sentence :=
  ∃' ∼(Relations.boundedFormula₁ Language.valuedRing.valRel (&0))

private lemma realize_neTopSentence_iff {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    @Language.Sentence.Realize _ K (valStructure A) neTopSentence ↔ A ≠ ⊤ := by
  let _ := valStructure A
  simp [neTopSentence, Language.Sentence.Realize, Formula.Realize,
    SetLike.ext_iff, not_forall, Fin.snoc]

namespace ValElemEquiv

variable {K : Type u} {L : Type v} {M : Type w}
variable [_root_.Field K] [_root_.Field L] [_root_.Field M]
variable {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring M}

/-- Reflexivity of `ValElemEquiv`. -/
@[refl]
theorem refl (A : ValuationSubring K) : ValElemEquiv A A := by
  let _ := valStructure A
  exact (ElementaryEmbedding.refl Language.valuedRing K).elementarilyEquivalent

/-- Symmetry of `ValElemEquiv`. -/
@[symm]
theorem symm (h : ValElemEquiv A B) : ValElemEquiv B A := by
  let _ := valStructure A
  let _ := valStructure B
  exact Language.ElementarilyEquivalent.symm h

/-- Transitivity of `ValElemEquiv`. -/
@[trans]
theorem trans (h₁ : ValElemEquiv A B) (h₂ : ValElemEquiv B C) : ValElemEquiv A C := by
  let _ := valStructure A
  let _ := valStructure B
  let _ := valStructure C
  exact Language.ElementarilyEquivalent.trans h₁ h₂

/-- Elementary equivalence in $\mathcal{L}_{\mathrm{val}}$ implies elementary equivalence of the
underlying fields in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem ringElemEquiv (h : ValElemEquiv A B) : RingElemEquiv K L := by
  rw [ringElemEquiv_iff]
  intro σ
  rw [← realize_ringLHom_onSentence A σ, ← realize_ringLHom_onSentence B σ]
  exact (valElemEquiv_iff.mp h) (Language.valuedRing.ringLHom.onSentence σ)

/-- Pulling back a valuation subring along a ring isomorphism yields an
$\mathcal{L}_{\mathrm{val}}$-elementarily equivalent valued field. -/
theorem of_ringEquiv_comap (B : ValuationSubring L) (e : K ≃+* L) :
    ValElemEquiv (B.comap e.toRingHom) B := by
  let _ := valStructure (B.comap e.toRingHom)
  let _ := valStructure B
  let eVal : Language.valuedRing.Equiv K L :=
    { toEquiv := e.toEquiv
      map_fun' := by
        intro n f x
        rcases f with f | f
        · cases f with
          | add => exact map_add e (x 0) (x 1)
          | mul => exact map_mul e (x 0) (x 1)
          | neg => exact map_neg e (x 0)
          | zero => exact map_zero e
          | one => exact map_one e
        · exact Empty.elim f
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact Empty.elim r
        · cases n with
          | zero => exact Empty.elim r
          | succ m =>
            cases m with
            | zero =>
              exact Iff.rfl
            | succ k => exact Empty.elim r }
  exact eVal.toElementaryEmbedding.elementarilyEquivalent

/-- Properness (`A ≠ ⊤`) is preserved by `ValElemEquiv`. -/
theorem ne_top_iff (h : ValElemEquiv A B) : A ≠ ⊤ ↔ B ≠ ⊤ := by
  rw [← realize_neTopSentence_iff A, ← realize_neTopSentence_iff B]
  exact (valElemEquiv_iff.mp h) neTopSentence

end ValElemEquiv

end FirstOrder.ValuedField


/-! ### 2. First-Order Theories of Valued Fields and Henselian Valued Fields -/

namespace FirstOrder.ValuedField

/-- Helper lifting an $\mathcal{L}_{\mathrm{ring}}$-term to $\mathcal{L}_{\mathrm{val}}$. -/
abbrev ringTerm {α : Type*} (t : Language.ring.Term α) : Language.valuedRing.Term α :=
  Language.valuedRing.ringLHom.onTerm t

/-- Unary atomic formula asserting that a term belongs to the valuation subring. -/
def valPred {α : Type*} {n : ℕ} (t : Language.valuedRing.Term (α ⊕ Fin n)) :
    Language.valuedRing.BoundedFormula α n :=
  Relations.boundedFormula₁ Language.valuedRing.valRel t

/-- Formula asserting `∃ y, y ∈ A ∧ t * y = 1` for an $\mathcal{L}_{\mathrm{ring}}$-term `t`. -/
def isValUnit {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.valuedRing.BoundedFormula α n :=
  let t' : Language.ring.Term (α ⊕ Fin (n + 1)) := t.relabel (Sum.map id Fin.castSucc)
  let y : Language.ring.Term (α ⊕ Fin (n + 1)) := &(Fin.last n)
  ∃' (valPred (ringTerm y) ⊓ (ringTerm (t' * y) =' ringTerm 1))

/-- Formula asserting `∀ y, t * y = 1 → y ∉ A` (equivalently `t ∈ 𝔪_A` when `t ∈ A`). -/
def isValMaximal {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n)) :
    Language.valuedRing.BoundedFormula α n :=
  ∼(isValUnit t)

theorem realize_valPred {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n))
    (v : α → K) (xs : Fin n → K) :
    @BoundedFormula.Realize _ K (valStructure A) _ _ (valPred (ringTerm t)) v xs ↔
      @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim v xs) t ∈ A := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  simp [valPred, ringTerm, LHom.realize_onTerm]

theorem realize_isValUnit {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n))
    (v : α → K) (xs : Fin n → K) :
    @BoundedFormula.Realize _ K (valStructure A) _ _ (isValUnit t) v xs ↔
      ∃ y : K, y ∈ A ∧
        @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
          (Sum.elim v xs) t * y = 1 := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  simp only [isValUnit, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_valPred,
    BoundedFormula.realize_bdEqual, ringTerm, LHom.realize_onTerm, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_one, Term.realize_relabel]
  refine exists_congr fun y ↦ and_congr ?_ ?_
  · simp
  · have hcomp : Sum.elim v (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc = Sum.elim v xs := by
      ext z
      cases z with
      | inl _ => rfl
      | inr _ => simp
    rw [hcomp]
    simp

theorem mem_maximalIdeal_iff_not_exists_inv {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (a : A) :
    a ∈ IsLocalRing.maximalIdeal A ↔ ¬ ∃ y : K, y ∈ A ∧ (a : K) * y = 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · rintro h ⟨y, hy, hay⟩
    exact h (isUnit_iff_exists_inv.mpr ⟨⟨y, hy⟩, Subtype.ext hay⟩)
  · intro h hu
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
    exact h ⟨b.val, b.property, congrArg Subtype.val hb⟩

theorem isUnit_iff_exists_inv_mem {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (a : A) :
    IsUnit a ↔ ∃ y : K, y ∈ A ∧ (a : K) * y = 1 := by
  have h := mem_maximalIdeal_iff_not_exists_inv A a
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  exact not_iff_not.mp h

/-- Axioms characterizing a valuation subring inside a field. -/
inductive ValRingAxiom : Type
  | zeroMem : ValRingAxiom
  | oneMem : ValRingAxiom
  | addMem : ValRingAxiom
  | mulMem : ValRingAxiom
  | negMem : ValRingAxiom
  | memOrInv : ValRingAxiom

/-- First-order $\mathcal{L}_{\mathrm{val}}$-sentence corresponding to a valuation-subring axiom. -/
def ValRingAxiom.toSentence : ValRingAxiom → Language.valuedRing.Sentence
  | .zeroMem => valPred (ringTerm (0 : Language.ring.Term (Empty ⊕ Fin 0)))
  | .oneMem => valPred (ringTerm (1 : Language.ring.Term (Empty ⊕ Fin 0)))
  | .addMem => ∀' ∀' ((valPred (ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 2))) ⊓
      valPred (ringTerm (&1 : Language.ring.Term (Empty ⊕ Fin 2)))) ⟹
      valPred (ringTerm ((&0 + &1 : Language.ring.Term (Empty ⊕ Fin 2)))))
  | .mulMem => ∀' ∀' ((valPred (ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 2))) ⊓
      valPred (ringTerm (&1 : Language.ring.Term (Empty ⊕ Fin 2)))) ⟹
      valPred (ringTerm ((&0 * &1 : Language.ring.Term (Empty ⊕ Fin 2)))))
  | .negMem => ∀' (valPred (ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 1))) ⟹
      valPred (ringTerm ((-&0 : Language.ring.Term (Empty ⊕ Fin 1)))))
  | .memOrInv => ∀' (valPred (ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 1))) ⊔
      isValUnit (&0 : Language.ring.Term (Empty ⊕ Fin 1)))

/-- Generic monic polynomial of degree `n` evaluated at a variable `x`, together with its formal
derivative evaluated at `x`, over `FreeCommRing (Fin n ⊕ Fin 1)`. -/
noncomputable def henselPoly (n : ℕ) : Polynomial (FreeCommRing (Fin n ⊕ Fin 1)) :=
  Polynomial.X ^ n + ∑ i : Fin n,
    Polynomial.C (FreeCommRing.of (Sum.inl i)) * Polynomial.X ^ (i : ℕ)

/-- Formal evaluation of `henselPoly n` at the root variable `Sum.inr 0`. -/
noncomputable def henselEval (n : ℕ) : FreeCommRing (Fin n ⊕ Fin 1) :=
  (henselPoly n).eval (FreeCommRing.of (Sum.inr 0))

/-- Formal evaluation of `(henselPoly n).derivative` at the root variable `Sum.inr 0`. -/
noncomputable def henselDerivEval (n : ℕ) : FreeCommRing (Fin n ⊕ Fin 1) :=
  (henselPoly n).derivative.eval (FreeCommRing.of (Sum.inr 0))

/-- First-order $\mathcal{L}_{\mathrm{val}}$-sentence expressing Hensel's lemma for monic
polynomials of degree `n`. -/
noncomputable def henselSentence (n : ℕ) : Language.valuedRing.Sentence :=
  let tEval : Language.ring.Term ((Fin n ⊕ Fin 1) ⊕ Fin 0) :=
    (FirstOrder.Ring.termOfFreeCommRing (henselEval n)).relabel Sum.inl
  let tDeriv : Language.ring.Term ((Fin n ⊕ Fin 1) ⊕ Fin 0) :=
    (FirstOrder.Ring.termOfFreeCommRing (henselDerivEval n)).relabel Sum.inl
  let tEvalRoot : Language.ring.Term ((Fin n ⊕ Fin 1) ⊕ Fin 1) :=
    (FirstOrder.Ring.termOfFreeCommRing (henselEval n)).relabel
      (fun z ↦ match z with
        | Sum.inl i => Sum.inl (Sum.inl i)
        | Sum.inr _ => Sum.inr 0)
  let tDiff : Language.ring.Term ((Fin n ⊕ Fin 1) ⊕ Fin 1) :=
    (Term.var (Sum.inr 0) + -(Term.var (Sum.inl (Sum.inr 0))))
  let coeffsInA : Language.valuedRing.Formula (Fin n ⊕ Fin 1) :=
    Formula.iInf fun i : Fin n ↦ valPred (ringTerm (Term.var (Sum.inl (Sum.inl i))))
  let a0InA : Language.valuedRing.Formula (Fin n ⊕ Fin 1) :=
    valPred (ringTerm (Term.var (Sum.inl (Sum.inr 0))))
  let hyps : Language.valuedRing.Formula (Fin n ⊕ Fin 1) :=
    coeffsInA ⊓ a0InA ⊓ isValMaximal tEval ⊓ isValUnit tDeriv
  let concl : Language.valuedRing.Formula (Fin n ⊕ Fin 1) :=
    ∃' (valPred (ringTerm (Term.var (Sum.inr 0))) ⊓
      (ringTerm tEvalRoot =' ringTerm 0) ⊓
      isValMaximal tDiff)
  _root_.FirstOrder.Language.Formula.iAlls (Fin n ⊕ Fin 1)
    (_root_.FirstOrder.Language.Formula.relabel Sum.inr (hyps ⟹ concl))

end FirstOrder.ValuedField

namespace FirstOrder.Language.Theory

/-- The first-order theory of valued fields in $\mathcal{L}_{\mathrm{val}}$. -/
def valuedField : Language.valuedRing.Theory :=
  Language.valuedRing.ringLHom.onSentence '' Theory.field ∪
    Set.range FirstOrder.ValuedField.ValRingAxiom.toSentence

/-- Definitional equality for `FirstOrder.Language.Theory.valuedField`. -/
theorem valuedField_def :
    Theory.valuedField =
      Language.valuedRing.ringLHom.onSentence '' Theory.field ∪
        Set.range FirstOrder.ValuedField.ValRingAxiom.toSentence :=
  rfl

/-- The first-order theory of henselian valued fields in $\mathcal{L}_{\mathrm{val}}$. -/
noncomputable def henselianValuedField : Language.valuedRing.Theory :=
  Theory.valuedField ∪ FirstOrder.ValuedField.henselSentence '' {n : ℕ | 0 < n}

/-- Definitional equality for `FirstOrder.Language.Theory.henselianValuedField`. -/
theorem henselianValuedField_def :
    Theory.henselianValuedField =
      Theory.valuedField ∪ FirstOrder.ValuedField.henselSentence '' {n : ℕ | 0 < n} :=
  rfl

/-- Every henselian valued field theory contains `Theory.valuedField`. -/
theorem valuedField_subset_henselianValuedField :
    Theory.valuedField ⊆ Theory.henselianValuedField :=
  Set.subset_union_left

end FirstOrder.Language.Theory

namespace FirstOrder.ValuedField

/-- The $\mathcal{L}_{\mathrm{ring}}$-reduct structure of an
$\mathcal{L}_{\mathrm{val}}$-structure. -/
@[instance_reducible]
def ringReductStructure (K : Type u) [S : Language.valuedRing.Structure K] :
    Language.ring.Structure K :=
  Language.valuedRing.ringLHom.reduct K

theorem ringReduct_isExpansionOn (K : Type u) [S : Language.valuedRing.Structure K] :
    @LHom.IsExpansionOn _ _ Language.valuedRing.ringLHom K (ringReductStructure K) S :=
  @LHom.isExpansionOn_reduct _ _ Language.valuedRing.ringLHom K S

theorem model_field_of_model_valuedField (K : Type u)
    [S : Language.valuedRing.Structure K] [hK : K ⊨ Theory.valuedField] :
    @Theory.Model Language.ring K (ringReductStructure K) Theory.field := by
  let _ : Language.ring.Structure K := ringReductStructure K
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := ringReduct_isExpansionOn K
  refine ⟨fun σ hσ ↦ ?_⟩
  have h1 : K ⊨ Language.valuedRing.ringLHom.onSentence σ :=
    hK.realize_of_mem _ (Or.inl ⟨σ, hσ, rfl⟩)
  exact (Language.valuedRing.ringLHom.realize_onSentence K σ).mp h1

/-- The canonical field structure on a model of `Theory.valuedField`, induced by its
$\mathcal{L}_{\mathrm{ring}}$-reduct. -/
@[instance_reducible]
noncomputable def fieldOfModelValuedField (K : Type u)
    [Language.valuedRing.Structure K] [K ⊨ Theory.valuedField] : _root_.Field K :=
  let _ : Language.ring.Structure K := ringReductStructure K
  have _ : K ⊨ Theory.field := model_field_of_model_valuedField K
  FirstOrder.Field.fieldOfModelField K

/-- The valuation subring of a model of `Theory.valuedField` given by the interpretation of the
unary predicate `valRel`. -/
noncomputable def valuationSubringOfModel (K : Type u)
    [S : Language.valuedRing.Structure K] [hK : K ⊨ Theory.valuedField] :
    @ValuationSubring K (fieldOfModelValuedField K) := by
  let _ : Language.ring.Structure K := ringReductStructure K
  have _ : K ⊨ Theory.field := model_field_of_model_valuedField K
  let _ : _root_.Field K := fieldOfModelValuedField K
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := ringReduct_isExpansionOn K
  have hax : ∀ ax : ValRingAxiom, K ⊨ ax.toSentence :=
    fun ax ↦ hK.realize_of_mem _ (Or.inr ⟨ax, rfl⟩)
  have hzero : S.RelMap Language.valuedRing.valRel ![0] := by
    have h0 := hax .zeroMem
    simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm] using h0
  have hone : S.RelMap Language.valuedRing.valRel ![1] := by
    have h1 := hax .oneMem
    simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm] using h1
  have hadd : ∀ x y : K, S.RelMap Language.valuedRing.valRel ![x] →
      S.RelMap Language.valuedRing.valRel ![y] →
      S.RelMap Language.valuedRing.valRel ![x + y] := by
    have h2 := hax .addMem
    simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm,
      Fin.snoc] using h2
  have hmul : ∀ x y : K, S.RelMap Language.valuedRing.valRel ![x] →
      S.RelMap Language.valuedRing.valRel ![y] →
      S.RelMap Language.valuedRing.valRel ![x * y] := by
    have h2 := hax .mulMem
    simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm,
      Fin.snoc] using h2
  have hneg : ∀ x : K, S.RelMap Language.valuedRing.valRel ![x] →
      S.RelMap Language.valuedRing.valRel ![-x] := by
    have h2 := hax .negMem
    simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm,
      Fin.snoc] using h2
  have hor : ∀ x : K, S.RelMap Language.valuedRing.valRel ![x] ∨
      S.RelMap Language.valuedRing.valRel ![x⁻¹] := by
    intro x
    have h2 := hax .memOrInv
    have hx : S.RelMap Language.valuedRing.valRel ![x] ∨
        ∃ y : K, S.RelMap Language.valuedRing.valRel ![y] ∧ x * y = 1 := by
      simpa [ValRingAxiom.toSentence, valPred, isValUnit, ringTerm, Language.Sentence.Realize,
        Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm,
        Fin.snoc] using h2 x
    rcases hx with hx | ⟨y, hy, hxy⟩
    · exact Or.inl hx
    · right
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hxy
        exact zero_ne_one hxy
      have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
      rwa [← hyx]
  exact
    { carrier := {x : K | S.RelMap Language.valuedRing.valRel ![x]}
      zero_mem' := hzero
      one_mem' := hone
      add_mem' := fun {x y} hx hy ↦ hadd x y hx hy
      mul_mem' := fun {x y} hx hy ↦ hmul x y hx hy
      neg_mem' := fun {x} hx ↦ hneg x hx
      mem_or_inv_mem' := hor }

/-- Membership in `valuationSubringOfModel K` is equivalent to satisfaction of `valRel`. -/
@[simp]
theorem mem_valuationSubringOfModel_iff (K : Type u)
    [S : Language.valuedRing.Structure K] [K ⊨ Theory.valuedField] (x : K) :
    x ∈ valuationSubringOfModel K ↔ S.RelMap Language.valuedRing.valRel ![x] :=
  Iff.rfl

/-- `valStructure (valuationSubringOfModel K)` recovers the original
$\mathcal{L}_{\mathrm{val}}$-structure on any model of `Theory.valuedField`. -/
theorem valStructure_valuationSubringOfModel (K : Type u)
    [S : Language.valuedRing.Structure K] [K ⊨ Theory.valuedField] :
    @valStructure K (fieldOfModelValuedField K) (valuationSubringOfModel K) = S := by
  let _ : Language.ring.Structure K := ringReductStructure K
  have _ : K ⊨ Theory.field := model_field_of_model_valuedField K
  let _ : _root_.Field K := fieldOfModelValuedField K
  let _ : FirstOrder.Ring.CompatibleRing K := FirstOrder.Field.compatibleRingOfModelField K
  cases S with
  | mk funMapS relMapS =>
    dsimp only [valStructure]
    congr 1
    · funext n f x
      rcases f with f | f
      · cases f with
        | add => exact (FirstOrder.Ring.CompatibleRing.funMap_add x).symm
        | mul => exact (FirstOrder.Ring.CompatibleRing.funMap_mul x).symm
        | neg => exact (FirstOrder.Ring.CompatibleRing.funMap_neg x).symm
        | zero => exact (FirstOrder.Ring.CompatibleRing.funMap_zero x).symm
        | one => exact (FirstOrder.Ring.CompatibleRing.funMap_one x).symm
      · exact Empty.elim f
    · funext n r x
      rcases r with r | r
      · exact Empty.elim r
      · cases n with
        | zero => exact Empty.elim r
        | succ m =>
          cases m with
          | zero =>
            cases r
            have hx : ![x 0] = x := by funext i; fin_cases i; rfl
            change relMapS Language.valuedRing.valRel ![x 0] =
              relMapS Language.valuedRing.valRel x
            rw [hx]
          | succ k => exact Empty.elim r

/-- Every valuation subring `A` of a field `K` yields a model `(K, valStructure A)` of
`Theory.valuedField`. -/
theorem model_valuedField {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    @Theory.Model Language.valuedRing K (valStructure A) Theory.valuedField := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with ⟨τ, hτ, rfl⟩ | ⟨ax, rfl⟩
  · rw [realize_ringLHom_onSentence]
    exact Theory.realize_sentence_of_mem Theory.field hτ
  · cases ax with
    | zeroMem =>
      simp [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize, realize_valPred]
    | oneMem =>
      simp [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize, realize_valPred]
    | addMem =>
      simp only [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_valPred]
      intro x y ⟨hx, hy⟩
      exact A.toSubring.add_mem (by simpa [Fin.snoc] using hx) (by simpa [Fin.snoc] using hy)
    | mulMem =>
      simp only [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        realize_valPred]
      intro x y ⟨hx, hy⟩
      exact A.toSubring.mul_mem (by simpa [Fin.snoc] using hx) (by simpa [Fin.snoc] using hy)
    | negMem =>
      simp only [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_valPred]
      intro x hx
      simpa [Fin.snoc] using A.toSubring.neg_mem (by simpa [Fin.snoc] using hx)
    | memOrInv =>
      simp only [ValRingAxiom.toSentence, Language.Sentence.Realize, Formula.Realize,
        BoundedFormula.realize_all, BoundedFormula.realize_sup, realize_valPred,
        realize_isValUnit]
      intro x
      rcases A.mem_or_inv_mem x with hx | hxi
      · exact Or.inl (by simpa [Fin.snoc] using hx)
      · by_cases hx0 : x = 0
        · exact Or.inl (by simp [Fin.snoc, hx0])
        · exact Or.inr ⟨x⁻¹, hxi, by simpa [Fin.snoc] using mul_inv_cancel₀ hx0⟩

private lemma lift_henselEval {K : Type u} [_root_.Field K] {n : ℕ}
    (c : Fin n → K) (x : K) :
    FreeCommRing.lift (Sum.elim c ![x]) (henselEval n) =
      (Polynomial.X ^ n +
        ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval x := by
  have hmap : (henselPoly n).map (FreeCommRing.lift (Sum.elim c ![x])) =
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := by
    simp [henselPoly, Polynomial.map_sum]
  rw [henselEval, ← Polynomial.eval_map_apply (f := FreeCommRing.lift (Sum.elim c ![x])), hmap]
  simp

private lemma lift_henselDerivEval {K : Type u} [_root_.Field K] {n : ℕ}
    (c : Fin n → K) (x : K) :
    FreeCommRing.lift (Sum.elim c ![x]) (henselDerivEval n) =
      (Polynomial.X ^ n +
        ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative.eval x := by
  have hmap : (henselPoly n).derivative.map (FreeCommRing.lift (Sum.elim c ![x])) =
      (Polynomial.X ^ n +
        ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative := by
    rw [← Polynomial.derivative_map]
    simp [henselPoly, Polynomial.map_sum]
  rw [henselDerivEval,
    ← Polynomial.eval_map_apply (f := FreeCommRing.lift (Sum.elim c ![x])), hmap]
  simp

private lemma realize_henselSentence_iff {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) (n : ℕ) :
    @Language.Sentence.Realize _ K (valStructure A) (henselSentence n) ↔
      ∀ (f : A[X]), f.Monic → f.natDegree = n → ∀ a₀ : A,
        f.eval a₀ ∈ IsLocalRing.maximalIdeal A → IsUnit (f.derivative.eval a₀) →
        ∃ a : A, f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal A := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  have hraw :
      K ⊨ henselSentence n ↔
        ∀ (c : Fin n → K) (a₀ : K),
          (∀ i, c i ∈ A) → a₀ ∈ A →
          (¬ ∃ y : K, y ∈ A ∧
            (Polynomial.X ^ n +
              ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a₀ * y = 1) →
          (∃ y : K, y ∈ A ∧
            (Polynomial.X ^ n +
              ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative.eval a₀ * y
                = 1) →
          ∃ a : K, a ∈ A ∧
            (Polynomial.X ^ n +
              ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a = 0 ∧
            ¬ ∃ y : K, y ∈ A ∧ (a - a₀) * y = 1 := by
    simp only [henselSentence, Language.Sentence.Realize, Formula.realize_iAlls,
      Formula.realize_relabel, Sum.elim_comp_inr,
      Formula.realize_imp, Formula.realize_inf, Formula.realize_iInf]
    simp only [Formula.Realize,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      isValMaximal, BoundedFormula.realize_not, realize_valPred, realize_isValUnit,
      ringTerm, LHom.realize_onTerm, Term.realize_relabel,
      FirstOrder.Ring.realize_termOfFreeCommRing, FirstOrder.Ring.realize_zero,
      FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, Term.realize_var]
    constructor
    · intro h c a₀ hc ha₀ hfev hderiv
      have hspec := h (Sum.elim c ![a₀])
      have h1 : ∀ i : Fin n, Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K)
          (Sum.inl (Sum.inl i)) ∈ A := by simpa using hc
      have h2 : Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K)
          (Sum.inl (Sum.inr 0)) ∈ A := by simpa using ha₀
      have h3 : ¬ ∃ y : K, y ∈ A ∧
          FreeCommRing.lift (Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K) ∘
            Sum.inl) (henselEval n) * y = 1 := by
        have hcomp :
            Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K) ∘ Sum.inl = Sum.elim c ![a₀] := by
          ext z; cases z <;> rfl
        rw [hcomp, lift_henselEval]
        exact hfev
      have h4 : ∃ y : K, y ∈ A ∧
          FreeCommRing.lift (Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K) ∘
            Sum.inl) (henselDerivEval n) * y = 1 := by
        have hcomp :
            Sum.elim (Sum.elim c ![a₀]) (default : Fin 0 → K) ∘ Sum.inl = Sum.elim c ![a₀] := by
          ext z; cases z <;> rfl
        rw [hcomp, lift_henselDerivEval]
        exact hderiv
      obtain ⟨a, ⟨haA, hroot⟩, hdiff⟩ := hspec ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨a, by simpa [Fin.snoc] using haA, ?_, ?_⟩
      · rw [← lift_henselEval]
        refine Eq.trans ?_ hroot
        congr 2
        funext z
        cases z with
        | inl _ => rfl
        | inr j => fin_cases j; simp [Fin.snoc]
      · simpa [Fin.snoc, sub_eq_add_neg] using hdiff
    · intro h v ⟨⟨⟨hc, ha₀⟩, hfev⟩, hderiv⟩
      let c : Fin n → K := fun i ↦ v (Sum.inl i)
      let a₀ : K := v (Sum.inr 0)
      have hv : v = Sum.elim c ![a₀] := by
        ext z
        cases z with
        | inl _ => rfl
        | inr j => fin_cases j; rfl
      have hc' : ∀ i, c i ∈ A := by simpa [c] using hc
      have ha₀' : a₀ ∈ A := by simpa [a₀] using ha₀
      have hcomp : Sum.elim v (default : Fin 0 → K) ∘ Sum.inl = Sum.elim c ![a₀] := by
        rw [hv]; ext z; cases z <;> rfl
      rw [hcomp, lift_henselEval] at hfev
      rw [hcomp, lift_henselDerivEval] at hderiv
      obtain ⟨a, haA, hroot, hdiff⟩ := h c a₀ hc' ha₀' hfev hderiv
      refine ⟨a, ⟨by simpa [Fin.snoc] using haA, ?_⟩, ?_⟩
      · rw [← lift_henselEval] at hroot
        refine Eq.trans ?_ hroot
        congr 2
        rw [hv]
        funext z
        cases z with
        | inl _ => rfl
        | inr j => fin_cases j; simp [Fin.snoc]
      · simpa [Fin.snoc, a₀, sub_eq_add_neg] using hdiff
  rw [hraw]
  constructor
  · intro h f hmon hdeg a₀ hfev hderiv
    let c : Fin n → K := fun i ↦ (f.coeff i : K)
    have hf_map : f.map A.subtype =
        Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff]
      by_cases hk : k < n
      · simp only [ne_of_lt hk, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [c]
        · intro j _ hj
          have hkj : k ≠ (j : ℕ) := fun h' ↦ hj (Fin.ext h'.symm)
          simp [hkj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · push Not at hk
        rw [Finset.sum_eq_zero]
        · rw [add_zero]
          by_cases hkn : k = n
          · subst hkn
            simp [← hdeg, Polynomial.coeff_natDegree, hmon.leadingCoeff]
          · have hlt : f.natDegree < k := by omega
            simp [hkn, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        · intro j _
          have hkj : k ≠ (j : ℕ) := ne_of_gt (lt_of_lt_of_le j.isLt hk)
          simp [hkj]
    have heval_eq : ∀ b : A,
        (Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval (b : K) =
          (Polynomial.eval b f).val := fun b ↦ by
      rw [← hf_map]
      exact Polynomial.eval_map_apply (f := A.subtype) b
    have hderiv_eq :
        (Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative.eval (a₀ : K) =
          (Polynomial.eval a₀ f.derivative).val := by
      rw [← hf_map, Polynomial.derivative_map]
      exact Polynomial.eval_map_apply (f := A.subtype) a₀
    have hfev' : ¬ ∃ y : K, y ∈ A ∧
        (Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval (a₀ : K) * y = 1 := by
      rw [heval_eq a₀]
      exact (mem_maximalIdeal_iff_not_exists_inv A _).mp hfev
    have hderiv' : ∃ y : K, y ∈ A ∧
        (Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative.eval (a₀ : K) * y
            = 1 := by
      rw [hderiv_eq]
      exact (isUnit_iff_exists_inv_mem A _).mp hderiv
    obtain ⟨a, haA, hroot, hdiff⟩ := h c a₀ (fun i ↦ (f.coeff i).property) a₀.property hfev' hderiv'
    refine ⟨⟨a, haA⟩, ?_, ?_⟩
    · change f.eval ⟨a, haA⟩ = 0
      apply Subtype.ext
      rw [← heval_eq ⟨a, haA⟩]
      exact hroot
    · exact (mem_maximalIdeal_iff_not_exists_inv A (⟨a, haA⟩ - a₀)).mpr hdiff
  · intro h c a₀ hc ha₀ hfev hderiv
    let a₀A : A := ⟨a₀, ha₀⟩
    let f : A[X] := Polynomial.X ^ n +
      ∑ i : Fin n, Polynomial.C (⟨c i, hc i⟩ : A) * Polynomial.X ^ (i : ℕ)
    have hdeg_sum :
        (∑ i : Fin n, Polynomial.C (⟨c i, hc i⟩ : A) * Polynomial.X ^ (i : ℕ)).degree <
          (Polynomial.X ^ n : A[X]).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmi : m ≠ (i : ℕ) := ne_of_gt (lt_of_lt_of_le i.isLt hm)
      simp [hmi]
    have hmon : f.Monic := (Polynomial.monic_X_pow n).add_of_left hdeg_sum
    have hdeg : f.natDegree = n := by
      have h1 : f.degree = (Polynomial.X ^ n : A[X]).degree :=
        Polynomial.degree_add_eq_left_of_degree_lt hdeg_sum
      rw [Polynomial.degree_X_pow] at h1
      exact Polynomial.natDegree_eq_of_degree_eq_some h1
    have hf_map : f.map A.subtype =
        Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := by
      simp [f, Polynomial.map_sum]
    have hfevA : f.eval a₀A ∈ IsLocalRing.maximalIdeal A := by
      rw [mem_maximalIdeal_iff_not_exists_inv]
      have hev : (Polynomial.eval a₀A f).val =
          (Polynomial.X ^ n +
            ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a₀ := by
        rw [← hf_map]
        exact (Polynomial.eval_map_apply (f := A.subtype) a₀A).symm
      rwa [hev]
    have hderivA : IsUnit (f.derivative.eval a₀A) := by
      rw [isUnit_iff_exists_inv_mem]
      have hdv : (Polynomial.eval a₀A f.derivative).val =
          (Polynomial.X ^ n +
            ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).derivative.eval a₀ := by
        rw [← hf_map, Polynomial.derivative_map]
        exact (Polynomial.eval_map_apply (f := A.subtype) a₀A).symm
      rwa [hdv]
    obtain ⟨a, hroot, hdiff⟩ := h f hmon hdeg a₀A hfevA hderivA
    refine ⟨a.val, a.property, ?_, ?_⟩
    · have hev : (Polynomial.X ^ n +
          ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a.val =
          (Polynomial.eval a f).val := by
        rw [← hf_map]
        exact Polynomial.eval_map_apply (f := A.subtype) a
      rw [hev, hroot]; rfl
    · exact (mem_maximalIdeal_iff_not_exists_inv A (a - a₀A)).mp hdiff

/-- A valued field `(K, A)` models `Theory.henselianValuedField` if and only if `A` is a henselian
local ring. -/
theorem model_henselianValuedField_iff {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    @Theory.Model Language.valuedRing K (valStructure A) Theory.henselianValuedField ↔
      HenselianLocalRing A := by
  let _ := valStructure A
  rw [Theory.henselianValuedField_def, Theory.model_union_iff]
  constructor
  · rintro ⟨_, hhens⟩
    refine ⟨fun f hmon a₀ hfev hderiv ↦ ?_⟩
    by_cases hdeg : f.natDegree = 0
    · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
      rw [hf1, Polynomial.eval_one] at hfev
      exact absurd hfev (Ideal.IsPrime.ne_top inferInstance |> fun hne h1 ↦
        hne (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one))
    · have hpos : 0 < f.natDegree := Nat.pos_of_ne_zero hdeg
      have hsent : K ⊨ henselSentence f.natDegree :=
        hhens.realize_of_mem _ ⟨f.natDegree, hpos, rfl⟩
      exact (realize_henselSentence_iff A f.natDegree).mp hsent f hmon rfl a₀ hfev hderiv
  · intro hA
    refine ⟨model_valuedField A, ⟨fun σ hσ ↦ ?_⟩⟩
    rcases hσ with ⟨n, _, rfl⟩
    rw [realize_henselSentence_iff]
    intro f hmon _ a₀ hfev hderiv
    exact hA.is_henselian f hmon a₀ hfev hderiv

/-- Henselianity is preserved under $\mathcal{L}_{\mathrm{val}}$-elementary equivalence. -/
theorem henselianLocalRing_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B) (hA : HenselianLocalRing A) : HenselianLocalRing B := by
  let _ := valStructure A
  let _ := valStructure B
  rw [← model_henselianValuedField_iff B]
  exact h.theory_model_iff.mp ((model_henselianValuedField_iff A).mpr hA)


/-- Realization of `isValMaximal t` in `valStructure A`. -/
theorem realize_isValMaximal {K : Type u} [_root_.Field K] (A : ValuationSubring K)
    {α : Type*} {n : ℕ} (t : Language.ring.Term (α ⊕ Fin n))
    (v : α → K) (xs : Fin n → K) :
    @BoundedFormula.Realize _ K (valStructure A) _ _ (isValMaximal t) v xs ↔
      ¬ ∃ y : K, y ∈ A ∧
        @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
          (Sum.elim v xs) t * y = 1 := by
  let _ : Language.valuedRing.Structure K := valStructure A
  simp only [isValMaximal, BoundedFormula.realize_not, realize_isValUnit]

/-- Any model `SL` of `Theory.valuedField` on a field `L` compatible with the standard
`Language.ring`-structure arises as `valStructure B` for a valuation subring `B` of `L`. -/
theorem exists_valuationSubring_eq_valStructure {L : Type v} [_root_.Field L]
    (SL : Language.valuedRing.Structure L)
    (hfun : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → L),
      SL.funMap (Sum.inl f) x = (FirstOrder.Ring.compatibleRingOfRing L).funMap f x)
    (hmodL : @Theory.Model Language.valuedRing L SL Theory.valuedField) :
    ∃ B : ValuationSubring L,
      (∀ y : L, y ∈ B ↔ SL.RelMap Language.valuedRing.valRel ![y]) ∧
      (∀ σ : Language.valuedRing.Sentence,
        @Language.Sentence.Realize _ L (valStructure B) σ ↔
          @Language.Sentence.Realize _ L SL σ) := by
  let _ : Language.ring.Structure L := (FirstOrder.Ring.compatibleRingOfRing L).toStructure
  let _ : Language.valuedRing.Structure L := SL
  have _ : Language.valuedRing.ringLHom.IsExpansionOn L :=
    ⟨fun f x ↦ hfun f x, fun r _ ↦ Empty.elim r⟩
  have hax : ∀ ax : ValRingAxiom, L ⊨ ax.toSentence :=
    fun ax ↦ hmodL.realize_of_mem _ (Or.inr ⟨ax, rfl⟩)
  let B : ValuationSubring L :=
    { carrier := {y : L | SL.RelMap Language.valuedRing.valRel ![y]}
      zero_mem' := by
        simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm] using hax .zeroMem
      one_mem' := by
        simpa [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_rel₁, LHom.realize_onTerm] using hax .oneMem
      add_mem' := fun {x y} hx hy ↦ by
        have h2 := hax .addMem
        simp only [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_inf, BoundedFormula.realize_rel₁, LHom.realize_onTerm] at h2
        simpa [Fin.snoc] using h2 x y ⟨by simpa [Fin.snoc] using hx, by simpa [Fin.snoc] using hy⟩
      mul_mem' := fun {x y} hx hy ↦ by
        have h2 := hax .mulMem
        simp only [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_inf, BoundedFormula.realize_rel₁, LHom.realize_onTerm] at h2
        simpa [Fin.snoc] using h2 x y ⟨by simpa [Fin.snoc] using hx, by simpa [Fin.snoc] using hy⟩
      neg_mem' := fun {x} hx ↦ by
        have h2 := hax .negMem
        simp only [ValRingAxiom.toSentence, valPred, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
          BoundedFormula.realize_rel₁, LHom.realize_onTerm] at h2
        simpa [Fin.snoc] using h2 x (by simpa [Fin.snoc] using hx)
      mem_or_inv_mem' := fun x ↦ by
        have h2 := hax .memOrInv
        simp only [ValRingAxiom.toSentence, valPred, isValUnit, ringTerm, Language.Sentence.Realize,
          Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_sup,
          BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_rel₁, LHom.realize_onTerm] at h2
        have hx : SL.RelMap Language.valuedRing.valRel ![x] ∨
            ∃ y : L, SL.RelMap Language.valuedRing.valRel ![y] ∧ x * y = 1 := by
          simpa [Fin.snoc] using h2 x
        rcases hx with hx | ⟨y, hy, hxy⟩
        · exact Or.inl hx
        · right
          have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
          rwa [← hyx] }
  have hSL_eq : valStructure B = SL := by
    cases SL with
    | mk funMapS relMapS =>
      dsimp only [valStructure]
      congr 1
      · funext n f x
        rcases f with f | f
        · exact (hfun f x).symm
        · exact Empty.elim f
      · funext n r x
        rcases r with r | r
        · exact Empty.elim r
        · cases n with
          | zero => exact Empty.elim r
          | succ m =>
            cases m with
            | zero =>
              cases r
              have hx : ![x 0] = x := by funext i; fin_cases i; rfl
              change relMapS Language.valuedRing.valRel ![x 0] =
                relMapS Language.valuedRing.valRel x
              rw [hx]
            | succ _ => exact Empty.elim r
  refine ⟨B, fun _ ↦ Iff.rfl, fun σ ↦ ?_⟩
  rw [hSL_eq]

end FirstOrder.ValuedField
