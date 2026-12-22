module

public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Quantifier Elimination and Model Completeness for Algebraically Closed Fields

This module establishes the characteristic-free first-order theory
`FirstOrder.Language.Theory.algClosedField` ($T_{\mathrm{ACF}}$) in `FirstOrder.Language.ring`,
Hilbert's Nullstellensatz existential transfer across algebraically closed extensions, Tarski's
quantifier elimination and Robinson's model completeness for `Theory.algClosedField` and every
fixed-characteristic theory `Theory.ACF p`, structure-level quantifier elimination and elementary
ring homomorphisms for algebraically closed fields, and partial elementarity over common subrings.

## Main declarations

- `FirstOrder.Language.Theory.algClosedField`, `FirstOrder.Field.models_algClosedField_iff`,
  `FirstOrder.Field.fieldOfModelAlgClosedField`,
  `FirstOrder.Field.isAlgClosed_of_model_algClosedField`,
  `FirstOrder.Language.Theory.algClosedField_subset_ACF`.
- `MvPolynomial.exists_aeval_eq_zero_and_ne_zero_iff_notMem_radical`,
  `MvPolynomial.exists_aeval_eq_zero_and_ne_zero_iff`, `FirstOrder.Ring.embeddingOfRingHom`,
  `FirstOrder.Ring.mvPolynomialOfTerm`, `IsAlgClosed.elementaryEmbeddingOfRingHom`,
  `IsAlgClosed.realize_formula_of_subring_injective`.
- `FirstOrder.Language.BoundedFormula.IsQF.mapTermRelEquiv`,
  `FirstOrder.Field.algClosedField_hasQuantifierElimination`,
  `FirstOrder.Field.algClosedField_isModelComplete`,
  `FirstOrder.Field.ACF_hasQuantifierElimination`,
  `FirstOrder.Field.ACF_isModelComplete`, `IsAlgClosed.hasQuantifierElimination`.
-/

@[expose] public section


universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field MvPolynomial Set

/-! ### 1. Characteristic-Free First-Order Theory of Algebraically Closed Fields -/

section AlgClosedFieldTheory

variable {K : Type u}

/-- The characteristic-free first-order theory $T_{\mathrm{ACF}}$ of algebraically closed fields in
`FirstOrder.Language.ring`, axiomatized by `Theory.field` together with root existence
`FirstOrder.Field.genericMonicPolyHasRoot n` for every positive degree `n > 0`. -/
noncomputable def FirstOrder.Language.Theory.algClosedField : Language.ring.Theory :=
  Theory.field ∪ FirstOrder.Field.genericMonicPolyHasRoot '' {n | 0 < n}

/-- Definitional expansion of `FirstOrder.Language.Theory.algClosedField`. -/
theorem FirstOrder.Language.Theory.algClosedField_def :
    Theory.algClosedField =
      Theory.field ∪ FirstOrder.Field.genericMonicPolyHasRoot '' {n | 0 < n} := rfl

/-- Over any field `K` equipped with a compatible `Language.ring`-structure, `K` models
`Theory.algClosedField` if and only if `K` is algebraically closed (`IsAlgClosed K`). -/
theorem FirstOrder.Field.models_algClosedField_iff [Field K] [CompatibleRing K] :
    K ⊨ Theory.algClosedField ↔ IsAlgClosed K := by
  rw [Theory.algClosedField_def, Theory.model_union_iff]
  refine ⟨fun ⟨_, hroots⟩ ↦ IsAlgClosed.of_exists_root _ fun p hpm hpi ↦ ?_,
    fun _ ↦ ⟨inferInstance, ?_⟩⟩
  · rw [Theory.model_iff] at hroots
    have hn : 0 < p.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hpi)
    exact (realize_genericMonicPolyHasRoot p.natDegree).mp
      (hroots _ ⟨p.natDegree, hn, rfl⟩) ⟨p, hpm, rfl⟩
  · rw [Theory.model_iff]
    rintro _ ⟨n, hn, rfl⟩
    rw [realize_genericMonicPolyHasRoot]
    rintro ⟨p, _, rfl⟩
    exact IsAlgClosed.exists_root p (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hn))

namespace FirstOrder.Field

/-- Every algebraically closed field with a compatible `Language.ring`-structure models
`Theory.algClosedField`. -/
instance instModelAlgClosedField [Field K] [CompatibleRing K] [IsAlgClosed K] :
    Theory.algClosedField.Model K :=
  models_algClosedField_iff.mpr inferInstance

/-- Every model of `Theory.algClosedField` is a model of `Theory.field`. -/
instance instModelFieldOfModelAlgClosedField [Language.ring.Structure K]
    [h : Theory.algClosedField.Model K] : Theory.field.Model K :=
  Theory.Model.mono h Set.subset_union_left

end FirstOrder.Field

/-- Constructs a `Field` structure on any `Language.ring`-structure modeling
`Theory.algClosedField`. -/
@[reducible]
noncomputable def FirstOrder.Field.fieldOfModelAlgClosedField (K : Type u)
    [Language.ring.Structure K] [Theory.algClosedField.Model K] : Field K :=
  fieldOfModelField K

/-- Extracts `IsAlgClosed K` from any compatible field modeling `Theory.algClosedField`. -/
theorem FirstOrder.Field.isAlgClosed_of_model_algClosedField (K : Type u)
    [Field K] [CompatibleRing K] [h : Theory.algClosedField.Model K] : IsAlgClosed K :=
  models_algClosedField_iff.mp h

/-- For every natural number `p : ℕ`, the characteristic-free theory `Theory.algClosedField` is
contained in `Theory.ACF p`. -/
theorem FirstOrder.Language.Theory.algClosedField_subset_ACF (p : ℕ) :
    Theory.algClosedField ⊆ Theory.ACF p :=
  Set.union_subset_union_left _ Set.subset_union_left

end AlgClosedFieldTheory

/-! ### 2. Existential Transfer via Nullstellensatz and Ring-Term Translation -/

section ExistentialTransferAndRingTerms

/-- Strong Nullstellensatz criterion for simultaneous multivariate polynomial equations and a single
polynomial inequation over an algebraically closed extension `K / k` on a finite index type `σ`:
there exists `x : σ → K` vanishing on `S` with `aeval x g ≠ 0` if and only if `g` does not belong to
`(Ideal.span S).radical`. -/
theorem MvPolynomial.exists_aeval_eq_zero_and_ne_zero_iff_notMem_radical
    {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]
    (S : Set (MvPolynomial σ k)) (g : MvPolynomial σ k) :
    (∃ x : σ → K, (∀ p ∈ S, aeval x p = 0) ∧ aeval x g ≠ 0) ↔
      g ∉ (Ideal.span S).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) (Ideal.span S),
    mem_vanishingIdeal_iff, zeroLocus_span]
  push Not
  rfl

/-- Symmetric existential transfer for finite-variable polynomial systems and a polynomial
inequation between any two algebraically closed field extensions `K / k` and `L / k`. -/
theorem MvPolynomial.exists_aeval_eq_zero_and_ne_zero_iff
    {k K L σ : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [IsAlgClosed K] [IsAlgClosed L] [Finite σ]
    (S : Set (MvPolynomial σ k)) (g : MvPolynomial σ k) :
    (∃ x : σ → K, (∀ p ∈ S, aeval x p = 0) ∧ aeval x g ≠ 0) ↔
      (∃ y : σ → L, (∀ p ∈ S, aeval y p = 0) ∧ aeval y g ≠ 0) :=
  (exists_aeval_eq_zero_and_ne_zero_iff_notMem_radical (K := K) S g).trans
    (exists_aeval_eq_zero_and_ne_zero_iff_notMem_radical (K := L) S g).symm

/-- Promotes an injective ring homomorphism `f : R →+* S` between compatible non-associative rings
to a first-order `Language.ring`-embedding `R ↪[Language.ring] S`. -/
def FirstOrder.Ring.embeddingOfRingHom {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →+* S) (hf : Function.Injective f) :
    R ↪[Language.ring] S where
  toFun := f
  inj' := hf
  map_fun' {_} fn x := by cases fn <;> simp
  map_rel' {_} r := Empty.elim r

/-- The underlying function of `FirstOrder.Ring.embeddingOfRingHom f hf` is `f`. -/
theorem FirstOrder.Ring.embeddingOfRingHom_def {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →+* S) (hf : Function.Injective f) :
    (embeddingOfRingHom f hf : R → S) = f := rfl

/-- Evaluating `FirstOrder.Ring.embeddingOfRingHom f hf` at `x` returns `f x`. -/
@[simp, grind =]
theorem FirstOrder.Ring.embeddingOfRingHom_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →+* S) (hf : Function.Injective f) (x : R) :
    embeddingOfRingHom f hf x = f x := rfl

/-- Translates a first-order `Language.ring`-term in variables `β` into the corresponding integer
multivariate polynomial in `MvPolynomial β ℤ`. -/
noncomputable def FirstOrder.Ring.mvPolynomialOfTerm {β : Type*} :
    Language.ring.Term β → MvPolynomial β ℤ
  | .var b => MvPolynomial.X b
  | .func .add ts => mvPolynomialOfTerm (ts 0) + mvPolynomialOfTerm (ts 1)
  | .func .mul ts => mvPolynomialOfTerm (ts 0) * mvPolynomialOfTerm (ts 1)
  | .func .neg ts => -mvPolynomialOfTerm (ts 0)
  | .func .zero _ => 0
  | .func .one _ => 1

/-- Definitional recursion formula for `FirstOrder.Ring.mvPolynomialOfTerm`. -/
theorem FirstOrder.Ring.mvPolynomialOfTerm_def {β : Type*} (t : Language.ring.Term β) :
    mvPolynomialOfTerm t = match t with
      | .var b => MvPolynomial.X b
      | .func .add ts => mvPolynomialOfTerm (ts 0) + mvPolynomialOfTerm (ts 1)
      | .func .mul ts => mvPolynomialOfTerm (ts 0) * mvPolynomialOfTerm (ts 1)
      | .func .neg ts => -mvPolynomialOfTerm (ts 0)
      | .func .zero _ => 0
      | .func .one _ => 1 := by
  cases t with | var _ => rfl | func fn _ => cases fn <;> rfl

/-- Evaluating `FirstOrder.Ring.mvPolynomialOfTerm t` at `v` in any compatible commutative ring `R`
agrees with the first-order realization `t.realize v`. -/
@[simp, grind =]
theorem FirstOrder.Ring.aeval_mvPolynomialOfTerm {β R : Type*} [CommRing R] [CompatibleRing R]
    (v : β → R) (t : Language.ring.Term β) :
    MvPolynomial.aeval v (mvPolynomialOfTerm t) = t.realize v := by
  induction t with
  | var b => simp [mvPolynomialOfTerm]
  | func fn ts ih =>
    cases fn with
    | add => simp [mvPolynomialOfTerm, Term.realize, CompatibleRing.funMap_add, ih]
    | mul => simp [mvPolynomialOfTerm, Term.realize, CompatibleRing.funMap_mul, ih]
    | neg => simp [mvPolynomialOfTerm, Term.realize, CompatibleRing.funMap_neg, ih]
    | zero => simp [mvPolynomialOfTerm, Term.realize, CompatibleRing.funMap_zero]
    | one => simp [mvPolynomialOfTerm, Term.realize, CompatibleRing.funMap_one]

private noncomputable def evalLastPoly {β : Type*} {n : ℕ} {R : Type*} [CommRing R]
    (u : β ⊕ Fin n → R) (p : MvPolynomial (β ⊕ Fin (n + 1)) ℤ) : MvPolynomial Unit R :=
  MvPolynomial.aeval
    (Sum.elim (fun b ↦ MvPolynomial.C (u (Sum.inl b)))
      (Fin.lastCases (MvPolynomial.X ()) (fun i ↦ MvPolynomial.C (u (Sum.inr i))))) p

private lemma aeval_evalLastPoly {β : Type*} {n : ℕ} {R Ω : Type*} [CommRing R] [CommRing Ω]
    [Algebra R Ω] (u : β ⊕ Fin n → R) (p : MvPolynomial (β ⊕ Fin (n + 1)) ℤ) (z : Ω) :
    MvPolynomial.aeval (fun _ : Unit ↦ z) (evalLastPoly u p) =
      MvPolynomial.aeval
        (Sum.elim (fun b ↦ algebraMap R Ω (u (Sum.inl b)))
          (Fin.snoc (fun i ↦ algebraMap R Ω (u (Sum.inr i))) z)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalLastPoly]
  | add p q ihp ihq =>
    simp only [evalLastPoly, map_add] at ihp ihq ⊢; rw [ihp, ihq]
  | mul_X p w ih =>
    simp only [evalLastPoly, map_mul, aeval_X] at ih ⊢
    rw [ih]
    congr 1
    rcases w with b | i; · simp
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private noncomputable def posLitPolys {β : Type*} {n : ℕ} :
    List (Language.ring.BoundedFormula β (n + 1)) → List (MvPolynomial (β ⊕ Fin (n + 1)) ℤ)
  | [] => []
  | (.equal t₁ t₂) :: ls => (mvPolynomialOfTerm t₁ - mvPolynomialOfTerm t₂) :: posLitPolys ls
  | _ :: ls => posLitPolys ls

private noncomputable def negLitProd {β : Type*} {n : ℕ} :
    List (Language.ring.BoundedFormula β (n + 1)) → MvPolynomial (β ⊕ Fin (n + 1)) ℤ
  | [] => 1
  | (.imp (.equal t₁ t₂) .falsum) :: ls =>
      (mvPolynomialOfTerm t₁ - mvPolynomialOfTerm t₂) * negLitProd ls
  | _ :: ls => negLitProd ls

private lemma realize_listInf_isLiteral_iff {β : Type*} {n : ℕ} {Ω : Type*}
    [Field Ω] [CompatibleRing Ω]
    {l : List (Language.ring.BoundedFormula β (n + 1))} (hl : ∀ δ ∈ l, δ.IsLiteral)
    (v : β → Ω) (xs : Fin n → Ω) (z : Ω) :
    (BoundedFormula.listInf l).Realize v (Fin.snoc xs z) ↔
      (∀ p ∈ posLitPolys l, MvPolynomial.aeval (Sum.elim v (Fin.snoc xs z)) p = 0) ∧
        MvPolynomial.aeval (Sum.elim v (Fin.snoc xs z)) (negLitProd l) ≠ 0 := by
  induction l with
  | nil => simp [posLitPolys, negLitProd]
  | cons δ ls ih =>
    have ih' := ih (fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ))
    rcases (BoundedFormula.isLiteral_iff δ).mp (hl δ List.mem_cons_self) with hA | ⟨ψ, hψA, rfl⟩
    · cases hA with
      | equal t₁ t₂ =>
        change ((t₁.bdEqual t₂) ⊓ BoundedFormula.listInf ls).Realize v (Fin.snoc xs z) ↔
          (∀ p ∈ (mvPolynomialOfTerm t₁ - mvPolynomialOfTerm t₂) :: posLitPolys ls,
            aeval (Sum.elim v (Fin.snoc xs z)) p = 0) ∧
            aeval (Sum.elim v (Fin.snoc xs z)) (negLitProd ls) ≠ 0
        rw [BoundedFormula.realize_inf, ih', List.forall_mem_cons, BoundedFormula.realize_bdEqual,
          map_sub, aeval_mvPolynomialOfTerm, aeval_mvPolynomialOfTerm, sub_eq_zero]
        tauto
      | rel r _ => exact Empty.elim r
    · cases hψA with
      | equal t₁ t₂ =>
        change ((∼(t₁.bdEqual t₂)) ⊓ BoundedFormula.listInf ls).Realize v (Fin.snoc xs z) ↔
          (∀ p ∈ posLitPolys ls, aeval (Sum.elim v (Fin.snoc xs z)) p = 0) ∧
            aeval (Sum.elim v (Fin.snoc xs z))
              ((mvPolynomialOfTerm t₁ - mvPolynomialOfTerm t₂) * negLitProd ls) ≠ 0
        rw [BoundedFormula.realize_inf, ih', map_mul, mul_ne_zero_iff, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, map_sub, aeval_mvPolynomialOfTerm,
          aeval_mvPolynomialOfTerm, ← sub_eq_zero (a := t₁.realize _) (b := t₂.realize _)]
        tauto
      | rel r _ => exact Empty.elim r

private lemma realize_ex_listInf_iff_poly {β : Type*} {n : ℕ} {K Ω : Type*}
    [Field K] [Field Ω] [CompatibleRing Ω] [Algebra K Ω]
    {c : List (Language.ring.BoundedFormula β (n + 1))} (hc : ∀ δ ∈ c, δ.IsLiteral)
    (v : β → K) (xs : Fin n → K) :
    (∃ z : Ω, (BoundedFormula.listInf c).Realize (algebraMap K Ω ∘ v)
        (Fin.snoc (algebraMap K Ω ∘ xs) z)) ↔
      ∃ y : Unit → Ω,
        (∀ p ∈ (evalLastPoly (Sum.elim v xs)) '' {p | p ∈ posLitPolys c}, aeval y p = 0) ∧
          aeval y (evalLastPoly (Sum.elim v xs) (negLitProd c)) ≠ 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨fun _ ↦ z, ?_⟩, fun ⟨y, hy0, hyn⟩ ↦ ⟨y (), ?_⟩⟩
  · obtain ⟨h0, hn⟩ := (realize_listInf_isLiteral_iff hc _ _ z).mp hz
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩; rw [aeval_evalLastPoly]; exact h0 p hp
    · rw [aeval_evalLastPoly]; exact hn
  · have hy_eq : y = fun _ : Unit ↦ y () := funext fun ⟨⟩ ↦ rfl
    rw [hy_eq] at hy0 hyn
    refine (realize_listInf_isLiteral_iff hc _ _ (y ())).mpr ⟨fun p hp ↦ ?_, ?_⟩
    · have h := hy0 _ ⟨p, hp, rfl⟩; rwa [aeval_evalLastPoly] at h
    · rwa [aeval_evalLastPoly] at hyn

private lemma realize_ex_listInf_iff_of_ringHom {K : Type u} {L : Type v} {β : Type w}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [CompatibleRing K] [CompatibleRing L]
    (ι : K →+* L) {n : ℕ} {c : List (Language.ring.BoundedFormula β (n + 1))}
    (hc : ∀ δ ∈ c, δ.IsLiteral) (v : β → K) (xs : Fin n → K) :
    (∃ z : L, (BoundedFormula.listInf c).Realize (ι ∘ v) (Fin.snoc (ι ∘ xs) z)) ↔
      (∃ z : K, (BoundedFormula.listInf c).Realize v (Fin.snoc xs z)) := by
  let _ : Algebra K L := ι.toAlgebra
  let _ : Algebra K K := Algebra.id K
  have hL := realize_ex_listInf_iff_poly (K := K) (Ω := L) hc v xs
  have hK := realize_ex_listInf_iff_poly (K := K) (Ω := K) hc v xs
  have hid_v : (algebraMap K K ∘ v) = v := rfl
  have hid_xs : (algebraMap K K ∘ xs) = xs := rfl
  rw [hid_v, hid_xs] at hK
  exact hL.trans ((exists_aeval_eq_zero_and_ne_zero_iff (k := K) (K := L) (L := K) _ _).trans
    hK.symm)

private lemma realize_ex_listInf_subring_injective {K : Type u} {L : Type v} {β : Type w}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L] [CompatibleRing K] [CompatibleRing L]
    (A : Subring K) (f : A →+* L) (hf : Function.Injective f)
    {c : List (Language.ring.BoundedFormula β 1)} (hc : ∀ δ ∈ c, δ.IsLiteral) (a : β → A) :
    (BoundedFormula.listInf c).ex.Realize (fun i ↦ (a i : K)) default ↔
      (BoundedFormula.listInf c).ex.Realize (fun i ↦ f (a i)) default := by
  let Ω₀ := AlgebraicClosure (FractionRing A)
  let _ : CompatibleRing Ω₀ := compatibleRingOfRing Ω₀
  let _ : Algebra (FractionRing A) K := (IsFractionRing.lift A.subtype_injective).toAlgebra
  let _ : Algebra (FractionRing A) L := (IsFractionRing.lift hf).toAlgebra
  let gK : Ω₀ →ₐ[FractionRing A] K := IsAlgClosed.lift
  let gL : Ω₀ →ₐ[FractionRing A] L := IsAlgClosed.lift
  let a₀ : β → Ω₀ := fun i ↦ algebraMap A Ω₀ (a i)
  have hK : (fun i ↦ (a i : K)) = gK.toRingHom ∘ a₀ := by
    ext i
    change (a i : K) = gK (algebraMap (FractionRing A) Ω₀ (algebraMap A (FractionRing A) (a i)))
    rw [gK.commutes]
    exact (IsFractionRing.lift_algebraMap A.subtype_injective (a i)).symm
  have hL : (fun i ↦ f (a i)) = gL.toRingHom ∘ a₀ := by
    ext i
    change f (a i) = gL (algebraMap (FractionRing A) Ω₀ (algebraMap A (FractionRing A) (a i)))
    rw [gL.commutes]
    exact (IsFractionRing.lift_algebraMap hf (a i)).symm
  rw [hK, hL, Subsingleton.elim (default : Fin 0 → K) (gK.toRingHom ∘ default),
    Subsingleton.elim (default : Fin 0 → L) (gL.toRingHom ∘ default),
    BoundedFormula.realize_ex, BoundedFormula.realize_ex,
    realize_ex_listInf_iff_of_ringHom gK.toRingHom hc,
    realize_ex_listInf_iff_of_ringHom gL.toRingHom hc]

end ExistentialTransferAndRingTerms

/-! ### 3. Quantifier Elimination, Model Completeness, and Elementary Embeddings -/

section QuantifierEliminationAndModelCompleteness

/-- Applying `BoundedFormula.mapTermRelEquiv` preserves quantifier-freeness (`IsQF`). -/
theorem FirstOrder.Language.BoundedFormula.IsQF.mapTermRelEquiv
    {L₁ L₂ : Language} {α₁ α₂ : Type*} {n : ℕ}
    (ft : ∀ m, L₁.Term (α₁ ⊕ Fin m) ≃ L₂.Term (α₂ ⊕ Fin m))
    (fr : ∀ m, L₁.Relations m ≃ L₂.Relations m)
    {φ : L₁.BoundedFormula α₁ n} (hφ : φ.IsQF) :
    (BoundedFormula.mapTermRelEquiv ft fr φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isQF_equivSentence_symm {L₀ : Language} {β : Type*}
    {δ : L₀[[β]].Sentence} (hδ : δ.IsQF) : (Formula.equivSentence.symm δ : L₀.Formula β).IsQF := by
  rw [Formula.equivSentence, _root_.Equiv.symm_symm, _root_.Equiv.coe_trans, Function.comp_apply]
  exact (hδ.mapTermRelEquiv _ _).mapTermRelEquiv _ _

private lemma isQF_equivSentence {L₀ : Language} {β : Type*}
    {φ : L₀.Formula β} (hφ : φ.IsQF) : (Formula.equivSentence φ : L₀[[β]].Sentence).IsQF := by
  rw [Formula.equivSentence, _root_.Equiv.symm_trans_apply]
  exact (hφ.mapTermRelEquiv _ _).mapTermRelEquiv _ _

namespace FirstOrder.Language.Theory

private instance instCompactSpaceCompleteType {L₀ : Language.{0, 0}} {T : L₀.Theory} {β : Type*} :
    CompactSpace (T.CompleteType β) where
  isCompact_univ := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro F _
    refine ⟨⟨{φ | T.typesWith φ ∈ F}, fun φ x ↦
      F.mem_of_superset Filter.univ_mem fun p _ ↦ p.subset x, ?_⟩, mem_univ _, ?_⟩
    · rw [IsMaximal, isSatisfiable_iff_isFinitelySatisfiable]
      refine ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
      · have hF : ∀ φ ∈ x, T.typesWith φ ∈ F.toFilter := fun φ hφ ↦ hx hφ
        rw [← Filter.biInter_finset_mem x] at hF
        obtain ⟨q, hq⟩ := F.neBot.nonempty_of_mem hF
        exact q.isMaximal.1.mono (by rwa [Set.mem_iInter₂] at hq)
      · simp only [mem_ofPred_eq, CompleteType.typesWith_not]
        exact Ultrafilter.mem_or_compl_mem F (T.typesWith φ)
    · rw [_root_.CompleteType.isTopologicalBasis_range_typesWith.eq_generateFrom,
        TopologicalSpace.nhds_generateFrom]
      refine le_iInf₂ ?_
      rintro _ ⟨hφ, _, rfl⟩
      exact Filter.le_principal_iff.mpr hφ

end FirstOrder.Language.Theory

private lemma typesWith_listSup {L₀ : Language.{0, 0}} {T : L₀.Theory} {β : Type*}
    (l : List L₀[[β]].Sentence) :
    T.typesWith (BoundedFormula.listSup l) = ⋃ σ ∈ l, T.typesWith σ := by
  ext p; obtain ⟨M⟩ := p.isMaximal.1
  have hm : ∀ τ : L₀[[β]].Sentence, τ ∈ p ↔ M ⊨ τ := fun τ ↦
    (p.isMaximal.mem_iff_models τ).trans (p.isMaximal.isComplete.realize_sentence_iff τ M).symm
  simp only [Theory.CompleteType.mem_typesWith_iff, mem_iUnion, exists_prop, hm,
    Sentence.Realize, Formula.Realize, BoundedFormula.realize_listSup]

private lemma typesWith_listInf {L₀ : Language.{0, 0}} {T : L₀.Theory} {β : Type*}
    (l : List L₀[[β]].Sentence) :
    T.typesWith (BoundedFormula.listInf l) = ⋂ σ ∈ l, T.typesWith σ := by
  ext p; obtain ⟨M⟩ := p.isMaximal.1
  have hm : ∀ τ : L₀[[β]].Sentence, τ ∈ p ↔ M ⊨ τ := fun τ ↦
    (p.isMaximal.mem_iff_models τ).trans (p.isMaximal.isComplete.realize_sentence_iff τ M).symm
  simp only [Theory.CompleteType.mem_typesWith_iff, mem_iInter, hm,
    Sentence.Realize, Formula.Realize, BoundedFormula.realize_listInf]

private lemma exists_qf_sentence_typesWith_eq {L₀ : Language.{0, 0}} {T : L₀.Theory} {β : Type*}
    (σ : L₀[[β]].Sentence)
    (hsep : ∀ p ∈ T.typesWith σ, ∀ q ∈ T.typesWith σ.not,
      ∃ δ : L₀[[β]].Sentence, δ.IsQF ∧ δ ∈ p ∧ δ ∉ q) :
    ∃ δ : L₀[[β]].Sentence, δ.IsQF ∧ T.typesWith σ = T.typesWith δ := by
  classical
  have hfor_q : ∀ q : ↥(T.typesWith σ.not),
      ∃ δ : L₀[[β]].Sentence, δ.IsQF ∧ T.typesWith σ ⊆ T.typesWith δ ∧ δ ∉ q.val := by
    rintro ⟨q, hq⟩
    choose δp hδp_qf hδp_in hδp_out using fun p : ↥(T.typesWith σ) ↦ hsep p.val p.property q hq
    obtain ⟨F, hFcov⟩ := (_root_.CompleteType.isClosed_typesWith σ).isCompact.elim_finite_subcover
      (fun p ↦ T.typesWith (δp p)) (fun p ↦ _root_.CompleteType.isOpen_typesWith (δp p))
      (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hδp_in ⟨p, hp⟩⟩)
    refine ⟨BoundedFormula.listSup (F.toList.map δp), BoundedFormula.IsQF.listSup ?_, ?_, ?_⟩
    · rintro φ hφ; rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩; exact hδp_qf p
    · rw [typesWith_listSup]
      refine hFcov.trans fun r hr ↦ ?_
      rcases mem_iUnion₂.mp hr with ⟨p, hpF, hrp⟩
      exact mem_iUnion₂.mpr ⟨δp p, List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hpF, rfl⟩, hrp⟩
    · intro hqin
      have hqin' : q ∈ T.typesWith (BoundedFormula.listSup (F.toList.map δp)) := hqin
      rw [typesWith_listSup] at hqin'
      rcases mem_iUnion₂.mp hqin' with ⟨_, hmem, hqδ⟩
      rcases List.mem_map.mp hmem with ⟨p, _, rfl⟩
      exact hδp_out p hqδ
  choose δq hδq_qf hδq_C₁ hδq_out using hfor_q
  obtain ⟨G, hGcov⟩ := (_root_.CompleteType.isClosed_typesWith σ.not).isCompact.elim_finite_subcover
    (fun q ↦ T.typesWith (δq q).not) (fun _ ↦ _root_.CompleteType.isOpen_typesWith _)
    (fun q hq ↦ mem_iUnion.mpr ⟨⟨q, hq⟩, (q.not_mem_iff _).mpr (hδq_out ⟨q, hq⟩)⟩)
  refine ⟨BoundedFormula.listInf (G.toList.map δq),
    BoundedFormula.IsQF.listInf ?_, Subset.antisymm ?_ ?_⟩
  · rintro φ hφ; rcases List.mem_map.mp hφ with ⟨q, _, rfl⟩; exact hδq_qf q
  · rw [typesWith_listInf]
    intro p hp; refine mem_iInter₂.mpr fun _ hmem ↦ ?_
    rcases List.mem_map.mp hmem with ⟨q, _, rfl⟩; exact hδq_C₁ q hp
  · rw [typesWith_listInf]
    intro p hp; rcases p.mem_or_not_mem σ with hpσ | hpnotσ
    · exact hpσ
    · obtain ⟨q, hqG, hpnotδ⟩ := mem_iUnion₂.mp (hGcov hpnotσ)
      exact False.elim ((p.not_mem_iff _).mp hpnotδ
        (mem_iInter₂.mp hp (δq q) (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hqG, rfl⟩)))

private lemma subring_hom_of_term_eq {β K L : Type*}
    [CommRing K] [CommRing L] [CompatibleRing K] [CompatibleRing L] (a : β → K) (b : β → L)
    (hterm : ∀ t : Language.ring.Term β, t.realize a = 0 ↔ t.realize b = 0) :
    ∃ f : Subring.closure (Set.range a) →+* L,
      Function.Injective f ∧ ∀ i : β, f ⟨a i, Subring.subset_closure ⟨i, rfl⟩⟩ = b i := by
  let evA : FreeCommRing β →+* K := FreeCommRing.lift a
  let evB : FreeCommRing β →+* L := FreeCommRing.lift b
  have hker_eq : ∀ x : FreeCommRing β, evA x = 0 ↔ evB x = 0 := fun x ↦ by
    simpa only [evA, evB, ← realize_termOfFreeCommRing] using hterm (termOfFreeCommRing x)
  let g : FreeCommRing β ⧸ RingHom.ker evA →+* L :=
    Ideal.Quotient.lift (RingHom.ker evA) evB fun x hx ↦ (hker_eq x).mp hx
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    rw [← sub_eq_zero, ← map_sub] at hq ⊢
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker_eq (x₁ - x₂)).mpr hq)
  have hsub : Subring.closure (Set.range a) ≤ evA.range := by
    rw [Subring.closure_le]; rintro _ ⟨i, rfl⟩; exact ⟨FreeCommRing.of i, FreeCommRing.lift_of a i⟩
  let inc : Subring.closure (Set.range a) →+* evA.range := Subring.inclusion hsub
  let e : evA.range ≃+* FreeCommRing β ⧸ RingHom.ker evA :=
    (RingHom.quotientKerEquivRange evA).symm
  refine ⟨g.comp (e.toRingHom.comp inc),
    hg_inj.comp (e.injective.comp (Subring.inclusion_injective hsub)), fun i ↦ ?_⟩
  have hinc_X : inc ⟨a i, Subring.subset_closure ⟨i, rfl⟩⟩ =
      evA.rangeRestrict (FreeCommRing.of i) := Subtype.ext (FreeCommRing.lift_of a i).symm
  change g (e (inc ⟨a i, Subring.subset_closure ⟨i, rfl⟩⟩)) = b i
  rw [hinc_X]
  have he : e (evA.rangeRestrict (FreeCommRing.of i)) =
      Ideal.Quotient.mk (RingHom.ker evA) (FreeCommRing.of i) :=
    (RingHom.quotientKerEquivRange evA).injective (by rw [RingEquiv.apply_symm_apply]; rfl)
  rw [he]
  exact FreeCommRing.lift_of b i

private def toBoundedFormulaOne {L₀ : Language} {α : Type*} {n : ℕ}
    (ψ : L₀.BoundedFormula α (n + 1)) : L₀.BoundedFormula (α ⊕ Fin n) 1 :=
  (BoundedFormula.relabel
    (fun x : α ⊕ Fin (n + 1) ↦ match x with
      | Sum.inl a => Sum.inl (Sum.inl a)
      | Sum.inr i => Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j ↦ Sum.inl (Sum.inr j)) i)
    ψ.toFormula).castLE (Nat.add_zero 1).le

private lemma isLiteral_toBoundedFormulaOne {L₀ : Language} {α : Type*} {n : ℕ}
    {δ : L₀.BoundedFormula α (n + 1)} (hδ : δ.IsLiteral) :
    (toBoundedFormulaOne δ).IsLiteral := by
  have hAtom : ∀ {θ : L₀.BoundedFormula α (n + 1)}, θ.IsAtomic →
      (toBoundedFormulaOne θ).IsAtomic := by
    intro θ hA
    cases hA with
    | equal _ _ => exact ((BoundedFormula.IsAtomic.equal _ _).relabel _).castLE
    | rel _ _ => exact ((BoundedFormula.IsAtomic.rel _ _).relabel _).castLE
  rcases (BoundedFormula.isLiteral_iff δ).mp hδ with hA | ⟨ψ, hψA, rfl⟩
  · exact (hAtom hA).isLiteral
  · exact (hAtom hψA).isLiteral_not

private lemma realize_ex_listInf_toBoundedFormulaOne {L₀ : Language} {M : Type*} [L₀.Structure M]
    {α : Type*} {n : ℕ} (l : List (L₀.BoundedFormula α (n + 1))) (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.listInf (l.map toBoundedFormulaOne)).ex.Realize (Sum.elim v xs) default ↔
      (BoundedFormula.listInf l).ex.Realize v xs := by
  have h1 : ∀ (θ : L₀.BoundedFormula α (n + 1)) (z : M),
      (toBoundedFormulaOne θ).Realize (Sum.elim v xs) (Fin.snoc default z) ↔
        θ.Realize v (Fin.snoc xs z) := fun θ z ↦ by
    simp only [toBoundedFormulaOne, BoundedFormula.realize_castLE_of_eq (Nat.add_zero 1),
      BoundedFormula.realize_relabel]
    have heq : (Sum.elim (Sum.elim v xs)
        ((Fin.snoc (default : Fin 0 → M) z ∘ Fin.cast (Nat.add_zero 1)) ∘ Fin.castAdd 0) ∘
        fun x : α ⊕ Fin (n + 1) ↦ match x with
          | Sum.inl a => Sum.inl (Sum.inl a)
          | Sum.inr i => Fin.lastCases (Sum.inr (0 : Fin 1)) (fun j ↦ Sum.inl (Sum.inr j)) i) =
        Sum.elim v (Fin.snoc xs z) := by
      ext (a | i)
      · rfl
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.lastCases_last, Sum.elim_inr, Fin.snoc_last]; rfl
        · simp [Fin.castAdd]
    rw [heq, Subsingleton.elim
      ((Fin.snoc (default : Fin 0 → M) z ∘ Fin.cast (Nat.add_zero 1)) ∘ Fin.natAdd 1)
      (default : Fin 0 → M)]
    change θ.toFormula.Realize (Sum.elim v (Fin.snoc xs z)) ↔ θ.Realize v (Fin.snoc xs z)
    rw [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_listInf, List.mem_map]
  refine exists_congr fun z ↦ ⟨fun h θ hθ ↦ (h1 θ z).mp (h _ ⟨θ, hθ, rfl⟩), ?_⟩
  rintro h _ ⟨θ, hθ, rfl⟩
  exact (h1 θ z).mpr (h θ hθ)

private def fromFormulaSum {L₀ : Language} {α : Type*} {n : ℕ}
    (χ : L₀.Formula (α ⊕ Fin n)) : L₀.BoundedFormula α n :=
  (BoundedFormula.relabel (id : α ⊕ Fin n → α ⊕ Fin n) χ).castLE (Nat.add_zero n).le

private lemma realize_fromFormulaSum {L₀ : Language} {M : Type*} [L₀.Structure M]
    {α : Type*} {n : ℕ} (χ : L₀.Formula (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (fromFormulaSum χ).Realize v xs ↔ χ.Realize (Sum.elim v xs) := by
  simp only [fromFormulaSum, BoundedFormula.realize_castLE_of_eq (Nat.add_zero n),
    BoundedFormula.realize_relabel, Formula.Realize]
  have hv : (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ id) =
      Sum.elim v xs := by ext (a | i) <;> simp [Fin.castAdd]
  rw [hv, Subsingleton.elim ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) default]

/-- **Tarski's Quantifier Elimination for `Theory.algClosedField`**: the characteristic-free
first-order theory $T_{\mathrm{ACF}}$ of algebraically closed fields admits quantifier elimination
in `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.algClosedField_hasQuantifierElimination :
    Theory.algClosedField.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral]
  intro α n l hl
  let β : Type := α ⊕ Fin n
  let c₁ : List (Language.ring.BoundedFormula β 1) := l.map toBoundedFormulaOne
  have hc₁ : ∀ δ ∈ c₁, δ.IsLiteral := fun _ h ↦ by
    rcases List.mem_map.mp h with ⟨δ, hδ, rfl⟩; exact isLiteral_toBoundedFormulaOne (hl δ hδ)
  let θ : Language.ring.Formula β := (BoundedFormula.listInf c₁).ex
  let σ : Language.ring[[β]].Sentence := Formula.equivSentence θ
  have hsep : ∀ p ∈ Theory.algClosedField.typesWith σ,
      ∀ q ∈ Theory.algClosedField.typesWith σ.not,
        ∃ δ : Language.ring[[β]].Sentence, δ.IsQF ∧ δ ∈ p ∧ δ ∉ q := by
    intro p hp q hq
    by_contra hno
    push Not at hno
    have hpq_qf : ∀ δ : Language.ring[[β]].Sentence, δ.IsQF → (δ ∈ p ↔ δ ∈ q) := fun δ hδ ↦
      ⟨fun hδp ↦ hno δ hδ hδp, fun hδq ↦ by
        by_contra hδnp
        exact (q.not_mem_iff δ).mp (hno δ.not hδ.not ((p.not_mem_iff δ).mpr hδnp)) hδq⟩
    obtain ⟨MK, a, rfl⟩ := Theory.exists_modelType_is_realized_in Theory.algClosedField p
    obtain ⟨ML, b, rfl⟩ := Theory.exists_modelType_is_realized_in Theory.algClosedField q
    let _ : Field MK := fieldOfModelAlgClosedField MK
    let _ : CompatibleRing MK := compatibleRingOfModelField MK
    have _ : IsAlgClosed MK := isAlgClosed_of_model_algClosedField MK
    let _ : Field ML := fieldOfModelAlgClosedField ML
    let _ : CompatibleRing ML := compatibleRingOfModelField ML
    have _ : IsAlgClosed ML := isAlgClosed_of_model_algClosedField ML
    have hterm : ∀ t : Language.ring.Term β, t.realize a = 0 ↔ t.realize b = 0 := fun t ↦ by
      let δt : Language.ring[[β]].Sentence := Formula.equivSentence (Term.equal t 0)
      have hδt_qf : δt.IsQF := isQF_equivSentence (BoundedFormula.IsAtomic.equal _ _).isQF
      have hat : δt ∈ Theory.algClosedField.typeOf a ↔ t.realize a = 0 := by
        rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal, realize_zero]
      have hbt : δt ∈ Theory.algClosedField.typeOf b ↔ t.realize b = 0 := by
        rw [Theory.CompleteType.formula_mem_typeOf, Formula.realize_equal, realize_zero]
      exact hat.symm.trans ((hpq_qf δt hδt_qf).trans hbt)
    obtain ⟨f, hf_inj, hfab⟩ := subring_hom_of_term_eq a b hterm
    let aSub : β → Subring.closure (Set.range a) := fun i ↦ ⟨a i, Subring.subset_closure ⟨i, rfl⟩⟩
    have hθa : θ.Realize a := by
      rwa [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.formula_mem_typeOf] at hp
    have hθb : θ.Realize b := by
      have htrans := (realize_ex_listInf_subring_injective (Subring.closure (Set.range a))
        f hf_inj hc₁ aSub).mp hθa
      rwa [show (fun i ↦ f (aSub i)) = b from funext hfab] at htrans
    rw [Theory.CompleteType.mem_typesWith_iff, Theory.CompleteType.not_mem_iff,
      Theory.CompleteType.formula_mem_typeOf] at hq
    exact hq hθb
  obtain ⟨δ, hδ_qf, htypes_eq⟩ := exists_qf_sentence_typesWith_eq σ hsep
  let χ₀ : Language.ring.Formula β := Formula.equivSentence.symm δ
  have hχ₀_qf : χ₀.IsQF := isQF_equivSentence_symm hδ_qf
  refine ⟨fromFormulaSum χ₀, (hχ₀_qf.relabel id).castLE, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, realize_fromFormulaSum, ← realize_ex_listInf_toBoundedFormulaOne]
  change θ.Realize (Sum.elim v xs) ↔ χ₀.Realize (Sum.elim v xs)
  rw [← Theory.CompleteType.formula_mem_typeOf (T := Theory.algClosedField),
    ← Theory.CompleteType.mem_typeOf (T := Theory.algClosedField),
    ← Theory.CompleteType.mem_typesWith_iff, htypes_eq, Theory.CompleteType.mem_typesWith_iff]

/-- **Robinson's Model Completeness for `Theory.algClosedField`**: $T_{\mathrm{ACF}}$ is
model-complete in `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.algClosedField_isModelComplete :
    Theory.algClosedField.IsModelComplete :=
  algClosedField_hasQuantifierElimination.isModelComplete

/-- For every `p : ℕ`, `Theory.ACF p` admits quantifier elimination in `FirstOrder.Language.ring`.
-/
theorem FirstOrder.Field.ACF_hasQuantifierElimination (p : ℕ) :
    (Theory.ACF p).HasQuantifierElimination :=
  algClosedField_hasQuantifierElimination.mono (Theory.algClosedField_subset_ACF p)

/-- For every `p : ℕ`, `Theory.ACF p` is model-complete in `FirstOrder.Language.ring`. -/
theorem FirstOrder.Field.ACF_isModelComplete (p : ℕ) :
    (Theory.ACF p).IsModelComplete :=
  (ACF_hasQuantifierElimination p).isModelComplete

/-- Every algebraically closed field `K` with a compatible `Language.ring`-structure admits
structure-level quantifier elimination over `FirstOrder.Language.ring`. -/
theorem IsAlgClosed.hasQuantifierElimination (K : Type u) [Field K] [IsAlgClosed K]
    [CompatibleRing K] :
    Structure.HasQuantifierElimination Language.ring K :=
  algClosedField_hasQuantifierElimination.structure_of_model K

/-- Every ring homomorphism `ι : K →+* L` between algebraically closed fields (in arbitrary
universes) upgrades to an elementary embedding `K ↪ₑ[Language.ring] L`. -/
noncomputable def IsAlgClosed.elementaryEmbeddingOfRingHom {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] (ι : K →+* L) :
    K ↪ₑ[Language.ring] L :=
  algClosedField_hasQuantifierElimination.elementaryEmbeddingOfEmbedding
    (FirstOrder.Ring.embeddingOfRingHom ι ι.injective)

/-- The underlying function of `IsAlgClosed.elementaryEmbeddingOfRingHom ι` is `ι`. -/
theorem IsAlgClosed.elementaryEmbeddingOfRingHom_def {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] (ι : K →+* L) :
    (elementaryEmbeddingOfRingHom ι : K → L) = ι := rfl

/-- Evaluating `IsAlgClosed.elementaryEmbeddingOfRingHom ι` at `x` returns `ι x`. -/
@[simp, grind =]
theorem IsAlgClosed.elementaryEmbeddingOfRingHom_apply {K : Type u} {L : Type v}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L] (ι : K →+* L) (x : K) :
    elementaryEmbeddingOfRingHom ι x = ι x := rfl

/-- **Substructure Completeness over Common Subrings**: for any algebraically closed fields `K` and
`L`, any subring `A : Subring K`, and any injective ring homomorphism `f : A →+* L`, `f` is a
partial elementary map from `K` to `L` on `A` for all `Language.ring`-formulas. -/
theorem IsAlgClosed.realize_formula_of_subring_injective {K : Type u} {L : Type v} {α : Type w}
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CompatibleRing K] [CompatibleRing L]
    (A : Subring K) (f : A →+* L) (hf : Function.Injective f)
    (φ : Language.ring.Formula α) (a : α → A) :
    φ.Realize (fun i ↦ (a i : K)) ↔ φ.Realize (fun i ↦ f (a i)) := by
  let Ω₀ := AlgebraicClosure (FractionRing A)
  let _ : CompatibleRing Ω₀ := compatibleRingOfRing Ω₀
  let _ : Algebra (FractionRing A) K := (IsFractionRing.lift A.subtype_injective).toAlgebra
  let _ : Algebra (FractionRing A) L := (IsFractionRing.lift hf).toAlgebra
  let gK : Ω₀ →ₐ[FractionRing A] K := IsAlgClosed.lift
  let gL : Ω₀ →ₐ[FractionRing A] L := IsAlgClosed.lift
  let eK : Ω₀ ↪ₑ[Language.ring] K := elementaryEmbeddingOfRingHom gK.toRingHom
  let eL : Ω₀ ↪ₑ[Language.ring] L := elementaryEmbeddingOfRingHom gL.toRingHom
  let a₀ : α → Ω₀ := fun i ↦ algebraMap A Ω₀ (a i)
  have hK : (fun i ↦ (a i : K)) = eK ∘ a₀ := by
    ext i
    have h1 : eK (a₀ i) = gK (algebraMap A Ω₀ (a i)) := rfl
    rw [Function.comp_apply, h1, IsScalarTower.algebraMap_apply A (FractionRing A) Ω₀, gK.commutes]
    exact (IsFractionRing.lift_algebraMap A.subtype_injective (a i)).symm
  have hL : (fun i ↦ f (a i)) = eL ∘ a₀ := by
    ext i
    have h1 : eL (a₀ i) = gL (algebraMap A Ω₀ (a i)) := rfl
    rw [Function.comp_apply, h1, IsScalarTower.algebraMap_apply A (FractionRing A) Ω₀, gL.commutes]
    exact (IsFractionRing.lift_algebraMap hf (a i)).symm
  rw [hK, hL, eK.map_formula, eL.map_formula]

end QuantifierEliminationAndModelCompleteness

