module

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight

import PaperLib.RingTheory.CohenMacaulay.Unmixed.Witness
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

/-!
# Geometric Vertex Decomposition and Indeterminate Initial Ideals

Develops one-variable weight degenerations `Ideal.varInitialIdeal` (`in_y(I)`), `Ideal.gvdElimIdeal`
(`N_{y, I}`), `Ideal.gvdCoeffIdeal` (`C_{y, I}`), geometric vertex decompositions
(`Ideal.AdmitsGeometricVertexDecomposition`, `Ideal.IsDegenerateGVD`), recursive and compatible
geometric vertex decomposability (`Ideal.IsGeometricallyVertexDecomposable`,
`Ideal.IsCompatiblyGeometricallyVertexDecomposable`), the theorem that lexicographic indeterminate
initial ideals imply compatible GVD, and concrete separation/sharpness witnesses in `ℚ[X₀, X₁]`.

## Main declarations

- `MonomialOrder.comap`, `MonomialOrder.IsLexMonomialOrder`, `MonomialOrder.maxVar`
- `MvPolynomial.varWeight`, `MvPolynomial.varSplitEquiv`, `MvPolynomial.varLeadCoeff`,
  `Ideal.varInitialIdeal`, `Ideal.gvdElimIdeal`, `Ideal.gvdCoeffIdeal`,
  `Ideal.AdmitsGeometricVertexDecomposition`, `Ideal.IsDegenerateGVD`
- `Ideal.IsGeometricallyVertexDecomposable`, `Ideal.IsCompatiblyGeometricallyVertexDecomposable`
- `Ideal.gvdCoeffIdeal_eq_span_of_isGroebnerBasis`, `Ideal.gvdElimIdeal_eq_span_of_isGroebnerBasis`,
  `Ideal.IsCompatiblyGeometricallyVertexDecomposable.isGeometricallyVertexDecomposable`,
  `Ideal.isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X`,
  `Ideal.isGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X`
- `MvPolynomial.isCompatiblyGeometricallyVertexDecomposable_lex_X1_sq_add_X0_rat`,
  `MvPolynomial.not_isCompatiblyGeometricallyVertexDecomposable_swap_X1_sq_add_X0_rat`,
  `MvPolynomial.not_isGeometricallyVertexDecomposable_X0_sq_mul_rat`,
  `MvPolynomial.isNondegenerateGVD_X0_mul_X1_rat`
## References
* Mike Cummings, Sergio Da Silva, Megumi Harada, Jenna Rajchgot, *Gröbner geometry for regular
  nilpotent Hessenberg Schubert cells*, arXiv:2305.19335 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section
open MvPolynomial
open scoped MonomialOrder
universe u v w

/-! ### 1. Monomial order restriction, lexicographic orders, and maximum variable -/

namespace MonomialOrder

section Comap

/-- Pull a monomial order `m` on `σ` back along an injective map `f : τ → σ` of variables. -/
noncomputable def comap {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ)
    (f : τ → σ) (hf : Function.Injective f) : MonomialOrder.{v, w} τ :=
  let φ : (τ →₀ ℕ) →+ m.syn := m.toSyn.toAddMonoidHom.comp
    { toFun := Finsupp.mapDomain f, map_zero' := Finsupp.mapDomain_zero,
      map_add' := fun _ _ ↦ Finsupp.mapDomain_add }
  { syn := AddMonoidHom.mrange φ
    isOrderedAddMonoid_syn :=
      { add_le_add_left := fun a b h c ↦ add_le_add_left (α := m.syn) h c.val }
    toSyn := AddEquiv.ofLeftInverse' φ
      (g := fun x ↦ (m.toSyn.symm (x : m.syn)).comapDomain f hf.injOn)
      fun a ↦ by
        ext i
        change (m.toSyn.symm (m.toSyn (a.mapDomain f))).comapDomain f hf.injOn i = a i
        rw [AddEquiv.symm_apply_apply, Finsupp.comapDomain_apply,
          Finsupp.mapDomain_apply_of_injective hf]
    toSyn_monotone := fun {_ _} hab ↦ m.toSyn_monotone (Finsupp.mapDomain_mono hab)
    wellFoundedLT_syn := InvImage.wf (fun x : AddMonoidHom.mrange φ ↦ (x : m.syn)) wellFounded_lt }

/-- Weak comparison in `m.comap f hf` matches `m` after `Finsupp.mapDomain f`. -/
@[simp, grind =] theorem comap_le_iff {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ)
    {f : τ → σ} (hf : Function.Injective f) {a b : τ →₀ ℕ} :
    a ≼[m.comap f hf] b ↔ a.mapDomain f ≼[m] b.mapDomain f := Iff.rfl

/-- Strict comparison in `m.comap f hf` matches `m` after `Finsupp.mapDomain f`. -/
@[simp, grind =] theorem comap_lt_iff {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ)
    {f : τ → σ} (hf : Function.Injective f) {a b : τ →₀ ℕ} :
    a ≺[m.comap f hf] b ↔ a.mapDomain f ≺[m] b.mapDomain f := Iff.rfl

end Comap
section LexOrder

/-- A monomial order `m` is *lexicographic* if some well-founded-above linear order on `σ`
induces the exact same comparison via `MonomialOrder.lex`. -/
def IsLexMonomialOrder {σ : Type u} (m : MonomialOrder.{u, w} σ) : Prop :=
  ∃ (inst : LinearOrder σ) (_ : @WellFoundedGT σ inst.toLT),
    ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[@MonomialOrder.lex σ inst _] b

/-- Definitional unfolding of `MonomialOrder.IsLexMonomialOrder`. -/
theorem isLexMonomialOrder_def {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    m.IsLexMonomialOrder = (∃ (inst : LinearOrder σ) (_ : @WellFoundedGT σ inst.toLT),
      ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[@MonomialOrder.lex σ inst _] b) := rfl

/-- `MonomialOrder.lex` is a lexicographic monomial order. -/
theorem isLexMonomialOrder_lex {σ : Type u} [LinearOrder σ] [WellFoundedGT σ] :
    (MonomialOrder.lex (σ := σ)).IsLexMonomialOrder :=
  ⟨inferInstance, inferInstance, fun _ _ ↦ Iff.rfl⟩

/-- Restricting a lexicographic monomial order along an injection is lexicographic. -/
theorem IsLexMonomialOrder.comap {σ : Type u} {τ : Type v} {m : MonomialOrder.{u, w} σ}
    (hm : m.IsLexMonomialOrder) {f : τ → σ} (hf : Function.Injective f) :
    (m.comap f hf).IsLexMonomialOrder := by
  obtain ⟨inst, hwf, hiff⟩ := hm
  let instτ : LinearOrder τ := LinearOrder.lift' f hf
  refine ⟨instτ, let _ := instτ; let _ := inst; InvImage.wf f hwf, fun a b ↦ ?_⟩
  rw [comap_le_iff, hiff (a.mapDomain f) (b.mapDomain f)]
  let _ := inst; let _ := instτ
  exact Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff (f := f) fun _ _ hab ↦ hab

end LexOrder
section MaxVar

/-- For nonempty finite `σ`, `m.maxVar` is the unique variable maximizing `Finsupp.single y 1`. -/
noncomputable def maxVar {σ : Type u} [Finite σ] [Nonempty σ] (m : MonomialOrder.{u, w} σ) : σ :=
  let _ := Fintype.ofFinite σ
  Classical.choose <| Finset.exists_max_image Finset.univ
    (fun y : σ ↦ m.toSyn (Finsupp.single y 1)) Finset.univ_nonempty

/-- Every `Finsupp.single x 1` is at most `Finsupp.single m.maxVar 1` in `m`. -/
theorem single_le_single_maxVar {σ : Type u} [Finite σ] [Nonempty σ]
    (m : MonomialOrder.{u, w} σ) (x : σ) :
    Finsupp.single x 1 ≼[m] Finsupp.single m.maxVar 1 :=
  let _ := Fintype.ofFinite σ
  (Classical.choose_spec <| Finset.exists_max_image Finset.univ
    (fun y : σ ↦ m.toSyn (Finsupp.single y 1)) Finset.univ_nonempty).2 x (Finset.mem_univ x)

/-- Every `x ≠ m.maxVar` satisfies `Finsupp.single x 1 ≺[m] Finsupp.single m.maxVar 1`. -/
theorem single_lt_single_maxVar_of_ne {σ : Type u} [Finite σ] [Nonempty σ]
    (m : MonomialOrder.{u, w} σ) {x : σ} (hx : x ≠ m.maxVar) :
    Finsupp.single x 1 ≺[m] Finsupp.single m.maxVar 1 :=
  lt_of_le_of_ne (m.single_le_single_maxVar x) fun heq ↦
    hx (Finsupp.single_left_injective one_ne_zero (m.toSyn.injective heq))

/-- Any variable maximizing `Finsupp.single y 1` in `m` equals `m.maxVar`. -/
theorem eq_maxVar_of_forall_single_le {σ : Type u} [Finite σ] [Nonempty σ]
    (m : MonomialOrder.{u, w} σ) {y : σ}
    (hy : ∀ x : σ, Finsupp.single x 1 ≼[m] Finsupp.single y 1) : y = m.maxVar :=
  Finsupp.single_left_injective one_ne_zero <| m.toSyn.injective <|
    le_antisymm (m.single_le_single_maxVar y) (hy m.maxVar)

/-- There exists a unique variable `y : σ` maximizing `Finsupp.single y 1` in `m`. -/
theorem existsUnique_maxVar {σ : Type u} [Finite σ] [Nonempty σ] (m : MonomialOrder.{u, w} σ) :
    ∃! y : σ, ∀ x : σ, Finsupp.single x 1 ≼[m] Finsupp.single y 1 :=
  ⟨m.maxVar, m.single_le_single_maxVar, fun _ hy ↦ m.eq_maxVar_of_forall_single_le hy⟩

end MaxVar
end MonomialOrder

/-! ### 2. One-variable weight degeneration and geometric vertex decomposition -/

namespace MvPolynomial

section VarWeight

/-- The indicator weight assigning weight `1` to variable `y` and `0` to all other variables. -/
noncomputable def varWeight {σ : Type*} (y : σ) : σ → ℕ :=
  let _ := Classical.decEq σ; Pi.single y 1

/-- Definitional unfolding of `MvPolynomial.varWeight`. -/
theorem varWeight_def {σ : Type*} (y : σ) :
    varWeight y = (let _ := Classical.decEq σ; Pi.single y 1) := rfl

/-- `varWeight y` evaluates to `1` at `y`. -/
@[simp] theorem varWeight_self {σ : Type*} (y : σ) : varWeight y y = 1 := by
  let _ := Classical.decEq σ; simp [varWeight_def]

/-- `varWeight y` evaluates to `0` away from `y`. -/
@[simp] theorem varWeight_of_ne {σ : Type*} {x y : σ} (h : x ≠ y) : varWeight y x = 0 := by
  let _ := Classical.decEq σ; simp [varWeight_def, Pi.single_eq_of_ne h]

/-- The `varWeight y`-weight of an exponent `α` is its `y`-coordinate `α y`. -/
@[simp] theorem weight_varWeight {σ : Type*} (y : σ) (α : σ →₀ ℕ) :
    Finsupp.weight (varWeight y) α = α y := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_eq_single y (fun _ _ h ↦ by simp [varWeight_of_ne h])
    (fun hy ↦ by simp [Finsupp.notMem_support_iff.1 hy])]
  simp

/-- The `varWeight y`-weighted total degree of `p` equals `p.degreeOf y`. -/
@[simp] theorem weightedTotalDegree_varWeight {σ R : Type*} [CommSemiring R] (y : σ)
    (p : MvPolynomial σ R) : p.weightedTotalDegree (varWeight y) = p.degreeOf y := by
  simp [weightedTotalDegree, degreeOf_eq_sup]

/-- Equivalence `Option {x : σ // x ≠ y} ≃ σ` sending `none` to `y` and `some x` to `x.1`. -/
noncomputable def optionNeEquiv {σ : Type*} (y : σ) : Option {x : σ // x ≠ y} ≃ σ where
  toFun o := o.elim y Subtype.val
  invFun x := @dite _ (x = y) (Classical.propDecidable _) (fun _ ↦ none) fun h ↦ some ⟨x, h⟩
  left_inv x := by cases x with | none => simp | some x => simp [x.property]
  right_inv x := by by_cases hx : x = y <;> simp [hx]
@[simp] theorem optionNeEquiv_none {σ : Type*} (y : σ) : optionNeEquiv y none = y := rfl
@[simp] theorem optionNeEquiv_some {σ : Type*} (y : σ) (x : {x : σ // x ≠ y}) :
    optionNeEquiv y (some x) = x.val := rfl
@[simp] theorem optionNeEquiv_symm_self {σ : Type*} (y : σ) :
    (optionNeEquiv y).symm y = none := by simp [optionNeEquiv]
@[simp] theorem optionNeEquiv_symm_of_ne {σ : Type*} {x y : σ} (h : x ≠ y) :
    (optionNeEquiv y).symm x = some ⟨x, h⟩ := by simp [optionNeEquiv, h]

/-- The `R`-algebra isomorphism `MvPolynomial σ R ≃ₐ[R] (MvPolynomial {x : σ // x ≠ y} R)[X]`
viewing `X y` as the univariate indeterminate `X`. -/
noncomputable def varSplitEquiv (R : Type*) [CommSemiring R] {σ : Type*} (y : σ) :
    MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {x : σ // x ≠ y} R) :=
  (renameEquiv R (optionNeEquiv y)).symm.trans (optionEquivLeft R {x : σ // x ≠ y})

/-- The top-`y`-degree coefficient `q_p ∈ R[σ_y]` of a polynomial `p : MvPolynomial σ R`. -/
noncomputable def varLeadCoeff {σ R : Type*} [CommSemiring R] (y : σ)
    (p : MvPolynomial σ R) : MvPolynomial {x : σ // x ≠ y} R :=
  (varSplitEquiv R y p).leadingCoeff

/-- `varSplitEquiv R y` maps `X y` to the univariate indeterminate `Polynomial.X`. -/
theorem varSplitEquiv_X_self {σ R : Type*} [CommSemiring R] (y : σ) :
    varSplitEquiv R y (X y) = Polynomial.X := by simp [varSplitEquiv]

/-- For `x ≠ y`, `varSplitEquiv R y` maps `X x` to `Polynomial.C (X ⟨x, h⟩)`. -/
theorem varSplitEquiv_X_of_ne {σ R : Type*} [CommSemiring R] {x y : σ} (h : x ≠ y) :
    varSplitEquiv R y (X x) = Polynomial.C (X ⟨x, h⟩) := by simp [varSplitEquiv, h]

/-- `varSplitEquiv R y` maps `rename Subtype.val c` to the constant polynomial `Polynomial.C c`. -/
theorem varSplitEquiv_rename_subtype {σ R : Type*} [CommSemiring R] (y : σ)
    (c : MvPolynomial {x : σ // x ≠ y} R) :
    varSplitEquiv R y (rename Subtype.val c) = Polynomial.C c :=
  DFunLike.congr_fun (by
    ext x; simp [varSplitEquiv_X_of_ne x.property] :
    (varSplitEquiv R y).toAlgHom.comp (rename (R := R) Subtype.val) =
      IsScalarTower.toAlgHom R (MvPolynomial {x : σ // x ≠ y} R)
        (Polynomial (MvPolynomial {x : σ // x ≠ y} R))) c

/-- The univariate degree of `varSplitEquiv R y p` equals `p.degreeOf y`. -/
theorem natDegree_varSplitEquiv {σ R : Type*} [CommSemiring R] (y : σ) (p : MvPolynomial σ R) :
    (varSplitEquiv R y p).natDegree = p.degreeOf y := by
  classical
  let e := renameEquiv R (optionNeEquiv y)
  have hp : p = rename (optionNeEquiv y) (e.symm p) := (e.apply_symm_apply p).symm
  simpa [varSplitEquiv, e, ← hp] using
    (degreeOf_rename_of_injective (optionNeEquiv y).injective (p := e.symm p) none).symm

/-- `varLeadCoeff y 0 = 0`. -/
@[simp] theorem varLeadCoeff_zero {σ R : Type*} [CommSemiring R] (y : σ) :
    varLeadCoeff y (0 : MvPolynomial σ R) = 0 := by simp [varLeadCoeff]

/-- `varLeadCoeff y p = 0` iff `p = 0`. -/
@[simp] theorem varLeadCoeff_eq_zero_iff {σ R : Type*} [CommSemiring R] (y : σ)
    (p : MvPolynomial σ R) : varLeadCoeff y p = 0 ↔ p = 0 := by simp [varLeadCoeff]

/-- The top-`y`-degree coefficient of a polynomial free of `y` is itself. -/
theorem varLeadCoeff_rename_subtype {σ R : Type*} [CommSemiring R] (y : σ)
    (c : MvPolynomial {x : σ // x ≠ y} R) : varLeadCoeff y (rename Subtype.val c) = c := by
  simp [varLeadCoeff, varSplitEquiv_rename_subtype]

/-- Any polynomial renamed from `{x : σ // x ≠ y}` has `y`-degree `0`. -/
private lemma degreeOf_rename_subtype {σ R : Type*} [CommSemiring R] (y : σ)
    (c : MvPolynomial {x : σ // x ≠ y} R) :
    (rename (Subtype.val : {x : σ // x ≠ y} → σ) c).degreeOf y = 0 := by
  rw [← natDegree_varSplitEquiv, varSplitEquiv_rename_subtype, Polynomial.natDegree_C]
private lemma varSplitEquiv_coeff_coeff {σ R : Type*} [CommSemiring R] (y : σ)
    (q : MvPolynomial σ R) (n : ℕ) (α : {x : σ // x ≠ y} →₀ ℕ) :
    ((varSplitEquiv R y q).coeff n).coeff α =
      q.coeff (α.mapDomain Subtype.val + Finsupp.single y n) := by
  classical
  have hq : ((varSplitEquiv R y q).coeff n).coeff α =
      ((renameEquiv R (optionNeEquiv y)).symm q).coeff (α.optionElim n) :=
    optionEquivLeft_coeff_coeff (R := R) (σ := {x : σ // x ≠ y})
      ((renameEquiv R (optionNeEquiv y)).symm q) n α
  have hren := coeff_rename_mapDomain (R := R) (f := optionNeEquiv y) (optionNeEquiv y).injective
    ((renameEquiv R (optionNeEquiv y)).symm q) (α.optionElim n)
  rw [← renameEquiv_apply, (renameEquiv R (optionNeEquiv y)).apply_symm_apply q] at hren
  rw [hq, ← hren]; congr 1; ext z
  rw [Finsupp.mapDomain_equiv_apply, add_apply]
  rcases eq_or_ne z y with rfl | hzy
  · have hnotin : z ∉ Set.range (Subtype.val : {x : σ // x ≠ z} → σ) := fun ⟨x, hx⟩ ↦ x.property hx
    simp [Finsupp.mapDomain_of_notMem_range _ _ hnotin]
  · simp [hzy, Finsupp.mapDomain_apply_of_injective Subtype.val_injective α ⟨z, hzy⟩]

/-- The `varWeight y`-initial form of `p` is `rename Subtype.val (varLeadCoeff y p) * X y ^ d`. -/
theorem weightInitialForm_varWeight_eq {σ R : Type*} [CommSemiring R] (y : σ)
    (p : MvPolynomial σ R) :
    weightInitialForm (varWeight y) p =
      rename Subtype.val (varLeadCoeff y p) * X y ^ p.degreeOf y := by
  classical
  apply (varSplitEquiv R y).injective
  rw [map_mul, map_pow, varSplitEquiv_rename_subtype, varSplitEquiv_X_self,
    ← natDegree_varSplitEquiv, Polynomial.C_mul_X_pow_eq_monomial]
  change varSplitEquiv R y (weightInitialForm (varWeight y) p) =
    Polynomial.monomial (varSplitEquiv R y p).natDegree (varSplitEquiv R y p).leadingCoeff
  ext n α
  rw [varSplitEquiv_coeff_coeff, coeff_weightInitialForm, weightedTotalDegree_varWeight,
    weight_varWeight]
  have hnotin : y ∉ Set.range (Subtype.val : {x : σ // x ≠ y} → σ) := fun ⟨x, hx⟩ ↦ x.property hx
  rw [add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnotin, Finsupp.single_eq_same, zero_add,
    Polynomial.coeff_monomial, natDegree_varSplitEquiv]
  by_cases h1 : n = p.degreeOf y
  · subst h1; simp [Polynomial.leadingCoeff, natDegree_varSplitEquiv, varSplitEquiv_coeff_coeff]
  · simp [h1]

/-- A polynomial of `y`-degree `0` equals its `varWeight y`-initial form. -/
theorem weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero {σ R : Type*} [CommSemiring R]
    {y : σ} {p : MvPolynomial σ R} (hp : p.degreeOf y = 0) :
    weightInitialForm (varWeight y) p = p :=
  MvPolynomial.IsWeightedHomogeneous.weightInitialForm (varWeight y) (n := 0) fun d hd ↦ by
    rw [weight_varWeight]
    exact Nat.eq_zero_of_le_zero (hp ▸ degreeOf_le_iff.1 le_rfl d (mem_support_iff.2 hd))

end VarWeight
end MvPolynomial

namespace Ideal
section GVDDefs
variable {σ : Type u} {R : Type v} [CommSemiring R]

/-- The `w`-weighted initial ideal of `I`, generated by `weightInitialForm w f` for `f ∈ I`. -/
noncomputable def _root_.PaperLib.RingTheory.Groebner.weightInitialIdeal (I : Ideal
  (MvPolynomial σ R)) (w : σ → ℕ) :
    Ideal (MvPolynomial σ R) := Ideal.span (weightInitialForm w '' (I : Set (MvPolynomial σ R)))

private lemma weightInitialForm_mem_weightInitialIdeal {I : Ideal (MvPolynomial σ R)} (w : σ → ℕ)
    {f : MvPolynomial σ R} (hf : f ∈ I) : weightInitialForm w f ∈
      (PaperLib.RingTheory.Groebner.weightInitialIdeal I) w :=
  Ideal.subset_span ⟨f, hf, rfl⟩

private lemma weightInitialIdeal_le_iff {I J : Ideal (MvPolynomial σ R)} {w : σ → ℕ} :
    (PaperLib.RingTheory.Groebner.weightInitialIdeal I) w ≤ J ↔ ∀ f ∈ I,
      weightInitialForm w f ∈ J :=
  Ideal.span_le.trans Set.image_subset_iff

private lemma weightInitialIdeal_span_singleton {R : Type v} [CommRing R] [NoZeroDivisors R]
    (w : σ → ℕ) (f : MvPolynomial σ R) :
    (PaperLib.RingTheory.Groebner.weightInitialIdeal (Ideal.span {f})) w = Ideal.span
      {weightInitialForm w f} := by
  refine le_antisymm (weightInitialIdeal_le_iff.2 fun _ hg ↦ ?_) ((Ideal.span_singleton_le_iff_mem
    _).2 (weightInitialForm_mem_weightInitialIdeal w (Ideal.mem_span_singleton_self f)))
  obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.1 hg
  rw [weightInitialForm_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The one-variable weight-initial ideal `in_y(I)` for weight `1` at `y` and `0` elsewhere. -/
noncomputable def varInitialIdeal (I : Ideal (MvPolynomial σ R)) (y : σ) :
    Ideal (MvPolynomial σ R) := (PaperLib.RingTheory.Groebner.weightInitialIdeal I) (varWeight y)

/-- Definitional unfolding of `Ideal.varInitialIdeal`. -/
theorem varInitialIdeal_def (I : Ideal (MvPolynomial σ R)) (y : σ) :
    I.varInitialIdeal y = (PaperLib.RingTheory.Groebner.weightInitialIdeal I) (varWeight y) := rfl

/-- The elimination ideal `N_{y, I} = ι_y⁻¹(I)` in `{x : σ // x ≠ y}`. -/
noncomputable def gvdElimIdeal (I : Ideal (MvPolynomial σ R)) (y : σ) :
    Ideal (MvPolynomial {x : σ // x ≠ y} R) := I.comap (rename Subtype.val).toRingHom

/-- Definitional unfolding of `Ideal.gvdElimIdeal`. -/
theorem gvdElimIdeal_def (I : Ideal (MvPolynomial σ R)) (y : σ) :
    I.gvdElimIdeal y = I.comap (rename Subtype.val).toRingHom := rfl

@[simp, grind =] theorem mem_gvdElimIdeal_iff {I : Ideal (MvPolynomial σ R)} {y : σ}
    {c : MvPolynomial {x : σ // x ≠ y} R} : c ∈ I.gvdElimIdeal y ↔ rename Subtype.val c ∈ I :=
  Iff.rfl

/-- The leading-coefficient ideal `C_{y, I} = {c ∈ R[σ_y] | ∃ d, ι_y(c) * X y ^ d ∈ in_y(I)}`. -/
noncomputable def gvdCoeffIdeal (I : Ideal (MvPolynomial σ R)) (y : σ) :
    Ideal (MvPolynomial {x : σ // x ≠ y} R) where
  carrier := {c | ∃ d : ℕ, rename Subtype.val c * X y ^ d ∈ I.varInitialIdeal y}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c₁ c₂ ⟨d₁, h₁⟩ ⟨d₂, h₂⟩; refine ⟨max d₁ d₂, ?_⟩; rw [map_add, add_mul]
    have hpow (c : MvPolynomial {x : σ // x ≠ y} R) {d m : ℕ} (h : d ≤ m) :
        rename Subtype.val c * X y ^ m = (rename Subtype.val c * X y ^ d) * X y ^ (m - d) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    rw [hpow c₁ (le_max_left d₁ d₂), hpow c₂ (le_max_right d₁ d₂)]
    exact add_mem (mul_mem_right _ _ h₁) (mul_mem_right _ _ h₂)
  smul_mem' := fun _ _ ⟨d, hc⟩ ↦
    ⟨d, by rw [smul_eq_mul, map_mul, mul_assoc]; exact mul_mem_left _ _ hc⟩

@[simp, grind =] theorem mem_gvdCoeffIdeal_iff {I : Ideal (MvPolynomial σ R)} {y : σ}
    {c : MvPolynomial {x : σ // x ≠ y} R} :
    c ∈ I.gvdCoeffIdeal y ↔ ∃ d : ℕ, rename Subtype.val c * X y ^ d ∈ I.varInitialIdeal y := Iff.rfl

/-- An ideal `I` admits a *geometric vertex decomposition with respect to `y`* if
`in_y(I) = C_{y, I} R[σ] ⊓ (N_{y, I} R[σ] ⊔ span {X y})`. -/
def AdmitsGeometricVertexDecomposition (I : Ideal (MvPolynomial σ R)) (y : σ) : Prop :=
  I.varInitialIdeal y = (I.gvdCoeffIdeal y).map (rename Subtype.val).toRingHom ⊓
    ((I.gvdElimIdeal y).map (rename Subtype.val).toRingHom ⊔ Ideal.span {X y})

/-- Definitional unfolding of `Ideal.AdmitsGeometricVertexDecomposition`. -/
theorem admitsGeometricVertexDecomposition_def (I : Ideal (MvPolynomial σ R)) (y : σ) :
    I.AdmitsGeometricVertexDecomposition y =
      (I.varInitialIdeal y = (I.gvdCoeffIdeal y).map (rename Subtype.val).toRingHom ⊓
        ((I.gvdElimIdeal y).map (rename Subtype.val).toRingHom ⊔ Ideal.span {X y})) := rfl

/-- Characterization of `Ideal.AdmitsGeometricVertexDecomposition`. -/
@[grind =] theorem admitsGeometricVertexDecomposition_iff {I : Ideal (MvPolynomial σ R)} {y : σ} :
    I.AdmitsGeometricVertexDecomposition y ↔
      I.varInitialIdeal y = (I.gvdCoeffIdeal y).map (rename Subtype.val).toRingHom ⊓
        ((I.gvdElimIdeal y).map (rename Subtype.val).toRingHom ⊔ Ideal.span {X y}) := Iff.rfl

/-- A geometric vertex decomposition of `I` with respect to `y` is *degenerate* if
`C_{y, I} = ⊤` or `√C_{y, I} = √N_{y, I}`. -/
def IsDegenerateGVD (I : Ideal (MvPolynomial σ R)) (y : σ) : Prop :=
  I.AdmitsGeometricVertexDecomposition y ∧
    (I.gvdCoeffIdeal y = ⊤ ∨ (I.gvdCoeffIdeal y).radical = (I.gvdElimIdeal y).radical)

/-- Definitional unfolding of `Ideal.IsDegenerateGVD`. -/
theorem isDegenerateGVD_def (I : Ideal (MvPolynomial σ R)) (y : σ) :
    I.IsDegenerateGVD y = (I.AdmitsGeometricVertexDecomposition y ∧
      (I.gvdCoeffIdeal y = ⊤ ∨ (I.gvdCoeffIdeal y).radical = (I.gvdElimIdeal y).radical)) := rfl

/-- Characterization of `Ideal.IsDegenerateGVD`. -/
@[grind =] theorem isDegenerateGVD_iff {I : Ideal (MvPolynomial σ R)} {y : σ} :
    I.IsDegenerateGVD y ↔ I.AdmitsGeometricVertexDecomposition y ∧
      (I.gvdCoeffIdeal y = ⊤ ∨ (I.gvdCoeffIdeal y).radical = (I.gvdElimIdeal y).radical) :=
  Iff.rfl

/-- Over any commutative semiring, `N_{y, I} ≤ C_{y, I}`. -/
theorem gvdElimIdeal_le_gvdCoeffIdeal (I : Ideal (MvPolynomial σ R)) (y : σ) :
    I.gvdElimIdeal y ≤ I.gvdCoeffIdeal y := by
  intro c hc; refine mem_gvdCoeffIdeal_iff.2 ⟨0, ?_⟩
  rw [pow_zero, mul_one, ← weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero
    (degreeOf_rename_subtype y c)]
  exact Ideal.weightInitialForm_mem_weightInitialIdeal _ hc

private lemma exists_rename_subtype_eq_of_degreeOf_zero
    {y : σ} {p : MvPolynomial σ R} (hp : p.degreeOf y = 0) :
    ∃ q : MvPolynomial {x : σ // x ≠ y} R, rename Subtype.val q = p := by
  classical
  refine exists_rename_eq_of_vars_subset_range p Subtype.val Subtype.val_injective fun i hi ↦ ?_
  by_contra hnot
  have hiy : i = y := by by_contra hne; exact hnot ⟨⟨i, hne⟩, rfl⟩
  subst hiy; have hpos : 0 < p.degreeOf i := (mem_vars_iff_degreeOf_ne_zero.1 hi).pos; omega

/-- Over any commutative semiring, contracting `in_y(I)` to `R[σ_y]` recovers `N_{y, I}`. -/
@[simp] theorem comap_rename_varInitialIdeal (I : Ideal (MvPolynomial σ R)) (y : σ) :
    (I.varInitialIdeal y).comap (rename Subtype.val).toRingHom = I.gvdElimIdeal y := by
  refine le_antisymm ?_ (fun c hc ↦ ?_)
  · let ev0 : MvPolynomial σ R →ₐ[R] MvPolynomial {x : σ // x ≠ y} R :=
      killCompl Subtype.val_injective
    have hmap : I.varInitialIdeal y ≤ (I.gvdElimIdeal y).comap ev0.toRingHom := by
      rw [varInitialIdeal_def, Ideal.weightInitialIdeal_le_iff]; intro f hf
      rw [Ideal.mem_comap, mem_gvdElimIdeal_iff]
      by_cases hdeg : f.degreeOf y = 0
      · rw [weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero hdeg]
        obtain ⟨q, rfl⟩ := exists_rename_subtype_eq_of_degreeOf_zero hdeg
        simpa [ev0, killCompl_rename_app] using hf
      · rw [weightInitialForm_varWeight_eq, map_mul, map_pow]
        have hX0 : ev0 (X y) = 0 := by
          rw [show ev0 = killCompl Subtype.val_injective from rfl, killCompl, aeval_X,
            dite_eq_right]
          rintro ⟨⟨x, hx⟩, hxy⟩; exact hx hxy
        change rename Subtype.val (ev0 (rename Subtype.val (varLeadCoeff y f)) *
          (ev0 (X y)) ^ f.degreeOf y) ∈ I
        rw [hX0, zero_pow hdeg, mul_zero, map_zero]; exact zero_mem I
    intro c hc; simpa [ev0, killCompl_rename_app] using Ideal.mem_comap.1 (hmap hc)
  · change rename Subtype.val c ∈ I.varInitialIdeal y
    rw [← weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero (degreeOf_rename_subtype y c)]
    exact Ideal.weightInitialForm_mem_weightInitialIdeal _ hc

private noncomputable def evalOneAt (y : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial {x : σ // x ≠ y} R :=
  aeval fun x : σ ↦ @dite _ (x = y) (Classical.propDecidable _) (fun _ ↦ 1) (fun h ↦ X ⟨x, h⟩)

private lemma evalOneAt_X_self (y : σ) : evalOneAt (R := R) y (X y) = 1 := by simp [evalOneAt]

private lemma evalOneAt_rename_subtype (y : σ) (c : MvPolynomial {x : σ // x ≠ y} R) :
    evalOneAt y (rename Subtype.val c) = c :=
  DFunLike.congr_fun (by ext x; simp [evalOneAt, x.property] :
    (evalOneAt (R := R) y).comp (rename (R := R) Subtype.val) = AlgHom.id R _) c

private lemma evalOneAt_weightInitialForm (y : σ) (g : MvPolynomial σ R) :
    evalOneAt y (weightInitialForm (varWeight y) g) = varLeadCoeff y g := by
  rw [weightInitialForm_varWeight_eq, map_mul, map_pow, evalOneAt_rename_subtype,
    evalOneAt_X_self, one_pow, mul_one]

private lemma varLeadCoeff_eq_of_weightInitialForm_eq
    {y : σ} {g : MvPolynomial σ R} {q : MvPolynomial {x : σ // x ≠ y} R} {d : ℕ} (hq : q ≠ 0)
    (heq : weightInitialForm (varWeight y) g = rename Subtype.val q * X y ^ d) :
    q = varLeadCoeff y g ∧ d = g.degreeOf y := by
  have hpol : Polynomial.monomial (g.degreeOf y) (varLeadCoeff y g) = Polynomial.monomial d q := by
    have h1 := congrArg (varSplitEquiv R y) ((weightInitialForm_varWeight_eq y g).symm.trans heq)
    simpa [varSplitEquiv_rename_subtype, varSplitEquiv_X_self, natDegree_varSplitEquiv,
      Polynomial.C_mul_X_pow_eq_monomial] using h1
  have hne : varLeadCoeff y g ≠ 0 := fun hz ↦ by
    simp only [hz, Polynomial.monomial_zero_right] at hpol
    exact hq ((Polynomial.monomial_eq_zero_iff q d).1 hpol.symm)
  rcases (Polynomial.monomial_eq_monomial_iff (R := MvPolynomial {x : σ // x ≠ y} R)).1 hpol with
    ⟨rfl, rfl⟩ | ⟨h0, _⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h0 hne

/-- A geometric vertex decomposition with `C_{y, I} = ⊤` is degenerate. -/
theorem isDegenerateGVD_of_gvdCoeffIdeal_eq_top {I : Ideal (MvPolynomial σ R)} {y : σ}
    (hgvd : I.AdmitsGeometricVertexDecomposition y) (hC : I.gvdCoeffIdeal y = ⊤) :
    I.IsDegenerateGVD y := ⟨hgvd, Or.inl hC⟩

/-- A geometric vertex decomposition with `C_{y, I} = N_{y, I}` is degenerate. -/
theorem isDegenerateGVD_of_gvdCoeffIdeal_eq_gvdElimIdeal {I : Ideal (MvPolynomial σ R)} {y : σ}
    (hgvd : I.AdmitsGeometricVertexDecomposition y) (hCN : I.gvdCoeffIdeal y = I.gvdElimIdeal y) :
    I.IsDegenerateGVD y := ⟨hgvd, Or.inr (congrArg Ideal.radical hCN)⟩

end GVDDefs

section GroebnerFormulas

variable {σ : Type u} {R : Type v} [CommRing R]

private lemma _root_.MonomialOrder.IsGroebnerBasis.weightInitialIdeal_eq_span
    {m : MonomialOrder σ} {w : σ → ℕ} {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (hG : (m.weightRefinement w).IsGroebnerBasis G I) :
    (PaperLib.RingTheory.Groebner.weightInitialIdeal I) w = Ideal.span (weightInitialForm w '' G) :=
      by
  classical
  let m' := m.weightRefinement w
  refine le_antisymm (Ideal.weightInitialIdeal_le_iff.2 fun f hf ↦ ?_)
    (Ideal.span_mono (Set.image_mono hG.subset))
  by_cases hf0 : f = 0; · simp [hf0]
  obtain ⟨q, hq, hdeg⟩ := (hG.isRemainder_zero_iff_mem.2 hf).exists_linearCombination
  rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hq
  have hcomp := congrArg (weightedHomogeneousComponent w (f.weightedTotalDegree w)) hq
  rw [← weightInitialForm_def, map_sum] at hcomp; rw [hcomp]
  refine Submodule.sum_mem _ fun b _ ↦ ?_; rw [smul_eq_mul]
  by_cases hqb : q b = 0; · simp [hqb]
  by_cases hb0 : (b : MvPolynomial σ R) = 0; · simp [hb0]
  have hle : m'.degree (b : MvPolynomial σ R) + m'.degree (q b) ≼[m'] m'.degree f := by
    simpa [map_add] using (m'.toWithBotSyn_withBotDegree_add_le_iff hb0 hqb hf0).1 (hdeg b)
  have hw := m.weight_le_of_weightRefinement_le w hle
  rw [map_add, m.weight_degree_weightRefinement, m.weight_degree_weightRefinement,
    m.weight_degree_weightRefinement] at hw
  rcases lt_or_eq_of_le hw with hlt | heq
  · rw [weightedHomogeneousComponent_eq_zero' _ _ fun d hd ↦ ne_of_lt <|
      (Finset.le_sup (f := fun s ↦ Finsupp.weight w s) hd).trans_lt <|
        (weightedTotalDegree_mul_le w (q b) b).trans_lt (by omega)]
    exact zero_mem _
  · rw [← heq, add_comm, weightedHomogeneousComponent_weightedTotalDegree_add,
      ← weightInitialForm_def, ← weightInitialForm_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨b.val, b.property, rfl⟩)

/-- If `G` is a Gröbner basis of `I` for the `y`-weight refinement of a monomial order `m`,
then `C_{y, I}` is generated by the top-`y`-degree coefficients `varLeadCoeff y g` of nonzero
elements `g ∈ G`. -/
theorem gvdCoeffIdeal_eq_span_of_isGroebnerBasis {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} (y : σ)
    (hG : (m.weightRefinement (varWeight y)).IsGroebnerBasis G I) :
    I.gvdCoeffIdeal y = Ideal.span (varLeadCoeff y '' (G \ {0})) := by
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  · intro c hc
    obtain ⟨d, hd⟩ := mem_gvdCoeffIdeal_iff.1 hc
    rw [varInitialIdeal_def, hG.weightInitialIdeal_eq_span] at hd
    have hmap := Ideal.mem_map_of_mem (evalOneAt (R := R) y).toRingHom hd
    rw [Ideal.map_span, ← Set.image_comp] at hmap
    have heq : c = (evalOneAt (R := R) y).toRingHom (rename Subtype.val c * X y ^ d) := by
      simp [evalOneAt_rename_subtype, evalOneAt_X_self]
    rw [← heq] at hmap
    have himg :
        (fun x ↦ (evalOneAt (R := R) y).toRingHom (weightInitialForm (varWeight y) x)) '' G ⊆
          insert 0 (varLeadCoeff y '' (G \ {0})) := by
      rintro _ ⟨g, hg, rfl⟩
      by_cases hg0 : g = 0
      · subst hg0; simp
      · exact Or.inr ⟨g, ⟨hg, hg0⟩, (evalOneAt_weightInitialForm y g).symm⟩
    have hle := Ideal.span_mono himg hmap
    rwa [Ideal.span_insert_zero] at hle
  · rintro _ ⟨g, ⟨hg, _⟩, rfl⟩
    exact mem_gvdCoeffIdeal_iff.2 ⟨g.degreeOf y, (weightInitialForm_varWeight_eq y g) ▸
      Ideal.weightInitialForm_mem_weightInitialIdeal _ (hG.subset hg)⟩

/-- If `G` is a Gröbner basis of `I` for the `y`-weight refinement of a monomial order `m`,
then `N_{y, I}` is generated by `varLeadCoeff y g` for nonzero `g ∈ G` of `y`-degree `0`. -/
theorem gvdElimIdeal_eq_span_of_isGroebnerBasis {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} (y : σ)
    (hG : (m.weightRefinement (varWeight y)).IsGroebnerBasis G I) :
    I.gvdElimIdeal y =
      Ideal.span (varLeadCoeff y '' {g ∈ G | g ≠ 0 ∧ g.degreeOf y = 0}) := by
  refine le_antisymm ?_ (Ideal.span_le.2 ?_)
  · intro c hc
    rw [← comap_rename_varInitialIdeal, Ideal.mem_comap, varInitialIdeal_def,
      hG.weightInitialIdeal_eq_span] at hc
    let ev0 : MvPolynomial σ R →ₐ[R] MvPolynomial {x : σ // x ≠ y} R :=
      killCompl Subtype.val_injective
    have hmap := Ideal.mem_map_of_mem ev0.toRingHom hc
    rw [Ideal.map_span, ← Set.image_comp] at hmap
    have heq : c = ev0.toRingHom ((rename Subtype.val).toRingHom c) := by
      simp [ev0, killCompl_rename_app]
    rw [← heq] at hmap
    have hX0 : ev0 (X y) = 0 := by
      rw [show ev0 = killCompl Subtype.val_injective from rfl, killCompl, aeval_X, dite_eq_right]
      rintro ⟨⟨x, hx⟩, hxy⟩; exact hx hxy
    have himg : (fun x ↦ ev0.toRingHom (weightInitialForm (varWeight y) x)) '' G ⊆
        insert 0 (varLeadCoeff y '' {g ∈ G | g ≠ 0 ∧ g.degreeOf y = 0}) := by
      rintro _ ⟨g, hg, rfl⟩
      by_cases hg0 : g = 0
      · subst hg0; simp
      · by_cases hdeg : g.degreeOf y = 0
        · exact Or.inr ⟨g, ⟨hg, hg0, hdeg⟩, by
            simp [ev0, weightInitialForm_varWeight_eq, hdeg, killCompl_rename_app]⟩
        · exact Or.inl <| by simp [ev0, weightInitialForm_varWeight_eq, hX0, zero_pow hdeg]
    have hle := Ideal.span_mono himg hmap
    rwa [Ideal.span_insert_zero] at hle
  · rintro _ ⟨g, ⟨hg, _, hdeg⟩, rfl⟩
    rw [SetLike.mem_coe, mem_gvdElimIdeal_iff]
    have hren : rename Subtype.val (varLeadCoeff y g) = g := by
      calc rename Subtype.val (varLeadCoeff y g)
          = rename Subtype.val (varLeadCoeff y g) * X y ^ g.degreeOf y := by simp [hdeg]
        _ = weightInitialForm (varWeight y) g := (weightInitialForm_varWeight_eq y g).symm
        _ = g := weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero hdeg
    rw [hren]; exact hG.subset hg

/-- Given an explicit decomposition `in_y(g) = ι_y(q_g) * X_y^{d_g}` (`q_g ≠ 0`) for every nonzero
member `g` of a `varWeight y`-refined Gröbner basis `G` of `I`, `C_{y, I}` is generated by
`{q_g : g ∈ G \ {0}}`. -/
theorem gvdCoeffIdeal_eq_span_of_topTerm {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} (y : σ)
    (hG : (m.weightRefinement (varWeight y)).IsGroebnerBasis G I)
    (q : MvPolynomial σ R → MvPolynomial {x : σ // x ≠ y} R) (d : MvPolynomial σ R → ℕ)
    (hq0 : ∀ g ∈ G, g ≠ 0 → q g ≠ 0)
    (hterm : ∀ g ∈ G, g ≠ 0 →
      weightInitialForm (varWeight y) g = rename Subtype.val (q g) * X y ^ d g) :
    I.gvdCoeffIdeal y = Ideal.span (q '' (G \ {0})) := by
  rw [gvdCoeffIdeal_eq_span_of_isGroebnerBasis y hG]; congr 1; ext c; constructor
  · rintro ⟨g, ⟨hg, hg0⟩, rfl⟩
    exact ⟨g, ⟨hg, hg0⟩, (varLeadCoeff_eq_of_weightInitialForm_eq (hq0 g hg hg0)
      (hterm g hg hg0)).1⟩
  · rintro ⟨g, ⟨hg, hg0⟩, rfl⟩
    exact ⟨g, ⟨hg, hg0⟩, (varLeadCoeff_eq_of_weightInitialForm_eq (hq0 g hg hg0)
      (hterm g hg hg0)).1.symm⟩

/-- Given an explicit decomposition `in_y(g) = ι_y(q_g) * X_y^{d_g}` (`q_g ≠ 0`) for every nonzero
member `g` of a `varWeight y`-refined Gröbner basis `G` of `I`, `N_{y, I}` is generated by
`{q_g : g ∈ G \ {0}, d_g = 0}`. -/
theorem gvdElimIdeal_eq_span_of_topTerm {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} (y : σ)
    (hG : (m.weightRefinement (varWeight y)).IsGroebnerBasis G I)
    (q : MvPolynomial σ R → MvPolynomial {x : σ // x ≠ y} R) (d : MvPolynomial σ R → ℕ)
    (hq0 : ∀ g ∈ G, g ≠ 0 → q g ≠ 0)
    (hterm : ∀ g ∈ G, g ≠ 0 →
      weightInitialForm (varWeight y) g = rename Subtype.val (q g) * X y ^ d g) :
    I.gvdElimIdeal y = Ideal.span (q '' {g ∈ G | g ≠ 0 ∧ d g = 0}) := by
  rw [gvdElimIdeal_eq_span_of_isGroebnerBasis y hG]; congr 1; ext c; constructor
  · rintro ⟨g, ⟨hg, hg0, hdeg⟩, rfl⟩
    obtain ⟨hqg, hdg⟩ := varLeadCoeff_eq_of_weightInitialForm_eq (hq0 g hg hg0) (hterm g hg hg0)
    exact ⟨g, ⟨hg, hg0, hdg.trans hdeg⟩, hqg⟩
  · rintro ⟨g, ⟨hg, hg0, hd0⟩, rfl⟩
    obtain ⟨hqg, hdg⟩ := varLeadCoeff_eq_of_weightInitialForm_eq (hq0 g hg hg0) (hterm g hg hg0)
    exact ⟨g, ⟨hg, hg0, hdg ▸ hd0⟩, hqg.symm⟩

end GroebnerFormulas

/-! ### 3. Recursive and compatible geometric vertex decomposability -/

section RecursiveGVD

private lemma natCard_subtype_ne_lt {σ : Type u} [Finite σ] (y : σ) :
    Nat.card {x : σ // x ≠ y} < Nat.card σ := by
  let _ := Fintype.ofFinite σ
  classical
  have heq : Nat.card σ = Nat.card (Option {x : σ // x ≠ y}) :=
    Nat.card_congr (optionNeEquiv y).symm
  rw [heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  omega

private lemma height_eq_card_sub_of_quotientEquiv {σ : Type u} {τ : Type u} [Finite σ] [Finite τ]
    {K : Type v} [Field K] {I : Ideal (MvPolynomial σ K)} (hI : I.IsPrime)
    (e : MvPolynomial σ K ⧸ I ≃+* MvPolynomial τ K) :
    I.height = (Nat.card σ - Nat.card τ : ℕ) := by
  have : I.IsPrime := hI
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K I
  rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add] at hsum
  cases hht : I.height with
  | top =>
    exfalso
    have hcoe : ((⊤ : ℕ∞) + (Nat.card τ : ℕ∞) : WithBot ℕ∞) = (Nat.card σ : WithBot ℕ∞) := by
      simpa [hht] using hsum
    have heq := WithBot.coe_injective hcoe
    simp at heq
  | coe k =>
    have hcoe : ((k : ℕ∞) + (Nat.card τ : ℕ∞) : WithBot ℕ∞) = (Nat.card σ : WithBot ℕ∞) := by
      simpa [hht] using hsum
    have hk : k + Nat.card τ = Nat.card σ := Nat.cast_injective <| by
      simpa [Nat.cast_add] using WithBot.coe_injective hcoe
    simp [show k = Nat.card σ - Nat.card τ by omega]

private lemma height_span_X_image {σ : Type u} [Finite σ] {K : Type v} [Field K] (S : Set σ) :
    (Ideal.span (X '' S : Set (MvPolynomial σ K))).height =
      (Nat.card σ - Nat.card {i : σ // i ∉ S} : ℕ) := by
  classical
  let τ := {i : σ // i ∉ S}
  let φ : MvPolynomial σ K →+* MvPolynomial τ K :=
    (killCompl (R := K) (f := (Subtype.val : τ → σ)) Subtype.val_injective).toRingHom
  have hsurj : Function.Surjective φ := fun q ↦
    ⟨rename Subtype.val q, killCompl_rename_app Subtype.val_injective q⟩
  have hker : RingHom.ker φ = Ideal.span (X '' S) := by
    refine le_antisymm ?_ (Ideal.span_le.2 ?_)
    · intro p hp
      have hcomp1 : aeval (fun x : σ ↦ if x ∈ Sᶜ then X (R := K) x else 0) =
          (rename (R := K) (Subtype.val : τ → σ)).comp (killCompl Subtype.val_injective) := by
        ext x
        by_cases hx : x ∈ Sᶜ
        · rw [aeval_X, ite_eq_left hx, AlgHom.coe_comp, Function.comp_apply,
            show (X x : MvPolynomial σ K) = rename Subtype.val (X (⟨x, hx⟩ : τ)) by simp,
            killCompl_rename_app]
        · have hnotin : x ∉ Set.range (Subtype.val : τ → σ) := by
            rintro ⟨⟨_, hz⟩, rfl⟩; exact hx hz
          rw [aeval_X, ite_eq_right hx, AlgHom.coe_comp, Function.comp_apply, killCompl, aeval_X,
            dite_eq_right hnotin, map_zero]
      rw [span_X_image_eq_ker_aeval_ite_mem (R := K) S, RingHom.mem_ker, hcomp1]
      simpa [φ] using congrArg (rename (R := K) (Subtype.val : τ → σ)) (RingHom.mem_ker.1 hp)
    · rintro _ ⟨s, hs, rfl⟩
      have hnotin : s ∉ Set.range (Subtype.val : τ → σ) := by
        rintro ⟨⟨_, hz⟩, rfl⟩; exact hz hs
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl, aeval_X,
        dite_eq_right hnotin]
  exact height_eq_card_sub_of_quotientEquiv (MvPolynomial.span_X_image_isPrime S)
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj))

private lemma isHeightUnmixed_span_X_image {σ : Type u} [Finite σ] {K : Type v} [Field K]
    (S : Set σ) :
    ∃ k : ℕ, (Ideal.span (X '' S : Set (MvPolynomial σ K))).IsHeightUnmixed k :=
  let _ := MvPolynomial.span_X_image_isPrime (R := K) S
  ⟨_, Ideal.isHeightUnmixed_of_isPrime _ (height_span_X_image S)⟩

private lemma eq_bot_or_top_of_isEmpty {σ : Type u} [IsEmpty σ] {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) : I = ⊥ ∨ I = ⊤ := by
  let e : MvPolynomial σ K ≃+* K := isEmptyRingEquiv K σ
  have hcm := I.comap_map_of_bijective e.toRingHom e.bijective
  rcases Ideal.eq_bot_or_top (I.map e.toRingHom) with h | h
  · exact Or.inl <| by rw [← hcm, h, Ideal.comap_bot_of_injective e.toRingHom e.injective]
  · exact Or.inr <| by rw [← hcm, h, Ideal.comap_top]

/-- An ideal `I ⊆ K[x_σ]` is *geometrically vertex decomposable* if it is height-unmixed (or `⊤`)
and either `I = ⊤`, `I = ⟨x_s : s ∈ S⟩` for some `S ⊆ σ`, or there exists `y : σ` such that `I`
admits a geometric vertex decomposition with respect to `y` and both `C_{y, I}` and `N_{y, I}`
are geometrically vertex decomposable in `K[x_{σ_y}]`. -/
def IsGeometricallyVertexDecomposable {σ : Type u} [Finite σ] {K : Type v} [Field K]
    (I : Ideal (MvPolynomial σ K)) : Prop :=
  (∃ k : ℕ, I.IsHeightUnmixed k) ∧
    (I = ⊤ ∨ (∃ S : Set σ, I = Ideal.span (X '' S)) ∨
      ∃ y : σ, I.AdmitsGeometricVertexDecomposition y ∧
        (I.gvdCoeffIdeal y).IsGeometricallyVertexDecomposable ∧
        (I.gvdElimIdeal y).IsGeometricallyVertexDecomposable)
termination_by Nat.card σ
decreasing_by all_goals exact natCard_subtype_ne_lt y

/-- Unfolding characterization of `Ideal.IsGeometricallyVertexDecomposable`. -/
theorem isGeometricallyVertexDecomposable_iff {σ : Type u} [Finite σ] {K : Type v} [Field K]
    {I : Ideal (MvPolynomial σ K)} :
    I.IsGeometricallyVertexDecomposable ↔
      (∃ k : ℕ, I.IsHeightUnmixed k) ∧
        (I = ⊤ ∨ (∃ S : Set σ, I = Ideal.span (X '' S)) ∨
          ∃ y : σ, I.AdmitsGeometricVertexDecomposition y ∧
            (I.gvdCoeffIdeal y).IsGeometricallyVertexDecomposable ∧
            (I.gvdElimIdeal y).IsGeometricallyVertexDecomposable) := by
  rw [IsGeometricallyVertexDecomposable]

/-- Every geometrically vertex decomposable ideal is height-unmixed (vacuously at `⊤`). -/
theorem IsGeometricallyVertexDecomposable.isHeightUnmixed {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {I : Ideal (MvPolynomial σ K)}
    (h : I.IsGeometricallyVertexDecomposable) : ∃ k : ℕ, I.IsHeightUnmixed k :=
  (isGeometricallyVertexDecomposable_iff.1 h).1

/-- Every geometrically vertex decomposable ideal is unmixed. -/
theorem IsGeometricallyVertexDecomposable.isUnmixed {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {I : Ideal (MvPolynomial σ K)}
    (h : I.IsGeometricallyVertexDecomposable) : I.IsUnmixed :=
  let ⟨_, hk⟩ := h.isHeightUnmixed; hk.isUnmixed

/-- The unit ideal `⊤` is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_top {σ : Type u} [Finite σ] {K : Type v} [Field K] :
    (⊤ : Ideal (MvPolynomial σ K)).IsGeometricallyVertexDecomposable :=
  isGeometricallyVertexDecomposable_iff.2 ⟨⟨0, Ideal.isHeightUnmixed_top 0⟩, Or.inl rfl⟩

/-- Every ideal generated by indeterminates is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_span_X_image {σ : Type u} [Finite σ]
    {K : Type v} [Field K] (S : Set σ) :
    (Ideal.span (X '' S : Set (MvPolynomial σ K))).IsGeometricallyVertexDecomposable :=
  isGeometricallyVertexDecomposable_iff.2 ⟨isHeightUnmixed_span_X_image S, Or.inr (Or.inl ⟨S, rfl⟩)⟩

/-- The zero ideal `⊥` is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_bot {σ : Type u} [Finite σ] {K : Type v} [Field K] :
    (⊥ : Ideal (MvPolynomial σ K)).IsGeometricallyVertexDecomposable := by
  simpa using isGeometricallyVertexDecomposable_span_X_image (σ := σ) (K := K) ∅

/-- Over an empty variable set, every ideal of `K[x_∅]` is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_of_isEmpty {σ : Type u} [Finite σ] [IsEmpty σ]
    {K : Type v} [Field K] (I : Ideal (MvPolynomial σ K)) :
    I.IsGeometricallyVertexDecomposable :=
  (eq_bot_or_top_of_isEmpty I).elim (fun h ↦ h ▸ isGeometricallyVertexDecomposable_bot)
    fun h ↦ h ▸ isGeometricallyVertexDecomposable_top

/-- For a monomial order `m` on `σ →₀ ℕ`, an ideal `I ⊆ K[x_σ]` is *`m`-compatibly
geometrically vertex decomposable* if it is height-unmixed (or `⊤`) and, when `σ` is nonempty,
either `I = ⊤`, `I = ⟨x_s : s ∈ S⟩` for some `S ⊆ σ`, or else at `y = m.maxVar` the ideal `I`
admits a geometric vertex decomposition with respect to `y` and both `C_{y, I}` and `N_{y, I}` are
`m|_{σ_y}`-compatibly geometrically vertex decomposable in `K[x_{σ_y}]`. -/
def IsCompatiblyGeometricallyVertexDecomposable {σ : Type u} [Finite σ] {K : Type v} [Field K]
    (m : MonomialOrder.{u, w} σ) (I : Ideal (MvPolynomial σ K)) : Prop :=
  (∃ k : ℕ, I.IsHeightUnmixed k) ∧
    ∀ _hσ : Nonempty σ,
      I = ⊤ ∨ (∃ S : Set σ, I = Ideal.span (X '' S)) ∨
        let y := m.maxVar
        I.AdmitsGeometricVertexDecomposition y ∧
          (I.gvdCoeffIdeal y).IsCompatiblyGeometricallyVertexDecomposable
            (m.comap Subtype.val Subtype.val_injective) ∧
          (I.gvdElimIdeal y).IsCompatiblyGeometricallyVertexDecomposable
            (m.comap Subtype.val Subtype.val_injective)
termination_by Nat.card σ
decreasing_by all_goals exact natCard_subtype_ne_lt m.maxVar

/-- Unfolding characterization of `Ideal.IsCompatiblyGeometricallyVertexDecomposable`. -/
theorem isCompatiblyGeometricallyVertexDecomposable_iff {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)} :
    I.IsCompatiblyGeometricallyVertexDecomposable m ↔
      (∃ k : ℕ, I.IsHeightUnmixed k) ∧
        ∀ _hσ : Nonempty σ,
          I = ⊤ ∨ (∃ S : Set σ, I = Ideal.span (X '' S)) ∨
            let y := m.maxVar
            I.AdmitsGeometricVertexDecomposition y ∧
              (I.gvdCoeffIdeal y).IsCompatiblyGeometricallyVertexDecomposable
                (m.comap Subtype.val Subtype.val_injective) ∧
              (I.gvdElimIdeal y).IsCompatiblyGeometricallyVertexDecomposable
                (m.comap Subtype.val Subtype.val_injective) := by
  rw [IsCompatiblyGeometricallyVertexDecomposable]

/-- Every `m`-compatibly geometrically vertex decomposable ideal is height-unmixed. -/
theorem IsCompatiblyGeometricallyVertexDecomposable.isHeightUnmixed {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)}
    (h : I.IsCompatiblyGeometricallyVertexDecomposable m) : ∃ k : ℕ, I.IsHeightUnmixed k :=
  (isCompatiblyGeometricallyVertexDecomposable_iff.1 h).1

/-- Every `m`-compatibly geometrically vertex decomposable ideal is unmixed. -/
theorem IsCompatiblyGeometricallyVertexDecomposable.isUnmixed {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)}
    (h : I.IsCompatiblyGeometricallyVertexDecomposable m) : I.IsUnmixed :=
  let ⟨_, hk⟩ := h.isHeightUnmixed; hk.isUnmixed

/-- Over an empty variable set, every ideal is `m`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_of_isEmpty {σ : Type u} [Finite σ] [IsEmpty σ]
    {K : Type v} [Field K] (m : MonomialOrder.{u, w} σ) (I : Ideal (MvPolynomial σ K)) :
    I.IsCompatiblyGeometricallyVertexDecomposable m :=
  isCompatiblyGeometricallyVertexDecomposable_iff.2
    ⟨(eq_bot_or_top_of_isEmpty I).elim
      (fun h ↦ by simpa [h] using isHeightUnmixed_span_X_image (σ := σ) (K := K) ∅)
      (fun h ↦ ⟨0, h ▸ Ideal.isHeightUnmixed_top 0⟩),
      fun h ↦ absurd h (not_nonempty_iff.mpr inferInstance)⟩

/-- The unit ideal `⊤` is `m`-compatibly geometrically vertex decomposable for every `m`. -/
theorem isCompatiblyGeometricallyVertexDecomposable_top {σ : Type u} [Finite σ]
    {K : Type v} [Field K] (m : MonomialOrder.{u, w} σ) :
    (⊤ : Ideal (MvPolynomial σ K)).IsCompatiblyGeometricallyVertexDecomposable m :=
  isCompatiblyGeometricallyVertexDecomposable_iff.2
    ⟨⟨0, Ideal.isHeightUnmixed_top 0⟩, fun _ ↦ Or.inl rfl⟩

/-- Every indeterminate-generated ideal is `m`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_span_X_image {σ : Type u} [Finite σ]
    {K : Type v} [Field K] (m : MonomialOrder.{u, w} σ) (S : Set σ) :
    (Ideal.span (X '' S : Set (MvPolynomial σ K))).IsCompatiblyGeometricallyVertexDecomposable m :=
  isCompatiblyGeometricallyVertexDecomposable_iff.2
    ⟨isHeightUnmixed_span_X_image S, fun _ ↦ Or.inr (Or.inl ⟨S, rfl⟩)⟩

/-- The zero ideal `⊥` is `m`-compatibly geometrically vertex decomposable for every `m`. -/
theorem isCompatiblyGeometricallyVertexDecomposable_bot {σ : Type u} [Finite σ]
    {K : Type v} [Field K] (m : MonomialOrder.{u, w} σ) :
    (⊥ : Ideal (MvPolynomial σ K)).IsCompatiblyGeometricallyVertexDecomposable m := by
  simpa using isCompatiblyGeometricallyVertexDecomposable_span_X_image m (K := K) ∅

/-- Every `m`-compatibly geometrically vertex decomposable ideal is geometrically vertex
decomposable. -/
theorem IsCompatiblyGeometricallyVertexDecomposable.isGeometricallyVertexDecomposable
    {σ : Type u} [Finite σ] {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ}
    {I : Ideal (MvPolynomial σ K)} (h : I.IsCompatiblyGeometricallyVertexDecomposable m) :
    I.IsGeometricallyVertexDecomposable := by
  rcases isEmpty_or_nonempty σ with hE | hN
  · exact isGeometricallyVertexDecomposable_of_isEmpty I
  · obtain ⟨hunmix, hstep⟩ := isCompatiblyGeometricallyVertexDecomposable_iff.1 h
    rw [isGeometricallyVertexDecomposable_iff]
    refine ⟨hunmix, ?_⟩
    rcases hstep hN with rfl | ⟨S, rfl⟩ | ⟨hgvd, hC, hN'⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨S, rfl⟩)
    · exact Or.inr (Or.inr ⟨m.maxVar, hgvd,
        hC.isGeometricallyVertexDecomposable, hN'.isGeometricallyVertexDecomposable⟩)
termination_by Nat.card σ
decreasing_by all_goals exact natCard_subtype_ne_lt m.maxVar

end RecursiveGVD

/-! ### 4. Compatible geometric vertex decomposability from indeterminate initial ideals -/

section LexIndeterminateGVD

private lemma existsUnique_mem_reduced_of_initialIdeal_eq_span_X {σ : Type u}
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)}
    {S : Set σ} {G : Set (MvPolynomial σ K)} (hG : m.IsReducedGroebnerBasis G I)
    (hinit : m.initialIdeal I = Ideal.span (X '' S : Set (MvPolynomial σ K))) :
    (∀ g ∈ G, ∃ s ∈ S, m.degree g = Finsupp.single s 1) ∧
    (∀ s ∈ S, ∃! g ∈ G, m.degree g = Finsupp.single s 1) := by
  classical
  have hinit_ne_top : m.initialIdeal I ≠ ⊤ :=
    hinit ▸ (MvPolynomial.span_X_image_isPrime (R := K) S).ne_top
  have hdeg_s : ∀ s ∈ S, ∃! g ∈ G, m.degree g = Finsupp.single s 1 := by
    intro s hs
    have hXs : X s ∈ Ideal.span (m.leadingTerm '' G) := by
      rw [← hG.isGroebnerBasis.span_leadingTerm_image, ← m.initialIdeal_def, hinit]
      exact Ideal.subset_span ⟨s, hs, rfl⟩
    have hsupp : Finsupp.single s 1 ∈ (X s : MvPolynomial σ K).support := by
      rw [X, support_monomial]; simp
    obtain ⟨g, hg, hg0, hgle⟩ := MonomialOrder.exists_degree_le_of_mem_span_leadingTerm hXs hsupp
    have hg_ne0 : m.degree g ≠ 0 := fun h0 ↦ hinit_ne_top <| (Ideal.eq_top_iff_one _).2 <| by
      have hlt : m.leadingTerm g = 1 := by
        rw [MonomialOrder.leadingTerm, h0, (hG.monic g hg).leadingCoeff_eq_one, monomial_zero', C_1]
      exact hlt ▸ MonomialOrder.leadingTerm_mem_initialIdeal (hG.isGroebnerBasis.subset hg)
    have hg_eq : m.degree g = Finsupp.single s 1 := by
      ext i
      by_cases his : i = s
      · subst his
        have hle1 : (m.degree g) i ≤ 1 := by simpa using hgle i
        have hpos : (m.degree g) i ≠ 0 := fun h0 ↦ hg_ne0 <| by
          ext j; by_cases hji : j = i
          · exact hji ▸ h0
          · exact Nat.eq_zero_of_le_zero (by simpa [hji] using hgle j)
        simp only [Finsupp.single_eq_same]; omega
      · simp [his, Nat.eq_zero_of_le_zero (by simpa [his] using hgle i)]
    exact ⟨g, ⟨hg, hg_eq⟩, fun g' ⟨hg', hg'_eq⟩ ↦
      hG.eq_of_degree_le hg hg' (hg'_eq.trans hg_eq.symm).le⟩
  refine ⟨fun g hg ↦ ?_, hdeg_s⟩
  have hlt : m.leadingTerm g ∈ Ideal.span (X '' S : Set (MvPolynomial σ K)) :=
    hinit ▸ MonomialOrder.leadingTerm_mem_initialIdeal (hG.isGroebnerBasis.subset hg)
  rw [MonomialOrder.leadingTerm, (hG.monic g hg).leadingCoeff_eq_one, mem_ideal_span_X_image] at hlt
  obtain ⟨s, hs, hsne⟩ := hlt (m.degree g) (by rw [support_monomial]; simp)
  obtain ⟨g_s, ⟨hg_s, hg_s_deg⟩, _⟩ := hdeg_s s hs
  exact ⟨s, hs, (hG.eq_of_degree_le hg hg_s
    (hg_s_deg ▸ Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hsne))) ▸ hg_s_deg⟩

private lemma isPrime_and_height_of_initialIdeal_eq_span_X {σ : Type u} [Finite σ]
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)}
    {S : Set σ} (hinit : m.initialIdeal I = Ideal.span (X '' S : Set (MvPolynomial σ K))) :
    I.IsPrime ∧ I.height = (Nat.card σ - Nat.card {i : σ // i ∉ S} : ℕ) := by
  classical
  obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
  obtain ⟨hG_deg, hS_deg⟩ := existsUnique_mem_reduced_of_initialIdeal_eq_span_X hG hinit
  let τ := {i : σ // i ∉ S}
  let gOf : S → MvPolynomial σ K := fun s ↦ Classical.choose (hS_deg s.val s.property)
  have hgOf_mem (s : S) : gOf s ∈ G := (Classical.choose_spec (hS_deg s.val s.property)).1.1
  have hgOf_deg (s : S) : m.degree (gOf s) = Finsupp.single s.val 1 :=
    (Classical.choose_spec (hS_deg s.val s.property)).1.2
  have hgOf_eq (s : S) : rename (R := K) (Subtype.val : τ → σ)
      (killCompl Subtype.val_injective (X s.val - gOf s)) = X s.val - gOf s := by
    refine exists_rename_eq_of_vars_subset_range (X s.val - gOf s) Subtype.val
      Subtype.val_injective (fun i hi ↦ ?_) |>.elim fun q hq ↦ by rw [← hq, killCompl_rename_app]
    obtain ⟨α, hα, hαi⟩ := (mem_vars_iff_mem_support i).1 hi
    by_contra hnot
    have hiS : i ∈ S := by by_contra hiS'; exact hnot ⟨⟨i, hiS'⟩, rfl⟩
    have hα_ne : α ≠ Finsupp.single s.val 1 := fun heq ↦ by
      subst heq; exact (mem_support_iff.1 hα) <| by
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, X, coeff_monomial, ite_eq_left rfl,
          ← hgOf_deg s, (hG.monic (gOf s) (hgOf_mem s)).coeff_degree, sub_self]
    have hα_g : α ∈ (gOf s).support := by
      rcases Finset.mem_union.1 (support_sub σ (X s.val) (gOf s) hα) with hX | hg
      · rw [X, support_monomial] at hX
        simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hX
        exact absurd hX hα_ne
      · exact hg
    by_cases his : i = s.val
    · have hle1 := m.toSyn_monotone (Finsupp.single_le_iff.2
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (his ▸ hαi))))
      exact hα_ne (m.toSyn.injective (le_antisymm (hgOf_deg s ▸ m.le_degree hα_g) hle1))
    · have hnot_le := hG.not_degree_le (gOf s) (hgOf_mem s) α hα_g (gOf ⟨i, hiS⟩)
        (hgOf_mem ⟨i, hiS⟩) fun h ↦ his <| Finsupp.single_left_injective one_ne_zero <| by
          simpa [hgOf_deg ⟨i, hiS⟩, hgOf_deg s] using congrArg m.degree h
      rw [hgOf_deg ⟨i, hiS⟩, Finsupp.single_le_iff] at hnot_le
      exact hnot_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hαi))
  let valMap : σ → MvPolynomial τ K := fun i ↦
    @dite _ (i ∈ S) (Classical.propDecidable _)
      (fun hi ↦ killCompl Subtype.val_injective (X i - gOf ⟨i, hi⟩)) (fun hi ↦ X ⟨i, hi⟩)
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K := aeval valMap
  have hφ_ren : φ.comp (rename (R := K) (Subtype.val : τ → σ)) = AlgHom.id K _ := by
    ext x; simp [φ, valMap, x.property]
  have hφ_surj : Function.Surjective φ := fun q ↦
    ⟨rename Subtype.val q, DFunLike.congr_fun hφ_ren q⟩
  have hker : RingHom.ker φ.toRingHom = I := by
    refine le_antisymm ?_ ?_
    · intro p hp
      have hmod (x : σ) : Ideal.Quotient.mkₐ K I (rename (Subtype.val : τ → σ) (valMap x)) =
          Ideal.Quotient.mkₐ K I (X x) := by
        by_cases hx : x ∈ S
        · simp only [valMap, dite_eq_left hx, hgOf_eq ⟨x, hx⟩]
          rw [← sub_eq_zero, ← map_sub, show X x - gOf ⟨x, hx⟩ - X x = -gOf ⟨x, hx⟩ by ring,
            map_neg, neg_eq_zero, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hG.isGroebnerBasis.subset (hgOf_mem ⟨x, hx⟩)
        · simp [valMap, dite_eq_right hx]
      have hcomp : (Ideal.Quotient.mkₐ K I).comp ((rename (R := K) (Subtype.val : τ → σ)).comp φ) =
          Ideal.Quotient.mkₐ K I := by ext x; simpa [φ] using hmod x
      have hp0 : φ p = 0 := RingHom.mem_ker.1 hp
      have heq := DFunLike.congr_fun hcomp p
      simp only [AlgHom.coe_comp, Function.comp_apply, hp0, map_zero] at heq
      exact Ideal.Quotient.eq_zero_iff_mem.1 heq.symm
    · rw [hG.isGroebnerBasis.ideal_eq_span, Ideal.span_le]; intro g hg
      obtain ⟨s, hs, hgs_deg⟩ := hG_deg g hg
      rw [(hS_deg s hs).unique ⟨hg, hgs_deg⟩ ⟨hgOf_mem ⟨s, hs⟩, hgOf_deg ⟨s, hs⟩⟩]
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : φ (X s - gOf ⟨s, hs⟩) = killCompl Subtype.val_injective (X s - gOf ⟨s, hs⟩) := by
        conv_lhs => rw [← hgOf_eq ⟨s, hs⟩]
        exact DFunLike.congr_fun hφ_ren _
      have h2 : φ (X s) = killCompl Subtype.val_injective (X s - gOf ⟨s, hs⟩) := by
        simp [φ, valMap, hs]
      rw [map_sub] at h1; linear_combination h2 - h1
  have hIprime : I.IsPrime := hker ▸ RingHom.ker_isPrime _
  exact ⟨hIprime, height_eq_card_sub_of_quotientEquiv hIprime
    ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj))⟩

private lemma le_iff_weightRefinement_maxVar {σ : Type u} [Finite σ]
    [Nonempty σ] {m : MonomialOrder.{u, w} σ} (hm : m.IsLexMonomialOrder) :
    ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[m.weightRefinement (varWeight m.maxVar)] b := by
  obtain ⟨inst, hwf, hiff⟩ := hm; let _ := inst; let _ := hwf
  have hmin : ∀ x : σ, m.maxVar ≤ x := fun x ↦ by
    by_cases hxy : x = m.maxVar
    · exact hxy ▸ le_rfl
    · have hlt := m.single_lt_single_maxVar_of_ne hxy
      rw [← not_le, hiff, not_le, MonomialOrder.lex_lt_iff] at hlt
      exact ((Finsupp.Lex.single_lt_iff).1 hlt).le
  intro a b; rw [MonomialOrder.weightRefinement_le_iff, weight_varWeight, weight_varWeight]
  constructor
  · intro hab
    rcases lt_trichotomy (a m.maxVar) (b m.maxVar) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hab⟩
    · exfalso; exact not_le_of_gt (show b ≺[m] a by
        rw [← not_le, hiff, not_le, MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
        exact ⟨m.maxVar, fun j hj ↦ absurd hj (not_lt_of_ge (hmin j)), hgt⟩) hab
  · rintro (hlt | ⟨_, hab⟩)
    · rw [hiff, MonomialOrder.lex_le_iff]; exact le_of_lt <| by
        rw [Finsupp.Lex.lt_iff]; exact ⟨m.maxVar, fun j hj ↦ absurd hj (not_lt_of_ge (hmin j)), hlt⟩
    · exact hab

private lemma isGroebnerBasis_of_forall_le_iff {σ R : Type*} [CommSemiring R]
    {m₁ m₂ : MonomialOrder σ} {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : ∀ a b : σ →₀ ℕ, a ≼[m₁] b ↔ a ≼[m₂] b) (hG : m₁.IsGroebnerBasis G I) :
    m₂.IsGroebnerBasis G I := by
  have hlt : ∀ a b : σ →₀ ℕ, a ≺[m₁] b ↔ a ≺[m₂] b := fun a b ↦ by
    rw [← not_le, ← not_le, h b a]
  have hdeg (p : MvPolynomial σ R) : m₂.degree p = m₁.degree p :=
    m₁.degree_eq_of_forall_lt m₂ p fun a ha hne ↦
      (hlt _ _).1 (lt_of_le_of_ne (m₁.le_degree ha) (m₁.toSyn.injective.ne hne))
  have himg (s : Set (MvPolynomial σ R)) : m₂.leadingTerm '' s = m₁.leadingTerm '' s :=
    Set.image_congr fun p _ ↦ m₁.leadingTerm_eq_of_degree_eq m₂ (hdeg p)
  rw [MonomialOrder.isGroebnerBasis_iff] at hG ⊢
  exact ⟨hG.1, by rw [himg, himg]; exact hG.2⟩

private lemma degree_rename_subtype_self {σ R : Type*} [CommSemiring R]
    (m : MonomialOrder σ) (y : σ) {p : MvPolynomial {x : σ // x ≠ y} R} (hp : p ≠ 0) :
    (m.degree (rename (R := R) Subtype.val p)) y = 0 := by
  classical
  have hsupp := m.degree_mem_support fun h ↦
    hp (rename_injective Subtype.val Subtype.val_injective (h.trans (map_zero _).symm))
  rw [support_rename_of_injective Subtype.val_injective, Finset.mem_image] at hsupp
  obtain ⟨β, _, hβ⟩ := hsupp
  rw [← hβ]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨x, hx⟩, hxy⟩ ↦ hx hxy

private lemma degreeOf_eq_zero_of_degree_single {σ K : Type*} [Field K]
    {m : MonomialOrder σ} (y : σ)
    (hm_le : ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[m.weightRefinement (varWeight y)] b)
    {g : MvPolynomial σ K} {s : σ} (hs : s ≠ y)
    (hg_deg : m.degree g = Finsupp.single s 1) :
    g.degreeOf y = 0 := by
  rw [degreeOf_eq_sup, Finset.sup_eq_zero]
  intro α hα
  have hα_le : α ≼[m.weightRefinement (varWeight y)] Finsupp.single s 1 := by
    rw [← hm_le, ← hg_deg]; exact m.le_degree hα
  simpa [hs.symm] using m.weight_le_of_weightRefinement_le (varWeight y) hα_le

private lemma isGroebnerBasis_gvdElimIdeal_of_initialIdeal_eq_span_X {σ : Type u}
    {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)}
    {S : Set σ} {G : Set (MvPolynomial σ K)} (y : σ) (hG : m.IsReducedGroebnerBasis G I)
    (hm_le : ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[m.weightRefinement (varWeight y)] b)
    (hG_deg : ∀ g ∈ G, ∃ s ∈ S, m.degree g = Finsupp.single s 1) :
    (m.comap (Subtype.val : {x : σ // x ≠ y} → σ) Subtype.val_injective).IsGroebnerBasis
      (rename (R := K) Subtype.val ⁻¹' G) (I.gvdElimIdeal y) := by
  let σ' := {x : σ // x ≠ y}
  let m' : MonomialOrder.{u, w} σ' := m.comap Subtype.val Subtype.val_injective
  refine (MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
    (fun g _ hg0 ↦ m'.isUnit_leadingCoeff.2 hg0)).2 ⟨fun _ hg ↦ hG.isGroebnerBasis.subset hg,
    fun p hp hp0 ↦ ?_⟩
  have hp_ne0 : rename (R := K) Subtype.val p ≠ 0 :=
    fun h ↦ hp0 (rename_injective Subtype.val Subtype.val_injective (h.trans (map_zero _).symm))
  obtain ⟨g, hg, -, hgd⟩ :=
    hG.isGroebnerBasis.exists_degree_le_degree (mem_gvdElimIdeal_iff.1 hp) hp_ne0
  obtain ⟨s, -, hgs_deg⟩ := hG_deg g hg
  have hsy : s ≠ y := by
    intro h; rw [h] at hgs_deg
    have hle := hgd y; rw [hgs_deg, Finsupp.single_eq_same] at hle
    have h0 := degree_rename_subtype_self m y hp0
    omega
  obtain ⟨g', hg'⟩ := exists_rename_subtype_eq_of_degreeOf_zero
    (degreeOf_eq_zero_of_degree_single y hm_le hsy hgs_deg)
  refine ⟨g', by simpa [hg'] using hg, fun h ↦ hG.ne_zero g hg (by simp [← hg', h]), ?_⟩
  have hm_ren : ∀ a b : σ' →₀ ℕ,
      a ≼[m'] b ↔ a.mapDomain Subtype.val ≼[m] b.mapDomain Subtype.val :=
    fun _ _ ↦ MonomialOrder.comap_le_iff m Subtype.val_injective
  have hd1 := MonomialOrder.degree_rename hm_ren g'
  have hd2 := MonomialOrder.degree_rename hm_ren p
  rw [hg'] at hd1; rw [hd1, hd2] at hgd
  refine Finsupp.le_def.2 fun i ↦ ?_
  have hi := hgd i.val
  change (Finsupp.mapDomain (Subtype.val : σ' → σ) (m'.degree g')) (Subtype.val i) ≤
    (Finsupp.mapDomain (Subtype.val : σ' → σ) (m'.degree p)) (Subtype.val i) at hi
  rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at hi

private lemma initialIdeal_gvdElimIdeal_eq_span_X {σ : Type u} {K : Type v} [Field K]
    {m : MonomialOrder.{u, w} σ} {I : Ideal (MvPolynomial σ K)} {S : Set σ}
    {G : Set (MvPolynomial σ K)} (y : σ) (hG : m.IsReducedGroebnerBasis G I)
    (hm_le : ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[m.weightRefinement (varWeight y)] b)
    (hG_deg : ∀ g ∈ G, ∃ s ∈ S, m.degree g = Finsupp.single s 1)
    (hS_deg : ∀ s ∈ S, ∃! g ∈ G, m.degree g = Finsupp.single s 1)
    (hgb : (m.comap (Subtype.val : {x : σ // x ≠ y} → σ) Subtype.val_injective).IsGroebnerBasis
      (rename (R := K) Subtype.val ⁻¹' G) (I.gvdElimIdeal y)) :
    (m.comap (Subtype.val : {x : σ // x ≠ y} → σ) Subtype.val_injective).initialIdeal
        (I.gvdElimIdeal y) =
      Ideal.span (X '' {x : {x : σ // x ≠ y} | x.val ∈ S} :
        Set (MvPolynomial {x : σ // x ≠ y} K)) := by
  let σ' := {x : σ // x ≠ y}
  let m' : MonomialOrder.{u, w} σ' := m.comap Subtype.val Subtype.val_injective
  have hm_ren : ∀ a b : σ' →₀ ℕ,
      a ≼[m'] b ↔ a.mapDomain Subtype.val ≼[m] b.mapDomain Subtype.val :=
    fun _ _ ↦ MonomialOrder.comap_le_iff m Subtype.val_injective
  rw [hgb.initialIdeal_eq_span]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨g', hg', rfl⟩
    have hg : rename (R := K) Subtype.val g' ∈ G := hg'
    obtain ⟨s, hs, hdeg_g⟩ := hG_deg _ hg
    have hsy : s ≠ y := by
      intro h
      have h0 := degree_rename_subtype_self m y (p := g')
        fun hz ↦ hG.ne_zero _ hg (by rw [hz, map_zero])
      rw [h] at hdeg_g; rw [hdeg_g, Finsupp.single_eq_same] at h0; omega
    have hlt_eq : m'.leadingTerm g' = X ⟨s, hsy⟩ := by
      apply rename_injective Subtype.val Subtype.val_injective
      rw [← MonomialOrder.leadingTerm_rename hm_ren, rename_X]
      change m.leadingTerm (rename Subtype.val g') = X s
      rw [MonomialOrder.leadingTerm, (hG.monic _ hg).leadingCoeff_eq_one, hdeg_g]; simp [X]
    exact hlt_eq ▸ Ideal.subset_span ⟨⟨s, hsy⟩, hs, rfl⟩
  · rintro _ ⟨⟨s, hsy⟩, hs, rfl⟩
    obtain ⟨g, ⟨hg, hg_deg⟩, _⟩ := hS_deg s hs
    obtain ⟨g', hg'⟩ := exists_rename_subtype_eq_of_degreeOf_zero
      (degreeOf_eq_zero_of_degree_single y hm_le hsy hg_deg)
    have hlt_eq : m'.leadingTerm g' = X ⟨s, hsy⟩ := by
      apply rename_injective Subtype.val Subtype.val_injective
      rw [← MonomialOrder.leadingTerm_rename hm_ren, hg', rename_X]
      rw [MonomialOrder.leadingTerm, (hG.monic g hg).leadingCoeff_eq_one, hg_deg]; simp [X]
    exact hlt_eq ▸ Ideal.subset_span ⟨g', by simpa [hg'] using hg, rfl⟩

/-- **Indeterminate initial ideals yield compatible GVD.** Over a field `K` in finitely many
variables, if `m` is a lexicographic monomial order and `m.initialIdeal I = Ideal.span (X '' S)`
for some `S ⊆ σ`, then `I` is `m`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X
    {σ : Type u} [Finite σ] {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ}
    (hm : m.IsLexMonomialOrder) {I : Ideal (MvPolynomial σ K)} {S : Set σ}
    (hinit : m.initialIdeal I = Ideal.span (X '' S : Set (MvPolynomial σ K))) :
    I.IsCompatiblyGeometricallyVertexDecomposable m := by
  classical
  have hprime_ht := isPrime_and_height_of_initialIdeal_eq_span_X hinit
  have hunmix : ∃ k : ℕ, I.IsHeightUnmixed k :=
    let _ := hprime_ht.1; ⟨_, Ideal.isHeightUnmixed_of_isPrime I hprime_ht.2⟩
  rcases isEmpty_or_nonempty σ with hE | hN
  · exact isCompatiblyGeometricallyVertexDecomposable_of_isEmpty m I
  · rw [isCompatiblyGeometricallyVertexDecomposable_iff]
    refine ⟨hunmix, fun _ ↦ Or.inr (Or.inr ?_)⟩
    let y := m.maxVar
    let σ' := {x : σ // x ≠ y}
    let m' : MonomialOrder.{u, w} σ' := m.comap Subtype.val Subtype.val_injective
    obtain ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I
    obtain ⟨hG_deg, hS_deg⟩ := existsUnique_mem_reduced_of_initialIdeal_eq_span_X hG hinit
    have hm_le : ∀ a b : σ →₀ ℕ, a ≼[m] b ↔ a ≼[m.weightRefinement (varWeight y)] b :=
      le_iff_weightRefinement_maxVar hm
    have hG_ref : (m.weightRefinement (varWeight y)).IsGroebnerBasis G I :=
      isGroebnerBasis_of_forall_le_iff hm_le hG.isGroebnerBasis
    have h_elim_gb := isGroebnerBasis_gvdElimIdeal_of_initialIdeal_eq_span_X y hG hm_le hG_deg
    have h_elim_init := initialIdeal_gvdElimIdeal_eq_span_X y hG hm_le hG_deg hS_deg h_elim_gb
    have hN_gvd : (I.gvdElimIdeal y).IsCompatiblyGeometricallyVertexDecomposable m' :=
      isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X
        (hm.comap Subtype.val_injective) h_elim_init
    have h_elim_eq_img : (I.gvdElimIdeal y).map (rename Subtype.val).toRingHom =
        Ideal.span (weightInitialForm (varWeight y) ''
          {g ∈ G | g ≠ 0 ∧ g.degreeOf y = 0}) := by
      rw [gvdElimIdeal_eq_span_of_isGroebnerBasis y hG_ref, Ideal.map_span, Set.image_image]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      congr 1; ext p; constructor <;>
        · rintro ⟨g, ⟨hg, hg0, hdeg⟩, rfl⟩
          exact ⟨g, ⟨hg, hg0, hdeg⟩,
            by rw [weightInitialForm_varWeight_eq, hdeg, pow_zero, mul_one]⟩
    by_cases hyS : y ∈ S
    · obtain ⟨g_y, ⟨hg_y, hg_y_deg⟩, _⟩ := hS_deg y hyS
      have hdeg_y : g_y.degreeOf y = 1 := by
        rw [degreeOf_eq_sup]
        refine le_antisymm (Finset.sup_le fun α hα ↦ ?_) ?_
        · have hα_le : α ≼[m.weightRefinement (varWeight y)] Finsupp.single y 1 := by
            rw [← hm_le, ← hg_y_deg]; exact m.le_degree hα
          simpa using m.weight_le_of_weightRefinement_le (varWeight y) hα_le
        · have hmem : Finsupp.single y 1 ∈ g_y.support :=
            hg_y_deg ▸ m.degree_mem_support (hG.ne_zero g_y hg_y)
          simpa using Finset.le_sup (f := fun α : σ →₀ ℕ ↦ α y) hmem
      have h_gy_init : weightInitialForm (varWeight y) g_y = X y := by
        ext α
        rw [coeff_weightInitialForm, weightedTotalDegree_varWeight, weight_varWeight, hdeg_y,
          X, coeff_monomial]
        by_cases hα : α = Finsupp.single y 1
        · subst hα
          rw [← hg_y_deg, (hG.monic g_y hg_y).coeff_degree, hg_y_deg, Finsupp.single_eq_same]
          simp
        · rw [ite_eq_right hα]
          split_ifs with h1
          · exact notMem_support_iff.1 fun hs ↦ hα <| m.toSyn.injective <| le_antisymm
              (hg_y_deg ▸ m.le_degree hs)
              (m.toSyn_monotone (Finsupp.single_le_iff.2 (by omega : 1 ≤ α y)))
          · rfl
      have hlead : varLeadCoeff y g_y = 1 := by
        have heq1 : weightInitialForm (varWeight y) g_y =
            rename (R := K) (Subtype.val : σ' → σ) (1 : MvPolynomial σ' K) * X y ^ 1 := by
          simpa using h_gy_init
        exact (varLeadCoeff_eq_of_weightInitialForm_eq (one_ne_zero : (1 : MvPolynomial σ' K) ≠ 0)
          heq1).1.symm
      have hC_top : I.gvdCoeffIdeal y = ⊤ := by
        rw [gvdCoeffIdeal_eq_span_of_isGroebnerBasis y hG_ref, Ideal.eq_top_iff_one, ← hlead]
        exact Ideal.subset_span ⟨g_y, ⟨hg_y, hG.ne_zero g_y hg_y⟩, rfl⟩
      have hgvd : I.AdmitsGeometricVertexDecomposition y := by
        rw [admitsGeometricVertexDecomposition_iff, hC_top, Ideal.map_top, top_inf_eq,
          varInitialIdeal_def, hG_ref.weightInitialIdeal_eq_span]
        refine le_antisymm (Ideal.span_le.2 ?_) (sup_le ?_ (Ideal.span_le.2 ?_))
        · rintro _ ⟨g, hg, rfl⟩
          obtain ⟨s, hs, hgs_deg⟩ := hG_deg g hg
          by_cases hsy : s = y
          · subst hsy
            rw [(hS_deg y hyS).unique ⟨hg, hgs_deg⟩ ⟨hg_y, hg_y_deg⟩, h_gy_init]
            exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
          · rw [SetLike.mem_coe, h_elim_eq_img]
            exact Ideal.mem_sup_left (Ideal.subset_span ⟨g, ⟨hg, hG.ne_zero g hg,
              degreeOf_eq_zero_of_degree_single y hm_le hsy hgs_deg⟩, rfl⟩)
        · rw [h_elim_eq_img]; exact Ideal.span_mono (Set.image_mono fun g hg ↦ hg.1)
        · rintro _ rfl; rw [← h_gy_init]; exact Ideal.subset_span ⟨g_y, hg_y, rfl⟩
      exact ⟨hgvd, hC_top ▸ isCompatiblyGeometricallyVertexDecomposable_top m', hN_gvd⟩
    · have h_all_zero : ∀ g ∈ G, g ≠ 0 ∧ g.degreeOf y = 0 := fun g hg ↦ by
        obtain ⟨s, hs, hgs_deg⟩ := hG_deg g hg
        exact ⟨hG.ne_zero g hg,
          degreeOf_eq_zero_of_degree_single y hm_le (fun h ↦ hyS (h ▸ hs)) hgs_deg⟩
      have hCE : I.gvdCoeffIdeal y = I.gvdElimIdeal y := by
        rw [gvdCoeffIdeal_eq_span_of_isGroebnerBasis y hG_ref,
          gvdElimIdeal_eq_span_of_isGroebnerBasis y hG_ref]
        congr 1; ext c; constructor
        · rintro ⟨g, ⟨hg, _⟩, rfl⟩; exact ⟨g, ⟨hg, h_all_zero g hg⟩, rfl⟩
        · rintro ⟨g, ⟨hg, hg0, _⟩, rfl⟩; exact ⟨g, ⟨hg, hg0⟩, rfl⟩
      have hgvd : I.AdmitsGeometricVertexDecomposition y := by
        have h_init_eq :
            I.varInitialIdeal y = (I.gvdElimIdeal y).map (rename Subtype.val).toRingHom := by
          rw [varInitialIdeal_def, hG_ref.weightInitialIdeal_eq_span, h_elim_eq_img]
          congr 1; ext p; constructor
          · rintro ⟨g, hg, rfl⟩; exact ⟨g, ⟨hg, h_all_zero g hg⟩, rfl⟩
          · rintro ⟨g, ⟨hg, _⟩, rfl⟩; exact ⟨g, hg, rfl⟩
        rw [admitsGeometricVertexDecomposition_iff, hCE, h_init_eq]
        exact (inf_of_le_left le_sup_left).symm
      exact ⟨hgvd, hCE ▸ hN_gvd, hN_gvd⟩
termination_by Nat.card σ
decreasing_by exact natCard_subtype_ne_lt m.maxVar

/-- **Indeterminate initial ideals yield GVD.** Over a field `K` in finitely many variables, if
`m` is a lexicographic monomial order and `m.initialIdeal I = Ideal.span (X '' S)` for some
`S ⊆ σ`, then `I` is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X
    {σ : Type u} [Finite σ] {K : Type v} [Field K] {m : MonomialOrder.{u, w} σ}
    (hm : m.IsLexMonomialOrder) {I : Ideal (MvPolynomial σ K)} {S : Set σ}
    (hinit : m.initialIdeal I = Ideal.span (X '' S : Set (MvPolynomial σ K))) :
    I.IsGeometricallyVertexDecomposable :=
  (isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X
    hm hinit).isGeometricallyVertexDecomposable

end LexIndeterminateGVD

end Ideal

/-! ### 5. Concrete separation and sharpness witnesses in `ℚ[X₀, X₁]` -/

namespace MvPolynomial

section GVDWitnesses

private lemma initialIdeal_lex_X1_sq_add_X0_rat :
    (MonomialOrder.lex : MonomialOrder (Fin 2)).initialIdeal
      (Ideal.span ({X (1 : Fin 2) ^ 2 + X 0} : Set (MvPolynomial (Fin 2) ℚ))) =
      Ideal.span (X '' ({0} : Set (Fin 2)) : Set (MvPolynomial (Fin 2) ℚ)) := by
  classical
  let m : MonomialOrder (Fin 2) := MonomialOrder.lex
  have h1c : ((X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ)).coeff (Finsupp.single 0 1) = 0 := by
    rw [X, monomial_pow, coeff_monomial, ite_eq_right_iff]
    intro h; exfalso; simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
  have hf0 : (Finsupp.single (0 : Fin 2) 1) ∈
      (X (1 : Fin 2) ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ).support := by
    rw [mem_support_iff, AddMonoidAlgebra.coeff_add, add_apply, h1c, zero_add]; simp
  have hdeg : m.degree (X (1 : Fin 2) ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 0 1 := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun α hα ↦ ?_) (m.le_degree hf0))
    rcases Finset.mem_union.1 (support_add hα) with h1 | h0
    · rw [X, monomial_pow] at h1; rw [Finset.mem_singleton.1 (support_monomial_subset h1)]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact le_of_lt <| by rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]; exact
        ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · rw [X] at h0; rw [Finset.mem_singleton.1 (support_monomial_subset h0)]
  rw [MonomialOrder.initialIdeal_span_singleton, Set.image_singleton]
  have hlt : m.leadingTerm (X (1 : Fin 2) ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ) = X 0 := by
    rw [MonomialOrder.leadingTerm, hdeg, MonomialOrder.leadingCoeff, hdeg,
      AddMonoidAlgebra.coeff_add, add_apply, h1c, zero_add]; simp [X]
  rw [hlt]

/-- In `ℚ[X₀, X₁]`, the ideal `⟨X₁² + X₀⟩` has initial ideal `⟨X₀⟩` under `MonomialOrder.lex`
(`X₀ ≻ X₁`), hence is `MonomialOrder.lex`-compatibly geometrically vertex decomposable. -/
theorem isCompatiblyGeometricallyVertexDecomposable_lex_X1_sq_add_X0_rat :
    (Ideal.span ({X (1 : Fin 2) ^ 2 + X 0} : Set (MvPolynomial (Fin 2) ℚ)))
      |>.IsCompatiblyGeometricallyVertexDecomposable MonomialOrder.lex :=
  Ideal.isCompatiblyGeometricallyVertexDecomposable_of_initialIdeal_eq_span_X
    MonomialOrder.isLexMonomialOrder_lex initialIdeal_lex_X1_sq_add_X0_rat

/-- In `ℚ[X₀, X₁]`, the ideal `⟨X₁² + X₀⟩` is geometrically vertex decomposable. -/
theorem isGeometricallyVertexDecomposable_X1_sq_add_X0_rat :
    (Ideal.span ({X (1 : Fin 2) ^ 2 + X 0} : Set (MvPolynomial (Fin 2) ℚ)))
      |>.IsGeometricallyVertexDecomposable :=
  isCompatiblyGeometricallyVertexDecomposable_lex_X1_sq_add_X0_rat.isGeometricallyVertexDecomposable

private lemma weightInitialForm_varWeight1_X1_sq_add_X0 :
    weightInitialForm (varWeight (1 : Fin 2))
      (X (1 : Fin 2) ^ 2 + X 0 : MvPolynomial (Fin 2) ℚ) = X 1 ^ 2 := by
  have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).weightedTotalDegree (varWeight 1) = 0 := by
    rw [weightedTotalDegree_varWeight, degreeOf_X_of_ne]; decide
  have h1 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).weightedTotalDegree (varWeight 1) = 2 := by
    rw [weightedTotalDegree_varWeight, X, monomial_pow, degreeOf_monomial_eq] <;> simp
  rw [weightInitialForm_add_of_gt (varWeight 1) (by omega :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).weightedTotalDegree (varWeight 1) <
      (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).weightedTotalDegree (varWeight 1))]
  have hx : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous (varWeight 1) 1 := by
    simpa using isWeightedHomogeneous_X ℚ (varWeight (1 : Fin 2)) (1 : Fin 2)
  exact ((by simpa [sq] using hx.mul hx :
    (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous (varWeight 1) 2)
    ).weightInitialForm (varWeight 1)

/-- In `ℚ[X₀, X₁]`, under the opposite lexicographic order `m₁₀` (`X₁ ≻ X₀`), `y_max(m₁₀) = 1`,
`in_1(I) = ⟨X₁²⟩`, `N_{1, I} = ⊥`, `C_{1, I} = ⊤`, `I` fails to admit a geometric vertex
decomposition at `1`, and consequently `I = ⟨X₁² + X₀⟩` is *not* `m₁₀`-compatibly geometrically
vertex decomposable despite being geometrically vertex decomposable. -/
theorem not_isCompatiblyGeometricallyVertexDecomposable_swap_X1_sq_add_X0_rat :
    let m10 : MonomialOrder (Fin 2) :=
      (MonomialOrder.lex : MonomialOrder (Fin 2)).comap
        (Equiv.swap 0 1) (Equiv.swap (0 : Fin 2) 1).injective
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 1 ^ 2 + X 0}
    m10.IsLexMonomialOrder ∧ m10.maxVar = 1 ∧
      I.varInitialIdeal 1 = Ideal.span {X 1 ^ 2} ∧
      I.gvdElimIdeal 1 = ⊥ ∧ I.gvdCoeffIdeal 1 = ⊤ ∧
      ¬ I.AdmitsGeometricVertexDecomposition 1 ∧
      ¬ I.IsCompatiblyGeometricallyVertexDecomposable m10 := by
  intro m10 I
  have hm10_lex : m10.IsLexMonomialOrder :=
    MonomialOrder.isLexMonomialOrder_lex.comap (Equiv.swap (0 : Fin 2) 1).injective
  have hm10_max : m10.maxVar = 1 := by
    symm; refine m10.eq_maxVar_of_forall_single_le fun x ↦ ?_; fin_cases x
    · rw [MonomialOrder.comap_le_iff]; simp only [Finsupp.mapDomain_single]
      exact le_of_lt <| by rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]; exact
        ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩
    · exact le_rfl
  have h_init1 : I.varInitialIdeal 1 = Ideal.span {X 1 ^ 2} := by
    rw [Ideal.varInitialIdeal_def, Ideal.weightInitialIdeal_span_singleton,
      weightInitialForm_varWeight1_X1_sq_add_X0]
  have hN : I.gvdElimIdeal 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_gvdElimIdeal_iff.1 hc)
    have hinit_eq := congrArg (weightInitialForm (varWeight (1 : Fin 2))) hq
    rw [weightInitialForm_varWeight_eq_self_of_degreeOf_eq_zero (degreeOf_rename_subtype 1 c),
      weightInitialForm_mul, weightInitialForm_varWeight1_X1_sq_add_X0] at hinit_eq
    have hkill := congrArg (killCompl (R := ℚ) (f := (Subtype.val : {x : Fin 2 // x ≠ 1} → Fin 2))
      Subtype.val_injective) hinit_eq
    have hX1_zero : killCompl (R := ℚ) (f := (Subtype.val : {x : Fin 2 // x ≠ 1} → Fin 2))
        Subtype.val_injective (X 1) = 0 := by
      rw [killCompl, aeval_X, dite_eq_right]; rintro ⟨⟨_, hz⟩, rfl⟩; exact hz rfl
    rwa [killCompl_rename_app, map_mul, map_pow, hX1_zero, zero_pow two_ne_zero, zero_mul] at hkill
  have hC : I.gvdCoeffIdeal 1 = ⊤ := by
    rw [Ideal.eq_top_iff_one, Ideal.mem_gvdCoeffIdeal_iff]
    exact ⟨2, by rw [map_one, one_mul, h_init1]; exact Ideal.mem_span_singleton_self _⟩
  have h_not_gvd : ¬ I.AdmitsGeometricVertexDecomposition 1 := fun hgvd ↦ by
    rw [Ideal.admitsGeometricVertexDecomposition_iff, hC, Ideal.map_top, top_inf_eq,
      h_init1] at hgvd
    have hX1 : X (1 : Fin 2) ∈ Ideal.span ({X (1 : Fin 2) ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) :=
      hgvd ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    have hmem : X (1 : Fin 2) ∈
        Ideal.span ((fun α ↦ monomial α (1 : ℚ)) '' {Finsupp.single (1 : Fin 2) 2}) := by
      simpa [X, monomial_pow] using hX1
    rw [mem_ideal_span_monomial_image] at hmem
    obtain ⟨β, hβ, hle⟩ := hmem (Finsupp.single 1 1) (by rw [X, support_monomial]; simp)
    rw [Set.mem_singleton_iff] at hβ; subst hβ; have hle1 := hle 1; simp at hle1
  have h_not_compat : ¬ I.IsCompatiblyGeometricallyVertexDecomposable m10 := fun hcompat ↦ by
    rw [Ideal.isCompatiblyGeometricallyVertexDecomposable_iff] at hcompat
    rcases hcompat.2 ⟨0⟩ with htop | ⟨S, hS⟩ | ⟨hgvd, -, -⟩
    · have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ I := htop ▸ Submodule.mem_top
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 h1
      have hevq := congrArg (eval ![0, 0]) hq; simp at hevq
    · have hmem : X (1 : Fin 2) ^ 2 + X 0 ∈ Ideal.span (X '' S : Set (MvPolynomial (Fin 2) ℚ)) :=
        hS ▸ Ideal.mem_span_singleton_self _
      have h_not (i : Fin 2) : i ∉ S := fun hi ↦ by
        have him : X i ∈ I := hS.symm ▸ Ideal.subset_span ⟨i, hi, rfl⟩
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 him
        have hev := congrArg (eval ![-1, 1]) hq
        fin_cases i <;>
          · simp only [eval_X, Matrix.cons_val_zero, map_mul, map_add, map_pow,
              Matrix.cons_val_one, Matrix.cons_val_fin_one] at hev
            norm_num at hev
      rw [Set.eq_empty_of_forall_notMem h_not, Set.image_empty, Ideal.span_empty,
        Ideal.mem_bot] at hmem
      have hev := congrArg (eval ![1, 0]) hmem; simp at hev
    · exact h_not_gvd (hm10_max ▸ hgvd)
  exact ⟨hm10_lex, hm10_max, h_init1, hN, hC, h_not_gvd, h_not_compat⟩

/-- In `ℚ[X₀, X₁]`, the ideal `J = ⟨X₀², X₀ X₁⟩` has embedded associated prime `⟨X₀, X₁⟩`, hence is
not unmixed and therefore not geometrically vertex decomposable (nor `m`-compatibly geometrically
vertex decomposable for any monomial order `m`). -/
theorem not_isGeometricallyVertexDecomposable_X0_sq_mul_rat :
    let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2, X 0 * X 1}
    ¬ J.IsUnmixed ∧ ¬ J.IsGeometricallyVertexDecomposable ∧
      ∀ m : MonomialOrder (Fin 2), ¬ J.IsCompatiblyGeometricallyVertexDecomposable m := by
  intro J
  have h_not_unmix : ¬ J.IsUnmixed :=
    (MvPolynomial.span_X_zero_sq_mul_witness_rat).2.2.2.2.2.2
  exact ⟨h_not_unmix, fun h ↦ h_not_unmix h.isUnmixed, fun m h ↦ h_not_unmix h.isUnmixed⟩

/-- In `ℚ[X₀, X₁]`, the ideal `I = ⟨X₀ X₁⟩` admits a *nondegenerate* geometric vertex
decomposition at `y = 0`: `in_0(I) = ⟨X₀ X₁⟩`, `N_{0, I} = ⊥`, `C_{0, I} = ⟨X₁⟩`, and
`√C_{0, I} = ⟨X₁⟩ ≠ ⊥ = √N_{0, I}`. -/
theorem isNondegenerateGVD_X0_mul_X1_rat :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 * X 1}
    I.AdmitsGeometricVertexDecomposition 0 ∧ ¬ I.IsDegenerateGVD 0 := by
  intro I
  have hinit : I.varInitialIdeal 0 = Ideal.span {X 0 * X 1} := by
    rw [Ideal.varInitialIdeal_def, Ideal.weightInitialIdeal_span_singleton]
    have h0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous (varWeight 0) 1 := by
      simpa using isWeightedHomogeneous_X ℚ (varWeight (0 : Fin 2)) (0 : Fin 2)
    have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).IsWeightedHomogeneous (varWeight 0) 0 := by
      simpa [varWeight_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
        isWeightedHomogeneous_X ℚ (varWeight (0 : Fin 2)) (1 : Fin 2)
    have hhom := h0.mul h1; rw [show (1 : ℕ) + 0 = 1 from rfl] at hhom
    rw [hhom.weightInitialForm (varWeight 0)]
  have hN : I.gvdElimIdeal 0 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro c hc
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hc
    have hev := congrArg (Polynomial.eval 0 ∘ varSplitEquiv ℚ (0 : Fin 2)) hq
    simpa [varSplitEquiv_rename_subtype, varSplitEquiv_X_self,
      varSplitEquiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hev
  have hC : I.gvdCoeffIdeal 0 = Ideal.span {X ⟨1, by decide⟩} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · intro c hc; obtain ⟨d, hd⟩ := Ideal.mem_gvdCoeffIdeal_iff.1 hc
      rw [hinit] at hd; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 hd
      have hev := congrArg (Polynomial.eval 1 ∘ varSplitEquiv ℚ (0 : Fin 2)) hq
      simp only [Function.comp_apply, map_mul, map_pow, varSplitEquiv_rename_subtype,
        varSplitEquiv_X_self, varSplitEquiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
        one_pow, mul_one, one_mul] at hev
      exact Ideal.mem_span_singleton.2 ⟨_, hev⟩
    · exact (Ideal.mem_gvdCoeffIdeal_iff).2 ⟨1, by
        rw [pow_one, rename_X, hinit, mul_comm]; exact Ideal.mem_span_singleton_self _⟩
  have hgvd : I.AdmitsGeometricVertexDecomposition 0 := by
    rw [Ideal.admitsGeometricVertexDecomposition_iff, hinit, hN, hC, Ideal.map_bot, bot_sup_eq,
      Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
    refine le_antisymm (le_inf ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
      ((Ideal.span_singleton_le_iff_mem _).2
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))) ?_
    rintro f ⟨hf1, hf0⟩; obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hf1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hf0
    have hsp := congrArg (varSplitEquiv ℚ (0 : Fin 2))
      (by linear_combination ha.symm.trans hb : a * X (1 : Fin 2) = b * X 0)
    rw [map_mul, map_mul, varSplitEquiv_X_self,
      varSplitEquiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hsp
    have hcoeff0 := congrArg
      (fun p : Polynomial (MvPolynomial {x : Fin 2 // x ≠ 0} ℚ) ↦ p.coeff 0) hsp
    simp only [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero] at hcoeff0
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 ((mul_eq_zero.1 hcoeff0).resolve_right (X_ne_zero _))
    have hqa : a = X (0 : Fin 2) * (varSplitEquiv ℚ (0 : Fin 2)).symm q := by
      apply (varSplitEquiv ℚ (0 : Fin 2)).injective; simpa [varSplitEquiv_X_self] using hq
    exact Ideal.mem_span_singleton.2 ⟨(varSplitEquiv ℚ (0 : Fin 2)).symm q, by
      linear_combination ha + congrArg (· * X 1) hqa⟩
  refine ⟨hgvd, fun ⟨_, hdeg⟩ ↦ ?_⟩
  rcases hdeg with htop | hrad
  · rw [hC, Ideal.eq_top_iff_one] at htop; obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 htop
    have hev := congrArg (eval (fun _ ↦ (0 : ℚ))) hq; simp at hev
  · rw [hN, Ideal.radical_bot_of_isReduced] at hrad
    exact X_ne_zero _ <| Ideal.mem_bot.1 <|
      hrad ▸ Ideal.le_radical (hC ▸ Ideal.mem_span_singleton_self _)
end GVDWitnesses
end MvPolynomial
end
