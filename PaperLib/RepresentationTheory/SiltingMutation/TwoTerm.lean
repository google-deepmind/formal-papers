module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic

import PaperLib.RepresentationTheory.SiltingMutation.Defs

/-!
# Two-Term Cochain and Homotopy Complexes

This module develops two-term cochain complexes $P_1 \xrightarrow{d} P_0$ concentrated in
cohomological degrees $-1$ and $0$ together with their boundedness, morphism, homotopy, and
mapping-cone calculus in both $\mathrm{Ch}(C)$ and the homotopy category $K(C)$.

## Main declarations

- `CochainComplex.IsTwoTerm`, `HomotopyCategory.IsTwoTerm`, `CochainComplex.IsTwoTerm.bounded`:
  two-term predicates, isomorphism invariance, and strict boundedness.
- `CochainComplex.twoTerm`, `CochainComplex.twoTermXNegOneIso`, `CochainComplex.twoTermXZeroIso`,
  `CochainComplex.bounded_twoTerm`, `CochainComplex.twoTermFNegOne`,
  `CochainComplex.twoTermFZero`, `CochainComplex.twoTermHom`: explicit two-term cochain complexes,
  degree identifications, boundedness, and cochain morphisms.
- `CochainComplex.nonempty_homotopy_twoTerm_iff`,
  `CochainComplex.nonempty_homotopy_twoTermHom_iff`: characterization of two-term homotopies by a
  single morphism $h : P_0 \to Q_1$.
- `CochainComplex.twoTermZeroIsoSingleZero`, `CochainComplex.mappingConeSingleZeroComponentIso`,
  `CochainComplex.mappingConeSingleZeroIso`: degree-$0$ and mapping-cone isomorphisms in
  $\mathrm{Ch}(C)$.
- `HomotopyCategory.twoTerm`, `HomotopyCategory.bounded_twoTerm`, `HomotopyCategory.twoTermHom`,
  `HomotopyCategory.twoTermHom_eq_iff`, `HomotopyCategory.twoTermHom_eq_zero_iff`,
  `HomotopyCategory.exists_twoTermHom`: two-term objects and morphisms in $K(C)$, membership in
  `TauCeti.HomotopyCategory.bounded`, and homotopy-equality / null-homotopy criteria.
- `HomotopyCategory.twoTermZeroIsoSingleZero`, `HomotopyCategory.mappingConeSingleZeroIso`,
  `HomotopyCategory.twoTermDistinguishedTriangle`: canonical isomorphisms and the distinguished
  triangle $P_1[0] \xrightarrow{f[0]} P_0[0] \to \mathrm{twoTerm}(f) \to P_1[0][1]$ in $K(C)$.
- `CochainComplex.twoTerm_id_int_d_ne_zero`, `CochainComplex.not_isTwoTerm_single_int_one`,
  `HomotopyCategory.isTwoTerm_single_int_zero`, `HomotopyCategory.not_isTwoTerm_single_int_one`,
  `CochainComplex.exists_nontrivial_cochainComplex_isTwoTerm`,
  `CochainComplex.exists_nontrivial_not_cochainComplex_isTwoTerm`,
  `HomotopyCategory.exists_nontrivial_homotopyCategory_isTwoTerm`,
  `HomotopyCategory.exists_nontrivial_not_homotopyCategory_isTwoTerm`: concrete `Mod-ℤ` propositions
  and domain-authentic witnesses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

namespace CochainComplex

section Predicate
variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- A cochain complex $K$ indexed by $\mathbb{Z}$ in a category with zero morphisms is *two-term* if
$K^i$ is a zero object for every $i \notin \{-1, 0\}$. -/
def IsTwoTerm (K : CochainComplex C ℤ) : Prop := ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K.X i)

/-- Propositional equality unfolding `CochainComplex.IsTwoTerm`. -/
lemma isTwoTerm_def (K : CochainComplex C ℤ) :
    K.IsTwoTerm = ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K.X i) := rfl

/-- A cochain complex `K` is two-term if and only if `K.X i` is zero for all `i ≠ -1` and
`i ≠ 0`. -/
@[simp, grind =] lemma isTwoTerm_iff (K : CochainComplex C ℤ) :
    K.IsTwoTerm ↔ ∀ i : ℤ, i ≠ -1 → i ≠ 0 → IsZero (K.X i) := Iff.rfl

/-- `CochainComplex.IsTwoTerm` is preserved along isomorphisms of cochain complexes. -/
lemma IsTwoTerm.of_iso {K L : CochainComplex C ℤ} (hK : K.IsTwoTerm) (e : K ≅ L) : L.IsTwoTerm :=
  fun i h1 h0 ↦ (hK i h1 h0).of_iso ((HomologicalComplex.eval C (.up ℤ) i).mapIso e.symm)

/-- Isomorphic cochain complexes satisfy `CochainComplex.IsTwoTerm` simultaneously. -/
lemma isTwoTerm_of_iso_iff {K L : CochainComplex C ℤ} (e : K ≅ L) : K.IsTwoTerm ↔ L.IsTwoTerm :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Every two-term cochain complex is strictly bounded below by $-1$. -/
lemma IsTwoTerm.isStrictlyGE {K : CochainComplex C ℤ} (hK : K.IsTwoTerm) : K.IsStrictlyGE (-1) :=
  (K.isStrictlyGE_iff (-1)).mpr fun i _ ↦ hK i (by omega) (by omega)

/-- Every two-term cochain complex is strictly bounded above by $0$. -/
lemma IsTwoTerm.isStrictlyLE {K : CochainComplex C ℤ} (hK : K.IsTwoTerm) : K.IsStrictlyLE 0 :=
  (K.isStrictlyLE_iff 0).mpr fun i _ ↦ hK i (by omega) (by omega)

/-- Every two-term cochain complex lies in `CochainComplex.bounded`. -/
lemma IsTwoTerm.bounded {K : CochainComplex C ℤ} (hK : K.IsTwoTerm) : CochainComplex.bounded C K :=
  (CochainComplex.bounded_iff C K).mpr ⟨-1, 0, hK.isStrictlyGE, hK.isStrictlyLE⟩
end Predicate

section Objects
variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The explicit two-term cochain complex $\cdots \to 0 \to P_1 \xrightarrow{d} P_0 \to 0 \to
\cdots$ concentrated in cohomological degrees $-1$ ($P_1$) and $0$ ($P_0$) in a category with zero
morphisms and a zero object. -/
noncomputable def twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : CochainComplex C ℤ where
  X i := if i = -1 then P₁ else if i = 0 then P₀ else 0
  d i j := if hi : i = -1 then
      if hj : j = 0 then eqToHom (ite_eq_left hi) ≫ d ≫ eqToHom (by subst hj; rfl) else 0
    else 0
  shape i j hij := by
    by_cases hi : i = -1 <;> by_cases hj : j = 0 <;>
      [exact (hij (by subst hi hj; rfl)).elim; simp [hi, hj]; simp [hi]; simp [hi]]
  d_comp_d' i j k _ _ := by by_cases hi : i = -1 <;> by_cases hj : j = 0 <;> simp [hi, hj]

/-- Definitional unfolding of `(CochainComplex.twoTerm d).X i`. -/
lemma twoTerm_X_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) (i : ℤ) :
    (twoTerm d).X i = if i = -1 then P₁ else if i = 0 then P₀ else 0 := rfl

/-- Definitional unfolding of `(CochainComplex.twoTerm d).d i j`. -/
lemma twoTerm_d_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) (i j : ℤ) : (twoTerm d).d i j =
      if hi : i = -1 then
        if hj : j = 0 then
          eqToHom ((twoTerm_X_def d i).trans (ite_eq_left hi)) ≫ d ≫
            eqToHom ((twoTerm_X_def d j).trans (by subst hj; rfl)).symm
        else 0
      else 0 := rfl

/-- The degree-`(-1)` object of `CochainComplex.twoTerm d` is `P₁`. -/
@[simp, grind =] lemma twoTerm_X_neg_one {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).X (-1) = P₁ := rfl

/-- The degree-`0` object of `CochainComplex.twoTerm d` is `P₀`. -/
@[simp, grind =] lemma twoTerm_X_zero {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).X 0 = P₀ := rfl

/-- Outside degrees `-1` and `0`, `(CochainComplex.twoTerm d).X i` equals `0`. -/
lemma twoTerm_X_of_ne {P₁ P₀ : C} (d : P₁ ⟶ P₀) {i : ℤ} (h1 : i ≠ -1) (h0 : i ≠ 0) :
    (twoTerm d).X i = 0 := by simp [twoTerm_X_def, h1, h0]

/-- Canonical identification $\mathrm{twoTerm}(d)^{-1} \cong P_1$. -/
noncomputable def twoTermXNegOneIso {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).X (-1) ≅ P₁ :=
  eqToIso (twoTerm_X_neg_one d)

/-- Canonical identification $\mathrm{twoTerm}(d)^0 \cong P_0$. -/
noncomputable def twoTermXZeroIso {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).X 0 ≅ P₀ :=
  eqToIso (twoTerm_X_zero d)

/-- Definitional unfolding of `CochainComplex.twoTermXNegOneIso`. -/
lemma twoTermXNegOneIso_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    twoTermXNegOneIso d = eqToIso (twoTerm_X_neg_one d) := rfl

/-- Definitional unfolding of `CochainComplex.twoTermXZeroIso`. -/
lemma twoTermXZeroIso_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    twoTermXZeroIso d = eqToIso (twoTerm_X_zero d) := rfl

/-- Forward morphism of `CochainComplex.twoTermXNegOneIso d`. -/
@[simp, grind =] lemma twoTermXNegOneIso_hom {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (twoTermXNegOneIso d).hom = eqToHom (twoTerm_X_neg_one d) := rfl

/-- Inverse morphism of `CochainComplex.twoTermXNegOneIso d`. -/
@[simp, grind =] lemma twoTermXNegOneIso_inv {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (twoTermXNegOneIso d).inv = eqToHom (twoTerm_X_neg_one d).symm := rfl

/-- Forward morphism of `CochainComplex.twoTermXZeroIso d`. -/
@[simp, grind =] lemma twoTermXZeroIso_hom {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (twoTermXZeroIso d).hom = eqToHom (twoTerm_X_zero d) := rfl

/-- Inverse morphism of `CochainComplex.twoTermXZeroIso d`. -/
@[simp, grind =] lemma twoTermXZeroIso_inv {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    (twoTermXZeroIso d).inv = eqToHom (twoTerm_X_zero d).symm := rfl

/-- Explicit formula for the degree `-1 → 0` differential of `CochainComplex.twoTerm d`. -/
@[simp, grind =] lemma twoTerm_d_neg_one_zero_eq {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).d (-1) 0 =
      eqToHom (twoTerm_X_neg_one d) ≫ d ≫ eqToHom (twoTerm_X_zero d).symm := rfl

/-- Outside degrees $-1$ and $0$, every term of `CochainComplex.twoTerm` $d$ is a zero object. -/
lemma isZero_twoTerm_X_of_ne {P₁ P₀ : C} (d : P₁ ⟶ P₀) {i : ℤ} (h1 : i ≠ -1) (h0 : i ≠ 0) :
    IsZero ((twoTerm d).X i) := (isZero_zero C).of_iso (eqToIso (twoTerm_X_of_ne d h1 h0))

/-- Every explicit `CochainComplex.twoTerm` $d$ satisfies `CochainComplex.IsTwoTerm`. -/
lemma isTwoTerm_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsTwoTerm :=
  fun _ h1 h0 ↦ isZero_twoTerm_X_of_ne d h1 h0

/-- `CochainComplex.twoTerm` $d$ is strictly bounded below by $-1$. -/
theorem isStrictlyGE_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsStrictlyGE (-1) :=
  (isTwoTerm_twoTerm d).isStrictlyGE

/-- Typeclass instance witnessing `(twoTerm d).IsStrictlyGE (-1)`. -/
instance instIsStrictlyGETwoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsStrictlyGE (-1) :=
  isStrictlyGE_twoTerm d

/-- `CochainComplex.twoTerm` $d$ is strictly bounded above by $0$. -/
theorem isStrictlyLE_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsStrictlyLE 0 :=
  (isTwoTerm_twoTerm d).isStrictlyLE

/-- Typeclass instance witnessing `(twoTerm d).IsStrictlyLE 0`. -/
instance instIsStrictlyLETwoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsStrictlyLE 0 :=
  isStrictlyLE_twoTerm d

/-- Every explicit two-term cochain complex lies in `CochainComplex.bounded`. -/
theorem bounded_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : CochainComplex.bounded C (twoTerm d) :=
  (isTwoTerm_twoTerm d).bounded

/-- Degree $(-1)$ component $P_1 \to Q_1$ of a morphism between explicit two-term complexes. -/
noncomputable def twoTermFNegOne {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : P₁ ⟶ Q₁ :=
  (twoTermXNegOneIso dP).inv ≫ φ.f (-1) ≫ (twoTermXNegOneIso dQ).hom

/-- Degree $0$ component $P_0 \to Q_0$ of a morphism between explicit two-term complexes. -/
noncomputable def twoTermFZero {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : P₀ ⟶ Q₀ :=
  (twoTermXZeroIso dP).inv ≫ φ.f 0 ≫ (twoTermXZeroIso dQ).hom

/-- Definitional unfolding of `CochainComplex.twoTermFNegOne`. -/
lemma twoTermFNegOne_def {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) :
    twoTermFNegOne φ = (twoTermXNegOneIso dP).inv ≫ φ.f (-1) ≫ (twoTermXNegOneIso dQ).hom := rfl

/-- Definitional unfolding of `CochainComplex.twoTermFZero`. -/
lemma twoTermFZero_def {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) :
    twoTermFZero φ = (twoTermXZeroIso dP).inv ≫ φ.f 0 ≫ (twoTermXZeroIso dQ).hom := rfl

/-- Compatibility of `CochainComplex.twoTermFNegOne` with composition. -/
@[simp, grind =]
lemma twoTermFNegOne_comp {P₁ P₀ Q₁ Q₀ R₁ R₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀} {dR : R₁ ⟶ R₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) (ψ : twoTerm dQ ⟶ twoTerm dR) :
    twoTermFNegOne (φ ≫ ψ) = twoTermFNegOne φ ≫ twoTermFNegOne ψ := by
  simp only [twoTermFNegOne_def, HomologicalComplex.comp_f, Category.assoc, Iso.hom_inv_id_assoc]

/-- Compatibility of `CochainComplex.twoTermFZero` with composition. -/
@[simp, grind =]
lemma twoTermFZero_comp {P₁ P₀ Q₁ Q₀ R₁ R₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀} {dR : R₁ ⟶ R₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) (ψ : twoTerm dQ ⟶ twoTerm dR) :
    twoTermFZero (φ ≫ ψ) = twoTermFZero φ ≫ twoTermFZero ψ := by
  simp only [twoTermFZero_def, HomologicalComplex.comp_f, Category.assoc, Iso.hom_inv_id_assoc]

/-- Square commutativity $d_P \gg \varphi^0 = \varphi^{-1} \gg d_Q$ for a two-term morphism. -/
lemma twoTermF_comm {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : dP ≫ twoTermFZero φ = twoTermFNegOne φ ≫ dQ := by
  have hc := (twoTermXNegOneIso dP).inv ≫= (φ.comm (-1) 0).symm =≫ (twoTermXZeroIso dQ).hom
  simpa [twoTermFNegOne, twoTermFZero, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    -twoTerm_X_neg_one, -twoTerm_X_zero] using hc

/-- Construct a cochain morphism $\mathrm{twoTerm}(d_P) \to \mathrm{twoTerm}(d_Q)$ from morphisms
$f_1 : P_1 \to Q_1$ (degree $-1$) and $f_0 : P_0 \to Q_0$ (degree $0$) satisfying $d_P \gg f_0 = f_1
\gg d_Q$. -/
noncomputable def twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) : twoTerm dP ⟶ twoTerm dQ where
  f i := if hi1 : i = -1 then
      eqToHom ((congrArg (twoTerm dP).X hi1).trans (twoTerm_X_neg_one dP)) ≫ f₁ ≫
        eqToHom ((congrArg (twoTerm dQ).X hi1).trans (twoTerm_X_neg_one dQ)).symm
    else if hi0 : i = 0 then
      eqToHom ((congrArg (twoTerm dP).X hi0).trans (twoTerm_X_zero dP)) ≫ f₀ ≫
        eqToHom ((congrArg (twoTerm dQ).X hi0).trans (twoTerm_X_zero dQ)).symm
    else 0
  comm' i j hij := by
    have hj : i + 1 = j := hij
    by_cases hi1 : i = -1
    · subst hi1; obtain rfl : j = 0 := by omega
      have hne : ¬((0 : ℤ) = -1) := by omega
      simp only [dite_true, hne, dite_false, twoTerm_d_neg_one_zero_eq, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc f₁ dQ, ← hcomm, Category.assoc]
    · by_cases hi0 : i = 0
      · subst hi0; obtain rfl : j = 1 := by omega
        exact (isZero_twoTerm_X_of_ne dQ (by omega) (by omega)).eq_of_tgt _ _
      · exact (isZero_twoTerm_X_of_ne dP hi1 hi0).eq_of_src _ _

/-- Definitional degree-`i` unfolding of `CochainComplex.twoTermHom`. -/
lemma twoTermHom_def {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) (i : ℤ) :
    (twoTermHom dP dQ f₁ f₀ hcomm).f i =
      if hi1 : i = -1 then
        eqToHom ((congrArg (twoTerm dP).X hi1).trans (twoTerm_X_neg_one dP)) ≫ f₁ ≫
          eqToHom ((congrArg (twoTerm dQ).X hi1).trans (twoTerm_X_neg_one dQ)).symm
      else if hi0 : i = 0 then
        eqToHom ((congrArg (twoTerm dP).X hi0).trans (twoTerm_X_zero dP)) ≫ f₀ ≫
          eqToHom ((congrArg (twoTerm dQ).X hi0).trans (twoTerm_X_zero dQ)).symm
      else 0 := rfl

/-- The degree-`(-1)` component of `CochainComplex.twoTermHom dP dQ f₁ f₀ hcomm` is `f₁`. -/
@[simp, grind =] lemma twoTermFNegOne_twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) :
    twoTermFNegOne (twoTermHom dP dQ f₁ f₀ hcomm) = f₁ := by
  simp [twoTermFNegOne, twoTermHom, eqToHom_trans_assoc, eqToHom_trans, -twoTerm_X_neg_one]

/-- The degree-`0` component of `CochainComplex.twoTermHom dP dQ f₁ f₀ hcomm` is `f₀`. -/
@[simp, grind =] lemma twoTermFZero_twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) :
    twoTermFZero (twoTermHom dP dQ f₁ f₀ hcomm) = f₀ := by
  have hne : ¬((0 : ℤ) = -1) := by omega
  simp [twoTermFZero, twoTermHom, hne, eqToHom_trans_assoc, eqToHom_trans, -twoTerm_X_zero]

/-- Two morphisms between explicit two-term cochain complexes agree whenever their degree-$(-1)$ and
degree-$0$ components agree. -/
lemma twoTerm_hom_ext {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    {φ ψ : twoTerm dP ⟶ twoTerm dQ}
    (h1 : twoTermFNegOne φ = twoTermFNegOne ψ) (h0 : twoTermFZero φ = twoTermFZero ψ) : φ = ψ := by
  ext i
  by_cases hi1 : i = -1
  · subst hi1
    have h1' := (twoTermXNegOneIso dP).hom ≫= h1 =≫ (twoTermXNegOneIso dQ).inv
    rw [twoTermFNegOne_def, twoTermFNegOne_def] at h1'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h1'
  · by_cases hi0 : i = 0
    · subst hi0
      have h0' := (twoTermXZeroIso dP).hom ≫= h0 =≫ (twoTermXZeroIso dQ).inv
      rw [twoTermFZero_def, twoTermFZero_def] at h0'
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h0'
    · exact (isZero_twoTerm_X_of_ne dP hi1 hi0).eq_of_src _ _

/-- Every morphism between explicit two-term cochain complexes is reconstructed from its
degree-$(-1)$ and degree-$0$ components via `CochainComplex.twoTermHom`. -/
lemma eq_twoTermHom {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀} (φ : twoTerm dP ⟶ twoTerm dQ) :
    φ = twoTermHom dP dQ (twoTermFNegOne φ) (twoTermFZero φ) (twoTermF_comm φ) :=
  twoTerm_hom_ext (twoTermFNegOne_twoTermHom ..).symm (twoTermFZero_twoTermHom ..).symm

/-- `CochainComplex.twoTermHom` sends the identity pair `(𝟙 P₁, 𝟙 P₀)` to `𝟙 (twoTerm dP)`. -/
@[simp, grind =] lemma twoTermHom_id {P₁ P₀ : C} (dP : P₁ ⟶ P₀) :
    twoTermHom dP dP (𝟙 P₁) (𝟙 P₀) (by rw [Category.comp_id, Category.id_comp]) =
      𝟙 (twoTerm dP) := by
  refine twoTerm_hom_ext ?_ ?_
  · rw [twoTermFNegOne_twoTermHom, twoTermFNegOne_def, HomologicalComplex.id_f, Category.id_comp,
      Iso.inv_hom_id]
  · rw [twoTermFZero_twoTermHom, twoTermFZero_def, HomologicalComplex.id_f, Category.id_comp,
      Iso.inv_hom_id]

/-- `CochainComplex.twoTermHom` sends `(0, 0)` to the zero morphism. -/
@[simp, grind =] lemma twoTermHom_zero {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) :
    twoTermHom dP dQ 0 0 (by rw [comp_zero, zero_comp]) = 0 := by
  have hz (i : ℤ) : (0 : twoTerm dP ⟶ twoTerm dQ).f i = 0 := rfl
  refine twoTerm_hom_ext ?_ ?_
  · rw [twoTermFNegOne_twoTermHom, twoTermFNegOne_def, hz, zero_comp, comp_zero]
  · rw [twoTermFZero_twoTermHom, twoTermFZero_def, hz, zero_comp, comp_zero]

/-- Composition of two `CochainComplex.twoTermHom` morphisms is `twoTermHom` of the composite
components. -/
@[simp, grind =]
lemma twoTermHom_comp {P₁ P₀ Q₁ Q₀ R₁ R₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (dR : R₁ ⟶ R₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : Q₁ ⟶ R₁) (g₀ : Q₀ ⟶ R₀) (hg : dQ ≫ g₀ = g₁ ≫ dR) :
    twoTermHom dP dQ f₁ f₀ hf ≫ twoTermHom dQ dR g₁ g₀ hg =
      twoTermHom dP dR (f₁ ≫ g₁) (f₀ ≫ g₀)
        (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) := by
  apply twoTerm_hom_ext <;> simp
end Objects

section Preadditive
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- Additivity of `CochainComplex.twoTermFNegOne`. -/
@[simp, grind =] lemma twoTermFNegOne_add {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ ψ : twoTerm dP ⟶ twoTerm dQ) :
    twoTermFNegOne (φ + ψ) = twoTermFNegOne φ + twoTermFNegOne ψ := by
  rw [twoTermFNegOne_def, twoTermFNegOne_def, twoTermFNegOne_def, HomologicalComplex.add_f_apply,
    Preadditive.add_comp, Preadditive.comp_add]

/-- Additivity of `CochainComplex.twoTermFZero`. -/
@[simp, grind =] lemma twoTermFZero_add {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ ψ : twoTerm dP ⟶ twoTerm dQ) : twoTermFZero (φ + ψ) = twoTermFZero φ + twoTermFZero ψ := by
  rw [twoTermFZero_def, twoTermFZero_def, twoTermFZero_def, HomologicalComplex.add_f_apply,
    Preadditive.add_comp, Preadditive.comp_add]

/-- Compatibility of `CochainComplex.twoTermFNegOne` with negation. -/
@[simp, grind =] lemma twoTermFNegOne_neg {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : twoTermFNegOne (-φ) = -twoTermFNegOne φ := by
  rw [twoTermFNegOne_def, twoTermFNegOne_def, HomologicalComplex.neg_f_apply, Preadditive.neg_comp,
    Preadditive.comp_neg]

/-- Compatibility of `CochainComplex.twoTermFZero` with negation. -/
@[simp, grind =] lemma twoTermFZero_neg {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : twoTermFZero (-φ) = -twoTermFZero φ := by
  rw [twoTermFZero_def, twoTermFZero_def, HomologicalComplex.neg_f_apply, Preadditive.neg_comp,
    Preadditive.comp_neg]

/-- Additivity of `CochainComplex.twoTermHom`. -/
@[simp, grind =] lemma twoTermHom_add {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf + twoTermHom dP dQ g₁ g₀ hg =
      twoTermHom dP dQ (f₁ + g₁) (f₀ + g₀)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, hf, hg]) := by
  apply twoTerm_hom_ext <;> simp

/-- Negation of `CochainComplex.twoTermHom`. -/
@[simp, grind =] lemma twoTermHom_neg {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) : -twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (-f₁) (-f₀) (by rw [Preadditive.comp_neg, Preadditive.neg_comp, hf]) := by
  apply twoTerm_hom_ext <;> simp

/-- Subtraction of `CochainComplex.twoTermHom` morphisms. -/
@[simp, grind =] lemma twoTermHom_sub {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf - twoTermHom dP dQ g₁ g₀ hg =
      twoTermHom dP dQ (f₁ - g₁) (f₀ - g₀)
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, hf, hg]) := by
  rw [sub_eq_add_neg, twoTermHom_neg, twoTermHom_add]
  congr 1 <;> exact (sub_eq_add_neg _ _).symm

/-- Scalar linearity of `CochainComplex.twoTermFNegOne`. -/
@[simp, grind =] lemma twoTermFNegOne_smul {K : Type*} [Semiring K] [Linear K C] {P₁ P₀ Q₁ Q₀ : C}
    {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀} (c : K) (φ : twoTerm dP ⟶ twoTerm dQ) :
    twoTermFNegOne (c • φ) = c • twoTermFNegOne φ := by
  rw [twoTermFNegOne_def, twoTermFNegOne_def, HomologicalComplex.smul_f_apply, Linear.smul_comp,
    Linear.comp_smul]

/-- Scalar linearity of `CochainComplex.twoTermFZero`. -/
@[simp, grind =] lemma twoTermFZero_smul {K : Type*} [Semiring K] [Linear K C] {P₁ P₀ Q₁ Q₀ : C}
    {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀} (c : K) (φ : twoTerm dP ⟶ twoTerm dQ) :
    twoTermFZero (c • φ) = c • twoTermFZero φ := by
  rw [twoTermFZero_def, twoTermFZero_def, HomologicalComplex.smul_f_apply, Linear.smul_comp,
    Linear.comp_smul]

/-- Scalar multiplication of `CochainComplex.twoTermHom`. -/
@[simp, grind =] lemma twoTermHom_smul {K : Type*} [Semiring K] [Linear K C] {P₁ P₀ Q₁ Q₀ : C}
    (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (c : K) (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    c • twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (c • f₁) (c • f₀) (by rw [Linear.comp_smul, Linear.smul_comp, hf]) := by
  apply twoTerm_hom_ext <;> simp

private noncomputable def twoTermHomotopyMk {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    {φ ψ : twoTerm dP ⟶ twoTerm dQ} (h : P₀ ⟶ Q₁)
    (h1 : twoTermFNegOne φ = dP ≫ h + twoTermFNegOne ψ)
    (h0 : twoTermFZero φ = h ≫ dQ + twoTermFZero ψ) : Homotopy φ ψ where
  hom i j := if hi : i = 0 then
      if hj : j = -1 then
        eqToHom ((congrArg (twoTerm dP).X hi).trans (twoTerm_X_zero dP)) ≫ h ≫
          eqToHom ((congrArg (twoTerm dQ).X hj).trans (twoTerm_X_neg_one dQ)).symm
      else 0
    else 0
  zero i j hij := by
    by_cases hi : i = 0 <;> by_cases hj : j = -1 <;>
      [exact (hij (by subst hi hj; rfl)).elim; simp [hi, hj]; simp [hi]; simp [hi]]
  comm i := by
    by_cases hi1 : i = -1
    · subst hi1
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp)]
      have hne1 : ¬((-1 : ℤ) = 0) := by omega
      simp only [hne1, dite_false, zero_comp, add_zero, dite_true]
      have h1' := (twoTermXNegOneIso dP).hom ≫= h1 =≫ (twoTermXNegOneIso dQ).inv
      rw [twoTermFNegOne_def, twoTermFNegOne_def, Preadditive.add_comp, Preadditive.comp_add] at h1'
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h1'
      rw [h1', twoTerm_d_neg_one_zero_eq, twoTermXNegOneIso_hom, twoTermXNegOneIso_inv]
      congr 1; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · by_cases hi0 : i = 0
      · subst hi0
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
        have hne1 : ¬((1 : ℤ) = 0) := by omega
        simp only [hne1, dite_false, comp_zero, zero_add, dite_true]
        have hc := (twoTermXZeroIso dP).hom ≫= h0 =≫ (twoTermXZeroIso dQ).inv
        rw [twoTermFZero_def, twoTermFZero_def, Preadditive.add_comp, Preadditive.comp_add] at hc
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at hc
        rw [hc, twoTerm_d_neg_one_zero_eq, twoTermXZeroIso_hom, twoTermXZeroIso_inv]
        congr 1; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · exact (isZero_twoTerm_X_of_ne dP hi1 hi0).eq_of_src _ _

/-- Two morphisms between two-term cochain complexes are homotopic if and only if they differ by a
single degree-$0$-to-$(-1)$ homotopy $h : P_0 \to Q_1$. -/
theorem nonempty_homotopy_twoTerm_iff {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ ψ : twoTerm dP ⟶ twoTerm dQ) : Nonempty (Homotopy φ ψ) ↔
      ∃ h : P₀ ⟶ Q₁, twoTermFNegOne φ = dP ≫ h + twoTermFNegOne ψ ∧
        twoTermFZero φ = h ≫ dQ + twoTermFZero ψ := by
  refine ⟨?_, fun ⟨h, h1, h0⟩ ↦ ⟨twoTermHomotopyMk h h1 h0⟩⟩
  rintro ⟨H⟩
  let h : P₀ ⟶ Q₁ := (twoTermXZeroIso dP).inv ≫ H.hom 0 (-1) ≫ (twoTermXNegOneIso dQ).hom
  refine ⟨h, ?_, ?_⟩
  · have hc := (twoTermXNegOneIso dP).inv ≫= H.comm (-1) =≫ (twoTermXNegOneIso dQ).hom
    have hz : H.hom (-1) (-2) ≫ (twoTerm dQ).d (-2) (-1) = 0 :=
      (isZero_twoTerm_X_of_ne dQ (i := -2) (by omega) (by omega)).eq_of_src
        ((twoTerm dQ).d (-2) (-1)) 0 ▸ comp_zero
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-2) (-1) by simp),
      hz, add_zero, twoTerm_d_neg_one_zero_eq, Preadditive.add_comp, Preadditive.comp_add] at hc
    simpa [twoTermFNegOne, h, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      -twoTerm_X_neg_one, -twoTerm_X_zero] using hc
  · have hc := (twoTermXZeroIso dP).inv ≫= H.comm 0 =≫ (twoTermXZeroIso dQ).hom
    have hz : (twoTerm dP).d 0 1 ≫ H.hom 1 0 = 0 :=
      (isZero_twoTerm_X_of_ne dP (i := 1) (by omega) (by omega)).eq_of_tgt
        ((twoTerm dP).d 0 1) 0 ▸ zero_comp
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      hz, zero_add, twoTerm_d_neg_one_zero_eq, Preadditive.add_comp, Preadditive.comp_add] at hc
    simpa [twoTermFZero, h, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      -twoTerm_X_neg_one, -twoTerm_X_zero] using hc

/-- Characterization of homotopy between two explicit `CochainComplex.twoTermHom` morphisms. -/
theorem nonempty_homotopy_twoTermHom_iff {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    Nonempty (Homotopy (twoTermHom dP dQ f₁ f₀ hf) (twoTermHom dP dQ g₁ g₀ hg)) ↔
      ∃ h : P₀ ⟶ Q₁, f₁ = dP ≫ h + g₁ ∧ f₀ = h ≫ dQ + g₀ := by
  simpa using nonempty_homotopy_twoTerm_iff
    (twoTermHom dP dQ f₁ f₀ hf) (twoTermHom dP dQ g₁ g₀ hg)

/-- Every term outside degree $0$ of $\mathrm{twoTerm}(0 : 0 \to P_0)$ is a zero object. -/
lemma isZero_twoTerm_zero_of_ne_zero (P₀ : C) {i : ℤ} (hi0 : i ≠ 0) :
    IsZero ((twoTerm (0 : (0 : C) ⟶ P₀)).X i) := by
  by_cases hi1 : i = -1
  · subst hi1; exact (isZero_zero C).of_iso (twoTermXNegOneIso _)
  · exact isZero_twoTerm_X_of_ne (0 : (0 : C) ⟶ P₀) hi1 hi0

/-- Canonical cochain isomorphism identifying $\mathrm{twoTerm}(0 : 0 \to P_0)$ with $P_0[0]$. -/
noncomputable def twoTermZeroIsoSingleZero (P₀ : C) :
    twoTerm (0 : (0 : C) ⟶ P₀) ≅ (singleFunctor C 0).obj P₀ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦
      if hi0 : i = 0 then
        eqToIso ((congrArg (twoTerm (0 : (0 : C) ⟶ P₀)).X hi0).trans (twoTerm_X_zero _)) ≪≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).symm ≪≫
          eqToIso (congrArg ((singleFunctor C 0).obj P₀).X hi0.symm) else
        (isZero_twoTerm_zero_of_ne_zero P₀ hi0).iso
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₀ i hi0)) (fun i j hij ↦ by
      rw [singleFunctor_obj_d, comp_zero]
      by_cases hi0 : i = 0
      · subst hi0; have hj0 : j ≠ 0 := by change (0 : ℤ) + 1 = j at hij; omega
        exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₀ j hj0).eq_of_tgt _ _
      · exact (isZero_twoTerm_zero_of_ne_zero P₀ hi0).eq_of_src _ _)

/-- Definitional degree-`i` unfolding of `(CochainComplex.twoTermZeroIsoSingleZero P₀).hom.f i`. -/
lemma twoTermZeroIsoSingleZero_hom_f_def (P₀ : C) (i : ℤ) : (twoTermZeroIsoSingleZero P₀).hom.f i =
      if hi0 : i = 0 then
        eqToHom ((congrArg (twoTerm (0 : (0 : C) ⟶ P₀)).X hi0).trans (twoTerm_X_zero _)) ≫
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).inv ≫
          eqToHom (congrArg ((singleFunctor C 0).obj P₀).X hi0.symm) else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp [twoTermZeroIsoSingleZero, -twoTerm_X_zero]
  · simp only [hi0, dite_false]; exact (isZero_twoTerm_zero_of_ne_zero P₀ hi0).eq_of_src _ _

/-- The degree-`(-1)` forward component of `CochainComplex.twoTermZeroIsoSingleZero P₀` is `0`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_hom_f_neg_one (P₀ : C) :
    (twoTermZeroIsoSingleZero P₀).hom.f (-1) = 0 :=
  (isZero_twoTerm_zero_of_ne_zero P₀ (by omega)).eq_of_src _ _

/-- The degree-`(-1)` inverse component of `CochainComplex.twoTermZeroIsoSingleZero P₀` is `0`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_inv_f_neg_one (P₀ : C) :
    (twoTermZeroIsoSingleZero P₀).inv.f (-1) = 0 :=
  (isZero_twoTerm_zero_of_ne_zero P₀ (by omega)).eq_of_tgt _ _

/-- The degree-`0` forward component of `CochainComplex.twoTermZeroIsoSingleZero P₀`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_hom_f_zero (P₀ : C) :
    (twoTermZeroIsoSingleZero P₀).hom.f 0 =
      eqToHom (twoTerm_X_zero (0 : (0 : C) ⟶ P₀)) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).inv := by
  simp [twoTermZeroIsoSingleZero, -twoTerm_X_zero]

/-- The degree-`0` inverse component of `CochainComplex.twoTermZeroIsoSingleZero P₀`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_inv_f_zero (P₀ : C) :
    (twoTermZeroIsoSingleZero P₀).inv.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).hom ≫
        eqToHom (twoTerm_X_zero (0 : (0 : C) ⟶ P₀)).symm := by
  simp [twoTermZeroIsoSingleZero, -twoTerm_X_zero]
end Preadditive

section MappingCone
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Outside degrees $-1$ and $0$, the mapping cone of $f[0]$ has zero terms. -/
lemma isZero_mappingCone_single_of_ne {P₁ P₀ : C} (f : P₁ ⟶ P₀)
    {i : ℤ} (hi1 : i ≠ -1) (hi0 : i ≠ 0) :
    IsZero ((mappingCone ((singleFunctor C 0).map f)).X i) := (mappingCone.isZero_X_iff _ _).mpr
    ⟨HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₁ (i + 1) (by omega),
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₀ i hi0⟩

/-- Canonical degree-$i$ component isomorphism between the mapping cone of a degree-$0$ morphism $f
: P_1 \to P_0$ and `CochainComplex.twoTerm` $f$. -/
noncomputable def mappingConeSingleZeroComponentIso {P₁ P₀ : C} (f : P₁ ⟶ P₀) (i : ℤ) :
    (mappingCone ((singleFunctor C 0).map f)).X i ≅ (twoTerm f).X i :=
  let φ := (singleFunctor C 0).map f
  let e₁ : ((singleFunctor C 0).obj P₁).X 0 ≅ (twoTerm f).X (-1) :=
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁ ≪≫ (twoTermXNegOneIso f).symm
  let e₀ : ((singleFunctor C 0).obj P₀).X 0 ≅ (twoTerm f).X 0 :=
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀ ≪≫ (twoTermXZeroIso f).symm
  if hi1 : i = -1 then
    eqToIso (congrArg (mappingCone φ).X hi1) ≪≫
      { hom := (mappingCone.fst φ).val.v (-1) 0 rfl ≫ e₁.hom
        inv := e₁.inv ≫ (mappingCone.inl φ).v 0 (-1) rfl
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc e₁.hom, e₁.hom_inv_id, Category.id_comp]
          have hsnd : (mappingCone.snd φ).v (-1) (-1) (add_zero (-1)) = 0 :=
            (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₀ (-1) (by omega)).eq_of_tgt _ _
          simpa [hsnd] using mappingCone.id_X φ (-1) 0 rfl
        inv_hom_id := by rw [Category.assoc, ← Category.assoc ((mappingCone.inl φ).v 0 (-1) rfl),
            mappingCone.inl_v_fst_v φ 0 (-1) rfl, Category.id_comp, e₁.inv_hom_id] } ≪≫
      eqToIso (congrArg (twoTerm f).X hi1.symm)
  else if hi0 : i = 0 then
    eqToIso (congrArg (mappingCone φ).X hi0) ≪≫
      { hom := (mappingCone.snd φ).v 0 0 (add_zero 0) ≫ e₀.hom
        inv := e₀.inv ≫ (mappingCone.inr φ).f 0
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc e₀.hom, e₀.hom_inv_id, Category.id_comp]
          have hfst : (mappingCone.fst φ).val.v 0 1 rfl = 0 :=
            (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 P₁ 1 (by omega)).eq_of_tgt _ _
          simpa [hfst] using mappingCone.id_X φ 0 1 rfl
        inv_hom_id := by rw [Category.assoc, ← Category.assoc ((mappingCone.inr φ).f 0),
            mappingCone.inr_f_snd_v φ 0, Category.id_comp, e₀.inv_hom_id] } ≪≫
      eqToIso (congrArg (twoTerm f).X hi0.symm)
  else
    (isZero_mappingCone_single_of_ne f hi1 hi0).iso (isZero_twoTerm_X_of_ne f hi1 hi0)

/-- Definitional unfolding of `(CochainComplex.mappingConeSingleZeroComponentIso f i).hom`. -/
lemma mappingConeSingleZeroComponentIso_def {P₁ P₀ : C} (f : P₁ ⟶ P₀) (i : ℤ) :
    (mappingConeSingleZeroComponentIso f i).hom =
      if hi1 : i = -1 then
        eqToHom (congrArg (mappingCone ((singleFunctor C 0).map f)).X hi1) ≫
          ((mappingCone.fst ((singleFunctor C 0).map f)).val.v (-1) 0 rfl ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁ ≪≫ (twoTermXNegOneIso f).symm).hom) ≫
          eqToHom (congrArg (twoTerm f).X hi1.symm) else if hi0 : i = 0 then
        eqToHom (congrArg (mappingCone ((singleFunctor C 0).map f)).X hi0) ≫
          ((mappingCone.snd ((singleFunctor C 0).map f)).v 0 0 (add_zero 0) ≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀ ≪≫ (twoTermXZeroIso f).symm).hom) ≫
          eqToHom (congrArg (twoTerm f).X hi0.symm) else 0 := by
  by_cases hi1 : i = -1
  · subst hi1; simp [mappingConeSingleZeroComponentIso, Category.assoc, -twoTerm_X_neg_one]
  · by_cases hi0 : i = 0
    · subst hi0; have hne : ¬((0 : ℤ) = -1) := by omega
      simp [mappingConeSingleZeroComponentIso, hne, Category.assoc, -twoTerm_X_zero]
    · simp only [hi1, hi0, dite_false]
      exact (isZero_mappingCone_single_of_ne f hi1 hi0).eq_of_src _ _

/-- Forward morphism of `CochainComplex.mappingConeSingleZeroComponentIso f (-1)`. -/
@[simp, grind =] lemma mappingConeSingleZeroComponentIso_hom_neg_one {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroComponentIso f (-1)).hom =
      (mappingCone.fst ((singleFunctor C 0).map f)).val.v (-1) 0 rfl ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁).hom ≫
          eqToHom (twoTerm_X_neg_one f).symm := by
  simp [mappingConeSingleZeroComponentIso, -twoTerm_X_neg_one]

/-- Inverse morphism of `CochainComplex.mappingConeSingleZeroComponentIso f (-1)`. -/
@[simp, grind =] lemma mappingConeSingleZeroComponentIso_inv_neg_one {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroComponentIso f (-1)).inv =
      eqToHom (twoTerm_X_neg_one f) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁).inv ≫
          (mappingCone.inl ((singleFunctor C 0).map f)).v 0 (-1) rfl := by
  simp [mappingConeSingleZeroComponentIso, -twoTerm_X_neg_one]

/-- Forward morphism of `CochainComplex.mappingConeSingleZeroComponentIso f 0`. -/
@[simp, grind =] lemma mappingConeSingleZeroComponentIso_hom_zero {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroComponentIso f 0).hom =
      (mappingCone.snd ((singleFunctor C 0).map f)).v 0 0 (add_zero 0) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).hom ≫
          eqToHom (twoTerm_X_zero f).symm := by
  have hne : ¬((0 : ℤ) = -1) := by omega
  simp [mappingConeSingleZeroComponentIso, hne, -twoTerm_X_zero]

/-- Inverse morphism of `CochainComplex.mappingConeSingleZeroComponentIso f 0`. -/
@[simp, grind =] lemma mappingConeSingleZeroComponentIso_inv_zero {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroComponentIso f 0).inv =
      eqToHom (twoTerm_X_zero f) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).inv ≫
          (mappingCone.inr ((singleFunctor C 0).map f)).f 0 := by
  have hne : ¬((0 : ℤ) = -1) := by omega
  simp [mappingConeSingleZeroComponentIso, hne, -twoTerm_X_zero]

/-- Differential compatibility for `CochainComplex.mappingConeSingleZeroComponentIso`. -/
lemma mappingConeSingleZeroComponentIso_comm {P₁ P₀ : C} (f : P₁ ⟶ P₀) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) :
    (mappingConeSingleZeroComponentIso f i).hom ≫ (twoTerm f).d i j =
      (mappingCone ((singleFunctor C 0).map f)).d i j ≫
        (mappingConeSingleZeroComponentIso f j).hom := by
  let φ := (singleFunctor C 0).map f
  have hj : i + 1 = j := hij
  by_cases hi1 : i = -1
  · subst hi1; obtain rfl : j = 0 := by omega
    simp only [mappingConeSingleZeroComponentIso_hom_neg_one,
      mappingConeSingleZeroComponentIso_hom_zero]
    apply mappingCone.ext_from φ 0 (-1) rfl
    · rw [mappingCone.inl_v_d_assoc φ 0 (-1) 1 rfl rfl]
      have hd1 : ((singleFunctor C 0).obj P₁).d 0 1 = 0 := rfl
      rw [hd1, zero_comp, sub_zero]; symm
      rw [Category.assoc, ← Category.assoc ((mappingCone.inr φ).f 0),
        mappingCone.inr_f_snd_v φ 0, Category.id_comp,
        ← Category.assoc ((mappingCone.inl φ).v 0 (-1) rfl),
        ← Category.assoc ((mappingCone.inl φ).v 0 (-1) rfl),
        mappingCone.inl_v_fst_v φ 0 (-1) rfl, Category.id_comp, twoTerm_d_neg_one_zero_eq]
      have hmap := (HomologicalComplex.single_map_f_self (.up ℤ) 0 f =≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).hom) =≫ eqToHom (twoTerm_X_zero f).symm
      simp only [Category.assoc, Iso.inv_hom_id_assoc] at hmap
      simpa only [φ, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] using hmap
    · rw [mappingCone.inr_f_d_assoc φ (-1) 0]
      have hd0 : ((singleFunctor C 0).obj P₀).d (-1) 0 = 0 := rfl
      rw [hd0, zero_comp, ← Category.assoc, ← Category.assoc,
        mappingCone.inr_f_fst_v φ (-1) 0 rfl, zero_comp, zero_comp]
  · by_cases hi0 : i = 0
    · subst hi0; obtain rfl : j = 1 := by omega
      exact (isZero_twoTerm_X_of_ne f (by omega) (by omega)).eq_of_tgt _ _
    · exact (isZero_mappingCone_single_of_ne f hi1 hi0).eq_of_src _ _

/-- Canonical cochain isomorphism identifying the mapping cone of $f[0]$ with
`CochainComplex.twoTerm` $f$. -/
noncomputable def mappingConeSingleZeroIso {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    mappingCone ((singleFunctor C 0).map f) ≅ twoTerm f :=
  HomologicalComplex.Hom.isoOfComponents (mappingConeSingleZeroComponentIso f)
    (mappingConeSingleZeroComponentIso_comm f)

/-- Definitional unfolding of `CochainComplex.mappingConeSingleZeroIso`. -/
lemma mappingConeSingleZeroIso_def {P₁ P₀ : C} (f : P₁ ⟶ P₀) : mappingConeSingleZeroIso f =
      HomologicalComplex.Hom.isoOfComponents (mappingConeSingleZeroComponentIso f)
        (mappingConeSingleZeroComponentIso_comm f) := rfl

/-- Degree-`i` forward component of `CochainComplex.mappingConeSingleZeroIso f`. -/
lemma mappingConeSingleZeroIso_hom_f_def {P₁ P₀ : C} (f : P₁ ⟶ P₀) (i : ℤ) :
    (mappingConeSingleZeroIso f).hom.f i = (mappingConeSingleZeroComponentIso f i).hom := by
  simp [mappingConeSingleZeroIso]

/-- Degree-`(-1)` forward component of `CochainComplex.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_hom_f_neg_one {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroIso f).hom.f (-1) =
      (mappingCone.fst ((singleFunctor C 0).map f)).val.v (-1) 0 rfl ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁).hom ≫
          eqToHom (twoTerm_X_neg_one f).symm := by
  simp [mappingConeSingleZeroIso, -twoTerm_X_neg_one]

/-- Degree-`(-1)` inverse component of `CochainComplex.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_inv_f_neg_one {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroIso f).inv.f (-1) =
      eqToHom (twoTerm_X_neg_one f) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₁).inv ≫
          (mappingCone.inl ((singleFunctor C 0).map f)).v 0 (-1) rfl := by
  simp [mappingConeSingleZeroIso, -twoTerm_X_neg_one]

/-- Degree-`0` forward component of `CochainComplex.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_hom_f_zero {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroIso f).hom.f 0 =
      (mappingCone.snd ((singleFunctor C 0).map f)).v 0 0 (add_zero 0) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).hom ≫
          eqToHom (twoTerm_X_zero f).symm := by simp [mappingConeSingleZeroIso, -twoTerm_X_zero]

/-- Degree-`0` inverse component of `CochainComplex.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_inv_f_zero {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (mappingConeSingleZeroIso f).inv.f 0 =
      eqToHom (twoTerm_X_zero f) ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P₀).inv ≫
          (mappingCone.inr ((singleFunctor C 0).map f)).f 0 := by
  simp [mappingConeSingleZeroIso, -twoTerm_X_zero]
end MappingCone

end CochainComplex

namespace HomotopyCategory

section Predicate
variable {C : Type*} [Category* C] [Preadditive C]

/-- An object $X$ of the homotopy category $K(C)$ is *two-term* if it is isomorphic in $K(C)$ to the
image of a two-term cochain complex. -/
def IsTwoTerm (X : HomotopyCategory C (.up ℤ)) : Prop :=
  ∃ K : CochainComplex C ℤ, K.IsTwoTerm ∧ Nonempty (X ≅ (quotient C (.up ℤ)).obj K)

/-- Propositional equality unfolding `HomotopyCategory.IsTwoTerm`. -/
lemma isTwoTerm_def (X : HomotopyCategory C (.up ℤ)) : X.IsTwoTerm =
      ∃ K : CochainComplex C ℤ, K.IsTwoTerm ∧ Nonempty (X ≅ (quotient C (.up ℤ)).obj K) := rfl

/-- An object `X` in `K(C)` is two-term if and only if it is isomorphic to the quotient image of a
two-term cochain complex. -/
@[simp, grind =] lemma isTwoTerm_iff (X : HomotopyCategory C (.up ℤ)) : X.IsTwoTerm ↔
      ∃ K : CochainComplex C ℤ, K.IsTwoTerm ∧ Nonempty (X ≅ (quotient C (.up ℤ)).obj K) := Iff.rfl

/-- `HomotopyCategory.IsTwoTerm` is preserved along isomorphisms in $K(C)$. -/
lemma IsTwoTerm.of_iso {X Y : HomotopyCategory C (.up ℤ)} (hX : X.IsTwoTerm) (e : X ≅ Y) :
    Y.IsTwoTerm := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := hX; exact ⟨K, hK, ⟨e.symm ≪≫ eK⟩⟩

/-- Isomorphic objects of $K(C)$ satisfy `HomotopyCategory.IsTwoTerm` simultaneously. -/
lemma isTwoTerm_of_iso_iff {X Y : HomotopyCategory C (.up ℤ)} (e : X ≅ Y) :
    X.IsTwoTerm ↔ Y.IsTwoTerm := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩
end Predicate

section ObjectsAndMorphisms
variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]

/-- The two-term complex $P_1 \xrightarrow{d} P_0$ as an object of $K(C)$. -/
noncomputable def twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : HomotopyCategory C (.up ℤ) :=
  (quotient C (.up ℤ)).obj (CochainComplex.twoTerm d)

/-- Definitional unfolding of `HomotopyCategory.twoTerm`. -/
lemma twoTerm_def {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    twoTerm d = (quotient C (.up ℤ)).obj (CochainComplex.twoTerm d) := rfl

/-- Every explicit `HomotopyCategory.twoTerm` $d$ satisfies `HomotopyCategory.IsTwoTerm`. -/
lemma isTwoTerm_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) : (twoTerm d).IsTwoTerm :=
  ⟨CochainComplex.twoTerm d, CochainComplex.isTwoTerm_twoTerm d, ⟨Iso.refl _⟩⟩

/-- Every explicit `HomotopyCategory.twoTerm` $d$ lies in `TauCeti.HomotopyCategory.bounded`. -/
theorem bounded_twoTerm {P₁ P₀ : C} (d : P₁ ⟶ P₀) :
    TauCeti.HomotopyCategory.bounded C (twoTerm d) :=
  (TauCeti.HomotopyCategory.bounded_quotient_obj_iff (CochainComplex.twoTerm d)).mpr
    (CochainComplex.bounded_twoTerm d)

/-- Every degree-$0$ single complex $P_0[0]$ in $K(C)$ satisfies `HomotopyCategory.IsTwoTerm`. -/
lemma isTwoTerm_single_zero (P₀ : C) : ((singleFunctor C 0).obj P₀).IsTwoTerm :=
  ⟨CochainComplex.twoTerm (0 : (0 : C) ⟶ P₀), CochainComplex.isTwoTerm_twoTerm _,
    ⟨((singleFunctorPostcompQuotientIso C 0).app P₀) ≪≫
      (quotient C (.up ℤ)).mapIso (CochainComplex.twoTermZeroIsoSingleZero P₀).symm⟩⟩

/-- Morphism in $K(C)$ between two-term complexes induced by $(f_1, f_0)$ with $d_P \gg f_0 = f_1
\gg d_Q$. -/
noncomputable def twoTermHom {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) : twoTerm dP ⟶ twoTerm dQ :=
  (quotient C (.up ℤ)).map (CochainComplex.twoTermHom dP dQ f₁ f₀ hcomm)

/-- Definitional unfolding of `HomotopyCategory.twoTermHom`. -/
lemma twoTermHom_def {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hcomm : dP ≫ f₀ = f₁ ≫ dQ) : twoTermHom dP dQ f₁ f₀ hcomm =
      (quotient C (.up ℤ)).map (CochainComplex.twoTermHom dP dQ f₁ f₀ hcomm) := rfl

/-- `HomotopyCategory.twoTermHom` sends the identity pair `(𝟙 P₁, 𝟙 P₀)` to `𝟙 (twoTerm dP)`. -/
@[simp, grind =] lemma twoTermHom_id {P₁ P₀ : C} (dP : P₁ ⟶ P₀) :
    twoTermHom dP dP (𝟙 P₁) (𝟙 P₀) (by rw [Category.comp_id, Category.id_comp]) = 𝟙 (twoTerm dP) :=
  (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_id dP)).trans
    ((quotient C (.up ℤ)).map_id (CochainComplex.twoTerm dP))

/-- `HomotopyCategory.twoTermHom` sends `(0, 0)` to the zero morphism in `K(C)`. -/
@[simp, grind =] lemma twoTermHom_zero {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) :
    twoTermHom dP dQ 0 0 (by rw [comp_zero, zero_comp]) = 0 :=
  (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_zero dP dQ)).trans
    ((quotient C (.up ℤ)).map_zero _ _)

/-- Composition of two `HomotopyCategory.twoTermHom` morphisms in `K(C)`. -/
@[simp, grind =]
lemma twoTermHom_comp {P₁ P₀ Q₁ Q₀ R₁ R₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (dR : R₁ ⟶ R₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : Q₁ ⟶ R₁) (g₀ : Q₀ ⟶ R₀) (hg : dQ ≫ g₀ = g₁ ≫ dR) :
    twoTermHom dP dQ f₁ f₀ hf ≫ twoTermHom dQ dR g₁ g₀ hg =
      twoTermHom dP dR (f₁ ≫ g₁) (f₀ ≫ g₀)
        (by rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]) :=
  (((quotient C (.up ℤ)).map_comp _ _).symm).trans
    (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_comp dP dQ dR f₁ f₀ hf g₁ g₀ hg))

/-- Additivity of `HomotopyCategory.twoTermHom` in `K(C)`. -/
@[simp, grind =] lemma twoTermHom_add {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf + twoTermHom dP dQ g₁ g₀ hg =
      twoTermHom dP dQ (f₁ + g₁) (f₀ + g₀)
        (by rw [Preadditive.comp_add, Preadditive.add_comp, hf, hg]) :=
  (((quotient C (.up ℤ)).map_add).symm).trans
    (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_add dP dQ f₁ f₀ hf g₁ g₀ hg))

/-- Negation of `HomotopyCategory.twoTermHom` in `K(C)`. -/
@[simp, grind =] lemma twoTermHom_neg {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) : -twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (-f₁) (-f₀) (by rw [Preadditive.comp_neg, Preadditive.neg_comp, hf]) :=
  (((quotient C (.up ℤ)).map_neg).symm).trans
    (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_neg dP dQ f₁ f₀ hf))

/-- Subtraction of `HomotopyCategory.twoTermHom` morphisms in `K(C)`. -/
@[simp, grind =] lemma twoTermHom_sub {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf - twoTermHom dP dQ g₁ g₀ hg =
      twoTermHom dP dQ (f₁ - g₁) (f₀ - g₀)
        (by rw [Preadditive.comp_sub, Preadditive.sub_comp, hf, hg]) :=
  (((quotient C (.up ℤ)).map_sub).symm).trans
    (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_sub dP dQ f₁ f₀ hf g₁ g₀ hg))

/-- Scalar multiplication of `HomotopyCategory.twoTermHom` in `K(C)`. -/
@[simp, grind =] lemma twoTermHom_smul {K : Type*} [Semiring K] [Linear K C] {P₁ P₀ Q₁ Q₀ : C}
    (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀) (c : K) (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    c • twoTermHom dP dQ f₁ f₀ hf =
      twoTermHom dP dQ (c • f₁) (c • f₀) (by rw [Linear.comp_smul, Linear.smul_comp, hf]) :=
  (((quotient C (.up ℤ)).map_smul c _).symm).trans
    (congrArg (quotient C (.up ℤ)).map (CochainComplex.twoTermHom_smul dP dQ c f₁ f₀ hf))

/-- Equality of two-term homotopy-category morphisms in terms of explicit degree-$0$-to-$(-1)$
homotopies $h : P_0 \to Q_1$. -/
theorem twoTermHom_eq_iff {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ)
    (g₁ : P₁ ⟶ Q₁) (g₀ : P₀ ⟶ Q₀) (hg : dP ≫ g₀ = g₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf = twoTermHom dP dQ g₁ g₀ hg ↔
      ∃ h : P₀ ⟶ Q₁, f₁ = dP ≫ h + g₁ ∧ f₀ = h ≫ dQ + g₀ := by
  rw [← CochainComplex.nonempty_homotopy_twoTermHom_iff dP dQ f₁ f₀ hf g₁ g₀ hg]
  exact ⟨fun heq ↦ ⟨homotopyOfEq _ _ heq⟩, fun ⟨H⟩ ↦ eq_of_homotopy _ _ H⟩

/-- Null-homotopy criterion for a two-term homotopy-category morphism in $K(C)$. -/
@[simp, grind =] theorem twoTermHom_eq_zero_iff {P₁ P₀ Q₁ Q₀ : C} (dP : P₁ ⟶ P₀) (dQ : Q₁ ⟶ Q₀)
    (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ) :
    twoTermHom dP dQ f₁ f₀ hf = 0 ↔ ∃ h : P₀ ⟶ Q₁, f₁ = dP ≫ h ∧ f₀ = h ≫ dQ := by
  rw [← twoTermHom_zero dP dQ, twoTermHom_eq_iff]; simp only [add_zero]

/-- Every morphism between two-term complexes in $K(C)$ is represented by
`HomotopyCategory.twoTermHom`. -/
theorem exists_twoTermHom {P₁ P₀ Q₁ Q₀ : C} {dP : P₁ ⟶ P₀} {dQ : Q₁ ⟶ Q₀}
    (φ : twoTerm dP ⟶ twoTerm dQ) : ∃ (f₁ : P₁ ⟶ Q₁) (f₀ : P₀ ⟶ Q₀) (hf : dP ≫ f₀ = f₁ ≫ dQ),
      φ = twoTermHom dP dQ f₁ f₀ hf := by
  obtain ⟨ψ, rfl⟩ := (quotient C (.up ℤ)).map_surjective φ
  exact ⟨CochainComplex.twoTermFNegOne ψ, CochainComplex.twoTermFZero ψ,
    CochainComplex.twoTermF_comm ψ, congrArg (quotient C (.up ℤ)).map
      (CochainComplex.eq_twoTermHom ψ)⟩

/-- Canonical isomorphism $\mathrm{twoTerm}(0 : 0 \to P_0) \cong P_0[0]$ in $K(C)$. -/
noncomputable def twoTermZeroIsoSingleZero (P₀ : C) :
    twoTerm (0 : (0 : C) ⟶ P₀) ≅ (singleFunctor C 0).obj P₀ :=
  (quotient C (.up ℤ)).mapIso (CochainComplex.twoTermZeroIsoSingleZero P₀) ≪≫
    ((singleFunctorPostcompQuotientIso C 0).app P₀).symm

/-- Definitional unfolding of `HomotopyCategory.twoTermZeroIsoSingleZero`. -/
lemma twoTermZeroIsoSingleZero_def (P₀ : C) : twoTermZeroIsoSingleZero P₀ =
      (quotient C (.up ℤ)).mapIso (CochainComplex.twoTermZeroIsoSingleZero P₀) ≪≫
        ((singleFunctorPostcompQuotientIso C 0).app P₀).symm := rfl

/-- Forward morphism of `HomotopyCategory.twoTermZeroIsoSingleZero P₀`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_hom (P₀ : C) : (twoTermZeroIsoSingleZero P₀).hom =
      (quotient C (.up ℤ)).map (CochainComplex.twoTermZeroIsoSingleZero P₀).hom ≫
        ((singleFunctorPostcompQuotientIso C 0).app P₀).inv := rfl

/-- Inverse morphism of `HomotopyCategory.twoTermZeroIsoSingleZero P₀`. -/
@[simp, grind =] lemma twoTermZeroIsoSingleZero_inv (P₀ : C) : (twoTermZeroIsoSingleZero P₀).inv =
      ((singleFunctorPostcompQuotientIso C 0).app P₀).hom ≫
        (quotient C (.up ℤ)).map (CochainComplex.twoTermZeroIsoSingleZero P₀).inv := rfl

/-- Canonical isomorphism between the mapping cone of $f[0]$ in $K(C)$ and
`HomotopyCategory.twoTerm` $f$. -/
noncomputable def mappingConeSingleZeroIso [HasBinaryBiproducts C] {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    (quotient C (.up ℤ)).obj
        (CochainComplex.mappingCone ((CochainComplex.singleFunctor C 0).map f)) ≅ twoTerm f :=
  (quotient C (.up ℤ)).mapIso (CochainComplex.mappingConeSingleZeroIso f)

/-- Definitional unfolding of `HomotopyCategory.mappingConeSingleZeroIso`. -/
lemma mappingConeSingleZeroIso_def [HasBinaryBiproducts C] {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    mappingConeSingleZeroIso f =
      (quotient C (.up ℤ)).mapIso (CochainComplex.mappingConeSingleZeroIso f) := rfl

/-- Forward morphism of `HomotopyCategory.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_hom [HasBinaryBiproducts C] {P₁ P₀ : C}
    (f : P₁ ⟶ P₀) : (mappingConeSingleZeroIso f).hom =
      (quotient C (.up ℤ)).map (CochainComplex.mappingConeSingleZeroIso f).hom := rfl

/-- Inverse morphism of `HomotopyCategory.mappingConeSingleZeroIso f`. -/
@[simp, grind =] lemma mappingConeSingleZeroIso_inv [HasBinaryBiproducts C] {P₁ P₀ : C}
    (f : P₁ ⟶ P₀) : (mappingConeSingleZeroIso f).inv =
      (quotient C (.up ℤ)).map (CochainComplex.mappingConeSingleZeroIso f).inv := rfl

/-- Distinguished triangle $P_1[0] \xrightarrow{f[0]} P_0[0] \to \mathrm{twoTerm}(f) \to P_1[0][1]$
in $K(C)$ realizing `HomotopyCategory.twoTerm` $f$ as the cone of $f[0]$. -/
theorem twoTermDistinguishedTriangle [HasBinaryBiproducts C] {P₁ P₀ : C} (f : P₁ ⟶ P₀) :
    ∃ (g : (singleFunctor C 0).obj P₀ ⟶ twoTerm f)
      (h : twoTerm f ⟶ ((singleFunctor C 0).obj P₁)⟦(1 : ℤ)⟧),
      Triangle.mk ((singleFunctor C 0).map f) g h ∈ distTriang (HomotopyCategory C (.up ℤ)) := by
  let φ := (CochainComplex.singleFunctor C 0).map f
  let e₁ : (singleFunctor C 0).obj P₁ ≅
      (quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj P₁) :=
    (singleFunctorPostcompQuotientIso C 0).app P₁
  let e₂ : (singleFunctor C 0).obj P₀ ≅
      (quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj P₀) :=
    (singleFunctorPostcompQuotientIso C 0).app P₀
  let e₃ := (mappingConeSingleZeroIso f).symm
  let m₂ := (quotient C (.up ℤ)).map (CochainComplex.mappingCone.inr φ)
  let m₃ : (quotient C (.up ℤ)).obj (CochainComplex.mappingCone φ) ⟶
      ((quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj P₁))⟦(1 : ℤ)⟧ :=
    (CochainComplex.mappingCone.triangleh φ).mor₃
  refine ⟨e₂.hom ≫ m₂ ≫ e₃.inv, e₃.hom ≫ m₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ (mappingCone_triangleh_distinguished φ) _
      (Triangle.isoMk _ _ e₁ e₂ e₃ ((singleFunctorPostcompQuotientIso C 0).hom.naturality f) (by
          change (e₂.hom ≫ m₂ ≫ e₃.inv) ≫ e₃.hom = e₂.hom ≫ m₂
          rw [Category.assoc, Category.assoc, e₃.inv_hom_id, Category.comp_id]) ?_)⟩
  have hshift : (e₁.inv⟦(1 : ℤ)⟧') ≫ (e₁.hom⟦(1 : ℤ)⟧') =
      𝟙 (((quotient C (.up ℤ)).obj ((CochainComplex.singleFunctor C 0).obj P₁))⟦(1 : ℤ)⟧) := by
    rw [← (shiftFunctor (HomotopyCategory C (.up ℤ)) (1 : ℤ)).map_comp, e₁.inv_hom_id,
      (shiftFunctor (HomotopyCategory C (.up ℤ)) (1 : ℤ)).map_id]
  change (e₃.hom ≫ m₃ ≫ e₁.inv⟦(1 : ℤ)⟧') ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ m₃
  rw [Category.assoc, Category.assoc, hshift, Category.comp_id]
end ObjectsAndMorphisms

end HomotopyCategory

section TwoTermNonVacuityWitnesses

namespace CochainComplex

/-- Over `ModuleCat.{0} ℤ`, `twoTerm (𝟙 ℤ)` is two-term with nonzero degree-`(-1)` differential. -/
theorem twoTerm_id_int_d_ne_zero :
    (twoTerm (𝟙 (ModuleCat.of ℤ ℤ))).IsTwoTerm ∧
      (twoTerm (𝟙 (ModuleCat.of ℤ ℤ))).d (-1) 0 ≠ 0 := by
  refine ⟨isTwoTerm_twoTerm _, fun hd ↦ ?_⟩
  have hd' := (twoTermXNegOneIso (𝟙 (ModuleCat.of ℤ ℤ))).inv ≫= hd =≫
    (twoTermXZeroIso (𝟙 (ModuleCat.of ℤ ℤ))).hom
  rw [twoTerm_d_neg_one_zero_eq, twoTermXNegOneIso_inv, twoTermXZeroIso_hom] at hd'
  simp only [eqToHom_trans, eqToHom_refl, Category.id_comp, zero_comp, comp_zero] at hd'
  exact ModuleCat.not_isZero_int ((IsZero.iff_id_eq_zero _).mpr hd')

/-- Over `ModuleCat.{0} ℤ`, the degree-`1` single complex `ℤ[1]` is nonzero and not two-term. -/
theorem not_isTwoTerm_single_int_one :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).IsTwoTerm := by
  let K := (singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  have hK1 : ¬ IsZero (K.X 1) :=
    fun hz ↦ ModuleCat.not_isZero_int (hz.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) 1 _))
  exact ⟨fun hz ↦ hK1 ((IsZero.iff_id_eq_zero _).mpr
      (by simpa using congrArg (fun φ : K ⟶ K ↦ φ.f 1) (hz.eq_of_src (𝟙 K) 0))),
    fun h2 ↦ hK1 (h2 1 (by omega) (by omega))⟩

/-- Domain-authentic positive witness: the two-term complex $\mathbb{Z} \xrightarrow{\mathrm{id}}
\mathbb{Z}$ in `CochainComplex (ModuleCat ℤ) ℤ` has nontrivial degree-$0$ term, nonzero
differential, and satisfies `CochainComplex.IsTwoTerm`. -/
theorem exists_nontrivial_cochainComplex_isTwoTerm : ∃ K : CochainComplex (ModuleCat.{0} ℤ) ℤ,
      Nontrivial (K.X 0) ∧ K.d (-1) 0 ≠ 0 ∧ K.IsTwoTerm :=
  ⟨twoTerm (𝟙 (ModuleCat.of ℤ ℤ)), by rw [twoTerm_X_zero]; infer_instance,
    twoTerm_id_int_d_ne_zero.2, twoTerm_id_int_d_ne_zero.1⟩

/-- Domain-authentic negative witness: the degree-$1$ single complex $\mathbb{Z}[1]$ in
`CochainComplex (ModuleCat ℤ) ℤ` has nontrivial degree-$1$ term, is nonzero, and does not satisfy
`CochainComplex.IsTwoTerm`. -/
theorem exists_nontrivial_not_cochainComplex_isTwoTerm : ∃ K : CochainComplex (ModuleCat.{0} ℤ) ℤ,
      Nontrivial (K.X 1) ∧ ¬ IsZero K ∧ ¬ K.IsTwoTerm :=
  ⟨(singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ),
    (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (ModuleCat.of ℤ ℤ)).toLinearEquiv
      |>.toEquiv.nontrivial,
    not_isTwoTerm_single_int_one.1, not_isTwoTerm_single_int_one.2⟩

end CochainComplex

namespace HomotopyCategory

/-- In `K(Mod-ℤ)`, the degree-`0` single complex `ℤ[0]` is a nonzero two-term object. -/
theorem isTwoTerm_single_int_zero :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) ∧
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).IsTwoTerm :=
  ⟨not_isZero_single_int 0, isTwoTerm_single_zero _⟩

/-- In `K(Mod-ℤ)`, the degree-`1` single complex `ℤ[1]` is nonzero and not two-term. -/
theorem not_isTwoTerm_single_int_one :
    ¬ IsZero ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ ((singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).IsTwoTerm := by
  refine ⟨not_isZero_single_int 1, ?_⟩
  rintro ⟨K, hK, ⟨e⟩⟩
  obtain ⟨ψ, hψ⟩ := (quotient _ (.up ℤ)).map_surjective e.inv
  have hψ0 : ψ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦
    if hi : i = 1 then (hi ▸ hK 1 (by omega) (by omega)).eq_of_src _ _
    else (HomologicalComplex.isZero_single_obj_X (.up ℤ) 1 _ i hi).eq_of_tgt _ _
  have he0 : e.inv = 0 := hψ.symm.trans (by rw [hψ0]; exact (quotient _ (.up ℤ)).map_zero _ _)
  exact not_isZero_single_int 1
    ((IsZero.iff_id_eq_zero _).mpr (by rw [← e.hom_inv_id, he0, comp_zero]))

/-- Domain-authentic positive witness: the degree-$0$ single complex $\mathbb{Z}[0]$ in
`HomotopyCategory (ModuleCat ℤ) (.up ℤ)` has nontrivial endomorphism group, is nonzero, and
satisfies `HomotopyCategory.IsTwoTerm`. -/
theorem exists_nontrivial_homotopyCategory_isTwoTerm :
    ∃ X : HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ),
      Nontrivial (X ⟶ X) ∧ ¬ IsZero X ∧ X.IsTwoTerm :=
  let X := (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)
  ⟨X, ⟨⟨𝟙 X, 0, fun h ↦ isTwoTerm_single_int_zero.1 ((IsZero.iff_id_eq_zero X).mpr h)⟩⟩,
    isTwoTerm_single_int_zero.1, isTwoTerm_single_int_zero.2⟩

/-- Domain-authentic negative witness: the degree-$1$ single complex $\mathbb{Z}[1]$ in
`HomotopyCategory (ModuleCat ℤ) (.up ℤ)` has nontrivial endomorphism group, is nonzero, and does not
satisfy `HomotopyCategory.IsTwoTerm`. -/
theorem exists_nontrivial_not_homotopyCategory_isTwoTerm :
    ∃ X : HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ),
      Nontrivial (X ⟶ X) ∧ ¬ IsZero X ∧ ¬ X.IsTwoTerm :=
  let X := (singleFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)
  ⟨X, ⟨⟨𝟙 X, 0, fun h ↦ not_isTwoTerm_single_int_one.1 ((IsZero.iff_id_eq_zero X).mpr h)⟩⟩,
    not_isTwoTerm_single_int_one.1, not_isTwoTerm_single_int_one.2⟩

end HomotopyCategory

end TwoTermNonVacuityWitnesses
