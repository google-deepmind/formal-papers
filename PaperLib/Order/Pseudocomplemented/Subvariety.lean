module

public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import PaperLib.Order.Pseudocomplemented.FreeAlgebra

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Classification of Distributive $p$-Algebra Subvarieties and Free Quasivarieties

Lee's subvariety classification for distributive pseudocomplemented lattices, local finiteness of
$\mathsf{Pa}$, characterization of finite subdirectly irreducible distributive $p$-algebras,
positivity of $\mathbf{qb}_n$ ($n \ge 3$) on all relatively free distributive $p$-algebras, and
finite-product reduction for finite algebras in $Q(\mathcal{F})$, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Ambient Variety `pAlgClass`, Trivial Subvariety `trivialPAlgClass`, and Local Finiteness**:
   The variety `pAlgClass` is finitely based and locally finite (`isLocallyFiniteClass_pAlgClass`),
   and its least subvariety is `trivialPAlgClass` (`mem_trivialPAlgClass_iff`).
2. **Finite Subdirectly Irreducible Algebras and Lee's Classification**:
   Every finite partial order `X` with `(UpperSet X)ᵒᵈ` subdirectly irreducible is order-isomorphic
   to `LeePoset n` (`PaperLib.UpperSet.exists_orderIso_leePoset_of_isSubdirectlyIrreducible`), every
   finite subdirectly irreducible distributive $p$-algebra is isomorphic to `LeeAlgebra n`
   (`PaperLib.FirstOrder.Language.exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible`), and every
   equational subvariety of `pAlgClass` is `trivialPAlgClass`, `leeVarietyClass n`, or `pAlgClass`
   (`PaperLib.FirstOrder.Language.lee_subvariety_classification`).
3. **Free Algebras, $\mathrm{Mod}(\mathbf{qb}_n)$ ($n \ge 3$), and Finite-Product Reduction**:
   Universal identification `PaperLib.FirstOrder.Language.freePAlgebraEquivFreeAlgebra` between
   `freePAlgebra X` and `FreeAlgebra pAlgClass X`, satisfaction of `splittingQuasiIdentity n` for
   `3 ≤ n` across all relatively free distributive $p$-algebras
   (`PaperLib.FirstOrder.Language.leeFreeAlgebra_holds_splittingQuasiIdentity`,
   `PaperLib.FirstOrder.Language.freePAlgebra_holds_splittingQuasiIdentity`,
   `PaperLib.FirstOrder.Language.relFreePAlgebraClass_models_qbQuasivariety`), and finite-product
   factorization into `FreePAlgebraPoset` duals
   (`PaperLib.FirstOrder.Language.exists_finite_pi_embedding_freePAlgebraPoset_of_models_relFree`).

## Main declarations

- `PaperLib.FirstOrder.Language.pAlgClass`, `PaperLib.FirstOrder.Language.trivialPAlgEquation`,
  `PaperLib.FirstOrder.Language.trivialPAlgVariety`,
  `PaperLib.FirstOrder.Language.trivialPAlgClass`,
  `PaperLib.FirstOrder.Language.isLocallyFiniteClass_pAlgClass`
- `PaperLib.UpperSet.exists_orderIso_leePoset_of_isSubdirectlyIrreducible`,
  `PaperLib.FirstOrder.Language.exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible`,
  `PaperLib.FirstOrder.Language.lee_subvariety_classification`
- `PaperLib.FirstOrder.Language.freePAlgebraEquivFreeAlgebra`,
  `PaperLib.FirstOrder.Language.not_exists_surjective_ppMorphism_freePAlgebraPoset_leePoset`,
  `PaperLib.FirstOrder.Language.leeFreeAlgebra_holds_splittingQuasiIdentity`,
  `PaperLib.FirstOrder.Language.freePAlgebra_holds_splittingQuasiIdentity`,
  `PaperLib.FirstOrder.Language.relFreePAlgebraClass`,
  `PaperLib.FirstOrder.Language.exists_finite_pi_embedding_freePAlgebraPoset_of_models_relFree`,
  `PaperLib.FirstOrder.Language.relFreePAlgebraClass_models_qbQuasivariety`,
  `PaperLib.FirstOrder.Language.models_qbQuasivariety_of_models_relFreePAlgebraClass`,
  `PaperLib.FirstOrder.Language.models_paMinus_of_models_leeFreeAlgebra`

## References

- K. B. Lee, "Equational Classes of Distributive Pseudo-Complemented Lattices", *Canad. J.
  Math.* 22(4), 881-891, 1970.
- H. Lakser, "The Structure of Pseudocomplemented Distributive Lattices. I: Subdirect
  Decomposition", *Trans. Amer. Math. Soc.* 156, 335-342, 1971.
- T. Kowalski and K. Słomczyńska, "Free $p$-algebras revisited: An algebraic investigation of
  implication-free intuitionism", *Ann. Pure Appl. Logic* 176(9), 103610, 2025.
- T. Kowalski and K. Słomczyńska, "Quasivarieties of $p$-Algebras: Some New Results", *Studia
  Logica*, 2025.
* Zalán Gyenis, *Two questions of Kowalski-Słomczyńska*, arXiv:2607.19414 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped _root_.ComplPseudocomplementedLattice
open _root_.ComplPseudocomplementedLattice (PAlgHom PAlgEquiv LeeAlgebra PPMorphism
  PrimeFilterSpectrum LeePoset FreePAlgebraPoset)

universe u v w w' w₁ w₂

namespace PaperLib

/-! ### Finite Subdirectly Irreducible Dual Posets -/

namespace UpperSet

open _root_.FirstOrder.Language

private def ppSubtypeNe {X : Type*} [PartialOrder X] (p : X) (hp : ¬ IsMax p) :
    {q : X // q ≠ p} →ₚₚ X where
  toFun := Subtype.val
  monotone' _ _ h := h
  map_maxAbove' q := by
    ext m
    simp only [Set.mem_image, Order.mem_maxAbove_iff, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hne, ⟨hqr, hrmax⟩, rfl⟩
      refine ⟨hqr, fun z hrz ↦ ?_⟩
      by_cases hzp : z = p
      · subst hzp
        rw [not_isMax_iff] at hp
        obtain ⟨s, hps⟩ := hp
        have hsne : s ≠ z := hps.ne'
        have hrs : r ≤ s := hrz.trans hps.le
        have hsr : s ≤ r := @hrmax ⟨s, hsne⟩ hrs
        exact absurd (hrz.trans_lt hps) (not_lt_of_ge hsr)
      · exact @hrmax ⟨z, hzp⟩ hrz
    · rintro ⟨hqm, hmmax⟩
      have hmne : m ≠ p := fun hmp ↦ hp (hmp ▸ hmmax)
      exact ⟨m, hmne, ⟨hqm, fun ⟨z, _⟩ hmz ↦ hmmax hmz⟩, rfl⟩

private def ppSubtypeGe {X : Type*} [PartialOrder X] (p : X) :
    {q : X // p ≤ q} →ₚₚ X where
  toFun := Subtype.val
  monotone' _ _ h := h
  map_maxAbove' q := by
    ext m
    simp only [Set.mem_image, Order.mem_maxAbove_iff, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hpr, ⟨hqr, hrmax⟩, rfl⟩
      exact ⟨hqr, fun z hrz ↦ @hrmax ⟨z, hpr.trans hrz⟩ hrz⟩
    · rintro ⟨hqm, hmmax⟩
      exact ⟨m, q.property.trans hqm, ⟨hqm, fun ⟨z, _⟩ hmz ↦ hmmax hmz⟩, rfl⟩

private def ppSubtypeNeMax {X : Type*} [PartialOrder X] (hAll : ∀ x : X, IsMax x) (p : X) :
    {q : X // q ≠ p} →ₚₚ X where
  toFun := Subtype.val
  monotone' _ _ h := h
  map_maxAbove' q := by
    have hsubMax : IsMax q := fun ⟨z, _⟩ hqz ↦ hAll q.val hqz
    rw [Order.maxAbove_eq_singleton hsubMax, Set.image_singleton,
      Order.maxAbove_eq_singleton (hAll q.val)]

private lemma injective_dualHom_or_of_cover {X Y₁ Y₂ : Type*} [PartialOrder X] [Finite X]
    [PartialOrder Y₁] [Finite Y₁] [PartialOrder Y₂] [Finite Y₂]
    (hsi : IsSubdirectlyIrreducible pAlgLanguage (_root_.UpperSet X)ᵒᵈ)
    (f₁ : Y₁ →ₚₚ X) (f₂ : Y₂ →ₚₚ X) (hcov : ∀ x : X, x ∈ Set.range f₁ ∨ x ∈ Set.range f₂) :
    Function.Injective (PPMorphism.dualHom f₁) ∨
      Function.Injective (PPMorphism.dualHom f₂) := by
  let φ₁ : Hom pAlgLanguage (_root_.UpperSet X)ᵒᵈ (_root_.UpperSet Y₁)ᵒᵈ :=
    (PPMorphism.dualHom f₁).toLanguageHom
  let φ₂ : Hom pAlgLanguage (_root_.UpperSet X)ᵒᵈ (_root_.UpperSet Y₂)ᵒᵈ :=
    (PPMorphism.dualHom f₂).toLanguageHom
  have hprod : Function.Injective (Hom.prod φ₁ φ₂) := by
    intro U V hUV
    have h₁ : PPMorphism.dualHom f₁ U = PPMorphism.dualHom f₁ V := congrArg Prod.fst hUV
    have h₂ : PPMorphism.dualHom f₂ U = PPMorphism.dualHom f₂ V := congrArg Prod.snd hUV
    apply OrderDual.ofDual_inj.mp
    ext x
    rcases hcov x with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩
    · have hy := congrArg
        (fun W : (_root_.UpperSet Y₁)ᵒᵈ ↦ y₁ ∈ (OrderDual.ofDual W : _root_.UpperSet Y₁)) h₁
      exact eq_iff_iff.mp hy
    · have hy := congrArg
        (fun W : (_root_.UpperSet Y₂)ᵒᵈ ↦ y₂ ∈ (OrderDual.ofDual W : _root_.UpperSet Y₂)) h₂
      exact eq_iff_iff.mp hy
  have hker : Congruence.ker φ₁ ⊓ Congruence.ker φ₂ = ⊥ := by
    rw [← Congruence.ker_prod, Congruence.ker_eq_bot_iff]
    exact hprod
  rw [isSubdirectlyIrreducible_iff, isCompletelyMeetIrred_iff] at hsi
  have hmem := hsi {Congruence.ker φ₁, Congruence.ker φ₂} (by simpa [sInf_pair] using hker)
  rcases hmem with h1 | h2
  · exact Or.inl ((Congruence.ker_eq_bot_iff φ₁).mp h1.symm)
  · exact Or.inr ((Congruence.ker_eq_bot_iff φ₂).mp h2.symm)

private lemma not_injective_dualHom_of_notMem_range {X Y : Type*} [PartialOrder X] [Finite X]
    [PartialOrder Y] [Finite Y] (f : Y →ₚₚ X) {w : X} (hw : w ∉ Set.range f) :
    ¬ Function.Injective (PPMorphism.dualHom f) := by
  intro hinj
  let U₁ : (_root_.UpperSet X)ᵒᵈ := OrderDual.toDual (_root_.UpperSet.Ici w)
  let U₂ : (_root_.UpperSet X)ᵒᵈ :=
    OrderDual.toDual ⟨{z : X | w < z}, fun _ _ h h' ↦ lt_of_lt_of_le h' h⟩
  have hEq : PPMorphism.dualHom f U₁ = PPMorphism.dualHom f U₂ := by
    apply OrderDual.ofDual_inj.mp
    ext y
    change w ≤ f y ↔ w < f y
    refine ⟨fun hle ↦ lt_of_le_of_ne hle fun h ↦ hw ⟨y, h.symm⟩, fun hlt ↦ hlt.le⟩
  have hU := hinj hEq
  have hw1 : w ∈ (OrderDual.ofDual U₁ : _root_.UpperSet X) := le_rfl
  have hw2 : w ∈ (OrderDual.ofDual U₂ : _root_.UpperSet X) := hU ▸ hw1
  exact lt_irrefl w hw2

/-- If `X` is a finite partial order whose dual distributive $p$-algebra `(UpperSet X)ᵒᵈ` is
subdirectly irreducible, then `X` is order-isomorphic to `LeePoset n` for some `n : ℕ`. -/
theorem exists_orderIso_leePoset_of_isSubdirectlyIrreducible {X : Type*} [PartialOrder X]
    [Finite X] (hsi : IsSubdirectlyIrreducible pAlgLanguage (_root_.UpperSet X)ᵒᵈ) :
    ∃ n : ℕ, Nonempty (X ≃o LeePoset n) := by
  classical
  have hnt : Nontrivial (_root_.UpperSet X)ᵒᵈ := hsi.nontrivial
  have hne : Nonempty X := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact absurd ⟨fun U V ↦ OrderDual.ofDual_inj.mp (SetLike.ext fun x ↦ isEmptyElim x)⟩
      (not_subsingleton (_root_.UpperSet X)ᵒᵈ)
  have hleast : ∀ p : X, ¬ IsMax p → ∀ q : X, p ≤ q := by
    intro p hp
    have hor := injective_dualHom_or_of_cover hsi (ppSubtypeNe p hp) (ppSubtypeGe p) fun x ↦ by
      by_cases hxp : x = p
      · right; exact ⟨⟨x, hxp ▸ le_rfl⟩, rfl⟩
      · left; exact ⟨⟨x, hxp⟩, rfl⟩
    have hnot1 : ¬ Function.Injective (PPMorphism.dualHom (ppSubtypeNe p hp)) :=
      not_injective_dualHom_of_notMem_range (ppSubtypeNe p hp) fun ⟨⟨_, hne⟩, hEq⟩ ↦ hne hEq
    have hinj2 : Function.Injective (PPMorphism.dualHom (ppSubtypeGe p)) := hor.resolve_left hnot1
    intro q
    by_contra hnq
    exact not_injective_dualHom_of_notMem_range (ppSubtypeGe p)
      (fun ⟨⟨z, hpz⟩, hEq⟩ ↦ hnq ((show z = q from hEq) ▸ hpz)) hinj2
  by_cases hex : ∃ p : X, ¬ IsMax p
  · obtain ⟨p, hp⟩ := hex
    let M : Type _ := {q : X // q ≠ p}
    let _ : Fintype M := Fintype.ofFinite M
    let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
    have hmax_ne : ∀ {q : X}, q ≠ p → IsMax q := fun {q} hqp ↦ by
      by_contra hnq
      exact hqp (le_antisymm (hleast q hnq p) (hleast p hp q))
    let toLee : X → LeePoset (Fintype.card M) := fun q ↦
      if h : q = p then LeePoset.bot else LeePoset.atom (eM ⟨q, h⟩)
    let ofLee : LeePoset (Fintype.card M) → X
      | .bot => p
      | .atom i => (eM.symm i).val
    have hleft : ∀ q : X, ofLee (toLee q) = q := fun q ↦ by
      dsimp only [toLee, ofLee]
      split_ifs with h
      · exact h.symm
      · simp
    have hright : ∀ w : LeePoset (Fintype.card M), toLee (ofLee w) = w := fun w ↦ by
      cases w with
      | bot => simp [toLee, ofLee]
      | atom i =>
        dsimp only [toLee, ofLee]
        have hne_p : (eM.symm i).val ≠ p := (eM.symm i).property
        simp [hne_p]
    refine ⟨Fintype.card M, ⟨{
      toEquiv := { toFun := toLee, invFun := ofLee, left_inv := hleft, right_inv := hright }
      map_rel_iff' := fun {x y} ↦ by
        change toLee x ≤ toLee y ↔ x ≤ y
        dsimp only [toLee]
        split_ifs with hx hy hy
        · rw [hx, hy]; simp
        · rw [hx]; simp [hleast p hp y]
        · rw [hy]
          simp only [LeePoset.not_atom_le_bot, false_iff]
          intro hxp
          exact hx (le_antisymm hxp (hleast p hp x))
        · simp only [LeePoset.atom_le_atom_iff, eM.apply_eq_iff_eq]
          exact ⟨fun hxy ↦ Eq.le (congrArg Subtype.val hxy),
            fun hxy ↦ le_antisymm hxy (hmax_ne hx hxy)⟩ }⟩⟩
  · push Not at hex
    have hsub : Subsingleton X := ⟨fun x y ↦ by
      by_contra hne
      have hor := injective_dualHom_or_of_cover hsi (ppSubtypeNeMax hex x)
        (ppSubtypeNeMax hex y) fun z ↦ by
          by_cases hzx : z = x
          · right; exact ⟨⟨z, fun hzy ↦ hne (hzx.symm.trans hzy)⟩, rfl⟩
          · left; exact ⟨⟨z, hzx⟩, rfl⟩
      rcases hor with hinj1 | hinj2
      · exact not_injective_dualHom_of_notMem_range (ppSubtypeNeMax hex x)
          (fun ⟨⟨_, h⟩, hEq⟩ ↦ h hEq) hinj1
      · exact not_injective_dualHom_of_notMem_range (ppSubtypeNeMax hex y)
          (fun ⟨⟨_, h⟩, hEq⟩ ↦ h hEq) hinj2⟩
    let x₀ : X := Classical.arbitrary X
    exact ⟨0, ⟨{
      toEquiv :=
        { toFun := fun _ ↦ LeePoset.bot
          invFun := fun _ ↦ x₀
          left_inv := fun _ ↦ Subsingleton.elim _ _
          right_inv := fun w ↦ by
            cases w with
            | bot => rfl
            | atom i => exact Fin.elim0 i }
      map_rel_iff' := fun {a b} ↦ by
        obtain rfl : a = b := Subsingleton.elim a b
        simp }⟩⟩

end UpperSet

/-! ### Variety Classification and Relatively Free $p$-Algebras -/

namespace FirstOrder.Language

open _root_.FirstOrder
open _root_.FirstOrder.Language
open scoped _root_.FirstOrder.Language

section SubvarietyLattice

/-- The bundled class $\mathsf{Pa}$ of all distributive $p$-algebras in universe `w`. -/
@[expose]
def pAlgClass : Set (Bundled.{w} pAlgLanguage.Structure) :=
  {B : Bundled.{w} pAlgLanguage.Structure | pAlgVariety.Models B}

/-- Definitional expansion of `PaperLib.FirstOrder.Language.pAlgClass`. -/
theorem pAlgClass_def :
    pAlgClass.{w} = {B : Bundled.{w} pAlgLanguage.Structure | pAlgVariety.Models B} :=
  rfl

/-- Membership in `pAlgClass.{w}` characterizes modeling `pAlgVariety`. -/
@[simp, grind =]
theorem mem_pAlgClass_iff (B : Bundled.{w} pAlgLanguage.Structure) :
    B ∈ pAlgClass.{w} ↔ pAlgVariety.Models B :=
  Iff.rfl

/-- `pAlgClass.{w}` is an equational variety. -/
theorem isEquationalVariety_pAlgClass : IsEquationalVariety pAlgClass.{w} :=
  ⟨pAlgVariety.equations, Set.ext fun B ↦ by
    simp only [mem_pAlgClass_iff, Variety.models_iff, mem_modelsFinEquations_iff]⟩

/-- `pAlgClass.{w}` is finitely based. -/
theorem isFinitelyBasedClass_pAlgClass : IsFinitelyBasedClass pAlgClass.{w} := by
  refine ⟨pAlgVariety.equations, ?_, ?_⟩
  · rw [pAlgVariety_def]
    exact Set.finite_range _
  · exact Set.ext fun B ↦ by
      simp only [mem_pAlgClass_iff, Variety.models_iff, mem_modelsFinEquations_iff]

/-- Every Lee variety `leeVarietyClass.{w} n` is a subvariety of `pAlgClass.{w}`. -/
theorem leeVarietyClass_subset_pAlgClass (n : ℕ) :
    leeVarietyClass.{w} n ⊆ pAlgClass.{w} := fun B hB ↦
  ((models_leeVariety_iff n B).mp hB).1

/-- Every Lee variety `leeVarietyClass.{w} n` is an equational variety. -/
theorem isEquationalVariety_leeVarietyClass (n : ℕ) :
    IsEquationalVariety (leeVarietyClass.{w} n) :=
  ⟨(leeVariety n).equations, Set.ext fun B ↦ by
    simp only [mem_leeVarietyClass_iff, Variety.models_iff, mem_modelsFinEquations_iff]⟩

/-- The defining equation `x₀ ≈ x₁` cutting out one-element $p$-algebras. -/
@[expose]
def trivialPAlgEquation : pAlgLanguage.FinEquation :=
  ⟨2, Term.var 0, Term.var 1⟩

/-- Definitional expansion of `trivialPAlgEquation`. -/
theorem trivialPAlgEquation_def : trivialPAlgEquation = ⟨2, Term.var 0, Term.var 1⟩ := rfl

/-- The trivial variety of one-element distributive $p$-algebras. -/
@[expose]
def trivialPAlgVariety : pAlgLanguage.Variety :=
  ⟨insert trivialPAlgEquation pAlgVariety.equations⟩

/-- Definitional expansion of `trivialPAlgVariety`. -/
theorem trivialPAlgVariety_def :
    trivialPAlgVariety = ⟨insert trivialPAlgEquation pAlgVariety.equations⟩ := rfl

/-- The bundled class of trivial (subsingleton) distributive $p$-algebras in universe `w`. -/
@[expose]
def trivialPAlgClass : Set (Bundled.{w} pAlgLanguage.Structure) :=
  {B : Bundled.{w} pAlgLanguage.Structure | trivialPAlgVariety.Models B}

/-- Definitional expansion of `trivialPAlgClass`. -/
theorem trivialPAlgClass_def :
    trivialPAlgClass.{w} = {B : Bundled.{w} pAlgLanguage.Structure | trivialPAlgVariety.Models B} :=
  rfl

/-- Membership in `trivialPAlgClass.{w}` is equivalent to `Subsingleton B`. -/
@[simp, grind =]
theorem mem_trivialPAlgClass_iff (B : Bundled.{w} pAlgLanguage.Structure) :
    B ∈ trivialPAlgClass.{w} ↔ Subsingleton B := by
  refine ⟨fun hB ↦ ⟨fun x y ↦ ?_⟩, fun _ e _ v ↦ Subsingleton.elim _ _⟩
  have hsat := hB trivialPAlgEquation (Set.mem_insert _ _)
  exact satisfiesEquation_iff.mp hsat ![x, y]

/-- `trivialPAlgClass.{w}` is an equational variety. -/
theorem isEquationalVariety_trivialPAlgClass : IsEquationalVariety trivialPAlgClass.{w} :=
  ⟨trivialPAlgVariety.equations, Set.ext fun B ↦ by
    simp only [trivialPAlgClass_def, Set.mem_ofPred_eq, Variety.models_iff,
      mem_modelsFinEquations_iff]⟩

/-- Every trivial distributive $p$-algebra belongs to `pAlgClass`. -/
theorem trivialPAlgClass_subset_pAlgClass :
    trivialPAlgClass.{w} ⊆ pAlgClass.{w} := fun B hB ↦ by
  rw [mem_trivialPAlgClass_iff] at hB
  exact fun e _ v ↦ Subsingleton.elim _ _

private lemma nonempty_of_pAlgStructure (B : Type*) [pAlgLanguage.Structure B] : Nonempty B :=
  ⟨Structure.funMap (L := pAlgLanguage) PAlgFunc.bot Fin.elim0⟩

/-- `trivialPAlgClass.{w}` is contained in every equational variety `V` over `pAlgLanguage`. -/
theorem trivialPAlgClass_subset_of_isEquationalVariety
    {V : Set (Bundled.{w} pAlgLanguage.Structure)} (hV : IsEquationalVariety V) :
    trivialPAlgClass.{w} ⊆ V := by
  intro B hB
  rw [mem_trivialPAlgClass_iff] at hB
  have hne : Nonempty B := nonempty_of_pAlgStructure B
  let _ : Subsingleton B := hB
  let e : Bundled.of (c := pAlgLanguage.Structure) PUnit.{w + 1} ≃[pAlgLanguage] B :=
    { toFun := fun _ ↦ Classical.arbitrary B
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun x ↦ PUnit.ext x PUnit.unit
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_fun' := @fun _ _ _ ↦ Subsingleton.elim _ _
      map_rel' := @fun _ r ↦ Empty.elim r }
  have hpunit : Bundled.of (c := pAlgLanguage.Structure) PUnit.{w + 1} ∈ V := by
    rw [isEquationalVariety_iff_eq_classHSP.mp hV]
    exact subset_classH _ (subset_classS _ (punit_mem_classP V))
  exact (isEquationalVariety_iff_closed.mp hV).1 ⟨_, hpunit, e.toHom, e.surjective⟩

/-- The variety `pAlgClass.{w}` of all distributive $p$-algebras is locally finite. -/
theorem isLocallyFiniteClass_pAlgClass : IsLocallyFiniteClass pAlgClass.{w} := by
  rw [isLocallyFiniteClass_iff_forall_isFinitelyGenerated_finite
    (isEquationalVariety_iff_closed.mp isEquationalVariety_pAlgClass).2.1]
  rintro B hB ⟨s, hsfin, htop⟩
  let _ : Fintype hsfin.toFinset := hsfin.toFinset.fintypeCoeSort
  let k := Fintype.card hsfin.toFinset
  let e : Fin k ≃ hsfin.toFinset := (Fintype.equivFin hsfin.toFinset).symm
  let ν : Fin k → B := fun i ↦ (e i).val
  have hrange : Set.range ν = s := by
    ext b
    simp only [Set.mem_range, ν]
    refine ⟨?_, fun hbs ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact hsfin.mem_toFinset.mp (e i).property
    · refine ⟨e.symm ⟨b, hsfin.mem_toFinset.mpr hbs⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply _)
  have hsurj_eval : Function.Surjective (Term.evalHom (L := pAlgLanguage) ν) := by
    rw [← Hom.range_eq_top, Term.range_evalHom, hrange, htop]
  let liftHom : freePAlgebra (Fin k) →[pAlgLanguage] B :=
    freePAlgLift ((mem_pAlgClass_iff B).mp hB) ν
  have hcomp : liftHom.comp (Term.evalHom (freePAlgVar (Fin k))) = Term.evalHom ν :=
    Term.hom_ext fun i ↦ freePAlgLift_freePAlgVar ((mem_pAlgClass_iff B).mp hB) ν i
  have hsurj_lift : Function.Surjective liftHom := fun b ↦ by
    obtain ⟨t, ht⟩ := hsurj_eval b
    exact ⟨Term.evalHom (freePAlgVar (Fin k)) t, by rwa [← hcomp, Hom.comp_apply] at ht⟩
  have hfin_free : Finite (freePAlgebra (Fin k)) :=
    Finite.of_equiv (_root_.UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ
      (freePAlgFinEquiv k).symm.toEquiv
  exact Finite.of_surjective liftHom hsurj_lift

/-- Every subvariety of `pAlgClass.{w}` is locally finite. -/
theorem isLocallyFiniteClass_of_subset_pAlgClass
    {V : Set (Bundled.{w} pAlgLanguage.Structure)} (hV : V ⊆ pAlgClass.{w}) :
    IsLocallyFiniteClass V :=
  IsLocallyFiniteClass.mono hV isLocallyFiniteClass_pAlgClass

/-- Every finite subdirectly irreducible distributive $p$-algebra `T` is isomorphic to
`LeeAlgebra n` for some `n : ℕ`. -/
theorem exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible (T : Type*)
    [str : pAlgLanguage.Structure T] [Finite T]
    (hT : pAlgVariety.Models T) (hsi : IsSubdirectlyIrreducible pAlgLanguage T) :
    ∃ n : ℕ, Nonempty (T ≃[pAlgLanguage] LeeAlgebra n) := by
  let _ := str
  obtain ⟨instP, instT, instD, rfl⟩ := (models_pAlgVariety_iff T).mp hT
  let e₁ : T ≃[pAlgLanguage] (_root_.UpperSet (PrimeFilterSpectrum T))ᵒᵈ :=
    (PrimeFilterSpectrum.evalEquiv T).toLanguageEquiv
  have hsi' :
      IsSubdirectlyIrreducible pAlgLanguage (_root_.UpperSet (PrimeFilterSpectrum T))ᵒᵈ :=
    (e₁.isSubdirectlyIrreducible_iff).mp hsi
  obtain ⟨n, ⟨iso⟩⟩ := UpperSet.exists_orderIso_leePoset_of_isSubdirectlyIrreducible hsi'
  let e₂ : (_root_.UpperSet (PrimeFilterSpectrum T))ᵒᵈ ≃[pAlgLanguage]
      (_root_.UpperSet (LeePoset n))ᵒᵈ :=
    (PAlgEquiv.ofOrderIso (OrderIso.dual (_root_.UpperSet.map iso))).toLanguageEquiv
  let e₃ : (_root_.UpperSet (LeePoset n))ᵒᵈ ≃[pAlgLanguage] LeeAlgebra n :=
    (LeeAlgebra.dualLeePosetEquiv n).symm.toLanguageEquiv
  exact ⟨n, ⟨e₃.comp (e₂.comp e₁)⟩⟩

/-- **Lee's Subvariety Classification Theorem**: every equational subvariety `V` of
distributive $p$-algebras (`pAlgClass.{w}`) equals `trivialPAlgClass.{w}`, `leeVarietyClass.{w} n`
for some `n : ℕ`, or `pAlgClass.{w}`. -/
theorem lee_subvariety_classification {V : Set (Bundled.{w} pAlgLanguage.Structure)}
    (hVvar : IsEquationalVariety V) (hVp : V ⊆ pAlgClass.{w}) :
    V = trivialPAlgClass.{w} ∨ (∃ n : ℕ, V = leeVarietyClass.{w} n) ∨ V = pAlgClass.{w} := by
  classical
  let S : Set ℕ := {n : ℕ | Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)) ∈ V}
  have hclV := isEquationalVariety_iff_closed.mp hVvar
  by_cases hunb : ∀ m : ℕ, ∃ n ∈ S, m ≤ n
  · right; right
    refine Set.Subset.antisymm hVp ?_
    refine subset_of_forall_finite_si_mem isEquationalVariety_pAlgClass hVvar
      isLocallyFiniteClass_pAlgClass fun T hTp hTfin hTsi ↦ ?_
    obtain ⟨m, ⟨e⟩⟩ := exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible T hTp hTsi
    obtain ⟨n, hnS, hmn⟩ := hunb m
    let emb : T ↪[pAlgLanguage] ULift.{w} (LeeAlgebra n) :=
      (Language.Equiv.ulift pAlgLanguage (LeeAlgebra n)).symm.toEmbedding.comp
        ((LeeAlgebra.embedOfLE hmn).comp e.toEmbedding)
    exact hclV.2.1 ⟨Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n)),
      hnS, ⟨emb⟩⟩
  · push Not at hunb
    obtain ⟨B, hB⟩ := hunb
    by_cases hSne : S.Nonempty
    · right; left
      let SF : Finset ℕ := (Finset.range B).filter (· ∈ S)
      have hSFne : SF.Nonempty := by
        obtain ⟨n₀, hn₀⟩ := hSne
        exact ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB n₀ hn₀), hn₀⟩⟩
      let n : ℕ := SF.max' hSFne
      have hnS : n ∈ S := (Finset.mem_filter.mp (SF.max'_mem hSFne)).2
      have hle_n : ∀ m ∈ S, m ≤ n := fun m hm ↦
        Finset.le_max' SF m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hB m hm), hm⟩)
      refine ⟨n, Set.Subset.antisymm ?_ ?_⟩
      · refine subset_of_forall_finite_si_mem hVvar (isEquationalVariety_leeVarietyClass n)
          (isLocallyFiniteClass_of_subset_pAlgClass hVp) fun T hTV hTfin hTsi ↦ ?_
        obtain ⟨m, ⟨e⟩⟩ := exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible T (hVp hTV) hTsi
        let eUp : ULift.{w} (LeeAlgebra m) ≃[pAlgLanguage] T :=
          e.symm.comp (Language.Equiv.ulift pAlgLanguage (LeeAlgebra m))
        have hmS : m ∈ S := hclV.2.1 ⟨T, hTV, ⟨eUp.toEmbedding⟩⟩
        have hm_lee : (leeVariety n).Models (LeeAlgebra m) :=
          (models_leeVariety_iff n (LeeAlgebra m)).mpr
            ⟨models_pAlgVariety_of_complPseudocomplementedLattice (LeeAlgebra m),
              leeAlgebra_satisfies_leeEquation_of_le (hle_n m hmS)⟩
        exact hm_lee.of_equiv e.symm
      · have hsub : ({Bundled.of (c := pAlgLanguage.Structure) (ULift.{w} (LeeAlgebra n))} :
            Set (Bundled.{w} pAlgLanguage.Structure)) ⊆ V :=
          Set.singleton_subset_iff.mpr hnS
        intro M hM
        rw [mem_leeVarietyClass_iff, models_leeVariety_iff_mem_classHSP_ulift] at hM
        rw [isEquationalVariety_iff_eq_classHSP.mp hVvar]
        exact classHSP_mono hsub hM
    · left
      rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine Set.Subset.antisymm ?_ (trivialPAlgClass_subset_of_isEquationalVariety hVvar)
      refine subset_of_forall_finite_si_mem hVvar isEquationalVariety_trivialPAlgClass
        (isLocallyFiniteClass_of_subset_pAlgClass hVp) fun T hTV hTfin hTsi ↦ ?_
      obtain ⟨m, ⟨e⟩⟩ := exists_equiv_leeAlgebra_of_isSubdirectlyIrreducible T (hVp hTV) hTsi
      let eUp : ULift.{w} (LeeAlgebra m) ≃[pAlgLanguage] T :=
        e.symm.comp (Language.Equiv.ulift pAlgLanguage (LeeAlgebra m))
      have hmS : m ∈ S := hclV.2.1 ⟨T, hTV, ⟨eUp.toEmbedding⟩⟩
      rw [hSne] at hmS
      exact False.elim hmS

end SubvarietyLattice

/-! ### Equational Free Algebra Comparison and Splitting Quasi-Identities -/

section FreePAlgebraComparison

private lemma pAlgClass_models_freeAlgebra (X : Type w) :
    pAlgVariety.Models (FreeAlgebra pAlgClass.{w'} X) :=
  (Variety.Models.pi fun j : FreeAlgebra.SeparatingIdx pAlgClass.{w'} X ↦
    (mem_pAlgClass_iff _).mp
      (FreeAlgebra.separatingStruct_mem pAlgClass.{w'} X j)).of_injective
    (FreeAlgebra.residualHom pAlgClass.{w'} X)
    (FreeAlgebra.residualHom_injective pAlgClass.{w'} X)

private lemma freePAlgebra_satisfies_equationalCongruence (X : Type w)
    ⦃t₁ t₂ : pAlgLanguage.Term X⦄
    (ht : equationalCongruence pAlgClass.{w'} X t₁ t₂) :
    SatisfiesEquation (freePAlgebra X) t₁ t₂ := by
  classical
  rw [satisfiesEquation_iff]
  intro u
  let S : Finset X := t₁.varFinset ∪ t₂.varFinset
  let T : pAlgLanguage.Substructure (freePAlgebra X) :=
    Substructure.closure pAlgLanguage (u '' (S : Set X))
  have hTfin : Finite T := Set.finite_coe_iff.mp <|
    isLocallyFiniteClass_pAlgClass (Bundled.of (c := pAlgLanguage.Structure) (freePAlgebra X))
      (freePAlgebra_models_pAlgVariety X) (u '' (S : Set X)) (Set.Finite.image u S.finite_toSet)
  let _ : Fintype T := Fintype.ofFinite T
  let n := Fintype.card T
  let e : T ≃ ULift.{w'} (Fin n) :=
    (Fintype.equivFin T).trans (_root_.Equiv.ulift.{w'} (α := Fin n)).symm
  let _ : pAlgLanguage.Structure (ULift.{w'} (Fin n)) :=
    { funMap := fun f xs ↦ e (Structure.funMap f fun i ↦ e.symm (xs i))
      RelMap := fun r _ ↦ Empty.elim r }
  let iso : T ≃[pAlgLanguage] ULift.{w'} (Fin n) :=
    { toEquiv := e
      map_fun' := @fun _ f xs ↦ by
        change e (Structure.funMap f xs) =
          e (Structure.funMap f fun i ↦ e.symm (e (xs i)))
        simp only [_root_.Equiv.symm_apply_apply]
      map_rel' := @fun _ r ↦ Empty.elim r }
  have hTmod : pAlgVariety.Models T :=
    (freePAlgebra_models_pAlgVariety X).substructure T
  have hUmem : Bundled.of (c := pAlgLanguage.Structure) (ULift.{w'} (Fin n)) ∈ pAlgClass.{w'} :=
    hTmod.of_equiv iso
  have hUsat : SatisfiesEquation (ULift.{w'} (Fin n)) t₁ t₂ :=
    equationalCongruence_rel.mp ht _ hUmem
  have hTsat : SatisfiesEquation T t₁ t₂ := (iso.satisfiesEquation_iff).mpr hUsat
  have hbot_mem : Structure.funMap (L := pAlgLanguage) PAlgFunc.bot Fin.elim0 ∈ T :=
    T.fun_mem PAlgFunc.bot Fin.elim0 fun i ↦ Fin.elim0 i
  let botT : T := ⟨Structure.funMap (L := pAlgLanguage) PAlgFunc.bot Fin.elim0, hbot_mem⟩
  let uT : X → T := fun x ↦
    if hx : x ∈ S then ⟨u x, Substructure.subset_closure ⟨x, hx, rfl⟩⟩ else botT
  have hsub₁ : t₁.realize u = T.subtype (t₁.realize uT) := by
    rw [← HomClass.realize_term T.subtype]
    refine Term.realize_congr_varFinset t₁ fun x hx ↦ ?_
    have hxS : x ∈ S := Finset.mem_union_left _ hx
    simp [uT, hxS]
  have hsub₂ : t₂.realize u = T.subtype (t₂.realize uT) := by
    rw [← HomClass.realize_term T.subtype]
    refine Term.realize_congr_varFinset t₂ fun x hx ↦ ?_
    have hxS : x ∈ S := Finset.mem_union_right _ hx
    simp [uT, hxS]
  rw [hsub₁, hsub₂, satisfiesEquation_iff.mp hTsat uT]

private noncomputable def freePAlgToFreeAlgHom (X : Type w) :
    freePAlgebra X →[pAlgLanguage] FreeAlgebra pAlgClass.{w'} X :=
  freePAlgLift (pAlgClass_models_freeAlgebra.{w, w'} X) (FreeAlgebra.iot pAlgClass.{w'} X)

private noncomputable def freeAlgToFreePAlgHom (X : Type w) :
    FreeAlgebra pAlgClass.{w'} X →[pAlgLanguage] freePAlgebra X :=
  FreeAlgebra.lift (freePAlgebra_satisfies_equationalCongruence.{w, w'} X) (freePAlgVar X)

private lemma freePAlgToFreeAlgHom_left_inv (X : Type w) (a : freePAlgebra X) :
    freeAlgToFreePAlgHom.{w, w'} X (freePAlgToFreeAlgHom.{w, w'} X a) = a := by
  have hleft : (freeAlgToFreePAlgHom.{w, w'} X).comp (freePAlgToFreeAlgHom.{w, w'} X) =
      Hom.id pAlgLanguage (freePAlgebra X) :=
    freePAlgebra_hom_ext fun x ↦ by
      change freeAlgToFreePAlgHom.{w, w'} X
          (freePAlgToFreeAlgHom.{w, w'} X (freePAlgVar X x)) = freePAlgVar X x
      simp only [freePAlgToFreeAlgHom, freeAlgToFreePAlgHom, freePAlgLift_freePAlgVar,
        FreeAlgebra.lift_iot]
  exact DFunLike.congr_fun hleft a

private lemma freePAlgToFreeAlgHom_right_inv (X : Type w)
    (b : FreeAlgebra pAlgClass.{w'} X) :
    freePAlgToFreeAlgHom.{w, w'} X (freeAlgToFreePAlgHom.{w, w'} X b) = b := by
  have hright : (freePAlgToFreeAlgHom.{w, w'} X).comp (freeAlgToFreePAlgHom.{w, w'} X) =
      Hom.id pAlgLanguage (FreeAlgebra pAlgClass.{w'} X) :=
    FreeAlgebra.hom_ext fun x ↦ by
      change freePAlgToFreeAlgHom.{w, w'} X
          (freeAlgToFreePAlgHom.{w, w'} X (FreeAlgebra.iot pAlgClass.{w'} X x)) =
        FreeAlgebra.iot pAlgClass.{w'} X x
      simp only [freePAlgToFreeAlgHom, freeAlgToFreePAlgHom, FreeAlgebra.lift_iot,
        freePAlgLift_freePAlgVar]
  exact DFunLike.congr_fun hright b

/-- Canonical `pAlgLanguage`-isomorphism between `freePAlgebra X` and Birkhoff's equational free
algebra `FreeAlgebra pAlgClass.{w'} X`. -/
noncomputable def freePAlgebraEquivFreeAlgebra (X : Type w) :
    freePAlgebra X ≃[pAlgLanguage] FreeAlgebra pAlgClass.{w'} X where
  toEquiv :=
    { toFun := freePAlgToFreeAlgHom.{w, w'} X
      invFun := freeAlgToFreePAlgHom.{w, w'} X
      left_inv := freePAlgToFreeAlgHom_left_inv.{w, w'} X
      right_inv := freePAlgToFreeAlgHom_right_inv.{w, w'} X }
  map_fun' := (freePAlgToFreeAlgHom.{w, w'} X).map_fun'
  map_rel' := @fun _ r ↦ Empty.elim r

/-- `freePAlgebraEquivFreeAlgebra` maps `freePAlgVar X x` to `FreeAlgebra.iot pAlgClass X x`. -/
@[simp, grind =]
theorem freePAlgebraEquivFreeAlgebra_freePAlgVar (X : Type w) (x : X) :
    (freePAlgebraEquivFreeAlgebra.{w, w'} X) (freePAlgVar X x) =
      FreeAlgebra.iot pAlgClass.{w'} X x := by
  change freePAlgToFreeAlgHom.{w, w'} X (freePAlgVar X x) = _
  unfold freePAlgToFreeAlgHom
  exact freePAlgLift_freePAlgVar (pAlgClass_models_freeAlgebra.{w, w'} X)
    (FreeAlgebra.iot pAlgClass.{w'} X) x

end FreePAlgebraComparison

/-! ### Splitting Quasi-Identity $\mathbf{qb}_n$ ($n \ge 3$) on Free $p$-Algebras -/

section FreePAlgebraSplitting

private lemma exists_isMax_map_eq_of_surjective {X Y : Type*} [Preorder X] [Preorder Y]
    {f : X →ₚₚ Y} (hf : Function.Surjective f) {y : Y} (hy : IsMax y) :
    ∃ w : X, IsMax w ∧ f w = y := by
  obtain ⟨x, rfl⟩ := hf y
  have hmem : f x ∈ f '' Order.maxAbove x := by
    rw [f.map_maxAbove]
    exact Order.mem_maxAbove_self_iff.mpr hy
  obtain ⟨w, hw, hfw⟩ := hmem
  exact ⟨w, (Order.mem_maxAbove_iff.mp hw).2, hfw⟩

/-- For `3 ≤ n`, `2 ≤ m`, and every `k : ℕ`, there is no surjective $\mathrm{pp}$-morphism
`FreePAlgebraPoset m k →ₚₚ LeePoset n`. -/
theorem not_exists_surjective_ppMorphism_freePAlgebraPoset_leePoset {n m k : ℕ}
    (hn : 3 ≤ n) (hm : 2 ≤ m) :
    ¬ ∃ f : FreePAlgebraPoset m k →ₚₚ LeePoset n, Function.Surjective f := by
  rintro ⟨f, hf⟩
  let a₀ : LeePoset n := LeePoset.atom ⟨0, by omega⟩
  let a₁ : LeePoset n := LeePoset.atom ⟨1, by omega⟩
  obtain ⟨α, hα, hfα⟩ := exists_isMax_map_eq_of_surjective hf (LeePoset.isMax_atom ⟨0, by omega⟩)
  obtain ⟨β, hβ, hfβ⟩ := exists_isMax_map_eq_of_surjective hf (LeePoset.isMax_atom ⟨1, by omega⟩)
  obtain ⟨z, hz⟩ := FreePAlgebraPoset.exists_maxAbove_eq_pair hm hα hβ
  have hmax_fz : Order.maxAbove (f z) = {a₀, a₁} := by
    rw [← f.map_maxAbove z, hz, Set.image_insert_eq, Set.image_singleton, hfα, hfβ]
  have hfin : Order.maxAboveFinset (f z) = {a₀, a₁} := by
    apply Finset.coe_inj.mp
    rw [Order.coe_maxAboveFinset, hmax_fz, Finset.coe_insert, Finset.coe_singleton]
  have hne : a₀ ≠ a₁ := fun h ↦ by
    have hidx := LeePoset.atom_injective n h
    simp [Fin.ext_iff] at hidx
  have hcard : (Order.maxAboveFinset (f z)).card = 2 := by
    rw [hfin, Finset.card_pair hne]
  rcases LeePoset.card_maxAboveFinset_leePoset n (f z) with h1 | hn' <;> omega

/-- For `3 ≤ n`, every free algebra `leeFreeAlgebra m X` in any Lee variety $\mathsf{Pa}_m$ models
`splittingQuasiIdentity n`. -/
theorem leeFreeAlgebra_holds_splittingQuasiIdentity {n : ℕ} (hn : 3 ≤ n) (m : ℕ) (X : Type w) :
    (splittingQuasiIdentity n).Holds (leeFreeAlgebra m X) := by
  by_cases hm : m < n
  · have hmod : (leeVariety m).Models (leeFreeAlgebra m X) :=
      leeFreeAlgebra_models_leeVariety m X
    obtain ⟨P, ⟨ι, fam, hfam, ⟨eP⟩⟩, ⟨emb⟩⟩ :=
      (models_leeVariety_iff_mem_classS_classP_ulift m
        (Bundled.of (c := pAlgLanguage.Structure) (leeFreeAlgebra m X))).mp hmod
    have hLee : (splittingQuasiIdentity n).Holds (LeeAlgebra m) :=
      leeAlgebra_holds_splittingQuasiIdentity_of_lt hm
    have hPi : (splittingQuasiIdentity n).Holds (∀ i : ι, fam i) :=
      QuasiIdentity.Holds.pi fun i ↦ by
        rw [Set.mem_singleton_iff.mp (hfam i)]
        exact hLee.of_equiv (Language.Equiv.ulift pAlgLanguage (LeeAlgebra m)).symm
    exact (hPi.of_equiv eP.symm).of_embedding emb
  · have hm2 : 2 ≤ m := by omega
    have hfin : ∀ k : ℕ,
        (splittingQuasiIdentity n).Holds
          (Quasivariety.freeObj (leeVariety m).toQuasivariety (Fin k)) := fun k ↦ by
      have hposet :
          (splittingQuasiIdentity n).Holds (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ :=
        (holds_splittingQuasiIdentity_iff_not_exists_surjective_ppMorphism
          (X := FreePAlgebraPoset m k) (by omega : 1 ≤ n)).mpr
          (not_exists_surjective_ppMorphism_freePAlgebraPoset_leePoset hn hm2)
      exact hposet.of_equiv
        ((leeFreeAlgebraEquivFreeObj m (Fin k)).comp (leeFreeFinEquiv m k).symm)
    have hX := Quasivariety.holds_of_forall_fin_freeObj (leeVariety m).toQuasivariety
      (splittingQuasiIdentity n) hfin X
    exact hX.of_equiv (leeFreeAlgebraEquivFreeObj m X).symm

/-- For `3 ≤ n`, every free distributive $p$-algebra `freePAlgebra X` in $\mathsf{Pa}$ models
`splittingQuasiIdentity n`. -/
theorem freePAlgebra_holds_splittingQuasiIdentity {n : ℕ} (hn : 3 ≤ n) (X : Type w) :
    (splittingQuasiIdentity n).Holds (freePAlgebra X) := by
  have hfin : ∀ k : ℕ,
      (splittingQuasiIdentity n).Holds
        (Quasivariety.freeObj pAlgVariety.toQuasivariety (Fin k)) := fun k ↦ by
    have hlee : (splittingQuasiIdentity n).Holds (leeFreeAlgebra (2 ^ k) (Fin k)) :=
      leeFreeAlgebra_holds_splittingQuasiIdentity hn (2 ^ k) (Fin k)
    have hdual : (splittingQuasiIdentity n).Holds
        (_root_.UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ :=
      hlee.of_equiv (leeFreeFinEquiv (2 ^ k) k)
    exact hdual.of_equiv
      ((freePAlgebraEquivFreeObj (Fin k)).comp (freePAlgFinEquiv k).symm)
  have hX := Quasivariety.holds_of_forall_fin_freeObj pAlgVariety.toQuasivariety
    (splittingQuasiIdentity n) hfin X
  exact hX.of_equiv (freePAlgebraEquivFreeObj X).symm

/-- The class of all relatively free distributive $p$-algebras across all equational subvarieties of
`pAlgClass`. -/
@[expose]
def relFreePAlgebraClass : Set (Bundled.{w} pAlgLanguage.Structure) :=
  {B : Bundled.{w} pAlgLanguage.Structure |
    ∃ (V : Set (Bundled.{w'} pAlgLanguage.Structure)) (X : Type w),
      IsEquationalVariety V ∧ V ⊆ pAlgClass.{w'} ∧
        Nonempty (B ≃[pAlgLanguage] FreeAlgebra V X)}

/-- Definitional expansion of `relFreePAlgebraClass`. -/
theorem relFreePAlgebraClass_def :
    relFreePAlgebraClass.{w, w'} =
      {B : Bundled.{w} pAlgLanguage.Structure |
        ∃ (V : Set (Bundled.{w'} pAlgLanguage.Structure)) (X : Type w),
          IsEquationalVariety V ∧ V ⊆ pAlgClass.{w'} ∧
            Nonempty (B ≃[pAlgLanguage] FreeAlgebra V X)} :=
  rfl

/-- Membership characterization for `relFreePAlgebraClass`. -/
@[grind =]
theorem mem_relFreePAlgebraClass_iff (B : Bundled.{w} pAlgLanguage.Structure) :
    B ∈ relFreePAlgebraClass.{w, w'} ↔
      ∃ (V : Set (Bundled.{w'} pAlgLanguage.Structure)) (X : Type w),
        IsEquationalVariety V ∧ V ⊆ pAlgClass.{w'} ∧
          Nonempty (B ≃[pAlgLanguage] FreeAlgebra V X) :=
  Iff.rfl

/-- Every Lee free algebra `leeFreeAlgebra m X` belongs to `relFreePAlgebraClass`. -/
theorem leeFreeAlgebra_mem_relFreePAlgebraClass (m : ℕ) (X : Type w) :
    Bundled.of (c := pAlgLanguage.Structure) (leeFreeAlgebra m X) ∈
      relFreePAlgebraClass.{w, w'} :=
  ⟨leeVarietyClass.{w'} m, X, isEquationalVariety_leeVarietyClass m,
    leeVarietyClass_subset_pAlgClass m, ⟨leeFreeAlgebraEquivFreeAlgebra m X⟩⟩

/-- Every free distributive $p$-algebra `freePAlgebra X` belongs to `relFreePAlgebraClass`. -/
theorem freePAlgebra_mem_relFreePAlgebraClass (X : Type w) :
    Bundled.of (c := pAlgLanguage.Structure) (freePAlgebra X) ∈
      relFreePAlgebraClass.{w, w'} :=
  ⟨pAlgClass.{w'}, X, isEquationalVariety_pAlgClass, Set.Subset.rfl,
    ⟨freePAlgebraEquivFreeAlgebra X⟩⟩

private lemma exists_fin_factorization_of_mem_relFree_nontrivial
    {B : Type w₁} [pAlgLanguage.Structure B] [Finite B]
    {A : Bundled.{w} pAlgLanguage.Structure}
    (hA : A ∈ relFreePAlgebraClass.{w, w'}) (hAnt : Nontrivial A)
    (φ : B →[pAlgLanguage] A) :
    ∃ (m k : ℕ) (ψ : B →[pAlgLanguage] (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ)
      (ι : (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ →[pAlgLanguage] A),
      Function.Injective ι ∧ ι.comp ψ = φ := by
  rcases hA with ⟨V, X, hVvar, hVp, ⟨eA⟩⟩
  rcases lee_subvariety_classification hVvar hVp with rfl | ⟨m, rfl⟩ | rfl
  · exfalso
    have hsat : SatisfiesEquation (FreeAlgebra trivialPAlgClass.{w'} X)
        (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2)) :=
      FreeAlgebra.satisfiesEquation_of_equationalCongruence X fun C hC ↦ by
        rw [mem_trivialPAlgClass_iff] at hC
        intro _
        exact Subsingleton.elim _ _
    have hsub : Subsingleton (FreeAlgebra trivialPAlgClass.{w'} X) := ⟨fun x y ↦
      satisfiesEquation_iff.mp hsat ![x, y]⟩
    exact absurd ⟨fun x y ↦ eA.injective (Subsingleton.elim _ _)⟩ (@not_subsingleton A hAnt)
  · let eFree := (leeFreeAlgebraEquivFreeObj m X).symm.comp
      ((leeFreeAlgebraEquivFreeAlgebra.{w, w'} m X).symm.comp eA)
    obtain ⟨k, ψ₀, ι₀, hι₀_inj, hcomp⟩ :=
      Quasivariety.exists_fin_factorization_of_finite (leeVariety m).toQuasivariety
        (eFree.toHom.comp φ)
    let eFin : Quasivariety.freeObj (leeVariety m).toQuasivariety (Fin k) ≃[pAlgLanguage]
        (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ :=
      (leeFreeFinEquiv m k).comp (leeFreeAlgebraEquivFreeObj m (Fin k)).symm
    let ψ : B →[pAlgLanguage] (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ := eFin.toHom.comp ψ₀
    let ι : (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ →[pAlgLanguage] A :=
      eFree.symm.toHom.comp (ι₀.comp eFin.symm.toHom)
    refine ⟨m, k, ψ, ι, eFree.symm.injective.comp (hι₀_inj.comp eFin.symm.injective), ?_⟩
    ext b
    change eFree.symm (ι₀ (eFin.symm (eFin (ψ₀ b)))) = φ b
    rw [eFin.symm_apply_apply]
    have hb : ι₀ (ψ₀ b) = eFree (φ b) := DFunLike.congr_fun hcomp b
    rw [hb, eFree.symm_apply_apply]
  · let eFree := (freePAlgebraEquivFreeObj X).symm.comp
      ((freePAlgebraEquivFreeAlgebra.{w, w'} X).symm.comp eA)
    obtain ⟨k, ψ₀, ι₀, hι₀_inj, hcomp⟩ :=
      Quasivariety.exists_fin_factorization_of_finite pAlgVariety.toQuasivariety
        (eFree.toHom.comp φ)
    let eFin : Quasivariety.freeObj pAlgVariety.toQuasivariety (Fin k) ≃[pAlgLanguage]
        (_root_.UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ :=
      (freePAlgFinEquiv k).comp (freePAlgebraEquivFreeObj (Fin k)).symm
    let ψ : B →[pAlgLanguage] (_root_.UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ :=
      eFin.toHom.comp ψ₀
    let ι : (_root_.UpperSet (FreePAlgebraPoset (2 ^ k) k))ᵒᵈ →[pAlgLanguage] A :=
      eFree.symm.toHom.comp (ι₀.comp eFin.symm.toHom)
    refine ⟨2 ^ k, k, ψ, ι, eFree.symm.injective.comp (hι₀_inj.comp eFin.symm.injective), ?_⟩
    ext b
    change eFree.symm (ι₀ (eFin.symm (eFin (ψ₀ b)))) = φ b
    rw [eFin.symm_apply_apply]
    have hb : ι₀ (ψ₀ b) = eFree (φ b) := DFunLike.congr_fun hcomp b
    rw [hb, eFree.symm_apply_apply]

/-- **Finite-product reduction for finite models of $Q(\mathcal{F})$**: every finite
`pAlgLanguage`-structure `B` modeling `quasivarietyOf relFreePAlgebraClass.{w, w'}` embeds into a
finite direct product of dual upper-set algebras `(UpperSet (FreePAlgebraPoset (m i) (k i)))ᵒᵈ`.
-/
theorem exists_finite_pi_embedding_freePAlgebraPoset_of_models_relFree
    {B : Type w₁} [str : pAlgLanguage.Structure B] [Finite B]
    (hB : (quasivarietyOf relFreePAlgebraClass.{w, w'}).Models B) :
    ∃ (I : Type w₁) (_ : Fintype I) (m k : I → ℕ),
      Nonempty (@Embedding pAlgLanguage B
        (∀ i : I, (_root_.UpperSet (FreePAlgebraPoset (m i) (k i)))ᵒᵈ) str
        (@piStructure pAlgLanguage I
          (fun i : I ↦ (_root_.UpperSet (FreePAlgebraPoset (m i) (k i)))ᵒᵈ)
          (fun i : I ↦ _root_.UpperSet.instPAlgStructure (FreePAlgebraPoset (m i) (k i))))) := by
  classical
  obtain ⟨I₀, hI₀fin, A, hAK, ⟨emb⟩⟩ := exists_finite_pi_embedding_of_models_quasivarietyOf hB
  let I : Type w₁ := {i : I₀ // Nontrivial (A i)}
  let _ : Fintype I := Fintype.ofFinite I
  have hfac : ∀ i : I, ∃ (m k : ℕ)
      (ψ : B →[pAlgLanguage] (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ)
      (ι : (_root_.UpperSet (FreePAlgebraPoset m k))ᵒᵈ →[pAlgLanguage] A i.val),
      Function.Injective ι ∧ ι.comp ψ =
        (Hom.proj pAlgLanguage (fun j ↦ (A j : Type w)) i.val).comp emb.toHom := fun i ↦
    exists_fin_factorization_of_mem_relFree_nontrivial (hAK i.val) i.property _
  choose m k ψ ι hι_inj hcomp using hfac
  let _ : pAlgLanguage.Structure
      (∀ i : I, (_root_.UpperSet (FreePAlgebraPoset (m i) (k i)))ᵒᵈ) :=
    @piStructure pAlgLanguage I
      (fun i : I ↦ (_root_.UpperSet (FreePAlgebraPoset (m i) (k i)))ᵒᵈ)
      (fun i : I ↦ _root_.UpperSet.instPAlgStructure (FreePAlgebraPoset (m i) (k i)))
  let π := Hom.pi ψ
  refine ⟨I, inferInstance, m, k, ⟨⟨⟨π, fun x y hxy ↦ ?_⟩, π.map_fun', @fun _ r ↦ Empty.elim r⟩⟩⟩
  by_contra hne
  have hne_pi : emb x ≠ emb y := fun h ↦ hne (emb.injective h)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_pi
  have hnt : Nontrivial (A i₀) := ⟨⟨emb x i₀, emb y i₀, hi₀⟩⟩
  let i : I := ⟨i₀, hnt⟩
  have hψeq : ψ i x = ψ i y := congr_fun hxy i
  have hcomp_x := congrArg (fun f : B →[pAlgLanguage] A i₀ ↦ f x) (hcomp i)
  have hcomp_y := congrArg (fun f : B →[pAlgLanguage] A i₀ ↦ f y) (hcomp i)
  change ι i (ψ i x) = emb x i₀ at hcomp_x
  change ι i (ψ i y) = emb y i₀ at hcomp_y
  exact hi₀ (hcomp_x.symm.trans ((congrArg (ι i) hψeq).trans hcomp_y))

/-- For `3 ≤ n`, every member of `relFreePAlgebraClass` models `qbQuasivariety n`. -/
theorem relFreePAlgebraClass_models_qbQuasivariety {n : ℕ} (hn : 3 ≤ n)
    {B : Bundled.{w} pAlgLanguage.Structure}
    (hB : B ∈ relFreePAlgebraClass.{w, w'}) :
    (qbQuasivariety n).Models B := by
  rw [models_qbQuasivariety_iff]
  rcases hB with ⟨V, X, hVvar, hVp, ⟨eB⟩⟩
  rcases lee_subvariety_classification hVvar hVp with rfl | ⟨m, rfl⟩ | rfl
  · have hsat : SatisfiesEquation (FreeAlgebra trivialPAlgClass.{w'} X)
        (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2)) :=
      FreeAlgebra.satisfiesEquation_of_equationalCongruence X fun C hC ↦ by
        rw [mem_trivialPAlgClass_iff] at hC
        intro _
        exact Subsingleton.elim _ _
    let _ : Subsingleton (FreeAlgebra trivialPAlgClass.{w'} X) :=
      ⟨fun x y ↦ satisfiesEquation_iff.mp hsat ![x, y]⟩
    exact (QuasiIdentity.Holds.of_subsingleton (splittingQuasiIdentity n) _).of_equiv eB.symm
  · exact (leeFreeAlgebra_holds_splittingQuasiIdentity hn m X).of_equiv
      (eB.symm.comp (leeFreeAlgebraEquivFreeAlgebra m X))
  · exact (freePAlgebra_holds_splittingQuasiIdentity hn X).of_equiv
      (eB.symm.comp (freePAlgebraEquivFreeAlgebra X))

/-- **Positive inclusion $Q(\mathcal{F}) \subseteq \mathrm{Mod}(\mathbf{qb}_n)$ ($n \ge 3$)**:
every model of the quasivariety generated by relatively free distributive $p$-algebras models
`qbQuasivariety n`. -/
theorem models_qbQuasivariety_of_models_relFreePAlgebraClass {n : ℕ} (hn : 3 ≤ n)
    {B : Type w₁} [pAlgLanguage.Structure B]
    (hB : (quasivarietyOf relFreePAlgebraClass.{w, w'}).Models B) :
    (qbQuasivariety n).Models B := by
  rw [models_qbQuasivariety_iff]
  exact hB (splittingQuasiIdentity n) fun M hM ↦
    (models_qbQuasivariety_iff n M).mp (relFreePAlgebraClass_models_qbQuasivariety hn hM)

/-- **Positive inclusion $Q(\mathbf{F}_n(X)) \subseteq \mathsf{Pa}_n^-$ ($n \ge 3$)**: for any
`3 ≤ n` and generator type `X : Type w`, every model of
`quasivarietyOf {Bundled.of (leeFreeAlgebra n X)}` models `paMinus n`. -/
theorem models_paMinus_of_models_leeFreeAlgebra {n : ℕ} (hn : 3 ≤ n) (X : Type w) {B : Type w'}
    [pAlgLanguage.Structure B]
    (hB : (quasivarietyOf
      ({Bundled.of (c := pAlgLanguage.Structure) (leeFreeAlgebra n X)} :
        Set (Bundled.{w} pAlgLanguage.Structure))).Models B) :
    (paMinus n).Models B := by
  rw [models_paMinus_iff]
  refine ⟨?_, ?_⟩
  · rw [← Variety.toQuasivariety_models_iff, Quasivariety.models_iff]
    intro q hq
    exact hB q fun M hM ↦ by
      rw [Set.mem_singleton_iff.mp hM]
      exact (Variety.toQuasivariety_models_iff _ _).mpr
        (leeFreeAlgebra_models_leeVariety n X) q hq
  · exact hB (splittingQuasiIdentity n) fun M hM ↦ by
      rw [Set.mem_singleton_iff.mp hM]
      exact leeFreeAlgebra_holds_splittingQuasiIdentity hn n X

end FreePAlgebraSplitting

end FirstOrder.Language

end PaperLib
