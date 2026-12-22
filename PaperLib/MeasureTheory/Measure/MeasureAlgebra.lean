module

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountableReal
public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Order.BooleanAlgebra.FreeAtomless
public import PaperLib.SetTheory.Forcing.ChainCondition
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Order.SymmDiff

/-!
# Measure Algebras, Metric Completeness, and the Localizability Hierarchy

This module develops the measure algebra quotient `MeasureTheory.MeasureAlgebra μ` of `(X, Σ, μ)`
modulo null symmetric difference, its strictly positive valuation and extended Fréchet–Nikodym
metric, its countable completeness, atom correspondence, and `L¹`-indicator metric completeness for
finite measures, and the countable chain condition (including its forcing-poset `ccc` bridge to
`Forcing.HasCCC`), `σ`-finite characterization, and strict localizability hierarchy
(`σ`-finite `<` localizable `<` semifinite `<` arbitrary).

## Main declarations

- `MeasureTheory.MeasureAlgebra`, `MeasureTheory.MeasureAlgebra.ofMeasurableSubtype`,
  `MeasureTheory.MeasureAlgebra.mk`, `MeasureTheory.MeasureAlgebra.measure`,
  `MeasureTheory.IsLocalizable`, `MeasureTheory.IsLocalizable.completeBooleanAlgebra`: quotient
  Boolean algebra, projection, valuation, localizable measures, and Dedekind completeness.
- `MeasureTheory.MeasureAlgebra.cSup`, `MeasureTheory.MeasureAlgebra.cInf`,
  `MeasureTheory.MeasureAlgebra.orderIsoOfMutuallyAC`, `MeasureTheory.MeasureAlgebra.isAtom_mk_iff`,
  `MeasureTheory.MeasureAlgebra.isAtomless_iff`,
  `MeasureTheory.isAtomless_iff_isSemifinite_and_measureAlgebra`,
  `MeasureTheory.MeasureAlgebra.isAtomless_iff_forall_not_measure_isAtom`,
  `MeasureTheory.MeasureAlgebra.isAtomless_and_not_isAtomless_top_smul_volume_Icc`,
  `MeasureTheory.MeasureAlgebra.toLp`, `MeasureTheory.MeasureAlgebra.instCompleteSpace`: countable
  operations, mutual-AC order isomorphism, atom correspondence, unconditional atomless bridge, and
  `L¹` metric completeness.
- `MeasureTheory.MeasureAlgebra.HasCountableChainCondition`,
  `MeasureTheory.MeasureAlgebra.hasCountableChainCondition_iff_forcingHasCCC`,
  `MeasureTheory.MeasureAlgebra.hasCountableChainCondition_iff_forcingHasChainCondition_aleph_one`,
  `MeasureTheory.MeasureAlgebra.instForcingHasCCCOfHasCountableChainCondition`,
  `MeasureTheory.MeasureAlgebra.completeBooleanAlgebraOfSFinite`,
  `MeasureTheory.sigmaFinite_iff_isSemifinite_and_hasCountableChainCondition`,
  `MeasureTheory.isLocalizable_and_not_hasCountableChainCondition_count_top_real`,
  `MeasureTheory.isSemifinite_and_not_isLocalizable_count_countableCocountable_real`: countable
  chain condition, forcing-poset `ccc` bridge, `s`-finite completeness, `σ`-finite
  characterization, and strict `ℝ` hierarchy.

## References

* Rabab Elarabi, Mouhssine El-Arabi, Mohamed Rhoudaf, *Certain properties of Generalization of
  $L^p-$Spaces for $0 < p < 1$*, arXiv:2205.10633 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Function
open scoped ENNReal NNReal symmDiff Topology

universe u

namespace MeasureTheory

/-! ### 1. Measure Algebra Quotient, Valuation, and Localizable Measures -/

section QuotientAndValuation
variable {X : Type*} [MeasurableSpace X]

/-- Null symmetric-difference congruence $A \sim_\mu B \iff \mu(A \triangle B) = 0$. -/
def MeasureAlgebra.setoid (μ : Measure X) : Setoid {A : Set X // MeasurableSet A} where
  r A B := μ (A.val ∆ B.val) = 0
  iseqv :=
    { refl := fun _ ↦ by simp
      symm := fun h ↦ by rwa [symmDiff_comm]
      trans := fun {A B C} hAB hBC ↦
        measure_mono_null (symmDiff_triangle A.val B.val C.val) (measure_union_null hAB hBC) }

/-- Equivalence relation characterization for `MeasureTheory.MeasureAlgebra.setoid`. -/
@[simp] theorem MeasureAlgebra.setoid_rel_iff {μ : Measure X}
    {A B : {A : Set X // MeasurableSet A}} :
    MeasureAlgebra.setoid μ A B ↔ μ (A.val ∆ B.val) = 0 := Iff.rfl

/-- The measure algebra $\mathcal{M}(\mu) := \Sigma / {\sim_\mu}$ modulo $\mu$-null symmetric
difference. -/
def MeasureAlgebra (μ : Measure X) : Type _ := Quotient (MeasureAlgebra.setoid μ)

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra`. -/
theorem MeasureAlgebra_def (μ : Measure X) :
    MeasureAlgebra μ = Quotient (MeasureAlgebra.setoid μ) := rfl

namespace MeasureAlgebra

/-- Constructive `BooleanAlgebra` instance on `MeasureTheory.MeasureAlgebra μ` ordered by
$[A] \le [B] \iff \mu(A \setminus B) = 0$. -/
instance instBooleanAlgebra (μ : Measure X) : BooleanAlgebra (MeasureAlgebra μ) where
  sup := Quotient.map₂ (fun A B ↦ ⟨A.val ∪ B.val, A.property.union B.property⟩) fun _ _ hA _ _ hB ↦
    measure_symmDiff_eq_zero_iff.mpr <|
      EventuallyEqSet.union (measure_symmDiff_eq_zero_iff.mp hA)
        (measure_symmDiff_eq_zero_iff.mp hB)
  inf := Quotient.map₂ (fun A B ↦ ⟨A.val ∩ B.val, A.property.inter B.property⟩) fun _ _ hA _ _ hB ↦
    measure_symmDiff_eq_zero_iff.mpr <|
      EventuallyEqSet.inter (measure_symmDiff_eq_zero_iff.mp hA)
        (measure_symmDiff_eq_zero_iff.mp hB)
  compl := Quotient.map (fun A ↦ ⟨A.valᶜ, A.property.compl⟩) fun _ _ hA ↦
    measure_symmDiff_eq_zero_iff.mpr <|
      EventuallyEqSet.compl (measure_symmDiff_eq_zero_iff.mp hA)
  sdiff := Quotient.map₂ (fun A B ↦ ⟨A.val \ B.val, A.property.diff B.property⟩) fun _ _ hA _ _ hB ↦
    measure_symmDiff_eq_zero_iff.mpr <|
      EventuallyEqSet.diff (measure_symmDiff_eq_zero_iff.mp hA)
        (measure_symmDiff_eq_zero_iff.mp hB)
  himp := Quotient.map₂
      (fun A B ↦ ⟨B.val ∪ A.valᶜ, B.property.union A.property.compl⟩) fun _ _ hA _ _ hB ↦
    measure_symmDiff_eq_zero_iff.mpr <|
      EventuallyEqSet.union (measure_symmDiff_eq_zero_iff.mp hB)
        (EventuallyEqSet.compl (measure_symmDiff_eq_zero_iff.mp hA))
  top := Quotient.mk (MeasureAlgebra.setoid μ) ⟨univ, MeasurableSet.univ⟩
  bot := Quotient.mk (MeasureAlgebra.setoid μ) ⟨∅, MeasurableSet.empty⟩
  le := Quotient.lift₂ (fun A B ↦ μ (A.val \ B.val) = 0) fun _ _ _ _ hA hB ↦
    congrArg (· = 0) <| measure_congr <|
      EventuallyEqSet.diff (measure_symmDiff_eq_zero_iff.mp hA)
        (measure_symmDiff_eq_zero_iff.mp hB)
  le_refl := Quotient.ind fun A ↦ by change μ (A.val \ A.val) = 0; simp
  le_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind
    exact fun hAB hBC ↦ measure_mono_null (sdiff_triangle _ _ _) (measure_union_null hAB hBC)
  le_antisymm := Quotient.ind₂ fun _ _ hAB hBA ↦ Quotient.sound (measure_union_null hAB hBA)
  le_sup_left := Quotient.ind₂ fun A B ↦ by
    change μ (A.val \ (A.val ∪ B.val)) = 0; rw [sdiff_eq_empty.mpr subset_union_left, measure_empty]
  le_sup_right := Quotient.ind₂ fun A B ↦ by
    change μ (B.val \ (A.val ∪ B.val)) =
        0; rw [sdiff_eq_empty.mpr subset_union_right, measure_empty]
  sup_le q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind; intro hAC hBC
    change μ ((_ ∪ _) \ _) = 0; rw [union_sdiff_distrib]; exact measure_union_null hAC hBC
  inf_le_left := Quotient.ind₂ fun A B ↦ by
    change μ ((A.val ∩ B.val) \ A.val) = 0; rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
  inf_le_right := Quotient.ind₂ fun A B ↦ by
    change μ ((A.val ∩ B.val) \ B.val) =
        0; rw [sdiff_eq_empty.mpr inter_subset_right, measure_empty]
  le_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind; intro hAB hAC
    change μ (_ \ (_ ∩ _)) = 0; rw [sdiff_inter]; exact measure_union_null hAB hAC
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    induction q₃ using Quotient.ind; change μ (((_ ∪ _) ∩ (_ ∪ _)) \ (_ ∪ (_ ∩ _))) = 0
    rw [← union_inter_distrib_left, Set.sdiff_self, measure_empty]
  inf_compl_le_bot := Quotient.ind fun A ↦ by change μ ((A.val ∩ A.valᶜ) \ ∅) = 0; simp
  top_le_sup_compl := Quotient.ind fun A ↦ by change μ (univ \ (A.val ∪ A.valᶜ)) = 0; simp
  le_top := Quotient.ind fun A ↦ by change μ (A.val \ univ) = 0; simp
  bot_le := Quotient.ind fun A ↦ by change μ (∅ \ A.val) = 0; simp
  sdiff_eq := Quotient.ind₂ fun A B ↦
    congrArg (Quotient.mk (MeasureAlgebra.setoid μ))
      (Subtype.ext (Set.sdiff_eq (s := A.val) (t := B.val)))
  himp_eq := Quotient.ind₂ fun _ _ ↦ rfl

/-- `MeasureTheory.MeasureAlgebra μ` is inhabited by $\bot = [\emptyset]$. -/
instance instInhabited (μ : Measure X) : Inhabited (MeasureAlgebra μ) := ⟨⊥⟩

end MeasureAlgebra

/-- Equivalence class $[A] \in \mathcal{M}(\mu)$ of a measurable set $A \subseteq X$. -/
def MeasureAlgebra.mk (μ : Measure X) (A : Set X) (hA : MeasurableSet A) : MeasureAlgebra μ :=
  Quotient.mk (MeasureAlgebra.setoid μ) ⟨A, hA⟩

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.mk`. -/
theorem MeasureAlgebra.mk_def (μ : Measure X) (A : Set X) (hA : MeasurableSet A) :
    MeasureAlgebra.mk μ A hA = Quotient.mk (MeasureAlgebra.setoid μ) ⟨A, hA⟩ := rfl

/-- Canonical surjective bounded lattice homomorphism onto `MeasureTheory.MeasureAlgebra μ`. -/
def MeasureAlgebra.ofMeasurableSubtype (μ : Measure X) :
    BoundedLatticeHom {A : Set X // MeasurableSet A} (MeasureAlgebra μ) :=
  ⟨⟨⟨Quotient.mk (MeasureAlgebra.setoid μ), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, rfl, rfl⟩

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.ofMeasurableSubtype`. -/
theorem MeasureAlgebra.ofMeasurableSubtype_def (μ : Measure X) :
    (MeasureAlgebra.ofMeasurableSubtype μ : {A : Set X // MeasurableSet A} → MeasureAlgebra μ) =
      Quotient.mk (MeasureAlgebra.setoid μ) := rfl

/-- Applying `MeasureTheory.MeasureAlgebra.ofMeasurableSubtype μ` to a measurable set yields its
measure-algebra class `MeasureAlgebra.mk μ A.1 A.2`. -/
@[simp, grind =] theorem MeasureAlgebra.ofMeasurableSubtype_apply (μ : Measure X)
    (A : {A : Set X // MeasurableSet A}) :
    MeasureAlgebra.ofMeasurableSubtype μ A = MeasureAlgebra.mk μ A.val A.property := rfl

/-- `MeasureTheory.MeasureAlgebra.ofMeasurableSubtype μ` is surjective. -/
theorem MeasureAlgebra.ofMeasurableSubtype_surjective (μ : Measure X) :
    Function.Surjective (MeasureAlgebra.ofMeasurableSubtype μ) := Quotient.mk_surjective

/-- Induction principle for `MeasureTheory.MeasureAlgebra` along `MeasureAlgebra.mk`. -/
@[elab_as_elim] theorem MeasureAlgebra.ind {μ : Measure X} {motive : MeasureAlgebra μ → Prop}
    (h : ∀ (A : Set X) (hA : MeasurableSet A), motive (MeasureAlgebra.mk μ A hA))
    (a : MeasureAlgebra μ) : motive a := Quotient.ind (fun A ↦ h A.val A.property) a

/-- The class of the empty set in `MeasureTheory.MeasureAlgebra μ` is $\bot$. -/
@[simp, grind =] theorem MeasureAlgebra.mk_empty (μ : Measure X) :
    MeasureAlgebra.mk μ ∅ MeasurableSet.empty = ⊥ := rfl

/-- The class of `Set.univ` in `MeasureTheory.MeasureAlgebra μ` is $\top$. -/
@[simp, grind =] theorem MeasureAlgebra.mk_univ (μ : Measure X) :
    MeasureAlgebra.mk μ univ MeasurableSet.univ = ⊤ := rfl

/-- `MeasureTheory.MeasureAlgebra.mk` maps set complements to Boolean complements. -/
@[simp, grind =] theorem MeasureAlgebra.mk_compl (μ : Measure X) {A : Set X}
    (hA : MeasurableSet A) :
    MeasureAlgebra.mk μ Aᶜ hA.compl = (MeasureAlgebra.mk μ A hA)ᶜ := rfl

/-- `MeasureTheory.MeasureAlgebra.mk` maps binary unions to Boolean joins. -/
@[simp, grind =] theorem MeasureAlgebra.mk_union (μ : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureAlgebra.mk μ (A ∪ B) (hA.union hB) =
      MeasureAlgebra.mk μ A hA ⊔ MeasureAlgebra.mk μ B hB := rfl

/-- `MeasureTheory.MeasureAlgebra.mk` maps binary intersections to Boolean meets. -/
@[simp, grind =] theorem MeasureAlgebra.mk_inter (μ : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureAlgebra.mk μ (A ∩ B) (hA.inter hB) =
      MeasureAlgebra.mk μ A hA ⊓ MeasureAlgebra.mk μ B hB := rfl

/-- `MeasureTheory.MeasureAlgebra.mk` maps set differences to Boolean differences. -/
@[simp, grind =] theorem MeasureAlgebra.mk_sdiff (μ : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureAlgebra.mk μ (A \ B) (hA.diff hB) =
      MeasureAlgebra.mk μ A hA \ MeasureAlgebra.mk μ B hB := rfl

/-- `MeasureTheory.MeasureAlgebra.mk` maps symmetric differences to Boolean symmetric
differences. -/
@[simp, grind =] theorem MeasureAlgebra.mk_symmDiff (μ : Measure X) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasureAlgebra.mk μ (A ∆ B) (hA.symmDiff hB) =
      MeasureAlgebra.mk μ A hA ∆ MeasureAlgebra.mk μ B hB := by
  change MeasureAlgebra.mk μ ((A \ B) ∪ (B \ A)) _ =
    (MeasureAlgebra.mk μ A hA \ MeasureAlgebra.mk μ B hB) ⊔
      (MeasureAlgebra.mk μ B hB \ MeasureAlgebra.mk μ A hA)
  rw [← mk_sdiff, ← mk_sdiff, ← mk_union]

/-- Two measurable sets represent the same element of `MeasureTheory.MeasureAlgebra μ` if and only
if their symmetric difference is $\mu$-null. -/
@[simp, grind =] theorem MeasureAlgebra.mk_eq_mk_iff {μ : Measure X} {A B : Set X}
    {hA : MeasurableSet A} {hB : MeasurableSet B} :
    MeasureAlgebra.mk μ A hA = MeasureAlgebra.mk μ B hB ↔ μ (A ∆ B) = 0 := Quotient.eq

/-- Order characterization in `MeasureTheory.MeasureAlgebra μ`: $[A] \le [B]$ if and only if
$\mu(A \setminus B) = 0$. -/
@[simp, grind =] theorem MeasureAlgebra.mk_le_mk_iff {μ : Measure X} {A B : Set X}
    {hA : MeasurableSet A} {hB : MeasurableSet B} :
    MeasureAlgebra.mk μ A hA ≤ MeasureAlgebra.mk μ B hB ↔ μ (A \ B) = 0 := Iff.rfl

/-- A measurable set represents $\bot$ in `MeasureTheory.MeasureAlgebra μ` if and only if it has
$\mu$-measure zero. -/
@[simp, grind =] theorem MeasureAlgebra.mk_eq_bot_iff {μ : Measure X} {A : Set X}
    {hA : MeasurableSet A} : MeasureAlgebra.mk μ A hA = ⊥ ↔ μ A = 0 := by
  rw [← mk_empty μ, mk_eq_mk_iff, ← Set.bot_eq_empty, symmDiff_bot]

/-- A measurable set represents $\top$ in `MeasureTheory.MeasureAlgebra μ` if and only if its
complement has $\mu$-measure zero. -/
@[simp, grind =] theorem MeasureAlgebra.mk_eq_top_iff {μ : Measure X} {A : Set X}
    {hA : MeasurableSet A} : MeasureAlgebra.mk μ A hA = ⊤ ↔ μ Aᶜ = 0 := by
  rw [← mk_univ μ, mk_eq_mk_iff, show A ∆ univ = Aᶜ by ext; simp [mem_symmDiff]]

/-- Two classes $[A], [B] \in \mathcal{M}(\mu)$ are disjoint if and only if $A$ and $B$ are
$\mu$-almost everywhere disjoint (`MeasureTheory.AEDisjoint`). -/
@[simp, grind =] theorem MeasureAlgebra.disjoint_mk_iff {μ : Measure X} {A B : Set X}
    {hA : MeasurableSet A} {hB : MeasurableSet B} :
    Disjoint (MeasureAlgebra.mk μ A hA) (MeasureAlgebra.mk μ B hB) ↔ AEDisjoint μ A B := by
  rw [disjoint_iff, ← mk_inter, mk_eq_bot_iff, AEDisjoint]

/-- Strictly positive valuation $\bar{\mu}([A]) := \mu(A)$ on `MeasureAlgebra μ`. -/
noncomputable def MeasureAlgebra.measure {μ : Measure X} : MeasureAlgebra μ → ℝ≥0∞ :=
  Quotient.lift (fun A ↦ μ A.val) (fun _ _ h ↦ measure_congr (measure_symmDiff_eq_zero_iff.mp h))

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.measure`. -/
theorem MeasureAlgebra.measure_def {μ : Measure X} (a : MeasureAlgebra μ) :
    a.measure = Quotient.lift (fun A ↦ μ A.val)
      (fun _ _ h ↦ measure_congr (measure_symmDiff_eq_zero_iff.mp h)) a := rfl

/-- Evaluating the valuation `MeasureTheory.MeasureAlgebra.measure` on $[A]$ yields $\mu(A)$. -/
@[simp, grind =] theorem MeasureAlgebra.measure_mk {μ : Measure X} (A : Set X)
    (hA : MeasurableSet A) : (MeasureAlgebra.mk μ A hA).measure = μ A := rfl

/-- The valuation of $\bot$ in `MeasureTheory.MeasureAlgebra μ` is $0$. -/
@[simp, grind =] theorem MeasureAlgebra.measure_bot {μ : Measure X} :
    (⊥ : MeasureAlgebra μ).measure = 0 := by
  rw [← MeasureAlgebra.mk_empty μ, MeasureAlgebra.measure_mk, measure_empty]

/-- The valuation of $\top$ in `MeasureTheory.MeasureAlgebra μ` is $\mu(\mathrm{univ})$. -/
@[simp, grind =] theorem MeasureAlgebra.measure_top {μ : Measure X} :
    (⊤ : MeasureAlgebra μ).measure = μ univ := by
  rw [← MeasureAlgebra.mk_univ μ, MeasureAlgebra.measure_mk]

/-- A measure $\mu$ is localizable if $\mu$ is semifinite and $\mathcal{M}(\mu)$ is Dedekind
complete. -/
class IsLocalizable (μ : Measure X) : Prop extends IsSemifinite μ where
  /-- Every subset of `MeasureTheory.MeasureAlgebra μ` admits a least upper bound. -/
  exists_isLUB : ∀ S : Set (MeasureAlgebra μ), ∃ u : MeasureAlgebra μ, IsLUB S u

/-- Defining characterization of `MeasureTheory.IsLocalizable`. -/
@[simp, grind =] theorem isLocalizable_iff {μ : Measure X} :
    IsLocalizable μ ↔
      IsSemifinite μ ∧ ∀ S : Set (MeasureAlgebra μ), ∃ u : MeasureAlgebra μ, IsLUB S u :=
  ⟨fun h ↦ ⟨h.toIsSemifinite, h.exists_isLUB⟩,
    fun ⟨h1, h2⟩ ↦ { toIsSemifinite := h1, exists_isLUB := h2 }⟩

private lemma isGLB_compl_of_isLUB {B : Type*} [BooleanAlgebra B] {S : Set B} {u : B}
    (hu : IsLUB (compl '' S) u) : IsGLB S uᶜ :=
  ⟨fun x hx ↦ compl_le_iff_compl_le.mpr (hu.1 ⟨x, hx, rfl⟩), fun b hb ↦
    le_compl_iff_le_compl.mpr (hu.2 <| by rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (hb hx))⟩

/-- For localizable $\mu$, `MeasureTheory.MeasureAlgebra μ` is a complete Boolean algebra extending
`MeasureTheory.MeasureAlgebra.instBooleanAlgebra μ` definitionally. -/
@[instance_reducible]
noncomputable def IsLocalizable.completeBooleanAlgebra {μ : Measure X} [IsLocalizable μ] :
    CompleteBooleanAlgebra (MeasureAlgebra μ) where
  __ := MeasureAlgebra.instBooleanAlgebra μ
  sSup S := Classical.choose (IsLocalizable.exists_isLUB S)
  isLUB_sSup S := Classical.choose_spec (IsLocalizable.exists_isLUB S)
  sInf S := (Classical.choose (IsLocalizable.exists_isLUB (compl '' S)))ᶜ
  isGLB_sInf _ := by
    exact isGLB_compl_of_isLUB (Classical.choose_spec (IsLocalizable.exists_isLUB _))
end QuotientAndValuation

/-! ### 2. Countable Completeness, Valuation Laws, Atom Correspondence, and Metric Completeness -/

section SetSymmDiffHelpers
private lemma iInter_symmDiff_iInter_subset {X ι : Type*} (A B : ι → Set X) :
    (⋂ i, A i) ∆ (⋂ i, B i) ⊆ ⋃ i, (A i ∆ B i) := by
  rw [← compl_symmDiff_compl, compl_iInter, compl_iInter]
  exact Set.iUnion_symmDiff_iUnion_subset.trans
    (iUnion_mono fun i ↦ by rw [compl_symmDiff_compl])
end SetSymmDiffHelpers

section CountableAndValuation
variable {X : Type*} [MeasurableSpace X]

/-- Countable supremum $\bigsqcup_i f(i)$ in `MeasureAlgebra μ` for `[Countable ι]`. -/
noncomputable def MeasureAlgebra.cSup {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) : MeasureAlgebra μ :=
  MeasureAlgebra.mk μ (⋃ i, (Quotient.out (f i)).val) (.iUnion fun i ↦ (Quotient.out
      (f i)).property)

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.cSup`. -/
theorem MeasureAlgebra.cSup_def {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) :
    MeasureAlgebra.cSup f = MeasureAlgebra.mk μ (⋃ i, (Quotient.out (f i)).val)
      (.iUnion fun i ↦ (Quotient.out (f i)).property) := rfl

/-- Countable infimum $\bigsqcap_i f(i)$ in `MeasureTheory.MeasureAlgebra μ` for `[Countable ι]`. -/
noncomputable def MeasureAlgebra.cInf {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) : MeasureAlgebra μ :=
  MeasureAlgebra.mk μ (⋂ i, (Quotient.out (f i)).val) (.iInter fun i ↦ (Quotient.out
      (f i)).property)

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.cInf`. -/
theorem MeasureAlgebra.cInf_def {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) :
    MeasureAlgebra.cInf f = MeasureAlgebra.mk μ (⋂ i, (Quotient.out (f i)).val)
      (.iInter fun i ↦ (Quotient.out (f i)).property) := rfl

private lemma mk_out_eq {μ : Measure X} (a : MeasureAlgebra μ) :
    MeasureAlgebra.mk μ (Quotient.out a).val (Quotient.out a).property = a := Quotient.out_eq a

/-- The countable supremum of classes `[A i]` is represented by `⋃ i, A i`. -/
@[simp] theorem MeasureAlgebra.cSup_mk {μ : Measure X} {ι : Type*} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    MeasureAlgebra.cSup (fun i ↦ MeasureAlgebra.mk μ (A i) (hA i)) =
      MeasureAlgebra.mk μ (⋃ i, A i) (.iUnion hA) := by
  rw [MeasureAlgebra.cSup_def, MeasureAlgebra.mk_eq_mk_iff]
  exact measure_mono_null Set.iUnion_symmDiff_iUnion_subset
    (measure_iUnion_null fun _ ↦ MeasureAlgebra.mk_eq_mk_iff.mp (mk_out_eq _))

/-- The countable infimum of classes `[A i]` is represented by `⋂ i, A i`. -/
@[simp] theorem MeasureAlgebra.cInf_mk {μ : Measure X} {ι : Type*} [Countable ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    MeasureAlgebra.cInf (fun i ↦ MeasureAlgebra.mk μ (A i) (hA i)) =
      MeasureAlgebra.mk μ (⋂ i, A i) (.iInter hA) := by
  rw [MeasureAlgebra.cInf_def, MeasureAlgebra.mk_eq_mk_iff]
  exact measure_mono_null (iInter_symmDiff_iInter_subset _ _)
    (measure_iUnion_null fun _ ↦ MeasureAlgebra.mk_eq_mk_iff.mp (mk_out_eq _))

/-- `MeasureAlgebra.cSup f` is the least upper bound of `Set.range f` in `MeasureAlgebra μ`. -/
theorem MeasureAlgebra.isLUB_range_cSup {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) : IsLUB (Set.range f) (MeasureAlgebra.cSup f) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [← mk_out_eq (f i), MeasureAlgebra.cSup_def, MeasureAlgebra.mk_le_mk_iff,
      sdiff_eq_empty.mpr (subset_iUnion (fun j ↦ (Quotient.out (f j)).val) i), measure_empty]
  · induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [MeasureAlgebra.cSup_def, MeasureAlgebra.mk_le_mk_iff, iUnion_sdiff]
    exact measure_iUnion_null fun i ↦ by
      have hi := hb ⟨i, rfl⟩; rwa [← mk_out_eq (f i), MeasureAlgebra.mk_le_mk_iff] at hi

/-- Every term `f i` lies below the countable supremum `MeasureAlgebra.cSup f`. -/
theorem MeasureAlgebra.le_cSup {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) (i : ι) : f i ≤ MeasureAlgebra.cSup f :=
  (MeasureAlgebra.isLUB_range_cSup f).1 ⟨i, rfl⟩

/-- `MeasureAlgebra.cSup f ≤ b` holds if and only if `f i ≤ b` for all `i`. -/
theorem MeasureAlgebra.cSup_le_iff {μ : Measure X} {ι : Type*} [Countable ι]
    {f : ι → MeasureAlgebra μ} {b : MeasureAlgebra μ} :
    MeasureAlgebra.cSup f ≤ b ↔ ∀ i, f i ≤ b :=
  ⟨fun h i ↦ (MeasureAlgebra.le_cSup f i).trans h,
    fun h ↦ (MeasureAlgebra.isLUB_range_cSup f).2 (by rintro _ ⟨i, rfl⟩; exact h i)⟩

/-- De Morgan duality for countable suprema in `MeasureTheory.MeasureAlgebra μ`. -/
@[simp] theorem MeasureAlgebra.compl_cSup {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) :
    (MeasureAlgebra.cSup f)ᶜ = MeasureAlgebra.cInf (fun i ↦ (f i)ᶜ) := by
  let A : ι → Set X := fun i ↦ (Quotient.out (f i)).val
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ (Quotient.out (f i)).property
  have hf : f = fun i ↦ MeasureAlgebra.mk μ (A i) (hA i) := funext fun i ↦ (mk_out_eq (f i)).symm
  have hfc : (fun i ↦ (f i)ᶜ) = fun i ↦ MeasureAlgebra.mk μ (A i)ᶜ (hA i).compl :=
    funext fun i ↦ by rw [← mk_out_eq (f i), ← MeasureAlgebra.mk_compl]
  calc
    (MeasureAlgebra.cSup f)ᶜ =
        (MeasureAlgebra.cSup fun i ↦ MeasureAlgebra.mk μ (A i) (hA i))ᶜ := by rw [← hf]
    _ = MeasureAlgebra.mk μ (⋃ i, A i)ᶜ (.compl (.iUnion hA)) := by
        rw [MeasureAlgebra.cSup_mk, MeasureAlgebra.mk_compl]
    _ = MeasureAlgebra.mk μ (⋂ i, (A i)ᶜ) (.iInter fun i ↦ (hA i).compl) := by
        congr 1; exact compl_iUnion A
    _ = MeasureAlgebra.cInf (fun i ↦ MeasureAlgebra.mk μ (A i)ᶜ (hA i).compl) :=
        (MeasureAlgebra.cInf_mk _ _).symm
    _ = MeasureAlgebra.cInf (fun i ↦ (f i)ᶜ) := by rw [← hfc]

/-- `MeasureAlgebra.cInf f` is the greatest lower bound of `Set.range f` in `MeasureAlgebra μ`. -/
theorem MeasureAlgebra.isGLB_range_cInf {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) : IsGLB (Set.range f) (MeasureAlgebra.cInf f) := by
  have hc : MeasureAlgebra.cInf f = (MeasureAlgebra.cSup fun i ↦ (f i)ᶜ)ᶜ := by
    rw [MeasureAlgebra.compl_cSup]; simp
  have himg : compl '' Set.range f = Set.range (fun i ↦ (f i)ᶜ) := by ext x; simp
  exact hc ▸ isGLB_compl_of_isLUB (himg ▸ MeasureAlgebra.isLUB_range_cSup (fun i ↦ (f i)ᶜ))

/-- The countable infimum `MeasureAlgebra.cInf f` lies below every term `f i`. -/
theorem MeasureAlgebra.cInf_le {μ : Measure X} {ι : Type*} [Countable ι]
    (f : ι → MeasureAlgebra μ) (i : ι) : MeasureAlgebra.cInf f ≤ f i :=
  (MeasureAlgebra.isGLB_range_cInf f).1 ⟨i, rfl⟩

/-- `b ≤ MeasureAlgebra.cInf f` holds if and only if `b ≤ f i` for all `i`. -/
theorem MeasureAlgebra.le_cInf_iff {μ : Measure X} {ι : Type*} [Countable ι]
    {f : ι → MeasureAlgebra μ} {b : MeasureAlgebra μ} :
    b ≤ MeasureAlgebra.cInf f ↔ ∀ i, b ≤ f i :=
  ⟨fun h i ↦ h.trans (MeasureAlgebra.cInf_le f i),
    fun h ↦ (MeasureAlgebra.isGLB_range_cInf f).2 (by rintro _ ⟨i, rfl⟩; exact h i)⟩

/-- `MeasureTheory.MeasureAlgebra μ` is nontrivial ($\bot \ne \top$) if and only if $\mu \ne 0$. -/
theorem MeasureAlgebra.nontrivial_iff {μ : Measure X} :
    Nontrivial (MeasureAlgebra μ) ↔ μ ≠ 0 := by
  refine ⟨fun ⟨⟨a, b, hab⟩⟩ h0 ↦ hab ?_, fun hne ↦ ⟨⟨⊥, ⊤, fun h ↦ hne ?_⟩⟩⟩
  · induction a using MeasureAlgebra.ind; induction b using MeasureAlgebra.ind; simp [h0]
  · rw [← Measure.measure_univ_eq_zero, ← MeasureAlgebra.mk_eq_bot_iff (hA := MeasurableSet.univ),
      MeasureAlgebra.mk_univ]; exact h.symm

namespace MeasureAlgebra

/-- For a nonzero measure $\mu$, `MeasureTheory.MeasureAlgebra μ` is nontrivial. -/
instance instNontrivial {μ : Measure X} [NeZero μ] :
    Nontrivial (MeasureAlgebra μ) := MeasureAlgebra.nontrivial_iff.mpr (NeZero.ne μ)

end MeasureAlgebra

/-- Strict positivity of the valuation: $\bar{\mu}(a) = 0 \iff a = \bot$. -/
@[simp, grind =] theorem MeasureAlgebra.measure_eq_zero_iff {μ : Measure X} {a : MeasureAlgebra μ} :
    a.measure = 0 ↔ a = ⊥ := by
  induction a using MeasureAlgebra.ind; rw [MeasureAlgebra.measure_mk, MeasureAlgebra.mk_eq_bot_iff]

/-- Strict positivity of the valuation: $0 < \bar{\mu}(a) \iff a \ne \bot$. -/
theorem MeasureAlgebra.measure_pos_iff {μ : Measure X} {a : MeasureAlgebra μ} :
    0 < a.measure ↔ a ≠ ⊥ := by rw [pos_iff_ne_zero, Ne, MeasureAlgebra.measure_eq_zero_iff]

/-- Monotonicity of the valuation $\bar{\mu}$ on `MeasureTheory.MeasureAlgebra μ`. -/
theorem MeasureAlgebra.measure_mono {μ : Measure X} {a b : MeasureAlgebra μ} (h : a ≤ b) :
    a.measure ≤ b.measure := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  induction b using MeasureAlgebra.ind with | _ B _ =>
  rw [MeasureAlgebra.mk_le_mk_iff] at h; rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk]
  exact (MeasureTheory.measure_mono (fun x hx ↦ by by_cases hxB : x ∈ B <;> aesop)).trans <|
    (measure_union_le B (A \ B)).trans_eq (by rw [h, add_zero])

/-- Valuation modularity: $\bar{\mu}(a \sqcup b) + \bar{\mu}(a \sqcap b) =
\bar{\mu}(a) + \bar{\mu}(b)$. -/
theorem MeasureAlgebra.measure_sup_add_measure_inf {μ : Measure X} (a b : MeasureAlgebra μ) :
    (a ⊔ b).measure + (a ⊓ b).measure = a.measure + b.measure := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [← MeasureAlgebra.mk_union, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk]
  exact measure_union_add_inter A hB

/-- Finite additivity of $\bar{\mu}$ on disjoint elements of `MeasureTheory.MeasureAlgebra μ`. -/
theorem MeasureAlgebra.measure_sup_of_disjoint {μ : Measure X} {a b : MeasureAlgebra μ}
    (hd : Disjoint a b) : (a ⊔ b).measure = a.measure + b.measure := by
  have h := MeasureAlgebra.measure_sup_add_measure_inf a b
  rwa [hd.eq_bot, MeasureAlgebra.measure_bot, add_zero] at h

/-- Countable additivity of $\bar{\mu}$ on pairwise disjoint countable families in
`MeasureTheory.MeasureAlgebra μ`. -/
theorem MeasureAlgebra.measure_cSup_of_pairwise_disjoint {μ : Measure X}
    {ι : Type*} [Countable ι] {f : ι → MeasureAlgebra μ} (hd : Pairwise (Disjoint on f)) :
    (MeasureAlgebra.cSup f).measure = ∑' i, (f i).measure := by
  cases nonempty_encodable ι
  let A : ι → Set X := fun i ↦ (Quotient.out (f i)).val
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ (Quotient.out (f i)).property
  have hf_eq : ∀ i, f i = MeasureAlgebra.mk μ (A i) (hA i) := fun i ↦ (mk_out_eq (f i)).symm
  have haed : Pairwise (AEDisjoint μ on A) := fun i j hij ↦ by
    have hdij : Disjoint (f i) (f j) := hd hij
    rwa [hf_eq i, hf_eq j, MeasureAlgebra.disjoint_mk_iff] at hdij
  rw [MeasureAlgebra.cSup_def, MeasureAlgebra.measure_mk,
    measure_iUnion₀ (fun i j hij ↦ haed hij) (fun i ↦ (hA i).nullMeasurableSet)]
  exact tsum_congr fun i ↦ by rw [hf_eq i, MeasureAlgebra.measure_mk]

/-! #### Part (2): Mutual Absolute Continuity -/

/-- Mutual absolute continuity ($\mu \ll \nu$ and $\nu \ll \mu$) induces a canonical Boolean order
isomorphism $[A]_\mu \mapsto [A]_\nu$ between `MeasureAlgebra μ` and `MeasureAlgebra ν`. -/
def MeasureAlgebra.orderIsoOfMutuallyAC {μ ν : Measure X} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    MeasureAlgebra μ ≃o MeasureAlgebra ν where
  toFun := Quotient.map id fun _ _ h ↦ hνμ h
  invFun := Quotient.map id fun _ _ h ↦ hμν h
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv := Quotient.ind fun _ ↦ rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using Quotient.ind; induction q₂ using Quotient.ind
    exact ⟨fun h ↦ hμν h, fun h ↦ hνμ h⟩

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.orderIsoOfMutuallyAC`. -/
theorem MeasureAlgebra.orderIsoOfMutuallyAC_def {μ ν : Measure X} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    (MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ : MeasureAlgebra μ → MeasureAlgebra ν) =
      Quotient.map id (fun _ _ h ↦ hνμ h) := rfl

/-- Applying `MeasureAlgebra.orderIsoOfMutuallyAC` to $[A]_\mu$ yields $[A]_\nu$. -/
@[simp, grind =] theorem MeasureAlgebra.orderIsoOfMutuallyAC_apply_mk {μ ν : Measure X}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) (A : Set X) (hA : MeasurableSet A) :
    MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ (MeasureAlgebra.mk μ A hA) =
      MeasureAlgebra.mk ν A hA := rfl

/-- The inverse of `MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ` is
`MeasureAlgebra.orderIsoOfMutuallyAC hνμ hμν`. -/
@[simp, grind =] theorem MeasureAlgebra.orderIsoOfMutuallyAC_symm {μ ν : Measure X}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    (MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ).symm =
      MeasureAlgebra.orderIsoOfMutuallyAC hνμ hμν := rfl

/-- Applying the inverse of `MeasureAlgebra.orderIsoOfMutuallyAC` to $[A]_\nu$ yields $[A]_\mu$. -/
@[simp, grind =] theorem MeasureAlgebra.orderIsoOfMutuallyAC_symm_apply_mk {μ ν : Measure X}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) (A : Set X) (hA : MeasurableSet A) :
    (MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ).symm (MeasureAlgebra.mk ν A hA) =
      MeasureAlgebra.mk μ A hA := rfl

/-! #### Part (3): Atom Correspondence and Atomless Algebras -/

/-- Characterization of Boolean atoms in `MeasureTheory.MeasureAlgebra μ`: $[A]$ is a Boolean atom
iff $0 < \mu(A)$ and measurable $B \subseteq A$ satisfy $\mu(B) = 0$ or $\mu(A \setminus B) = 0$. -/
theorem MeasureAlgebra.isAtom_mk_iff {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    IsAtom (MeasureAlgebra.mk μ A hA) ↔
      0 < μ A ∧ ∀ ⦃B : Set X⦄, MeasurableSet B → B ⊆ A → μ B = 0 ∨ μ (A \ B) = 0 := by
  have hne_iff : MeasureAlgebra.mk μ A hA ≠ ⊥ ↔ 0 < μ A := by
    rw [pos_iff_ne_zero, not_iff_not, MeasureAlgebra.mk_eq_bot_iff]
  rw [IsAtom, hne_iff]
  refine and_congr_right fun _ ↦ ⟨fun h B hB hBA ↦ ?_, fun h b hb ↦ ?_⟩
  · by_cases hlt : MeasureAlgebra.mk μ B hB < MeasureAlgebra.mk μ A hA
    · exact Or.inl (MeasureAlgebra.mk_eq_bot_iff.mp (h _ hlt))
    · have hle : MeasureAlgebra.mk μ B hB ≤ MeasureAlgebra.mk μ A hA := by
        rw [MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr hBA, measure_empty]
      exact Or.inr (measure_mono_null (fun _ hx ↦ Or.inr hx)
        (MeasureAlgebra.mk_eq_mk_iff.mp (hle.eq_of_not_lt hlt)))
  · induction b using MeasureAlgebra.ind with | _ C hC =>
    have hCA_eq : MeasureAlgebra.mk μ (C ∩ A) (hC.inter hA) = MeasureAlgebra.mk μ C hC := by
      rw [MeasureAlgebra.mk_inter _ hC hA, inf_eq_left.mpr hb.le]
    refine (h (hC.inter hA) inter_subset_right).elim
      (fun h0 ↦ by rwa [← hCA_eq, MeasureAlgebra.mk_eq_bot_iff]) fun hdiff0 ↦
      False.elim (hb.ne (hCA_eq ▸ le_antisymm ?_ (by rwa [MeasureAlgebra.mk_le_mk_iff])))
    rw [MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr inter_subset_right, measure_empty]

/-- Every Boolean atom $[A] \in \mathcal{M}(\mu)$ comes from a $\mu$-atom (`Measure.IsAtom`). -/
theorem MeasureAlgebra.isAtom_of_isAtom_mk {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    (h : IsAtom (MeasureAlgebra.mk μ A hA)) : μ.IsAtom A := by
  rw [MeasureAlgebra.isAtom_mk_iff hA] at h
  refine ⟨hA, h.1, fun B hBA hB ↦ (h.2 hB hBA).imp id fun hdiff0 ↦
    le_antisymm (MeasureTheory.measure_mono hBA) ?_⟩
  exact (congrArg μ (union_sdiff_cancel hBA).symm).trans_le <|
    (measure_union_le B (A \ B)).trans_eq (by rw [hdiff0, add_zero])

/-- Whenever $\mu(A) < \infty$, $[A]$ is a Boolean atom of $\mathcal{M}(\mu)$ iff $A$ is a
$\mu$-atom (`Measure.IsAtom`). -/
theorem MeasureAlgebra.isAtom_mk_iff_isAtom_of_lt_top {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : μ A < ∞) :
    IsAtom (MeasureAlgebra.mk μ A hA) ↔ μ.IsAtom A := by
  refine ⟨MeasureAlgebra.isAtom_of_isAtom_mk hA, fun hatom ↦ ?_⟩
  rcases hatom with ⟨_, hpos, hsub⟩
  rw [MeasureAlgebra.isAtom_mk_iff hA]
  refine ⟨hpos, fun B hB hBA ↦ (hsub B hBA hB).imp id fun hfull ↦ ?_⟩
  have hsplit : μ A = μ B + μ (A \ B) := by
    conv_lhs => rw [← union_sdiff_cancel hBA]
    exact measure_union disjoint_sdiff_self_right (hA.diff hB)
  rw [← hfull] at hsplit; conv_lhs at hsplit => rw [← add_zero (μ B)]
  exact ((ENNReal.add_right_inj (hfull.trans_lt hfin).ne).mp hsplit).symm

/-- For semifinite $\mu$, $[A]$ is a Boolean atom of $\mathcal{M}(\mu)$ iff $A$ is a $\mu$-atom. -/
theorem MeasureAlgebra.isAtom_mk_iff_isAtom {μ : Measure X} [IsSemifinite μ] {A : Set X}
    (hA : MeasurableSet A) : IsAtom (MeasureAlgebra.mk μ A hA) ↔ μ.IsAtom A := by
  refine ⟨MeasureAlgebra.isAtom_of_isAtom_mk hA, fun hatom ↦ ?_⟩
  have ⟨_, hpos, hsub⟩ := hatom
  obtain ⟨B, hB, hBA, hBpos, hBfin⟩ := IsSemifinite.exists_pos_lt_top hA hpos
  exact (MeasureAlgebra.isAtom_mk_iff_isAtom_of_lt_top hA
    (((hsub B hBA hB).resolve_left hBpos.ne') ▸ hBfin)).mpr hatom

/-- A semifinite measure $\mu$ has an atomless measure algebra (`BooleanAlgebra.IsAtomless`) iff
$\mu$ admits no `Measure.IsAtom`. -/
theorem MeasureAlgebra.isAtomless_iff_forall_not_measure_isAtom {μ : Measure X} [IsSemifinite μ] :
    BooleanAlgebra.IsAtomless (MeasureAlgebra μ) ↔ ∀ A, ¬ μ.IsAtom A := by
  rw [BooleanAlgebra.isAtomless_iff_isEmpty_atom]
  refine ⟨fun hempty A hA ↦ ?_, fun hno ↦ ⟨fun ⟨a, ha⟩ ↦ ?_⟩⟩
  · have hAm := hA.measurableSet
    exact hempty.false ⟨MeasureAlgebra.mk μ A hAm, (MeasureAlgebra.isAtom_mk_iff_isAtom hAm).mpr hA⟩
  · induction a using MeasureAlgebra.ind with | _ A hA =>
    exact hno A ((MeasureAlgebra.isAtom_mk_iff_isAtom hA).mp ha)

/-- A semifinite measure $\mu$ is atomless (`MeasureTheory.IsAtomless μ`) if and only if its
measure algebra `MeasureTheory.MeasureAlgebra μ` is an atomless Boolean algebra
(`BooleanAlgebra.IsAtomless`). -/
theorem MeasureAlgebra.isAtomless_iff {μ : Measure X} [IsSemifinite μ] :
    BooleanAlgebra.IsAtomless (MeasureAlgebra μ) ↔ IsAtomless μ :=
  MeasureAlgebra.isAtomless_iff_forall_not_measure_isAtom.trans
    MeasureTheory.isAtomless_iff_forall_not_isAtom.symm

namespace MeasureAlgebra

/-- For atomless $\mu$, `MeasureTheory.MeasureAlgebra μ` is an atomless Boolean algebra. -/
instance instIsAtomless {μ : Measure X} [IsAtomless μ] :
    BooleanAlgebra.IsAtomless (MeasureAlgebra μ) :=
  MeasureAlgebra.isAtomless_iff.mpr ‹_›

end MeasureAlgebra
/-- An arbitrary measure $\mu$ is atomless (`MeasureTheory.IsAtomless`) if and only if it is
semifinite and its measure algebra `MeasureTheory.MeasureAlgebra μ` is an atomless Boolean algebra
(`BooleanAlgebra.IsAtomless`). -/
theorem isAtomless_iff_isSemifinite_and_measureAlgebra {μ : Measure X} :
    IsAtomless μ ↔ IsSemifinite μ ∧ BooleanAlgebra.IsAtomless (MeasureAlgebra μ) :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, h⟩ ↦ MeasureAlgebra.isAtomless_iff.mp h⟩
end CountableAndValuation

section NonSemifiniteAtomSeparation
/-- Non-semifinite separation: for $\mu = \infty \cdot (\lambda \restriction [0, 1])$ on
$\mathbb{R}$, $\mu$ and $\lambda \restriction [0, 1]$ are mutually absolutely continuous so
$\mathcal{M}(\mu)$ is atomless, whereas $[0, 1]$ is an infinite-mass `Measure.IsAtom` for $\mu$. -/
theorem MeasureAlgebra.isAtomless_and_isAtom_top_smul_volume_Icc :
    let ν₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
    let μ : Measure ℝ := (∞ : ℝ≥0∞) • ν₀
    (μ ≪ ν₀ ∧ ν₀ ≪ μ) ∧
      BooleanAlgebra.IsAtomless (MeasureAlgebra μ) ∧ μ.IsAtom (Icc 0 1) := by
  intro ν₀ μ
  have hμν : μ ≪ ν₀ := Measure.absolutelyContinuous_of_le_smul le_rfl
  have hνμ : ν₀ ≪ μ := Measure.AbsolutelyContinuous.mk fun A _ h0 ↦ by
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left ENNReal.top_ne_zero
  have : IsAtomless ν₀ := IsAtomless.restrict measurableSet_Icc
  exact ⟨⟨hμν, hνμ⟩,
    (MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ).isAtomless_iff.mpr inferInstance,
    isAtom_Icc_and_exists_disjoint_pos_top_smul_volume.1⟩

/-- Strict separation between `BooleanAlgebra.IsAtomless (MeasureAlgebra μ)` and
`MeasureTheory.IsAtomless μ`: for $\mu = \infty \cdot (\lambda \restriction [0, 1])$ on
$\mathbb{R}$, `MeasureAlgebra μ` is an atomless Boolean algebra yet $\mu$ is not atomless
(nor semifinite). -/
theorem MeasureAlgebra.isAtomless_and_not_isAtomless_top_smul_volume_Icc :
    let μ : Measure ℝ := (∞ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Icc 0 1))
    BooleanAlgebra.IsAtomless (MeasureAlgebra μ) ∧ ¬ IsAtomless μ ∧ ¬ IsSemifinite μ :=
  ⟨MeasureAlgebra.isAtomless_and_isAtom_top_smul_volume_Icc.2.1,
    isAtom_Icc_and_exists_disjoint_pos_top_smul_volume.2.1,
    isAtom_Icc_and_exists_disjoint_pos_top_smul_volume.2.2.1⟩
end NonSemifiniteAtomSeparation

/-! #### Part (4): Extended Metric, Finite-Measure Metric, and `L¹`-Indicator Completeness -/

section MetricCompleteness
variable {X : Type*} [MeasurableSpace X]

namespace MeasureAlgebra

/-- Extended Fréchet–Nikodym metric $\bar{d}_\mu(a, b) := \bar{\mu}(a \triangle b)$ on
`MeasureTheory.MeasureAlgebra μ`. -/
noncomputable instance instEMetricSpace (μ : Measure X) :
    EMetricSpace (MeasureAlgebra μ) where
  edist a b := (a ∆ b).measure
  edist_self a := by simp
  edist_comm a b := by rw [symmDiff_comm]
  edist_triangle a b c :=
    (MeasureAlgebra.measure_mono (symmDiff_triangle a b c)).trans <|
      le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (a ∆ b) (b ∆ c)).le
  eq_of_edist_eq_zero h := symmDiff_eq_bot.mp (MeasureAlgebra.measure_eq_zero_iff.mp h)

end MeasureAlgebra

/-- Definitional formula for `edist` on `MeasureTheory.MeasureAlgebra μ`:
$\bar{d}_\mu(a, b) = \bar{\mu}(a \triangle b)$. -/
theorem MeasureAlgebra.edist_eq {μ : Measure X} (a b : MeasureAlgebra μ) :
    edist a b = (a ∆ b).measure := rfl

/-- The extended distance between classes `[A]` and `[B]` equals $\mu(A \triangle B)$. -/
@[simp, grind =] theorem MeasureAlgebra.edist_mk_mk {μ : Measure X} {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    edist (MeasureAlgebra.mk μ A hA) (MeasureAlgebra.mk μ B hB) = μ (A ∆ B) := by
  rw [MeasureAlgebra.edist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]

private lemma measure_lt_top_of_isFiniteMeasure {μ : Measure X} [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : a.measure < ∞ := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  rw [MeasureAlgebra.measure_mk]; exact measure_lt_top μ A

namespace MeasureAlgebra

/-- For finite $\mu$, `MeasureTheory.MeasureAlgebra μ` carries the Fréchet–Nikodym metric
$d_\mu(a, b) = \bar{\mu}(a \triangle b) \in [0, \infty)$, consistent with `edist`. -/
noncomputable instance instMetricSpace {μ : Measure X} [IsFiniteMeasure μ] :
    MetricSpace (MeasureAlgebra μ) :=
  EMetricSpace.toMetricSpace (by exact fun a b ↦ (measure_lt_top_of_isFiniteMeasure (a ∆ b)).ne)

end MeasureAlgebra

/-- Definitional formula for `dist` on `MeasureTheory.MeasureAlgebra μ` for a finite measure:
$d_\mu(a, b) = \bar{\mu}(a \triangle b).\mathrm{toReal}$. -/
theorem MeasureAlgebra.dist_eq {μ : Measure X} [IsFiniteMeasure μ] (a b : MeasureAlgebra μ) :
    dist a b = (a ∆ b).measure.toReal := rfl

/-- The distance between classes `[A]` and `[B]` equals `μ.real (A ∆ B)`. -/
@[simp, grind =] theorem MeasureAlgebra.dist_mk_mk {μ : Measure X} [IsFiniteMeasure μ] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    dist (MeasureAlgebra.mk μ A hA) (MeasureAlgebra.mk μ B hB) = μ.real (A ∆ B) := by
  rw [MeasureAlgebra.dist_eq, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk,
    measureReal_def]

private lemma indicatorConstLp_congr_symmDiff_null {μ : Measure X} [IsFiniteMeasure μ]
    {A B : {A : Set X // MeasurableSet A}} (h : μ (A.val ∆ B.val) = 0) :
    indicatorConstLp 1 A.property (measure_ne_top μ A.val) (1 : ℝ) =
      indicatorConstLp 1 B.property (measure_ne_top μ B.val) (1 : ℝ) := by
  refine Lp.ext ?_
  have hae : (A.val : Set X) =ᵐ[μ] B.val := measure_symmDiff_eq_zero_iff.mp h
  have hcoeA := @indicatorConstLp_coeFn _ _ _ 1 μ _ A.val A.property (measure_ne_top μ A.val)
      (1 : ℝ)
  have hcoeB := @indicatorConstLp_coeFn _ _ _ 1 μ _ B.val B.property (measure_ne_top μ B.val)
      (1 : ℝ)
  filter_upwards [hcoeA, hcoeB, hae] with x hAx hBx hAB
  rw [hAx, hBx]
  by_cases hxA : x ∈ A.val <;> [simp [hxA, hAB.mp hxA]; simp [hxA, mt hAB.mpr hxA]]

/-- Canonical indicator embedding $\Phi_\mu : \mathcal{M}(\mu) \to L^1(\mu; \mathbb{R})$,
$[A] \mapsto [\mathbf{1}_A]$, for a finite measure $\mu$. -/
noncomputable def MeasureAlgebra.toLp {μ : Measure X} [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : Lp ℝ 1 μ :=
  Quotient.lift (fun A ↦ indicatorConstLp 1 A.property (measure_ne_top μ A.val) (1 : ℝ))
    (by exact fun _ _ h ↦ indicatorConstLp_congr_symmDiff_null h) a

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebra.toLp`. -/
theorem MeasureAlgebra.toLp_def {μ : Measure X} [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    a.toLp = Quotient.lift (fun A ↦ indicatorConstLp 1 A.property (measure_ne_top μ A.val) (1 : ℝ))
      (by exact fun _ _ h ↦ indicatorConstLp_congr_symmDiff_null h) a := rfl

/-- Evaluating `MeasureTheory.MeasureAlgebra.toLp` on `[A]` yields the $L^1$ indicator
`indicatorConstLp 1 hA (measure_ne_top μ A) 1`. -/
@[simp, grind =] theorem MeasureAlgebra.toLp_mk {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) :
    (MeasureAlgebra.mk μ A hA).toLp = indicatorConstLp 1 hA (measure_ne_top μ A) (1 : ℝ) := rfl

/-- Almost-everywhere pointwise characterization of `(MeasureAlgebra.mk μ A hA).toLp`. -/
theorem MeasureAlgebra.coeFn_toLp_mk {μ : Measure X} [IsFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) :
    ⇑(MeasureAlgebra.mk μ A hA).toLp =ᵐ[μ] A.indicator (fun _ ↦ (1 : ℝ)) := by
  rw [MeasureAlgebra.toLp_mk]; exact indicatorConstLp_coeFn

/-- `MeasureTheory.MeasureAlgebra.toLp` maps $\bot$ to $0 \in L^1(\mu; \mathbb{R})$. -/
@[simp, grind =] theorem MeasureAlgebra.toLp_bot {μ : Measure X} [IsFiniteMeasure μ] :
    (⊥ : MeasureAlgebra μ).toLp = 0 := by
  rw [← MeasureAlgebra.mk_empty μ, MeasureAlgebra.toLp_mk]; simp

/-- Distance between indicator classes in $L^1(\mu; \mathbb{R})$ equals $d_\mu(a, b)$. -/
@[simp, grind =] theorem MeasureAlgebra.dist_toLp {μ : Measure X} [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) : dist a.toLp b.toLp = dist a b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.toLp_mk, MeasureAlgebra.toLp_mk, MeasureAlgebra.dist_mk_mk,
    dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  simp [measureReal_def]

/-- The indicator map $\Phi_\mu : \mathcal{M}(\mu) \to L^1(\mu; \mathbb{R})$ is an isometry. -/
theorem MeasureAlgebra.isometry_toLp {μ : Measure X} [IsFiniteMeasure μ] :
    Isometry (MeasureAlgebra.toLp (μ := μ)) := Isometry.of_dist_eq MeasureAlgebra.dist_toLp

/-- Range of $\Phi_\mu : \mathcal{M}(\mu) \to L^1(\mu; \mathbb{R})$ as $\{0, 1\}$-valued classes. -/
theorem MeasureAlgebra.range_toLp_eq {μ : Measure X} [IsFiniteMeasure μ] :
    Set.range (MeasureAlgebra.toLp (μ := μ)) =
      {f : Lp ℝ 1 μ | ∀ᵐ x ∂μ, f x = 0 ∨ f x = 1} := by
  ext f; simp only [Set.mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨a, rfl⟩; induction a using MeasureAlgebra.ind with | _ A hA =>
    filter_upwards [MeasureAlgebra.coeFn_toLp_mk hA] with x hx
    rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA]
  · have hfm : AEMeasurable f μ := (Lp.aestronglyMeasurable f).aemeasurable
    let g := hfm.mk f
    have hA : MeasurableSet (g ⁻¹' {(1 : ℝ)}) := hfm.measurable_mk (measurableSet_singleton 1)
    refine ⟨MeasureAlgebra.mk μ (g ⁻¹' {(1 : ℝ)}) hA, Lp.ext ?_⟩
    filter_upwards [MeasureAlgebra.coeFn_toLp_mk hA, hfm.ae_eq_mk, hf] with x hxA hxmk h01
    rw [hxA]
    rcases h01 with h0 | h1
    · have hg0 : g x = 0 := hxmk.symm.trans h0; simp [g, hg0, h0]
    · have hg1 : g x = 1 := hxmk.symm.trans h1; simp [g, hg1, h1]

/-- The range of $\Phi_\mu : \mathcal{M}(\mu) \to L^1(\mu; \mathbb{R})$ is closed. -/
theorem MeasureAlgebra.isClosed_range_toLp {μ : Measure X} [IsFiniteMeasure μ] :
    IsClosed (Set.range (MeasureAlgebra.toLp (μ := μ))) := by
  rw [MeasureAlgebra.range_toLp_eq]
  refine IsSeqClosed.isClosed fun u f hu h_tendsto ↦ ?_
  simp only [mem_ofPred_eq] at hu ⊢
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  have hclosed : IsClosed ({0, 1} : Set ℝ) := (Set.finite_singleton 1 |>.insert 0).isClosed
  filter_upwards [ae_all_iff.2 fun k ↦ hu (φ k), hφ] with x hx hlim
  simpa using hclosed.mem_of_tendsto hlim (Eventually.of_forall hx)

namespace MeasureAlgebra

/-- For finite $\mu$, $(\mathcal{M}(\mu), d_\mu)$ is a complete metric space. -/
instance instCompleteSpace {μ : Measure X} [IsFiniteMeasure μ] :
    CompleteSpace (MeasureAlgebra μ) :=
  MeasureAlgebra.isometry_toLp.isUniformInducing.completeSpace
    MeasureAlgebra.isClosed_range_toLp.isComplete

end MeasureAlgebra
end MetricCompleteness

/-! ### 3. Countable Chain Condition, `σ`-Finite Characterization, and Localizability Hierarchy -/

section CCCAndSigmaFinite
variable {X : Type u} [MeasurableSpace X]

/-- A measure $\mu$ satisfies the countable chain condition on $\mathcal{M}(\mu)$ if every pairwise
disjoint subset $\mathcal{A} \subseteq \mathcal{M}(\mu) \setminus \{\bot\}$ is countable. -/
class MeasureAlgebra.HasCountableChainCondition (μ : Measure X) : Prop where
  /-- Every pairwise disjoint family of non-bottom elements in `MeasureAlgebra μ` is countable. -/
  countable_of_pairwise_disjoint :
    ∀ ⦃𝒜 : Set (MeasureAlgebra μ)⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable

/-- Defining characterization of `MeasureTheory.MeasureAlgebra.HasCountableChainCondition`. -/
@[simp, grind =] theorem MeasureAlgebra.hasCountableChainCondition_iff {μ : Measure X} :
    MeasureAlgebra.HasCountableChainCondition μ ↔
      ∀ ⦃𝒜 : Set (MeasureAlgebra μ)⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable :=
  ⟨fun h ↦ h.countable_of_pairwise_disjoint, fun h ↦ ⟨h⟩⟩

/-- Two nonzero elements of `MeasureAlgebra μ` are compatible in the forcing poset
`{a : MeasureAlgebra μ // a ≠ ⊥}` if and only if their meet is nonzero. -/
theorem MeasureAlgebra.compat_nonzero_iff_inf_ne_bot {μ : Measure X}
    {a b : {a : MeasureAlgebra μ // a ≠ ⊥}} :
    Forcing.Compat a b ↔ a.val ⊓ b.val ≠ ⊥ := by
  rw [Forcing.compat_iff]
  refine ⟨fun ⟨c, hca, hcb⟩ hbot ↦ ?_, fun hne ↦
    ⟨⟨a.val ⊓ b.val, hne⟩, Subtype.coe_le_coe.mp inf_le_left, Subtype.coe_le_coe.mp inf_le_right⟩⟩
  exact c.property (le_bot_iff.mp ((le_inf hca hcb).trans_eq hbot))

/-- Two nonzero elements of `MeasureAlgebra μ` are compatible in the forcing poset
`{a : MeasureAlgebra μ // a ≠ ⊥}` if and only if they are not disjoint. -/
theorem MeasureAlgebra.compat_nonzero_iff_not_disjoint {μ : Measure X}
    {a b : {a : MeasureAlgebra μ // a ≠ ⊥}} :
    Forcing.Compat a b ↔ ¬ Disjoint a.val b.val := by
  rw [MeasureAlgebra.compat_nonzero_iff_inf_ne_bot, disjoint_iff]

/-- A subset of `{a : MeasureAlgebra μ // a ≠ ⊥}` is a forcing antichain if and only if its
underlying elements in `MeasureAlgebra μ` are pairwise disjoint. -/
theorem MeasureAlgebra.isAntichain_compat_nonzero_iff {μ : Measure X}
    {𝒜 : Set {a : MeasureAlgebra μ // a ≠ ⊥}} :
    IsAntichain (Forcing.Compat (P := {a : MeasureAlgebra μ // a ≠ ⊥})) 𝒜 ↔
      𝒜.Pairwise
        (Disjoint on (Subtype.val : {a : MeasureAlgebra μ // a ≠ ⊥} → MeasureAlgebra μ)) := by
  rw [Forcing.isAntichain_compat_iff]
  refine forall₅_congr fun a _ b _ _ ↦ ?_
  rw [MeasureAlgebra.compat_nonzero_iff_not_disjoint, not_not, Function.onFun]

/-- The Boolean-algebraic countable chain condition on `MeasureAlgebra μ` is equivalent to the
forcing countable chain condition `Forcing.HasCCC` on `{a : MeasureAlgebra μ // a ≠ ⊥}`. -/
theorem MeasureAlgebra.hasCountableChainCondition_iff_forcingHasCCC {μ : Measure X} :
    MeasureAlgebra.HasCountableChainCondition μ ↔
      Forcing.HasCCC {a : MeasureAlgebra μ // a ≠ ⊥} := by
  rw [MeasureAlgebra.hasCountableChainCondition_iff, Forcing.hasCCC_iff]
  refine ⟨fun h 𝒜 h𝒜 ↦ ?_, fun h 𝒜 hne hd ↦ ?_⟩
  · have hpair := MeasureAlgebra.isAntichain_compat_nonzero_iff.mp h𝒜
    have himg : (Subtype.val '' 𝒜).Countable := h
      (by rintro _ ⟨a, _, rfl⟩; exact a.property)
      (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hpair ha hb (fun h' ↦ hab (congrArg Subtype.val h')))
    exact Set.MapsTo.countable_of_injOn (mapsTo_image Subtype.val 𝒜)
      Subtype.val_injective.injOn himg
  · let ℬ : Set {a : MeasureAlgebra μ // a ≠ ⊥} := Subtype.val ⁻¹' 𝒜
    have hℬ : IsAntichain (Forcing.Compat (P := {a : MeasureAlgebra μ // a ≠ ⊥})) ℬ :=
      MeasureAlgebra.isAntichain_compat_nonzero_iff.mpr fun a ha b hb hab ↦
        hd ha hb (Subtype.coe_ne_coe.mpr hab)
    have hsub : 𝒜 ⊆ Subtype.val '' ℬ := fun a ha ↦ ⟨⟨a, hne a ha⟩, ha, rfl⟩
    exact ((h hℬ).image Subtype.val).mono hsub

/-- The countable chain condition on `MeasureAlgebra μ` is equivalent to the forcing `ℵ₁`-chain
condition on `{a : MeasureAlgebra μ // a ≠ ⊥}`. -/
theorem MeasureAlgebra.hasCountableChainCondition_iff_forcingHasChainCondition_aleph_one
    {μ : Measure X} :
    MeasureAlgebra.HasCountableChainCondition μ ↔
      Forcing.HasChainCondition {a : MeasureAlgebra μ // a ≠ ⊥} (Cardinal.aleph 1) :=
  MeasureAlgebra.hasCountableChainCondition_iff_forcingHasCCC.trans
    Forcing.hasChainCondition_aleph_one_iff_hasCCC.symm

/-- Projection from `MeasureAlgebra.HasCountableChainCondition μ` to
`Forcing.HasCCC {a : MeasureAlgebra μ // a ≠ ⊥}`. -/
theorem MeasureAlgebra.HasCountableChainCondition.forcingHasCCC {μ : Measure X}
    [h : MeasureAlgebra.HasCountableChainCondition μ] :
    Forcing.HasCCC {a : MeasureAlgebra μ // a ≠ ⊥} :=
  MeasureAlgebra.hasCountableChainCondition_iff_forcingHasCCC.mp h
namespace MeasureAlgebra

/-- Typeclass bridge deriving `Forcing.HasCCC {a : MeasureAlgebra μ // a ≠ ⊥}` from
`MeasureAlgebra.HasCountableChainCondition μ`. -/
instance instForcingHasCCCOfHasCountableChainCondition {μ : Measure X}
    [MeasureAlgebra.HasCountableChainCondition μ] :
    Forcing.HasCCC {a : MeasureAlgebra μ // a ≠ ⊥} :=
  MeasureAlgebra.HasCountableChainCondition.forcingHasCCC

end MeasureAlgebra

private lemma hasCountableChainCondition_of_orderIso
    {Y : Type*} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) (hν : MeasureAlgebra.HasCountableChainCondition ν) :
    MeasureAlgebra.HasCountableChainCondition μ where
  countable_of_pairwise_disjoint 𝒜 hne hd :=
    (Set.MapsTo.countable_of_injOn (mapsTo_image e 𝒜) e.injective.injOn) <|
      hν.countable_of_pairwise_disjoint
        (by rintro _ ⟨a, ha, rfl⟩ h0; exact hne a ha (e.injective (h0.trans e.map_bot.symm)))
        (by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          rw [disjoint_iff, ← e.map_inf, (hd ha hb fun h ↦ hab (congrArg e h)).eq_bot, e.map_bot])

/-- Transfer of `MeasureAlgebra.HasCountableChainCondition` across any `OrderIso`. -/
theorem _root_.OrderIso.measureAlgebra_hasCountableChainCondition_iff
    {Y : Type*} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    (e : MeasureAlgebra μ ≃o MeasureAlgebra ν) :
    MeasureAlgebra.HasCountableChainCondition μ ↔ MeasureAlgebra.HasCountableChainCondition ν :=
  ⟨hasCountableChainCondition_of_orderIso e.symm, hasCountableChainCondition_of_orderIso e⟩

/-- Mutually absolutely continuous measures share `MeasureAlgebra.HasCountableChainCondition`. -/
theorem MeasureAlgebra.hasCountableChainCondition_of_mutuallyAC {μ ν : Measure X}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) [MeasureAlgebra.HasCountableChainCondition ν] :
    MeasureAlgebra.HasCountableChainCondition μ :=
  (MeasureAlgebra.orderIsoOfMutuallyAC hμν hνμ).measureAlgebra_hasCountableChainCondition_iff.mpr
    ‹_›

namespace MeasureAlgebra

/-- Every finite measure satisfies the countable chain condition on its measure algebra. -/
instance instHasCountableChainConditionOfIsFiniteMeasure
    {μ : Measure X} [IsFiniteMeasure μ] : MeasureAlgebra.HasCountableChainCondition μ where
  countable_of_pairwise_disjoint 𝒜 hne hd := by
    let S : ℕ → Set 𝒜 := fun n ↦ {x : 𝒜 | ((n + 1 : ℝ≥0∞))⁻¹ ≤ x.val.measure}
    have hcov : (univ : Set 𝒜) = ⋃ n : ℕ, S n := by
      ext x; simp only [mem_univ, mem_iUnion, S, mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt
        (MeasureAlgebra.measure_pos_iff.mpr (hne x.val x.property)).ne'
      exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
    have hfin : ∀ n : ℕ, (S n).Finite := fun n ↦ by
      classical
      obtain ⟨N, hN⟩ := exists_nat_gt (μ univ * (n + 1 : ℝ≥0∞)).toNNReal
      by_contra hinf
      obtain ⟨F, hF, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
      let f : F → MeasureAlgebra μ := fun y ↦ y.val.val
      have hf_disj : Pairwise (Disjoint on f) := fun y₁ y₂ hy ↦
        hd y₁.val.property y₂.val.property fun h ↦ hy (Subtype.ext (Subtype.ext h))
      have hsum_eq : (MeasureAlgebra.cSup f).measure = ∑ y : F, y.val.val.measure :=
        (MeasureAlgebra.measure_cSup_of_pairwise_disjoint hf_disj).trans (tsum_fintype _)
      have hsum_le : (F.card : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ ≤ μ univ :=
        (by simp : (F.card : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ = ∑ _y : F, ((n + 1 : ℝ≥0∞))⁻¹).trans_le <|
          (Finset.sum_le_sum fun y _ ↦ hF y.property).trans
            (hsum_eq ▸ MeasureAlgebra.measure_top (μ := μ) ▸ MeasureAlgebra.measure_mono le_top)
      have hn_ne0 : (n + 1 : ℝ≥0∞) ≠ 0 := by positivity
      have hn_fin : (n + 1 : ℝ≥0∞) ≠ ∞ := by simp
      have hcard_le : (F.card : ℝ≥0∞) ≤ μ univ * (n + 1 : ℝ≥0∞) := by
        calc
          (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * ((n + 1 : ℝ≥0∞))⁻¹ * (n + 1 : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hn_ne0 hn_fin, mul_one]
          _ ≤ μ univ * (n + 1 : ℝ≥0∞) := mul_le_mul_of_nonneg_right hsum_le zero_le
      have htot_fin : μ univ * (n + 1 : ℝ≥0∞) ≠ ∞ :=
        ENNReal.mul_ne_top (measure_ne_top μ univ) hn_fin
      have hcard_nn : (F.card : ℝ≥0) ≤ (μ univ * (n + 1 : ℝ≥0∞)).toNNReal :=
        ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal htot_fin, ENNReal.coe_natCast])
      exact (Nat.cast_lt.mp (hcard_nn.trans_lt hN)).not_ge (hFcard ▸ Nat.le_succ N)
    have _ : Countable 𝒜 :=
      countable_univ_iff.mp (hcov ▸ countable_iUnion fun n ↦ (hfin n).countable)
    exact Set.to_countable 𝒜

/-- Every $s$-finite measure satisfies the countable chain condition on its measure algebra. -/
instance instHasCountableChainConditionOfSFinite
    {μ : Measure X} [SFinite μ] : MeasureAlgebra.HasCountableChainCondition μ := by
  obtain ⟨ν, _, hμν, hνμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  exact MeasureAlgebra.hasCountableChainCondition_of_mutuallyAC hμν hνμ

end MeasureAlgebra
private lemma exists_maximal_pairwise_disjoint {μ : Measure X} (Q : MeasureAlgebra μ → Prop) :
    ∃ 𝒟 : Set (MeasureAlgebra μ),
      ((∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint) ∧
      ∀ ⦃ℰ⦄, ((∀ d ∈ ℰ, Q d) ∧ ℰ.Pairwise Disjoint) → 𝒟 ⊆ ℰ → ℰ ⊆ 𝒟 := by
  refine zorn_subset {𝒟 | (∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint} fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun d ⟨D, hDc, hdD⟩ ↦ (hc hDc).1 d hdD, ?_⟩, fun _ ↦ subset_sUnion_of_mem⟩
  rintro d₁ ⟨D₁, hD₁c, hd₁⟩ d₂ ⟨D₂, hD₂c, hd₂⟩ hne
  exact (hch.total hD₁c hD₂c).elim (fun h12 ↦ (hc hD₂c).2 (h12 hd₁) hd₂ hne)
    fun h21 ↦ (hc hD₁c).2 hd₁ (h21 hd₂) hne

/-- Every subset of `MeasureAlgebra μ` has a least upper bound under
`MeasureAlgebra.HasCountableChainCondition μ`. -/
theorem MeasureAlgebra.HasCountableChainCondition.exists_isLUB {μ : Measure X}
    [MeasureAlgebra.HasCountableChainCondition μ] (S : Set (MeasureAlgebra μ)) :
    ∃ u : MeasureAlgebra μ, IsLUB S u := by
  obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ :=
    exists_maximal_pairwise_disjoint (μ := μ) fun d ↦ d ≠ ⊥ ∧ ∃ s ∈ S, d ≤ s
  have : Countable 𝒟 :=
    (MeasureAlgebra.HasCountableChainCondition.countable_of_pairwise_disjoint
      (fun d hd ↦ (h𝒟_mem.1 d hd).1) h𝒟_mem.2).to_subtype
  let u : MeasureAlgebra μ := MeasureAlgebra.cSup (fun x : 𝒟 ↦ x.val)
  refine ⟨u, fun s hs ↦ ?_, fun b hb ↦ MeasureAlgebra.cSup_le_iff.mpr fun x ↦ ?_⟩
  · by_contra hnotle
    have hdiff_ne : s \ u ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnotle
    have hdisj : ∀ d ∈ 𝒟, Disjoint (s \ u) d := fun d hd ↦
      disjoint_sdiff_self_left.mono_right (MeasureAlgebra.le_cSup (fun x : 𝒟 ↦ x.val) ⟨d, hd⟩)
    have hins : (∀ x ∈ insert (s \ u) 𝒟, x ≠ ⊥ ∧ ∃ t ∈ S, x ≤ t) ∧
        (insert (s \ u) 𝒟).Pairwise Disjoint :=
      ⟨fun x hx ↦ (mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ⟨hdiff_ne, s, hs, sdiff_le⟩)
        (h𝒟_mem.1 x), h𝒟_mem.2.insert fun d hd _ ↦ ⟨hdisj d hd, (hdisj d hd).symm⟩⟩
    exact hdiff_ne
      ((hdisj _ (h𝒟_max hins (subset_insert _ _) (mem_insert _ _))).eq_bot_of_self)
  · obtain ⟨s, hsS, hxs⟩ := (h𝒟_mem.1 x.val x.property).2; exact hxs.trans (hb hsS)

/-- For any $s$-finite measure $\mu$, `MeasureTheory.MeasureAlgebra μ` is a complete Boolean algebra
extending `MeasureTheory.MeasureAlgebra.instBooleanAlgebra μ` definitionally. -/
@[instance_reducible]
noncomputable def MeasureAlgebra.completeBooleanAlgebraOfSFinite {μ : Measure X} [SFinite μ] :
    CompleteBooleanAlgebra (MeasureAlgebra μ) where
  __ := MeasureAlgebra.instBooleanAlgebra μ
  sSup S := Classical.choose (MeasureAlgebra.HasCountableChainCondition.exists_isLUB S)
  isLUB_sSup S := Classical.choose_spec (MeasureAlgebra.HasCountableChainCondition.exists_isLUB S)
  sInf S := (Classical.choose
    (MeasureAlgebra.HasCountableChainCondition.exists_isLUB (compl '' S)))ᶜ
  isGLB_sInf S := by
    exact isGLB_compl_of_isLUB (Classical.choose_spec
      (MeasureAlgebra.HasCountableChainCondition.exists_isLUB (compl '' S)))

/-- Every $\sigma$-finite measure is localizable. -/
instance instIsLocalizableOfSigmaFinite {μ : Measure X} [SigmaFinite μ] : IsLocalizable μ where
  exists_isLUB := MeasureAlgebra.HasCountableChainCondition.exists_isLUB

/-- Characterization of $\sigma$-finiteness: $\mu$ is $\sigma$-finite iff $\mu$ is semifinite and
$\mathcal{M}(\mu)$ satisfies the countable chain condition. -/
theorem sigmaFinite_iff_isSemifinite_and_hasCountableChainCondition (μ : Measure X) :
    SigmaFinite μ ↔ IsSemifinite μ ∧ MeasureAlgebra.HasCountableChainCondition μ := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hsf, hccc⟩ ↦ ?_⟩
  obtain ⟨𝒜, h𝒜_mem, h𝒜_max⟩ :=
    exists_maximal_pairwise_disjoint (μ := μ) fun a ↦ a ≠ ⊥ ∧ a.measure < ∞
  have : Countable 𝒜 :=
    (hccc.countable_of_pairwise_disjoint (fun a ha ↦ (h𝒜_mem.1 a ha).1) h𝒜_mem.2).to_subtype
  let E : 𝒜 → Set X := fun x ↦ (Quotient.out x.val).val
  have hE_meas : ∀ x : 𝒜, MeasurableSet (E x) := fun x ↦ (Quotient.out x.val).property
  have hE_fin : ∀ x : 𝒜, μ (E x) < ∞ := fun x ↦ by
    have hmk := congrArg MeasureAlgebra.measure (mk_out_eq x.val)
    rw [MeasureAlgebra.measure_mk] at hmk; exact hmk ▸ (h𝒜_mem.1 x.val x.property).2
  let U : Set X := ⋃ x : 𝒜, E x
  have hUc_null : μ Uᶜ = 0 := by
    by_contra hne0
    obtain ⟨B, hB, hBUc, hBpos, hBfin⟩ :=
      hsf.exists_pos_lt_top (.compl (.iUnion hE_meas)) (pos_iff_ne_zero.mpr hne0)
    let b : MeasureAlgebra μ := MeasureAlgebra.mk μ B hB
    have hb_ne : b ≠ ⊥ := fun hb0 ↦ hBpos.ne' (MeasureAlgebra.mk_eq_bot_iff.mp hb0)
    have hb_disj : ∀ a ∈ 𝒜, Disjoint b a := fun a ha ↦ by
      rw [← mk_out_eq a, MeasureAlgebra.disjoint_mk_iff]
      exact (disjoint_left.mpr fun z hzB hzE ↦ hBUc hzB (mem_iUnion.mpr ⟨⟨a, ha⟩, hzE⟩)).aedisjoint
    have hins : (∀ x ∈ insert b 𝒜, x ≠ ⊥ ∧ x.measure < ∞) ∧ (insert b 𝒜).Pairwise Disjoint :=
      ⟨fun x hx ↦ (mem_insert_iff.mp hx).elim
        (fun h ↦ h ▸ ⟨hb_ne, by rwa [MeasureAlgebra.measure_mk]⟩) (h𝒜_mem.1 x),
        h𝒜_mem.2.insert fun a ha _ ↦ ⟨hb_disj a ha, (hb_disj a ha).symm⟩⟩
    exact hb_ne ((hb_disj b (h𝒜_max hins (subset_insert _ _) (mem_insert _ _))).eq_bot_of_self)
  let F : Option 𝒜 → Set X := Option.elim' Uᶜ E
  refine Measure.sigmaFinite_of_countable (Set.countable_range F) ?_ ?_
  · rintro _ ⟨o, rfl⟩; cases o with | none => simp [F, hUc_null] | some x => exact hE_fin x
  · rw [sUnion_range]; ext z; simp only [mem_iUnion, mem_univ, iff_true]
    exact (em (z ∈ U)).elim (fun hz ↦ let ⟨x, hx⟩ := mem_iUnion.mp hz; ⟨some x, hx⟩)
      fun hz ↦ ⟨none, hz⟩
end CCCAndSigmaFinite

/-! ### 4. Strict Localizability Hierarchy and `[Nontrivial]` Witnesses on `ℝ` -/

section RealHierarchyWitnesses

/-- Order isomorphism between `MeasureAlgebra (@Measure.count X ⊤)` and `Set X`. -/
noncomputable def MeasureAlgebra.orderIsoSetOfCountTop (X : Type*) :
    @MeasureAlgebra X ⊤ (@Measure.count X ⊤) ≃o Set X where
  toFun := @Quotient.lift _ _ (@MeasureAlgebra.setoid X ⊤ (@Measure.count X ⊤)) (fun A ↦ A.val)
    fun _ _ h ↦ symmDiff_eq_bot.mp (@Measure.count_eq_zero_iff X ⊤ _ |>.mp h)
  invFun S := @MeasureAlgebra.mk X ⊤ (@Measure.count X ⊤) S trivial
  left_inv q := by
    induction q using @Quotient.ind _ (@MeasureAlgebra.setoid X ⊤ (@Measure.count X ⊤)); rfl
  right_inv _ := rfl
  map_rel_iff' {q₁ q₂} := by
    induction q₁ using @Quotient.ind _ (@MeasureAlgebra.setoid X ⊤ (@Measure.count X ⊤)) with
    | _ A =>
    induction q₂ using @Quotient.ind _ (@MeasureAlgebra.setoid X ⊤ (@Measure.count X ⊤)) with
    | _ B =>
    change A.val ⊆ B.val ↔ (@Measure.count X ⊤) (A.val \ B.val) = 0
    rw [@Measure.count_eq_zero_iff X ⊤, sdiff_eq_empty]

/-- Part (3)(a): Counting measure on $(\mathbb{R}, \mathcal{P}(\mathbb{R}))$ (`⊤`) is localizable,
yet fails the countable chain condition and is not $\sigma$-finite. -/
theorem isLocalizable_and_not_hasCountableChainCondition_count_top_real :
    @IsLocalizable ℝ ⊤ (@Measure.count ℝ ⊤) ∧
      ¬ @MeasureAlgebra.HasCountableChainCondition ℝ ⊤ (@Measure.count ℝ ⊤) ∧
      ¬ @SigmaFinite ℝ ⊤ (@Measure.count ℝ ⊤) := by
  let hms : @MeasurableSingletonClass ℝ ⊤ := @MeasurableSingletonClass.mk ℝ ⊤ fun _ ↦ trivial
  have hloc : @IsLocalizable ℝ ⊤ (@Measure.count ℝ ⊤) :=
    @IsLocalizable.mk ℝ ⊤ (@Measure.count ℝ ⊤) (@instIsSemifiniteCount ℝ ⊤ hms) fun S ↦ by
      let e := MeasureAlgebra.orderIsoSetOfCountTop ℝ
      exact ⟨e.symm (sSup (e '' S)), fun a ha ↦ e.le_symm_apply.mpr (le_sSup ⟨a, ha, rfl⟩),
        fun b hb ↦ e.symm_apply_le.mpr (sSup_le <| by
          rintro _ ⟨a, ha, rfl⟩; exact e.monotone (hb ha))⟩
  have hnccc : ¬ @MeasureAlgebra.HasCountableChainCondition ℝ ⊤ (@Measure.count ℝ ⊤) :=
    fun hccc ↦ by
    let f : ℝ → @MeasureAlgebra ℝ ⊤ (@Measure.count ℝ ⊤) :=
      fun x ↦ @MeasureAlgebra.mk ℝ ⊤ (@Measure.count ℝ ⊤) {x} trivial
    have hinj : Function.Injective f := fun x y hxy ↦
      singleton_eq_singleton_iff.mp (symmDiff_eq_bot.mp (@Measure.count_eq_zero_iff ℝ ⊤ _ |>.mp
        ((@MeasureAlgebra.mk_eq_mk_iff ℝ ⊤ (@Measure.count ℝ ⊤) {x} {y} trivial trivial).mp hxy)))
    have hne : ∀ a ∈ Set.range f, a ≠ ⊥ := by
      rintro _ ⟨x, rfl⟩ hbot
      have h0 := (@MeasureAlgebra.mk_eq_bot_iff ℝ ⊤ (@Measure.count ℝ ⊤) {x} trivial).mp hbot
      rw [@Measure.count_singleton ℝ ⊤ hms] at h0; exact one_ne_zero h0
    have hdisj : (Set.range f).Pairwise Disjoint := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne_xy
      exact (@MeasureAlgebra.disjoint_mk_iff ℝ ⊤ (@Measure.count ℝ ⊤) {x} {y} trivial trivial).mpr
        (@Disjoint.aedisjoint ℝ ⊤ (@Measure.count ℝ ⊤) {x} {y}
          (disjoint_singleton.mpr fun h ↦ hne_xy (congrArg f h)))
    have hR_cnt : (univ : Set ℝ).Countable :=
      (Set.MapsTo.countable_of_injOn (mapsTo_image f univ) hinj.injOn)
        (by simpa [image_univ] using hccc.countable_of_pairwise_disjoint hne hdisj)
    exact Real.not_countable_Ici 0 (hR_cnt.mono (subset_univ _))
  exact ⟨hloc, hnccc, fun hσ ↦
    hnccc ((@sigmaFinite_iff_isSemifinite_and_hasCountableChainCondition ℝ ⊤
      (@Measure.count ℝ ⊤)).mp hσ).2⟩

/-- Part (3)(b): Counting measure on $(\mathbb{R}, \Sigma_{\mathrm{cc}})$ is semifinite, yet
$\{[\{x\}] \mid x \in [0, \infty)\}$ has no least upper bound, so it is not localizable. -/
theorem isSemifinite_and_not_isLocalizable_count_countableCocountable_real :
    @IsSemifinite ℝ (MeasurableSpace.countableCocountable ℝ)
        (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ)) ∧
      (¬ ∃ u : @MeasureAlgebra ℝ (MeasurableSpace.countableCocountable ℝ)
            (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ)),
        IsLUB (Set.range fun x : Ici (0 : ℝ) ↦
          @MeasureAlgebra.mk ℝ (MeasurableSpace.countableCocountable ℝ)
            (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ)) {x.val}
            (MeasurableSpace.measurableSet_countableCocountable_of_countable
              (countable_singleton x.val))) u) ∧
      ¬ @IsLocalizable ℝ (MeasurableSpace.countableCocountable ℝ)
        (@Measure.count ℝ (MeasurableSpace.countableCocountable ℝ)) := by
  let m : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  let μc : @Measure ℝ m := @Measure.count ℝ m
  have hms : @MeasurableSingletonClass ℝ m :=
    MeasurableSpace.measurableSingletonClass_countableCocountable ℝ
  have hsf : @IsSemifinite ℝ m μc := @instIsSemifiniteCount ℝ m hms
  let S : Set (@MeasureAlgebra ℝ m μc) := Set.range fun x : Ici (0 : ℝ) ↦
    @MeasureAlgebra.mk ℝ m μc {x.val}
      (MeasurableSpace.measurableSet_countableCocountable_of_countable (countable_singleton x.val))
  have hnolub : ¬ ∃ u : @MeasureAlgebra ℝ m μc, IsLUB S u := by
    rintro ⟨u, hu⟩
    induction u using @MeasureAlgebra.ind ℝ m μc with | _ U hU =>
    have hIci_sub : Ici (0 : ℝ) ⊆ U := fun x hx ↦ by
      have hxx : MeasurableSet[m] ({x} : Set ℝ) :=
        MeasurableSpace.measurableSet_countableCocountable_of_countable (countable_singleton x)
      have h0 := (@MeasureAlgebra.mk_le_mk_iff ℝ m μc {x} U hxx hU).mp (hu.1 ⟨⟨x, hx⟩, rfl⟩)
      exact singleton_subset_iff.mp (sdiff_eq_empty.mp (@Measure.count_eq_zero_iff ℝ m _ |>.mp h0))
    have hUc_cnt : Uᶜ.Countable :=
      (MeasurableSpace.measurableSet_countableCocountable_iff.mp hU).resolve_left fun hU_cnt ↦
        Real.not_countable_Ici 0 (hU_cnt.mono hIci_sub)
    obtain ⟨y₀, hy₀_neg, hy₀_not_compl⟩ := Set.not_subset.mp fun hsub : Iio (0 : ℝ) ⊆ Uᶜ ↦
      Real.not_countable_Iio 0 (hUc_cnt.mono hsub)
    have hy₀U : y₀ ∈ U := by by_contra hy; exact hy₀_not_compl hy
    have hUy₀_meas : MeasurableSet[m] (U \ {y₀}) :=
      MeasurableSet.diff hU (@measurableSet_singleton ℝ m hms y₀)
    have hUy₀_ub : @MeasureAlgebra.mk ℝ m μc (U \ {y₀}) hUy₀_meas ∈ upperBounds S := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have hxx : MeasurableSet[m] ({x} : Set ℝ) :=
        MeasurableSpace.measurableSet_countableCocountable_of_countable (countable_singleton x)
      refine (@MeasureAlgebra.mk_le_mk_iff ℝ m μc {x} (U \ {y₀}) hxx hUy₀_meas).mpr ?_
      refine (@Measure.count_eq_zero_iff ℝ m _).mpr ?_
      refine sdiff_eq_empty.mpr (singleton_subset_iff.mpr ⟨hIci_sub hx, fun hxy ↦ ?_⟩)
      exact (mem_singleton_iff.mp hxy ▸ hx : (0 : ℝ) ≤ y₀).not_gt hy₀_neg
    have h0 := (@MeasureAlgebra.mk_le_mk_iff ℝ m μc U (U \ {y₀}) hU hUy₀_meas).mp (hu.2 hUy₀_ub)
    exact ((sdiff_eq_empty.mp (@Measure.count_eq_zero_iff ℝ m _ |>.mp h0)) hy₀U).2 rfl
  exact ⟨hsf, hnolub, fun hloc ↦ hnolub (hloc.exists_isLUB S)⟩

/-- Non-vacuity witness on Borel $\mathbb{R}$: Lebesgue measure is nonzero, localizable, and has a
measure algebra satisfying the countable chain condition. -/
theorem exists_isLocalizable_and_hasCountableChainCondition_real :
    ∃ μ : Measure ℝ, μ ≠ 0 ∧ IsLocalizable μ ∧ MeasureAlgebra.HasCountableChainCondition μ := by
  refine ⟨volume, fun h0 ↦ ?_, inferInstance, inferInstance⟩
  have h1 : (volume : Measure ℝ) (Icc 0 1) = 0 := by simp [h0]
  rw [Real.volume_Icc] at h1; norm_num at h1

/-- Non-tautology witness on Borel $\mathbb{R}$: `(⊤ : Measure ℝ)` is not localizable, and counting
measure is semifinite while failing `MeasureAlgebra.HasCountableChainCondition`. -/
theorem exists_not_isLocalizable_and_exists_not_hasCountableChainCondition_real :
    (∃ μ : Measure ℝ, ¬ IsLocalizable μ) ∧
      (∃ μ : Measure ℝ, IsSemifinite μ ∧ ¬ MeasureAlgebra.HasCountableChainCondition μ) :=
  ⟨⟨⊤, fun h ↦ not_isSemifinite_top_of_nonempty h.toIsSemifinite⟩,
    ⟨Measure.count, inferInstance, fun hccc ↦ isSemifinite_and_not_sigmaFinite_count_real.2
      ((sigmaFinite_iff_isSemifinite_and_hasCountableChainCondition _).mpr ⟨inferInstance, hccc⟩)⟩⟩
end RealHierarchyWitnesses

end MeasureTheory
