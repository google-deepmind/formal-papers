module

public import PaperLib.Order.CompleteBooleanAlgebra.RegularOpenSikorski.GlivenkoLoomisSikorski
public import PaperLib.Order.BooleanAlgebra.CardinalInvariants
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

import PaperLib.Order.BooleanAlgebra.SigmaComplete
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Antichain
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Order.CompleteBooleanAlgebra
import TauCeti.Order.Disjoint

/-!
# Sikorski Injectivity, Dedekind–MacNeille Completions, and Cellularity

Develops Sikorski's extension and injectivity equivalence, Dedekind–MacNeille completion uniqueness
via Stone regular open algebras, Tarski's disjoint-refinement lemma and `ccc`, the Erdős–Tarski
cellularity theorem, Souslin and tree cone algebras, Maharam–Solovay Boolean measures, and
sharpness witnesses under standard Lean axioms. Paired 1:1.

## References

* Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(ω)/\mathit{fin}$*, arXiv:2303.08491
  (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open Function
open scoped Cardinal

namespace Order.PataraiaAntimatroidSikorski

/-! ### 1. Sikorski's Extension and Exact Injectivity Equivalence -/

section SikorskiInjectivity

/-- A Boolean algebra `C : Type u` is **injective** if every homomorphism into `C` extends along
every injective bounded lattice homomorphism in `Type u`. -/
@[expose]
def IsInjectiveBooleanAlgebra (C : Type u) [BooleanAlgebra C] : Prop :=
  ∀ (A B : Type u) [BooleanAlgebra A] [BooleanAlgebra B]
    (ι : BoundedLatticeHom A B), Function.Injective ι →
    ∀ (f : BoundedLatticeHom A C), ∃ g : BoundedLatticeHom B C, g.comp ι = f

/-- Unfolding equation for `IsInjectiveBooleanAlgebra`. -/
theorem isInjectiveBooleanAlgebra_def (C : Type u) [BooleanAlgebra C] :
    IsInjectiveBooleanAlgebra C = (∀ (A B : Type u) [BooleanAlgebra A] [BooleanAlgebra B]
      (ι : BoundedLatticeHom A B), Function.Injective ι →
      ∀ (f : BoundedLatticeHom A C), ∃ g : BoundedLatticeHom B C, g.comp ι = f) := rfl

/-- Characterization of `IsInjectiveBooleanAlgebra`. -/
@[simp, grind =]
theorem isInjectiveBooleanAlgebra_iff (C : Type u) [BooleanAlgebra C] :
    IsInjectiveBooleanAlgebra C ↔ ∀ (A B : Type u) [BooleanAlgebra A] [BooleanAlgebra B]
      (ι : BoundedLatticeHom A B), Function.Injective ι →
      ∀ (f : BoundedLatticeHom A C), ∃ g : BoundedLatticeHom B C, g.comp ι = f := Iff.rfl

/-- Every complete Boolean algebra is injective. -/
theorem isInjectiveBooleanAlgebra_of_complete (C : Type u) [CompleteBooleanAlgebra C] :
    IsInjectiveBooleanAlgebra C := fun _ _ _ _ _ hι f ↦
  CompleteBooleanAlgebra.exists_boundedLatticeHom_comp_eq hι f

@[instance_reducible]
private noncomputable def completeBooleanAlgebraOfIsLUB
    (C : Type*) [BooleanAlgebra C] (hC : ∀ S : Set C, ∃ u : C, IsLUB S u) :
    CompleteBooleanAlgebra C where
  __ := ‹BooleanAlgebra C›
  sSup S := Classical.choose (hC S)
  sInf S := (Classical.choose (hC (Compl.compl '' S)))ᶜ
  isLUB_sSup S := Classical.choose_spec (hC S)
  isGLB_sInf S :=
    let hl := Classical.choose_spec (hC (Compl.compl '' S))
    ⟨fun x hx ↦ compl_le_iff_compl_le.mp (hl.1 ⟨x, hx, rfl⟩),
      fun l hl' ↦ le_compl_iff_le_compl.mp
        (hl.2 <| by rintro _ ⟨x, hx, rfl⟩; exact compl_le_compl (hl' hx))⟩

private noncomputable def orderIsoNormalIdealOfInjective
    (C : Type u) [BooleanAlgebra C] (hC : IsInjectiveBooleanAlgebra C) :
    C ≃o BooleanAlgebra.NormalIdeal C :=
  let ι := BooleanAlgebra.NormalIdeal.ofElem C
  have hex := hC C (BooleanAlgebra.NormalIdeal C) ι BooleanAlgebra.NormalIdeal.ofElem_injective
    (BoundedLatticeHom.id C)
  let r := Classical.choose hex
  have hr : r.comp ι = BoundedLatticeHom.id C := Classical.choose_spec hex
  have hof : ι.comp r = BoundedLatticeHom.id (BooleanAlgebra.NormalIdeal C) :=
    (BooleanAlgebra.NormalIdeal.isDenseEmbedding_ofElem (B := C)).eq_id_of_comp_eq_self <| by
      rw [BoundedLatticeHom.comp_assoc, hr, BoundedLatticeHom.comp_id]
  { toFun := ι, invFun := r, left_inv := DFunLike.congr_fun hr,
    right_inv := DFunLike.congr_fun hof,
    map_rel_iff' := BooleanAlgebra.NormalIdeal.ofElem_le_ofElem }

private lemma exists_lub_of_orderIso {A : Type u} {B : Type v}
    [PartialOrder A] [PartialOrder B] (e : A ≃o B)
    (hA : ∀ S : Set A, ∃ u : A, IsLUB S u) (S : Set B) : ∃ u : B, IsLUB S u := by
  obtain ⟨u, hu⟩ := hA (e.symm '' S)
  refine ⟨e u, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact hu.1 ⟨x, hx, rfl⟩
  · rw [← e.symm.le_iff_le, e.symm_apply_apply]
    exact hu.2 <| by rintro _ ⟨x, hx, rfl⟩; exact e.symm.monotone (hy hx)

/-- Exact converse of Sikorski's theorem: every injective Boolean algebra is order complete. -/
theorem isInjectiveBooleanAlgebra_implies_isComplete (C : Type u) [BooleanAlgebra C]
    (hC : IsInjectiveBooleanAlgebra C) : ∀ S : Set C, ∃ u : C, IsLUB S u :=
  exists_lub_of_orderIso (orderIsoNormalIdealOfInjective C hC).symm
    fun S ↦ ⟨sSup S, isLUB_sSup S⟩

/-- Every injective Boolean algebra admits a `CompleteBooleanAlgebra` extending its instance. -/
theorem exists_completeBooleanAlgebra_of_isInjectiveBooleanAlgebra
    (C : Type u) [BooleanAlgebra C] (hC : IsInjectiveBooleanAlgebra C) :
    ∃ inst : CompleteBooleanAlgebra C, inst.toBooleanAlgebra = ‹BooleanAlgebra C› :=
  ⟨completeBooleanAlgebraOfIsLUB C (isInjectiveBooleanAlgebra_implies_isComplete C hC), rfl⟩

/-- Order-completeness is equivalent to injectivity `IsInjectiveBooleanAlgebra C`. -/
theorem isComplete_iff_isInjectiveBooleanAlgebra (C : Type u) [BooleanAlgebra C] :
    (∀ S : Set C, ∃ u : C, IsLUB S u) ↔ IsInjectiveBooleanAlgebra C :=
  ⟨fun hcomp ↦ let _ : CompleteBooleanAlgebra C := completeBooleanAlgebraOfIsLUB C hcomp
    isInjectiveBooleanAlgebra_of_complete C, isInjectiveBooleanAlgebra_implies_isComplete C⟩

/-- Cross-universe transfer of Boolean injectivity along an order isomorphism `C₁ ≃o C₂`. -/
theorem isInjectiveBooleanAlgebra_of_orderIso {C₁ : Type u} {C₂ : Type v}
    [BooleanAlgebra C₁] [BooleanAlgebra C₂] (e : C₁ ≃o C₂)
    (h₁ : IsInjectiveBooleanAlgebra C₁) : IsInjectiveBooleanAlgebra C₂ :=
  (isComplete_iff_isInjectiveBooleanAlgebra C₂).mp
    (exists_lub_of_orderIso e (isInjectiveBooleanAlgebra_implies_isComplete C₁ h₁))

/-- Order-isomorphism invariance of `IsInjectiveBooleanAlgebra`. -/
theorem isInjectiveBooleanAlgebra_iff_of_orderIso {C₁ : Type u} {C₂ : Type v}
    [BooleanAlgebra C₁] [BooleanAlgebra C₂] (e : C₁ ≃o C₂) :
    IsInjectiveBooleanAlgebra C₁ ↔ IsInjectiveBooleanAlgebra C₂ :=
  ⟨isInjectiveBooleanAlgebra_of_orderIso e, isInjectiveBooleanAlgebra_of_orderIso e.symm⟩

/-- Pointwise Sikorski cut sandwich for subalgebra extensions. -/
theorem sikorski_subalgebra_extension_sandwich {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (S : BooleanSubalgebra B) (f₀ : BoundedLatticeHom S C) :
    ∃ g : BoundedLatticeHom B C, (∀ s : S, g s.val = f₀ s) ∧
      ∀ x : B, BooleanSubalgebra.sikorskiLower f₀ x ≤ g x ∧
        g x ≤ BooleanSubalgebra.sikorskiUpper f₀ x := by
  obtain ⟨g, hg⟩ := CompleteBooleanAlgebra.exists_boundedLatticeHom_extension S f₀
  exact ⟨g, hg, fun x ↦
    ⟨by rw [BooleanSubalgebra.sikorskiLower_def]; exact iSup_le fun m ↦
        (hg m.val).symm ▸ OrderHomClass.mono g m.property,
     by rw [BooleanSubalgebra.sikorskiUpper_def]; exact le_iInf fun u ↦
        (hg u.val).symm ▸ OrderHomClass.mono g u.property⟩⟩

/-- **Sikorski's Extension and Injectivity Equivalence**: completeness (equivalently an extending
`CompleteBooleanAlgebra` instance) is equivalent to injectivity, and subalgebra homomorphisms
extend inside `[sikorskiLower f₀ x, sikorskiUpper f₀ x]`. -/
theorem sikorski_completeBooleanAlgebra_injective :
    (∀ (C : Type u) [BooleanAlgebra C],
      ((∀ S : Set C, ∃ u : C, IsLUB S u) ↔ IsInjectiveBooleanAlgebra C) ∧
      ((∃ inst : CompleteBooleanAlgebra C, inst.toBooleanAlgebra = ‹BooleanAlgebra C›) ↔
        IsInjectiveBooleanAlgebra C)) ∧
    (∀ {B C : Type u} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
      (S : BooleanSubalgebra B) (f₀ : BoundedLatticeHom S C),
      ∃ g : BoundedLatticeHom B C, (∀ s : S, g s.val = f₀ s) ∧
        ∀ x : B, BooleanSubalgebra.sikorskiLower f₀ x ≤ g x ∧
          g x ≤ BooleanSubalgebra.sikorskiUpper f₀ x) :=
  ⟨fun C _ ↦ ⟨isComplete_iff_isInjectiveBooleanAlgebra C,
    ⟨fun ⟨inst, hinst⟩ ↦ hinst ▸ @isInjectiveBooleanAlgebra_of_complete C inst,
     exists_completeBooleanAlgebra_of_isInjectiveBooleanAlgebra C⟩⟩,
   fun S f₀ ↦ sikorski_subalgebra_extension_sandwich S f₀⟩

end SikorskiInjectivity

/-! ### 2. Dedekind–MacNeille Completion Uniqueness via Stone Regular Open Algebra -/

section DedekindMacNeilleCompletion

/-- A bounded lattice homomorphism into a complete Boolean algebra is a **Dedekind–MacNeille
completion** if it is a dense embedding. -/
@[expose]
def IsDedekindMacNeilleCompletion {B : Type u} {C : Type v} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) : Prop := ι.IsDenseEmbedding

/-- Unfolding equation for `IsDedekindMacNeilleCompletion`. -/
theorem isDedekindMacNeilleCompletion_def {B : Type u} {C : Type v} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) :
    IsDedekindMacNeilleCompletion ι = ι.IsDenseEmbedding := rfl

/-- Characterization of `IsDedekindMacNeilleCompletion`. -/
@[simp, grind =]
theorem isDedekindMacNeilleCompletion_iff {B : Type u} {C : Type v} [BooleanAlgebra B]
    [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) :
    IsDedekindMacNeilleCompletion ι ↔ ι.IsDenseEmbedding := Iff.rfl

/-- Join-presentation of every element of `C` is equivalent to meet-presentation. -/
theorem isJoinDense_iff_isMeetDense {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) :
    (∀ x : C, x = sSup {c : C | ∃ b : B, ι b = c ∧ c ≤ x}) ↔
      (∀ x : C, x = sInf {c : C | ∃ b : B, ι b = c ∧ x ≤ c}) := by
  have hcompl : ∀ x : C, (sSup {c : C | ∃ b : B, ι b = c ∧ c ≤ xᶜ})ᶜ =
      sInf {c : C | ∃ b : B, ι b = c ∧ x ≤ c} := fun x ↦ le_antisymm
    (le_sInf <| by
      rintro _ ⟨b, rfl, hle⟩; rw [← compl_compl (ι b), ← map_compl ι b]
      exact compl_le_compl (le_sSup ⟨bᶜ, rfl, by rw [map_compl]; exact compl_le_compl hle⟩))
    (le_compl_iff_le_compl.mpr <| sSup_le <| by
      rintro _ ⟨b, rfl, hle⟩; rw [le_compl_iff_le_compl, ← map_compl ι b]
      exact sInf_le ⟨bᶜ, rfl, by rw [map_compl, le_compl_iff_le_compl]; exact hle⟩)
  exact ⟨fun h x ↦ by have hx := congrArg Compl.compl (h xᶜ); rwa [compl_compl, hcompl x] at hx,
    fun h x ↦ by
      have hx := congrArg Compl.compl (h xᶜ); rwa [← hcompl xᶜ, compl_compl, compl_compl] at hx⟩

/-- Characterization of `IsDedekindMacNeilleCompletion` via injectivity, join-, and
meet-presentations. -/
theorem isDedekindMacNeilleCompletion_iff_joinDense_meetDense {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) :
    IsDedekindMacNeilleCompletion ι ↔
      Function.Injective ι ∧
      (∀ x : C, x = sSup {c : C | ∃ b : B, ι b = c ∧ c ≤ x}) ∧
      (∀ x : C, x = sInf {c : C | ∃ b : B, ι b = c ∧ x ≤ c}) := by
  rw [isDedekindMacNeilleCompletion_iff, BoundedLatticeHom.isDenseEmbedding_iff,
    BoundedLatticeHom.isJoinDense_iff]
  refine ⟨fun ⟨hinj, hdense⟩ ↦ ?_, fun ⟨hinj, hjoin, _⟩ ↦ ⟨hinj, fun x hx ↦ ?_⟩⟩
  · have hjoin : ∀ x : C, x = sSup {c : C | ∃ b : B, ι b = c ∧ c ≤ x} := fun x ↦ by
      refine le_antisymm ?_ (sSup_le <| by rintro _ ⟨b, rfl, hle⟩; exact hle)
      by_contra hnot; obtain ⟨b, hbne, hble⟩ := hdense _ (sdiff_eq_bot_iff.not.mpr hnot)
      rw [sdiff_eq, le_inf_iff] at hble
      have h1 : ι b ≤ sSup {c : C | ∃ b : B, ι b = c ∧ c ≤ x} := le_sSup ⟨b, rfl, hble.1⟩
      exact hbne (hinj ((le_bot_iff.mp (le_trans (le_inf h1 hble.2) inf_compl_eq_bot.le)).trans
        (map_bot ι).symm))
    exact ⟨hinj, hjoin, (isJoinDense_iff_isMeetDense ι).mp hjoin⟩
  · by_contra hnot; push Not at hnot
    refine hx (le_bot_iff.mp <| (hjoin x).symm ▸ sSup_le ?_)
    rintro _ ⟨b, rfl, hle⟩
    exact (eq_or_ne b ⊥).elim (fun hb ↦ by simp [hb]) fun hb ↦ absurd hle (hnot b hb)

/-- Characterization of `IsDedekindMacNeilleCompletion` as injectivity plus nonzero density. -/
theorem isDedekindMacNeilleCompletion_iff_nonzero_below {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C) :
    IsDedekindMacNeilleCompletion ι ↔
      Function.Injective ι ∧ ∀ x : C, x ≠ ⊥ → ∃ b : B, b ≠ ⊥ ∧ ι b ≤ x := by
  rw [isDedekindMacNeilleCompletion_iff, BoundedLatticeHom.isDenseEmbedding_iff,
    BoundedLatticeHom.isJoinDense_iff]

/-- Normal-cut ideal `{b : B | ι b ≤ x}` associated with `x : C`. -/
def normalCutIdeal {B : Type u} {C : Type v} [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (ι : BoundedLatticeHom B C) (hι : IsDedekindMacNeilleCompletion ι) (x : C) :
    BooleanAlgebra.NormalIdeal B where
  carrier := {b : B | ι b ≤ x}
  polar_closed' := by
    have hjoin := ((isDedekindMacNeilleCompletion_iff_joinDense_meetDense ι).mp hι).2.1
    have hstep : ∀ y : C,
        BooleanAlgebra.disjointPolar {b : B | ι b ≤ y} = {a : B | ι a ≤ yᶜ} := fun y ↦ by
      ext a; rw [BooleanAlgebra.mem_disjointPolar]
      refine ⟨fun ha ↦ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr ?_), fun ha b hb ↦ by
        rw [disjoint_iff]; apply hι.1; rw [map_inf, map_bot, ← disjoint_iff]
        exact disjoint_compl_right.mono hb ha⟩
      exact disjoint_iff.mp <| le_compl_iff_disjoint_right.mp <| (hjoin y).symm ▸ sSup_le <| by
        rintro _ ⟨b, rfl, hby⟩; rw [le_compl_iff_disjoint_right, disjoint_iff, ← map_inf,
          disjoint_iff.mp (ha b hby), map_bot]
    rw [hstep x, hstep xᶜ, compl_compl]

/-- Unfolding equation for `normalCutIdeal`. -/
theorem normalCutIdeal_def {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (ι : BoundedLatticeHom B C) (hι : IsDedekindMacNeilleCompletion ι) (x : C) :
    (normalCutIdeal ι hι x : Set B) = {b : B | ι b ≤ x} := by rfl

/-- Membership characterization for `normalCutIdeal`. -/
@[simp, grind =]
theorem mem_normalCutIdeal_iff {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (ι : BoundedLatticeHom B C) (hι : IsDedekindMacNeilleCompletion ι) (x : C) (b : B) :
    b ∈ normalCutIdeal ι hι x ↔ ι b ≤ x := by rfl

/-- Essential uniqueness of Dedekind–MacNeille completions in `TopologicalSpace.RegularOpen`. -/
theorem macNeilleCompletion_unique_orderIso_regularOpen {B : Type u} {C : Type v}
    [BooleanAlgebra B] [CompleteBooleanAlgebra C]
    (ι : BoundedLatticeHom B C) (hι : IsDedekindMacNeilleCompletion ι) :
    ∃! Φ : C ≃o TopologicalSpace.RegularOpen (StoneSpectrum B),
      ∀ b : B, Φ (ι b) = Order.PriestleySikorski.stoneRegularOpenEmbedding B b :=
  CompleteBooleanAlgebra.existsUnique_orderIso_of_isDenseEmbedding hι
    (Order.PriestleySikorski.stoneRegularOpenEmbedding_isDenseEmbedding (B := B))

/-- **Dedekind–MacNeille Completion Uniqueness via Stone Regular Open Algebra**:
`stoneRegularOpenEmbedding B` is a Dedekind–MacNeille completion preserving all `IsLUB`/`IsGLB`,
and every Dedekind–MacNeille completion is uniquely isomorphic to it preserving `sSup`, `sInf`,
and `compl`. -/
theorem macNeilleCompletion_booleanAlgebra_regularOpen (B : Type u) [BooleanAlgebra B] :
    IsDedekindMacNeilleCompletion (Order.PriestleySikorski.stoneRegularOpenEmbedding B) ∧
    (∀ {S : Set B} {a : B}, IsLUB S a →
      IsLUB (Order.PriestleySikorski.stoneRegularOpenEmbedding B '' S)
        (Order.PriestleySikorski.stoneRegularOpenEmbedding B a)) ∧
    (∀ {S : Set B} {a : B}, IsGLB S a →
      IsGLB (Order.PriestleySikorski.stoneRegularOpenEmbedding B '' S)
        (Order.PriestleySikorski.stoneRegularOpenEmbedding B a)) ∧
    ∀ {C : Type v} [CompleteBooleanAlgebra C] (ι : BoundedLatticeHom B C),
      IsDedekindMacNeilleCompletion ι →
      ∃! Φ : C ≃o TopologicalSpace.RegularOpen (StoneSpectrum B),
        (∀ b : B, Φ (ι b) = Order.PriestleySikorski.stoneRegularOpenEmbedding B b) ∧
        (∀ S : Set C, Φ (sSup S) = sSup (Φ '' S)) ∧
        (∀ S : Set C, Φ (sInf S) = sInf (Φ '' S)) ∧
        (∀ x : C, Φ xᶜ = (Φ x)ᶜ) := by
  refine ⟨Order.PriestleySikorski.stoneRegularOpenEmbedding_isDenseEmbedding,
    fun h ↦ Order.PriestleySikorski.stoneRegularOpenEmbedding_preserves_isLUB h,
    fun h ↦ Order.PriestleySikorski.stoneRegularOpenEmbedding_preserves_isGLB h,
    fun {C} _ ι hι ↦ ?_⟩
  obtain ⟨Φ, hΦ, huniq⟩ := macNeilleCompletion_unique_orderIso_regularOpen ι hι
  exact ⟨Φ, ⟨hΦ, fun S ↦ by rw [OrderIso.map_sSup, sSup_image],
    fun S ↦ by rw [OrderIso.map_sInf, sInf_image], fun x ↦ (compl_unique
      (by rw [← Φ.map_inf, inf_compl_eq_bot, Φ.map_bot])
      (by rw [← Φ.map_sup, sup_compl_eq_top, Φ.map_top])).symm⟩, fun Ψ hΨ ↦ huniq Ψ hΨ.1⟩

end DedekindMacNeilleCompletion

/-! ### 3. Tarski's Disjoint-Refinement Lemma and Countable Chain Condition -/

section TarskiDisjointRefinementAndCCC

/-- A Boolean algebra satisfies the **countable chain condition** (`IsBooleanCCC B`) if every
pairwise disjoint family of nonzero elements in `B` is countable. -/
@[expose]
def IsBooleanCCC (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ D : Set B, BooleanAlgebra.IsDisjointFamily D → D.Countable

/-- Unfolding equation for `IsBooleanCCC`. -/
theorem isBooleanCCC_def (B : Type*) [BooleanAlgebra B] :
    IsBooleanCCC B = (∀ D : Set B, BooleanAlgebra.IsDisjointFamily D → D.Countable) := rfl

/-- Characterization of `IsBooleanCCC`. -/
@[simp, grind =]
theorem isBooleanCCC_iff (B : Type*) [BooleanAlgebra B] :
    IsBooleanCCC B ↔ ∀ D : Set B, BooleanAlgebra.IsDisjointFamily D → D.Countable := Iff.rfl

/-- Any indexed pairwise disjoint family of nonzero elements in a `ccc` Boolean algebra has a
countable index type. -/
theorem IsBooleanCCC.countable_index {B : Type u} {ι : Type v} [BooleanAlgebra B]
    (hB : IsBooleanCCC B) (f : ι → B) (hne : ∀ i, f i ≠ ⊥)
    (hd : Pairwise (Disjoint on f)) : Countable ι := by
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne_ij; have hdisj : Disjoint (f i) (f j) := hd hne_ij
    rw [hij, disjoint_self] at hdisj; exact hne j hdisj
  have : Countable (Set.range f) := (hB (Set.range f) ⟨by rintro ⟨i, hi⟩; exact hne i hi,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; exact hd fun h ↦ hij (congrArg f h)⟩).to_subtype
  exact Function.Injective.countable (f := fun i ↦ (⟨f i, i, rfl⟩ : Set.range f))
    fun _ _ h ↦ hinj (congrArg Subtype.val h)

/-- Characterization of `IsBooleanCCC B` via indexed pairwise disjoint nonzero families. -/
theorem isBooleanCCC_iff_forall_indexed (B : Type u) [BooleanAlgebra B] :
    IsBooleanCCC B ↔
      ∀ {ι : Type u} (f : ι → B), (∀ i, f i ≠ ⊥) → Pairwise (Disjoint on f) → Countable ι :=
  ⟨fun hB _ f hne hd ↦ hB.countable_index f hne hd, fun h D hD ↦ Set.countable_coe_iff.mp <|
    h (Subtype.val : D → B) (fun d hb ↦ hD.1 (hb ▸ d.property))
      (fun d₁ d₂ hne ↦ hD.2 d₁.property d₂.property fun he ↦ hne (Subtype.ext he))⟩

/-- Pullback of `IsBooleanCCC` along an injective bounded lattice homomorphism. -/
theorem isBooleanCCC_of_injective_hom {A : Type*} {B : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (hf : Function.Injective f) (hB : IsBooleanCCC B) : IsBooleanCCC A := fun D hD ↦ by
  have hDf : BooleanAlgebra.IsDisjointFamily (f '' D) :=
    ⟨by rintro ⟨a, ha, ha_bot⟩; exact hD.1 (hf (ha_bot.trans (map_bot f).symm) ▸ ha),
     by rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
        have hd := hD.2 ha₁ ha₂ fun h ↦ hne (congrArg f h)
        rw [disjoint_iff] at hd ⊢; rw [← map_inf f, hd, map_bot]⟩
  exact ((hB (f '' D) hDf).preimage hf).mono (Set.subset_preimage_image f D)

/-- Subalgebras of a `ccc` Boolean algebra satisfy `IsBooleanCCC`. -/
theorem isBooleanCCC_booleanSubalgebra {B : Type*} [BooleanAlgebra B]
    (hB : IsBooleanCCC B) (S : BooleanSubalgebra B) : IsBooleanCCC S :=
  isBooleanCCC_of_injective_hom S.subtype Subtype.val_injective hB

/-- Order-isomorphism invariance of `IsBooleanCCC`. -/
theorem isBooleanCCC_iff_of_orderIso {A : Type*} {B : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] (e : A ≃o B) :
    IsBooleanCCC A ↔ IsBooleanCCC B :=
  ⟨fun hA ↦ isBooleanCCC_of_injective_hom e.symm.toBoundedLatticeHom e.symm.injective hA,
   fun hB ↦ isBooleanCCC_of_injective_hom e.toBoundedLatticeHom e.injective hB⟩

/-- In a `ccc` Boolean algebra, every strictly monotone well-ordered chain is countable. -/
theorem IsBooleanCCC.countable_of_strictMono_wellFoundedLT {B ι : Type*}
    [BooleanAlgebra B] (hB : IsBooleanCCC B) [LinearOrder ι] [WellFoundedLT ι]
    {f : ι → B} (hf : StrictMono f) : Countable ι := by
  classical
  let nonMax := {i : ι // ¬ IsMax i}
  let nxt : nonMax → ι := fun i ↦
    WellFounded.min wellFounded_lt {j : ι | i.val < j} (not_isMax_iff.mp i.property)
  have hdisj : Pairwise (Disjoint on (fun i : nonMax ↦ f (nxt i) \ f i.val)) :=
    fun i₁ i₂ hne ↦ by
      have aux : ∀ {a b : nonMax}, a.val < b.val →
          Disjoint (f (nxt a) \ f a.val) (f (nxt b) \ f b.val) := fun h ↦
        disjoint_sdiff_self_right.mono_left (sdiff_le.trans
          (hf.monotone (not_lt.mp (WellFounded.not_lt_min wellFounded_lt _ h))))
      rcases lt_trichotomy i₁.val i₂.val with h | h | h
      exacts [aux h, absurd (Subtype.ext h) hne, (aux h).symm]
  have : Countable nonMax := hB.countable_index _ (fun i ↦ sdiff_eq_bot_iff.not.mpr
    (not_le_of_gt (hf (WellFounded.min_mem wellFounded_lt {j : ι | i.val < j}
      (not_isMax_iff.mp i.property))))) hdisj
  refine Function.Injective.countable
    (f := fun i : ι ↦ if hi : IsMax i then none else some (⟨i, hi⟩ : nonMax)) fun a b hab ↦ ?_
  by_cases ha : IsMax a <;> by_cases hb : IsMax b <;> simp only [ha, hb, ↓reduceDIte] at hab
  exacts [le_antisymm (not_lt.mp hb.not_lt) (not_lt.mp ha.not_lt),
    (by cases hab), (by cases hab), congrArg Subtype.val (Option.some.inj hab)]

/-- In a `ccc` Boolean algebra, every strictly antitone well-ordered chain is countable. -/
theorem IsBooleanCCC.countable_of_strictAnti_wellFoundedLT {B ι : Type*}
    [BooleanAlgebra B] (hB : IsBooleanCCC B) [LinearOrder ι] [WellFoundedLT ι]
    {f : ι → B} (hf : StrictAnti f) : Countable ι :=
  hB.countable_of_strictMono_wellFoundedLT (f := fun i ↦ (f i)ᶜ) fun _ _ h ↦
    compl_lt_compl_iff_lt.mpr (hf h)

/-- **Tarski's Disjoint-Refinement Lemma** (indexed form). -/
theorem tarski_disjointRefinement {B : Type*} [CompleteBooleanAlgebra B] {ι : Type*} (a : ι → B) :
    ∃ b : ι → B, (∀ i, b i ≤ a i) ∧ Pairwise (Disjoint on b) ∧ (⨆ i, b i) = ⨆ i, a i := by
  obtain ⟨_instLO, _instWF⟩ := exists_wellFoundedLT ι
  let b : ι → B := fun i ↦ a i \ ⨆ (j : {j : ι // j < i}), a j.val
  have aux : ∀ {x y : ι}, x < y → Disjoint (b x) (b y) := fun {x y} h ↦
    (disjoint_sdiff_self_left.mono_right (sdiff_le.trans
      (le_iSup (fun j : {j : ι // j < y} ↦ a j.val) ⟨x, h⟩))).symm
  refine ⟨b, fun _ ↦ sdiff_le, fun _ _ hik ↦ (lt_or_gt_of_ne hik).elim
    (fun h ↦ aux h) fun h ↦ (aux h).symm,
    le_antisymm (iSup_le fun i ↦ le_iSup_of_le i sdiff_le) (iSup_le fun i ↦
      wellFounded_lt.induction (C := fun x ↦ a x ≤ ⨆ k, b k) i fun i ih ↦
        le_sdiff_sup.trans (sup_le (le_iSup b i) (iSup_le fun j ↦ ih j.val j.property)))⟩

/-- **Tarski's Disjoint-Refinement Lemma** (set-family form with `⊥ ∉ D`). -/
theorem tarski_disjointRefinement_set {B : Type*} [CompleteBooleanAlgebra B] (S : Set B) :
    ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ (∀ d ∈ D, ∃ s ∈ S, d ≤ s) ∧
      sSup D = sSup S := by
  obtain ⟨t, htdisj, htcof, htsup⟩ := TauCeti.exists_pairwiseDisjoint_isCofinalFor_sSup_eq S
  refine ⟨t \ {⊥}, ⟨fun h ↦ h.2 rfl, fun _ hx _ hy hne ↦ htdisj hx.1 hy.1 hne⟩,
    fun d hd ↦ htcof hd.1, ?_⟩
  rw [← htsup]
  exact le_antisymm (sSup_le fun _ hd ↦ le_sSup hd.1)
    (sSup_le fun d hd ↦ by_cases (fun hb : d = ⊥ ↦ hb.le.trans bot_le) fun hb ↦ le_sSup ⟨hd, hb⟩)

private lemma exists_countable_sSup_eq_of_ccc {B : Type*} [CompleteBooleanAlgebra B]
    (hB : IsBooleanCCC B) (S : Set B) : ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S := by
  obtain ⟨D, hD, href, hDsup⟩ := tarski_disjointRefinement_set S
  have : Countable D := (hB D hD).to_subtype
  choose g hgS hdg using href
  refine ⟨Set.range (fun d : D ↦ g d.val d.property),
    Set.range_subset_iff.mpr fun d ↦ hgS d.val d.property,
    Set.countable_range _, le_antisymm (sSup_le <| by
      rintro _ ⟨d, rfl⟩; exact le_sSup (hgS d.val d.property))
      (hDsup ▸ sSup_le fun d hd ↦ (hdg d hd).trans (le_sSup ⟨⟨d, hd⟩, rfl⟩))⟩

/-- Every `SigmaBooleanHom` from a `ccc` complete Boolean algebra preserves `sSup` and `sInf`. -/
theorem IsBooleanCCC.sigmaBooleanHom_preserves_sSup_sInf {B : Type u} {C : Type v}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (hB : IsBooleanCCC B) (f : SigmaBooleanHom B C) :
    (∀ S : Set B, f (sSup S) = sSup (f '' S)) ∧
      (∀ S : Set B, f (sInf S) = sInf (f '' S)) := by
  have hsSup : ∀ S : Set B, f (sSup S) = sSup (f '' S) := fun S ↦ by
    obtain ⟨C₀, hC₀sub, hC₀cnt, hC₀sup⟩ := exists_countable_sSup_eq_of_ccc hB S
    refine le_antisymm ?_ (sSup_le <| by
      rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.mono f (le_sSup hx))
    by_cases hC₀ne : C₀.Nonempty
    · obtain ⟨seq, hseq⟩ := hC₀cnt.exists_eq_range hC₀ne
      rw [show sSup S = SigmaBooleanAlgebra.csup seq by
          rw [← hC₀sup, hseq, sSup_range, SigmaBooleanAlgebra.csup_eq_iSup],
        SigmaBooleanHomClass.map_csup, SigmaBooleanAlgebra.csup_eq_iSup]
      exact iSup_le fun n ↦ le_sSup ⟨seq n, hC₀sub (hseq ▸ ⟨n, rfl⟩), rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hC₀ne; rw [← hC₀sup, hC₀ne, sSup_empty, map_bot]
      exact bot_le
  refine ⟨hsSup, fun S ↦ ?_⟩
  rw [show f (sInf S) = (f (sSup (Compl.compl '' S)))ᶜ by
    rw [← map_compl f, compl_sSup', Set.image_image, Set.image_congr (fun _ _ ↦ compl_compl _),
      Set.image_id'], hsSup, compl_sSup']
  exact congrArg sInf (Set.ext fun _ ↦
    ⟨by rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, by rw [map_compl, compl_compl]⟩,
     by rintro ⟨x, hx, rfl⟩; exact ⟨f xᶜ, ⟨xᶜ, ⟨x, hx, rfl⟩, rfl⟩, by
       rw [map_compl, compl_compl]⟩⟩)

private noncomputable def sigmaIdealGeneratedByDisjoint {B : Type u} [CompleteBooleanAlgebra B]
    (D : Set B) : SigmaIdeal B where
  carrier := {x : B | ∃ C ⊆ D, C.Countable ∧ x ≤ sSup C}
  nonempty' := ⟨⊥, ∅, Set.empty_subset D, Set.countable_empty, bot_le⟩
  directed' := by
    rintro x ⟨Cx, hCxD, hCxcnt, hx⟩ y ⟨Cy, hCyD, hCycnt, hy⟩
    exact ⟨x ⊔ y, ⟨Cx ∪ Cy, Set.union_subset hCxD hCyD, hCxcnt.union hCycnt, sup_le
      (hx.trans (sSup_le_sSup Set.subset_union_left))
      (hy.trans (sSup_le_sSup Set.subset_union_right))⟩, le_sup_left, le_sup_right⟩
  lower' := by rintro x y hxy ⟨C, hCD, hCcnt, hyC⟩; exact ⟨C, hCD, hCcnt, hxy.trans hyC⟩
  csup_mem' := fun b hb ↦ by
    choose C hCD hCcnt hle using hb; rw [SigmaBooleanAlgebra.csup_eq_iSup]
    exact ⟨⋃ n : ℕ, C n, Set.iUnion_subset hCD, Set.countable_iUnion hCcnt,
      iSup_le fun n ↦ (hle n).trans (sSup_le_sSup (Set.subset_iUnion C n))⟩

private noncomputable def ofElemSigmaBooleanHom (Q : Type u) [SigmaBooleanAlgebra Q] :
    SigmaBooleanHom Q (BooleanAlgebra.NormalIdeal Q) where
  toBoundedLatticeHom := BooleanAlgebra.NormalIdeal.ofElem Q
  map_csup' b := by
    have hlub := BooleanAlgebra.NormalIdeal.isLUB_image_ofElem
      (⟨by rintro _ ⟨n, rfl⟩; exact SigmaBooleanAlgebra.le_csup b n,
        fun _ hu ↦ SigmaBooleanAlgebra.csup_le fun n ↦ hu ⟨n, rfl⟩⟩ :
        IsLUB (Set.range b) (SigmaBooleanAlgebra.csup b))
    rw [← Set.range_comp] at hlub; rw [SigmaBooleanAlgebra.csup_eq_iSup]; exact hlub.iSup_eq.symm

private lemma not_countable_disjoint_of_sSup_le {B : Type u} [CompleteBooleanAlgebra B]
    {D C : Set B} (hD : BooleanAlgebra.IsDisjointFamily D) (hCD : C ⊆ D) (hCcnt : C.Countable)
    (hCsup : sSup D ≤ sSup C) (hunc : ¬ D.Countable) : False := by
  obtain ⟨d₀, hd₀D, hd₀C⟩ : (D \ C).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hunc (hCcnt.mono hemp)
  exact hD.1 ((disjoint_self.mp (le_compl_iff_disjoint_right.mp ((le_sSup hd₀D).trans
    (hCsup.trans (sSup_le fun c hc ↦ (hD.2 (hCD hc) hd₀D fun h ↦ hd₀C (h ▸ hc)).le_compl_right)))))
    ▸ hd₀D)

/-- **Complete Boolean Algebra CCC Equivalence Theorem**: on a complete Boolean algebra `B`,
`IsBooleanCCC B` is equivalent to countable `sSup`-reduction, countable `sInf`-reduction, and
arbitrary `sSup`/`sInf` preservation by all `SigmaBooleanHom`s out of `B`. -/
theorem completeBooleanAlgebra_ccc_countableAntichain (B : Type u) [CompleteBooleanAlgebra B] :
    (IsBooleanCCC B ↔ ∀ S : Set B, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S) ∧
    (IsBooleanCCC B ↔ ∀ S : Set B, ∃ C ⊆ S, C.Countable ∧ sInf C = sInf S) ∧
    (IsBooleanCCC B ↔ ∀ {C : Type u} [CompleteBooleanAlgebra C] (f : SigmaBooleanHom B C),
      (∀ S : Set B, f (sSup S) = sSup (f '' S)) ∧
        (∀ S : Set B, f (sInf S) = sInf (f '' S))) := by
  have h1 : IsBooleanCCC B ↔ ∀ S : Set B, ∃ C ⊆ S, C.Countable ∧ sSup C = sSup S :=
    ⟨exists_countable_sSup_eq_of_ccc, fun hred D hD ↦ by
      obtain ⟨C, hCD, hCcnt, hCsup⟩ := hred D
      by_contra hunc; exact not_countable_disjoint_of_sSup_le hD hCD hCcnt hCsup.ge hunc⟩
  have hsub : ∀ {C' S : Set B}, C' ⊆ Compl.compl '' S → Compl.compl '' C' ⊆ S := by
    rintro C' S h _ ⟨_, hx, rfl⟩; rcases h hx with ⟨s, hs, rfl⟩; simpa using hs
  have himg : ∀ T : Set B, Compl.compl '' (Compl.compl '' T) = T := fun T ↦ by
    rw [Set.image_image, Set.image_congr (fun _ _ ↦ compl_compl _), Set.image_id']
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; refine ⟨fun h S ↦ ?_, fun h S ↦ ?_⟩ <;>
      (obtain ⟨C', hC'sub, hC'cnt, hC'eq⟩ := h (Compl.compl '' S)
       refine ⟨Compl.compl '' C', hsub hC'sub, hC'cnt.image _, ?_⟩
       have hc := congrArg Compl.compl hC'eq)
    · rwa [compl_sSup', compl_sSup', himg] at hc
    · rwa [compl_sInf', compl_sInf', himg] at hc
  · refine ⟨fun hB _ _ f ↦ hB.sigmaBooleanHom_preserves_sSup_sInf f, fun hpres D hD ↦ ?_⟩
    by_contra hunc
    let I := sigmaIdealGeneratedByDisjoint D
    let f : SigmaBooleanHom B (BooleanAlgebra.NormalIdeal I.toIdeal.BooleanQuotient) :=
      (ofElemSigmaBooleanHom I.toIdeal.BooleanQuotient).comp I.mkSigmaBooleanQuotient
    have himg_bot : sSup (f '' D) = ⊥ := sSup_eq_bot.mpr <| by
      rintro _ ⟨d, hd, rfl⟩
      have hq : I.mkSigmaBooleanQuotient d = ⊥ := (SigmaIdeal.mkSigmaBooleanQuotient_apply I d).symm
        ▸ Order.Ideal.mkBooleanQuotient_eq_bot_iff.mpr
          ⟨{d}, Set.singleton_subset_iff.mpr hd, Set.countable_singleton d, by rw [sSup_singleton]⟩
      change ofElemSigmaBooleanHom _ (I.mkSigmaBooleanQuotient d) = ⊥; rw [hq, map_bot]
    obtain ⟨C, hCD, hCcnt, hCsup⟩ := Order.Ideal.mkBooleanQuotient_eq_bot_iff.mp
      ((SigmaIdeal.mkSigmaBooleanQuotient_apply I (sSup D)).symm.trans
        (BooleanAlgebra.NormalIdeal.ofElem_injective
          (((hpres f).1 D).trans (himg_bot.trans (map_bot _).symm))))
    exact not_countable_disjoint_of_sSup_le hD hCD hCcnt hCsup hunc

end TarskiDisjointRefinementAndCCC

/-! ### 4. Erdős–Tarski Cellularity Theorem -/

section ErdosTarskiCellularity

/-- The **cellularity** of `B : Type u` is the supremum of cardinalities of disjoint families. -/
@[expose]
noncomputable def cellularity (B : Type u) [BooleanAlgebra B] : Cardinal.{u} :=
  sSup {κ : Cardinal.{u} | ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = κ}

/-- Unfolding equation for `cellularity`. -/
theorem cellularity_def (B : Type u) [BooleanAlgebra B] :
    cellularity B =
      sSup {κ : Cardinal.{u} | ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = κ} := rfl

private lemma bddAbove_cellularity_set (B : Type u) [BooleanAlgebra B] :
    BddAbove {κ : Cardinal.{u} | ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = κ} :=
  ⟨#B, by rintro _ ⟨D, _, rfl⟩; exact Cardinal.mk_set_le D⟩

/-- Every disjoint family in `B` has cardinality at most `cellularity B`. -/
theorem card_le_cellularity {B : Type u} [BooleanAlgebra B] {D : Set B}
    (hD : BooleanAlgebra.IsDisjointFamily D) : #D ≤ cellularity B :=
  le_csSup (bddAbove_cellularity_set B) ⟨D, hD, rfl⟩

/-- `cellularity B ≤ #B`. -/
theorem cellularity_le_mk (B : Type u) [BooleanAlgebra B] : cellularity B ≤ #B :=
  csSup_le' <| by rintro _ ⟨D, _, rfl⟩; exact Cardinal.mk_set_le D

/-- `IsBooleanCCC B` holds if and only if `cellularity B ≤ ℵ₀`. -/
theorem isBooleanCCC_iff_cellularity_le_aleph0 (B : Type u) [BooleanAlgebra B] :
    IsBooleanCCC B ↔ cellularity B ≤ ℵ₀ :=
  ⟨fun hB ↦ csSup_le' <| by
      rintro _ ⟨D, hD, rfl⟩; exact Cardinal.le_aleph0_iff_set_countable.mpr (hB D hD),
   fun h _ hD ↦ Cardinal.le_aleph0_iff_set_countable.mp ((card_le_cellularity hD).trans h)⟩

private lemma lift_cellularity_le {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (e : A ≃o B) :
    Cardinal.lift.{v} (cellularity A) ≤ Cardinal.lift.{u} (cellularity B) := by
  rw [cellularity_def, Cardinal.lift_sSup (bddAbove_cellularity_set A)]
  refine csSup_le' ?_; rintro _ ⟨_, ⟨D, hD, rfl⟩, rfl⟩
  exact Cardinal.mk_image_eq_lift e D e.injective ▸ Cardinal.lift_le.{u}.mpr
    (card_le_cellularity ((OrderIso.isDisjointFamily_image e).mpr hD))

/-- Cross-universe order-isomorphism invariance of `cellularity`. -/
theorem OrderIso.lift_cellularity_eq {A : Type u} {B : Type v}
    [BooleanAlgebra A] [BooleanAlgebra B] (e : A ≃o B) :
    Cardinal.lift.{v} (cellularity A) = Cardinal.lift.{u} (cellularity B) :=
  le_antisymm (lift_cellularity_le e) (lift_cellularity_le e.symm)

private noncomputable def localCellularity (B : Type u) [BooleanAlgebra B] (m : B) : Cardinal.{u} :=
  sSup {θ : Cardinal.{u} | ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧
    (∀ d ∈ D, d ≤ m) ∧ #D = θ}

private lemma card_le_localCellularity {B : Type u} [BooleanAlgebra B] {m : B} {D : Set B}
    (hD : BooleanAlgebra.IsDisjointFamily D) (hm : ∀ d ∈ D, d ≤ m) :
    #D ≤ localCellularity B m :=
  le_csSup ⟨#B, by rintro _ ⟨D', _, _, rfl⟩; exact Cardinal.mk_set_le D'⟩ ⟨D, hD, hm, rfl⟩

private lemma exists_disjointFamily_lt_localCellularity {B : Type u} [BooleanAlgebra B]
    {m : B} {θ : Cardinal.{u}} (hθ : θ < localCellularity B m) :
    ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ (∀ d ∈ D, d ≤ m) ∧ θ < #D := by
  by_contra hnot; push Not at hnot
  exact not_le_of_gt hθ (csSup_le' <| by rintro _ ⟨D, hD, hm, rfl⟩; exact hnot D hD hm)

private lemma exists_gt_of_sSup_eq {α : Type*} {f : α → Cardinal.{u}} {κ θ : Cardinal.{u}}
    (hsup : sSup (Set.range f) = κ) (hθ : θ < κ) : ∃ a : α, θ < f a := by
  by_contra hno; push Not at hno
  exact not_le_of_gt hθ (hsup ▸ csSup_le' (by rintro _ ⟨a, rfl⟩; exact hno a))

private lemma disjoint_iUnion_of_pairwise_disjoint {B : Type u} [BooleanAlgebra B]
    {ι : Type u} {e : ι → B} (he_disj : Pairwise (Disjoint on e))
    {D : ι → Set B} (hD : ∀ i, BooleanAlgebra.IsDisjointFamily (D i))
    (hle : ∀ i, ∀ d ∈ D i, d ≤ e i) :
    BooleanAlgebra.IsDisjointFamily (⋃ i, D i) ∧ (∀ i, #(D i) ≤ #(⋃ j, D j)) :=
  ⟨⟨fun hbot ↦ by rcases Set.mem_iUnion.mp hbot with ⟨i, hi⟩; exact (hD i).1 hi,
    fun d₁ hd₁ d₂ hd₂ hne ↦ by
      rcases Set.mem_iUnion.mp hd₁ with ⟨i₁, hi₁⟩; rcases Set.mem_iUnion.mp hd₂ with ⟨i₂, hi₂⟩
      by_cases hij : i₁ = i₂
      · subst hij; exact (hD i₁).2 hi₁ hi₂ hne
      · exact (he_disj hij).mono (hle i₁ d₁ hi₁) (hle i₂ d₂ hi₂)⟩,
   fun i ↦ Cardinal.mk_le_mk_of_subset (Set.subset_iUnion D i)⟩

private lemma erdosTarski_case_top {B : Type u} [CompleteBooleanAlgebra B]
    (hκ_gt : ℵ₀ < cellularity B)
    (hnot : ¬ ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = cellularity B)
    {M : Set B} (hMdisj : BooleanAlgebra.IsDisjointFamily M) (hMsup : sSup M = ⊤)
    (hc_lt : ∀ m ∈ M, localCellularity B m < cellularity B) (hM_lt : #M < cellularity B) :
    False := by
  classical
  let κ := cellularity B
  have hsup_c : sSup (Set.range fun m : M ↦ localCellularity B m.val) = κ := by
    refine le_antisymm (csSup_le' <| by rintro _ ⟨m, rfl⟩; exact (hc_lt m.val m.property).le) ?_
    by_contra hlt
    let σ : Cardinal.{u} := sSup (Set.range fun m : M ↦ localCellularity B m.val)
    have hbound : ∀ D : Set B, BooleanAlgebra.IsDisjointFamily D → #D ≤ #M * σ := fun D hD ↦ by
      choose pick hpick using show ∀ d : D, ∃ m : M, d.val ⊓ m.val ≠ ⊥ from fun d ↦ by
        by_contra hnone; push Not at hnone
        exact hD.1 ((show d.val = ⊥ by
          rw [← inf_top_eq d.val, ← hMsup, inf_sSup_eq, iSup_subtype']
          exact iSup_eq_bot.mpr hnone) ▸ d.property)
      refine Cardinal.mk_le_mk_mul_of_mk_preimage_le pick fun m ↦ ?_
      let f : pick ⁻¹' {m} → B := fun d ↦ d.val.val ⊓ m.val
      have hinj : Function.Injective f := fun d₁ d₂ heq ↦ by
        by_contra hne_d
        have hdisj : Disjoint (f d₁) (f d₂) := (hD.2 d₁.val.property d₂.val.property
          (fun h ↦ hne_d (Subtype.ext (Subtype.ext h)))).mono inf_le_left inf_le_left
        rw [← heq, disjoint_self] at hdisj
        exact hpick d₁.val (by dsimp only [f] at hdisj; rwa [d₁.property])
      have hcard := Cardinal.mk_range_eq_of_injective hinj
      simp only [Cardinal.lift_id] at hcard
      exact hcard.symm.trans_le ((card_le_localCellularity
        ⟨by rintro ⟨d, hb⟩; exact hpick d.val (by dsimp only [f] at hb; rwa [d.property]),
         by rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ hne
            exact (hD.2 d₁.val.property d₂.val.property fun h ↦ hne (congrArg (· ⊓ m.val) h)).mono
              inf_le_left inf_le_left⟩
        (by rintro _ ⟨_, rfl⟩; exact inf_le_right)).trans
        (le_csSup ⟨κ, by rintro _ ⟨m', rfl⟩; exact (hc_lt m'.val m'.property).le⟩ ⟨m, rfl⟩))
    exact not_le_of_gt (Cardinal.mul_lt_of_lt hκ_gt.le hM_lt (lt_of_not_ge hlt))
      (csSup_le' <| by rintro _ ⟨D, hD, rfl⟩; exact hbound D hD)
  let I := ((Order.succ #M).ord).ToType
  have hI_card : #I = Order.succ #M := by simp [I, Cardinal.mk_toType, Cardinal.card_ord]
  let recAux : ∀ (i : I), (∀ j < i, Option M) → Option M := fun i f ↦
    let prev : Cardinal.{u} := sSup (Set.range fun j : {j : I // j < i} ↦
      match f j.val j.property with | some m => localCellularity B m.val | none => 0)
    if hprev : prev < κ then some (Classical.choose (exists_gt_of_sSup_eq hsup_c hprev)) else none
  let seq : I → Option M := WellFounded.fix wellFounded_lt recAux
  let valCard : I → Cardinal.{u} := fun i ↦
    match seq i with | some m => localCellularity B m.val | none => 0
  let prevSup : I → Cardinal.{u} :=
      fun i ↦ sSup (Set.range fun j : {j : I // j < i} ↦ valCard j.val)
  have hbdd : ∀ i : I, BddAbove (Set.range fun j : {j : I // j < i} ↦ valCard j.val) := fun _ ↦
    ⟨κ, by rintro _ ⟨j, rfl⟩; dsimp only [valCard]
           cases seq j.val with | none => exact bot_le | some m => exact
               (hc_lt m.val m.property).le⟩
  have hspec : ∀ i : I, (∀ m : M, seq i = some m → prevSup i < localCellularity B m.val) ∧
      (seq i = none → κ ≤ prevSup i) := fun i ↦ by
    rw [show seq i = recAux i (fun j _ ↦ seq j) from WellFounded.fix_eq wellFounded_lt recAux i]
    dsimp only [recAux]; split_ifs with hprev
    · exact ⟨fun m hm ↦ (Option.some.inj hm) ▸
        Classical.choose_spec (exists_gt_of_sSup_eq hsup_c hprev), fun h ↦ by simp at h⟩
    · exact ⟨fun _ h ↦ by simp at h, fun _ ↦ not_lt.mp hprev⟩
  have hlt_some : ∀ {i₁ i₂ : I} {m₁ m₂ : M}, i₁ < i₂ →
      seq i₁ = some m₁ → seq i₂ = some m₂ → m₁ ≠ m₂ := fun {i₁ i₂ m₁ m₂} h12 h1 h2 heq ↦ by
    have hle : localCellularity B m₁.val ≤ prevSup i₂ :=
      (show valCard i₁ = localCellularity B m₁.val by simp [valCard, h1]) ▸
        le_csSup (hbdd i₂) ⟨⟨i₁, h12⟩, rfl⟩
    rw [heq] at hle; exact (lt_irrefl _) (hle.trans_lt ((hspec i₂).1 m₂ h2))
  have getSome : ∀ i : I, seq i ≠ none → ∃ m : M, seq i = some m := fun i hne ↦ by
    cases h : seq i with | none => exact absurd h hne | some m => exact ⟨m, rfl⟩
  have hnone_ne : {i : I | seq i = none}.Nonempty := by
    by_contra hall; rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hall
    choose g hg using fun i : I ↦ getSome i (hall i)
    exact (not_le_of_gt (Order.lt_succ #M)) (hI_card ▸ Cardinal.mk_le_of_injective
      (f := g) fun i₁ i₂ heq ↦ (lt_trichotomy i₁ i₂).elim
        (fun h ↦ absurd heq (hlt_some h (hg i₁) (hg i₂)))
        (fun h ↦ h.elim id fun h' ↦ absurd heq.symm (hlt_some h' (hg i₂) (hg i₁))))
  let i₀ : I := WellFounded.min wellFounded_lt {i : I | seq i = none} hnone_ne
  have hi₀_lt : ∀ j : I, j < i₀ → seq j ≠ none := fun _ hj hjn ↦
    (WellFounded.not_lt_min wellFounded_lt _ hjn) hj
  have hκ_le : κ ≤ prevSup i₀ := (hspec i₀).2 (WellFounded.min_mem wellFounded_lt _ hnone_ne)
  have hsucc : ∀ j : I, j < i₀ → ∃ k : I, j < k ∧ k < i₀ := fun j hj ↦ by
    by_contra hno; push Not at hno; obtain ⟨mj, hmj⟩ := getSome j (hi₀_lt j hj)
    exact (not_le_of_gt (hc_lt mj.val mj.property)) (hκ_le.trans <| csSup_le' <| by
      rintro _ ⟨x, rfl⟩; rcases lt_trichotomy x.val j with h | h | h
      · exact (le_csSup (hbdd j) ⟨⟨x.val, h⟩, rfl⟩).trans ((hspec j).1 mj hmj).le
      · simp [valCard, h, hmj]
      · exact absurd x.property (hno x.val h).not_gt)
  choose mk hmk using fun k : {k : I // k < i₀} ↦ getSome k.val (hi₀_lt k.val k.property)
  choose Dk hDk_d hDk_le hDk_c using fun k : {k : I // k < i₀} ↦
    exists_disjointFamily_lt_localCellularity ((hspec k.val).1 (mk k) (hmk k))
  have hek : Pairwise (Disjoint on (fun k : {k : I // k < i₀} ↦ (mk k).val)) := fun k₁ k₂ hne ↦
    hMdisj.2 (mk k₁).property (mk k₂).property fun heq ↦ by
      rcases lt_trichotomy k₁.val k₂.val with h | h | h
      exacts [hlt_some h (hmk k₁) (hmk k₂) (Subtype.ext heq), hne (Subtype.ext h),
        hlt_some h (hmk k₂) (hmk k₁) (Subtype.ext heq.symm)]
  obtain ⟨hDd, hDc⟩ := disjoint_iUnion_of_pairwise_disjoint hek hDk_d hDk_le
  exact hnot ⟨⋃ k, Dk k, hDd, le_antisymm (card_le_cellularity hDd) <| hκ_le.trans <|
    csSup_le' <| by
      rintro _ ⟨j, rfl⟩; obtain ⟨k, hjk, hki₀⟩ := hsucc j.val j.property
      exact (le_csSup (hbdd k) ⟨⟨j.val, hjk⟩, rfl⟩).trans
        ((hDk_c ⟨k, hki₀⟩).le.trans (hDc ⟨k, hki₀⟩))⟩

/-- **Erdős–Tarski Attainment and Weak Inaccessibility Theorem**: any unattained cellularity of an
infinite complete Boolean algebra is an uncountable regular limit cardinal. -/
theorem erdosTarski_unattained_cellularity_weaklyInaccessible
    (B : Type u) [CompleteBooleanAlgebra B] [Infinite B]
    (hnot : ¬ ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = cellularity B) :
    ℵ₀ < cellularity B ∧ Order.IsSuccLimit (cellularity B) ∧
      ∀ {ι : Type u} (f : ι → Cardinal.{u}), #ι < cellularity B →
        (∀ i, f i < cellularity B) → sSup (Set.range f) < cellularity B := by
  classical
  let κ := cellularity B
  have hκ_gt : ℵ₀ < κ := by
    obtain ⟨D₀, hD₀, hD₀_inf⟩ := BooleanAlgebra.exists_infinite_isDisjointFamily (B := B)
    have h1 : ℵ₀ ≤ #D₀ := Cardinal.infinite_iff.mp hD₀_inf.to_subtype
    exact lt_of_le_of_ne (h1.trans (card_le_cellularity hD₀)) fun heq ↦
      hnot ⟨D₀, hD₀, le_antisymm (card_le_cellularity hD₀) ((le_of_eq heq.symm).trans h1)⟩
  have hκ_lim : Order.IsSuccLimit κ := by
    rw [Cardinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨(Cardinal.aleph0_pos.trans hκ_gt).ne', fun μ hμ ↦ ?_⟩
    by_contra hnot_lt
    have hκ_eq : Order.succ μ = κ := le_antisymm (Order.succ_le_of_lt hμ) (not_lt.mp hnot_lt)
    exact (not_le_of_gt hμ) (csSup_le' <| by
      rintro _ ⟨D, hD, rfl⟩
      exact Order.lt_succ_iff.mp (lt_of_le_of_ne ((card_le_cellularity hD).trans hκ_eq.ge)
        fun heq ↦ hnot ⟨D, hD, heq.trans hκ_eq⟩))
  refine ⟨hκ_gt, hκ_lim, fun {ι} f hι hf ↦ ?_⟩
  have hreg : κ.IsRegular := by
    apply Cardinal.IsRegular.of_not_isSingular hκ_gt.le; intro hsing
    let K : Set B := {a : B | a ≠ ⊥ ∧ localCellularity B a < κ}
    let ℱ : Set (Set B) := {M : Set B | M ⊆ K ∧ BooleanAlgebra.IsDisjointFamily M}
    obtain ⟨M, ⟨hMK, hMdisj⟩, hMmax⟩ := zorn_subset ℱ fun c hcF hch ↦
      ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hcF hs).1,
        ⟨by rintro ⟨s, hs, hb⟩; exact (hcF hs).2.1 hb,
         by rintro x ⟨s₁, hs₁, hx₁⟩ y ⟨s₂, hs₂, hx₂⟩ hxy
            exact (hch.total hs₁ hs₂).elim (fun h12 ↦ (hcF hs₂).2.2 (h12 hx₁) hx₂ hxy)
              fun h21 ↦ (hcF hs₁).2.2 hx₁ (h21 hx₂) hxy⟩⟩,
       fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    let m₀ : B := (sSup M)ᶜ
    by_cases hm₀ : m₀ = ⊥
    · exact erdosTarski_case_top hκ_gt hnot hMdisj (compl_eq_bot.mp hm₀) (fun m hm ↦ (hMK hm).2)
        (lt_of_le_of_ne (card_le_cellularity hMdisj) fun heq ↦ hnot ⟨M, hMdisj, heq⟩)
    · have huniform : ∀ b : B, b ≠ ⊥ → b ≤ m₀ → localCellularity B b = κ := fun b hb hbm ↦ by
        refine le_antisymm (csSup_le' ?_) ?_
        · rintro _ ⟨D, hD, _, rfl⟩; exact card_le_cellularity hD
        · by_contra hlt
          have hMb : insert b M ∈ ℱ := ⟨Set.insert_subset_iff.mpr ⟨⟨hb, lt_of_not_ge hlt⟩, hMK⟩,
            ⟨by rintro (rfl | hm); exacts [hb rfl, hMdisj.1 hm],
             by rintro x (rfl | hx) y (rfl | hy) hxy; exacts [absurd rfl hxy,
                  (disjoint_compl_right.mono_left (le_sSup hy) |>.mono_right hbm).symm,
                  disjoint_compl_right.mono_left (le_sSup hx) |>.mono_right hbm,
                  hMdisj.2 hx hy hxy]⟩⟩
          exact hb (le_bot_iff.mp ((le_inf (le_sSup ((hMmax hMb (Set.subset_insert b M))
            (Set.mem_insert b M))) hbm).trans (by simp [m₀])))
      obtain ⟨S, hScof, hStype⟩ := Ordinal.exists_ord_cof_eq (α := κ.ord.ToType)
      have hμ_lt : #S < localCellularity B m₀ := by
        have hct := congrArg Ordinal.card hStype
        rw [Ordinal.card_type (α := S) (· < ·), Cardinal.card_ord, Ordinal.cof_toType] at hct
        rw [hct, huniform m₀ hm₀ le_rfl]; exact hsing.cof_ord_lt
      obtain ⟨E', hE'd, hE'le, hE'c⟩ := exists_disjointFamily_lt_localCellularity hμ_lt
      obtain ⟨E, hEE', hEc⟩ := Cardinal.le_mk_iff_exists_subset.mp hE'c.le
      have hEd : BooleanAlgebra.IsDisjointFamily E := hE'd.mono hEE'
      obtain ⟨e⟩ := Cardinal.eq.mp hEc
      let lam : E → Cardinal.{u} := fun x ↦ (Ordinal.ToType.toOrd (e x).val).val.card
      choose Dx hDxd hDxle hDxc using fun x : E ↦
        exists_disjointFamily_lt_localCellularity (m := x.val) (θ := lam x) (by
          rw [huniform x.val (fun hb ↦ hEd.1 (hb ▸ x.property)) (hE'le x.val (hEE' x.property))]
          exact Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (e x).val).property)
      obtain ⟨hDd, hDc⟩ := disjoint_iUnion_of_pairwise_disjoint
        (fun x y hxy ↦ hEd.2 x.property y.property fun h ↦ hxy (Subtype.ext h)) hDxd hDxle
      refine hnot ⟨⋃ x, Dx x, hDd, le_antisymm (card_le_cellularity hDd) ?_⟩
      by_contra hlt
      obtain ⟨y, hyS, hle_y⟩ := hScof (Ordinal.ToType.mk
        ⟨(#(⋃ x, Dx x)).ord, Cardinal.ord_lt_ord.mpr (lt_of_not_ge hlt)⟩)
      have hle_lam : #(⋃ x, Dx x) ≤ lam (e.symm ⟨y, hyS⟩) := by
        have h2 := Ordinal.ToType.mk.symm.monotone hle_y; rw [OrderIso.symm_apply_apply] at h2
        simpa [lam] using Cardinal.ord_le.mp h2
      exact (lt_irrefl _) ((hle_lam.trans_lt (hDxc _)).trans_le (hDc _))
  by_cases hne : Nonempty ι
  · rw [sSup_range]; exact Cardinal.iSup_lt_of_lt_cof_ord (hreg.cof_ord.symm ▸ hι) hf
  · rw [not_nonempty_iff] at hne; rw [Set.range_eq_empty, sSup_empty]
    exact Cardinal.aleph0_pos.trans hκ_gt

/-- Every singular cellularity of an infinite complete Boolean algebra is attained. -/
theorem erdosTarski_attained_of_isSingular (B : Type u) [CompleteBooleanAlgebra B] [Infinite B]
    {ι : Type u} (f : ι → Cardinal.{u}) (hι : #ι < cellularity B)
    (hf : ∀ i, f i < cellularity B) (hsup : cellularity B ≤ sSup (Set.range f)) :
    ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = cellularity B := by
  by_contra hnot; exact (not_le_of_gt
    ((erdosTarski_unattained_cellularity_weaklyInaccessible B hnot).2.2 f hι hf)) hsup

/-- Every successor cellularity of an infinite complete Boolean algebra is attained. -/
theorem erdosTarski_attained_of_isSucc (B : Type u) [CompleteBooleanAlgebra B] [Infinite B]
    {μ : Cardinal.{u}} (hsucc : cellularity B = Order.succ μ) :
    ∃ D : Set B, BooleanAlgebra.IsDisjointFamily D ∧ #D = cellularity B := by
  by_contra hnot; exact (Order.isSuccPrelimit_iff_succ_ne.mp
    (erdosTarski_unattained_cellularity_weaklyInaccessible B hnot).2.1.isSuccPrelimit) μ hsucc.symm

end ErdosTarskiCellularity

/-! ### 5. Souslin Boolean Algebras, Tree Cone Algebras, and Maharam–Solovay Measures -/

section SouslinTreesAndMeasures

/-- A partial order `T` is a **tree partial order** if predecessors of every node are chained. -/
@[expose]
def IsTreePartialOrder (T : Type*) [PartialOrder T] : Prop :=
  ∀ t : T, IsChain (· ≤ ·) (Set.Iic t)

/-- Unfolding equation for `IsTreePartialOrder`. -/
theorem isTreePartialOrder_def (T : Type*) [PartialOrder T] :
    IsTreePartialOrder T = ∀ t : T, IsChain (· ≤ ·) (Set.Iic t) := rfl

/-- Characterization of `IsTreePartialOrder`. -/
@[simp, grind =]
theorem isTreePartialOrder_iff (T : Type*) [PartialOrder T] :
    IsTreePartialOrder T ↔ ∀ t : T, IsChain (· ≤ ·) (Set.Iic t) := Iff.rfl

private lemma regularOpen_ofSet_eq_bot_iff {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) : TopologicalSpace.RegularOpen.ofSet U = ⊥ ↔ U = ∅ :=
  ⟨fun h ↦ Set.eq_empty_of_subset hU.subset_interior_closure <| by
      rw [← TopologicalSpace.RegularOpen.coe_ofSet U, h, TopologicalSpace.RegularOpen.coe_bot],
   fun h ↦ TopologicalSpace.RegularOpen.ext <| by simp [h]⟩

private lemma disjoint_regularOpen_ofSet_iff {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    Disjoint (TopologicalSpace.RegularOpen.ofSet U) (TopologicalSpace.RegularOpen.ofSet V) ↔
      U ∩ V = ∅ := by
  rw [disjoint_iff, TopologicalSpace.RegularOpen.ext_iff, TopologicalSpace.RegularOpen.coe_inf,
    TopologicalSpace.RegularOpen.coe_ofSet, TopologicalSpace.RegularOpen.coe_ofSet,
    TopologicalSpace.RegularOpen.coe_bot]
  refine ⟨fun h ↦ Set.eq_empty_of_subset
      (Set.inter_subset_inter hU.subset_interior_closure hV.subset_interior_closure) h, fun h ↦ ?_⟩
  have hclU : closure U ⊆ Vᶜ := hV.isClosed_compl.closure_subset_iff.mpr
    (Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr h))
  have hclV : closure V ⊆ (interior (closure U))ᶜ :=
    isOpen_interior.isClosed_compl.closure_subset_iff.mpr <|
      Set.subset_compl_iff_disjoint_left.mpr <| Set.disjoint_iff_inter_eq_empty.mpr <|
        Set.ext fun _ ↦ ⟨fun ⟨hx1, hx2⟩ ↦ hclU (interior_subset hx1) hx2, False.elim⟩
  exact Set.ext fun _ ↦ ⟨fun ⟨hx1, hx2⟩ ↦ hclV (interior_subset hx2) hx1, False.elim⟩

/-- **Tree Cone Algebra CCC Characterization**: for any tree partial order `T`,
`TopologicalSpace.RegularOpen (Topology.WithUpperSet T)` is `ccc` iff every antichain in `T` is
countable. -/
theorem regularOpen_withUpperSet_ccc_iff {T : Type*} [PartialOrder T]
    (hT : IsTreePartialOrder T) :
    IsBooleanCCC (TopologicalSpace.RegularOpen (Topology.WithUpperSet T)) ↔
      ∀ A : Set T, IsAntichain (· ≤ ·) A → A.Countable := by
  refine ⟨fun hccc A hA ↦ ?_, fun hanti D hD ↦ ?_⟩
  · have hopen : ∀ t : T, IsOpen (Set.Ici (Topology.WithUpperSet.toUpperSet t)) := fun t ↦
      Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
    have hdisj : Pairwise (Disjoint on
        fun a : A ↦ TopologicalSpace.RegularOpen.ofSet
          (Set.Ici (Topology.WithUpperSet.toUpperSet a.val))) :=
      fun a₁ a₂ hne_a ↦ by
        change Disjoint _ _
        rw [disjoint_regularOpen_ofSet_iff (hopen a₁.val) (hopen a₂.val)]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; have hnv : a₁.val ≠ a₂.val := fun h ↦ hne_a (Subtype.ext h)
        have h1' : a₁.val ≤ Topology.WithUpperSet.ofUpperSet x := by
          simpa using Topology.WithUpperSet.ofUpperSet_le_iff.mpr h1
        have h2' : a₂.val ≤ Topology.WithUpperSet.ofUpperSet x := by
          simpa using Topology.WithUpperSet.ofUpperSet_le_iff.mpr h2
        exact (hT (Topology.WithUpperSet.ofUpperSet x) h1' h2' hnv).elim
          (hA a₁.property a₂.property hnv) (hA a₂.property a₁.property hnv.symm)
    have : Countable A := hccc.countable_index _ (fun a hbot ↦ by
      rw [regularOpen_ofSet_eq_bot_iff (hopen a.val), Set.eq_empty_iff_forall_notMem] at hbot
      exact hbot (Topology.WithUpperSet.toUpperSet a.val) le_rfl) hdisj
    exact Set.countable_coe_iff.mp inferInstance
  · choose node hnode using fun U : D ↦
      show ∃ t : T, Topology.WithUpperSet.toUpperSet t ∈ (U.val : Set _) by
        by_contra hno; push Not at hno
        have hbot : U.val = ⊥ := TopologicalSpace.RegularOpen.ext <| by
          ext x
          have hx := hno (Topology.WithUpperSet.ofUpperSet x)
          rw [Topology.WithUpperSet.toUpperSet_ofUpperSet] at hx
          simp [hx]
        exact hD.1 (hbot ▸ U.property)
    have hne_of_mem : ∀ {U₁ U₂ : D} {t : T},
        Topology.WithUpperSet.toUpperSet t ∈ (U₁.val : Set _) →
        Topology.WithUpperSet.toUpperSet t ∈ (U₂.val : Set _) → U₁ = U₂ :=
      fun {U₁ U₂ t} h1 h2 ↦ by
        by_contra hne
        have hd := congrArg SetLike.coe
          (disjoint_iff.mp (hD.2 U₁.property U₂.property fun h ↦ hne (Subtype.ext h)))
        rw [TopologicalSpace.RegularOpen.coe_inf, TopologicalSpace.RegularOpen.coe_bot,
          Set.eq_empty_iff_forall_notMem] at hd
        exact hd (Topology.WithUpperSet.toUpperSet t) ⟨h1, h2⟩
    have hanti_n : IsAntichain (· ≤ ·) (Set.range node) := by
      rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ hne hle
      have hmem : Topology.WithUpperSet.toUpperSet (node U₂) ∈ (U₁.val : Set _) :=
        (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U₁.val.isOpen)
          (Topology.WithUpperSet.toUpperSet_le_iff.mpr hle) (hnode U₁)
      exact absurd (hne_of_mem hmem (hnode U₂)) fun he ↦ hne (congrArg node he)
    have : Countable (Set.range node) := (hanti (Set.range node) hanti_n).to_subtype
    exact Set.countable_coe_iff.mp <| Function.Injective.countable
      (f := fun U : D ↦ (⟨node U, U, rfl⟩ : Set.range node)) fun U₁ U₂ h ↦
      hne_of_mem (hnode U₁)
        (by have heq : node U₁ = node U₂ := congrArg Subtype.val h; rw [heq]; exact hnode U₂)

/-- If `T` is a tree partial order in which every node has two incomparable extensions, then
`TopologicalSpace.RegularOpen (Topology.WithUpperSet T)` is atomless. -/
theorem regularOpen_withUpperSet_isAtomless {T : Type*} [PartialOrder T]
    (hT : IsTreePartialOrder T)
    (hsplit : ∀ t : T, ∃ t₁ t₂ : T, t ≤ t₁ ∧ t ≤ t₂ ∧ ¬ t₁ ≤ t₂ ∧ ¬ t₂ ≤ t₁) :
    BooleanAlgebra.IsAtomless (TopologicalSpace.RegularOpen (Topology.WithUpperSet T)) := by
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨x, hxU⟩ : (U : Set (Topology.WithUpperSet T)).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun h ↦
      hU.ne' (TopologicalSpace.RegularOpen.ext (h.trans TopologicalSpace.RegularOpen.coe_bot.symm))
  let t : T := Topology.WithUpperSet.ofUpperSet x
  have hxt : Topology.WithUpperSet.toUpperSet t = x :=
    Topology.WithUpperSet.toUpperSet_ofUpperSet x
  obtain ⟨t₁, t₂, ht₁, ht₂, h12, h21⟩ := hsplit t
  have hopen : ∀ s : T, IsOpen (Set.Ici (Topology.WithUpperSet.toUpperSet s)) := fun s ↦
    Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici _)
  let V := TopologicalSpace.RegularOpen.ofSet (Set.Ici (Topology.WithUpperSet.toUpperSet t₁))
  have hconeU : Set.Ici x ⊆ (U : Set (Topology.WithUpperSet T)) := fun _ hx ↦
    (Topology.IsUpperSet.isOpen_iff_isUpperSet.mp U.isOpen) hx hxU
  refine ⟨V, ?_, lt_of_le_of_ne ?_ fun heq ↦ ?_⟩
  · rw [bot_lt_iff_ne_bot, Ne, regularOpen_ofSet_eq_bot_iff (hopen t₁),
      Set.eq_empty_iff_forall_notMem]
    exact fun h ↦ h (Topology.WithUpperSet.toUpperSet t₁) le_rfl
  · change (V : Set (Topology.WithUpperSet T)) ⊆ (U : Set (Topology.WithUpperSet T))
    rw [← U.interior_closure_coe, TopologicalSpace.RegularOpen.coe_ofSet]
    refine interior_mono (closure_mono fun y hy ↦ hconeU ?_)
    exact (hxt ▸ Topology.WithUpperSet.toUpperSet_le_iff.mpr ht₁).trans hy
  · have ht₂_in : Topology.WithUpperSet.toUpperSet t₂ ∈ (V : Set (Topology.WithUpperSet T)) :=
      heq.symm ▸ hconeU (hxt ▸ Topology.WithUpperSet.toUpperSet_le_iff.mpr ht₂)
    obtain ⟨z, hz2, hz1⟩ :=
      mem_closure_iff.mp (interior_subset ht₂_in) (Set.Ici (Topology.WithUpperSet.toUpperSet t₂))
        (hopen t₂) le_rfl
    have hz1' : t₁ ≤ Topology.WithUpperSet.ofUpperSet z := by
      simpa using Topology.WithUpperSet.ofUpperSet_le_iff.mpr hz1
    have hz2' : t₂ ≤ Topology.WithUpperSet.ofUpperSet z := by
      simpa using Topology.WithUpperSet.ofUpperSet_le_iff.mpr hz2
    exact (hT (Topology.WithUpperSet.ofUpperSet z) hz1' hz2'
      (fun h ↦ h12 (h ▸ le_rfl))).elim h12 h21

/-- A complete Boolean algebra `B` is a **Souslin Boolean algebra** if it is nontrivial, atomless,
`ccc`, and admits no countable dense subset. -/
@[expose]
def IsSouslinBooleanAlgebra (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  Nontrivial B ∧ BooleanAlgebra.IsAtomless B ∧ IsBooleanCCC B ∧
    ∀ S : Set B, S.Countable → ∃ b : B, b ≠ ⊥ ∧ ∀ s ∈ S, s ≠ ⊥ → ¬ s ≤ b

/-- Unfolding equation for `IsSouslinBooleanAlgebra`. -/
theorem isSouslinBooleanAlgebra_def (B : Type*) [CompleteBooleanAlgebra B] :
    IsSouslinBooleanAlgebra B = (Nontrivial B ∧ BooleanAlgebra.IsAtomless B ∧ IsBooleanCCC B ∧
      ∀ S : Set B, S.Countable → ∃ b : B, b ≠ ⊥ ∧ ∀ s ∈ S, s ≠ ⊥ → ¬ s ≤ b) := rfl

/-- Characterization of `IsSouslinBooleanAlgebra`. -/
@[simp, grind =]
theorem isSouslinBooleanAlgebra_iff (B : Type*) [CompleteBooleanAlgebra B] :
    IsSouslinBooleanAlgebra B ↔ Nontrivial B ∧ BooleanAlgebra.IsAtomless B ∧ IsBooleanCCC B ∧
      ∀ S : Set B, S.Countable → ∃ b : B, b ≠ ⊥ ∧ ∀ s ∈ S, s ≠ ⊥ → ¬ s ≤ b := Iff.rfl

/-- Any complete Boolean algebra with a countable dense subset is `ccc` and not Souslin. -/
theorem isBooleanCCC_and_not_isSouslinBooleanAlgebra_of_countable_dense
    {B : Type*} [CompleteBooleanAlgebra B]
    (hdense : ∃ S : Set B, S.Countable ∧ ∀ b : B, b ≠ ⊥ → ∃ s ∈ S, s ≠ ⊥ ∧ s ≤ b) :
    IsBooleanCCC B ∧ ¬ IsSouslinBooleanAlgebra B := by
  obtain ⟨S, hScnt, hSdense⟩ := hdense
  refine ⟨fun D hD ↦ ?_, fun hSouslin ↦ ?_⟩
  · choose f hfsne hfle using fun d : D ↦ show ∃ s : S, s.val ≠ ⊥ ∧ s.val ≤ d.val by
      obtain ⟨s, hsS, hsne, hsd⟩ := hSdense d.val fun hb ↦ hD.1 (hb ▸ d.property)
      exact ⟨⟨s, hsS⟩, hsne, hsd⟩
    have hinj : Function.Injective f := fun d₁ d₂ heq ↦ by
      by_contra hne
      have hd := (hD.2 d₁.property d₂.property (fun h ↦ hne (Subtype.ext h))).mono (hfle d₁)
          (heq ▸ hfle d₂)
      rw [disjoint_self] at hd; exact hfsne d₁ hd
    have : Countable S := hScnt.to_subtype; exact Set.countable_coe_iff.mp hinj.countable
  · obtain ⟨b, hbne, hno⟩ := hSouslin.2.2.2 S hScnt
    obtain ⟨s, hsS, hsne, hsb⟩ := hSdense b hbne; exact hno s hsS hsne hsb

/-- A complete Boolean algebra `B` is **weakly countably distributive** (weakly
$(\omega,\omega)$-distributive). -/
@[expose]
def IsWeaklyCountablyDistributive (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : ℕ → ℕ → B, (∀ n : ℕ, Monotone (a n)) → (∀ n : ℕ, (⨆ k : ℕ, a n k) = ⊤) →
    (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊤

/-- Unfolding equation for `IsWeaklyCountablyDistributive`. -/
theorem isWeaklyCountablyDistributive_def (B : Type*) [CompleteBooleanAlgebra B] :
    IsWeaklyCountablyDistributive B = (∀ a : ℕ → ℕ → B, (∀ n : ℕ, Monotone (a n)) →
      (∀ n : ℕ, (⨆ k : ℕ, a n k) = ⊤) → (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊤) := rfl

/-- Characterization of `IsWeaklyCountablyDistributive`. -/
@[simp, grind =]
theorem isWeaklyCountablyDistributive_iff (B : Type*) [CompleteBooleanAlgebra B] :
    IsWeaklyCountablyDistributive B ↔ ∀ a : ℕ → ℕ → B, (∀ n : ℕ, Monotone (a n)) →
      (∀ n : ℕ, (⨆ k : ℕ, a n k) = ⊤) → (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊤ := Iff.rfl

/-- Strictly positive finitely additive real-valued Boolean measure. -/
@[expose]
def IsStrictlyPositiveFinitelyAdditiveMeasure (B : Type*) [BooleanAlgebra B] (μ : B → ℝ) : Prop :=
  μ ⊥ = 0 ∧ (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧
    (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b)

/-- Unfolding equation for `IsStrictlyPositiveFinitelyAdditiveMeasure`. -/
theorem isStrictlyPositiveFinitelyAdditiveMeasure_def (B : Type*) [BooleanAlgebra B] (μ : B → ℝ) :
    IsStrictlyPositiveFinitelyAdditiveMeasure B μ = (μ ⊥ = 0 ∧
      (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧ (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b)) := rfl

/-- Characterization of `IsStrictlyPositiveFinitelyAdditiveMeasure`. -/
@[simp, grind =]
theorem isStrictlyPositiveFinitelyAdditiveMeasure_iff (B : Type*) [BooleanAlgebra B] (μ : B → ℝ) :
    IsStrictlyPositiveFinitelyAdditiveMeasure B μ ↔ μ ⊥ = 0 ∧
      (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧ (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b) := Iff.rfl

/-- Strictly positive $\sigma$-additive real-valued Boolean measure. -/
@[expose]
def IsStrictlyPositiveBooleanMeasure (B : Type*) [CompleteBooleanAlgebra B] (μ : B → ℝ) : Prop :=
  μ ⊥ = 0 ∧ (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧
    (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b) ∧
    (∀ f : ℕ → B, Pairwise (Disjoint on f) → μ (⨆ n : ℕ, f n) = ∑' n : ℕ, μ (f n))

/-- Unfolding equation for `IsStrictlyPositiveBooleanMeasure`. -/
theorem isStrictlyPositiveBooleanMeasure_def (B : Type*) [CompleteBooleanAlgebra B] (μ : B → ℝ) :
    IsStrictlyPositiveBooleanMeasure B μ = (μ ⊥ = 0 ∧ (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧
      (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b) ∧
      (∀ f : ℕ → B, Pairwise (Disjoint on f) → μ (⨆ n : ℕ, f n) = ∑' n : ℕ, μ (f n))) := rfl

/-- Characterization of `IsStrictlyPositiveBooleanMeasure`. -/
@[simp, grind =]
theorem isStrictlyPositiveBooleanMeasure_iff (B : Type*) [CompleteBooleanAlgebra B] (μ : B → ℝ) :
    IsStrictlyPositiveBooleanMeasure B μ ↔ μ ⊥ = 0 ∧ (∀ x : B, x ≠ ⊥ → 0 < μ x) ∧
      (∀ a b : B, Disjoint a b → μ (a ⊔ b) = μ a + μ b) ∧
      (∀ f : ℕ → B, Pairwise (Disjoint on f) → μ (⨆ n : ℕ, f n) = ∑' n : ℕ, μ (f n)) := Iff.rfl

private lemma measure_nonneg_of_finitelyAdditive {B : Type*} [BooleanAlgebra B]
    {μ : B → ℝ} (hμ : IsStrictlyPositiveFinitelyAdditiveMeasure B μ) (x : B) : 0 ≤ μ x :=
  (eq_or_ne x ⊥).elim (fun hx ↦ (hx ▸ hμ.1).ge) fun hx ↦ (hμ.2.1 x hx).le

private lemma measure_mono_of_finitelyAdditive {B : Type*} [BooleanAlgebra B]
    {μ : B → ℝ} (hμ : IsStrictlyPositiveFinitelyAdditiveMeasure B μ) {a b : B} (hab : a ≤ b) :
    μ a ≤ μ b := by
  have heq : μ b = μ a + μ (b \ a) := by
    conv_lhs => rw [← sup_sdiff_cancel_right hab]
    exact hμ.2.2 a (b \ a) disjoint_sdiff_self_right
  linarith [measure_nonneg_of_finitelyAdditive hμ (b \ a)]

/-- **Maharam–Solovay CCC Theorem**: every Boolean algebra admitting a strictly positive finitely
additive real-valued measure satisfies `IsBooleanCCC`. -/
theorem isBooleanCCC_of_strictlyPositiveMeasure {B : Type*} [BooleanAlgebra B]
    {μ : B → ℝ} (hμ : IsStrictlyPositiveFinitelyAdditiveMeasure B μ) : IsBooleanCCC B :=
  fun D hD ↦ by
    classical
    let Dn : ℕ → Set B := fun n ↦ {d ∈ D | 1 / ((n : ℝ) + 1) ≤ μ d}
    have hcover : D = ⋃ n : ℕ, Dn n := Set.ext fun d ↦
      ⟨fun hd ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (hμ.2.1 d fun hb ↦ hD.1 (hb ▸ hd))
        Set.mem_iUnion.mpr ⟨n, hd, hn.le⟩,
       fun hd ↦ by rcases Set.mem_iUnion.mp hd with ⟨_, hdD, _⟩; exact hdD⟩
    rw [hcover]; refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
    by_contra hinf
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (μ ⊤ * ((n : ℝ) + 1))
    obtain ⟨F, hFD, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hN_le : (N : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ ⊤ := by
      have hsum : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ x ∈ F, μ x := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun x hx ↦ (hFD hx).2
      have hdisjF : (F : Set B).PairwiseDisjoint id :=
        fun x hx y hy hxy ↦ hD.2 (hFD hx).1 (hFD hy).1 hxy
      exact (hFcard ▸ hsum).trans
        ((hdisjF.map_finset_sup μ hμ.1 fun _ _ h ↦ hμ.2.2 _ _ h).symm.trans_le
          (measure_mono_of_finitelyAdditive hμ le_top))
    exact (not_le_of_gt hN_gt) <| by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (N : ℝ) = (N : ℝ) * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by field_simp
        _ ≤ μ ⊤ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hN_le hpos.le

private lemma summable_of_sigmaMeasure {B : Type*} [CompleteBooleanAlgebra B]
    {μ : B → ℝ} (hμ : IsStrictlyPositiveFinitelyAdditiveMeasure B μ)
    (f : ℕ → B) (hd : Pairwise (Disjoint on f)) : Summable (fun n ↦ μ (f n)) :=
  summable_of_sum_le (c := μ ⊤) (fun n ↦ measure_nonneg_of_finitelyAdditive hμ (f n)) fun u ↦
    ((show (u : Set ℕ).PairwiseDisjoint f from fun _ _ _ _ hij ↦ hd hij).map_finset_sup μ hμ.1
      fun _ _ h ↦ hμ.2.2 _ _ h).symm.trans_le (measure_mono_of_finitelyAdditive hμ le_top)

private lemma exists_k_sdiff_lt {B : Type*} [CompleteBooleanAlgebra B] {μ : B → ℝ}
    (hμ : IsStrictlyPositiveBooleanMeasure B μ) (u : B) (a : ℕ → B) (hmono : Monotone a)
    (htop : (⨆ k : ℕ, a k) = ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, μ (uᶜ \ a k) < ε := by
  have hfa : IsStrictlyPositiveFinitelyAdditiveMeasure B μ := ⟨hμ.1, hμ.2.1, hμ.2.2.1⟩
  let d : ℕ → B := fun k ↦ Nat.casesOn k (uᶜ ⊓ a 0) fun m ↦ uᶜ ⊓ (a (m + 1) \ a m)
  have aux : ∀ {p q : ℕ}, p < q → Disjoint (d p) (d q) := fun {p q} hlt ↦ by
    cases q with
    | zero => exact absurd hlt (Nat.not_lt_zero p)
    | succ q' =>
      refine (disjoint_sdiff_self_right.mono_right inf_le_right).mono_left ?_
      cases p with
      | zero => exact inf_le_right.trans (hmono (Nat.zero_le q'))
      | succ p' => exact (inf_le_right.trans sdiff_le).trans (hmono (Nat.lt_succ_iff.mp hlt))
  have hd_disj : Pairwise (Disjoint on d) := fun _ _ hij ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ aux h) fun h ↦ (aux h).symm
  have hd_part : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), μ (d i) = μ (uᶜ ⊓ a k) := fun k ↦ by
    induction k with
    | zero => simp [d]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show d (k + 1) = uᶜ ⊓ (a (k + 1) \ a k) from rfl,
        ← hμ.2.2.1 _ _ ((disjoint_sdiff_self_right.mono_right inf_le_right).mono_left inf_le_right),
        ← inf_sup_left, sup_sdiff_cancel_right (hmono (Nat.le_succ k))]
  have hd_sup : (⨆ i, d i) = uᶜ :=
    le_antisymm (iSup_le fun i ↦ by cases i <;> exact inf_le_left) <| by
      rw [show uᶜ = ⨆ k, uᶜ ⊓ a k by rw [← inf_iSup_eq uᶜ a, htop, inf_top_eq]]
      refine iSup_le fun k ↦ Nat.rec (le_iSup d 0) (fun m ihm ↦ ?_) k
      rw [show uᶜ ⊓ a (m + 1) = d (m + 1) ⊔ (uᶜ ⊓ a m) by
        rw [show d (m + 1) = uᶜ ⊓ (a (m + 1) \ a m) from rfl, sup_comm, ← inf_sup_left,
          sup_sdiff_cancel_right (hmono (Nat.le_succ m))]]
      exact sup_le (le_iSup d (m + 1)) ihm
  have htend : Filter.Tendsto (fun k ↦ μ uᶜ - μ (uᶜ ⊓ a k)) Filter.atTop (nhds 0) := by
    have h1 := ((summable_of_sigmaMeasure hfa d hd_disj).hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
    rw [← hμ.2.2.2 d hd_disj, hd_sup] at h1
    simp_rw [← hd_part]; simpa [sub_self] using (tendsto_const_nhds (x := μ uᶜ)).sub h1
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  have hadd_u : μ (uᶜ ⊓ a k) + μ (uᶜ \ a k) = μ uᶜ := by
    rw [← hμ.2.2.1 _ _ (by rw [sdiff_eq]; exact (disjoint_compl_right.mono_left
      inf_le_right).mono_right inf_le_right), sdiff_eq, ← inf_sup_left,
      sup_compl_eq_top, inf_top_eq]
  exact ⟨k, by linarith⟩

/-- **Maharam–Solovay Weak Distributivity Theorem**: every complete Boolean algebra admitting a
strictly positive $\sigma$-additive real-valued measure satisfies `IsBooleanCCC` and
`IsWeaklyCountablyDistributive`. -/
theorem isWeaklyCountablyDistributive_of_strictlyPositiveSigmaMeasure
    {B : Type*} [CompleteBooleanAlgebra B]
    {μ : B → ℝ} (hμ : IsStrictlyPositiveBooleanMeasure B μ) :
    IsBooleanCCC B ∧ IsWeaklyCountablyDistributive B := by
  have hfa : IsStrictlyPositiveFinitelyAdditiveMeasure B μ := ⟨hμ.1, hμ.2.1, hμ.2.2.1⟩
  refine ⟨isBooleanCCC_of_strictlyPositiveMeasure hfa, fun a hmono htop ↦ ?_⟩
  let u : B := ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)
  by_contra hu_ne_top
  let δ : ℝ := μ uᶜ
  have hδ_pos : 0 < δ := hμ.2.1 uᶜ fun hbot ↦ hu_ne_top (compl_eq_bot.mp hbot)
  choose f hf using fun n : ℕ ↦ exists_k_sdiff_lt hμ u (a n) (hmono n) (htop n)
    (show 0 < δ * (1 / 2 : ℝ) ^ (n + 2) by positivity)
  let e : ℕ → B := fun n ↦ uᶜ \ a n (f n)
  let c : ℕ → B := fun n ↦ e n \ ⨆ j : Fin n, e j.val
  have hc_disj : Pairwise (Disjoint on c) := fun _ _ hij ↦ by
    have aux : ∀ {p q : ℕ}, p < q → Disjoint (c p) (c q) := fun {p q} h ↦
      disjoint_sdiff_self_right.mono_left
        (sdiff_le.trans (le_iSup (fun k : Fin q ↦ e k.val) ⟨p, h⟩))
    exact (lt_or_gt_of_ne hij).elim (fun h ↦ aux h) fun h ↦ (aux h).symm
  have hc_sup : (⨆ n, c n) = ⨆ n, e n :=
    le_antisymm (iSup_le fun n ↦ le_iSup_of_le n sdiff_le) (iSup_le fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih => exact le_sdiff_sup.trans (sup_le (le_iSup c n)
          (iSup_le fun j ↦ ih j.val j.isLt)))
  have he_sup : (⨆ n, e n) = uᶜ := by
    calc (⨆ n, e n) = uᶜ ⊓ ⨆ n, (a n (f n))ᶜ := by simp [e, sdiff_eq, inf_iSup_eq]
      _ = uᶜ ⊓ (⨅ n, a n (f n))ᶜ := by rw [compl_iInf]
      _ = uᶜ := inf_eq_left.mpr (compl_le_compl (le_iSup (fun g : ℕ → ℕ ↦ ⨅ n, a n (g n)) f))
  have hδ_le : δ ≤ δ / 2 := calc
    δ = μ (⨆ n, c n) := by rw [hc_sup, he_sup]
    _ = ∑' n, μ (c n) := hμ.2.2.2 c hc_disj
    _ ≤ ∑' n, δ * (1 / 2 : ℝ) ^ (n + 2) := (summable_of_sigmaMeasure hfa c hc_disj).tsum_le_tsum
      (fun n ↦ (measure_mono_of_finitelyAdditive hfa sdiff_le).trans (hf n).le)
      ((summable_geometric_two.comp_injective (fun _ _ h ↦ by omega)).mul_left δ)
    _ = δ / 2 := by
      rw [show (fun n : ℕ ↦ δ * (1 / 2 : ℝ) ^ (n + 2)) = fun n ↦ (δ / 4) * ((1 / 2 : ℝ) ^ n) from
        funext fun n ↦ by ring, tsum_mul_left, tsum_geometric_two]; ring
  linarith

end SouslinTreesAndMeasures

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- `TopologicalSpace.RegularOpen ℝ` is a nontrivial, atomless, `ccc` complete Boolean algebra
that is NOT a Souslin Boolean algebra. -/
theorem regularOpen_real_witness :
    Nontrivial (TopologicalSpace.RegularOpen ℝ) ∧
    BooleanAlgebra.IsAtomless (TopologicalSpace.RegularOpen ℝ) ∧
    IsBooleanCCC (TopologicalSpace.RegularOpen ℝ) ∧
    ¬ IsSouslinBooleanAlgebra (TopologicalSpace.RegularOpen ℝ) := by
  let S : Set (TopologicalSpace.RegularOpen ℝ) :=
    {u | ∃ (q₁ q₂ : ℚ) (hq : (q₁ : ℝ) < q₂), u = TopologicalSpace.RegularOpen.Ioo hq}
  have hScnt : S.Countable := (Set.countable_range
    fun p : {p : ℚ × ℚ // (p.1 : ℝ) < p.2} ↦ TopologicalSpace.RegularOpen.Ioo p.property).mono <| by
    rintro _ ⟨q₁, q₂, hq, rfl⟩; exact ⟨⟨(q₁, q₂), hq⟩, rfl⟩
  have hSdense : ∀ u : TopologicalSpace.RegularOpen ℝ, u ≠ ⊥ → ∃ s ∈ S, s ≠ ⊥ ∧ s ≤ u :=
    fun u hu ↦ by
      obtain ⟨x, hx⟩ : (u : Set ℝ).Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦
        hu (TopologicalSpace.RegularOpen.ext (hemp.trans TopologicalSpace.RegularOpen.coe_bot.symm))
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp u.isOpen x hx
      obtain ⟨q₁, _, hq1⟩ := exists_rat_btwn (sub_lt_self x hε)
      obtain ⟨q₂, hq2, _⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
      have hq : (q₁ : ℝ) < q₂ := hq1.trans hq2
      refine ⟨TopologicalSpace.RegularOpen.Ioo hq, ⟨q₁, q₂, hq, rfl⟩, fun hbot ↦
        Set.eq_empty_iff_forall_notMem.mp ((TopologicalSpace.RegularOpen.coe_Ioo hq).symm.trans
          ((congrArg SetLike.coe hbot).trans TopologicalSpace.RegularOpen.coe_bot))
          x ⟨hq1, hq2⟩, fun y hy ↦ ?_⟩
      rw [← SetLike.mem_coe, TopologicalSpace.RegularOpen.coe_Ioo] at hy
      exact hεsub (Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
  obtain ⟨hccc, hnot_souslin⟩ :=
    isBooleanCCC_and_not_isSouslinBooleanAlgebra_of_countable_dense ⟨S, hScnt, hSdense⟩
  refine ⟨inferInstance, ⟨fun u hu ↦ ?_⟩, hccc, hnot_souslin⟩
  obtain ⟨_, ⟨q₁, q₂, hq, rfl⟩, _, hsu⟩ := hSdense u hu.ne'
  let qmid : ℚ := (q₁ + q₂) / 2
  have h1 : (q₁ : ℝ) < qmid := by exact_mod_cast left_lt_add_div_two.mpr (by exact_mod_cast hq)
  have h2 : (qmid : ℝ) < q₂ := by exact_mod_cast add_div_two_lt_right.mpr (by exact_mod_cast hq)
  refine ⟨TopologicalSpace.RegularOpen.Ioo h1, bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_,
    lt_of_lt_of_le (lt_of_le_of_ne (fun y hy ↦ ?_) fun heq ↦ ?_) hsu⟩
  · obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn h1
    exact Set.eq_empty_iff_forall_notMem.mp ((TopologicalSpace.RegularOpen.coe_Ioo h1).symm.trans
      ((congrArg SetLike.coe hbot).trans TopologicalSpace.RegularOpen.coe_bot)) m ⟨hm1, hm2⟩
  · rw [← SetLike.mem_coe, TopologicalSpace.RegularOpen.coe_Ioo] at hy ⊢
    exact ⟨hy.1, hy.2.trans h2⟩
  · have hqm : (qmid : ℝ) ∈ Set.Ioo (q₁ : ℝ) qmid := by
      rw [← TopologicalSpace.RegularOpen.coe_Ioo h1, heq, TopologicalSpace.RegularOpen.coe_Ioo]
      exact ⟨h1, h2⟩
    exact lt_irrefl _ hqm.2

/-- Canonical strictly positive $\sigma$-additive measure on `Set ℕ`. -/
noncomputable def natWeightMeasure (S : Set ℕ) : ℝ :=
  ∑' n : ℕ, S.indicator (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) n

/-- Unfolding equation for `natWeightMeasure`. -/
theorem natWeightMeasure_def (S : Set ℕ) :
    natWeightMeasure S = ∑' n : ℕ, S.indicator (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) n := by rfl

private lemma summable_natWeightTerm (S : Set ℕ) :
    Summable (fun n : ℕ ↦ S.indicator (fun k ↦ (1 / 2 : ℝ) ^ (k + 1)) n) :=
  Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
    (fun n ↦ by by_cases hn : n ∈ S <;> simp [hn])
    ((show (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n from
      funext fun n ↦ by ring) ▸ summable_geometric_two.mul_left _)

/-- `natWeightMeasure` is a strictly positive $\sigma$-additive Boolean measure on `Set ℕ`. -/
theorem natWeightMeasure_isStrictlyPositiveBooleanMeasure :
    IsStrictlyPositiveBooleanMeasure (Set ℕ) natWeightMeasure := by
  refine ⟨by simp [natWeightMeasure], fun S hSne ↦ ?_, fun A B hAB ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨n₀, hn₀⟩ := Set.ne_empty_iff_nonempty.mp hSne
    have hle := (summable_natWeightTerm S).le_tsum n₀
      (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) k)
    rw [Set.indicator_of_mem hn₀] at hle; exact lt_of_lt_of_le (by positivity) hle
  · rw [natWeightMeasure, Set.indicator_union_of_disjoint hAB]
    exact (summable_natWeightTerm A).tsum_add (summable_natWeightTerm B)
  · let G : ℕ → ℕ → ℝ := fun n k ↦ (f k).indicator (fun m ↦ (1 / 2 : ℝ) ^ (m + 1)) n
    have hrow : ∀ n : ℕ, Summable (G n) ∧
        ∑' k : ℕ, G n k = (⋃ k, f k).indicator (fun m ↦ (1 / 2 : ℝ) ^ (m + 1)) n := fun n ↦ by
      by_cases hn : ∃ k, n ∈ f k
      · obtain ⟨k₀, hk₀⟩ := hn
        have heq : G n = fun k ↦ if k = k₀ then (1 / 2 : ℝ) ^ (n + 1) else 0 := funext fun k ↦
          if hk : k = k₀ then by subst hk; simp [G, Set.indicator_of_mem hk₀]
          else by simp [G, hk,
            Set.indicator_of_notMem (fun hm ↦ (Set.disjoint_left.mp (hf hk)) hm hk₀) _]
        rw [heq, tsum_ite_eq, Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨k₀, hk₀⟩)]
        exact ⟨summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [hk], rfl⟩
      · push Not at hn
        rw [show G n = fun _ ↦ (0 : ℝ) from funext fun k ↦ Set.indicator_of_notMem (hn k) _,
          tsum_zero, Set.indicator_of_notMem (by simpa [Set.mem_iUnion] using hn)]
        exact ⟨summable_zero, rfl⟩
    have hsum_G : Summable (Function.uncurry G) := (summable_prod_of_nonneg (fun p ↦ by
      dsimp only [Function.uncurry, G]
      exact Set.indicator_nonneg (fun _ _ ↦ by positivity) p.1 :
      ∀ p : ℕ × ℕ, (0 : ℝ) ≤ Function.uncurry G p)).mpr ⟨fun n ↦ (hrow n).1, by
        simp_rw [Function.uncurry_apply_pair, (hrow _).2]; exact summable_natWeightTerm _⟩
    rw [show natWeightMeasure (⨆ k, f k) = ∑' n : ℕ, ∑' k : ℕ, G n k by
      simpa [natWeightMeasure, Set.iSup_eq_iUnion] using tsum_congr fun n ↦ (hrow n).2.symm]
    exact (hsum_G.tsum_comm' (fun n ↦ (hrow n).1) (fun k ↦ summable_natWeightTerm (f k))).symm

/-- `natWeightMeasure` is a strictly positive finitely additive Boolean measure on `Set ℕ`. -/
theorem natWeightMeasure_isStrictlyPositiveFinitelyAdditiveMeasure :
    IsStrictlyPositiveFinitelyAdditiveMeasure (Set ℕ) natWeightMeasure :=
  ⟨natWeightMeasure_isStrictlyPositiveBooleanMeasure.1,
    natWeightMeasure_isStrictlyPositiveBooleanMeasure.2.1,
    natWeightMeasure_isStrictlyPositiveBooleanMeasure.2.2.1⟩

/-- `Set ℕ` satisfies both `IsBooleanCCC` and `IsWeaklyCountablyDistributive`. -/
theorem set_nat_ccc_and_weaklyCountablyDistributive :
    IsBooleanCCC (Set ℕ) ∧ IsWeaklyCountablyDistributive (Set ℕ) :=
  isWeaklyCountablyDistributive_of_strictlyPositiveSigmaMeasure
    natWeightMeasure_isStrictlyPositiveBooleanMeasure

/-- `Set ℝ` is a complete Boolean algebra that fails `IsBooleanCCC`. -/
theorem set_real_not_ccc : ¬ IsBooleanCCC (Set ℝ) := fun hccc ↦
  have : Countable ℝ := hccc.countable_index (fun x : ℝ ↦ ({x} : Set ℝ))
    (fun x ↦ (Set.singleton_nonempty x).ne_empty) (fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
  Cardinal.not_countable_real Set.countable_univ

/-- `BooleanAlgebra.FiniteCofiniteNat` is nontrivial, infinite, and not injective. -/
theorem finiteCofiniteNat_not_isInjectiveBooleanAlgebra :
    ∃ (B : Type) (_ : BooleanAlgebra B),
      Nontrivial B ∧ Infinite B ∧ ¬ IsInjectiveBooleanAlgebra B :=
  ⟨BooleanAlgebra.FiniteCofiniteNat, inferInstance, inferInstance, inferInstance, fun hinj ↦
    BooleanAlgebra.not_isSigmaComplete_finiteCofiniteNat
      ⟨fun S _ ↦ isInjectiveBooleanAlgebra_implies_isComplete _ hinj S⟩⟩

/-- Wrapper type of finite binary sequences under prefix order, witnessing tree cone algebras. -/
@[ext]
structure BinaryBranchNode where
  /-- Binary path from the root. -/
  path : List Bool

/-- `BinaryBranchNode` is nonempty with root `[]`. -/
instance instNonemptyBinaryBranchNode : Nonempty BinaryBranchNode := ⟨⟨[]⟩⟩

/-- Prefix partial order on `BinaryBranchNode`. -/
instance instPartialOrderBinaryBranchNode : PartialOrder BinaryBranchNode where
  le a b := a.path <+: b.path
  le_refl _ := List.prefix_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 :=
    BinaryBranchNode.ext (h1.eq_of_length (Nat.le_antisymm h1.length_le h2.length_le))

/-- `BinaryBranchNode` is a tree partial order. -/
theorem isTreePartialOrder_binaryBranchNode : IsTreePartialOrder BinaryBranchNode :=
  fun _ _ ha _ hb _ ↦ List.prefix_or_prefix_of_prefix ha hb

/-- The regular open algebra of the upper-set topology on `BinaryBranchNode` is nontrivial,
atomless, and `ccc`. -/
theorem binaryBranchNode_regularOpen_witness :
    Nontrivial (TopologicalSpace.RegularOpen (Topology.WithUpperSet BinaryBranchNode)) ∧
    BooleanAlgebra.IsAtomless
      (TopologicalSpace.RegularOpen (Topology.WithUpperSet BinaryBranchNode)) ∧
    IsBooleanCCC
      (TopologicalSpace.RegularOpen (Topology.WithUpperSet BinaryBranchNode)) :=
  ⟨inferInstance,
   regularOpen_withUpperSet_isAtomless isTreePartialOrder_binaryBranchNode fun t ↦
     ⟨⟨t.path ++ [false]⟩, ⟨t.path ++ [true]⟩, ⟨[false], rfl⟩, ⟨[true], rfl⟩,
       by rintro ⟨_, hs⟩; simp at hs, by rintro ⟨_, hs⟩; simp at hs⟩,
   (regularOpen_withUpperSet_ccc_iff isTreePartialOrder_binaryBranchNode).mpr fun A _ ↦
     have : Countable BinaryBranchNode := Function.Injective.countable
       (f := BinaryBranchNode.path) fun _ _ h ↦ BinaryBranchNode.ext h
     Set.to_countable A⟩

end Witnesses
end Order.PataraiaAntimatroidSikorski
