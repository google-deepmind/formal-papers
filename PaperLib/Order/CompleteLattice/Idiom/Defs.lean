module

public import PaperLib.Order.Lattice.ModularIntervalLength
public import PaperLib.Order.ModularLattice.LinearMorphism.Continuity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Defs

import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Upper-Continuous Complete Lattices, Idioms, and Idiom Morphisms

This module develops upper-continuous complete lattices (`PaperLib.Order.IsUpperContinuous`), idioms
(`PaperLib.Idiom.IsIdiom`, also known as upper-continuous modular complete lattices or modular
preframes), their closure under products, order isomorphisms, homomorphic quotients, and order
intervals (`Set.Iic`, `Set.Ici`, `Set.Icc`), the characterization of frames among idioms by binary
lattice distributivity, concrete non-distributive submodule idiom witnesses, and idiom morphisms
and quotients (`FrameHom`, `PaperLib.Idiom.IsIdiomQuotient`).

Note that `FrameHom α β` in `Mathlib.Order.Hom.CompleteLattice` requires only
`[CompleteLattice α] [CompleteLattice β]` and bundles maps preserving finite infima (`⊤`, `⊓`) and
arbitrary suprema (`sSup`); it is therefore directly reused without duplication as the bundled
morphism type of idioms. Likewise `OrderIso.isModularLattice` and `OrderIso.isModularLattice_iff`
are reused directly from `PaperLib.Order.Lattice.ForbiddenSublattice`, and
`Set.Icc.instIsModularLattice` is reused from `PaperLib.Order.Lattice.ModularIntervalLength`.

## Main definitions

- `PaperLib.Idiom.Ici.instCompleteLattice`: complete lattice structure on upper ray intervals
  `Set.Ici a`.
- `PaperLib.Idiom.IsIdiom`, `PaperLib.Idiom.frameOfIsUpperContinuousOfDistrib`: idioms and
  promotion of distributive upper-continuous complete lattices to `Order.Frame`.
- `PaperLib.Idiom.fstFrameHom`, `PaperLib.Idiom.sndFrameHom`, `PaperLib.Idiom.IsIdiomQuotient`:
  coordinate projection morphisms and surjective idiom quotients.

## Main results

- `PaperLib.Idiom.Ici.coe_sSup`, `PaperLib.Idiom.Ici.coe_sSup_of_nonempty`,
  `PaperLib.Idiom.Ici.coe_iSup`, `PaperLib.Idiom.Ici.coe_iSup_of_nonempty`,
  `PaperLib.Idiom.Ici.coe_biSup`, `PaperLib.Idiom.Ici.coe_sInf`, `PaperLib.Idiom.Ici.coe_iInf`,
  `PaperLib.Idiom.Ici.coe_biInf`: coercion simp API on upper ray intervals `[a, ⊤]`.
- `PaperLib.Idiom.isUpperContinuous_of_inf_sSup_directed_le`,
  `PaperLib.Idiom.isUpperContinuous_iff_nonempty_directed`, `PaperLib.Idiom.inf_sSup_directed_eq`,
  `PaperLib.Idiom.sSup_inf_directed_eq`, `PaperLib.Idiom.inf_iSup_directed_eq`,
  `PaperLib.Idiom.iSup_inf_directed_eq`, `PaperLib.Idiom.disjoint_sSup_right_of_directedOn`,
  `PaperLib.Idiom.disjoint_sSup_left_of_directedOn`, `PaperLib.Idiom.inf_sSup_eq_iSup_finset_sup`,
  `PaperLib.Idiom.isUpperContinuous_iff_inf_sSup_eq_iSup_finset_sup`,
  `PaperLib.Idiom.inf_sSup_pair_eq_directedOn`, `PaperLib.Idiom.orderIso_isUpperContinuous`,
  `PaperLib.Idiom.orderIso_isUpperContinuous_iff`: upper-continuous complete lattices, directed and
  finite-join commutation laws, and order-isomorphism invariance.
- `PaperLib.Idiom.instIsUpperContinuousOfFrame`,
  `PaperLib.Idiom.isUpperContinuous_of_wellFoundedGT`, `PaperLib.Idiom.instIsUpperContinuousProd`,
  `PaperLib.Idiom.instIsUpperContinuousPi`, `PaperLib.Idiom.Iic.instIsUpperContinuous`,
  `PaperLib.Idiom.Ici.instIsUpperContinuous`, `PaperLib.Idiom.Icc.instIsUpperContinuous`:
  upper-continuity instances for algebraic lattices, frames, products, and closed/ray intervals.
- `PaperLib.Idiom.isIdiom_iff`, `PaperLib.Idiom.orderIso_isIdiom`,
  `PaperLib.Idiom.orderIso_isIdiom_iff`, `PaperLib.Idiom.instIsIdiomOfIsCompactlyGenerated`,
  `PaperLib.Idiom.instIsIdiomOfFrame`, `PaperLib.Idiom.isIdiom_of_wellFoundedGT`,
  `PaperLib.Idiom.isIdiom_submodule`, `PaperLib.Idiom.isIdiom_ideal`,
  `PaperLib.Idiom.instIsModularLatticeProd`, `PaperLib.Idiom.instIsIdiomProd`,
  `PaperLib.Idiom.instIsModularLatticePi`, `PaperLib.Idiom.instIsIdiomPi`,
  `PaperLib.Idiom.Iic.instIsIdiom`, `PaperLib.Idiom.Ici.instIsIdiom`,
  `PaperLib.Idiom.Icc.instIsIdiom`: idiom characterizations and canonical algebraic, localic,
  submodule, ideal, product, and interval instances.
- `PaperLib.Idiom.forall_inf_sSup_eq_iff_distrib`, `PaperLib.Idiom.exists_frame_iff_distrib`,
  `PaperLib.Idiom.submodule_not_distrib_prod_self`,
  `PaperLib.Idiom.not_distrib_submodule_zmod_two_prod`,
  `PaperLib.Idiom.not_exists_frame_submodule_zmod_two_prod`,
  `PaperLib.Idiom.isIdiom_and_not_distrib_submodule_zmod_two_prod`,
  `PaperLib.Idiom.exists_isIdiom_not_distrib`: characterization of frames among idioms via binary
  lattice distributivity and non-distributive submodule idiom separation witnesses.
- `PaperLib.Idiom.frameHom_isModularLattice_of_surjective`,
  `PaperLib.Idiom.frameHom_isUpperContinuous_of_surjective`,
  `PaperLib.Idiom.frameHom_isIdiom_of_surjective`, `PaperLib.Idiom.isIdiomQuotient_def`,
  `PaperLib.Idiom.isIdiomQuotient_iff`, `PaperLib.Idiom.IsIdiomQuotient.id`,
  `PaperLib.Idiom.IsIdiomQuotient.comp`, `PaperLib.Idiom.orderIso_isIdiomQuotient`,
  `PaperLib.Idiom.IsIdiomQuotient.isModularLattice`,
  `PaperLib.Idiom.IsIdiomQuotient.isUpperContinuous`, `PaperLib.Idiom.IsIdiomQuotient.isIdiom`,
  `PaperLib.Idiom.isIdiomQuotient_fst`, `PaperLib.Idiom.isIdiomQuotient_snd`: quotient
  preservation of modularity, upper continuity, and idiom structure.

## References

- H. Simmons, *The Gabriel Dimension and Cantor–Bendixson Rank of a Ring*, Bull. London Math. Soc.
  **20** (1988), 16–22, `doi:10.1112/blms/20.1.16`.
- G. Călugăreanu, *Lattice Concepts of Module Theory*, Mathematics and Its Applications, Vol. 518,
  Kluwer Academic Publishers, 2000, `doi:10.1007/978-94-015-9588-9`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN `3-540-10111-X`.
- J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel, 2012, `doi:10.1007/978-3-0348-0154-6`.
* Mauricio Medina-Bárcenas, Martha Lizbeth Shaid Sandoval-Miranda, Ángel Zaldívar-Corichi, *A
  point-free version of torsionfree classes and the Goldie torsion theory*, arXiv:2402.17084
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Idiom

/-! ### Complete lattice structure on upper ray intervals `Set.Ici` -/

namespace Ici

section CompleteLattice

variable {ι : Sort*} {α : Type*} [CompleteLattice α] {a : α}

/-- Complete lattice structure on the upper ray interval `Set.Ici a = {x : α | a ≤ x}` in a
complete lattice `α`, dual to `Set.Iic.instCompleteLattice`. -/
scoped instance instCompleteLattice : CompleteLattice (Set.Ici a) where
  sSup S := ⟨a ⊔ sSup ((↑) '' S), le_sup_left⟩
  sInf S := ⟨sInf ((↑) '' S), le_sInf <| by rintro _ ⟨b, _, rfl⟩; exact b.property⟩
  isLUB_sSup _ :=
    ⟨fun _ hb ↦ le_sup_of_le_right <| le_sSup <| Set.mem_image_of_mem Subtype.val hb,
      fun b hb ↦ sup_le b.property <| sSup_le fun _ ⟨_, hd, hd'⟩ ↦ hd' ▸ hb hd⟩
  isGLB_sInf _ := .of_image Subtype.coe_le_coe (isGLB_sInf _)
  le_top := by simp
  bot_le := by simp

/-- Coercion of `sSup S` in `Set.Ici a` to the ambient complete lattice `α`. -/
@[simp]
theorem coe_sSup (S : Set (Set.Ici a)) : (↑(sSup S) : α) = a ⊔ sSup ((↑) '' S) :=
  rfl

/-- For a nonempty subset `S` of `Set.Ici a`, the supremum in `Set.Ici a` coerces to the ambient
supremum `sSup ((↑) '' S)`. -/
theorem coe_sSup_of_nonempty {S : Set (Set.Ici a)} (hS : S.Nonempty) :
    (↑(sSup S) : α) = sSup ((↑) '' S) := by
  obtain ⟨c, hc⟩ := hS
  exact (coe_sSup S).trans (sup_eq_right.mpr (c.property.trans (le_sSup
      (Set.mem_image_of_mem _ hc))))

/-- Coercion of an indexed supremum `⨆ i, f i` in `Set.Ici a` to `α`. -/
@[simp]
theorem coe_iSup (f : ι → Set.Ici a) : (↑(⨆ i, f i) : α) = a ⊔ ⨆ i, (f i : α) := by
  rw [iSup, coe_sSup]
  congr 1
  rw [← Set.range_comp]
  rfl

/-- Over a nonempty index sort `ι`, the indexed supremum in `Set.Ici a` coerces to
`⨆ i, (f i : α)`. -/
theorem coe_iSup_of_nonempty [Nonempty ι] (f : ι → Set.Ici a) :
    (↑(⨆ i, f i) : α) = ⨆ i, (f i : α) :=
  (coe_sSup_of_nonempty (Set.range_nonempty f)).trans
    (congrArg sSup (Set.range_comp Subtype.val f).symm)

/-- Coercion of a bounded indexed supremum in `Set.Ici a` to `α`. -/
theorem coe_biSup (f : ι → Set.Ici a) (p : ι → Prop) :
    (↑(⨆ i, ⨆ (_ : p i), f i) : α) = a ⊔ ⨆ i, ⨆ (_ : p i), (f i : α) := by
  cases isEmpty_or_nonempty ι
  · simp
  · simp_rw [coe_iSup, ← sup_iSup, ← sup_assoc, sup_idem]

/-- Coercion of `sInf S` in `Set.Ici a` to the ambient complete lattice `α`. -/
@[simp]
theorem coe_sInf (S : Set (Set.Ici a)) : (↑(sInf S) : α) = sInf ((↑) '' S) :=
  rfl

/-- Coercion of an indexed infimum `⨅ i, f i` in `Set.Ici a` to `α`. -/
@[simp]
theorem coe_iInf (f : ι → Set.Ici a) : (↑(⨅ i, f i) : α) = ⨅ i, (f i : α) := by
  rw [iInf, coe_sInf]
  rw [← Set.range_comp]
  rfl

/-- Coercion of a bounded indexed infimum in `Set.Ici a` to `α`. -/
theorem coe_biInf (f : ι → Set.Ici a) (p : ι → Prop) :
    (↑(⨅ i, ⨅ (_ : p i), f i) : α) = ⨅ i, ⨅ (_ : p i), (f i : α) := by
  simp

end CompleteLattice

end Ici

open scoped Ici

/-! ### Upper-continuous complete lattices (`PaperLib.Order.IsUpperContinuous`) -/

section IsUpperContinuous

variable {ι : Sort*} {α : Type*} [CompleteLattice α]

/-- Construct `PaperLib.Order.IsUpperContinuous α` from the inequality
`a ⊓ sSup s ≤ ⨆ x ∈ s, a ⊓ x` on nonempty directed subsets `s`. -/
theorem isUpperContinuous_of_inf_sSup_directed_le
    (h : ∀ (a : α) ⦃s : Set α⦄, s.Nonempty → DirectedOn (· ≤ ·) s → a ⊓ sSup s ≤ ⨆ x ∈ s, a ⊓ x) :
    PaperLib.Order.IsUpperContinuous α where
  inf_sSup_eq_of_directedOn a _ hne hs :=
    le_antisymm (h a hne hs) iSup_inf_le_inf_sSup

/-- Equivalence between `PaperLib.Order.IsUpperContinuous α` and directed join-meet commutation
restricted to nonempty directed subsets. -/
theorem isUpperContinuous_iff_nonempty_directed :
    PaperLib.Order.IsUpperContinuous α ↔
      ∀ (a : α) ⦃s : Set α⦄, s.Nonempty → DirectedOn (· ≤ ·) s → a ⊓ sSup s = ⨆ x ∈ s, a ⊓ x :=
  ⟨fun h a _ hne hs ↦ h.inf_sSup_eq_of_directedOn a hne hs,
    fun h ↦ ⟨fun a _ hne hs ↦ h a hne hs⟩⟩

section Helpers

variable [PaperLib.Order.IsUpperContinuous α]

/-- Left binary meet commutes with the supremum of a directed subset in an upper-continuous
complete lattice. -/
theorem inf_sSup_directed_eq (a : α) {s : Set α} (hs : DirectedOn (· ≤ ·) s) :
    a ⊓ sSup s = ⨆ x ∈ s, a ⊓ x := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact PaperLib.Order.IsUpperContinuous.inf_sSup_eq_of_directedOn a hne hs

/-- Right binary meet commutes with the supremum of a directed subset in an upper-continuous
complete lattice. -/
theorem sSup_inf_directed_eq {s : Set α} (hs : DirectedOn (· ≤ ·) s) (a : α) :
    sSup s ⊓ a = ⨆ x ∈ s, x ⊓ a := by
  simp_rw [inf_comm _ a, inf_sSup_directed_eq a hs]

/-- Left binary meet commutes with the indexed supremum of a directed family in an upper-continuous
complete lattice. -/
theorem inf_iSup_directed_eq (a : α) {f : ι → α} (hf : Directed (· ≤ ·) f) :
    (a ⊓ ⨆ i, f i) = ⨆ i, a ⊓ f i := by
  rw [iSup, inf_sSup_directed_eq a hf.directedOn_range, iSup_range]

/-- Right binary meet commutes with the indexed supremum of a directed family in an upper-continuous
complete lattice. -/
theorem iSup_inf_directed_eq {f : ι → α} (hf : Directed (· ≤ ·) f) (a : α) :
    (⨆ i, f i) ⊓ a = ⨆ i, f i ⊓ a := by
  rw [iSup, sSup_inf_directed_eq hf.directedOn_range a, iSup_range]

/-- Disjointness on the right with the supremum of a directed set reduces elementwise in an
upper-continuous complete lattice. -/
theorem disjoint_sSup_right_of_directedOn {a : α} {s : Set α} (hs : DirectedOn (· ≤ ·) s) :
    Disjoint a (sSup s) ↔ ∀ ⦃x⦄, x ∈ s → Disjoint a x := by
  simp_rw [disjoint_iff, inf_sSup_directed_eq a hs, iSup_eq_bot]

/-- Disjointness on the left with the supremum of a directed set reduces elementwise in an
upper-continuous complete lattice. -/
theorem disjoint_sSup_left_of_directedOn {s : Set α} (hs : DirectedOn (· ≤ ·) s) {a : α} :
    Disjoint (sSup s) a ↔ ∀ ⦃x⦄, x ∈ s → Disjoint x a := by
  simp_rw [disjoint_iff, sSup_inf_directed_eq hs a, iSup_eq_bot]

/-- In an upper-continuous complete lattice, meeting with an arbitrary supremum `sSup s` equals the
supremum of meets over all finite subsets of `s`. -/
theorem inf_sSup_eq_iSup_finset_sup (a : α) (s : Set α) :
    a ⊓ sSup s = ⨆ (t : Finset α) (_ : (↑t : Set α) ⊆ s), a ⊓ t.sup id := by
  classical
  let g : {t : Finset α // (↑t : Set α) ⊆ s} → α := fun t ↦ t.val.sup id
  have hdir : Directed (· ≤ ·) g := fun t₁ t₂ ↦
    ⟨⟨t₁.val ∪ t₂.val, by simp [t₁.property, t₂.property]⟩, Finset.sup_mono
        Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  have hsSup : sSup s = ⨆ t, g t := le_antisymm
    (sSup_le fun x hx ↦ by
      let tx : {t : Finset α // (↑t : Set α) ⊆ s} := ⟨{x}, by simpa using hx⟩
      exact (show x = g tx by simp [g, tx]).trans_le (le_iSup g tx))
    (iSup_le fun t ↦ Finset.sup_le fun x hx ↦ le_sSup (t.property hx))
  rw [hsSup, inf_iSup_directed_eq a hdir, iSup_subtype]

end Helpers

/-- A complete lattice is upper continuous if and only if meeting with an arbitrary `sSup s` equals
the supremum of meets over finite subsets of `s`. -/
theorem isUpperContinuous_iff_inf_sSup_eq_iSup_finset_sup :
    PaperLib.Order.IsUpperContinuous α ↔
      ∀ (a : α) (s : Set α),
        a ⊓ sSup s = ⨆ (t : Finset α) (_ : (↑t : Set α) ⊆ s), a ⊓ t.sup id := by
  refine ⟨fun _ ↦ inf_sSup_eq_iSup_finset_sup,
    fun h ↦ isUpperContinuous_of_inf_sSup_directed_le fun a s hne hs ↦ ?_⟩
  rw [h a s]
  refine iSup₂_le fun t ht ↦ ?_
  obtain ⟨y, hy, hty⟩ := t.sup_le_of_le_directed s hne hs fun x hx ↦ ⟨x, ht hx, le_rfl⟩
  exact (inf_le_inf_left a hty).trans (le_iSup₂_of_le y hy le_rfl)

end IsUpperContinuous

/-- Binary meet of two directed suprema distributes over both directed index sets in an
upper-continuous complete lattice. -/
theorem inf_sSup_pair_eq_directedOn {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α]
    {s₁ s₂ : Set α} (hs₁ : DirectedOn (· ≤ ·) s₁) (hs₂ : DirectedOn (· ≤ ·) s₂) :
    sSup s₁ ⊓ sSup s₂ = ⨆ x ∈ s₁, ⨆ y ∈ s₂, x ⊓ y := by
  rw [sSup_inf_directed_eq hs₁]
  simp_rw [inf_sSup_directed_eq _ hs₂]

/-- Transfer `PaperLib.Order.IsUpperContinuous` forward along an order isomorphism `e : α ≃o β`. -/
theorem orderIso_isUpperContinuous {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    [PaperLib.Order.IsUpperContinuous α] (e : α ≃o β) : PaperLib.Order.IsUpperContinuous β where
  inf_sSup_eq_of_directedOn b {s} _ hs := by
    have hs' : DirectedOn (· ≤ ·) (e.symm '' s) := hs.mono_comp e.symm.monotone
    apply e.symm.injective
    rw [← sSup_image, map_inf, sSupHomClass.map_sSup, sSupHomClass.map_sSup,
      inf_sSup_directed_eq (e.symm b) hs', ← sSup_image, ← Set.image_comp, ← Set.image_comp]
    congr 2
    ext y
    exact (map_inf e.symm b y).symm

/-- Order isomorphisms between complete lattices preserve and reflect
`PaperLib.Order.IsUpperContinuous`. -/
theorem orderIso_isUpperContinuous_iff {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) : PaperLib.Order.IsUpperContinuous α ↔ PaperLib.Order.IsUpperContinuous β :=
  ⟨fun _ ↦ orderIso_isUpperContinuous e, fun _ ↦ orderIso_isUpperContinuous e.symm⟩

/-- Every frame (`Order.Frame`) is an upper-continuous complete lattice. -/
instance (priority := 100) instIsUpperContinuousOfFrame {α : Type*} [Order.Frame α] :
    PaperLib.Order.IsUpperContinuous α where
  inf_sSup_eq_of_directedOn _ _ _ _ := inf_sSup_eq

/-- Every complete lattice satisfying the ascending chain condition (`WellFoundedGT`) is upper
continuous. -/
theorem isUpperContinuous_of_wellFoundedGT (α : Type*) [CompleteLattice α] [WellFoundedGT α] :
    PaperLib.Order.IsUpperContinuous α :=
  let _ : IsCompactlyGenerated α := IsCompactlyGenerated.of_wellFoundedGT
  inferInstance

/-- Binary product of upper-continuous complete lattices is upper continuous. -/
instance instIsUpperContinuousProd {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    [PaperLib.Order.IsUpperContinuous α] [PaperLib.Order.IsUpperContinuous β] :
    PaperLib.Order.IsUpperContinuous (α × β) where
  inf_sSup_eq_of_directedOn a {s} _ hs := by
    have hs₁ : DirectedOn (· ≤ ·) (Prod.fst '' s) := hs.mono_comp monotone_fst
    have hs₂ : DirectedOn (· ≤ ·) (Prod.snd '' s) := hs.mono_comp monotone_snd
    ext
    · rw [← sSup_image, Prod.fst_inf, Prod.fst_sSup, Prod.fst_sSup,
        inf_sSup_directed_eq a.1 hs₁, ← sSup_image, ← Set.image_comp, ← Set.image_comp]
      rfl
    · rw [← sSup_image, Prod.snd_inf, Prod.snd_sSup, Prod.snd_sSup,
        inf_sSup_directed_eq a.2 hs₂, ← sSup_image, ← Set.image_comp, ← Set.image_comp]
      rfl

/-- Dependent product of upper-continuous complete lattices is upper continuous. -/
instance instIsUpperContinuousPi {ι : Type*} {α : ι → Type*} [∀ i, CompleteLattice (α i)]
    [∀ i, PaperLib.Order.IsUpperContinuous (α i)] :
    PaperLib.Order.IsUpperContinuous (∀ i, α i) where
  inf_sSup_eq_of_directedOn a {s} _ hs := by
    funext i
    have hdir : Directed (· ≤ ·) (fun f : s ↦ (f : ∀ j, α j) i) := fun f₁ f₂ ↦ by
      obtain ⟨f₃, hf₃, h₁₃, h₂₃⟩ := hs f₁.val f₁.property f₂.val f₂.property
      exact ⟨⟨f₃, hf₃⟩, h₁₃ i, h₂₃ i⟩
    rw [Pi.inf_apply, sSup_apply, inf_iSup_directed_eq (a i) hdir, ← iSup_subtype'', iSup_apply]
    rfl

namespace Iic

/-- Every lower ray interval `Set.Iic a` in an upper-continuous complete lattice is upper
continuous. -/
instance instIsUpperContinuous {α : Type*} [CompleteLattice α] [PaperLib.Order.IsUpperContinuous α]
    {a : α} : PaperLib.Order.IsUpperContinuous (Set.Iic a) where
  inf_sSup_eq_of_directedOn x {S} _ hS := by
    have hS' : DirectedOn (· ≤ ·) ((↑) '' S : Set α) := hS.mono_comp (Subtype.val_monotone _)
    apply Subtype.ext
    rw [Set.Iic.coe_inf, Set.Iic.coe_sSup, inf_sSup_directed_eq (x : α) hS', iSup_image,
      Set.Iic.coe_biSup]
    rfl

end Iic

namespace Ici

/-- Every upper ray interval `Set.Ici a` in an upper-continuous complete lattice is upper
continuous. -/
instance instIsUpperContinuous {α : Type*} [CompleteLattice α] [PaperLib.Order.IsUpperContinuous α]
    {a : α} : PaperLib.Order.IsUpperContinuous (Set.Ici a) where
  inf_sSup_eq_of_directedOn x {S} _ hS := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS' : DirectedOn (· ≤ ·) ((↑) '' S : Set α) := hS.mono_comp (Subtype.val_monotone _)
      apply Subtype.ext
      rw [← sSup_image, Set.Ici.coe_inf, Ici.coe_sSup_of_nonempty hSne,
        Ici.coe_sSup_of_nonempty (hSne.image _), inf_sSup_directed_eq (x : α) hS',
        ← sSup_image, ← Set.image_comp, ← Set.image_comp]
      rfl

end Ici

namespace Icc

/-- Every nonempty closed interval `Set.Icc a b` (`[Fact (a ≤ b)]`) in an upper-continuous complete
lattice is upper continuous. -/
instance instIsUpperContinuous {α : Type*} [CompleteLattice α] [PaperLib.Order.IsUpperContinuous α]
    {a b : α} [Fact (a ≤ b)] : PaperLib.Order.IsUpperContinuous (Set.Icc a b) where
  inf_sSup_eq_of_directedOn x {S} _ hS := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · have hS' : DirectedOn (· ≤ ·) ((↑) '' S : Set α) := hS.mono_comp (Subtype.val_monotone _)
      apply Subtype.ext
      rw [← sSup_image, Set.Icc.coe_inf, Set.Icc.coe_sSup Fact.out hSne,
        Set.Icc.coe_sSup Fact.out (hSne.image _), inf_sSup_directed_eq (x : α) hS',
        ← sSup_image, ← Set.image_comp, ← Set.image_comp]
      rfl

end Icc

/-! ### Idioms (`PaperLib.Idiom.IsIdiom`) and canonical instances -/

/-- Binary product of modular lattices is modular. -/
scoped instance instIsModularLatticeProd {α β : Type*} [Lattice α] [Lattice β]
    [IsModularLattice α] [IsModularLattice β] : IsModularLattice (α × β) where
  sup_inf_le_assoc_of_le {_} y {_} hxz :=
    ⟨sup_inf_le_assoc_of_le y.1 hxz.1, sup_inf_le_assoc_of_le y.2 hxz.2⟩

/-- Dependent product of modular lattices is modular. -/
scoped instance instIsModularLatticePi {ι : Type*} {α : ι → Type*} [∀ i, Lattice (α i)]
    [∀ i, IsModularLattice (α i)] : IsModularLattice (∀ i, α i) where
  sup_inf_le_assoc_of_le {_} y {_} hxz i := sup_inf_le_assoc_of_le (y i) (hxz i)

/-- An idiom (also called an upper-continuous modular complete lattice or modular preframe) is a
complete lattice that is both modular (`IsModularLattice`) and upper continuous
(`PaperLib.Order.IsUpperContinuous`). -/
class IsIdiom (α : Type*) [CompleteLattice α] : Prop extends
    PaperLib.Order.IsUpperContinuous α where
  /-- Underlying modular lattice structure. -/
  toIsModularLattice : IsModularLattice α

/-- Scoped `IsModularLattice` projection from `PaperLib.Idiom.IsIdiom`. -/
scoped instance (priority := 100) instIsModularLatticeOfIsIdiom {α : Type*} [CompleteLattice α]
    [IsIdiom α] : IsModularLattice α := IsIdiom.toIsModularLattice

open scoped PaperLib.Idiom

/-- Characterization of `PaperLib.Idiom.IsIdiom α` as the conjunction of `IsModularLattice α` and
`PaperLib.Order.IsUpperContinuous α`. -/
theorem isIdiom_iff {α : Type*} [CompleteLattice α] :
    IsIdiom α ↔ IsModularLattice α ∧ PaperLib.Order.IsUpperContinuous α :=
  ⟨fun h ↦ ⟨h.toIsModularLattice, h.toIsUpperContinuous⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsUpperContinuous := h₂, toIsModularLattice := h₁ }⟩

/-- Every compactly generated modular complete lattice is an idiom. -/
instance (priority := 100) instIsIdiomOfIsCompactlyGenerated {α : Type*} [CompleteLattice α]
    [IsModularLattice α] [IsCompactlyGenerated α] : IsIdiom α where
  toIsModularLattice := inferInstance

/-- Every frame (`Order.Frame`) is an idiom. -/
instance (priority := 100) instIsIdiomOfFrame {α : Type*} [Order.Frame α] : IsIdiom α where
  toIsModularLattice := inferInstance

/-- Every modular complete lattice satisfying `WellFoundedGT` is an idiom. -/
theorem isIdiom_of_wellFoundedGT (α : Type*) [CompleteLattice α] [IsModularLattice α]
    [WellFoundedGT α] : IsIdiom α :=
  let _ : PaperLib.Order.IsUpperContinuous α := isUpperContinuous_of_wellFoundedGT α
  { toIsUpperContinuous := ‹PaperLib.Order.IsUpperContinuous α›
    toIsModularLattice := ‹IsModularLattice α› }

/-- For any ring `R` and left `R`-module `M`, the complete lattice `Submodule R M` of `R`-submodules
is an idiom. -/
theorem isIdiom_submodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    IsIdiom (Submodule R M) :=
  inferInstance

/-- For any associative unital ring `R`, the complete lattice `Ideal R` of left ideals of `R` is an
idiom. -/
theorem isIdiom_ideal (R : Type*) [Ring R] : IsIdiom (Ideal R) :=
  inferInstance

/-- Transfer `PaperLib.Idiom.IsIdiom` forward along an order isomorphism `e : α ≃o β`. -/
theorem orderIso_isIdiom {α β : Type*} [CompleteLattice α] [CompleteLattice β] [IsIdiom α]
    (e : α ≃o β) : IsIdiom β :=
  { toIsUpperContinuous := orderIso_isUpperContinuous e
    toIsModularLattice := OrderIso.isModularLattice e }

/-- Order isomorphisms between complete lattices preserve and reflect `PaperLib.Idiom.IsIdiom`. -/
theorem orderIso_isIdiom_iff {α β : Type*} [CompleteLattice α] [CompleteLattice β] (e : α ≃o β) :
    IsIdiom α ↔ IsIdiom β :=
  ⟨fun _ ↦ orderIso_isIdiom e, fun _ ↦ orderIso_isIdiom e.symm⟩

/-- Binary product of idioms is an idiom. -/
instance instIsIdiomProd {α β : Type*} [CompleteLattice α] [CompleteLattice β] [IsIdiom α]
    [IsIdiom β] : IsIdiom (α × β) where
  toIsModularLattice := inferInstance

/-- Dependent product of idioms is an idiom. -/
instance instIsIdiomPi {ι : Type*} {α : ι → Type*} [∀ i, CompleteLattice (α i)]
    [∀ i, IsIdiom (α i)] : IsIdiom (∀ i, α i) where
  toIsModularLattice := inferInstance

namespace Iic

/-- Every lower ray interval `Set.Iic a` in an idiom is an idiom. -/
instance instIsIdiom {α : Type*} [CompleteLattice α] [IsIdiom α] {a : α} :
    IsIdiom (Set.Iic a) where
  toIsModularLattice := inferInstance

end Iic

namespace Ici

/-- Every upper ray interval `Set.Ici a` in an idiom is an idiom. -/
instance instIsIdiom {α : Type*} [CompleteLattice α] [IsIdiom α] {a : α} :
    IsIdiom (Set.Ici a) where
  toIsModularLattice := inferInstance

end Ici

namespace Icc

/-- Every nonempty closed interval `Set.Icc a b` (`[Fact (a ≤ b)]`) in an idiom is an idiom. -/
instance instIsIdiom {α : Type*} [CompleteLattice α] [IsIdiom α] {a b : α} [Fact (a ≤ b)] :
    IsIdiom (Set.Icc a b) where
  toIsModularLattice := inferInstance

end Icc

/-! ### Characterization of frames among idioms and non-distributive idiom separation -/

/-- Construct an `Order.Frame` extending the ambient `CompleteLattice` on any upper-continuous
complete lattice satisfying binary meet-over-join distributivity. -/
@[expose, instance_reducible]
def frameOfIsUpperContinuousOfDistrib {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α]
    (hdistrib : ∀ x y z : α, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)) : Order.Frame α :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf a s := by
        rw [inf_sSup_eq_iSup_finset_sup]
        refine iSup₂_le fun t ht ↦ ?_
        classical
        induction t using Finset.induction with
        | empty => simp
        | insert x t' _ ih =>
          rw [Finset.coe_insert, Set.insert_subset_iff] at ht
          rw [Finset.sup_insert, id_eq]
          exact (hdistrib a x (t'.sup id)).trans
            (sup_le (le_iSup₂_of_le x ht.1 le_rfl) (ih ht.2)) }

/-- An upper-continuous complete lattice satisfies the infinite frame distributive law
`a ⊓ sSup s = ⨆ x ∈ s, a ⊓ x` for all subsets `s` if and only if binary meet distributes over
binary join. -/
theorem forall_inf_sSup_eq_iff_distrib {α : Type*} [CompleteLattice α]
    [PaperLib.Order.IsUpperContinuous α] :
    (∀ (a : α) (s : Set α), a ⊓ sSup s = ⨆ x ∈ s, a ⊓ x) ↔
      ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  refine ⟨fun hjid x y z ↦ ?_, fun hdistrib a s ↦ ?_⟩
  · have h := hjid x {y, z}
    rwa [sSup_pair, ← sSup_image, Set.image_pair, sSup_pair] at h
  · let _ : Order.Frame α := frameOfIsUpperContinuousOfDistrib fun x y z ↦ (hdistrib x y z).le
    exact inf_sSup_eq

/-- An idiom `α` admits an `Order.Frame` structure extending its complete lattice order if and only
if `α` is a distributive lattice (`∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`). -/
theorem exists_frame_iff_distrib {α : Type*} [CompleteLattice α] [IsIdiom α] :
    (∃ F : Order.Frame α, F.toCompleteLattice = ‹CompleteLattice α›) ↔
      ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rw [← forall_inf_sSup_eq_iff_distrib]
  refine ⟨?_, fun hjid ↦ ⟨Order.Frame.ofMinimalAxioms ⟨fun a s ↦ (hjid a s).le⟩, rfl⟩⟩
  rintro ⟨F, hF⟩ a s
  have h := @inf_sSup_eq α F s a
  rwa [hF] at h

/-- Over any nontrivial associative ring `R`, the submodule lattice `Submodule R (R × R)` of the
rank-two free module fails binary lattice distributivity, witnessed by the three cyclic submodules
spanned by `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
theorem submodule_not_distrib_prod_self {R : Type*} [Ring R] [Nontrivial R] :
    ¬ ∀ x y z : Submodule R (R × R), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  intro hdist
  let L₁ : Submodule R (R × R) := Submodule.span R {(1, 0)}
  let L₂ : Submodule R (R × R) := Submodule.span R {(0, 1)}
  let L₃ : Submodule R (R × R) := Submodule.span R {(1, 1)}
  have hmem_lhs : ((1 : R), (1 : R)) ∈ L₃ ⊓ (L₁ ⊔ L₂) := by
    refine ⟨Submodule.subset_span (Set.mem_singleton _), ?_⟩
    have h₁ : ((1 : R), (0 : R)) ∈ L₁ ⊔ L₂ :=
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
    have h₂ : ((0 : R), (1 : R)) ∈ L₁ ⊔ L₂ :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    simpa using add_mem h₁ h₂
  have h₃₁ : L₃ ⊓ L₁ = ⊥ := eq_bot_iff.mpr fun p ⟨hp₃, hp₁⟩ ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hp₃
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hp₁
    have hp_eq : p = 0 := by
      have hr₁ : r = p.1 := by simpa using congrArg Prod.fst hr
      have hr₂ : r = p.2 := by simpa using congrArg Prod.snd hr
      have hs₂ : (0 : R) = p.2 := by simpa using congrArg Prod.snd hs
      ext
      · exact hr₁.symm.trans (hr₂.trans hs₂.symm)
      · exact hs₂.symm
    exact hp_eq.symm ▸ zero_mem ⊥
  have h₃₂ : L₃ ⊓ L₂ = ⊥ := eq_bot_iff.mpr fun p ⟨hp₃, hp₂⟩ ↦ by
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hp₃
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hp₂
    have hp_eq : p = 0 := by
      have hr₁ : r = p.1 := by simpa using congrArg Prod.fst hr
      have hr₂ : r = p.2 := by simpa using congrArg Prod.snd hr
      have hs₁ : (0 : R) = p.1 := by simpa using congrArg Prod.fst hs
      ext
      · exact hs₁.symm
      · exact hr₂.symm.trans (hr₁.trans hs₁.symm)
    exact hp_eq.symm ▸ zero_mem ⊥
  rw [hdist L₃ L₁ L₂, h₃₁, h₃₂, bot_sup_eq, Submodule.mem_bot] at hmem_lhs
  exact one_ne_zero (congrArg Prod.fst hmem_lhs)

/-- Concrete non-distributivity witness: `Submodule (ZMod 2) (ZMod 2 × ZMod 2)` fails binary
meet-over-join distributivity. -/
theorem not_distrib_submodule_zmod_two_prod :
    ¬ ∀ x y z : Submodule (ZMod 2) (ZMod 2 × ZMod 2), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  submodule_not_distrib_prod_self

/-- Consequently, the idiom `Submodule (ZMod 2) (ZMod 2 × ZMod 2)` admits no `Order.Frame`
structure extending its submodule complete lattice. -/
theorem not_exists_frame_submodule_zmod_two_prod :
    ¬ ∃ F : Order.Frame (Submodule (ZMod 2) (ZMod 2 × ZMod 2)),
        F.toCompleteLattice = (inferInstance : CompleteLattice _) := by
  rw [exists_frame_iff_distrib]
  exact not_distrib_submodule_zmod_two_prod

/-- Explicit separation witness on `Submodule (ZMod 2) (ZMod 2 × ZMod 2)` confirming that it is an
idiom while failing binary lattice distributivity. -/
theorem isIdiom_and_not_distrib_submodule_zmod_two_prod :
    IsIdiom (Submodule (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      ¬ ∀ x y z : Submodule (ZMod 2) (ZMod 2 × ZMod 2), x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨inferInstance, not_distrib_submodule_zmod_two_prod⟩

/-- Strict separation of idioms from frames: there exists a nontrivial complete lattice that is an
idiom (`PaperLib.Idiom.IsIdiom`) yet is not distributive. -/
theorem exists_isIdiom_not_distrib :
    ∃ (α : Type) (_ : CompleteLattice α),
      Nontrivial α ∧ IsIdiom α ∧ ¬ ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  refine ⟨Submodule (ZMod 2) (ZMod 2 × ZMod 2), inferInstance, ?_, inferInstance,
    not_distrib_submodule_zmod_two_prod⟩
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :=
    h ▸ trivial
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.fst hmem)

/-! ### Idiom morphisms (`FrameHom`) and idiom quotients (`PaperLib.Idiom.IsIdiomQuotient`) -/

section ProjectionsAndQuotients

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

variable (α β) in
/-- First coordinate projection `α × β → α` bundled as an idiom/frame morphism
`FrameHom (α × β) α`. -/
@[expose]
def fstFrameHom : FrameHom (α × β) α where
  toFun := Prod.fst
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' s := by rw [Prod.fst_sSup, sSup_image]

variable (α β) in
/-- Unfolding equation for the underlying function of `PaperLib.Idiom.fstFrameHom`. -/
theorem fstFrameHom_def : ⇑(fstFrameHom α β) = Prod.fst :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Idiom.fstFrameHom`. -/
@[simp, grind =]
lemma fstFrameHom_apply (p : α × β) : fstFrameHom α β p = p.1 :=
  rfl

/-- The first-projection morphism `PaperLib.Idiom.fstFrameHom α β` between complete lattices is
surjective. -/
theorem fstFrameHom_surjective : Function.Surjective (fstFrameHom α β) :=
  fun a ↦ ⟨(a, ⊥), rfl⟩

variable (α β) in
/-- Second coordinate projection `α × β → β` bundled as an idiom/frame morphism
`FrameHom (α × β) β`. -/
@[expose]
def sndFrameHom : FrameHom (α × β) β where
  toFun := Prod.snd
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' s := by rw [Prod.snd_sSup, sSup_image]

variable (α β) in
/-- Unfolding equation for the underlying function of `PaperLib.Idiom.sndFrameHom`. -/
theorem sndFrameHom_def : ⇑(sndFrameHom α β) = Prod.snd :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.Idiom.sndFrameHom`. -/
@[simp, grind =]
lemma sndFrameHom_apply (p : α × β) : sndFrameHom α β p = p.2 :=
  rfl

/-- The second-projection morphism `PaperLib.Idiom.sndFrameHom α β` between complete lattices is
surjective. -/
theorem sndFrameHom_surjective : Function.Surjective (sndFrameHom α β) :=
  fun b ↦ ⟨(⊥, b), rfl⟩

/-- Any surjective `FrameHom` out of a modular complete lattice transfers `IsModularLattice` to its
codomain. -/
theorem frameHom_isModularLattice_of_surjective [IsModularLattice α] {f : FrameHom α β}
    (hf : Function.Surjective f) : IsModularLattice β where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    obtain ⟨c, rfl⟩ := hf z
    have hfa : f (a ⊓ c) = f a := by rw [map_inf, inf_eq_left.mpr hxz]
    rw [← hfa, ← map_sup, ← map_inf, sup_inf_assoc_of_le b inf_le_right]
    simp only [map_sup, map_inf, le_rfl]

/-- Any surjective `FrameHom` out of an upper-continuous complete lattice transfers
`PaperLib.Order.IsUpperContinuous` to its codomain. -/
theorem frameHom_isUpperContinuous_of_surjective [PaperLib.Order.IsUpperContinuous α]
    {f : FrameHom α β} (hf : Function.Surjective f) : PaperLib.Order.IsUpperContinuous β where
  inf_sSup_eq_of_directedOn b {S} _ hS := by
    let g : β → α := fun y ↦ sSup {x : α | f x ≤ y}
    have hg_mono : Monotone g := fun _ _ hy ↦ sSup_le_sSup fun _ hx ↦ hx.trans hy
    have hfg : ∀ y : β, f (g y) = y := fun y ↦ by
      obtain ⟨x, rfl⟩ := hf y
      refine le_antisymm ?_ (OrderHomClass.mono f (le_sSup le_rfl))
      rw [map_sSup]
      exact sSup_le <| by rintro _ ⟨z, hz, rfl⟩; exact hz
    have hdir : DirectedOn (· ≤ ·) (g '' S) := hS.mono_comp hg_mono
    have hfS : sSup S = f (sSup (g '' S)) := by
      rw [map_sSup, ← Set.image_comp]
      have hcomp : f ∘ g = id := funext hfg
      rw [hcomp, Set.image_id]
    obtain ⟨a, rfl⟩ := hf b
    rw [hfS, ← map_inf, inf_sSup_directed_eq a hdir, map_iSup₂]
    simp_rw [map_inf, iSup_image, hfg]

/-- Any surjective idiom morphism `f : FrameHom α β` out of an idiom `α` makes `β` an idiom. -/
theorem frameHom_isIdiom_of_surjective [IsIdiom α] {f : FrameHom α β}
    (hf : Function.Surjective f) : IsIdiom β :=
  { toIsUpperContinuous := frameHom_isUpperContinuous_of_surjective hf
    toIsModularLattice := frameHom_isModularLattice_of_surjective hf }

end ProjectionsAndQuotients

section IsIdiomQuotient

variable {α β γ : Type*} [CompleteLattice α] [CompleteLattice β] [CompleteLattice γ]

/-- A morphism `f : FrameHom α β` between complete lattices (in particular, idioms) is an idiom
quotient if `f` is surjective (`Function.Surjective f`). -/
@[expose]
def IsIdiomQuotient (f : FrameHom α β) : Prop :=
  Function.Surjective f

/-- Unfolding equation for `PaperLib.Idiom.IsIdiomQuotient`. -/
theorem isIdiomQuotient_def (f : FrameHom α β) :
    IsIdiomQuotient f = Function.Surjective f :=
  rfl

/-- Characterization of `PaperLib.Idiom.IsIdiomQuotient f` as surjectivity of `f`. -/
@[grind =]
lemma isIdiomQuotient_iff {f : FrameHom α β} :
    IsIdiomQuotient f ↔ Function.Surjective f :=
  Iff.rfl

variable (α) in
/-- The identity morphism `FrameHom.id α` is an idiom quotient. -/
theorem IsIdiomQuotient.id :
    IsIdiomQuotient (FrameHom.id α) :=
  Function.surjective_id

/-- Idiom quotients are closed under composition of morphisms. -/
theorem IsIdiomQuotient.comp {g : FrameHom β γ} {f : FrameHom α β}
    (hg : IsIdiomQuotient g) (hf : IsIdiomQuotient f) :
    IsIdiomQuotient (g.comp f) :=
  fun c ↦ let ⟨b, hb⟩ := hg c; let ⟨a, ha⟩ := hf b; ⟨a, by simp [ha, hb]⟩

/-- The codomain of an idiom quotient out of a modular complete lattice is modular. -/
theorem IsIdiomQuotient.isModularLattice [IsModularLattice α] {f : FrameHom α β}
    (hf : IsIdiomQuotient f) : IsModularLattice β :=
  frameHom_isModularLattice_of_surjective hf

/-- The codomain of an idiom quotient out of an upper-continuous complete lattice is upper
continuous. -/
theorem IsIdiomQuotient.isUpperContinuous [PaperLib.Order.IsUpperContinuous α] {f : FrameHom α β}
    (hf : IsIdiomQuotient f) : PaperLib.Order.IsUpperContinuous β :=
  frameHom_isUpperContinuous_of_surjective hf

/-- The codomain of an idiom quotient out of an idiom is itself an idiom. -/
theorem IsIdiomQuotient.isIdiom [IsIdiom α] {f : FrameHom α β}
    (hf : IsIdiomQuotient f) : IsIdiom β :=
  frameHom_isIdiom_of_surjective hf

/-- First projection `PaperLib.Idiom.fstFrameHom α β` is an idiom quotient. -/
theorem isIdiomQuotient_fst : IsIdiomQuotient (fstFrameHom α β) :=
  fstFrameHom_surjective

/-- Second projection `PaperLib.Idiom.sndFrameHom α β` is an idiom quotient. -/
theorem isIdiomQuotient_snd : IsIdiomQuotient (sndFrameHom α β) :=
  sndFrameHom_surjective

end IsIdiomQuotient

/-- Every order isomorphism `e : α ≃o β` between complete lattices induces an idiom quotient
`e.toFrameHom : FrameHom α β`. -/
theorem orderIso_isIdiomQuotient {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) : IsIdiomQuotient e.toFrameHom :=
  e.surjective

end PaperLib.Idiom
