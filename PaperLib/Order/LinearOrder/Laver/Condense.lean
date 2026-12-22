/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Embeddability
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Quotient
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic.Push

/-!
# Generic condensation of linear orders

Given a family `Good` of subsets of a linear order `L` that contains the empty set and the
singletons and is closed under binary ordered unions and under well-ordered and reverse
well-ordered sums of nonempty blocks (a `GoodSys`), consider the condensation relation
`CRel x y`: every convex subset of the interval between `x` and `y` is good. It is an
equivalence relation with convex classes, the quotient `Classes` is densely ordered, and it
embeds into `L`; moreover every convex set all of whose points are pairwise related is good.

This is the condensation argument used in Laver's proof of Fraïssé's conjecture, both for
Hausdorff's theorem on scattered orders and for the decomposition of σ-scattered orders.

PaperLib has specific condensations elsewhere: `PaperLib.Order.ScatteredCondensation`,
`PaperLib.Order.VeryDiscreteCondensation` and the Hausdorff `VD` condensation
`PaperLib.Order.LinearOrder.HausdorffScatteredHierarchy.vdCondensation`. The construction here
is parametrized by an arbitrary family `Good` satisfying the closure axioms `GoodSys`, which
Laver's decomposition step (`PaperLib.Order.LinearOrder.Laver.Decomp`) needs for a family of
labelled orders that is not one of those specific cases. It is proof infrastructure for that
development.

## Main declarations

- `PaperLib.Order.Laver.GoodSys`, `PaperLib.Order.Laver.CRel`, `PaperLib.Order.Laver.Classes`:
  closure axioms, the condensation relation and its quotient.
- `PaperLib.Order.Laver.good_of_crel`: a convex set of pairwise related points is good.
- `PaperLib.Order.Laver.classes_denselyOrdered`: the quotient is densely ordered.
- `PaperLib.Order.Laver.emb_classes`: the quotient embeds into `L`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982.
-/

public section

universe u v w

namespace PaperLib.Order.Laver



section

variable {L : Type u} [LinearOrder L] (Good : Set L → Prop)

/-- Closure properties of a family of good subsets. -/
structure GoodSys : Prop where
  empty : Good ∅
  single : ∀ x, Good {x}
  union : ∀ K₁ K₂, Good K₁ → Good K₂ → (∀ x ∈ K₁, ∀ y ∈ K₂, x < y) → Good (K₁ ∪ K₂)
  wsum : ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (P : W → Set L),
    (∀ w, (P w).Nonempty) → (∀ w, Good (P w)) →
    (∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) → Good (⋃ w, P w)
  rsum : ∀ (W : Type u) [LinearOrder W] [WellFoundedGT W] (P : W → Set L),
    (∀ w, (P w).Nonempty) → (∀ w, Good (P w)) →
    (∀ w w', w < w' → ∀ x ∈ P w, ∀ y ∈ P w', x < y) → Good (⋃ w, P w)

/-- The condensation relation: every convex subset of `[x, y]` is good. -/
@[expose] def CRel (x y : L) : Prop := ∀ K ⊆ Set.uIcc x y, K.OrdConnected → Good K

/-- `CRel` passes from a pair of points to any pair inside the interval they span. -/
theorem crel_mono {x y a b : L} (h : CRel Good x y) (ha : a ∈ Set.uIcc x y)
    (hb : b ∈ Set.uIcc x y) : CRel Good a b :=
  fun K hK hc ↦ h K (hK.trans (Set.uIcc_subset_uIcc ha hb)) hc

/-- For a `GoodSys`, the condensation relation is an equivalence relation. -/
theorem crel_equivalence (hG : GoodSys Good) : Equivalence (CRel Good) := by
  refine ⟨fun x K hK _ ↦ ?_, fun h K hK hc ↦ h K (by rwa [Set.uIcc_comm]) hc, ?_⟩
  · rw [Set.uIcc_self] at hK
    rcases Set.subset_singleton_iff_eq.1 hK with h | h
    · rw [h]; exact hG.empty
    · rw [h]; exact hG.single x
  · intro x y z hxy hyz K hK hc
    have hsplit : K = (K ∩ Set.Iio y) ∪ (K ∩ Set.Ici y) := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici]
      constructor
      · intro hw; rcases lt_or_ge w y with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hyz' : CRel Good z y := fun K hK hc ↦ hyz K (by rwa [Set.uIcc_comm]) hc
    rw [hsplit]
    refine hG.union _ _ ?_ ?_ ?_
    · have hc' : (K ∩ Set.Iio y).OrdConnected := hc.inter Set.ordConnected_Iio
      rcases le_total x z with hxz | hxz
      · refine hxy _ (fun w hw ↦ ?_) hc'
        have := hK hw.1
        rw [Set.uIcc_of_le hxz] at this
        exact Set.mem_uIcc.2 (Or.inl ⟨this.1, le_of_lt hw.2⟩)
      · refine hyz' _ (fun w hw ↦ ?_) hc'
        have := hK hw.1
        rw [Set.uIcc_of_ge hxz] at this
        exact Set.mem_uIcc.2 (Or.inl ⟨this.1, le_of_lt hw.2⟩)
    · have hc' : (K ∩ Set.Ici y).OrdConnected := hc.inter Set.ordConnected_Ici
      rcases le_total x z with hxz | hxz
      · refine hyz _ (fun w hw ↦ ?_) hc'
        have := hK hw.1
        rw [Set.uIcc_of_le hxz] at this
        exact Set.mem_uIcc.2 (Or.inl ⟨hw.2, this.2⟩)
      · refine hxy _ (fun w hw ↦ ?_) hc'
        have := hK hw.1
        rw [Set.uIcc_of_ge hxz] at this
        exact Set.mem_uIcc.2 (Or.inr ⟨hw.2, this.2⟩)
    · intro a ha b hb
      exact lt_of_lt_of_le ha.2 hb.2

/-- The condensation setoid. -/
@[expose] def crelSetoid (hG : GoodSys Good) : Setoid L := ⟨CRel Good, crel_equivalence Good hG⟩

/-- The condensation classes. -/
@[expose] def Classes (hG : GoodSys Good) : Type u := Quotient (crelSetoid Good hG)

/-- The order on classes, transported along the section `Quotient.out` (classes are convex,
so this agrees with the order of representatives, `mk_le_mk`). -/
noncomputable instance instLinearOrderClasses (hG : GoodSys Good) :
    LinearOrder (Classes Good hG) :=
  LinearOrder.lift' (fun c : Quotient (crelSetoid Good hG) ↦ Quotient.out c)
    Quotient.out_injective

/-- The order on condensation classes compares chosen representatives. -/
theorem Classes.lt_iff_out {hG : GoodSys Good} {c d : Classes Good hG} :
    c < d ↔ (Quotient.out c : L) < Quotient.out d := Iff.rfl

/-- The (non-strict) order on condensation classes compares chosen representatives. -/
theorem Classes.le_iff_out {hG : GoodSys Good} {c d : Classes Good hG} :
    c ≤ d ↔ (Quotient.out c : L) ≤ Quotient.out d := Iff.rfl

/-- Two points have the same condensation class iff they are `CRel`-related. -/
theorem mk_eq_mk_iff {hG : GoodSys Good} {x y : L} :
    Quotient.mk (crelSetoid Good hG) x = Quotient.mk (crelSetoid Good hG) y ↔ CRel Good x y :=
  Quotient.eq (r := crelSetoid Good hG)

/-- Monotonicity of `Quotient.mk` for the transported order on `Classes` (stated via `out`). -/
theorem Classes.out_mk_le_out_mk {hG : GoodSys Good} {x y : L} (h : x ≤ y) :
    (Quotient.out (Quotient.mk (crelSetoid Good hG) x) : L) ≤
      Quotient.out (Quotient.mk (crelSetoid Good hG) y) := by
  set a : L := Quotient.out (Quotient.mk (crelSetoid Good hG) x) with ha_def
  set b : L := Quotient.out (Quotient.mk (crelSetoid Good hG) y) with hb_def
  have hax : CRel Good a x := (mk_eq_mk_iff Good).1 (Quotient.out_eq _)
  have hby : CRel Good b y := (mk_eq_mk_iff Good).1 (Quotient.out_eq _)
  by_contra hlt
  push Not at hlt
  have heq := crel_equivalence Good hG
  have hxy : CRel Good x y := by
    rcases le_or_gt x b with hxb | hbx
    · have hxb' : CRel Good x b :=
        crel_mono Good hax Set.right_mem_uIcc (Set.mem_uIcc.2 (Or.inr ⟨hxb, hlt.le⟩))
      exact heq.trans hxb' hby
    · have hbx' : CRel Good b x :=
        crel_mono Good hby Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hbx.le, h⟩))
      exact heq.trans (heq.symm hbx') hby
  have : Quotient.mk (crelSetoid Good hG) x = Quotient.mk (crelSetoid Good hG) y :=
    (mk_eq_mk_iff Good).2 hxy
  rw [ha_def, hb_def, this] at hlt
  exact lt_irrefl _ hlt

/-- The condensation classes are convex. -/
theorem crel_classes_ordConnected (hG : GoodSys Good) (c : Quotient (crelSetoid Good hG)) :
    (Quotient.mk (crelSetoid Good hG) ⁻¹' {c}).OrdConnected := by
  induction c using Quotient.inductionOn with | h c
  have heq := crel_equivalence Good hG
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mk_eq_mk_iff] at ha hb ⊢
  have hab : CRel Good a b := heq.trans ha (heq.symm hb)
  have haz : CRel Good a z :=
    crel_mono Good hab Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hz.1, hz.2⟩))
  exact heq.trans (heq.symm haz) ha

/-- The quotient map to the condensation classes is monotone. -/
theorem mk_le_mk {hG : GoodSys Good} {x y : L} (h : x ≤ y) :
    (⟦x⟧ : Classes Good hG) ≤ ⟦y⟧ :=
  Quotient.mk_monotone h

/-- Strict comparison of condensation classes of two points. -/
theorem mk_lt_mk_iff {hG : GoodSys Good} {x y : L} :
    (⟦x⟧ : Classes Good hG) < ⟦y⟧ ↔ x < y ∧ ¬ CRel Good x y := by
  have := crel_classes_ordConnected Good hG
  exact Quotient.mk_lt_mk

/-- Every linear order has a cofinal well-ordered subset (a copy of
`exists_wellOrdered_cofinal`, keeping this module independent of the ordinal machinery). -/
private theorem exists_wellOrdered_cofinal' (M : Type*) [LinearOrder M] :
    ∃ C : Set M, IsCofinal C ∧ WellFoundedLT C := by
  let r := WellOrderingRel (α := M)
  refine ⟨{x | ∀ y, r y x → y < x}, ?_, ?_⟩
  · intro x
    have hne : {y : M | x ≤ y}.Nonempty := ⟨x, le_rfl⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (WellOrderingRel.isWellOrder (α := M)).wf _ hne
    refine ⟨m, fun y hy ↦ ?_, hm⟩
    have : y ∉ {y : M | x ≤ y} := fun h ↦ hmin y h hy
    simp only [Set.mem_ofPred_eq, not_le] at this
    exact this.trans_le hm
  · refine (Subrelation.wf ?_ (InvImage.wf (fun c : {x | ∀ y, r y x → y < x} ↦ c.val)
      (WellOrderingRel.isWellOrder (α := M)).wf))
    intro a b hab
    rcases trichotomous_of r a.val b.val with h | h | h
    · exact h
    · exact absurd (Subtype.ext h ▸ hab) (lt_irrefl _)
    · exact absurd hab (not_lt.2 (a.property b.val h).le)

/-- Upper half of `good_of_crel`: a convex set lying above `x`, all of whose points are
`CRel`-related to `x`, is good (a well-ordered sum along a cofinal well-ordered subset). -/
private theorem good_up (hG : GoodSys Good) (K : Set L) (hK : K.OrdConnected) (x : L)
    (h : ∀ y ∈ K, x ≤ y ∧ CRel Good x y) : Good K := by
  obtain ⟨C, hC, hwf⟩ := exists_wellOrdered_cofinal' K
  let P : C → Set L := fun c ↦
    {y | y ∈ K ∧ y ≤ (c.val : L) ∧ ∀ c' ∈ C, c' < c.val → (c'.val : L) < y}
  have hU : (⋃ c, P c) = K := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩; exact hc.1
    · intro hy
      have hne : {c : C | (⟨y, hy⟩ : K) ≤ c.val}.Nonempty := by
        obtain ⟨b, hb, hyb⟩ := hC ⟨y, hy⟩
        exact ⟨⟨b, hb⟩, hyb⟩
      obtain ⟨m, hm, hmin⟩ := WellFounded.has_min wellFounded_lt _ hne
      refine ⟨m, hy, hm, fun c' hc' hlt ↦ ?_⟩
      by_contra hcy
      push Not at hcy
      exact hmin ⟨c', hc'⟩ (show (⟨y, hy⟩ : K) ≤ c' from hcy) hlt
  rw [← hU]
  refine hG.wsum C P (fun c ↦ ⟨c.val.val, c.val.property, le_rfl,
    fun c' _ hlt ↦ hlt⟩) (fun c ↦ ?_) ?_
  · refine (h c.val.val c.val.property).2 _ (fun y hy ↦ Set.mem_uIcc.2 (Or.inl ⟨(h y hy.1).1,
    hy.2.1⟩)) ?_
    refine ⟨fun a ha b hb z hz ↦ ⟨hK.out ha.1 hb.1 hz, hz.2.trans hb.2.1,
      fun c' hc' hlt ↦ (ha.2.2 c' hc' hlt).trans_le hz.1⟩⟩
  · intro c d hcd y hy z hz
    exact lt_of_le_of_lt hy.2.1 (hz.2.2 c.val c.property hcd)

omit [LinearOrder L] in
private theorem GoodSys.dual [LinearOrder L] (hG : GoodSys Good) :
    GoodSys (fun S : Set Lᵒᵈ ↦ Good (OrderDual.toDual ⁻¹' S)) where
  empty := hG.empty
  single x := hG.single (OrderDual.ofDual x)
  union K₁ K₂ h₁ h₂ hlt := by
    rw [Set.preimage_union, Set.union_comm]
    exact hG.union _ _ h₂ h₁ (fun a ha b hb ↦ hlt _ hb _ ha)
  wsum W _ _ P hne hgood hlt := by
    rw [Set.preimage_iUnion]
    exact hG.rsum Wᵒᵈ (fun w ↦ OrderDual.toDual ⁻¹' P (OrderDual.ofDual w)) (fun w ↦ hne _)
      (fun w ↦ hgood _) (fun w w' hww' a ha b hb ↦ hlt _ _ hww' _ hb _ ha)
  rsum W _ _ P hne hgood hlt := by
    rw [Set.preimage_iUnion]
    exact hG.wsum Wᵒᵈ (fun w ↦ OrderDual.toDual ⁻¹' P (OrderDual.ofDual w)) (fun w ↦ hne _)
      (fun w ↦ hgood _) (fun w w' hww' a ha b hb ↦ hlt _ _ hww' _ hb _ ha)

private theorem crel_dual {x y : L} (h : CRel Good x y) :
    CRel (fun S : Set Lᵒᵈ ↦ Good (OrderDual.toDual ⁻¹' S)) (OrderDual.toDual x)
      (OrderDual.toDual y) := by
  intro K hK hc
  refine h _ (fun z hz ↦ ?_) ⟨fun a ha b hb z hz ↦ hc.out hb ha ⟨hz.2, hz.1⟩⟩
  have := hK hz
  rw [Set.uIcc_toDual] at this
  exact this

private theorem good_down (hG : GoodSys Good) (K : Set L) (hK : K.OrdConnected) (x : L)
    (h : ∀ y ∈ K, y ≤ x ∧ CRel Good x y) : Good K :=
  good_up (fun S : Set Lᵒᵈ ↦ Good (OrderDual.toDual ⁻¹' S)) (GoodSys.dual Good hG)
    (OrderDual.ofDual ⁻¹' K) ⟨fun _ ha _ hb _ hz ↦ hK.out hb ha ⟨hz.2, hz.1⟩⟩
    (OrderDual.toDual x) (fun _ hy ↦ ⟨(h _ hy).1, crel_dual Good (h _ hy).2⟩)

/-- A convex set all of whose points are pairwise `CRel`-related is good. -/
theorem good_of_crel (hG : GoodSys Good) (K : Set L) (hK : K.OrdConnected)
    (h : ∀ x ∈ K, ∀ y ∈ K, CRel Good x y) : Good K := by
  rcases K.eq_empty_or_nonempty with hK0 | ⟨x, hx⟩
  · rw [hK0]; exact hG.empty
  have hsplit : K = (K ∩ Set.Iic x) ∪ (K ∩ Set.Ioi x) := by
    ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro hw; rcases le_or_gt w x with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  rw [hsplit]
  refine hG.union _ _ ?_ ?_ (fun a ha b hb ↦ lt_of_le_of_lt ha.2 hb.2)
  · exact good_down Good hG _ (hK.inter Set.ordConnected_Iic) x
      (fun y hy ↦ ⟨hy.2, h x hx y hy.1⟩)
  · exact good_up Good hG _ (hK.inter Set.ordConnected_Ioi) x
      (fun y hy ↦ ⟨le_of_lt hy.2, h x hx y hy.1⟩)

/-- The order of condensation classes is dense. -/
theorem classes_denselyOrdered (hG : GoodSys Good) : DenselyOrdered (Classes Good hG) := by
  refine ⟨fun c d hcd ↦ ?_⟩
  by_contra hno
  push Not at hno
  have heq := crel_equivalence Good hG
  set a : L := Quotient.out c with ha_def
  set b : L := Quotient.out d with hb_def
  have hca : Quotient.mk (crelSetoid Good hG) a = c := Quotient.out_eq c
  have hdb : Quotient.mk (crelSetoid Good hG) b = d := Quotient.out_eq d
  have hab : a < b := (Classes.lt_iff_out Good).1 hcd
  have hnab : ¬ CRel Good a b := fun h' ↦ by
    have : c = d := by rw [← hca, ← hdb]; exact (mk_eq_mk_iff Good).2 h'
    exact hcd.ne this
  -- every point of `[a, b]` lies in the class of `a` or in that of `b`
  have hcls : ∀ z, a ≤ z → z ≤ b → CRel Good a z ∨ CRel Good z b := by
    intro z haz hzb
    obtain ⟨e, he⟩ : ∃ e : Classes Good hG, Quotient.mk (crelSetoid Good hG) z = e := ⟨_, rfl⟩
    have h1 : c ≤ e := by
      rw [Classes.le_iff_out, ← hca, ← he]; exact Classes.out_mk_le_out_mk Good haz
    have h2 : e ≤ d := by
      rw [Classes.le_iff_out, ← hdb, ← he]; exact Classes.out_mk_le_out_mk Good hzb
    rcases h1.eq_or_lt with h1 | h1
    · left; rw [← hca, ← he] at h1; exact (mk_eq_mk_iff Good).1 h1
    rcases h2.eq_or_lt with h2 | h2
    · right; rw [← hdb, ← he] at h2; exact (mk_eq_mk_iff Good).1 h2
    exact absurd h2 (not_lt.2 (hno _ h1))
  apply hnab
  intro K hK hc
  rw [Set.uIcc_of_le hab.le] at hK
  have hsplit : K = {z | z ∈ K ∧ CRel Good a z} ∪ {z | z ∈ K ∧ ¬ CRel Good a z} := by
    ext w; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  rw [hsplit]
  refine hG.union _ _ ?_ ?_ ?_
  · refine good_of_crel Good hG _ ⟨fun u hu v hv z hz ↦ ⟨hc.out hu.1 hv.1 hz, ?_⟩⟩ ?_
    · exact heq.trans hu.2 (crel_mono Good (heq.trans (heq.symm hu.2) hv.2) Set.left_mem_uIcc
        (Set.mem_uIcc.2 (Or.inl hz)))
    · intro u hu v hv; exact heq.trans (heq.symm hu.2) hv.2
  · have hb' : ∀ z ∈ {z | z ∈ K ∧ ¬ CRel Good a z}, CRel Good z b := fun z hz ↦
      (hcls z (hK hz.1).1 (hK hz.1).2).resolve_left hz.2
    refine good_of_crel Good hG _ ⟨fun u hu v hv z hz ↦ ⟨hc.out hu.1 hv.1 hz, fun haz ↦ ?_⟩⟩ ?_
    · have hzb : CRel Good z b :=
        crel_mono Good (hb' u hu) (Set.mem_uIcc.2 (Or.inl ⟨hz.1, hz.2.trans (hK hv.1).2⟩))
          Set.right_mem_uIcc
      exact hnab (heq.trans haz hzb)
    · intro u hu v hv; exact heq.trans (hb' u hu) (heq.symm (hb' v hv))
  · intro u hu v hv
    by_contra hvu
    push Not at hvu
    exact hv.2 (crel_mono Good hu.2 Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨(hK hv.1).1, hvu⟩)))

/-- The order of condensation classes is dense. -/
instance instDenselyOrderedClasses (hG : GoodSys Good) : DenselyOrdered (Classes Good hG) :=
  classes_denselyOrdered Good hG

/-- `Classes` embeds into `L` via `Quotient.out`. -/
theorem emb_classes (hG : GoodSys Good) : Emb (Classes Good hG) L :=
  ⟨OrderEmbedding.ofStrictMono (fun c : Classes Good hG ↦ (Quotient.out c : L))
    (fun _ _ h ↦ (Classes.lt_iff_out Good).1 h)⟩

/-- If there is at most one condensation class, then the whole order is good. -/
theorem good_univ_of_subsingleton (hG : GoodSys Good) (h : Subsingleton (Classes Good hG)) :
    Good Set.univ :=
  good_of_crel Good hG _ Set.ordConnected_univ (fun x _ y _ ↦
    (mk_eq_mk_iff Good).1 (h.elim (Quotient.mk (crelSetoid Good hG) x) (Quotient.mk _ y)))

end

end PaperLib.Order.Laver
