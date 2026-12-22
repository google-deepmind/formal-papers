module

public import PaperLib.Order.Lattice.ZeroOneCongruence
public import PaperLib.Order.Lattice.SemimodularLattice.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.CompactlyGenerated.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Atomistic Modular Lattices, Wille's Theorem, and Synthetic Projective Geometry

Develops atomistic modular lattices (`Order.completeLatticeOfWellFounded`, Wille's theorems and
interval variants), synthetic projective geometries (`Order.ProjectiveGeometry`, `Subspace`,
`ofLattice`, Birkhoff's `subspaceOrderIso`), irreducibility vs lattice simplicity (`IsIrreducible`,
`collinearRel`, `component`, `subspaceProdOrderIso`, `isSimpleLattice_subspace_iff`,
`isIrreducible_ofLattice`), hypercube rank bounds and projective frames
(`exists_frame_of_irreducible`), and concrete witnesses (`Submodule (ZMod 2) (Fin 3 → ZMod 2)`,
`Fin 2 → Bool`, `Fin 3`).

## References

* Christian Herrmann, Dale R. Worley, *S-Glued sums of lattices*, arXiv:2409.10738 (2024)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Order

/-! ### 1. Complete-Lattice Lift for DCC + ACC Lattices and Wille's Theorem -/

/-- Construct a `CompleteLattice L` on a bounded lattice with `WellFoundedLT L` and
`WellFoundedGT L`, preserving `‹Lattice L›` and `‹BoundedOrder L›` definitionally. Never an
`instance`. -/
@[expose, instance_reducible]
noncomputable def completeLatticeOfWellFounded (L : Type*) [Lattice L] [BoundedOrder L]
    [WellFoundedLT L] [WellFoundedGT L] : CompleteLattice L where
  __ := ‹Lattice L›
  __ := ‹BoundedOrder L›
  sSup S := Classical.choose (wellFounded_gt.has_min
    {x : L | ∃ t : Finset L, ↑t ⊆ S ∧ t.sup id = x} ⟨⊥, ∅, by simp⟩)
  sInf S := Classical.choose (wellFounded_lt.has_min
    {x : L | ∃ t : Finset L, ↑t ⊆ S ∧ t.inf id = x} ⟨⊤, ∅, by simp⟩)
  isLUB_sSup S := by classical
    obtain ⟨⟨t, htS, hteq⟩, hm⟩ := Classical.choose_spec (wellFounded_gt.has_min
      {x : L | ∃ t : Finset L, ↑t ⊆ S ∧ t.sup id = x} ⟨⊥, ∅, by simp⟩)
    refine ⟨fun y hy ↦ ?_, fun _ hu ↦ hteq ▸ Finset.sup_le fun _ hx ↦ hu (htS hx)⟩
    have heq := (eq_of_le_of_not_lt (Finset.sup_mono (t.subset_insert y))
      (hteq.symm ▸ hm _ ⟨insert y t, by simp [Set.insert_subset_iff, hy, htS], rfl⟩)).symm
    rw [Finset.sup_insert, id_eq] at heq; exact le_sup_left.trans (heq.le.trans hteq.le)
  isGLB_sInf S := by classical
    obtain ⟨⟨t, htS, hteq⟩, hm⟩ := Classical.choose_spec (wellFounded_lt.has_min
      {x : L | ∃ t : Finset L, ↑t ⊆ S ∧ t.inf id = x} ⟨⊤, ∅, by simp⟩)
    refine ⟨fun y hy ↦ ?_, fun _ hl ↦ hteq ▸ Finset.le_inf fun _ hx ↦ hl (htS hx)⟩
    have heq := eq_of_le_of_not_lt (Finset.inf_mono (t.subset_insert y))
      (hteq.symm ▸ hm _ ⟨insert y t, by simp [Set.insert_subset_iff, hy, htS], rfl⟩)
    rw [Finset.inf_insert, id_eq] at heq; exact (hteq.symm.le.trans heq.ge).trans inf_le_left

/-- `Order.completeLatticeOfWellFounded` preserves `‹Lattice L›` definitionally. -/
lemma completeLatticeOfWellFounded_toLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [WellFoundedLT L] [WellFoundedGT L] :
    (completeLatticeOfWellFounded L).toLattice = ‹Lattice L› := rfl

/-- `Order.completeLatticeOfWellFounded` preserves `‹BoundedOrder L›` definitionally. -/
lemma completeLatticeOfWellFounded_toBoundedOrder {L : Type*} [Lattice L] [BoundedOrder L]
    [WellFoundedLT L] [WellFoundedGT L] :
    (completeLatticeOfWellFounded L).toBoundedOrder = ‹BoundedOrder L› := rfl

/-- Every finite-dimensional preorder satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_of_finiteDimensionalOrder {L : Type*} [Preorder L]
    [FiniteDimensionalOrder L] : WellFoundedLT L :=
  let R : SetRel L L := {(x, y) : L × L | x < y}; SetRel.IsWellFounded.of_finiteDimensional R

/-- Every finite-dimensional preorder satisfies `WellFoundedGT`. -/
theorem wellFoundedGT_of_finiteDimensionalOrder {L : Type*} [Preorder L]
    [FiniteDimensionalOrder L] : WellFoundedGT L :=
  let R : SetRel L L := {(x, y) : L × L | x < y}; SetRel.IsWellFounded.of_finiteDimensional R.inv

/-- A modular atomistic bounded lattice with `WellFoundedLT`/`WellFoundedGT` is coatomistic. -/
theorem IsAtomistic.isCoatomistic_of_isModularLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [WellFoundedLT L] [WellFoundedGT L] [IsAtomistic L] :
    IsCoatomistic L :=
  let _ := completeLatticeOfWellFounded L; let _ : IsCompactlyGenerated L := .of_wellFoundedGT
  let _ : ComplementedLattice L := complementedLattice_of_isAtomistic
  let _ : IsCompactlyGenerated Lᵒᵈ := .of_wellFoundedGT
  let _ : IsAtomistic Lᵒᵈ := isAtomistic_of_complementedLattice
  isAtomistic_dual_iff_isCoatomistic.mp inferInstance

/-- A modular coatomistic bounded lattice with `WellFoundedLT`/`WellFoundedGT` is atomistic. -/
theorem IsCoatomistic.isAtomistic_of_isModularLattice {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [WellFoundedLT L] [WellFoundedGT L] [IsCoatomistic L] :
    IsAtomistic L :=
  let _ : IsAtomistic Lᵒᵈ := isAtomistic_dual_iff_isCoatomistic.mpr ‹IsCoatomistic L›
  let _ : IsCoatomistic Lᵒᵈ := IsAtomistic.isCoatomistic_of_isModularLattice
  isCoatomistic_dual_iff_isAtomistic.mp inferInstance

/-- In a bounded modular lattice with `WellFoundedLT` and `WellFoundedGT`, atomisticity is
equivalent to complementedness. -/
theorem isAtomistic_iff_complemented_of_wellFounded {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [WellFoundedLT L] [WellFoundedGT L] :
    IsAtomistic L ↔ ComplementedLattice L := by
  let _ := completeLatticeOfWellFounded L
  have : IsCompactlyGenerated L := .of_wellFoundedGT; exact complementedLattice_iff_isAtomistic.symm

/-- Wille's theorem: a bounded modular lattice with `WellFoundedLT` and `WellFoundedGT` is
atomistic iff `⊤` is the least upper bound of its atoms. -/
theorem isAtomistic_iff_isLUB_atoms_of_wellFounded {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [WellFoundedLT L] [WellFoundedGT L] :
    IsAtomistic L ↔ IsLUB {a : L | IsAtom a} ⊤ :=
  ⟨fun h ↦ @isLUB_atoms_top L _ _ h _, fun h ↦
    let _ := completeLatticeOfWellFounded L; let _ : IsCompactlyGenerated L := .of_wellFoundedGT
    let _ : ComplementedLattice L := complementedLattice_of_sSup_atoms_eq_top h.sSup_eq
    isAtomistic_of_complementedLattice⟩

/-- Dual of Wille's theorem: a bounded modular lattice with `WellFoundedLT` and `WellFoundedGT` is
coatomistic iff `⊥` is the greatest lower bound of its coatoms. -/
theorem isCoatomistic_iff_isGLB_coatoms_of_wellFounded {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [WellFoundedLT L] [WellFoundedGT L] :
    IsCoatomistic L ↔ IsGLB {c : L | IsCoatom c} ⊥ := by
  rw [← isAtomistic_dual_iff_isCoatomistic, isAtomistic_iff_isLUB_atoms_of_wellFounded]
  refine ⟨fun h ↦ ⟨fun _ hc ↦ h.1 hc, fun _ hl ↦ h.2 fun _ hx ↦ hl hx⟩,
    fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hu ↦ h.2 fun _ hc ↦ hu hc⟩⟩

/-- In a finite-dimensional bounded modular lattice, atomisticity is equivalent to
complementedness. -/
theorem isAtomistic_iff_complemented_of_finiteDimensionalOrder {L : Type*} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] [FiniteDimensionalOrder L] :
    IsAtomistic L ↔ ComplementedLattice L :=
  @isAtomistic_iff_complemented_of_wellFounded L _ _ _
    wellFoundedLT_of_finiteDimensionalOrder wellFoundedGT_of_finiteDimensionalOrder

private lemma isLUB_atoms_Icc_iff {L : Type*} [Lattice L] {a b : L} [Fact (a ≤ b)] :
    IsLUB {x : Set.Icc a b | IsAtom x} (⊤ : Set.Icc a b) ↔
      IsLUB (insert a {c : L | a ⋖ c ∧ c ≤ b}) b := by
  have hord : (Set.range (OrderEmbedding.subtype (· ∈ Set.Icc a b))).OrdConnected := by
    rw [OrderEmbedding.coe_subtype, Subtype.range_coe_subtype]; exact Set.ordConnected_Icc
  have hatom : ∀ x : Set.Icc a b, IsAtom x ↔ a ⋖ (x : L) := fun x ↦ bot_covBy_iff.symm.trans
    (hord.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Set.Icc a b))).symm
  refine ⟨fun h ↦ ⟨by rintro c (rfl | ⟨_, hcb⟩); exacts [Fact.out, hcb], fun u hu ↦ ?_⟩,
    fun h ↦ ⟨fun _ _ ↦ le_top, fun u hu ↦ h.2 <| by
      rintro c (rfl | ⟨hac, hcb⟩); exacts [u.property.1, hu ((hatom ⟨c, hac.le, hcb⟩).mpr hac)]⟩⟩
  have hle : (⊤ : Set.Icc a b) ≤ ⟨u ⊓ b, le_inf (hu (Set.mem_insert a _)) Fact.out, inf_le_right⟩ :=
    h.2 fun x hx ↦ le_inf (hu
        (Set.mem_insert_of_mem a ⟨(hatom x).mp hx, x.property.2⟩)) x.property.2
  exact (show b ≤ u ⊓ b from hle).trans inf_le_left

/-- For `[a, b]` (`a ≤ b`) in a modular lattice with `WellFoundedLT` and `WellFoundedGT`,
`Set.Icc a b` is atomistic iff `b` is the least upper bound of `{a} ∪ {c | a ⋖ c ∧ c ≤ b}`. -/
theorem isAtomistic_Icc_iff_isLUB_insert_covBy {L : Type*} [Lattice L] [IsModularLattice L]
    [WellFoundedLT L] [WellFoundedGT L] {a b : L} [Fact (a ≤ b)] :
    IsAtomistic (Set.Icc a b) ↔ IsLUB (insert a {c : L | a ⋖ c ∧ c ≤ b}) b :=
  let _ : WellFoundedLT (Set.Icc a b) := StrictMono.wellFoundedLT (Subtype.val_strictMono _)
  let _ : WellFoundedGT (Set.Icc a b) := StrictMono.wellFoundedGT (Subtype.val_strictMono _)
  (isAtomistic_iff_isLUB_atoms_of_wellFounded (L := Set.Icc a b)).trans isLUB_atoms_Icc_iff

/-- For `[a, b]` (`a < b`) in a modular lattice with `WellFoundedLT` and `WellFoundedGT`,
`Set.Icc a b` is atomistic iff `b` is the least upper bound of `{c : L | a ⋖ c ∧ c ≤ b}`. -/
theorem isAtomistic_Icc_iff_isLUB_covBy {L : Type*} [Lattice L] [IsModularLattice L]
    [WellFoundedLT L] [WellFoundedGT L] {a b : L} [Fact (a ≤ b)] (hab : a < b) :
    IsAtomistic (Set.Icc a b) ↔ IsLUB {c : L | a ⋖ c ∧ c ≤ b} b := by
  rw [isAtomistic_Icc_iff_isLUB_insert_covBy]; obtain ⟨c₀, hc₀, hc₀b⟩ := hab.exists_covby_le
  have hsub : upperBounds (insert a {c : L | a ⋖ c ∧ c ≤ b}) =
      upperBounds {c : L | a ⋖ c ∧ c ≤ b} := Set.ext fun _ ↦
    ⟨fun h _ hc ↦ h (Set.mem_insert_of_mem a hc), fun h _ hc ↦
      (Set.mem_insert_iff.mp hc).elim (fun e ↦ e ▸ hc₀.le.trans (h ⟨hc₀, hc₀b⟩)) (h ·)⟩
  simp only [IsLUB, IsLeast, hsub]

/-! ### 2. Synthetic Projective Geometry and Birkhoff's Representation Theorem -/

/-- A synthetic projective geometry on a point type `P`. -/
structure ProjectiveGeometry (P : Type u) where
  /-- The projective line spanned by `p` and `q`. -/
  line : P → P → Set P
  /-- `p` lies on `line p q`. -/
  mem_line_left : ∀ p q, p ∈ line p q
  /-- Symmetry of lines in their defining points. -/
  line_comm : ∀ p q, line p q = line q p
  /-- Degenerate line `line p p` is `{p}`. -/
  line_diag : ∀ p, line p p = {p}
  /-- Two distinct points on a line determine that line. -/
  line_eq_of_mem : ∀ {p q r}, p ≠ q → r ∈ line p q → r ≠ p → line p r = line p q
  /-- Veblen–Young join axiom. -/
  veblen_join : ∀ {a b c x r : P}, x ∈ line b c → r ∈ line a x → ∃ y ∈ line a b, r ∈ line y c

namespace ProjectiveGeometry

variable {P : Type u}

/-- Every point `q` lies on `G.line p q`. -/
theorem mem_line_right (G : ProjectiveGeometry P) (p q : P) : q ∈ G.line p q :=
  G.line_comm p q ▸ G.mem_line_left q p

/-- Membership on `G.line p p` is equality with `p`. -/
@[simp, grind =] theorem mem_line_self_iff (G : ProjectiveGeometry P) {p r : P} :
    r ∈ G.line p p ↔ r = p := by rw [G.line_diag, Set.mem_singleton_iff]

/-- Any two distinct points `r, s` on `G.line p q` (`p ≠ q`) span `G.line p q`. -/
theorem line_eq_of_mem_of_ne (G : ProjectiveGeometry P) {p q r s : P} (hpq : p ≠ q)
    (hr : r ∈ G.line p q) (hs : s ∈ G.line p q) (hrs : r ≠ s) : G.line r s = G.line p q := by
  by_cases hrp : r = p
  · subst hrp; exact G.line_eq_of_mem hpq hs hrs.symm
  · have hpr : G.line p r = G.line p q := G.line_eq_of_mem hpq hr hrp
    rw [G.line_eq_of_mem hrp (by rw [G.line_comm r p, hpr]; exact hs) hrs.symm,
      G.line_comm r p, hpr]

/-- A subspace of `G` is a subset of `P` closed under `G.line`. -/
structure Subspace {P : Type u} (G : ProjectiveGeometry P) where
  /-- The underlying set of points. -/
  carrier : Set P
  /-- Line closure: `p ∈ carrier → q ∈ carrier → G.line p q ⊆ carrier`. -/
  line_subset : ∀ ⦃p q : P⦄, p ∈ carrier → q ∈ carrier → G.line p q ⊆ carrier

namespace Subspace

variable {G : ProjectiveGeometry P}

/-- `SetLike` instance viewing a projective subspace as a set of points. -/
instance instSetLike : SetLike (Subspace G) P where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

/-- Partial order on `Subspace G` induced by inclusion of underlying point sets. -/
instance instPartialOrder : PartialOrder (Subspace G) := .ofSetLike (Subspace G)

/-- Membership in `U.carrier` agrees with `p ∈ U`. -/
@[simp] theorem mem_carrier {U : Subspace G} {p : P} : p ∈ U.carrier ↔ p ∈ U := Iff.rfl

/-- Coercion of `Subspace.mk` to `Set P`. -/
@[simp, norm_cast] theorem coe_mk (s : Set P)
    (hs : ∀ ⦃p q : P⦄, p ∈ s → q ∈ s → G.line p q ⊆ s) : ((⟨s, hs⟩ : Subspace G) : Set P) = s :=
  rfl

/-- Membership in `Subspace.mk`. -/
@[simp] theorem mem_mk (s : Set P) (hs : ∀ ⦃p q : P⦄, p ∈ s → q ∈ s → G.line p q ⊆ s) (p : P) :
    p ∈ (⟨s, hs⟩ : Subspace G) ↔ p ∈ s := Iff.rfl

/-- Extensionality for `Subspace G`. -/
@[ext] theorem ext {U V : Subspace G} (h : ∀ p, p ∈ U ↔ p ∈ V) : U = V := SetLike.ext h

/-- Order characterization `U ≤ V ↔ (U : Set P) ⊆ V`. -/
theorem le_def {U V : Subspace G} : U ≤ V ↔ (U : Set P) ⊆ V := Iff.rfl

/-- Line closure inside a subspace. -/
theorem line_mem {U : Subspace G} {p q r : P} (hp : p ∈ U) (hq : q ∈ U)
    (hr : r ∈ G.line p q) : r ∈ U := U.line_subset hp hq hr

/-- Complete lattice structure on `Subspace G`. -/
instance instCompleteLattice : CompleteLattice (Subspace G) where
  __ := instPartialOrder
  inf U V := ⟨U.carrier ∩ V.carrier, fun _ _ hp hq _ hr ↦
    ⟨U.line_subset hp.1 hq.1 hr, V.line_subset hp.2 hq.2 hr⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hu hv _ hx := ⟨hu hx, hv hx⟩
  sup U V :=
    { carrier := {r | r ∈ U ∨ r ∈ V ∨ ∃ u ∈ U, ∃ v ∈ V, r ∈ G.line u v}
      line_subset := fun p q hp hq r hr ↦ by
        have step : ∀ {A B : Subspace G} {p0 a1 b1 q0 r0 : P}, p0 ∈ A → a1 ∈ A → b1 ∈ B →
            q0 ∈ G.line a1 b1 → r0 ∈ G.line p0 q0 → ∃ a ∈ A, ∃ b ∈ B, r0 ∈ G.line a b :=
          fun {A _ _ _ b1 _ _} hp0 ha1 hb1 hq0 hr0 ↦
            let ⟨y, hy, hry⟩ := G.veblen_join hq0 hr0; ⟨y, A.line_subset hp0 ha1 hy, b1, hb1, hry⟩
        have flip : ∀ {x}, (∃ v ∈ V, ∃ u ∈ U, x ∈ G.line v u) →
            ∃ u ∈ U, ∃ v ∈ V, x ∈ G.line u v :=
          fun ⟨v, hv, u, hu, hx⟩ ↦ ⟨u, hu, v, hv, G.line_comm _ _ ▸ hx⟩
        rcases hp with hpU | hpV | ⟨u₁, hu₁, v₁, hv₁, hp⟩ <;>
          rcases hq with hqU | hqV | ⟨u₂, hu₂, v₂, hv₂, hq⟩
        · exact Or.inl (U.line_subset hpU hqU hr)
        · exact Or.inr (Or.inr ⟨p, hpU, q, hqV, hr⟩)
        · exact Or.inr (Or.inr (step hpU hu₂ hv₂ hq hr))
        · exact Or.inr (Or.inr ⟨q, hqU, p, hpV, G.line_comm p q ▸ hr⟩)
        · exact Or.inr (Or.inl (V.line_subset hpV hqV hr))
        · exact Or.inr (Or.inr (flip (step hpV hv₂ hu₂ (G.line_comm _ _ ▸ hq) hr)))
        · exact Or.inr (Or.inr (step hqU hu₁ hv₁ hp (G.line_comm p q ▸ hr)))
        · exact Or.inr (Or.inr (flip (step hqV hv₁ hu₁ (G.line_comm _ _ ▸ hp)
            (G.line_comm p q ▸ hr))))
        · obtain ⟨y, hy, hry⟩ := G.veblen_join hq hr
          obtain ⟨z, hz, hyz⟩ := G.veblen_join hp (G.line_comm p u₂ ▸ hy)
          obtain ⟨w, hw, hrw⟩ := G.veblen_join (G.line_comm z v₁ ▸ hyz) (G.line_comm y v₂ ▸ hry)
          exact Or.inr (Or.inr ⟨z, U.line_subset hu₂ hu₁ hz, w, V.line_subset hv₂ hv₁ hw,
            G.line_comm w z ▸ hrw⟩) }
  le_sup_left _ _ _ h := Or.inl h
  le_sup_right _ _ _ h := Or.inr (Or.inl h)
  sup_le _ _ W hu hv _
    | Or.inl hU => hu hU | Or.inr (Or.inl hV) => hv hV
    | Or.inr (Or.inr ⟨_, hu', _, hv', hr⟩) => W.line_subset (hu hu') (hv hv') hr
  top := ⟨Set.univ, fun _ _ _ _ _ _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, fun _ _ hp _ ↦ hp.elim⟩
  bot_le _ _ h := h.elim
  sInf S := ⟨⋂ U ∈ S, U.carrier, fun _ _ hp hq _ hr ↦ Set.mem_iInter₂.mpr fun U hU ↦
    U.line_subset (Set.mem_iInter₂.mp hp U hU) (Set.mem_iInter₂.mp hq U hU) hr⟩
  sSup S := ⟨⋂ U ∈ upperBounds S, U.carrier, fun _ _ hp hq _ hr ↦ Set.mem_iInter₂.mpr fun U hU ↦
    U.line_subset (Set.mem_iInter₂.mp hp U hU) (Set.mem_iInter₂.mp hq U hU) hr⟩
  isLUB_sSup S := ⟨fun _ hU _ hp ↦ Set.mem_iInter₂.mpr fun _ hW ↦ hW hU hp,
    fun W hW _ hp ↦ Set.mem_iInter₂.mp hp W hW⟩
  isGLB_sInf S := ⟨fun _ hU _ hp ↦ Set.mem_iInter₂.mp hp _ hU,
    fun _ hW _ hp ↦ Set.mem_iInter₂.mpr fun U hU ↦ hW hU hp⟩

/-- Coercion of `⊥ : Subspace G` to `Set P`. -/
@[simp, grind =, norm_cast] theorem coe_bot : ((⊥ : Subspace G) : Set P) = ∅ := rfl

/-- No point belongs to `⊥ : Subspace G`. -/
@[simp] theorem mem_bot (p : P) : p ∉ (⊥ : Subspace G) := Set.notMem_empty p

/-- Coercion of `⊤ : Subspace G` to `Set P`. -/
@[simp, grind =, norm_cast] theorem coe_top : ((⊤ : Subspace G) : Set P) = Set.univ := rfl

/-- Every point belongs to `⊤ : Subspace G`. -/
@[simp] theorem mem_top (p : P) : p ∈ (⊤ : Subspace G) := trivial

/-- Coercion of `U ⊓ V : Subspace G` to `Set P`. -/
@[simp, grind =, norm_cast]
theorem coe_inf (U V : Subspace G) : ((U ⊓ V : Subspace G) : Set P) = (U : Set P) ∩ V := rfl

/-- Membership in `U ⊓ V : Subspace G`. -/
@[simp, grind =] theorem mem_inf (U V : Subspace G) (p : P) : p ∈ U ⊓ V ↔ p ∈ U ∧ p ∈ V := Iff.rfl

/-- Coercion of `sInf S : Subspace G` to `Set P`. -/
@[simp, grind =, norm_cast] theorem coe_sInf (S : Set (Subspace G)) :
    ((sInf S : Subspace G) : Set P) = ⋂ U ∈ S, (U : Set P) := rfl

/-- Membership in `sInf S : Subspace G`. -/
@[simp, grind =] theorem mem_sInf (S : Set (Subspace G)) (p : P) :
    p ∈ sInf S ↔ ∀ U ∈ S, p ∈ U := Set.mem_iInter₂

/-- Membership in `⨅ i, U i : Subspace G`. -/
@[simp, grind =] theorem mem_iInf {ι : Sort*} (U : ι → Subspace G) (p : P) :
    p ∈ (⨅ i, U i) ↔ ∀ i, p ∈ U i := by rw [iInf, mem_sInf]; simp

/-- Membership characterization for `U ⊔ V : Subspace G`. -/
@[simp, grind =] theorem mem_sup_iff (U V : Subspace G) (r : P) :
    r ∈ U ⊔ V ↔ r ∈ U ∨ r ∈ V ∨ ∃ u ∈ U, ∃ v ∈ V, r ∈ G.line u v := Iff.rfl

/-- `Subspace G` is nontrivial if and only if `P` is nonempty. -/
theorem nontrivial_iff_nonempty : Nontrivial (Subspace G) ↔ Nonempty P :=
  ⟨fun _ ↦ not_isEmpty_iff.mp fun _ ↦
      let ⟨_, _, h⟩ := exists_pair_ne (Subspace G); h (ext fun p ↦ IsEmpty.elim inferInstance p),
    fun ⟨p⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ mem_bot p (h ▸ mem_top p)⟩⟩⟩

/-- Modularity of the subspace lattice `Subspace G`. -/
instance instIsModularLattice : IsModularLattice (Subspace G) where
  sup_inf_le_assoc_of_le {U} V {W} hUW r := by
    rintro ⟨hrU | hrV | ⟨u, hu, v, hv, hr⟩, hrW⟩
    · exact Or.inl hrU
    · exact Or.inr (Or.inl ⟨hrV, hrW⟩)
    · by_cases hru : r = u; · exact Or.inl (hru ▸ hu)
      by_cases huv : u = v
      · subst huv; rw [G.mem_line_self_iff] at hr; exact Or.inl (hr ▸ hu)
      exact Or.inr (Or.inr ⟨u, hu, v, ⟨hv, W.line_mem (hUW hu) hrW
        (G.line_eq_of_mem huv hr hru ▸ G.mem_line_right u v)⟩, hr⟩)

/-- The atomic subspace `{p}` generated by `p : P`. -/
def atomOfPoint (p : P) : Subspace G where
  carrier := {p}
  line_subset _ _ hx hy := by rw [Set.mem_singleton_iff] at hx hy; subst hx hy; rw [G.line_diag]

/-- Definitional characterization of `atomOfPoint`. -/
lemma atomOfPoint_def (p : P) : (atomOfPoint (G := G) p : Set P) = {p} := by rfl

/-- Membership in `atomOfPoint p`. -/
@[simp, grind =] theorem mem_atomOfPoint (p r : P) : r ∈ atomOfPoint (G := G) p ↔ r = p := by rfl

/-- Coercion of `atomOfPoint p` to `Set P`. -/
@[simp, grind =, norm_cast]
theorem coe_atomOfPoint (p : P) : (atomOfPoint (G := G) p : Set P) = {p} := by rfl

/-- `atomOfPoint` is injective. -/
theorem atomOfPoint_injective : Function.Injective (atomOfPoint (G := G)) := fun p q h ↦
  (mem_atomOfPoint q p).mp (h ▸ (mem_atomOfPoint p p).mpr rfl)

/-- `atomOfPoint p ≤ U ↔ p ∈ U`. -/
@[simp, grind =] theorem atomOfPoint_le_iff (p : P) (U : Subspace G) :
    atomOfPoint (G := G) p ≤ U ↔ p ∈ U :=
  ⟨fun h ↦ h ((mem_atomOfPoint p p).mpr rfl), fun hp _ hx ↦ ((mem_atomOfPoint p _).mp hx) ▸ hp⟩

/-- Every `atomOfPoint p` is an atom in `Subspace G`. -/
theorem isAtom_atomOfPoint (p : P) : IsAtom (atomOfPoint (G := G) p) :=
  ⟨fun h ↦ mem_bot p (h ▸ (mem_atomOfPoint p p).mpr rfl), fun U hU ↦ ext fun q ↦
    ⟨fun hq ↦ absurd (le_antisymm hU.le ((atomOfPoint_le_iff p U).mpr
      (((mem_atomOfPoint p q).mp (hU.le hq)) ▸ hq))) hU.ne, False.elim⟩⟩

/-- Atoms of `Subspace G` are precisely `atomOfPoint p`. -/
theorem isAtom_iff (U : Subspace G) : IsAtom U ↔ ∃ p : P, U = atomOfPoint (G := G) p := by
  refine ⟨fun hU ↦ ?_, by rintro ⟨p, rfl⟩; exact isAtom_atomOfPoint p⟩
  by_contra! hemp; apply hU.1; ext p; simp only [mem_bot, iff_false]; intro hp
  exact hemp p ((hU.le_iff_eq (isAtom_atomOfPoint p).1).mp ((atomOfPoint_le_iff p U).mpr hp)).symm

/-- `atomOfPoint p ⊔ atomOfPoint q` has carrier `G.line p q`. -/
@[grind =] theorem mem_sup_atomOfPoint (p q r : P) :
    r ∈ atomOfPoint (G := G) p ⊔ atomOfPoint (G := G) q ↔ r ∈ G.line p q :=
  ⟨fun
    | Or.inl hr => ((mem_atomOfPoint p r).mp hr) ▸ G.mem_line_left p q
    | Or.inr (Or.inl hr) => ((mem_atomOfPoint q r).mp hr) ▸ G.mem_line_right p q
    | Or.inr (Or.inr ⟨_, hu, _, hv, hr⟩) =>
      (mem_atomOfPoint p _).mp hu ▸ (mem_atomOfPoint q _).mp hv ▸ hr,
    fun hr ↦ (mem_sup_iff _ _ _).mpr
      (Or.inr (Or.inr ⟨p, (mem_atomOfPoint p p).mpr rfl, q, (mem_atomOfPoint q q).mpr rfl, hr⟩))⟩

variable (G) in
/-- Equivalence between `P` and atoms of `Subspace G`. -/
noncomputable def atomEquiv : P ≃ {U : Subspace G // IsAtom U} where
  toFun p := ⟨atomOfPoint p, isAtom_atomOfPoint p⟩
  invFun U := Classical.choose ((isAtom_iff U.val).mp U.property)
  left_inv p := atomOfPoint_injective
    (Classical.choose_spec ((isAtom_iff (atomOfPoint (G := G) p)).mp (isAtom_atomOfPoint p))).symm
  right_inv U := Subtype.ext (Classical.choose_spec ((isAtom_iff U.val).mp U.property)).symm

/-- `atomEquiv G` maps `p` to `atomOfPoint p`. -/
@[simp, grind =] theorem atomEquiv_apply (p : P) :
    ((atomEquiv G p : {U : Subspace G // IsAtom U}) : Subspace G) = atomOfPoint p := by rfl

/-- `(atomEquiv G).symm` sends `atomOfPoint p` back to `p`. -/
@[simp, grind =] theorem atomEquiv_symm_apply (p : P) :
    (atomEquiv G).symm ⟨atomOfPoint p, isAtom_atomOfPoint p⟩ = p := (atomEquiv G).left_inv p

/-- Atomisticity of the subspace lattice `Subspace G`. -/
instance instIsAtomistic : IsAtomistic (Subspace G) where
  isLUB_atoms U := ⟨atomOfPoint '' U,
    ⟨by rintro _ ⟨p, hp, rfl⟩; exact (atomOfPoint_le_iff p U).mpr hp,
      fun V hV p hp ↦ (atomOfPoint_le_iff p V).mp (hV ⟨p, hp, rfl⟩)⟩,
    by rintro _ ⟨p, _, rfl⟩; exact isAtom_atomOfPoint p⟩

/-- If `Order.krullDim (Subspace G) ≠ ⊤`, then `Subspace G` is finite-dimensional. -/
theorem finiteDimensionalOrder_of_krullDim_ne_top (h : Order.krullDim (Subspace G) ≠ ⊤) :
    FiniteDimensionalOrder (Subspace G) :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr ⟨⊥⟩, h⟩

/-- In a finite-dimensional subspace lattice, `PaperLib.Order.rank ⊤` coerces to
`Order.krullDim`. -/
theorem coe_rank_top (G : ProjectiveGeometry P) [FiniteDimensionalOrder (Subspace G)] :
    (PaperLib.Order.rank (⊤ : Subspace G) : WithBot ℕ∞) = Order.krullDim (Subspace G) :=
  (congrArg WithBot.some (PaperLib.Order.coe_rank (⊤ : Subspace G))).trans
    Order.height_top_eq_krullDim

end Subspace

private lemma atom_covBy_sup {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {x y : {a : L // IsAtom a}} (h : x.val ≠ y.val) : x.val ⋖ x.val ⊔ y.val :=
  covBy_sup_of_inf_covBy_right
      (by rw [x.property.inf_eq_bot_of_ne y.property h]; exact y.property.bot_covBy)

private lemma atom_mem_line_of_modular {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] {p q : {a : L // IsAtom a}} {u : L}
    (hpq : p.val ≠ q.val) (hpu : ¬ p.val ≤ u) (hqu : q.val ≤ p.val ⊔ u) :
    ∃ r : {a : L // IsAtom a}, r.val ≤ p.val ⊔ q.val ∧ r.val ≤ u ∧ r.val ≠ p.val := by
  have hp_inf : p.val ⊓ u = ⊥ :=
    (p.property.le_iff.mp inf_le_left).resolve_right fun h ↦ hpu (h ▸ inf_le_right)
  have hsup_eq : (p.val ⊔ q.val) ⊔ u = p.val ⊔ u := le_antisymm
    (sup_le (sup_le le_sup_left hqu) le_sup_right)
    (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  have hcov_z : (p.val ⊔ q.val) ⊓ u ⋖ p.val ⊔ q.val := inf_covBy_of_covBy_sup_right
    (hsup_eq.symm ▸ covBy_sup_of_inf_covBy_left (by rw [hp_inf]; exact p.property.bot_covBy))
  have hz_ne : (p.val ⊔ q.val) ⊓ u ≠ ⊥ := fun hz ↦ by
    rw [hz, bot_covBy_iff] at hcov_z
    exact (atom_covBy_sup hpq).lt.ne ((hcov_z.le_iff_eq p.property.1).mp le_sup_left)
  obtain ⟨r0, hr0, hr0z⟩ := (eq_bot_or_exists_atom_le ((p.val ⊔ q.val) ⊓ u)).resolve_left hz_ne
  exact ⟨⟨r0, hr0⟩, hr0z.trans inf_le_left, hr0z.trans inf_le_right,
    fun h ↦ hpu (h ▸ hr0z.trans inf_le_right)⟩

/-- The synthetic projective geometry of atoms of an atomistic modular lattice `L`. -/
def ofLattice (L : Type u) [Lattice L] [BoundedOrder L] [IsModularLattice L] [IsAtomistic L] :
    ProjectiveGeometry {a : L // IsAtom a} where
  line p q := {r | r.val ≤ p.val ⊔ q.val}
  mem_line_left _ _ := le_sup_left
  line_comm _ _ := by ext _; simp only [Set.mem_ofPred_eq, sup_comm]
  line_diag p := Set.ext fun r ↦
    ⟨fun h ↦ Subtype.ext ((p.property.le_iff_eq r.property.1).mp
        (sup_idem p.val ▸ h)), fun h ↦ h ▸ le_sup_left⟩
  line_eq_of_mem {p q r} hpq hr hrp := by
    have hpr := atom_covBy_sup (Ne.symm fun h ↦ hrp (Subtype.ext h))
    have heq := ((atom_covBy_sup (fun h ↦ hpq (Subtype.ext h))).eq_or_eq
      hpr.lt.le (sup_le le_sup_left hr)).resolve_left hpr.lt.ne'
    ext _; simp only [Set.mem_ofPred_eq, heq]
  veblen_join {a b c _ r} hx hr := by
    by_cases hrc : r = c; · subst hrc; exact ⟨a, le_sup_left, le_sup_right⟩
    by_cases hc_ab : c.val ≤ a.val ⊔ b.val
    · exact ⟨r, hr.trans (sup_le le_sup_left (hx.trans (sup_le le_sup_right hc_ab))), le_sup_left⟩
    obtain ⟨y, hy_cr, hy_ab, hyc⟩ := atom_mem_line_of_modular (fun h ↦ hrc (Subtype.ext h).symm)
      hc_ab (hr.trans (sup_le (le_sup_left.trans le_sup_right)
        (hx.trans (sup_le (le_sup_right.trans le_sup_right) le_sup_left))))
    have hcy_eq := ((atom_covBy_sup (fun h ↦ hrc (Subtype.ext h).symm)).eq_or_eq
      (atom_covBy_sup hyc.symm).lt.le (sup_le le_sup_left hy_cr)).resolve_left
        (atom_covBy_sup hyc.symm).lt.ne'
    exact ⟨y, hy_ab, show r.val ≤ y.val ⊔ c.val from sup_comm y.val c.val ▸ hcy_eq ▸ le_sup_right⟩

/-- Definitional formula for lines in `ProjectiveGeometry.ofLattice L`. -/
lemma ofLattice_line_def {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [IsAtomistic L] (p q : {a : L // IsAtom a}) :
    (ofLattice L).line p q = {r | r.val ≤ p.val ⊔ q.val} := by rfl

/-- Membership characterization for lines in `ProjectiveGeometry.ofLattice L`. -/
@[simp, grind =] theorem mem_ofLattice_line {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] (p q r : {a : L // IsAtom a}) :
    r ∈ (ofLattice L).line p q ↔ r.val ≤ p.val ⊔ q.val := by rfl

private lemma mem_subspace_of_le_finset_sup {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] (U : Subspace (ofLattice L)) :
    ∀ (t : Finset L), (∀ x ∈ t, ∃ q ∈ U, q.val = x) →
      ∀ (p : {a : L // IsAtom a}), p.val ≤ t.sup id → p ∈ U := by
  classical
  intro t; induction t using Finset.induction with
  | empty => intro _ p hp; simp only [Finset.sup_empty, le_bot_iff] at hp; exact
      (p.property.1 hp).elim
  | @insert x s _ ih =>
    intro ht p hp; obtain ⟨q, hqU, rfl⟩ := ht x (Finset.mem_insert_self x s)
    have hs : ∀ y ∈ s, ∃ r ∈ U, r.val = y := fun y hy ↦ ht y (Finset.mem_insert_of_mem hy)
    rw [Finset.sup_insert, id_eq] at hp
    by_cases hpb : p.val ≤ s.sup id; · exact ih hs p hpb
    by_cases hpq : p.val ≤
        q.val; · exact (Subtype.ext ((q.property.le_iff_eq p.property.1).mp hpq)) ▸ hqU
    have hqp : q ≠ p := fun h ↦ hpq (Subtype.ext_iff.mp h).ge
    obtain ⟨r, hr_qp, hr_s, hrq⟩ := atom_mem_line_of_modular (fun h ↦ hqp (Subtype.ext h))
      (fun hqb ↦ hpb (hp.trans (sup_le hqb le_rfl))) hp
    exact U.line_mem hqU (ih hs r hr_s) ((ofLattice L).line_eq_of_mem hqp hr_qp
      (fun h ↦ hrq (congrArg Subtype.val h)) ▸ (ofLattice L).mem_line_right q p)

/-- Birkhoff's representation theorem: every bounded modular atomistic lattice with
`WellFoundedLT` and `WellFoundedGT` is order-isomorphic to `Subspace (ofLattice L)`. -/
noncomputable def subspaceOrderIso {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [IsAtomistic L] [WellFoundedLT L] [WellFoundedGT L] : L ≃o Subspace (ofLattice L) where
  toFun x := { carrier := {p | p.val ≤ x}, line_subset := fun _ _ hp hq _ hr ↦
    ((mem_ofLattice_line _ _ _).mp hr).trans (sup_le hp hq) }
  invFun U := let _ := Order.completeLatticeOfWellFounded L; sSup {a : L | ∃ p ∈ U, p.val = a}
  left_inv x := by
    let _ := Order.completeLatticeOfWellFounded L
    have hset : {a : L | ∃ p : {a : L // IsAtom a}, p.val ≤ x ∧ p.val = a} =
        {a : L | IsAtom a ∧ a ≤ x} := Set.ext fun _ ↦
      ⟨by rintro ⟨⟨_, _⟩, _, rfl⟩; exact ⟨‹_›, ‹_›⟩, fun ⟨h, _⟩ ↦ ⟨⟨_, h⟩, ‹_›, rfl⟩⟩
    exact (congrArg sSup hset).trans (sSup_atoms_le_eq x)
  right_inv U := by
    let _ := Order.completeLatticeOfWellFounded L
    ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ le_sSup ⟨p, hp, rfl⟩⟩
    obtain ⟨t, htS, hsup⟩ := WellFoundedGT.isSupFiniteCompact (α := L) {a : L | ∃ q ∈ U, q.val = a}
    exact mem_subspace_of_le_finset_sup U t (fun _ hx ↦ htS hx) p (hsup ▸ hp)
  map_rel_iff' {x y} := by
    change (∀ p : {a : L // IsAtom a}, p.val ≤ x → p.val ≤ y) ↔ x ≤ y
    exact ⟨fun h ↦ (_root_.le_iff_atom_le_imp (a := x) (b := y)).mpr fun c hc hcx ↦
      h ⟨c, hc⟩ hcx, fun hxy _ hpx ↦ hpx.trans hxy⟩

/-- Membership characterization of `Order.ProjectiveGeometry.subspaceOrderIso`. -/
@[simp, grind =] theorem mem_subspaceOrderIso {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] [WellFoundedLT L] [WellFoundedGT L]
    (x : L) (p : {a : L // IsAtom a}) : p ∈ subspaceOrderIso x ↔ p.val ≤ x := by rfl

/-- `(subspaceOrderIso).symm` sends `atomOfPoint p` back to `p.1`. -/
@[simp, grind =] theorem subspaceOrderIso_symm_atomOfPoint {L : Type u} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] [IsAtomistic L] [WellFoundedLT L] [WellFoundedGT L]
    (p : {a : L // IsAtom a}) :
    (subspaceOrderIso (L := L)).symm (Subspace.atomOfPoint p) = p.val := by
  apply (subspaceOrderIso (L := L)).injective; rw [subspaceOrderIso.apply_symm_apply]; ext q
  simp only [mem_subspaceOrderIso, Subspace.mem_atomOfPoint]
  exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ Subtype.ext ((p.property.le_iff_eq q.property.1).mp h)⟩

/-- When `L` is finite-dimensional, `Subspace (ofLattice L)` is also finite-dimensional. -/
theorem finiteDimensionalOrder_subspace_ofLattice {L : Type u} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] [IsAtomistic L] [FiniteDimensionalOrder L] :
    FiniteDimensionalOrder (Subspace (ofLattice L)) :=
  let _ := wellFoundedLT_of_finiteDimensionalOrder (L := L)
  let _ := wellFoundedGT_of_finiteDimensionalOrder (L := L)
  Subspace.finiteDimensionalOrder_of_krullDim_ne_top <| by
    rw [← Order.krullDim_eq_of_orderIso (subspaceOrderIso (L := L))]
    exact Order.krullDim_ne_top_of_finiteDimensionalOrder

/-! ### 3. Irreducibility, Lattice Simplicity, Direct Decomposition, and Frames -/

variable (G : ProjectiveGeometry P)

/-- `G` is irreducible if `P` is nonempty and every line on distinct points has a 3rd point. -/
def IsIrreducible : Prop := Nonempty P ∧ ∀ p q : P, p ≠ q → ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q

/-- Definitional formula for `ProjectiveGeometry.IsIrreducible`. -/
lemma isIrreducible_def :
    G.IsIrreducible ↔ Nonempty P ∧ ∀ p q : P, p ≠ q → ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q := by rfl

/-- Unfolding characterization of `ProjectiveGeometry.IsIrreducible`. -/
@[simp, grind =] theorem isIrreducible_iff :
    G.IsIrreducible ↔ Nonempty P ∧ ∀ p q : P, p ≠ q → ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q := by rfl

/-- Collinearity equivalence relation on points of `G`. -/
def collinearRel : Setoid P where
  r p q := p = q ∨ ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm h := h.elim (fun e ↦ Or.inl e.symm)
        fun ⟨r, hr, hrp, hrq⟩ ↦ Or.inr ⟨r, G.line_comm _ _ ▸ hr, hrq, hrp⟩
      trans := by
        rintro p q s (rfl | ⟨x, hx, hxp, hxq⟩) hqs; · exact hqs
        rcases hqs with rfl | ⟨y, hy, hyq, hys⟩; · exact Or.inr ⟨x, hx, hxp, hxq⟩
        have hpq : p ≠ q := fun h ↦ hxp (by rw [← h, G.mem_line_self_iff] at hx; exact hx)
        have hqs' : q ≠ s := fun h ↦ hys (by rw [h, G.mem_line_self_iff] at hy; exact hy)
        by_cases hps : p = s; · exact Or.inl hps
        by_cases hs_pq : s ∈ G.line p q
        · exact Or.inr ⟨q, G.line_eq_of_mem hpq hs_pq (Ne.symm hps) ▸ G.mem_line_right p q,
            hpq.symm, hqs'⟩
        have hy_pq : y ∉ G.line p q := fun hm ↦ hs_pq <| by
          rw [G.line_comm p q, ← G.line_eq_of_mem hpq.symm (G.line_comm p q ▸ hm) hyq,
            G.line_eq_of_mem hqs' hy hyq]; exact G.mem_line_right q s
        have hxy : x ≠ y := fun h ↦ hy_pq (h ▸ hx)
        obtain ⟨z, hz, hpz⟩ := G.veblen_join
          (G.line_eq_of_mem_of_ne hqs' hy (G.mem_line_right q s) hys ▸ G.mem_line_left q s)
          (G.line_eq_of_mem_of_ne hpq hx (G.mem_line_right p q) hxq ▸ G.mem_line_left p q)
        have hzs : z ≠ s := fun hzs ↦ hs_pq <| by
          have hx_qs : x ∈ G.line q s := by
            rw [← G.line_eq_of_mem_of_ne hqs' (G.mem_line_right q s) hy hys.symm, G.line_comm s y,
              G.line_eq_of_mem hxy.symm (G.line_comm x y ▸ hzs ▸ hz) hys.symm]
            exact G.mem_line_right y x
          rw [← G.line_eq_of_mem_of_ne hpq (G.mem_line_right p q) hx hxq.symm,
            G.line_eq_of_mem_of_ne hqs' (G.mem_line_left q s) hx_qs hxq.symm]
          exact G.mem_line_right q s
        exact Or.inr ⟨z, G.line_comm p s ▸ G.line_eq_of_mem hzs.symm
          (G.line_comm z s ▸ hpz) hps ▸ G.mem_line_right s z, fun hzp ↦ hy_pq <| by
            rw [← G.line_eq_of_mem_of_ne hpq (G.mem_line_left p q) hx hxp.symm, G.line_comm p x,
              G.line_eq_of_mem hxy (hzp ▸ hz) hxp.symm]; exact G.mem_line_right x y, hzs⟩ }

/-- Definitional formula for `ProjectiveGeometry.collinearRel`. -/
lemma collinearRel_def (p q : P) :
    G.collinearRel p q ↔ p = q ∨ ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q := by rfl

/-- Characterization of `ProjectiveGeometry.collinearRel`. -/
@[simp] theorem collinearRel_iff (p q : P) :
    G.collinearRel p q ↔ p = q ∨ ∃ r ∈ G.line p q, r ≠ p ∧ r ≠ q := by rfl

/-- Distinct `r ∈ G.line p q` from `p` and `q` makes `p` collinear with `q` and `r`. -/
theorem collinearRel_of_mem_line {p q r : P} (hr : r ∈ G.line p q) (hrp : r ≠ p)
    (hrq : r ≠ q) : G.collinearRel p q ∧ G.collinearRel p r := by
  have hpq : p ≠ q := fun h ↦ hrq (by rw [h, G.mem_line_self_iff] at hr; exact hr)
  exact ⟨Or.inr ⟨r, hr, hrp, hrq⟩,
    Or.inr ⟨q, G.line_eq_of_mem hpq hr hrp ▸ G.mem_line_right p q, hpq.symm, hrq.symm⟩⟩

/-- The projective geometry component for an equivalence class `c` of `collinearRel G`. -/
def component (c : Quotient (G.collinearRel)) :
    ProjectiveGeometry {p : P // Quotient.mk (G.collinearRel) p = c} where
  line p q := {r | r.val ∈ G.line p.val q.val}
  mem_line_left p q := G.mem_line_left p.val q.val
  line_comm _ _ := by ext _; simp [G.line_comm]
  line_diag _ := by ext _; simp [Subtype.ext_iff]
  line_eq_of_mem {p q r} hpq hr hrp := by
    ext _; simp only [Set.mem_ofPred_eq,
      G.line_eq_of_mem (fun h ↦ hpq (Subtype.ext h)) hr (fun h ↦ hrp (Subtype.ext h))]
  veblen_join {a b _ _ _} hx hr := by
    obtain ⟨y0, hy0, hry0⟩ := G.veblen_join hx hr
    by_cases hya : y0 = a.val; · exact ⟨⟨y0, hya ▸ a.property⟩, hy0, hry0⟩
    by_cases hyb : y0 = b.val; · exact ⟨⟨y0, hyb ▸ b.property⟩, hy0, hry0⟩
    exact ⟨⟨y0, (Quotient.sound (G.collinearRel_of_mem_line hy0 hya hyb).2).symm.trans a.property⟩,
      hy0, hry0⟩

/-- Membership characterization for lines in `ProjectiveGeometry.component G c`. -/
@[simp, grind =] theorem mem_component_line (c : Quotient (G.collinearRel))
    (p q r : {p : P // Quotient.mk (G.collinearRel) p = c}) :
    r ∈ (G.component c).line p q ↔ r.val ∈ G.line p.val q.val := by rfl

/-- Every component `G.component c` is irreducible. -/
theorem isIrreducible_component (c : Quotient (G.collinearRel)) :
    (G.component c).IsIrreducible :=
  ⟨⟨⟨Quotient.out c, Quotient.out_eq c⟩⟩, fun p q hpq ↦
    (Quotient.exact (p.property.trans q.property.symm)).elim (fun h ↦ (hpq (Subtype.ext h)).elim)
      fun ⟨r0, hr0, hrp, hrq⟩ ↦
        ⟨⟨r0, (Quotient.sound
            (G.collinearRel_of_mem_line hr0 hrp hrq).2).symm.trans p.property⟩, hr0,
          fun h ↦ hrp (congrArg Subtype.val h), fun h ↦ hrq (congrArg Subtype.val h)⟩⟩

private lemma subspace_prod_inv_line_subset
    (F : ∀ c : Quotient (G.collinearRel), Subspace (G.component c)) ⦃p q : P⦄
    (hp : ⟨p, rfl⟩ ∈ F (Quotient.mk (G.collinearRel) p))
    (hq : ⟨q, rfl⟩ ∈ F (Quotient.mk (G.collinearRel) q)) :
    G.line p q ⊆ {r : P | ⟨r, rfl⟩ ∈ F (Quotient.mk (G.collinearRel) r)} := fun r hr ↦ by
  by_cases hrp : r = p; · exact hrp ▸ hp
  by_cases hrq : r = q; · exact hrq ▸ hq
  obtain ⟨hpq, hpr⟩ := G.collinearRel_of_mem_line hr hrp hrq
  have hcast {c₁ c₂} {x : P} (hc : c₁ = c₂) (hx : Quotient.mk (G.collinearRel) x = c₁) :
      (⟨x, hx⟩ ∈ F c₁) → (⟨x, hx.trans hc⟩ ∈ F c₂) := by subst hc; exact id
  exact hcast (Quotient.sound hpr) (Quotient.sound hpr).symm
    ((F _).line_mem hp (hcast (Quotient.sound hpq).symm rfl hq)
      ((mem_component_line G _ _ _ _).mpr hr))

/-- Direct product decomposition of `Subspace G` over irreducible components `G.component c`. -/
def subspaceProdOrderIso :
    Subspace G ≃o (∀ c : Quotient (G.collinearRel), Subspace (G.component c)) where
  toFun U c := ⟨{p | p.val ∈ U}, fun _ _ hp hq _ hr ↦
    U.line_mem hp hq ((mem_component_line G c _ _ _).mp hr)⟩
  invFun F := ⟨{p | ⟨p, rfl⟩ ∈ F (Quotient.mk (G.collinearRel) p)},
    subspace_prod_inv_line_subset G F⟩
  left_inv _ := by ext _; rfl
  right_inv _ := by funext _; ext ⟨_, hp⟩; subst hp; rfl
  map_rel_iff' {_ _} := ⟨fun h p hp ↦ @h (Quotient.mk _ p) ⟨p, rfl⟩ hp, fun h _ _ hp ↦ h hp⟩

/-- Membership characterization of `ProjectiveGeometry.subspaceProdOrderIso`. -/
@[simp, grind =] theorem mem_subspaceProdOrderIso (U : Subspace G) (c : Quotient (G.collinearRel))
    (p : {p : P // Quotient.mk (G.collinearRel) p = c}) :
    p ∈ subspaceProdOrderIso G U c ↔ p.val ∈ U := by rfl

/-- Membership characterization of `(ProjectiveGeometry.subspaceProdOrderIso G).symm`. -/
@[simp, grind =] theorem mem_subspaceProdOrderIso_symm
    (F : ∀ c : Quotient (G.collinearRel), Subspace (G.component c)) (p : P) :
    p ∈ (subspaceProdOrderIso G).symm F ↔ ⟨p, rfl⟩ ∈ F (Quotient.mk (G.collinearRel) p) := by rfl

/-- If `Subspace G` is finite-dimensional, then `Quotient (collinearRel G)` is finite. -/
theorem finite_quotient_collinearRel [FiniteDimensionalOrder (Subspace G)] :
    Finite (Quotient (G.collinearRel)) := by
  classical
  let _ := Order.wellFoundedGT_of_finiteDimensionalOrder (L := Subspace G)
  let A : Quotient (G.collinearRel) → Subspace G := fun c ↦ Subspace.atomOfPoint (Quotient.out c)
  have hind : iSupIndep A := by
    rw [← iSupIndep_map_orderIso_iff (subspaceProdOrderIso G)]; intro c; rw [disjoint_iff]
    funext d; dsimp only [Pi.inf_apply, Pi.bot_apply, Function.comp_apply]
    by_cases hdc : d = c
    · have hle : (⨆ j, ⨆ (_ : j ≠ c), subspaceProdOrderIso G (A j)) c ≤ ⊥ := by
        simpa [iSup_apply] using fun j (hjc : j ≠ c) ↦ show subspaceProdOrderIso G (A j) c ≤ ⊥
          from fun ⟨_, hq⟩ hqj ↦ (hjc ((Quotient.out_eq j).symm.trans (hqj ▸ hq))).elim
      rw [hdc, le_bot_iff.mp hle, inf_bot_eq]
    · rw [show subspaceProdOrderIso G (A c) d = ⊥ from Subspace.ext fun ⟨p, hp⟩ ↦
        ⟨fun h ↦ (hdc (hp.symm.trans ((congrArg (Quotient.mk G.collinearRel)
          ((Subspace.mem_atomOfPoint _ _).mp
            ((mem_subspaceProdOrderIso _ _ _ _).mp h))).trans (Quotient.out_eq c)))).elim,
          False.elim⟩, bot_inf_eq]
  exact WellFoundedGT.finite_of_iSupIndep hind fun c ↦ (Subspace.isAtom_atomOfPoint _).1

end ProjectiveGeometry

private def latticeConPullback {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂)
    (c : LatticeCon L₂) : LatticeCon L₁ where
  r x y := c (e x) (e y)
  iseqv := ⟨fun _ ↦ c.refl _, fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  inf h₁ h₂ := by simpa [e.map_inf] using c.inf h₁ h₂
  sup h₁ h₂ := by simpa [e.map_sup] using c.sup h₁ h₂

private def latticeConOfOrderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂) :
    LatticeCon L₁ ≃o LatticeCon L₂ where
  toFun := latticeConPullback e.symm
  invFun := latticeConPullback e
  left_inv c := LatticeCon.ext fun _ _ ↦ by change c (e.symm (e _)) (e.symm (e _)) ↔ _; simp
  right_inv d := LatticeCon.ext fun _ _ ↦ by change d (e (e.symm _)) (e (e.symm _)) ↔ _; simp
  map_rel_iff' {c₁ c₂} := ⟨fun h x y hxy ↦ by
    have h' : c₂ (e.symm (e x)) (e.symm (e y)) :=
      h (show c₁ (e.symm (e x)) (e.symm (e y)) by simpa using hxy)
    simpa using h', fun h _ _ hxy ↦ h hxy⟩

/-- Lattice simplicity is invariant under order isomorphism. -/
theorem isSimpleLattice_iff_of_orderIso {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : _root_.IsSimpleLattice L₁ ↔ _root_.IsSimpleLattice L₂ := by
  let f := latticeConOfOrderIso e
  have hbot : f ⊥ = ⊥ :=
    LatticeCon.ext fun _ _ ↦ by change e.symm _ = e.symm _ ↔ _; exact e.symm.injective.eq_iff
  have htop : f ⊤ = ⊤ := LatticeCon.ext fun _ _ ↦ by change True ↔ True; rfl
  refine ⟨fun h d ↦ (h (f.symm d)).imp (fun h1 ↦ by rw [← hbot, ← h1, f.apply_symm_apply])
      (fun h2 ↦ by rw [← htop, ← h2, f.apply_symm_apply]), fun h c ↦ (h (f c)).imp
    (fun h1 ↦ f.injective (h1.trans hbot.symm)) (fun h2 ↦ f.injective (h2.trans htop.symm))⟩

namespace ProjectiveGeometry

private lemma con_bot_atom_of_ne_bot {P : Type u} (G : ProjectiveGeometry P)
    (hG : G.IsIrreducible) {c : LatticeCon (Subspace G)} (hc : c ≠ ⊥) (q : P) :
    c ⊥ (Subspace.atomOfPoint q) := by
  obtain ⟨U, V, hUV, hne⟩ : ∃ U V : Subspace G, c U V ∧ U ≠ V := by
    by_contra! h; exact hc (LatticeCon.ext fun U V ↦ ⟨h U V, fun huv ↦ huv ▸ c.refl U⟩)
  obtain ⟨p, hsup, hinf⟩ : ∃ p : P, p ∈ U ⊔ V ∧ p ∉ U ⊓ V := by
    by_contra! hs; have heq : U ⊓ V = U ⊔ V := le_antisymm inf_le_sup fun _ hp ↦ hs _ hp
    exact hne (le_antisymm (le_sup_left.trans (heq ▸ inf_le_right))
      (le_sup_right.trans (heq ▸ inf_le_left)))
  have hbot_p : c ⊥ (Subspace.atomOfPoint p) := by
    have h1 : (U ⊓ V) ⊓ Subspace.atomOfPoint p = ⊥ := Subspace.ext fun r ↦
      ⟨fun ⟨h, hr⟩ ↦ False.elim (hinf ((Subspace.mem_atomOfPoint p r).mp hr ▸ h)), False.elim⟩
    simpa [h1, inf_eq_right.mpr ((Subspace.atomOfPoint_le_iff (G := G) p (U ⊔ V)).mpr hsup)]
      using c.inf (c.r_inf_sup_iff.mpr hUV) (c.refl (Subspace.atomOfPoint p))
  by_cases hqp : q = p; · exact hqp ▸ hbot_p
  obtain ⟨r, hline, hrp, hrq⟩ := hG.2 p q (Ne.symm hqp)
  have hjoin := c.sup hbot_p (c.refl (Subspace.atomOfPoint r))
  rw [bot_sup_eq, show Subspace.atomOfPoint (G := G) p ⊔ Subspace.atomOfPoint r =
    Subspace.atomOfPoint p ⊔ Subspace.atomOfPoint q from Subspace.ext fun s ↦ by
      simp only [Subspace.mem_sup_atomOfPoint, G.line_eq_of_mem (Ne.symm hqp) hline hrp]] at hjoin
  simpa [(Subspace.isAtom_atomOfPoint (G := G) r).inf_eq_bot_of_ne
    (Subspace.isAtom_atomOfPoint (G := G) q) (fun h ↦ hrq (Subspace.atomOfPoint_injective h)),
    inf_eq_right.mpr (le_sup_right : Subspace.atomOfPoint (G := G) q ≤ _)] using
    c.inf hjoin (c.refl (Subspace.atomOfPoint q))

/-- A nontrivial finite-dimensional projective geometry `G` is irreducible if and only if
`Subspace G` is simple (`IsSimpleLattice`). -/
theorem isSimpleLattice_subspace_iff {P : Type u} (G : ProjectiveGeometry P)
    [FiniteDimensionalOrder (Subspace G)] [Nontrivial (Subspace G)] :
    G.IsIrreducible ↔ _root_.IsSimpleLattice (Subspace G) := by
  refine ⟨fun hG c ↦ ?_, fun hsimple ↦ ?_⟩
  · by_cases hbot : c = ⊥; · exact Or.inl hbot
    classical
    right; have h_atom := con_bot_atom_of_ne_bot G hG hbot
    let _ := Order.wellFoundedGT_of_finiteDimensionalOrder (L := Subspace G)
    have h_all : ∀ U : Subspace G, c ⊥ U := fun U ↦ by
      obtain ⟨t, htS, htU⟩ := WellFoundedGT.isSupFiniteCompact (α := Subspace G)
        {A : Subspace G | IsAtom A ∧ A ≤ U}
      rw [← sSup_atoms_le_eq U, htU]; clear htU
      induction t using Finset.induction with
      | empty => exact c.refl ⊥
      | @insert A s _ ih =>
        obtain ⟨p, rfl⟩ := (Subspace.isAtom_iff A).mp (htS (Finset.mem_insert_self A s)).1
        simpa [Finset.sup_insert, bot_sup_eq] using
          c.sup (h_atom p) (ih fun B hB ↦ htS (Finset.mem_insert_of_mem hB))
    exact LatticeCon.ext fun U V ↦ ⟨fun _ ↦ trivial, fun _ ↦ c.trans (c.symm (h_all U)) (h_all V)⟩
  · refine ⟨(Subspace.nontrivial_iff_nonempty (G := G)).mp inferInstance, ?_⟩
    by_contra! hnot; obtain ⟨p, q, hpq, hno⟩ := hnot
    have hneq : Quotient.mk (G.collinearRel) p ≠ Quotient.mk (G.collinearRel) q := fun heq ↦
      (Quotient.exact heq).elim hpq fun ⟨r, hr, hrp, hrq⟩ ↦ hrq (hno r hr hrp)
    let c₀ := Quotient.mk (G.collinearRel) p
    let π : LatticeHom (Subspace G) (Subspace (G.component c₀)) := (Pi.evalLatticeHom c₀).comp
      { toFun := subspaceProdOrderIso G, map_sup' := (subspaceProdOrderIso G).map_sup,
        map_inf' := (subspaceProdOrderIso G).map_inf }
    rcases hsimple (LatticeCon.ker π) with hbot | htop
    · have hker : LatticeCon.ker π ⊥ (Subspace.atomOfPoint q) := by
        change π ⊥ = π (Subspace.atomOfPoint q); ext ⟨r, hr⟩
        change r ∈ (⊥ : Subspace G) ↔ r ∈ Subspace.atomOfPoint (G := G) q
        exact ⟨False.elim, fun h ↦ absurd ((Subspace.mem_atomOfPoint _ _).mp h ▸ hr.symm) hneq⟩
      rw [hbot, LatticeCon.bot_apply] at hker; exact (Subspace.isAtom_atomOfPoint q).1 hker.symm
    · have hker : LatticeCon.ker π ⊥ (Subspace.atomOfPoint p) := htop ▸ trivial
      have hp_mem : ⟨p, rfl⟩ ∈ π (Subspace.atomOfPoint p) := by simp [π, c₀]
      rw [← show π ⊥ = π (Subspace.atomOfPoint p) from hker] at hp_mem; simp [π] at hp_mem

end ProjectiveGeometry

namespace IsSimpleLattice

/-- A nontrivial finite-dimensional modular atomistic lattice is simple iff its projective
geometry of atoms is irreducible. -/
theorem isIrreducible_ofLattice {L : Type u} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    [IsAtomistic L] [FiniteDimensionalOrder L] [Nontrivial L] :
    _root_.IsSimpleLattice L ↔ (ProjectiveGeometry.ofLattice L).IsIrreducible :=
  let _ := wellFoundedLT_of_finiteDimensionalOrder (L := L)
  let _ := wellFoundedGT_of_finiteDimensionalOrder (L := L)
  let e := ProjectiveGeometry.subspaceOrderIso (L := L)
  let _ := ProjectiveGeometry.finiteDimensionalOrder_subspace_ofLattice (L := L)
  let _ := e.injective.nontrivial
  (isSimpleLattice_iff_of_orderIso e).trans
    (ProjectiveGeometry.isSimpleLattice_subspace_iff (ProjectiveGeometry.ofLattice L)).symm

end IsSimpleLattice

namespace ProjectiveGeometry

private lemma rank_atom_eq_one {L : Type*} [Lattice L] [OrderBot L] [IsUpperModularLattice L]
    [FiniteDimensionalOrder L] {A : L} (hA : IsAtom A) : PaperLib.Order.rank A = 1 :=
  ((PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hA.bot_covBy).2).trans
    (by rw [PaperLib.Order.rank_bot])

private lemma exists_supIndep_atoms_of_le_rank {P : Type u} {G : ProjectiveGeometry P}
    [FiniteDimensionalOrder (Subspace G)] :
    ∀ (k : ℕ) (U : Subspace G), k ≤ PaperLib.Order.rank U →
      ∃ a : Fin k → Subspace G, (∀ i, IsAtom (a i) ∧ a i ≤ U) ∧ Finset.univ.SupIndep a
  | 0, _, _ => ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp [Finset.SupIndep]⟩
  | k + 1, U, hk => by
    have hU_ne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, PaperLib.Order.rank_bot] at hk; omega
    obtain ⟨A, hA, hAU⟩ := (eq_bot_or_exists_atom_le U).resolve_left hU_ne
    have : ComplementedLattice (Subspace G) :=
      isAtomistic_iff_complemented_of_finiteDimensionalOrder.mp inferInstance
    obtain ⟨V, hAV_disj, hAV_sup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hAU
    have hadd := PaperLib.Order.isModularPair_iff_rank_add.mp
      (PaperLib.Order.isModularPair_of_isModularLattice A V)
    rw [hAV_sup, hAV_disj.eq_bot, PaperLib.Order.rank_bot, add_zero, rank_atom_eq_one hA] at hadd
    obtain ⟨a', ha'V, ha'ind⟩ := exists_supIndep_atoms_of_le_rank k V (by omega)
    refine ⟨Fin.cons A a', Fin.cases ⟨hA, hAU⟩
      (fun j ↦ ⟨(ha'V j).1, (ha'V j).2.trans (hAV_sup ▸ le_sup_right)⟩), ?_⟩
    rw [Fin.univ_succ, Finset.cons_eq_insert]; refine (Finset.supIndep_map.mpr ha'ind).insert ?_
    rw [Fin.cons_zero, Finset.sup_map]
    exact hAV_disj.mono_right (Finset.sup_le fun j _ ↦ (ha'V j).2)

private noncomputable def latticeHomOfSupIndep {P : Type u} {G : ProjectiveGeometry P} {k : ℕ}
    (a : Fin k → Subspace G) (ha : Finset.univ.SupIndep a) :
    LatticeHom (Fin k → Bool) (Subspace G) where
  toFun b := (Finset.univ.filter fun i ↦ b i = true).sup a
  map_sup' b₁ b₂ := by
    classical
    rw [show Finset.univ.filter (fun i : Fin k ↦ (b₁ ⊔ b₂) i = true) =
      Finset.univ.filter (fun i ↦ b₁ i = true) ∪ Finset.univ.filter (fun i ↦ b₂ i = true)
      from by ext i; simp [Pi.sup_apply], Finset.sup_union]
  map_inf' b₁ b₂ := by
    classical
    rw [show Finset.univ.filter (fun i : Fin k ↦ (b₁ ⊓ b₂) i = true) =
      Finset.univ.filter (fun i ↦ b₁ i = true) ∩ Finset.univ.filter (fun i ↦ b₂ i = true)
      from by ext i; simp [Pi.inf_apply],
      ha.sup_inter (Finset.filter_subset _ _) (Finset.filter_subset _ _)]

private lemma latticeHomOfSupIndep_injective {P : Type u} {G : ProjectiveGeometry P} {k : ℕ}
    {a : Fin k → Subspace G} (ha : Finset.univ.SupIndep a) (hne : ∀ i, a i ≠ ⊥) :
    Function.Injective (latticeHomOfSupIndep a ha) := fun b₁ b₂ h ↦ funext fun i ↦ by
  change (Finset.univ.filter fun j ↦ b₁ j = true).sup a =
    (Finset.univ.filter fun j ↦ b₂ j = true).sup a at h
  have h1 := (ha.le_sup_iff (Finset.filter_subset (fun j ↦ b₁ j = true) Finset.univ)
    (Finset.mem_univ i) hne).symm
  have h2 := (ha.le_sup_iff (Finset.filter_subset (fun j ↦ b₂ j = true) Finset.univ)
    (Finset.mem_univ i) hne).symm
  rw [h] at h1; have hi : b₁ i = true ↔ b₂ i = true := by simpa using h1.trans h2.symm
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all

private lemma latticeHomOfSupIndep_basis {P : Type u} {G : ProjectiveGeometry P} {k : ℕ}
    (a : Fin k → Subspace G) (ha : Finset.univ.SupIndep a) (i : Fin k) :
    latticeHomOfSupIndep a ha (fun j ↦ decide (j = i)) = a i := by
  change (Finset.univ.filter fun j ↦ decide (j = i) = true).sup a = a i
  rw [show (Finset.univ.filter fun j : Fin k ↦ decide (j = i) = true) = {i} by ext j; simp,
    Finset.sup_singleton]

/-- If `k ≤ PaperLib.Order.rank (⊤ : Subspace G)`, there exists an injective `LatticeHom` from
`Fin k → Bool` into `Subspace G`. -/
theorem exists_injective_latticeHom_bool_of_rank_ge {P : Type u} (G : ProjectiveGeometry P)
    [FiniteDimensionalOrder (Subspace G)] {k : ℕ}
    (hk : k ≤ PaperLib.Order.rank (⊤ : Subspace G)) :
    ∃ f : LatticeHom (Fin k → Bool) (Subspace G), Function.Injective f :=
  let ⟨a, ha_atom, ha_ind⟩ := exists_supIndep_atoms_of_le_rank k (⊤ : Subspace G) hk
  ⟨latticeHomOfSupIndep a ha_ind, latticeHomOfSupIndep_injective ha_ind fun i ↦ (ha_atom i).1.1⟩

/-- If `k ≤ PaperLib.Order.rank (⊤ : Subspace G)`, then `Fin k → Bool` order-embeds into
`Subspace G`. -/
theorem exists_orderEmbedding_bool_of_rank_ge {P : Type u} (G : ProjectiveGeometry P)
    [FiniteDimensionalOrder (Subspace G)] {k : ℕ}
    (hk : k ≤ PaperLib.Order.rank (⊤ : Subspace G)) :
    Nonempty ((Fin k → Bool) ↪o Subspace G) :=
  let ⟨f, hf⟩ := exists_injective_latticeHom_bool_of_rank_ge G hk
  ⟨orderEmbeddingOfInjective f hf⟩

/-- Any order embedding `(Fin k → Bool) ↪o Subspace G` gives
`k ≤ PaperLib.Order.rank (⊤ : Subspace G)`. -/
theorem rank_ge_of_orderEmbedding_bool {P : Type u} (G : ProjectiveGeometry P)
    [FiniteDimensionalOrder (Subspace G)] {k : ℕ} (e : (Fin k → Bool) ↪o Subspace G) :
    k ≤ PaperLib.Order.rank (⊤ : Subspace G) := by
  let s : LTSeries (Fin k → Bool) :=
    { length := k, toFun := fun m i ↦ decide (i.val < m.val), step := fun m ↦ Pi.lt_def.mpr
        ⟨fun i ↦ Bool.le_iff_imp.mpr
            fun hi ↦ decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true hi)), ⟨m, by simp⟩⟩ }
  have hle : (k : WithBot ℕ∞) ≤ Order.krullDim (Subspace G) := by
    simpa [s] using Order.LTSeries.length_le_krullDim (s.map e e.strictMono)
  rw [← Subspace.coe_rank_top G] at hle; exact_mod_cast hle

private lemma rank_finset_sup_atoms_le {P : Type u} {G : ProjectiveGeometry P}
    [FiniteDimensionalOrder (Subspace G)] {ι : Type*} (s : Finset ι) (f : ι → P) :
    PaperLib.Order.rank (s.sup fun k ↦ Subspace.atomOfPoint (G := G) (f k)) ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp [PaperLib.Order.rank_bot]
  | @insert k s hks ih =>
    have hk1 := rank_atom_eq_one (Subspace.isAtom_atomOfPoint (G := G) (f k))
    have hineq := PaperLib.Order.rank_sup_add_rank_inf_le (Subspace.atomOfPoint (G := G) (f k))
      (s.sup fun j ↦ Subspace.atomOfPoint (G := G) (f j))
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hks]; omega

private lemma rank_supIndep_atoms {P : Type u} {G : ProjectiveGeometry P}
    [FiniteDimensionalOrder (Subspace G)] {ι : Type*} (s : Finset ι) (a : ι → Subspace G)
    (ha_atom : ∀ i, IsAtom (a i)) (ha_ind : s.SupIndep a) :
    PaperLib.Order.rank (s.sup a) = s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp [PaperLib.Order.rank_bot]
  | @insert k s hks ih =>
    have hdisj := (Finset.supIndep_iff_disjoint_erase.mp ha_ind k (Finset.mem_insert_self k s))
      |>.mono_right (Finset.sup_mono fun x hx ↦
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hks, Finset.mem_insert_of_mem hx⟩)
    have hadd := PaperLib.Order.isModularPair_iff_rank_add.mp
      (PaperLib.Order.isModularPair_of_isModularLattice (a k) (s.sup a))
    rw [hdisj.eq_bot, PaperLib.Order.rank_bot, add_zero, rank_atom_eq_one (ha_atom k),
      ih (ha_ind.subset (Finset.subset_insert k s))] at hadd
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hks]; omega

/-- In a finite-dimensional irreducible projective geometry `G` of Krull dimension `n + 1`, there
exists an injective `f : LatticeHom (Fin (n + 1) → Bool) (Subspace G)` and `w : Subspace G`
complementing every coordinate atom `f (fun j ↦ decide (j = i))`. -/
theorem exists_frame_of_irreducible {P : Type u} (G : ProjectiveGeometry P) (hG : G.IsIrreducible)
    [FiniteDimensionalOrder (Subspace G)] {n : ℕ}
    (hdim : Order.krullDim (Subspace G) = n + 1) :
    ∃ (f : LatticeHom (Fin (n + 1) → Bool) (Subspace G)) (w : Subspace G),
      Function.Injective f ∧ ∀ i : Fin (n + 1), IsCompl (f (fun j ↦ decide (j = i))) w := by
  have hrank_top : PaperLib.Order.rank (⊤ : Subspace G) = n + 1 := by
    have hcoe : (PaperLib.Order.rank (⊤ : Subspace G) : WithBot ℕ∞) =
        ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Subspace.coe_rank_top G, hdim]; push_cast; rfl
    exact_mod_cast WithBot.coe_injective hcoe
  obtain ⟨a, ha_atom, ha_ind⟩ := exists_supIndep_atoms_of_le_rank (n + 1) ⊤ hrank_top.ge
  have ha_top : Finset.univ.sup a = ⊤ := eq_of_le_of_not_lt le_top fun hlt ↦ by
    have hlt' := PaperLib.Order.rank_strictMono hlt
    rw [rank_supIndep_atoms _ a (fun i ↦ (ha_atom i).1) ha_ind, Finset.card_fin] at hlt'; omega
  let p : Fin (n + 1) → P := fun i ↦ (Subspace.atomEquiv G).symm ⟨a i, (ha_atom i).1⟩
  have hap : ∀ i, a i = Subspace.atomOfPoint (G := G) (p i) := fun i ↦
    (congrArg Subtype.val ((Subspace.atomEquiv G).apply_symm_apply ⟨a i, (ha_atom i).1⟩)).symm
  have hp_ne : ∀ k : Fin n, p 0 ≠ p k.succ := fun k hk ↦ (Subspace.isAtom_atomOfPoint _).1 <| by
    have hd := ha_ind.pairwiseDisjoint (Finset.mem_univ 0) (Finset.mem_univ k.succ)
      (Fin.succ_ne_zero k).symm
    simpa [Function.onFun, hap 0, hap k.succ, hk] using hd
  let q : Fin n → P := fun k ↦ Classical.choose (hG.2 (p 0) (p k.succ) (hp_ne k))
  have hq_spec := fun k : Fin n ↦ Classical.choose_spec (hG.2 (p 0) (p k.succ) (hp_ne k))
  let w : Subspace G := Finset.univ.sup fun k ↦ Subspace.atomOfPoint (G := G) (q k)
  have hrank_w : PaperLib.Order.rank w ≤ n :=
    (rank_finset_sup_atoms_le Finset.univ q).trans_eq (by simp)
  have ha_le_sup {x y : P} {k : Fin n} (hxy : x ≠ y) (hz : q k ∈ G.line x y) (hzx : q k ≠ x) :
      Subspace.atomOfPoint (G := G) y ≤ Subspace.atomOfPoint x ⊔ w := fun r hr ↦
    sup_le_sup_left (Finset.le_sup (f := fun j ↦ Subspace.atomOfPoint (G := G) (q j))
      (Finset.mem_univ k)) _ <| by
      rw [(Subspace.mem_atomOfPoint _ _).mp hr, Subspace.mem_sup_atomOfPoint,
        G.line_eq_of_mem hxy hz hzx]; exact G.mem_line_right x y
  have ha0_sup_w : a 0 ⊔ w = ⊤ := le_antisymm le_top <| ha_top ▸ Finset.sup_le
    (Fin.cases (fun _ ↦ le_sup_left) fun k _ ↦ by
      rw [hap 0, hap k.succ]; exact ha_le_sup (hp_ne k) (hq_spec k).1 (hq_spec k).2.1)
  have hai_sup_w : ∀ i : Fin (n + 1), a i ⊔ w = ⊤ := Fin.cases ha0_sup_w fun k ↦ by
    refine le_antisymm le_top (ha0_sup_w.symm.le.trans <| sup_le ?_ le_sup_right)
    rw [hap 0, hap k.succ]
    exact ha_le_sup (hp_ne k).symm (G.line_comm _ _ ▸ (hq_spec k).1) (hq_spec k).2.2
  refine ⟨latticeHomOfSupIndep a ha_ind, w,
    latticeHomOfSupIndep_injective ha_ind fun i ↦ (ha_atom i).1.1, fun i ↦ ?_⟩
  rw [latticeHomOfSupIndep_basis]
  refine ⟨(ha_atom i).1.not_le_iff_disjoint.mp fun hle ↦ ?_, codisjoint_iff.mpr (hai_sup_w i)⟩
  rw [(sup_eq_right.mpr hle).symm.trans (hai_sup_w i), hrank_top] at hrank_w; omega

end ProjectiveGeometry

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private lemma zmod_two_span_isAtom {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    IsAtom (Submodule.span (ZMod 2) {v}) := by
  refine ⟨Submodule.span_singleton_eq_bot.not.mpr hv, fun K hK ↦ ?_⟩; by_contra hbot
  obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK.le huK)
  have hc0 : c ≠ 0 := fun h ↦ hu0 (by rw [h, zero_smul] at hc; exact hc.symm)
  have hc1 : c = 1 := by fin_cases c <;> [exact (hc0 rfl).elim; rfl]
  rw [hc1, one_smul] at hc
  exact hK.ne (le_antisymm hK.le ((Submodule.span_singleton_le_iff_mem v K).mpr (hc ▸ huK)))

private lemma zmod_two_span_eq {A : Submodule (ZMod 2) (Fin 3 → ZMod 2)} (hA : IsAtom A)
    {v : Fin 3 → ZMod 2} (hv : v ∈ A) (hv0 : v ≠ 0) : A = Submodule.span (ZMod 2) {v} :=
  ((hA.le_iff_eq (Submodule.span_singleton_eq_bot.not.mpr hv0)).mp
    ((Submodule.span_singleton_le_iff_mem v A).mpr hv)).symm

/-- The Fano plane submodule lattice `Submodule (ZMod 2) (Fin 3 → ZMod 2)` has Krull
dimension `3`. -/
theorem fano_submodule_krullDim : Order.krullDim (Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 := by
  have hlen : Module.length (ZMod 2) (Fin 3 → ZMod 2) = 3 := by
    rw [Module.length_pi, Module.length_eq_one_iff.mpr inferInstance]; simp
  rw [← Module.coe_length, hlen]; rfl

/-- The Fano plane submodule lattice `Submodule (ZMod 2) (Fin 3 → ZMod 2)` is atomistic. -/
theorem fano_submodule_isAtomistic : IsAtomistic (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
  (isAtomistic_iff_complemented_of_finiteDimensionalOrder
    (L := Submodule (ZMod 2) (Fin 3 → ZMod 2))).mpr ⟨Submodule.exists_isCompl⟩

private lemma fano_submodule_nontrivial : Nontrivial (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
  ⟨⟨⊥, ⊤, fun h ↦ absurd (h ▸ (trivial : (1 : Fin 3 → ZMod 2) ∈ ⊤)) (by simp)⟩⟩

/-- The projective geometry associated to `Submodule (ZMod 2) (Fin 3 → ZMod 2)` is irreducible. -/
theorem fano_submodule_isIrreducible :
    let _ := fano_submodule_isAtomistic
    (ProjectiveGeometry.ofLattice (Submodule (ZMod 2) (Fin 3 → ZMod 2))).IsIrreducible := by
  let _ := fano_submodule_isAtomistic; have _ := fano_submodule_nontrivial
  obtain ⟨A0, hA0⟩ := IsAtomic.exists_atom (α := Submodule (ZMod 2) (Fin 3 → ZMod 2))
  refine ⟨⟨⟨A0, hA0⟩⟩, fun p q hpq ↦ ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p.property.1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot q.property.1
  have hp_eq := zmod_two_span_eq p.property hv hv0; have hq_eq := zmod_two_span_eq q.property hw hw0
  have hvw0 : v + w ≠ 0 := fun hsum ↦ hpq (Subtype.ext <| by
    rw [hp_eq, hq_eq, funext fun i ↦
      (eq_neg_of_add_eq_zero_left (congrFun hsum i)).trans (ZMod.neg_eq_self_mod_two (w i))])
  let r : {a : Submodule (ZMod 2) (Fin 3 → ZMod 2) // IsAtom a} :=
    ⟨Submodule.span (ZMod 2) {v + w}, zmod_two_span_isAtom hvw0⟩
  refine ⟨r, (Submodule.span_singleton_le_iff_mem (v + w) (p.val ⊔ q.val)).mpr
    (Submodule.mem_sup.mpr ⟨v, hv, w, hw, rfl⟩), fun hrp ↦ ?_, fun hrq ↦ ?_⟩
  · have hm : v + w ∈ p.val := congrArg Subtype.val hrp ▸ Submodule.mem_span_singleton_self (v + w)
    exact hpq (Subtype.ext ((zmod_two_span_eq p.property
        (by simpa using p.val.sub_mem hm hv) hw0).trans
      hq_eq.symm))
  · have hm : v + w ∈ q.val := congrArg Subtype.val hrq ▸ Submodule.mem_span_singleton_self (v + w)
    exact hpq (Subtype.ext ((zmod_two_span_eq q.property
        (by simpa using q.val.sub_mem hm hw) hv0).trans
      hp_eq.symm).symm)

/-- `Submodule (ZMod 2) (Fin 3 → ZMod 2)` is a simple lattice. -/
theorem fano_submodule_isSimpleLattice :
    _root_.IsSimpleLattice (Submodule (ZMod 2) (Fin 3 → ZMod 2)) :=
  let _ := fano_submodule_isAtomistic; have _ := fano_submodule_nontrivial
  IsSimpleLattice.isIrreducible_ofLattice.mpr fano_submodule_isIrreducible

/-- `Fin 2 → Bool` is atomistic. -/
theorem fin_two_bool_isAtomistic : IsAtomistic (Fin 2 → Bool) := inferInstance

/-- `Fin 2 → Bool` is not a simple lattice. -/
theorem fin_two_bool_not_isSimpleLattice : ¬ _root_.IsSimpleLattice (Fin 2 → Bool) := fun h ↦ by
  let π := Pi.evalLatticeHom (α := fun _ : Fin 2 ↦ Bool) 0
  rcases h (LatticeCon.ker π) with hbot | htop
  · have hker : LatticeCon.ker π (fun _ ↦ false) (fun i ↦ decide (i = 1)) := rfl
    rw [hbot, LatticeCon.bot_apply] at hker; simpa using congrFun hker 1
  · have hker : LatticeCon.ker π (fun _ ↦ false) (fun _ ↦ true) := by rw [htop]; trivial
    cases hker

/-- The projective geometry of atoms of `Fin 2 → Bool` is reducible. -/
theorem fin_two_bool_not_isIrreducible :
    ¬ (ProjectiveGeometry.ofLattice (Fin 2 → Bool)).IsIrreducible := fun h ↦ by
  have : FiniteDimensionalOrder (Fin 2 → Bool) :=
    Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
      ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
        ne_top_of_lt (Order.krullDim_lt_coe_iff.mpr fun s ↦ s.length_lt_card)⟩
  exact fin_two_bool_not_isSimpleLattice (IsSimpleLattice.isIrreducible_ofLattice.mpr h)

/-- The projective geometry of `Fin 2 → Bool` has two irreducible components (`Fin 2`). -/
theorem fin_two_bool_quotient_equiv :
    Nonempty (Quotient
      (ProjectiveGeometry.collinearRel (ProjectiveGeometry.ofLattice (Fin 2 → Bool))) ≃ Fin 2) := by
  let G := ProjectiveGeometry.ofLattice (Fin 2 → Bool)
  let e (k : Fin 2) : {a : Fin 2 → Bool // IsAtom a} :=
    ⟨fun i ↦ decide (i = k), Pi.isAtom_iff.mpr ⟨k, by simp, fun j hj ↦ by simp [hj]⟩⟩
  have h01 : e 1 ≠ e 0 := fun h ↦ by simpa [e] using congrFun (congrArg Subtype.val h) 0
  have hchar : ∀ p : {a : Fin 2 → Bool // IsAtom a}, p = e 0 ∨ p = e 1 := fun p ↦ by
    obtain ⟨i, hi_at, hi_ot⟩ := Pi.isAtom_iff.mp p.property
    have hp_eq : p = e i := Subtype.ext <| funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; cases h : p.val j <;> [exact (hi_at.1 h).elim; simp [e]]
      · simp [e, hj, hi_ot j hj]
    fin_cases i <;> [exact Or.inl hp_eq; exact Or.inr hp_eq]
  have hneq : ¬ G.collinearRel (e 0) (e 1) := by
    rintro (heq | ⟨r, _, _, _⟩); · exact h01 heq.symm
    rcases hchar r with rfl | rfl <;> contradiction
  let f : Quotient G.collinearRel → Fin 2 := Quotient.lift (fun p ↦ if p = e 0 then 0 else 1)
    fun p q hpq ↦ by
      rcases hchar p with rfl | rfl <;> rcases hchar q with rfl | rfl
      exacts [rfl, (hneq hpq).elim, (hneq (G.collinearRel.symm hpq)).elim, rfl]
  refine ⟨⟨f, fun k ↦ Quotient.mk G.collinearRel (e k), Quotient.ind fun p ↦ ?_, fun i ↦ by
    fin_cases i <;> simp [f, h01]⟩⟩
  rcases hchar p with rfl | rfl <;> simp [f] <;> rfl

/-- Sharpness witness: `Fin 3` is modular and finite-dimensional yet neither atomistic nor
complemented. -/
theorem fin_three_not_isAtomistic_and_not_complemented :
    ¬ IsAtomistic (Fin 3) ∧ ¬ ComplementedLattice (Fin 3) :=
  have hnc : ¬ ComplementedLattice (Fin 3) := fun ⟨h⟩ ↦ by
    obtain ⟨b, hb⟩ := h 1; fin_cases b <;>
      [exact absurd hb.sup_eq_top (by decide); exact absurd hb.inf_eq_bot (by decide);
       exact absurd hb.inf_eq_bot (by decide)]
  ⟨fun _ ↦ hnc ((isAtomistic_iff_complemented_of_wellFounded (L := Fin 3)).mp inferInstance), hnc⟩

end Order
