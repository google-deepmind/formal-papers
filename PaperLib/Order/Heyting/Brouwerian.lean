module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Brouwerian Lattices and Pseudocomplemented Semilattices

This module develops unbundled `Prop`-class formulations of pseudocomplemented meet-semilattices
(`IsPseudocomplemented`) and Brouwerian/Heyting bounded lattices (`IsHeytingLattice`), avoiding
data-carrying typeclass diamonds on existing `Lattice`/`BoundedOrder` structures while recovering
the full Heyting calculus (`pseudocompl`, `heytingImp`), distributivity, definitional-order
coherence with Mathlib's `HeytingAlgebra` (`IsHeytingLattice.toHeytingAlgebra`,
`isHeytingLattice_iff_exists_heytingAlgebra`), order-isomorphism invariance, product/function-space
closure, and separating positive and negative witnesses.

## Main declarations

- `IsPseudocomplemented`, `isPseudocomplemented_iff`, `pseudocompl`, `pseudocompl_def`,
  `le_pseudocompl_iff`, `eq_pseudocompl_iff`, `pseudocompl_unique`, `inf_pseudocompl_eq_bot`,
  `pseudocompl_inf_eq_bot`, `pseudocompl_anti`, `le_pseudocompl_pseudocompl`, `pseudocompl_bot`,
  `pseudocompl_top`, `pseudocompl_sup`, `OrderIso.isPseudocomplemented`,
  `OrderIso.isPseudocomplemented_iff`, `OrderIso.map_pseudocompl`, `Prod.instIsPseudocomplemented`,
  `Pi.instIsPseudocomplemented`: unbundled pseudocomplemented meet-semilattice calculus and closure.
- `IsHeytingLattice`, `isHeytingLattice_iff`, `heytingImp`, `heytingImp_def`,
  `le_heytingImp_iff`, `eq_heytingImp_iff`, `heytingImp_unique`, `heytingImp_inf_le`,
  `inf_heytingImp_le`, `heytingImp_mono_right`, `heytingImp_anti_left`,
  `heytingImp_bot_eq_pseudocompl`, `IsHeytingLattice.toIsPseudocomplemented`: unbundled Heyting
  lattice calculus and induced pseudocomplementation.
- `IsHeytingLattice.isDistribLattice`, `IsHeytingLattice.toDistribLattice`,
  `IsHeytingLattice.toHeytingAlgebra`, `HeytingAlgebra.toIsHeytingLattice`,
  `isHeytingLattice_iff_exists_heytingAlgebra`,
  `isHeytingLattice_iff_exists_heytingAlgebra_eq_lattice`, `OrderIso.isHeytingLattice`,
  `OrderIso.isHeytingLattice_iff`, `OrderIso.map_heytingImp`, `Prod.instIsHeytingLattice`,
  `Pi.instIsHeytingLattice`: distributivity, `HeytingAlgebra` characterization, and closure.
- `Order.fin3_isHeytingLattice`, `Order.fin3_isPseudocomplemented`, `Order.fin3_not_isCompl_one`,
  `Order.fin3_not_complementedLattice`, `Order.fin3_pseudocompl_one`, `Order.FiniteOrUniv`,
  `Order.FiniteOrUniv.not_exists_pseudocompl_singleton_zero`,
  `Order.not_isPseudocomplemented_finiteOrUniv`, `Order.not_isHeytingLattice_finiteOrUniv`:
  positive non-Boolean witness on `Fin 3` and negative bounded distributive lattice witness on
  `{S : Set ℕ // S.Finite ∨ S = Set.univ}`.

## References

* Evgeny Kuznetsov, *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for
  an infinite compact Hausdorff space $T$*, arXiv:2608.08251 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Pseudocomplemented meet-semilattices -/

/-- A meet-semilattice with bottom element `⊥` is *pseudocomplemented* if every element `a`
admits a greatest element `c` disjoint from `a` (`x ≤ c ↔ x ⊓ a = ⊥` for all `x`). -/
class IsPseudocomplemented (L : Type*) [SemilatticeInf L] [OrderBot L] : Prop where
  /-- Every element admits a pseudocomplement. -/
  exists_pseudocompl : ∀ a : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a = ⊥

export IsPseudocomplemented (exists_pseudocompl)

/-- Characterization of `IsPseudocomplemented` via existence of pseudocomplements. -/
theorem isPseudocomplemented_iff {L : Type*} [SemilatticeInf L] [OrderBot L] :
    IsPseudocomplemented L ↔ ∀ a : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a = ⊥ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- Uniqueness of pseudocomplements in any meet-semilattice with bottom element `⊥`. -/
theorem pseudocompl_unique {a c₁ c₂ : L} (h₁ : ∀ x : L, x ≤ c₁ ↔ x ⊓ a = ⊥)
    (h₂ : ∀ x : L, x ≤ c₂ ↔ x ⊓ a = ⊥) : c₁ = c₂ :=
  eq_of_forall_le_iff fun x ↦ (h₁ x).trans (h₂ x).symm

section Pseudocomplemented

variable [IsPseudocomplemented L]

/-- The pseudocomplement of an element `a` in a pseudocomplemented meet-semilattice with `⊥`. -/
noncomputable def pseudocompl (a : L) : L :=
  (IsPseudocomplemented.exists_pseudocompl a).choose

/-- Definitional unfolding of `pseudocompl`. -/
theorem pseudocompl_def (a : L) :
    pseudocompl a = (IsPseudocomplemented.exists_pseudocompl a).choose := rfl

/-- Fundamental adjunction characterizing `pseudocompl a`: `x ≤ pseudocompl a ↔ x ⊓ a = ⊥`. -/
@[simp, grind =] theorem le_pseudocompl_iff {x a : L} :
    x ≤ pseudocompl a ↔ x ⊓ a = ⊥ :=
  (IsPseudocomplemented.exists_pseudocompl a).choose_spec x

/-- Equality characterization for `pseudocompl a`. -/
theorem eq_pseudocompl_iff {a c : L} :
    c = pseudocompl a ↔ ∀ x : L, x ≤ c ↔ x ⊓ a = ⊥ :=
  ⟨fun h _ ↦ h ▸ le_pseudocompl_iff, fun h ↦ pseudocompl_unique h fun _ ↦ le_pseudocompl_iff⟩

/-- Meet with `pseudocompl a` on the right equals `⊥`. -/
@[simp] theorem inf_pseudocompl_eq_bot {a : L} : a ⊓ pseudocompl a = ⊥ := by
  rw [inf_comm]; exact le_pseudocompl_iff.mp le_rfl

/-- Meet with `pseudocompl a` on the left equals `⊥`. -/
@[simp] theorem pseudocompl_inf_eq_bot {a : L} : pseudocompl a ⊓ a = ⊥ :=
  le_pseudocompl_iff.mp le_rfl

/-- Pseudocomplementation is antitone. -/
theorem pseudocompl_anti : Antitone (pseudocompl : L → L) := fun _ _ hab ↦
  le_pseudocompl_iff.mpr <| le_bot_iff.mp <|
    (inf_le_inf_left _ hab).trans_eq pseudocompl_inf_eq_bot

/-- Every element lies below its double pseudocomplement. -/
theorem le_pseudocompl_pseudocompl {a : L} : a ≤ pseudocompl (pseudocompl a) :=
  le_pseudocompl_iff.mpr inf_pseudocompl_eq_bot

/-- Contraposition symmetry for `pseudocompl`: `a ≤ pseudocompl b ↔ b ≤ pseudocompl a`. -/
theorem le_pseudocompl_comm {a b : L} : a ≤ pseudocompl b ↔ b ≤ pseudocompl a := by
  simp only [le_pseudocompl_iff, inf_comm]

/-- Triple pseudocomplementation collapses to single pseudocomplementation. -/
@[simp] theorem pseudocompl_pseudocompl_pseudocompl (a : L) :
    pseudocompl (pseudocompl (pseudocompl a)) = pseudocompl a :=
  (pseudocompl_anti le_pseudocompl_pseudocompl).antisymm le_pseudocompl_pseudocompl

/-- Glivenko's meet-distributivity law for double pseudocomplementation. -/
theorem pseudocompl_pseudocompl_inf (a b : L) :
    pseudocompl (pseudocompl (a ⊓ b)) =
      pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) := by
  refine le_antisymm (le_inf (pseudocompl_anti (pseudocompl_anti inf_le_left))
    (pseudocompl_anti (pseudocompl_anti inf_le_right))) ?_
  rw [le_pseudocompl_iff]
  have h1 : pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) ⊓
      pseudocompl (a ⊓ b) ⊓ a ≤ pseudocompl b := by
    rw [le_pseudocompl_iff, inf_assoc]
    exact le_bot_iff.mp ((inf_le_inf_right (a ⊓ b) inf_le_right).trans_eq
      pseudocompl_inf_eq_bot)
  have h2 : pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) ⊓
      pseudocompl (a ⊓ b) ⊓ a = ⊥ := by
    refine le_bot_iff.mp ?_
    have hbb : pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) ⊓
        pseudocompl (a ⊓ b) ⊓ a ≤ pseudocompl (pseudocompl b) :=
      inf_le_left.trans (inf_le_left.trans inf_le_right)
    exact (le_inf h1 hbb).trans_eq (by rw [inf_comm]; exact pseudocompl_inf_eq_bot)
  have h3 : pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) ⊓
      pseudocompl (a ⊓ b) ≤ pseudocompl a :=
    le_pseudocompl_iff.mpr h2
  have haa : pseudocompl (pseudocompl a) ⊓ pseudocompl (pseudocompl b) ⊓
      pseudocompl (a ⊓ b) ≤ pseudocompl (pseudocompl a) :=
    inf_le_left.trans inf_le_left
  exact le_bot_iff.mp ((le_inf h3 haa).trans_eq (by rw [inf_comm]; exact pseudocompl_inf_eq_bot))

section OrderTop

variable [OrderTop L]

/-- In a bounded pseudocomplemented meet-semilattice, `pseudocompl ⊥ = ⊤`. -/
@[simp] theorem pseudocompl_bot : pseudocompl (⊥ : L) = ⊤ :=
  (eq_pseudocompl_iff.mpr fun x ↦ by simp only [le_top, inf_bot_eq]).symm

/-- In a bounded pseudocomplemented meet-semilattice, `pseudocompl ⊤ = ⊥`. -/
@[simp] theorem pseudocompl_top : pseudocompl (⊤ : L) = ⊥ :=
  (eq_pseudocompl_iff.mpr fun x ↦ by simp only [le_bot_iff, inf_top_eq]).symm

end OrderTop

end Pseudocomplemented

end SemilatticeInf

section LatticePseudocompl

variable {L : Type*} [Lattice L] [OrderBot L] [IsPseudocomplemented L]

/-- De Morgan's law for joins in any pseudocomplemented lattice (without requiring
distributivity): `pseudocompl (a ⊔ b) = pseudocompl a ⊓ pseudocompl b`. -/
@[simp] theorem pseudocompl_sup (a b : L) :
    pseudocompl (a ⊔ b) = pseudocompl a ⊓ pseudocompl b := by
  refine le_antisymm (le_inf (pseudocompl_anti le_sup_left) (pseudocompl_anti le_sup_right)) ?_
  rw [le_pseudocompl_iff, inf_comm, ← le_pseudocompl_iff]
  exact sup_le (le_pseudocompl_comm.mp inf_le_left) (le_pseudocompl_comm.mp inf_le_right)

end LatticePseudocompl

namespace OrderIso

section PseudocomplTransfer

variable {L₁ L₂ : Type*} [SemilatticeInf L₁] [OrderBot L₁] [SemilatticeInf L₂] [OrderBot L₂]

/-- Transfer `IsPseudocomplemented` forward along an order isomorphism `L₁ ≃o L₂`. -/
theorem isPseudocomplemented [IsPseudocomplemented L₁] (e : L₁ ≃o L₂) :
    IsPseudocomplemented L₂ where
  exists_pseudocompl a := ⟨e (pseudocompl (e.symm a)), fun x ↦ by
    rw [← e.symm_apply_le, le_pseudocompl_iff, ← e.symm.map_inf, ← e.symm.map_bot,
      e.symm.injective.eq_iff]⟩

/-- `IsPseudocomplemented` is invariant under order isomorphism. -/
theorem isPseudocomplemented_iff (e : L₁ ≃o L₂) :
    IsPseudocomplemented L₁ ↔ IsPseudocomplemented L₂ :=
  ⟨fun _ ↦ e.isPseudocomplemented, fun _ ↦ e.symm.isPseudocomplemented⟩

/-- Every order isomorphism between pseudocomplemented meet-semilattices preserves
`pseudocompl`. -/
@[simp, grind =] theorem map_pseudocompl [IsPseudocomplemented L₁] [IsPseudocomplemented L₂]
    (e : L₁ ≃o L₂) (a : L₁) : e (pseudocompl a) = pseudocompl (e a) := by
  refine eq_pseudocompl_iff.mpr fun y ↦ ?_
  rw [← e.symm_apply_le, le_pseudocompl_iff, ← e.injective.eq_iff, e.map_inf,
    e.apply_symm_apply, e.map_bot]

end PseudocomplTransfer

end OrderIso

namespace Prod

variable {L₁ L₂ : Type*} [SemilatticeInf L₁] [OrderBot L₁] [SemilatticeInf L₂] [OrderBot L₂]
  [IsPseudocomplemented L₁] [IsPseudocomplemented L₂]

/-- Binary product of pseudocomplemented meet-semilattices with bottom. -/
instance instIsPseudocomplemented : IsPseudocomplemented (L₁ × L₂) where
  exists_pseudocompl a := ⟨(pseudocompl a.1, pseudocompl a.2), fun x ↦ by
    simp only [Prod.le_def, Prod.ext_iff, fst_inf, snd_inf, fst_bot, snd_bot,
      le_pseudocompl_iff]⟩

@[simp, grind =] theorem fst_pseudocompl (a : L₁ × L₂) :
    (pseudocompl a).1 = pseudocompl a.1 := by
  have h : (pseudocompl a.1, pseudocompl a.2) = pseudocompl a := eq_pseudocompl_iff.mpr fun x ↦ by
    simp only [Prod.le_def, Prod.ext_iff, fst_inf, snd_inf, fst_bot, snd_bot, le_pseudocompl_iff]
  exact (congrArg Prod.fst h).symm

@[simp, grind =] theorem snd_pseudocompl (a : L₁ × L₂) :
    (pseudocompl a).2 = pseudocompl a.2 := by
  have h : (pseudocompl a.1, pseudocompl a.2) = pseudocompl a := eq_pseudocompl_iff.mpr fun x ↦ by
    simp only [Prod.le_def, Prod.ext_iff, fst_inf, snd_inf, fst_bot, snd_bot, le_pseudocompl_iff]
  exact (congrArg Prod.snd h).symm

end Prod

namespace Pi

variable {ι : Type*} {L : ι → Type*} [∀ i, SemilatticeInf (L i)] [∀ i, OrderBot (L i)]
  [∀ i, IsPseudocomplemented (L i)]

/-- Indexed product of pseudocomplemented meet-semilattices with bottom. -/
instance instIsPseudocomplemented : IsPseudocomplemented (∀ i, L i) where
  exists_pseudocompl f := ⟨fun i ↦ pseudocompl (f i), fun g ↦ by
    simp only [le_def, funext_iff, inf_apply, bot_apply, le_pseudocompl_iff]⟩

@[simp, grind =] theorem pseudocompl_apply (f : ∀ i, L i) (i : ι) :
    pseudocompl f i = pseudocompl (f i) := by
  have h : (fun j ↦ pseudocompl (f j)) = pseudocompl f := eq_pseudocompl_iff.mpr fun g ↦ by
    simp only [le_def, funext_iff, inf_apply, bot_apply, le_pseudocompl_iff]
  exact (congrFun h i).symm

end Pi

/-! ### Heyting (Brouwerian) lattices -/

/-- A bounded lattice `L` is a *Heyting lattice* (or *Brouwerian lattice*) if every pair `a, b`
admits a relative pseudocomplement `c` satisfying `x ≤ c ↔ x ⊓ a ≤ b` for all `x`. -/
class IsHeytingLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop where
  /-- Every pair admits a relative pseudocomplement. -/
  exists_himp : ∀ a b : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b

export IsHeytingLattice (exists_himp)

/-- Characterization of `IsHeytingLattice` via existence of relative pseudocomplements. -/
theorem isHeytingLattice_iff {L : Type*} [Lattice L] [BoundedOrder L] :
    IsHeytingLattice L ↔ ∀ a b : L, ∃ c : L, ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Uniqueness of relative pseudocomplements in any meet-semilattice. -/
theorem heytingImp_unique {L : Type*} [SemilatticeInf L] {a b c₁ c₂ : L}
    (h₁ : ∀ x : L, x ≤ c₁ ↔ x ⊓ a ≤ b) (h₂ : ∀ x : L, x ≤ c₂ ↔ x ⊓ a ≤ b) : c₁ = c₂ :=
  eq_of_forall_le_iff fun x ↦ (h₁ x).trans (h₂ x).symm

section HeytingLattice

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsHeytingLattice L]

/-- The relative pseudocomplement (Heyting implication) `a ⇨ b` in a Heyting lattice. -/
noncomputable def heytingImp (a b : L) : L :=
  (IsHeytingLattice.exists_himp a b).choose

/-- Definitional unfolding of `heytingImp`. -/
theorem heytingImp_def (a b : L) :
    heytingImp a b = (IsHeytingLattice.exists_himp a b).choose := rfl

/-- Fundamental residuation adjunction for `heytingImp`: `x ≤ heytingImp a b ↔ x ⊓ a ≤ b`. -/
@[simp, grind =] theorem le_heytingImp_iff {x a b : L} :
    x ≤ heytingImp a b ↔ x ⊓ a ≤ b :=
  (IsHeytingLattice.exists_himp a b).choose_spec x

/-- Equality characterization for `heytingImp a b`. -/
theorem eq_heytingImp_iff {a b c : L} :
    c = heytingImp a b ↔ ∀ x : L, x ≤ c ↔ x ⊓ a ≤ b :=
  ⟨fun h _ ↦ h ▸ le_heytingImp_iff, fun h ↦ heytingImp_unique h fun _ ↦ le_heytingImp_iff⟩

/-- Modus ponens on the left: `heytingImp a b ⊓ a ≤ b`. -/
theorem heytingImp_inf_le {a b : L} : heytingImp a b ⊓ a ≤ b :=
  le_heytingImp_iff.mp le_rfl

/-- Modus ponens on the right: `a ⊓ heytingImp a b ≤ b`. -/
theorem inf_heytingImp_le {a b : L} : a ⊓ heytingImp a b ≤ b := by
  rw [inf_comm]; exact heytingImp_inf_le

/-- `heytingImp` is monotone in its consequent. -/
theorem heytingImp_mono_right {a b₁ b₂ : L} (h : b₁ ≤ b₂) :
    heytingImp a b₁ ≤ heytingImp a b₂ :=
  le_heytingImp_iff.mpr (heytingImp_inf_le.trans h)

/-- `heytingImp` is antitone in its antecedent. -/
theorem heytingImp_anti_left {a₁ a₂ b : L} (h : a₁ ≤ a₂) :
    heytingImp a₂ b ≤ heytingImp a₁ b :=
  le_heytingImp_iff.mpr ((inf_le_inf_left _ h).trans heytingImp_inf_le)

/-- Every Heyting lattice is pseudocomplemented via `a ↦ heytingImp a ⊥`. -/
instance (priority := 100) IsHeytingLattice.toIsPseudocomplemented : IsPseudocomplemented L where
  exists_pseudocompl a := ⟨heytingImp a ⊥, fun x ↦ by
    simpa only [le_bot_iff] using (le_heytingImp_iff (x := x) (a := a) (b := ⊥))⟩

/-- In a Heyting lattice, `heytingImp a ⊥` equals `pseudocompl a`. -/
@[simp] theorem heytingImp_bot_eq_pseudocompl (a : L) :
    heytingImp a ⊥ = pseudocompl a :=
  eq_pseudocompl_iff.mpr fun _ ↦ le_heytingImp_iff.trans le_bot_iff

/-- Symmetry of the premise order in `le_heytingImp_iff`. -/
theorem le_heytingImp_comm {x a b : L} :
    x ≤ heytingImp a b ↔ a ≤ heytingImp x b := by
  simp only [le_heytingImp_iff, inf_comm]

/-- Weakening law: `b ≤ heytingImp a b`. -/
theorem le_heytingImp {a b : L} : b ≤ heytingImp a b :=
  le_heytingImp_iff.mpr inf_le_left

/-- Self-implication equals `⊤`. -/
@[simp] theorem heytingImp_self (a : L) : heytingImp a a = ⊤ :=
  top_unique (le_heytingImp_iff.mpr inf_le_right)

/-- Implication into `⊤` equals `⊤`. -/
@[simp] theorem heytingImp_top (a : L) : heytingImp a ⊤ = ⊤ :=
  top_unique (le_heytingImp_iff.mpr le_top)

/-- Implication out of `⊤` is the identity. -/
@[simp] theorem top_heytingImp (a : L) : heytingImp ⊤ a = a :=
  eq_of_forall_le_iff fun x ↦ by simp only [le_heytingImp_iff, inf_top_eq]

/-- Implication out of `⊥` equals `⊤`. -/
@[simp] theorem bot_heytingImp (a : L) : heytingImp ⊥ a = ⊤ :=
  top_unique (le_heytingImp_iff.mpr (inf_le_right.trans bot_le))

/-- Deduction theorem: `heytingImp a b = ⊤ ↔ a ≤ b`. -/
@[simp] theorem heytingImp_eq_top_iff {a b : L} : heytingImp a b = ⊤ ↔ a ≤ b := by
  rw [← top_le_iff, le_heytingImp_iff, top_inf_eq]

/-- Right meet distributivity of `heytingImp`. -/
theorem heytingImp_inf_distrib (a b c : L) :
    heytingImp a (b ⊓ c) = heytingImp a b ⊓ heytingImp a c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_heytingImp_iff, le_inf_iff]

/-- Left join-to-meet distributivity of `heytingImp`. -/
theorem sup_heytingImp_distrib (a b c : L) :
    heytingImp (a ⊔ b) c = heytingImp a c ⊓ heytingImp b c :=
  eq_of_forall_le_iff fun x ↦ by
    rw [le_inf_iff, le_heytingImp_comm, sup_le_iff]
    simp only [le_heytingImp_comm]

/-- Currying law for `heytingImp`. -/
theorem heytingImp_heytingImp (a b c : L) :
    heytingImp a (heytingImp b c) = heytingImp (a ⊓ b) c :=
  eq_of_forall_le_iff fun _ ↦ by simp only [le_heytingImp_iff, inf_assoc]

/-- Every Heyting lattice satisfies `x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem IsHeytingLattice.isDistribLattice (x y z : L) :
    x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z) := by
  have hy : y ≤ heytingImp x ((x ⊓ y) ⊔ (x ⊓ z)) :=
    le_heytingImp_iff.mpr ((inf_comm y x).le.trans le_sup_left)
  have hz : z ≤ heytingImp x ((x ⊓ y) ⊔ (x ⊓ z)) :=
    le_heytingImp_iff.mpr ((inf_comm z x).le.trans le_sup_right)
  simpa only [inf_comm x (y ⊔ z)] using le_heytingImp_iff.mp (sup_le hy hz)

/-- Non-instance `DistribLattice` structure induced by `IsHeytingLattice`. Its `toLattice` is
definitionally equal to the ambient `Lattice L`. -/
@[instance_reducible] noncomputable def IsHeytingLattice.toDistribLattice : DistribLattice L :=
  DistribLattice.ofInfSupLe IsHeytingLattice.isDistribLattice

/-- Non-instance `HeytingAlgebra` structure induced directly on top of the ambient `Lattice L`
and `BoundedOrder L` instances, so `toPartialOrder`, `toLattice`, and `toBoundedOrder` agree
definitionally with the ambient instances. -/
@[instance_reducible] noncomputable def IsHeytingLattice.toHeytingAlgebra : HeytingAlgebra L :=
  { ‹Lattice L›, ‹BoundedOrder L› with
    himp := heytingImp
    compl := fun a ↦ heytingImp a ⊥
    le_himp_iff := fun _ _ _ ↦ le_heytingImp_iff
    himp_bot := fun _ ↦ rfl }

end HeytingLattice

/-- Every Mathlib `HeytingAlgebra` is an `IsHeytingLattice`. -/
instance (priority := 100) HeytingAlgebra.toIsHeytingLattice {L : Type*} [HeytingAlgebra L] :
    IsHeytingLattice L where
  exists_himp a b := ⟨a ⇨ b, fun _ ↦ le_himp_iff⟩

section HeytingAlgebraEquiv

variable {L : Type*} [instL : Lattice L] [instB : BoundedOrder L]

/-- A bounded lattice `L` is a Heyting lattice if and only if it carries a `HeytingAlgebra`
structure whose underlying partial order equals `instL.toPartialOrder`. -/
theorem isHeytingLattice_iff_exists_heytingAlgebra :
    IsHeytingLattice L ↔
      ∃ h : HeytingAlgebra L, h.toPartialOrder = instL.toPartialOrder := by
  refine ⟨fun _ ↦ ⟨IsHeytingLattice.toHeytingAlgebra, rfl⟩, ?_⟩
  rintro ⟨h, hpo⟩
  have hle : ∀ x y : L, @LE.le L h.toLE x y ↔ x ≤ y := fun x y ↦ by
    have hle_eq : h.toLE = instL.toLE := congrArg (·.toLE) hpo
    rw [hle_eq]
  have hlat : h.toLattice = instL := Lattice.ext hle
  have hmin : ∀ x y : L, @Min.min L h.toMin x y = x ⊓ y := fun x y ↦
    congrArg (fun (lat : Lattice L) ↦ @Min.min L lat.toMin x y) hlat
  refine ⟨fun a b ↦ ⟨@HImp.himp L h.toHImp a b, fun x ↦ ?_⟩⟩
  have hadj := @le_himp_iff L h.toGeneralizedHeytingAlgebra x a b
  simpa only [hle, hmin] using hadj

/-- A bounded lattice `L` is a Heyting lattice if and only if it carries a `HeytingAlgebra`
structure matching both the ambient `Lattice L` and `BoundedOrder L` instances. -/
theorem isHeytingLattice_iff_exists_heytingAlgebra_eq_lattice :
    IsHeytingLattice L ↔
      ∃ h : HeytingAlgebra L, h.toLattice = instL ∧ HEq h.toBoundedOrder instB := by
  refine ⟨fun _ ↦ ⟨IsHeytingLattice.toHeytingAlgebra, rfl, HEq.rfl⟩, ?_⟩
  rintro ⟨h, hlat, _⟩
  exact isHeytingLattice_iff_exists_heytingAlgebra.mpr
    ⟨h, congrArg (·.toPartialOrder) hlat⟩

end HeytingAlgebraEquiv

namespace OrderIso

section HeytingTransfer

variable {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]

/-- Transfer `IsHeytingLattice` forward along an order isomorphism `L₁ ≃o L₂`. -/
theorem isHeytingLattice [IsHeytingLattice L₁] (e : L₁ ≃o L₂) : IsHeytingLattice L₂ where
  exists_himp a b := ⟨e (heytingImp (e.symm a) (e.symm b)), fun x ↦ by
    rw [← e.symm_apply_le, le_heytingImp_iff, ← e.symm.map_inf, e.symm.le_iff_le]⟩

/-- `IsHeytingLattice` is invariant under order isomorphism. -/
theorem isHeytingLattice_iff (e : L₁ ≃o L₂) :
    IsHeytingLattice L₁ ↔ IsHeytingLattice L₂ :=
  ⟨fun _ ↦ e.isHeytingLattice, fun _ ↦ e.symm.isHeytingLattice⟩

/-- Every order isomorphism between Heyting lattices preserves `heytingImp`. -/
@[simp, grind =] theorem map_heytingImp [IsHeytingLattice L₁] [IsHeytingLattice L₂]
    (e : L₁ ≃o L₂) (a b : L₁) : e (heytingImp a b) = heytingImp (e a) (e b) := by
  refine eq_heytingImp_iff.mpr fun y ↦ ?_
  rw [← e.symm_apply_le, le_heytingImp_iff, ← e.le_iff_le, e.map_inf, e.apply_symm_apply]

end HeytingTransfer

end OrderIso

namespace Prod

variable {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]
  [IsHeytingLattice L₁] [IsHeytingLattice L₂]

/-- Binary product of Heyting lattices. -/
instance instIsHeytingLattice : IsHeytingLattice (L₁ × L₂) where
  exists_himp a b := ⟨(heytingImp a.1 b.1, heytingImp a.2 b.2), fun x ↦ by
    simp only [Prod.le_def, fst_inf, snd_inf, le_heytingImp_iff]⟩

@[simp, grind =] theorem fst_heytingImp (a b : L₁ × L₂) :
    (heytingImp a b).1 = heytingImp a.1 b.1 := by
  have h : (heytingImp a.1 b.1, heytingImp a.2 b.2) = heytingImp a b :=
    eq_heytingImp_iff.mpr fun x ↦ by
      simp only [Prod.le_def, fst_inf, snd_inf, le_heytingImp_iff]
  exact (congrArg Prod.fst h).symm

@[simp, grind =] theorem snd_heytingImp (a b : L₁ × L₂) :
    (heytingImp a b).2 = heytingImp a.2 b.2 := by
  have h : (heytingImp a.1 b.1, heytingImp a.2 b.2) = heytingImp a b :=
    eq_heytingImp_iff.mpr fun x ↦ by
      simp only [Prod.le_def, fst_inf, snd_inf, le_heytingImp_iff]
  exact (congrArg Prod.snd h).symm

end Prod

namespace Pi

variable {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
  [∀ i, IsHeytingLattice (L i)]

/-- Indexed product of Heyting lattices. -/
instance instIsHeytingLattice : IsHeytingLattice (∀ i, L i) where
  exists_himp f g := ⟨fun i ↦ heytingImp (f i) (g i), fun h ↦ by
    simp only [le_def, inf_apply, le_heytingImp_iff]⟩

@[simp, grind =] theorem heytingImp_apply (f g : ∀ i, L i) (i : ι) :
    heytingImp f g i = heytingImp (f i) (g i) := by
  have h : (fun j ↦ heytingImp (f j) (g j)) = heytingImp f g :=
    eq_heytingImp_iff.mpr fun k ↦ by simp only [le_def, inf_apply, le_heytingImp_iff]
  exact (congrFun h i).symm

end Pi

/-! ### Separating positive and negative witnesses -/

namespace Order

/-- The three-element chain `Fin 3` is a Heyting lattice. -/
theorem fin3_isHeytingLattice : IsHeytingLattice (Fin 3) :=
  inferInstance

/-- The three-element chain `Fin 3` is a pseudocomplemented semilattice. -/
theorem fin3_isPseudocomplemented : IsPseudocomplemented (Fin 3) :=
  inferInstance

/-- In `Fin 3`, the middle element `1` has pseudocomplement `0`. -/
theorem fin3_pseudocompl_one : pseudocompl (1 : Fin 3) = 0 := by
  refine (eq_pseudocompl_iff.mpr fun x ↦ ?_).symm
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; have := x.isLt; omega
  rcases hx with rfl | rfl | rfl <;> decide

/-- In `Fin 3`, the middle element `1` has no Boolean complement. -/
theorem fin3_not_isCompl_one (b : Fin 3) : ¬ IsCompl (1 : Fin 3) b := by
  intro hb
  have hinf : (1 : Fin 3) ⊓ b = ⊥ := hb.inf_eq_bot
  have hsup : (1 : Fin 3) ⊔ b = ⊤ := hb.sup_eq_top
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; have := b.isLt; omega
  rcases hb' with rfl | rfl | rfl
  · exact absurd hsup (by decide)
  · exact absurd hinf (by decide)
  · exact absurd hinf (by decide)

/-- The three-element chain `Fin 3` is not a complemented (hence not Boolean) lattice. -/
theorem fin3_not_complementedLattice : ¬ ComplementedLattice (Fin 3) := fun h ↦
  let ⟨b, hb⟩ := h.exists_isCompl (1 : Fin 3)
  fin3_not_isCompl_one b hb

/-- Subsets of `α` that are either finite or equal to `Set.univ`. -/
abbrev FiniteOrUniv (α : Type*) : Type _ :=
  {S : Set α // S.Finite ∨ S = Set.univ}

namespace FiniteOrUniv

/-- `FiniteOrUniv α` is a bounded order with bottom `∅` and top `Set.univ`. -/
instance instBoundedOrder (α : Type*) : BoundedOrder (FiniteOrUniv α) :=
  Subtype.boundedOrder (Or.inl Set.finite_empty) (Or.inr rfl)

/-- Union closes `FiniteOrUniv α` under binary joins. -/
instance instMax (α : Type*) : Max (FiniteOrUniv α) :=
  ⟨fun S T ↦ ⟨S.val ⊔ T.val, by
    rcases S.property with hSf | hSu
    · rcases T.property with hTf | hTu
      · exact Or.inl (hSf.union hTf)
      · exact Or.inr (by rw [hTu]; exact Set.union_univ S.val)
    · exact Or.inr (by rw [hSu]; exact Set.univ_union T.val)⟩⟩

/-- Intersection closes `FiniteOrUniv α` under binary meets. -/
instance instMin (α : Type*) : Min (FiniteOrUniv α) :=
  ⟨fun S T ↦ ⟨S.val ⊓ T.val, by
    rcases S.property with hSf | hSu
    · exact Or.inl (hSf.subset Set.inter_subset_left)
    · rcases T.property with hTf | hTu
      · exact Or.inl (hTf.subset Set.inter_subset_right)
      · exact Or.inr (by rw [hSu, hTu]; exact Set.inter_self _)⟩⟩

@[simp, norm_cast] theorem coe_sup {α : Type*} (S T : FiniteOrUniv α) :
    ((S ⊔ T : FiniteOrUniv α) : Set α) = (S : Set α) ⊔ T := rfl

@[simp, norm_cast] theorem coe_inf {α : Type*} (S T : FiniteOrUniv α) :
    ((S ⊓ T : FiniteOrUniv α) : Set α) = (S : Set α) ⊓ T := rfl

@[simp, norm_cast] theorem coe_bot {α : Type*} :
    ((⊥ : FiniteOrUniv α) : Set α) = ∅ := rfl

@[simp, norm_cast] theorem coe_top {α : Type*} :
    ((⊤ : FiniteOrUniv α) : Set α) = Set.univ := rfl

@[norm_cast] theorem coe_le_coe {α : Type*} {S T : FiniteOrUniv α} :
    (S : Set α) ≤ T ↔ S ≤ T := Iff.rfl

@[simp, norm_cast] theorem coe_inj {α : Type*} {S T : FiniteOrUniv α} :
    (S : Set α) = T ↔ S = T := Subtype.coe_inj

/-- `FiniteOrUniv α` forms a distributive lattice under set union and intersection. -/
instance instDistribLattice (α : Type*) : DistribLattice (FiniteOrUniv α) :=
  Subtype.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

/-- A singleton subset `{a}` viewed in `Order.FiniteOrUniv α`. -/
def singleton {α : Type*} (a : α) : FiniteOrUniv α :=
  ⟨{a}, Or.inl (Set.finite_singleton a)⟩

@[simp, norm_cast] theorem coe_singleton {α : Type*} (a : α) :
    (singleton a : Set α) = {a} := rfl

/-- The singleton `{0}` admits no pseudocomplement in `Order.FiniteOrUniv ℕ`. -/
theorem not_exists_pseudocompl_singleton_zero :
    ¬ ∃ c : FiniteOrUniv ℕ, ∀ x : FiniteOrUniv ℕ, x ≤ c ↔ x ⊓ singleton 0 = ⊥ := by
  rintro ⟨c, hc⟩
  have hc0 : c ⊓ singleton 0 = ⊥ := (hc c).mp le_rfl
  have hnot0 : (0 : ℕ) ∉ (c : Set ℕ) := by
    intro h0
    have hmem : (0 : ℕ) ∈ ((c ⊓ singleton 0 : FiniteOrUniv ℕ) : Set ℕ) := ⟨h0, rfl⟩
    rw [hc0, coe_bot] at hmem
    exact hmem
  have hfin : (c : Set ℕ).Finite := by
    rcases c.property with hf | huniv
    · exact hf
    · exfalso; exact hnot0 (huniv.symm ▸ Set.mem_univ 0)
  classical
  obtain ⟨n, _, hn⟩ := Set.infinite_univ.exists_notMem_finset (insert 0 hfin.toFinset)
  have hn0 : n ≠ 0 := fun h ↦ (h ▸ hn) (Finset.mem_insert_self 0 _)
  have hnc : n ∉ (c : Set ℕ) := fun h ↦
    hn (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr h))
  have hdisj : singleton n ⊓ singleton 0 = ⊥ := by
    rw [← coe_inj, coe_inf, coe_bot, coe_singleton, coe_singleton]
    ext m
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl
    exact hn0
  have hle : singleton n ≤ c := (hc (singleton n)).mpr hdisj
  exact hnc (hle (rfl : n ∈ ({n} : Set ℕ)))

end FiniteOrUniv

/-- The bounded distributive lattice `{S : Set ℕ // S.Finite ∨ S = Set.univ}` is not
pseudocomplemented (failing at `{0}`). -/
theorem not_isPseudocomplemented_finiteOrUniv :
    ¬ IsPseudocomplemented {S : Set ℕ // S.Finite ∨ S = Set.univ} := fun h ↦
  FiniteOrUniv.not_exists_pseudocompl_singleton_zero
    (h.exists_pseudocompl (FiniteOrUniv.singleton 0))

/-- The bounded distributive lattice `{S : Set ℕ // S.Finite ∨ S = Set.univ}` is not a
Heyting lattice. -/
theorem not_isHeytingLattice_finiteOrUniv :
    ¬ IsHeytingLattice {S : Set ℕ // S.Finite ∨ S = Set.univ} := fun h ↦
  not_isPseudocomplemented_finiteOrUniv (@IsHeytingLattice.toIsPseudocomplemented _ _ _ h)

end Order
