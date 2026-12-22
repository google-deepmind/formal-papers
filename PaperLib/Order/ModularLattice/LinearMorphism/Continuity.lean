module

public import PaperLib.Order.ModularLattice.LinearMorphism.Projection
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Radical
public import TauCeti.Order.SupIndep

import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Atoms.Finite

/-!
# Upper Continuity, Essentiality, Socle, Indecomposability, and Products

Upper continuity, essential and superfluous elements, socle and radical APIs, full invariance,
complement-indecomposability, independent and Artinian/Noetherian modular decompositions,
Cartesian product projections and inclusions, and concrete sharpness witnesses.

## Main declarations

- `PaperLib.Order.IsUpperContinuous`, `PaperLib.Order.isUpperContinuous_iff`,
  `PaperLib.Order.IsUpperContinuous.inf_sSup_eq`, `PaperLib.Order.IsUpperContinuous.inf_iSup_eq`,
  `PaperLib.Order.IsUpperContinuous.of_isCompactlyGenerated`, `PaperLib.Order.IsEssential`,
  `PaperLib.Order.isEssential_iff`, `PaperLib.Order.isEssential_top`,
  `PaperLib.Order.IsEssential.inf`, `PaperLib.Order.isEssential_inf_iff`,
  `PaperLib.Order.isEssential_bot_iff`, `PaperLib.Order.IsEssentialIn`,
  `PaperLib.Order.isEssentialIn_iff_isEssential_Iic`, `PaperLib.Order.IsEssentialIn.mono`,
  `PaperLib.Order.IsSuperfluous`, `PaperLib.Order.isSuperfluous_bot`,
  `PaperLib.Order.IsSuperfluous.sup`, `PaperLib.Order.isSuperfluous_sup_iff`,
  `PaperLib.Order.isSuperfluous_top_iff`, `PaperLib.Order.socle`, `PaperLib.Order.socle_def`,
  `PaperLib.Order.socle_ne_bot_iff_exists_isAtom`, `PaperLib.Order.OrderIso.map_socle`,
  `PaperLib.Order.isEssential_socle`, `PaperLib.Order.radical_def`,
  `PaperLib.Order.le_radical_iff`, `PaperLib.Order.radical_ne_top_iff_exists_isCoatom`,
  `PaperLib.Order.isSuperfluous_radical`, `PaperLib.Order.IsFullyInvariant`,
  `PaperLib.Order.IsFullyInvariant.inf`, `PaperLib.Order.isFullyInvariant_iSup`,
  `PaperLib.Order.isFullyInvariant_sSup`, `PaperLib.Order.isFullyInvariant_socle`,
  `PaperLib.Order.IsComplementIndecomposable`, `PaperLib.Order.isSimpleOrder_iff_orderIso_bool`,
  `PaperLib.Order.OrderIso.isComplementIndecomposable_iff`.
- `PaperLib.Order.iSupIndep.le_iSup_proj_finite`, `PaperLib.Order.iSupIndep.le_iSup_proj`,
  `PaperLib.Order.IsFullyInvariant.proj_eq_inf`,
  `PaperLib.Order.IsFullyInvariant.eq_iSup_inf_finite`,
  `PaperLib.Order.IsFullyInvariant.eq_iSup_inf`,
  `PaperLib.Order.IsModularLattice.exists_finset_iSupIndep_indecomposable_of_wellFoundedLT`,
  `PaperLib.Order.IsModularLattice.exists_finset_iSupIndep_indecomposable_of_wellFoundedGT`,
  `PaperLib.Order.LinearMorphism.instIsModularLatticePi`,
  `PaperLib.Order.LinearMorphism.piProj`, `PaperLib.Order.LinearMorphism.ker_piProj`,
  `PaperLib.Order.LinearMorphism.piIncl`, `PaperLib.Order.LinearMorphism.ker_piIncl`,
  `PaperLib.Order.LinearMorphism.piProj_comp_piIncl_self`,
  `PaperLib.Order.LinearMorphism.piProj_eq_proj`,
  `PaperLib.Order.LinearMorphism.iSupIndep_piIncl_top`,
  `PaperLib.Order.LinearMorphism.iSup_piIncl_top_eq_top`,
  `PaperLib.Order.LinearMorphism.eq_iSup_piIncl`,
  `PaperLib.Order.LinearMorphism.eq_iSup_inf_piIncl_top`.
- `PaperLib.Order.Pentagon`, `PaperLib.Order.exists_not_isLinearMorphism_comp_pentagon`,
  `PaperLib.Order.Diamond`, `PaperLib.Order.exists_not_indecomposable_decomp_of_nonmodular`,
  `PaperLib.Order.isBooleanLattice_fin_two_bool`.

## References

- G. Călugăreanu, *Lattice Concepts of Module Theory*, Kluwer Academic Publishers, Dordrecht,
  2000, `doi:10.1007/978-94-015-9588-9`.
- P. Crawley and R. P. Dilworth, *Algebraic Theory of Lattices*, Prentice-Hall, Englewood Cliffs,
  NJ, 1973.
- F. Maeda and S. Maeda, *Theory of Symmetric Lattices*, Springer-Verlag, Berlin, 1970,
  `doi:10.1007/978-3-642-46248-1`.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A compendium of continuous lattices*, Springer-Verlag, Berlin, 1980,
  `doi:10.1007/978-3-642-67678-9`, ISBN 3-540-10111-X, MR614752.
* Mauricio Medina-Bárcenas, Hugo Rincón Mejía, *$\mathfrak{m}$-Baer and $\mathfrak{m}$-Rickart
  lattices*, arXiv:2204.11800 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order
section UpperContinuity
/-- A complete lattice `L` is *upper-continuous* if binary meets distribute over nonempty directed
joins. -/
class IsUpperContinuous (L : Type*) [CompleteLattice L] : Prop where
  /-- Binary meets distribute over nonempty directed suprema. -/
  inf_sSup_eq_of_directedOn :
    ∀ (a : L) {s : Set L}, s.Nonempty → DirectedOn (· ≤ ·) s → a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b

theorem isUpperContinuous_iff (L : Type*) [CompleteLattice L] :
    IsUpperContinuous L ↔
      ∀ (a : L) {s : Set L}, s.Nonempty → DirectedOn (· ≤ ·) s → a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b :=
  ⟨fun h ↦ h.inf_sSup_eq_of_directedOn, fun h ↦ ⟨h⟩⟩

section
variable {L : Type*} [CompleteLattice L] [IsUpperContinuous L]
/-- In an upper-continuous complete lattice, `a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b` for all directed `s`. -/
theorem IsUpperContinuous.inf_sSup_eq (a : L) {s : Set L} (hs : DirectedOn (· ≤ ·) s) :
    a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b := by
  rcases s.eq_empty_or_nonempty with rfl | hne <;>
    [simp; exact IsUpperContinuous.inf_sSup_eq_of_directedOn a hne hs]

theorem IsUpperContinuous.sSup_inf_eq {s : Set L} (hs : DirectedOn (· ≤ ·) s) (a : L) :
    sSup s ⊓ a = ⨆ b ∈ s, b ⊓ a := by simp_rw [inf_comm _ a, IsUpperContinuous.inf_sSup_eq a hs]

/-- In an upper-continuous complete lattice, `a ⊓ ⨆ i, f i = ⨆ i, a ⊓ f i` for nonempty
directed families. -/
theorem IsUpperContinuous.inf_iSup_eq {ι : Type*} [Nonempty ι] (a : L) {f : ι → L}
    (hf : Directed (· ≤ ·) f) : a ⊓ ⨆ i, f i = ⨆ i, a ⊓ f i := by
  rw [iSup, IsUpperContinuous.inf_sSup_eq_of_directedOn a (Set.range_nonempty f)
    hf.directedOn_range, iSup_range]

theorem IsUpperContinuous.iSup_inf_eq {ι : Type*} [Nonempty ι] {f : ι → L}
    (hf : Directed (· ≤ ·) f) (a : L) : (⨆ i, f i) ⊓ a = ⨆ i, f i ⊓ a := by
  simp_rw [inf_comm _ a, IsUpperContinuous.inf_iSup_eq a hf]
end

/-- Every compactly generated complete lattice is upper-continuous. -/
instance IsUpperContinuous.of_isCompactlyGenerated (L : Type*) [CompleteLattice L]
    [IsCompactlyGenerated L] : IsUpperContinuous L where
  inf_sSup_eq_of_directedOn _ _ _ hs := hs.inf_sSup_eq
end UpperContinuity

section EssentialAndSuperfluous
section Essential
variable {L : Type*} [Lattice L] [OrderBot L]
/-- An element `e : L` is *essential* in `L` if `e ⊓ b = ⊥ → b = ⊥` for all `b : L`. -/
@[expose] def IsEssential (e : L) : Prop := ∀ b : L, e ⊓ b = ⊥ → b = ⊥

theorem isEssential_def (e : L) : IsEssential e = ∀ b : L, e ⊓ b = ⊥ → b = ⊥ := rfl

@[grind =] theorem isEssential_iff (e : L) :
    IsEssential e ↔ ∀ b : L, e ⊓ b = ⊥ → b = ⊥ := Iff.rfl

theorem IsEssential.mono {e₁ e₂ : L} (he : IsEssential e₁) (h : e₁ ≤ e₂) : IsEssential e₂ :=
  fun b hb ↦ he b (bot_unique (hb ▸ inf_le_inf_right b h))

theorem IsEssential.inf {e₁ e₂ : L} (h₁ : IsEssential e₁) (h₂ : IsEssential e₂) :
    IsEssential (e₁ ⊓ e₂) := fun b hb ↦ h₂ b (h₁ (e₂ ⊓ b) (by rwa [← inf_assoc]))

theorem isEssential_inf_iff {e₁ e₂ : L} :
    IsEssential (e₁ ⊓ e₂) ↔ IsEssential e₁ ∧ IsEssential e₂ :=
  ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.inf h₂⟩

theorem isEssential_bot_iff : IsEssential (⊥ : L) ↔ Subsingleton L := by
  rw [isEssential_iff, subsingleton_iff_forall_eq (⊥ : L)]; simp

/-- An element `a : L` is *essential in `[⊥, c]`* if `a ≤ c` and `a ⊓ b = ⊥ → b = ⊥` for `b ≤ c`. -/
@[expose] def IsEssentialIn (a c : L) : Prop := a ≤ c ∧ ∀ b : L, b ≤ c → a ⊓ b = ⊥ → b = ⊥

theorem isEssentialIn_def (a c : L) :
    IsEssentialIn a c = (a ≤ c ∧ ∀ b : L, b ≤ c → a ⊓ b = ⊥ → b = ⊥) := rfl

@[grind =] theorem isEssentialIn_iff (a c : L) :
    IsEssentialIn a c ↔ a ≤ c ∧ ∀ b : L, b ≤ c → a ⊓ b = ⊥ → b = ⊥ := Iff.rfl

theorem isEssentialIn_iff_isEssential_Iic {a c : L} (hac : a ≤ c) :
    IsEssentialIn a c ↔ IsEssential (⟨a, hac⟩ : Set.Iic c) :=
  ⟨fun h ⟨b, hbc⟩ hb ↦ Subtype.ext (h.2 b hbc (congrArg Subtype.val hb)),
   fun h ↦ ⟨hac, fun b hbc hb ↦ congrArg Subtype.val (h ⟨b, hbc⟩ (Subtype.ext hb))⟩⟩

theorem IsEssentialIn.mono {a₁ a₂ c : L} (h : IsEssentialIn a₁ c) (ha : a₁ ≤ a₂) (hac : a₂ ≤ c) :
    IsEssentialIn a₂ c := ⟨hac, fun b hbc hb ↦ h.2 b hbc (bot_unique (hb ▸ inf_le_inf_right b ha))⟩

theorem IsEssentialIn.mono_right {a c₁ c₂ : L} (h : IsEssentialIn a c₂) (ha : a ≤ c₁)
    (hc : c₁ ≤ c₂) : IsEssentialIn a c₁ := ⟨ha, fun b hbc hb ↦ h.2 b (hbc.trans hc) hb⟩

theorem IsEssentialIn.of_isEssential {a c : L} (ha : IsEssential a) (hac : a ≤ c) :
    IsEssentialIn a c := ⟨hac, fun b _ hb ↦ ha b hb⟩
end Essential

theorem isEssential_top {L : Type*} [Lattice L] [BoundedOrder L] : IsEssential (⊤ : L) :=
  fun _ hb ↦ by simpa using hb

section Superfluous
variable {L : Type*} [Lattice L] [OrderTop L]

/-- An element `s : L` is *superfluous* in `L` if `s ⊔ b = ⊤ → b = ⊤` for all `b : L`. -/
@[expose] def IsSuperfluous (s : L) : Prop := ∀ b : L, s ⊔ b = ⊤ → b = ⊤

theorem isSuperfluous_def (s : L) : IsSuperfluous s = ∀ b : L, s ⊔ b = ⊤ → b = ⊤ := rfl

@[grind =] theorem isSuperfluous_iff (s : L) :
    IsSuperfluous s ↔ ∀ b : L, s ⊔ b = ⊤ → b = ⊤ := Iff.rfl

private theorem isSuperfluous_iff_isEssential_toDual (s : L) :
    IsSuperfluous s ↔ IsEssential (OrderDual.toDual s) := Iff.rfl

theorem IsSuperfluous.mono {s₁ s₂ : L} (hs : IsSuperfluous s₂) (h : s₁ ≤ s₂) : IsSuperfluous s₁ :=
  IsEssential.mono (L := Lᵒᵈ) hs (OrderDual.toDual_le_toDual.mpr h)

theorem IsSuperfluous.sup {s₁ s₂ : L} (h₁ : IsSuperfluous s₁) (h₂ : IsSuperfluous s₂) :
    IsSuperfluous (s₁ ⊔ s₂) := IsEssential.inf (L := Lᵒᵈ) h₁ h₂

theorem isSuperfluous_sup_iff {s₁ s₂ : L} :
    IsSuperfluous (s₁ ⊔ s₂) ↔ IsSuperfluous s₁ ∧ IsSuperfluous s₂ :=
  ⟨fun h ↦ ⟨h.mono le_sup_left, h.mono le_sup_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.sup h₂⟩

theorem isSuperfluous_top_iff : IsSuperfluous (⊤ : L) ↔ Subsingleton L := by
  rw [isSuperfluous_iff_isEssential_toDual]
  exact isEssential_bot_iff.trans OrderDual.toDual.subsingleton_congr
end Superfluous

theorem isSuperfluous_bot {L : Type*} [Lattice L] [BoundedOrder L] : IsSuperfluous (⊥ : L) :=
  fun _ hb ↦ by simpa using hb

end EssentialAndSuperfluous

section SocleAndRadical

/-- The *socle* of a complete lattice `L` is the supremum of all atoms of `L`. -/
@[expose] def socle (L : Type*) [CompleteLattice L] : L := sSup {a : L | IsAtom a}

theorem socle_def (L : Type*) [CompleteLattice L] : socle L = sSup {a : L | IsAtom a} := rfl

theorem le_socle_of_isAtom {L : Type*} [CompleteLattice L] {a : L} (ha : IsAtom a) :
    a ≤ socle L := le_sSup ha

theorem socle_le_iff {L : Type*} [CompleteLattice L] {x : L} :
    socle L ≤ x ↔ ∀ a : L, IsAtom a → a ≤ x := sSup_le_iff

theorem socle_ne_bot_iff_exists_isAtom (L : Type*) [CompleteLattice L] :
    socle L ≠ ⊥ ↔ ∃ a : L, IsAtom a := by
  rw [socle_def, ne_eq, sSup_eq_bot]; push Not
  exact ⟨fun ⟨a, ha, _⟩ ↦ ⟨a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha, ha.ne_bot⟩⟩

/-- In an atomic complete lattice, `PaperLib.Order.socle L` is essential in `L`. -/
theorem isEssential_socle (L : Type*) [CompleteLattice L] [IsAtomic L] : IsEssential (socle L) := by
  intro b hb; by_contra hne
  obtain ⟨a, ha, hab⟩ := (eq_bot_or_exists_atom_le b).resolve_left hne
  exact ha.ne_bot (le_bot_iff.mp (hb ▸ le_inf (le_socle_of_isAtom ha) hab))

/-- An order isomorphism of complete lattices preserves the socle. -/
theorem OrderIso.map_socle {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (e : L ≃o L') : e (socle L) = socle L' := by
  rw [socle_def, socle_def, map_sSup]; congr 1; ext y
  refine ⟨?_, fun hy ↦ ⟨e.symm y, (e.symm.isAtom_iff y).mpr hy, e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩; exact (e.isAtom_iff x).mpr hx

theorem radical_def (L : Type*) [Preorder L] [OrderTop L] [InfSet L] :
    _root_.Order.radical L = ⨅ c ∈ {H : L | IsCoatom H}, c := rfl

theorem le_radical_iff {L : Type*} [CompleteLattice L] {x : L} :
    x ≤ _root_.Order.radical L ↔ ∀ c : L, IsCoatom c → x ≤ c := by
  simp [radical_def]

theorem radical_ne_top_iff_exists_isCoatom (L : Type*) [CompleteLattice L] :
    _root_.Order.radical L ≠ ⊤ ↔ ∃ c : L, IsCoatom c := by
  rw [radical_def, ne_eq, iInf_eq_top]; simp only [iInf_eq_top, Set.mem_ofPred_eq]; push Not
  exact ⟨fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc, hc.ne_top⟩⟩

/-- In a coatomic complete lattice, `Order.radical L` is superfluous in `L`. -/
theorem isSuperfluous_radical (L : Type*) [CompleteLattice L] [IsCoatomic L] :
    IsSuperfluous (_root_.Order.radical L) :=
  fun b hb ↦ _root_.Order.radical_nongenerating (sup_comm b (_root_.Order.radical L) ▸ hb)

end SocleAndRadical

section FullInvariance
section Bounded
variable {L : Type*} [Lattice L] [BoundedOrder L]
/-- An element `x : L` is *fully invariant* if `φ x ≤ x` for every linear endomorphism `φ`. -/
@[expose] def IsFullyInvariant (x : L) : Prop := ∀ φ : LinearMorphism L L, φ x ≤ x

theorem isFullyInvariant_def (x : L) :
    IsFullyInvariant x = ∀ φ : LinearMorphism L L, φ x ≤ x := rfl

@[grind =] theorem isFullyInvariant_iff (x : L) :
    IsFullyInvariant x ↔ ∀ φ : LinearMorphism L L, φ x ≤ x := Iff.rfl

theorem isFullyInvariant_bot : IsFullyInvariant (⊥ : L) := fun φ ↦ by rw [φ.map_bot]

theorem isFullyInvariant_top : IsFullyInvariant (⊤ : L) := fun _ ↦ le_top

theorem IsFullyInvariant.inf {x y : L} (hx : IsFullyInvariant x) (hy : IsFullyInvariant y) :
    IsFullyInvariant (x ⊓ y) :=
  fun φ ↦ le_inf ((φ.monotone inf_le_left).trans (hx φ)) ((φ.monotone inf_le_right).trans (hy φ))
end Bounded
section Complete
variable {L : Type*} [CompleteLattice L]
theorem isFullyInvariant_iSup {ι : Sort*} {f : ι → L} (hf : ∀ i, IsFullyInvariant (f i)) :
    IsFullyInvariant (⨆ i, f i) := fun φ ↦ by rw [φ.map_iSup]; exact iSup_mono fun i ↦ hf i φ

theorem isFullyInvariant_sSup {s : Set L} (hs : ∀ x ∈ s, IsFullyInvariant x) :
    IsFullyInvariant (sSup s) := fun φ ↦ by
  rw [φ.map_sSup]; exact sSup_le fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ (hs x hx φ).trans (le_sSup hx)

theorem isFullyInvariant_iInf {ι : Sort*} {f : ι → L} (hf : ∀ i, IsFullyInvariant (f i)) :
    IsFullyInvariant (⨅ i, f i) :=
  fun φ ↦ le_iInf fun i ↦ (φ.monotone (iInf_le f i)).trans (hf i φ)

theorem isFullyInvariant_sInf {s : Set L} (hs : ∀ x ∈ s, IsFullyInvariant x) :
    IsFullyInvariant (sInf s) :=
  fun φ ↦ le_sInf fun x hx ↦ (φ.monotone (sInf_le hx)).trans (hs x hx φ)
end Complete

/-- In a complete modular lattice, `PaperLib.Order.socle L` is fully invariant. -/
theorem isFullyInvariant_socle (L : Type*) [CompleteLattice L]
    [IsModularLattice L] : IsFullyInvariant (socle L) := by
  intro φ; rw [socle_def, φ.map_sSup]; refine sSup_le ?_; rintro _ ⟨a, ha, rfl⟩
  by_cases hker : a ≤ φ.ker
  · rw [φ.apply_eq_bot_iff.mpr hker]; exact bot_le
  · have hinf : a ⊓ φ.ker = ⊥ :=
      ha.lt_iff.mp (lt_of_le_of_ne inf_le_left fun heq ↦ hker (heq ▸ inf_le_right))
    have hcov : φ.ker ⋖ a ⊔ φ.ker := covBy_sup_of_inf_covBy_left (hinf ▸ (bot_covBy_iff.mpr ha))
    have hat_iic : IsAtom (φ.overline ⟨a ⊔ φ.ker, le_sup_right⟩) :=
      (φ.overline.isAtom_iff _).mpr (Set.Ici.isAtom_iff.mpr hcov)
    exact le_socle_of_isAtom <| by
      simpa only [LinearMorphism.coe_overline_apply, φ.map_sup_ker] using hat_iic.of_isAtom_coe_Iic

end FullInvariance

section ComplementIndecomposable

/-- A bounded lattice `L` is *complement-indecomposable* if it is nontrivial and every
complementary pair `(a, b)` satisfies `a = ⊥ ∨ b = ⊥`. -/
@[expose] def IsComplementIndecomposable (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  Nontrivial L ∧ ∀ a b : L, IsCompl a b → a = ⊥ ∨ b = ⊥

theorem isComplementIndecomposable_def (L : Type*) [Lattice L] [BoundedOrder L] :
    IsComplementIndecomposable L =
      (Nontrivial L ∧ ∀ a b : L, IsCompl a b → a = ⊥ ∨ b = ⊥) := rfl

theorem isComplementIndecomposable_iff (L : Type*) [Lattice L] [BoundedOrder L] :
    IsComplementIndecomposable L ↔ Nontrivial L ∧ ∀ a b : L, IsCompl a b → a = ⊥ ∨ b = ⊥ := Iff.rfl

/-- A bounded partial order is simple iff it is order-isomorphic to `Bool`. -/
theorem isSimpleOrder_iff_orderIso_bool (L : Type*) [PartialOrder L] [BoundedOrder L] :
    IsSimpleOrder L ↔ Nonempty (L ≃o Bool) :=
  ⟨fun _ ↦ by classical exact ⟨IsSimpleOrder.orderIsoBool⟩, fun ⟨e⟩ ↦ e.isSimpleOrder⟩

/-- An order isomorphism between bounded lattices preserves complement-indecomposability. -/
theorem OrderIso.isComplementIndecomposable_iff {L L' : Type*} [Lattice L] [BoundedOrder L]
    [Lattice L'] [BoundedOrder L'] (e : L ≃o L') :
    IsComplementIndecomposable L ↔ IsComplementIndecomposable L' := by
  refine ⟨fun ⟨hn, hc⟩ ↦ ⟨?_, fun a' b' hab' ↦ ?_⟩, fun ⟨hn, hc⟩ ↦ ⟨?_, fun a b hab ↦ ?_⟩⟩
  · let _ := hn; exact e.symm.toEquiv.nontrivial
  · exact (hc (e.symm a') (e.symm b') ((e.symm.isCompl_iff (x := a') (y := b')).mp hab')).imp
      (fun ha ↦ by simpa using congrArg e ha) (fun hb ↦ by simpa using congrArg e hb)
  · let _ := hn; exact e.toEquiv.nontrivial
  · exact (hc (e a) (e b) ((e.isCompl_iff (x := a) (y := b)).mp hab)).imp
      (fun ha ↦ by simpa using congrArg e.symm ha) (fun hb ↦ by simpa using congrArg e.symm hb)

/-- Every two-element simple lattice is complement-indecomposable. -/
theorem IsSimpleOrder.isComplementIndecomposable (L : Type*) [Lattice L] [BoundedOrder L]
    [IsSimpleOrder L] : IsComplementIndecomposable L := ⟨inferInstance, fun a _ hab ↦ by
  rcases eq_bot_or_eq_top a with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (eq_bot_of_isCompl_top hab.symm)⟩

theorem IsComplementIndecomposable.isSimpleOrder_of_complementedLattice {L : Type*} [Lattice L]
    [BoundedOrder L] [ComplementedLattice L] : IsComplementIndecomposable L ↔ IsSimpleOrder L := by
  refine ⟨fun ⟨hn, hc⟩ ↦ { toNontrivial := hn, eq_bot_or_eq_top := fun a ↦ ?_ },
    fun _ ↦ IsSimpleOrder.isComplementIndecomposable L⟩
  obtain ⟨b, hab⟩ := exists_isCompl a
  rcases hc a b hab with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (eq_top_of_isCompl_bot hab)]

end ComplementIndecomposable

section IndependentDecomposition

private lemma finset_le_sup_sup_erase_inf {ι L : Type*} [Lattice L] [OrderBot L]
    [IsModularLattice L] [DecidableEq ι] (s : Finset ι) (a : ι → L) {x : L}
    (hx : x ≤ s.sup a) : x ≤ s.sup fun i ↦ (x ⊔ (s.erase i).sup a) ⊓ a i := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using hx
  | insert k t hkt ih =>
    have hx' : x ≤ a k ⊔ t.sup a := by rwa [← Finset.sup_insert]
    let y : L := t.sup a; let x₁ : L := (x ⊔ y) ⊓ a k; let x₂ : L := (x ⊔ a k) ⊓ y
    have hx₁_sup : x₁ ⊔ y = x ⊔ y := by
      rw [sup_comm x₁ y]; change y ⊔ ((x ⊔ y) ⊓ a k) = x ⊔ y
      rw [inf_comm (x ⊔ y) (a k), ← sup_inf_assoc_of_le (a k) le_sup_right, sup_comm y (a k),
        inf_eq_right.mpr (sup_le hx' le_sup_right)]
    have hx_le : x ≤ x₁ ⊔ x₂ := by
      refine (le_inf (le_sup_left : x ≤ x ⊔ y) (le_sup_left : x ≤ x ⊔ a k)).trans_eq ?_
      rw [← hx₁_sup, sup_inf_assoc_of_le y (inf_le_right.trans le_sup_right), inf_comm y]
    let f := fun i ↦ (x ⊔ ((insert k t).erase i).sup a) ⊓ a i
    have hk_term : x₁ ≤ (insert k t).sup f :=
      (show f k = x₁ from by dsimp [f, x₁]; rw [Finset.erase_insert hkt]) ▸
        Finset.le_sup (Finset.mem_insert_self k t)
    have ht_terms : (t.sup fun i ↦ (x₂ ⊔ (t.erase i).sup a) ⊓ a i) ≤ (insert k t).sup f := by
      refine Finset.sup_le fun i hi ↦ ?_
      have he : ((insert k t).erase i).sup a = a k ⊔ (t.erase i).sup a := by
        rw [Finset.erase_insert_of_ne (fun h ↦ hkt (by subst h; exact hi)), Finset.sup_insert]
      exact (inf_le_inf_right (a i) (sup_le (inf_le_left.trans (sup_le_sup_left
        (he ▸ le_sup_left) x)) (le_sup_of_le_right (he ▸ le_sup_right)))).trans
        (Finset.le_sup (f := f) (Finset.mem_insert_of_mem hi))
    exact hx_le.trans (sup_le hk_term ((ih inf_le_right).trans ht_terms))

/-- Projection bound for a finite independent spanning family in a complete modular lattice. -/
theorem iSupIndep.le_iSup_proj_finite {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    [Finite ι] {a : ι → L} (hind : iSupIndep a) (htop : ⨆ i, a i = ⊤) (x : L) :
    x ≤ ⨆ i, LinearMorphism.proj (a i) (⨆ (j) (_ : j ≠ i), a j)
      (hind.isCompl_biSup_ne htop i) x := by
  classical
  let _ := Fintype.ofFinite ι
  have hsup : (Finset.univ : Finset ι).sup a = ⊤ := by simpa [Finset.sup_eq_iSup] using htop
  refine (finset_le_sup_sup_erase_inf _ a (hsup ▸ le_top : x ≤ _)).trans
    (Finset.sup_le fun i _ ↦ ?_)
  have he : ((Finset.univ : Finset ι).erase i).sup a = ⨆ (j) (_ : j ≠ i), a j := by
    simp [Finset.sup_eq_iSup]
  rw [he, ← LinearMorphism.proj_apply (a i) _ (hind.isCompl_biSup_ne htop i) x]
  exact le_iSup (fun i ↦ LinearMorphism.proj (a i) _ (hind.isCompl_biSup_ne htop i) x) i

/-- Projection bound for an arbitrary independent spanning family in an upper-continuous complete
modular lattice. -/
theorem iSupIndep.le_iSup_proj {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsUpperContinuous L] {a : ι → L} (hind : iSupIndep a) (htop : ⨆ i, a i = ⊤) (x : L) :
    x ≤ ⨆ i, LinearMorphism.proj (a i) (⨆ (j) (_ : j ≠ i), a j)
      (hind.isCompl_biSup_ne htop i) x := by
  classical
  let D : Set L := Set.range fun s : Finset ι ↦ s.sup a
  have hD_dir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨(s ∪ t).sup a, ⟨s ∪ t, rfl⟩, Finset.sup_mono Finset.subset_union_left,
      Finset.sup_mono Finset.subset_union_right⟩
  have hD_sup : sSup D = ⊤ :=
    top_unique (htop ▸ iSup_le fun i ↦ le_sSup_of_le ⟨{i}, Finset.sup_singleton⟩ le_rfl)
  have hx_eq : x = ⨆ b ∈ D, x ⊓ b := by
    calc x = x ⊓ sSup D := by rw [hD_sup, inf_top_eq]
      _ = ⨆ b ∈ D, x ⊓ b :=
        IsUpperContinuous.inf_sSup_eq_of_directedOn x (Set.range_nonempty _) hD_dir
  refine le_trans hx_eq.le (iSup₂_le ?_); rintro _ ⟨s, rfl⟩
  refine (finset_le_sup_sup_erase_inf s a (inf_le_right : x ⊓ s.sup a ≤ s.sup a)).trans
    (Finset.sup_le fun i _ ↦ le_trans ?_ (le_iSup (fun i ↦ LinearMorphism.proj (a i)
      (⨆ (j) (_ : j ≠ i), a j) (hind.isCompl_biSup_ne htop i) x) i))
  rw [LinearMorphism.proj_apply]
  exact inf_le_inf_right (a i) (sup_le (inf_le_left.trans le_sup_left) (le_sup_of_le_right
    (Finset.sup_le fun j hj ↦ le_iSup₂ (f := fun k _ ↦ a k) j (Finset.ne_of_mem_erase hj))))

/-- Every fully invariant element `x` satisfies `π_{a, a'}(x) = x ⊓ a`. -/
theorem IsFullyInvariant.proj_eq_inf {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {x a a' : L} (hx : IsFullyInvariant x) (ha : IsCompl a a') :
    LinearMorphism.proj a a' ha x = x ⊓ a :=
  le_antisymm (le_inf (hx (LinearMorphism.proj a a' ha)) inf_le_right)
    (by rw [LinearMorphism.proj_apply]; exact le_inf (inf_le_left.trans le_sup_left) inf_le_right)

/-- Exact decomposition `x = ⨆ i, x ⊓ a i` for a fully invariant element (finite case). -/
theorem IsFullyInvariant.eq_iSup_inf_finite {ι L : Type*} [CompleteLattice L]
    [IsModularLattice L] [Finite ι] {a : ι → L} (hind : iSupIndep a) (htop : ⨆ i, a i = ⊤)
    {x : L} (hx : IsFullyInvariant x) : x = ⨆ i, x ⊓ a i := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  simpa only [hx.proj_eq_inf (hind.isCompl_biSup_ne htop _)] using
    iSupIndep.le_iSup_proj_finite hind htop x

/-- Exact decomposition `x = ⨆ i, x ⊓ a i` for a fully invariant element (upper-continuous). -/
theorem IsFullyInvariant.eq_iSup_inf {ι L : Type*} [CompleteLattice L] [IsModularLattice L]
    [IsUpperContinuous L] {a : ι → L} (hind : iSupIndep a) (htop : ⨆ i, a i = ⊤)
    {x : L} (hx : IsFullyInvariant x) : x = ⨆ i, x ⊓ a i := by
  refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
  simpa only [hx.proj_eq_inf (hind.isCompl_biSup_ne htop _)] using
    iSupIndep.le_iSup_proj hind htop x

private def FinDecomposable {L : Type*} [CompleteLattice L] (z : L) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L),
    iSupIndep a ∧ (⨆ i, a i = z) ∧ ∀ i, IsComplementIndecomposable (Set.Iic (a i))

private lemma finDecomposable_bot {L : Type*} [CompleteLattice L] : FinDecomposable (⊥ : L) :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩

private lemma finDecomposable_sup {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {u v : L} (huv : Disjoint u v) (hu : FinDecomposable u) (hv : FinDecomposable v) :
    FinDecomposable (u ⊔ v) := by
  rcases hu with ⟨n, a, ha, hau, haind⟩; rcases hv with ⟨m, b, hb, hbv, hbind⟩
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨n + m, Sum.elim a b ∘ e, (ha.sum_elim hb (by rw [hau, hbv]; exact huv)).comp e.injective,
    by change ⨆ i, Sum.elim a b (e i) = u ⊔ v
       rw [Function.Surjective.iSup_comp e.surjective (Sum.elim a b), iSup_sum]
       simp only [Sum.elim_inl, Sum.elim_inr, hau, hbv],
    fun k ↦ by change IsComplementIndecomposable (Set.Iic (Sum.elim a b (e k)))
               cases hk : e k <;> [exact haind _; exact hbind _]⟩

private lemma not_finDecomposable_split {L : Type*} [CompleteLattice L]
    {y : L} (hy : ¬ FinDecomposable y) :
    ∃ u v : L, u ≠ ⊥ ∧ v ≠ ⊥ ∧ Disjoint u v ∧ u ⊔ v = y := by
  have hy_ne : y ≠ ⊥ := fun h ↦ hy (h ▸ finDecomposable_bot)
  have hnt : Nontrivial (Set.Iic y) := ⟨⟨⊥, ⊤, fun h ↦ hy_ne (Subtype.ext_iff.mp h).symm⟩⟩
  have hnot_ind : ¬ ∀ a b : Set.Iic y, IsCompl a b → a = ⊥ ∨ b = ⊥ := fun h ↦
    hy ⟨1, fun _ ↦ y, iSupIndep_subsingleton _, by simp, fun _ ↦ ⟨hnt, h⟩⟩
  push Not at hnot_ind; obtain ⟨u', v', huv', hu', hv'⟩ := hnot_ind
  obtain ⟨hdisj, hsup⟩ := Set.Iic.isCompl_iff.mp huv'
  exact ⟨u'.val, v'.val, fun h ↦ hu' (Subtype.ext h), fun h ↦ hv' (Subtype.ext h), hdisj, hsup⟩

/-- **Artinian modular decomposition**: every complete Artinian (`WellFoundedLT`) modular
lattice `L` splits as a finite independent join of complement-indecomposable initial intervals. -/
theorem IsModularLattice.exists_finset_iSupIndep_indecomposable_of_wellFoundedLT
    (L : Type*) [CompleteLattice L] [IsModularLattice L] [WellFoundedLT L] :
    ∃ (n : ℕ) (a : Fin n → L),
      iSupIndep a ∧ (⨆ i, a i = ⊤) ∧ ∀ i, IsComplementIndecomposable (Set.Iic (a i)) := by
  have hall : ∀ z : L, FinDecomposable z := fun z ↦ by
    induction z using WellFoundedLT.induction with
    | ind z ih =>
      by_contra hz; obtain ⟨u, v, hu_ne, hv_ne, huv, rfl⟩ := not_finDecomposable_split hz
      have hu : u < u ⊔ v :=
        le_sup_left.lt_of_ne fun h ↦ hv_ne (huv.symm.eq_bot_of_le (h.ge.trans' le_sup_right))
      have hv : v < u ⊔ v :=
        le_sup_right.lt_of_ne fun h ↦ hu_ne (huv.eq_bot_of_le (h.ge.trans' le_sup_left))
      exact hz (finDecomposable_sup huv (ih u hu) (ih v hv))
  exact hall ⊤

/-- **Noetherian modular decomposition**: every complete Noetherian (`WellFoundedGT`) modular
lattice `L` splits as a finite independent join of complement-indecomposable initial intervals. -/
theorem IsModularLattice.exists_finset_iSupIndep_indecomposable_of_wellFoundedGT
    (L : Type*) [CompleteLattice L] [IsModularLattice L] [WellFoundedGT L] :
    ∃ (n : ℕ) (a : Fin n → L),
      iSupIndep a ∧ (⨆ i, a i = ⊤) ∧ ∀ i, IsComplementIndecomposable (Set.Iic (a i)) := by
  by_contra htop
  let T : Set L := {s : L | ∃ y : L, IsCompl s y ∧ ¬ FinDecomposable y}
  obtain ⟨s, ⟨y, hsy, hy_nd⟩, hs_max⟩ := wellFounded_gt.has_min T ⟨⊥, ⊤, isCompl_bot_top, htop⟩
  obtain ⟨u, v, hu_ne, hv_ne, huv, rfl⟩ := not_finDecomposable_split hy_nd
  have step : ∀ {p q : L}, p ≠ ⊥ → Disjoint p q → IsCompl s (p ⊔ q) →
      ¬ FinDecomposable q → False := fun {p q} hp_ne hpq hspq hq_nd ↦ by
    have hlt : s < s ⊔ p := le_sup_left.lt_of_ne fun heq ↦ hp_ne <|
      le_bot_iff.mp (hspq.inf_eq_bot ▸ le_inf (heq.symm.le.trans' le_sup_right) le_sup_left)
    exact hs_max (s ⊔ p) ⟨q, hpq.isCompl_sup_left_of_isCompl_sup_right hspq, hq_nd⟩ hlt
  by_cases hu : FinDecomposable u
  · exact step hu_ne huv hsy (fun hv ↦ hy_nd (finDecomposable_sup huv hu hv))
  · exact step hv_ne huv.symm (sup_comm u v ▸ hsy) hu

end IndependentDecomposition

namespace LinearMorphism

/-- Dependent product of modular lattices is modular. -/
scoped instance instIsModularLatticePi {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    [∀ i, IsModularLattice (L i)] : IsModularLattice (∀ i, L i) where
  sup_inf_le_assoc_of_le y _ hxz i := sup_inf_le_assoc_of_le (y i) (hxz i)

section ProductLattices
section Bounded
variable {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)]
/-- Coordinate projection `f ↦ f j` from a product lattice `∀ i, L i` to `L j`. -/
@[expose] def piProj (j : ι) : LinearMorphism (∀ i, L i) (L j) where
  toFun f := f j
  isLinearMorphism' := by
    classical
    let k : ∀ i, L i := Function.update (⊤ : ∀ i, L i) j ⊥
    let e : Set.Ici k ≃o Set.Iic (⊤ : L j) :=
      { toFun := fun f ↦ ⟨f.val j, le_top⟩
        invFun := fun y ↦ ⟨Function.update (⊤ : ∀ i, L i) j y.val, fun i ↦
          if hi : i = j then by subst hi; simp [k] else by simp [k, hi]⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun i ↦
          if hi : i = j then by subst hi; simp
          else by simp [hi, top_le_iff.mp (by simpa [k, hi] using f.property i)]
        right_inv := fun _ ↦ Subtype.ext (by simp)
        map_rel_iff' := fun {f₁ f₂} ↦ ⟨fun h i ↦
          if hi : i = j then by subst hi; exact h
          else by simp [top_le_iff.mp (by simpa [k, hi] using f₁.property i),
            top_le_iff.mp (by simpa [k, hi] using f₂.property i)], fun h ↦ h j⟩ }
    exact (isLinearMorphism_iff _).mpr ⟨k, ⊤, fun f ↦ by simp [k], e, fun _ ↦ rfl⟩

@[simp, grind =] theorem piProj_apply (j : ι) (f : ∀ i, L i) : piProj j f = f j := rfl

@[simp, grind =] theorem ker_piProj [DecidableEq ι] (j : ι) :
    (piProj (L := L) j).ker = Function.update (⊤ : ∀ i, L i) j ⊥ := by
  refine (eq_ker_of_iff (piProj j) fun f ↦ ?_).symm; rw [piProj_apply]
  exact ⟨fun hf i ↦ if hi : i = j then by subst hi; simp [hf] else by simp [hi],
    fun h ↦ by simpa using h j⟩

@[grind =] theorem piProj_apply_top (j : ι) : piProj (L := L) j ⊤ = ⊤ := rfl

section PiIncl
variable [DecidableEq ι]

/-- Coordinate inclusion `Function.update ⊥ j` from `L j` into `∀ i, L i`. -/
@[expose] def piIncl (j : ι) : LinearMorphism (L j) (∀ i, L i) :=
  mk' (Function.update (⊥ : ∀ i, L i) j) ⊥ (Function.update (⊥ : ∀ i, L i) j ⊤) (fun _ ↦ by simp)
    { toFun := fun x ↦ ⟨Function.update (⊥ : ∀ i, L i) j x.val, fun i ↦
        if hi : i = j then by subst hi; simp else by simp [hi]⟩
      invFun := fun f ↦ ⟨f.val j, bot_le⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun f ↦ Subtype.ext <| funext fun i ↦
        if hi : i = j then by subst hi; simp
        else by simp [hi, le_bot_iff.mp (by simpa [hi] using f.property i)]
      map_rel_iff' := fun {x₁ x₂} ↦ ⟨fun h ↦ by simpa using h j, fun h i ↦
        if hi : i = j then by subst hi; simpa using h else by simp [hi]⟩ }
    (fun _ ↦ rfl)

@[simp, grind =] theorem piIncl_apply (j : ι) (x : L j) :
    piIncl j x = Function.update (⊥ : ∀ i, L i) j x := rfl

@[simp, grind =] theorem ker_piIncl (j : ι) : (piIncl (L := L) j).ker = ⊥ := ker_mk' _ _ _ _ _ _

@[grind =] theorem piIncl_apply_top (j : ι) :
    piIncl (L := L) j ⊤ = Function.update (⊥ : ∀ i, L i) j ⊤ := rfl

@[grind =] theorem piProj_piIncl_self (j : ι) (x : L j) :
    piProj j (piIncl j x) = x := by simp

theorem isCompl_piIncl_top_ker_piProj (j : ι) :
    IsCompl (piIncl (L := L) j ⊤) (piProj (L := L) j).ker :=
  ⟨disjoint_iff.mpr <| funext fun i ↦ if hi : i = j then by subst hi; simp else by simp [hi],
   codisjoint_iff.mpr <| funext fun i ↦ if hi : i = j then by subst hi; simp else by simp [hi]⟩

variable [∀ i, IsModularLattice (L i)]

@[simp] theorem piProj_comp_piIncl_self (j : ι) :
    (piProj j).comp (piIncl j) = LinearMorphism.id (L j) := by ext x; simp

/-- On modular factors, `(piIncl j).comp (piProj j)` equals `proj (piIncl j ⊤) (piProj j).ker`. -/
theorem piProj_eq_proj (j : ι) :
    (piIncl (L := L) j).comp (piProj j) =
      proj (piIncl j ⊤) (piProj j).ker (isCompl_piIncl_top_ker_piProj j) := by
  ext f i; exact if hi : i = j then by subst hi; simp else by simp [hi]
end PiIncl
end Bounded

section Complete
variable {ι : Type*} [DecidableEq ι] {L : ι → Type*} [∀ i, CompleteLattice (L i)]

/-- The unit coordinate elements `piIncl j ⊤` form an independent family in `∀ i, L i`. -/
theorem iSupIndep_piIncl_top : iSupIndep fun j : ι ↦ piIncl (L := L) j ⊤ := fun j ↦
  disjoint_iff.mpr <| funext fun i ↦ if hi : i = j then by
    subst hi; simp only [Pi.inf_apply, piIncl_apply_top, Function.update_self, top_inf_eq,
      iSup_apply]; exact iSup₂_eq_bot.mpr fun k hk ↦ by simp [hk.symm]
  else by simp [hi]

/-- The unit coordinate elements `piIncl j ⊤` span `⊤` in `∀ i, L i`. -/
theorem iSup_piIncl_top_eq_top : ⨆ j : ι, piIncl (L := L) j ⊤ = ⊤ :=
  top_unique fun i ↦ by rw [Pi.top_apply, iSup_apply]; exact le_iSup_of_le i (by simp)

theorem piIncl_apply_eq_inf (f : ∀ i, L i) (j : ι) : piIncl j (f j) = f ⊓ piIncl j ⊤ := by
  ext i; exact if hi : i = j then by subst hi; simp else by simp [hi]

/-- Every element `f : ∀ i, L i` decomposes as `⨆ j, piIncl j (f j)`. -/
theorem eq_iSup_piIncl (f : ∀ i, L i) : f = ⨆ j : ι, piIncl j (f j) := by
  ext i; rw [iSup_apply]
  exact le_antisymm (le_iSup_of_le i (by simp))
    (iSup_le fun j ↦ if hj : i = j then by subst hj; simp else by simp [hj])

/-- Every element `f : ∀ i, L i` decomposes as `⨆ j, f ⊓ piIncl j ⊤`. -/
theorem eq_iSup_inf_piIncl_top (f : ∀ i, L i) : f = ⨆ j : ι, f ⊓ piIncl j ⊤ := by
  simpa only [← piIncl_apply_eq_inf] using eq_iSup_piIncl f
end Complete
end ProductLattices
end LinearMorphism

section Witnesses

private lemma iSup_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    (⨆ i, f i) = f 0 ⊔ f 1 :=
  le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
    (sup_le (le_iSup f 0) (le_iSup f 1))

/-- Concrete Boolean witness on `Fin 2 → Bool`. -/
theorem isBooleanLattice_fin_two_bool :
    IsBooleanLattice (Fin 2 → Bool) ∧
      (∀ a : Fin 2 → Bool, IsLinearMorphism (fun x : Fin 2 → Bool ↦ a ⊓ x)) ∧
      socle (Fin 2 → Bool) = ⊤ ∧ _root_.Order.radical (Fin 2 → Bool) = ⊥ := by
  have hbool : IsBooleanLattice (Fin 2 → Bool) := BooleanAlgebra.isBooleanLattice _
  have hlin := IsModularLattice.isBooleanLattice_iff_forall_isLinearMorphism_inf.mp hbool
  have mkCoatom : ∀ k : Fin 2, IsCoatom (fun i : Fin 2 ↦ decide (i ≠ k)) := fun k ↦ by
    refine ⟨fun h ↦ by have := congrFun h k; simp at this, fun b hb ↦ funext fun i ↦ ?_⟩
    by_contra hbi; have hbf : b i = false := Bool.eq_false_of_not_eq_true (by simpa using hbi)
    by_cases hik : i = k
    · subst hik; exact hb.not_ge fun j ↦
        if hj : j = i then by subst hj; simp [hbf] else by simp [hj]
    · have hle := hb.le i; simp only [hik, decide_true, ne_eq, not_false_eq_true] at hle
      rw [Bool.le_iff_imp] at hle; exact hbi (hle rfl)
  exact ⟨hbool, hlin, by rw [socle_def]; exact sSup_atoms_eq_top,
    le_bot_iff.mp <| (le_inf (_root_.Order.radical_le_coatom (mkCoatom 0))
      (_root_.Order.radical_le_coatom (mkCoatom 1))).trans (by decide)⟩

/-- Five-element non-modular pentagon lattice $N_5 = \{\bot, x, y, z, \top\}$. -/
inductive Pentagon : Type
  /-- Least element $\bot$. -/ | bot
  /-- Lower chain element $x$. -/ | x
  /-- Upper chain element $y$. -/ | y
  /-- Side complement $z$. -/ | z
  /-- Greatest element $\top$. -/ | top

namespace Pentagon

/-- Canonical index in `Fin 5`. -/
@[expose] def toFin : Pentagon → Fin 5 | .bot => 0 | .x => 1 | .y => 2 | .z => 3 | .top => 4

instance instDecidableEq : DecidableEq Pentagon := fun a b ↦
  decidable_of_iff (a.toFin = b.toFin) (by cases a <;> cases b <;> simp [toFin])

/-- Order table on `PaperLib.Order.Pentagon`. -/
@[expose] def leBool : Pentagon → Pentagon → Bool
  | .bot, _ | _, .top | .x, .x | .x, .y | .y, .y | .z, .z => true | _, _ => false

/-- Join on `PaperLib.Order.Pentagon`. -/
@[expose] def sup : Pentagon → Pentagon → Pentagon
  | .bot, b => b | a, .bot => a | .top, _ => .top | _, .top => .top
  | .x, .x => .x | .x, .y => .y | .y, .x => .y | .y, .y => .y | .z, .z => .z | _, _ => .top

/-- Meet on `PaperLib.Order.Pentagon`. -/
@[expose] def inf : Pentagon → Pentagon → Pentagon
  | .top, b => b | a, .top => a | .bot, _ => .bot | _, .bot => .bot
  | .x, .x => .x | .x, .y => .x | .y, .x => .x | .y, .y => .y | .z, .z => .z | _, _ => .bot

instance instLattice : Lattice Pentagon where
  le a b := leBool a b = true; le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  sup := sup; le_sup_left a b := by cases a <;> cases b <;> decide
  le_sup_right a b := by cases a <;> cases b <;> decide
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := inf; inf_le_left a b := by cases a <;> cases b <;> decide
  inf_le_right a b := by cases a <;> cases b <;> decide
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance instDecidableLE : DecidableRel (· ≤ · : Pentagon → Pentagon → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (leBool a b = true))

instance instBoundedOrder : BoundedOrder Pentagon where
  top := .top
  bot := .bot
  le_top a := by cases a <;> rfl
  bot_le a := by cases a <;> rfl

/-- `PaperLib.Order.Pentagon` ($N_5$) is not modular. -/
theorem not_isModularLattice : ¬ IsModularLattice Pentagon := fun h ↦ by
  have hmod : (Pentagon.x ⊔ .z) ⊓ .y = Pentagon.x ⊔ (.z ⊓ .y) :=
    @sup_inf_assoc_of_le Pentagon _ h .x .z .y (by decide)
  revert hmod; decide

/-- Underlying map of `PaperLib.Order.Pentagon.phi`. -/
@[expose] def phiFun : Pentagon → Pentagon | .bot | .x => .bot | .y => .x | .z | .top => .y

/-- Inverse map of `PaperLib.Order.Pentagon.phi`. -/
@[expose] def phiInv : Pentagon → Pentagon | .bot => .x | .x => .y | _ => .top

/-- First linear endomorphism on `PaperLib.Order.Pentagon`. -/
@[expose] def phi : LinearMorphism Pentagon Pentagon :=
  LinearMorphism.mk' phiFun .x .y (fun u ↦ by cases u <;> rfl)
    { toFun := fun ⟨u, hu⟩ ↦ ⟨phiFun u, by cases u <;> (revert hu; decide)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨phiInv v, by cases v <;> (revert hv; decide)⟩
      left_inv := fun ⟨u, h⟩ ↦ Subtype.ext <| by cases u <;> (revert h; decide)
      right_inv := fun ⟨v, h⟩ ↦ Subtype.ext <| by cases v <;> (revert h; decide)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        rcases u₁ with ⟨u₁, h₁⟩; rcases u₂ with ⟨u₂, h₂⟩
        change phiFun u₁ ≤ phiFun u₂ ↔ u₁ ≤ u₂
        cases u₁ <;> cases u₂ <;> (revert h₁ h₂; decide) } (fun ⟨_, _⟩ ↦ rfl)

/-- Underlying map of `PaperLib.Order.Pentagon.psi`. -/
@[expose] def psiFun : Pentagon → Pentagon | .bot | .z => .bot | .x | .y | .top => .z

/-- Inverse map of `PaperLib.Order.Pentagon.psi`. -/
@[expose] def psiInv : Pentagon → Pentagon | .bot => .z | _ => .top

/-- Second linear endomorphism on `PaperLib.Order.Pentagon`. -/
@[expose] def psi : LinearMorphism Pentagon Pentagon :=
  LinearMorphism.mk' psiFun .z .z (fun u ↦ by cases u <;> rfl)
    { toFun := fun ⟨u, hu⟩ ↦ ⟨psiFun u, by cases u <;> (revert hu; decide)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨psiInv v, by cases v <;> (revert hv; decide)⟩
      left_inv := fun ⟨u, h⟩ ↦ Subtype.ext <| by cases u <;> (revert h; decide)
      right_inv := fun ⟨v, h⟩ ↦ Subtype.ext <| by cases v <;> (revert h; decide)
      map_rel_iff' := fun {u₁ u₂} ↦ by
        rcases u₁ with ⟨u₁, h₁⟩; rcases u₂ with ⟨u₂, h₂⟩
        change psiFun u₁ ≤ psiFun u₂ ↔ u₁ ≤ u₂
        cases u₁ <;> cases u₂ <;> (revert h₁ h₂; decide) } (fun ⟨_, _⟩ ↦ rfl)

/-- Composition of `PaperLib.Order.Pentagon.psi` and `PaperLib.Order.Pentagon.phi` is not a
linear morphism. -/
theorem not_isLinearMorphism_comp : ¬ IsLinearMorphism (psi ∘ phi) := fun h ↦ by
  let χ : LinearMorphism Pentagon Pentagon := ⟨psi ∘ phi, h⟩
  have hx : .x ≤ χ.ker := χ.apply_eq_bot_iff.mp (show χ .x = ⊥ from rfl)
  have hnz : ∀ w, w = .y ∨ w = .z → ¬ (w ≤ χ.ker) := fun w hw hle ↦
    absurd (χ.apply_eq_bot_iff.mpr hle)
      (by rcases hw with rfl | rfl <;> change Pentagon.z ≠ .bot <;> decide)
  have hker : χ.ker = .x := by
    cases hk : χ.ker <;> [exact absurd (hk ▸ hx) (by decide); rfl;
      exact absurd (hk ▸ le_rfl) (hnz .y (Or.inl rfl));
      exact absurd (hk ▸ le_rfl) (hnz .z (Or.inr rfl));
      exact absurd (hk ▸ le_top) (hnz .y (Or.inl rfl))]
  exact (by decide : Pentagon.y ≠ .top) (congrArg Subtype.val (χ.overline.injective
    (Subtype.ext rfl : χ.overline ⟨.y, by rw [hker]; decide⟩ =
      χ.overline ⟨.top, by rw [hker]; decide⟩)))

end Pentagon

/-- Modularity of the intermediate lattice is essential for composition of linear morphisms. -/
theorem exists_not_isLinearMorphism_comp_pentagon :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L),
      ¬ IsModularLattice L ∧ ∃ φ ψ : LinearMorphism L L, ¬ IsLinearMorphism (ψ ∘ φ) :=
  ⟨Pentagon, Pentagon.instLattice, Pentagon.instBoundedOrder,
    Pentagon.not_isModularLattice, Pentagon.phi, Pentagon.psi, Pentagon.not_isLinearMorphism_comp⟩

/-- Five-element modular non-distributive diamond lattice $M_3 = \{\bot, p, q, r, \top\}$. -/
inductive Diamond : Type
  /-- Least element $\bot$. -/ | bot
  /-- First atom $p$. -/ | p
  /-- Second atom $q$. -/ | q
  /-- Third atom $r$. -/ | r
  /-- Greatest element $\top$. -/ | top

namespace Diamond

/-- Canonical index in `Fin 5`. -/
@[expose] def toFin : Diamond → Fin 5 | .bot => 0 | .p => 1 | .q => 2 | .r => 3 | .top => 4

instance instDecidableEq : DecidableEq Diamond := fun a b ↦
  decidable_of_iff (a.toFin = b.toFin) (by cases a <;> cases b <;> simp [toFin])

/-- Order relation on `PaperLib.Order.Diamond`. -/
@[expose] def leRel (a b : Diamond) : Prop := a = .bot ∨ b = .top ∨ a = b

/-- Join on `PaperLib.Order.Diamond`. -/
@[expose] def sup : Diamond → Diamond → Diamond
  | .bot, b => b | a, .bot => a | a, b => if a = b then a else .top

/-- Meet on `PaperLib.Order.Diamond`. -/
@[expose] def inf : Diamond → Diamond → Diamond
  | .top, b => b | a, .top => a | a, b => if a = b then a else .bot

instance instFintype : Fintype Diamond where
  elems := {.bot, .p, .q, .r, .top}; complete a := by cases a <;> decide

noncomputable instance instCompleteLattice : CompleteLattice Diamond :=
  let lat : Lattice Diamond :=
    { le := leRel, le_refl := fun _ ↦ Or.inr (Or.inr rfl)
      le_trans := fun a b c _ _ ↦ by cases a <;> cases b <;> cases c <;> simp_all [leRel]
      le_antisymm := fun a b _ _ ↦ by cases a <;> cases b <;> simp_all [leRel]
      sup := sup, le_sup_left := fun a b ↦ by cases a <;> cases b <;> simp [leRel, sup]
      le_sup_right := fun a b ↦ by cases a <;> cases b <;> simp [leRel, sup]
      sup_le := fun a b c _ _ ↦ by cases a <;> cases b <;> cases c <;> simp_all [leRel, sup]
      inf := inf, inf_le_left := fun a b ↦ by cases a <;> cases b <;> simp [leRel, inf]
      inf_le_right := fun a b ↦ by cases a <;> cases b <;> simp [leRel, inf]
      le_inf := fun a b c _ _ ↦ by cases a <;> cases b <;> cases c <;> simp_all [leRel, inf] }
  let bd : BoundedOrder Diamond :=
    { top := .top, bot := .bot, le_top := fun _ ↦ Or.inr (Or.inl rfl)
      bot_le := fun _ ↦ Or.inl rfl }
  @Fintype.toCompleteLattice Diamond _ lat bd

/-- `PaperLib.Order.Diamond` ($M_3$) is modular. -/
instance instIsModularLattice : IsModularLattice Diamond where
  sup_inf_le_assoc_of_le {a} b {c} hac := by
    rcases hac with rfl | rfl | rfl
    · change inf (sup .bot b) c ≤ sup .bot (inf b c); cases b <;> cases c <;> simp [sup, inf]
    · change inf (sup a b) .top ≤ sup a (inf b .top); cases a <;> cases b <;> simp [sup, inf]
    · exact inf_le_right.trans le_sup_left

private lemma isAtom_of_ne {x : Diamond} (hb : x ≠ .bot) (ht : x ≠ .top) : IsAtom x :=
  ⟨hb, fun _ hu ↦ by
    rcases hu.1 with rfl | rfl | rfl <;> [rfl; exact absurd rfl ht; exact absurd rfl hu.ne]⟩

/-- Strictness of the projection bound and non-uniqueness of decompositions on
`PaperLib.Order.Diamond`. -/
private theorem strict_proj_bound_witness :
    let a : Fin 2 → Diamond := fun i ↦ if i = 0 then .p else .q
    let b : Fin 2 → Diamond := fun i ↦ if i = 0 then .p else .r
    iSupIndep a ∧ (⨆ i, a i = ⊤) ∧ iSupIndep b ∧ (⨆ i, b i = ⊤) ∧ a ≠ b ∧
      (∀ i, IsComplementIndecomposable (Set.Iic (a i))) ∧
      (∀ i, IsComplementIndecomposable (Set.Iic (b i))) ∧
      ¬ IsFullyInvariant Diamond.r ∧ (⨆ i, Diamond.r ⊓ a i) < Diamond.r ∧
      ∃ hind : iSupIndep a, ∃ htop : ⨆ i, a i = ⊤,
        Diamond.r < ⨆ i, LinearMorphism.proj (a i) (⨆ (j) (_ : j ≠ i), a j)
          (hind.isCompl_biSup_ne htop i) Diamond.r := by
  intro a b
  have h_ind : ∀ c₁ c₂ : Diamond, c₁ ⊓ c₂ = .bot →
      iSupIndep (fun i : Fin 2 ↦ if i = 0 then c₁ else c₂) := fun c₁ c₂ hc ↦ by
    rw [iSupIndep_pair (by decide : (0 : Fin 2) ≠ 1) (fun k ↦ by fin_cases k <;> simp),
      disjoint_iff]; exact hc
  have ha_ind := h_ind .p .q rfl; have hb_ind := h_ind .p .r rfl
  have ha_top : ⨆ i, a i = ⊤ := by rw [iSup_fin_two]; rfl
  have hb_top : ⨆ i, b i = ⊤ := by rw [iSup_fin_two]; rfl
  have hsimple : ∀ x : Diamond, IsAtom x → IsComplementIndecomposable (Set.Iic x) := fun x hx ↦
    have _ : IsSimpleOrder (Set.Iic x) := Set.isSimpleOrder_Iic_iff_isAtom.mpr hx
    IsSimpleOrder.isComplementIndecomposable _
  have hnot_inv : ¬ IsFullyInvariant Diamond.r := fun hinv ↦ by
    have hle := hinv (LinearMorphism.proj .p .q ⟨disjoint_iff.mpr rfl, codisjoint_iff.mpr rfl⟩)
    rw [LinearMorphism.proj_apply] at hle; change inf (sup .r .q) .p ≤ .r at hle
    rcases hle with h | h | h <;> cases h
  refine ⟨ha_ind, ha_top, hb_ind, hb_top,
    (fun h ↦ by have h1 := congrFun h 1; simp only [a, b] at h1; cases h1),
    fun i ↦ by fin_cases i <;> exact hsimple _ (isAtom_of_ne (by decide) (by decide)),
    fun i ↦ by fin_cases i <;> exact hsimple _ (isAtom_of_ne (by decide) (by decide)),
    hnot_inv, ?_, ha_ind, ha_top, ?_⟩
  · rw [iSup_fin_two]; change sup (inf .r .p) (inf .r .q) < .r
    exact ⟨Or.inl rfl, fun hle ↦ by rcases hle with h | h | h <;> cases h⟩
  · rw [iSup_fin_two]
    have h0 : (⨆ (j : Fin 2) (_ : j ≠ 0), a j) = .q := le_antisymm
      (iSup₂_le fun j _ ↦ by fin_cases j <;> simp_all [a])
      (le_iSup₂ (f := fun k _ ↦ a k) 1 (by decide))
    have h1 : (⨆ (j : Fin 2) (_ : j ≠ 1), a j) = .p := le_antisymm
      (iSup₂_le fun j _ ↦ by fin_cases j <;> simp_all [a])
      (le_iSup₂ (f := fun k _ ↦ a k) 0 (by decide))
    simp only [LinearMorphism.proj_apply, h0, h1]
    change .r < sup (inf (sup .r .q) .p) (inf (sup .r .p) .q)
    exact ⟨Or.inr (Or.inl rfl), fun hle ↦ by rcases hle with h | h | h <;> cases h⟩

end Diamond

private def K11Mem (S : Finset (Fin 4)) : Prop := S = ∅ ∨ S = {1} ∨ S = {2} ∨ (0 : Fin 4) ∈ S

private instance instDecidableK11Mem (S : Finset (Fin 4)) : Decidable (K11Mem S) :=
  inferInstanceAs (Decidable (S = ∅ ∨ S = {1} ∨ S = {2} ∨ (0 : Fin 4) ∈ S))

private abbrev K11 : Type := {S : Finset (Fin 4) // K11Mem S}

private def k11Sup (A B : Finset (Fin 4)) : Finset (Fin 4) :=
  if A ∪ B = {1, 2} then {0, 1, 2} else A ∪ B

private lemma k11Sup_mem {A B : Finset (Fin 4)} (hA : K11Mem A) (hB : K11Mem B) :
    K11Mem (k11Sup A B) := by
  unfold k11Sup; split_ifs with h
  · exact Or.inr (Or.inr (Or.inr (by decide)))
  · rcases hA with rfl | rfl | rfl | h0
    · simpa using hB
    · rcases hB with rfl | rfl | rfl | h0 <;> first | exact absurd (by decide) h | simp [K11Mem, *]
    · rcases hB with rfl | rfl | rfl | h0 <;> first | exact absurd (by decide) h | simp [K11Mem, *]
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_union_left _ h0)))

private lemma k11Inf_mem {A B : Finset (Fin 4)} (hA : K11Mem A) (hB : K11Mem B) :
    K11Mem (A ∩ B) := by
  have sub : ∀ {S T : Finset (Fin 4)}, S ⊆ T → T = ∅ ∨ T = {1} ∨ T = {2} → K11Mem S := by
    rintro S T hS (rfl | rfl | rfl)
    · exact Or.inl (Finset.subset_empty.mp hS)
    · rcases Finset.subset_singleton_iff.mp hS with rfl | rfl <;> simp [K11Mem]
    · rcases Finset.subset_singleton_iff.mp hS with rfl | rfl <;> simp [K11Mem]
  by_cases hx : (0 : Fin 4) ∈ A
  · by_cases hy : (0 : Fin 4) ∈ B
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_inter.mpr ⟨hx, hy⟩)))
    · exact sub Finset.inter_subset_right
        (hB.imp id (fun h ↦ h.imp id fun h' ↦ h'.resolve_right hy))
  · exact sub Finset.inter_subset_left (hA.imp id (fun h ↦ h.imp id fun h' ↦ h'.resolve_right hx))

private noncomputable instance instCompleteLatticeK11 : CompleteLattice K11 :=
  let lat : Lattice K11 :=
    { sup := fun x y ↦ ⟨k11Sup x.val y.val, k11Sup_mem x.property y.property⟩
      le_sup_left := fun x y ↦ by
        change x.val ⊆ k11Sup x.val y.val; unfold k11Sup; split_ifs with h <;>
          [exact Finset.subset_union_left.trans (by rw [h]; decide); exact Finset.subset_union_left]
      le_sup_right := fun x y ↦ by
        change y.val ⊆ k11Sup x.val y.val; unfold k11Sup; split_ifs with h
        · exact Finset.subset_union_right.trans (by rw [h]; decide)
        · exact Finset.subset_union_right
      sup_le := fun x y z hxz hyz ↦ by
        change k11Sup x.val y.val ⊆ z.val; unfold k11Sup; split_ifs with h
        · have h12 : ({1, 2} : Finset (Fin 4)) ⊆ z.val := h ▸ Finset.union_subset hxz hyz
          have h0 : (0 : Fin 4) ∈ z.val := by
            rcases z.property with hz | hz | hz | hz <;>
              first | exact absurd (hz ▸ h12) (by decide) | exact hz
          intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha' <;> [exact h0; exact h12 ha']
        · exact Finset.union_subset hxz hyz
      inf := fun x y ↦ ⟨x.val ∩ y.val, k11Inf_mem x.property y.property⟩
      inf_le_left := fun _ _ ↦ Finset.inter_subset_left
      inf_le_right := fun _ _ ↦ Finset.inter_subset_right
      le_inf := fun _ _ _ ↦ Finset.subset_inter }
  let bd : BoundedOrder K11 :=
    { bot := ⟨∅, Or.inl rfl⟩, top := ⟨Finset.univ, Or.inr (Or.inr (Or.inr (Finset.mem_univ _)))⟩
      bot_le := fun x ↦ Finset.empty_subset x.val, le_top := fun x ↦ Finset.subset_univ x.val }
  @Fintype.toCompleteLattice K11 _ lat bd

private lemma k11_not_zero_of_isCompl {u v : K11} (hv : IsCompl u v)
    (hindec : IsComplementIndecomposable (Set.Iic u)) : (0 : Fin 4) ∉ u.val := fun h0 ↦ by
  have hv_bot : u.val ∩ v.val = ∅ := congrArg Subtype.val hv.inf_eq_bot
  have hv_small : v.val = ∅ ∨ v.val = {1} ∨ v.val = {2} :=
      v.property.imp id (fun h ↦ h.imp id fun h' ↦
    h'.resolve_right fun h0v ↦ Finset.notMem_empty 0 (hv_bot ▸ Finset.mem_inter.mpr ⟨h0, h0v⟩))
  have huv : u.val ∪ v.val = Finset.univ := by
    have hsup := congrArg Subtype.val hv.sup_eq_top
    change k11Sup u.val v.val = Finset.univ at hsup; unfold k11Sup at hsup
    split_ifs at hsup with heq <;>
      [exact absurd (heq ▸ Finset.mem_union_left _ h0) (by decide); exact hsup]
  have h3 : (3 : Fin 4) ∈ u.val := by
    have h3u : (3 : Fin 4) ∈ u.val ∪ v.val := huv ▸ Finset.mem_univ 3
    rcases hv_small with h | h | h <;> rw [h] at h3u <;> simpa using h3u
  have h12 : (1 : Fin 4) ∈ u.val ∨ (2 : Fin 4) ∈ u.val := by
    have hm : (1 : Fin 4) ∈ u.val ∪ v.val ∧ (2 : Fin 4) ∈ u.val ∪ v.val :=
      ⟨huv ▸ Finset.mem_univ 1, huv ▸ Finset.mem_univ 2⟩
    rcases hv_small with h | h | h <;> rw [h] at hm
    · exact Or.inl (by simpa using hm.1)
    · exact Or.inr ((Finset.mem_union.mp hm.2).resolve_right (by decide))
    · exact Or.inl ((Finset.mem_union.mp hm.1).resolve_right (by decide))
  have split : ∀ d : Fin 4, (d = 1 ∨ d = 2) → d ∈ u.val → False := fun d hd12 hd ↦ by
    let s₁ : K11 := ⟨{d}, by rcases hd12 with rfl | rfl <;> simp [K11Mem]⟩
    have hd0 : (0 : Fin 4) ≠ d := by rcases hd12 with rfl | rfl <;> decide
    let s₂ : K11 := ⟨u.val.erase d, Or.inr (Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hd0, h0⟩)))⟩
    have hcompl : IsCompl (⟨s₁, Finset.singleton_subset_iff.mpr hd⟩ : Set.Iic u)
        ⟨s₂, Finset.erase_subset d u.val⟩ := Set.Iic.isCompl_iff.mpr
      ⟨disjoint_iff.mpr (Subtype.ext (by
          ext x; change x ∈ ({d} ∩ u.val.erase d) ↔ x ∈ (∅ : Finset _); simp)),
       Subtype.ext (by
        ext x; change x ∈ k11Sup s₁.val s₂.val ↔ x ∈ u.val; unfold k11Sup
        split_ifs with heq <;> [exact absurd (heq ▸ Finset.mem_union_right _
          (Finset.mem_erase.mpr ⟨hd0, h0⟩)) (by decide); simp [s₁, s₂, Finset.insert_erase hd]])⟩
    rcases hindec.2 _ _ hcompl with hbot | hbot
    · exact absurd (congrArg (fun w : Set.Iic u ↦ (w.val.val : Finset (Fin 4))) hbot)
        (by rcases hd12 with rfl | rfl <;> change ¬ ({_} : Finset (Fin 4)) = ∅ <;> decide)
    · have h3m : (3 : Fin 4) ∈ s₂.val :=
        Finset.mem_erase.mpr ⟨by rcases hd12 with rfl | rfl <;> decide, h3⟩
      have he : s₂.val = ∅ := congrArg (fun w : Set.Iic u ↦ (w.val.val : Finset (Fin 4))) hbot
      rw [he] at h3m; exact absurd h3m (by decide)
  rcases h12 with h1 | h2 <;> [exact split 1 (Or.inl rfl) h1; exact split 2 (Or.inr rfl) h2]

/-- Modularity is essential in the Artinian/Noetherian decomposition theorem. -/
theorem exists_not_indecomposable_decomp_of_nonmodular :
    ∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L),
      ¬ IsModularLattice L ∧
      ¬ ∃ (n : ℕ) (a : Fin n → L),
        iSupIndep a ∧ (⨆ i, a i = ⊤) ∧ ∀ i, IsComplementIndecomposable (Set.Iic (a i)) := by
  refine ⟨K11, inferInstance, inferInstance, fun hmod ↦ ?_, ?_⟩
  · let k1 : K11 := ⟨{1}, Or.inr (Or.inl rfl)⟩; let k2 : K11 := ⟨{2}, Or.inr (Or.inr (Or.inl rfl))⟩
    let k01 : K11 := ⟨{0, 1}, Or.inr (Or.inr (Or.inr (by decide)))⟩
    have heq := congrArg (@Subtype.val (Finset (Fin 4)) K11Mem) (@sup_inf_assoc_of_le K11 _ hmod
      k1 k2 k01 (by change ({1} : Finset (Fin 4)) ⊆ {0, 1}; decide))
    have hsup : (k1 ⊔ k2).val = {0, 1, 2} := by
      change k11Sup {1} {2} = {0, 1, 2}; unfold k11Sup
      split_ifs with h <;> [rfl; exact absurd (by decide) h]
    have h12 : ((k1 ⊔ k2) ⊓ k01).val = {0, 1} := by
      change (k1 ⊔ k2).val ∩ k01.val = {0, 1}; rw [hsup]; decide
    have hmeet : k2 ⊓ k01 = ⊥ :=
      Subtype.ext (by change ({2} : Finset (Fin 4)) ∩ {0, 1} = ∅; decide)
    have h201 : (k1 ⊔ (k2 ⊓ k01)).val = {1} := by rw [hmeet, sup_bot_eq]
    rw [h12, h201] at heq; exact absurd heq (by decide)
  · rintro ⟨n, a, hind, htop, hindec⟩
    let cap : K11 := ⟨{0, 1, 2}, Or.inr (Or.inr (Or.inr (by decide)))⟩
    have hle_cap : ∀ i : Fin n, a i ≤ cap := fun i ↦ by
      have h0 : (0 : Fin 4) ∉ (a i).val :=
        k11_not_zero_of_isCompl (hind.isCompl_biSup_ne htop i) (hindec i)
      change (a i).val ⊆ {0, 1, 2}
      rcases (a i).property.imp id (fun h ↦ h.imp id
          (fun h' ↦ h'.resolve_right h0)) with h | h | h <;>
        rw [h] <;> decide
    exact absurd ((htop ▸ iSup_le hle_cap) (Finset.mem_univ (3 : Fin 4))) (by decide)
end Witnesses
end PaperLib.Order
