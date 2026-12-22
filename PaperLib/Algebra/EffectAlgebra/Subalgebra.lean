module

public import PaperLib.Algebra.EffectAlgebra.HorizontalSumSequential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sub-Sequential Effect Algebras and Generated Subalgebras

This module formalizes sub-sequential effect algebras (`QuantumLogic.SubSequentialEffectAlgebra`)
inside the `QuantumLogic` namespace, their induced sequential effect algebra structure on
subtypes (`instSequentialEffectAlgebraCoe`), closure characterizations (`ofClosed`,
`exists_subSequentialEffectAlgebra_iff`), the complete lattice of sub-sequential effect algebras
(`instCompleteLattice`), generated sub-sequential effect algebras (`closure`, `gi`,
`closure_induction`), the iterative single-step closure hierarchy (`oneStep`, `iterGen`,
`iterUnion`, `closure_eq_iterUnion_of_nonempty`), commutant subalgebras (`commutant`), and
non-vacuity separation witnesses on `Bool`, `Set.Icc (0 : ℝ) 1`, and
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)`.

## Main declarations

- `QuantumLogic.SubSequentialEffectAlgebra`: structure bundling a carrier set containing `0` and
  `1` and closed under `EffectAlgebra.ocompl`, `SequentialEffectAlgebra.sprod`, and defined
  `EffectAlgebra.oadd`, equipped with `SetLike`, `@[ext]`, and `instSequentialEffectAlgebraCoe`.
- `QuantumLogic.SubSequentialEffectAlgebra.ofClosed`,
  `QuantumLogic.SubSequentialEffectAlgebra.exists_subSequentialEffectAlgebra_iff`: closure
  characterization showing any nonempty subset closed under `ocompl`, `sprod`, and defined `oadd`
  automatically contains `0` and `1` and forms a sub-sequential effect algebra.
- `QuantumLogic.SubSequentialEffectAlgebra.instCompleteLattice`: complete lattice structure on
  `SubSequentialEffectAlgebra E` with `⊥ = {0, 1}`, `⊤ = Set.univ`, `⊓`, `⊔`, `sInf`, and
  `sSup`.
- `QuantumLogic.SubSequentialEffectAlgebra.closure`,
  `QuantumLogic.SubSequentialEffectAlgebra.gi`,
  `QuantumLogic.SubSequentialEffectAlgebra.closure_induction`: generated sub-sequential effect
  algebra, Galois insertion with `SetLike.coe`, and structural induction principle.
- `QuantumLogic.SubSequentialEffectAlgebra.oneStep`,
  `QuantumLogic.SubSequentialEffectAlgebra.iterGen`,
  `QuantumLogic.SubSequentialEffectAlgebra.iterUnion`,
  `QuantumLogic.SubSequentialEffectAlgebra.isClosed_iterUnion`,
  `QuantumLogic.SubSequentialEffectAlgebra.closure_eq_iterUnion_of_nonempty`: constructive
  iterative closure hierarchy and equality with `closure A` for nonempty subsets `A`.
- `QuantumLogic.SubSequentialEffectAlgebra.commutant`: centralizer sub-sequential effect algebra
  of a subset.
- `QuantumLogic.SubSequentialEffectAlgebra.closure_singleton_zero_bool`,
  `QuantumLogic.SubSequentialEffectAlgebra.bot_eq_top_bool`,
  `QuantumLogic.SubSequentialEffectAlgebra.rationalSubalgebra`,
  `QuantumLogic.SubSequentialEffectAlgebra.bot_lt_rationalSubalgebra`,
  `QuantumLogic.SubSequentialEffectAlgebra.rationalSubalgebra_lt_top`,
  `QuantumLogic.SubSequentialEffectAlgebra.bot_lt_closure_half_lt_top`,
  `QuantumLogic.SubSequentialEffectAlgebra.leftBranchSubalgebra`,
  `QuantumLogic.SubSequentialEffectAlgebra.seqIndep_leftBranchSubalgebra`,
  `QuantumLogic.SubSequentialEffectAlgebra.bot_lt_leftBranchSubalgebra`,
  `QuantumLogic.SubSequentialEffectAlgebra.leftBranchSubalgebra_lt_top`: non-vacuity and strict
  separation witnesses.

## References

* Shen Jun, Wu Junde, *Remarks on the sequential effect algebras*, arXiv:0903.5116 (2009)
  (source licensed under CC BY 3.0).
-/

public section

universe u

namespace QuantumLogic

/-- A *sub-sequential effect algebra* of a sequential effect algebra `E` is a subset of `E`
containing `0` and `1` and closed under `EffectAlgebra.ocompl`, `SequentialEffectAlgebra.sprod`,
and defined `EffectAlgebra.oadd`. -/
structure SubSequentialEffectAlgebra (E : Type u) [SequentialEffectAlgebra E] where
  /-- The underlying carrier set of the sub-sequential effect algebra. -/
  carrier : Set E
  /-- A sub-sequential effect algebra contains `0`. -/
  zero_mem' : (0 : E) ∈ carrier
  /-- A sub-sequential effect algebra contains `1`. -/
  one_mem' : (1 : E) ∈ carrier
  /-- A sub-sequential effect algebra is closed under orthosupplementation. -/
  ocompl_mem' : ∀ {a : E}, a ∈ carrier → EffectAlgebra.ocompl a ∈ carrier
  /-- A sub-sequential effect algebra is closed under sequential product. -/
  sprod_mem' : ∀ {a b : E}, a ∈ carrier → b ∈ carrier →
    SequentialEffectAlgebra.sprod a b ∈ carrier
  /-- A sub-sequential effect algebra is closed under defined partial orthogonal addition. -/
  oadd_mem' : ∀ {a b c : E},
    a ∈ carrier → b ∈ carrier → EffectAlgebra.oadd a b = some c → c ∈ carrier

namespace SubSequentialEffectAlgebra

section Core

variable {E : Type u} [SequentialEffectAlgebra E]

/-- `SetLike` instance for `SubSequentialEffectAlgebra E`. -/
instance instSetLike : SetLike (SubSequentialEffectAlgebra E) E where
  coe := SubSequentialEffectAlgebra.carrier
  coe_injective p q h := by cases p; cases q; congr

/-- Partial order on `SubSequentialEffectAlgebra E` given by inclusion of carrier sets. -/
instance instPartialOrder : PartialOrder (SubSequentialEffectAlgebra E) :=
  .ofSetLike (SubSequentialEffectAlgebra E)

/-- Membership in a sub-sequential effect algebra reduces to membership in its `carrier`. -/
@[simp]
theorem mem_carrier {F : SubSequentialEffectAlgebra E} {x : E} :
    x ∈ F.carrier ↔ x ∈ F := Iff.rfl

/-- Coercion of a `SubSequentialEffectAlgebra.mk` constructor to `Set E`. -/
@[simp]
theorem coe_mk (s : Set E) (h0 h1 hc hs hp) :
    ((⟨s, h0, h1, hc, hs, hp⟩ : SubSequentialEffectAlgebra E) : Set E) = s := rfl

/-- Extensionality for sub-sequential effect algebras: two subalgebras are equal iff they have
the same elements. -/
@[ext]
theorem ext {F G : SubSequentialEffectAlgebra E} (h : ∀ x : E, x ∈ F ↔ x ∈ G) : F = G :=
  SetLike.ext h

/-- Coercion to `Set E` is injective. -/
theorem coe_injective :
    Function.Injective (SetLike.coe : SubSequentialEffectAlgebra E → Set E) :=
  SetLike.coe_injective

/-- Two sub-sequential effect algebras are equal iff their carrier sets are equal. -/
@[norm_cast]
theorem coe_inj {F G : SubSequentialEffectAlgebra E} : (F : Set E) = (G : Set E) ↔ F = G :=
  SetLike.coe_set_eq

/-- Order on sub-sequential effect algebras is inclusion of carriers. -/
theorem le_iff {F G : SubSequentialEffectAlgebra E} : F ≤ G ↔ (F : Set E) ⊆ (G : Set E) :=
  Iff.rfl

/-- `0` belongs to every sub-sequential effect algebra. -/
@[simp]
theorem zero_mem (F : SubSequentialEffectAlgebra E) : (0 : E) ∈ F :=
  F.zero_mem'

/-- `1` belongs to every sub-sequential effect algebra. -/
@[simp]
theorem one_mem (F : SubSequentialEffectAlgebra E) : (1 : E) ∈ F :=
  F.one_mem'

/-- Closure of a sub-sequential effect algebra under `EffectAlgebra.ocompl`. -/
theorem ocompl_mem {F : SubSequentialEffectAlgebra E} {a : E} (ha : a ∈ F) :
    EffectAlgebra.ocompl a ∈ F :=
  F.ocompl_mem' ha

/-- Orthosupplement membership equivalence in a sub-sequential effect algebra. -/
@[simp]
theorem ocompl_mem_iff {F : SubSequentialEffectAlgebra E} {a : E} :
    EffectAlgebra.ocompl a ∈ F ↔ a ∈ F :=
  ⟨fun h ↦ by simpa only [EffectAlgebra.ocompl_ocompl] using F.ocompl_mem h, F.ocompl_mem⟩

/-- Closure of a sub-sequential effect algebra under `SequentialEffectAlgebra.sprod`. -/
theorem sprod_mem {F : SubSequentialEffectAlgebra E} {a b : E} (ha : a ∈ F) (hb : b ∈ F) :
    SequentialEffectAlgebra.sprod a b ∈ F :=
  F.sprod_mem' ha hb

/-- Closure of a sub-sequential effect algebra under defined `EffectAlgebra.oadd`. -/
theorem oadd_mem {F : SubSequentialEffectAlgebra E} {a b c : E}
    (ha : a ∈ F) (hb : b ∈ F) (hab : EffectAlgebra.oadd a b = some c) : c ∈ F :=
  F.oadd_mem' ha hb hab

/-! ### Induced Sequential Effect Algebra Structure on Subtypes -/

/-- Zero element of a sub-sequential effect algebra subtype. -/
instance instZeroCoe (F : SubSequentialEffectAlgebra E) : Zero F := ⟨⟨0, F.zero_mem⟩⟩

/-- One element of a sub-sequential effect algebra subtype. -/
instance instOneCoe (F : SubSequentialEffectAlgebra E) : One F := ⟨⟨1, F.one_mem⟩⟩

/-- Coercion of `0` from a sub-sequential effect algebra subtype to `E`. -/
@[simp, norm_cast]
theorem coe_zero (F : SubSequentialEffectAlgebra E) : ((0 : F) : E) = 0 := rfl

/-- Coercion of `1` from a sub-sequential effect algebra subtype to `E`. -/
@[simp, norm_cast]
theorem coe_one (F : SubSequentialEffectAlgebra E) : ((1 : F) : E) = 1 := rfl

private lemma pmap_mk_eq_some_iff {F : SubSequentialEffectAlgebra E}
    {o : Option E} {H : ∀ a ∈ o, a ∈ F} {z : F} :
    Option.pmap Subtype.mk o H = some z ↔ o = some (z : E) := by
  cases o with
  | none => simp
  | some w => simp [Subtype.ext_iff, eq_comm]

/-- Induced effect algebra structure on a sub-sequential effect algebra subtype. -/
instance instEffectAlgebraCoe (F : SubSequentialEffectAlgebra E) : EffectAlgebra F :=
  Order.EffectAlgebra.ofAxioms
    (fun x y ↦ Option.pmap Subtype.mk (EffectAlgebra.oadd x.val y.val)
      (fun _ h ↦ F.oadd_mem x.property y.property h))
    (fun x ↦ ⟨EffectAlgebra.ocompl x.val, F.ocompl_mem x.property⟩)
    (by
      intro a b
      refine Option.ext fun z ↦ ?_
      rw [pmap_mk_eq_some_iff, pmap_mk_eq_some_iff, EffectAlgebra.oadd_comm])
    (by
      intro a b c
      refine Option.ext fun z ↦ ?_
      rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
      simp_rw [pmap_mk_eq_some_iff]
      constructor
      · rintro ⟨ab, hab, habc⟩
        obtain ⟨bc, hbc, habc'⟩ := EffectAlgebra.oadd_assoc_exists hab habc
        exact ⟨⟨bc, F.oadd_mem b.property c.property hbc⟩, hbc, habc'⟩
      · rintro ⟨bc, hbc, habc⟩
        obtain ⟨ab, hab, habc'⟩ := EffectAlgebra.oadd_assoc_exists' hbc habc
        exact ⟨⟨ab, F.oadd_mem a.property b.property hab⟩, hab, habc'⟩)
    (by
      intro a b
      refine ⟨fun h ↦ Subtype.ext (EffectAlgebra.eq_ocompl_of_oadd_eq_one
        (pmap_mk_eq_some_iff.mp h)), fun h ↦ ?_⟩
      subst h
      exact pmap_mk_eq_some_iff.mpr (EffectAlgebra.oadd_ocompl a.val))
    (by
      intro a
      constructor
      · intro h
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
        exact Subtype.ext
          (EffectAlgebra.oadd_one_eq_some_iff.mp (pmap_mk_eq_some_iff.mp hz)).1
      · rintro rfl
        exact Option.isSome_iff_exists.mpr
          ⟨1, pmap_mk_eq_some_iff.mpr (EffectAlgebra.zero_oadd 1)⟩)

/-- Characterization of `EffectAlgebra.oadd` in a sub-sequential effect algebra subtype. -/
@[simp]
theorem oadd_coe_eq_some_iff {F : SubSequentialEffectAlgebra E} {x y z : F} :
    EffectAlgebra.oadd x y = some z ↔ EffectAlgebra.oadd (x : E) (y : E) = some (z : E) := by
  exact pmap_mk_eq_some_iff

/-- Coercion of `EffectAlgebra.ocompl` from a sub-sequential effect algebra subtype to `E`. -/
@[simp, norm_cast]
theorem coe_ocompl {F : SubSequentialEffectAlgebra E} (x : F) :
    ((EffectAlgebra.ocompl x : F) : E) = EffectAlgebra.ocompl (x : E) :=
  rfl

/-- Coercion from a sub-sequential effect algebra subtype preserves and reflects the subtype
order (`Subtype.instLE`). See `effectOrder_le_iff` for compatibility with the induced
effect-algebra order `Order.GeneralizedEffectAlgebra.instPartialOrder`. -/
@[norm_cast]
theorem coe_le_coe {F : SubSequentialEffectAlgebra E} {x y : F} :
    (x : E) ≤ (y : E) ↔ x ≤ y :=
  Subtype.coe_le_coe

/-- Compatibility between the induced effect-algebra partial order
(`Order.GeneralizedEffectAlgebra.instPartialOrder`) on a sub-sequential effect algebra subtype
`F` and the ambient order on `E` (equivalently `Subtype.instLE` on `F`). -/
theorem effectOrder_le_iff {F : SubSequentialEffectAlgebra E} {x y : F} :
    @LE.le F Order.GeneralizedEffectAlgebra.instPartialOrder.toLE x y ↔ (x : E) ≤ (y : E) := by
  constructor
  · rintro ⟨z, hz⟩
    exact (EffectAlgebra.le_iff_exists_oadd (a := (x : E)) (b := (y : E))).mpr
      ⟨(z : E), oadd_coe_eq_some_iff.mp hz⟩
  · intro hxy
    have hmem : EffectAlgebra.odiff (y : E) (x : E) ∈ F := by
      rw [EffectAlgebra.odiff_def]
      apply F.ocompl_mem
      have horth : EffectAlgebra.Orth (x : E) (EffectAlgebra.ocompl (y : E)) :=
        EffectAlgebra.orth_iff_le_ocompl.mpr (by rwa [EffectAlgebra.ocompl_ocompl])
      exact F.oadd_mem x.property (F.ocompl_mem y.property) (EffectAlgebra.oadd_eq_some_osum horth)
    refine ⟨⟨EffectAlgebra.odiff (y : E) (x : E), hmem⟩, ?_⟩
    exact oadd_coe_eq_some_iff.mpr (EffectAlgebra.oadd_odiff hxy)

/-- Induced sequential effect algebra structure on a sub-sequential effect algebra subtype. -/
instance instSequentialEffectAlgebraCoe (F : SubSequentialEffectAlgebra E) :
    SequentialEffectAlgebra F where
  sprod x y := ⟨SequentialEffectAlgebra.sprod x.val y.val, F.sprod_mem x.property y.property⟩
  oadd_sprod {a b c d} h := by
    rw [oadd_coe_eq_some_iff] at h ⊢
    exact SequentialEffectAlgebra.oadd_sprod h
  one_sprod a := Subtype.ext (SequentialEffectAlgebra.one_sprod a.val)
  sprod_comm_of_eq_zero {a b} h := Subtype.ext
    (SequentialEffectAlgebra.sprod_comm_of_eq_zero (congrArg Subtype.val h))
  seqIndep_ocompl {a b} h := Subtype.ext
    (SequentialEffectAlgebra.seqIndep_ocompl (congrArg Subtype.val h))
  sprod_assoc_of_seqIndep {a b} c h := Subtype.ext
    (SequentialEffectAlgebra.sprod_assoc_of_seqIndep c.val (congrArg Subtype.val h))
  seqIndep_sprod {a b c} hca hcb := Subtype.ext
    (SequentialEffectAlgebra.seqIndep_sprod (congrArg Subtype.val hca) (congrArg Subtype.val hcb))
  seqIndep_osum {a b c} hab hca hcb := by
    have horth : EffectAlgebra.Orth a.val b.val := by
      obtain ⟨w, hw⟩ := EffectAlgebra.orth_iff_exists.mp hab
      exact EffectAlgebra.orth_iff_exists.mpr ⟨w.val, oadd_coe_eq_some_iff.mp hw⟩
    have hosum : ((EffectAlgebra.osum a b : F) : E) = EffectAlgebra.osum a.val b.val := by
      have hw := EffectAlgebra.oadd_eq_some_osum hab
      rw [oadd_coe_eq_some_iff] at hw
      exact (EffectAlgebra.osum_of_oadd_eq_some hw).symm
    exact Subtype.ext (by
      change SequentialEffectAlgebra.sprod c.val ((EffectAlgebra.osum a b : F) : E) =
        SequentialEffectAlgebra.sprod ((EffectAlgebra.osum a b : F) : E) c.val
      rw [hosum]
      exact SequentialEffectAlgebra.seqIndep_osum horth
        (congrArg Subtype.val hca) (congrArg Subtype.val hcb))

/-- Coercion of `SequentialEffectAlgebra.sprod` from a sub-sequential effect algebra subtype
to `E`. -/
@[simp, norm_cast]
theorem coe_sprod {F : SubSequentialEffectAlgebra E} (x y : F) :
    ((SequentialEffectAlgebra.sprod x y : F) : E) =
      SequentialEffectAlgebra.sprod (x : E) (y : E) := rfl

/-- Sequential independence in a sub-sequential effect algebra subtype agrees with sequential
independence in `E`. -/
theorem seqIndep_coe_iff {F : SubSequentialEffectAlgebra E} {x y : F} :
    SequentialEffectAlgebra.SeqIndep x y ↔
      SequentialEffectAlgebra.SeqIndep (x : E) (y : E) := by
  rw [SequentialEffectAlgebra.seqIndep_iff, SequentialEffectAlgebra.seqIndep_iff,
    ← coe_sprod, ← coe_sprod, Subtype.coe_inj]

/-- Sharpness in a sub-sequential effect algebra subtype agrees with sharpness in `E`. -/
theorem isSharp_coe_iff {F : SubSequentialEffectAlgebra E} {x : F} :
    EffectAlgebra.IsSharp x ↔ EffectAlgebra.IsSharp (x : E) := by
  rw [SequentialEffectAlgebra.isSharp_iff_sq_eq_self,
    SequentialEffectAlgebra.isSharp_iff_sq_eq_self, SequentialEffectAlgebra.sq_def,
    SequentialEffectAlgebra.sq_def, ← coe_sprod, Subtype.coe_inj]

/-! ### Closure Characterization and Complete Lattice Structure -/

/-- Construct a `SubSequentialEffectAlgebra` from any nonempty subset of `E` closed under
`EffectAlgebra.ocompl`, `SequentialEffectAlgebra.sprod`, and defined `EffectAlgebra.oadd`. -/
def ofClosed (F : Set E) (hne : F.Nonempty)
    (hcompl : ∀ a ∈ F, EffectAlgebra.ocompl a ∈ F)
    (hsprod : ∀ a ∈ F, ∀ b ∈ F, SequentialEffectAlgebra.sprod a b ∈ F)
    (hoadd : ∀ a ∈ F, ∀ b ∈ F, ∀ c : E, EffectAlgebra.oadd a b = some c → c ∈ F) :
    SubSequentialEffectAlgebra E where
  carrier := F
  zero_mem' := by
    obtain ⟨a, ha⟩ := hne
    have h1 : (1 : E) ∈ F :=
      hoadd a ha (EffectAlgebra.ocompl a) (hcompl a ha) 1 (EffectAlgebra.oadd_ocompl a)
    simpa only [EffectAlgebra.ocompl_one] using hcompl 1 h1
  one_mem' := by
    obtain ⟨a, ha⟩ := hne
    exact hoadd a ha (EffectAlgebra.ocompl a) (hcompl a ha) 1 (EffectAlgebra.oadd_ocompl a)
  ocompl_mem' ha := hcompl _ ha
  sprod_mem' ha hb := hsprod _ ha _ hb
  oadd_mem' ha hb hab := hoadd _ ha _ hb _ hab

/-- Coercion of `ofClosed` to `Set E`. -/
@[simp]
theorem coe_ofClosed (F : Set E) (hne : F.Nonempty)
    (hcompl : ∀ a ∈ F, EffectAlgebra.ocompl a ∈ F)
    (hsprod : ∀ a ∈ F, ∀ b ∈ F, SequentialEffectAlgebra.sprod a b ∈ F)
    (hoadd : ∀ a ∈ F, ∀ b ∈ F, ∀ c : E, EffectAlgebra.oadd a b = some c → c ∈ F) :
    ((ofClosed F hne hcompl hsprod hoadd : SubSequentialEffectAlgebra E) : Set E) = F := by
  rfl

/-- Characterization of subsets `F : Set E` that arise as the carrier of a
`SubSequentialEffectAlgebra E`. -/
theorem exists_subSequentialEffectAlgebra_iff (F : Set E) :
    (∃ S : SubSequentialEffectAlgebra E, (S : Set E) = F) ↔
      F.Nonempty ∧ (∀ a ∈ F, EffectAlgebra.ocompl a ∈ F) ∧
        (∀ a ∈ F, ∀ b ∈ F, SequentialEffectAlgebra.sprod a b ∈ F) ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c : E, EffectAlgebra.oadd a b = some c → c ∈ F) := by
  refine ⟨?_, fun ⟨hne, hcompl, hsprod, hoadd⟩ ↦ ⟨ofClosed F hne hcompl hsprod hoadd, rfl⟩⟩
  rintro ⟨S, rfl⟩
  exact ⟨⟨0, S.zero_mem⟩, fun _ ha ↦ S.ocompl_mem ha, fun _ ha _ hb ↦ S.sprod_mem ha hb,
    fun _ ha _ hb _ hab ↦ S.oadd_mem ha hb hab⟩

/-- Bottom sub-sequential effect algebra `{0, 1}`. -/
instance instBot : Bot (SubSequentialEffectAlgebra E) where
  bot :=
    { carrier := {0, 1}
      zero_mem' := Or.inl rfl
      one_mem' := Or.inr rfl
      ocompl_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inr EffectAlgebra.ocompl_zero
        · exact Or.inl EffectAlgebra.ocompl_one
      sprod_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (SequentialEffectAlgebra.zero_sprod 0)
        · exact Or.inl (SequentialEffectAlgebra.zero_sprod 1)
        · exact Or.inl (SequentialEffectAlgebra.one_sprod_eq 0)
        · exact Or.inr (SequentialEffectAlgebra.one_sprod_eq 1)
      oadd_mem' := by
        rintro a b c (rfl | rfl) (rfl | rfl) hab
        · rw [EffectAlgebra.zero_oadd] at hab
          exact Or.inl (Option.some.inj hab).symm
        · rw [EffectAlgebra.zero_oadd] at hab
          exact Or.inr (Option.some.inj hab).symm
        · rw [EffectAlgebra.oadd_zero] at hab
          exact Or.inr (Option.some.inj hab).symm
        · rw [EffectAlgebra.one_oadd_eq_some_iff] at hab
          exact Or.inr hab.2 }

/-- Top sub-sequential effect algebra `Set.univ`. -/
instance instTop : Top (SubSequentialEffectAlgebra E) where
  top :=
    { carrier := Set.univ
      zero_mem' := Set.mem_univ 0
      one_mem' := Set.mem_univ 1
      ocompl_mem' := fun _ ↦ Set.mem_univ _
      sprod_mem' := fun _ _ ↦ Set.mem_univ _
      oadd_mem' := fun _ _ _ ↦ Set.mem_univ _ }

/-- Binary intersection `F ⊓ G` of sub-sequential effect algebras. -/
instance instMin : Min (SubSequentialEffectAlgebra E) where
  min F G :=
    { carrier := (F : Set E) ∩ (G : Set E)
      zero_mem' := ⟨F.zero_mem, G.zero_mem⟩
      one_mem' := ⟨F.one_mem, G.one_mem⟩
      ocompl_mem' := fun ⟨haF, haG⟩ ↦ ⟨F.ocompl_mem haF, G.ocompl_mem haG⟩
      sprod_mem' := fun ⟨haF, haG⟩ ⟨hbF, hbG⟩ ↦ ⟨F.sprod_mem haF hbF, G.sprod_mem haG hbG⟩
      oadd_mem' := fun ⟨haF, haG⟩ ⟨hbF, hbG⟩ hab ↦
        ⟨F.oadd_mem haF hbF hab, G.oadd_mem haG hbG hab⟩ }

/-- Arbitrary intersection `sInf S` of sub-sequential effect algebras. -/
instance instInfSet : InfSet (SubSequentialEffectAlgebra E) where
  sInf S :=
    { carrier := ⋂ F ∈ S, (F : Set E)
      zero_mem' := Set.mem_iInter₂.mpr fun F _ ↦ F.zero_mem
      one_mem' := Set.mem_iInter₂.mpr fun F _ ↦ F.one_mem
      ocompl_mem' := fun ha ↦
        Set.mem_iInter₂.mpr fun F hF ↦ F.ocompl_mem (Set.mem_iInter₂.mp ha F hF)
      sprod_mem' := fun ha hb ↦
        Set.mem_iInter₂.mpr fun F hF ↦
          F.sprod_mem (Set.mem_iInter₂.mp ha F hF) (Set.mem_iInter₂.mp hb F hF)
      oadd_mem' := fun ha hb hab ↦
        Set.mem_iInter₂.mpr fun F hF ↦
          F.oadd_mem (Set.mem_iInter₂.mp ha F hF) (Set.mem_iInter₂.mp hb F hF) hab }

/-- `SubSequentialEffectAlgebra E` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (SubSequentialEffectAlgebra E) := ⟨⊥⟩

/-- Coercion of `⊥` to `Set E`. -/
@[simp, norm_cast]
theorem coe_bot : ((⊥ : SubSequentialEffectAlgebra E) : Set E) = {0, 1} := rfl

/-- Coercion of `⊤` to `Set E`. -/
@[simp, norm_cast]
theorem coe_top : ((⊤ : SubSequentialEffectAlgebra E) : Set E) = Set.univ := rfl

/-- Coercion of `F ⊓ G` to `Set E`. -/
@[simp, norm_cast]
theorem coe_inf (F G : SubSequentialEffectAlgebra E) :
    ((F ⊓ G : SubSequentialEffectAlgebra E) : Set E) = (F : Set E) ∩ (G : Set E) := rfl

/-- Coercion of `sInf S` to `Set E`. -/
@[simp, norm_cast]
theorem coe_sInf (S : Set (SubSequentialEffectAlgebra E)) :
    ((sInf S : SubSequentialEffectAlgebra E) : Set E) = ⋂ F ∈ S, (F : Set E) := rfl

/-- Membership characterization for `⊥ : SubSequentialEffectAlgebra E`. -/
@[simp]
theorem mem_bot {x : E} : x ∈ (⊥ : SubSequentialEffectAlgebra E) ↔ x = 0 ∨ x = 1 := Iff.rfl

/-- Membership characterization for `⊤ : SubSequentialEffectAlgebra E`. -/
@[simp]
theorem mem_top (x : E) : x ∈ (⊤ : SubSequentialEffectAlgebra E) := Set.mem_univ x

/-- Membership characterization for `F ⊓ G`. -/
@[simp]
theorem mem_inf {F G : SubSequentialEffectAlgebra E} {x : E} :
    x ∈ F ⊓ G ↔ x ∈ F ∧ x ∈ G := Iff.rfl

/-- Membership characterization for `sInf S`. -/
@[simp]
theorem mem_sInf {S : Set (SubSequentialEffectAlgebra E)} {x : E} :
    x ∈ sInf S ↔ ∀ F ∈ S, x ∈ F := Set.mem_iInter₂

/-- Complete lattice structure on `SubSequentialEffectAlgebra E`. -/
instance instCompleteLattice : CompleteLattice (SubSequentialEffectAlgebra E) where
  bot := ⊥
  bot_le F x hx := by
    rcases mem_bot.mp hx with rfl | rfl
    · exact F.zero_mem
    · exact F.one_mem
  top := ⊤
  le_top _ _ _ := Set.mem_univ _
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (SubSequentialEffectAlgebra E)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-! ### Generated Sub-Sequential Effect Algebra and Induction -/

/-- The sub-sequential effect algebra generated by a subset `A : Set E`. -/
@[expose] def closure (A : Set E) : SubSequentialEffectAlgebra E :=
  sInf {F : SubSequentialEffectAlgebra E | A ⊆ F}

/-- Definitional unfolding of `closure`. -/
theorem closure_def (A : Set E) :
    closure A = sInf {F : SubSequentialEffectAlgebra E | A ⊆ F} := rfl

/-- Membership characterization of the generated sub-sequential effect algebra `closure A`. -/
@[simp]
theorem mem_closure {A : Set E} {x : E} :
    x ∈ closure A ↔ ∀ F : SubSequentialEffectAlgebra E, A ⊆ F → x ∈ F :=
  mem_sInf

/-- Every subset `A` is contained in its generated sub-sequential effect algebra `closure A`. -/
theorem subset_closure (A : Set E) : A ⊆ (closure A : Set E) :=
  fun _ hx ↦ mem_closure.mpr fun _ hF ↦ hF hx

/-- Galois connection property for `closure`: `closure A ≤ F ↔ A ⊆ F`. -/
@[simp]
theorem closure_le {A : Set E} {F : SubSequentialEffectAlgebra E} :
    closure A ≤ F ↔ A ⊆ (F : Set E) :=
  ⟨(subset_closure A).trans, fun h ↦ sInf_le h⟩

/-- Monotonicity of `closure`. -/
theorem closure_mono {A B : Set E} (h : A ⊆ B) : closure A ≤ closure B :=
  closure_le.mpr (h.trans (subset_closure B))

/-- Closing the carrier of a sub-sequential effect algebra recovers the subalgebra itself. -/
theorem closure_coe (F : SubSequentialEffectAlgebra E) : closure (F : Set E) = F :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (F : Set E))

/-- Idempotence of `closure`. -/
@[simp]
theorem closure_idem (A : Set E) : closure (closure A : Set E) = closure A :=
  closure_coe (closure A)

/-- The sub-sequential effect algebra generated by `∅` is `⊥`. -/
@[simp]
theorem closure_empty : closure (∅ : Set E) = ⊥ :=
  le_antisymm (closure_le.mpr (Set.empty_subset _)) bot_le

/-- Galois insertion between `closure` and coercion to `Set E`. -/
@[expose]
def gi : GaloisInsertion (@closure E _) SetLike.coe where
  choice s hs :=
    { carrier := s
      zero_mem' := (Set.Subset.antisymm hs (subset_closure s)) ▸ (closure s).zero_mem
      one_mem' := (Set.Subset.antisymm hs (subset_closure s)) ▸ (closure s).one_mem
      ocompl_mem' := (Set.Subset.antisymm hs (subset_closure s)) ▸ (closure s).ocompl_mem
      sprod_mem' := (Set.Subset.antisymm hs (subset_closure s)) ▸ (closure s).sprod_mem
      oadd_mem' := (Set.Subset.antisymm hs (subset_closure s)) ▸ (closure s).oadd_mem }
  gc _ _ := closure_le
  le_l_u F := subset_closure (F : Set E)
  choice_eq s hs := coe_injective (Set.Subset.antisymm hs (subset_closure s)).symm

/-- Binary join `F ⊔ G` equals the subalgebra generated by `(F : Set E) ∪ (G : Set E)`. -/
theorem sup_eq_closure_union (F G : SubSequentialEffectAlgebra E) :
    F ⊔ G = closure ((F : Set E) ∪ (G : Set E)) := by
  refine le_antisymm ?_ ?_
  · exact sup_le (Set.subset_union_left.trans (subset_closure _))
      (Set.subset_union_right.trans (subset_closure _))
  · exact closure_le.mpr (Set.union_subset (le_iff.mp le_sup_left) (le_iff.mp le_sup_right))

/-- Arbitrary supremum `sSup S` equals the subalgebra generated by `⋃ F ∈ S, (F : Set E)`. -/
theorem sSup_eq_closure_iUnion (S : Set (SubSequentialEffectAlgebra E)) :
    sSup S = closure (⋃ F ∈ S, (F : Set E)) := by
  refine le_antisymm ?_ ?_
  · exact sSup_le fun _ hF ↦ (Set.subset_biUnion_of_mem hF).trans (subset_closure _)
  · exact closure_le.mpr (Set.iUnion₂_subset fun _ hF ↦ le_iff.mp (le_sSup hF))

/-- Induction principle on elements of the generated sub-sequential effect algebra `closure A`. -/
theorem closure_induction {A : Set E} {p : E → Prop}
    (hmem : ∀ x ∈ A, p x)
    (hzero : p 0)
    (hone : p 1)
    (hcompl : ∀ x, p x → p (EffectAlgebra.ocompl x))
    (hsprod : ∀ x y, p x → p y → p (SequentialEffectAlgebra.sprod x y))
    (hoadd : ∀ x y z, p x → p y → EffectAlgebra.oadd x y = some z → p z)
    {x : E} (hx : x ∈ closure A) : p x := by
  let F : SubSequentialEffectAlgebra E :=
    { carrier := {y : E | p y}
      zero_mem' := hzero
      one_mem' := hone
      ocompl_mem' := fun hy ↦ hcompl _ hy
      sprod_mem' := fun hy hz ↦ hsprod _ _ hy hz
      oadd_mem' := fun hy hz hyz ↦ hoadd _ _ _ hy hz hyz }
  exact (closure_le (A := A) (F := F)).mpr hmem hx

/-! ### Iterative Closure Hierarchy -/

/-- Single-step algebraic closure operator on subsets of a sequential effect algebra. -/
@[expose] def oneStep (S : Set E) : Set E :=
  S ∪ {x : E | ∃ a ∈ S, x = EffectAlgebra.ocompl a} ∪
    {x : E | ∃ a ∈ S, ∃ b ∈ S, x = SequentialEffectAlgebra.sprod a b} ∪
    {x : E | ∃ a ∈ S, ∃ b ∈ S, EffectAlgebra.oadd a b = some x}

/-- Membership characterization for `oneStep S`. -/
@[simp]
theorem mem_oneStep_iff {S : Set E} {x : E} :
    x ∈ oneStep S ↔ x ∈ S ∨ (∃ a ∈ S, x = EffectAlgebra.ocompl a) ∨
      (∃ a ∈ S, ∃ b ∈ S, x = SequentialEffectAlgebra.sprod a b) ∨
      (∃ a ∈ S, ∃ b ∈ S, EffectAlgebra.oadd a b = some x) := by
  simp only [oneStep, Set.mem_union, Set.mem_ofPred_eq, or_assoc]

/-- Inductive `n`-step closure hierarchy starting from `iterGen A 0 = A`. -/
@[expose] def iterGen (A : Set E) : ℕ → Set E
  | 0 => A
  | n + 1 => oneStep (iterGen A n)

/-- Base case `iterGen A 0 = A`. -/
@[simp]
theorem iterGen_zero (A : Set E) : iterGen A 0 = A := rfl

/-- Inductive step `iterGen A (n + 1) = oneStep (iterGen A n)`. -/
@[simp]
theorem iterGen_succ (A : Set E) (n : ℕ) : iterGen A (n + 1) = oneStep (iterGen A n) := rfl

/-- Union of all positive stages `iterGen A (n + 1)` of the iterative closure hierarchy. -/
@[expose] def iterUnion (A : Set E) : Set E := ⋃ n : ℕ, iterGen A (n + 1)

/-- Membership characterization for `iterUnion A`. -/
@[simp]
theorem mem_iterUnion_iff {A : Set E} {x : E} :
    x ∈ iterUnion A ↔ ∃ n : ℕ, x ∈ iterGen A (n + 1) :=
  Set.mem_iUnion

/-- Every subset is contained in its single-step closure `oneStep S`. -/
theorem subset_oneStep (S : Set E) : S ⊆ oneStep S :=
  fun _ hx ↦ mem_oneStep_iff.mpr (Or.inl hx)

/-- Monotonicity of the iterative hierarchy `iterGen A` with respect to the stage index. -/
theorem iterGen_mono (A : Set E) {m n : ℕ} (hmn : m ≤ n) : iterGen A m ⊆ iterGen A n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (subset_oneStep (iterGen A _))

/-- Every iterative stage `iterGen A n` is contained in `closure A`. -/
theorem iterGen_subset_closure (A : Set E) (n : ℕ) : iterGen A n ⊆ (closure A : Set E) := by
  induction n with
  | zero => exact subset_closure A
  | succ k ih =>
    intro x hx
    rcases mem_oneStep_iff.mp hx with
      hx | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ih hx
    · exact (closure A).ocompl_mem (ih ha)
    · exact (closure A).sprod_mem (ih ha) (ih hb)
    · exact (closure A).oadd_mem (ih ha) (ih hb) hab

/-- The iterative union `iterUnion A` is contained in `closure A`. -/
theorem iterUnion_subset_closure (A : Set E) : iterUnion A ⊆ (closure A : Set E) := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iterUnion_iff.mp hx
  exact iterGen_subset_closure A (n + 1) hn

/-- The iterative union `iterUnion A` is closed under `ocompl`, `sprod`, and defined `oadd`. -/
theorem isClosed_iterUnion (A : Set E) :
    (∀ a ∈ iterUnion A, EffectAlgebra.ocompl a ∈ iterUnion A) ∧
      (∀ a ∈ iterUnion A, ∀ b ∈ iterUnion A, SequentialEffectAlgebra.sprod a b ∈ iterUnion A) ∧
      (∀ a ∈ iterUnion A, ∀ b ∈ iterUnion A, ∀ c : E,
        EffectAlgebra.oadd a b = some c → c ∈ iterUnion A) := by
  refine ⟨fun a ha ↦ ?_, fun a ha b hb ↦ ?_, fun a ha b hb c hab ↦ ?_⟩
  · obtain ⟨n, hn⟩ := mem_iterUnion_iff.mp ha
    exact mem_iterUnion_iff.mpr ⟨n + 1, mem_oneStep_iff.mpr (Or.inr (Or.inl ⟨a, hn, rfl⟩))⟩
  · obtain ⟨m, hm⟩ := mem_iterUnion_iff.mp ha
    obtain ⟨k, hk⟩ := mem_iterUnion_iff.mp hb
    have hmN := iterGen_mono A (Nat.succ_le_succ (le_max_left m k)) hm
    have hkN := iterGen_mono A (Nat.succ_le_succ (le_max_right m k)) hk
    exact mem_iterUnion_iff.mpr
      ⟨max m k + 1, mem_oneStep_iff.mpr (Or.inr (Or.inr (Or.inl ⟨a, hmN, b, hkN, rfl⟩)))⟩
  · obtain ⟨m, hm⟩ := mem_iterUnion_iff.mp ha
    obtain ⟨k, hk⟩ := mem_iterUnion_iff.mp hb
    have hmN := iterGen_mono A (Nat.succ_le_succ (le_max_left m k)) hm
    have hkN := iterGen_mono A (Nat.succ_le_succ (le_max_right m k)) hk
    exact mem_iterUnion_iff.mpr
      ⟨max m k + 1, mem_oneStep_iff.mpr (Or.inr (Or.inr (Or.inr ⟨a, hmN, b, hkN, hab⟩)))⟩

/-- For any nonempty subset `A : Set E`, the carrier of `closure A` equals `iterUnion A`. -/
theorem closure_eq_iterUnion_of_nonempty {A : Set E} (hA : A.Nonempty) :
    (closure A : Set E) = iterUnion A := by
  refine Set.Subset.antisymm ?_ (iterUnion_subset_closure A)
  obtain ⟨a₀, ha₀⟩ := hA
  have hne : (iterUnion A).Nonempty := ⟨a₀, mem_iterUnion_iff.mpr ⟨0, subset_oneStep A ha₀⟩⟩
  obtain ⟨hcompl, hsprod, hoadd⟩ := isClosed_iterUnion A
  have hsub : A ⊆ (ofClosed (iterUnion A) hne hcompl hsprod hoadd : Set E) :=
    fun x hx ↦ mem_iterUnion_iff.mpr ⟨0, subset_oneStep A hx⟩
  exact closure_le.mpr hsub

/-- Membership equivalence `x ∈ closure A ↔ x ∈ iterUnion A` for nonempty `A`. -/
theorem mem_closure_iff_mem_iterUnion_of_nonempty {A : Set E} (hA : A.Nonempty) {x : E} :
    x ∈ closure A ↔ x ∈ iterUnion A := by
  rw [← SetLike.mem_coe, closure_eq_iterUnion_of_nonempty hA]

/-! ### Commutant Sub-Sequential Effect Algebras -/

/-- The commutant of a subset `S : Set E` consists of all elements sequentially independent of
every element of `S`, forming a sub-sequential effect algebra of `E`. -/
@[expose] def commutant (S : Set E) : SubSequentialEffectAlgebra E where
  carrier := {x : E | ∀ a ∈ S, SequentialEffectAlgebra.SeqIndep x a}
  zero_mem' := fun a _ ↦ SequentialEffectAlgebra.seqIndep_zero_left a
  one_mem' := fun a _ ↦ SequentialEffectAlgebra.seqIndep_one_left a
  ocompl_mem' := fun hx a ha ↦ SequentialEffectAlgebra.seqIndep_ocompl_left (hx a ha)
  sprod_mem' := fun hx hy a ha ↦ SequentialEffectAlgebra.seqIndep_symm
    (SequentialEffectAlgebra.seqIndep_sprod_right
      (SequentialEffectAlgebra.seqIndep_symm (hx a ha))
      (SequentialEffectAlgebra.seqIndep_symm (hy a ha)))
  oadd_mem' := fun hx hy hab a ha ↦ by
    rw [← EffectAlgebra.osum_of_oadd_eq_some hab]
    exact SequentialEffectAlgebra.seqIndep_symm
      (SequentialEffectAlgebra.seqIndep_osum_right
        (EffectAlgebra.orth_iff_exists.mpr ⟨_, hab⟩)
        (SequentialEffectAlgebra.seqIndep_symm (hx a ha))
        (SequentialEffectAlgebra.seqIndep_symm (hy a ha)))

/-- Membership characterization for `commutant S`. -/
@[simp]
theorem mem_commutant_iff {S : Set E} {x : E} :
    x ∈ commutant S ↔ ∀ a ∈ S, SequentialEffectAlgebra.SeqIndep x a :=
  Iff.rfl

end Core

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- On `Bool`, the singleton `{false}` generates the entire algebra `⊤`. -/
theorem closure_singleton_zero_bool :
    closure ({(0 : Bool)} : Set Bool) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  cases x
  · exact subset_closure _ rfl
  · rw [show (true : Bool) = 1 from rfl, ← EffectAlgebra.ocompl_zero]
    exact (closure ({(0 : Bool)} : Set Bool)).ocompl_mem (subset_closure _ rfl)

/-- On `Bool`, `⊥ = ⊤` since `{0, 1}` exhausts the algebra. -/
theorem bot_eq_top_bool : (⊥ : SubSequentialEffectAlgebra Bool) = ⊤ := by
  ext x
  simp only [mem_bot, mem_top, iff_true]
  cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- The rational subalgebra of `Set.Icc (0 : ℝ) 1`, consisting of elements in `[0, 1] ∩ ℚ`. -/
noncomputable def rationalSubalgebra : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1) where
  carrier := {x : Set.Icc (0 : ℝ) 1 | ∃ q : ℚ, (x : ℝ) = q}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  ocompl_mem' := by
    rintro x ⟨q, hq⟩
    refine ⟨1 - q, ?_⟩
    rw [EffectAlgebra.coe_ocompl_icc, hq]
    push_cast
    ring
  sprod_mem' := by
    rintro x y ⟨qx, hqx⟩ ⟨qy, hqy⟩
    refine ⟨qx * qy, ?_⟩
    rw [SequentialEffectAlgebra.coe_sprod_icc, hqx, hqy]
    push_cast
    ring
  oadd_mem' := by
    rintro x y z ⟨qx, hqx⟩ ⟨qy, hqy⟩ hab
    by_cases hle : (x : ℝ) + y ≤ 1
    · rw [EffectAlgebra.oadd_icc_of_add_le_one hle] at hab
      have hz : (z : ℝ) = x + y := congrArg Subtype.val (Option.some.inj hab).symm
      refine ⟨qx + qy, ?_⟩
      rw [hz, hqx, hqy]
      push_cast
      ring
    · rw [EffectAlgebra.oadd_icc_of_one_lt_add (lt_of_not_ge hle)] at hab
      cases hab

/-- Membership characterization for `rationalSubalgebra`. -/
@[simp]
theorem mem_rationalSubalgebra_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ rationalSubalgebra ↔ ∃ q : ℚ, (x : ℝ) = q := by
  rfl

private noncomputable def halfReal : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

private theorem halfReal_mem_rational : halfReal ∈ rationalSubalgebra :=
  ⟨1 / 2, by push_cast; rfl⟩

private theorem halfReal_not_mem_bot :
    halfReal ∉ (⊥ : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1)) := by
  rw [mem_bot]
  rintro (h | h) <;>
    have hv := congrArg Subtype.val h <;>
    change (1 / 2 : ℝ) = _ at hv <;>
    norm_num at hv

/-- `rationalSubalgebra` strictly contains `⊥` in `Set.Icc (0 : ℝ) 1`. -/
theorem bot_lt_rationalSubalgebra :
    (⊥ : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1)) < rationalSubalgebra :=
  lt_of_le_of_ne bot_le fun h ↦ halfReal_not_mem_bot (h.symm ▸ halfReal_mem_rational)

/-- `rationalSubalgebra` is strictly smaller than `⊤` in `Set.Icc (0 : ℝ) 1`
(since `√2 - 1 ∉ ℚ`). -/
theorem rationalSubalgebra_lt_top :
    rationalSubalgebra < (⊤ : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1)) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  have h1lt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2lt4 : Real.sqrt 2 < 2 := by
    nth_rw 2 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  let s : Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt 2 - 1, by linarith, by linarith⟩
  have hs : s ∈ rationalSubalgebra := h ▸ mem_top s
  obtain ⟨q, hq⟩ := mem_rationalSubalgebra_iff.mp hs
  apply irrational_sqrt_two
  refine ⟨q + 1, ?_⟩
  push_cast
  have hval : (s : ℝ) = Real.sqrt 2 - 1 := rfl
  linarith

/-- The subalgebra generated by `{1 / 2}` in `Set.Icc (0 : ℝ) 1` is strictly between `⊥` and `⊤`.
-/
theorem bot_lt_closure_half_lt_top :
    (⊥ : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1)) <
      closure ({(⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} : Set (Set.Icc (0 : ℝ) 1)) ∧
    closure ({(⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} : Set (Set.Icc (0 : ℝ) 1)) < ⊤ := by
  change (⊥ : SubSequentialEffectAlgebra (Set.Icc (0 : ℝ) 1)) <
      closure ({halfReal} : Set (Set.Icc (0 : ℝ) 1)) ∧
    closure ({halfReal} : Set (Set.Icc (0 : ℝ) 1)) < ⊤
  have hmem : halfReal ∈ closure ({halfReal} : Set (Set.Icc (0 : ℝ) 1)) := subset_closure _ rfl
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ halfReal_not_mem_bot (h.symm ▸ hmem), ?_⟩
  have hle : closure ({halfReal} : Set (Set.Icc (0 : ℝ) 1)) ≤ rationalSubalgebra :=
    closure_le.mpr (Set.singleton_subset_iff.mpr halfReal_mem_rational)
  exact lt_of_le_of_lt hle rationalSubalgebra_lt_top

end Witnesses

section LeftBranchRing

variable {R : Type u} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The left summand `Set.range HorizontalSumEA.ofLeft` inside
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` forms a sub-sequential effect algebra.
-/
noncomputable def leftBranchSubalgebra :
    SubSequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) where
  carrier := Set.range HorizontalSumEA.ofLeft
  zero_mem' := ⟨0, HorizontalSumEA.ofLeft_zero⟩
  one_mem' := by
    have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
    exact ⟨1, HorizontalSumEA.ofLeft_one⟩
  ocompl_mem' := by
    have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
    rintro _ ⟨x, rfl⟩
    exact ⟨EffectAlgebra.ocompl x, (HorizontalSumEA.ocompl_ofLeft x).symm⟩
  sprod_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨SequentialEffectAlgebra.sprod x y,
      (HorizontalSumEA.sprod_ofLeft_ofLeft x y).symm⟩
  oadd_mem' := by
    rintro _ _ c ⟨x, rfl⟩ ⟨y, rfl⟩ hab
    rw [HorizontalSumEA.oadd_ofLeft, Option.map_eq_some_iff] at hab
    obtain ⟨w, _, rfl⟩ := hab
    exact ⟨w, rfl⟩

/-- Membership characterization for `leftBranchSubalgebra`. -/
@[simp]
theorem mem_leftBranchSubalgebra_iff
    {u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)} :
    u ∈ (leftBranchSubalgebra :
        SubSequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))) ↔
      ∃ x : Set.Icc (0 : R) 1, HorizontalSumEA.ofLeft x = u := by
  rfl

end LeftBranchRing

section LeftBranchComm

variable {R : Type u} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- When `R` is commutative, every pair of elements in `leftBranchSubalgebra` is sequentially
independent, even though `HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` is
non-commutative. -/
theorem seqIndep_leftBranchSubalgebra
    (a b : (leftBranchSubalgebra :
      SubSequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)))) :
    SequentialEffectAlgebra.SeqIndep a b := by
  obtain ⟨x, hx⟩ := mem_leftBranchSubalgebra_iff.mp a.property
  obtain ⟨y, hy⟩ := mem_leftBranchSubalgebra_iff.mp b.property
  rw [seqIndep_coe_iff, ← hx, ← hy, SequentialEffectAlgebra.seqIndep_iff,
    HorizontalSumEA.sprod_ofLeft_ofLeft, HorizontalSumEA.sprod_ofLeft_ofLeft]
  exact congrArg HorizontalSumEA.ofLeft (Subtype.ext (mul_comm (x : R) y))

end LeftBranchComm

section LeftBranchDiv

variable {R : Type u} [DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma half_ne_zero :
    (⟨1 / 2, div_nonneg zero_le_one zero_le_two,
        div_le_one_of_le₀ one_le_two zero_le_two⟩ : Set.Icc (0 : R) 1) ≠ 0 :=
  fun e ↦ ne_of_gt (div_pos (one_pos : (0 : R) < 1) two_pos) (congrArg Subtype.val e)

private lemma half_ne_one :
    (⟨1 / 2, div_nonneg zero_le_one zero_le_two,
        div_le_one_of_le₀ one_le_two zero_le_two⟩ : Set.Icc (0 : R) 1) ≠ 1 := by
  intro e
  have hv : (1 / 2 : R) = 1 := congrArg Subtype.val e
  rw [one_div] at hv
  exact ne_of_lt (inv_lt_one_of_one_lt₀ (one_lt_two : (1 : R) < 2)) hv

/-- `leftBranchSubalgebra` strictly contains `⊥` in
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` for any linearly ordered division ring
`R`. -/
theorem bot_lt_leftBranchSubalgebra :
    (⊥ : SubSequentialEffectAlgebra
        (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))) <
      leftBranchSubalgebra := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  let half : Set.Icc (0 : R) 1 :=
    ⟨1 / 2, div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩
  have hh_not_bot :
      (HorizontalSumEA.ofLeft half :
          HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) ∉
        (⊥ : SubSequentialEffectAlgebra
          (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))) := by
    rw [mem_bot]
    rintro (h0 | h1)
    · exact half_ne_zero (R := R)
        (HorizontalSumEA.ofLeft_injective (h0.trans HorizontalSumEA.ofLeft_zero.symm))
    · exact half_ne_one (R := R)
        (HorizontalSumEA.ofLeft_injective (h1.trans HorizontalSumEA.ofLeft_one.symm))
  exact lt_of_le_of_ne bot_le fun h ↦ hh_not_bot (h.symm ▸ ⟨half, rfl⟩)

/-- `leftBranchSubalgebra` is strictly smaller than `⊤` in
`HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)` for any linearly ordered division ring
`R`. -/
theorem leftBranchSubalgebra_lt_top :
    (leftBranchSubalgebra :
        SubSequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))) <
      ⊤ := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  let half : Set.Icc (0 : R) 1 :=
    ⟨1 / 2, div_nonneg zero_le_one zero_le_two, div_le_one_of_le₀ one_le_two zero_le_two⟩
  have hmem : (HorizontalSumEA.ofRight half :
      HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) ∈
      (leftBranchSubalgebra :
        SubSequentialEffectAlgebra (HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1))) :=
    h ▸ mem_top _
  obtain ⟨x, hx⟩ := mem_leftBranchSubalgebra_iff.mp hmem
  have hx0 : x ≠ 0 := fun e ↦ by
    subst e
    rw [HorizontalSumEA.ofLeft_zero] at hx
    exact half_ne_zero (R := R) (HorizontalSumEA.ofRight_injective
      (hx.symm.trans HorizontalSumEA.ofRight_zero.symm))
  have hx1 : x ≠ 1 := fun e ↦ by
    subst e
    rw [HorizontalSumEA.ofLeft_one] at hx
    exact half_ne_one (R := R) (HorizontalSumEA.ofRight_injective
      (hx.symm.trans HorizontalSumEA.ofRight_one.symm))
  rw [HorizontalSumEA.ofLeft_eq_inl hx0 hx1,
    HorizontalSumEA.ofRight_eq_inr (half_ne_zero (R := R)) (half_ne_one (R := R))] at hx
  cases hx

end LeftBranchDiv

end SubSequentialEffectAlgebra

end QuantumLogic
