module

public import PaperLib.GroupTheory.FixedSubgroup.Quotient
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Reidemeister Numbers, Property $R_\infty$, and $R_\infty$-Nilpotency Degree

For a group endomorphism `F : G →* G`, `MonoidHom.TwistedConjClasses F` (defined in
`PaperLib.GroupTheory.FixedSubgroup.Lang`) is the pointed quotient set `G / ~_F` of
`F`-twisted conjugacy classes under the action `g x ↦ g * x * (F g)⁻¹`. Its extended cardinality
`ENat.card (MonoidHom.TwistedConjClasses F) : ℕ∞` is the **Reidemeister number**
`MonoidHom.reidemeisterNumber F`. A group `G` satisfies **Property $R_\infty$**
(`Group.HasPropertyRInfty G`) if every automorphism `φ : MulAut G` has infinite Reidemeister number
`reidemeisterNumber φ.toMonoidHom = ⊤`, and its **$R_\infty$-nilpotency degree**
(`Group.rInftyNilpotencyDegree G`) is the infimum in `ℕ∞` of all `c ≥ 1` such that the nilpotent
quotient `G ⧸ (⊤ : Subgroup G).lowerCentralSeries c` (corresponding in Mathlib's 0-based lower
central series to `G / γ_{c+1}(G)`) satisfies Property $R_\infty$.

## Main declarations

- `MonoidHom.reidemeisterNumber`, `MonoidHom.reidemeisterNumber_def`,
  `MonoidHom.reidemeisterNumber_pos`, `MonoidHom.reidemeisterNumber_eq_top_iff`,
  `MonoidHom.reidemeisterNumber_lt_top_iff`, `MonoidHom.reidemeisterNumber_eq_one_iff`,
  `MonoidHom.reidemeisterNumber_eq_one_iff_surjective_commutatorMap`,
  `MonoidHom.reidemeisterNumber_le_card`, `MonoidHom.reidemeisterNumber_lt_top_of_finite`:
  Reidemeister number of a group endomorphism and basic positivity, finiteness, and triviality
  characterizations.
- `MulEquiv.twistedConjClassesEquiv`, `MulEquiv.reidemeisterNumber_eq`,
  `MulEquiv.reidemeisterNumber_mulAut_congr`: isomorphism invariance of twisted conjugacy classes
  and Reidemeister numbers along intertwining group isomorphisms.
- `QuotientGroup.reidemeisterNumber_descendEnd_le`,
  `QuotientGroup.reidemeisterNumber_eq_top_of_descendEnd`: Gonçalves–Wong quotient descent
  inequality `R(F̄) ≤ R(F)` along an `F`-invariant normal subgroup.
- `QuotientGroup.reidemeisterNumber_le_card_mul_descendEnd`,
  `QuotientGroup.reidemeisterNumber_eq_top_iff_descendEnd_of_finite`: normal-kernel upper bound
  `R(F) ≤ ENat.card N * R(F̄)` and infinite-Reidemeister equivalence when `N` is finite.
- `Group.HasPropertyRInfty`, `Group.hasPropertyRInfty_def`, `Group.hasPropertyRInfty_iff`,
  `MulEquiv.hasPropertyRInfty_iff`, `Group.not_hasPropertyRInfty_of_finite`,
  `Group.hasPropertyRInfty_of_quotient_characteristic`: Property $R_\infty$, isomorphism invariance,
  failure for finite groups, and ascent from characteristic quotients.
- `Group.rInftyNilpotencyDegree`, `Group.rInftyNilpotencyDegree_def`,
  `Group.rInftyNilpotencyDegree_eq_top_iff`, `Group.rInftyNilpotencyDegree_lt_top_iff`,
  `Group.le_rInftyNilpotencyDegree_iff`, `Group.rInftyNilpotencyDegree_le_natCast`,
  `Group.exists_eq_rInftyNilpotencyDegree_of_lt_top`,
  `Group.hasPropertyRInfty_of_rInftyNilpotencyDegree_lt_top`,
  `Group.rInftyNilpotencyDegree_eq_top_of_not_hasPropertyRInfty`,
  `Group.hasPropertyRInfty_lowerCentralSeries_quotient_mono`, `MulEquiv.rInftyNilpotencyDegree_eq`:
  $R_\infty$-nilpotency degree, extremal and realization characterizations, isomorphism invariance,
  and ascent to `G` and higher nilpotent quotients.
- `Multiplicative.reidemeisterNumber_inv_zmod_three_witness`,
  `Multiplicative.reidemeisterNumber_inv_int`, `Multiplicative.not_hasPropertyRInfty_int`,
  `Multiplicative.rInftyNilpotencyDegree_int_eq_top`, `DihedralGroup.hasPropertyRInfty_zero`,
  `DihedralGroup.not_hasPropertyRInfty_of_ne_zero`: nontrivial finite and infinite group witnesses.

## References

* Wagner C. Sgobbi, Dalton C. Silva, Daniel Vendrúscolo, *The $R_\infty$ property for nilpotent
  quotients of generalized solvable Baumslag-Solitar groups*, arXiv:2208.02647 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonoidHom

section ReidemeisterNumber

variable {G : Type*} [Group G]

/-- The **Reidemeister number** `MonoidHom.reidemeisterNumber F` of a group endomorphism
`F : G →* G`, defined as the extended cardinality `ENat.card (MonoidHom.TwistedConjClasses F)`
in `ℕ∞` of the set of `F`-twisted conjugacy classes in `G`. -/
noncomputable def reidemeisterNumber (F : G →* G) : ℕ∞ :=
  ENat.card (TwistedConjClasses F)

/-- Definitional unfolding of `MonoidHom.reidemeisterNumber`. -/
theorem reidemeisterNumber_def (F : G →* G) :
    reidemeisterNumber F = ENat.card (TwistedConjClasses F) :=
  rfl

/-- Every group endomorphism `F : G →* G` has strictly positive Reidemeister number, since `[1]_F`
lies in `MonoidHom.TwistedConjClasses F`. -/
@[simp]
theorem reidemeisterNumber_pos (F : G →* G) :
    0 < reidemeisterNumber F :=
  ENat.card_pos

/-- Every group endomorphism `F : G →* G` has nonzero Reidemeister number. -/
theorem reidemeisterNumber_ne_zero (F : G →* G) :
    reidemeisterNumber F ≠ 0 :=
  (reidemeisterNumber_pos F).ne'

/-- Every group endomorphism `F : G →* G` has Reidemeister number at least `1`. -/
theorem one_le_reidemeisterNumber (F : G →* G) :
    1 ≤ reidemeisterNumber F :=
  Order.one_le_iff_pos.mpr (reidemeisterNumber_pos F)

/-- The Reidemeister number of `F : G →* G` is infinite (`= ⊤`) if and only if
`MonoidHom.TwistedConjClasses F` is infinite. -/
theorem reidemeisterNumber_eq_top_iff (F : G →* G) :
    reidemeisterNumber F = ⊤ ↔ Infinite (TwistedConjClasses F) :=
  ENat.card_eq_top

/-- The Reidemeister number of `F : G →* G` is finite (`< ⊤`) if and only if
`MonoidHom.TwistedConjClasses F` is finite. -/
theorem reidemeisterNumber_lt_top_iff (F : G →* G) :
    reidemeisterNumber F < ⊤ ↔ Finite (TwistedConjClasses F) :=
  ENat.card_lt_top

/-- The Reidemeister number of `F : G →* G` equals `1` if and only if
`MonoidHom.TwistedConjClasses F` is a subsingleton. -/
theorem reidemeisterNumber_eq_one_iff (F : G →* G) :
    reidemeisterNumber F = 1 ↔ Subsingleton (TwistedConjClasses F) := by
  rw [reidemeisterNumber_def, ENat.card_eq_one_iff_unique, unique_iff_subsingleton_and_nonempty]
  exact and_iff_left inferInstance

/-- The Reidemeister number of `F : G →* G` equals `1` if and only if the Lang map
`MonoidHom.commutatorMap F` is surjective. -/
theorem reidemeisterNumber_eq_one_iff_surjective_commutatorMap (F : G →* G) :
    reidemeisterNumber F = 1 ↔ Function.Surjective (commutatorMap F) :=
  (reidemeisterNumber_eq_one_iff F).trans
    (TwistedConjClasses.subsingleton_iff_surjective_commutatorMap F)

/-- The Reidemeister number of `F : G →* G` is bounded above by the cardinality of `G`. -/
theorem reidemeisterNumber_le_card (F : G →* G) :
    reidemeisterNumber F ≤ ENat.card G :=
  ENat.card_le_card_of_injective (Function.injective_surjInv (TwistedConjClasses.mk_surjective F))

/-- Any endomorphism `F : G →* G` of a finite group `G` has finite Reidemeister number (`< ⊤`). -/
theorem reidemeisterNumber_lt_top_of_finite [Finite G] (F : G →* G) :
    reidemeisterNumber F < ⊤ :=
  (reidemeisterNumber_lt_top_iff F).mpr
    (Finite.of_surjective _ (TwistedConjClasses.mk_surjective F))

/-- Any endomorphism `F : G →* G` of a finite group `G` has Reidemeister number distinct from `⊤`.
-/
theorem reidemeisterNumber_ne_top_of_finite [Finite G] (F : G →* G) :
    reidemeisterNumber F ≠ ⊤ :=
  (reidemeisterNumber_lt_top_of_finite F).ne

end ReidemeisterNumber

end MonoidHom

namespace MulEquiv

section TwistedConjClassesInvariance

variable {G H : Type*} [Group G] [Group H]

/-- An intertwining group isomorphism `e : G ≃* H` (`e ∘ F = F' ∘ e`) has inverse `e.symm`
intertwining `F'` with `F` (`e.symm ∘ F' = F ∘ e.symm`). -/
theorem symm_comp_eq_comp_symm (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    e.symm.toMonoidHom.comp F' = F.comp e.symm.toMonoidHom := by
  ext y
  have h := DFunLike.congr_fun he (e.symm y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h ⊢
  exact e.symm_apply_eq.mpr h.symm

/-- Canonical bijection `MonoidHom.TwistedConjClasses F ≃ MonoidHom.TwistedConjClasses F'`
induced by an intertwining group isomorphism `e : G ≃* H` (`e.toMonoidHom.comp F =
F'.comp e.toMonoidHom`). -/
def twistedConjClassesEquiv (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    MonoidHom.TwistedConjClasses F ≃ MonoidHom.TwistedConjClasses F' where
  toFun := MonoidHom.TwistedConjClasses.map e.toMonoidHom he
  invFun := MonoidHom.TwistedConjClasses.map e.symm.toMonoidHom (e.symm_comp_eq_comp_symm he)
  left_inv q := by
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h x => simp
  right_inv q := by
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h y => simp

/-- Definitional unfolding of `MulEquiv.twistedConjClassesEquiv`. -/
theorem twistedConjClassesEquiv_def (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    e.twistedConjClassesEquiv he =
      { toFun := MonoidHom.TwistedConjClasses.map e.toMonoidHom he
        invFun := MonoidHom.TwistedConjClasses.map e.symm.toMonoidHom (e.symm_comp_eq_comp_symm he)
        left_inv := fun q ↦ by
          induction q using MonoidHom.TwistedConjClasses.induction_on with
          | h x => simp
        right_inv := fun q ↦ by
          induction q using MonoidHom.TwistedConjClasses.induction_on with
          | h y => simp } :=
  rfl

/-- `MulEquiv.twistedConjClassesEquiv e he` maps `[x]_F` to `[e x]_{F'}`. -/
@[simp, grind =]
theorem twistedConjClassesEquiv_mk (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) (x : G) :
    e.twistedConjClassesEquiv he (MonoidHom.TwistedConjClasses.mk F x) =
      MonoidHom.TwistedConjClasses.mk F' (e x) :=
  rfl

/-- `(MulEquiv.twistedConjClassesEquiv e he).symm` maps `[y]_{F'}` to `[e.symm y]_F`. -/
@[simp, grind =]
theorem twistedConjClassesEquiv_symm_mk (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) (y : H) :
    (e.twistedConjClassesEquiv he).symm (MonoidHom.TwistedConjClasses.mk F' y) =
      MonoidHom.TwistedConjClasses.mk F (e.symm y) :=
  rfl

/-- `MulEquiv.twistedConjClassesEquiv e he` preserves the distinguished class `1`. -/
@[simp, grind =]
theorem twistedConjClassesEquiv_one (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    e.twistedConjClassesEquiv he 1 = 1 :=
  MonoidHom.TwistedConjClasses.map_one e.toMonoidHom he

/-- `(MulEquiv.twistedConjClassesEquiv e he).symm` preserves the distinguished class `1`. -/
@[simp, grind =]
theorem twistedConjClassesEquiv_symm_one (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    (e.twistedConjClassesEquiv he).symm 1 = 1 :=
  MonoidHom.TwistedConjClasses.map_one e.symm.toMonoidHom (e.symm_comp_eq_comp_symm he)

/-- Isomorphism invariance of Reidemeister numbers: an intertwining group isomorphism
`e : G ≃* H` (`e.toMonoidHom.comp F = F'.comp e.toMonoidHom`) preserves Reidemeister numbers. -/
theorem reidemeisterNumber_eq (e : G ≃* H) {F : G →* G} {F' : H →* H}
    (he : e.toMonoidHom.comp F = F'.comp e.toMonoidHom) :
    MonoidHom.reidemeisterNumber F = MonoidHom.reidemeisterNumber F' := by
  rw [MonoidHom.reidemeisterNumber_def, MonoidHom.reidemeisterNumber_def]
  exact ENat.card_congr (e.twistedConjClassesEquiv he)

/-- Conjugating an automorphism `φ : MulAut G` along a group isomorphism `e : G ≃* H` preserves
its Reidemeister number. -/
theorem reidemeisterNumber_mulAut_congr (e : G ≃* H) (φ : MulAut G) :
    MonoidHom.reidemeisterNumber (MulAut.congr e φ).toMonoidHom =
      MonoidHom.reidemeisterNumber φ.toMonoidHom := by
  refine (e.reidemeisterNumber_eq ?_).symm
  ext x
  simp

end TwistedConjClassesInvariance

end MulEquiv

namespace QuotientGroup

section ReidemeisterQuotientBounds

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- The canonical pushforward from `MonoidHom.TwistedConjClasses F` to
`MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN)` along `QuotientGroup.mk' N`
is surjective. -/
theorem surjective_twistedConjClasses_map_mk' (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    Function.Surjective
      (MonoidHom.TwistedConjClasses.map (QuotientGroup.mk' N)
        (mk'_comp_eq_descendEnd_comp_mk' N F hN)) := by
  intro q
  induction q using MonoidHom.TwistedConjClasses.induction_on with
  | h a =>
    induction a using QuotientGroup.induction_on with
    | H x => exact ⟨MonoidHom.TwistedConjClasses.mk F x, rfl⟩

/-- **Quotient descent inequality** (Gonçalves–Wong): if `N ◁ G` is an `F`-invariant normal
subgroup, then the Reidemeister number of the induced quotient endomorphism
`QuotientGroup.descendEnd N F hN` is at most `MonoidHom.reidemeisterNumber F`. -/
theorem reidemeisterNumber_descendEnd_le (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    MonoidHom.reidemeisterNumber (QuotientGroup.descendEnd N F hN) ≤
      MonoidHom.reidemeisterNumber F := by
  rw [MonoidHom.reidemeisterNumber_def, MonoidHom.reidemeisterNumber_def]
  exact ENat.card_le_card_of_injective
    (Function.injective_surjInv (surjective_twistedConjClasses_map_mk' N F hN))

/-- If the induced quotient endomorphism `QuotientGroup.descendEnd N F hN` on `G ⧸ N` has
infinite Reidemeister number, then `F` has infinite Reidemeister number on `G`. -/
theorem reidemeisterNumber_eq_top_of_descendEnd (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N)
    (h : MonoidHom.reidemeisterNumber (QuotientGroup.descendEnd N F hN) = ⊤) :
    MonoidHom.reidemeisterNumber F = ⊤ :=
  eq_top_iff.mpr (h ▸ reidemeisterNumber_descendEnd_le N F hN)

/-- **Normal-kernel upper bound**: if `N ◁ G` is an `F`-invariant normal subgroup, then
`reidemeisterNumber F ≤ ENat.card N * reidemeisterNumber (QuotientGroup.descendEnd N F hN)`. -/
theorem reidemeisterNumber_le_card_mul_descendEnd (F : G →* G) (hN : ∀ x ∈ N, F x ∈ N) :
    MonoidHom.reidemeisterNumber F ≤
      ENat.card N * MonoidHom.reidemeisterNumber (QuotientGroup.descendEnd N F hN) := by
  classical
  have hcomp : Function.Surjective
      (fun g : G ↦ MonoidHom.TwistedConjClasses.mk
        (QuotientGroup.descendEnd N F hN) (QuotientGroup.mk g)) := by
    intro q
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h a =>
      induction a using QuotientGroup.induction_on with
      | H x => exact ⟨x, rfl⟩
  let rep : MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN) → G :=
    Function.surjInv hcomp
  have hrep : ∀ q, MonoidHom.TwistedConjClasses.mk
      (QuotientGroup.descendEnd N F hN) (QuotientGroup.mk (rep q)) = q :=
    Function.surjInv_eq hcomp
  let ψ : ↥N × MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN) →
      MonoidHom.TwistedConjClasses F :=
    fun p ↦ MonoidHom.TwistedConjClasses.mk F ((p.1 : G) * rep p.2)
  have hψ : Function.Surjective ψ := by
    intro c
    obtain ⟨y, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective F c
    let q : MonoidHom.TwistedConjClasses (QuotientGroup.descendEnd N F hN) :=
      MonoidHom.TwistedConjClasses.mk (QuotientGroup.descendEnd N F hN) (QuotientGroup.mk y)
    have hmk : MonoidHom.TwistedConjClasses.mk (QuotientGroup.descendEnd N F hN)
        (QuotientGroup.mk y) =
      MonoidHom.TwistedConjClasses.mk (QuotientGroup.descendEnd N F hN)
        (QuotientGroup.mk (rep q)) := (hrep q).symm
    rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff] at hmk
    obtain ⟨qg, hqg⟩ := hmk
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qg
    have hqeq : (QuotientGroup.mk (MonoidHom.twistedConj F g y) : G ⧸ N) =
        QuotientGroup.mk (rep q) := by
      have hmap := MonoidHom.map_twistedConj (QuotientGroup.mk' N)
        (mk'_comp_eq_descendEnd_comp_mk' N F hN) g y
      simpa only [QuotientGroup.mk'_apply] using hmap.trans hqg
    have hn : MonoidHom.twistedConj F g y * (rep q)⁻¹ ∈ N := by
      rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem]
      exact hqeq
    refine ⟨(⟨MonoidHom.twistedConj F g y * (rep q)⁻¹, hn⟩, q), ?_⟩
    dsimp [ψ]
    rw [inv_mul_cancel_right]
    exact ((MonoidHom.TwistedConjClasses.mk_eq_mk_iff).mpr ⟨g, rfl⟩).symm
  rw [MonoidHom.reidemeisterNumber_def, MonoidHom.reidemeisterNumber_def, ← ENat.card_prod]
  exact ENat.card_le_card_of_injective (Function.injective_surjInv hψ)

/-- When `N ◁ G` is finite and `F`-invariant, `F` has infinite Reidemeister number on `G` if
and only if `QuotientGroup.descendEnd N F hN` has infinite Reidemeister number on `G ⧸ N`. -/
theorem reidemeisterNumber_eq_top_iff_descendEnd_of_finite [Finite N] (F : G →* G)
    (hN : ∀ x ∈ N, F x ∈ N) :
    MonoidHom.reidemeisterNumber F = ⊤ ↔
      MonoidHom.reidemeisterNumber (QuotientGroup.descendEnd N F hN) = ⊤ := by
  refine ⟨fun htop ↦ ?_, reidemeisterNumber_eq_top_of_descendEnd N F hN⟩
  by_contra hne
  have hfinN : ENat.card N ≠ ⊤ := (ENat.card_lt_top.mpr ‹Finite N›).ne
  have hmul : ENat.card N *
      MonoidHom.reidemeisterNumber (QuotientGroup.descendEnd N F hN) ≠ ⊤ :=
    WithTop.mul_ne_top hfinN hne
  have hle := reidemeisterNumber_le_card_mul_descendEnd N F hN
  rw [htop, top_le_iff] at hle
  exact hmul hle

end ReidemeisterQuotientBounds

end QuotientGroup

namespace Group

section PropertyRInfty

/-- A group `G` satisfies **Property $R_\infty$** (`Group.HasPropertyRInfty G`) if every group
automorphism `φ : MulAut G` has infinite Reidemeister number (`= ⊤`). -/
def HasPropertyRInfty (G : Type*) [Group G] : Prop :=
  ∀ φ : MulAut G, MonoidHom.reidemeisterNumber φ.toMonoidHom = ⊤

/-- Definitional unfolding of `Group.HasPropertyRInfty`. -/
theorem hasPropertyRInfty_def (G : Type*) [Group G] :
    HasPropertyRInfty G = ∀ φ : MulAut G, MonoidHom.reidemeisterNumber φ.toMonoidHom = ⊤ :=
  rfl

/-- Equivalence characterization of `Group.HasPropertyRInfty`. -/
@[simp, grind =]
theorem hasPropertyRInfty_iff {G : Type*} [Group G] :
    HasPropertyRInfty G ↔ ∀ φ : MulAut G, MonoidHom.reidemeisterNumber φ.toMonoidHom = ⊤ :=
  Iff.rfl

/-- Isomorphism invariance of Property $R_\infty$: isomorphic groups either both satisfy Property
$R_\infty$ or neither does. -/
theorem _root_.MulEquiv.hasPropertyRInfty_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasPropertyRInfty G ↔ HasPropertyRInfty H := by
  rw [Group.hasPropertyRInfty_iff (G := G), Group.hasPropertyRInfty_iff (G := H)]
  refine ⟨fun hG ψ ↦ ?_, fun hH φ ↦ ?_⟩
  · have h := hG ((MulAut.congr e.symm) ψ)
    rw [MulEquiv.reidemeisterNumber_mulAut_congr] at h
    exact h
  · have h := hH ((MulAut.congr e) φ)
    rw [MulEquiv.reidemeisterNumber_mulAut_congr] at h
    exact h

/-- No finite group satisfies Property $R_\infty$. -/
theorem not_hasPropertyRInfty_of_finite (G : Type*) [Group G] [Finite G] :
    ¬ HasPropertyRInfty G := by
  intro h
  have h1 := h (1 : MulAut G)
  exact MonoidHom.reidemeisterNumber_ne_top_of_finite (1 : MulAut G).toMonoidHom h1

/-- If `N ◁ G` is a characteristic subgroup of `G` such that the quotient `G ⧸ N` satisfies
Property $R_\infty$, then `G` also satisfies Property $R_\infty$. -/
theorem hasPropertyRInfty_of_quotient_characteristic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [hchar : N.Characteristic] (hQ : HasPropertyRInfty (G ⧸ N)) :
    HasPropertyRInfty G := by
  intro φ
  have hmap : N.map φ.toMonoidHom = N := Subgroup.characteristic_iff_map_eq.mp hchar φ
  have hN : ∀ x ∈ N, φ.toMonoidHom x ∈ N := fun x hx ↦ hmap ▸ Subgroup.mem_map_of_mem _ hx
  let φbar : MulAut (G ⧸ N) := QuotientGroup.congr N N φ hmap
  have hbar : φbar.toMonoidHom = QuotientGroup.descendEnd N φ.toMonoidHom hN := by
    ext x
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.descendEnd_mk]
    exact QuotientGroup.congr_mk N N φ hmap x
  refine QuotientGroup.reidemeisterNumber_eq_top_of_descendEnd N φ.toMonoidHom hN ?_
  rw [← hbar]
  exact hQ φbar

end PropertyRInfty

section RInftyNilpotencyDegree

/-- The **$R_\infty$-nilpotency degree** of a group `G`, defined as the infimum in `ℕ∞` of all
integers `k ≥ 1` for which the nilpotent quotient `G ⧸ (⊤ : Subgroup G).lowerCentralSeries k`
(corresponding to `G / γ_{k+1}(G)`) satisfies Property $R_\infty$, or `⊤` if no such quotient has
Property $R_\infty$. -/
noncomputable def rInftyNilpotencyDegree (G : Type*) [Group G] : ℕ∞ :=
  sInf { c : ℕ∞ |
    ∃ k : ℕ, 1 ≤ k ∧ c = k ∧ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) }

/-- Definitional unfolding of `Group.rInftyNilpotencyDegree`. -/
theorem rInftyNilpotencyDegree_def (G : Type*) [Group G] :
    rInftyNilpotencyDegree G =
      sInf { c : ℕ∞ |
        ∃ k : ℕ, 1 ≤ k ∧ c = k ∧ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) } :=
  rfl

/-- `Group.rInftyNilpotencyDegree G = ⊤` if and only if no nilpotent quotient
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` (`k ≥ 1`) satisfies Property $R_\infty$. -/
theorem rInftyNilpotencyDegree_eq_top_iff (G : Type*) [Group G] :
    rInftyNilpotencyDegree G = ⊤ ↔
      ∀ k : ℕ, 1 ≤ k → ¬ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) := by
  rw [rInftyNilpotencyDegree_def]
  constructor
  · intro htop k hk hR
    have hle : (⊤ : ℕ∞) ≤ (k : ℕ∞) := htop ▸ sInf_le ⟨k, hk, rfl, hR⟩
    exact (ENat.natCast_lt_top k).not_ge hle
  · intro hnone
    have hempty : { c : ℕ∞ |
        ∃ k : ℕ, 1 ≤ k ∧ c = k ∧
          HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) } = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k hk _ hR
      exact hnone k hk hR
    rw [hempty, sInf_empty]

/-- `Group.rInftyNilpotencyDegree G < ⊤` if and only if at least one nilpotent quotient
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` (`k ≥ 1`) satisfies Property $R_\infty$. -/
theorem rInftyNilpotencyDegree_lt_top_iff (G : Type*) [Group G] :
    rInftyNilpotencyDegree G < ⊤ ↔
      ∃ k : ℕ, 1 ≤ k ∧ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) := by
  rw [lt_top_iff_ne_top, ne_eq, rInftyNilpotencyDegree_eq_top_iff]
  push Not
  rfl

/-- Lower-bound characterization of `Group.rInftyNilpotencyDegree G`: `c ≤ rInftyNilpotencyDegree G`
if and only if every `k ≥ 1` whose quotient `G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` has
Property $R_\infty$ satisfies `c ≤ k`. -/
theorem le_rInftyNilpotencyDegree_iff (G : Type*) [Group G] {c : ℕ∞} :
    c ≤ rInftyNilpotencyDegree G ↔
      ∀ k : ℕ, 1 ≤ k → HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) →
        c ≤ (k : ℕ∞) := by
  rw [rInftyNilpotencyDegree_def, le_sInf_iff]
  constructor
  · intro h k hk hR
    exact h (k : ℕ∞) ⟨k, hk, rfl, hR⟩
  · rintro h x ⟨k, hk, rfl, hR⟩
    exact h k hk hR

/-- If `G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` has Property $R_\infty$ for some `k ≥ 1`,
then `Group.rInftyNilpotencyDegree G ≤ k`. -/
theorem rInftyNilpotencyDegree_le_natCast {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k)
    (h : HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)) :
    rInftyNilpotencyDegree G ≤ k :=
  sInf_le ⟨k, hk, rfl, h⟩

/-- The $R_\infty$-nilpotency degree of any group `G` is at least `1`. -/
theorem one_le_rInftyNilpotencyDegree (G : Type*) [Group G] :
    1 ≤ rInftyNilpotencyDegree G :=
  (le_rInftyNilpotencyDegree_iff G).mpr fun _ hk _ ↦ mod_cast hk

/-- When `Group.rInftyNilpotencyDegree G < ⊤`, the infimum is attained at some `k ≥ 1` for which
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` satisfies Property $R_\infty$. -/
theorem exists_eq_rInftyNilpotencyDegree_of_lt_top {G : Type*} [Group G]
    (h : rInftyNilpotencyDegree G < ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ rInftyNilpotencyDegree G = k ∧
      HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) :=
    (rInftyNilpotencyDegree_lt_top_iff G).mp h
  let k₀ : ℕ := Nat.find hex
  have hk₀ : 1 ≤ k₀ ∧ HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k₀) :=
    Nat.find_spec hex
  refine ⟨k₀, hk₀.1, le_antisymm (rInftyNilpotencyDegree_le_natCast hk₀.1 hk₀.2) ?_, hk₀.2⟩
  refine (le_rInftyNilpotencyDegree_iff G).mpr fun k hk hR ↦ ?_
  exact mod_cast Nat.find_min' hex ⟨hk, hR⟩

/-- If `Group.rInftyNilpotencyDegree G < ⊤`, then `G` itself satisfies Property $R_\infty$. -/
theorem hasPropertyRInfty_of_rInftyNilpotencyDegree_lt_top {G : Type*} [Group G]
    (h : rInftyNilpotencyDegree G < ⊤) :
    HasPropertyRInfty G := by
  obtain ⟨k, _, _, hR⟩ := exists_eq_rInftyNilpotencyDegree_of_lt_top h
  exact hasPropertyRInfty_of_quotient_characteristic
    ((⊤ : Subgroup G).lowerCentralSeries k) hR

/-- If `G` fails Property $R_\infty$, then its $R_\infty$-nilpotency degree is `⊤`. -/
theorem rInftyNilpotencyDegree_eq_top_of_not_hasPropertyRInfty {G : Type*} [Group G]
    (h : ¬ HasPropertyRInfty G) :
    rInftyNilpotencyDegree G = ⊤ := by
  by_contra hne
  exact h (hasPropertyRInfty_of_rInftyNilpotencyDegree_lt_top (lt_top_iff_ne_top.mpr hne))

/-- Every finite group has $R_\infty$-nilpotency degree `⊤`. -/
theorem rInftyNilpotencyDegree_eq_top_of_finite (G : Type*) [Group G] [Finite G] :
    rInftyNilpotencyDegree G = ⊤ :=
  rInftyNilpotencyDegree_eq_top_of_not_hasPropertyRInfty (not_hasPropertyRInfty_of_finite G)

/-- Monotonicity of Property $R_\infty$ along the lower central quotient tower: if `k ≤ m` and
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries k` satisfies Property $R_\infty$, then
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries m` also satisfies Property $R_\infty$. -/
theorem hasPropertyRInfty_lowerCentralSeries_quotient_mono {G : Type*} [Group G] {k m : ℕ}
    (hkm : k ≤ m) (hk : HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k)) :
    HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries m) := by
  let Lm : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries m
  let Lk : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries k
  have hle : Lm ≤ Lk := (⊤ : Subgroup G).lowerCentralSeries_antitone hkm
  have hmap : Lk.map (QuotientGroup.mk' Lm) =
      (⊤ : Subgroup (G ⧸ Lm)).lowerCentralSeries k := by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _
      (QuotientGroup.mk'_surjective Lm)]
  let e : (G ⧸ Lm) ⧸ (⊤ : Subgroup (G ⧸ Lm)).lowerCentralSeries k ≃* G ⧸ Lk :=
    (QuotientGroup.quotientMulEquivOfEq hmap.symm).trans
      (QuotientGroup.quotientQuotientEquivQuotient Lm Lk hle)
  have hQ : HasPropertyRInfty ((G ⧸ Lm) ⧸ (⊤ : Subgroup (G ⧸ Lm)).lowerCentralSeries k) :=
    e.hasPropertyRInfty_iff.mpr hk
  exact hasPropertyRInfty_of_quotient_characteristic
    ((⊤ : Subgroup (G ⧸ Lm)).lowerCentralSeries k) hQ

/-- Isomorphism invariance of the $R_\infty$-nilpotency degree: isomorphic groups have equal
$R_\infty$-nilpotency degrees. -/
theorem _root_.MulEquiv.rInftyNilpotencyDegree_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    rInftyNilpotencyDegree G = rInftyNilpotencyDegree H := by
  have hset :
      { c : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ c = k ∧
          HasPropertyRInfty (G ⧸ (⊤ : Subgroup G).lowerCentralSeries k) } =
        { c : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ c = k ∧
          HasPropertyRInfty (H ⧸ (⊤ : Subgroup H).lowerCentralSeries k) } := by
    ext c
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hmap : ((⊤ : Subgroup G).lowerCentralSeries k).map e.toMonoidHom =
        (⊤ : Subgroup H).lowerCentralSeries k := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
    exact (QuotientGroup.congr ((⊤ : Subgroup G).lowerCentralSeries k)
      ((⊤ : Subgroup H).lowerCentralSeries k) e hmap).hasPropertyRInfty_iff
  rw [rInftyNilpotencyDegree_def, rInftyNilpotencyDegree_def, hset]

end RInftyNilpotencyDegree

end Group

namespace Multiplicative

section Witnesses

/-- Nontrivial finite-group witness with Reidemeister number `1`: on `Multiplicative (ZMod 3)`,
the inversion automorphism `invMonoidHom` has Reidemeister number `1`. -/
theorem reidemeisterNumber_inv_zmod_three_witness :
    Nontrivial (Multiplicative (ZMod 3)) ∧
      MonoidHom.reidemeisterNumber
        (invMonoidHom : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3)) = 1 :=
  ⟨MonoidHom.TwistedConjClasses.subsingleton_multiplicative_zmod_three_witness.1,
    (MonoidHom.reidemeisterNumber_eq_one_iff _).mpr
      MonoidHom.TwistedConjClasses.subsingleton_multiplicative_zmod_three_witness.2⟩

private def intInvMulAut : MulAut (Multiplicative ℤ) where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv g := inv_inv g
  right_inv g := inv_inv g
  map_mul' x y := mul_inv x y

private theorem int_twistedConj_inv_eq (g x : Multiplicative ℤ) :
    MonoidHom.twistedConj intInvMulAut.toMonoidHom g x =
      Multiplicative.ofAdd (Multiplicative.toAdd x + 2 * Multiplicative.toAdd g) := by
  rw [MonoidHom.twistedConj_def]
  apply Multiplicative.toAdd.injective
  simp only [intInvMulAut, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    toAdd_mul, toAdd_inv, toAdd_ofAdd]
  ring

/-- On the nontrivial infinite cyclic group `Multiplicative ℤ`, inversion `invMonoidHom` has
Reidemeister number `2`. -/
theorem reidemeisterNumber_inv_int :
    MonoidHom.reidemeisterNumber
      (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ) = 2 := by
  have hhom : (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ) =
      intInvMulAut.toMonoidHom := rfl
  rw [hhom, MonoidHom.reidemeisterNumber_def]
  let f : Bool → MonoidHom.TwistedConjClasses intInvMulAut.toMonoidHom := fun b ↦
    MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom
      (Multiplicative.ofAdd (if b then 1 else 0))
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro b₁ b₂ h
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        change (1 : MonoidHom.TwistedConjClasses intInvMulAut.toMonoidHom) =
          MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom (Multiplicative.ofAdd 1) at h
        rw [eq_comm, MonoidHom.TwistedConjClasses.mk_eq_one_iff] at h
        obtain ⟨g, hg⟩ := h
        rw [← MonoidHom.twistedConj_one_right] at hg
        change intInvMulAut.toMonoidHom.twistedConj g 1 = Multiplicative.ofAdd 1 at hg
        rw [int_twistedConj_inv_eq] at hg
        have hadd := congrArg Multiplicative.toAdd hg
        simp only [toAdd_one, zero_add, toAdd_ofAdd] at hadd
        omega
      · exfalso
        change MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom
          (Multiplicative.ofAdd 1) = 1 at h
        rw [MonoidHom.TwistedConjClasses.mk_eq_one_iff] at h
        obtain ⟨g, hg⟩ := h
        rw [← MonoidHom.twistedConj_one_right] at hg
        change intInvMulAut.toMonoidHom.twistedConj g 1 = Multiplicative.ofAdd 1 at hg
        rw [int_twistedConj_inv_eq] at hg
        have hadd := congrArg Multiplicative.toAdd hg
        simp only [toAdd_one, zero_add, toAdd_ofAdd] at hadd
        omega
      · rfl
    · intro q
      obtain ⟨x, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ q
      let k : ℤ := Multiplicative.toAdd x
      let g : Multiplicative ℤ := Multiplicative.ofAdd (k / 2)
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · refine ⟨false, ?_⟩
        change MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom (Multiplicative.ofAdd 0) =
          MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom x
        rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff]
        refine ⟨g, ?_⟩
        rw [int_twistedConj_inv_eq]
        apply Multiplicative.toAdd.injective
        simp only [g, toAdd_ofAdd]
        change 0 + 2 * (k / 2) = k
        omega
      · refine ⟨true, ?_⟩
        change MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom (Multiplicative.ofAdd 1) =
          MonoidHom.TwistedConjClasses.mk intInvMulAut.toMonoidHom x
        rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, MonoidHom.isTwistedConj_iff]
        refine ⟨g, ?_⟩
        rw [int_twistedConj_inv_eq]
        apply Multiplicative.toAdd.injective
        simp only [g, toAdd_ofAdd]
        change 1 + 2 * (k / 2) = k
        omega
  rw [ENat.card_congr (Equiv.ofBijective f hbij).symm, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]
  rfl

/-- The nontrivial infinite cyclic group `Multiplicative ℤ` fails Property $R_\infty$. -/
theorem not_hasPropertyRInfty_int : ¬ Group.HasPropertyRInfty (Multiplicative ℤ) := by
  intro hR
  have h2 := hR intInvMulAut
  have hhom : intInvMulAut.toMonoidHom =
      (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ) := rfl
  rw [hhom, reidemeisterNumber_inv_int] at h2
  exact absurd h2 (by decide)

/-- The infinite cyclic group `Multiplicative ℤ` has $R_\infty$-nilpotency degree `⊤`. -/
theorem rInftyNilpotencyDegree_int_eq_top :
    Group.rInftyNilpotencyDegree (Multiplicative ℤ) = ⊤ :=
  Group.rInftyNilpotencyDegree_eq_top_of_not_hasPropertyRInfty not_hasPropertyRInfty_int

end Witnesses

end Multiplicative

namespace DihedralGroup

section Witnesses

private theorem infinite_twistedConjClasses_of_bound {G : Type*} [Group G] (F : G →* G)
    (x : ℕ → G)
    (hinj : ∀ m n : ℕ, MonoidHom.IsTwistedConj F (x m) (x n) → m = n) :
    MonoidHom.reidemeisterNumber F = ⊤ := by
  rw [MonoidHom.reidemeisterNumber_eq_top_iff]
  refine Infinite.of_injective (fun n ↦ MonoidHom.TwistedConjClasses.mk F (x n)) ?_
  intro m n h
  rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff] at h
  exact hinj m n h

private def rZ (i : ℤ) : DihedralGroup 0 := r i

private def srZ (i : ℤ) : DihedralGroup 0 := sr i

private theorem rZ_mul_rZ (i j : ℤ) : rZ i * rZ j = rZ (i + j) := r_mul_r i j

private theorem rZ_mul_srZ (i j : ℤ) : rZ i * srZ j = srZ (j - i) := r_mul_sr i j

private theorem srZ_mul_rZ (i j : ℤ) : srZ i * rZ j = srZ (i + j) := sr_mul_r i j

private theorem srZ_mul_srZ (i j : ℤ) : srZ i * srZ j = rZ (j - i) := sr_mul_sr i j

private theorem inv_rZ (i : ℤ) : (rZ i)⁻¹ = rZ (-i) := inv_r i

private theorem inv_srZ (i : ℤ) : (srZ i)⁻¹ = srZ i := inv_sr i

private theorem rZ_inj {i j : ℤ} (h : rZ i = rZ j) : i = j := r.inj h

private theorem srZ_inj {i j : ℤ} (h : srZ i = srZ j) : i = j := sr.inj h

private theorem rZ_eq_or_srZ (g : DihedralGroup 0) :
    (∃ i : ℤ, g = rZ i) ∨ (∃ i : ℤ, g = srZ i) := by
  rcases g with k | k
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨k, rfl⟩

private theorem rZ_zero_eq_one : rZ 0 = 1 := rfl

private theorem rZ_pow (d : ℤ) (k : ℕ) : rZ d ^ k = rZ (d * k) := by
  induction k with
  | zero => simp [rZ_zero_eq_one]
  | succ k ih =>
    rw [pow_succ, ih, rZ_mul_rZ]
    congr 1
    push_cast
    ring

private theorem rZ_zpow (d i : ℤ) : rZ d ^ i = rZ (d * i) := by
  cases i with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, rZ_pow]
  | negSucc n =>
    simp only [zpow_negSucc, rZ_pow, inv_rZ]
    congr 1
    rw [Int.negSucc_eq]
    push_cast
    ring

private theorem srZ_zero_sq : srZ 0 ^ 2 = 1 := by
  rw [sq, srZ_mul_srZ, sub_self, rZ_zero_eq_one]

private theorem srZ_ne_rZ (i j : ℤ) : srZ i ≠ rZ j := by
  intro h
  cases h

private theorem twistedConj_rZ_of_r_fixed (φ : MulAut (DihedralGroup 0))
    {a : ℤ} (h_r : ∀ i : ℤ, φ (rZ i) = rZ i) (h_sr : ∀ i : ℤ, φ (srZ i) = srZ (a + i))
    (g : DihedralGroup 0) (i : ℤ) :
    MonoidHom.twistedConj φ.toMonoidHom g (rZ i) = rZ i ∨
      MonoidHom.twistedConj φ.toMonoidHom g (rZ i) = rZ (a - i) := by
  rw [MonoidHom.twistedConj_def]
  rcases rZ_eq_or_srZ g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    simp only [MulEquiv.coe_toMonoidHom, h_r k, inv_rZ, rZ_mul_rZ]
    congr 1
    ring
  · right
    simp only [MulEquiv.coe_toMonoidHom, h_sr k, inv_srZ, srZ_mul_rZ, srZ_mul_srZ]
    congr 1
    ring

private theorem twistedConj_srZ_of_r_neg (φ : MulAut (DihedralGroup 0))
    {a : ℤ} (h_r : ∀ i : ℤ, φ (rZ i) = rZ (-i)) (h_sr : ∀ i : ℤ, φ (srZ i) = srZ (a - i))
    (g : DihedralGroup 0) (i : ℤ) :
    MonoidHom.twistedConj φ.toMonoidHom g (srZ i) = srZ i ∨
      MonoidHom.twistedConj φ.toMonoidHom g (srZ i) = srZ (a - i) := by
  rw [MonoidHom.twistedConj_def]
  rcases rZ_eq_or_srZ g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    simp only [MulEquiv.coe_toMonoidHom, h_r k, inv_rZ, neg_neg, rZ_mul_srZ, srZ_mul_rZ]
    congr 1
    ring
  · right
    simp only [MulEquiv.coe_toMonoidHom, h_sr k, inv_srZ, srZ_mul_srZ, rZ_mul_srZ]
    congr 1
    ring

/-- The nontrivial infinite dihedral group `DihedralGroup 0` satisfies Property $R_\infty$. -/
theorem hasPropertyRInfty_zero : Group.HasPropertyRInfty (DihedralGroup 0) := by
  intro φ
  have hr1_ne_sr : ∀ c : ℤ, φ (rZ 1) ≠ srZ c := by
    intro c h
    have hsq : φ (rZ 1 ^ 2) = 1 := by
      rw [map_pow, h, sq, srZ_mul_srZ, sub_self, rZ_zero_eq_one]
    have h2 : rZ 1 ^ 2 = 1 := φ.injective (hsq.trans (map_one φ).symm)
    rw [sq, rZ_mul_rZ, ← rZ_zero_eq_one] at h2
    exact absurd (rZ_inj h2) (by decide)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, φ (rZ 1) = rZ d := by
    rcases rZ_eq_or_srZ (φ (rZ 1)) with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact ⟨d, hd⟩
    · exact absurd hd (hr1_ne_sr d)
  have hsymm_ne_sr : ∀ c : ℤ, φ.symm (rZ 1) ≠ srZ c := by
    intro c h
    have hsq : φ.symm (rZ 1 ^ 2) = 1 := by
      rw [map_pow, h, sq, srZ_mul_srZ, sub_self, rZ_zero_eq_one]
    have h2 : rZ 1 ^ 2 = 1 := φ.symm.injective (hsq.trans (map_one φ.symm).symm)
    rw [sq, rZ_mul_rZ, ← rZ_zero_eq_one] at h2
    exact absurd (rZ_inj h2) (by decide)
  obtain ⟨d', hd'⟩ : ∃ d' : ℤ, φ.symm (rZ 1) = rZ d' := by
    rcases rZ_eq_or_srZ (φ.symm (rZ 1)) with ⟨d', hd'⟩ | ⟨d', hd'⟩
    · exact ⟨d', hd'⟩
    · exact absurd hd' (hsymm_ne_sr d')
  have hφ_r : ∀ i : ℤ, φ (rZ i) = rZ (d * i) := by
    intro i
    have hpow : rZ 1 ^ i = rZ i := by rw [rZ_zpow, one_mul]
    rw [← hpow, map_zpow, hd, rZ_zpow]
  have hφ_symm_r : ∀ i : ℤ, φ.symm (rZ i) = rZ (d' * i) := by
    intro i
    have hpow : rZ 1 ^ i = rZ i := by rw [rZ_zpow, one_mul]
    rw [← hpow, map_zpow, hd', rZ_zpow]
  have hdd' : d * d' = 1 := by
    have h1 : φ (φ.symm (rZ 1)) = rZ 1 := φ.apply_symm_apply (rZ 1)
    rw [hφ_symm_r 1, mul_one, hφ_r d'] at h1
    exact rZ_inj h1
  have hd_pm : d = 1 ∨ d = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdd' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hsr0_ne_r : ∀ c : ℤ, φ (srZ 0) ≠ rZ c := by
    intro c h
    have hsq : φ (srZ 0 ^ 2) = rZ (2 * c) := by
      rw [map_pow, h, sq, rZ_mul_rZ]
      congr 1
      ring
    rw [srZ_zero_sq, map_one, ← rZ_zero_eq_one] at hsq
    have hc : c = 0 := by
      have hcz := rZ_inj hsq
      omega
    rw [hc, rZ_zero_eq_one] at h
    have h0 : srZ 0 = 1 := φ.injective (h.trans (map_one φ).symm)
    rw [← rZ_zero_eq_one] at h0
    exact srZ_ne_rZ 0 0 h0
  obtain ⟨a, ha⟩ : ∃ a : ℤ, φ (srZ 0) = srZ a := by
    rcases rZ_eq_or_srZ (φ (srZ 0)) with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact absurd ha (hsr0_ne_r a)
    · exact ⟨a, ha⟩
  have hφ_sr : ∀ i : ℤ, φ (srZ i) = srZ (a + d * i) := by
    intro i
    have hmul : srZ i = srZ 0 * rZ i := by rw [srZ_mul_rZ, zero_add]
    rw [hmul, map_mul, ha, hφ_r i, srZ_mul_rZ]
  have habs : 0 ≤ |a| := abs_nonneg a
  have hle : a ≤ |a| := le_abs_self a
  rcases hd_pm with rfl | rfl
  · have h_r : ∀ i : ℤ, φ (rZ i) = rZ i := fun i ↦ by rw [hφ_r i, one_mul]
    have h_sr : ∀ i : ℤ, φ (srZ i) = srZ (a + i) := fun i ↦ by rw [hφ_sr i, one_mul]
    refine infinite_twistedConjClasses_of_bound φ.toMonoidHom
      (fun n : ℕ ↦ rZ (|a| + 1 + (n : ℤ))) fun m n hmn ↦ ?_
    obtain ⟨g, hg⟩ := hmn
    rcases twistedConj_rZ_of_r_fixed φ h_r h_sr g (|a| + 1 + (m : ℤ)) with h1 | h2
    · have hEq : |a| + 1 + (m : ℤ) = |a| + 1 + (n : ℤ) := rZ_inj (h1.symm.trans hg)
      omega
    · have hEq : a - (|a| + 1 + (m : ℤ)) = |a| + 1 + (n : ℤ) := rZ_inj (h2.symm.trans hg)
      omega
  · have h_r : ∀ i : ℤ, φ (rZ i) = rZ (-i) := fun i ↦ by
      rw [hφ_r i]
      congr 1
      ring
    have h_sr : ∀ i : ℤ, φ (srZ i) = srZ (a - i) := fun i ↦ by
      rw [hφ_sr i]
      congr 1
      ring
    refine infinite_twistedConjClasses_of_bound φ.toMonoidHom
      (fun n : ℕ ↦ srZ (|a| + 1 + (n : ℤ))) fun m n hmn ↦ ?_
    obtain ⟨g, hg⟩ := hmn
    rcases twistedConj_srZ_of_r_neg φ h_r h_sr g (|a| + 1 + (m : ℤ)) with h1 | h2
    · have hEq : |a| + 1 + (m : ℤ) = |a| + 1 + (n : ℤ) := srZ_inj (h1.symm.trans hg)
      omega
    · have hEq : a - (|a| + 1 + (m : ℤ)) = |a| + 1 + (n : ℤ) := srZ_inj (h2.symm.trans hg)
      omega

/-- Every finite dihedral group `DihedralGroup n` (`n ≠ 0`) fails Property $R_\infty$. -/
theorem not_hasPropertyRInfty_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ¬ Group.HasPropertyRInfty (DihedralGroup n) := by
  have : NeZero n := ⟨hn⟩
  exact Group.not_hasPropertyRInfty_of_finite (DihedralGroup n)

end Witnesses

end DihedralGroup
