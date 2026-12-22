module

public import Mathlib.Order.Heyting.Regular
public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Order.Lattice.Pentagon

/-!
# Pseudocomplemented Posets, Lattices, and the Glivenko–Frink Boolean Skeleton

This module develops both general pseudocomplemented posets `(P, ≤, ᶜ, ⊥)` satisfying
`lowerBounds {x, y} = {⊥} ↔ y ≤ xᶜ` (without binary meets or joins) and general (not necessarily
distributive or modular) pseudocomplemented lattices `(L, ⊔, ⊓, ᶜ, ⊥)` satisfying
`x ⊓ y = ⊥ ↔ y ≤ xᶜ`, constructs the canonical bridge
`ComplPseudocomplementedLattice.toPseudocomplementedPoset`, proves order-determination
extensionality and the non-distributive pseudocomplement calculus (including `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`
and `(x ⊓ y)ᶜᶜ = xᶜᶜ ⊓ yᶜᶜ`), develops regular (`Heyting.IsRegular`) and dense elements alongside
the Glivenko–Frink Boolean skeleton `Skeleton L`, and constructs the `PentagonN5` and `DiamondM3`
separation witnesses, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Order.PseudocomplementedPoset`, `Order.PseudocomplementedPoset.ofIsGreatest`,
  `Prod.instPseudocomplementedPoset`, `Pi.instPseudocomplementedPoset`,
  `OrderIso.pseudocomplementedPoset`, `Order.PseudocomplementedPoset.toOrderTop`,
  `Order.PseudocomplementedPoset.toBoundedOrder`, `Order.PseudocomplementedPoset.IsDense`:
  pseudocomplemented posets, constructions, bounds, and density.
- `ComplPseudocomplementedLattice`, `HeytingAlgebra.toComplPseudocomplementedLattice`,
  `BooleanAlgebra.toComplPseudocomplementedLattice`, `Prod.instComplPseudocomplementedLattice`,
  `Pi.instComplPseudocomplementedLattice`, `OrderIso.complPseudocomplementedLattice`,
  `ComplPseudocomplementedLattice.toPseudocomplementedPoset`,
  `ComplPseudocomplementedLattice.toOrderTop`, `ComplPseudocomplementedLattice.toBoundedOrder`,
  `ComplPseudocomplementedLattice.IsDense`: pseudocomplemented lattices,
  Heyting/Boolean/product/isomorphism constructions, poset bridge, bounds, and density.
- `ComplPseudocomplementedLattice.Skeleton`, `ComplPseudocomplementedLattice.toSkeleton`,
  `ComplPseudocomplementedLattice.toSkeletonLatticeHom`,
  `ComplPseudocomplementedLattice.toBooleanAlgebraOfForallIsRegular`: the Glivenko–Frink Boolean
  skeleton, double-complement retraction, and Boolean characterization.
- `PentagonN5.complFun`, `PentagonN5.instCompl`, `PentagonN5.instComplPseudocomplementedLattice`,
  `PentagonN5.skeletonOrderIsoBoolProdBool`: pseudocomplemented structure on `PentagonN5` and
  explicit skeleton isomorphism with `Bool × Bool`.

## Main results

- `Order.PseudocomplementedPoset.ext`, `Order.PseudocomplementedPoset.ext_of_toLE_eq`,
  `Order.PseudocomplementedPoset.isGreatest_compl`,
  `Order.PseudocomplementedPoset.lowerBounds_pair_eq_singleton_bot_iff_isGLB_bot`,
  `Order.PseudocomplementedPoset.le_compl_comm`,
  `Order.PseudocomplementedPoset.compl_compl_compl`,
  `Order.PseudocomplementedPoset.isRegular_and_isDense_iff`: order determination, calculus, and
  regular/dense characterizations on pseudocomplemented posets.
- `ComplPseudocomplementedLattice.ext`, `ComplPseudocomplementedLattice.ext_of_toLE_eq`,
  `ComplPseudocomplementedLattice.compl_sup_eq`,
  `ComplPseudocomplementedLattice.compl_inf_compl_compl`: order determination, De Morgan law, and
  double-complement meet multiplicativity on pseudocomplemented lattices.
- `ComplPseudocomplementedLattice.Skeleton.gi`,
  `ComplPseudocomplementedLattice.Skeleton.instBooleanAlgebra`,
  `ComplPseudocomplementedLattice.Skeleton.coe_sup_eq_compl_inf_compl`,
  `ComplPseudocomplementedLattice.Skeleton.orderIsoOfForallIsRegular`: Glivenko–Frink Boolean
  skeleton theorem and Galois insertion API.
- `PentagonN5.not_exists_heyting_himp`, `PentagonN5.not_isRegular_a`,
  `PentagonN5.isDense_iff_eq_top`, `DiamondM3.not_exists_pseudocomplement`,
  `ComplPseudocomplementedLattice.exists_not_isModularLattice`: separation between
  pseudocomplemented, Heyting, modular, and distributive lattices.

## References

- O. Frink (1962), *Pseudo-complements in semi-lattices*, Duke Math. J. 29(4), 505–514,
  DOI `10.1215/s0012-7094-62-02951-4`.
- R. Halaš (1993), *Pseudocomplemented ordered sets*, Arch. Math. (Brno) 29(3–4), 153–160.
- I. Chajda and H. Länger (2025), *Filters and ideals in pseudocomplemented posets*,
  Soft Comput., DOI `10.1007/s00500-025-10924-1`.
- G. Grätzer (2011), *Lattice Theory: Foundation*, Springer/Birkhäuser,
  DOI `10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
- B. A. Davey and H. A. Priestley (2002), *Introduction to Lattices and Order*, 2nd ed.,
  Cambridge University Press, DOI `10.1017/cbo9780511809088`, ISBN `0-521-78451-4`.
* Ivan Chajda, Helmut Länger, *Join-semilattices whose principal filters are pseudocomplemented
  lattices*, arXiv:2105.07276 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Pseudocomplemented Posets: Axioms, Extensionality, and Constructions -/

namespace Order

/-- Helper equivalence characterizing `lowerBounds {x, y} = {⊥}` in any lower-bounded partial
order: every common lower bound of `x` and `y` equals `⊥`. -/
private theorem lowerBounds_pair_eq_singleton_bot_iff_forall {P : Type*} [PartialOrder P]
    [OrderBot P] (x y : P) :
    lowerBounds ({x, y} : Set P) = {⊥} ↔ ∀ z : P, z ≤ x → z ≤ y → z = ⊥ := by
  rw [Set.ext_iff]
  refine ⟨fun h z hzx hzy ↦ (h z).mp (fun w hw ↦ ?_), fun h z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rcases hw with rfl | rfl <;> assumption
  · exact h z (hz (Set.mem_insert x {y})) (hz (Set.mem_insert_of_mem x rfl))
  · rw [Set.mem_singleton_iff] at hz
    subst hz
    intro w _
    exact bot_le

/-- A pseudocomplemented poset is a lower-bounded partial order `(P, ≤, ⊥)` equipped with a
unary pseudocomplement operation `ᶜ` such that `lowerBounds {x, y} = {⊥} ↔ y ≤ xᶜ` for all
`x, y : P`, without assuming that binary meets or joins exist. -/
class PseudocomplementedPoset (P : Type*) extends PartialOrder P, OrderBot P, Compl P where
  /-- Defining property of the pseudocomplement on a poset: `lowerBounds {x, y} = {⊥}` if and
  only if `y ≤ xᶜ`. -/
  lowerBounds_eq_singleton_bot_iff_le_compl :
    ∀ x y : P, lowerBounds ({x, y} : Set P) = {⊥} ↔ y ≤ xᶜ

/-- Two `Order.PseudocomplementedPoset` structures on `P` that induce the same partial order `≤`
are equal: bottom and pseudocomplements are uniquely determined by `≤`. -/
@[ext]
theorem PseudocomplementedPoset.ext {P : Type*}
    {P₁ P₂ : PseudocomplementedPoset P}
    (h : ∀ x y : P, @LE.le P P₁.toLE x y ↔ @LE.le P P₂.toLE x y) : P₁ = P₂ := by
  have hP : P₁.toPartialOrder = P₂.toPartialOrder := PartialOrder.ext h
  obtain @⟨p₁, b₁, c₁, h₁⟩ := P₁
  obtain @⟨p₂, b₂, c₂, h₂⟩ := P₂
  dsimp only at hP
  subst hP
  obtain rfl : b₁ = b₂ := Subsingleton.elim b₁ b₂
  have hc : c₁ = c₂ := by
    cases c₁; cases c₂; congr
    funext x
    exact @eq_of_forall_le_iff P p₁ _ _ fun y ↦ (h₁ x y).symm.trans (h₂ x y)
  subst hc
  rfl

/-- Two `Order.PseudocomplementedPoset` structures on `P` with equal `toLE` instances coincide. -/
theorem PseudocomplementedPoset.ext_of_toLE_eq {P : Type*}
    {P₁ P₂ : PseudocomplementedPoset P} (h : P₁.toLE = P₂.toLE) : P₁ = P₂ :=
  PseudocomplementedPoset.ext fun x y ↦ by rw [h]

/-- Construct an `Order.PseudocomplementedPoset` on a lower-bounded partial order `(P, ≤, ⊥)` from
a unary operation `c : P → P` such that `c x` is the greatest element `y` satisfying
`lowerBounds {x, y} = {⊥}`. -/
@[expose, instance_reducible]
def PseudocomplementedPoset.ofIsGreatest {P : Type*} [PartialOrder P] [OrderBot P] (c : P → P)
    (hc : ∀ x : P, IsGreatest {y : P | lowerBounds ({x, y} : Set P) = {⊥}} (c x)) :
    PseudocomplementedPoset P where
  compl := c
  lowerBounds_eq_singleton_bot_iff_le_compl x y := by
    refine ⟨fun hy ↦ (hc x).2 hy, fun hyle ↦ ?_⟩
    rw [lowerBounds_pair_eq_singleton_bot_iff_forall]
    have hcx := (lowerBounds_pair_eq_singleton_bot_iff_forall x (c x)).mp (hc x).1
    exact fun z hzx hzy ↦ hcx z hzx (hzy.trans hyle)

end Order

namespace Prod

/-- Coordinatewise `Order.PseudocomplementedPoset` structure on a binary direct product `P × Q`. -/
instance instPseudocomplementedPoset {P Q : Type*}
    [Order.PseudocomplementedPoset P] [Order.PseudocomplementedPoset Q] :
    Order.PseudocomplementedPoset (P × Q) :=
  Order.PseudocomplementedPoset.ofIsGreatest (fun x ↦ (x.1ᶜ, x.2ᶜ)) fun x ↦ by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Set.ext_iff]
      intro z
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq, _root_.Prod.le_def]
      constructor
      · rintro ⟨⟨hz1, hz2⟩, ⟨hzc1, hzc2⟩⟩
        have h1 : z.1 ∈ lowerBounds ({x.1, x.1ᶜ} : Set P) := by
          intro w hw; rcases hw with rfl | rfl <;> assumption
        have h2 : z.2 ∈ lowerBounds ({x.2, x.2ᶜ} : Set Q) := by
          intro w hw; rcases hw with rfl | rfl <;> assumption
        rw [(Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl
          x.1 x.1ᶜ).mpr le_rfl, Set.mem_singleton_iff] at h1
        rw [(Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl
          x.2 x.2ᶜ).mpr le_rfl, Set.mem_singleton_iff] at h2
        exact _root_.Prod.ext h1 h2
      · intro hz; subst hz; exact ⟨⟨bot_le, bot_le⟩, ⟨bot_le, bot_le⟩⟩
    · rw [_root_.Prod.le_def,
        ← Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl x.1 y.1,
        ← Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl x.2 y.2]
      rw [Set.mem_ofPred_eq] at hy
      refine ⟨Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_),
        Set.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
      · have hpair : (z, (⊥ : Q)) ∈ lowerBounds ({x, y} : Set (P × Q)) := by
          intro w hw
          rcases hw with rfl | rfl
          · exact ⟨hz (Set.mem_insert _ _), bot_le⟩
          · exact ⟨hz (Set.mem_insert_of_mem _ rfl), bot_le⟩
        rw [hy, Set.mem_singleton_iff] at hpair
        exact Set.mem_singleton_iff.mpr (congrArg _root_.Prod.fst hpair)
      · rw [Set.mem_singleton_iff] at hz; subst hz; intro _ _; exact bot_le
      · have hpair : ((⊥ : P), z) ∈ lowerBounds ({x, y} : Set (P × Q)) := by
          intro w hw
          rcases hw with rfl | rfl
          · exact ⟨bot_le, hz (Set.mem_insert _ _)⟩
          · exact ⟨bot_le, hz (Set.mem_insert_of_mem _ rfl)⟩
        rw [hy, Set.mem_singleton_iff] at hpair
        exact Set.mem_singleton_iff.mpr (congrArg _root_.Prod.snd hpair)
      · rw [Set.mem_singleton_iff] at hz; subst hz; intro _ _; exact bot_le

end Prod

namespace Pi

/-- Coordinatewise `Order.PseudocomplementedPoset` structure on an indexed direct product
`∀ i, P i`. -/
instance instPseudocomplementedPoset {ι : Type*} {P : ι → Type*}
    [∀ i, Order.PseudocomplementedPoset (P i)] : Order.PseudocomplementedPoset (∀ i, P i) where
  compl x i := (x i)ᶜ
  lowerBounds_eq_singleton_bot_iff_le_compl x y := by
    classical
    rw [Set.ext_iff, _root_.Pi.le_def]
    constructor
    · intro h i
      rw [← Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl, Set.ext_iff]
      intro z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hmem :
            Function.update (⊥ : ∀ j, P j) i z ∈ lowerBounds ({x, y} : Set (∀ j, P j)) := by
          intro w hw j
          by_cases hj : j = i
          · subst hj
            rcases hw with rfl | rfl
            · simpa using hz (Set.mem_insert _ _)
            · simpa using hz (Set.mem_insert_of_mem _ rfl)
          · simp [Function.update_of_ne hj]
        have hbot := (h (Function.update ⊥ i z)).mp hmem
        rw [Set.mem_singleton_iff] at hbot ⊢
        simpa using congrFun hbot i
      · rw [Set.mem_singleton_iff] at hz; subst hz; intro _ _; exact bot_le
    · intro h z
      refine ⟨fun hz ↦ Set.mem_singleton_iff.mpr (funext fun i ↦ ?_), fun hz ↦ ?_⟩
      · have hi := (Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl
          (x i) (y i)).mpr (h i)
        have hzi : z i ∈ lowerBounds ({x i, y i} : Set (P i)) := by
          intro w hw
          rcases hw with rfl | rfl
          · exact hz (Set.mem_insert _ _) i
          · exact hz (Set.mem_insert_of_mem _ rfl) i
        rwa [hi, Set.mem_singleton_iff] at hzi
      · rw [Set.mem_singleton_iff] at hz; subst hz; intro _ _; exact bot_le

end Pi

namespace OrderIso

/-- Transport an `Order.PseudocomplementedPoset` structure forward along an order isomorphism
`e : P ≃o Q` onto a lower-bounded poset `Q`. -/
@[expose, instance_reducible]
def pseudocomplementedPoset {P Q : Type*} [Order.PseudocomplementedPoset P]
    [PartialOrder Q] [OrderBot Q] (e : P ≃o Q) : Order.PseudocomplementedPoset Q where
  compl u := e (e.symm u)ᶜ
  lowerBounds_eq_singleton_bot_iff_le_compl u v := by
    rw [← e.symm.le_iff_le, e.symm_apply_apply,
      ← Order.PseudocomplementedPoset.lowerBounds_eq_singleton_bot_iff_le_compl]
    have he_bot : e ⊥ = ⊥ := le_bot_iff.mp (e.symm.le_iff_le.mp (by
      rw [e.symm_apply_apply]; exact bot_le))
    have he_symm_bot : e.symm ⊥ = ⊥ := by
      rw [← he_bot, e.symm_apply_apply]
    rw [Set.ext_iff, Set.ext_iff]
    constructor
    · intro h z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hez : e z ∈ lowerBounds ({u, v} : Set Q) := by
          intro w hw
          rcases hw with rfl | rfl
          · exact e.le_symm_apply.mp (hz (Set.mem_insert _ _))
          · exact e.le_symm_apply.mp (hz (Set.mem_insert_of_mem _ rfl))
        have hbot := (h (e z)).mp hez
        rw [Set.mem_singleton_iff] at hbot ⊢
        simpa [he_symm_bot] using congrArg e.symm hbot
      · rw [Set.mem_singleton_iff] at hz; subst hz; intro _ _; exact bot_le
    · intro h w
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have hsw : e.symm w ∈ lowerBounds ({e.symm u, e.symm v} : Set P) := by
          intro t ht
          rcases ht with rfl | rfl
          · exact e.symm.le_iff_le.mpr (hw (Set.mem_insert _ _))
          · exact e.symm.le_iff_le.mpr (hw (Set.mem_insert_of_mem _ rfl))
        have hbot := (h (e.symm w)).mp hsw
        rw [Set.mem_singleton_iff] at hbot ⊢
        simpa [he_bot] using congrArg e hbot
      · rw [Set.mem_singleton_iff] at hw; subst hw; intro _ _; exact bot_le

end OrderIso

/-! ### Pseudocomplement Calculus on Posets -/

namespace Order.PseudocomplementedPoset

section Calculus

variable {P : Type*} [Order.PseudocomplementedPoset P]

/-- Defining equivalence `lowerBounds {x, y} = {⊥} ↔ y ≤ xᶜ` in a pseudocomplemented poset. -/
theorem lowerBounds_pair_eq_singleton_bot_iff {x y : P} :
    lowerBounds ({x, y} : Set P) = {⊥} ↔ y ≤ xᶜ :=
  lowerBounds_eq_singleton_bot_iff_le_compl x y

/-- Pointwise equivalence `lowerBounds {x, y} = {⊥} ↔ ∀ z, z ≤ x → z ≤ y → z = ⊥`. -/
theorem lowerBounds_pair_eq_singleton_bot_iff_forall' {x y : P} :
    lowerBounds ({x, y} : Set P) = {⊥} ↔ ∀ z : P, z ≤ x → z ≤ y → z = ⊥ :=
  Order.lowerBounds_pair_eq_singleton_bot_iff_forall x y

/-- Equivalence between `lowerBounds {x, y} = {⊥}` and `IsGLB {x, y} ⊥` in any lower-bounded
partial order. -/
theorem lowerBounds_pair_eq_singleton_bot_iff_isGLB_bot {Q : Type*} [PartialOrder Q] [OrderBot Q]
    {x y : Q} :
    lowerBounds ({x, y} : Set Q) = {⊥} ↔ IsGLB ({x, y} : Set Q) ⊥ := by
  rw [Order.lowerBounds_pair_eq_singleton_bot_iff_forall]
  constructor
  · intro h
    refine ⟨fun _ _ ↦ bot_le, fun z hz ↦ ?_⟩
    exact (h z (hz (Set.mem_insert _ _)) (hz (Set.mem_insert_of_mem _ rfl))).le
  · rintro ⟨_, hmax⟩ z hzx hzy
    exact le_bot_iff.mp (hmax fun u hu ↦ by rcases hu with rfl | rfl <;> assumption)

/-- Greatest-element characterization of `xᶜ`: `xᶜ` is the greatest element `y : P` satisfying
`lowerBounds {x, y} = {⊥}`. -/
theorem isGreatest_compl (x : P) :
    IsGreatest {y : P | lowerBounds ({x, y} : Set P) = {⊥}} xᶜ :=
  ⟨lowerBounds_pair_eq_singleton_bot_iff.mpr le_rfl,
    fun _ hy ↦ lowerBounds_pair_eq_singleton_bot_iff.mp hy⟩

/-- Right-to-left form `y ≤ xᶜ ↔ lowerBounds {x, y} = {⊥}` of the pseudocomplement property. -/
theorem le_compl_iff_lowerBounds_eq {x y : P} :
    y ≤ xᶜ ↔ lowerBounds ({x, y} : Set P) = {⊥} :=
  lowerBounds_pair_eq_singleton_bot_iff.symm

/-- Symmetric form `x ≤ yᶜ ↔ lowerBounds {x, y} = {⊥}` of the pseudocomplement property. -/
theorem le_compl_iff_lowerBounds_eq' {x y : P} :
    x ≤ yᶜ ↔ lowerBounds ({x, y} : Set P) = {⊥} := by
  rw [Set.pair_comm, le_compl_iff_lowerBounds_eq]

/-- Galois symmetry `x ≤ yᶜ ↔ y ≤ xᶜ` of pseudocomplementation on posets. -/
theorem le_compl_comm {x y : P} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [le_compl_iff_lowerBounds_eq', lowerBounds_pair_eq_singleton_bot_iff]

/-- Pointwise uniqueness characterization of `xᶜ` as the greatest element with
`lowerBounds {x, y} = {⊥}`. -/
theorem compl_eq_iff_forall_le {x z : P} :
    xᶜ = z ↔ ∀ y : P, lowerBounds ({x, y} : Set P) = {⊥} ↔ y ≤ z :=
  ⟨fun h _ ↦ h ▸ lowerBounds_pair_eq_singleton_bot_iff,
   fun h ↦ eq_of_forall_le_iff fun y ↦ lowerBounds_pair_eq_singleton_bot_iff.symm.trans (h y)⟩

/-- Any element `z` satisfying `∀ y, lowerBounds {x, y} = {⊥} ↔ y ≤ z` equals `xᶜ`. -/
theorem eq_compl_of_forall_lowerBounds_eq_iff {x z : P}
    (h : ∀ y : P, lowerBounds ({x, y} : Set P) = {⊥} ↔ y ≤ z) : z = xᶜ :=
  (compl_eq_iff_forall_le.mpr h).symm

/-- Every order isomorphism between pseudocomplemented posets commutes with `ᶜ`. -/
theorem orderIso_map_compl {Q : Type*} [Order.PseudocomplementedPoset Q] (e : P ≃o Q) (x : P) :
    e xᶜ = (e x)ᶜ := by
  have he_bot : e ⊥ = ⊥ := le_bot_iff.mp (e.symm.le_iff_le.mp (by
    rw [e.symm_apply_apply]; exact bot_le))
  have he_symm_bot : e.symm ⊥ = ⊥ := by
    rw [← he_bot, e.symm_apply_apply]
  refine eq_compl_of_forall_lowerBounds_eq_iff fun y ↦ ?_
  rw [Order.lowerBounds_pair_eq_singleton_bot_iff_forall, ← e.symm.le_iff_le,
    e.symm_apply_apply, ← lowerBounds_pair_eq_singleton_bot_iff,
    Order.lowerBounds_pair_eq_singleton_bot_iff_forall]
  constructor
  · intro h z hzx hzy
    have hz := h (e z) (e.le_iff_le.mpr hzx) (e.le_symm_apply.mp hzy)
    simpa [he_symm_bot] using congrArg e.symm hz
  · intro h w hwx hwy
    have hw := h (e.symm w) (e.symm_apply_le.mpr hwx) (e.symm.le_iff_le.mpr hwy)
    simpa [he_bot] using congrArg e hw

/-- Right annihilation law `lowerBounds {x, xᶜ} = {⊥}` in a pseudocomplemented poset. -/
theorem lowerBounds_pair_compl_eq_singleton_bot (x : P) :
    lowerBounds ({x, xᶜ} : Set P) = {⊥} :=
  lowerBounds_pair_eq_singleton_bot_iff.mpr le_rfl

/-- Left annihilation law `lowerBounds {xᶜ, x} = {⊥}` in a pseudocomplemented poset. -/
theorem lowerBounds_compl_pair_eq_singleton_bot (x : P) :
    lowerBounds ({xᶜ, x} : Set P) = {⊥} := by
  rw [Set.pair_comm, lowerBounds_pair_compl_eq_singleton_bot]

/-- Right annihilation in simp-normal form: `Set.Iic x ∩ Set.Iic xᶜ = {⊥}`. -/
@[simp, grind =]
theorem Iic_inter_Iic_compl (x : P) : Set.Iic x ∩ Set.Iic xᶜ = {⊥} := by
  simpa only [lowerBounds_insert, lowerBounds_singleton] using
    lowerBounds_pair_compl_eq_singleton_bot x

/-- Left annihilation in simp-normal form: `Set.Iic xᶜ ∩ Set.Iic x = {⊥}`. -/
@[simp, grind =]
theorem Iic_compl_inter_Iic (x : P) : Set.Iic xᶜ ∩ Set.Iic x = {⊥} := by
  simpa only [lowerBounds_insert, lowerBounds_singleton] using
    lowerBounds_compl_pair_eq_singleton_bot x

/-- Double-pseudocomplement extensivity: `x ≤ xᶜᶜ` for every `x : P`. -/
theorem le_compl_compl (x : P) : x ≤ xᶜᶜ :=
  le_compl_comm.mp le_rfl

/-- Antitonicity of pseudocomplementation: `x ≤ y → yᶜ ≤ xᶜ`. -/
theorem compl_anti {x y : P} (h : x ≤ y) : yᶜ ≤ xᶜ := by
  rw [← lowerBounds_pair_eq_singleton_bot_iff, Order.lowerBounds_pair_eq_singleton_bot_iff_forall]
  intro z hzx hzy
  exact ((Order.lowerBounds_pair_eq_singleton_bot_iff_forall y yᶜ).mp
    (lowerBounds_pair_compl_eq_singleton_bot y)) z (hzx.trans h) hzy

/-- Pseudocomplementation `Compl.compl : P → P` is an `Antitone` map. -/
theorem compl_antitone : Antitone (Compl.compl : P → P) :=
  fun _ _ h ↦ compl_anti h

/-- Double pseudocomplementation is order-preserving: `x ≤ y → xᶜᶜ ≤ yᶜᶜ`. -/
theorem compl_compl_mono {x y : P} (h : x ≤ y) : xᶜᶜ ≤ yᶜᶜ :=
  compl_anti (compl_anti h)

/-- Double pseudocomplementation `fun x : P ↦ xᶜᶜ` is a `Monotone` map. -/
theorem compl_compl_monotone : Monotone (fun x : P ↦ xᶜᶜ) :=
  fun _ _ h ↦ compl_compl_mono h

/-- Triple-pseudocomplement reduction law `xᶜᶜᶜ = xᶜ`. -/
@[simp, grind =]
theorem compl_compl_compl (x : P) : xᶜᶜᶜ = xᶜ :=
  le_antisymm (compl_anti (le_compl_compl x)) (le_compl_compl xᶜ)

/-- Every element of a pseudocomplemented poset is bounded above by `(⊥ : P)ᶜ`. -/
theorem le_compl_bot (x : P) : x ≤ (⊥ : P)ᶜ := by
  rw [← lowerBounds_pair_eq_singleton_bot_iff, Order.lowerBounds_pair_eq_singleton_bot_iff_forall]
  intro z hz _
  exact le_bot_iff.mp hz

/-- Canonical `OrderTop P` structure on an `Order.PseudocomplementedPoset`, with top element
`(⊥ : P)ᶜ`. Exposed as an `@[expose, instance_reducible] def` to avoid `OrderTop` diamonds when `P`
already carries a top element. -/
@[expose, instance_reducible]
def toOrderTop : OrderTop P where
  top := (⊥ : P)ᶜ
  le_top := le_compl_bot

/-- Canonical `BoundedOrder P` structure on an `Order.PseudocomplementedPoset`, with bottom `⊥`
and top `(⊥ : P)ᶜ`. -/
@[expose, instance_reducible]
def toBoundedOrder : BoundedOrder P :=
  { toOrderTop, ‹Order.PseudocomplementedPoset P›.toOrderBot with }

/-- Double pseudocomplement of `⊥` is `⊥`. -/
@[simp, grind =]
theorem compl_compl_bot : (⊥ : P)ᶜᶜ = ⊥ :=
  ((Order.lowerBounds_pair_eq_singleton_bot_iff_forall (⊥ : P)ᶜ (⊥ : P)ᶜᶜ).mp
    (lowerBounds_pair_compl_eq_singleton_bot (⊥ : P)ᶜ))
    (⊥ : P)ᶜᶜ (le_compl_bot _) le_rfl

/-- In any pseudocomplemented poset equipped with `[OrderTop P]`, the pseudocomplement of `⊥` is
`⊤`. -/
@[simp, grind =]
theorem compl_bot_eq_top [OrderTop P] : (⊥ : P)ᶜ = ⊤ :=
  top_unique (le_compl_bot ⊤)

/-- In any pseudocomplemented poset equipped with `[OrderTop P]`, the pseudocomplement of `⊤` is
`⊥`. -/
@[simp, grind =]
theorem compl_top_eq_bot [OrderTop P] : (⊤ : P)ᶜ = ⊥ := by
  rw [← compl_bot_eq_top, compl_compl_bot]

/-- Self-orthogonality characterization: `x ≤ xᶜ` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem le_compl_self_iff {x : P} : x ≤ xᶜ ↔ x = ⊥ :=
  ⟨fun h ↦ ((Order.lowerBounds_pair_eq_singleton_bot_iff_forall x xᶜ).mp
    (lowerBounds_pair_compl_eq_singleton_bot x)) x le_rfl h,
   fun h ↦ h ▸ bot_le⟩

/-- Kernel of double pseudocomplementation: `xᶜᶜ = ⊥` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem compl_compl_eq_bot_iff {x : P} : xᶜᶜ = ⊥ ↔ x = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((le_compl_compl x).trans_eq h), by rintro rfl; exact compl_compl_bot⟩

/-- Kernel of pseudocomplementation at `⊤`: `xᶜ = ⊤` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem compl_eq_top_iff [OrderTop P] {x : P} : xᶜ = ⊤ ↔ x = ⊥ :=
  ⟨fun h ↦ compl_compl_eq_bot_iff.mp (by rw [h, compl_top_eq_bot]),
   by rintro rfl; exact compl_bot_eq_top⟩

/-- Pseudocomplementation admits no fixed points on any nontrivial pseudocomplemented poset. -/
theorem compl_ne_self [Nontrivial P] (x : P) : xᶜ ≠ x := by
  intro h
  obtain rfl : x = ⊥ := le_compl_self_iff.mp h.symm.le
  obtain ⟨u, v, huv⟩ := exists_pair_ne P
  exact huv ((le_bot_iff.mp ((le_compl_bot u).trans_eq h)).trans
    (le_bot_iff.mp ((le_compl_bot v).trans_eq h)).symm)

end Calculus

/-! ### Regular and Dense Elements on Posets -/

section RegularAndDense

variable {P : Type*} [Order.PseudocomplementedPoset P]

/-- Image characterization: `x` is regular (`Heyting.IsRegular x`) if and only if `x = yᶜ` for
some `y : P`. -/
theorem isRegular_iff_exists_compl {x : P} : Heyting.IsRegular x ↔ ∃ y : P, yᶜ = x :=
  ⟨fun hx ↦ ⟨xᶜ, hx⟩, fun ⟨y, hy⟩ ↦ hy ▸ compl_compl_compl y⟩

/-- `⊥` is regular in every pseudocomplemented poset. -/
theorem isRegular_bot : Heyting.IsRegular (⊥ : P) :=
  compl_compl_bot

/-- Every pseudocomplement `xᶜ` is regular. -/
theorem isRegular_compl (x : P) : Heyting.IsRegular xᶜ :=
  compl_compl_compl x

/-- `⊤` is regular in every pseudocomplemented poset equipped with `[OrderTop P]`. -/
theorem isRegular_top [OrderTop P] : Heyting.IsRegular (⊤ : P) := by
  rw [Heyting.IsRegular]
  simp

/-- An element `x` of a pseudocomplemented poset is dense if `xᶜ = ⊥`. -/
@[expose]
def IsDense (x : P) : Prop :=
  xᶜ = ⊥

lemma isDense_def (x : P) : IsDense x = (xᶜ = ⊥) := rfl

@[simp, grind =]
theorem isDense_iff {x : P} : IsDense x ↔ xᶜ = ⊥ := Iff.rfl

/-- An element `x` is dense if and only if its double pseudocomplement equals `(⊥ : P)ᶜ`. -/
theorem isDense_iff_compl_compl_eq {x : P} : IsDense x ↔ xᶜᶜ = (⊥ : P)ᶜ :=
  ⟨fun h ↦ congrArg Compl.compl h, fun h ↦ by
    have hc := congrArg Compl.compl h
    rwa [compl_compl_compl, compl_compl_bot] at hc⟩

/-- In a pseudocomplemented poset with `[OrderTop P]`, `x` is dense iff `xᶜᶜ = ⊤`. -/
theorem isDense_iff_compl_compl_eq_top [OrderTop P] {x : P} : IsDense x ↔ xᶜᶜ = ⊤ := by
  rw [isDense_iff_compl_compl_eq, compl_bot_eq_top]

/-- `(⊥ : P)ᶜ` is dense in every pseudocomplemented poset. -/
theorem isDense_compl_bot : IsDense (⊥ : P)ᶜ :=
  compl_compl_bot

/-- `⊤` is dense in every pseudocomplemented poset equipped with `[OrderTop P]`. -/
theorem isDense_top [OrderTop P] : IsDense (⊤ : P) :=
  compl_top_eq_bot

/-- Upward closure of dense elements: `IsDense x` and `x ≤ y` imply `IsDense y`. -/
theorem IsDense.mono {x y : P} (hx : IsDense x) (hxy : x ≤ y) : IsDense y :=
  le_bot_iff.mp ((compl_anti hxy).trans_eq hx)

/-- Every upper bound of `x` and `xᶜ` is dense. -/
theorem upperBounds_self_compl_subset_isDense (x : P) :
    upperBounds ({x, xᶜ} : Set P) ⊆ {y : P | IsDense y} := by
  intro y hy
  have hx : x ≤ y := hy (Set.mem_insert x {xᶜ})
  have hxc : xᶜ ≤ y := hy (Set.mem_insert_of_mem x rfl)
  exact ((Order.lowerBounds_pair_eq_singleton_bot_iff_forall xᶜ xᶜᶜ).mp
    (lowerBounds_pair_compl_eq_singleton_bot xᶜ)) yᶜ (compl_anti hx) (compl_anti hxc)

/-- The unique element that is simultaneously regular and dense is `(⊥ : P)ᶜ`. -/
theorem isRegular_and_isDense_iff {x : P} : Heyting.IsRegular x ∧ IsDense x ↔ x = (⊥ : P)ᶜ :=
  ⟨fun ⟨hr, hd⟩ ↦ hr.eq.symm.trans (isDense_iff_compl_compl_eq.mp hd),
   fun hx ↦ hx ▸ ⟨compl_compl_compl ⊥, isDense_compl_bot⟩⟩

end RegularAndDense

end Order.PseudocomplementedPoset

/-! ### Pseudocomplemented Lattices: Axioms, Extensionality, and Constructions -/

/-- A pseudocomplemented lattice is a lower-bounded lattice `(L, ⊔, ⊓, ⊥)` equipped with a unary
pseudocomplement operation `ᶜ` such that `x ⊓ y = ⊥ ↔ y ≤ xᶜ` for all `x, y : L`, without assuming
distributivity or modularity of `L`. -/
class ComplPseudocomplementedLattice (L : Type*) extends Lattice L, OrderBot L, Compl L where
  /-- Defining adjunction of the pseudocomplement: `x ⊓ y = ⊥` if and only if `y ≤ xᶜ`. -/
  inf_eq_bot_iff_le_compl : ∀ x y : L, x ⊓ y = ⊥ ↔ y ≤ xᶜ

/-- Two `ComplPseudocomplementedLattice` structures on `L` that induce the same partial order `≤`
are equal: joins, meets, bottom, and pseudocomplements are all uniquely determined by `≤`. -/
@[ext]
theorem ComplPseudocomplementedLattice.ext {L : Type*}
    {P₁ P₂ : ComplPseudocomplementedLattice L}
    (h : ∀ x y : L, @LE.le L P₁.toLE x y ↔ @LE.le L P₂.toLE x y) : P₁ = P₂ := by
  have hL : P₁.toLattice = P₂.toLattice := Lattice.ext h
  obtain @⟨l₁, b₁, c₁, h₁⟩ := P₁
  obtain @⟨l₂, b₂, c₂, h₂⟩ := P₂
  dsimp only at hL
  subst hL
  obtain rfl : b₁ = b₂ := Subsingleton.elim b₁ b₂
  have hc : c₁ = c₂ := by
    cases c₁; cases c₂; congr
    funext x
    exact @eq_of_forall_le_iff L l₁.toPartialOrder _ _ fun y ↦ (h₁ x y).symm.trans (h₂ x y)
  subst hc
  rfl

/-- Two `ComplPseudocomplementedLattice` structures on `L` with equal `toLE` instances coincide. -/
theorem ComplPseudocomplementedLattice.ext_of_toLE_eq {L : Type*}
    {P₁ P₂ : ComplPseudocomplementedLattice L} (h : P₁.toLE = P₂.toLE) : P₁ = P₂ :=
  ComplPseudocomplementedLattice.ext fun x y ↦ by rw [h]

/-- Every `HeytingAlgebra` is a `ComplPseudocomplementedLattice` with pseudocomplement
`xᶜ = x ⇨ ⊥`. Exposed as an `@[expose, instance_reducible] def` rather than a global `instance` to
avoid `Compl` typeclass diamonds. -/
@[expose, instance_reducible]
def HeytingAlgebra.toComplPseudocomplementedLattice {L : Type*} [HeytingAlgebra L] :
    ComplPseudocomplementedLattice L where
  inf_eq_bot_iff_le_compl x y := by
    rw [← disjoint_iff, le_compl_iff_disjoint_left]

/-- Every `BooleanAlgebra` is a `ComplPseudocomplementedLattice` with Boolean complement `xᶜ`.
Exposed as an `@[expose, instance_reducible] def` rather than a global `instance` to avoid `Compl`
typeclass diamonds. -/
@[expose, instance_reducible]
def BooleanAlgebra.toComplPseudocomplementedLattice {L : Type*} [BooleanAlgebra L] :
    ComplPseudocomplementedLattice L :=
  HeytingAlgebra.toComplPseudocomplementedLattice

namespace Prod

/-- Coordinatewise `ComplPseudocomplementedLattice` structure on a binary direct product `L × M`. -/
instance instComplPseudocomplementedLattice {L M : Type*}
    [ComplPseudocomplementedLattice L] [ComplPseudocomplementedLattice M] :
    ComplPseudocomplementedLattice (L × M) where
  inf_eq_bot_iff_le_compl x y := by
    rw [_root_.Prod.ext_iff, _root_.Prod.fst_inf, _root_.Prod.snd_inf, _root_.Prod.fst_bot,
      _root_.Prod.snd_bot, ComplPseudocomplementedLattice.inf_eq_bot_iff_le_compl,
      ComplPseudocomplementedLattice.inf_eq_bot_iff_le_compl]
    rfl

end Prod

namespace Pi

/-- Coordinatewise `ComplPseudocomplementedLattice` structure on an indexed direct product
`∀ i, L i`. -/
instance instComplPseudocomplementedLattice {ι : Type*} {L : ι → Type*}
    [∀ i, ComplPseudocomplementedLattice (L i)] : ComplPseudocomplementedLattice (∀ i, L i) where
  inf_eq_bot_iff_le_compl x y := by
    simp only [funext_iff, _root_.Pi.inf_apply, _root_.Pi.bot_apply,
      ComplPseudocomplementedLattice.inf_eq_bot_iff_le_compl]
    rfl

end Pi

/-- Transport a `ComplPseudocomplementedLattice` structure forward along an order isomorphism
`e : L ≃o M` onto a lower-bounded lattice `M`. -/
@[expose, instance_reducible]
def OrderIso.complPseudocomplementedLattice {L M : Type*} [ComplPseudocomplementedLattice L]
    [Lattice M] [OrderBot M] (e : L ≃o M) : ComplPseudocomplementedLattice M where
  compl u := e (e.symm u)ᶜ
  inf_eq_bot_iff_le_compl u v := by
    rw [← e.symm.injective.eq_iff, map_inf, map_bot,
      ComplPseudocomplementedLattice.inf_eq_bot_iff_le_compl, ← e.le_iff_le, e.apply_symm_apply]

/-! ### Pseudocomplement Calculus -/

namespace ComplPseudocomplementedLattice

section Calculus

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- Right annihilation law `x ⊓ xᶜ = ⊥` in a pseudocomplemented lattice. -/
@[simp, grind =]
theorem inf_compl_eq_bot (x : L) : x ⊓ xᶜ = ⊥ :=
  (inf_eq_bot_iff_le_compl x xᶜ).mpr le_rfl

/-- Every `ComplPseudocomplementedLattice` is an `Order.PseudocomplementedPoset` with the same
order and pseudocomplement. Exposed as an `@[expose, instance_reducible] def` to avoid `Compl`
diamonds. -/
@[expose, instance_reducible]
def toPseudocomplementedPoset : Order.PseudocomplementedPoset L :=
  Order.PseudocomplementedPoset.ofIsGreatest Compl.compl fun x ↦ by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Set.ext_iff]
      intro z
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨fun ⟨hzx, hzc⟩ ↦ le_bot_iff.mp ((le_inf hzx hzc).trans_eq (inf_compl_eq_bot x)),
        fun hz ↦ by subst hz; exact ⟨bot_le, bot_le⟩⟩
    · rw [← inf_eq_bot_iff_le_compl x y]
      have hmem : x ⊓ y ∈ lowerBounds ({x, y} : Set L) := by
        intro w hw
        rcases hw with rfl | rfl
        · exact inf_le_left
        · exact inf_le_right
      rwa [Set.mem_ofPred_eq.mp hy, Set.mem_singleton_iff] at hmem

/-- Defining equivalence `x ⊓ y = ⊥ ↔ y ≤ xᶜ` in a pseudocomplemented lattice. -/
theorem inf_eq_bot_iff {x y : L} : x ⊓ y = ⊥ ↔ y ≤ xᶜ := inf_eq_bot_iff_le_compl x y

/-- Right-to-left form `y ≤ xᶜ ↔ x ⊓ y = ⊥` of the pseudocomplement adjunction. -/
theorem le_compl_iff_inf_eq_bot {x y : L} : y ≤ xᶜ ↔ x ⊓ y = ⊥ := (inf_eq_bot_iff_le_compl x y).symm

/-- Symmetric meet form `x ≤ yᶜ ↔ x ⊓ y = ⊥` of the pseudocomplement adjunction. -/
theorem le_compl_iff_inf_eq_bot' {x y : L} : x ≤ yᶜ ↔ x ⊓ y = ⊥ := by
  rw [le_compl_iff_inf_eq_bot, inf_comm]

/-- Disjointness characterization `Disjoint x y ↔ y ≤ xᶜ` in a pseudocomplemented lattice. -/
theorem disjoint_iff_le_compl {x y : L} : Disjoint x y ↔ y ≤ xᶜ := by
  rw [disjoint_iff, inf_eq_bot_iff_le_compl]

/-- Right-to-left disjointness characterization `y ≤ xᶜ ↔ Disjoint x y`. -/
theorem le_compl_iff_disjoint {x y : L} : y ≤ xᶜ ↔ Disjoint x y := disjoint_iff_le_compl.symm

/-- Galois symmetry `x ≤ yᶜ ↔ y ≤ xᶜ` of pseudocomplementation. -/
theorem le_compl_comm {x y : L} : x ≤ yᶜ ↔ y ≤ xᶜ :=
  @Order.PseudocomplementedPoset.le_compl_comm L toPseudocomplementedPoset x y

/-- Pointwise uniqueness characterization of `xᶜ` as the greatest element annihilating `x`. -/
theorem compl_eq_iff_forall_le {x z : L} : xᶜ = z ↔ ∀ y : L, x ⊓ y = ⊥ ↔ y ≤ z :=
  ⟨fun h y ↦ h ▸ inf_eq_bot_iff_le_compl x y,
   fun h ↦ eq_of_forall_le_iff fun y ↦ (inf_eq_bot_iff_le_compl x y).symm.trans (h y)⟩

/-- Any element `z` satisfying `∀ y, x ⊓ y = ⊥ ↔ y ≤ z` equals the pseudocomplement `xᶜ`. -/
theorem eq_compl_of_forall_inf_eq_bot_iff {x z : L} (h : ∀ y : L, x ⊓ y = ⊥ ↔ y ≤ z) : z = xᶜ :=
  (compl_eq_iff_forall_le.mpr h).symm

/-- Every order isomorphism between pseudocomplemented lattices commutes with `ᶜ`. -/
theorem orderIso_map_compl {M : Type*} [ComplPseudocomplementedLattice M] (e : L ≃o M) (x : L) :
    e xᶜ = (e x)ᶜ :=
  @Order.PseudocomplementedPoset.orderIso_map_compl L toPseudocomplementedPoset
    M toPseudocomplementedPoset e x

/-- Left annihilation law `xᶜ ⊓ x = ⊥` in a pseudocomplemented lattice. -/
@[simp, grind =]
theorem compl_inf_eq_bot (x : L) : xᶜ ⊓ x = ⊥ := by
  rw [inf_comm, inf_compl_eq_bot]

/-- Every element is disjoint from its pseudocomplement on the right. -/
theorem disjoint_compl_right (x : L) : Disjoint x xᶜ :=
  disjoint_iff.mpr (inf_compl_eq_bot x)

/-- Every element is disjoint from its pseudocomplement on the left. -/
theorem disjoint_compl_left (x : L) : Disjoint xᶜ x :=
  disjoint_iff.mpr (compl_inf_eq_bot x)

/-- Double-pseudocomplement extensivity: `x ≤ xᶜᶜ` for every `x : L`. -/
theorem le_compl_compl (x : L) : x ≤ xᶜᶜ :=
  @Order.PseudocomplementedPoset.le_compl_compl L toPseudocomplementedPoset x

/-- Antitonicity of pseudocomplementation: `x ≤ y → yᶜ ≤ xᶜ`. -/
theorem compl_anti {x y : L} (h : x ≤ y) : yᶜ ≤ xᶜ :=
  @Order.PseudocomplementedPoset.compl_anti L toPseudocomplementedPoset x y h

/-- Pseudocomplementation `Compl.compl : L → L` is an `Antitone` map. -/
theorem compl_antitone : Antitone (Compl.compl : L → L) :=
  @Order.PseudocomplementedPoset.compl_antitone L toPseudocomplementedPoset

/-- Double pseudocomplementation is order-preserving: `x ≤ y → xᶜᶜ ≤ yᶜᶜ`. -/
theorem compl_compl_mono {x y : L} (h : x ≤ y) : xᶜᶜ ≤ yᶜᶜ :=
  @Order.PseudocomplementedPoset.compl_compl_mono L toPseudocomplementedPoset x y h

/-- Double pseudocomplementation `fun x : L ↦ xᶜᶜ` is a `Monotone` map. -/
theorem compl_compl_monotone : Monotone (fun x : L ↦ xᶜᶜ) :=
  @Order.PseudocomplementedPoset.compl_compl_monotone L toPseudocomplementedPoset

/-- Triple-pseudocomplement reduction law `xᶜᶜᶜ = xᶜ`. -/
@[simp, grind =]
theorem compl_compl_compl (x : L) : xᶜᶜᶜ = xᶜ :=
  @Order.PseudocomplementedPoset.compl_compl_compl L toPseudocomplementedPoset x

/-- Every element of a pseudocomplemented lattice is bounded above by `(⊥ : L)ᶜ`. -/
theorem le_compl_bot (x : L) : x ≤ (⊥ : L)ᶜ :=
  @Order.PseudocomplementedPoset.le_compl_bot L toPseudocomplementedPoset x

/-- Canonical `OrderTop L` structure on a `ComplPseudocomplementedLattice`, with top element
`(⊥ : L)ᶜ`. Exposed as an `@[expose, instance_reducible] def` to avoid `OrderTop` diamonds when `L`
already carries a top element. -/
@[expose, instance_reducible]
def toOrderTop : OrderTop L where
  top := (⊥ : L)ᶜ
  le_top := le_compl_bot

/-- Canonical `BoundedOrder L` structure on a `ComplPseudocomplementedLattice`, with bottom `⊥` and
top `(⊥ : L)ᶜ`. -/
@[expose, instance_reducible]
def toBoundedOrder : BoundedOrder L :=
  { toOrderTop, ‹ComplPseudocomplementedLattice L›.toOrderBot with }

/-- Double pseudocomplement of `⊥` is `⊥`. -/
@[simp, grind =]
theorem compl_compl_bot : (⊥ : L)ᶜᶜ = ⊥ :=
  @Order.PseudocomplementedPoset.compl_compl_bot L toPseudocomplementedPoset

/-- In any pseudocomplemented lattice equipped with `[OrderTop L]`, the pseudocomplement of `⊥` is
`⊤`. -/
@[simp, grind =]
theorem compl_bot_eq_top [OrderTop L] : (⊥ : L)ᶜ = ⊤ :=
  @Order.PseudocomplementedPoset.compl_bot_eq_top L toPseudocomplementedPoset _

/-- In any pseudocomplemented lattice equipped with `[OrderTop L]`, the pseudocomplement of `⊤` is
`⊥`. -/
@[simp, grind =]
theorem compl_top_eq_bot [OrderTop L] : (⊤ : L)ᶜ = ⊥ :=
  @Order.PseudocomplementedPoset.compl_top_eq_bot L toPseudocomplementedPoset _

/-- Self-orthogonality characterization: `x ≤ xᶜ` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem le_compl_self_iff {x : L} : x ≤ xᶜ ↔ x = ⊥ :=
  @Order.PseudocomplementedPoset.le_compl_self_iff L toPseudocomplementedPoset x

/-- Kernel of double pseudocomplementation: `xᶜᶜ = ⊥` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem compl_compl_eq_bot_iff {x : L} : xᶜᶜ = ⊥ ↔ x = ⊥ :=
  @Order.PseudocomplementedPoset.compl_compl_eq_bot_iff L toPseudocomplementedPoset x

/-- Kernel of pseudocomplementation at `⊤`: `xᶜ = ⊤` if and only if `x = ⊥`. -/
@[simp, grind =]
theorem compl_eq_top_iff [OrderTop L] {x : L} : xᶜ = ⊤ ↔ x = ⊥ :=
  @Order.PseudocomplementedPoset.compl_eq_top_iff L toPseudocomplementedPoset _ x

/-- Pseudocomplementation admits no fixed points on any nontrivial pseudocomplemented lattice. -/
theorem compl_ne_self [Nontrivial L] (x : L) : xᶜ ≠ x :=
  @Order.PseudocomplementedPoset.compl_ne_self L toPseudocomplementedPoset _ x

/-- First De Morgan law `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`, valid in every pseudocomplemented lattice without
distributivity. -/
@[simp, grind =]
theorem compl_sup_eq (x y : L) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ :=
  eq_of_forall_le_iff fun z ↦ by
    rw [le_inf_iff, le_compl_comm (x := z), le_compl_comm (x := z),
      le_compl_comm (x := z), sup_le_iff]

/-- Superadditivity of pseudocomplements on meets: `xᶜ ⊔ yᶜ ≤ (x ⊓ y)ᶜ`. -/
theorem compl_sup_compl_le (x y : L) : xᶜ ⊔ yᶜ ≤ (x ⊓ y)ᶜ :=
  sup_le (compl_anti inf_le_left) (compl_anti inf_le_right)

/-- Glivenko–Frink multiplicativity of double pseudocomplementation over binary meets:
`(x ⊓ y)ᶜᶜ = xᶜᶜ ⊓ yᶜᶜ`, valid without distributivity or modularity. -/
theorem compl_inf_compl_compl (x y : L) : (x ⊓ y)ᶜᶜ = xᶜᶜ ⊓ yᶜᶜ := by
  refine le_antisymm (le_inf (compl_compl_mono inf_le_left) (compl_compl_mono inf_le_right)) ?_
  rw [le_compl_iff_inf_eq_bot]
  have h1 : y ⊓ (x ⊓ y)ᶜ ≤ xᶜ := by
    rw [le_compl_iff_inf_eq_bot, ← inf_assoc]
    exact inf_compl_eq_bot (x ⊓ y)
  have h2 : (x ⊓ y)ᶜ ⊓ xᶜᶜ ≤ yᶜ := by
    rw [le_compl_iff_inf_eq_bot, ← inf_assoc]
    exact le_bot_iff.mp ((inf_le_inf_right xᶜᶜ h1).trans_eq (inf_compl_eq_bot xᶜ))
  rw [← inf_assoc]
  exact le_bot_iff.mp ((inf_le_inf_right yᶜᶜ h2).trans_eq (inf_compl_eq_bot yᶜ))

/-- Absorbing double complements inside a join before single pseudocomplementation:
`(xᶜᶜ ⊔ yᶜᶜ)ᶜ = (x ⊔ y)ᶜ`. -/
theorem compl_sup_compl_compl (x y : L) : (xᶜᶜ ⊔ yᶜᶜ)ᶜ = (x ⊔ y)ᶜ := by
  rw [compl_sup_eq, compl_compl_compl, compl_compl_compl, ← compl_sup_eq]

/-- Absorbing double complements inside a join under double pseudocomplementation:
`(xᶜᶜ ⊔ yᶜᶜ)ᶜᶜ = (x ⊔ y)ᶜᶜ`. -/
theorem compl_compl_sup_compl_compl (x y : L) : (xᶜᶜ ⊔ yᶜᶜ)ᶜᶜ = (x ⊔ y)ᶜᶜ :=
  congrArg Compl.compl (compl_sup_compl_compl x y)

/-- Regularized second De Morgan identity `(xᶜ ⊔ yᶜ)ᶜᶜ = (x ⊓ y)ᶜ`. -/
theorem compl_compl_compl_sup_compl (x y : L) : (xᶜ ⊔ yᶜ)ᶜᶜ = (x ⊓ y)ᶜ := by
  rw [compl_sup_eq, ← compl_inf_compl_compl, compl_compl_compl]

/-- Annihilation invariance under double pseudocomplementation: `xᶜᶜ ⊓ y = ⊥ ↔ x ⊓ y = ⊥`. -/
theorem inf_compl_compl_eq_bot_iff {x y : L} : xᶜᶜ ⊓ y = ⊥ ↔ x ⊓ y = ⊥ := by
  rw [inf_eq_bot_iff_le_compl, compl_compl_compl, ← inf_eq_bot_iff_le_compl]

end Calculus

/-! ### Regular Elements, Dense Elements, and the Glivenko–Frink Skeleton -/

section RegularAndDense

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- Image characterization of the skeleton: `x` is regular (`Heyting.IsRegular x`) if and only if
`x = yᶜ` for some `y : L`. -/
theorem isRegular_iff_exists_compl {x : L} : Heyting.IsRegular x ↔ ∃ y : L, yᶜ = x :=
  @Order.PseudocomplementedPoset.isRegular_iff_exists_compl L toPseudocomplementedPoset x

/-- `⊥` is regular in every pseudocomplemented lattice. -/
theorem isRegular_bot : Heyting.IsRegular (⊥ : L) :=
  @Order.PseudocomplementedPoset.isRegular_bot L toPseudocomplementedPoset

/-- Every pseudocomplement `xᶜ` is regular. -/
theorem isRegular_compl (x : L) : Heyting.IsRegular xᶜ :=
  @Order.PseudocomplementedPoset.isRegular_compl L toPseudocomplementedPoset x

/-- `⊤` is regular in every pseudocomplemented lattice equipped with `[OrderTop L]`. -/
theorem isRegular_top [OrderTop L] : Heyting.IsRegular (⊤ : L) :=
  @Order.PseudocomplementedPoset.isRegular_top L toPseudocomplementedPoset _

/-- Regular elements are closed under ambient binary meets. -/
theorem isRegular_inf {x y : L} (hx : Heyting.IsRegular x) (hy : Heyting.IsRegular y) :
    Heyting.IsRegular (x ⊓ y) := by
  rw [Heyting.IsRegular, compl_inf_compl_compl, hx.eq, hy.eq]

/-- An element `x` of a pseudocomplemented lattice is dense if `xᶜ = ⊥`. -/
@[expose]
def IsDense (x : L) : Prop :=
  xᶜ = ⊥

lemma isDense_def (x : L) : IsDense x = (xᶜ = ⊥) := rfl

@[simp, grind =]
theorem isDense_iff {x : L} : IsDense x ↔ xᶜ = ⊥ := Iff.rfl

/-- An element `x` is dense if and only if its double pseudocomplement equals `(⊥ : L)ᶜ`. -/
theorem isDense_iff_compl_compl_eq {x : L} : IsDense x ↔ xᶜᶜ = (⊥ : L)ᶜ :=
  @Order.PseudocomplementedPoset.isDense_iff_compl_compl_eq L toPseudocomplementedPoset x

/-- In a pseudocomplemented lattice with `[OrderTop L]`, `x` is dense iff `xᶜᶜ = ⊤`. -/
theorem isDense_iff_compl_compl_eq_top [OrderTop L] {x : L} : IsDense x ↔ xᶜᶜ = ⊤ :=
  @Order.PseudocomplementedPoset.isDense_iff_compl_compl_eq_top L toPseudocomplementedPoset _ x

/-- `(⊥ : L)ᶜ` is dense in every pseudocomplemented lattice. -/
theorem isDense_compl_bot : IsDense (⊥ : L)ᶜ :=
  @Order.PseudocomplementedPoset.isDense_compl_bot L toPseudocomplementedPoset

/-- `⊤` is dense in every pseudocomplemented lattice equipped with `[OrderTop L]`. -/
theorem isDense_top [OrderTop L] : IsDense (⊤ : L) :=
  @Order.PseudocomplementedPoset.isDense_top L toPseudocomplementedPoset _

/-- Upward closure of dense elements: `IsDense x` and `x ≤ y` imply `IsDense y`. -/
theorem IsDense.mono {x y : L} (hx : IsDense x) (hxy : x ≤ y) : IsDense y :=
  @Order.PseudocomplementedPoset.IsDense.mono L toPseudocomplementedPoset _ _ hx hxy

/-- Dense elements are closed under binary meets (forming a lattice filter without
distributivity). -/
theorem IsDense.inf {x y : L} (hx : IsDense x) (hy : IsDense y) : IsDense (x ⊓ y) := by
  rw [isDense_iff_compl_compl_eq, compl_inf_compl_compl, isDense_iff_compl_compl_eq.mp hx,
    isDense_iff_compl_compl_eq.mp hy, inf_idem]

/-- Glivenko excluded-middle density law: `x ⊔ xᶜ` is dense for every `x : L`. -/
theorem isDense_sup_compl (x : L) : IsDense (x ⊔ xᶜ) := by
  simp

/-- The unique element that is simultaneously regular and dense is `(⊥ : L)ᶜ`. -/
theorem isRegular_and_isDense_iff {x : L} : Heyting.IsRegular x ∧ IsDense x ↔ x = (⊥ : L)ᶜ :=
  @Order.PseudocomplementedPoset.isRegular_and_isDense_iff L toPseudocomplementedPoset x

end RegularAndDense

/-- The Glivenko–Frink Boolean skeleton `S(L) = {x : L // Heyting.IsRegular x}` of regular elements
of a pseudocomplemented lattice `L`. -/
@[expose]
def Skeleton (L : Type*) [ComplPseudocomplementedLattice L] : Type _ :=
  { x : L // Heyting.IsRegular x }

namespace Skeleton

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- Underlying carrier coercion `Skeleton L → L`. -/
@[expose, coe] def val (a : Skeleton L) : L := Subtype.val a

/-- `CoeOut` instance embedding `Skeleton L` into `L`. -/
instance instCoeOut : CoeOut (Skeleton L) L := ⟨val⟩

lemma val_def (a : Skeleton L) : (a : L) = Subtype.val a := rfl

/-- Every element of `Skeleton L` is regular in `L`. -/
theorem prop (a : Skeleton L) : Heyting.IsRegular (a : L) := a.property

@[simp, grind =] theorem compl_compl_coe (a : Skeleton L) : (a : L)ᶜᶜ = a := a.property

/-- Coercion `Skeleton L → L` is injective. -/
theorem coe_injective : Function.Injective ((↑) : Skeleton L → L) := Subtype.coe_injective

@[simp] theorem coe_inj {a b : Skeleton L} : (a : L) = b ↔ a = b := Subtype.coe_inj

/-- Extensionality for elements of `Skeleton L` via their ambient values in `L`. -/
@[ext] theorem ext {a b : Skeleton L} (h : (a : L) = b) : a = b := coe_injective h

/-- Induced ambient partial order on `Skeleton L`. -/
instance instPartialOrder : PartialOrder (Skeleton L) :=
  PartialOrder.lift ((↑) : Skeleton L → L) coe_injective

@[simp, norm_cast] theorem coe_le_coe {a b : Skeleton L} : (a : L) ≤ b ↔ a ≤ b := Iff.rfl

@[simp, norm_cast] theorem coe_lt_coe {a b : Skeleton L} : (a : L) < b ↔ a < b := Iff.rfl

/-- Bottom element `⊥` of `Skeleton L`. -/
instance instBot : Bot (Skeleton L) := ⟨⟨⊥, isRegular_bot⟩⟩

/-- Top element `(⊥ : L)ᶜ` of `Skeleton L`. -/
instance instTop : Top (Skeleton L) := ⟨⟨(⊥ : L)ᶜ, isRegular_compl ⊥⟩⟩

/-- `Skeleton L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (Skeleton L) := ⟨⊥⟩

/-- Ambient binary meet on `Skeleton L`. -/
instance instInf : Min (Skeleton L) := ⟨fun a b ↦ ⟨(a : L) ⊓ b, isRegular_inf a.prop b.prop⟩⟩

/-- Regularized binary join `(a ⊔ b)ᶜᶜ` on `Skeleton L`. -/
instance instSup : Max (Skeleton L) :=
  ⟨fun a b ↦ ⟨((a : L) ⊔ b)ᶜᶜ, isRegular_compl (_ ⊔ _)ᶜ⟩⟩

/-- Pseudocomplement operation `a ↦ aᶜ` as complement on `Skeleton L`. -/
instance instCompl : Compl (Skeleton L) := ⟨fun a ↦ ⟨(a : L)ᶜ, isRegular_compl _⟩⟩

@[simp, norm_cast] theorem coe_bot : ((⊥ : Skeleton L) : L) = ⊥ := rfl

@[simp, norm_cast] theorem coe_top : ((⊤ : Skeleton L) : L) = (⊥ : L)ᶜ := rfl

/-- When `L` carries `[OrderTop L]`, the top element of `Skeleton L` coerces to `⊤ : L`. -/
theorem coe_top_eq_top [OrderTop L] : ((⊤ : Skeleton L) : L) = ⊤ := by simp

@[simp, norm_cast]
theorem coe_inf (a b : Skeleton L) : (↑(a ⊓ b) : L) = (a : L) ⊓ b := rfl

@[simp, norm_cast]
theorem coe_sup (a b : Skeleton L) : (↑(a ⊔ b) : L) = ((a : L) ⊔ b)ᶜᶜ := rfl

@[simp, norm_cast]
theorem coe_compl (a : Skeleton L) : (↑aᶜ : L) = (a : L)ᶜ := rfl

/-- Frink's meet-only formula `(a ⊔ b : Skeleton L) = (aᶜ ⊓ bᶜ)ᶜ` for the skeleton join. -/
theorem coe_sup_eq_compl_inf_compl (a b : Skeleton L) :
    (↑(a ⊔ b) : L) = ((a : L)ᶜ ⊓ (b : L)ᶜ)ᶜ := by
  rw [coe_sup, compl_sup_eq]

/-- Bounded order structure on `Skeleton L`. -/
instance instBoundedOrder : BoundedOrder (Skeleton L) where
  le_top a := coe_le_coe.mp (le_compl_bot (a : L))
  bot_le _ := coe_le_coe.mp bot_le

end Skeleton

/-- Double-pseudocomplement retraction `x ↦ xᶜᶜ` from `L` onto its Glivenko–Frink skeleton
`Skeleton L`, bundled as a monotone map `L →o Skeleton L`. -/
@[expose]
def toSkeleton {L : Type*} [ComplPseudocomplementedLattice L] : L →o Skeleton L where
  toFun x := ⟨xᶜᶜ, isRegular_compl xᶜ⟩
  monotone' _ _ h := Skeleton.coe_le_coe.mp (compl_compl_mono h)

lemma toSkeleton_def {L : Type*} [ComplPseudocomplementedLattice L] (x : L) :
    (toSkeleton x : L) = xᶜᶜ := rfl

namespace Skeleton

variable {L : Type*} [ComplPseudocomplementedLattice L]

@[simp, norm_cast] theorem coe_toSkeleton (x : L) : (toSkeleton x : L) = xᶜᶜ := rfl

/-- Retraction identity `toSkeleton (a : L) = a` for every regular element `a : Skeleton L`. -/
@[simp, grind =] theorem toSkeleton_coe (a : Skeleton L) : toSkeleton (a : L) = a := ext a.prop

/-- Galois insertion between `toSkeleton : L →o Skeleton L` and the coercion `Skeleton L → L`. -/
@[expose]
def gi : GaloisInsertion (toSkeleton : L →o Skeleton L) ((↑) : Skeleton L → L) where
  choice x hx := ⟨x, le_antisymm hx (le_compl_compl x)⟩
  gc x a := ⟨fun h ↦ (le_compl_compl x).trans (coe_le_coe.mpr h),
    fun h ↦ coe_le_coe.mp ((compl_compl_mono h).trans_eq a.prop)⟩
  le_l_u a := coe_le_coe.mp (le_compl_compl (a : L))
  choice_eq x hx := ext (le_antisymm (le_compl_compl x) hx)

/-- Lattice structure on `Skeleton L` with ambient meet `a ⊓ b` and regularized join `(a ⊔ b)ᶜᶜ`. -/
instance instLattice : Lattice (Skeleton L) where
  sup := (· ⊔ ·)
  le_sup_left _ _ := coe_le_coe.mp (le_sup_left.trans (le_compl_compl _))
  le_sup_right _ _ := coe_le_coe.mp (le_sup_right.trans (le_compl_compl _))
  sup_le _ _ c hac hbc :=
    coe_le_coe.mp ((compl_compl_mono (sup_le (coe_le_coe.mpr hac) (coe_le_coe.mpr hbc))).trans_eq
      c.prop)
  inf := (· ⊓ ·)
  inf_le_left _ _ := coe_le_coe.mp inf_le_left
  inf_le_right _ _ := coe_le_coe.mp inf_le_right
  le_inf _ _ _ hab hac := coe_le_coe.mp (le_inf (coe_le_coe.mpr hab) (coe_le_coe.mpr hac))

/-- Distributive lattice structure on `Skeleton L`, proved without assuming distributivity or
modularity of the ambient lattice `L`. -/
instance instDistribLattice : DistribLattice (Skeleton L) :=
  DistribLattice.ofInfSupLe fun a b c ↦ coe_le_coe.mp <| by
    change (a : L) ⊓ ((b : L) ⊔ c)ᶜᶜ ≤ (((a : L) ⊓ b) ⊔ ((a : L) ⊓ c))ᶜᶜ
    set d : L := ((a : L) ⊓ b) ⊔ ((a : L) ⊓ c)
    rw [le_compl_iff_inf_eq_bot]
    have hb : (b : L) ≤ ((a : L) ⊓ dᶜ)ᶜ := by
      rw [le_compl_iff_inf_eq_bot, inf_right_comm]
      exact le_bot_iff.mp ((inf_le_inf_right dᶜ
        (le_sup_left.trans (le_compl_compl d))).trans_eq (compl_inf_eq_bot dᶜ))
    have hc : (c : L) ≤ ((a : L) ⊓ dᶜ)ᶜ := by
      rw [le_compl_iff_inf_eq_bot, inf_right_comm]
      exact le_bot_iff.mp ((inf_le_inf_right dᶜ
        (le_sup_right.trans (le_compl_compl d))).trans_eq (compl_inf_eq_bot dᶜ))
    have hbc : ((b : L) ⊔ c)ᶜᶜ ≤ ((a : L) ⊓ dᶜ)ᶜ :=
      (compl_compl_mono (sup_le hb hc)).trans_eq (compl_compl_compl _)
    rw [← inf_assoc, inf_comm dᶜ (a : L)]
    exact (inf_eq_bot_iff_le_compl ((a : L) ⊓ dᶜ) ((b : L) ⊔ c)ᶜᶜ).mpr hbc

/-- Glivenko–Frink Theorem: the skeleton `Skeleton L` of any pseudocomplemented lattice `L` is a
Boolean algebra. -/
instance instBooleanAlgebra : BooleanAlgebra (Skeleton L) where
  __ := instDistribLattice
  __ := instBoundedOrder
  compl := Compl.compl
  sdiff a b := a ⊓ bᶜ
  himp a b := b ⊔ aᶜ
  inf_compl_le_bot a := coe_le_coe.mp (inf_compl_eq_bot (a : L)).le
  top_le_sup_compl a := coe_le_coe.mp <| by
    rw [coe_top, coe_sup, coe_compl, compl_sup_eq, inf_compl_eq_bot]
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

@[simp, norm_cast]
theorem coe_sdiff (a b : Skeleton L) : (↑(a \ b) : L) = (a : L) ⊓ (b : L)ᶜ := rfl

@[simp, norm_cast]
theorem coe_himp (a b : Skeleton L) : (↑(a ⇨ b) : L) = ((b : L) ⊔ (a : L)ᶜ)ᶜᶜ := rfl

/-- When every element of `L` is regular (`∀ x : L, Heyting.IsRegular x`), `toSkeleton` is an order
isomorphism `L ≃o Skeleton L`. -/
@[expose]
def orderIsoOfForallIsRegular (h : ∀ x : L, Heyting.IsRegular x) : L ≃o Skeleton L where
  toFun := toSkeleton
  invFun := (↑)
  left_inv x := (h x).eq
  right_inv a := toSkeleton_coe a
  map_rel_iff' := ⟨fun hxy ↦ (le_compl_compl _).trans ((Skeleton.coe_le_coe.mpr hxy).trans_eq
      (h _).eq),
    fun hxy ↦ toSkeleton.monotone hxy⟩

@[simp, grind =]
theorem orderIsoOfForallIsRegular_apply (h : ∀ x : L, Heyting.IsRegular x) (x : L) :
    orderIsoOfForallIsRegular h x = toSkeleton x := rfl

@[simp, grind =]
theorem orderIsoOfForallIsRegular_symm_apply (h : ∀ x : L, Heyting.IsRegular x) (a : Skeleton L) :
    (orderIsoOfForallIsRegular h).symm a = (a : L) := rfl

end Skeleton

section RetractionHom

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- Surjectivity of the double-pseudocomplement retraction `toSkeleton : L → Skeleton L`. -/
theorem toSkeleton_surjective : Function.Surjective (toSkeleton : L → Skeleton L) :=
  fun a ↦ ⟨(a : L), Skeleton.toSkeleton_coe a⟩

/-- `toSkeleton` absorbs double pseudocomplementation: `toSkeleton xᶜᶜ = toSkeleton x`. -/
@[grind =]
theorem toSkeleton_compl_compl (x : L) : toSkeleton xᶜᶜ = toSkeleton x :=
  Skeleton.ext (by simp)

/-- `toSkeleton` preserves `⊥`. -/
@[simp, grind =]
theorem toSkeleton_bot : toSkeleton (⊥ : L) = ⊥ :=
  Skeleton.ext compl_compl_bot

/-- `toSkeleton` maps `(⊥ : L)ᶜ` to `⊤ : Skeleton L`. -/
@[grind =]
theorem toSkeleton_compl_bot : toSkeleton (⊥ : L)ᶜ = ⊤ :=
  Skeleton.ext (compl_compl_compl ⊥)

/-- When `L` carries `[OrderTop L]`, `toSkeleton` preserves `⊤`. -/
@[simp, grind =]
theorem toSkeleton_top [OrderTop L] : toSkeleton (⊤ : L) = ⊤ :=
  Skeleton.ext (by simp)

/-- `toSkeleton` preserves binary meets: `toSkeleton (x ⊓ y) = toSkeleton x ⊓ toSkeleton y`. -/
@[simp, grind =]
theorem toSkeleton_inf (x y : L) : toSkeleton (x ⊓ y) = toSkeleton x ⊓ toSkeleton y :=
  Skeleton.ext (compl_inf_compl_compl x y)

/-- `toSkeleton` preserves binary joins: `toSkeleton (x ⊔ y) = toSkeleton x ⊔ toSkeleton y`. -/
@[simp, grind =]
theorem toSkeleton_sup (x y : L) : toSkeleton (x ⊔ y) = toSkeleton x ⊔ toSkeleton y :=
  Skeleton.ext (compl_compl_sup_compl_compl x y).symm

/-- `toSkeleton` commutes with pseudocomplementation: `toSkeleton xᶜ = (toSkeleton x)ᶜ`. -/
@[simp, grind =]
theorem toSkeleton_compl (x : L) : toSkeleton xᶜ = (toSkeleton x)ᶜ :=
  Skeleton.ext (by simp)

/-- The double-pseudocomplement retraction `toSkeleton` bundled as a surjective `LatticeHom` from
`L` onto the Boolean algebra `Skeleton L`. -/
@[expose]
def toSkeletonLatticeHom : LatticeHom L (Skeleton L) where
  toFun := toSkeleton
  map_sup' := toSkeleton_sup
  map_inf' := toSkeleton_inf

lemma toSkeletonLatticeHom_def :
    (toSkeletonLatticeHom : L → Skeleton L) = toSkeleton := rfl

@[simp, grind =]
theorem toSkeletonLatticeHom_apply (x : L) : toSkeletonLatticeHom x = toSkeleton x := rfl

/-- A pseudocomplemented lattice in which every element is regular (`∀ x : L, Heyting.IsRegular x`)
is itself a `BooleanAlgebra` with top `(⊥ : L)ᶜ` and complement `ᶜ`. -/
@[expose, instance_reducible]
def toBooleanAlgebraOfForallIsRegular (h : ∀ x : L, Heyting.IsRegular x) : BooleanAlgebra L :=
  let e := Skeleton.orderIsoOfForallIsRegular h
  let hdist : DistribLattice L := DistribLattice.ofInfSupLe fun x y z ↦ by
    rw [← e.le_iff_le, map_inf, map_sup, inf_sup_left, ← map_inf, ← map_inf, ← map_sup]
  { hdist, toBoundedOrder with
    compl := Compl.compl
    sdiff x y := x ⊓ yᶜ
    himp x y := y ⊔ xᶜ
    inf_compl_le_bot x := (inf_compl_eq_bot x).le
    top_le_sup_compl x := by
      change (⊥ : L)ᶜ ≤ x ⊔ xᶜ
      rw [← (h (x ⊔ xᶜ)).eq, compl_sup_eq, inf_compl_eq_bot]
    sdiff_eq _ _ := rfl
    himp_eq _ _ := rfl }

end RetractionHom

end ComplPseudocomplementedLattice

/-! ### Non-Modular Pentagon `PentagonN5` and Modular Diamond `DiamondM3` Separation -/

namespace PentagonN5

/-- Explicit pseudocomplement operation on `PentagonN5`:
`bot ↦ top`, `a ↦ c`, `b ↦ c`, `c ↦ b`, `top ↦ bot`. -/
@[expose]
def complFun : _root_.PentagonN5 → _root_.PentagonN5
  | .bot => .top
  | .a => .c
  | .b => .c
  | .c => .b
  | .top => .bot

/-- `Compl` instance on `PentagonN5` given by `PentagonN5.complFun`. -/
instance instCompl : Compl _root_.PentagonN5 :=
  ⟨complFun⟩

lemma compl_def (x : _root_.PentagonN5) : xᶜ = complFun x := rfl

@[simp, grind =] theorem compl_bot : (_root_.PentagonN5.bot)ᶜ = .top := rfl

@[simp, grind =] theorem compl_a : (_root_.PentagonN5.a)ᶜ = .c := rfl

@[simp, grind =] theorem compl_b : (_root_.PentagonN5.b)ᶜ = .c := rfl

@[simp, grind =] theorem compl_c : (_root_.PentagonN5.c)ᶜ = .b := rfl

@[simp, grind =] theorem compl_top : (_root_.PentagonN5.top)ᶜ = .bot := rfl

/-- The five-element non-modular pentagon lattice `PentagonN5` is a pseudocomplemented lattice. -/
instance instComplPseudocomplementedLattice :
    ComplPseudocomplementedLattice _root_.PentagonN5 where
  inf_eq_bot_iff_le_compl x y := by
    cases x <;> cases y <;> decide

/-- Explicit failure of relative Heyting residuation in `PentagonN5`: the inequality `b ⊓ y ≤ a`
has no greatest solution `y : PentagonN5`. -/
theorem not_exists_heyting_himp :
    ¬ ∃ z : _root_.PentagonN5,
      ∀ y : _root_.PentagonN5, _root_.PentagonN5.b ⊓ y ≤ .a ↔ y ≤ z := by
  rintro ⟨z, hz⟩
  have ha : _root_.PentagonN5.a ≤ z := (hz .a).mp (by decide)
  have hc : _root_.PentagonN5.c ≤ z := (hz .c).mp (by decide)
  have htop : _root_.PentagonN5.top ≤ z := sup_le ha hc
  have hba : _root_.PentagonN5.b ⊓ .top ≤ .a := (hz .top).mpr htop
  revert hba; decide

/-- In `PentagonN5`, the middle-chain element `a` is not regular (`aᶜᶜ = b ≠ a`). -/
theorem not_isRegular_a : ¬ Heyting.IsRegular _root_.PentagonN5.a := by
  decide

/-- In `PentagonN5`, `top` is the unique dense element. -/
theorem isDense_iff_eq_top (x : _root_.PentagonN5) :
    ComplPseudocomplementedLattice.IsDense x ↔ x = .top := by
  rw [ComplPseudocomplementedLattice.isDense_iff]
  cases x <;> decide

/-- Forward map sending the four regular elements `{bot, b, c, top}` of `PentagonN5` to
`Bool × Bool`. -/
@[expose]
def skeletonToBoolProdBool
    (u : ComplPseudocomplementedLattice.Skeleton _root_.PentagonN5) : Bool × Bool :=
  match Subtype.val u with
  | .bot => (false, false)
  | .a => (true, false)
  | .b => (true, false)
  | .c => (false, true)
  | .top => (true, true)

/-- Inverse map from `Bool × Bool` to `ComplPseudocomplementedLattice.Skeleton PentagonN5`. -/
@[expose]
def boolProdBoolToSkeleton :
    Bool × Bool → ComplPseudocomplementedLattice.Skeleton _root_.PentagonN5
  | (false, false) => ⟨.bot, rfl⟩
  | (true, false) => ⟨.b, rfl⟩
  | (false, true) => ⟨.c, rfl⟩
  | (true, true) => ⟨.top, rfl⟩

/-- The Glivenko–Frink Boolean skeleton of `PentagonN5` is `{bot, b, c, top}`, order-isomorphic to
the four-element Boolean algebra `Bool × Bool`. -/
@[expose]
def skeletonOrderIsoBoolProdBool :
    ComplPseudocomplementedLattice.Skeleton _root_.PentagonN5 ≃o Bool × Bool where
  toFun := skeletonToBoolProdBool
  invFun := boolProdBoolToSkeleton
  left_inv := by
    rintro ⟨x, hx⟩
    cases x <;> first | rfl | exact absurd hx not_isRegular_a
  right_inv := by
    rintro ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change skeletonToBoolProdBool ⟨x, hx⟩ ≤ skeletonToBoolProdBool ⟨y, hy⟩ ↔ x ≤ y
    dsimp only [skeletonToBoolProdBool]
    cases x <;> cases y <;>
      first | exact absurd hx not_isRegular_a | exact absurd hy not_isRegular_a | decide

@[simp, grind =]
theorem skeletonOrderIsoBoolProdBool_apply
    (u : ComplPseudocomplementedLattice.Skeleton _root_.PentagonN5) :
    skeletonOrderIsoBoolProdBool u = skeletonToBoolProdBool u := rfl

@[simp, grind =]
theorem skeletonOrderIsoBoolProdBool_symm_apply (p : Bool × Bool) :
    skeletonOrderIsoBoolProdBool.symm p = boolProdBoolToSkeleton p := rfl

end PentagonN5

namespace DiamondM3

/-- The five-element modular diamond lattice `DiamondM3` admits no pseudocomplement for the atom
`DiamondM3.a` compatible with its lattice order. -/
theorem not_exists_pseudocomplement :
    ¬ ∃ z : DiamondM3, ∀ y : DiamondM3, DiamondM3.a ⊓ y = ⊥ ↔ y ≤ z := by
  rintro ⟨z, hz⟩
  have hb : DiamondM3.b ≤ z := (hz .b).mp rfl
  have hc : DiamondM3.c ≤ z := (hz .c).mp rfl
  have htop : DiamondM3.top ≤ z := sup_le hb hc
  have ha_le : DiamondM3.a ≤ z := le_top.trans htop
  have habot : DiamondM3.a ⊓ .a = ⊥ := (hz .a).mpr ha_le
  nomatch habot

end DiamondM3

namespace ComplPseudocomplementedLattice

/-- Separation theorem: there exists a nontrivial bounded pseudocomplemented lattice (`PentagonN5`)
that is neither modular (`¬ IsModularLattice`) nor distributive (`¬ IsDistribLattice`). -/
theorem exists_not_isModularLattice :
    ∃ (L : Type) (_ : ComplPseudocomplementedLattice L) (_ : OrderTop L),
      Nontrivial L ∧ ¬ IsModularLattice L ∧ ¬ IsDistribLattice L :=
  ⟨_root_.PentagonN5, inferInstance, inferInstance, inferInstance,
    _root_.PentagonN5.not_isModularLattice,
    fun h ↦ _root_.PentagonN5.not_isModularLattice
      (@IsDistribLattice.toIsModularLattice _root_.PentagonN5 _ h)⟩

end ComplPseudocomplementedLattice

end PaperLib

end
