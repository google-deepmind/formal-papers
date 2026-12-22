module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.InnerMapping
public import PaperLib.Algebra.Loop.RingAlternative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

import PaperLib.Algebra.Loop.HalfHom
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.Exponent

/-!
# Chein Loops from Groups with Klein-Four Central Quotient

Theory of Chein loops `L(G, *, g₀)` built from groups `G` with Klein-four central quotient
`G / Z(G) ≅ (ℤ/2ℤ)²`:

- Any group `G` with `G / Z(G) ≅ (ℤ/2ℤ)²` (`Loop.IsKleinFourCentralQuotient G`) has derived
  subgroup `G' = {1, s} ⊆ Z(G)` for a unique central involution `s := Loop.centralCommutator hV4`,
  and its central-flip map `Loop.centralFlip hV4` (`g ↦ g` if `g ∈ Z(G)`, else `g * s`) is an
  involutory anti-automorphism of `G`.
- For any parameter `g₀ : G`, `Loop.CheinLoop G hV4 g₀` carried by `G × Bool` is a loop
  (`Loop.CheinLoop.instLoop`) that is always nonassociative (`Loop.CheinLoop.not_mul_assoc`).
- When `g₀ ∈ Z(G)`, `Loop.CheinLoop G hV4 g₀` is a nonassociative ring-alternative (RA) loop
  (`Loop.CheinLoop.isRALoop`) whose left, middle, and right nuclei and center all coincide with
  `Z(G) × {false}`, of index `8`, and in which every square lies in the center.
- Taking `G = DihedralGroup 4` and `g₀ = 1` yields a concrete `16`-element finite nonassociative
  RA-loop (`Loop.dihedralFour_isKleinFourCentralQuotient`, `Loop.CheinLoop.dihedralFour_isRALoop`,
  `Loop.CheinLoop.not_mul_assoc_dihedralFour`).

## Main declarations

- `Loop.IsKleinFourCentralQuotient`, `Loop.centralCommutator`, `Loop.centralFlip`,
  `Loop.centralQuotientProdEquiv`, `Loop.IsKleinFourCentralQuotient.prod_commGroup`,
  `Loop.IsKleinFourCentralQuotient.of_prod_commGroup`: groups with Klein-four central quotient,
  their unique nontrivial central commutator, and their central-flip anti-automorphism.
- `Loop.CheinLoop`, `Loop.CheinLoop.instDecidableEq`, `Loop.CheinLoop.instLoop`: Chein's loop
  construction `L(G, *, g₀)` on `G × Bool`.
- `Loop.CheinLoop.isRALoop`, `Loop.CheinLoop.not_mul_assoc`, `Loop.CheinLoop.mem_center_iff`,
  `Loop.CheinLoop.center_eq`, `Loop.CheinLoop.rightNucleus_eq_center`,
  `Loop.CheinLoop.nucleus_eq_center`, `Loop.CheinLoop.leftNucleus_eq_center`,
  `Loop.CheinLoop.midNucleus_eq_center`, `Loop.CheinLoop.sq_mem_center`,
  `Loop.CheinLoop.card_quotient_center_eq_eight`,
  `Loop.CheinLoop.fintype_card_quotient_center_eq_eight`: RA-loop, nuclear, center, square,
  and index properties of `CheinLoop G hV4 g₀`.
- `Loop.dihedralFour_isKleinFourCentralQuotient`, `Loop.CheinLoop.dihedralFour_isRALoop`,
  `Loop.CheinLoop.not_mul_assoc_dihedralFour`: concrete `16`-element dihedral Chein loop witness.

## References

* Mikhail Muzychuk, Christian Pech, Andrew Woldar, *Classification of thin Jordan schemes*,
  arXiv:2509.04068 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Loop

open scoped commutatorElement

/-! ### Groups with Klein-Four Central Quotient and Central-Flip Involution -/

section KleinFourCentralQuotient

/-- A group `G` has a *Klein-four central quotient* if `G ⧸ Subgroup.center G` is isomorphic to
`(ℤ/2ℤ)²` (written multiplicatively as `Multiplicative (ZMod 2 × ZMod 2)`). -/
def IsKleinFourCentralQuotient (G : Type u) [Group G] : Prop :=
  Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (ZMod 2 × ZMod 2))

/-- Definitional characterization of `Loop.IsKleinFourCentralQuotient`. -/
theorem isKleinFourCentralQuotient_def (G : Type u) [Group G] :
    IsKleinFourCentralQuotient G ↔
      Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
  Iff.rfl

/-- Simp characterization of `Loop.IsKleinFourCentralQuotient`. -/
@[simp, grind =]
theorem isKleinFourCentralQuotient_iff (G : Type u) [Group G] :
    IsKleinFourCentralQuotient G ↔
      Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (ZMod 2 × ZMod 2)) :=
  Iff.rfl

private theorem isKleinFour_of_mulEquiv {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂]
    [hG₁ : IsKleinFour G₁] (e : G₁ ≃* G₂) : IsKleinFour G₂ where
  card_four := (Nat.card_congr e.toEquiv).symm.trans hG₁.card_four
  exponent_two := (Monoid.exponent_eq_of_mulEquiv e).symm.trans hG₁.exponent_two

/-- If `G` has a Klein-four central quotient, then `G ⧸ Subgroup.center G` satisfies
`IsKleinFour`. -/
theorem IsKleinFourCentralQuotient.isKleinFour {G : Type u} [Group G]
    (hV4 : IsKleinFourCentralQuotient G) : IsKleinFour (G ⧸ Subgroup.center G) := by
  obtain ⟨e⟩ := isKleinFourCentralQuotient_def G |>.mp hV4
  exact isKleinFour_of_mulEquiv e.symm

/-- `Loop.IsKleinFourCentralQuotient G` is equivalent to `IsKleinFour (G ⧸ Subgroup.center G)`. -/
theorem isKleinFourCentralQuotient_iff_isKleinFour (G : Type u) [Group G] :
    IsKleinFourCentralQuotient G ↔ IsKleinFour (G ⧸ Subgroup.center G) :=
  ⟨fun hV4 ↦ hV4.isKleinFour, fun _ ↦ IsKleinFour.nonempty_mulEquiv⟩

/-- Having a Klein-four central quotient is preserved under multiplicative group isomorphisms. -/
theorem IsKleinFourCentralQuotient.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (hV4 : IsKleinFourCentralQuotient G) (e : G ≃* H) : IsKleinFourCentralQuotient H := by
  have _ := hV4.isKleinFour
  have hQ : G ⧸ Subgroup.center G ≃* H ⧸ Subgroup.center H :=
    QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e (Subgroup.map_center_eq e)
  have _ : IsKleinFour (H ⧸ Subgroup.center H) := isKleinFour_of_mulEquiv hQ
  exact (isKleinFourCentralQuotient_iff_isKleinFour H).mpr inferInstance

/-- Canonical isomorphism `(G × A) ⧸ Z(G × A) ≃* G ⧸ Z(G)` for any group `G` and commutative
group `A`. -/
def centralQuotientProdEquiv (G : Type u) (A : Type v) [Group G] [CommGroup A] :
    (G × A) ⧸ Subgroup.center (G × A) ≃* G ⧸ Subgroup.center G :=
  have hcen : Subgroup.center (G × A) = (Subgroup.center G).prod ⊤ := by
    rw [Subgroup.center_prod, CommGroup.center_eq_top]
  let e1 : (G × A) ⧸ Subgroup.center (G × A) ≃* (G × A) ⧸ ((Subgroup.center G).prod ⊤) :=
    QuotientGroup.congr (Subgroup.center (G × A)) ((Subgroup.center G).prod ⊤)
      (MulEquiv.refl (G × A)) (by ext x; simp [hcen])
  let e2 := QuotientGroup.prodMulEquiv (Subgroup.center G) (⊤ : Subgroup A)
  let _ : Subsingleton (A ⧸ (⊤ : Subgroup A)) := QuotientGroup.subsingleton_quotient_top
  let _ : Unique (A ⧸ (⊤ : Subgroup A)) := ⟨⟨1⟩, fun x ↦ Subsingleton.elim x 1⟩
  e1.trans (e2.trans MulEquiv.prodUnique)

/-- Evaluation of `centralQuotientProdEquiv` on cosets of pairs `(g, a)`. -/
@[simp]
theorem centralQuotientProdEquiv_mk (G : Type u) (A : Type v) [Group G] [CommGroup A]
    (g : G) (a : A) :
    centralQuotientProdEquiv G A ((g, a) : G × A) = (g : G ⧸ Subgroup.center G) := by
  dsimp only [centralQuotientProdEquiv, MulEquiv.trans_apply]
  rfl

/-- Taking the direct product with a commutative group preserves `IsKleinFourCentralQuotient`. -/
theorem IsKleinFourCentralQuotient.prod_commGroup {G : Type u} (A : Type v) [Group G]
    [CommGroup A] (hV4 : IsKleinFourCentralQuotient G) :
    IsKleinFourCentralQuotient (G × A) := by
  have _ := hV4.isKleinFour
  have _ : IsKleinFour ((G × A) ⧸ Subgroup.center (G × A)) :=
    isKleinFour_of_mulEquiv (centralQuotientProdEquiv G A).symm
  exact (isKleinFourCentralQuotient_iff_isKleinFour (G × A)).mpr inferInstance

/-- If `G × A` has a Klein-four central quotient for a commutative group `A`, then so does `G`. -/
theorem IsKleinFourCentralQuotient.of_prod_commGroup {G : Type u} {A : Type v} [Group G]
    [CommGroup A] (hGA : IsKleinFourCentralQuotient (G × A)) :
    IsKleinFourCentralQuotient G := by
  have _ := hGA.isKleinFour
  have _ : IsKleinFour (G ⧸ Subgroup.center G) :=
    isKleinFour_of_mulEquiv (centralQuotientProdEquiv G A)
  exact (isKleinFourCentralQuotient_iff_isKleinFour G).mpr inferInstance

private theorem mul_center_comm {G : Type u} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (x : G) : x * z = z * x :=
  Subgroup.mem_center_iff.mp hz x

private theorem mul_center_assoc {G : Type u} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (x y : G) : x * (z * y) = z * (x * y) := by
  rw [← mul_assoc, mul_center_comm hz x, mul_assoc]

private theorem commutatorElement_mul_swap {G : Type u} [Group G] (x y : G) :
    x * y = ⁅x, y⁆ * (y * x) := by
  simp only [commutatorElement_def, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

section Properties

variable {G : Type u} [Group G] (hV4 : IsKleinFourCentralQuotient G)

include hV4

/-- Every square in a group with Klein-four central quotient is central. -/
theorem IsKleinFourCentralQuotient.sq_mem_center (g : G) : g ^ 2 ∈ Subgroup.center G := by
  have _ := hV4.isKleinFour
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, sq]
  exact IsKleinFour.mul_self (g : G ⧸ Subgroup.center G)

/-- Every product `g * g` in a group with Klein-four central quotient is central. -/
theorem IsKleinFourCentralQuotient.mul_self_mem_center (g : G) : g * g ∈ Subgroup.center G := by
  simpa only [sq] using hV4.sq_mem_center g

/-- In a group with Klein-four central quotient, the commutator subgroup is central. -/
theorem IsKleinFourCentralQuotient.commutator_le_center :
    _root_.commutator G ≤ Subgroup.center G := by
  have _ := hV4.isKleinFour
  have _ := IsKleinFour.isMulCommutative (G := G ⧸ Subgroup.center G)
  exact (Subgroup.Normal.quotient_commutative_iff_commutator_le).mp inferInstance

/-- Every commutator `⁅g, h⁆` in a group with Klein-four central quotient is central. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mem_center (g h : G) :
    ⁅g, h⁆ ∈ Subgroup.center G :=
  hV4.commutator_le_center
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h))

/-- Every commutator `⁅g, h⁆` in a group with Klein-four central quotient has square `1`. -/
theorem IsKleinFourCentralQuotient.commutatorElement_sq (g h : G) : ⁅g, h⁆ ^ 2 = 1 := by
  have hc : Commute g ⁅g, h⁆ :=
    Subgroup.mem_center_iff.mp (hV4.commutatorElement_mem_center g h) g
  rw [hc.commutatorElement_pow_left 2]
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp (hV4.sq_mem_center g) h).symm

/-- Every commutator `⁅g, h⁆` satisfies `⁅g, h⁆ * ⁅g, h⁆ = 1`. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mul_self (g h : G) :
    ⁅g, h⁆ * ⁅g, h⁆ = 1 := by
  simpa only [sq] using hV4.commutatorElement_sq g h

/-- Every commutator in a group with Klein-four central quotient is symmetric: `⁅g, h⁆ = ⁅h, g⁆`. -/
theorem IsKleinFourCentralQuotient.commutatorElement_comm (g h : G) : ⁅g, h⁆ = ⁅h, g⁆ :=
  (mul_eq_one_iff_eq_inv.mp (hV4.commutatorElement_mul_self g h)).trans (commutatorElement_inv g h)

/-- Left multiplicativity of commutators when `G / Z(G) ≅ (ℤ/2ℤ)²`. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mul_left (a b c : G) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    Subgroup.mem_center_iff.mp (hV4.commutatorElement_mem_center b c) a, mul_inv_cancel_right,
    Subgroup.mem_center_iff.mp (hV4.commutatorElement_mem_center a c) ⁅b, c⁆]

/-- Right multiplicativity of commutators when `G / Z(G) ≅ (ℤ/2ℤ)²`. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mul_right (a b c : G) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅a, b⁆ b ⁅a, c⁆,
    mul_center_comm (hV4.commutatorElement_mem_center a c) b, ← mul_assoc ⁅a, b⁆,
    mul_inv_cancel_right]

/-- Right multiplication by a central element does not change commutators. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mul_center_right {z : G}
    (hz : z ∈ Subgroup.center G) (g h : G) : ⁅g, h * z⁆ = ⁅g, h⁆ := by
  rw [hV4.commutatorElement_mul_right,
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz g), mul_one]

/-- Left multiplication by a central element does not change commutators. -/
theorem IsKleinFourCentralQuotient.commutatorElement_mul_center_left {z : G}
    (hz : z ∈ Subgroup.center G) (g h : G) : ⁅g * z, h⁆ = ⁅g, h⁆ := by
  rw [hV4.commutatorElement_mul_left,
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz h).symm, mul_one]

private theorem commutatorElement_eq_of_mk_eq {g₁ g₂ h₁ h₂ : G}
    (hg : (g₁ : G ⧸ Subgroup.center G) = (g₂ : G ⧸ Subgroup.center G))
    (hh : (h₁ : G ⧸ Subgroup.center G) = (h₂ : G ⧸ Subgroup.center G)) :
    ⁅g₁, h₁⁆ = ⁅g₂, h₂⁆ := by
  obtain ⟨z₁, hz₁, rfl⟩ : ∃ z ∈ Subgroup.center G, g₂ = g₁ * z := by
    rw [QuotientGroup.eq] at hg
    exact ⟨g₁⁻¹ * g₂, by simpa only [Subgroup.inv_mem_iff] using hg, by simp⟩
  obtain ⟨z₂, hz₂, rfl⟩ : ∃ z ∈ Subgroup.center G, h₂ = h₁ * z := by
    rw [QuotientGroup.eq] at hh
    exact ⟨h₁⁻¹ * h₂, by simpa only [Subgroup.inv_mem_iff] using hh, by simp⟩
  rw [hV4.commutatorElement_mul_center_left hz₁, hV4.commutatorElement_mul_center_right hz₂]

private theorem commutatorElement_formula_of_gen {a b : G}
    (hqa1 : (a : G ⧸ Subgroup.center G) ≠ 1) (hqb1 : (b : G ⧸ Subgroup.center G) ≠ 1)
    (hqab : (a : G ⧸ Subgroup.center G) ≠ (b : G ⧸ Subgroup.center G)) (g h : G) :
    (g ∈ Subgroup.center G ∨ h ∈ Subgroup.center G ∨
      (g : G ⧸ Subgroup.center G) = (h : G ⧸ Subgroup.center G) → ⁅g, h⁆ = 1) ∧
    (g ∉ Subgroup.center G → h ∉ Subgroup.center G →
      (g : G ⧸ Subgroup.center G) ≠ (h : G ⧸ Subgroup.center G) → ⁅g, h⁆ = ⁅a, b⁆) := by
  have _ := hV4.isKleinFour
  refine ⟨?_, fun hg hh hgh ↦ ?_⟩
  · rintro (hg | hh | hgh)
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hg h).symm
    · exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hh g)
    · rw [commutatorElement_eq_of_mk_eq hV4 hgh rfl, commutatorElement_self]
  · rw [← QuotientGroup.eq_one_iff] at hg hh
    have hcov : ∀ x : G ⧸ Subgroup.center G, x ≠ 1 →
        x = (a : G ⧸ Subgroup.center G) ∨ x = (b : G ⧸ Subgroup.center G) ∨
        x = ((a * b : G) : G ⧸ Subgroup.center G) := fun x hx ↦ by
      by_cases hxa : x = (a : G ⧸ Subgroup.center G)
      · exact Or.inl hxa
      · by_cases hxb : x = (b : G ⧸ Subgroup.center G)
        · exact Or.inr (Or.inl hxb)
        · rw [QuotientGroup.mk_mul]
          exact Or.inr (Or.inr (IsKleinFour.eq_mul_of_ne_all hqa1 hqb1 hqab hx hxa hxb))
    have hba := hV4.commutatorElement_comm b a
    rcases hcov _ hg with hga | hga | hga <;> rcases hcov _ hh with hhb | hhb | hhb
    · exact absurd (hga.trans hhb.symm) hgh
    · exact commutatorElement_eq_of_mk_eq hV4 hga hhb
    · simp only [commutatorElement_eq_of_mk_eq hV4 hga hhb, hV4.commutatorElement_mul_right,
        commutatorElement_self, one_mul]
    · simp only [commutatorElement_eq_of_mk_eq hV4 hga hhb, hba]
    · exact absurd (hga.trans hhb.symm) hgh
    · simp only [commutatorElement_eq_of_mk_eq hV4 hga hhb, hV4.commutatorElement_mul_right,
        commutatorElement_self, mul_one, hba]
    · simp only [commutatorElement_eq_of_mk_eq hV4 hga hhb, hV4.commutatorElement_mul_left,
        commutatorElement_self, one_mul, hba]
    · simp only [commutatorElement_eq_of_mk_eq hV4 hga hhb, hV4.commutatorElement_mul_left,
        commutatorElement_self, mul_one]
    · exact absurd (hga.trans hhb.symm) hgh

/-- Existence and uniqueness of the nontrivial central commutator in `G`. -/
theorem IsKleinFourCentralQuotient.existsUnique_centralCommutator :
    ∃! s : G, s ≠ 1 ∧ ∃ a b : G, ⁅a, b⁆ = s := by
  have _ := hV4.isKleinFour
  obtain ⟨e⟩ := isKleinFourCentralQuotient_def G |>.mp hV4
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd (1, 0)))
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd (0, 1)))
  have hqa1 : (a : G ⧸ Subgroup.center G) ≠ 1 := fun h ↦
    (by decide : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ≠ 1)
      (by simpa using congrArg e (ha.symm.trans h))
  have hqb1 : (b : G ⧸ Subgroup.center G) ≠ 1 := fun h ↦
    (by decide : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ≠ 1)
      (by simpa using congrArg e (hb.symm.trans h))
  have hqab : (a : G ⧸ Subgroup.center G) ≠ (b : G ⧸ Subgroup.center G) := fun h ↦
    (by decide : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ≠
        Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2))
      (by simpa using congrArg e (ha.symm.trans (h.trans hb)))
  have hs_ne : ⁅a, b⁆ ≠ 1 := fun hs1 ↦ by
    have hcomm : ∀ g h : G, g * h = h * g := fun g h ↦ by
      rw [← commutatorElement_eq_one_iff_mul_comm]
      have hf := commutatorElement_formula_of_gen hV4 hqa1 hqb1 hqab g h
      by_cases h1 : g ∈ Subgroup.center G ∨ h ∈ Subgroup.center G ∨
          (g : G ⧸ Subgroup.center G) = (h : G ⧸ Subgroup.center G)
      · exact hf.1 h1
      · push Not at h1; exact (hf.2 h1.1 h1.2.1 h1.2.2).trans hs1
    have _ : Subsingleton (G ⧸ Subgroup.center G) := by
      rw [Subgroup.center_eq_top_iff.mpr ⟨⟨hcomm⟩⟩]
      exact QuotientGroup.subsingleton_quotient_top
    have hcard : Nat.card (G ⧸ Subgroup.center G) = 1 := Nat.card_unique
    rw [IsKleinFour.card_four] at hcard; exact absurd hcard (by decide)
  refine ⟨⁅a, b⁆, ⟨hs_ne, a, b, rfl⟩, ?_⟩
  rintro s' ⟨hs'1, x, y, rfl⟩
  have hf := commutatorElement_formula_of_gen hV4 hqa1 hqb1 hqab x y
  by_cases h1 : x ∈ Subgroup.center G ∨ y ∈ Subgroup.center G ∨
      (x : G ⧸ Subgroup.center G) = (y : G ⧸ Subgroup.center G)
  · exact absurd (hf.1 h1) hs'1
  · push Not at h1; exact hf.2 h1.1 h1.2.1 h1.2.2

/-- The unique nontrivial commutator `centralCommutator hV4` in a group with Klein-four central
quotient. -/
noncomputable def centralCommutator : G :=
  Classical.choose (hV4.existsUnique_centralCommutator).exists

/-- `centralCommutator hV4` is not equal to `1`. -/
theorem centralCommutator_ne_one : centralCommutator hV4 ≠ 1 :=
  (Classical.choose_spec (hV4.existsUnique_centralCommutator).exists).1

/-- There exist `a, b : G` with `⁅a, b⁆ = centralCommutator hV4`. -/
theorem exists_commutatorElement_eq_centralCommutator :
    ∃ a b : G, ⁅a, b⁆ = centralCommutator hV4 :=
  (Classical.choose_spec (hV4.existsUnique_centralCommutator).exists).2

/-- `centralCommutator hV4` lies in `Subgroup.center G`. -/
theorem centralCommutator_mem_center : centralCommutator hV4 ∈ Subgroup.center G := by
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
  exact hab ▸ hV4.commutatorElement_mem_center a b

/-- `centralCommutator hV4` has square `1`. -/
theorem centralCommutator_sq : centralCommutator hV4 ^ 2 = 1 := by
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
  exact hab ▸ hV4.commutatorElement_sq a b

/-- `centralCommutator hV4 * centralCommutator hV4 = 1`. -/
theorem centralCommutator_mul_self :
    centralCommutator hV4 * centralCommutator hV4 = 1 := by
  simpa only [sq] using centralCommutator_sq hV4

/-- `centralCommutator hV4` equals its own inverse. -/
@[simp, grind =]
theorem inv_centralCommutator : (centralCommutator hV4)⁻¹ = centralCommutator hV4 :=
  (mul_eq_one_iff_eq_inv.mp (centralCommutator_mul_self hV4)).symm

/-- Any nontrivial commutator in `G` equals `centralCommutator hV4`. -/
theorem commutatorElement_eq_centralCommutator_of_ne_one {g h : G} (hne : ⁅g, h⁆ ≠ 1) :
    ⁅g, h⁆ = centralCommutator hV4 :=
  hV4.existsUnique_centralCommutator.unique ⟨hne, g, h, rfl⟩
    (Classical.choose_spec (hV4.existsUnique_centralCommutator).exists)

/-- Characterization of trivial commutators in a group with Klein-four central quotient. -/
theorem commutatorElement_eq_one_iff {g h : G} :
    ⁅g, h⁆ = 1 ↔
      g ∈ Subgroup.center G ∨ h ∈ Subgroup.center G ∨
        (g : G ⧸ Subgroup.center G) = (h : G ⧸ Subgroup.center G) := by
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
  have hqa1 : (a : G ⧸ Subgroup.center G) ≠ 1 := fun h0 ↦ by
    rw [QuotientGroup.eq_one_iff] at h0
    exact centralCommutator_ne_one hV4
      (hab ▸ commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp h0 b).symm)
  have hqb1 : (b : G ⧸ Subgroup.center G) ≠ 1 := fun h0 ↦ by
    rw [QuotientGroup.eq_one_iff] at h0
    exact centralCommutator_ne_one hV4
      (hab ▸ commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp h0 a))
  have hqab : (a : G ⧸ Subgroup.center G) ≠ (b : G ⧸ Subgroup.center G) := fun h0 ↦ by
    rw [commutatorElement_eq_of_mk_eq hV4 h0 rfl, commutatorElement_self] at hab
    exact centralCommutator_ne_one hV4 hab.symm
  have hf := commutatorElement_formula_of_gen hV4 hqa1 hqb1 hqab g h
  refine ⟨fun h1 ↦ ?_, hf.1⟩
  by_contra hnot; push Not at hnot
  exact centralCommutator_ne_one hV4 (hab ▸ (hf.2 hnot.1 hnot.2.1 hnot.2.2).symm.trans h1)

/-- Explicit value of the commutator of two elements from distinct nontrivial cosets of `Z(G)`. -/
theorem commutatorElement_eq_centralCommutator {g h : G} (hg : g ∉ Subgroup.center G)
    (hh : h ∉ Subgroup.center G)
    (hgh : (g : G ⧸ Subgroup.center G) ≠ (h : G ⧸ Subgroup.center G)) :
    ⁅g, h⁆ = centralCommutator hV4 :=
  commutatorElement_eq_centralCommutator_of_ne_one hV4 fun h1 ↦ by
    rcases (commutatorElement_eq_one_iff hV4).mp h1 with h' | h' | h'
    · exact hg h'
    · exact hh h'
    · exact hgh h'

/-- Every commutator in `G` belongs to `{1, centralCommutator hV4}`. -/
theorem commutatorElement_mem_pair (g h : G) :
    ⁅g, h⁆ = 1 ∨ ⁅g, h⁆ = centralCommutator hV4 := by
  by_cases h1 : ⁅g, h⁆ = 1
  · exact Or.inl h1
  · exact Or.inr (commutatorElement_eq_centralCommutator_of_ne_one hV4 h1)

/-- The commutator subgroup `_root_.commutator G` has underlying set
`{1, centralCommutator hV4}`. -/
theorem commutator_eq_pair :
    (_root_.commutator G : Set G) = {1, centralCommutator hV4} := by
  ext x; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [commutator_eq_closure] at hx
    refine Subgroup.closure_induction (fun _ ⟨a, b, hab⟩ ↦ hab ▸ commutatorElement_mem_pair hV4 a b)
      (Or.inl rfl) ?_ ?_ hx
    · rintro y z _ _ (rfl | rfl) (rfl | rfl)
      · exact Or.inl (mul_one 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (centralCommutator_mul_self hV4)
    · rintro y _ (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr (inv_centralCommutator hV4)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
      exact hab ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

private noncomputable def centralFactor (g : G) : G := by
  classical exact if g ∈ Subgroup.center G then 1 else centralCommutator hV4

private theorem centralFactor_of_mem {g : G} (hg : g ∈ Subgroup.center G) :
    centralFactor hV4 g = 1 := by
  classical simp only [centralFactor, hg, ↓reduceIte]

private theorem centralFactor_of_not_mem {g : G} (hg : g ∉ Subgroup.center G) :
    centralFactor hV4 g = centralCommutator hV4 := by
  classical simp only [centralFactor, hg, ↓reduceIte]

private theorem centralFactor_mem_center (g : G) : centralFactor hV4 g ∈ Subgroup.center G := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFactor_of_mem hV4 hg]; exact Subgroup.one_mem _
  · rw [centralFactor_of_not_mem hV4 hg]; exact centralCommutator_mem_center hV4

private theorem centralFactor_mul_self (g : G) :
    centralFactor hV4 g * centralFactor hV4 g = 1 := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFactor_of_mem hV4 hg, mul_one]
  · rw [centralFactor_of_not_mem hV4 hg, centralCommutator_mul_self]

private theorem centralFactor_inv (g : G) : centralFactor hV4 g⁻¹ = centralFactor hV4 g := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFactor_of_mem hV4 hg, centralFactor_of_mem hV4 (Subgroup.inv_mem _ hg)]
  · have hg' : g⁻¹ ∉ Subgroup.center G := fun h ↦ hg (by simpa using Subgroup.inv_mem _ h)
    rw [centralFactor_of_not_mem hV4 hg, centralFactor_of_not_mem hV4 hg']

private theorem centralFactor_mul_center_right (g : G) {z : G} (hz : z ∈ Subgroup.center G) :
    centralFactor hV4 (g * z) = centralFactor hV4 g := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFactor_of_mem hV4 hg, centralFactor_of_mem hV4 (Subgroup.mul_mem _ hg hz)]
  · have hgz : g * z ∉ Subgroup.center G := fun h ↦
      hg (by simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ hz))
    rw [centralFactor_of_not_mem hV4 hg, centralFactor_of_not_mem hV4 hgz]

private theorem centralFactor_mul_center_left {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    centralFactor hV4 (z * g) = centralFactor hV4 g := by
  rw [← Subgroup.mem_center_iff.mp hz g]; exact centralFactor_mul_center_right hV4 g hz

private theorem centralFactor_mul (g h : G) :
    centralFactor hV4 (g * h) = centralFactor hV4 g * centralFactor hV4 h * ⁅g, h⁆ := by
  have _ := hV4.isKleinFour
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFactor_of_mem hV4 hg, one_mul, centralFactor_mul_center_left hV4 hg,
      (commutatorElement_eq_one_iff hV4).mpr (Or.inl hg), mul_one]
  · by_cases hh : h ∈ Subgroup.center G
    · rw [centralFactor_of_mem hV4 hh, mul_one, centralFactor_mul_center_right hV4 g hh,
        (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inl hh)), mul_one]
    · by_cases hmk : (g : G ⧸ Subgroup.center G) = (h : G ⧸ Subgroup.center G)
      · have hgh : g * h ∈ Subgroup.center G := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hmk]
          exact IsKleinFour.mul_self (h : G ⧸ Subgroup.center G)
        rw [centralFactor_of_mem hV4 hgh, centralFactor_of_not_mem hV4 hg,
          centralFactor_of_not_mem hV4 hh,
          (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inr hmk)), mul_one,
          centralCommutator_mul_self]
      · have hgh : g * h ∉ Subgroup.center G := fun hmem ↦ by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul] at hmem
          have hinv := eq_inv_of_mul_eq_one_left hmem
          rw [IsKleinFour.inv_eq_self] at hinv; exact hmk hinv
        rw [centralFactor_of_not_mem hV4 hgh, centralFactor_of_not_mem hV4 hg,
          centralFactor_of_not_mem hV4 hh, commutatorElement_eq_centralCommutator hV4 hg hh hmk,
          centralCommutator_mul_self, one_mul]

/-- The *central-flip involution* on a group `G` with Klein-four central quotient: fixes `Z(G)`
and multiplies noncentral elements by `centralCommutator hV4`. -/
noncomputable def centralFlip (g : G) : G :=
  g * centralFactor hV4 g

/-- `centralFlip hV4 g = g` whenever `g ∈ Subgroup.center G`. -/
@[simp, grind =]
theorem centralFlip_of_mem_center {g : G} (hg : g ∈ Subgroup.center G) :
    centralFlip hV4 g = g := by
  rw [centralFlip, centralFactor_of_mem hV4 hg, mul_one]

/-- `centralFlip hV4 g = g * centralCommutator hV4` whenever `g ∉ Subgroup.center G`. -/
@[simp, grind =]
theorem centralFlip_of_not_mem_center {g : G} (hg : g ∉ Subgroup.center G) :
    centralFlip hV4 g = g * centralCommutator hV4 := by
  rw [centralFlip, centralFactor_of_not_mem hV4 hg]

/-- `centralFlip hV4` preserves membership in `Subgroup.center G`. -/
@[simp, grind =]
theorem centralFlip_mem_center_iff (g : G) :
    centralFlip hV4 g ∈ Subgroup.center G ↔ g ∈ Subgroup.center G := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFlip_of_mem_center hV4 hg]
  · rw [centralFlip_of_not_mem_center hV4 hg]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ absurd h1 hg⟩
    have hmul := Subgroup.mul_mem _ h1 (centralCommutator_mem_center hV4)
    rwa [mul_assoc, centralCommutator_mul_self, mul_one] at hmul

/-- `centralFlip hV4` is an involution: `(g*)* = g`. -/
@[simp, grind =]
theorem centralFlip_centralFlip (g : G) :
    centralFlip hV4 (centralFlip hV4 g) = g := by
  by_cases hg : g ∈ Subgroup.center G
  · rw [centralFlip_of_mem_center hV4 hg, centralFlip_of_mem_center hV4 hg]
  · have hg' : centralFlip hV4 g ∉ Subgroup.center G := by rwa [centralFlip_mem_center_iff]
    rw [centralFlip_of_not_mem_center hV4 hg', centralFlip_of_not_mem_center hV4 hg,
      mul_assoc, centralCommutator_mul_self, mul_one]

/-- `centralFlip hV4 1 = 1`. -/
theorem centralFlip_one : centralFlip hV4 1 = 1 :=
  centralFlip_of_mem_center hV4 (Subgroup.one_mem _)

/-- `centralFlip hV4` is an anti-automorphism: `(g * h)* = h* * g*`. -/
theorem centralFlip_mul (g h : G) :
    centralFlip hV4 (g * h) = centralFlip hV4 h * centralFlip hV4 g := by
  rw [centralFlip, centralFactor_mul, centralFlip, centralFlip]
  have hfg := centralFactor_mem_center hV4 g
  have hfh := centralFactor_mem_center hV4 h
  have hcom := hV4.commutatorElement_mem_center h g
  rw [hV4.commutatorElement_comm g h]
  calc g * h * (centralFactor hV4 g * centralFactor hV4 h * ⁅h, g⁆)
      = (g * h * ⁅h, g⁆) * (centralFactor hV4 g * centralFactor hV4 h) := by
          rw [mul_center_comm hcom (centralFactor hV4 g * centralFactor hV4 h), ← mul_assoc]
    _ = (h * g) * (centralFactor hV4 h * centralFactor hV4 g) := by
          rw [mul_center_comm hcom (g * h), ← commutatorElement_mul_swap h g,
            mul_center_comm hfg (centralFactor hV4 h)]
    _ = h * centralFactor hV4 h * (g * centralFactor hV4 g) := by
          rw [mul_assoc h g _, ← mul_assoc g (centralFactor hV4 h) (centralFactor hV4 g),
            mul_center_comm hfh g, mul_assoc (centralFactor hV4 h) g (centralFactor hV4 g),
            ← mul_assoc h (centralFactor hV4 h) (g * centralFactor hV4 g)]

/-- `centralFlip hV4` commutes with right multiplication by central elements. -/
theorem centralFlip_mul_center (g : G) {z : G} (hz : z ∈ Subgroup.center G) :
    centralFlip hV4 (g * z) = centralFlip hV4 g * z := by
  rw [centralFlip_mul, centralFlip_of_mem_center hV4 hz, Subgroup.mem_center_iff.mp hz]

/-- `centralFlip hV4` commutes with left multiplication by central elements. -/
theorem centralFlip_center_mul {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    centralFlip hV4 (z * g) = z * centralFlip hV4 g := by
  rw [centralFlip_mul, centralFlip_of_mem_center hV4 hz, Subgroup.mem_center_iff.mp hz]

/-- `centralFlip hV4` commutes with group inversion: `(g⁻¹)* = (g*)⁻¹`. -/
@[simp, grind =]
theorem centralFlip_inv (g : G) :
    centralFlip hV4 g⁻¹ = (centralFlip hV4 g)⁻¹ := by
  rw [centralFlip, centralFlip, mul_inv_rev, centralFactor_inv]
  have hinv : (centralFactor hV4 g)⁻¹ = centralFactor hV4 g :=
    (eq_inv_of_mul_eq_one_left (centralFactor_mul_self hV4 g)).symm
  rw [hinv, ← Subgroup.mem_center_iff.mp (centralFactor_mem_center hV4 g) g⁻¹]

/-- `centralFlip hV4` is bijective (with inverse itself). -/
theorem centralFlip_bijective : Function.Bijective (centralFlip hV4) :=
  Function.Involutive.bijective (centralFlip_centralFlip hV4)

end Properties

end KleinFourCentralQuotient

/-! ### Chein Loops `L(G, *, g₀)` -/

/-- **Chein's loop** `L(G, *, g₀)` built from a group `G` with Klein-four central quotient
`hV4 : IsKleinFourCentralQuotient G` and a parameter `g₀ : G`, carried by `G × Bool`.
When `g₀ ∈ Subgroup.center G`, `CheinLoop G hV4 g₀` is a nonassociative RA-loop. -/
@[ext]
structure CheinLoop (G : Type u) [Group G] (hV4 : IsKleinFourCentralQuotient G) (g₀ : G) where
  /-- Group coordinate in `G`. -/
  fst : G
  /-- Twist bit in `Bool` (`false` for `G`, `true` for `G u`). -/
  snd : Bool

namespace CheinLoop

section EquivAndCard

variable {G : Type u} [Group G] {hV4 : IsKleinFourCentralQuotient G} {g₀ : G}

/-- Decidable equality on `CheinLoop G hV4 g₀` inherited from `G` and `Bool`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (CheinLoop G hV4 g₀) := fun x y ↦
  decidable_of_iff (x.fst = y.fst ∧ x.snd = y.snd) CheinLoop.ext_iff.symm

/-- Canonical equivalence between `CheinLoop G hV4 g₀` and `G × Bool`. -/
def equivProd : CheinLoop G hV4 g₀ ≃ G × Bool where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Forward evaluation of `CheinLoop.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (x : CheinLoop G hV4 g₀) : equivProd x = (x.fst, x.snd) := by rfl

/-- Inverse evaluation of `CheinLoop.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (p : G × Bool) :
    (equivProd (G := G) (hV4 := hV4) (g₀ := g₀)).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Finite type instance on `CheinLoop G hV4 g₀` induced by `G × Bool`. -/
noncomputable instance instFintype [Fintype G] : Fintype (CheinLoop G hV4 g₀) :=
  Fintype.ofEquiv (G × Bool) equivProd.symm

/-- Cardinality of `CheinLoop G hV4 g₀` when `G` is a `Fintype`. -/
@[simp]
theorem card_eq [Fintype G] : Fintype.card (CheinLoop G hV4 g₀) = 2 * Fintype.card G := by
  rw [Fintype.card_congr (equivProd (G := G) (hV4 := hV4) (g₀ := g₀)), Fintype.card_prod,
    Fintype.card_bool, mul_comm]

/-- `Nat.card` of `CheinLoop G hV4 g₀` is `2 * Nat.card G`. -/
theorem nat_card_eq : Nat.card (CheinLoop G hV4 g₀) = 2 * Nat.card G := by
  rw [Nat.card_congr (equivProd (G := G) (hV4 := hV4) (g₀ := g₀)), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- `CheinLoop G hV4 g₀` is nontrivial. -/
instance instNontrivial : Nontrivial (CheinLoop G hV4 g₀) :=
  ⟨⟨⟨1, false⟩, ⟨1, true⟩, fun h ↦ by cases h⟩⟩

end EquivAndCard

section LoopStructure

variable {G : Type u} [Group G] {hV4 : IsKleinFourCentralQuotient G} {g₀ : G}

/-- Identity element `(1, false)` on `CheinLoop G hV4 g₀`. -/
instance instOne : One (CheinLoop G hV4 g₀) where
  one := ⟨1, false⟩

/-- Multiplication on `CheinLoop G hV4 g₀`. -/
noncomputable instance instMul : Mul (CheinLoop G hV4 g₀) where
  mul x y :=
    match x.snd, y.snd with
    | false, false => ⟨x.fst * y.fst, false⟩
    | false, true => ⟨y.fst * x.fst, true⟩
    | true, false => ⟨x.fst * centralFlip hV4 y.fst, true⟩
    | true, true => ⟨g₀ * centralFlip hV4 y.fst * x.fst, false⟩

/-- Group coordinate of `1` in `CheinLoop G hV4 g₀`. -/
theorem one_fst : (1 : CheinLoop G hV4 g₀).fst = 1 := by rfl

/-- Twist bit of `1` in `CheinLoop G hV4 g₀`. -/
theorem one_snd : (1 : CheinLoop G hV4 g₀).snd = false := by rfl

/-- Constructor form of `1` in `CheinLoop G hV4 g₀`. -/
@[simp, grind =] theorem one_eq_mk : (1 : CheinLoop G hV4 g₀) = ⟨1, false⟩ := by rfl

/-- Multiplication of `(g, false)` and `(h, false)` in `CheinLoop G hV4 g₀`. -/
@[simp, grind =]
theorem mul_false_false (g h : G) :
    (⟨g, false⟩ : CheinLoop G hV4 g₀) * ⟨h, false⟩ = ⟨g * h, false⟩ := by rfl

/-- Multiplication of `(g, false)` and `(h, true)` in `CheinLoop G hV4 g₀`. -/
@[simp, grind =]
theorem mul_false_true (g h : G) :
    (⟨g, false⟩ : CheinLoop G hV4 g₀) * ⟨h, true⟩ = ⟨h * g, true⟩ := by rfl

/-- Multiplication of `(g, true)` and `(h, false)` in `CheinLoop G hV4 g₀`. -/
@[simp, grind =]
theorem mul_true_false (g h : G) :
    (⟨g, true⟩ : CheinLoop G hV4 g₀) * ⟨h, false⟩ = ⟨g * centralFlip hV4 h, true⟩ := by rfl

/-- Multiplication of `(g, true)` and `(h, true)` in `CheinLoop G hV4 g₀`. -/
@[simp, grind =]
theorem mul_true_true (g h : G) :
    (⟨g, true⟩ : CheinLoop G hV4 g₀) * ⟨h, true⟩ = ⟨g₀ * centralFlip hV4 h * g, false⟩ := by rfl

/-- Left division `ldiv x y` on `CheinLoop G hV4 g₀`. -/
noncomputable def ldiv (x y : CheinLoop G hV4 g₀) : CheinLoop G hV4 g₀ :=
  match x.snd, y.snd with
  | false, false => ⟨x.fst⁻¹ * y.fst, false⟩
  | false, true => ⟨y.fst * x.fst⁻¹, true⟩
  | true, false => ⟨centralFlip hV4 (g₀⁻¹ * y.fst * x.fst⁻¹), true⟩
  | true, true => ⟨centralFlip hV4 (x.fst⁻¹ * y.fst), false⟩

/-- Right division `rdiv x y` on `CheinLoop G hV4 g₀`. -/
noncomputable def rdiv (x y : CheinLoop G hV4 g₀) : CheinLoop G hV4 g₀ :=
  match x.snd, y.snd with
  | false, false => ⟨x.fst * y.fst⁻¹, false⟩
  | false, true => ⟨(centralFlip hV4 y.fst)⁻¹ * g₀⁻¹ * x.fst, true⟩
  | true, false => ⟨x.fst * (centralFlip hV4 y.fst)⁻¹, true⟩
  | true, true => ⟨y.fst⁻¹ * x.fst, false⟩

/-- Definitional expansion of `CheinLoop.ldiv`. -/
theorem ldiv_def (x y : CheinLoop G hV4 g₀) :
    ldiv x y =
      match x.snd, y.snd with
      | false, false => ⟨x.fst⁻¹ * y.fst, false⟩
      | false, true => ⟨y.fst * x.fst⁻¹, true⟩
      | true, false => ⟨centralFlip hV4 (g₀⁻¹ * y.fst * x.fst⁻¹), true⟩
      | true, true => ⟨centralFlip hV4 (x.fst⁻¹ * y.fst), false⟩ := by rfl

/-- Definitional expansion of `CheinLoop.rdiv`. -/
theorem rdiv_def (x y : CheinLoop G hV4 g₀) :
    rdiv x y =
      match x.snd, y.snd with
      | false, false => ⟨x.fst * y.fst⁻¹, false⟩
      | false, true => ⟨(centralFlip hV4 y.fst)⁻¹ * g₀⁻¹ * x.fst, true⟩
      | true, false => ⟨x.fst * (centralFlip hV4 y.fst)⁻¹, true⟩
      | true, true => ⟨y.fst⁻¹ * x.fst, false⟩ := by rfl

/-- Loop structure on `CheinLoop G hV4 g₀` for arbitrary `g₀ : G`. -/
noncomputable instance instLoop : Loop (CheinLoop G hV4 g₀) where
  ldiv := ldiv
  rdiv := rdiv
  one_mul x := by rcases x with ⟨g, (_ | _)⟩ <;> simp
  mul_one x := by rcases x with ⟨g, (_ | _)⟩ <;> simp
  mul_ldiv_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [ldiv_def, mul_assoc]
  ldiv_mul_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [ldiv_def, mul_assoc]
  rdiv_mul_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [rdiv_def, mul_assoc]
  mul_rdiv_cancel x y := by
    rcases x with ⟨g, (_ | _)⟩ <;> rcases y with ⟨h, (_ | _)⟩ <;> simp [rdiv_def, mul_assoc]

@[simp]
private theorem loop_ldiv_eq (x y : CheinLoop G hV4 g₀) : Quasigroup.ldiv x y = ldiv x y := by rfl

end LoopStructure

/-! ### RA-Loop Property, Nuclei, Center, and Index of `CheinLoop G hV4 g₀` -/

section RALoopAndNuclei

variable {G : Type u} [Group G] {hV4 : IsKleinFourCentralQuotient G} {g₀ : G}

private noncomputable def assocFactor (u v w : CheinLoop G hV4 g₀) : G :=
  (if w.snd then ⁅u.fst, v.fst⁆ else 1) *
    (if v.snd then ⁅u.fst, w.fst⁆ else 1) *
    (if u.snd then ⁅v.fst, w.fst⁆ else 1)

private theorem assocFactor_mem_center (u v w : CheinLoop G hV4 g₀) :
    assocFactor u v w ∈ Subgroup.center G := by
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_ <;>
    (split_ifs; exact hV4.commutatorElement_mem_center _ _; exact Subgroup.one_mem _)

private theorem assocFactor_mem_pair (u v w : CheinLoop G hV4 g₀) :
    assocFactor u v w = 1 ∨ assocFactor u v w = centralCommutator hV4 := by
  have hmul : ∀ x y : G, (x = 1 ∨ x = centralCommutator hV4) →
      (y = 1 ∨ y = centralCommutator hV4) → (x * y = 1 ∨ x * y = centralCommutator hV4) := by
    rintro x y (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (centralCommutator_mul_self hV4)
  refine hmul _ _ (hmul _ _ ?_ ?_) ?_ <;>
    (split_ifs; exact commutatorElement_mem_pair hV4 _ _; exact Or.inl rfl)

private theorem assocFactor_perm (u v w : CheinLoop G hV4 g₀) :
    assocFactor u w v = assocFactor u v w ∧ assocFactor v u w = assocFactor u v w ∧
    assocFactor v w u = assocFactor u v w ∧ assocFactor w u v = assocFactor u v w ∧
    assocFactor w v u = assocFactor u v w := by
  let c : Bool → G → G → Subgroup.center G := fun b x y ↦
    if b then ⟨⁅x, y⁆, hV4.commutatorElement_mem_center x y⟩ else 1
  have hc_val : ∀ b x y, (c b x y : G) = if b then ⁅x, y⁆ else 1 := fun b _ _ ↦ by
    cases b <;> rfl
  have hval : ∀ p q r : CheinLoop G hV4 g₀,
      (⟨assocFactor p q r, assocFactor_mem_center p q r⟩ : Subgroup.center G) =
        c r.snd p.fst q.fst * c q.snd p.fst r.fst * c p.snd q.fst r.fst := fun p q r ↦ by
    ext; simp only [assocFactor, Subgroup.coe_mul, hc_val]
  have hcsym : ∀ b x y, c b x y = c b y x := fun b x y ↦ by
    ext; cases b <;> simp [c, hV4.commutatorElement_comm]
  have hp : ∀ p q r : CheinLoop G hV4 g₀,
      c r.snd p.fst q.fst * c q.snd p.fst r.fst * c p.snd q.fst r.fst =
        c w.snd u.fst v.fst * c v.snd u.fst w.fst * c u.snd v.fst w.fst →
      assocFactor p q r = assocFactor u v w := fun p q r h ↦
    congrArg Subtype.val ((hval p q r).trans (h.trans (hval u v w).symm))
  refine ⟨hp _ _ _ ?_, hp _ _ _ ?_, hp _ _ _ ?_, hp _ _ _ ?_, hp _ _ _ ?_⟩
  · rw [hcsym u.snd w.fst v.fst]; ac_rfl
  · rw [hcsym w.snd v.fst u.fst]; ac_rfl
  · rw [hcsym w.snd v.fst u.fst, hcsym v.snd w.fst u.fst]; ac_rfl
  · rw [hcsym v.snd w.fst u.fst, hcsym u.snd w.fst v.fst]; ac_rfl
  · rw [hcsym u.snd w.fst v.fst, hcsym v.snd w.fst u.fst, hcsym w.snd v.fst u.fst]; ac_rfl

private theorem mul_central_false (d : G) (hd : d ∈ Subgroup.center G)
    (x : CheinLoop G hV4 g₀) :
    (⟨d, false⟩ : CheinLoop G hV4 g₀) * x = ⟨d * x.fst, x.snd⟩ := by
  rcases x with ⟨a, (_ | _)⟩ <;> simp [Subgroup.mem_center_iff.mp hd]

private theorem mul_assoc_eq_assocFactor (hg₀ : g₀ ∈ Subgroup.center G)
    (u v w : CheinLoop G hV4 g₀) :
    (u * v) * w = ⟨assocFactor u v w, false⟩ * (u * (v * w)) := by
  let cf (x : G) : Subgroup.center G := ⟨centralFactor hV4 x, centralFactor_mem_center hV4 x⟩
  let com (x y : G) : Subgroup.center G := ⟨⁅x, y⁆, hV4.commutatorElement_mem_center x y⟩
  let zg₀ : Subgroup.center G := ⟨g₀, hg₀⟩
  have hcf_sq : ∀ x : G, cf x * cf x = 1 := fun x ↦ Subtype.ext (centralFactor_mul_self hV4 x)
  have hcom_sq : ∀ x y : G, com x y * com x y = 1 := fun x y ↦
    Subtype.ext (hV4.commutatorElement_mul_self x y)
  have hcom_symm : ∀ x y : G, com x y = com y x := fun x y ↦
    Subtype.ext (hV4.commutatorElement_comm x y)
  have hZ_coe : ∀ z₁ z₂ : Subgroup.center G, ∀ t : G, z₁ = z₂ → (z₁ : G) * t = (z₂ : G) * t :=
    fun _ _ _ h ↦ h ▸ rfl
  have hgcf_cen : ∀ x : G, g₀ * centralFactor hV4 x ∈ Subgroup.center G := fun x ↦
    Subgroup.mul_mem _ hg₀ (centralFactor_mem_center hV4 x)
  have hmul_cf : ∀ x y : G, y * (x * centralFactor hV4 x) = centralFactor hV4 x * (y * x) :=
    fun x y ↦ by
      rw [mul_center_comm (centralFactor_mem_center hV4 x) x,
        mul_center_assoc (centralFactor_mem_center hV4 x) y x]
  have hgcf_mul : ∀ x y : G,
      g₀ * (x * centralFactor hV4 x) * y = (g₀ * centralFactor hV4 x) * (x * y) :=
    fun x y ↦ by
      rw [mul_center_comm (centralFactor_mem_center hV4 x) x, ← mul_assoc g₀ (centralFactor hV4 x),
        mul_assoc (g₀ * centralFactor hV4 x) x y]
  have hswap : ∀ x y : G, y * x = ⁅x, y⁆ * (x * y) := fun x y ↦ by
    rw [commutatorElement_mul_swap y x, hV4.commutatorElement_comm y x]
  have hz_cf : ∀ x y : G, centralFactor hV4 x * centralFactor hV4 y * ⁅x, y⁆ ∈ Subgroup.center G :=
    fun x y ↦ Subgroup.mul_mem _ (Subgroup.mul_mem _ (centralFactor_mem_center hV4 x)
      (centralFactor_mem_center hV4 y)) (hV4.commutatorElement_mem_center x y)
  rcases u with ⟨a, xu⟩; rcases v with ⟨b, xv⟩; rcases w with ⟨c, xw⟩
  have hcfb := centralFactor_mem_center hV4 b; have hcfc := centralFactor_mem_center hV4 c
  have hcab := hV4.commutatorElement_mem_center a b
  have hcac := hV4.commutatorElement_mem_center a c
  have h_cba : c * (b * a) = (⁅a, b⁆ * ⁅a, c⁆) * (a * c * b) := by
    rw [hswap a b, mul_center_assoc hcab c (a * b), ← mul_assoc c a b, hswap a c,
      mul_assoc ⁅a, c⁆ (a * c) b, ← mul_assoc ⁅a, b⁆]
  rw [mul_central_false _ (assocFactor_mem_center _ _ _)]
  cases xu <;> cases xv <;> cases xw <;>
    simp only [mul_false_false, mul_false_true, mul_true_false, mul_true_true,
      assocFactor, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one,
      centralFlip, centralFactor_mul, centralFactor_mul_center_left hV4 hg₀,
      centralFactor_mul_center_right hV4 _ (centralFactor_mem_center hV4 _),
      hV4.commutatorElement_mul_center_right (centralFactor_mem_center hV4 _)]
  · simp only [mul_assoc]
  · congr 1; rw [commutatorElement_mul_swap a b, mul_center_assoc hcab, mul_assoc c b a]
  · congr 1
    rw [hmul_cf c (b * a), hmul_cf c b, mul_assoc (centralFactor hV4 c) (b * c) a,
      mul_center_assoc hcfc ⁅a, c⁆ (b * c * a), mul_assoc b a c,
      commutatorElement_mul_swap a c, mul_center_assoc hcac b (c * a), ← mul_assoc b c a,
      ← mul_assoc (centralFactor hV4 c)]
  · congr 1
    rw [hgcf_mul c (b * a), h_cba,
      mul_center_assoc (Subgroup.mul_mem _ hcab hcac) (g₀ * centralFactor hV4 c) (a * c * b),
      hgcf_mul c b, mul_center_assoc (hgcf_cen c) a (c * b), ← mul_assoc a c b]
  · congr 1
    rw [hmul_cf b a, hmul_cf c (centralFactor hV4 b * (a * b)),
      mul_assoc (centralFactor hV4 b) (a * b) c,
      ← mul_assoc (centralFactor hV4 c) (centralFactor hV4 b),
      mul_center_comm hcfb (centralFactor hV4 c), mul_center_comm (hz_cf b c) (b * c),
      mul_center_assoc (hz_cf b c) a (b * c), ← mul_assoc a b c, ← mul_assoc ⁅b, c⁆]
    exact hZ_coe (cf b * cf c) (com b c * (cf b * cf c * com b c)) (a * b * c)
      (by have h : cf b * cf c * (com b c * com b c) = com b c * (cf b * cf c * com b c) := by
            ac_rfl
          rwa [hcom_sq b c, mul_one] at h)
  · congr 1
    rw [hmul_cf b a, hgcf_mul c (centralFactor hV4 b * (a * b)), mul_center_assoc hcfb c (a * b),
      mul_center_assoc hcfb (g₀ * centralFactor hV4 c) _, ← mul_assoc (centralFactor hV4 b),
      ← mul_center_comm hcfb (g₀ * centralFactor hV4 c), commutatorElement_mul_swap a b,
      mul_center_assoc hcab c (b * a), ← mul_assoc c b a, ← mul_assoc,
      mul_center_comm (hz_cf c b) (c * b), ← mul_assoc g₀ _ (c * b),
      mul_assoc (g₀ * _) (c * b) a, ← mul_assoc (⁅a, b⁆ * ⁅b, c⁆)]
    exact hZ_coe (zg₀ * cf c * cf b * com a b)
      (com a b * com b c * (zg₀ * (cf c * cf b * com c b))) (c * b * a)
      (by have h : zg₀ * cf c * cf b * com a b * (com b c * com b c) =
              com a b * com b c * (zg₀ * (cf c * cf b * com c b)) := by
            rw [hcom_symm c b]; ac_rfl
          rwa [hcom_sq b c, mul_one] at h)
  · congr 1
    rw [hgcf_mul b a, mul_assoc (g₀ * centralFactor hV4 b) (b * a) c, mul_assoc b a c,
      commutatorElement_mul_swap a c, mul_center_assoc hcac b (c * a), ← mul_assoc b c a,
      ← mul_assoc, hmul_cf c b, mul_assoc (centralFactor hV4 c) (b * c) _,
      mul_center_comm (hz_cf b c) (b * c), ← mul_assoc (centralFactor hV4 c) _ (b * c),
      ← mul_assoc g₀ _ (b * c), ← mul_assoc g₀ (centralFactor hV4 c),
      mul_assoc (g₀ * centralFactor hV4 c * _) (b * c) a, ← mul_assoc (⁅a, c⁆ * ⁅b, c⁆)]
    exact hZ_coe (zg₀ * cf b * com a c)
      (com a c * com b c * (zg₀ * cf c * (cf b * cf c * com b c))) (b * c * a)
      (by have h : zg₀ * cf b * com a c * ((cf c * cf c) * (com b c * com b c)) =
              com a c * com b c * (zg₀ * cf c * (cf b * cf c * com b c)) := by ac_rfl
          rwa [hcf_sq c, hcom_sq b c, mul_one, mul_one] at h)
  · congr 1
    have hcom_gc : ⁅g₀ * (c * centralFactor hV4 c), b⁆ = ⁅c, b⁆ := by
      rw [mul_center_comm hcfc c, ← mul_assoc g₀ (centralFactor hV4 c) c,
        ← mul_center_comm (hgcf_cen c) c, hV4.commutatorElement_mul_center_left (hgcf_cen c)]
    rw [hcom_gc, hgcf_mul b a, mul_center_assoc (hgcf_cen b) c (b * a), h_cba,
      mul_center_assoc (Subgroup.mul_mem _ hcab hcac) (g₀ * centralFactor hV4 b) (a * c * b),
      ← mul_assoc, hgcf_mul c b, mul_assoc (g₀ * centralFactor hV4 c) (c * b) _,
      mul_center_comm (hz_cf c b) (c * b), ← mul_assoc (g₀ * centralFactor hV4 c),
      mul_center_assoc (Subgroup.mul_mem _ (hgcf_cen c) (hz_cf c b)) a (c * b), ← mul_assoc a c b,
      ← mul_assoc (⁅a, b⁆ * ⁅a, c⁆ * ⁅b, c⁆)]
    exact hZ_coe (com a b * com a c * (zg₀ * cf b))
      (com a b * com a c * com b c * (zg₀ * cf c * (cf c * cf b * com c b))) (a * c * b)
      (by have h : com a b * com a c * (zg₀ * cf b) * ((cf c * cf c) * (com b c * com b c)) =
              com a b * com a c * com b c * (zg₀ * cf c * (cf c * cf b * com c b)) := by
            rw [hcom_symm c b]; ac_rfl
          rwa [hcf_sq c, hcom_sq b c, mul_one, mul_one] at h)

private noncomputable def commFactor (v w : CheinLoop G hV4 g₀) : G :=
  match v.snd, w.snd with
  | false, false => ⁅v.fst, w.fst⁆
  | false, true => centralFactor hV4 v.fst
  | true, false => centralFactor hV4 w.fst
  | true, true => centralFactor hV4 (v.fst * w.fst)

private theorem commFactor_mem_center (v w : CheinLoop G hV4 g₀) :
    commFactor v w ∈ Subgroup.center G := by
  rcases v with ⟨b, (_ | _)⟩ <;> rcases w with ⟨c, (_ | _)⟩
  · exact hV4.commutatorElement_mem_center b c
  · exact centralFactor_mem_center hV4 b
  · exact centralFactor_mem_center hV4 c
  · exact centralFactor_mem_center hV4 (b * c)

private theorem commFactor_mem_pair (v w : CheinLoop G hV4 g₀) :
    commFactor v w = 1 ∨ commFactor v w = centralCommutator hV4 := by
  have hcf : ∀ x : G, centralFactor hV4 x = 1 ∨ centralFactor hV4 x = centralCommutator hV4 :=
    fun x ↦ by
      by_cases hx : x ∈ Subgroup.center G
      · exact Or.inl (centralFactor_of_mem hV4 hx)
      · exact Or.inr (centralFactor_of_not_mem hV4 hx)
  rcases v with ⟨b, (_ | _)⟩ <;> rcases w with ⟨c, (_ | _)⟩
  · exact commutatorElement_mem_pair hV4 b c
  · exact hcf b
  · exact hcf c
  · exact hcf (b * c)

private theorem mul_comm_eq_commFactor (hg₀ : g₀ ∈ Subgroup.center G)
    (v w : CheinLoop G hV4 g₀) :
    w * v = ⟨commFactor v w, false⟩ * (v * w) := by
  let cf (x : G) : Subgroup.center G := ⟨centralFactor hV4 x, centralFactor_mem_center hV4 x⟩
  let com (x y : G) : Subgroup.center G := ⟨⁅x, y⁆, hV4.commutatorElement_mem_center x y⟩
  let zg₀ : Subgroup.center G := ⟨g₀, hg₀⟩
  have hcf_sq : ∀ x : G, cf x * cf x = 1 := fun x ↦ Subtype.ext (centralFactor_mul_self hV4 x)
  have hZ_coe : ∀ z₁ z₂ : Subgroup.center G, ∀ t : G, z₁ = z₂ → (z₁ : G) * t = (z₂ : G) * t :=
    fun _ _ _ h ↦ h ▸ rfl
  have hgcf : ∀ x : G, g₀ * (x * centralFactor hV4 x) = (g₀ * centralFactor hV4 x) * x := fun x ↦ by
    rw [mul_center_comm (centralFactor_mem_center hV4 x) x, ← mul_assoc]
  rcases v with ⟨b, xv⟩; rcases w with ⟨c, xw⟩
  rw [mul_central_false _ (commFactor_mem_center _ _)]
  cases xv <;> cases xw <;>
    simp only [mul_false_false, mul_false_true, mul_true_false, mul_true_true,
      commFactor, centralFlip]
  · congr 1; rw [commutatorElement_mul_swap c b, hV4.commutatorElement_comm c b]
  · congr 1
    rw [mul_center_comm (centralFactor_mem_center hV4 b) b,
      mul_center_assoc (centralFactor_mem_center hV4 b) c b]
  · congr 1
    rw [mul_center_comm (centralFactor_mem_center hV4 c) c,
      mul_center_assoc (centralFactor_mem_center hV4 c) b c, ← mul_assoc,
      centralFactor_mul_self, one_mul]
  · congr 1
    rw [hgcf b, mul_assoc (g₀ * centralFactor hV4 b) b c, centralFactor_mul,
      commutatorElement_mul_swap b c, ← mul_assoc (g₀ * centralFactor hV4 b) ⁅b, c⁆ (c * b),
      hgcf c, mul_assoc (g₀ * centralFactor hV4 c) c b,
      ← mul_assoc (centralFactor hV4 b * centralFactor hV4 c * ⁅b, c⁆) _ (c * b)]
    exact hZ_coe (zg₀ * cf b * com b c) (cf b * cf c * com b c * (zg₀ * cf c)) (c * b)
      (by have h : zg₀ * cf b * com b c * (cf c * cf c) =
              cf b * cf c * com b c * (zg₀ * cf c) := by ac_rfl
          rwa [hcf_sq c, mul_one] at h)

private theorem assocFactor_eq_centralCommutator_imp (u v w : CheinLoop G hV4 g₀)
    (h : assocFactor u v w = centralCommutator hV4) :
    commFactor v w = centralCommutator hV4 := by
  have hcf_mem : ∀ x : G, centralFactor hV4 x = 1 → x ∈ Subgroup.center G := fun x hx ↦ by
    by_contra hx'; rw [centralFactor_of_not_mem hV4 hx'] at hx
    exact centralCommutator_ne_one hV4 hx
  rcases commFactor_mem_pair v w with h1 | h2
  · exfalso; apply centralCommutator_ne_one hV4; rw [← h]
    rcases u with ⟨a, xu⟩; rcases v with ⟨b, xv⟩; rcases w with ⟨c, xw⟩
    cases xv <;> cases xw <;> simp only [commFactor] at h1
    · cases xu <;> simp [assocFactor, h1]
    · have hb := hcf_mem b h1
      cases xu <;> simp [assocFactor, (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inl hb)),
        (commutatorElement_eq_one_iff hV4).mpr (Or.inl hb)]
    · have hc := hcf_mem c h1
      cases xu <;> simp [assocFactor, (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inl hc))]
    · have hbc := hcf_mem (b * c) h1
      have hmk : (b : G ⧸ Subgroup.center G) = (c : G ⧸ Subgroup.center G) := by
        have _ := hV4.isKleinFour
        have hmul : (b : G ⧸ Subgroup.center G) * (c : G ⧸ Subgroup.center G) = 1 := by
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]; exact hbc
        have hinv := eq_inv_of_mul_eq_one_left hmul
        rwa [IsKleinFour.inv_eq_self] at hinv
      have habc : ⁅a, b⁆ * ⁅a, c⁆ = 1 := by
        rw [← hV4.commutatorElement_mul_right]
        exact (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inl hbc))
      cases xu <;> simp [assocFactor, (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inr hmk)),
        habc]
  · exact h2

private theorem associates_iff_assocFactor_eq_one (hg₀ : g₀ ∈ Subgroup.center G)
    (u v w : CheinLoop G hV4 g₀) :
    Associates u v w ↔ assocFactor u v w = 1 := by
  rw [associates_iff, mul_assoc_eq_assocFactor hg₀ u v w,
    mul_central_false _ (assocFactor_mem_center _ _ _)]
  exact ⟨fun h ↦ mul_eq_right.mp (congrArg CheinLoop.fst h), fun h ↦ by rw [h, one_mul]⟩

/-- When `g₀ ∈ Subgroup.center G`, `CheinLoop G hV4 g₀` is a ring-alternative (RA) loop. -/
theorem isRALoop (hg₀ : g₀ ∈ Subgroup.center G) : IsRALoop (CheinLoop G hV4 g₀) := by
  rw [isRALoop_iff_cheinGoodaire]
  refine ⟨fun u v w h ↦ ?_, fun u v w h ↦ ?_⟩
  · rw [associates_iff_assocFactor_eq_one hg₀] at h
    have hp := assocFactor_perm u v w
    simp only [associates_iff_assocFactor_eq_one hg₀, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hp.2.2.2.2, h, and_self]
  · rw [associates_iff_assocFactor_eq_one hg₀] at h
    have hδ : assocFactor u v w = centralCommutator hV4 :=
      (assocFactor_mem_pair u v w).resolve_left h
    have hγvw := assocFactor_eq_centralCommutator_imp u v w hδ
    have hδvuw : assocFactor v u w = centralCommutator hV4 := (assocFactor_perm u v w).2.1.trans hδ
    have hγuv := assocFactor_eq_centralCommutator_imp w u v
      ((assocFactor_perm u v w).2.2.2.1.trans hδ)
    have hs_cen := centralCommutator_mem_center hV4
    have mul_s_left : ∀ x y : CheinLoop G hV4 g₀,
        x * (⟨centralCommutator hV4, false⟩ * y) = ⟨centralCommutator hV4, false⟩ * (x * y) := by
      intro x y; rw [mul_central_false _ hs_cen, mul_central_false _ hs_cen]
      rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩
      · simp only [mul_false_false, mul_center_assoc hs_cen a b]
      · simp only [mul_false_true, mul_assoc]
      · simp only [mul_true_false, centralFlip_center_mul hV4 hs_cen b,
          mul_center_assoc hs_cen a (centralFlip hV4 b)]
      · simp only [mul_true_true, centralFlip_center_mul hV4 hs_cen b,
          mul_center_assoc hs_cen g₀ (centralFlip hV4 b), mul_assoc]
    have hmul_s_right : ∀ x y : CheinLoop G hV4 g₀,
        (⟨centralCommutator hV4, false⟩ * x) * y = ⟨centralCommutator hV4, false⟩ * (x * y) := by
      intro x y; rw [mul_central_false _ hs_cen, mul_central_false _ hs_cen]
      rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩ <;>
        simp only [mul_false_false, mul_false_true, mul_true_false, mul_true_true,
          mul_center_assoc hs_cen, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [mul_comm_eq_commFactor hg₀ v w, hγvw, mul_s_left u (v * w),
        mul_assoc_eq_assocFactor hg₀ u v w, hδ]
    · have hvu : v * u = ⟨centralCommutator hV4, false⟩ * (u * v) := by
        rw [mul_comm_eq_commFactor hg₀ u v, hγuv]
      exact Quasigroup.mul_left_cancel (x := ⟨centralCommutator hV4, false⟩) (by
        rw [← hmul_s_right (u * v) w, ← hvu, mul_assoc_eq_assocFactor hg₀ v u w, hδvuw])

/-- Every Chein loop `CheinLoop G hV4 g₀` is nonassociative. -/
theorem not_mul_assoc :
    ¬ ∀ u v w : CheinLoop G hV4 g₀, (u * v) * w = u * (v * w) := by
  intro hassoc
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
  have h1 := congrArg CheinLoop.fst (hassoc ⟨a, false⟩ ⟨b, false⟩ ⟨1, true⟩)
  simp only [mul_false_false, mul_false_true, one_mul] at h1
  exact centralCommutator_ne_one hV4 (hab.symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr h1))

private theorem snd_eq_false_of_right_assoc (hg₀ : g₀ ∈ Subgroup.center G)
    {w : CheinLoop G hV4 g₀}
    (hw : ∀ a b : G, Associates (⟨a, false⟩ : CheinLoop G hV4 g₀) ⟨b, false⟩ w) :
    w.snd = false := by
  obtain ⟨a, b, hab⟩ := exists_commutatorElement_eq_centralCommutator hV4
  have h1 := (associates_iff_assocFactor_eq_one hg₀ _ _ _).mp (hw a b)
  by_contra hwt
  simp only [assocFactor, Bool.eq_true_of_not_eq_false hwt, ↓reduceIte, Bool.false_eq_true,
    mul_one, hab] at h1
  exact centralCommutator_ne_one hV4 h1

/-- Characterization of membership in `center (CheinLoop G hV4 g₀)` when
`g₀ ∈ Subgroup.center G`. -/
theorem mem_center_iff (hg₀ : g₀ ∈ Subgroup.center G) (x : CheinLoop G hV4 g₀) :
    x ∈ center (CheinLoop G hV4 g₀) ↔ x.snd = false ∧ x.fst ∈ Subgroup.center G := by
  constructor
  · intro hx
    have hx_snd := snd_eq_false_of_right_assoc hg₀ fun a b ↦
      (associates_iff _ _ _).mpr ((Loop.mem_nucleus_iff.mp hx.1).2.2 ⟨a, false⟩ ⟨b, false⟩)
    refine ⟨hx_snd, Subgroup.mem_center_iff.mpr fun c ↦ ?_⟩
    have hfst := congrArg CheinLoop.fst (hx.2 ⟨c, false⟩)
    rcases x with ⟨x1, x2⟩; cases hx_snd; simpa only [mul_false_false] using hfst.symm
  · rintro ⟨hxs, hxf⟩
    rcases x with ⟨c, x2⟩; cases hxs
    refine ⟨Loop.mem_nucleus_iff.mpr ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩, fun u ↦ by
        rcases u with ⟨a, (_ | _)⟩ <;>
          simp [Subgroup.mem_center_iff.mp hxf a, centralFlip_of_mem_center hV4 hxf]⟩ <;>
      · rw [← associates_iff, associates_iff_assocFactor_eq_one hg₀]
        simp [assocFactor, fun a ↦ (commutatorElement_eq_one_iff hV4).mpr (Or.inl hxf),
          fun a ↦ (commutatorElement_eq_one_iff hV4).mpr (Or.inr (Or.inl hxf))]

/-- The center of `CheinLoop G hV4 g₀` is `Z(G) × {false}` when `g₀ ∈ Subgroup.center G`. -/
theorem center_eq (hg₀ : g₀ ∈ Subgroup.center G) :
    center (CheinLoop G hV4 g₀) =
      {x : CheinLoop G hV4 g₀ | x.snd = false ∧ x.fst ∈ Subgroup.center G} :=
  Set.ext (mem_center_iff hg₀)

/-- In `CheinLoop G hV4 g₀` (`g₀ ∈ Z(G)`), the right nucleus coincides with the center. -/
theorem rightNucleus_eq_center (hg₀ : g₀ ∈ Subgroup.center G) :
    rightNucleus (CheinLoop G hV4 g₀) = center (CheinLoop G hV4 g₀) := by
  apply le_antisymm
  · intro w hw
    have hws := snd_eq_false_of_right_assoc hg₀ fun a b ↦
      (associates_iff _ _ _).mpr (hw ⟨a, false⟩ ⟨b, false⟩)
    have hwf : w.fst ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun c ↦ by
      have h2 : assocFactor (⟨c, false⟩ : CheinLoop G hV4 g₀) ⟨1, true⟩ w = 1 := by
        rw [← associates_iff_assocFactor_eq_one hg₀, associates_iff]
        exact hw ⟨c, false⟩ ⟨1, true⟩
      simp only [assocFactor, hws, Bool.false_eq_true, ↓reduceIte, one_mul, mul_one] at h2
      exact commutatorElement_eq_one_iff_mul_comm.mp h2
    exact (mem_center_iff hg₀ w).mpr ⟨hws, hwf⟩
  · intro z hz; exact (Loop.mem_nucleus_iff.mp hz.1).2.2

/-- In `CheinLoop G hV4 g₀` (`g₀ ∈ Z(G)`), the nucleus coincides with the center. -/
theorem nucleus_eq_center (hg₀ : g₀ ∈ Subgroup.center G) :
    nucleus (CheinLoop G hV4 g₀) = center (CheinLoop G hV4 g₀) := by
  rw [← (isRALoop hg₀).isMoufang.rightNucleus_eq_nucleus]; exact rightNucleus_eq_center hg₀

/-- In `CheinLoop G hV4 g₀` (`g₀ ∈ Z(G)`), the left nucleus coincides with the center. -/
theorem leftNucleus_eq_center (hg₀ : g₀ ∈ Subgroup.center G) :
    leftNucleus (CheinLoop G hV4 g₀) = center (CheinLoop G hV4 g₀) :=
  (isRALoop hg₀).isMoufang.leftNucleus_eq_nucleus.trans (nucleus_eq_center hg₀)

/-- In `CheinLoop G hV4 g₀` (`g₀ ∈ Z(G)`), the middle nucleus coincides with the center. -/
theorem midNucleus_eq_center (hg₀ : g₀ ∈ Subgroup.center G) :
    midNucleus (CheinLoop G hV4 g₀) = center (CheinLoop G hV4 g₀) :=
  (isRALoop hg₀).isMoufang.midNucleus_eq_nucleus.trans (nucleus_eq_center hg₀)

/-- Every square in `CheinLoop G hV4 g₀` (`g₀ ∈ Z(G)`) lies in the center. -/
theorem sq_mem_center (hg₀ : g₀ ∈ Subgroup.center G) (x : CheinLoop G hV4 g₀) :
    x * x ∈ center (CheinLoop G hV4 g₀) := by
  rw [mem_center_iff hg₀]
  rcases x with ⟨g, (_ | _)⟩
  · exact ⟨rfl, hV4.mul_self_mem_center g⟩
  · refine ⟨rfl, ?_⟩
    simp only [mul_true_true, centralFlip]
    have hmul : g * centralFactor hV4 g * g = g * g * centralFactor hV4 g := by
      rw [mul_assoc, ← Subgroup.mem_center_iff.mp (centralFactor_mem_center hV4 g) g, ← mul_assoc]
    rw [mul_assoc, hmul]
    exact Subgroup.mul_mem _ hg₀
      (Subgroup.mul_mem _ (hV4.mul_self_mem_center g) (centralFactor_mem_center hV4 g))

/-- The quotient `CheinLoop G hV4 g₀ / Z(CheinLoop G hV4 g₀)` has cardinality `8`. -/
theorem card_quotient_center_eq_eight (hg₀ : g₀ ∈ Subgroup.center G) :
    Nat.card (Loop.Quotient (center (CheinLoop G hV4 g₀)) isNormalSubloop_center) = 8 := by
  have hmk_iff : ∀ x y : CheinLoop G hV4 g₀,
      Loop.Quotient.mk' (isNormalSubloop_center (L := CheinLoop G hV4 g₀)) x =
        Loop.Quotient.mk' isNormalSubloop_center y ↔
      (x.fst : G ⧸ Subgroup.center G) = (y.fst : G ⧸ Subgroup.center G) ∧ x.snd = y.snd := by
    intro x y; rw [Loop.Quotient.mk'_eq_mk'_iff, mem_center_iff hg₀, loop_ldiv_eq]
    rcases x with ⟨a, (_ | _)⟩ <;> rcases y with ⟨b, (_ | _)⟩ <;> simp [ldiv_def, QuotientGroup.eq]
  let f : CheinLoop G hV4 g₀ → (G ⧸ Subgroup.center G) × Bool :=
    fun x ↦ ((x.fst : G ⧸ Subgroup.center G), x.snd)
  let e : Loop.Quotient (center (CheinLoop G hV4 g₀)) isNormalSubloop_center ≃
      (G ⧸ Subgroup.center G) × Bool :=
    { toFun := _root_.Quotient.lift f fun x y hxy ↦ by
        obtain ⟨h1, h2⟩ := (hmk_iff x y).mp ((Loop.Quotient.mk'_eq_mk'_iff _).mpr hxy)
        exact Prod.ext h1 h2
      invFun := fun p ↦ Loop.Quotient.mk' isNormalSubloop_center ⟨Quotient.out p.1, p.2⟩
      left_inv := Loop.Quotient.ind _ fun x ↦ (hmk_iff _ _).mpr ⟨Quotient.out_eq _, rfl⟩
      right_inv := fun ⟨q, b⟩ ↦ Prod.ext (Quotient.out_eq q) rfl }
  have _ := hV4.isKleinFour
  rw [Nat.card_congr e, Nat.card_prod, IsKleinFour.card_four,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- `Fintype.card` version of `CheinLoop.card_quotient_center_eq_eight`. -/
theorem fintype_card_quotient_center_eq_eight (hg₀ : g₀ ∈ Subgroup.center G)
    [Fintype (Loop.Quotient (center (CheinLoop G hV4 g₀)) isNormalSubloop_center)] :
    Fintype.card (Loop.Quotient (center (CheinLoop G hV4 g₀)) isNormalSubloop_center) = 8 := by
  rw [← Nat.card_eq_fintype_card]; exact card_quotient_center_eq_eight hg₀

end RALoopAndNuclei

end CheinLoop

/-! ### Concrete Dihedral Chein Loop Witness -/

section Witnesses

/-- The dihedral group `DihedralGroup 4` of order `8` has Klein-four central quotient
`D₄ / Z(D₄) ≅ (ℤ/2ℤ)²`. -/
theorem dihedralFour_isKleinFourCentralQuotient :
    IsKleinFourCentralQuotient (DihedralGroup 4) :=
  ⟨DihedralGroup.quotientCenterFourMulEquiv⟩

namespace CheinLoop

/-- The `16`-element Chein loop
`CheinLoop (DihedralGroup 4) dihedralFour_isKleinFourCentralQuotient 1` is a ring-alternative
loop. -/
theorem dihedralFour_isRALoop :
    IsRALoop (CheinLoop (DihedralGroup 4) dihedralFour_isKleinFourCentralQuotient 1) :=
  isRALoop (Subgroup.one_mem _)

/-- The `16`-element Chein loop
`CheinLoop (DihedralGroup 4) dihedralFour_isKleinFourCentralQuotient 1` is nonassociative. -/
theorem not_mul_assoc_dihedralFour :
    ¬ ∀ u v w : CheinLoop (DihedralGroup 4) dihedralFour_isKleinFourCentralQuotient 1,
      (u * v) * w = u * (v * w) :=
  not_mul_assoc

end CheinLoop

end Witnesses

end Loop
