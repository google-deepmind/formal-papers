module

public import PaperLib.GroupTheory.Reidemeister.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.GroupTheory.FixedSubgroup.Orbit
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Reidemeister Spectra and Burnside's Counting Formula

For a group $G$, the *Reidemeister spectrum* $\mathrm{Spec}_R(G) = \{R(\varphi) \mid \varphi \in
\mathrm{Aut}(G)\} \subseteq \mathbb{N}_0 \cup \{\infty\}$ collects the Reidemeister numbers of all
automorphisms of $G$. Building on `PaperLib.GroupTheory.Reidemeister.Basic`, this module
establishes:

1. **Identity and finite-group Reidemeister numbers**: identification of $R(\mathrm{id}_G)$ with
   the cardinality of `ConjClasses G` (and with $|G|$ when $G$ is abelian), natural-number
   cardinality formula for finite groups, and the infinite witness $R(\mathrm{id}_{\mathbb{Z}}) =
   \infty$.
2. **Burnside's formula for Reidemeister numbers of finite groups**: applying Burnside's lemma to
   the left twisted-conjugation action $g \circ x = g x F(g)^{-1}$ yields
   $|G| \cdot R(F) = \sum_{g \in G} |\{x \in G \mid g x F(g)^{-1} = x\}|
   = \sum_{g \in G} |\{x \in G \mid F(g) = x^{-1} g x\}|$, together with the exact division
   formula in `ℕ` and `ℕ∞`.
3. **Reidemeister spectrum API and Property $R_\infty$**: `Group.reidemeisterSpectrum`,
   isomorphism invariance `Group.reidemeisterSpectrum_congr`, membership of the number of ordinary
   conjugacy classes `Group.conjClasses_mem_reidemeisterSpectrum`, characterization
   `Group.hasPropertyRInfty_iff_reidemeisterSpectrum_eq_singleton`, and the concrete finite
   spectrum witness $\mathrm{Spec}_R(C_3) = \{1, 3\}$.

## Main declarations

* `MonoidHom.reidemeisterNumber_eq_natCard`, `MonoidHom.reidemeisterNumber_id`,
  `MonoidHom.reidemeisterNumber_id_commGroup`, `MonoidHom.reidemeisterNumber_id_multiplicative_int`
* `MonoidHom.natCard_twistedConjClasses_mul_card`,
  `MonoidHom.natCard_twistedConjClasses_mul_card_conj`,
  `MonoidHom.reidemeisterNumber_eq_sum_div`
* `Group.reidemeisterSpectrum`, `Group.reidemeisterSpectrum_def`,
  `Group.mem_reidemeisterSpectrum_iff`, `Group.reidemeisterSpectrum_congr`,
  `Group.conjClasses_mem_reidemeisterSpectrum`,
  `Group.hasPropertyRInfty_iff_reidemeisterSpectrum_eq_singleton`,
  `Group.reidemeisterSpectrum_multiplicative_zmod_three`

## References

* Marius Tărnăuceanu, *The Reidemeister spectrum of ZM-groups*, arXiv:2511.09982 (2025) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### 1. Private Twisted-Conjugation Action Wrapper -/

private structure TwistedConjCarrier {G : Type*} [Group G] (F : G →* G) where
  val : G

private def twistedConjCarrierEquiv {G : Type*} [Group G] (F : G →* G) :
    TwistedConjCarrier F ≃ G where
  toFun := TwistedConjCarrier.val
  invFun := TwistedConjCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private instance instMulActionTwistedConjCarrier {G : Type*} [Group G] (F : G →* G) :
    MulAction G (TwistedConjCarrier F) where
  smul g x := ⟨MonoidHom.twistedConj F g x.val⟩
  one_smul x := by
    cases x
    change TwistedConjCarrier.mk (MonoidHom.twistedConj F 1 _) = _
    rw [MonoidHom.twistedConj_one_left]
  mul_smul g h x := by
    cases x
    change TwistedConjCarrier.mk (MonoidHom.twistedConj F (g * h) _) =
      TwistedConjCarrier.mk (MonoidHom.twistedConj F g (MonoidHom.twistedConj F h _))
    rw [MonoidHom.twistedConj_mul]

private lemma twistedConjOrbitRel_iff {G : Type*} [Group G] (F : G →* G)
    (x y : TwistedConjCarrier F) :
    MulAction.orbitRel G (TwistedConjCarrier F) x y ↔
      MonoidHom.IsTwistedConj F x.val y.val := by
  constructor
  · rintro ⟨g, hg⟩
    have hval : MonoidHom.twistedConj F g y.val = x.val := congrArg TwistedConjCarrier.val hg
    exact (MonoidHom.isTwistedConj_iff F).mpr ⟨g, hval⟩ |>.symm
  · intro h
    obtain ⟨g, hg⟩ := (MonoidHom.isTwistedConj_iff F).mp h.symm
    exact ⟨g, by cases x; cases y; exact congrArg TwistedConjCarrier.mk hg⟩

private def twistedConjOrbitQuotientEquiv {G : Type*} [Group G] (F : G →* G) :
    Quotient (MulAction.orbitRel G (TwistedConjCarrier F)) ≃ MonoidHom.TwistedConjClasses F where
  toFun := Quotient.lift (fun x ↦ MonoidHom.TwistedConjClasses.mk F x.val) (fun x y h ↦
    (MonoidHom.TwistedConjClasses.mk_eq_mk_iff).mpr ((twistedConjOrbitRel_iff F x y).mp h))
  invFun := Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel G (TwistedConjCarrier F)) ⟨x⟩)
    (fun x y h ↦ Quotient.sound ((twistedConjOrbitRel_iff F ⟨x⟩ ⟨y⟩).mpr h))
  left_inv q := Quotient.inductionOn q fun x ↦ by cases x; rfl
  right_inv q := MonoidHom.TwistedConjClasses.induction_on q fun _ ↦ rfl

private def twistedConjFixedByEquiv {G : Type*} [Group G] (F : G →* G) (g : G) :
    MulAction.fixedBy (TwistedConjCarrier F) g ≃ {x : G // g * x * (F g)⁻¹ = x} where
  toFun x := ⟨x.val.val, by
    have hx : MonoidHom.twistedConj F g x.val.val = x.val.val :=
      congrArg TwistedConjCarrier.val x.property
    simpa [MonoidHom.twistedConj_def] using hx⟩
  invFun x := ⟨⟨x.val⟩, by
    change TwistedConjCarrier.mk (MonoidHom.twistedConj F g x.val) = ⟨x.val⟩
    exact congrArg TwistedConjCarrier.mk (by simpa [MonoidHom.twistedConj_def] using x.property)⟩
  left_inv x := by cases x with | mk v hv => cases v; rfl
  right_inv x := by cases x; rfl

private lemma twistedConj_fixed_iff_conj {G : Type*} [Group G] (F : G →* G) (g x : G) :
    g * x * (F g)⁻¹ = x ↔ F g = x⁻¹ * g * x := by
  constructor
  · intro h
    have h1 : g * x = x * F g := by
      have := congrArg (· * F g) h
      simpa [mul_assoc] using this
    have h2 : x⁻¹ * (g * x) = F g := by
      have := congrArg (x⁻¹ * ·) h1
      simpa [mul_assoc] using this
    simpa [mul_assoc] using h2.symm
  · intro h
    calc
      g * x * (F g)⁻¹ = g * x * (x⁻¹ * g * x)⁻¹ := by rw [h]
      _ = x := by group

/-! ### 2. Additional Reidemeister Number Identities and Burnside's Formula -/

namespace MonoidHom

section Basic

variable {G : Type*} [Group G]

/-- For a finite group, the Reidemeister number of `F : G →* G` equals the natural-number
cardinality of `MonoidHom.TwistedConjClasses F`. -/
theorem reidemeisterNumber_eq_natCard [Finite G] (F : G →* G) :
    reidemeisterNumber F = (Nat.card (MonoidHom.TwistedConjClasses F) : ℕ∞) := by
  have : Finite (MonoidHom.TwistedConjClasses F) :=
    Finite.of_surjective (MonoidHom.TwistedConjClasses.mk F)
      (MonoidHom.TwistedConjClasses.mk_surjective F)
  exact ENat.card_eq_coe_natCard _

end Basic

/-- The Reidemeister number of the identity endomorphism equals the cardinality of the set of
ordinary conjugacy classes of `G`. -/
@[simp]
theorem reidemeisterNumber_id (G : Type*) [Group G] :
    reidemeisterNumber (MonoidHom.id G) = ENat.card (ConjClasses G) := by
  rw [reidemeisterNumber_def]
  exact ENat.card_congr (MonoidHom.TwistedConjClasses.equivConjClasses G)

section Burnside

variable {G : Type*} [Group G]

/-- Burnside's formula for twisted conjugacy: for a finite group `G` and endomorphism
`F : G →* G`, the product `|TwistedConjClasses F| * |G|` equals the sum over `g ∈ G` of the
number of fixed points `x ∈ G` under the twisted conjugation action `g * x * (F g)⁻¹ = x`. -/
theorem natCard_twistedConjClasses_mul_card [Fintype G] (F : G →* G) :
    Nat.card (MonoidHom.TwistedConjClasses F) * Nat.card G =
      ∑ g : G, Nat.card {x : G // g * x * (F g)⁻¹ = x} := by
  classical
  have : Fintype (TwistedConjCarrier F) := Fintype.ofEquiv G (twistedConjCarrierEquiv F).symm
  have hburn :=
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (TwistedConjCarrier F)
  have hcard : Nat.card (MonoidHom.TwistedConjClasses F) * Nat.card G =
      Fintype.card (Quotient (MulAction.orbitRel G (TwistedConjCarrier F))) * Fintype.card G := by
    rw [Nat.card_congr (twistedConjOrbitQuotientEquiv F).symm, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  rw [hcard, ← hburn]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (twistedConjFixedByEquiv F g)]

/-- Burnside's formula in conjugation form: for a finite group `G` and endomorphism `F : G →* G`,
`|TwistedConjClasses F| * |G| = ∑ g : G, |{x : G // F g = x⁻¹ * g * x}|`. -/
theorem natCard_twistedConjClasses_mul_card_conj [Fintype G] (F : G →* G) :
    Nat.card (MonoidHom.TwistedConjClasses F) * Nat.card G =
      ∑ g : G, Nat.card {x : G // F g = x⁻¹ * g * x} := by
  rw [natCard_twistedConjClasses_mul_card]
  refine Finset.sum_congr rfl fun g _ ↦ Nat.card_congr ?_
  exact Equiv.subtypeEquivRight fun x ↦ twistedConj_fixed_iff_conj F g x

/-- Exact integer-division form of Burnside's formula for the Reidemeister number of an
endomorphism of a finite group. -/
theorem reidemeisterNumber_eq_sum_div [Fintype G] (F : G →* G) :
    reidemeisterNumber F =
      (((∑ g : G, Nat.card {x : G // F g = x⁻¹ * g * x}) / Nat.card G : ℕ) : ℕ∞) := by
  rw [reidemeisterNumber_eq_natCard, ← natCard_twistedConjClasses_mul_card_conj F,
    Nat.mul_div_cancel _ Nat.card_pos]

end Burnside

section CommWitness

/-- For a commutative group `G`, the Reidemeister number of the identity endomorphism equals the
cardinality of `G`. -/
theorem reidemeisterNumber_id_commGroup (G : Type*) [CommGroup G] :
    reidemeisterNumber (MonoidHom.id G) = ENat.card G := by
  rw [reidemeisterNumber_id]
  have hbij : Function.Bijective (ConjClasses.mk : G → ConjClasses G) := by
    refine ⟨fun x y h ↦ ?_, ConjClasses.mk_surjective⟩
    have hconj : IsConj x y := ConjClasses.mk_eq_mk_iff_isConj.mp h
    exact isConj_iff_eq.mp hconj
  exact (ENat.card_congr (Equiv.ofBijective ConjClasses.mk hbij)).symm

/-- The identity endomorphism of `Multiplicative ℤ` has infinite Reidemeister number. -/
theorem reidemeisterNumber_id_multiplicative_int :
    reidemeisterNumber (MonoidHom.id (Multiplicative ℤ)) = ⊤ := by
  rw [reidemeisterNumber_id_commGroup]
  exact ENat.card_eq_top_of_infinite

end CommWitness

end MonoidHom

/-! ### 3. Reidemeister Spectrum -/

namespace Group

section Spectrum

/-- The *Reidemeister spectrum* $\mathrm{Spec}_R(G) = \{R(\varphi) \mid \varphi \in
\mathrm{Aut}(G)\} \subseteq \mathbb{N}_0 \cup \{\infty\}$ of a group `G`. -/
noncomputable def reidemeisterSpectrum (G : Type*) [Group G] : Set ℕ∞ :=
  Set.range fun φ : MulAut G ↦ MonoidHom.reidemeisterNumber φ.toMonoidHom

/-- Unfolding equation for `Group.reidemeisterSpectrum`. -/
theorem reidemeisterSpectrum_def (G : Type*) [Group G] :
    reidemeisterSpectrum G =
      Set.range fun φ : MulAut G ↦ MonoidHom.reidemeisterNumber φ.toMonoidHom := by
  rfl

/-- Membership characterization for `Group.reidemeisterSpectrum`. -/
theorem mem_reidemeisterSpectrum_iff (G : Type*) [Group G] {k : ℕ∞} :
    k ∈ reidemeisterSpectrum G ↔
      ∃ φ : MulAut G, MonoidHom.reidemeisterNumber φ.toMonoidHom = k := by
  exact Iff.rfl

/-- Isomorphic groups have the same Reidemeister spectrum. -/
theorem reidemeisterSpectrum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    reidemeisterSpectrum G = reidemeisterSpectrum H := by
  ext k
  simp only [mem_reidemeisterSpectrum_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨MulAut.congr e φ, MulEquiv.reidemeisterNumber_mulAut_congr e φ⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨MulAut.congr e.symm ψ, MulEquiv.reidemeisterNumber_mulAut_congr e.symm ψ⟩

/-- The cardinality of the conjugacy classes of `G` always belongs to `reidemeisterSpectrum G`,
realized by the identity automorphism. -/
theorem conjClasses_mem_reidemeisterSpectrum (G : Type*) [Group G] :
    ENat.card (ConjClasses G) ∈ reidemeisterSpectrum G := by
  refine ⟨1, ?_⟩
  change MonoidHom.reidemeisterNumber (MonoidHom.id G) = ENat.card (ConjClasses G)
  exact MonoidHom.reidemeisterNumber_id G

/-- A group `G` has Property $R_\infty$ if and only if its Reidemeister spectrum is `{⊤}`. -/
theorem hasPropertyRInfty_iff_reidemeisterSpectrum_eq_singleton (G : Type*) [Group G] :
    HasPropertyRInfty G ↔ reidemeisterSpectrum G = {⊤} := by
  rw [hasPropertyRInfty_iff]
  constructor
  · intro h
    ext k
    simp only [mem_reidemeisterSpectrum_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, rfl⟩
      exact h φ
    · rintro rfl
      exact ⟨1, h 1⟩
  · intro h φ
    have hmem : MonoidHom.reidemeisterNumber φ.toMonoidHom ∈ reidemeisterSpectrum G := ⟨φ, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    exact hmem

end Spectrum

/-! ### 4. Concrete Spectrum Witness -/

/-- The cyclic group `Multiplicative (ZMod 3)` has Reidemeister spectrum `{1, 3}`. -/
theorem reidemeisterSpectrum_multiplicative_zmod_three :
    reidemeisterSpectrum (Multiplicative (ZMod 3)) = {1, 3} := by
  ext k
  simp only [mem_reidemeisterSpectrum_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    have hne : φ (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by
      intro h1
      have h0 : Multiplicative.ofAdd (1 : ZMod 3) = 1 :=
        φ.injective (h1.trans (map_one φ).symm)
      exact absurd (congrArg Multiplicative.toAdd h0) (by decide)
    have hcases : Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 3))) = 1 ∨
        Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 3))) = 2 := by
      have hne0 : Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 3))) ≠ 0 :=
        fun h0 ↦ hne (Multiplicative.toAdd.injective h0)
      match h : Multiplicative.toAdd (φ (Multiplicative.ofAdd (1 : ZMod 3))) with
      | ⟨0, _⟩ => exact absurd h hne0
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inr rfl
    rcases hcases with h1 | h2
    · right
      have hφ : φ = 1 := by
        ext x
        have hx : x = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val := by
          apply Multiplicative.toAdd.injective
          simp
        rw [hx, map_pow]
        have hgen : φ (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3) := by
          apply Multiplicative.toAdd.injective
          simpa using h1
        rw [hgen]
        rfl
      rw [hφ]
      change MonoidHom.reidemeisterNumber (MonoidHom.id (Multiplicative (ZMod 3))) = 3
      rw [MonoidHom.reidemeisterNumber_id_commGroup, ENat.card_eq_coe_natCard]
      norm_cast
      simp [Nat.card_eq_fintype_card, ZMod.card]
    · left
      have hφ : φ = MulEquiv.inv (Multiplicative (ZMod 3)) := by
        ext x
        have hx : x = (Multiplicative.ofAdd (1 : ZMod 3)) ^ (Multiplicative.toAdd x).val := by
          apply Multiplicative.toAdd.injective
          simp
        rw [hx, map_pow]
        have hgen : φ (Multiplicative.ofAdd (1 : ZMod 3)) =
            (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ := by
          apply Multiplicative.toAdd.injective
          have hneg : Multiplicative.toAdd ((Multiplicative.ofAdd (1 : ZMod 3))⁻¹) = 2 := by
            decide
          rw [hneg]
          exact h2
        rw [hgen, MulEquiv.inv_apply, inv_pow]
      rw [hφ]
      exact Multiplicative.reidemeisterNumber_inv_zmod_three_witness.2
  · rintro (rfl | rfl)
    · exact ⟨MulEquiv.inv (Multiplicative (ZMod 3)),
        Multiplicative.reidemeisterNumber_inv_zmod_three_witness.2⟩
    · refine ⟨1, ?_⟩
      change MonoidHom.reidemeisterNumber (MonoidHom.id (Multiplicative (ZMod 3))) = 3
      rw [MonoidHom.reidemeisterNumber_id_commGroup, ENat.card_eq_coe_natCard]
      norm_cast
      simp [Nat.card_eq_fintype_card, ZMod.card]

end Group
