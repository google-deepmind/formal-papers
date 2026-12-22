module

public import PaperLib.Algebra.Band.Examples
public import PaperLib.Algebra.Band.Subband

/-!
# Commutative Ring Bands, Full Faithfulness, and Sign Subbands

This module develops the band theory of commutative rings on the canonical instance
`Band.ofCommRing` (`PaperLib.Algebra.Band.Examples`), establishing:

1. **Evaluation and null-ideal correspondence**: the formal-sum evaluation ring homomorphism
   `Band.evalSum : PointedFormalSum R →+* R`, null-set and null-ideal characterizations
   (`Band.mem_nullSet_ofCommRing_iff`, `Band.mem_nullIdeal_ofCommRing_iff`,
   `Band.sum_of_mem_nullIdeal_ofCommRing_iff`), additive inversion (`Band.addInv_ofCommRing`), and
   the idyll criterion (`Band.isIdyll_ofCommRing_iff`).
2. **Full faithfulness of `Band.ofCommRing`**: functorial maps `Band.ofRingHom` and
   `Band.ofRingEquiv`, inverse extractions `Band.toRingHom` and `Band.toRingEquiv`, and canonical
   bijections `Band.ringHomEquivBandHom : (R →+* S) ≃ (R →ᵇ S)` and
   `Band.ringEquivEquivBandEquiv : (R ≃+* S) ≃ (R ≃ᵇ S)`.
3. **Sign subbands `{0, 1, -1}`**: the bottom subband `Band.pmOneSubband R` of a commutative ring,
   its `Band.IsIdyll` instance when `[Nontrivial R]`, three-element equivalence
   `Band.pmOneSubbandEquivFinThree` when `(2 : R) ≠ 0`, and the rational sign idyll
   `Band.signSubbandRat`.

## Main declarations

- `Band.evalSum`, `Band.mem_nullSet_ofCommRing_iff`, `Band.mem_nullIdeal_ofCommRing_iff`,
  `Band.sum_of_mem_nullIdeal_ofCommRing_iff`, `Band.addInv_ofCommRing`,
  `Band.isIdyll_ofCommRing_iff`: ring-band evaluation, null ideal, and idyll characterization.
- `Band.ofRingHom`, `Band.ofRingEquiv`, `Band.toRingHom`, `Band.ringHomEquivBandHom`,
  `Band.toRingEquiv`, `Band.ringEquivEquivBandEquiv`,
  `Band.nonempty_ringEquiv_iff_nonempty_bandEquiv`: full faithfulness of `Band.ofCommRing`.
- `Band.pmOneSubband`, `Band.pmOneSubband_eq_bot`, `Band.instIsIdyllPmOneSubband`,
  `Band.pmOneSubbandEquivFinThree`, `Band.signSubbandRat`, `Band.signSubbandRatEquivFinThree`:
  sign subbands `{0, 1, -1}` and the rational three-element sign idyll.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

open scoped Band

namespace Band

public section

/-! ### Section 1: Ring-Band Evaluation and Null-Ideal Correspondence -/

section Evaluation

/-- Canonical evaluation semiring homomorphism `PointedFormalSum R →+* R`. -/
noncomputable def evalSum {R : Type u} [CommSemiring R] : PointedFormalSum R →+* R :=
  PointedFormalSum.lift (MonoidWithZeroHom.id R)

/-- Definitional unfolding of `Band.evalSum`. -/
lemma evalSum_def {R : Type u} [CommSemiring R] :
    evalSum (R := R) = PointedFormalSum.lift (MonoidWithZeroHom.id R) := by rfl

/-- Evaluating a singleton formal sum returns the underlying scalar. -/
@[simp, grind =]
lemma evalSum_of {R : Type u} [CommSemiring R] (r : R) :
    evalSum (PointedFormalSum.of r) = r :=
  PointedFormalSum.lift_of (MonoidWithZeroHom.id R) r

/-- Evaluating a finite formal sum `∑ i ∈ t, PointedFormalSum.of (a i)` yields `∑ i ∈ t, a i`. -/
lemma evalSum_sum_of {R : Type u} [CommSemiring R] {ι : Type*} (t : Finset ι) (a : ι → R) :
    evalSum (∑ i ∈ t, PointedFormalSum.of (a i)) = ∑ i ∈ t, a i := by
  simp

private lemma evalSum_eq_toMultiset_sum {R : Type u} [CommSemiring R] (s : PointedFormalSum R) :
    evalSum s = s.toMultiset.sum := by
  conv_lhs => rw [← PointedFormalSum.sum_map_of_toMultiset s]
  rw [map_multiset_sum, Multiset.map_map]
  dsimp only [Function.comp_def]
  rw [Multiset.map_congr rfl fun x _ ↦ evalSum_of x, Multiset.map_id']

/-- In `Band.ofCommRing R`, a multiset belongs to `Band.nullSet` iff its sum in `R` is `0`. -/
theorem mem_nullSet_ofCommRing_iff {R : Type u} [CommRing R] {m : Multiset R} :
    m ∈ Band.nullSet ↔ m.sum = 0 :=
  Iff.rfl

/-- In `Band.ofCommRing R`, a formal sum belongs to `Band.nullIdeal R` iff `Band.evalSum s = 0`. -/
@[grind =]
theorem mem_nullIdeal_ofCommRing_iff {R : Type u} [CommRing R] {s : PointedFormalSum R} :
    s ∈ Band.nullIdeal R ↔ evalSum s = 0 := by
  rw [mem_nullIdeal_iff, mem_nullSet_ofCommRing_iff, evalSum_eq_toMultiset_sum]

/-- In `Band.ofCommRing R`, a finite formal sum `∑ i ∈ t, PointedFormalSum.of (a i)` lies in
`Band.nullIdeal R` iff `∑ i ∈ t, a i = 0`. -/
theorem sum_of_mem_nullIdeal_ofCommRing_iff {R : Type u} [CommRing R] {ι : Type*}
    {t : Finset ι} {a : ι → R} :
    (∑ i ∈ t, PointedFormalSum.of (a i)) ∈ Band.nullIdeal R ↔ ∑ i ∈ t, a i = 0 := by
  rw [mem_nullIdeal_ofCommRing_iff, evalSum_sum_of]

/-- In `Band.ofCommRing R`, additive inversion coincides with ring negation:
`Band.addInv r = -r`. -/
@[simp, grind =]
theorem addInv_ofCommRing {R : Type u} [CommRing R] (r : R) : Band.addInv r = -r := by
  rw [Band.addInv_eq_eps_mul, eps_ofCommRing, neg_one_mul]

/-- The canonical band `Band.ofCommRing R` on a commutative ring `R` is an idyll iff `R` is
nontrivial and every nonzero element of `R` is a unit. -/
theorem isIdyll_ofCommRing_iff {R : Type u} [CommRing R] :
    Band.IsIdyll R ↔ Nontrivial R ∧ ∀ r : R, r ≠ 0 → IsUnit r :=
  Band.isIdyll_iff R

end Evaluation

/-! ### Section 2: Full Faithfulness of `Band.ofCommRing` -/

section FullFaithfulness

variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial band morphism `R →ᵇ S` induced by a unital ring homomorphism `f : R →+* S`. -/
def ofRingHom (f : R →+* S) : R →ᵇ S where
  toMonoidWithZeroHom := (f : R →*₀ S)
  map_nullSet' m hm := by
    rw [mem_nullSet_ofCommRing_iff] at hm ⊢
    change (m.map f).sum = 0
    rw [← map_multiset_sum f m, hm, map_zero]

/-- Underlying function of `Band.ofRingHom f`. -/
lemma ofRingHom_def (f : R →+* S) : (ofRingHom f : R → S) = f := by rfl

/-- Evaluation of `Band.ofRingHom f`. -/
@[simp, grind =]
lemma ofRingHom_apply (f : R →+* S) (r : R) : ofRingHom f r = f r := by rfl

/-- `Band.ofRingHom` preserves the identity ring homomorphism. -/
@[simp]
lemma ofRingHom_id : ofRingHom (RingHom.id R) = BandHom.id R := by
  ext; rfl

/-- `Band.ofRingHom` preserves composition of ring homomorphisms. -/
lemma ofRingHom_comp (g : S →+* T) (f : R →+* S) :
    ofRingHom (g.comp f) = (ofRingHom g).comp (ofRingHom f) := by
  ext; rfl

/-- Functorial band equivalence `R ≃ᵇ S` induced by a ring equivalence `e : R ≃+* S`. -/
def ofRingEquiv (e : R ≃+* S) : R ≃ᵇ S :=
  BandEquiv.ofNullSet e.toMulEquiv fun m ↦ by
    rw [mem_nullSet_ofCommRing_iff, mem_nullSet_ofCommRing_iff]
    change (m.map (e : R →+* S)).sum = 0 ↔ m.sum = 0
    rw [← map_multiset_sum (e : R →+* S) m]
    exact ⟨fun h ↦ e.injective (h.trans (map_zero e).symm), fun h ↦ by rw [h, map_zero]⟩

/-- Underlying function of `Band.ofRingEquiv e`. -/
lemma ofRingEquiv_def (e : R ≃+* S) : (ofRingEquiv e : R → S) = e := by rfl

/-- Forward evaluation of `Band.ofRingEquiv e`. -/
@[simp, grind =]
lemma ofRingEquiv_apply (e : R ≃+* S) (r : R) : ofRingEquiv e r = e r := by rfl

/-- Inverse evaluation of `Band.ofRingEquiv e`. -/
@[simp, grind =]
lemma ofRingEquiv_symm_apply (e : R ≃+* S) (s : S) : (ofRingEquiv e).symm s = e.symm s := by rfl

/-- Underlying forward band morphism of `Band.ofRingEquiv e`. -/
@[simp]
lemma toBandHom_ofRingEquiv (e : R ≃+* S) :
    (ofRingEquiv e).toBandHom = ofRingHom (e : R →+* S) := by
  ext; rfl

/-- `Band.ofRingEquiv` sends `RingEquiv.refl` to `BandEquiv.refl`. -/
@[simp]
lemma ofRingEquiv_refl : ofRingEquiv (RingEquiv.refl R) = BandEquiv.refl R := by
  ext; rfl

/-- `Band.ofRingEquiv` commutes with equivalence inversion. -/
lemma ofRingEquiv_symm (e : R ≃+* S) : (ofRingEquiv e).symm = ofRingEquiv e.symm := by
  ext; rfl

/-- `Band.ofRingEquiv` preserves composition of ring equivalences. -/
lemma ofRingEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    ofRingEquiv (e₁.trans e₂) = (ofRingEquiv e₁).trans (ofRingEquiv e₂) := by
  ext; rfl

/-- Extract the underlying unital ring homomorphism `R →+* S` from `g : R →ᵇ S` using the ternary
null relation `{a, b, -(a + b)}`. -/
def toRingHom (g : R →ᵇ S) : R →+* S where
  toFun := g
  map_zero' := g.map_zero
  map_one' := g.map_one
  map_mul' := g.map_mul
  map_add' a b := by
    have hnull : ({a, b, -(a + b)} : Multiset R) ∈ Band.nullSet := by
      rw [mem_nullSet_ofCommRing_iff, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton, ← add_assoc, add_neg_cancel]
    have hmap := g.map_nullSet hnull
    have hneg : g (-(a + b)) = -g (a + b) := by
      rw [← addInv_ofCommRing (a + b), g.map_addInv, addInv_ofCommRing]
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, hneg, mem_nullSet_ofCommRing_iff, Multiset.sum_cons,
      Multiset.sum_cons, Multiset.sum_singleton, ← add_assoc] at hmap
    exact (eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])).symm

/-- Underlying function of `Band.toRingHom g`. -/
lemma toRingHom_def (g : R →ᵇ S) : (toRingHom g : R → S) = g := by rfl

/-- Evaluation of `Band.toRingHom g`. -/
@[simp, grind =]
lemma toRingHom_apply (g : R →ᵇ S) (r : R) : toRingHom g r = g r := by rfl

/-- `Band.toRingHom` is left inverse to `Band.ofRingHom`. -/
@[simp]
lemma toRingHom_ofRingHom (f : R →+* S) : toRingHom (ofRingHom f) = f := by
  ext; rfl

/-- `Band.ofRingHom` is left inverse to `Band.toRingHom`. -/
@[simp]
lemma ofRingHom_toRingHom (g : R →ᵇ S) : ofRingHom (toRingHom g) = g := by
  ext; rfl

/-- `Band.toRingHom` maps `BandHom.id` to `RingHom.id`. -/
@[simp]
lemma toRingHom_id : toRingHom (BandHom.id R) = RingHom.id R := by
  ext; rfl

/-- `Band.toRingHom` preserves composition of band morphisms. -/
lemma toRingHom_comp (h : S →ᵇ T) (g : R →ᵇ S) :
    toRingHom (h.comp g) = (toRingHom h).comp (toRingHom g) := by
  ext; rfl

/-- Full faithfulness of `Band.ofCommRing` on morphisms: `(R →+* S) ≃ (R →ᵇ S)`. -/
def ringHomEquivBandHom : (R →+* S) ≃ (R →ᵇ S) :=
  ⟨ofRingHom, toRingHom, toRingHom_ofRingHom, ofRingHom_toRingHom⟩

/-- Forward evaluation of `Band.ringHomEquivBandHom`. -/
@[simp, grind =]
lemma ringHomEquivBandHom_apply (f : R →+* S) : ringHomEquivBandHom f = ofRingHom f := by rfl

/-- Inverse evaluation of `Band.ringHomEquivBandHom`. -/
@[simp, grind =]
lemma ringHomEquivBandHom_symm_apply (g : R →ᵇ S) :
    ringHomEquivBandHom.symm g = toRingHom g := by rfl

/-- Extract the underlying ring equivalence `R ≃+* S` from a band equivalence `e : R ≃ᵇ S`. -/
def toRingEquiv (e : R ≃ᵇ S) : R ≃+* S :=
  RingEquiv.ofRingHom (toRingHom e.toBandHom) (toRingHom e.symm.toBandHom)
    (by ext y; exact e.apply_symm_apply y)
    (by ext x; exact e.symm_apply_apply x)

/-- Forward evaluation of `Band.toRingEquiv e`. -/
@[simp, grind =]
lemma toRingEquiv_apply (e : R ≃ᵇ S) (r : R) : toRingEquiv e r = e r := by rfl

/-- Inverse evaluation of `Band.toRingEquiv e`. -/
@[simp, grind =]
lemma toRingEquiv_symm_apply (e : R ≃ᵇ S) (s : S) :
    (toRingEquiv e).symm s = e.symm s := by rfl

/-- Full faithfulness of `Band.ofCommRing` on isomorphisms: `(R ≃+* S) ≃ (R ≃ᵇ S)`. -/
def ringEquivEquivBandEquiv : (R ≃+* S) ≃ (R ≃ᵇ S) :=
  ⟨ofRingEquiv, toRingEquiv, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

/-- Forward evaluation of `Band.ringEquivEquivBandEquiv`. -/
@[simp, grind =]
lemma ringEquivEquivBandEquiv_apply (e : R ≃+* S) :
    ringEquivEquivBandEquiv e = ofRingEquiv e := by rfl

/-- Inverse evaluation of `Band.ringEquivEquivBandEquiv`. -/
@[simp, grind =]
lemma ringEquivEquivBandEquiv_symm_apply (e : R ≃ᵇ S) :
    ringEquivEquivBandEquiv.symm e = toRingEquiv e := by rfl

/-- Two commutative rings `R` and `S` are isomorphic as rings iff they are isomorphic as bands. -/
theorem nonempty_ringEquiv_iff_nonempty_bandEquiv :
    Nonempty (R ≃+* S) ↔ Nonempty (R ≃ᵇ S) :=
  ringEquivEquivBandEquiv.nonempty_congr

end FullFaithfulness

/-! ### Section 3: Sign Subbands `{0, 1, -1}` -/

section PmOneSubband

/-- The least subband `{0, 1, -1}` of a commutative ring `R`. -/
def pmOneSubband (R : Type u) [CommRing R] : Subband R where
  carrier := {x : R | x = 0 ∨ x = 1 ∨ x = -1}
  one_mem' := Or.inr (Or.inl rfl)
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  zero_mem' := Or.inl rfl
  eps_mem' := by
    rw [eps_ofCommRing]
    exact Or.inr (Or.inr rfl)

/-- Membership characterization for `Band.pmOneSubband R`. -/
@[simp, grind =]
lemma mem_pmOneSubband_iff {R : Type u} [CommRing R] {x : R} :
    x ∈ pmOneSubband R ↔ x = 0 ∨ x = 1 ∨ x = -1 :=
  Iff.rfl

/-- Every element of `Band.pmOneSubband R` coerces to `0`, `1`, or `-1`. -/
lemma coe_eq_zero_or_one_or_neg_one_of_pmOneSubband {R : Type u} [CommRing R]
    (x : pmOneSubband R) :
    (x : R) = 0 ∨ (x : R) = 1 ∨ (x : R) = -1 :=
  mem_pmOneSubband_iff.mp x.property

/-- `Band.pmOneSubband R` coincides with the bottom subband `⊥` of `R`. -/
theorem pmOneSubband_eq_bot (R : Type u) [CommRing R] : pmOneSubband R = ⊥ := by
  ext x
  simp [mem_pmOneSubband_iff, Subband.mem_bot, eps_ofCommRing]

/-- For every nontrivial commutative ring `R`, `Band.pmOneSubband R` is an idyll. -/
instance instIsIdyllPmOneSubband {R : Type u} [CommRing R] [Nontrivial R] :
    Band.IsIdyll (pmOneSubband R) :=
  Subband.isIdyll (pmOneSubband R) fun a ha ha0 ↦ by
    rcases mem_pmOneSubband_iff.mp ha with rfl | rfl | rfl
    · exact (ha0 rfl).elim
    · exact ⟨1, one_mem _, mul_one 1⟩
    · refine ⟨-1, mem_pmOneSubband_iff.mpr (Or.inr (Or.inr rfl)), ?_⟩
      rw [neg_one_mul, neg_neg]

/-- When `(2 : R) ≠ 0`, `Band.pmOneSubband R` has cardinality `3`, explicitly enumerated by
`Fin 3`. -/
noncomputable def pmOneSubbandEquivFinThree {R : Type u} [CommRing R] (h2 : (2 : R) ≠ 0) :
    Fin 3 ≃ pmOneSubband R :=
  let _ := Classical.propDecidable
  let negOne : pmOneSubband R := ⟨-1, Or.inr (Or.inr rfl)⟩
  have h10 : (1 : R) ≠ 0 := fun h1 ↦ h2 (by rw [← one_add_one_eq_two, h1, add_zero])
  have h01 : (0 : pmOneSubband R) ≠ 1 := fun h ↦ h10 (congrArg Subtype.val h).symm
  have hneg0 : negOne ≠ 0 := fun h ↦ h10 (neg_eq_zero.mp (congrArg Subtype.val h))
  have hneg1 : negOne ≠ 1 := fun h ↦ h2 <| by
    have hv : (-1 : R) = 1 := congrArg Subtype.val h
    rw [← one_add_one_eq_two]
    nth_rw 1 [← hv]
    exact neg_add_cancel 1
  { toFun := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => negOne
    invFun := fun x ↦ if x = 0 then 0 else if x = 1 then 1 else 2
    left_inv := fun
      | ⟨0, _⟩ => by simp
      | ⟨1, _⟩ => by simp [h01.symm]
      | ⟨2, _⟩ => by simp [hneg0, hneg1]
    right_inv := fun x ↦ by
      rcases coe_eq_zero_or_one_or_neg_one_of_pmOneSubband x with h | h | h
      · have hx : x = 0 := Subtype.ext h
        subst hx
        simp
      · have hx : x = 1 := Subtype.ext h
        subst hx
        simp [h01.symm]
      · have hx : x = negOne := Subtype.ext h
        subst hx
        simp [hneg0, hneg1] }

/-- The concrete three-element sign subband `{0, 1, -1}` inside `ℚ`. -/
abbrev signSubbandRat : Subband ℚ := pmOneSubband ℚ

/-- Explicit three-element enumeration `Fin 3 ≃ Band.signSubbandRat`. -/
noncomputable def signSubbandRatEquivFinThree : Fin 3 ≃ signSubbandRat :=
  pmOneSubbandEquivFinThree (by decide : (2 : ℚ) ≠ 0)

end PmOneSubband

end

end Band
