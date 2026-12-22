module

public import TauCeti.RingTheory.SerreCondition.Basic

import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-!
# Unmixed, Height-Unmixed, and Height-Generated Ideals

This module defines unmixed ideals (`Ideal.IsUnmixed`), height-unmixed ideals
(`Ideal.IsHeightUnmixed`), maximal-height sequences (`Ideal.IsMaximalHeightSeq`), and
height-generated ideals (`Ideal.IsHeightGenerated`), establishes their basic arbitrary-ring and
Noetherian-ring properties including the Serre `(S₁)` characterization
`Ideal.isUnmixed_iff_satisfiesSerreS_one` and Krull height bounds for `Ideal.ofList`, and proves
their invariance under ring isomorphisms (`RingEquiv`).

## Main declarations

- `Ideal.IsUnmixed`, `Ideal.isUnmixed_def`, `Ideal.isUnmixed_iff`,
  `Ideal.IsUnmixed.associatedPrimes_eq`, `Ideal.isUnmixed_top`, `Ideal.isUnmixed_of_isPrimary`,
  `Ideal.isUnmixed_of_isPrime`: unmixed ideals over arbitrary commutative rings.
- `Ideal.IsHeightUnmixed`, `Ideal.isHeightUnmixed_def`, `Ideal.isHeightUnmixed_iff`,
  `Ideal.IsHeightUnmixed.isUnmixed`, `Ideal.IsHeightUnmixed.height_eq_of_mem_associatedPrimes`,
  `Ideal.IsHeightUnmixed.height_eq_of_mem_minimalPrimes`, `Ideal.isHeightUnmixed_iff_minimalPrimes`,
  `Ideal.IsHeightUnmixed.height_eq`, `Ideal.isHeightUnmixed_top`,
  `Ideal.isHeightUnmixed_of_isPrime`: height-unmixed ideals of height `k`.
- `Ideal.IsMaximalHeightSeq`, `Ideal.IsHeightGenerated`, `Ideal.isHeightGenerated_ofList_iff`,
  `Ideal.isUnmixed_iff_subset`, `Ideal.isUnmixed_iff_satisfiesSerreS_one`,
  `Ideal.height_le_length_of_mem_minimalPrimes_ofList`, `Ideal.height_ofList_le_length`,
  `Ideal.isMaximalHeightSeq_iff_le_height`, `Ideal.isHeightGenerated_iff_le_height`:
  Noetherian characterizations, Serre `(S₁)` bridge, and Krull height bounds.
- `RingEquiv.isUnmixed_comap_iff`, `RingEquiv.isUnmixed_map_iff`,
  `RingEquiv.isHeightUnmixed_comap_iff`, `RingEquiv.isHeightUnmixed_map_iff`,
  `RingEquiv.isMaximalHeightSeq_map_iff`, `RingEquiv.isHeightGenerated_map_iff`:
  ring-isomorphism invariance.
-/
@[expose] public section

/-! ### Unmixed, height-unmixed, and height-generated ideals -/

namespace Ideal

section ArbitraryRing

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is *unmixed* if `associatedPrimes R (R ⧸ I)` coincides
with `I.minimalPrimes`. -/
def IsUnmixed (I : Ideal R) : Prop := associatedPrimes R (R ⧸ I) = I.minimalPrimes

/-- Definitional equality characterizing `I.IsUnmixed` as
`associatedPrimes R (R ⧸ I) = I.minimalPrimes`. -/
theorem isUnmixed_def (I : Ideal R) :
    I.IsUnmixed = (associatedPrimes R (R ⧸ I) = I.minimalPrimes) := rfl

/-- An ideal `I` is unmixed if and only if `associatedPrimes R (R ⧸ I) = I.minimalPrimes`. -/
@[simp, grind =]
theorem isUnmixed_iff {I : Ideal R} :
    I.IsUnmixed ↔ associatedPrimes R (R ⧸ I) = I.minimalPrimes := Iff.rfl

/-- For an unmixed ideal `I`, `associatedPrimes R (R ⧸ I) = I.minimalPrimes`. -/
theorem IsUnmixed.associatedPrimes_eq {I : Ideal R} (h : I.IsUnmixed) :
    associatedPrimes R (R ⧸ I) = I.minimalPrimes := h

/-- The unit ideal `⊤` is vacuously unmixed. -/
theorem isUnmixed_top : (⊤ : Ideal R).IsUnmixed := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [isUnmixed_iff, associatedPrimes.eq_empty_of_subsingleton, minimalPrimes_top]

/-- Every primary ideal `I` over an arbitrary commutative ring `R` is unmixed. -/
theorem isUnmixed_of_isPrimary {I : Ideal R} (hI : I.IsPrimary) : I.IsUnmixed := by
  have hprime : I.radical.IsPrime := isPrime_radical hI
  rw [isUnmixed_iff, ← radical_minimalPrimes, minimalPrimes_eq_subsingleton_self]
  ext p; rw [Set.mem_singleton_iff, AssociatedPrimes.mem_iff]
  refine ⟨IsAssociatedPrime.eq_radical hI, fun hp ↦ hp ▸ ⟨hprime, Ideal.Quotient.mk I 1, ?_⟩⟩
  congr 1; ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change r ∈ I ↔ Ideal.Quotient.mk I (r * 1) = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]

/-- Every prime ideal `p` over an arbitrary commutative ring `R` is unmixed. -/
theorem isUnmixed_of_isPrime (p : Ideal R) [hp : p.IsPrime] : p.IsUnmixed :=
  isUnmixed_of_isPrimary hp.isPrimary

/-- An ideal `I` of `R` is *height-unmixed of height `k`* (`k : ℕ`) if `I` is unmixed and every
`p ∈ associatedPrimes R (R ⧸ I)` has height `k`. -/
def IsHeightUnmixed (k : ℕ) (I : Ideal R) : Prop :=
  I.IsUnmixed ∧ ∀ p ∈ associatedPrimes R (R ⧸ I), p.height = k

/-- Definitional equality characterizing `I.IsHeightUnmixed k` as `I.IsUnmixed` together with
every associated prime of `R ⧸ I` having height `k`. -/
theorem isHeightUnmixed_def (k : ℕ) (I : Ideal R) :
    I.IsHeightUnmixed k = (I.IsUnmixed ∧ ∀ p ∈ associatedPrimes R (R ⧸ I), p.height = k) := rfl

/-- An ideal `I` is height-unmixed of height `k` if and only if `I` is unmixed and every associated
prime of `R ⧸ I` has height `k`. -/
@[grind =]
theorem isHeightUnmixed_iff {k : ℕ} {I : Ideal R} :
    I.IsHeightUnmixed k ↔ I.IsUnmixed ∧ ∀ p ∈ associatedPrimes R (R ⧸ I), p.height = k := Iff.rfl

/-- Every height-unmixed ideal is unmixed. -/
theorem IsHeightUnmixed.isUnmixed {k : ℕ} {I : Ideal R} (h : I.IsHeightUnmixed k) :
    I.IsUnmixed := h.1

/-- Every associated prime of `R ⧸ I` for a height-unmixed ideal `I` of height `k` has height `k`.
-/
theorem IsHeightUnmixed.height_eq_of_mem_associatedPrimes {k : ℕ} {I : Ideal R}
    (h : I.IsHeightUnmixed k) {p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ I)) :
    p.height = k := h.2 p hp

/-- Every minimal prime over a height-unmixed ideal `I` of height `k` has height `k`. -/
theorem IsHeightUnmixed.height_eq_of_mem_minimalPrimes {k : ℕ} {I : Ideal R}
    (h : I.IsHeightUnmixed k) {p : Ideal R} (hp : p ∈ I.minimalPrimes) :
    p.height = k := h.2 p (h.1.symm ▸ hp)

/-- Over any commutative ring `R`, `I` is height-unmixed of height `k` if and only if `I` is
unmixed and every minimal prime over `I` has height `k`. -/
theorem isHeightUnmixed_iff_minimalPrimes {k : ℕ} {I : Ideal R} :
    I.IsHeightUnmixed k ↔ I.IsUnmixed ∧ ∀ p ∈ I.minimalPrimes, p.height = k :=
  and_congr_right fun h ↦ by rw [h.associatedPrimes_eq]

/-- Any proper ideal `I ≠ ⊤` that is height-unmixed of height `k` satisfies `I.height = k`. -/
theorem IsHeightUnmixed.height_eq {k : ℕ} {I : Ideal R} (h : I.IsHeightUnmixed k) (hI : I ≠ ⊤) :
    I.height = k := by
  obtain ⟨p₀, hp₀⟩ := nonempty_minimalPrimes hI
  rw [I.height_eq_inf_minimalPrimes]
  exact le_antisymm ((iInf₂_le p₀ hp₀).trans_eq (h.height_eq_of_mem_minimalPrimes hp₀))
    (le_iInf₂ fun _ hp ↦ (h.height_eq_of_mem_minimalPrimes hp).ge)

/-- The unit ideal `⊤` is vacuously height-unmixed of height `k` for every `k : ℕ`. -/
theorem isHeightUnmixed_top (k : ℕ) : (⊤ : Ideal R).IsHeightUnmixed k := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  refine ⟨isUnmixed_top, fun _ hp ↦ ?_⟩
  rw [associatedPrimes.eq_empty_of_subsingleton (R := R) (M := R ⧸ (⊤ : Ideal R))] at hp
  exact (Set.notMem_empty _ hp).elim

/-- A prime ideal `p` of height `k` (`k : ℕ`) is height-unmixed of height `k`. -/
theorem isHeightUnmixed_of_isPrime (p : Ideal R) [p.IsPrime] {k : ℕ} (hk : p.height = k) :
    p.IsHeightUnmixed k := by
  rw [isHeightUnmixed_iff_minimalPrimes]
  refine ⟨isUnmixed_of_isPrime p, fun q hq ↦ ?_⟩
  rw [minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hq; exact hq ▸ hk

/-- A finite sequence `rs : List R` is *of maximal height* if `Ideal.ofList rs ≠ ⊤` and
`(Ideal.ofList rs).height = rs.length`. -/
def IsMaximalHeightSeq (rs : List R) : Prop :=
  Ideal.ofList rs ≠ ⊤ ∧ (Ideal.ofList rs).height = rs.length

/-- Definitional equality characterizing `Ideal.IsMaximalHeightSeq rs` as `Ideal.ofList rs ≠ ⊤`
and `(Ideal.ofList rs).height = rs.length`. -/
theorem isMaximalHeightSeq_def (rs : List R) :
    IsMaximalHeightSeq rs = (Ideal.ofList rs ≠ ⊤ ∧ (Ideal.ofList rs).height = rs.length) := rfl

/-- A sequence `rs` is of maximal height if and only if `Ideal.ofList rs ≠ ⊤` and
`(Ideal.ofList rs).height = rs.length`. -/
@[grind =]
theorem isMaximalHeightSeq_iff {rs : List R} :
    IsMaximalHeightSeq rs ↔ Ideal.ofList rs ≠ ⊤ ∧ (Ideal.ofList rs).height = rs.length := Iff.rfl

/-- A sequence of maximal height generates a proper ideal. -/
theorem IsMaximalHeightSeq.ofList_ne_top {rs : List R} (h : IsMaximalHeightSeq rs) :
    Ideal.ofList rs ≠ ⊤ := h.1

/-- A sequence `rs` of maximal height satisfies `(Ideal.ofList rs).height = rs.length`. -/
theorem IsMaximalHeightSeq.height_ofList_eq {rs : List R} (h : IsMaximalHeightSeq rs) :
    (Ideal.ofList rs).height = rs.length := h.2

/-- An ideal `I` of `R` is *height-generated* by `rs : List R` if `Ideal.ofList rs = I`, `I ≠ ⊤`,
and `I.height = rs.length`. -/
def IsHeightGenerated (I : Ideal R) (rs : List R) : Prop :=
  Ideal.ofList rs = I ∧ I ≠ ⊤ ∧ I.height = rs.length

/-- Definitional equality characterizing `I.IsHeightGenerated rs` as `Ideal.ofList rs = I`,
`I ≠ ⊤`, and `I.height = rs.length`. -/
theorem isHeightGenerated_def (I : Ideal R) (rs : List R) :
    I.IsHeightGenerated rs = (Ideal.ofList rs = I ∧ I ≠ ⊤ ∧ I.height = rs.length) := rfl

/-- An ideal `I` is height-generated by `rs` if and only if `Ideal.ofList rs = I`, `I ≠ ⊤`, and
`I.height = rs.length`. -/
@[grind =]
theorem isHeightGenerated_iff {I : Ideal R} {rs : List R} :
    I.IsHeightGenerated rs ↔ Ideal.ofList rs = I ∧ I ≠ ⊤ ∧ I.height = rs.length := Iff.rfl

/-- If `I` is height-generated by `rs`, then `Ideal.ofList rs = I`. -/
theorem IsHeightGenerated.ofList_eq {I : Ideal R} {rs : List R} (h : I.IsHeightGenerated rs) :
    Ideal.ofList rs = I := h.1

/-- Every height-generated ideal is proper. -/
theorem IsHeightGenerated.ne_top {I : Ideal R} {rs : List R} (h : I.IsHeightGenerated rs) :
    I ≠ ⊤ := h.2.1

/-- If `I` is height-generated by `rs`, then `I.height = rs.length`. -/
theorem IsHeightGenerated.height_eq {I : Ideal R} {rs : List R} (h : I.IsHeightGenerated rs) :
    I.height = rs.length := h.2.2

/-- If `I` is height-generated by `rs`, then `rs` is a sequence of maximal height. -/
theorem IsHeightGenerated.isMaximalHeightSeq {I : Ideal R} {rs : List R}
    (h : I.IsHeightGenerated rs) : IsMaximalHeightSeq rs := ⟨h.1.symm ▸ h.2.1, h.1.symm ▸ h.2.2⟩

/-- `Ideal.ofList rs` is height-generated by `rs` if and only if `rs` is of maximal height. -/
theorem isHeightGenerated_ofList_iff {rs : List R} :
    (Ideal.ofList rs).IsHeightGenerated rs ↔ IsMaximalHeightSeq rs := by
  rw [isHeightGenerated_iff, isMaximalHeightSeq_iff]
  simp

end ArbitraryRing

section NoetherianRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, `I` is unmixed iff `associatedPrimes R (R ⧸ I) ⊆ I.minimalPrimes`.
-/
theorem isUnmixed_iff_subset {I : Ideal R} :
    I.IsUnmixed ↔ associatedPrimes R (R ⧸ I) ⊆ I.minimalPrimes := by
  rw [isUnmixed_iff]; refine ⟨Eq.subset, fun h ↦ Set.Subset.antisymm h ?_⟩
  simpa [Ideal.annihilator_quotient] using
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R (R ⧸ I)

/-- Over a Noetherian ring `R`, `I` is unmixed iff `R ⧸ I` satisfies Serre's condition `(S₁)`. -/
theorem isUnmixed_iff_satisfiesSerreS_one {I : Ideal R} :
    I.IsUnmixed ↔ Module.SatisfiesSerreS 1 R (R ⧸ I) := by
  rw [isUnmixed_iff, Module.satisfiesSerreS_one_iff, Ideal.annihilator_quotient]

/-- Over a Noetherian ring `R`, every minimal prime over `Ideal.ofList rs` has height at most
`rs.length` by Krull's height theorem. -/
theorem height_le_length_of_mem_minimalPrimes_ofList {rs : List R} {p : Ideal R}
    (hp : p ∈ (Ideal.ofList rs).minimalPrimes) : p.height ≤ rs.length := by
  classical
  have hspan : Ideal.ofList rs = Ideal.span (rs.toFinset : Set R) := by
    rw [Ideal.ofList]; congr 1; ext x; simp
  rw [hspan] at hp
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans
    (Nat.cast_le.mpr (List.toFinset_card_le rs))

/-- Over a Noetherian ring `R`, every proper ideal `Ideal.ofList rs ≠ ⊤` has height at most
`rs.length` by Krull's height theorem. -/
theorem height_ofList_le_length (rs : List R) (h : Ideal.ofList rs ≠ ⊤) :
    (Ideal.ofList rs).height ≤ rs.length := by
  obtain ⟨p, hp⟩ := nonempty_minimalPrimes h
  exact (height_mono hp.le).trans (height_le_length_of_mem_minimalPrimes_ofList hp)

/-- Over a Noetherian ring `R`, `rs` is of maximal height iff `Ideal.ofList rs ≠ ⊤` and
`(rs.length : ℕ∞) ≤ (Ideal.ofList rs).height`. -/
theorem isMaximalHeightSeq_iff_le_height {rs : List R} :
    IsMaximalHeightSeq rs ↔ Ideal.ofList rs ≠ ⊤ ∧ (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height :=
  and_congr_right fun h ↦
    ⟨fun heq ↦ heq.symm.le, fun hle ↦ le_antisymm (height_ofList_le_length rs h) hle⟩

/-- Over a Noetherian ring `R`, `I` is height-generated by `rs` iff `Ideal.ofList rs = I`, `I ≠ ⊤`,
and `(rs.length : ℕ∞) ≤ I.height`. -/
theorem isHeightGenerated_iff_le_height {I : Ideal R} {rs : List R} :
    I.IsHeightGenerated rs ↔ Ideal.ofList rs = I ∧ I ≠ ⊤ ∧ (rs.length : ℕ∞) ≤ I.height := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.symm.le⟩, fun ⟨hrfl, hne, hle⟩ ↦ ⟨hrfl, hne, ?_⟩⟩
  subst hrfl; exact le_antisymm (height_ofList_le_length rs hne) hle

end NoetherianRing

end Ideal

private lemma associatedPrimes_quotient_comap_of_surjective {R S : Type*} [CommRing R]
    [CommRing S] {φ : R →+* S} (hφ : Function.Surjective φ) (J : Ideal S) :
    associatedPrimes R (R ⧸ J.comap φ) = Ideal.comap φ '' associatedPrimes S (S ⧸ J) := by
  have hker : RingHom.ker ((Ideal.Quotient.mk J).comp φ) = J.comap φ := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
  let qEquiv : R ⧸ J.comap φ ≃+* S ⧸ J := (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.comp hφ))
  have hcolon (x : R ⧸ J.comap φ) : (⊥ : Submodule R (R ⧸ J.comap φ)).colon {x} =
      ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).comap φ := by
    ext r; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.mem_comap,
      Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk (J.comap φ) (r * a) = 0 ↔ Ideal.Quotient.mk J (φ r * φ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap, map_mul]
  ext p; simp only [AssociatedPrimes.mem_iff, Set.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨_, x, rfl⟩
    refine ⟨((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical, ⟨?_, qEquiv x, rfl⟩,
      by rw [Ideal.comap_radical, hcolon x]⟩
    have hmap := Ideal.map_comap_of_surjective φ hφ
      ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical
    have hker_le : RingHom.ker φ ≤ ((⊥ : Submodule S (S ⧸ J)).colon {qEquiv x}).radical.comap φ :=
      Ideal.ker_le_comap φ
    rw [Ideal.comap_radical, ← hcolon x] at hmap hker_le
    exact hmap ▸ Ideal.map_isPrime_of_surjective hφ hker_le
  · rintro ⟨_, ⟨_, y, rfl⟩, rfl⟩
    exact ⟨Ideal.comap_isPrime _ φ, qEquiv.symm y,
      by rw [hcolon (qEquiv.symm y), qEquiv.apply_symm_apply, Ideal.comap_radical]⟩

namespace RingEquiv

section EquivInvariance

variable {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)

private lemma associatedPrimes_quotient_comap (J : Ideal S) :
    associatedPrimes R (R ⧸ J.comap (e : R →+* S)) =
      Ideal.comap (e : R →+* S) '' associatedPrimes S (S ⧸ J) :=
  associatedPrimes_quotient_comap_of_surjective (φ := (e : R →+* S)) e.surjective J

/-- Pulling back an ideal along a ring isomorphism preserves unmixedness. -/
theorem isUnmixed_comap_iff (J : Ideal S) :
    (J.comap (e : R →+* S)).IsUnmixed ↔ J.IsUnmixed := by
  have hmin : (J.comap (e : R →+* S)).minimalPrimes =
      Ideal.comap (e : R →+* S) '' J.minimalPrimes :=
    Ideal.comap_minimalPrimes_eq_of_surjective e.surjective J
  have hinj : Function.Injective (Ideal.comap (e : R →+* S)) := e.idealComapOrderIso.injective
  rw [Ideal.isUnmixed_iff, Ideal.isUnmixed_iff, associatedPrimes_quotient_comap e J, hmin,
    hinj.image_injective.eq_iff]

/-- Pushing forward an ideal along a ring isomorphism preserves unmixedness. -/
theorem isUnmixed_map_iff (I : Ideal R) :
    (I.map (e : R →+* S)).IsUnmixed ↔ I.IsUnmixed := by
  rw [← Ideal.comap_symm e, e.symm.isUnmixed_comap_iff]

/-- Pulling back an ideal along a ring isomorphism preserves height-unmixedness. -/
theorem isHeightUnmixed_comap_iff {k : ℕ} (J : Ideal S) :
    (J.comap (e : R →+* S)).IsHeightUnmixed k ↔ J.IsHeightUnmixed k := by
  rw [Ideal.isHeightUnmixed_iff, Ideal.isHeightUnmixed_iff, e.isUnmixed_comap_iff,
    associatedPrimes_quotient_comap e J, Set.forall_mem_image]
  exact and_congr_right' (forall₂_congr fun q _ ↦ by
    have hq : (q.comap (e : R →+* S)).height = q.height := e.height_comap q; rw [hq])

/-- Pushing forward an ideal along a ring isomorphism preserves height-unmixedness. -/
theorem isHeightUnmixed_map_iff {k : ℕ} (I : Ideal R) :
    (I.map (e : R →+* S)).IsHeightUnmixed k ↔ I.IsHeightUnmixed k := by
  rw [← Ideal.comap_symm e, e.symm.isHeightUnmixed_comap_iff]

private lemma map_eq_map_iff_of_ringEquiv (I J : Ideal R) :
    I.map (e : R →+* S) = J.map (e : R →+* S) ↔ I = J := by
  rw [← Ideal.comap_symm e, ← Ideal.comap_symm e]; exact e.symm.idealComapOrderIso.injective.eq_iff

private lemma map_eq_top_iff_of_ringEquiv (I : Ideal R) :
    I.map (e : R →+* S) = ⊤ ↔ I = ⊤ := by
  rw [← Ideal.comap_symm e, ← e.symm.idealComapOrderIso.map_top]
  exact e.symm.idealComapOrderIso.injective.eq_iff

/-- Mapping a list of elements along a ring isomorphism preserves the maximal-height property. -/
theorem isMaximalHeightSeq_map_iff (rs : List R) :
    Ideal.IsMaximalHeightSeq (rs.map e) ↔ Ideal.IsMaximalHeightSeq rs := by
  have hof : Ideal.ofList (rs.map ⇑e) = (Ideal.ofList rs).map (e : R →+* S) :=
    (Ideal.map_ofList (e : R →+* S) rs).symm
  rw [Ideal.isMaximalHeightSeq_iff, Ideal.isMaximalHeightSeq_iff, hof, Ne, Ne,
    map_eq_top_iff_of_ringEquiv e, e.height_map, List.length_map]

/-- Pushing forward an ideal and its generator list along a ring isomorphism preserves
height-generation. -/
theorem isHeightGenerated_map_iff (I : Ideal R) (rs : List R) :
    (I.map (e : R →+* S)).IsHeightGenerated (rs.map e) ↔ I.IsHeightGenerated rs := by
  have hof : Ideal.ofList (rs.map ⇑e) = (Ideal.ofList rs).map (e : R →+* S) :=
    (Ideal.map_ofList (e : R →+* S) rs).symm
  rw [Ideal.isHeightGenerated_iff, Ideal.isHeightGenerated_iff, hof,
    map_eq_map_iff_of_ringEquiv e, Ne, Ne, map_eq_top_iff_of_ringEquiv e, e.height_map,
    List.length_map]

end EquivInvariance

end RingEquiv

end
