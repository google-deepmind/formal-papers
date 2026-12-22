module

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.RingTheory.Ideal.Int
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Node.Localization

import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.Algebra.MvPolynomial.Division
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.Node.Dimension
import TauCeti.RingTheory.Node.Normalization
import TauCeti.RingTheory.Node.Syntomic
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Node.EmbeddingDimension
import TauCeti.RingTheory.Syntomic.CohenMacaulay

/-!
# Maximal-Primary Ideals, Subsystems of Parameters, and Systems of Parameters

Over a local ring `(R, 𝔪)`, this module develops `𝔪`-primary ideals, subsystems of parameters, and
systems of parameters, extending `PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters` with
the Chevalley–Samuel–Krull theorem and Cohen–Macaulay / regular local ring characterizations.

## Main declarations

* `IsLocalRing.IsMaximalPrimary`, `IsLocalRing.IsSubsystemOfParameters`: `𝔪`-primary ideals and
  finite sequences in `𝔪` cutting Krull dimension down by their length.
* `IsLocalRing.isMaximalPrimary_tfae`, `IsLocalRing.exists_isSubsystemOfParameters_length_eq`,
  `IsLocalRing.exists_list_mem_maximalIdeal_height_eq`,
  `IsLocalRing.ringKrullDim_eq_sInf_spanFinrank_isMaximalPrimary`: Chevalley–Samuel–Krull theorem.
* `IsLocalRing.isListSystemOfParameters_tfae`, `IsLocalRing.isSubsystemOfParameters_append_iff`,
  `IsLocalRing.IsSubsystemOfParameters.exists_append_isListSystemOfParameters`,
  `IsLocalRing.IsSubsystemOfParameters.height_ofList_of_isCatenary_of_forall_minimalPrimes`,
  `IsLocalRing.IsSubsystemOfParameters.height_ofList_of_isCatenary_of_isPureDimensional`,
  `IsLocalRing.IsSubsystemOfParameters.height_ofList_of_isCohenMacaulay`,
  `IsLocalRing.isCohenMacaulay_tfae`,
  `IsLocalRing.isRegularLocalRing_iff_exists_isListSystemOfParameters_span_eq`: parameter calculus,
  Cohen–Macaulay equivalence, and regular local ring characterization.
* `IsLocalRing.isListSystemOfParameters_singleton_prime_localization`,
  `IsLocalRing.nodalOriginIdeal`, `IsLocalRing.EmbeddedPlaneAlgebra`,
  `IsLocalRing.embeddedOriginIdeal`: separation witnesses on `ℤ_(p)`, node, and embedded origin.
-/

@[expose] public section
universe u v
namespace IsLocalRing
open TauCeti

/-- An ideal `I` of a commutative local ring `(R, 𝔪)` is *`𝔪`-primary* (`I.radical = 𝔪`). -/
def IsMaximalPrimary {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  I.radical = maximalIdeal R

section ExplicitDefs
variable (R : Type u) [CommRing R] [IsLocalRing R]
/-- The maximal ideal `𝔪` of a local ring `R` is `𝔪`-primary. -/
theorem isMaximalPrimary_maximalIdeal : IsMaximalPrimary (maximalIdeal R) :=
  (maximalIdeal.isMaximal R).isPrime.radical

/-- The set of `𝔪`-primary ideals of a local ring is nonempty, witnessed by `𝔪`. -/
theorem setOf_isMaximalPrimary_nonempty : {I : Ideal R | IsMaximalPrimary I}.Nonempty :=
  ⟨maximalIdeal R, isMaximalPrimary_maximalIdeal R⟩

/-- The subtype of `𝔪`-primary ideals of a local ring is nonempty. -/
theorem nonempty_isMaximalPrimary : Nonempty {I : Ideal R | IsMaximalPrimary I} :=
  (setOf_isMaximalPrimary_nonempty R).to_subtype

/-- A finite sequence `rs : List R` in `(R, 𝔪)` is a *subsystem of parameters* if `R` has finite
Krull dimension, `rs ⊆ 𝔪`, and `ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R`. -/
def IsSubsystemOfParameters (rs : List R) : Prop :=
  FiniteRingKrullDim R ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
    ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R

/-- Definitional unfolding of `IsSubsystemOfParameters`. -/
theorem isSubsystemOfParameters_def (rs : List R) :
    IsSubsystemOfParameters R rs = (FiniteRingKrullDim R ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R) := rfl

/-- The empty sequence `[]` is a subsystem of parameters of every finite-dimensional local ring. -/
theorem isSubsystemOfParameters_nil [FiniteRingKrullDim R] : IsSubsystemOfParameters R [] :=
  ⟨inferInstance, by simp, by
    rw [Ideal.ofList_nil, List.length_nil, Nat.cast_zero, add_zero]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)⟩
end ExplicitDefs

section Definitions
variable {R : Type u} [CommRing R] [IsLocalRing R]
/-- Definitional unfolding of `IsMaximalPrimary`. -/
theorem isMaximalPrimary_def (I : Ideal R) :
    IsMaximalPrimary I = (I.radical = maximalIdeal R) := rfl

/-- Unfolding equivalence for `IsMaximalPrimary`: `I` is `𝔪`-primary iff `I.radical = 𝔪`. -/
@[simp, grind =] theorem isMaximalPrimary_iff {I : Ideal R} :
    IsMaximalPrimary I ↔ I.radical = maximalIdeal R := Iff.rfl

/-- Every `𝔪`-primary ideal of a local ring is proper. -/
theorem IsMaximalPrimary.ne_top {I : Ideal R} (hI : IsMaximalPrimary I) : I ≠ ⊤ := fun h ↦
  (maximalIdeal.isMaximal R).ne_top
    ((Ideal.radical_top (R := R)).symm.trans (h ▸ isMaximalPrimary_iff.mp hI)).symm

/-- Every `𝔪`-primary ideal of a local ring is contained in `𝔪`. -/
theorem IsMaximalPrimary.le_maximalIdeal {I : Ideal R} (hI : IsMaximalPrimary I) :
    I ≤ maximalIdeal R := Ideal.le_radical.trans_eq hI

/-- Any ideal sandwiched between an `𝔪`-primary ideal `I` and `𝔪` is `𝔪`-primary. -/
theorem IsMaximalPrimary.of_le {I J : Ideal R} (hI : IsMaximalPrimary I) (hIJ : I ≤ J)
    (hJm : J ≤ maximalIdeal R) : IsMaximalPrimary J :=
  isMaximalPrimary_iff.mpr <| le_antisymm
    ((Ideal.radical_mono hJm).trans_eq (maximalIdeal.isMaximal R).isPrime.radical)
    (hI.symm.trans_le (Ideal.radical_mono hIJ))

/-- The radical `I.radical` is `𝔪`-primary if and only if `I` is `𝔪`-primary. -/
@[grind =] theorem isMaximalPrimary_radical_iff {I : Ideal R} :
    IsMaximalPrimary I.radical ↔ IsMaximalPrimary I := by
  rw [isMaximalPrimary_iff, isMaximalPrimary_iff, Ideal.radical_idem]

/-- The product of two `𝔪`-primary ideals is `𝔪`-primary. -/
theorem IsMaximalPrimary.mul {I J : Ideal R} (hI : IsMaximalPrimary I) (hJ : IsMaximalPrimary J) :
    IsMaximalPrimary (I * J) := by rw [isMaximalPrimary_iff, Ideal.radical_mul, hI, hJ, inf_idem]

/-- The intersection of two `𝔪`-primary ideals is `𝔪`-primary. -/
theorem IsMaximalPrimary.inf {I J : Ideal R} (hI : IsMaximalPrimary I) (hJ : IsMaximalPrimary J) :
    IsMaximalPrimary (I ⊓ J) := by rw [isMaximalPrimary_iff, Ideal.radical_inf, hI, hJ, inf_idem]

/-- The sum of an `𝔪`-primary ideal `I` and any ideal `J ≤ 𝔪` is `𝔪`-primary. -/
theorem IsMaximalPrimary.sup_of_le_maximalIdeal {I J : Ideal R} (hI : IsMaximalPrimary I)
    (hJm : J ≤ maximalIdeal R) : IsMaximalPrimary (I ⊔ J) :=
  hI.of_le le_sup_left (sup_le hI.le_maximalIdeal hJm)

/-- The sum of two `𝔪`-primary ideals is `𝔪`-primary. -/
theorem IsMaximalPrimary.sup {I J : Ideal R} (hI : IsMaximalPrimary I) (hJ : IsMaximalPrimary J) :
    IsMaximalPrimary (I ⊔ J) := hI.sup_of_le_maximalIdeal hJ.le_maximalIdeal

/-- Every positive power `I ^ n` (`n ≠ 0`) of an `𝔪`-primary ideal `I` is `𝔪`-primary. -/
theorem IsMaximalPrimary.pow {I : Ideal R} (hI : IsMaximalPrimary I) {n : ℕ} (hn : n ≠ 0) :
    IsMaximalPrimary (I ^ n) := by rw [isMaximalPrimary_iff, Ideal.radical_pow I hn, hI]

/-- Every positive power `𝔪 ^ n` (`n ≠ 0`) of the maximal ideal is `𝔪`-primary. -/
theorem isMaximalPrimary_maximalIdeal_pow {n : ℕ} (hn : n ≠ 0) :
    IsMaximalPrimary (maximalIdeal R ^ n) := (isMaximalPrimary_maximalIdeal R).pow hn

/-- Every `𝔪`-primary ideal `I` has the same height as `𝔪`. -/
theorem IsMaximalPrimary.height_eq_maximalIdeal_height {I : Ideal R} (hI : IsMaximalPrimary I) :
    I.height = (maximalIdeal R).height := by
  rw [Ideal.height_eq_inf_minimalPrimes I, ← Ideal.radical_minimalPrimes, hI,
    ← Ideal.height_eq_inf_minimalPrimes]

/-- The height of an `𝔪`-primary ideal `I`, cast to `WithBot ℕ∞`, equals `ringKrullDim R`. -/
theorem IsMaximalPrimary.coe_height_eq_ringKrullDim {I : Ideal R} (hI : IsMaximalPrimary I) :
    (I.height : WithBot ℕ∞) = ringKrullDim R := by
  rw [hI.height_eq_maximalIdeal_height, maximalIdeal_height_eq_ringKrullDim]

/-- Over any local ring `(R, 𝔪)`, `I` is `𝔪`-primary iff `ringKrullDim (R ⧸ I) = 0`. -/
theorem isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero {I : Ideal R} :
    IsMaximalPrimary I ↔ ringKrullDim (R ⧸ I) = 0 := by
  rw [isMaximalPrimary_iff, radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero]
  refine ⟨And.right, fun hdim ↦ ⟨le_maximalIdeal fun htop ↦ ?_, hdim⟩⟩; rw [htop] at hdim
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact WithBot.bot_ne_zero ((ringKrullDim_eq_bot_of_subsingleton (R := R ⧸ ⊤)).symm.trans hdim)

/-- Unfolding equivalence for `IsSubsystemOfParameters R rs`. -/
@[simp, grind =] theorem isSubsystemOfParameters_iff (rs : List R) :
    IsSubsystemOfParameters R rs ↔ FiniteRingKrullDim R ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R := Iff.rfl

/-- Over a local ring of finite Krull dimension, `rs` is a subsystem of parameters iff `rs ⊆ 𝔪` and
`ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R`. -/
theorem isSubsystemOfParameters_iff_of_finiteRingKrullDim [FiniteRingKrullDim R] (rs : List R) :
    IsSubsystemOfParameters R rs ↔ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R := and_iff_right inferInstance

/-- Over a Noetherian local ring, `rs` is a subsystem of parameters iff `rs ⊆ 𝔪` and
`ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R`. -/
theorem isSubsystemOfParameters_iff_of_isNoetherianRing [IsNoetherianRing R] (rs : List R) :
    IsSubsystemOfParameters R rs ↔ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R :=
  isSubsystemOfParameters_iff_of_finiteRingKrullDim rs

/-- A local ring admitting a subsystem of parameters has finite Krull dimension. -/
theorem IsSubsystemOfParameters.finiteRingKrullDim {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : FiniteRingKrullDim R := hrs.1

/-- Every entry of a subsystem of parameters belongs to `𝔪`. -/
theorem IsSubsystemOfParameters.mem_maximalIdeal {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) {r : R} (hr : r ∈ rs) : r ∈ maximalIdeal R := hrs.2.1 r hr

/-- Dimension identity `ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R`. -/
theorem IsSubsystemOfParameters.ringKrullDim_quotient_add_length {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) :
    ringKrullDim (R ⧸ Ideal.ofList rs) + rs.length = ringKrullDim R := hrs.2.2

/-- The ideal generated by a subsystem of parameters is contained in `𝔪`. -/
theorem IsSubsystemOfParameters.ofList_le_maximalIdeal {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : Ideal.ofList rs ≤ maximalIdeal R :=
  Ideal.span_le.mpr fun _ hr ↦ hrs.mem_maximalIdeal hr

/-- The ideal generated by a subsystem of parameters is proper. -/
theorem IsSubsystemOfParameters.ofList_ne_top {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : Ideal.ofList rs ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hrs.ofList_le_maximalIdeal

/-- Quotienting `R` by a subsystem of parameters yields a local ring. -/
theorem IsSubsystemOfParameters.isLocalRing_quotient {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : IsLocalRing (R ⧸ Ideal.ofList rs) :=
  have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hrs.ofList_ne_top
  .of_surjective' (Ideal.Quotient.mk (Ideal.ofList rs)) Ideal.Quotient.mk_surjective

/-- Quotienting `R` by a subsystem of parameters preserves finite Krull dimension. -/
theorem IsSubsystemOfParameters.finiteRingKrullDim_quotient {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : FiniteRingKrullDim (R ⧸ Ideal.ofList rs) := by
  have : FiniteRingKrullDim R := hrs.finiteRingKrullDim
  have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hrs.ofList_ne_top
  refine finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨bot_lt_iff_ne_bot.mp (lt_of_lt_of_le (WithBot.bot_lt_coe 0) ringKrullDim_nonneg_of_nontrivial),
      fun htop ↦ ?_⟩
  have h := hrs.ringKrullDim_quotient_add_length; rw [htop] at h
  exact ringKrullDim_ne_top (h.symm.trans (congrArg WithBot.some (top_add (rs.length : ℕ∞))))

/-- A list system of parameters generates an `𝔪`-primary ideal. -/
theorem IsListSystemOfParameters.isMaximalPrimary_ofList {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : IsMaximalPrimary (Ideal.ofList rs) :=
  isMaximalPrimary_iff.mpr hrs.radical_ofList_eq_maximalIdeal

/-- A tuple system of parameters spans an `𝔪`-primary ideal. -/
theorem IsSystemOfParameters.isMaximalPrimary_span_range {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : IsMaximalPrimary (Ideal.span (Set.range s)) :=
  isMaximalPrimary_iff.mpr hs.radical_span_range_eq_maximalIdeal

/-- Every list system of parameters is a subsystem of parameters. -/
theorem IsListSystemOfParameters.isSubsystemOfParameters {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : IsSubsystemOfParameters R rs :=
  have : IsNoetherianRing R := hrs.isNoetherianRing
  ⟨inferInstance, fun _ hr ↦ hrs.mem_maximalIdeal hr, by
    rw [hrs.ringKrullDim_quotient_eq_zero, zero_add, hrs.length_eq_ringKrullDim]⟩
end Definitions
end IsLocalRing

namespace RingEquiv
section Congr
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
/-- Ring equivalences between local rings preserve and reflect maximal-primary ideals. -/
theorem isMaximalPrimary_map_iff (e : R ≃+* S) {I : Ideal R} :
    IsLocalRing.IsMaximalPrimary (I.map (e : R →+* S)) ↔ IsLocalRing.IsMaximalPrimary I := by
  rw [IsLocalRing.isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero,
    IsLocalRing.isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero,
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I _ e rfl)]

/-- Ring equivalences between local rings preserve and reflect subsystems of parameters. -/
theorem isSubsystemOfParameters_map_iff (e : R ≃+* S) {rs : List R} :
    IsLocalRing.IsSubsystemOfParameters S (rs.map e) ↔
      IsLocalRing.IsSubsystemOfParameters R rs := by
  have hmap : Ideal.ofList (rs.map (e : R → S)) = (Ideal.ofList rs).map (e : R →+* S) :=
    (Ideal.map_ofList (e : R →+* S) rs).symm
  rw [IsLocalRing.isSubsystemOfParameters_iff, IsLocalRing.isSubsystemOfParameters_iff,
    finiteRingKrullDim_iff_ne_bot_and_top, finiteRingKrullDim_iff_ne_bot_and_top,
    List.length_map, hmap, ← ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e rfl),
    ← ringKrullDim_eq_of_ringEquiv e]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun r _ ↦ by simp [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
end Congr
end RingEquiv

namespace IsLocalRing
open TauCeti

private lemma ringKrullDim_quotient_span_singleton_succ {S : Type*} [CommRing S]
    [IsNoetherianRing S] {x : S} (hmin : ∀ p ∈ minimalPrimes S, x ∉ p) (hx : x ∈ Ring.jacobson S) :
    ringKrullDim (S ⧸ Ideal.span {x}) + 1 = ringKrullDim S :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_notMem_minimalPrimes_of_mem_jacobson
    hmin hx

private lemma ringKrullDim_quotient_cons_eq {R : Type u} [CommRing R] (r : R) (rs : List R) :
    ringKrullDim (R ⧸ Ideal.ofList (r :: rs)) =
      ringKrullDim ((R ⧸ Ideal.ofList rs) ⧸
        Ideal.span {Ideal.Quotient.mk (Ideal.ofList rs) r}) := by
  rw [show Ideal.span {Ideal.Quotient.mk (Ideal.ofList rs) r} =
      (Ideal.span {r}).map (Ideal.Quotient.mk (Ideal.ofList rs)) by
      rw [Ideal.map_span, Set.image_singleton], Ideal.ofList_cons, sup_comm]
  exact (ringKrullDim_eq_of_ringEquiv
    (DoubleQuot.quotQuotEquivQuotSup (Ideal.ofList rs) (Ideal.span {r}))).symm

section ChevalleySamuelKrull
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (a).** Over a Noetherian local ring, a
proper ideal `I ≠ ⊤` satisfies `TFAE`: `IsMaximalPrimary I`, `ringKrullDim (R ⧸ I) = 0`,
`IsArtinianRing (R ⧸ I)`, and `∃ k : ℕ, 𝔪 ^ k ≤ I`. -/
theorem isMaximalPrimary_tfae {I : Ideal R} (hI : I ≠ ⊤) :
    List.TFAE [IsMaximalPrimary I, ringKrullDim (R ⧸ I) = 0, IsArtinianRing (R ⧸ I),
      ∃ k : ℕ, maximalIdeal R ^ k ≤ I] := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  tfae_have 1 ↔ 2 := isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero
  tfae_have 2 ↔ 3 := by
    rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero, isArtinianRing_iff_krullDimLE_zero]
  tfae_have 1 → 4 := fun hrad ↦
    Ideal.exists_pow_le_of_le_radical_of_fg (isMaximalPrimary_iff.mp hrad).ge
      (IsNoetherian.noetherian _)
  tfae_have 4 → 1 := fun ⟨k, hk⟩ ↦
    (isMaximalPrimary_maximalIdeal_pow (by
      rintro rfl; exact hI (top_le_iff.mp (by simpa using hk)))).of_le hk (le_maximalIdeal hI)
  tfae_finish

/-- Over a Noetherian local ring, a proper ideal `I ≠ ⊤` is `𝔪`-primary iff `R ⧸ I` is Artinian. -/
theorem isMaximalPrimary_iff_isArtinianRing_quotient {I : Ideal R} (hI : I ≠ ⊤) :
    IsMaximalPrimary I ↔ IsArtinianRing (R ⧸ I) := (isMaximalPrimary_tfae hI).out 1 3

/-- Over a Noetherian local ring, a proper ideal `I ≠ ⊤` is `𝔪`-primary iff `∃ k : ℕ, 𝔪 ^ k ≤ I`. -/
theorem isMaximalPrimary_iff_exists_maximalIdeal_pow_le {I : Ideal R} (hI : I ≠ ⊤) :
    IsMaximalPrimary I ↔ ∃ k : ℕ, maximalIdeal R ^ k ≤ I := (isMaximalPrimary_tfae hI).out 1 4

/-- Over a Noetherian local ring, `I` is `𝔪`-primary iff `I ≠ ⊤` and `∃ k : ℕ, 𝔪 ^ k ≤ I`. -/
theorem isMaximalPrimary_iff_ne_top_and_exists_maximalIdeal_pow_le {I : Ideal R} :
    IsMaximalPrimary I ↔ I ≠ ⊤ ∧ ∃ k : ℕ, maximalIdeal R ^ k ≤ I :=
  ⟨fun hI ↦ ⟨hI.ne_top, (isMaximalPrimary_iff_exists_maximalIdeal_pow_le hI.ne_top).mp hI⟩,
   fun ⟨hI, hk⟩ ↦ (isMaximalPrimary_iff_exists_maximalIdeal_pow_le hI).mpr hk⟩

/-- Over a Noetherian local ring, `R ⧸ I` (`I ≠ ⊤`) has dimension `0` iff it is Artinian. -/
theorem ringKrullDim_quotient_eq_zero_iff_isArtinianRing {I : Ideal R} (hI : I ≠ ⊤) :
    ringKrullDim (R ⧸ I) = 0 ↔ IsArtinianRing (R ⧸ I) := (isMaximalPrimary_tfae hI).out 2 3

/-- Over a Noetherian local ring, `ringKrullDim (R ⧸ I) = 0` (`I ≠ ⊤`) iff `∃ k, 𝔪 ^ k ≤ I`. -/
theorem ringKrullDim_quotient_eq_zero_iff_exists_maximalIdeal_pow_le {I : Ideal R} (hI : I ≠ ⊤) :
    ringKrullDim (R ⧸ I) = 0 ↔ ∃ k : ℕ, maximalIdeal R ^ k ≤ I := (isMaximalPrimary_tfae hI).out 2 4

/-- Over a Noetherian local ring, `R ⧸ I` (`I ≠ ⊤`) is Artinian iff `∃ k, 𝔪 ^ k ≤ I`. -/
theorem isArtinianRing_quotient_iff_exists_maximalIdeal_pow_le {I : Ideal R} (hI : I ≠ ⊤) :
    IsArtinianRing (R ⧸ I) ↔ ∃ k : ℕ, maximalIdeal R ^ k ≤ I := (isMaximalPrimary_tfae hI).out 3 4

/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (b).** Over a Noetherian local ring,
every `𝔪`-primary ideal `I` satisfies `ringKrullDim R ≤ I.spanFinrank`. -/
theorem ringKrullDim_le_spanFinrank_of_isMaximalPrimary {I : Ideal R} (hI : IsMaximalPrimary I) :
    ringKrullDim R ≤ I.spanFinrank := by
  have h := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank I
    ((ringJacobson_eq_maximalIdeal R).symm ▸ hI.le_maximalIdeal)
  rwa [isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero.mp hI, zero_add] at h

/-- Over a Noetherian local ring, every `S : Finset R` spanning an `𝔪`-primary ideal satisfies
`ringKrullDim R ≤ S.card`. -/
theorem ringKrullDim_le_card_of_isMaximalPrimary_span {S : Finset R}
    (hS : IsMaximalPrimary (Ideal.span (S : Set R))) : ringKrullDim R ≤ S.card := by
  have h := ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal (rs := S.toList)
    (by rw [show Ideal.ofList S.toList = Ideal.span (S : Set R) from
      congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)]; exact isMaximalPrimary_iff.mp hS)
  rwa [Finset.length_toList] at h

/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (c), subsystems.** In a Noetherian local
ring of Krull dimension `d : ℕ`, for every `k ≤ d` there exists a subsystem of parameters `rs` of
length `k` with `ringKrullDim (R ⧸ Ideal.ofList rs) = (d - k : ℕ)`. -/
theorem exists_isSubsystemOfParameters_length_eq {d k : ℕ} (hd : ringKrullDim R = d) (hk : k ≤ d) :
    ∃ rs : List R, rs.length = k ∧ IsSubsystemOfParameters R rs ∧
      ringKrullDim (R ⧸ Ideal.ofList rs) = (d - k : ℕ) := by
  induction k with
  | zero =>
    refine ⟨[], rfl, isSubsystemOfParameters_nil R, ?_⟩
    rw [Ideal.ofList_nil, Nat.sub_zero, ← hd]
    exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)
  | succ k ih =>
    obtain ⟨rs, hlen, hrs, hquot⟩ := ih (Nat.le_of_succ_le hk)
    let J := Ideal.ofList rs; let _ : IsLocalRing (R ⧸ J) := hrs.isLocalRing_quotient
    have hpos : 0 < ringKrullDim (R ⧸ J) := hquot ▸ Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
    obtain ⟨xbar, hxbar_m, -, hmin⟩ :=
      TauCeti.IsLocalRing.exists_mem_maximalIdeal_notMem_sq_notMem_minimalPrimes (R := R ⧸ J) hpos
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hxbar_m
    obtain ⟨r, hrm, rfl⟩ := hxbar_m
    have hjac : Ideal.Quotient.mk J r ∈ Ring.jacobson (R ⧸ J) := by
      rw [ringJacobson_eq_maximalIdeal (R ⧸ J),
        ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hrm
    have hdrop := ringKrullDim_quotient_span_singleton_succ hmin hjac
    rw [← ringKrullDim_quotient_cons_eq r rs, hquot,
      show (d - k : ℕ) = ((d - (k + 1) : ℕ) + 1 : ℕ) by omega, Nat.cast_succ,
      ENat.WithBot.add_one_cancel] at hdrop
    refine ⟨r :: rs, by simp [hlen], ?_, hdrop⟩
    rw [isSubsystemOfParameters_iff_of_isNoetherianRing, List.length_cons, hlen, hdrop, hd]
    exact ⟨List.forall_mem_cons.mpr ⟨hrm, fun _ hx ↦ hrs.mem_maximalIdeal hx⟩,
      by exact_mod_cast (by omega : d - (k + 1) + (k + 1) = d)⟩

/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (c), height.** In a Noetherian local ring
of Krull dimension `d : ℕ`, for every `k ≤ d` there exists `ss : List R` of length `k` in `𝔪` with
`(Ideal.ofList ss).height = k`. -/
theorem exists_list_mem_maximalIdeal_height_eq {d k : ℕ} (hd : ringKrullDim R = d) (hk : k ≤ d) :
    ∃ ss : List R, ss.length = k ∧ (∀ s ∈ ss, s ∈ maximalIdeal R) ∧
      (Ideal.ofList ss).height = k := by
  classical
  have hm_ht : (maximalIdeal R).height = d :=
    WithBot.coe_inj.mp (maximalIdeal_height_eq_ringKrullDim.trans hd)
  obtain ⟨J, hJm, hJ_rank, hJ_ht⟩ :=
    exists_spanRank_le_and_le_height_of_le_height (maximalIdeal R) k (hm_ht ▸ Nat.cast_le.mpr hk)
  have hJ_fg : J.FG := IsNoetherian.noetherian J
  have hJ_ht_le : J.height ≤ J.spanFinrank :=
    Ideal.height_le_spanFinrank J (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hJm)
  have hJ_finrank_eq : J.spanFinrank = k := le_antisymm
    (Nat.cast_le.mp ((Submodule.fg_iff_spanRank_eq_spanFinrank.mpr hJ_fg) ▸ hJ_rank))
    (ENat.natCast_le_natCast.mp (hJ_ht.trans hJ_ht_le))
  have hJ_ht_eq : J.height = k := le_antisymm (hJ_ht_le.trans (by rw [hJ_finrank_eq])) hJ_ht
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hJ_fg
  have hlist : Ideal.ofList s.toList = J :=
    (congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)).trans
      (Ideal.submodule_span_eq.symm.trans hspan)
  exact ⟨s.toList, by rw [Finset.length_toList, hcard, hJ_finrank_eq],
    fun x hx ↦ hJm (hlist ▸ Ideal.subset_span hx), by rw [hlist, hJ_ht_eq]⟩

/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (c), systems of parameters.** Every
Noetherian local ring of Krull dimension `d : ℕ` admits a list system of parameters `rs` of length
`d` with `(Ideal.ofList rs).height = d`. -/
theorem exists_isListSystemOfParameters_of_ringKrullDim_eq {d : ℕ} (hd : ringKrullDim R = d) :
    ∃ rs : List R, rs.length = d ∧ IsListSystemOfParameters R rs ∧
      (Ideal.ofList rs).height = d := by
  obtain ⟨rs, hlen, -, hquot⟩ := exists_isSubsystemOfParameters_length_eq hd le_rfl
  rw [Nat.sub_self, Nat.cast_zero] at hquot
  have hprim : IsMaximalPrimary (Ideal.ofList rs) :=
    isMaximalPrimary_iff_ringKrullDim_quotient_eq_zero.mpr hquot
  exact ⟨rs, hlen, (isListSystemOfParameters_iff_ofList rs).mpr
    ⟨inferInstance, isMaximalPrimary_iff.mp hprim, by rw [hlen, hd]⟩,
    WithBot.coe_inj.mp (hprim.coe_height_eq_ringKrullDim.trans hd)⟩

variable (R) in
/-- **Chevalley–Samuel–Krull Local Dimension Theorem, Part (d).** Over a Noetherian local ring,
`ringKrullDim R` equals the minimum of `Submodule.spanFinrank I` over all `𝔪`-primary ideals `I`. -/
theorem ringKrullDim_eq_sInf_spanFinrank_isMaximalPrimary :
    ringKrullDim R =
      (sInf (Submodule.spanFinrank '' {I : Ideal R | IsMaximalPrimary I}) : ℕ) := by
  let S : Set ℕ := Submodule.spanFinrank '' {I : Ideal R | IsMaximalPrimary I}
  obtain ⟨I, hI, hI_eq⟩ := Nat.sInf_mem ((setOf_isMaximalPrimary_nonempty R).image _)
  refine le_antisymm (hI_eq ▸ ringKrullDim_le_spanFinrank_of_isMaximalPrimary hI) ?_
  obtain ⟨rs, hrs⟩ := exists_isListSystemOfParameters R
  have hmem : (Ideal.ofList rs).spanFinrank ∈ S :=
    ⟨Ideal.ofList rs, hrs.isMaximalPrimary_ofList, rfl⟩
  rw [← hrs.length_eq_ringKrullDim]
  exact Nat.cast_le.mpr ((Nat.sInf_le hmem).trans (Submodule.spanFinrank_span_list_le_length rs))
end ChevalleySamuelKrull

section ParameterCalculus
variable {R : Type u} [CommRing R] [IsLocalRing R]
/-- Subsystems of parameters are invariant under arbitrary list permutations. -/
theorem IsSubsystemOfParameters.perm {rs₁ rs₂ : List R} (h : rs₁.Perm rs₂) :
    IsSubsystemOfParameters R rs₁ ↔ IsSubsystemOfParameters R rs₂ := by
  have hspan : Ideal.ofList rs₁ = Ideal.ofList rs₂ :=
    congrArg Ideal.span (Set.ext fun _ ↦ h.mem_iff)
  rw [isSubsystemOfParameters_iff, isSubsystemOfParameters_iff, hspan, h.length_eq]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun hm r hr ↦ hm r (h.mem_iff.mpr hr), fun hm r hr ↦ hm r (h.mem_iff.mp hr)⟩

/-- Every subsystem of parameters `rs` has `(rs.length : WithBot ℕ∞) ≤ ringKrullDim R`. -/
theorem IsSubsystemOfParameters.length_le_ringKrullDim {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : (rs.length : WithBot ℕ∞) ≤ ringKrullDim R := by
  have : Nontrivial (R ⧸ Ideal.ofList rs) := Ideal.Quotient.nontrivial_iff.mpr hrs.ofList_ne_top
  exact (zero_add (rs.length : WithBot ℕ∞)).symm.trans_le
    ((add_le_add_left ringKrullDim_nonneg_of_nontrivial _).trans_eq
      hrs.ringKrullDim_quotient_add_length)

/-- **Quotient step for subsystems of parameters.** Given `hrs : IsSubsystemOfParameters R rs`,
`rs ++ ss` is a subsystem of parameters of `R` iff `ss.map mk` is one of `R ⧸ Ideal.ofList rs`. -/
theorem isSubsystemOfParameters_append_iff {rs ss : List R}
    (hrs : IsSubsystemOfParameters R rs) [IsLocalRing (R ⧸ Ideal.ofList rs)] :
    IsSubsystemOfParameters R (rs ++ ss) ↔
      IsSubsystemOfParameters (R ⧸ Ideal.ofList rs)
        (ss.map (Ideal.Quotient.mk (Ideal.ofList rs))) := by
  let J := Ideal.ofList rs; let π := Ideal.Quotient.mk J
  have : FiniteRingKrullDim R := hrs.finiteRingKrullDim
  have : FiniteRingKrullDim (R ⧸ J) := hrs.finiteRingKrullDim_quotient
  have : IsLocalHom π := .of_surjective π Ideal.Quotient.mk_surjective
  have hmem_ss : (∀ y ∈ ss.map π, y ∈ maximalIdeal (R ⧸ J)) ↔ ∀ s ∈ ss, s ∈ maximalIdeal R := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun s _ ↦ by rw [← Ideal.mem_comap, maximalIdeal_comap]
  have hmem_app : (∀ x ∈ rs ++ ss, x ∈ maximalIdeal R) ↔ ∀ s ∈ ss, s ∈ maximalIdeal R := by
    simp only [List.mem_append, or_imp, forall_and]
    exact and_iff_right fun _ hr ↦ hrs.mem_maximalIdeal hr
  have hquot : (R ⧸ J) ⧸ Ideal.ofList (ss.map π) ≃+* R ⧸ Ideal.ofList (rs ++ ss) := by
    rw [← Ideal.map_ofList, Ideal.ofList_append]
    exact DoubleQuot.quotQuotEquivQuotSup J (Ideal.ofList ss)
  rw [isSubsystemOfParameters_iff_of_finiteRingKrullDim,
    isSubsystemOfParameters_iff_of_finiteRingKrullDim, hmem_app, hmem_ss,
    ringKrullDim_eq_of_ringEquiv hquot, List.length_map, List.length_append,
    ← hrs.ringKrullDim_quotient_add_length, Nat.cast_add, add_comm (rs.length : WithBot ℕ∞),
    ← add_assoc, ENat.WithBot.add_natCast_cancel]

/-- Every list system of parameters `rs` generates an ideal of height `rs.length`. -/
theorem IsListSystemOfParameters.height_ofList {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : (Ideal.ofList rs).height = rs.length :=
  WithBot.coe_inj.mp
    (hrs.isMaximalPrimary_ofList.coe_height_eq_ringKrullDim.trans hrs.length_eq_ringKrullDim.symm)

/-- Every list system of parameters `rs` satisfies `(Ideal.ofList rs).spanFinrank = rs.length`. -/
theorem IsListSystemOfParameters.spanFinrank_ofList {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : (Ideal.ofList rs).spanFinrank = rs.length := by
  have : IsNoetherianRing R := hrs.isNoetherianRing
  refine le_antisymm (Submodule.spanFinrank_span_list_le_length rs) ?_
  have hle := ringKrullDim_le_spanFinrank_of_isMaximalPrimary hrs.isMaximalPrimary_ofList
  rw [← hrs.length_eq_ringKrullDim] at hle; exact_mod_cast hle
end ParameterCalculus
end IsLocalRing

namespace List.Perm
/-- Permuting a list preserves and reflects `IsLocalRing.IsSubsystemOfParameters`. -/
theorem isSubsystemOfParameters_iff {R : Type u} [CommRing R] [IsLocalRing R] {rs₁ rs₂ : List R}
    (h : rs₁.Perm rs₂) :
    IsLocalRing.IsSubsystemOfParameters R rs₁ ↔ IsLocalRing.IsSubsystemOfParameters R rs₂ :=
  IsLocalRing.IsSubsystemOfParameters.perm h
end List.Perm

namespace IsLocalRing
private lemma exists_ringKrullDim_eq_natCast (S : Type*) [CommRing S] [FiniteRingKrullDim S] :
    ∃ d : ℕ, ringKrullDim S = d := by
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot (R := S))
  have he_top : e ≠ ⊤ := fun h ↦ ringKrullDim_ne_top (he.symm.trans (congrArg WithBot.some h))
  exact ⟨e.toNat, he.symm.trans (congrArg WithBot.some (ENat.natCast_toNat he_top).symm)⟩

private lemma ringKrullDim_le_quotient_ofList_add_length {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] (ts : List S) (hts : ∀ t ∈ ts, t ∈ maximalIdeal S) :
    ringKrullDim S ≤ ringKrullDim (S ⧸ Ideal.ofList ts) + ts.length := by
  have h := Module.supportDim_le_supportDim_quotient_add_length (R := S) (M := S) ts hts
  rwa [Module.supportDim_self_eq_ringKrullDim, smul_eq_mul, Ideal.mul_top,
    Module.supportDim_quotient_eq_ringKrullDim] at h

section NoetherianCalculus
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
/-- **System of parameters characterization.** For `rs` of length `ringKrullDim R` in a Noetherian
local ring `(R, 𝔪)`, `IsListSystemOfParameters R rs`, `IsSubsystemOfParameters R rs`, and
`(∀ r ∈ rs, r ∈ 𝔪) ∧ ringKrullDim (R ⧸ Ideal.ofList rs) = 0` are equivalent. -/
theorem isListSystemOfParameters_tfae {rs : List R}
    (hlen : (rs.length : WithBot ℕ∞) = ringKrullDim R) :
    List.TFAE [IsListSystemOfParameters R rs, IsSubsystemOfParameters R rs,
      (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ ringKrullDim (R ⧸ Ideal.ofList rs) = 0] := by
  tfae_have 1 ↔ 3 := by
    rw [isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero, ← and_assoc, and_iff_left hlen]
  tfae_have 2 ↔ 3 := by
    rw [isSubsystemOfParameters_iff_of_isNoetherianRing, ← hlen]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ ENat.WithBot.add_natCast_cancel.mp (h.trans (zero_add _).symm),
       fun h ↦ by rw [h, zero_add]⟩
  tfae_finish

/-- Over a Noetherian local ring `R`, `rs` is a list system of parameters iff it is a subsystem of
parameters of length `ringKrullDim R`. -/
theorem isListSystemOfParameters_iff_isSubsystemOfParameters_and_length_eq (rs : List R) :
    IsListSystemOfParameters R rs ↔
      IsSubsystemOfParameters R rs ∧ (rs.length : WithBot ℕ∞) = ringKrullDim R :=
  ⟨fun h ↦ ⟨h.isSubsystemOfParameters, h.length_eq_ringKrullDim⟩,
   fun ⟨h, hlen⟩ ↦ ((isListSystemOfParameters_tfae hlen).out 2 1).mp h⟩

/-- **Quotient step for list systems of parameters.** Given `hrs : IsSubsystemOfParameters R rs`,
`rs ++ ss` is a list system of parameters of `R` iff `ss.map mk` is one of `R ⧸ Ideal.ofList rs`. -/
theorem isListSystemOfParameters_append_iff {rs ss : List R}
    (hrs : IsSubsystemOfParameters R rs) [IsLocalRing (R ⧸ Ideal.ofList rs)] :
    IsListSystemOfParameters R (rs ++ ss) ↔
      IsListSystemOfParameters (R ⧸ Ideal.ofList rs)
        (ss.map (Ideal.Quotient.mk (Ideal.ofList rs))) := by
  rw [isListSystemOfParameters_iff_isSubsystemOfParameters_and_length_eq,
    isListSystemOfParameters_iff_isSubsystemOfParameters_and_length_eq,
    isSubsystemOfParameters_append_iff hrs, List.length_append, List.length_map,
    ← hrs.ringKrullDim_quotient_add_length, Nat.cast_add, add_comm (rs.length : WithBot ℕ∞),
    ENat.WithBot.add_natCast_cancel]

/-- Every prefix `rs₁` of a subsystem of parameters `rs₁ ++ rs₂` of a Noetherian local ring is
again a subsystem of parameters. -/
theorem IsSubsystemOfParameters.of_append_left {rs₁ rs₂ : List R}
    (h : IsSubsystemOfParameters R (rs₁ ++ rs₂)) : IsSubsystemOfParameters R rs₁ := by
  have hmem₁ (r : R) (hr : r ∈ rs₁) := h.mem_maximalIdeal (List.mem_append_left rs₂ hr)
  have hmem₂ (r : R) (hr : r ∈ rs₂) := h.mem_maximalIdeal (List.mem_append_right rs₁ hr)
  let J₁ := Ideal.ofList rs₁
  have : Nontrivial (R ⧸ J₁) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.span_le.mpr hmem₁))
  let _ : IsLocalRing (R ⧸ J₁) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let π := Ideal.Quotient.mk J₁
  have hmem₂' : ∀ y ∈ rs₂.map π, y ∈ maximalIdeal (R ⧸ J₁) := by
    intro y hy; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (hmem₂ r hr)
  have hquot : (R ⧸ J₁) ⧸ Ideal.ofList (rs₂.map π) ≃+* R ⧸ Ideal.ofList (rs₁ ++ rs₂) := by
    rw [← Ideal.map_ofList, Ideal.ofList_append]
    exact DoubleQuot.quotQuotEquivQuotSup J₁ (Ideal.ofList rs₂)
  have hle₂ : ringKrullDim (R ⧸ J₁) ≤
      ringKrullDim (R ⧸ Ideal.ofList (rs₁ ++ rs₂)) + rs₂.length := by
    simpa [List.length_map, ringKrullDim_eq_of_ringEquiv hquot] using
      ringKrullDim_le_quotient_ofList_add_length (rs₂.map π) hmem₂'
  rw [isSubsystemOfParameters_iff_of_isNoetherianRing]
  refine ⟨hmem₁, le_antisymm ((add_le_add_left hle₂ _).trans_eq ?_)
    (ringKrullDim_le_quotient_ofList_add_length rs₁ hmem₁)⟩
  rw [add_assoc, add_comm (rs₂.length : WithBot ℕ∞), ← Nat.cast_add, ← List.length_append,
    h.ringKrullDim_quotient_add_length]

/-- Every prefix `rs.take i` of a subsystem of parameters `rs` of a Noetherian local ring is again
a subsystem of parameters. -/
theorem IsSubsystemOfParameters.take {rs : List R} (h : IsSubsystemOfParameters R rs) (i : ℕ) :
    IsSubsystemOfParameters R (rs.take i) := by
  have h' : IsSubsystemOfParameters R (rs.take i ++ rs.drop i) := by rwa [List.take_append_drop]
  exact h'.of_append_left

/-- **Completion of subsystems of parameters.** Every subsystem of parameters `rs` of a Noetherian
local ring extends to a full list system of parameters `rs ++ ss`. -/
theorem IsSubsystemOfParameters.exists_append_isListSystemOfParameters {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) :
    ∃ ss : List R, IsListSystemOfParameters R (rs ++ ss) := by
  let J := Ideal.ofList rs; let _ : IsLocalRing (R ⧸ J) := hrs.isLocalRing_quotient
  obtain ⟨ts, hts⟩ := exists_isListSystemOfParameters (R ⧸ J)
  let ss := ts.map (Function.surjInv (Ideal.Quotient.mk_surjective (I := J)))
  have hmap : ss.map (Ideal.Quotient.mk J) = ts := by
    simp [ss, List.map_map, Function.comp_def, Function.surjInv_eq Ideal.Quotient.mk_surjective]
  exact ⟨ss, (isListSystemOfParameters_append_iff hrs).mpr (hmap ▸ hts)⟩

private lemma height_ofList_of_forall_isPrime_height_add {rs : List R}
    (hrs : IsSubsystemOfParameters R rs)
    (hdim : ∀ (p : Ideal R) [p.IsPrime],
      (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) = ringKrullDim R) :
    (Ideal.ofList rs).height = rs.length := by
  let J := Ideal.ofList rs
  refine le_antisymm ((Ideal.height_le_spanFinrank J hrs.ofList_ne_top).trans
    (Nat.cast_le.mpr (Submodule.spanFinrank_span_list_le_length rs))) ?_
  rw [Ideal.height_eq_inf_minimalPrimes J]; refine le_iInf₂ fun p hp ↦ ?_
  have : p.IsPrime := hp.isPrime
  have : FiniteRingKrullDim (R ⧸ J) := hrs.finiteRingKrullDim_quotient
  obtain ⟨qdim, hqdim⟩ := exists_ringKrullDim_eq_natCast (R ⧸ J)
  have hle_quot := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hp.1.2)
    (Ideal.Quotient.factor_surjective hp.1.2)
  have hineq : (rs.length : WithBot ℕ∞) + qdim ≤ p.height + qdim := by
    rw [add_comm, ← hqdim, hrs.ringKrullDim_quotient_add_length, ← hdim p]
    exact add_le_add_right hle_quot _
  obtain ⟨ph, hph⟩ : ∃ ph : ℕ, p.height = ph :=
    ⟨p.height.toNat, (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm⟩
  rw [hph] at hineq ⊢; norm_cast at hineq ⊢; omega

/-- **Height equality in catenary equidimensional local rings (minimal-prime form).** Over a
catenary Noetherian local ring `R` in which `ringKrullDim (R ⧸ q) = ringKrullDim R` for every
minimal prime `q`, every subsystem of parameters `rs` has `(Ideal.ofList rs).height = rs.length`. -/
theorem IsSubsystemOfParameters.height_ofList_of_isCatenary_of_forall_minimalPrimes
    [TauCeti.Excellence.IsCatenary R]
    (hequi : ∀ q ∈ minimalPrimes R, ringKrullDim (R ⧸ q) = ringKrullDim R)
    {rs : List R} (hrs : IsSubsystemOfParameters R rs) :
    (Ideal.ofList rs).height = rs.length := by
  refine height_ofList_of_forall_isPrime_height_add hrs fun p _ ↦ ?_
  obtain ⟨q, hq, hqp, hht_pq⟩ := Ideal.exists_mem_minimalPrimes_height_map_quotientMk_eq p
  have hcat := (TauCeti.Excellence.isCatenary_iff_height_add_of_isNoetherianRing.mp inferInstance)
    ⟨q, hq.1.1⟩ ⟨p, inferInstance⟩ ⟨maximalIdeal R, inferInstance⟩ hqp
    (le_maximalIdeal Ideal.IsPrime.ne_top')
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  let _ : IsLocalRing (R ⧸ p) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Nontrivial (R ⧸ q) := Ideal.Quotient.nontrivial_iff.mpr hq.1.1.ne_top
  let _ : IsLocalRing (R ⧸ q) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hcat' : (((maximalIdeal R).map (Ideal.Quotient.mk q)).height : WithBot ℕ∞) =
      (p.map (Ideal.Quotient.mk q)).height +
        ((maximalIdeal R).map (Ideal.Quotient.mk p)).height := by exact_mod_cast hcat
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    maximalIdeal_height_eq_ringKrullDim, hequi q hq, hht_pq,
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    maximalIdeal_height_eq_ringKrullDim] at hcat'
  exact hcat'.symm

/-- **Height equality in catenary pure-dimensional local rings.** Over a catenary Noetherian local
ring `R` with `IsPureDimensional d (PrimeSpectrum R)`, every subsystem of parameters `rs` satisfies
`(Ideal.ofList rs).height = rs.length`. -/
theorem IsSubsystemOfParameters.height_ofList_of_isCatenary_of_isPureDimensional
    [TauCeti.Excellence.IsCatenary R] {d : ℕ}
    (hpure : TauCeti.IsPureDimensional d (PrimeSpectrum R))
    {rs : List R} (hrs : IsSubsystemOfParameters R rs) :
    (Ideal.ofList rs).height = rs.length := by
  have hpure' := TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure
  obtain ⟨⟨q₀, hq₀⟩⟩ := Ideal.nonempty_minimalPrimes (bot_ne_top : (⊥ : Ideal R) ≠ ⊤)
  have hR_dim : ringKrullDim R = d := by
    rw [ringKrullDim_eq_iSup_minimalPrimes]
    exact le_antisymm (iSup₂_le fun q hq ↦ (hpure' q hq).le)
      ((hpure' q₀ hq₀).symm.trans_le (le_iSup₂ (f := fun q _ ↦ ringKrullDim (R ⧸ q)) q₀ hq₀))
  exact hrs.height_ofList_of_isCatenary_of_forall_minimalPrimes fun q hq ↦
    (hpure' q hq).trans hR_dim.symm

/-- **Cohen–Macaulay parameter equivalence.** Over a Noetherian local ring `(R, 𝔪)`,
`TauCeti.Ring.IsCohenMacaulay R`, every list system of parameters being `R`-regular, and existence
of an `R`-regular list system of parameters are equivalent. -/
theorem isCohenMacaulay_tfae :
    List.TFAE [TauCeti.Ring.IsCohenMacaulay R,
      ∀ rs : List R, IsListSystemOfParameters R rs → RingTheory.Sequence.IsRegular R rs,
      ∃ rs : List R, IsListSystemOfParameters R rs ∧ RingTheory.Sequence.IsRegular R rs] := by
  tfae_have 1 → 2 := fun hCM rs hrs ↦
    (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp hCM).isRegular_of_le_radical
      (fun _ hr ↦ hrs.mem_maximalIdeal hr)
      (hrs.radical_ofList_eq_maximalIdeal ▸ Ideal.radical_mono le_sup_left)
      (Module.supportDim_self_eq_ringKrullDim (R := R) ▸ hrs.length_eq_ringKrullDim)
  tfae_have 2 → 3 := fun hall ↦
    let ⟨rs, hrs⟩ := exists_isListSystemOfParameters R; ⟨rs, hrs, hall rs hrs⟩
  tfae_have 3 → 1 := fun ⟨rs, hrs, hreg⟩ ↦ by
    rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
      Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
      ← hrs.length_eq_ringKrullDim]
    exact WithBot.coe_le_coe.mpr
      (le_add_self.trans_eq (depth_add_length_eq_depth_of_isRegular (M := R) rs hreg))
  tfae_finish

/-- A Noetherian local ring is Cohen–Macaulay iff every list system of parameters is regular. -/
theorem isCohenMacaulay_iff_forall_isListSystemOfParameters_isRegular :
    TauCeti.Ring.IsCohenMacaulay R ↔
      ∀ rs : List R, IsListSystemOfParameters R rs → RingTheory.Sequence.IsRegular R rs :=
  isCohenMacaulay_tfae.out 1 2

/-- A Noetherian local ring is Cohen–Macaulay iff it has a regular list system of parameters. -/
theorem isCohenMacaulay_iff_exists_isListSystemOfParameters_isRegular :
    TauCeti.Ring.IsCohenMacaulay R ↔
      ∃ rs : List R, IsListSystemOfParameters R rs ∧ RingTheory.Sequence.IsRegular R rs :=
  isCohenMacaulay_tfae.out 1 3

/-- **Regular local ring parameter characterization.** A Noetherian local ring `(R, 𝔪)` is regular
if and only if `𝔪` is generated by a list system of parameters. -/
theorem isRegularLocalRing_iff_exists_isListSystemOfParameters_span_eq : IsRegularLocalRing R ↔
    ∃ rs : List R, IsListSystemOfParameters R rs ∧ Ideal.ofList rs = maximalIdeal R := by
  classical
  refine ⟨fun _ ↦ ?_, fun ⟨rs, hrs, hspan⟩ ↦ IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R
    (by rw [← hspan, hrs.spanFinrank_ofList, hrs.length_eq_ringKrullDim])⟩
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hlist : Ideal.ofList s.toList = maximalIdeal R :=
    (congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)).trans
      (Ideal.submodule_span_eq.symm.trans hspan)
  exact ⟨s.toList, IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal hlist
    (by rw [Finset.length_toList, hcard]), hlist⟩
end NoetherianCalculus

section CohenMacaulayCalculus
variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
/-- Over a Cohen–Macaulay local ring, every list system of parameters is `R`-regular. -/
theorem IsListSystemOfParameters.isRegular {rs : List R} (hrs : IsListSystemOfParameters R rs) :
    RingTheory.Sequence.IsRegular R rs :=
  isCohenMacaulay_iff_forall_isListSystemOfParameters_isRegular.mp inferInstance rs hrs

/-- Over a Cohen–Macaulay local ring, every subsystem of parameters `rs` has
`(Ideal.ofList rs).height = rs.length`. -/
theorem IsSubsystemOfParameters.height_ofList_of_isCohenMacaulay {rs : List R}
    (hrs : IsSubsystemOfParameters R rs) : (Ideal.ofList rs).height = rs.length :=
  height_ofList_of_forall_isPrime_height_add hrs fun p _ ↦
    (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp
      inferInstance).height_add_ringKrullDim_quotient p
end CohenMacaulayCalculus

section DiscreteValuationWitness
variable (p : ℕ) [Fact p.Prime]
/-- In `ℤ_(p)` (`p` prime), `[algebraMap ℤ _ p]` generates the maximal ideal `p ℤ_(p)`. -/
theorem ofList_singleton_prime_localization_eq_maximalIdeal :
    Ideal.ofList [algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p] =
      maximalIdeal (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  rw [Ideal.ofList_singleton, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span,
    Set.image_singleton, map_natCast]

private lemma prime_mem_nonZeroDivisors_localization :
    algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p ∈
      nonZeroDivisors (Localization.AtPrime (Ideal.span {(p : ℤ)})) := by
  have hinj : Function.Injective (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))) :=
    IsLocalization.injective _ (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)}))
  exact mem_nonZeroDivisors_of_ne_zero
    (by simpa using hinj.ne (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- For every prime `p`, `ℤ_(p)` is a regular local ring. -/
theorem isRegularLocalRing_prime_localization :
    IsRegularLocalRing (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
  TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
    (prime_mem_nonZeroDivisors_localization p)
    ((ofList_singleton_prime_localization_eq_maximalIdeal p).symm.trans (Ideal.ofList_singleton _))

/-- For every prime `p`, `ℤ_(p)` has Krull dimension `1`. -/
theorem ringKrullDim_prime_localization :
    ringKrullDim (Localization.AtPrime (Ideal.span {(p : ℤ)})) = 1 := by
  let R := Localization.AtPrime (Ideal.span {(p : ℤ)})
  have hmax : maximalIdeal R = Ideal.span {algebraMap ℤ R p} :=
    (ofList_singleton_prime_localization_eq_maximalIdeal p).symm.trans (Ideal.ofList_singleton _)
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (prime_mem_nonZeroDivisors_localization p) (hmax ▸ Ideal.mem_span_singleton_self _)
  rw [← hmax, ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal R)),
    zero_add] at h
  exact h.symm

/-- In `ℤ_(p)` (`p` prime), `[algebraMap ℤ _ p]` is a list system of parameters of length `1`. -/
theorem isListSystemOfParameters_singleton_prime_localization :
    IsListSystemOfParameters (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      [algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p] := by
  let _ := isRegularLocalRing_prime_localization p
  exact IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal
    (ofList_singleton_prime_localization_eq_maximalIdeal p) <| by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal
        (R := Localization.AtPrime (Ideal.span {(p : ℤ)}))
      rw [ringKrullDim_prime_localization p] at h; exact_mod_cast h.ge

/-- In `ℤ_(p)` (`p` prime), `[algebraMap ℤ _ p]` is a regular sequence of length `1`. -/
theorem isRegular_singleton_prime_localization :
    RingTheory.Sequence.IsRegular (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      [algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) p] := by
  let _ := isRegularLocalRing_prime_localization p
  let _ : TauCeti.Ring.IsCohenMacaulay (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr TauCeti.IsRegularLocalRing.isCohenMacaulay
  exact (isListSystemOfParameters_singleton_prime_localization p).isRegular

/-- Non-vacuity witness: `⊥` in `ℤ_(p)` (`p` prime) is not maximal-primary. -/
theorem not_isMaximalPrimary_bot_prime_localization :
    ¬ IsMaximalPrimary (⊥ : Ideal (Localization.AtPrime (Ideal.span {(p : ℤ)}))) := by
  let _ := isRegularLocalRing_prime_localization p
  let _ : IsDomain (Localization.AtPrime (Ideal.span {(p : ℤ)})) :=
    TauCeti.IsRegularLocalRing.isDomain
  rw [isMaximalPrimary_iff, (Ideal.isPrime_bot (α := Localization.AtPrime _)).radical]; intro hbot
  have hp := (isListSystemOfParameters_singleton_prime_localization p).mem_maximalIdeal
    (List.mem_singleton.mpr rfl)
  rw [← hbot, Submodule.mem_bot] at hp
  exact nonZeroDivisors.ne_zero (prime_mem_nonZeroDivisors_localization p) hp

/-- Non-vacuity witness: `[0]` is not a subsystem of parameters of `ℤ_(p)`. -/
theorem not_isSubsystemOfParameters_zero_prime_localization :
    ¬ IsSubsystemOfParameters (Localization.AtPrime (Ideal.span {(p : ℤ)})) [0] := fun h ↦ by
  have hq := h.ringKrullDim_quotient_add_length
  rw [show Ideal.ofList ([0] : List (Localization.AtPrime (Ideal.span {(p : ℤ)}))) = ⊥ by simp,
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    ringKrullDim_prime_localization p, List.length_singleton] at hq
  norm_cast at hq

/-- Non-vacuity witness: `[0]` is not a list system of parameters of `ℤ_(p)`. -/
theorem not_isListSystemOfParameters_zero_prime_localization :
    ¬ IsListSystemOfParameters (Localization.AtPrime (Ideal.span {(p : ℤ)})) [0] :=
  fun h ↦ not_isSubsystemOfParameters_zero_prime_localization p h.isSubsystemOfParameters
end DiscreteValuationWitness

noncomputable section NodalAndEmbeddedWitnesses
open MvPolynomial
/-- The maximal ideal `(X̄₀, X̄₁)` at the node of `NodeAlgebra k 0 = k[X₀, X₁] ⧸ (X₀ X₁)`. -/
def nodalOriginIdeal (k : Type u) [Field k] : Ideal (TauCeti.NodeAlgebra k 0) :=
  ((maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map
    (TauCeti.NodeAlgebra.mk (0 : k))

/-- Definitional unfolding of `nodalOriginIdeal`. -/
theorem nodalOriginIdeal_def (k : Type u) [Field k] :
    nodalOriginIdeal k = ((maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map
      (TauCeti.NodeAlgebra.mk (0 : k)) := rfl

/-- The preimage of `nodalOriginIdeal k` in `MvPolynomial (Fin 2) k` is the origin ideal
`(maximalIdeal k).comap constantCoeff`. -/
@[simp, grind =] theorem comap_mk_nodalOriginIdeal (k : Type u) [Field k] :
    (nodalOriginIdeal k).comap (TauCeti.NodeAlgebra.mk (0 : k) : MvPolynomial (Fin 2) k →+* _) =
      (maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
  let q : MvPolynomial (Fin 2) k →+* TauCeti.NodeAlgebra k 0 := TauCeti.NodeAlgebra.mk (0 : k)
  rw [show nodalOriginIdeal k = ((maximalIdeal k).comap constantCoeff).map q from rfl,
    Ideal.comap_map_of_surjective' q (TauCeti.NodeAlgebra.mk_surjective 0)]
  rw [show RingHom.ker q = Ideal.span {X 0 * X 1 - C (0 : k)} from TauCeti.NodeAlgebra.ker_mk 0,
    sup_eq_left, Ideal.span_singleton_le_iff_mem]
  exact TauCeti.X_mul_X_sub_C_mem_comap_maximalIdeal (zero_mem _)

/-- The nodal origin ideal `(X̄₀, X̄₁)` of `NodeAlgebra k 0` is maximal. -/
instance instIsMaximalNodalOriginIdeal (k : Type u) [Field k] :
    (nodalOriginIdeal k).IsMaximal :=
  TauCeti.isMaximal_map_quotient_X_mul_X_sub_C (zero_mem (maximalIdeal k))

/-- Over any field `k`, `(NodeAlgebra k 0)_(X₀, X₁)` is Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_nodalOriginIdeal (k : Type u) [Field k] :
    TauCeti.Ring.IsCohenMacaulay (Localization.AtPrime (nodalOriginIdeal k)) := by
  have : TauCeti.Ring.IsCohenMacaulay k := TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  have : TauCeti.Ring.IsCohenMacaulay (TauCeti.NodeAlgebra k 0) :=
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isCohenMacaulay (n := 1) (R := k)
  exact TauCeti.Ring.IsCohenMacaulay.of_isLocalization (nodalOriginIdeal k).primeCompl _

/-- Over any field `k`, `(NodeAlgebra k 0)_(X₀, X₁)` has Krull dimension `1`. -/
theorem ringKrullDim_localization_nodalOriginIdeal (k : Type u) [Field k] :
    ringKrullDim (Localization.AtPrime (nodalOriginIdeal k)) = 1 := by
  let _ : (((maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map
      (TauCeti.NodeAlgebra.mk (0 : k) :
        MvPolynomial (Fin 2) k →+* TauCeti.NodeAlgebra k 0)).IsPrime :=
    (instIsMaximalNodalOriginIdeal k).isPrime
  have h := TauCeti.ringKrullDim_localization_quotient_X_mul_X_sub_C (R := k) (0 : k)
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h; exact h

/-- In `(NodeAlgebra k 0)_(X₀, X₁)`, `[X̄₀ + X̄₁]` is a list system of parameters of length `1`. -/
theorem isListSystemOfParameters_add_localization_nodalOriginIdeal (k : Type u) [Field k] :
    IsListSystemOfParameters (Localization.AtPrime (nodalOriginIdeal k))
      [algebraMap _ (Localization.AtPrime (nodalOriginIdeal k))
        (TauCeti.NodeAlgebra.coord (0 : k) 0 + TauCeti.NodeAlgebra.coord 0 1)] := by
  let _ := isCohenMacaulay_localization_nodalOriginIdeal k
  let R := Localization.AtPrime (nodalOriginIdeal k)
  let r := algebraMap _ R (TauCeti.NodeAlgebra.coord (0 : k) 0 + TauCeti.NodeAlgebra.coord 0 1)
  have hrm : r ∈ maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.mem_map_of_mem _ (add_mem ?_ ?_) <;>
      · rw [← TauCeti.NodeAlgebra.mk_X]
        exact Ideal.mem_map_of_mem _ (by simp [maximalIdeal_eq_bot])
  have hnzd : r ∈ nonZeroDivisors R :=
    IsLocalization.nonZeroDivisors_le_comap (nodalOriginIdeal k).primeCompl R <| by
      rw [TauCeti.NodeAlgebra.mem_nonZeroDivisors_iff_branchMap]; simp [Polynomial.X_ne_zero]
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    hnzd hrm
  rw [ringKrullDim_localization_nodalOriginIdeal k, ← Ideal.ofList_singleton] at hdim
  exact (isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero [r]).mpr
    ⟨by simpa using hrm, ENat.WithBot.add_one_cancel.mp (hdim.trans (zero_add 1).symm),
      (ringKrullDim_localization_nodalOriginIdeal k).symm⟩

/-- In `(NodeAlgebra k 0)_(X₀, X₁)`, `[X̄₀ + X̄₁]` is a regular sequence. -/
theorem isRegular_add_localization_nodalOriginIdeal (k : Type u) [Field k] :
    RingTheory.Sequence.IsRegular (Localization.AtPrime (nodalOriginIdeal k))
      [algebraMap _ (Localization.AtPrime (nodalOriginIdeal k))
        (TauCeti.NodeAlgebra.coord (0 : k) 0 + TauCeti.NodeAlgebra.coord 0 1)] := by
  let _ := isCohenMacaulay_localization_nodalOriginIdeal k
  exact (isListSystemOfParameters_add_localization_nodalOriginIdeal k).isRegular

/-- The maximal ideal of `(NodeAlgebra k 0)_(X₀, X₁)` has `spanFinrank = 2`. -/
theorem spanFinrank_maximalIdeal_localization_nodalOriginIdeal (k : Type u) [Field k] :
    (maximalIdeal (Localization.AtPrime (nodalOriginIdeal k))).spanFinrank = 2 := by
  let _ : (((maximalIdeal k).comap (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map
      (TauCeti.NodeAlgebra.mk (0 : k) :
        MvPolynomial (Fin 2) k →+* TauCeti.NodeAlgebra k 0)).IsPrime :=
    (instIsMaximalNodalOriginIdeal k).isPrime
  have h := TauCeti.spanFinrank_maximalIdeal_localization_quotient_X_mul_X_sub_C (R := k) (0 : k)
    (zero_mem _)
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h; exact_mod_cast h

/-- Separation witness: `(NodeAlgebra k 0)_(X₀, X₁)` is Cohen–Macaulay of dimension `1` but not a
regular local ring (`spanFinrank 𝔪 = 2 > 1`). -/
theorem not_isRegularLocalRing_localization_nodalOriginIdeal (k : Type u) [Field k] :
    ¬ IsRegularLocalRing (Localization.AtPrime (nodalOriginIdeal k)) := by
  let _ := isCohenMacaulay_localization_nodalOriginIdeal k
  rw [isRegularLocalRing_iff, spanFinrank_maximalIdeal_localization_nodalOriginIdeal k,
    ringKrullDim_localization_nodalOriginIdeal k]; norm_cast

/-- The coordinate algebra `k[X₀, X₁] ⧸ (X₀², X₀ X₁)` over a field `k`. -/
abbrev EmbeddedPlaneAlgebra (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k))

/-- The maximal ideal `(X̄₀, X̄₁)` at the embedded origin of `k[X₀, X₁] ⧸ (X₀², X₀ X₁)`. -/
def embeddedOriginIdeal (k : Type u) [Field k] : Ideal (EmbeddedPlaneAlgebra k) :=
  (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map (Ideal.Quotient.mk _)

/-- Definitional unfolding of `embeddedOriginIdeal`. -/
theorem embeddedOriginIdeal_def (k : Type u) [Field k] :
    embeddedOriginIdeal k =
      (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)).map (Ideal.Quotient.mk _) := rfl

private lemma span_embedded_le_ker_constantCoeff (k : Type u) [Field k] :
    Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k)) ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
  rw [Ideal.span_le, Set.pair_subset_iff]; simp [RingHom.mem_ker]

/-- The preimage of `embeddedOriginIdeal k` in `MvPolynomial (Fin 2) k` is
`RingHom.ker constantCoeff`. -/
@[simp, grind =] theorem comap_mk_embeddedOriginIdeal (k : Type u) [Field k] :
    (embeddedOriginIdeal k).comap (Ideal.Quotient.mk _) =
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k) := by
  rw [embeddedOriginIdeal, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr (span_embedded_le_ker_constantCoeff k)]

/-- The embedded origin ideal `(X̄₀, X̄₁)` of `k[X₀, X₁] ⧸ (X₀², X₀ X₁)` is maximal. -/
instance instIsMaximalEmbeddedOriginIdeal (k : Type u) [Field k] :
    (embeddedOriginIdeal k).IsMaximal := by
  let _ : (RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, constantCoeff_C _ c⟩
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (Ideal.mk_ker.trans_le (span_embedded_le_ker_constantCoeff k))

private lemma height_embeddedOriginIdeal (k : Type u) [Field k] :
    (embeddedOriginIdeal k).height = 1 := by
  let P := MvPolynomial (Fin 2) k; let J := Ideal.span ({X (0 : Fin 2)} : Set P)
  let I := Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set P)
  let 𝔪 := (maximalIdeal k).comap (constantCoeff : P →+* k)
  have h𝔪_eq : RingHom.ker (constantCoeff : P →+* k) = 𝔪 := by
    rw [RingHom.ker_eq_comap_bot, ← maximalIdeal_eq_bot (R := k)]
  have hIJ : I ≤ J := by
    rw [Ideal.span_le, Set.pair_subset_iff, pow_two]
    exact ⟨Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _),
      Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩
  let _ : J.IsPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr prime_X
  have hnil : nilradical (EmbeddedPlaneAlgebra k) = J.map (Ideal.Quotient.mk I) := by
    refine le_antisymm ((Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le hIJ)).isRadical.radical_le_iff.mpr bot_le) ?_
    rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, mem_nilradical]
    exact ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
  let e : (EmbeddedPlaneAlgebra k ⧸ nilradical (EmbeddedPlaneAlgebra k)) ≃+* (P ⧸ J) :=
    (Ideal.quotEquivOfEq hnil).trans ((DoubleQuot.quotQuotEquivQuotSup I J).trans
      (Ideal.quotEquivOfEq (sup_eq_right.mpr hIJ)))
  have hcomp : (e.toRingHom.comp (Ideal.Quotient.mk (nilradical (EmbeddedPlaneAlgebra k)))).comp
      (Ideal.Quotient.mk I) = Ideal.Quotient.mk J := RingHom.ext fun _ ↦ rfl
  have hmap_e : ((embeddedOriginIdeal k).map (Ideal.Quotient.mk (nilradical _))).map e =
      𝔪.map (Ideal.Quotient.mk J) := by
    change Ideal.map e.toRingHom _ = _; rw [embeddedOriginIdeal, h𝔪_eq, Ideal.map_map,
      Ideal.map_map, hcomp]
  have hht𝔪 : 𝔪.height = 1 + 1 := by
    have hm0 : (maximalIdeal k).height = 0 := WithBot.coe_eq_zero.mp
      (maximalIdeal_height_eq_ringKrullDim.trans (ringKrullDim_eq_zero_of_field k))
    rw [Ideal.height_comap_mvPolynomial_constantCoeff, hm0, zero_add, Nat.card_fin]; rfl
  have hhtJ := Ideal.height_map_quotientMk_span_singleton_add_one
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := k) (0 : Fin 2))) 𝔪 (by simp [𝔪])
  rw [← Ideal.height_map_quotientMk_nilradical, ← e.height_map, hmap_e]
  exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (hhtJ.trans hht𝔪).le)
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp (hhtJ.trans hht𝔪).ge)

/-- Over any field `k`, `(k[X₀, X₁] ⧸ (X₀², X₀ X₁))_(X₀, X₁)` has Krull dimension `1`. -/
theorem ringKrullDim_localization_embeddedOriginIdeal (k : Type u) [Field k] :
    ringKrullDim (Localization.AtPrime (embeddedOriginIdeal k)) = 1 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (embeddedOriginIdeal k)
    (Localization.AtPrime (embeddedOriginIdeal k)), height_embeddedOriginIdeal]; rfl

/-- In `(k[X₀, X₁] ⧸ (X₀², X₀ X₁))_(X₀, X₁)` over any field `k`, `[X̄₁]` is a list system of
parameters of length `1`. -/
theorem isListSystemOfParameters_X_one_localization_embeddedOriginIdeal (k : Type u) [Field k] :
    IsListSystemOfParameters (Localization.AtPrime (embeddedOriginIdeal k))
      [algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
        (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) k))] := by
  let R := Localization.AtPrime (embeddedOriginIdeal k)
  let y₀ := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk _ (X 0))
  let y₁ := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk _ (X 1))
  have hy₁_m : y₁ ∈ maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker]))
  refine (isListSystemOfParameters_iff_ofList [y₁]).mpr
    ⟨inferInstance, ?_, (ringKrullDim_localization_embeddedOriginIdeal k).symm⟩
  rw [Ideal.ofList_singleton]
  refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr hy₁_m)) ?_
  rw [show maximalIdeal R = ((MvPolynomial.idealOfVars (Fin 2) k).map (Ideal.Quotient.mk _)).map
      (algebraMap (EmbeddedPlaneAlgebra k) R) by
    rw [← MvPolynomial.ker_constantCoeff, ← embeddedOriginIdeal_def,
      Localization.AtPrime.map_eq_maximalIdeal],
    MvPolynomial.idealOfVars, Ideal.map_span, Ideal.map_span, Ideal.span_le]
  rintro z ⟨w, ⟨p, ⟨i, rfl⟩, rfl⟩, rfl⟩; fin_cases i
  · refine ⟨2, ?_⟩; change y₀ ^ 2 ∈ Ideal.span {y₁}
    rw [show y₀ ^ 2 = 0 by rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert _ _)), map_zero]]; exact zero_mem _
  · exact Ideal.le_radical (Ideal.mem_span_singleton_self y₁)

/-- Separation witness: in `(k[X₀, X₁] ⧸ (X₀², X₀ X₁))_(X₀, X₁)`, `[X̄₁]` is not a regular
sequence (since `X̄₀ ≠ 0` satisfies `X̄₁ X̄₀ = 0`). -/
theorem not_isRegular_X_one_localization_embeddedOriginIdeal (k : Type u) [Field k] :
    ¬ RingTheory.Sequence.IsRegular (Localization.AtPrime (embeddedOriginIdeal k))
      [algebraMap (EmbeddedPlaneAlgebra k) (Localization.AtPrime (embeddedOriginIdeal k))
        (Ideal.Quotient.mk _ (X 1 : MvPolynomial (Fin 2) k))] := by
  intro hreg
  let I := Ideal.span ({X (0 : Fin 2) ^ 2, X 0 * X 1} : Set (MvPolynomial (Fin 2) k))
  let R := Localization.AtPrime (embeddedOriginIdeal k)
  let y₀ := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk I (X 0))
  let y₁ := algebraMap (EmbeddedPlaneAlgebra k) R (Ideal.Quotient.mk I (X 1))
  have hsmul : IsSMulRegular R y₁ := ((RingTheory.Sequence.isRegular_cons_iff R y₁ []).mp hreg).1
  have hprod0 : Ideal.Quotient.mk I (X 1 * X 0) = 0 := by
    rw [mul_comm, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  obtain ⟨⟨s, hs⟩, hs0⟩ := (IsLocalization.map_eq_zero_iff (embeddedOriginIdeal k).primeCompl R
    _).mp (hsmul (by rw [smul_zero, smul_eq_mul, ← map_mul, ← map_mul, hprod0, map_zero] :
      y₁ • y₀ = y₁ • (0 : R)))
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hf_notMem : constantCoeff f ≠ 0 := fun hf ↦
    hs (Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hf))
  change Ideal.Quotient.mk I f * Ideal.Quotient.mk I (X 0) = 0 at hs0
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair] at hs0
  obtain ⟨a, b, hab⟩ := hs0
  have hcancel : f = a * X 0 + b * X 1 :=
    mul_right_cancel₀ (X_ne_zero (R := k) (0 : Fin 2)) (by linear_combination -hab)
  exact hf_notMem (by simp [hcancel])

/-- Separation witness: `(k[X₀, X₁] ⧸ (X₀², X₀ X₁))_(X₀, X₁)` over any field `k` is not
Cohen–Macaulay. -/
theorem not_isCohenMacaulay_localization_embeddedOriginIdeal (k : Type u) [Field k] :
    ¬ TauCeti.Ring.IsCohenMacaulay (Localization.AtPrime (embeddedOriginIdeal k)) :=
  fun hCM ↦ not_isRegular_X_one_localization_embeddedOriginIdeal k
    ((isCohenMacaulay_iff_forall_isListSystemOfParameters_isRegular.mp hCM) _
      (isListSystemOfParameters_X_one_localization_embeddedOriginIdeal k))
end NodalAndEmbeddedWitnesses
end IsLocalRing
