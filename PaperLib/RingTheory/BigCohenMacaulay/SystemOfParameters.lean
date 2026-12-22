module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.KrullDimension.LocalRing
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Systems of Parameters of Local Rings

Let `(R, 𝔪)` be a commutative local ring. For an arbitrary ideal `I` of `R` (without assuming `R`
is Noetherian), the radical `√I` coincides with `𝔪` if and only if `I ≤ 𝔪` and the quotient
`R ⧸ I` has Krull dimension zero
(`IsLocalRing.radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero`).

Specializing to Noetherian local rings of Krull dimension `d`, a *system of parameters* of `R` is a
tuple `s : Fin d → R` (`IsLocalRing.IsSystemOfParameters`) or list `rs : List R`
(`IsLocalRing.IsListSystemOfParameters`) of length `d = dim R` whose generated ideal has radical
equal to `𝔪`. By Krull's height theorem, any list whose ideal has radical `𝔪` has length at least
`dim R` (`IsLocalRing.ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal`), so systems of
parameters are precisely the minimal-length generating sequences up to radical
(`IsLocalRing.isListSystemOfParameters_iff_radical_and_length_le`), and every Noetherian local ring
admits a system of parameters (`IsLocalRing.exists_isListSystemOfParameters`,
`IsLocalRing.exists_isSystemOfParameters`).

We also establish quotient-dimension characterizations, invariance under index equivalences, list
permutations, positive exponentiation, and ring isomorphisms, the bridge from regular systems of
parameters in regular local rings
(`IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal`),
low-dimensional specializations over zero-dimensional local rings, fields, and one-dimensional
Noetherian local domains, and concrete positive and negative witnesses on `ZMod 4` and
`Localization.AtPrime (Ideal.span {(2 : ℤ)})`.

## Main declarations

* `IsLocalRing.radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero`: over any commutative
  local ring `(R, 𝔪)`, `I.radical = 𝔪 ↔ I ≤ 𝔪 ∧ ringKrullDim (R ⧸ I) = 0`.
* `IsLocalRing.IsSystemOfParameters`, `IsLocalRing.IsListSystemOfParameters`: tuple-indexed and
  list-indexed systems of parameters of a Noetherian local ring.
* `IsLocalRing.ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal`,
  `IsLocalRing.ringKrullDim_le_of_radical_span_range_eq_maximalIdeal`: Krull's height theorem lower
  bound on the number of elements generating an `𝔪`-primary ideal up to radical.
* `IsLocalRing.isListSystemOfParameters_iff_radical_and_length_le`,
  `IsLocalRing.isSystemOfParameters_iff_radical_and_le`: minimal-length characterizations over a
  Noetherian local ring.
* `IsLocalRing.isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero`,
  `IsLocalRing.isSystemOfParameters_iff_ringKrullDim_quotient_eq_zero`: zero-dimensional quotient
  characterizations over a Noetherian local ring.
* `IsLocalRing.IsListSystemOfParameters.perm`, `IsLocalRing.IsSystemOfParameters.comp_equiv_iff`,
  `IsLocalRing.IsListSystemOfParameters.map_pow`, `IsLocalRing.IsSystemOfParameters.pow`,
  `RingEquiv.isSystemOfParameters_iff`, `RingEquiv.isListSystemOfParameters_iff`: invariance under
  permutations, positive powers, and ring isomorphisms.
* `IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal`: a regular system of
  parameters generating the maximal ideal of a regular local ring is a system of parameters.
* `IsLocalRing.exists_isListSystemOfParameters`, `IsLocalRing.exists_isSystemOfParameters`: every
  Noetherian local ring admits a system of parameters.
* `IsLocalRing.isListSystemOfParameters_nil_iff`, `Field.isListSystemOfParameters_nil`,
  `IsLocalRing.isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one`: specializations in
  Krull dimensions zero and one.
* `ZMod.isListSystemOfParameters_nil_four`, `ZMod.not_isListSystemOfParameters_zero_four`,
  `Localization.AtPrime.ringKrullDim_span_two_int`,
  `Localization.AtPrime.isListSystemOfParameters_two_int`,
  `Localization.AtPrime.not_isListSystemOfParameters_nil_two_int`,
  `Localization.AtPrime.not_isListSystemOfParameters_zero_two_int`: concrete positive and negative
  witnesses on `[Nontrivial]` local rings of dimensions `0` and `1`.

## References

* Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi, Mohammad Amin Hamlehdari, Shokrollah Salarian,
  *The stable category of monomorphisms between (Gorenstein) projective modules with
  applications*, arXiv:2405.16514 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace IsLocalRing

/-! ### Radical characterization of zero-dimensional quotients -/

section RadicalQuotient

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- In a commutative local ring `(R, 𝔪)` (not necessarily Noetherian), the radical of an ideal `I`
equals `𝔪` if and only if `I ≤ 𝔪` and the quotient `R ⧸ I` has Krull dimension zero. -/
theorem radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero (I : Ideal R) :
    I.radical = maximalIdeal R ↔ I ≤ maximalIdeal R ∧ ringKrullDim (R ⧸ I) = 0 := by
  refine ⟨fun hrad ↦ ?_, fun ⟨hle, hdim⟩ ↦ ?_⟩
  · have hle : I ≤ maximalIdeal R := Ideal.le_radical.trans_eq hrad
    have hne : I ≠ ⊤ := fun htop ↦
      (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hne
    refine ⟨hle, ringKrullDimZero_iff_ringKrullDim_eq_zero.mp ?_⟩
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    have hmax_le : maximalIdeal R ≤ J :=
      hrad ▸ hJ.1.1.isRadical.radical_le_iff.mpr hJ.1.2
    have hJ_eq : J = maximalIdeal R :=
      le_antisymm (le_maximalIdeal hJ.1.1.ne_top) hmax_le
    exact hJ_eq ▸ maximalIdeal.isMaximal R
  · refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr hle) ?_
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun J ⟨hIJ, hJp⟩ ↦ ?_
    obtain ⟨P, hP, hPJ⟩ := Ideal.exists_minimalPrimes_le hIJ
    have hkrull : Ring.KrullDimLE 0 (R ⧸ I) := Ring.krullDimLE_iff.mpr hdim.le
    have hPmax : P.IsMaximal :=
      Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mp hkrull P hP
    exact (eq_maximalIdeal hPmax) ▸ hPJ

end RadicalQuotient

/-! ### Tuple and list systems of parameters -/

section Defs

/-- A finite tuple `s : Fin d → R` in a commutative local ring `(R, 𝔪)` is a *system of
parameters* if `R` is Noetherian, the ideal spanned by the entries of `s` has radical `𝔪`, and the
length `d` equals the Krull dimension of `R`. -/
def IsSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R] {d : ℕ} (s : Fin d → R) :
    Prop :=
  IsNoetherianRing R ∧ (Ideal.span (Set.range s)).radical = maximalIdeal R ∧
    (d : WithBot ℕ∞) = ringKrullDim R

/-- A list `rs : List R` in a commutative local ring `(R, 𝔪)` is a *list system of parameters* if
its position-indexed tuple `rs.get : Fin rs.length → R` is a system of parameters of `R`. -/
def IsListSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R] (rs : List R) : Prop :=
  IsSystemOfParameters R rs.get

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Definitional unfolding of `IsLocalRing.IsSystemOfParameters`. -/
theorem isSystemOfParameters_def {d : ℕ} (s : Fin d → R) :
    IsSystemOfParameters R s =
      (IsNoetherianRing R ∧ (Ideal.span (Set.range s)).radical = maximalIdeal R ∧
        (d : WithBot ℕ∞) = ringKrullDim R) :=
  rfl

/-- A tuple `s : Fin d → R` is a system of parameters if and only if `R` is Noetherian,
`(Ideal.span (Set.range s)).radical = maximalIdeal R`, and `d = ringKrullDim R`. -/
@[simp, grind =]
theorem isSystemOfParameters_iff {d : ℕ} (s : Fin d → R) :
    IsSystemOfParameters R s ↔
      IsNoetherianRing R ∧ (Ideal.span (Set.range s)).radical = maximalIdeal R ∧
        (d : WithBot ℕ∞) = ringKrullDim R :=
  Iff.rfl

/-- Definitional unfolding of `IsLocalRing.IsListSystemOfParameters`. -/
theorem isListSystemOfParameters_def (rs : List R) :
    IsListSystemOfParameters R rs = IsSystemOfParameters R rs.get :=
  rfl

/-- A list `rs : List R` is a list system of parameters if and only if its tuple `rs.get` is a
system of parameters. -/
@[simp, grind =]
theorem isListSystemOfParameters_iff (rs : List R) :
    IsListSystemOfParameters R rs ↔ IsSystemOfParameters R rs.get :=
  Iff.rfl

/-- Characterization of `IsListSystemOfParameters` directly in terms of `Ideal.ofList rs` and
`rs.length`. -/
theorem isListSystemOfParameters_iff_ofList (rs : List R) :
    IsListSystemOfParameters R rs ↔
      IsNoetherianRing R ∧ (Ideal.ofList rs).radical = maximalIdeal R ∧
        (rs.length : WithBot ℕ∞) = ringKrullDim R := by
  rw [isListSystemOfParameters_iff, isSystemOfParameters_iff, Ideal.ofList_eq_span_range_getElem]
  rfl

/-- Converting a tuple `s : Fin d → R` to a list via `List.ofFn` preserves the system-of-parameters
property. -/
@[grind =]
theorem isListSystemOfParameters_ofFn_iff {d : ℕ} (s : Fin d → R) :
    IsListSystemOfParameters R (List.ofFn s) ↔ IsSystemOfParameters R s := by
  rw [isListSystemOfParameters_iff_ofList, isSystemOfParameters_iff, Ideal.ofList_ofFn,
    List.length_ofFn]

end Defs

/-! ### Projections, Krull's height bound, criteria, and invariance -/

private lemma radical_ofList_map_pow {R : Type u} [CommSemiring R] (rs : List R) {k : ℕ}
    (hk : k ≠ 0) : (Ideal.ofList (rs.map (· ^ k))).radical = (Ideal.ofList rs).radical := by
  refine le_antisymm (Ideal.radical_mono (Ideal.span_le.mpr ?_))
    (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr ?_))
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span hr) k (Nat.pos_of_ne_zero hk)
  · intro r hr
    exact ⟨k, Ideal.subset_span (List.mem_map_of_mem hr)⟩

section BasicProperties

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A local ring admitting a system of parameters is Noetherian. -/
theorem IsSystemOfParameters.isNoetherianRing {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : IsNoetherianRing R :=
  hs.1

/-- The ideal spanned by a system of parameters has radical equal to the maximal ideal. -/
theorem IsSystemOfParameters.radical_span_range_eq_maximalIdeal {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : (Ideal.span (Set.range s)).radical = maximalIdeal R :=
  hs.2.1

/-- The index cardinality of a system of parameters `s : Fin d → R` equals `ringKrullDim R`. -/
theorem IsSystemOfParameters.natCast_eq_ringKrullDim {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : (d : WithBot ℕ∞) = ringKrullDim R :=
  hs.2.2

/-- The ideal spanned by a system of parameters is contained in the maximal ideal. -/
theorem IsSystemOfParameters.span_range_le_maximalIdeal {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : Ideal.span (Set.range s) ≤ maximalIdeal R :=
  Ideal.le_radical.trans_eq hs.radical_span_range_eq_maximalIdeal

/-- Every entry of a system of parameters belongs to the maximal ideal. -/
theorem IsSystemOfParameters.mem_maximalIdeal {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) (i : Fin d) : s i ∈ maximalIdeal R :=
  hs.span_range_le_maximalIdeal (Ideal.subset_span ⟨i, rfl⟩)

/-- Quotienting a local ring by the ideal generated by a system of parameters yields a ring of Krull
dimension zero. -/
theorem IsSystemOfParameters.ringKrullDim_quotient_eq_zero {d : ℕ} {s : Fin d → R}
    (hs : IsSystemOfParameters R s) : ringKrullDim (R ⧸ Ideal.span (Set.range s)) = 0 :=
  ((radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero _).mp
    hs.radical_span_range_eq_maximalIdeal).2

/-- A local ring admitting a list system of parameters is Noetherian. -/
theorem IsListSystemOfParameters.isNoetherianRing {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : IsNoetherianRing R :=
  IsSystemOfParameters.isNoetherianRing hrs

/-- The ideal generated by a list system of parameters has radical equal to the maximal ideal. -/
theorem IsListSystemOfParameters.radical_ofList_eq_maximalIdeal {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : (Ideal.ofList rs).radical = maximalIdeal R :=
  ((isListSystemOfParameters_iff_ofList rs).mp hrs).2.1

/-- The length of a list system of parameters equals `ringKrullDim R`. -/
theorem IsListSystemOfParameters.length_eq_ringKrullDim {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : (rs.length : WithBot ℕ∞) = ringKrullDim R :=
  ((isListSystemOfParameters_iff_ofList rs).mp hrs).2.2

/-- The ideal generated by a list system of parameters is contained in the maximal ideal. -/
theorem IsListSystemOfParameters.ofList_le_maximalIdeal {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : Ideal.ofList rs ≤ maximalIdeal R :=
  Ideal.le_radical.trans_eq hrs.radical_ofList_eq_maximalIdeal

/-- Every entry of a list system of parameters belongs to the maximal ideal. -/
theorem IsListSystemOfParameters.mem_maximalIdeal {rs : List R}
    (hrs : IsListSystemOfParameters R rs) {r : R} (hr : r ∈ rs) : r ∈ maximalIdeal R :=
  hrs.ofList_le_maximalIdeal (Ideal.subset_span hr)

/-- Quotienting a local ring by the ideal generated by a list system of parameters yields a ring of
Krull dimension zero. -/
theorem IsListSystemOfParameters.ringKrullDim_quotient_eq_zero {rs : List R}
    (hrs : IsListSystemOfParameters R rs) : ringKrullDim (R ⧸ Ideal.ofList rs) = 0 :=
  ((radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero _).mp
    hrs.radical_ofList_eq_maximalIdeal).2

/-- Reindexing a tuple along a bijection `σ : Fin d' ≃ Fin d` preserves the system-of-parameters
property. -/
theorem IsSystemOfParameters.comp_equiv_iff {d d' : ℕ} {s : Fin d → R} (σ : Fin d' ≃ Fin d) :
    IsSystemOfParameters R (s ∘ σ) ↔ IsSystemOfParameters R s := by
  have hd : d' = d := Fintype.card_fin d' ▸ Fintype.card_fin d ▸ Fintype.card_congr σ
  rw [isSystemOfParameters_iff, isSystemOfParameters_iff, σ.surjective.range_comp s, hd]

/-- Permuting a list preserves the list system-of-parameters property. -/
theorem IsListSystemOfParameters.perm {rs₁ rs₂ : List R} (h : rs₁.Perm rs₂) :
    IsListSystemOfParameters R rs₁ ↔ IsListSystemOfParameters R rs₂ := by
  have hspan : Ideal.ofList rs₁ = Ideal.ofList rs₂ :=
    congrArg Ideal.span (Set.ext fun _ ↦ h.mem_iff)
  rw [isListSystemOfParameters_iff_ofList, isListSystemOfParameters_iff_ofList, hspan, h.length_eq]

/-- Raising every entry of a list system of parameters to a positive power `k ≠ 0` yields a list
system of parameters. -/
theorem IsListSystemOfParameters.map_pow {rs : List R} (hrs : IsListSystemOfParameters R rs)
    {k : ℕ} (hk : k ≠ 0) : IsListSystemOfParameters R (rs.map (· ^ k)) := by
  rw [isListSystemOfParameters_iff_ofList] at hrs ⊢
  rw [radical_ofList_map_pow rs hk, List.length_map]
  exact hrs

/-- Raising every entry of a tuple system of parameters to a positive power `k ≠ 0` yields a system
of parameters. -/
theorem IsSystemOfParameters.pow {d : ℕ} {s : Fin d → R} (hs : IsSystemOfParameters R s)
    {k : ℕ} (hk : k ≠ 0) : IsSystemOfParameters R (fun i ↦ s i ^ k) := by
  rw [← isListSystemOfParameters_ofFn_iff] at hs ⊢
  simpa [Function.comp_def] using hs.map_pow hk

private lemma maximalIdeal_mem_minimalPrimes_of_radical_eq {I : Ideal R}
    (hrad : I.radical = maximalIdeal R) : maximalIdeal R ∈ I.minimalPrimes :=
  ⟨⟨inferInstance, Ideal.le_radical.trans_eq hrad⟩,
    fun _ hq _ ↦ hrad ▸ hq.1.isRadical.radical_le_iff.mpr hq.2⟩

end BasicProperties

/-! ### Noetherian criteria via Krull's height theorem -/

section Noetherian

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **Krull's height theorem lower bound for parameters.** In a Noetherian local ring `(R, 𝔪)`, any
list `rs` whose generated ideal has radical equal to `𝔪` has length at least `ringKrullDim R`. -/
theorem ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal {rs : List R}
    (hrad : (Ideal.ofList rs).radical = maximalIdeal R) :
    ringKrullDim R ≤ rs.length := by
  have hmin := maximalIdeal_mem_minimalPrimes_of_radical_eq hrad
  have hht := (Ideal.ofList rs).height_le_spanRank_toENat_of_mem_minimalPrimes (maximalIdeal R) hmin
  have hfg : (Ideal.ofList rs).spanRank.toENat = (Ideal.ofList rs).spanFinrank := by
    rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr (IsNoetherian.noetherian _), map_natCast]
  have hbound : (maximalIdeal R).height ≤ rs.length :=
    (hht.trans_eq hfg).trans
      (Nat.cast_le.mpr (Submodule.spanFinrank_span_list_le_length rs))
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hbound

/-- Tuple version of Krull's height theorem lower bound: if `s : Fin d → R` spans an ideal of a
Noetherian local ring `(R, 𝔪)` whose radical is `𝔪`, then `ringKrullDim R ≤ d`. -/
theorem ringKrullDim_le_of_radical_span_range_eq_maximalIdeal {d : ℕ} {s : Fin d → R}
    (hrad : (Ideal.span (Set.range s)).radical = maximalIdeal R) :
    ringKrullDim R ≤ d := by
  have hrad' : (Ideal.ofList (List.ofFn s)).radical = maximalIdeal R := by
    rwa [Ideal.ofList_ofFn]
  simpa using ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hrad'

/-- Over a Noetherian local ring `(R, 𝔪)`, a list `rs` is a system of parameters if and only if
`(Ideal.ofList rs).radical = 𝔪` and `(rs.length : WithBot ℕ∞) ≤ ringKrullDim R`. -/
theorem isListSystemOfParameters_iff_radical_and_length_le (rs : List R) :
    IsListSystemOfParameters R rs ↔
      (Ideal.ofList rs).radical = maximalIdeal R ∧ (rs.length : WithBot ℕ∞) ≤ ringKrullDim R :=
  ⟨fun hrs ↦ ⟨hrs.radical_ofList_eq_maximalIdeal, hrs.length_eq_ringKrullDim.le⟩,
    fun ⟨hrad, hle⟩ ↦ (isListSystemOfParameters_iff_ofList rs).mpr
      ⟨inferInstance, hrad,
        le_antisymm hle (ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hrad)⟩⟩

/-- Over a Noetherian local ring `(R, 𝔪)`, a tuple `s : Fin d → R` is a system of parameters if and
only if `(Ideal.span (Set.range s)).radical = 𝔪` and `(d : WithBot ℕ∞) ≤ ringKrullDim R`. -/
theorem isSystemOfParameters_iff_radical_and_le {d : ℕ} (s : Fin d → R) :
    IsSystemOfParameters R s ↔
      (Ideal.span (Set.range s)).radical = maximalIdeal R ∧ (d : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [← isListSystemOfParameters_ofFn_iff, isListSystemOfParameters_iff_radical_and_length_le,
    Ideal.ofList_ofFn, List.length_ofFn]

/-- Over a Noetherian local ring `(R, 𝔪)`, a list `rs` is a system of parameters if and only if all
entries lie in `𝔪`, `ringKrullDim (R ⧸ Ideal.ofList rs) = 0`, and `rs.length = ringKrullDim R`. -/
theorem isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero (rs : List R) :
    IsListSystemOfParameters R rs ↔
      (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ ringKrullDim (R ⧸ Ideal.ofList rs) = 0 ∧
        (rs.length : WithBot ℕ∞) = ringKrullDim R := by
  rw [isListSystemOfParameters_iff_ofList,
    radical_eq_maximalIdeal_iff_ringKrullDim_quotient_eq_zero, Ideal.span_le]
  exact ⟨fun ⟨_, ⟨hmem, hq⟩, hlen⟩ ↦ ⟨fun r hr ↦ hmem hr, hq, hlen⟩,
    fun ⟨hmem, hq, hlen⟩ ↦ ⟨inferInstance, ⟨fun r hr ↦ hmem r hr, hq⟩, hlen⟩⟩

/-- Over a Noetherian local ring `(R, 𝔪)`, a tuple `s : Fin d → R` is a system of parameters if and
only if every entry lies in `𝔪`, `ringKrullDim (R ⧸ Ideal.span (Set.range s)) = 0`, and
`d = ringKrullDim R`. -/
theorem isSystemOfParameters_iff_ringKrullDim_quotient_eq_zero {d : ℕ} (s : Fin d → R) :
    IsSystemOfParameters R s ↔
      (∀ i, s i ∈ maximalIdeal R) ∧ ringKrullDim (R ⧸ Ideal.span (Set.range s)) = 0 ∧
        (d : WithBot ℕ∞) = ringKrullDim R := by
  rw [← isListSystemOfParameters_ofFn_iff,
    isListSystemOfParameters_iff_ringKrullDim_quotient_eq_zero, Ideal.ofList_ofFn,
    List.length_ofFn, List.forall_mem_ofFn_iff]

end Noetherian

end IsLocalRing

/-! ### Ring isomorphism invariance and regular local rings -/

section RingEquivAndRegular

/-- Transport of a tuple system of parameters along a ring isomorphism between local rings. -/
theorem RingEquiv.isSystemOfParameters {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) :
    IsLocalRing.IsSystemOfParameters S (e ∘ s) := by
  obtain ⟨hnoeth, hrad, hdim⟩ := hs
  refine ⟨isNoetherianRing_of_ringEquiv R e, ?_, ?_⟩
  · have hmap : Ideal.span (Set.range (e ∘ s)) =
        Ideal.map (e : R →+* S) (Ideal.span (Set.range s)) := by
      rw [Set.range_comp, Ideal.map_span]
      rfl
    rw [hmap, ← Ideal.map_radical_of_surjective e.surjective
      (by simp), hrad]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e
  · exact hdim.trans (ringKrullDim_eq_of_ringEquiv e)

/-- A ring isomorphism `e : R ≃+* S` between local rings preserves tuple systems of parameters in
both directions. -/
theorem RingEquiv.isSystemOfParameters_iff {R : Type u} {S : Type v} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) {d : ℕ} (s : Fin d → R) :
    IsLocalRing.IsSystemOfParameters R s ↔ IsLocalRing.IsSystemOfParameters S (e ∘ s) := by
  refine ⟨e.isSystemOfParameters, fun hs ↦ ?_⟩
  have hcomp : (e.symm ∘ (e ∘ s)) = s := funext fun i ↦ e.symm_apply_apply (s i)
  exact hcomp ▸ e.symm.isSystemOfParameters hs

/-- A ring isomorphism `e : R ≃+* S` between local rings preserves list systems of parameters in
both directions. -/
theorem RingEquiv.isListSystemOfParameters_iff {R : Type u} {S : Type v} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] (e : R ≃+* S) (rs : List R) :
    IsLocalRing.IsListSystemOfParameters R rs ↔
      IsLocalRing.IsListSystemOfParameters S (rs.map e) := by
  rw [← List.ofFn_get rs, ← List.ofFn_comp', IsLocalRing.isListSystemOfParameters_ofFn_iff,
    IsLocalRing.isListSystemOfParameters_ofFn_iff]
  exact e.isSystemOfParameters_iff rs.get

/-- In a regular local ring `(R, 𝔪)`, any list of length at most `spanFinrank 𝔪` generating `𝔪`
(a regular system of parameters) is a list system of parameters of `R`. -/
theorem IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal {R : Type u}
    [CommRing R] [IsRegularLocalRing R] {rs : List R}
    (hspan : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (hlen : rs.length ≤ (IsLocalRing.maximalIdeal R).spanFinrank) :
    IsLocalRing.IsListSystemOfParameters R rs := by
  rw [IsLocalRing.isListSystemOfParameters_iff_radical_and_length_le]
  refine ⟨by rw [hspan, (IsLocalRing.maximalIdeal.isMaximal R).isPrime.radical], ?_⟩
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact Nat.cast_le.mpr hlen

end RingEquivAndRegular

/-! ### Existence theorem and low-dimensional specializations -/

namespace IsLocalRing

section ExistenceAndLowDim

/-- **Existence of a list system of parameters.** Every commutative Noetherian local ring admits a
list system of parameters. -/
theorem exists_isListSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ rs : List R, IsListSystemOfParameters R rs := by
  obtain ⟨s, hmin, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  refine ⟨s.toList, (isListSystemOfParameters_iff_ofList _).mpr ⟨inferInstance, ?_, ?_⟩⟩
  · have hspan : Ideal.ofList s.toList = Ideal.span (s : Set R) :=
      congrArg Ideal.span (Set.ext fun _ ↦ Finset.mem_toList)
    rw [hspan]
    refine le_antisymm
      ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.mpr hmin.1.2) ?_
    rw [Ideal.radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJp⟩ ↦ hmin.2 ⟨hJp, hIJ⟩ (le_maximalIdeal hJp.ne_top)
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim, ← hcard]
    rfl

/-- **Existence of a tuple system of parameters.** Every commutative Noetherian local ring admits a
dimension `d : ℕ` and a system of parameters `s : Fin d → R`. -/
theorem exists_isSystemOfParameters (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ (d : ℕ) (s : Fin d → R), IsSystemOfParameters R s := by
  obtain ⟨rs, hrs⟩ := exists_isListSystemOfParameters R
  exact ⟨rs.length, rs.get, hrs⟩

/-- Over a Noetherian local ring `R`, the empty list `[]` is a system of parameters if and only if
`ringKrullDim R = 0`. -/
theorem isListSystemOfParameters_nil_iff {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : IsListSystemOfParameters R [] ↔ ringKrullDim R = 0 := by
  rw [isListSystemOfParameters_iff_ofList, Ideal.ofList_nil, List.length_nil, Nat.cast_zero]
  refine ⟨fun ⟨_, _, hdim⟩ ↦ hdim.symm, fun hdim ↦ ⟨inferInstance, ?_, hdim.symm⟩⟩
  have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr hdim.le
  exact Ring.KrullDimLE.radical_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top

/-- Over a one-dimensional Noetherian local domain `(R, 𝔪)`, a singleton `[x]` is a list system of
parameters if and only if `x ∈ 𝔪` and `x ≠ 0`. -/
theorem isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] (hdim : ringKrullDim R = 1) (x : R) :
    IsListSystemOfParameters R [x] ↔ x ∈ maximalIdeal R ∧ x ≠ 0 := by
  refine ⟨fun hx ↦ ⟨hx.mem_maximalIdeal (List.mem_singleton.mpr rfl), ?_⟩, fun ⟨hxm, hx0⟩ ↦ ?_⟩
  · rintro rfl
    have hrad := hx.radical_ofList_eq_maximalIdeal
    rw [Ideal.ofList_singleton, Ideal.span_singleton_zero,
      (Ideal.isPrime_bot (α := R)).radical] at hrad
    have hfield : IsField R := isField_iff_maximalIdeal_eq.mpr hrad.symm
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField hfield).symm.trans hdim)
  · rw [isListSystemOfParameters_iff_ofList, Ideal.ofList_singleton, List.length_singleton,
      Nat.cast_one]
    exact ⟨inferInstance,
      TauCeti.radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one hdim.le hxm hx0,
      hdim.symm⟩

end ExistenceAndLowDim

end IsLocalRing

/-- Over any field `K`, the empty list `[]` is a list system of parameters. -/
theorem Field.isListSystemOfParameters_nil (K : Type u) [Field K] :
    IsLocalRing.IsListSystemOfParameters K [] :=
  IsLocalRing.isListSystemOfParameters_nil_iff.mpr (ringKrullDim_eq_zero_of_field K)

/-! ### Concrete `[Nontrivial]` witnesses in dimensions zero and one -/

namespace ZMod

/-- `ZMod 4` is a commutative local ring, realized via `ZMod (2 ^ 2)`. -/
instance instIsLocalRingFour : IsLocalRing (ZMod 4) :=
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

/-- On the nontrivial non-reduced zero-dimensional local ring `ZMod 4`, the empty list `[]` is a
list system of parameters. -/
theorem isListSystemOfParameters_nil_four :
    IsLocalRing.IsListSystemOfParameters (ZMod 4) [] :=
  IsLocalRing.isListSystemOfParameters_nil_iff.mpr
    (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)

/-- On `ZMod 4`, the singleton `[0]` is not a list system of parameters since its length `1`
exceeds `ringKrullDim (ZMod 4) = 0`. -/
theorem not_isListSystemOfParameters_zero_four :
    ¬ IsLocalRing.IsListSystemOfParameters (ZMod 4) [0] := fun h ↦
  one_ne_zero (h.length_eq_ringKrullDim.trans
    (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance))

/-- On `ZMod 4`, the empty tuple `Fin.elim0 : Fin 0 → ZMod 4` is a system of parameters. -/
theorem isSystemOfParameters_elim0_four :
    IsLocalRing.IsSystemOfParameters (ZMod 4) Fin.elim0 := by
  rw [← IsLocalRing.isListSystemOfParameters_ofFn_iff, List.ofFn_zero]
  exact isListSystemOfParameters_nil_four

/-- On `ZMod 4`, the length-one zero tuple `fun _ : Fin 1 ↦ 0` is not a system of parameters. -/
theorem not_isSystemOfParameters_const_zero_four :
    ¬ IsLocalRing.IsSystemOfParameters (ZMod 4) (fun _ : Fin 1 ↦ (0 : ZMod 4)) := by
  rw [← IsLocalRing.isListSystemOfParameters_ofFn_iff, List.ofFn_succ, List.ofFn_zero]
  exact not_isListSystemOfParameters_zero_four

end ZMod

namespace Int

/-- The principal ideal `(2)` in `ℤ` is prime. -/
instance instIsPrimeSpanTwo : (Ideal.span {(2 : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

end Int

namespace Localization.AtPrime

/-- The localization `ℤ_(2)` of `ℤ` at `(2)` has Krull dimension `1`. -/
theorem ringKrullDim_span_two_int :
    ringKrullDim (Localization.AtPrime (Ideal.span {(2 : ℤ)})) = 1 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Ideal.span {(2 : ℤ)})
    (Localization.AtPrime (Ideal.span {(2 : ℤ)}))]
  have hht : (Ideal.span {(2 : ℤ)}).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (by decide)) Int.prime_two.not_isUnit
  exact WithBot.coe_eq_one.mpr hht

/-- In the one-dimensional discrete valuation ring `ℤ_(2)`, the singleton `[algebraMap ℤ _ 2]` is
a list system of parameters. -/
theorem isListSystemOfParameters_two_int :
    IsLocalRing.IsListSystemOfParameters (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      [algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2] := by
  rw [IsLocalRing.isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one
    ringKrullDim_span_two_int]
  refine ⟨?_, ?_⟩
  · rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self (2 : ℤ))
  · intro h0
    have hinj := FaithfulSMul.algebraMap_injective ℤ
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
    exact (by decide : (2 : ℤ) ≠ 0) (hinj (h0.trans (map_zero _).symm))

/-- In the one-dimensional local ring `ℤ_(2)`, the empty list `[]` is not a list system of
parameters. -/
theorem not_isListSystemOfParameters_nil_two_int :
    ¬ IsLocalRing.IsListSystemOfParameters (Localization.AtPrime (Ideal.span {(2 : ℤ)})) [] := by
  rw [IsLocalRing.isListSystemOfParameters_nil_iff, ringKrullDim_span_two_int]
  exact one_ne_zero

/-- In the one-dimensional local ring `ℤ_(2)`, the singleton `[0]` is not a list system of
parameters. -/
theorem not_isListSystemOfParameters_zero_two_int :
    ¬ IsLocalRing.IsListSystemOfParameters (Localization.AtPrime (Ideal.span {(2 : ℤ)})) [0] := by
  rw [IsLocalRing.isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one
    ringKrullDim_span_two_int]
  exact fun ⟨_, hne⟩ ↦ hne rfl

/-- In `ℤ_(2)`, the constant tuple `fun _ : Fin 1 ↦ algebraMap ℤ _ 2` is a system of parameters. -/
theorem isSystemOfParameters_const_two_int :
    IsLocalRing.IsSystemOfParameters (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (fun _ : Fin 1 ↦ algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2) := by
  rw [← IsLocalRing.isListSystemOfParameters_ofFn_iff, List.ofFn_succ, List.ofFn_zero]
  exact isListSystemOfParameters_two_int

/-- In `ℤ_(2)`, the constant zero tuple `fun _ : Fin 1 ↦ 0` is not a system of parameters. -/
theorem not_isSystemOfParameters_const_zero_two_int :
    ¬ IsLocalRing.IsSystemOfParameters (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (fun _ : Fin 1 ↦ (0 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  rw [← IsLocalRing.isListSystemOfParameters_ofFn_iff, List.ofFn_succ, List.ofFn_zero]
  exact not_isListSystemOfParameters_zero_two_int

end Localization.AtPrime
