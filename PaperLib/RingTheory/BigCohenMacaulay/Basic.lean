module

public import PaperLib.RingTheory.BigCohenMacaulay.Defs
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.TrivSqZeroExt

import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Depth.TrivSqZeroExt
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Free

/-!
# Depth of Big Cohen–Macaulay Modules, Cohen–Macaulay Local Rings, and Separation Witnesses

Let `(R, 𝔪)` be a commutative local ring and `M` an arbitrary (not necessarily finitely generated)
`R`-module. Because scalar multiplication by `r ∈ 𝔪` annihilates the residue module `R ⧸ 𝔪`, the
homological `Ext`-based depth `IsLocalRing.depth` shifts unconditionally along any `M`-regular
element `r ∈ 𝔪` (`IsLocalRing.depth_quotSMulTop_succ_eq_depth`) and, by induction, along any
weakly `M`-regular sequence in `𝔪`
(`RingTheory.Sequence.IsWeaklyRegular.depth_quot_ofList_smul_add_length`) without any Noetherian or
finite-generation assumption.

When `M` is big Cohen–Macaulay with respect to a list system of parameters `x` of `R`, the nonzero
quotient `M ⧸ (Ideal.ofList x • ⊤)` has `𝔪` as an associated prime
(`Module.IsBigCohenMacaulay.maximalIdeal_mem_associatedPrimes_quot_ofList_smul`), hence has depth
`0` (`Module.IsBigCohenMacaulay.depth_quot_ofList_smul_eq_zero`), forcing `depth M = x.length` and
`Module.HasMaximalDepth R M` (`Module.IsBigCohenMacaulay.hasMaximalDepth`,
`Module.IsBalancedBigCohenMacaulay.hasMaximalDepth`).

Over a Noetherian local ring `R`, for any finitely generated `R`-module `M`, balanced big
Cohen–Macaulayness, existence of a big Cohen–Macaulay parameter sequence, maximal depth, and being
a nonzero Cohen–Macaulay module of full support dimension `supportDim R M = ringKrullDim R` are all
equivalent (`Module.finite_bigCohenMacaulay_tfae`), and over a regular local ring any such module
is finite free (`IsRegularLocalRing.free_of_hasMaximalDepth`,
`IsRegularLocalRing.free_of_isBalancedBigCohenMacaulay`). Specializing to `M = R` yields the
characterization of Cohen–Macaulay local rings (`IsLocalRing.isCohenMacaulay_bigCohenMacaulay_tfae`)
and unconditional balanced big Cohen–Macaulayness and maximal depth for regular local rings,
Artinian local rings, Noetherian local domains of dimension at most one, and discrete valuation
rings (complementing fields `Field.isBalancedBigCohenMacaulay` and `ℤ_(2)` in
`PaperLib.RingTheory.BigCohenMacaulay.Defs`). Finally, we establish concrete separation
witnesses on `ZMod 4`, residue fields of positive-dimensional local rings, and the one-dimensional
depth-zero Noetherian local ring
`TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)})) (ℤ_(2) ⧸ maximalIdeal ℤ_(2))`.

## Main declarations

* `IsLocalRing.ext_comp_smul_id_eq_zero_of_mem_maximalIdeal`,
  `RingTheory.Sequence.IsWeaklyRegular.depth_quot_ofList_smul_add_length`: unrestricted homological
  depth shift along weakly regular sequences for arbitrary modules over arbitrary commutative local
  rings.
* `Module.IsBigCohenMacaulay.maximalIdeal_mem_associatedPrimes_quot_ofList_smul`,
  `Module.IsBigCohenMacaulay.depth_quot_ofList_smul_eq_zero`,
  `Module.IsBigCohenMacaulay.depth_eq_length`, `Module.IsBigCohenMacaulay.hasMaximalDepth`,
  `Module.IsBalancedBigCohenMacaulay.hasMaximalDepth`: maximal depth of arbitrary big and balanced
  big Cohen–Macaulay modules.
* `Module.IsCohenMacaulay.isBigCohenMacaulay_of_supportDim_eq`,
  `Module.IsCohenMacaulay.isBalancedBigCohenMacaulay_of_supportDim_eq`,
  `Module.HasMaximalDepth.supportDim_eq_ringKrullDim`,
  `Module.HasMaximalDepth.isCohenMacaulay`, `Module.finite_bigCohenMacaulay_tfae`,
  `Module.isBalancedBigCohenMacaulay_iff_hasMaximalDepth_of_finite`,
  `Module.exists_isBigCohenMacaulay_iff_hasMaximalDepth_of_finite`,
  `Module.isBalancedBigCohenMacaulay_iff_isCohenMacaulay_and_supportDim_eq`: equivalence with
  classical maximal Cohen–Macaulay modules for finitely generated modules.
* `IsRegularLocalRing.free_of_hasMaximalDepth`,
  `IsRegularLocalRing.nontrivial_and_free_of_hasMaximalDepth`,
  `IsRegularLocalRing.free_of_isBalancedBigCohenMacaulay`,
  `IsRegularLocalRing.nontrivial_and_free_of_isBalancedBigCohenMacaulay`: freeness of finitely
  generated maximal-depth and balanced big Cohen–Macaulay modules over regular local rings.
* `IsLocalRing.isCohenMacaulay_self_bigCohenMacaulay_tfae`,
  `IsLocalRing.isCohenMacaulay_bigCohenMacaulay_tfae`,
  `IsRegularLocalRing.isBalancedBigCohenMacaulay_self`,
  `IsArtinianRing.isBalancedBigCohenMacaulay_self`,
  `IsLocalRing.isBalancedBigCohenMacaulay_self_of_isDomain_of_krullDimLE_one`,
  `IsDiscreteValuationRing.isBalancedBigCohenMacaulay_self`: Cohen–Macaulay local ring equivalences
  and unconditional ring classes.
* `ZMod.isBalancedBigCohenMacaulay_four`, `ZMod.hasMaximalDepth_four`,
  `IsLocalRing.depth_quotient_maximalIdeal_eq_zero`, `IsLocalRing.depth_residueField_eq_zero`,
  `IsLocalRing.not_isBalancedBigCohenMacaulay_residueField_of_ringKrullDim_pos`,
  `TrivSqZeroExt.not_hasMaximalDepth_self`, `TrivSqZeroExt.not_isBalancedBigCohenMacaulay_self`,
  `TrivSqZeroExt.ringKrullDim_quotient_maximalIdeal_two_int`,
  `TrivSqZeroExt.depth_quotient_maximalIdeal_two_int`,
  `TrivSqZeroExt.not_isBalancedBigCohenMacaulay_quotient_maximalIdeal_two_int`: concrete positive
  and negative separation witnesses.
-/

@[expose] public section

universe u v

open CategoryTheory Pointwise

/-! ### Unrestricted depth shift and maximal depth of big Cohen–Macaulay modules -/

namespace IsLocalRing

section ArbitraryModuleDepthShift

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Small.{v} R]

/-- Scalar multiplication `r • 𝟙 M` by an element `r ∈ maximalIdeal R` induces the zero endomorphism
on `Ext (Shrink (R ⧸ maximalIdeal R)) M n` in every degree `n`, without any Noetherian or
finite-generation assumption. -/
theorem ext_comp_smul_id_eq_zero_of_mem_maximalIdeal {r : R} (hr : r ∈ maximalIdeal R) (n : ℕ)
    (e : CategoryTheory.Abelian.Ext
      (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) n) :
    e.comp (CategoryTheory.Abelian.Ext.mk₀ (r • 𝟙 (ModuleCat.of R M))) (add_zero n) = 0 := by
  have hmem : r ∈ Module.annihilator R (ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))) := by
    rwa [(Shrink.linearEquiv R (R ⧸ maximalIdeal R)).annihilator_eq, Ideal.annihilator_quotient]
  rw [CategoryTheory.Abelian.Ext.mk₀_smul, CategoryTheory.Abelian.Ext.comp_smul]
  exact CategoryTheory.Abelian.Ext.smul_eq_zero_of_mem_annihilator_left hmem _

end ArbitraryModuleDepthShift

end IsLocalRing

namespace RingTheory.Sequence

section DepthShift

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Small.{v} R]

/-- **Unrestricted sequence homological depth shift.** Over any commutative local ring `(R, 𝔪)` and
any `R`-module `M`, if `x : List R` is weakly `M`-regular with entries in `𝔪`, then
`depth (M ⧸ (Ideal.ofList x • ⊤)) + x.length = depth M` in `ℕ∞`. -/
theorem IsWeaklyRegular.depth_quot_ofList_smul_add_length {x : List R}
    (hreg : IsWeaklyRegular M x) (hmem : ∀ r ∈ x, r ∈ IsLocalRing.maximalIdeal R) :
    IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.ofList x • (⊤ : Submodule R M)))) + x.length =
      IsLocalRing.depth (ModuleCat.of R M) := by
  induction x generalizing M with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact IsLocalRing.depth_eq_of_linearEquiv
      (Submodule.quotEquivOfEqBot _ (by rw [Ideal.ofList_nil, Submodule.bot_smul]))
  | cons r rs ih =>
    obtain ⟨hr_reg, hrs_reg⟩ := (isWeaklyRegular_cons_iff M r rs).mp hreg
    have hr_mem : r ∈ IsLocalRing.maximalIdeal R := hmem r List.mem_cons_self
    have hrs_mem : ∀ s ∈ rs, s ∈ IsLocalRing.maximalIdeal R :=
      fun s hs ↦ hmem s (List.mem_cons_of_mem r hs)
    rw [IsLocalRing.depth_eq_of_linearEquiv
        (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs),
      List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc, ih hrs_reg hrs_mem,
      IsLocalRing.depth_quotSMulTop_succ_eq_depth hr_reg hr_mem]

end DepthShift

end RingTheory.Sequence

namespace Module

section BigCMMaximalDepth

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- For any big Cohen–Macaulay `R`-module `M` with respect to `x : List R` (not assumed finitely
generated), the maximal ideal `𝔪` of `R` is an associated prime of `M ⧸ (Ideal.ofList x • ⊤)`. -/
theorem IsBigCohenMacaulay.maximalIdeal_mem_associatedPrimes_quot_ofList_smul {x : List R}
    (h : IsBigCohenMacaulay R M x) :
    IsLocalRing.maximalIdeal R ∈
      associatedPrimes R (M ⧸ (Ideal.ofList x • (⊤ : Submodule R M))) := by
  have : IsNoetherianRing R := h.isNoetherianRing
  set Q := M ⧸ (Ideal.ofList x • (⊤ : Submodule R M))
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr h.isRegular.top_ne_smul.symm
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R Q
  have hp' : IsAssociatedPrime p Q := AssociatedPrimes.mem_iff.mp hp
  have hann : Ideal.ofList x ≤ p := by
    refine le_trans (fun r hr ↦ mem_annihilator.mpr fun q ↦ ?_)
      (Submodule.annihilator_top (R := R) (M := Q) ▸ hp'.annihilator_le)
    induction q using Submodule.Quotient.induction_on with | H m => ?_
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have hmax_le : IsLocalRing.maximalIdeal R ≤ p := by
    rw [← h.isListSystemOfParameters.radical_ofList_eq_maximalIdeal]
    exact hp'.isPrime.isRadical.radical_le_iff.mpr hann
  have hp_eq : p = IsLocalRing.maximalIdeal R :=
    le_antisymm (IsLocalRing.le_maximalIdeal hp'.isPrime.ne_top) hmax_le
  exact hp_eq ▸ hp

/-- For any big Cohen–Macaulay `R`-module `M` with respect to `x : List R`, the quotient
`M ⧸ (Ideal.ofList x • ⊤)` has homological depth `0`. -/
theorem IsBigCohenMacaulay.depth_quot_ofList_smul_eq_zero [Small.{v} R] {x : List R}
    (h : IsBigCohenMacaulay R M x) :
    IsLocalRing.depth (ModuleCat.of R (M ⧸ (Ideal.ofList x • (⊤ : Submodule R M)))) = 0 := by
  have : IsNoetherianRing R := h.isNoetherianRing
  exact (Ideal.FG.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes
    (IsNoetherian.noetherian _)).mpr
    h.maximalIdeal_mem_associatedPrimes_quot_ofList_smul

/-- Every big Cohen–Macaulay `R`-module `M` with respect to `x : List R` has homological depth
equal to `x.length`. -/
theorem IsBigCohenMacaulay.depth_eq_length [Small.{v} R] {x : List R}
    (h : IsBigCohenMacaulay R M x) :
    IsLocalRing.depth (ModuleCat.of R M) = x.length := by
  rw [← IsLocalRing.depth_add_length_eq_depth_of_isRegular x h.isRegular,
    h.depth_quot_ofList_smul_eq_zero, zero_add]

/-- **Maximal depth of big Cohen–Macaulay modules.** Every (possibly infinitely generated) big
Cohen–Macaulay `R`-module `M` has maximal depth `depth M = ringKrullDim R`. -/
theorem IsBigCohenMacaulay.hasMaximalDepth [Small.{v} R] {x : List R}
    (h : IsBigCohenMacaulay R M x) : HasMaximalDepth R M := by
  rw [hasMaximalDepth_iff, h.depth_eq_length, WithBot.coe_natCast]
  exact h.isListSystemOfParameters.length_eq_ringKrullDim

/-- Every (possibly infinitely generated) balanced big Cohen–Macaulay `R`-module `M` has maximal
depth over `R`. -/
theorem IsBalancedBigCohenMacaulay.hasMaximalDepth [Small.{v} R]
    (h : IsBalancedBigCohenMacaulay R M) : HasMaximalDepth R M := by
  obtain ⟨_, hx⟩ := h.exists_isBigCohenMacaulay
  exact hx.hasMaximalDepth

end BigCMMaximalDepth

/-! ### Finitely generated maximal Cohen–Macaulay modules -/

section FiniteModules

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Small.{v} R]

/-- A finitely generated Cohen–Macaulay module `M` of full support dimension
`supportDim R M = ringKrullDim R` is big Cohen–Macaulay with respect to every list system of
parameters `x` of `R`. -/
theorem IsCohenMacaulay.isBigCohenMacaulay_of_supportDim_eq (h : IsCohenMacaulay R M)
    (hdim : supportDim R M = ringKrullDim R) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) : IsBigCohenMacaulay R M x := by
  have : IsNoetherianRing R := hx.isNoetherianRing
  rw [isBigCohenMacaulay_iff]
  refine ⟨hx, h.isRegular_of_le_radical (fun _ hr ↦ hx.mem_maximalIdeal hr) ?_
    (hx.length_eq_ringKrullDim.trans hdim.symm)⟩
  rw [← hx.radical_ofList_eq_maximalIdeal]
  exact Ideal.radical_mono le_sup_left

/-- Over a Noetherian local ring `R`, any finitely generated Cohen–Macaulay `R`-module `M` with
`supportDim R M = ringKrullDim R` is balanced big Cohen–Macaulay. -/
theorem IsCohenMacaulay.isBalancedBigCohenMacaulay_of_supportDim_eq [IsNoetherianRing R]
    (h : IsCohenMacaulay R M) (hdim : supportDim R M = ringKrullDim R) :
    IsBalancedBigCohenMacaulay R M :=
  isBalancedBigCohenMacaulay_iff_forall_isBigCohenMacaulay.mpr
    fun _ hx ↦ h.isBigCohenMacaulay_of_supportDim_eq hdim hx

/-- Over a Noetherian local ring `R`, any finitely generated `R`-module `M` of maximal depth has
full support dimension `supportDim R M = ringKrullDim R`. -/
theorem HasMaximalDepth.supportDim_eq_ringKrullDim [IsNoetherianRing R]
    (h : HasMaximalDepth R M) : supportDim R M = ringKrullDim R := by
  have : Nontrivial M := h.nontrivial
  exact le_antisymm (supportDim_le_ringKrullDim R M)
    (h.depth_eq ▸ IsLocalRing.depth_le_supportDim)

/-- Over a Noetherian local ring `R`, any finitely generated `R`-module `M` of maximal depth is
Cohen–Macaulay. -/
theorem HasMaximalDepth.isCohenMacaulay [IsNoetherianRing R]
    (h : HasMaximalDepth R M) : IsCohenMacaulay R M := by
  have : Nontrivial M := h.nontrivial
  exact isCohenMacaulay_iff_depth_eq.mpr (h.depth_eq.trans h.supportDim_eq_ringKrullDim.symm)

end FiniteModules

/-- **Four-way equivalence for finitely generated modules over a Noetherian local ring.** For a
finitely generated module `M` over `(R, 𝔪)`, classical maximal Cohen–Macaulayness, balanced big
Cohen–Macaulayness, big Cohen–Macaulayness for some sequence, and maximal depth coincide. -/
theorem finite_bigCohenMacaulay_tfae (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Small.{v} R] :
    List.TFAE
      [Nontrivial M ∧ IsCohenMacaulay R M ∧ supportDim R M = ringKrullDim R,
        IsBalancedBigCohenMacaulay R M,
        ∃ x : List R, IsBigCohenMacaulay R M x,
        HasMaximalDepth R M] := by
  tfae_have 1 → 2 := fun ⟨_, hcm, hdim⟩ ↦ hcm.isBalancedBigCohenMacaulay_of_supportDim_eq hdim
  tfae_have 2 → 3 := fun h ↦ h.exists_isBigCohenMacaulay
  tfae_have 3 → 4 := fun ⟨_, hx⟩ ↦ hx.hasMaximalDepth
  tfae_have 4 → 1 := fun h ↦ ⟨h.nontrivial, h.isCohenMacaulay, h.supportDim_eq_ringKrullDim⟩
  tfae_finish

section FiniteModuleIffs

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M] [Small.{v} R]

/-- Over a Noetherian local ring, a finitely generated module is balanced big Cohen–Macaulay if and
only if it has maximal depth. -/
theorem isBalancedBigCohenMacaulay_iff_hasMaximalDepth_of_finite :
    IsBalancedBigCohenMacaulay R M ↔ HasMaximalDepth R M :=
  (finite_bigCohenMacaulay_tfae R M).out 2 4

/-- Over a Noetherian local ring, a finitely generated module is big Cohen–Macaulay with respect to
some parameter sequence if and only if it has maximal depth. -/
theorem exists_isBigCohenMacaulay_iff_hasMaximalDepth_of_finite :
    (∃ x : List R, IsBigCohenMacaulay R M x) ↔ HasMaximalDepth R M :=
  (finite_bigCohenMacaulay_tfae R M).out 3 4

/-- Over a Noetherian local ring, a finitely generated module `M` is balanced big Cohen–Macaulay if
and only if `M` is Cohen–Macaulay of full support dimension `supportDim R M = ringKrullDim R`. -/
theorem isBalancedBigCohenMacaulay_iff_isCohenMacaulay_and_supportDim_eq :
    IsBalancedBigCohenMacaulay R M ↔ IsCohenMacaulay R M ∧ supportDim R M = ringKrullDim R :=
  ⟨fun h ↦ ⟨h.hasMaximalDepth.isCohenMacaulay, h.hasMaximalDepth.supportDim_eq_ringKrullDim⟩,
    fun ⟨hcm, hdim⟩ ↦ hcm.isBalancedBigCohenMacaulay_of_supportDim_eq hdim⟩

end FiniteModuleIffs

end Module

/-! ### Freeness over regular local rings -/

namespace IsRegularLocalRing

section FreeOfMaximalDepth

variable {R : Type u} {M : Type v} [CommRing R] [IsRegularLocalRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Every finitely generated module of maximal depth over a regular local ring is free. -/
theorem free_of_hasMaximalDepth [Small.{v} R] (h : Module.HasMaximalDepth R M) :
    Module.Free R M :=
  TauCeti.IsRegularLocalRing.free_of_ringKrullDim_le_depth M h.depth_eq.ge

/-- Every finitely generated module of maximal depth over a regular local ring is nontrivial and
free. -/
theorem nontrivial_and_free_of_hasMaximalDepth [Small.{v} R] (h : Module.HasMaximalDepth R M) :
    Nontrivial M ∧ Module.Free R M :=
  ⟨h.nontrivial, free_of_hasMaximalDepth h⟩

/-- Every finitely generated balanced big Cohen–Macaulay module over a regular local ring is free,
without universe size restrictions on `M`. -/
theorem free_of_isBalancedBigCohenMacaulay (h : Module.IsBalancedBigCohenMacaulay R M) :
    Module.Free R M := by
  let e : ULift.{u} M ≃ₗ[R] M := ULift.moduleEquiv
  have hU : Module.IsBalancedBigCohenMacaulay R (ULift.{u} M) :=
    e.isBalancedBigCohenMacaulay_iff.mpr h
  have : Module.Finite R (ULift.{u} M) := Module.Finite.equiv e.symm
  have : Module.Free R (ULift.{u} M) := free_of_hasMaximalDepth hU.hasMaximalDepth
  exact Module.Free.of_equiv e

/-- Every finitely generated balanced big Cohen–Macaulay module over a regular local ring is
nontrivial and free. -/
theorem nontrivial_and_free_of_isBalancedBigCohenMacaulay
    (h : Module.IsBalancedBigCohenMacaulay R M) : Nontrivial M ∧ Module.Free R M :=
  ⟨h.nontrivial, free_of_isBalancedBigCohenMacaulay h⟩

end FreeOfMaximalDepth

end IsRegularLocalRing

/-! ### Cohen–Macaulay local rings and unconditional ring classes -/

section SelfAndCMRings

/-- If a local ring `R` is Cohen–Macaulay as a module over itself, then `R` is big Cohen–Macaulay
over itself with respect to every list system of parameters `x`. -/
theorem Module.IsCohenMacaulay.isBigCohenMacaulay_self {R : Type u} [CommRing R] [IsLocalRing R]
    (h : Module.IsCohenMacaulay R R) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) : Module.IsBigCohenMacaulay R R x :=
  h.isBigCohenMacaulay_of_supportDim_eq (Module.supportDim_self_eq_ringKrullDim R) hx

/-- A Noetherian local ring `R` that is Cohen–Macaulay over itself is balanced big Cohen–Macaulay
over itself. -/
theorem Module.IsCohenMacaulay.isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (h : Module.IsCohenMacaulay R R) :
    Module.IsBalancedBigCohenMacaulay R R :=
  h.isBalancedBigCohenMacaulay_of_supportDim_eq (Module.supportDim_self_eq_ringKrullDim R)

/-- A local ring `R` that is Cohen–Macaulay over itself has maximal depth over itself. -/
theorem Module.IsCohenMacaulay.hasMaximalDepth_self {R : Type u} [CommRing R] [IsLocalRing R]
    (h : Module.IsCohenMacaulay R R) : Module.HasMaximalDepth R R :=
  Module.hasMaximalDepth_iff.mpr (h.depth_eq.trans (Module.supportDim_self_eq_ringKrullDim R))

/-- A Cohen–Macaulay local ring `R` is big Cohen–Macaulay over itself with respect to every list
system of parameters `x`. -/
theorem TauCeti.Ring.IsCohenMacaulay.isBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) : Module.IsBigCohenMacaulay R R x :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).isBigCohenMacaulay_self hx

/-- Every Cohen–Macaulay local ring `R` is balanced big Cohen–Macaulay over itself. -/
theorem TauCeti.Ring.IsCohenMacaulay.isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] :
    Module.IsBalancedBigCohenMacaulay R R :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).isBalancedBigCohenMacaulay_self

/-- Every Cohen–Macaulay local ring `R` has maximal depth over itself. -/
theorem TauCeti.Ring.IsCohenMacaulay.hasMaximalDepth_self {R : Type u} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] : Module.HasMaximalDepth R R :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).hasMaximalDepth_self

namespace IsLocalRing

/-- **Four-way characterization of Cohen–Macaulayness of the regular module `R`.** Over a
commutative Noetherian local ring `R`, `Module.IsCohenMacaulay R R`, balanced big Cohen–Macaulayness
of `R`, big Cohen–Macaulayness of `R` for some sequence, and maximal depth of `R` are equivalent. -/
theorem isCohenMacaulay_self_bigCohenMacaulay_tfae (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    List.TFAE
      [Module.IsCohenMacaulay R R,
        Module.IsBalancedBigCohenMacaulay R R,
        ∃ x : List R, Module.IsBigCohenMacaulay R R x,
        Module.HasMaximalDepth R R] := by
  tfae_have 1 → 2 := fun h ↦ h.isBalancedBigCohenMacaulay_self
  tfae_have 2 → 3 := fun h ↦ h.exists_isBigCohenMacaulay
  tfae_have 3 → 4 := fun ⟨_, hx⟩ ↦ hx.hasMaximalDepth
  tfae_have 4 → 1 := fun h ↦ h.isCohenMacaulay
  tfae_finish

/-- **Five-way characterization of Cohen–Macaulay local rings.** Over a commutative Noetherian local
ring `R`, `TauCeti.Ring.IsCohenMacaulay R`, `Module.IsCohenMacaulay R R`, balanced big
Cohen–Macaulayness of `R`, big Cohen–Macaulayness of `R` for some sequence, and maximal depth of `R`
are equivalent. -/
theorem isCohenMacaulay_bigCohenMacaulay_tfae (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    List.TFAE
      [TauCeti.Ring.IsCohenMacaulay R,
        Module.IsCohenMacaulay R R,
        Module.IsBalancedBigCohenMacaulay R R,
        ∃ x : List R, Module.IsBigCohenMacaulay R R x,
        Module.HasMaximalDepth R R] := by
  tfae_have 1 ↔ 2 := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing
  tfae_have 2 → 3 := fun h ↦ h.isBalancedBigCohenMacaulay_self
  tfae_have 3 → 4 := fun h ↦ h.exists_isBigCohenMacaulay
  tfae_have 4 → 5 := fun ⟨_, hx⟩ ↦ hx.hasMaximalDepth
  tfae_have 5 → 2 := fun h ↦ h.isCohenMacaulay
  tfae_finish

/-- Over a Noetherian local ring `R`, `R` is Cohen–Macaulay as an `R`-module if and only if `R` is
balanced big Cohen–Macaulay over itself. -/
theorem isCohenMacaulay_self_iff_isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    Module.IsCohenMacaulay R R ↔ Module.IsBalancedBigCohenMacaulay R R :=
  (isCohenMacaulay_self_bigCohenMacaulay_tfae R).out 1 2

/-- Over a Noetherian local ring `R`, `R` is Cohen–Macaulay as an `R`-module if and only if `R` is
big Cohen–Macaulay over itself with respect to some parameter sequence. -/
theorem isCohenMacaulay_self_iff_exists_isBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] :
    Module.IsCohenMacaulay R R ↔ ∃ x : List R, Module.IsBigCohenMacaulay R R x :=
  (isCohenMacaulay_self_bigCohenMacaulay_tfae R).out 1 3

/-- Over any commutative local ring `R`, `R` is Cohen–Macaulay as an `R`-module if and only if `R`
has maximal depth over itself. -/
theorem isCohenMacaulay_self_iff_hasMaximalDepth_self {R : Type u} [CommRing R] [IsLocalRing R] :
    Module.IsCohenMacaulay R R ↔ Module.HasMaximalDepth R R := by
  rw [Module.isCohenMacaulay_iff_depth_eq, Module.supportDim_self_eq_ringKrullDim,
    Module.hasMaximalDepth_iff]

/-- Over any commutative local ring `R`, `R` is a Cohen–Macaulay ring if and only if `R` is
balanced big Cohen–Macaulay over itself (both sides include Noetherianity of `R`). -/
theorem isCohenMacaulay_ring_iff_isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] :
    TauCeti.Ring.IsCohenMacaulay R ↔ Module.IsBalancedBigCohenMacaulay R R :=
  ⟨fun _ ↦ TauCeti.Ring.IsCohenMacaulay.isBalancedBigCohenMacaulay_self, fun h ↦ by
    have : IsNoetherianRing R := h.isNoetherianRing
    exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr h.hasMaximalDepth.isCohenMacaulay⟩

/-- Over a Noetherian local ring `R`, `R` is a Cohen–Macaulay ring if and only if `R` has maximal
depth over itself. -/
theorem isCohenMacaulay_ring_iff_hasMaximalDepth_self {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    TauCeti.Ring.IsCohenMacaulay R ↔ Module.HasMaximalDepth R R :=
  (isCohenMacaulay_bigCohenMacaulay_tfae R).out 1 5

/-- Every commutative Noetherian local domain of Krull dimension at most one is balanced big
Cohen–Macaulay over itself. -/
theorem isBalancedBigCohenMacaulay_self_of_isDomain_of_krullDimLE_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Ring.KrullDimLE 1 R] :
    Module.IsBalancedBigCohenMacaulay R R :=
  (Module.isCohenMacaulay_self_of_isDomain_of_krullDimLE_one
    (R := R)).isBalancedBigCohenMacaulay_self

/-- Every commutative Noetherian local domain of Krull dimension at most one has maximal depth over
itself. -/
theorem hasMaximalDepth_self_of_isDomain_of_krullDimLE_one {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Ring.KrullDimLE 1 R] :
    Module.HasMaximalDepth R R :=
  (isBalancedBigCohenMacaulay_self_of_isDomain_of_krullDimLE_one (R := R)).hasMaximalDepth

end IsLocalRing

/-- In a regular local ring `(R, 𝔪)`, any list of length at most `spanFinrank 𝔪` generating `𝔪`
witnesses `Module.IsBigCohenMacaulay R R rs`. -/
theorem IsRegularLocalRing.isBigCohenMacaulay_self_of_ofList_eq_maximalIdeal {R : Type u}
    [CommRing R] [IsRegularLocalRing R] {rs : List R}
    (hspan : Ideal.ofList rs = IsLocalRing.maximalIdeal R)
    (hlen : rs.length ≤ (IsLocalRing.maximalIdeal R).spanFinrank) :
    Module.IsBigCohenMacaulay R R rs :=
  ⟨IsRegularLocalRing.isListSystemOfParameters_of_ofList_eq_maximalIdeal hspan hlen,
    TauCeti.IsRegularLocalRing.isRegular_of_ofList_eq_maximalIdeal hspan hlen⟩

/-- Every regular local ring `R` is balanced big Cohen–Macaulay over itself. -/
theorem IsRegularLocalRing.isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsRegularLocalRing R] : Module.IsBalancedBigCohenMacaulay R R :=
  (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := R)).isBalancedBigCohenMacaulay_self

/-- Every regular local ring `R` has maximal depth over itself. -/
theorem IsRegularLocalRing.hasMaximalDepth_self {R : Type u} [CommRing R]
    [IsRegularLocalRing R] : Module.HasMaximalDepth R R :=
  (IsRegularLocalRing.isBalancedBigCohenMacaulay_self (R := R)).hasMaximalDepth

/-- Every commutative Artinian local ring `R` is big Cohen–Macaulay over itself with respect to the
empty parameter list `[]`. -/
theorem IsArtinianRing.isBigCohenMacaulay_nil_self {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] : Module.IsBigCohenMacaulay R R [] :=
  ⟨IsLocalRing.isListSystemOfParameters_nil_iff.mpr
    (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance),
    RingTheory.Sequence.IsRegular.nil R R⟩

/-- Every commutative Artinian local ring `R` is balanced big Cohen–Macaulay over itself. -/
theorem IsArtinianRing.isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] : Module.IsBalancedBigCohenMacaulay R R :=
  (Module.isCohenMacaulay_of_krullDimLE_zero (R := R) (M := R)).isBalancedBigCohenMacaulay_self

/-- Every commutative Artinian local ring `R` has maximal depth (`0 = dim R`) over itself. -/
theorem IsArtinianRing.hasMaximalDepth_self {R : Type u} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] : Module.HasMaximalDepth R R :=
  (IsArtinianRing.isBalancedBigCohenMacaulay_self (R := R)).hasMaximalDepth

/-- Every discrete valuation ring `R` is balanced big Cohen–Macaulay over itself. -/
theorem IsDiscreteValuationRing.isBalancedBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] : Module.IsBalancedBigCohenMacaulay R R :=
  IsLocalRing.isBalancedBigCohenMacaulay_self_of_isDomain_of_krullDimLE_one

/-- Every discrete valuation ring `R` has maximal depth (`1 = dim R`) over itself. -/
theorem IsDiscreteValuationRing.hasMaximalDepth_self {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : Module.HasMaximalDepth R R :=
  IsLocalRing.hasMaximalDepth_self_of_isDomain_of_krullDimLE_one

end SelfAndCMRings

/-! ### Concrete positive and negative separation witnesses -/

namespace ZMod

/-- The non-reduced Artinian local ring `ZMod 4` is big Cohen–Macaulay over itself with respect to
`[]`. -/
theorem isBigCohenMacaulay_nil_four : Module.IsBigCohenMacaulay (ZMod 4) (ZMod 4) [] :=
  IsArtinianRing.isBigCohenMacaulay_nil_self

/-- The non-reduced Artinian local ring `ZMod 4` is balanced big Cohen–Macaulay over itself. -/
theorem isBalancedBigCohenMacaulay_four : Module.IsBalancedBigCohenMacaulay (ZMod 4) (ZMod 4) :=
  IsArtinianRing.isBalancedBigCohenMacaulay_self

/-- The non-reduced Artinian local ring `ZMod 4` has maximal depth (`0 = dim (ZMod 4)`) over
itself. -/
theorem hasMaximalDepth_four : Module.HasMaximalDepth (ZMod 4) (ZMod 4) :=
  IsArtinianRing.hasMaximalDepth_self

end ZMod

namespace IsLocalRing

/-- Over any commutative local ring `(R, 𝔪)` (not assumed Noetherian), the quotient module
`R ⧸ maximalIdeal R` has homological depth `0` over `R`. -/
@[simp]
theorem depth_quotient_maximalIdeal_eq_zero (R : Type u) [CommRing R] [IsLocalRing R] :
    depth (ModuleCat.of R (R ⧸ maximalIdeal R)) = 0 := by
  have : Nontrivial (R ⧸ maximalIdeal R) :=
    Submodule.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal R).ne_top
  rw [depth_eq_zero_iff_nontrivial_linearMap]
  refine ⟨⟨LinearMap.id, 0, fun hf ↦ one_ne_zero (α := R ⧸ maximalIdeal R) ?_⟩⟩
  simpa using DFunLike.congr_fun hf 1

/-- Over any commutative local ring `(R, 𝔪)` (not assumed Noetherian), the residue field
`IsLocalRing.ResidueField R` has homological depth `0` over `R`. -/
@[simp]
theorem depth_residueField_eq_zero (R : Type u) [CommRing R] [IsLocalRing R] :
    depth (ModuleCat.of R (ResidueField R)) = 0 := by
  rw [depth_eq_zero_iff_nontrivial_linearMap]
  let f : R ⧸ maximalIdeal R →ₗ[R] ResidueField R :=
    (maximalIdeal R).liftQ (Algebra.linearMap R (ResidueField R)) fun r hr ↦ by
      rw [LinearMap.mem_ker, Algebra.linearMap_apply, ResidueField.algebraMap_eq,
        residue_eq_zero_iff]
      exact hr
  refine ⟨⟨f, 0, fun hf ↦ one_ne_zero (α := ResidueField R) ?_⟩⟩
  have h1 := DFunLike.congr_fun hf (Submodule.Quotient.mk 1)
  rw [Submodule.liftQ_apply, Algebra.linearMap_apply, map_one, LinearMap.zero_apply] at h1
  exact h1

/-- Over any commutative local ring `R` of positive Krull dimension (`0 < ringKrullDim R`), the
residue field `ResidueField R` fails to have maximal depth over `R`. -/
theorem not_hasMaximalDepth_residueField_of_ringKrullDim_pos {R : Type u} [CommRing R]
    [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    ¬ Module.HasMaximalDepth R (ResidueField R) := fun h ↦ by
  have h0 : ringKrullDim R = 0 := by
    rw [← h.depth_eq, depth_residueField_eq_zero R, WithBot.coe_zero]
  exact hdim.ne' h0

/-- Over any commutative local ring `R` with `0 < ringKrullDim R`, the residue field
`ResidueField R` is not big Cohen–Macaulay with respect to any sequence `x : List R`. -/
theorem not_isBigCohenMacaulay_residueField_of_ringKrullDim_pos {R : Type u} [CommRing R]
    [IsLocalRing R] (hdim : 0 < ringKrullDim R) (x : List R) :
    ¬ Module.IsBigCohenMacaulay R (ResidueField R) x := fun h ↦
  not_hasMaximalDepth_residueField_of_ringKrullDim_pos hdim h.hasMaximalDepth

/-- Over any commutative local ring `R` with `0 < ringKrullDim R`, the residue field
`ResidueField R` is not balanced big Cohen–Macaulay over `R`. -/
theorem not_isBalancedBigCohenMacaulay_residueField_of_ringKrullDim_pos {R : Type u} [CommRing R]
    [IsLocalRing R] (hdim : 0 < ringKrullDim R) :
    ¬ Module.IsBalancedBigCohenMacaulay R (ResidueField R) := fun h ↦
  not_hasMaximalDepth_residueField_of_ringKrullDim_pos hdim h.hasMaximalDepth

end IsLocalRing

namespace Localization.AtPrime

private lemma ringKrullDim_two_int_pos :
    0 < ringKrullDim (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  rw [ringKrullDim_span_two_int]
  exact zero_lt_one

/-- The residue field of `ℤ_(2)` does not have maximal depth over `ℤ_(2)`. -/
theorem not_hasMaximalDepth_residueField_two_int :
    ¬ Module.HasMaximalDepth (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :=
  IsLocalRing.not_hasMaximalDepth_residueField_of_ringKrullDim_pos ringKrullDim_two_int_pos

/-- The residue field of `ℤ_(2)` is not big Cohen–Macaulay over `ℤ_(2)` with respect to any sequence
`x`. -/
theorem not_isBigCohenMacaulay_residueField_two_int
    (x : List (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :
    ¬ Module.IsBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) x :=
  IsLocalRing.not_isBigCohenMacaulay_residueField_of_ringKrullDim_pos ringKrullDim_two_int_pos x

/-- The residue field of `ℤ_(2)` is not balanced big Cohen–Macaulay over `ℤ_(2)`. -/
theorem not_isBalancedBigCohenMacaulay_residueField_two_int :
    ¬ Module.IsBalancedBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :=
  IsLocalRing.not_isBalancedBigCohenMacaulay_residueField_of_ringKrullDim_pos
    ringKrullDim_two_int_pos

end Localization.AtPrime

namespace TrivSqZeroExt

section GeneralLocalRing

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Small.{v} R]

/-- Over any local ring `R` with `ringKrullDim R ≠ 0` and any `R`-module `M` of depth `0`, the
trivial square-zero extension `TrivSqZeroExt R M` does not have maximal depth over itself. -/
theorem not_hasMaximalDepth_self (hM : IsLocalRing.depth (ModuleCat.of R M) = 0)
    (hR : ringKrullDim R ≠ 0) :
    ¬ Module.HasMaximalDepth (TrivSqZeroExt R M) (TrivSqZeroExt R M) := fun h ↦ by
  have h0 := h.depth_eq
  rw [TrivSqZeroExt.depth_eq_zero hM, TrivSqZeroExt.ringKrullDim_eq, WithBot.coe_zero] at h0
  exact hR h0.symm

/-- Over any local ring `R` with `ringKrullDim R ≠ 0` and any `R`-module `M` of depth `0`,
`TrivSqZeroExt R M` is not big Cohen–Macaulay over itself with respect to any sequence `x`. -/
theorem not_isBigCohenMacaulay_self (hM : IsLocalRing.depth (ModuleCat.of R M) = 0)
    (hR : ringKrullDim R ≠ 0) (x : List (TrivSqZeroExt R M)) :
    ¬ Module.IsBigCohenMacaulay (TrivSqZeroExt R M) (TrivSqZeroExt R M) x := fun h ↦
  not_hasMaximalDepth_self hM hR h.hasMaximalDepth

/-- Over any local ring `R` with `ringKrullDim R ≠ 0` and any `R`-module `M` of depth `0`,
`TrivSqZeroExt R M` is not balanced big Cohen–Macaulay over itself. -/
theorem not_isBalancedBigCohenMacaulay_self (hM : IsLocalRing.depth (ModuleCat.of R M) = 0)
    (hR : ringKrullDim R ≠ 0) :
    ¬ Module.IsBalancedBigCohenMacaulay (TrivSqZeroExt R M) (TrivSqZeroExt R M) := fun h ↦
  not_hasMaximalDepth_self hM hR h.hasMaximalDepth

end GeneralLocalRing

section ConcreteTwoIntWitness

private abbrev LocTwoInt := Localization.AtPrime (Ideal.span {(2 : ℤ)})

/-- The Noetherian local trivial square-zero extension `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` has
Krull dimension `1`. -/
theorem ringKrullDim_quotient_maximalIdeal_two_int :
    ringKrullDim
      (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) = 1 := by
  rw [TrivSqZeroExt.ringKrullDim_eq]
  exact Localization.AtPrime.ringKrullDim_span_two_int

/-- The Noetherian local trivial square-zero extension `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` has
homological depth `0` over itself. -/
theorem depth_quotient_maximalIdeal_two_int :
    IsLocalRing.depth
      (ModuleCat.of
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))) = 0 :=
  TrivSqZeroExt.depth_eq_zero (IsLocalRing.depth_quotient_maximalIdeal_eq_zero LocTwoInt)

/-- The one-dimensional Noetherian local ring `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` does not have
maximal depth over itself. -/
theorem not_hasMaximalDepth_quotient_maximalIdeal_two_int :
    ¬ Module.HasMaximalDepth
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) :=
  not_hasMaximalDepth_self (IsLocalRing.depth_quotient_maximalIdeal_eq_zero LocTwoInt)
    (by rw [Localization.AtPrime.ringKrullDim_span_two_int]; exact one_ne_zero)

/-- The one-dimensional Noetherian local ring `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` is not big
Cohen–Macaulay over itself with respect to any sequence `x`. -/
theorem not_isBigCohenMacaulay_quotient_maximalIdeal_two_int
    (x : List (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))) :
    ¬ Module.IsBigCohenMacaulay
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) x :=
  not_isBigCohenMacaulay_self (IsLocalRing.depth_quotient_maximalIdeal_eq_zero LocTwoInt)
    (by rw [Localization.AtPrime.ringKrullDim_span_two_int]; exact one_ne_zero) x

/-- The one-dimensional Noetherian local ring `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` is not
balanced big Cohen–Macaulay over itself. -/
theorem not_isBalancedBigCohenMacaulay_quotient_maximalIdeal_two_int :
    ¬ Module.IsBalancedBigCohenMacaulay
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))))
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) :=
  not_isBalancedBigCohenMacaulay_self (IsLocalRing.depth_quotient_maximalIdeal_eq_zero LocTwoInt)
    (by rw [Localization.AtPrime.ringKrullDim_span_two_int]; exact one_ne_zero)

/-- The one-dimensional Noetherian local ring `ℤ_(2) ⋉ (ℤ_(2) ⧸ maximalIdeal ℤ_(2))` is not a
Cohen–Macaulay ring. -/
theorem not_isCohenMacaulay_ring_quotient_maximalIdeal_two_int :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (TrivSqZeroExt (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
          (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
            IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))) := fun h ↦
  not_isBalancedBigCohenMacaulay_quotient_maximalIdeal_two_int
    (IsLocalRing.isCohenMacaulay_ring_iff_isBalancedBigCohenMacaulay_self.mp h)

end ConcreteTwoIntWitness

end TrivSqZeroExt
