module

public import PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters
public import Mathlib.RingTheory.Depth.Basic

import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Big Cohen–Macaulay, Balanced Big Cohen–Macaulay, and Maximal-Depth Modules

Let `(R, 𝔪)` be a commutative local ring and `M` an `R`-module (not assumed finitely generated).
Building on `IsLocalRing.IsSystemOfParameters` and `IsLocalRing.IsListSystemOfParameters` from
`PaperLib.RingTheory.BigCohenMacaulay.SystemOfParameters`, this module introduces the three
foundational module-theoretic notions of big Cohen–Macaulay theory:

* *Big Cohen–Macaulayness* with respect to a list `x : List R` (`Module.IsBigCohenMacaulay R M x`):
  `x` is a list system of parameters of `R` and an `M`-regular sequence.
* *Balanced big Cohen–Macaulayness* (`Module.IsBalancedBigCohenMacaulay R M`): `R` is Noetherian,
  `𝔪 M ≠ M`, and every list system of parameters of `R` is an `M`-regular sequence.
* *Maximal depth* (`Module.HasMaximalDepth R M`): the homological depth
  `IsLocalRing.depth (ModuleCat.of R M)` equals `ringKrullDim R` in `WithBot ℕ∞`.

For an arbitrary (possibly infinitely generated) big Cohen–Macaulay module `M` with respect to `x`,
Noetherianity of `R` and `(Ideal.ofList x).radical = 𝔪` force `𝔪 ^ n ≤ Ideal.ofList x` for some
`n`, so `(⊤ : Submodule R M) ≠ Ideal.ofList x • ⊤` automatically upgrades to `𝔪 • ⊤ ≠ ⊤`
(`Module.IsBigCohenMacaulay.maximalIdeal_smul_top_ne_top`). Over a Noetherian local ring, this
yields the three-way equivalence (`Module.isBalancedBigCohenMacaulay_tfae`) between balanced big
Cohen–Macaulayness, `𝔪 M ≠ M` together with weak regularity of every system of parameters, and big
Cohen–Macaulayness with respect to every system of parameters.

We also prove invariance under `R`-linear equivalences across module universes and `ModuleCat`
isomorphisms, stability of balanced big Cohen–Macaulayness under permutations and positive powers
of systems of parameters, quotient-ring concatenation splitting of regular sequences
(`RingTheory.Sequence.isRegular_append_iff'`), descent of big Cohen–Macaulayness modulo the initial
parameter (`Module.IsBigCohenMacaulay.quotSMulTop`), direct-sum (`M × N`) stability for weakly
regular sequences, regular sequences, big Cohen–Macaulay modules, balanced big Cohen–Macaulay
modules, and maximal-depth modules via the computable quotient isomorphism `QuotSMulTop.prodEquiv`,
specializations over fields, and concrete `[Nontrivial]` positive and negative witnesses over `ℚ`
and `Localization.AtPrime (Ideal.span {(2 : ℤ)})`.

## Main declarations

* `Module.IsBigCohenMacaulay`, `Module.IsBalancedBigCohenMacaulay`, `Module.HasMaximalDepth`:
  big Cohen–Macaulay, balanced big Cohen–Macaulay, and maximal-depth predicates over a local ring.
* `Module.IsBigCohenMacaulay.maximalIdeal_smul_top_ne_top`: `𝔪 M ≠ M` for any big Cohen–Macaulay
  module `M`, without finiteness assumptions on `M`.
* `Module.isBalancedBigCohenMacaulay_iff_isWeaklyRegular`,
  `Module.isBalancedBigCohenMacaulay_iff_forall_isBigCohenMacaulay`,
  `Module.isBalancedBigCohenMacaulay_tfae`: equivalent characterizations of balanced big
  Cohen–Macaulay modules over a Noetherian local ring.
* `Module.HasMaximalDepth.depth_lt_top`, `Module.HasMaximalDepth.nontrivial`,
  `Module.hasMaximalDepth_iff_depth_eq_of_ringKrullDim_eq_natCast`: finiteness of depth and
  nontriviality of maximal-depth modules over Noetherian local rings.
* `LinearEquiv.isBigCohenMacaulay_iff`, `LinearEquiv.isBalancedBigCohenMacaulay_iff`,
  `LinearEquiv.hasMaximalDepth_iff`, `CategoryTheory.Iso.hasMaximalDepth_iff`: invariance under
  linear equivalences across universes and `ModuleCat` isomorphisms.
* `Module.IsBalancedBigCohenMacaulay.isBigCohenMacaulay_of_perm`,
  `Module.IsBalancedBigCohenMacaulay.isBigCohenMacaulay_map_pow`: permutation and positive-power
  stability of parameter sequences on balanced big Cohen–Macaulay modules.
* `RingTheory.Sequence.isRegular_append_iff'`,
  `IsLocalRing.IsListSystemOfParameters.map_quotientMk_of_cons`,
  `Module.IsBigCohenMacaulay.quotSMulTop`, `Module.IsBigCohenMacaulay.isRegular_take`,
  `Module.IsBigCohenMacaulay.isRegular_quot_of_append`: prefix and quotient stability of regular
  sequences and big Cohen–Macaulay modules.
* `QuotSMulTop.prodEquiv`, `RingTheory.Sequence.isWeaklyRegular_prod_iff`,
  `RingTheory.Sequence.IsWeaklyRegular.prod`, `RingTheory.Sequence.IsRegular.prod`,
  `Module.IsBigCohenMacaulay.prod`, `Module.IsBalancedBigCohenMacaulay.prod`,
  `Module.HasMaximalDepth.prod`: binary product (direct-sum) stability.
* `Field.isBigCohenMacaulay_nil`, `Field.isBalancedBigCohenMacaulay`, `Field.hasMaximalDepth`,
  `Rat.isBigCohenMacaulay_nil`, `Rat.not_isBigCohenMacaulay_zero`,
  `Localization.AtPrime.isBigCohenMacaulay_two_int`,
  `Localization.AtPrime.not_isBigCohenMacaulay_quotient_maximalIdeal_two_int`,
  `Localization.AtPrime.isBalancedBigCohenMacaulay_two_int`,
  `Localization.AtPrime.not_isBalancedBigCohenMacaulay_quotient_maximalIdeal_two_int`,
  `Localization.AtPrime.hasMaximalDepth_two_int`,
  `Localization.AtPrime.not_hasMaximalDepth_quotient_maximalIdeal_two_int`: field specializations
  and `[Nontrivial]` positive and negative witnesses in dimensions `0` and `1`.
-/

@[expose] public section

universe u v w

open scoped Pointwise

/-! ### Core definitions and `@[simp]` API -/

namespace Module

section Defs

/-- An `R`-module `M` over a commutative local ring `(R, 𝔪)` is *big Cohen–Macaulay* with respect
to a list `x : List R` if `x` is a list system of parameters of `R` and an `M`-regular sequence. -/
def IsBigCohenMacaulay (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (x : List R) : Prop :=
  IsLocalRing.IsListSystemOfParameters R x ∧ RingTheory.Sequence.IsRegular M x

/-- An `R`-module `M` over a commutative local ring `(R, 𝔪)` is *balanced big Cohen–Macaulay* if
`R` is Noetherian, `𝔪 • ⊤ ≠ ⊤` in `M`, and every list system of parameters of `R` is an `M`-regular
sequence. -/
def IsBalancedBigCohenMacaulay (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] : Prop :=
  IsNoetherianRing R ∧ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
    ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x → RingTheory.Sequence.IsRegular M x

/-- An `R`-module `M` over a commutative local ring `(R, 𝔪)` *has maximal depth* if its homological
depth `IsLocalRing.depth (ModuleCat.of R M)` equals `ringKrullDim R` in `WithBot ℕ∞`. -/
def HasMaximalDepth (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Small.{v} R] : Prop :=
  (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Definitional unfolding of `Module.IsBigCohenMacaulay`. -/
theorem isBigCohenMacaulay_def (x : List R) :
    IsBigCohenMacaulay R M x =
      (IsLocalRing.IsListSystemOfParameters R x ∧ RingTheory.Sequence.IsRegular M x) :=
  rfl

/-- An `R`-module `M` is big Cohen–Macaulay with respect to `x` if and only if `x` is a list
system of parameters of `R` and an `M`-regular sequence. -/
@[simp, grind =]
theorem isBigCohenMacaulay_iff (x : List R) :
    IsBigCohenMacaulay R M x ↔
      IsLocalRing.IsListSystemOfParameters R x ∧ RingTheory.Sequence.IsRegular M x :=
  Iff.rfl

/-- Characterization of `Module.IsBigCohenMacaulay` directly in terms of Noetherianity,
`(Ideal.ofList x).radical`, `x.length`, and `RingTheory.Sequence.IsRegular`. -/
theorem isBigCohenMacaulay_iff_ofList (x : List R) :
    IsBigCohenMacaulay R M x ↔
      IsNoetherianRing R ∧ (Ideal.ofList x).radical = IsLocalRing.maximalIdeal R ∧
        (x.length : WithBot ℕ∞) = ringKrullDim R ∧ RingTheory.Sequence.IsRegular M x := by
  rw [isBigCohenMacaulay_iff, IsLocalRing.isListSystemOfParameters_iff_ofList, and_assoc,
    and_assoc]

/-- Converting a tuple `s : Fin d → R` to `List.ofFn s` characterizes big Cohen–Macaulayness in
terms of `IsLocalRing.IsSystemOfParameters`. -/
@[grind =]
theorem isBigCohenMacaulay_ofFn_iff {d : ℕ} (s : Fin d → R) :
    IsBigCohenMacaulay R M (List.ofFn s) ↔
      IsLocalRing.IsSystemOfParameters R s ∧ RingTheory.Sequence.IsRegular M (List.ofFn s) := by
  rw [isBigCohenMacaulay_iff, IsLocalRing.isListSystemOfParameters_ofFn_iff]

/-- Definitional unfolding of `Module.IsBalancedBigCohenMacaulay`. -/
theorem isBalancedBigCohenMacaulay_def :
    IsBalancedBigCohenMacaulay R M =
      (IsNoetherianRing R ∧ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
        ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x →
          RingTheory.Sequence.IsRegular M x) :=
  rfl

/-- An `R`-module `M` is balanced big Cohen–Macaulay if and only if `R` is Noetherian,
`𝔪 • ⊤ ≠ ⊤` in `M`, and every list system of parameters of `R` is an `M`-regular sequence. -/
@[simp, grind =]
theorem isBalancedBigCohenMacaulay_iff :
    IsBalancedBigCohenMacaulay R M ↔
      IsNoetherianRing R ∧ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
        ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x →
          RingTheory.Sequence.IsRegular M x :=
  Iff.rfl

/-- Characterization of `Module.IsBalancedBigCohenMacaulay` quantifying over tuple systems of
parameters `s : Fin d → R`. -/
theorem isBalancedBigCohenMacaulay_iff_ofFn :
    IsBalancedBigCohenMacaulay R M ↔
      IsNoetherianRing R ∧ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
        ∀ (d : ℕ) (s : Fin d → R), IsLocalRing.IsSystemOfParameters R s →
          RingTheory.Sequence.IsRegular M (List.ofFn s) := by
  rw [isBalancedBigCohenMacaulay_iff]
  refine and_congr_right' (and_congr_right' ⟨fun h d s hs ↦ ?_, fun h x hx ↦ ?_⟩)
  · exact h (List.ofFn s) ((IsLocalRing.isListSystemOfParameters_ofFn_iff s).mpr hs)
  · simpa only [List.ofFn_get] using
      h x.length x.get ((IsLocalRing.isListSystemOfParameters_iff x).mp hx)

/-- Definitional unfolding of `Module.HasMaximalDepth`. -/
theorem hasMaximalDepth_def [Small.{v} R] :
    HasMaximalDepth R M =
      ((IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R) :=
  rfl

/-- An `R`-module `M` has maximal depth if and only if its homological depth equals
`ringKrullDim R` in `WithBot ℕ∞`. -/
@[simp, grind =]
theorem hasMaximalDepth_iff [Small.{v} R] :
    HasMaximalDepth R M ↔
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
  Iff.rfl

end Defs

/-! ### Nondegeneracy, three-way balanced characterization, and maximal-depth properties -/

private lemma ideal_pow_smul_top_eq_top {R : Type u} {M : Type v} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {I : Ideal R}
    (hI : I • (⊤ : Submodule R M) = ⊤) : ∀ n : ℕ, (I ^ n) • (⊤ : Submodule R M) = ⊤
  | 0 => by rw [pow_zero, one_smul]
  | n + 1 => by rw [pow_succ, mul_smul, hI, ideal_pow_smul_top_eq_top hI n]

section BasicEquivalences

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- The parameter sequence of a big Cohen–Macaulay module is a list system of parameters. -/
theorem IsBigCohenMacaulay.isListSystemOfParameters {x : List R}
    (h : IsBigCohenMacaulay R M x) : IsLocalRing.IsListSystemOfParameters R x :=
  h.1

/-- The position-indexed tuple of the parameter sequence of a big Cohen–Macaulay module is a tuple
system of parameters. -/
theorem IsBigCohenMacaulay.isSystemOfParameters {x : List R}
    (h : IsBigCohenMacaulay R M x) : IsLocalRing.IsSystemOfParameters R x.get :=
  (IsLocalRing.isListSystemOfParameters_iff x).mp h.1

/-- A local ring admitting a big Cohen–Macaulay module is Noetherian. -/
theorem IsBigCohenMacaulay.isNoetherianRing {x : List R}
    (h : IsBigCohenMacaulay R M x) : IsNoetherianRing R :=
  h.isListSystemOfParameters.isNoetherianRing

/-- The parameter sequence of a big Cohen–Macaulay module `M` is `M`-regular. -/
theorem IsBigCohenMacaulay.isRegular {x : List R}
    (h : IsBigCohenMacaulay R M x) : RingTheory.Sequence.IsRegular M x :=
  h.2

/-- Every big Cohen–Macaulay module is nontrivial. -/
theorem IsBigCohenMacaulay.nontrivial {x : List R}
    (h : IsBigCohenMacaulay R M x) : Nontrivial M :=
  h.isRegular.nontrivial

/-- For any big Cohen–Macaulay module `M` over `(R, 𝔪)` (not necessarily finitely generated),
`𝔪 • ⊤ ≠ ⊤` in `M`. -/
theorem IsBigCohenMacaulay.maximalIdeal_smul_top_ne_top {x : List R}
    (h : IsBigCohenMacaulay R M x) :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ := by
  have : IsNoetherianRing R := h.isNoetherianRing
  have hrad := h.isListSystemOfParameters.radical_ofList_eq_maximalIdeal
  obtain ⟨n, hn⟩ :=
    (Ideal.ofList x).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  rw [hrad] at hn
  intro hm
  have hpow := ideal_pow_smul_top_eq_top hm n
  have htop : Ideal.ofList x • (⊤ : Submodule R M) = ⊤ :=
    top_le_iff.mp (hpow.symm.trans_le (Submodule.smul_mono_left hn))
  exact h.isRegular.top_ne_smul htop.symm

/-- A local ring admitting a balanced big Cohen–Macaulay module is Noetherian. -/
theorem IsBalancedBigCohenMacaulay.isNoetherianRing
    (h : IsBalancedBigCohenMacaulay R M) : IsNoetherianRing R :=
  h.1

/-- Every balanced big Cohen–Macaulay module `M` over `(R, 𝔪)` satisfies `𝔪 • ⊤ ≠ ⊤`. -/
theorem IsBalancedBigCohenMacaulay.maximalIdeal_smul_top_ne_top
    (h : IsBalancedBigCohenMacaulay R M) :
    IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ :=
  h.2.1

/-- Every list system of parameters is regular on a balanced big Cohen–Macaulay module. -/
theorem IsBalancedBigCohenMacaulay.isRegular_of_isListSystemOfParameters
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) : RingTheory.Sequence.IsRegular M x :=
  h.2.2 x hx

/-- If `x.get` is a tuple system of parameters of `R`, then `x` is regular on any balanced big
Cohen–Macaulay `R`-module `M`. -/
theorem IsBalancedBigCohenMacaulay.isRegular_of_isSystemOfParameters
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsSystemOfParameters R x.get) : RingTheory.Sequence.IsRegular M x :=
  h.isRegular_of_isListSystemOfParameters ((IsLocalRing.isListSystemOfParameters_iff x).mpr hx)

/-- Converting any tuple system of parameters `s : Fin d → R` via `List.ofFn` yields an `M`-regular
sequence on a balanced big Cohen–Macaulay module `M`. -/
theorem IsBalancedBigCohenMacaulay.isRegular_ofFn_of_isSystemOfParameters
    (h : IsBalancedBigCohenMacaulay R M) {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) :
    RingTheory.Sequence.IsRegular M (List.ofFn s) :=
  h.isRegular_of_isListSystemOfParameters ((IsLocalRing.isListSystemOfParameters_ofFn_iff s).mpr hs)

/-- A balanced big Cohen–Macaulay module is big Cohen–Macaulay with respect to every list system of
parameters of `R`. -/
theorem IsBalancedBigCohenMacaulay.isBigCohenMacaulay
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) : IsBigCohenMacaulay R M x :=
  ⟨hx, h.isRegular_of_isListSystemOfParameters hx⟩

/-- Every balanced big Cohen–Macaulay module admits a list system of parameters with respect to
which it is big Cohen–Macaulay. -/
theorem IsBalancedBigCohenMacaulay.exists_isBigCohenMacaulay
    (h : IsBalancedBigCohenMacaulay R M) : ∃ x : List R, IsBigCohenMacaulay R M x := by
  have : IsNoetherianRing R := h.isNoetherianRing
  obtain ⟨x, hx⟩ := IsLocalRing.exists_isListSystemOfParameters R
  exact ⟨x, h.isBigCohenMacaulay hx⟩

/-- Every balanced big Cohen–Macaulay module is nontrivial. -/
theorem IsBalancedBigCohenMacaulay.nontrivial
    (h : IsBalancedBigCohenMacaulay R M) : Nontrivial M := by
  obtain ⟨_, hx⟩ := h.exists_isBigCohenMacaulay
  exact hx.nontrivial

/-- Over a Noetherian local ring `(R, 𝔪)`, an `R`-module `M` is balanced big Cohen–Macaulay if and
only if `𝔪 • ⊤ ≠ ⊤` and every list system of parameters of `R` is weakly `M`-regular. -/
theorem isBalancedBigCohenMacaulay_iff_isWeaklyRegular [IsNoetherianRing R] :
    IsBalancedBigCohenMacaulay R M ↔
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
        ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x →
          RingTheory.Sequence.IsWeaklyRegular M x :=
  ⟨fun h ↦ ⟨h.maximalIdeal_smul_top_ne_top,
    fun _ hx ↦ (h.isRegular_of_isListSystemOfParameters hx).toIsWeaklyRegular⟩,
    fun ⟨hm, hw⟩ ↦ ⟨inferInstance, hm, fun x hx ↦ ⟨hw x hx, fun htop ↦
      hm (top_le_iff.mp
        (htop.trans_le (Submodule.smul_mono_left hx.ofList_le_maximalIdeal)))⟩⟩⟩

/-- Over a Noetherian local ring `R`, an `R`-module `M` is balanced big Cohen–Macaulay if and only
if it is big Cohen–Macaulay with respect to every list system of parameters of `R`. -/
theorem isBalancedBigCohenMacaulay_iff_forall_isBigCohenMacaulay [IsNoetherianRing R] :
    IsBalancedBigCohenMacaulay R M ↔
      ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x → IsBigCohenMacaulay R M x := by
  refine ⟨fun h _ hx ↦ h.isBigCohenMacaulay hx, fun h ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := IsLocalRing.exists_isListSystemOfParameters R
  exact ⟨inferInstance, (h x₀ hx₀).maximalIdeal_smul_top_ne_top, fun x hx ↦ (h x hx).isRegular⟩

end BasicEquivalences

/-- Three-way characterization of balanced big Cohen–Macaulay modules over a Noetherian local ring
`(R, 𝔪)`. -/
theorem isBalancedBigCohenMacaulay_tfae (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] :
    List.TFAE
      [IsBalancedBigCohenMacaulay R M,
        IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≠ ⊤ ∧
          ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x →
            RingTheory.Sequence.IsWeaklyRegular M x,
        ∀ x : List R, IsLocalRing.IsListSystemOfParameters R x →
          IsBigCohenMacaulay R M x] := by
  tfae_have 1 ↔ 2 := isBalancedBigCohenMacaulay_iff_isWeaklyRegular
  tfae_have 1 ↔ 3 := isBalancedBigCohenMacaulay_iff_forall_isBigCohenMacaulay
  tfae_finish

section MaximalDepth

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Small.{v} R]

/-- Projection of `Module.HasMaximalDepth` to the equality `(depth M : WithBot ℕ∞) = dim R`. -/
theorem HasMaximalDepth.depth_eq (h : HasMaximalDepth R M) :
    (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
  h

/-- When `ringKrullDim R = d` for `d : ℕ`, a maximal-depth module has depth `d : ℕ∞`. -/
theorem HasMaximalDepth.depth_eq_of_ringKrullDim_eq_natCast {d : ℕ} (h : HasMaximalDepth R M)
    (hdim : ringKrullDim R = d) : IsLocalRing.depth (ModuleCat.of R M) = d :=
  WithBot.coe_inj.mp (h.depth_eq.trans (hdim.trans (WithBot.coe_natCast d).symm))

/-- When `ringKrullDim R = d` for `d : ℕ`, `Module.HasMaximalDepth R M` is equivalent to
`IsLocalRing.depth (ModuleCat.of R M) = d`. -/
theorem hasMaximalDepth_iff_depth_eq_of_ringKrullDim_eq_natCast {d : ℕ}
    (hdim : ringKrullDim R = d) :
    HasMaximalDepth R M ↔ IsLocalRing.depth (ModuleCat.of R M) = d := by
  rw [hasMaximalDepth_iff, hdim, ← WithBot.coe_natCast, WithBot.coe_inj]

/-- Over a Noetherian local ring `R`, any module of maximal depth has finite depth (`< ⊤`). -/
theorem HasMaximalDepth.depth_lt_top [IsNoetherianRing R] (h : HasMaximalDepth R M) :
    IsLocalRing.depth (ModuleCat.of R M) < ⊤ := by
  obtain ⟨rs, hrs⟩ := IsLocalRing.exists_isListSystemOfParameters R
  rw [h.depth_eq_of_ringKrullDim_eq_natCast hrs.length_eq_ringKrullDim.symm]
  exact ENat.natCast_lt_top rs.length

/-- Over a Noetherian local ring `R`, the depth of a maximal-depth module is not `⊤`. -/
theorem HasMaximalDepth.depth_ne_top [IsNoetherianRing R] (h : HasMaximalDepth R M) :
    IsLocalRing.depth (ModuleCat.of R M) ≠ ⊤ :=
  h.depth_lt_top.ne

/-- Over a Noetherian local ring `R`, every module of maximal depth is nontrivial. -/
theorem HasMaximalDepth.nontrivial [IsNoetherianRing R] (h : HasMaximalDepth R M) :
    Nontrivial M :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦
    h.depth_ne_top (IsLocalRing.depth_eq_top_of_subsingleton (ModuleCat.of R M))

end MaximalDepth

end Module

/-! ### Invariance under linear equivalences and `ModuleCat` isomorphisms -/

section EquivInvariance

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An `R`-linear equivalence preserves `Module.IsBigCohenMacaulay` across module universes. -/
theorem LinearEquiv.isBigCohenMacaulay_iff (e : M ≃ₗ[R] N) (x : List R) :
    Module.IsBigCohenMacaulay R M x ↔ Module.IsBigCohenMacaulay R N x := by
  rw [Module.isBigCohenMacaulay_iff, Module.isBigCohenMacaulay_iff, e.isRegular_congr x]

/-- An `R`-linear equivalence preserves `Module.IsBalancedBigCohenMacaulay` across module
universes. -/
theorem LinearEquiv.isBalancedBigCohenMacaulay_iff (e : M ≃ₗ[R] N) :
    Module.IsBalancedBigCohenMacaulay R M ↔ Module.IsBalancedBigCohenMacaulay R N := by
  have hsmul : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) = ⊤ ↔
      IsLocalRing.maximalIdeal R • (⊤ : Submodule R N) = ⊤ :=
    ⟨Ideal.smul_top_eq_top_of_surjective _ e.toLinearMap e.surjective,
      Ideal.smul_top_eq_top_of_surjective _ e.symm.toLinearMap e.symm.surjective⟩
  rw [Module.isBalancedBigCohenMacaulay_iff, Module.isBalancedBigCohenMacaulay_iff]
  exact and_congr_right' (and_congr (not_congr hsmul)
    (forall₂_congr fun x _ ↦ e.isRegular_congr x))

/-- An `R`-linear equivalence preserves `Module.HasMaximalDepth` across module universes. -/
theorem LinearEquiv.hasMaximalDepth_iff [Small.{v} R] [Small.{w} R] (e : M ≃ₗ[R] N) :
    Module.HasMaximalDepth R M ↔ Module.HasMaximalDepth R N := by
  rw [Module.hasMaximalDepth_iff, Module.hasMaximalDepth_iff, IsLocalRing.depth_eq_of_linearEquiv e]

/-- An isomorphism in `ModuleCat.{v} R` preserves `Module.HasMaximalDepth`. -/
theorem CategoryTheory.Iso.hasMaximalDepth_iff [Small.{v} R] {X Y : ModuleCat.{v} R} (e : X ≅ Y) :
    Module.HasMaximalDepth R X ↔ Module.HasMaximalDepth R Y :=
  e.toLinearEquiv.hasMaximalDepth_iff

end EquivInvariance

/-! ### Permutation, power, concatenation, quotient, and direct-sum stability -/

section AppendAndQuotient

/-- Quotient-ring form of `RingTheory.Sequence.isRegular_append_iff`: `rs₁ ++ rs₂` is `M`-regular if
and only if `rs₁` is `M`-regular and the image of `rs₂` in `R ⧸ Ideal.ofList rs₁` is regular on
`M ⧸ (Ideal.ofList rs₁ • ⊤)`. -/
theorem RingTheory.Sequence.isRegular_append_iff' {R : Type u} [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (rs₁ rs₂ : List R) :
    RingTheory.Sequence.IsRegular M (rs₁ ++ rs₂) ↔
      RingTheory.Sequence.IsRegular M rs₁ ∧
        RingTheory.Sequence.IsRegular (M ⧸ (Ideal.ofList rs₁ • ⊤ : Submodule R M))
          (rs₂.map (Ideal.Quotient.mk (Ideal.ofList rs₁))) := by
  rw [RingTheory.Sequence.isRegular_append_iff]
  refine and_congr_right' ?_
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isRegular_iff,
    ← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.ofList rs₁) _ rs₂,
    Ideal.Quotient.algebraMap_eq]
  refine and_congr_right' ?_
  rw [ne_eq, ne_eq, ← Submodule.restrictScalars_inj R (R ⧸ Ideal.ofList rs₁),
    ← Ideal.map_ofList, ← Ideal.Quotient.algebraMap_eq, Ideal.smul_restrictScalars,
    Submodule.restrictScalars_top]

/-- Every prefix `rs.take i` of an `M`-regular sequence `rs` is `M`-regular. -/
theorem RingTheory.Sequence.IsRegular.take {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {rs : List R} (h : RingTheory.Sequence.IsRegular M rs)
    (i : ℕ) : RingTheory.Sequence.IsRegular M (rs.take i) := by
  rw [← List.take_append_drop i rs, RingTheory.Sequence.isRegular_append_iff] at h
  exact h.1

/-- After quotienting by the first `i` elements of an `M`-regular sequence `rs`, the remaining
suffix `rs.drop i` is regular on `M ⧸ (Ideal.ofList (rs.take i) • ⊤)`. -/
theorem RingTheory.Sequence.IsRegular.drop_quot {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] {rs : List R} (h : RingTheory.Sequence.IsRegular M rs)
    (i : ℕ) :
    RingTheory.Sequence.IsRegular
      (M ⧸ (Ideal.ofList (rs.take i) • ⊤ : Submodule R M)) (rs.drop i) := by
  rw [← List.take_append_drop i rs, RingTheory.Sequence.isRegular_append_iff] at h
  exact h.2

/-- If `r :: xs` is a list system of parameters of `(R, 𝔪)`, then the image of `xs` in the local
quotient ring `R ⧸ Ideal.span {r}` is a list system of parameters of `R ⧸ Ideal.span {r}`. -/
theorem IsLocalRing.IsListSystemOfParameters.map_quotientMk_of_cons {R : Type u} [CommRing R]
    [IsLocalRing R] {r : R} {xs : List R} [IsLocalRing (R ⧸ Ideal.span {r})]
    (h : IsLocalRing.IsListSystemOfParameters R (r :: xs)) :
    IsLocalRing.IsListSystemOfParameters (R ⧸ Ideal.span {r})
      (xs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  let π := Ideal.Quotient.mk (Ideal.span {r})
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsNoetherianRing R := h.isNoetherianRing
  have : IsNoetherianRing (R ⧸ Ideal.span {r}) := isNoetherianRing_of_surjective R _ π hsurj
  have hmap_cons : ∀ zs : List R, Ideal.map π (Ideal.ofList (r :: zs)) = Ideal.ofList (zs.map π) :=
    fun zs ↦ by
      have hspan_zero : Ideal.map π (Ideal.span {r}) = ⊥ := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton_self r), Ideal.span_singleton_zero]
      rw [Ideal.ofList_cons, Ideal.map_sup, hspan_zero, bot_sup_eq, Ideal.map_ofList]
  have hrad : (Ideal.ofList (xs.map π)).radical =
      IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r}) := by
    have hker : RingHom.ker π ≤ Ideal.ofList (r :: xs) := by
      rw [Ideal.mk_ker, Ideal.ofList_cons]
      exact le_sup_left
    rw [← hmap_cons xs, ← Ideal.map_radical_of_surjective hsurj hker,
      h.radical_ofList_eq_maximalIdeal, IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
  rw [IsLocalRing.isListSystemOfParameters_iff_radical_and_length_le]
  refine ⟨hrad, ?_⟩
  obtain ⟨ys, hys⟩ := IsLocalRing.exists_isListSystemOfParameters (R ⧸ Ideal.span {r})
  let zs : List R := ys.map (Function.surjInv hsurj)
  have hzs_map : zs.map π = ys := by
    simp [zs, List.map_map, Function.comp_def, Function.surjInv_eq hsurj]
  have hzs_rad : (Ideal.ofList (r :: zs)).radical = IsLocalRing.maximalIdeal R := by
    have hloc : IsLocalHom π := IsLocalHom.of_surjective π hsurj
    refine le_antisymm ?_ ?_
    · rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff]
      intro a ha
      have hπa : π a ∈ IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r}) := by
        rw [← hys.radical_ofList_eq_maximalIdeal, ← hzs_map, ← hmap_cons zs]
        exact Ideal.le_radical (Ideal.mem_map_of_mem π ha)
      rwa [← IsLocalRing.maximalIdeal_comap π]
    · intro m hm
      have hπm : π m ∈ (Ideal.map π (Ideal.ofList (r :: zs))).radical := by
        rw [hmap_cons zs, hzs_map, hys.radical_ofList_eq_maximalIdeal,
          ← IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
        exact Ideal.mem_map_of_mem π hm
      obtain ⟨k, hk⟩ := hπm
      rw [← _root_.map_pow] at hk
      obtain ⟨b, hb, hbm⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hk
      have hsub : m ^ k - b ∈ Ideal.ofList (r :: zs) := by
        rw [Ideal.ofList_cons]
        exact Ideal.mem_sup_left
          (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbm, sub_self]))
      exact ⟨k, by simpa using add_mem hsub hb⟩
  have hlen := IsLocalRing.ringKrullDim_le_length_of_radical_ofList_eq_maximalIdeal hzs_rad
  rw [← h.length_eq_ringKrullDim, List.length_cons, List.length_cons, Nat.cast_le,
    Nat.add_le_add_iff_right] at hlen
  rw [List.length_map, ← hys.length_eq_ringKrullDim, ← List.length_map (Function.surjInv hsurj)]
  exact Nat.cast_le.mpr hlen

namespace Module

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Permuting a list system of parameters preserves `Module.IsBigCohenMacaulay` on a balanced big
Cohen–Macaulay module. -/
theorem IsBalancedBigCohenMacaulay.isBigCohenMacaulay_of_perm
    (h : IsBalancedBigCohenMacaulay R M) {x y : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) (hxy : x.Perm y) :
    IsBigCohenMacaulay R M y :=
  h.isBigCohenMacaulay ((IsLocalRing.IsListSystemOfParameters.perm hxy).mp hx)

/-- Raising every entry of a list system of parameters to a positive power `k ≠ 0` preserves
`Module.IsBigCohenMacaulay` on a balanced big Cohen–Macaulay module. -/
theorem IsBalancedBigCohenMacaulay.isBigCohenMacaulay_map_pow
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) {k : ℕ} (hk : k ≠ 0) :
    IsBigCohenMacaulay R M (x.map (· ^ k)) :=
  h.isBigCohenMacaulay (hx.map_pow hk)

/-- The initial element `r` of a big Cohen–Macaulay parameter sequence `r :: xs` is `M`-regular. -/
theorem IsBigCohenMacaulay.isSMulRegular_head {r : R} {xs : List R}
    (h : IsBigCohenMacaulay R M (r :: xs)) : IsSMulRegular M r :=
  ((RingTheory.Sequence.isRegular_cons_iff M r xs).mp h.isRegular).1

/-- Quotienting a big Cohen–Macaulay module `M` for `r :: xs` by `r • ⊤` leaves `xs` regular on
`QuotSMulTop r M`. -/
theorem IsBigCohenMacaulay.isRegular_quotSMulTop {r : R} {xs : List R}
    (h : IsBigCohenMacaulay R M (r :: xs)) :
    RingTheory.Sequence.IsRegular (QuotSMulTop r M) xs :=
  ((RingTheory.Sequence.isRegular_cons_iff M r xs).mp h.isRegular).2

/-- Quotienting a big Cohen–Macaulay module `M` for `r :: xs` by `r • ⊤` yields a big
Cohen–Macaulay module over `R ⧸ Ideal.span {r}` with respect to the image of `xs`. -/
theorem IsBigCohenMacaulay.quotSMulTop {r : R} {xs : List R}
    [IsLocalRing (R ⧸ Ideal.span {r})] (h : IsBigCohenMacaulay R M (r :: xs)) :
    IsBigCohenMacaulay (R ⧸ Ideal.span {r}) (QuotSMulTop r M)
      (xs.map (Ideal.Quotient.mk (Ideal.span {r}))) :=
  ⟨h.isListSystemOfParameters.map_quotientMk_of_cons,
    ((RingTheory.Sequence.isRegular_cons_iff' M r xs).mp h.isRegular).2⟩

/-- If `M` is big Cohen–Macaulay with respect to `x₁ ++ x₂`, then `x₁` is `M`-regular. -/
theorem IsBigCohenMacaulay.isRegular_of_append_left {x₁ x₂ : List R}
    (h : IsBigCohenMacaulay R M (x₁ ++ x₂)) : RingTheory.Sequence.IsRegular M x₁ :=
  ((RingTheory.Sequence.isRegular_append_iff M x₁ x₂).mp h.isRegular).1

/-- If `M` is big Cohen–Macaulay with respect to `x₁ ++ x₂`, then `x₂` is regular on
`M ⧸ (Ideal.ofList x₁ • ⊤)`. -/
theorem IsBigCohenMacaulay.isRegular_quot_of_append {x₁ x₂ : List R}
    (h : IsBigCohenMacaulay R M (x₁ ++ x₂)) :
    RingTheory.Sequence.IsRegular (M ⧸ (Ideal.ofList x₁ • ⊤ : Submodule R M)) x₂ :=
  ((RingTheory.Sequence.isRegular_append_iff M x₁ x₂).mp h.isRegular).2

/-- Every prefix `x.take i` of the parameter sequence of a big Cohen–Macaulay module `M` is
`M`-regular. -/
theorem IsBigCohenMacaulay.isRegular_take {x : List R}
    (h : IsBigCohenMacaulay R M x) (i : ℕ) : RingTheory.Sequence.IsRegular M (x.take i) :=
  h.isRegular.take i

/-- After quotienting by the first `i` parameters of a big Cohen–Macaulay module `M`, the remaining
parameters `x.drop i` form a regular sequence on `M ⧸ (Ideal.ofList (x.take i) • ⊤)`. -/
theorem IsBigCohenMacaulay.isRegular_drop_quot {x : List R}
    (h : IsBigCohenMacaulay R M x) (i : ℕ) :
    RingTheory.Sequence.IsRegular
      (M ⧸ (Ideal.ofList (x.take i) • ⊤ : Submodule R M)) (x.drop i) :=
  h.isRegular.drop_quot i

end Module

end AppendAndQuotient

/-! ### Direct-sum (`M × N`) stability -/

section ProdStability

/-- Computable `R`-linear equivalence
`QuotSMulTop r (M × N) ≃ₗ[R] QuotSMulTop r M × QuotSMulTop r N` across arbitrary module
universes. -/
def QuotSMulTop.prodEquiv {R : Type u} [CommRing R] (r : R) (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    QuotSMulTop r (M × N) ≃ₗ[R] QuotSMulTop r M × QuotSMulTop r N :=
  LinearEquiv.ofLinearMap
    ((QuotSMulTop.map r (LinearMap.fst R M N)).prod (QuotSMulTop.map r (LinearMap.snd R M N)))
    ((QuotSMulTop.map r (LinearMap.inl R M N)).coprod (QuotSMulTop.map r (LinearMap.inr R M N)))
    (LinearMap.prod_ext
      ((Submodule.quot_hom_ext _ _ _) fun m ↦ by simp)
      ((Submodule.quot_hom_ext _ _ _) fun n ↦ by simp))
    ((Submodule.quot_hom_ext _ _ _) fun ⟨m, n⟩ ↦ by simp [← Submodule.Quotient.mk_add])

/-- Underlying linear map of `QuotSMulTop.prodEquiv r M N`. -/
theorem QuotSMulTop.prodEquiv_def {R : Type u} [CommRing R] (r : R) (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    (QuotSMulTop.prodEquiv r M N).toLinearMap =
      (QuotSMulTop.map r (LinearMap.fst R M N)).prod (QuotSMulTop.map r (LinearMap.snd R M N)) :=
  rfl

/-- Evaluation of `QuotSMulTop.prodEquiv r M N` on quotient classes. -/
@[simp, grind =]
theorem QuotSMulTop.prodEquiv_mk {R : Type u} [CommRing R] (r : R) (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (p : M × N) :
    QuotSMulTop.prodEquiv r M N (Submodule.Quotient.mk p) =
      (Submodule.Quotient.mk p.1, Submodule.Quotient.mk p.2) :=
  rfl

/-- Evaluation of `(QuotSMulTop.prodEquiv r M N).symm` on pairs of quotient classes. -/
@[simp, grind =]
theorem QuotSMulTop.prodEquiv_symm_mk {R : Type u} [CommRing R] (r : R) (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (m : M) (n : N) :
    (QuotSMulTop.prodEquiv r M N).symm (Submodule.Quotient.mk m, Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (m, n) := by
  apply (QuotSMulTop.prodEquiv r M N).injective
  rw [LinearEquiv.apply_symm_apply, QuotSMulTop.prodEquiv_mk]

/-- Scalar multiplication by `r` is regular on `M × N` if and only if it is regular on both `M` and
`N`. -/
theorem isSMulRegular_prod_iff {R : Type u} {M : Type v} {N : Type w}
    [AddGroup M] [AddGroup N] [DistribSMul R M] [DistribSMul R N] (r : R) :
    IsSMulRegular (M × N) r ↔ IsSMulRegular M r ∧ IsSMulRegular N r := by
  simp only [isSMulRegular_iff_right_eq_zero_of_smul, Prod.forall, Prod.smul_mk, Prod.mk_eq_zero]
  exact ⟨fun h ↦ ⟨fun m hm ↦ (h m 0 ⟨hm, smul_zero r⟩).1,
    fun n hn ↦ (h 0 n ⟨smul_zero r, hn⟩).2⟩,
    fun ⟨hM, hN⟩ m n ⟨hm, hn⟩ ↦ ⟨hM m hm, hN n hn⟩⟩

/-- Product of `M`-regular and `N`-regular scalar actions on `M × N`. -/
theorem IsSMulRegular.prod {R : Type u} {M : Type v} {N : Type w}
    [AddGroup M] [AddGroup N] [DistribSMul R M] [DistribSMul R N] {r : R}
    (hM : IsSMulRegular M r) (hN : IsSMulRegular N r) : IsSMulRegular (M × N) r :=
  (isSMulRegular_prod_iff r).mpr ⟨hM, hN⟩

private lemma ideal_smul_top_prod_eq_top_iff {R : Type u} {M : Type v} {N : Type w} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (I : Ideal R) :
    I • (⊤ : Submodule R (M × N)) = ⊤ ↔
      I • (⊤ : Submodule R M) = ⊤ ∧ I • (⊤ : Submodule R N) = ⊤ := by
  refine ⟨fun h ↦ ⟨Ideal.smul_top_eq_top_of_surjective I (LinearMap.fst R M N)
      LinearMap.fst_surjective h,
    Ideal.smul_top_eq_top_of_surjective I (LinearMap.snd R M N)
      LinearMap.snd_surjective h⟩, fun ⟨hM, hN⟩ ↦ eq_top_iff.mpr ?_⟩
  rintro ⟨m, n⟩ -
  have hm : LinearMap.inl R M N m ∈ I • (⊤ : Submodule R (M × N)) := by
    have hmem : LinearMap.inl R M N m ∈
        Submodule.map (LinearMap.inl R M N) (I • (⊤ : Submodule R M)) :=
      Submodule.mem_map_of_mem (hM.symm ▸ Submodule.mem_top)
    rw [Submodule.map_smul''] at hmem
    exact Submodule.smul_mono le_rfl le_top hmem
  have hn : LinearMap.inr R M N n ∈ I • (⊤ : Submodule R (M × N)) := by
    have hmem : LinearMap.inr R M N n ∈
        Submodule.map (LinearMap.inr R M N) (I • (⊤ : Submodule R N)) :=
      Submodule.mem_map_of_mem (hN.symm ▸ Submodule.mem_top)
    rw [Submodule.map_smul''] at hmem
    exact Submodule.smul_mono le_rfl le_top hmem
  simpa using add_mem hm hn

namespace RingTheory.Sequence

/-- A sequence `rs` is weakly regular on `M × N` if and only if it is weakly regular on both `M`
and `N`. -/
theorem isWeaklyRegular_prod_iff {R : Type u} [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (rs : List R) :
    IsWeaklyRegular (M × N) rs ↔ IsWeaklyRegular M rs ∧ IsWeaklyRegular N rs := by
  induction rs generalizing M N with
  | nil => simp
  | cons r rs ih =>
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff,
      isSMulRegular_prod_iff, (QuotSMulTop.prodEquiv r M N).isWeaklyRegular_congr rs,
      ih (QuotSMulTop r M) (QuotSMulTop r N)]
    exact and_and_and_comm

/-- Weak regularity of `rs` on `M` and `N` passes to `M × N`. -/
theorem IsWeaklyRegular.prod {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {rs : List R}
    (hM : IsWeaklyRegular M rs) (hN : IsWeaklyRegular N rs) :
    IsWeaklyRegular (M × N) rs :=
  (isWeaklyRegular_prod_iff M N rs).mpr ⟨hM, hN⟩

/-- A sequence `rs` is regular on `M × N` if and only if it is weakly regular on both factors and
at least one of `M ⧸ (rs) M` or `N ⧸ (rs) N` is nontrivial. -/
theorem isRegular_prod_iff {R : Type u} [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (rs : List R) :
    IsRegular (M × N) rs ↔
      IsWeaklyRegular M rs ∧ IsWeaklyRegular N rs ∧
        ((⊤ : Submodule R M) ≠ Ideal.ofList rs • ⊤ ∨
          (⊤ : Submodule R N) ≠ Ideal.ofList rs • ⊤) := by
  rw [isRegular_iff, isWeaklyRegular_prod_iff, and_assoc]
  refine and_congr_right' (and_congr_right' ⟨fun h ↦ ?_, fun h htop ↦ ?_⟩)
  · by_contra! hboth
    exact h ((ideal_smul_top_prod_eq_top_iff (Ideal.ofList rs)).mpr
      ⟨hboth.1.symm, hboth.2.symm⟩).symm
  · obtain ⟨hM, hN⟩ := (ideal_smul_top_prod_eq_top_iff (Ideal.ofList rs)).mp htop.symm
    exact h.elim (fun hne ↦ hne hM.symm) (fun hne ↦ hne hN.symm)

/-- If `rs` is `M`-regular and weakly `N`-regular, then `rs` is `(M × N)`-regular. -/
theorem IsRegular.prod_of_isWeaklyRegular_right {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {rs : List R}
    (hM : IsRegular M rs) (hN : IsWeaklyRegular N rs) :
    IsRegular (M × N) rs :=
  (isRegular_prod_iff M N rs).mpr ⟨hM.toIsWeaklyRegular, hN, Or.inl hM.top_ne_smul⟩

/-- If `rs` is weakly `M`-regular and `N`-regular, then `rs` is `(M × N)`-regular. -/
theorem IsRegular.prod_of_isWeaklyRegular_left {R : Type u} {M : Type v} {N : Type w}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {rs : List R}
    (hM : IsWeaklyRegular M rs) (hN : IsRegular N rs) :
    IsRegular (M × N) rs :=
  (isRegular_prod_iff M N rs).mpr ⟨hM, hN.toIsWeaklyRegular, Or.inr hN.top_ne_smul⟩

/-- Regularity of `rs` on `M` and `N` passes to `M × N`. -/
theorem IsRegular.prod {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {rs : List R}
    (hM : IsRegular M rs) (hN : IsRegular N rs) :
    IsRegular (M × N) rs :=
  hM.prod_of_isWeaklyRegular_right hN.toIsWeaklyRegular

end RingTheory.Sequence

namespace Module

/-- Binary direct sums preserve `Module.IsBigCohenMacaulay` with respect to a common parameter
sequence `x` across module universes. -/
theorem IsBigCohenMacaulay.prod {R : Type u} {M : Type v} {N : Type w} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {x : List R}
    (hM : IsBigCohenMacaulay R M x) (hN : IsBigCohenMacaulay R N x) :
    IsBigCohenMacaulay R (M × N) x :=
  ⟨hM.isListSystemOfParameters, hM.isRegular.prod hN.isRegular⟩

/-- Binary direct sums preserve `Module.IsBalancedBigCohenMacaulay` across module universes. -/
theorem IsBalancedBigCohenMacaulay.prod {R : Type u} {M : Type v} {N : Type w} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : IsBalancedBigCohenMacaulay R M) (hN : IsBalancedBigCohenMacaulay R N) :
    IsBalancedBigCohenMacaulay R (M × N) :=
  ⟨hM.isNoetherianRing, fun htop ↦ hM.maximalIdeal_smul_top_ne_top
    ((ideal_smul_top_prod_eq_top_iff (IsLocalRing.maximalIdeal R)).mp htop).1,
    fun _ hx ↦ (hM.isRegular_of_isListSystemOfParameters hx).prod
      (hN.isRegular_of_isListSystemOfParameters hx)⟩

/-- Binary direct sums preserve `Module.HasMaximalDepth`. -/
theorem HasMaximalDepth.prod {R : Type u} {M N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Small.{v} R]
    (hM : HasMaximalDepth R M) (hN : HasMaximalDepth R N) :
    HasMaximalDepth R (M × N) := by
  have hdepth : IsLocalRing.depth (ModuleCat.of R M) = IsLocalRing.depth (ModuleCat.of R N) :=
    WithBot.coe_inj.mp (hM.depth_eq.trans hN.depth_eq.symm)
  rw [hasMaximalDepth_iff, IsLocalRing.depth_prod, hdepth, inf_idem]
  exact hN.depth_eq

end Module

end ProdStability

/-! ### Field specializations and concrete `[Nontrivial]` witnesses -/

section FieldAndWitnesses

/-- Every nontrivial vector space `V` over a field `K` is big Cohen–Macaulay with respect to
`[]`. -/
theorem Field.isBigCohenMacaulay_nil (K : Type u) (V : Type v) [Field K] [AddCommGroup V]
    [Module K V] [Nontrivial V] : Module.IsBigCohenMacaulay K V [] :=
  ⟨Field.isListSystemOfParameters_nil K, RingTheory.Sequence.IsRegular.nil K V⟩

/-- Every nontrivial vector space `V` over a field `K` is balanced big Cohen–Macaulay. -/
theorem Field.isBalancedBigCohenMacaulay (K : Type u) (V : Type v) [Field K] [AddCommGroup V]
    [Module K V] [Nontrivial V] : Module.IsBalancedBigCohenMacaulay K V := by
  refine ⟨inferInstance, ?_, fun x hx ↦ ?_⟩
  · rw [IsLocalRing.maximalIdeal_eq_bot, Submodule.bot_smul]
    exact bot_ne_top
  · have hlen : (x.length : WithBot ℕ∞) = 0 :=
      hx.length_eq_ringKrullDim.trans (ringKrullDim_eq_zero_of_field K)
    have hx0 : x = [] := List.length_eq_zero_iff.mp (Nat.cast_eq_zero.mp hlen)
    exact hx0 ▸ RingTheory.Sequence.IsRegular.nil K V

/-- Every nontrivial vector space `V` over a field `K` has maximal depth (`0 = dim K`). -/
theorem Field.hasMaximalDepth (K : Type u) (V : Type v) [Field K] [AddCommGroup V]
    [Module K V] [Small.{v} K] [Nontrivial V] : Module.HasMaximalDepth K V := by
  rw [Module.hasMaximalDepth_iff_depth_eq_of_ringKrullDim_eq_natCast (d := 0)
    (by simp), Nat.cast_zero,
    IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
  exact ((Submodule.quotEquivOfEqBot _ IsLocalRing.maximalIdeal_eq_bot).arrowCongr
    (LinearEquiv.refl K V) ≪≫ₗ LinearMap.ringLmapEquivSelf K K V).toEquiv.nontrivial

/-- Positive `[Nontrivial]` witness in dimension `0`: `ℚ` is big Cohen–Macaulay over `ℚ` with
respect to `[]`. -/
theorem Rat.isBigCohenMacaulay_nil : Module.IsBigCohenMacaulay ℚ ℚ [] :=
  Field.isBigCohenMacaulay_nil ℚ ℚ

/-- Negative `[Nontrivial]` witness in dimension `0`: `ℚ` is not big Cohen–Macaulay over `ℚ` with
respect to `[0]`. -/
theorem Rat.not_isBigCohenMacaulay_zero : ¬ Module.IsBigCohenMacaulay ℚ ℚ [0] := fun h ↦
  IsSMulRegular.not_zero h.isSMulRegular_head

/-- Positive `[Nontrivial]` witness in dimension `0`: `ℚ` is balanced big Cohen–Macaulay over
`ℚ`. -/
theorem Rat.isBalancedBigCohenMacaulay : Module.IsBalancedBigCohenMacaulay ℚ ℚ :=
  Field.isBalancedBigCohenMacaulay ℚ ℚ

/-- Positive `[Nontrivial]` witness in dimension `0`: `ℚ` has maximal depth over `ℚ`. -/
theorem Rat.hasMaximalDepth : Module.HasMaximalDepth ℚ ℚ :=
  Field.hasMaximalDepth ℚ ℚ

namespace Localization.AtPrime

private abbrev IntLocTwo := Localization.AtPrime (Ideal.span {(2 : ℤ)})

private lemma isRegular_two_intLocTwo :
    RingTheory.Sequence.IsRegular IntLocTwo [algebraMap ℤ IntLocTwo 2] := by
  have hsop := Localization.AtPrime.isListSystemOfParameters_two_int
  have h2_mem : algebraMap ℤ IntLocTwo 2 ∈ IsLocalRing.maximalIdeal IntLocTwo :=
    hsop.mem_maximalIdeal (List.mem_singleton.mpr rfl)
  have h2_ne : algebraMap ℤ IntLocTwo 2 ≠ 0 :=
    ((IsLocalRing.isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one
      ringKrullDim_span_two_int _).mp hsop).2
  exact RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal IntLocTwo
    (fun r hr ↦ (List.mem_singleton.mp hr) ▸ h2_mem)
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff IntLocTwo _).mpr
      (IsSMulRegular.of_ne_zero h2_ne))

/-- Positive `[Nontrivial]` witness in dimension `1`: `ℤ_(2)` is big Cohen–Macaulay over itself
with respect to `[algebraMap ℤ ℤ_(2) 2]`. -/
theorem isBigCohenMacaulay_two_int :
    Module.IsBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      [algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2] :=
  ⟨Localization.AtPrime.isListSystemOfParameters_two_int, isRegular_two_intLocTwo⟩

/-- Negative `[Nontrivial]` witness in dimension `1`: the nontrivial quotient module
`ℤ_(2) ⧸ maximalIdeal ℤ_(2)` is not big Cohen–Macaulay over `ℤ_(2)` with respect to
`[algebraMap ℤ ℤ_(2) 2]`. -/
theorem not_isBigCohenMacaulay_quotient_maximalIdeal_two_int :
    ¬ Module.IsBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
        [algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2] := by
  intro h
  have h2_mem : algebraMap ℤ IntLocTwo 2 ∈ IsLocalRing.maximalIdeal IntLocTwo :=
    Localization.AtPrime.isListSystemOfParameters_two_int.mem_maximalIdeal
      (List.mem_singleton.mpr rfl)
  have hsmul : algebraMap ℤ IntLocTwo 2 •
      (Submodule.Quotient.mk 1 : IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
    exact h2_mem
  have hmk1 := h.isSMulRegular_head.right_eq_zero_of_smul hsmul
  exact (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).ne_top
    (Ideal.eq_top_of_isUnit_mem _ ((Submodule.Quotient.mk_eq_zero _).mp hmk1) isUnit_one)

/-- Positive `[Nontrivial]` witness in dimension `1`: `ℤ_(2)` is balanced big Cohen–Macaulay over
itself. -/
theorem isBalancedBigCohenMacaulay_two_int :
    Module.IsBalancedBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  refine ⟨inferInstance, isBigCohenMacaulay_two_int.maximalIdeal_smul_top_ne_top, fun x hx ↦ ?_⟩
  have hlen1 : x.length = 1 := by
    have hdim : (x.length : WithBot ℕ∞) = (1 : ℕ) :=
      hx.length_eq_ringKrullDim.trans (by simp [ringKrullDim_span_two_int])
    exact ENat.natCast_inj.mp (WithBot.coe_inj.mp hdim)
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
  obtain ⟨ham, ha0⟩ :=
    (IsLocalRing.isListSystemOfParameters_singleton_iff_of_ringKrullDim_eq_one
      ringKrullDim_span_two_int a).mp hx
  exact RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal IntLocTwo
    (fun r hr ↦ (List.mem_singleton.mp hr) ▸ ham)
    ((RingTheory.Sequence.isWeaklyRegular_singleton_iff IntLocTwo a).mpr
      (IsSMulRegular.of_ne_zero ha0))

/-- Negative `[Nontrivial]` witness in dimension `1`: the nontrivial quotient module
`ℤ_(2) ⧸ maximalIdeal ℤ_(2)` is not balanced big Cohen–Macaulay over `ℤ_(2)`. -/
theorem not_isBalancedBigCohenMacaulay_quotient_maximalIdeal_two_int :
    ¬ Module.IsBalancedBigCohenMacaulay (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) :=
  fun h ↦ not_isBigCohenMacaulay_quotient_maximalIdeal_two_int
    (h.isBigCohenMacaulay Localization.AtPrime.isListSystemOfParameters_two_int)

/-- Positive `[Nontrivial]` witness in dimension `1`: `ℤ_(2)` has maximal depth (`1 = dim ℤ_(2)`)
over itself. -/
theorem hasMaximalDepth_two_int :
    Module.HasMaximalDepth (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
      (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  rw [Module.hasMaximalDepth_iff_depth_eq_of_ringKrullDim_eq_natCast (d := 1)
    (by simp [ringKrullDim_span_two_int])]
  have hreg := isBigCohenMacaulay_two_int.isSMulRegular_head
  have h2_mem : algebraMap ℤ IntLocTwo 2 ∈ IsLocalRing.maximalIdeal IntLocTwo :=
    Localization.AtPrime.isListSystemOfParameters_two_int.mem_maximalIdeal
      (List.mem_singleton.mpr rfl)
  rw [← IsLocalRing.depth_quotSMulTop_succ_eq_depth hreg h2_mem]
  have hq : IsLocalRing.depth
      (ModuleCat.of IntLocTwo (QuotSMulTop (algebraMap ℤ IntLocTwo 2) IntLocTwo)) = 0 := by
    refine le_antisymm ?_ zero_le
    have : Nontrivial (QuotSMulTop (algebraMap ℤ IntLocTwo 2) IntLocTwo) :=
      isBigCohenMacaulay_two_int.isRegular_quotSMulTop.nontrivial
    have hle := IsLocalRing.depth_le_supportDim (R := IntLocTwo)
      (M := QuotSMulTop (algebraMap ℤ IntLocTwo 2) IntLocTwo)
    have hsupp : Module.supportDim IntLocTwo
        (QuotSMulTop (algebraMap ℤ IntLocTwo 2) IntLocTwo) ≤ 0 := by
      rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
      have hann : Ideal.ofList [algebraMap ℤ IntLocTwo 2] ≤
          Module.annihilator IntLocTwo (QuotSMulTop (algebraMap ℤ IntLocTwo 2) IntLocTwo) := by
        rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]
        exact QuotSMulTop.mem_annihilator IntLocTwo _
      exact (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hann)).trans_eq
        Localization.AtPrime.isListSystemOfParameters_two_int.ringKrullDim_quotient_eq_zero
    exact WithBot.coe_le_coe.mp (hle.trans hsupp)
  rw [hq, zero_add, Nat.cast_one]

/-- Negative `[Nontrivial]` witness in dimension `1`: the nontrivial quotient module
`ℤ_(2) ⧸ maximalIdeal ℤ_(2)` has depth `0 ≠ 1 = dim ℤ_(2)`, so it does not have maximal depth over
`ℤ_(2)`. -/
theorem not_hasMaximalDepth_quotient_maximalIdeal_two_int :
    ¬ Module.HasMaximalDepth (Localization.AtPrime (Ideal.span {(2 : ℤ)}))
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  rw [Module.hasMaximalDepth_iff_depth_eq_of_ringKrullDim_eq_natCast (d := 1)
    (by simp [ringKrullDim_span_two_int])]
  have : Nontrivial (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo) :=
    Submodule.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal IntLocTwo).ne_top
  have h0 : IsLocalRing.depth
      (ModuleCat.of IntLocTwo (IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo)) = 0 :=
    IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap.mpr
      ⟨⟨LinearMap.id, 0, fun hf ↦ by
        have h1 := LinearMap.congr_fun hf (1 : IntLocTwo ⧸ IsLocalRing.maximalIdeal IntLocTwo)
        simp at h1⟩⟩
  rw [h0]
  exact zero_ne_one

end Localization.AtPrime

end FieldAndWitnesses
