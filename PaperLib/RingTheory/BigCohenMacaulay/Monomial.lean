module

public import PaperLib.RingTheory.BigCohenMacaulay.CyclicPurity
public import PaperLib.RingTheory.BigCohenMacaulay.Defs
public import Mathlib.Algebra.Homology.LocalCohomology
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.BigCohenMacaulay.Basic
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Parameter Quotients, Monomial Colon Capture, and Linearly Split Homological Transfer

This module develops three (under standard Lean axioms) pillars of big Cohen–Macaulay and
direct-summand algebra over
commutative Noetherian local rings `(R, 𝔪)`:

1. **Parameter extension, quotient stability, torsion-freeness, and `ULift` invariance.** Over a
   Noetherian local ring `(R, 𝔪)` admitting a list system of parameters `r :: xs`, any lift `y` of
   a list system of parameters of `R ⧸ Ideal.span {r}` extends back to a list system of parameters
   `r :: y` of `R` (`IsLocalRing.IsListSystemOfParameters.cons_of_map_quotientMk`). Over a
   Noetherian local domain, every nonzero `r ∈ 𝔪` drops Krull dimension by `1`
   (`IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_isDomain`) and extends to a list
   system of parameters `r :: xs`
   (`IsLocalRing.IsListSystemOfParameters.exists_cons_of_isDomain`). Raising the tail of `r :: xs`
   to any positive power `k ≠ 0` and appending `r` preserves being a list system of parameters
   (`IsLocalRing.IsListSystemOfParameters.tail_map_pow_append_head`). Consequently, balanced big
   Cohen–Macaulayness descends to `QuotSMulTop r M` over `R ⧸ Ideal.span {r}`
   (`Module.IsBalancedBigCohenMacaulay.quotSMulTop`), every balanced big Cohen–Macaulay module over
   a Noetherian local domain is torsion-free (`Module.IsBalancedBigCohenMacaulay.isTorsionFree`),
   and every balanced big Cohen–Macaulay algebra over a Noetherian local domain has injective
   structure homomorphism (`Module.IsBalancedBigCohenMacaulay.algebraMap_injective`) and faithful
   scalar action (`Module.IsBalancedBigCohenMacaulay.faithfulSMul`). We also record `ULift`
   invariance of `IsBigCohenMacaulay`, `IsBalancedBigCohenMacaulay`, and `HasMaximalDepth`,
   together with the Cohen–Macaulay ring equivalence
   `IsLocalRing.isCohenMacaulay_ring_iff_exists_isBigCohenMacaulay_self`.

2. **Monomial colon capture on balanced big Cohen–Macaulay modules and base cases in Lean with
   standard axioms.**
   By induction on the length of a list system of parameters `x` using quotient stability and
   positive-power tail-append invariance, every balanced big Cohen–Macaulay `R`-module `M` satisfies
   Hochster's colon-capture equivalence
   `(x.prod ^ t) • m ∈ Ideal.ofList (x.map (· ^ (t + 1))) • ⊤ ↔ m ∈ Ideal.ofList x • ⊤`
   (`Module.IsBalancedBigCohenMacaulay.prod_pow_smul_mem_map_pow_succ_iff`). Because
   `Ideal.ofList x • ⊤ ≠ ⊤`, this immediately forbids the monomial relation
   `x.prod ^ t ∈ Ideal.ofList (x.map (· ^ (t + 1)))`
   (`Module.IsBalancedBigCohenMacaulay.prod_pow_notMem_ofList_map_pow_succ` and its tuple form
   `Module.IsBalancedBigCohenMacaulay.finset_prod_pow_notMem_span_range_pow_succ`), giving
   unconditional proofs under standard Lean axioms of the Monomial Conjecture over Cohen–Macaulay
   and regular local
   rings as well as concrete positive and sharpness witnesses on the discrete valuation ring
   `ℤ_(2) = Localization.AtPrime (Ideal.span {(2 : ℤ)})`.

3. **Categorical split monomorphisms, local cohomology, `Ext`, and depth transfer.** For any
   `R`-linearly split algebra `S`, the unit morphism `ModuleCat.ofHom (Algebra.linearMap R S)` is a
   split monomorphism (`Algebra.IsLinearlySplit.isSplitMono_algebraLinearMap`). Functoriality
   therefore makes the induced maps on local cohomology `localCohomology I i` split monomorphisms
   and injective (`Algebra.IsLinearlySplit.isSplitMono_localCohomology_map`,
   `Algebra.IsLinearlySplit.localCohomology_map_injective`), makes the induced maps on
   `CategoryTheory.Abelian.extFunctorObj N n` injective
   (`Algebra.IsLinearlySplit.ext_map_injective`), and yields the depth inequalities
   `N.depth (ModuleCat.of R S) ≤ N.depth (ModuleCat.of R R)`,
   `I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R)`, and
   `IsLocalRing.depth (ModuleCat.of R S) ≤ IsLocalRing.depth (ModuleCat.of R R)` across arbitrary
   universes.

## Main declarations

* `IsLocalRing.IsListSystemOfParameters.cons_of_map_quotientMk`,
  `IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_isDomain`,
  `IsLocalRing.IsListSystemOfParameters.exists_cons_of_isDomain`,
  `IsLocalRing.IsListSystemOfParameters.tail_map_pow_append_head`: parameter lifting, domain
  hyperplane dimension drop, parameter extension, and positive-power tail-append invariance.
* `Module.IsBalancedBigCohenMacaulay.quotSMulTop`,
  `Module.IsBalancedBigCohenMacaulay.isSMulRegular_of_ne_zero`,
  `Module.IsBalancedBigCohenMacaulay.isTorsionFree`,
  `Module.IsBalancedBigCohenMacaulay.algebraMap_injective`,
  `Module.IsBalancedBigCohenMacaulay.faithfulSMul`: quotient stability, torsion-freeness, and
  algebra injectivity for balanced big Cohen–Macaulay modules over local domains.
* `Module.isBigCohenMacaulay_ulift_iff`, `Module.isBalancedBigCohenMacaulay_ulift_iff`,
  `Module.hasMaximalDepth_ulift_iff`,
  `IsLocalRing.isCohenMacaulay_ring_iff_exists_isBigCohenMacaulay_self`: `ULift` invariance and
  Cohen–Macaulay ring characterization.
* `Ideal.prod_pow_mul_mem_ofList_map_pow_succ`,
  `Module.IsBalancedBigCohenMacaulay.prod_pow_smul_mem_map_pow_succ_iff`,
  `Module.IsBalancedBigCohenMacaulay.prod_pow_notMem_ofList_map_pow_succ`,
  `Module.IsBalancedBigCohenMacaulay.finset_prod_pow_notMem_span_range_pow_succ`: Hochster's
  colon-capture characterization and monomial non-membership on balanced big Cohen–Macaulay
  modules.
* `TauCeti.Ring.IsCohenMacaulay.prod_pow_notMem_ofList_map_pow_succ`,
  `TauCeti.Ring.IsCohenMacaulay.finset_prod_pow_notMem_span_range_pow_succ`,
  `IsRegularLocalRing.prod_pow_notMem_ofList_map_pow_succ`,
  `IsRegularLocalRing.finset_prod_pow_notMem_span_range_pow_succ`,
  `Localization.AtPrime.two_pow_notMem_ofList_pow_succ_two_int`,
  `Localization.AtPrime.two_pow_mem_ofList_pow_two_int`,
  `Localization.AtPrime.zero_pow_mem_ofList_pow_succ_two_int`: proved under standard Lean axioms,
  Cohen–Macaulay and regular
  local ring base cases together with positive and sharpness witnesses on `ℤ_(2)`.
* `Algebra.IsLinearlySplit.isSplitMono_algebraLinearMap`,
  `Algebra.IsLinearlySplit.isSplitMono_localCohomology_map`,
  `Algebra.IsLinearlySplit.localCohomology_map_injective`,
  `Algebra.IsLinearlySplit.ext_map_injective`, `Algebra.IsLinearlySplit.moduleCat_depth_le`,
  `Algebra.IsLinearlySplit.ideal_depth_le`, `Algebra.IsLinearlySplit.depth_le`: split-mono,
  local-cohomology, `Ext`, and depth transfer for linearly split algebras.
-/

@[expose] public section

universe u v w

open scoped Pointwise

/-! ### Parameter extension, quotient stability, domain torsion-freeness, and `ULift` invariance -/

section ParameterQuotientAndDomain

private lemma ideal_map_quotientMk_ofList_cons {R : Type u} [CommRing R] (r : R) (y : List R) :
    Ideal.map (Ideal.Quotient.mk (Ideal.span {r})) (Ideal.ofList (r :: y)) =
      Ideal.ofList (y.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  have hspan_zero :
      Ideal.map (Ideal.Quotient.mk (Ideal.span {r})) (Ideal.span {r}) = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r),
      Ideal.span_singleton_zero]
  rw [Ideal.ofList_cons, Ideal.map_sup, hspan_zero, bot_sup_eq, Ideal.map_ofList]

private lemma radical_ofList_cons_eq_maximalIdeal_of_map_quotientMk {R : Type u} [CommRing R]
    [IsLocalRing R] {r : R} {y : List R} [IsLocalRing (R ⧸ Ideal.span {r})]
    (hrad : (Ideal.ofList (y.map (Ideal.Quotient.mk (Ideal.span {r})))).radical =
      IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r})) :
    (Ideal.ofList (r :: y)).radical = IsLocalRing.maximalIdeal R := by
  let π := Ideal.Quotient.mk (Ideal.span {r})
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hloc : IsLocalHom π := IsLocalHom.of_surjective π hsurj
  refine le_antisymm ?_ ?_
  · rw [(IsLocalRing.maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff]
    intro a ha
    have hπa : π a ∈ IsLocalRing.maximalIdeal (R ⧸ Ideal.span {r}) := by
      rw [← hrad, ← ideal_map_quotientMk_ofList_cons r y]
      exact Ideal.le_radical (Ideal.mem_map_of_mem π ha)
    rwa [← IsLocalRing.maximalIdeal_comap π]
  · intro m hm
    have hπm : π m ∈ (Ideal.map π (Ideal.ofList (r :: y))).radical := by
      rw [ideal_map_quotientMk_ofList_cons r y, hrad,
        ← IsLocalRing.map_maximalIdeal_of_surjective π hsurj]
      exact Ideal.mem_map_of_mem π hm
    obtain ⟨k, hk⟩ := hπm
    rw [← map_pow] at hk
    obtain ⟨b, hb, hbm⟩ := (Ideal.mem_map_iff_of_surjective π hsurj).mp hk
    have hsub : m ^ k - b ∈ Ideal.ofList (r :: y) := by
      rw [Ideal.ofList_cons]
      exact Ideal.mem_sup_left
        (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hbm, sub_self]))
    exact ⟨k, by simpa using add_mem hsub hb⟩

namespace IsLocalRing

/-- Over a commutative local ring `R`, if `r :: xs` is a list system of parameters of `R` and the
image of `y : List R` in `R ⧸ Ideal.span {r}` is a list system of parameters of the quotient, then
`r :: y` is a list system of parameters of `R`. -/
theorem IsListSystemOfParameters.cons_of_map_quotientMk {R : Type u} [CommRing R] [IsLocalRing R]
    {r : R} {xs y : List R} [IsLocalRing (R ⧸ Ideal.span {r})]
    (h : IsListSystemOfParameters R (r :: xs))
    (hy : IsListSystemOfParameters (R ⧸ Ideal.span {r})
      (y.map (Ideal.Quotient.mk (Ideal.span {r})))) :
    IsListSystemOfParameters R (r :: y) := by
  have : IsNoetherianRing R := h.isNoetherianRing
  have hxs_q := h.map_quotientMk_of_cons
  have hlen_cast : (y.length : WithBot ℕ∞) = (xs.length : WithBot ℕ∞) := by
    have h1 := hy.length_eq_ringKrullDim
    have h2 := hxs_q.length_eq_ringKrullDim
    rw [List.length_map] at h1 h2
    exact h1.trans h2.symm
  have hlen : y.length = xs.length := Nat.cast_injective hlen_cast
  rw [isListSystemOfParameters_iff_ofList]
  refine ⟨inferInstance,
    radical_ofList_cons_eq_maximalIdeal_of_map_quotientMk hy.radical_ofList_eq_maximalIdeal, ?_⟩
  rw [List.length_cons, hlen, ← List.length_cons]
  exact h.length_eq_ringKrullDim

/-- Over a commutative Noetherian local domain `(R, 𝔪)`, quotienting by any nonzero element
`r ∈ 𝔪` lowers the Krull dimension by `1`. -/
theorem ringKrullDim_quotient_span_singleton_add_one_of_isDomain {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] {r : R} (hr : r ∈ maximalIdeal R)
    (hr0 : r ≠ 0) :
    ringKrullDim (R ⧸ Ideal.span {r}) + 1 = ringKrullDim R :=
  ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hr0) hr

/-- Over a commutative Noetherian local domain `(R, 𝔪)`, every nonzero element `r ∈ 𝔪` extends to
a list system of parameters `r :: xs` of `R`. -/
theorem IsListSystemOfParameters.exists_cons_of_isDomain {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] {r : R} (hr : r ∈ maximalIdeal R) (hr0 : r ≠ 0) :
    ∃ xs : List R, IsListSystemOfParameters R (r :: xs) := by
  have hne_top : Ideal.span {r} ≠ ⊤ := fun htop ↦
    (maximalIdeal.isMaximal R).ne_top
      (top_le_iff.mp (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)))
  have : Nontrivial (R ⧸ Ideal.span {r}) := Ideal.Quotient.nontrivial_iff.mpr hne_top
  let π := Ideal.Quotient.mk (Ideal.span {r})
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ Ideal.span {r}) := .of_surjective' π hsurj
  have : IsNoetherianRing (R ⧸ Ideal.span {r}) := isNoetherianRing_of_surjective R _ π hsurj
  obtain ⟨ys, hys⟩ := exists_isListSystemOfParameters (R ⧸ Ideal.span {r})
  let xs : List R := ys.map (Function.surjInv hsurj)
  have hxs_map : xs.map π = ys := by
    simp [xs, List.map_map, Function.comp_def, Function.surjInv_eq hsurj]
  refine ⟨xs, (isListSystemOfParameters_iff_radical_and_length_le (r :: xs)).mpr ⟨?_, ?_⟩⟩
  · exact radical_ofList_cons_eq_maximalIdeal_of_map_quotientMk
      (hxs_map ▸ hys.radical_ofList_eq_maximalIdeal)
  · have hlen_xs : (xs.length : WithBot ℕ∞) = ringKrullDim (R ⧸ Ideal.span {r}) := by
      rw [← hys.length_eq_ringKrullDim, List.length_map]
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, hlen_xs,
      ringKrullDim_quotient_span_singleton_add_one_of_isDomain hr hr0]

/-- Raising the tail of a list system of parameters `r :: xs` to any positive power `k ≠ 0` and
appending the head `r` at the end preserves being a list system of parameters. -/
theorem IsListSystemOfParameters.tail_map_pow_append_head {R : Type u} [CommRing R]
    [IsLocalRing R] {r : R} {xs : List R} (h : IsListSystemOfParameters R (r :: xs)) {k : ℕ}
    (hk : k ≠ 0) :
    IsListSystemOfParameters R (xs.map (· ^ k) ++ [r]) := by
  have hperm : (xs.map (· ^ k) ++ [r]).Perm (r :: xs.map (· ^ k)) :=
    List.perm_append_singleton r (xs.map (· ^ k))
  rw [IsListSystemOfParameters.perm hperm, isListSystemOfParameters_iff_ofList]
  have hrad : (Ideal.ofList (r :: xs.map (· ^ k))).radical = (Ideal.ofList (r :: xs)).radical := by
    refine le_antisymm (Ideal.radical_mono (Ideal.span_le.mpr ?_))
      (Ideal.radical_le_radical_iff.mpr (Ideal.span_le.mpr ?_))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Ideal.subset_span List.mem_cons_self
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy'
        exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (List.mem_cons_of_mem r hx)) k
          (Nat.pos_of_ne_zero hk)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Ideal.le_radical (Ideal.subset_span List.mem_cons_self)
      · exact ⟨k, Ideal.subset_span (List.mem_cons_of_mem r (List.mem_map_of_mem hy'))⟩
  refine ⟨h.isNoetherianRing, hrad.trans h.radical_ofList_eq_maximalIdeal, ?_⟩
  rw [List.length_cons, List.length_map, ← List.length_cons]
  exact h.length_eq_ringKrullDim

/-- Over a commutative local ring `R`, `R` is a Cohen–Macaulay ring if and only if `R` is big
Cohen–Macaulay over itself with respect to some list system of parameters (both sides include
Noetherianity of `R`). -/
theorem isCohenMacaulay_ring_iff_exists_isBigCohenMacaulay_self {R : Type u} [CommRing R]
    [IsLocalRing R] :
    TauCeti.Ring.IsCohenMacaulay R ↔ ∃ x : List R, Module.IsBigCohenMacaulay R R x :=
  ⟨fun h ↦
      (isCohenMacaulay_ring_iff_isBalancedBigCohenMacaulay_self.mp h).exists_isBigCohenMacaulay,
    fun ⟨_, hx⟩ ↦ by
      have : IsNoetherianRing R := hx.isNoetherianRing
      exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hx.hasMaximalDepth.isCohenMacaulay⟩

end IsLocalRing

namespace Module

section BalancedQuotientAndDomain

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- Quotienting a balanced big Cohen–Macaulay `R`-module `M` by the initial parameter `r` of a list
system of parameters `r :: xs` yields a balanced big Cohen–Macaulay module over
`R ⧸ Ideal.span {r}`. -/
theorem IsBalancedBigCohenMacaulay.quotSMulTop (h : IsBalancedBigCohenMacaulay R M) {r : R}
    {xs : List R} (hxs : IsLocalRing.IsListSystemOfParameters R (r :: xs))
    [IsLocalRing (R ⧸ Ideal.span {r})] :
    IsBalancedBigCohenMacaulay (R ⧸ Ideal.span {r}) (QuotSMulTop r M) := by
  let π := Ideal.Quotient.mk (Ideal.span {r})
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have : IsNoetherianRing R := h.isNoetherianRing
  have : IsNoetherianRing (R ⧸ Ideal.span {r}) := isNoetherianRing_of_surjective R _ π hsurj
  rw [isBalancedBigCohenMacaulay_iff_forall_isBigCohenMacaulay]
  intro ys hys
  let y : List R := ys.map (Function.surjInv hsurj)
  have hy_map : y.map (Ideal.Quotient.mk (Ideal.span {r})) = ys := by
    simp [y, π, List.map_map, Function.comp_def, Function.surjInv_eq hsurj]
  have hry : IsLocalRing.IsListSystemOfParameters R (r :: y) :=
    hxs.cons_of_map_quotientMk (hy_map.symm ▸ hys)
  simpa only [hy_map] using (h.isBigCohenMacaulay hry).quotSMulTop

/-- Over a commutative Noetherian local domain `R`, every nonzero element `r ≠ 0` is regular on
every balanced big Cohen–Macaulay `R`-module `M`. -/
theorem IsBalancedBigCohenMacaulay.isSMulRegular_of_ne_zero [IsDomain R]
    (h : IsBalancedBigCohenMacaulay R M) {r : R} (hr0 : r ≠ 0) :
    IsSMulRegular M r := by
  have : IsNoetherianRing R := h.isNoetherianRing
  by_cases hr : r ∈ IsLocalRing.maximalIdeal R
  · obtain ⟨xs, hxs⟩ := IsLocalRing.IsListSystemOfParameters.exists_cons_of_isDomain hr hr0
    exact (h.isBigCohenMacaulay hxs).isSMulRegular_head
  · exact (IsLocalRing.notMem_maximalIdeal.mp hr).isSMulRegular (M := M)

/-- Over a commutative Noetherian local domain `R`, every balanced big Cohen–Macaulay `R`-module
`M` is torsion-free. -/
theorem IsBalancedBigCohenMacaulay.isTorsionFree [IsDomain R]
    (h : IsBalancedBigCohenMacaulay R M) :
    Module.IsTorsionFree R M where
  isSMulRegular r hr :=
    h.isSMulRegular_of_ne_zero fun h0 ↦ zero_ne_one (hr.left (by simp [h0]))

/-- Over a commutative Noetherian local domain `R`, any `R`-algebra `B` whose underlying `R`-module
is balanced big Cohen–Macaulay has injective structure homomorphism `algebraMap R B`. -/
theorem IsBalancedBigCohenMacaulay.algebraMap_injective {B : Type v} [IsDomain R] [Ring B]
    [Algebra R B] (h : IsBalancedBigCohenMacaulay R B) :
    Function.Injective (algebraMap R B) := by
  have : Nontrivial B := h.nontrivial
  intro r₁ r₂ hr
  by_contra hne
  have hsub : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzero : (r₁ - r₂) • (1 : B) = (r₁ - r₂) • (0 : B) := by
    rw [smul_zero, ← Algebra.algebraMap_eq_smul_one, map_sub, hr, sub_self]
  exact one_ne_zero (h.isSMulRegular_of_ne_zero hsub hzero)

/-- Over a commutative Noetherian local domain `R`, any `R`-algebra `B` whose underlying `R`-module
is balanced big Cohen–Macaulay has faithful scalar action `FaithfulSMul R B`. -/
theorem IsBalancedBigCohenMacaulay.faithfulSMul {B : Type v} [IsDomain R] [Ring B] [Algebra R B]
    (h : IsBalancedBigCohenMacaulay R B) :
    FaithfulSMul R B :=
  (faithfulSMul_iff_algebraMap_injective R B).mpr h.algebraMap_injective

end BalancedQuotientAndDomain

section ULiftInvariance

variable {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

/-- `Module.IsBigCohenMacaulay` is invariant under lifting the module universe via `ULift`. -/
theorem isBigCohenMacaulay_ulift_iff (x : List R) :
    IsBigCohenMacaulay R (ULift.{w} M) x ↔ IsBigCohenMacaulay R M x :=
  (ULift.moduleEquiv (R := R) (M := M)).isBigCohenMacaulay_iff x

/-- `Module.IsBalancedBigCohenMacaulay` is invariant under lifting the module universe via
`ULift`. -/
theorem isBalancedBigCohenMacaulay_ulift_iff :
    IsBalancedBigCohenMacaulay R (ULift.{w} M) ↔ IsBalancedBigCohenMacaulay R M :=
  (ULift.moduleEquiv (R := R) (M := M)).isBalancedBigCohenMacaulay_iff

/-- `Module.HasMaximalDepth` is invariant under lifting the module universe via `ULift`. -/
theorem hasMaximalDepth_ulift_iff [Small.{v} R] [Small.{max v w} R] :
    HasMaximalDepth R (ULift.{w} M) ↔ HasMaximalDepth R M :=
  (ULift.moduleEquiv (R := R) (M := M)).hasMaximalDepth_iff

end ULiftInvariance

end Module

end ParameterQuotientAndDomain

/-! ### Monomial colon capture on balanced big Cohen–Macaulay modules and base cases in Lean with
standard axioms -/

section MonomialColonCapture

/-- Over any commutative semiring `R`, multiplying any element of `Ideal.ofList x` by `x.prod ^ t`
lands in `Ideal.ofList (x.map (· ^ (t + 1)))`. -/
theorem Ideal.prod_pow_mul_mem_ofList_map_pow_succ {R : Type u} [CommSemiring R] (x : List R)
    (t : ℕ) {a : R} (ha : a ∈ Ideal.ofList x) :
    x.prod ^ t * a ∈ Ideal.ofList (x.map (· ^ (t + 1))) := by
  induction ha using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨q, hq⟩ := List.dvd_prod hr
    have hmul : x.prod ^ t * r = q ^ t * r ^ (t + 1) := by
      rw [hq, mul_pow, pow_succ]
      ring
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_map_of_mem hr))
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add b c _ _ hb hc =>
    rw [mul_add]
    exact add_mem hb hc
  | smul c b _ hb =>
    rw [smul_eq_mul, ← mul_assoc, mul_comm (x.prod ^ t) c, mul_assoc]
    exact Ideal.mul_mem_left _ c hb

private lemma prod_pow_smul_mem_map_pow_succ_of_mem {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (x : List R) (t : ℕ) {m : M}
    (hm : m ∈ Ideal.ofList x • (⊤ : Submodule R M)) :
    (x.prod ^ t) • m ∈ Ideal.ofList (x.map (· ^ (t + 1))) • (⊤ : Submodule R M) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro a ha n _
    rw [smul_smul]
    exact Submodule.smul_mem_smul (Ideal.prod_pow_mul_mem_ofList_map_pow_succ x t ha)
      Submodule.mem_top
  · intro m₁ m₂ ih₁ ih₂
    rw [smul_add]
    exact add_mem ih₁ ih₂

private lemma quotSMulTop_mk_mem_ideal_map_smul {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) (I : Ideal R) {m : M}
    (hm : m ∈ I • (⊤ : Submodule R M)) :
    (Submodule.Quotient.mk m : QuotSMulTop r M) ∈
      I.map (Ideal.Quotient.mk (Ideal.span {r})) •
        (⊤ : Submodule (R ⧸ Ideal.span {r}) (QuotSMulTop r M)) := by
  refine Submodule.smul_induction_on hm ?_ ?_
  · intro a ha n _
    have hsmul :
        (Submodule.Quotient.mk (a • n) : QuotSMulTop r M) =
          Ideal.Quotient.mk (Ideal.span {r}) a • (Submodule.Quotient.mk n : QuotSMulTop r M) :=
      (QuotSMulTop.mk_smul_mk a n).symm
    rw [hsmul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
  · intro m₁ m₂ ih₁ ih₂
    rw [Submodule.Quotient.mk_add]
    exact add_mem ih₁ ih₂

private lemma mem_ofList_cons_smul_of_quotSMulTop_mk_mem {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) (xs : List R) {m : M}
    (hm : (Submodule.Quotient.mk m : QuotSMulTop r M) ∈
      Ideal.ofList (xs.map (Ideal.Quotient.mk (Ideal.span {r}))) •
        (⊤ : Submodule (R ⧸ Ideal.span {r}) (QuotSMulTop r M))) :
    m ∈ Ideal.ofList (r :: xs) • (⊤ : Submodule R M) := by
  have hmem :
      (Submodule.Quotient.mk m : QuotSMulTop r M) ∈
        Ideal.ofList xs • (⊤ : Submodule R (QuotSMulTop r M)) := by
    rw [← Ideal.map_ofList, ← Ideal.Quotient.algebraMap_eq] at hm
    rwa [← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top] at hm
  let q : M →ₗ[R] QuotSMulTop r M := (r • (⊤ : Submodule R M)).mkQ
  have hmap : Ideal.ofList xs • (⊤ : Submodule R (QuotSMulTop r M)) =
      Submodule.map q (Ideal.ofList xs • (⊤ : Submodule R M)) := by
    rw [Submodule.map_smul'', Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]
  rw [hmap] at hmem
  obtain ⟨m₃, hm₃, hqm⟩ := Submodule.mem_map.mp hmem
  have hdiff : m - m₃ ∈ r • (⊤ : Submodule R M) := by
    rw [← Submodule.Quotient.eq]
    exact hqm.symm
  rw [← Submodule.ideal_span_singleton_smul] at hdiff
  have h1 : m - m₃ ∈ Ideal.ofList (r :: xs) • (⊤ : Submodule R M) :=
    Submodule.smul_mono_left (by rw [Ideal.ofList_cons]; exact le_sup_left) hdiff
  have h2 : m₃ ∈ Ideal.ofList (r :: xs) • (⊤ : Submodule R M) :=
    Submodule.smul_mono_left (by rw [Ideal.ofList_cons]; exact le_sup_right) hm₃
  simpa using add_mem h1 h2

private lemma prod_pow_smul_mem_map_pow_succ_aux :
    ∀ (n : ℕ) {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R]
      [AddCommGroup M] [Module R M], Module.IsBalancedBigCohenMacaulay R M →
      ∀ {x : List R}, IsLocalRing.IsListSystemOfParameters R x → x.length = n →
      ∀ (t : ℕ) (m : M),
      (x.prod ^ t) • m ∈ Ideal.ofList (x.map (· ^ (t + 1))) • (⊤ : Submodule R M) →
        m ∈ Ideal.ofList x • (⊤ : Submodule R M)
  | 0, R, M, _, _, _, _, _, x, _, hlen, t, m, hm => by
    obtain rfl : x = [] := List.length_eq_zero_iff.mp hlen
    simpa only [List.prod_nil, one_pow, one_smul, List.map_nil] using hm
  | n + 1, R, M, _, _, _, _, h, x, hx, hlen, t, m, hm => by
    cases x with
    | nil => cases hlen
    | cons r xs =>
      have hxs_len : xs.length = n := Nat.succ.inj hlen
      let J : Ideal R := Ideal.ofList (xs.map (· ^ (t + 1)))
      have hsplit :
          Ideal.ofList ((r :: xs).map (· ^ (t + 1))) • (⊤ : Submodule R M) =
            (r ^ (t + 1)) • (⊤ : Submodule R M) ⊔ J • (⊤ : Submodule R M) := by
        rw [List.map_cons, Ideal.ofList_cons, Submodule.sup_smul,
          Submodule.ideal_span_singleton_smul]
      rw [hsplit] at hm
      obtain ⟨u, hu, m₂, hm₂, heq⟩ := Submodule.mem_sup.mp hm
      obtain ⟨m₁, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hu
      have hmul_eq : (r ^ t) • ((xs.prod ^ t) • m - r • m₁) = m₂ := by
        have h1 : (r ^ t) • ((xs.prod ^ t) • m) = ((r :: xs).prod ^ t) • m := by
          rw [smul_smul, List.prod_cons, mul_pow]
        have h2 : (r ^ t) • (r • m₁) = (r ^ (t + 1)) • m₁ := by
          rw [smul_smul, pow_succ]
        rw [smul_sub, h1, h2, ← heq, add_sub_cancel_left]
      have hpow_sop : IsLocalRing.IsListSystemOfParameters R (xs.map (· ^ (t + 1)) ++ [r]) :=
        hx.tail_map_pow_append_head (Nat.succ_ne_zero t)
      have hreg_app :
          RingTheory.Sequence.IsRegular M (xs.map (· ^ (t + 1)) ++ [r]) :=
        h.isRegular_of_isListSystemOfParameters hpow_sop
      have hreg_r : IsSMulRegular (M ⧸ (J • (⊤ : Submodule R M))) r := by
        have hreg_tail :=
          ((RingTheory.Sequence.isRegular_append_iff M (xs.map (· ^ (t + 1))) [r]).mp hreg_app).2
        exact ((RingTheory.Sequence.isRegular_cons_iff _ r []).mp hreg_tail).1
      have hreg_rt : IsSMulRegular (M ⧸ (J • (⊤ : Submodule R M))) (r ^ t) :=
        hreg_r.pow t
      have hq_zero :
          (r ^ t) • (Submodule.Quotient.mk ((xs.prod ^ t) • m - r • m₁) :
            M ⧸ (J • (⊤ : Submodule R M))) = (r ^ t) • 0 := by
        rw [smul_zero, ← Submodule.Quotient.mk_smul, hmul_eq, Submodule.Quotient.mk_eq_zero]
        exact hm₂
      have hmem_J : (xs.prod ^ t) • m - r • m₁ ∈ J • (⊤ : Submodule R M) :=
        (Submodule.Quotient.mk_eq_zero _).mp (hreg_rt hq_zero)
      have hr_mem : r ∈ IsLocalRing.maximalIdeal R := hx.mem_maximalIdeal List.mem_cons_self
      have hne_top : Ideal.span {r} ≠ ⊤ := fun htop ↦
        (IsLocalRing.maximalIdeal.isMaximal R).ne_top
          (top_le_iff.mp (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr_mem)))
      have : Nontrivial (R ⧸ Ideal.span {r}) := Ideal.Quotient.nontrivial_iff.mpr hne_top
      let π := Ideal.Quotient.mk (Ideal.span {r})
      have : IsLocalRing (R ⧸ Ideal.span {r}) := .of_surjective' π Ideal.Quotient.mk_surjective
      have h' : Module.IsBalancedBigCohenMacaulay (R ⧸ Ideal.span {r}) (QuotSMulTop r M) :=
        h.quotSMulTop hx
      have hxs' : IsLocalRing.IsListSystemOfParameters (R ⧸ Ideal.span {r}) (xs.map π) :=
        hx.map_quotientMk_of_cons
      have hquot_mem :
          ((xs.map π).prod ^ t) • (Submodule.Quotient.mk m : QuotSMulTop r M) ∈
            Ideal.ofList ((xs.map π).map (· ^ (t + 1))) •
              (⊤ : Submodule (R ⧸ Ideal.span {r}) (QuotSMulTop r M)) := by
        have hmap_eq : Ideal.ofList ((xs.map π).map (· ^ (t + 1))) = J.map π := by
          have hcomm : ((fun y ↦ y ^ (t + 1)) ∘ (π : R → R ⧸ Ideal.span {r})) =
              (π : R → R ⧸ Ideal.span {r}) ∘ (fun y ↦ y ^ (t + 1)) :=
            funext fun y ↦ (map_pow π y (t + 1)).symm
          rw [List.map_map, hcomm, ← List.map_map, Ideal.map_ofList]
        have hmk_eq :
            ((xs.map π).prod ^ t) • (Submodule.Quotient.mk m : QuotSMulTop r M) =
              (Submodule.Quotient.mk ((xs.prod ^ t) • m - r • m₁) : QuotSMulTop r M) := by
          have hrm1 : (Submodule.Quotient.mk (r • m₁) : QuotSMulTop r M) = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.smul_mem_pointwise_smul m₁ r ⊤ Submodule.mem_top)
          rw [← map_list_prod π xs, ← map_pow π xs.prod t, QuotSMulTop.mk_smul_mk,
            Submodule.Quotient.mk_sub, hrm1, sub_zero]
        rw [hmap_eq, hmk_eq]
        exact quotSMulTop_mk_mem_ideal_map_smul r J hmem_J
      have hih := prod_pow_smul_mem_map_pow_succ_aux n h' hxs'
        (by rw [List.length_map, hxs_len]) t (Submodule.Quotient.mk m : QuotSMulTop r M) hquot_mem
      exact mem_ofList_cons_smul_of_quotSMulTop_mk_mem r xs hih

namespace Module

/-- **Monomial colon-capture characterization on balanced big Cohen–Macaulay modules.**
For any balanced big Cohen–Macaulay `R`-module `M`, any list system of parameters `x` of `R`, any
`t : ℕ`, and any `m : M`, we have
`(x.prod ^ t) • m ∈ Ideal.ofList (x.map (· ^ (t + 1))) • ⊤ ↔ m ∈ Ideal.ofList x • ⊤`. -/
theorem IsBalancedBigCohenMacaulay.prod_pow_smul_mem_map_pow_succ_iff {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) (m : M) :
    (x.prod ^ t) • m ∈ Ideal.ofList (x.map (· ^ (t + 1))) • (⊤ : Submodule R M) ↔
      m ∈ Ideal.ofList x • (⊤ : Submodule R M) :=
  ⟨prod_pow_smul_mem_map_pow_succ_aux x.length h hx rfl t m,
    prod_pow_smul_mem_map_pow_succ_of_mem x t⟩

/-- **Monomial non-membership from a balanced big Cohen–Macaulay module (list form).**
If a local ring `R` admits a balanced big Cohen–Macaulay `R`-module `M`, then for every list system
of parameters `x` of `R` and every `t : ℕ`, `x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1)))`. -/
theorem IsBalancedBigCohenMacaulay.prod_pow_notMem_ofList_map_pow_succ {R : Type u} {M : Type v}
    [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (h : IsBalancedBigCohenMacaulay R M) {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) :
    x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1))) := by
  intro hmem
  have htop : Ideal.ofList x • (⊤ : Submodule R M) = ⊤ := by
    refine eq_top_iff.mpr fun m _ ↦ ?_
    exact (h.prod_pow_smul_mem_map_pow_succ_iff hx t m).mp
      (Submodule.smul_mem_smul hmem Submodule.mem_top)
  exact (h.isRegular_of_isListSystemOfParameters hx).top_ne_smul htop.symm

/-- **Monomial non-membership from a balanced big Cohen–Macaulay module (tuple form).**
If a local ring `R` admits a balanced big Cohen–Macaulay `R`-module `M`, then for every tuple
system of parameters `s : Fin d → R` and every `t : ℕ`,
`(∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1))`. -/
theorem IsBalancedBigCohenMacaulay.finset_prod_pow_notMem_span_range_pow_succ {R : Type u}
    {M : Type v} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (h : IsBalancedBigCohenMacaulay R M) {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) (t : ℕ) :
    (∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1)) := by
  have hx : IsLocalRing.IsListSystemOfParameters R (List.ofFn s) :=
    (IsLocalRing.isListSystemOfParameters_ofFn_iff s).mpr hs
  have hnot := h.prod_pow_notMem_ofList_map_pow_succ hx t
  rw [List.prod_ofFn, List.map_ofFn, Ideal.ofList_ofFn] at hnot
  exact hnot

end Module

/-! ### standard Lean axioms Cohen–Macaulay and regular local ring base cases and `ℤ_(2)`
witnesses -/

/-- standard Lean axioms Monomial Conjecture base case for Cohen–Macaulay local rings (list
form). -/
theorem TauCeti.Ring.IsCohenMacaulay.prod_pow_notMem_ofList_map_pow_succ {R : Type u} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] {x : List R}
    (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) :
    x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1))) :=
  (TauCeti.Ring.IsCohenMacaulay.isBalancedBigCohenMacaulay_self
    (R := R)).prod_pow_notMem_ofList_map_pow_succ hx t

/-- standard Lean axioms Monomial Conjecture base case for Cohen–Macaulay local rings (tuple
form). -/
theorem TauCeti.Ring.IsCohenMacaulay.finset_prod_pow_notMem_span_range_pow_succ {R : Type u}
    [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] {d : ℕ} {s : Fin d → R}
    (hs : IsLocalRing.IsSystemOfParameters R s) (t : ℕ) :
    (∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1)) :=
  (TauCeti.Ring.IsCohenMacaulay.isBalancedBigCohenMacaulay_self
    (R := R)).finset_prod_pow_notMem_span_range_pow_succ hs t

/-- standard Lean axioms Monomial Conjecture base case for regular local rings (list form). -/
theorem IsRegularLocalRing.prod_pow_notMem_ofList_map_pow_succ {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {x : List R} (hx : IsLocalRing.IsListSystemOfParameters R x) (t : ℕ) :
    x.prod ^ t ∉ Ideal.ofList (x.map (· ^ (t + 1))) :=
  (IsRegularLocalRing.isBalancedBigCohenMacaulay_self (R := R)).prod_pow_notMem_ofList_map_pow_succ
    hx t

/-- standard Lean axioms Monomial Conjecture base case for regular local rings (tuple form). -/
theorem IsRegularLocalRing.finset_prod_pow_notMem_span_range_pow_succ {R : Type u} [CommRing R]
    [IsRegularLocalRing R] {d : ℕ} {s : Fin d → R} (hs : IsLocalRing.IsSystemOfParameters R s)
    (t : ℕ) :
    (∏ i, s i) ^ t ∉ Ideal.span (Set.range fun i ↦ s i ^ (t + 1)) :=
  (IsRegularLocalRing.isBalancedBigCohenMacaulay_self
    (R := R)).finset_prod_pow_notMem_span_range_pow_succ hs t

namespace Localization.AtPrime

/-- Concrete (under standard Lean axioms) positive witness on `[Nontrivial]` carrier `ℤ_(2)`: for
every `t : ℕ`,
`2^t ∉ (2^{t+1})` in `ℤ_(2)`. -/
theorem two_pow_notMem_ofList_pow_succ_two_int (t : ℕ) :
    [algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2].prod ^ t ∉
      Ideal.ofList
        ([algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2].map (· ^ (t + 1))) :=
  isBalancedBigCohenMacaulay_two_int.prod_pow_notMem_ofList_map_pow_succ
    isListSystemOfParameters_two_int t

/-- Concrete exponent-sharpness witness on `ℤ_(2)`: lowering the generator exponent from `t + 1`
to `t` makes `2^t ∈ (2^t)` hold for every `t : ℕ`. -/
theorem two_pow_mem_ofList_pow_two_int (t : ℕ) :
    [algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2].prod ^ t ∈
      Ideal.ofList
        ([algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2].map (· ^ t)) := by
  simpa only [List.prod_singleton, List.map_singleton, Ideal.ofList_singleton] using
    Ideal.mem_span_singleton_self
      ((algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) 2) ^ t)

/-- Concrete system-of-parameters sharpness witness on `ℤ_(2)`: dropping the system-of-parameters
hypothesis (taking `[0]`) makes `0^1 ∈ (0^2)` hold. -/
theorem zero_pow_mem_ofList_pow_succ_two_int :
    [(0 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))].prod ^ 1 ∈
      Ideal.ofList ([(0 : Localization.AtPrime (Ideal.span {(2 : ℤ)}))].map (· ^ 2)) := by
  simp only [List.prod_singleton, pow_one, Submodule.zero_mem]

end Localization.AtPrime

end MonomialColonCapture

/-! ### Categorical split-mono, local cohomology, `Ext`, and depth transfer -/

section LinearlySplitHomologicalTransfer

open CategoryTheory

private lemma isSplitMono_functor_map {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) [IsSplitMono f] :
    IsSplitMono (F.map f) :=
  IsSplitMono.mk'
    ⟨F.map (retraction f), by rw [← F.map_comp, IsSplitMono.id, F.map_id]⟩

private lemma moduleCat_depth_le_of_isSplitMono {R : Type u} [CommRing R] [Small.{v} R]
    (N : ModuleCat.{v} R) {M₁ M₂ : ModuleCat.{v} R} (f : M₁ ⟶ M₂) [IsSplitMono f] :
    N.depth M₂ ≤ N.depth M₁ := by
  by_cases htop : N.depth M₁ = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hnt : Nontrivial (Abelian.Ext N M₁ n) :=
      ((ModuleCat.depth_eq_iff N M₁ n).mp hn.symm).1
    rw [← hn]
    by_contra hlt
    have hlt' : (n : ℕ∞) < N.depth M₂ := not_le.mp hlt
    have hsub₂ : Subsingleton ((Abelian.extFunctorObj N n).obj M₂) :=
      ModuleCat.subsingleton_ext_of_lt_depth hlt'
    have : IsSplitMono ((Abelian.extFunctorObj N n).map f) :=
      isSplitMono_functor_map (Abelian.extFunctorObj N n) f
    have hinj : Function.Injective ((Abelian.extFunctorObj N n).map f) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    have hsub₁ : Subsingleton (Abelian.Ext N M₁ n) := hinj.subsingleton
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub₁

namespace Algebra.IsLinearlySplit

/-- For an `R`-linearly split algebra `S` in the same universe as `R`, the structure map
`ModuleCat.ofHom (Algebra.linearMap R S)` is a split monomorphism in `ModuleCat R`. -/
theorem isSplitMono_algebraLinearMap (R S : Type u) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] :
    IsSplitMono (ModuleCat.ofHom (Algebra.linearMap R S)) :=
  IsSplitMono.mk'
    ⟨ModuleCat.ofHom (Algebra.IsLinearlySplit.retraction R S), by
      apply ModuleCat.hom_ext
      exact Algebra.IsLinearlySplit.retraction_comp_algebraLinearMap R S⟩

/-- For an `R`-linearly split algebra `S`, the induced morphism on local cohomology
`localCohomology I i` is a split monomorphism for every ideal `I` and degree `i`. -/
theorem isSplitMono_localCohomology_map (R S : Type u) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] (I : Ideal R) (i : ℕ) :
    IsSplitMono ((localCohomology I i).map (ModuleCat.ofHom (Algebra.linearMap R S))) := by
  have : IsSplitMono (ModuleCat.ofHom (Algebra.linearMap R S)) :=
    isSplitMono_algebraLinearMap R S
  exact isSplitMono_functor_map (localCohomology I i) (ModuleCat.ofHom (Algebra.linearMap R S))

/-- For an `R`-linearly split algebra `S`, the induced map on local cohomology
`H^i_I(R) → H^i_I(S)` is injective for every ideal `I` and degree `i`. -/
theorem localCohomology_map_injective (R S : Type u) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] (I : Ideal R) (i : ℕ) :
    Function.Injective ((localCohomology I i).map (ModuleCat.ofHom (Algebra.linearMap R S))) := by
  have : IsSplitMono ((localCohomology I i).map (ModuleCat.ofHom (Algebra.linearMap R S))) :=
    isSplitMono_localCohomology_map R S I i
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- For an `R`-linearly split algebra `S`, the induced map on `Ext^n_R(N, R) → Ext^n_R(N, S)` is
injective for every `N : ModuleCat R` and degree `n : ℕ`. -/
theorem ext_map_injective (R S : Type u) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] (N : ModuleCat.{u} R) (n : ℕ) :
    Function.Injective
      ((Abelian.extFunctorObj N n).map (ModuleCat.ofHom (Algebra.linearMap R S))) := by
  have : IsSplitMono (ModuleCat.ofHom (Algebra.linearMap R S)) :=
    isSplitMono_algebraLinearMap R S
  have : IsSplitMono ((Abelian.extFunctorObj N n).map (ModuleCat.ofHom (Algebra.linearMap R S))) :=
    isSplitMono_functor_map (Abelian.extFunctorObj N n) (ModuleCat.ofHom (Algebra.linearMap R S))
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

/-- For an `R`-linearly split algebra `S`, `N.depth (ModuleCat.of R S) ≤ N.depth (ModuleCat.of R R)`
for every test module `N : ModuleCat R`. -/
theorem moduleCat_depth_le (R S : Type u) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] (N : ModuleCat.{u} R) :
    N.depth (ModuleCat.of R S) ≤ N.depth (ModuleCat.of R R) := by
  have : IsSplitMono (ModuleCat.ofHom (Algebra.linearMap R S)) :=
    isSplitMono_algebraLinearMap R S
  exact moduleCat_depth_le_of_isSplitMono N (ModuleCat.ofHom (Algebra.linearMap R S))

/-- Universe-polymorphic ideal-depth transfer for linearly split algebras:
`I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R)` for every ideal `I` of `R`. -/
theorem ideal_depth_le (R : Type u) (S : Type v) [CommRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] [Small.{v} R] (I : Ideal R) :
    I.depth (ModuleCat.of R S) ≤ I.depth (ModuleCat.of R R) := by
  rw [← Ideal.depth_shrink.{v} I]
  let f : Shrink.{v} R →ₗ[R] S :=
    (Algebra.linearMap R S).comp (Shrink.linearEquiv R R).toLinearMap
  let g : S →ₗ[R] Shrink.{v} R :=
    (Shrink.linearEquiv R R).symm.toLinearMap.comp (Algebra.IsLinearlySplit.retraction R S)
  have : IsSplitMono (ModuleCat.ofHom f) :=
    IsSplitMono.mk' ⟨ModuleCat.ofHom g, by
      apply ModuleCat.hom_ext
      ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, f, g,
        Algebra.linearMap_apply, Algebra.IsLinearlySplit.retraction_algebraMap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, ModuleCat.hom_id,
            LinearMap.id_apply]⟩
  exact moduleCat_depth_le_of_isSplitMono
    (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (ModuleCat.ofHom f)

/-- Universe-polymorphic local-depth transfer for linearly split algebras:
`IsLocalRing.depth (ModuleCat.of R S) ≤ IsLocalRing.depth (ModuleCat.of R R)`. -/
theorem depth_le (R : Type u) (S : Type v) [CommRing R] [IsLocalRing R] [Ring S] [Algebra R S]
    [Algebra.IsLinearlySplit R S] [Small.{v} R] :
    IsLocalRing.depth (ModuleCat.of R S) ≤ IsLocalRing.depth (ModuleCat.of R R) :=
  ideal_depth_le R S (IsLocalRing.maximalIdeal R)

end Algebra.IsLinearlySplit

end LinearlySplitHomologicalTransfer
