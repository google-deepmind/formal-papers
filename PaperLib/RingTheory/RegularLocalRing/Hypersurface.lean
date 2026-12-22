/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.CohenMacaulay.Ring

import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Local Hypersurface Rings, Minimal-Prime Quotients, and Maximal-Ideal Depth

This module develops the commutative-algebraic and homological structure of local hypersurface
rings $S / (f)$ over a regular local ring $S$ (and more generally any commutative local ring $R$
receiving a surjective ring homomorphism $\varphi : S \twoheadrightarrow R$ with principal kernel
$\ker(\varphi) = (f)$), maximal Cohen–Macaulayness of their minimal-prime quotients
$R / \mathfrak{p}$ in arbitrary Krull dimension via Auslander–Buchsbaum unique factorization, and
the exact depth of the maximal ideal in positive-depth local rings:

1. **Localness and Cohen–Macaulayness of principal quotients**:
   `IsLocalRing.isLocalRing_quotient_span_singleton_iff` characterizes when $S / (f)$ is local over
   any commutative local ring $S$, and
   `IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton`,
   `IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton`,
   `IsRegularLocalRing.isCohenMacaulay_self_of_surjective_ker_span_singleton`, and
   `IsRegularLocalRing.isCohenMacaulay_of_surjective_ker_span_singleton` establish both
   `Module.IsCohenMacaulay` and `TauCeti.Ring.IsCohenMacaulay` for local hypersurface rings.
2. **Minimal-prime quotients over local hypersurface rings**: combining
   `IsRegularLocalRing.uniqueFactorizationMonoid` with scalar restriction of depth along local
   surjections, every minimal prime $\mathfrak{p} \in \mathrm{Min}(R)$ of a local hypersurface ring
   $R$ satisfies $\mathrm{depth}_R(R / \mathfrak{p}) = \dim R =
   \dim \mathrm{Supp}_R(R / \mathfrak{p})$ and `Module.IsCohenMacaulay R (R ⧸ p)`.
3. **Depth of the maximal ideal in positive-depth local rings**:
   `IsLocalRing.depth_maximalIdeal_of_one_le_depth` proves $\mathrm{depth}_Q(\mathfrak{m}_Q) = 1$
   for any commutative local ring $Q$ (without any Noetherian assumption) satisfying
   $1 \le \mathrm{depth}_Q(Q)$, with specializations to Cohen–Macaulay and regular local rings of
   Krull dimension at least $1$ (in particular, dimension $2$).
4. **Nodal formal power series hypersurface witnesses**: concrete positive and negative witnesses on
   the $2$-dimensional regular local formal power series rings
   $\mathbb{Q}\llbracket X_0, X_1 \rrbracket$ and
   $\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket$ and their nodal quotients
   $\mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$ and
   $\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$.

## Main declarations

- `IsLocalRing.isLocalRing_quotient_span_singleton_iff`,
  `IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton`,
  `IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton`,
  `IsRegularLocalRing.isCohenMacaulay_self_of_surjective_ker_span_singleton`,
  `IsRegularLocalRing.isCohenMacaulay_of_surjective_ker_span_singleton`
- `IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton`,
  `IsRegularLocalRing.supportDim_quotient_minimalPrime_quotient_span_singleton`,
  `IsRegularLocalRing.isCohenMacaulay_quotient_minimalPrime_quotient_span_singleton`,
  `IsRegularLocalRing.depth_quotient_minimalPrime_of_surjective_ker_span_singleton`,
  `IsRegularLocalRing.supportDim_quotient_minimalPrime_of_surjective_ker_span_singleton`,
  `IsRegularLocalRing.isCohenMacaulay_quotient_minimalPrime_of_surjective_ker_span_singleton`
- `IsLocalRing.depth_maximalIdeal_of_one_le_depth`,
  `Module.IsCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim`,
  `TauCeti.Ring.IsCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim`,
  `TauCeti.Ring.IsCohenMacaulay.depth_maximalIdeal_of_ringKrullDim_eq_two`,
  `IsRegularLocalRing.depth_maximalIdeal_of_one_le_ringKrullDim`,
  `IsRegularLocalRing.depth_maximalIdeal_of_ringKrullDim_eq_two`
- `MvPowerSeries.isLocalRing_nodalQuotient_rat`,
  `MvPowerSeries.not_isLocalRing_quotient_span_one_rat`,
  `MvPowerSeries.isCohenMacaulay_nodalQuotient_rat`,
  `MvPowerSeries.ringKrullDim_nodalQuotient_rat`,
  `MvPowerSeries.nontrivial_branchQuotient_nodal_rat`,
  `MvPowerSeries.depth_branchQuotient_nodal_rat`,
  `MvPowerSeries.isCohenMacaulay_branchQuotient_nodal_rat`,
  `MvPowerSeries.depth_maximalIdeal_fin_two_rat`,
  `PowerSeries.ringKrullDim_iterated_rat`,
  `PowerSeries.isLocalRing_nodalQuotient_rat`,
  `PowerSeries.not_isLocalRing_quotient_span_one_iterated_rat`,
  `PowerSeries.isCohenMacaulay_nodalQuotient_rat`,
  `PowerSeries.ringKrullDim_nodalQuotient_rat`,
  `PowerSeries.nontrivial_branchQuotient_nodal_rat`,
  `PowerSeries.depth_branchQuotient_nodal_rat`,
  `PowerSeries.isCohenMacaulay_branchQuotient_nodal_rat`,
  `PowerSeries.depth_maximalIdeal_iterated_rat`
-/

public section

open CategoryTheory IsLocalRing Pointwise

/-! ### 1. Localness and Cohen–Macaulayness of local hypersurface rings -/

section LocalHypersurfaceCohenMacaulay

/-- Over a commutative local ring $S$, the principal quotient $S / (f)$ is a local ring if and only
if $f$ is not a unit in $S$. -/
theorem IsLocalRing.isLocalRing_quotient_span_singleton_iff {S : Type*} [CommRing S]
    [IsLocalRing S] (f : S) :
    IsLocalRing (S ⧸ Ideal.span {f}) ↔ ¬ IsUnit f := by
  refine ⟨fun _ hf ↦ ?_, fun hf ↦ ?_⟩
  · have htop : Ideal.span {f} = ⊤ := Ideal.span_singleton_eq_top.mpr hf
    have : Subsingleton (S ⧸ Ideal.span {f}) := Ideal.Quotient.subsingleton_iff.mpr htop
    exact false_of_nontrivial_of_subsingleton (S ⧸ Ideal.span {f})
  · have hne : Ideal.span {f} ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hf
    have : Nontrivial (S ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hne
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {f}))
      Ideal.Quotient.mk_surjective

/-- Over a regular local ring $S$ and $f \in S$ such that $S / (f)$ is local, the local hypersurface
ring $S / (f)$ is Cohen–Macaulay as a module over itself. -/
theorem IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton {S : Type*}
    [CommRing S] [IsRegularLocalRing S] (f : S) [IsLocalRing (S ⧸ Ideal.span {f})] :
    Module.IsCohenMacaulay (S ⧸ Ideal.span {f}) (S ⧸ Ideal.span {f}) := by
  have hf : ¬ IsUnit f :=
    (IsLocalRing.isLocalRing_quotient_span_singleton_iff f).mp inferInstance
  have hcmS : Module.IsCohenMacaulay S S := TauCeti.IsRegularLocalRing.isCohenMacaulay
  by_cases hf0 : f = 0
  · subst hf0
    let e0 : S ≃+* (S ⧸ Ideal.span {(0 : S)}) :=
      ((Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.mpr rfl)).trans
        (RingEquiv.quotientBot S)).symm
    exact e0.isCohenMacaulay_self_iff.mp hcmS
  · have hreg : IsSMulRegular S f := IsSMulRegular.of_ne_zero hf0
    have hf_max : f ∈ maximalIdeal S := (mem_maximalIdeal f).mpr (mem_nonunits_iff.mpr hf)
    have hquot : Module.IsCohenMacaulay S (QuotSMulTop f S) :=
      (Module.isCohenMacaulay_quotSMulTop_iff hreg hf_max).mpr hcmS
    have hspan : f • (⊤ : Submodule S S) = Ideal.span {f} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    have hmodS : Module.IsCohenMacaulay S (S ⧸ Ideal.span {f}) :=
      (Submodule.quotEquivOfEq _ _ hspan).isCohenMacaulay_iff.mp hquot
    exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
      Ideal.Quotient.mk_surjective).mp hmodS

/-- Over a regular local ring $S$ and $f \in S$ such that $S / (f)$ is local, the local hypersurface
ring $S / (f)$ is a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay`). -/
theorem IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton {S : Type*}
    [CommRing S] [IsRegularLocalRing S] (f : S) [IsLocalRing (S ⧸ Ideal.span {f})] :
    TauCeti.Ring.IsCohenMacaulay (S ⧸ Ideal.span {f}) :=
  TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
    (IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton f)

/-- Any commutative local ring $R$ receiving a surjective ring homomorphism $\varphi : S \to+* R$
with principal kernel $\ker(\varphi) = (f)$ from a regular local ring $S$ is Cohen–Macaulay as a
module over itself. -/
theorem IsRegularLocalRing.isCohenMacaulay_self_of_surjective_ker_span_singleton {S R : Type*}
    [CommRing S] [IsRegularLocalRing S] [CommRing R] [IsLocalRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {f : S} (hker : RingHom.ker φ = Ideal.span {f}) :
    Module.IsCohenMacaulay R R := by
  let e : (S ⧸ Ideal.span {f}) ≃+* R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have : IsLocalRing (S ⧸ Ideal.span {f}) := e.symm.isLocalRing
  exact e.isCohenMacaulay_self_iff.mp
    (IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton f)

/-- Any commutative local ring $R$ receiving a surjective ring homomorphism $\varphi : S \to+* R$
with principal kernel $\ker(\varphi) = (f)$ from a regular local ring $S$ is a Cohen–Macaulay ring
(`TauCeti.Ring.IsCohenMacaulay`). -/
theorem IsRegularLocalRing.isCohenMacaulay_of_surjective_ker_span_singleton {S R : Type*}
    [CommRing S] [IsRegularLocalRing S] [CommRing R] [IsLocalRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {f : S} (hker : RingHom.ker φ = Ideal.span {f}) :
    TauCeti.Ring.IsCohenMacaulay R := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R φ hφ
  exact TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr
    (IsRegularLocalRing.isCohenMacaulay_self_of_surjective_ker_span_singleton hφ hker)

end LocalHypersurfaceCohenMacaulay

/-! ### 2. Minimal-prime quotients over local hypersurface rings -/

section LocalHypersurfaceMinimalPrimes

namespace IsRegularLocalRing

/-- Over a local hypersurface ring $R_0 = S / (f)$ with $S$ regular local, for every minimal prime
ideal $\mathfrak{p} \in \mathrm{Min}(R_0)$, the depth of $R_0 / \mathfrak{p}$ over $R_0$ equals the
Krull dimension of $R_0$. -/
theorem depth_quotient_minimalPrime_quotient_span_singleton {S : Type*}
    [CommRing S] [IsRegularLocalRing S] (f : S) [IsLocalRing (S ⧸ Ideal.span {f})]
    {p : Ideal (S ⧸ Ideal.span {f})} (hp : p ∈ minimalPrimes (S ⧸ Ideal.span {f})) :
    (IsLocalRing.depth
      (ModuleCat.of (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⧸ p)) : WithBot ℕ∞) =
      ringKrullDim (S ⧸ Ideal.span {f}) := by
  let R₀ := S ⧸ Ideal.span {f}
  let π : S →+* R₀ := Ideal.Quotient.mk (Ideal.span {f})
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hufd : UniqueFactorizationMonoid S := IsRegularLocalRing.uniqueFactorizationMonoid S
  have hp_prime : p.IsPrime := hp.1.1
  by_cases hf0 : f = 0
  · subst hf0
    let e0 : S ≃+* R₀ :=
      ((Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.mpr rfl)).trans
        (RingEquiv.quotientBot S)).symm
    have : IsDomain R₀ := e0.symm.toMulEquiv.isDomain S
    have hp0 : p = ⊥ := le_antisymm (hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
    let eqvR : (R₀ ⧸ p) ≃ₗ[R₀] R₀ :=
      (Submodule.quotEquivOfEq p ⊥ hp0).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
    rw [IsLocalRing.depth_eq_of_linearEquiv eqvR,
      (IsRegularLocalRing.isCohenMacaulay_self_quotient_span_singleton (0 : S)).depth_eq,
      Module.supportDim_self_eq_ringKrullDim]
  · let P : Ideal S := p.comap π
    have hP_prime : P.IsPrime := hp_prime.comap π
    have hfP : f ∈ P := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      exact p.zero_mem
    obtain ⟨factors, hfactors_prime, ⟨u, hu⟩⟩ :=
      @UniqueFactorizationMonoid.exists_prime_factors S _ hufd f hf0
    have hprod_mem : factors.prod ∈ P := by
      have hfu : factors.prod = f * ↑u⁻¹ := by
        calc factors.prod = factors.prod * (u * ↑u⁻¹) := by simp
          _ = (factors.prod * u) * ↑u⁻¹ := (mul_assoc _ _ _).symm
          _ = f * ↑u⁻¹ := by rw [hu]
      rw [hfu]
      exact P.mul_mem_right _ hfP
    obtain ⟨q, hq_mem, hqP⟩ := (hP_prime.multiset_prod_mem_iff_exists_mem factors).mp hprod_mem
    have hq_prime : Prime q := hfactors_prime q hq_mem
    have hqf : q ∣ f := (Multiset.dvd_prod hq_mem).trans ⟨u, hu.symm⟩
    have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
    have hle_fq : Ideal.span {f} ≤ Ideal.span {q} :=
      (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hqf)
    let Q : Ideal R₀ := (Ideal.span {q}).map π
    have hQ_prime : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle_fq
    have hQ_le_p : Q ≤ p :=
      Ideal.map_le_iff_le_comap.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hqP)
    have hp_le_Q : p ≤ Q := hp.2 ⟨hQ_prime, bot_le⟩ hQ_le_p
    have hP_eq : P = Ideal.span {q} := by
      calc P = Q.comap π := congrArg (Ideal.comap π) (le_antisymm hp_le_Q hQ_le_p)
        _ = Ideal.span {q} ⊔ Ideal.span {f} := by
            rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        _ = Ideal.span {q} := sup_eq_left.mpr hle_fq
    have hf_max : f ∈ maximalIdeal S := le_maximalIdeal hP_prime.ne_top hfP
    have hq_max : q ∈ maximalIdeal S := le_maximalIdeal hP_prime.ne_top hqP
    have hreg_f : IsSMulRegular S f := IsSMulRegular.of_ne_zero hf0
    have hreg_q : IsSMulRegular S q := IsSMulRegular.of_ne_zero hq_prime.ne_zero
    let φS : S →ₗ[S] (R₀ ⧸ p) := ((p.mkQ).restrictScalars S).comp (Ideal.span {f}).mkQ
    have hφS_surj : Function.Surjective φS := (Submodule.mkQ_surjective p).comp hπ
    have hφS_ker : LinearMap.ker φS = q • (⊤ : Submodule S S) := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, ← hP_eq]
      ext s
      exact Submodule.Quotient.mk_eq_zero p
    have hdepth_surj :
        IsLocalRing.depth (ModuleCat.of S (R₀ ⧸ p)) =
          IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p)) :=
      IsLocalRing.depth_eq_depth_of_surjective Ideal.Quotient.mk_surjective
    have hdepth_S :
        IsLocalRing.depth (ModuleCat.of S S) =
          IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p)) + 1 := by
      rw [← hdepth_surj]
      exact IsLocalRing.depth_eq_add_one_of_surjective hq_max hreg_q φS hφS_surj hφS_ker
    have hAdd :
        (IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p)) : WithBot ℕ∞) + 1 =
          ringKrullDim R₀ + 1 := by
      calc (IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p)) : WithBot ℕ∞) + 1
        _ = ((IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p)) + 1 : ℕ∞) : WithBot ℕ∞) := by
              rw [WithBot.coe_add, WithBot.coe_one]
        _ = (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) := by rw [← hdepth_S]
        _ = ringKrullDim S := TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim
        _ = ringKrullDim R₀ + 1 :=
              (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg_f hf_max).symm
    exact ENat.WithBot.add_one_cancel.mp hAdd

/-- Over a local hypersurface ring $R_0 = S / (f)$ with $S$ regular local, for every minimal prime
ideal $\mathfrak{p} \in \mathrm{Min}(R_0)$, the support dimension of $R_0 / \mathfrak{p}$ over $R_0$
equals the Krull dimension of $R_0$. -/
theorem supportDim_quotient_minimalPrime_quotient_span_singleton {S : Type*}
    [CommRing S] [IsRegularLocalRing S] (f : S) [IsLocalRing (S ⧸ Ideal.span {f})]
    {p : Ideal (S ⧸ Ideal.span {f})} (hp : p ∈ minimalPrimes (S ⧸ Ideal.span {f})) :
    Module.supportDim (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⧸ p) =
      ringKrullDim (S ⧸ Ideal.span {f}) := by
  have : Nontrivial ((S ⧸ Ideal.span {f}) ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.1.ne_top
  refine le_antisymm (Module.supportDim_le_ringKrullDim _ _) ?_
  rw [← IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton f hp]
  exact IsLocalRing.depth_le_supportDim

/-- Over a local hypersurface ring $R_0 = S / (f)$ with $S$ regular local, for every minimal prime
ideal $\mathfrak{p} \in \mathrm{Min}(R_0)$, the cyclic quotient $R_0 / \mathfrak{p}$ is a
Cohen–Macaulay $R_0$-module (of maximal depth $\dim R_0$). -/
theorem isCohenMacaulay_quotient_minimalPrime_quotient_span_singleton {S : Type*}
    [CommRing S] [IsRegularLocalRing S] (f : S) [IsLocalRing (S ⧸ Ideal.span {f})]
    {p : Ideal (S ⧸ Ideal.span {f})} (hp : p ∈ minimalPrimes (S ⧸ Ideal.span {f})) :
    Module.IsCohenMacaulay (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⧸ p) := by
  have : Nontrivial ((S ⧸ Ideal.span {f}) ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.1.ne_top
  rw [Module.isCohenMacaulay_iff_depth_eq,
    IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton f hp,
    IsRegularLocalRing.supportDim_quotient_minimalPrime_quotient_span_singleton f hp]

/-- Over any commutative local ring $R$ receiving a surjective ring homomorphism
$\varphi : S \to+* R$ with principal kernel $\ker(\varphi) = (f)$ from a regular local ring $S$, for
every minimal prime ideal $\mathfrak{p} \in \mathrm{Min}(R)$, the depth of $R / \mathfrak{p}$ over
$R$ equals the Krull dimension of $R$. -/
theorem depth_quotient_minimalPrime_of_surjective_ker_span_singleton {S R : Type*}
    [CommRing S] [IsRegularLocalRing S] [CommRing R] [IsLocalRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {f : S} (hker : RingHom.ker φ = Ideal.span {f})
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    (IsLocalRing.depth (ModuleCat.of R (R ⧸ p)) : WithBot ℕ∞) = ringKrullDim R := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R φ hφ
  let R₀ := S ⧸ Ideal.span {f}
  let e : R₀ ≃+* R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have : IsLocalRing R₀ := e.symm.isLocalRing
  have hp_prime : p.IsPrime := hp.1.1
  let p₀ : Ideal R₀ := p.comap e.toRingHom
  have hp₀_prime : p₀.IsPrime := hp_prime.comap _
  have hp₀ : p₀ ∈ minimalPrimes R₀ := by
    refine ⟨⟨hp₀_prime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
    have hmap_prime : (q.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
    have hle : q.map e.toRingHom ≤ p := Ideal.map_le_iff_le_comap.mpr hqp
    have hge : p ≤ q.map e.toRingHom := hp.2 ⟨hmap_prime, bot_le⟩ hle
    intro x hx
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp (hge hx)
    exact e.injective hyx ▸ hy
  let eQuot : (R₀ ⧸ p₀) ≃+* (R ⧸ p) :=
    Ideal.quotientEquiv p₀ p e (Ideal.map_comap_of_surjective e.toRingHom e.surjective p).symm
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp_prime.ne_top
  have : Nontrivial (R₀ ⧸ p₀) := Ideal.Quotient.nontrivial_iff.mpr hp₀_prime.ne_top
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : IsLocalRing (R₀ ⧸ p₀) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p₀) Ideal.Quotient.mk_surjective
  have hdepth_eq :
      IsLocalRing.depth (ModuleCat.of R (R ⧸ p)) =
        IsLocalRing.depth (ModuleCat.of R₀ (R₀ ⧸ p₀)) := by
    rw [IsLocalRing.depth_eq_depth_of_surjective (R := R) (T := R ⧸ p)
      Ideal.Quotient.mk_surjective,
      IsLocalRing.depth_eq_depth_of_surjective (R := R₀) (T := R₀ ⧸ p₀)
        Ideal.Quotient.mk_surjective,
      eQuot.depth_self_eq]
  rw [hdepth_eq, IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton f hp₀,
    ringKrullDim_eq_of_ringEquiv e]

/-- Over any commutative local ring $R$ receiving a surjective ring homomorphism
$\varphi : S \to+* R$ with principal kernel $\ker(\varphi) = (f)$ from a regular local ring $S$, for
every minimal prime ideal $\mathfrak{p} \in \mathrm{Min}(R)$, the support dimension of
$R / \mathfrak{p}$ over $R$ equals the Krull dimension of $R$. -/
theorem supportDim_quotient_minimalPrime_of_surjective_ker_span_singleton {S R : Type*}
    [CommRing S] [IsRegularLocalRing S] [CommRing R] [IsLocalRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {f : S} (hker : RingHom.ker φ = Ideal.span {f})
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    Module.supportDim R (R ⧸ p) = ringKrullDim R := by
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R φ hφ
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.1.ne_top
  refine le_antisymm (Module.supportDim_le_ringKrullDim _ _) ?_
  rw [← IsRegularLocalRing.depth_quotient_minimalPrime_of_surjective_ker_span_singleton hφ hker hp]
  exact IsLocalRing.depth_le_supportDim

/-- Over any commutative local ring $R$ receiving a surjective ring homomorphism
$\varphi : S \to+* R$ with principal kernel $\ker(\varphi) = (f)$ from a regular local ring $S$, for
every minimal prime ideal $\mathfrak{p} \in \mathrm{Min}(R)$, the cyclic quotient $R / \mathfrak{p}$
is a Cohen–Macaulay $R$-module (of maximal depth $\dim R$). -/
theorem isCohenMacaulay_quotient_minimalPrime_of_surjective_ker_span_singleton {S R : Type*}
    [CommRing S] [IsRegularLocalRing S] [CommRing R] [IsLocalRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {f : S} (hker : RingHom.ker φ = Ideal.span {f})
    {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    Module.IsCohenMacaulay R (R ⧸ p) := by
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.1.1.ne_top
  rw [Module.isCohenMacaulay_iff_depth_eq,
    IsRegularLocalRing.depth_quotient_minimalPrime_of_surjective_ker_span_singleton hφ hker hp,
    IsRegularLocalRing.supportDim_quotient_minimalPrime_of_surjective_ker_span_singleton hφ hker hp]

end IsRegularLocalRing

end LocalHypersurfaceMinimalPrimes

/-! ### 3. Exact depth of the maximal ideal in positive-depth local rings -/

section MaximalIdealDepth

/-- Over any commutative local ring $Q$ of positive depth ($1 \le \mathrm{depth}_Q(Q)$, with no
Noetherian assumption), the maximal ideal $\mathfrak{m}_Q$ has depth $1$. -/
theorem IsLocalRing.depth_maximalIdeal_of_one_le_depth {Q : Type*} [CommRing Q] [IsLocalRing Q]
    (hdepth : 1 ≤ IsLocalRing.depth (ModuleCat.of Q Q)) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 := by
  have hnt_res : Nontrivial (Q ⧸ maximalIdeal Q →ₗ[Q] Q ⧸ maximalIdeal Q) :=
    ⟨⟨LinearMap.id, 0, fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)⟩⟩
  have hdepth_res : IsLocalRing.depth (ModuleCat.of Q (Q ⧸ maximalIdeal Q)) = 0 :=
    IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap.mpr hnt_res
  have hexact : Function.Exact (maximalIdeal Q).subtype (maximalIdeal Q).mkQ :=
    LinearMap.exact_subtype_mkQ (maximalIdeal Q)
  have hge1 : 1 ≤ IsLocalRing.depth (ModuleCat.of Q (maximalIdeal Q)) := by
    have hlow := IsLocalRing.depth_min_snd_trd_add_one_le_fst_of_exact
      (maximalIdeal Q).subtype (maximalIdeal Q).mkQ hexact
      (maximalIdeal Q).subtype_injective (Submodule.mkQ_surjective (maximalIdeal Q))
    rw [hdepth_res, zero_add, inf_eq_right.mpr hdepth] at hlow
    exact hlow
  refine le_antisymm ?_ hge1
  by_contra hnot_le
  have h1_sub : 1 ≤ IsLocalRing.depth (ModuleCat.of Q (maximalIdeal Q)) - 1 := by
    cases hd : IsLocalRing.depth (ModuleCat.of Q (maximalIdeal Q)) with
    | top => exact le_top
    | coe k =>
      rw [hd] at hnot_le
      have hk : ¬ k ≤ 1 := by exact_mod_cast hnot_le
      have hk1 : 1 ≤ k - 1 := by omega
      exact_mod_cast hk1
  have hupp := IsLocalRing.depth_min_snd_fst_sub_one_le_trd_of_exact
    (maximalIdeal Q).subtype (maximalIdeal Q).mkQ hexact
    (maximalIdeal Q).subtype_injective (Submodule.mkQ_surjective (maximalIdeal Q))
  rw [hdepth_res] at hupp
  exact absurd ((le_inf hdepth h1_sub).trans hupp) (by decide)

/-- Over a commutative local ring $Q$ that is Cohen–Macaulay over itself and has Krull dimension at
least $1$, the maximal ideal $\mathfrak{m}_Q$ has depth $1$. -/
theorem Module.IsCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim {Q : Type*}
    [CommRing Q] [IsLocalRing Q] (hcm : Module.IsCohenMacaulay Q Q)
    (hdim : 1 ≤ ringKrullDim Q) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 := by
  apply IsLocalRing.depth_maximalIdeal_of_one_le_depth
  have hsupp : (IsLocalRing.depth (ModuleCat.of Q Q) : WithBot ℕ∞) = ringKrullDim Q := by
    rw [hcm.depth_eq, Module.supportDim_self_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mp (by rw [WithBot.coe_one]; exact hdim.trans_eq hsupp.symm)

/-- Over a Cohen–Macaulay local ring $Q$ (`TauCeti.Ring.IsCohenMacaulay Q`) of Krull dimension at
least $1$, the maximal ideal $\mathfrak{m}_Q$ has depth $1$. -/
theorem TauCeti.Ring.IsCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim {Q : Type*}
    [CommRing Q] [IsLocalRing Q] [TauCeti.Ring.IsCohenMacaulay Q]
    (hdim : 1 ≤ ringKrullDim Q) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance)
    |>.depth_maximalIdeal_of_one_le_ringKrullDim hdim

/-- Over a $2$-dimensional Cohen–Macaulay local ring $Q$ (`TauCeti.Ring.IsCohenMacaulay Q`), the
maximal ideal $\mathfrak{m}_Q$ has depth $1$. -/
theorem TauCeti.Ring.IsCohenMacaulay.depth_maximalIdeal_of_ringKrullDim_eq_two {Q : Type*}
    [CommRing Q] [IsLocalRing Q] [TauCeti.Ring.IsCohenMacaulay Q]
    (hdim : ringKrullDim Q = 2) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 :=
  TauCeti.Ring.IsCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim
    (hdim ▸ (by decide : (1 : WithBot ℕ∞) ≤ 2))

/-- Over a regular local ring $Q$ of Krull dimension at least $1$, the maximal ideal
$\mathfrak{m}_Q$ has depth $1$. -/
theorem IsRegularLocalRing.depth_maximalIdeal_of_one_le_ringKrullDim {Q : Type*}
    [CommRing Q] [IsRegularLocalRing Q] (hdim : 1 ≤ ringKrullDim Q) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 :=
  TauCeti.IsRegularLocalRing.isCohenMacaulay.depth_maximalIdeal_of_one_le_ringKrullDim hdim

/-- Over a $2$-dimensional regular local ring $Q$, the maximal ideal $\mathfrak{m}_Q$ has depth
$1$. -/
theorem IsRegularLocalRing.depth_maximalIdeal_of_ringKrullDim_eq_two {Q : Type*}
    [CommRing Q] [IsRegularLocalRing Q] (hdim : ringKrullDim Q = 2) :
    IsLocalRing.depth (ModuleCat.of Q (IsLocalRing.maximalIdeal Q)) = 1 :=
  IsRegularLocalRing.depth_maximalIdeal_of_one_le_ringKrullDim
    (hdim ▸ (by decide : (1 : WithBot ℕ∞) ≤ 2))

end MaximalIdealDepth

/-! ### 4. Nodal formal power series hypersurface witnesses -/

section HypersurfaceWitnesses

private lemma mem_minimalPrimes_map_span_of_mul_eq {S : Type*} [CommRing S] {f x y : S}
    (hf : x * y = f) (hx : (Ideal.span {x}).IsPrime) (hy : y ∉ Ideal.span {x}) :
    (Ideal.span {x}).map (Ideal.Quotient.mk (Ideal.span {f})) ∈
      minimalPrimes (S ⧸ Ideal.span {f}) := by
  let I : Ideal S := Ideal.span {f}
  let π : S →+* S ⧸ I := Ideal.Quotient.mk I
  have hle : I ≤ Ideal.span {x} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨y, hf.symm⟩)
  have hp_prime : ((Ideal.span {x}).map π).IsPrime :=
    Ideal.isPrime_map_quotientMk_of_isPrime hle
  refine ⟨⟨hp_prime, bot_le⟩, fun q ⟨hq, _⟩ hqp ↦ ?_⟩
  have hcomap_prime : (q.comap π).IsPrime := hq.comap π
  have hxy_mem : x * y ∈ q.comap π := by
    rw [hf, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact q.zero_mem
  have hcomap_le : q.comap π ≤ Ideal.span {x} := by
    intro s hs
    have hmem_comap : s ∈ ((Ideal.span {x}).map π).comap π := hqp hs
    rwa [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hle] at hmem_comap
  rcases hcomap_prime.mem_or_mem hxy_mem with hx_mem | hy_mem
  · exact Ideal.map_le_iff_le_comap.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hx_mem)
  · exact absurd (hcomap_le hy_mem) hy

namespace MvPowerSeries

/-- Positive witness: the nodal bivariate formal power series quotient
$\mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$ is a local ring. -/
instance isLocalRing_nodalQuotient_rat :
    IsLocalRing
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) := by
  refine (IsLocalRing.isLocalRing_quotient_span_singleton_iff _).mpr fun hu ↦ ?_
  have hmem :
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ∈
        maximalIdeal (MvPowerSeries (Fin 2) ℚ) :=
    Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal ℚ (1 : Fin 2))
  exact notMem_maximalIdeal.mpr hu hmem

end MvPowerSeries

/-- Negative witness: the principal quotient $\mathbb{Q}\llbracket X_0, X_1 \rrbracket / (1)$ is
not a local ring. -/
theorem MvPowerSeries.not_isLocalRing_quotient_span_one_rat :
    ¬ IsLocalRing
      (MvPowerSeries (Fin 2) ℚ ⧸ Ideal.span {(1 : MvPowerSeries (Fin 2) ℚ)}) := by
  rw [IsLocalRing.isLocalRing_quotient_span_singleton_iff]
  exact not_not.mpr isUnit_one

/-- Positive witness: the nodal bivariate formal power series hypersurface ring
$\mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$ is a Cohen–Macaulay ring. -/
theorem MvPowerSeries.isCohenMacaulay_nodalQuotient_rat :
    TauCeti.Ring.IsCohenMacaulay
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) :=
  IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton _

/-- The nodal bivariate formal power series hypersurface ring
$\mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$ has Krull dimension $1$. -/
theorem MvPowerSeries.ringKrullDim_nodalQuotient_rat :
    ringKrullDim
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) = 1 := by
  have hdim : ringKrullDim (MvPowerSeries (Fin 2) ℚ) = 2 :=
    (MvPowerSeries.ringKrullDim_rat 2).trans Nat.cast_ofNat
  have hmem :
      (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ∈
        maximalIdeal (MvPowerSeries (Fin 2) ℚ) :=
    Ideal.mul_mem_left _ _ (MvPowerSeries.X_mem_maximalIdeal ℚ (1 : Fin 2))
  have hne : (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) ≠ 0 :=
    mul_ne_zero (MvPowerSeries.prime_X ℚ (0 : Fin 2)).ne_zero
      (MvPowerSeries.prime_X ℚ (1 : Fin 2)).ne_zero
  exact TauCeti.ringKrullDim_quotient_span_singleton_eq_one hdim
    (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
    (fun _ hp hf ↦ hne (Ideal.mem_bot.mp (hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le hf)))

private lemma MvPowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat :
    (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)}).map
      (Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)})) ∈
      minimalPrimes
        (MvPowerSeries (Fin 2) ℚ ⧸
          Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) :=
  mem_minimalPrimes_map_span_of_mul_eq rfl (MvPowerSeries.isPrime_span_X ℚ (0 : Fin 2))
    (MvPowerSeries.X_notMem_span_X_of_ne (by decide : (1 : Fin 2) ≠ 0))

/-- The coordinate branch quotient $R / (\bar{X}_0)$ of the nodal hypersurface ring
$R = \mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$ is nontrivial. -/
theorem MvPowerSeries.nontrivial_branchQuotient_nodal_rat :
    Nontrivial
      ((MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) ⧸
        (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)}).map
          (Ideal.Quotient.mk _)) :=
  Ideal.Quotient.nontrivial_iff.mpr
    MvPowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat.1.1.ne_top

/-- Positive witness: in the nodal bivariate formal power series hypersurface ring
$R = \mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$, the minimal-prime branch quotient
$R / (\bar{X}_0)$ has depth equal to $\dim R$. -/
theorem MvPowerSeries.depth_branchQuotient_nodal_rat :
    (IsLocalRing.depth
      (ModuleCat.of
        (MvPowerSeries (Fin 2) ℚ ⧸
          Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)})
        ((MvPowerSeries (Fin 2) ℚ ⧸
          Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) ⧸
          (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)}).map
            (Ideal.Quotient.mk _))) : WithBot ℕ∞) =
      ringKrullDim
        (MvPowerSeries (Fin 2) ℚ ⧸
          Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) :=
  IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton _
    MvPowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat

/-- Positive witness: in the nodal bivariate formal power series hypersurface ring
$R = \mathbb{Q}\llbracket X_0, X_1 \rrbracket / (X_0 X_1)$, the minimal-prime branch quotient
$R / (\bar{X}_0)$ is a Cohen–Macaulay $R$-module. -/
theorem MvPowerSeries.isCohenMacaulay_branchQuotient_nodal_rat :
    Module.IsCohenMacaulay
      (MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)})
      ((MvPowerSeries (Fin 2) ℚ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}) ⧸
        (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)}).map
          (Ideal.Quotient.mk _)) :=
  IsRegularLocalRing.isCohenMacaulay_quotient_minimalPrime_quotient_span_singleton _
    MvPowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat

/-- Positive witness: the maximal ideal of the $2$-dimensional regular local ring
$\mathbb{Q}\llbracket X_0, X_1 \rrbracket$ has depth $1$. -/
theorem MvPowerSeries.depth_maximalIdeal_fin_two_rat :
    IsLocalRing.depth
      (ModuleCat.of (MvPowerSeries (Fin 2) ℚ)
        (IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) ℚ))) = 1 :=
  IsRegularLocalRing.depth_maximalIdeal_of_ringKrullDim_eq_two
    ((MvPowerSeries.ringKrullDim_rat 2).trans Nat.cast_ofNat)

/-- The iterated rational bivariate formal power series ring
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket$ has Krull dimension $2$. -/
theorem PowerSeries.ringKrullDim_iterated_rat :
    ringKrullDim (PowerSeries (PowerSeries ℚ)) = 2 := by
  rw [PowerSeries.ringKrullDim_of_isNoetherianRing,
    PowerSeries.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, one_add_one_eq_two]

namespace PowerSeries

/-- Positive witness: the nodal bivariate formal power series quotient
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$ is a local ring. -/
instance isLocalRing_nodalQuotient_rat :
    IsLocalRing
      (PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))}) := by
  refine (IsLocalRing.isLocalRing_quotient_span_singleton_iff _).mpr fun hu ↦ ?_
  have hmem :
      (PowerSeries.C PowerSeries.X * PowerSeries.X : PowerSeries (PowerSeries ℚ)) ∈
        maximalIdeal (PowerSeries (PowerSeries ℚ)) :=
    Ideal.mul_mem_left _ _ TauCeti.PowerSeries.X_mem_maximalIdeal
  exact notMem_maximalIdeal.mpr hu hmem

end PowerSeries

/-- Negative witness: the principal quotient
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (1)$ is not a local ring. -/
theorem PowerSeries.not_isLocalRing_quotient_span_one_iterated_rat :
    ¬ IsLocalRing
      (PowerSeries (PowerSeries ℚ) ⧸ Ideal.span {(1 : PowerSeries (PowerSeries ℚ))}) := by
  rw [IsLocalRing.isLocalRing_quotient_span_singleton_iff]
  exact not_not.mpr isUnit_one

/-- Positive witness: the nodal bivariate formal power series hypersurface ring
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$ is a Cohen–Macaulay ring. -/
theorem PowerSeries.isCohenMacaulay_nodalQuotient_rat :
    TauCeti.Ring.IsCohenMacaulay
      (PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))}) :=
  IsRegularLocalRing.isCohenMacaulay_quotient_span_singleton _

/-- The nodal bivariate formal power series hypersurface ring
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$ has Krull dimension $1$. -/
theorem PowerSeries.ringKrullDim_nodalQuotient_rat :
    ringKrullDim
      (PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))}) = 1 := by
  have hmem :
      (PowerSeries.C PowerSeries.X * PowerSeries.X : PowerSeries (PowerSeries ℚ)) ∈
        maximalIdeal (PowerSeries (PowerSeries ℚ)) :=
    Ideal.mul_mem_left _ _ TauCeti.PowerSeries.X_mem_maximalIdeal
  have hne :
      (PowerSeries.C PowerSeries.X * PowerSeries.X : PowerSeries (PowerSeries ℚ)) ≠ 0 :=
    mul_ne_zero
      (fun hC ↦ PowerSeries.X_ne_zero (R := ℚ)
        (by simpa using congrArg PowerSeries.constantCoeff hC))
      PowerSeries.X_ne_zero
  exact TauCeti.ringKrullDim_quotient_span_singleton_eq_one PowerSeries.ringKrullDim_iterated_rat
    (by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal])
    (fun _ hp hf ↦ hne (Ideal.mem_bot.mp (hp.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le hf)))

private lemma PowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat :
    (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))}).map
      (Ideal.Quotient.mk
        (Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))})) ∈
      minimalPrimes
        (PowerSeries (PowerSeries ℚ) ⧸
          Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
            PowerSeries (PowerSeries ℚ))}) := by
  have hprimeX : (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))}).IsPrime := by
    rw [← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact Ideal.isPrime_bot.comap _
  have hCX_notMem :
      (PowerSeries.C PowerSeries.X : PowerSeries (PowerSeries ℚ)) ∉
        Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))} := by
    rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker, PowerSeries.constantCoeff_C]
    exact PowerSeries.X_ne_zero
  exact mem_minimalPrimes_map_span_of_mul_eq (mul_comm _ _) hprimeX hCX_notMem

/-- The coordinate branch quotient $R' / (\bar{Y})$ of the nodal hypersurface ring
$R' = \mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$ is nontrivial. -/
theorem PowerSeries.nontrivial_branchQuotient_nodal_rat :
    Nontrivial
      ((PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))}) ⧸
        (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))}).map
          (Ideal.Quotient.mk _)) :=
  Ideal.Quotient.nontrivial_iff.mpr PowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat.1.1.ne_top

/-- Positive witness: in the nodal bivariate formal power series hypersurface ring
$R' = \mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$, the minimal-prime branch
quotient $R' / (\bar{Y})$ has depth equal to $\dim R'$. -/
theorem PowerSeries.depth_branchQuotient_nodal_rat :
    (IsLocalRing.depth
      (ModuleCat.of
        (PowerSeries (PowerSeries ℚ) ⧸
          Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
            PowerSeries (PowerSeries ℚ))})
        ((PowerSeries (PowerSeries ℚ) ⧸
          Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
            PowerSeries (PowerSeries ℚ))}) ⧸
          (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))}).map
            (Ideal.Quotient.mk _))) : WithBot ℕ∞) =
      ringKrullDim
        (PowerSeries (PowerSeries ℚ) ⧸
          Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
            PowerSeries (PowerSeries ℚ))}) :=
  IsRegularLocalRing.depth_quotient_minimalPrime_quotient_span_singleton _
    PowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat

/-- Positive witness: in the nodal bivariate formal power series hypersurface ring
$R' = \mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket / (X Y)$, the minimal-prime branch
quotient $R' / (\bar{Y})$ is a Cohen–Macaulay $R'$-module. -/
theorem PowerSeries.isCohenMacaulay_branchQuotient_nodal_rat :
    Module.IsCohenMacaulay
      (PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))})
      ((PowerSeries (PowerSeries ℚ) ⧸
        Ideal.span {(PowerSeries.C PowerSeries.X * PowerSeries.X :
          PowerSeries (PowerSeries ℚ))}) ⧸
        (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries ℚ))}).map
          (Ideal.Quotient.mk _)) :=
  IsRegularLocalRing.isCohenMacaulay_quotient_minimalPrime_quotient_span_singleton _
    PowerSeries.mem_minimalPrimes_branchIdeal_nodal_rat

/-- Positive witness: the maximal ideal of the $2$-dimensional regular local ring
$\mathbb{Q}\llbracket X \rrbracket\llbracket Y \rrbracket$ has depth $1$. -/
theorem PowerSeries.depth_maximalIdeal_iterated_rat :
    IsLocalRing.depth
      (ModuleCat.of (PowerSeries (PowerSeries ℚ))
        (IsLocalRing.maximalIdeal (PowerSeries (PowerSeries ℚ)))) = 1 :=
  IsRegularLocalRing.depth_maximalIdeal_of_ringKrullDim_eq_two PowerSeries.ringKrullDim_iterated_rat

end HypersurfaceWitnesses
