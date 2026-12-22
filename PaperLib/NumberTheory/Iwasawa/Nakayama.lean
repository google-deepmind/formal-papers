module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant

import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Nakayama Coinvariant Descent and Iwasawa's $\mu = 0$ Criterion

Let $\mathcal{O}$ be a commutative ring and $\Lambda = \mathcal{O}\llbracket X \rrbracket$ the
one-variable formal power-series algebra over $\mathcal{O}$. When $(\mathcal{O}, \mathfrak{m})$ is
local, $\Lambda$ is local with maximal ideal
$\mathfrak{m}_\Lambda = \{g \in \Lambda \mid g(0) \in \mathfrak{m}\}$, so any power series with
constant term in $\mathfrak{m}$ (in particular $X$ and $(1 + X)^k - 1$) lies in the Jacobson
radical of $\Lambda$ and permits Nakayama descent from coinvariant quotients $M / g M$ to finitely
generated $\Lambda$-modules $M$.

Over an arbitrary integral domain $\mathcal{O}$, localizing a finitely generated $\Lambda$-module
$M$ at the prime ideal $(X) = \ker(g \mapsto g(0))$ shows that if a single nonzero scalar
$c \in \mathcal{O} \setminus \{0\}$ carries $M$ into $g M$ for some $g \in \Lambda$ with
$g(0) = 0$, then $M$ is a torsion $\Lambda$-module. Consequently, $\mathcal{O}$-torsion of the
coinvariants $M / X M$ (or of $M / g M$ for any $g$ with $g(0) = 0$ admitting a Weierstrass
factorization over an adically complete domain $\mathcal{O}$, or finiteness of $M / g M$ in
characteristic $0$) forces $M$ to be $\Lambda$-torsion.

Over a complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$, finite residue
field $k = \mathcal{O} / (\varpi)$, and fraction field $K = \mathrm{Frac}(\mathcal{O})$, we prove
Iwasawa's four-way characterization of the vanishing $\mu_{\mathcal{O}}(M) = 0$ for finitely
generated $\Lambda$-modules $M$: finite generation over $\mathcal{O}$, finiteness of $M / \varpi M$,
being $\Lambda$-torsion with $\mu_{\mathcal{O}}(M) = 0$, and admitting a pseudo-isomorphism onto a
finite product of horizontal Weierstrass blocks $\prod_{j = 1}^b \Lambda / (F_j^{n_j})$. Under
these equivalent conditions, $\dim_K(K \otimes_{\mathcal{O}} M) = \lambda_{\mathcal{O}}(M)$. We
conclude with concrete nontrivial realizations over $\mathbb{Z}_p\llbracket X \rrbracket$
separating the $\mu = 0$ torsion, $\mu > 0$ torsion, and non-torsion regimes.

## Main declarations

- `Iwasawa.mem_maximalIdeal_of_constantCoeff_mem`,
  `Iwasawa.mem_maximalIdeal_of_constantCoeff_eq_zero`,
  `Iwasawa.one_add_X_pow_sub_one_mem_maximalIdeal`: membership in the maximal ideal of
  $\mathcal{O}\llbracket X \rrbracket$ from the constant coefficient.
- `Iwasawa.eq_top_of_sup_smul_top_eq_top`,
  `Iwasawa.subsingleton_of_subsingleton_quotSMulTop`,
  `Iwasawa.subsingleton_of_subsingleton_quotSMulTop_X`,
  `Iwasawa.subsingleton_of_subsingleton_quotSMulTop_one_add_X_pow_sub_one`,
  `Iwasawa.span_eq_top_of_span_quotSMulTop_X_eq_top`: Nakayama vanishing and coinvariant generator
  lifting for finitely generated $\mathcal{O}\llbracket X \rrbracket$-modules.
- `Iwasawa.isTorsion_of_constantCoeff_eq_zero_of_smul_le`,
  `Iwasawa.isTorsion_of_isTorsion_quotSMulTop_X`,
  `Iwasawa.module_finite_quotSMulTop_of_isWeierstrassFactorizationAt`,
  `Iwasawa.isTorsion_of_isTorsion_quotSMulTop`,
  `Iwasawa.isTorsion_of_finite_quotSMulTop`,
  `Iwasawa.isTorsion_of_finite_quotSMulTop_one_add_X_pow_sub_one`: localization criteria deducing
  $\mathcal{O}\llbracket X \rrbracket$-torsion from coinvariant torsion or finiteness.
- `Iwasawa.tfae_module_finite_and_muInvariant_eq_zero`,
  `Iwasawa.module_finite_iff_finite_quotSMulTop_C`,
  `Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero`,
  `Iwasawa.finite_quotSMulTop_C_iff_isTorsion_and_muInvariant_eq_zero`,
  `Iwasawa.isTorsion_and_muInvariant_eq_zero_iff_exists_isPseudoIsomorphism`: Iwasawa's four-way
  characterization of $\mu_{\mathcal{O}}(M) = 0$.
- `Iwasawa.finrank_tensorProduct_fractionRing_eq_lambdaInvariant`,
  `Iwasawa.finrank_fractionRing_of_module_finite`: the generic $K$-rank formula
  $\dim_K(K \otimes_{\mathcal{O}} M) = \lambda_{\mathcal{O}}(M)$.
- `Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness`,
  `Iwasawa.padicInt_quotient_C_p_mu_one_witness`,
  `Iwasawa.padicInt_powerSeries_non_torsion_witness`: concrete nontrivial witnesses over
  $\mathbb{Z}_p\llbracket X \rrbracket$.
-/

public section

open IsLocalRing PowerSeries
open scoped Pointwise Polynomial PowerSeries TensorProduct

namespace Iwasawa

/-! ### 1. Nakayama Coinvariant Descent and Generator Lifting -/

section Nakayama

variable {O M : Type*} [CommRing O] [IsLocalRing O]

/-- Over a local commutative ring $\mathcal{O}$ with maximal ideal $\mathfrak{m}$, any formal power
series $g \in \mathcal{O}\llbracket X \rrbracket$ whose constant coefficient lies in $\mathfrak{m}$
belongs to the maximal ideal of $\mathcal{O}\llbracket X \rrbracket$. -/
theorem mem_maximalIdeal_of_constantCoeff_mem {g : O⟦X⟧}
    (hg : g.constantCoeff ∈ maximalIdeal O) : g ∈ maximalIdeal O⟦X⟧ := by
  rwa [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap]

/-- Over a local commutative ring $\mathcal{O}$, any formal power series
$g \in \mathcal{O}\llbracket X \rrbracket$ with vanishing constant coefficient belongs to the
maximal ideal of $\mathcal{O}\llbracket X \rrbracket$. -/
theorem mem_maximalIdeal_of_constantCoeff_eq_zero {g : O⟦X⟧} (hg : g.constantCoeff = 0) :
    g ∈ maximalIdeal O⟦X⟧ :=
  mem_maximalIdeal_of_constantCoeff_mem (hg ▸ (maximalIdeal O).zero_mem)

/-- Over a local commutative ring $\mathcal{O}$, the shifted power $(1 + X)^k - 1$ lies in the
maximal ideal of $\mathcal{O}\llbracket X \rrbracket$ for every $k \in \mathbb{N}$ (in particular
for $\omega_{p, n}(X) = (1 + X)^{p^n} - 1$). -/
theorem one_add_X_pow_sub_one_mem_maximalIdeal (k : ℕ) :
    ((1 + X) ^ k - 1 : O⟦X⟧) ∈ maximalIdeal O⟦X⟧ := by
  apply mem_maximalIdeal_of_constantCoeff_eq_zero
  simp

variable [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]

/-- **Nakayama submodule descent for Iwasawa modules.** Let $(\mathcal{O}, \mathfrak{m})$ be a
local commutative ring and $M$ a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module. If
$g \in \mathcal{O}\llbracket X \rrbracket$ satisfies $g(0) \in \mathfrak{m}$ and
$N \le M$ is an $\mathcal{O}\llbracket X \rrbracket$-submodule with $N + g M = M$, then $N = M$. -/
theorem eq_top_of_sup_smul_top_eq_top {g : O⟦X⟧} (hg : g.constantCoeff ∈ maximalIdeal O)
    {N : Submodule O⟦X⟧ M} (hN : N ⊔ g • ⊤ = ⊤) : N = ⊤ := by
  rw [eq_top_iff]
  apply Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {g}) Module.Finite.fg_top
  · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
      Ideal.span_singleton_le_iff_mem]
    exact mem_maximalIdeal_of_constantCoeff_mem hg
  · rw [Submodule.ideal_span_singleton_smul, hN]

/-- **Nakayama coinvariant vanishing for Iwasawa modules.** Let $(\mathcal{O}, \mathfrak{m})$ be a
local commutative ring and $M$ a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module. If
$g \in \mathcal{O}\llbracket X \rrbracket$ satisfies $g(0) \in \mathfrak{m}$ and the coinvariant
quotient $M / g M$ is trivial, then $M$ is trivial. -/
theorem subsingleton_of_subsingleton_quotSMulTop {g : O⟦X⟧}
    (hg : g.constantCoeff ∈ maximalIdeal O) [Subsingleton (QuotSMulTop g M)] :
    Subsingleton M := by
  have hbot : (⊥ : Submodule O⟦X⟧ M) = ⊤ := by
    apply eq_top_of_sup_smul_top_eq_top hg
    rw [bot_sup_eq]
    exact Submodule.Quotient.subsingleton_iff.mp inferInstance
  exact subsingleton_of_forall_eq 0 fun m ↦ (Submodule.mem_bot O⟦X⟧).mp (hbot.symm ▸ trivial)

/-- Over a local commutative ring $\mathcal{O}$, if a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ has trivial $X$-coinvariants $M / X M$, then $M$ is
trivial. -/
theorem subsingleton_of_subsingleton_quotSMulTop_X [Subsingleton (QuotSMulTop (X : O⟦X⟧) M)] :
    Subsingleton M :=
  subsingleton_of_subsingleton_quotSMulTop (g := (X : O⟦X⟧))
    (constantCoeff_X (R := O) ▸ (maximalIdeal O).zero_mem)

/-- Over a local commutative ring $\mathcal{O}$, if a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ satisfies $M / ((1 + X)^n - 1) M = 0$ for some
$n \in \mathbb{N}$, then $M = 0$. -/
theorem subsingleton_of_subsingleton_quotSMulTop_one_add_X_pow_sub_one (n : ℕ)
    [Subsingleton (QuotSMulTop ((1 + X) ^ n - 1 : O⟦X⟧) M)] : Subsingleton M := by
  refine subsingleton_of_subsingleton_quotSMulTop (g := ((1 + X) ^ n - 1 : O⟦X⟧)) ?_
  have h0 : constantCoeff ((1 + X) ^ n - 1 : O⟦X⟧) = 0 := by simp
  exact h0 ▸ (maximalIdeal O).zero_mem

/-- **Nakayama coinvariant generator lifting.** Let $(\mathcal{O}, \mathfrak{m})$ be a local
commutative ring and $M$ a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module. If a
subset $s \subseteq M$ has image in $M / X M$ spanning $M / X M$ over $\mathcal{O}$, then $s$
spans $M$ over $\mathcal{O}\llbracket X \rrbracket$. -/
theorem span_eq_top_of_span_quotSMulTop_X_eq_top [Module O M] [IsScalarTower O O⟦X⟧ M]
    {s : Set M}
    (hs : Submodule.span O (Submodule.mkQ ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) '' s) = ⊤) :
    Submodule.span O⟦X⟧ s = ⊤ := by
  apply eq_top_of_sup_smul_top_eq_top (g := (X : O⟦X⟧))
    (constantCoeff_X (R := O) ▸ (maximalIdeal O).zero_mem)
  rw [eq_top_iff]
  intro m _
  have hm : Submodule.mkQ ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) m ∈
      Submodule.span O (Submodule.mkQ ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) '' s) := by
    rw [hs]
    trivial
  rw [← LinearMap.coe_restrictScalars O, ← Submodule.map_span] at hm
  obtain ⟨y, hy, hmy⟩ := hm
  have hsub : m - y ∈ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M) := by
    rw [← Submodule.ker_mkQ ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)), LinearMap.mem_ker, map_sub,
      sub_eq_zero]
    exact hmy.symm
  rw [← add_sub_cancel y m]
  exact Submodule.add_mem_sup (Submodule.span_le_restrictScalars O O⟦X⟧ s hy) hsub

end Nakayama

/-! ### 2. Coinvariant Torsion Criterion for $\mathcal{O}\llbracket X \rrbracket$-Torsion -/

section CoinvariantTorsion

private lemma exists_nonzero_annihilator_of_isTorsion_of_finite {O N : Type*} [CommRing O]
    [IsDomain O] [AddCommGroup N] [Module O N] [Module.Finite O N]
    (htors : Module.IsTorsion O N) : ∃ c : O, c ≠ 0 ∧ ∀ x : N, c • x = 0 := by
  obtain ⟨s, hs⟩ := ‹Module.Finite O N›
  have hall : ∀ x ∈ s, ∃ r : O, r ≠ 0 ∧ r • x ∈ (⊥ : Submodule O N) := by
    intro x _
    obtain ⟨⟨r, hr⟩, hrx⟩ := @htors x
    exact ⟨r, nonZeroDivisors.ne_zero hr, (Submodule.mem_bot O).mpr hrx⟩
  obtain ⟨c, hc0, hc⟩ := Submodule.exists_smul_mem_of_forall_exists_smul_mem
    (⊥ : Submodule O N) s (v := id) hall
  refine ⟨c, hc0, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span O (s : Set N) := hs ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ (Submodule.mem_bot O).mp (hc y hy)) (smul_zero c)
    (fun y z _ _ hy hz ↦ by rw [smul_add, hy, hz, add_zero])
    (fun a y _ hy ↦ by rw [smul_comm, hy, smul_zero]) hx

section Domain

variable {O M : Type*} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]

/-- **Localization coinvariant criterion for $\mathcal{O}\llbracket X \rrbracket$-torsion.** Let
$\mathcal{O}$ be an integral domain and $M$ a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module. If $g \in \mathcal{O}\llbracket X \rrbracket$ has
constant coefficient $g(0) = 0$ and a nonzero scalar $c \in \mathcal{O} \setminus \{0\}$ satisfies
$c \cdot m \in g M$ for all $m \in M$, then $M$ is a torsion
$\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_constantCoeff_eq_zero_of_smul_le {g : O⟦X⟧} (hg : g.constantCoeff = 0)
    {c : O} (hc : c ≠ 0) (h : ∀ m : M, c • m ∈ g • (⊤ : Submodule O⟦X⟧ M)) :
    Module.IsTorsion O⟦X⟧ M := by
  let P : Ideal O⟦X⟧ := Ideal.span {(X : O⟦X⟧)}
  have hP_ker : RingHom.ker (constantCoeff (R := O)) = P :=
    PowerSeries.ker_constantCoeff
  have hP_prime : P.IsPrime := hP_ker ▸ RingHom.ker_isPrime _
  let S := P.primeCompl
  have hcS : (C c : O⟦X⟧) ∈ S := by
    rw [Ideal.mem_primeCompl_iff, ← hP_ker, RingHom.mem_ker, constantCoeff_C]
    exact hc
  have hgP : g ∈ P := by
    rw [← hP_ker, RingHom.mem_ker]
    exact hg
  let Rₚ := Localization.AtPrime P
  have htop : (⊤ : Submodule Rₚ (LocalizedModule S M)) = ⊥ := by
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal Rₚ) _ Module.Finite.fg_top
    · intro x _
      induction x using LocalizedModule.induction_on with
      | h m s =>
        obtain ⟨y, _, hy⟩ := h m
        have hcy : (⟨C c, hcS⟩ : S) • m = g • y := by
          change C c • m = g • y
          rw [← algebraMap_eq, algebraMap_smul]
          exact hy.symm
        have hmk : LocalizedModule.mk m s =
            algebraMap O⟦X⟧ Rₚ g • LocalizedModule.mk y (⟨C c, hcS⟩ * s) := by
          rw [algebraMap_smul, LocalizedModule.smul'_mk, ← hcy,
            LocalizedModule.mk_cancel_common_left]
        rw [hmk]
        refine Submodule.smul_mem_smul ?_ trivial
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P Rₚ]
        exact Ideal.mem_map_of_mem _ hgP
    · rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have : Subsingleton (LocalizedModule S M) :=
    subsingleton_of_forall_eq 0 fun x ↦ (Submodule.mem_bot Rₚ).mp (htop ▸ Submodule.mem_top)
  intro m
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)).mp
    (Subsingleton.elim _ 0)
  refine ⟨⟨u, mem_nonZeroDivisors_of_ne_zero ?_⟩, hu⟩
  intro hu0
  exact u.property (hu0 ▸ P.zero_mem)

/-- Let $\mathcal{O}$ be an integral domain and $M$ a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module. If the $X$-coinvariants $M / X M$ form a torsion
$\mathcal{O}$-module, then $M$ is a torsion $\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_isTorsion_quotSMulTop_X
    (htors : Module.IsTorsion O (QuotSMulTop (X : O⟦X⟧) M)) :
    Module.IsTorsion O⟦X⟧ M := by
  have hker : RingHom.ker (constantCoeff (R := O)) = Ideal.span {(X : O⟦X⟧)} :=
    PowerSeries.ker_constantCoeff
  have hfin_quot : Module.Finite (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) (QuotSMulTop (X : O⟦X⟧) M) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
  have : Module.Finite O (QuotSMulTop (X : O⟦X⟧) M) := by
    obtain ⟨s, hs⟩ := hfin_quot
    refine ⟨s, eq_top_iff.mpr fun q _ ↦ ?_⟩
    have hq : q ∈ Submodule.span (O⟦X⟧ ⧸ Ideal.span {(X : O⟦X⟧)}) (s : Set _) :=
      hs ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun r y _ hy ↦ ?_) hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨g, hg⟩ : X ∣ f - C (constantCoeff f) := by
      rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
    have hmk : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) f =
        Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) (C (constantCoeff f)) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨g, hg⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hsmul : Ideal.Quotient.mk (Ideal.span {(X : O⟦X⟧)}) f •
        (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) M) =
        constantCoeff f • (Submodule.Quotient.mk m : QuotSMulTop (X : O⟦X⟧) M) := by
      rw [hmk, QuotSMulTop.mk_smul_mk, ← algebraMap_eq, algebraMap_smul,
        Submodule.Quotient.mk_smul]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hy
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_annihilator_of_isTorsion_of_finite htors
  refine isTorsion_of_constantCoeff_eq_zero_of_smul_le constantCoeff_X hc0 fun m ↦ ?_
  have hcm := hc (Submodule.Quotient.mk m)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm

end Domain

section Weierstrass

/-- Let $\mathcal{O}$ be $I$-adically complete with respect to an ideal
$I \trianglelefteq \mathcal{O}$, let $M$ be a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module, and let $g = P \cdot u$ be a Weierstrass
factorization at $I$. Then $M / g M$ is finitely generated over $\mathcal{O}$. -/
theorem module_finite_quotSMulTop_of_isWeierstrassFactorizationAt {O M : Type*} [CommRing O]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] {I : Ideal O} [IsAdicComplete I O] {g u : O⟦X⟧} {P : O[X]}
    (H : g.IsWeierstrassFactorizationAt P u I) : Module.Finite O (QuotSMulTop g M) := by
  have := H.finite_quotient
  have : Module.Finite (O⟦X⟧ ⧸ Ideal.span {g}) (QuotSMulTop g M) :=
    Module.Finite.of_restrictScalars_finite O⟦X⟧ _ _
  exact Module.Finite.trans (O⟦X⟧ ⧸ Ideal.span {g}) (QuotSMulTop g M)

variable {O M : Type*} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
  {I : Ideal O} [IsAdicComplete I O]

/-- Let $\mathcal{O}$ be an $I$-adically complete integral domain, $M$ a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module, and $g = P \cdot u$ a Weierstrass factorization at $I$
with $g(0) = 0$. If $M / g M$ is a torsion $\mathcal{O}$-module, then $M$ is a torsion
$\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_isTorsion_quotSMulTop {g u : O⟦X⟧} {P : O[X]}
    (H : g.IsWeierstrassFactorizationAt P u I) (hg : g.constantCoeff = 0)
    (htors : Module.IsTorsion O (QuotSMulTop g M)) : Module.IsTorsion O⟦X⟧ M := by
  have : Module.Finite O (QuotSMulTop g M) :=
    module_finite_quotSMulTop_of_isWeierstrassFactorizationAt H
  obtain ⟨c, hc0, hc⟩ := exists_nonzero_annihilator_of_isTorsion_of_finite htors
  refine isTorsion_of_constantCoeff_eq_zero_of_smul_le hg hc0 fun m ↦ ?_
  have hcm := hc (Submodule.Quotient.mk m)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcm

/-- Let $\mathcal{O}$ be an $I$-adically complete integral domain of characteristic $0$, $M$ a
finitely generated $\mathcal{O}\llbracket X \rrbracket$-module, and $g = P \cdot u$ a Weierstrass
factorization at $I$ with $g(0) = 0$. If $M / g M$ is finite, then $M$ is a torsion
$\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_finite_quotSMulTop [CharZero O] {g u : O⟦X⟧} {P : O[X]}
    (H : g.IsWeierstrassFactorizationAt P u I) (hg : g.constantCoeff = 0)
    (hfin : Finite (QuotSMulTop g M)) : Module.IsTorsion O⟦X⟧ M := by
  refine isTorsion_of_isTorsion_quotSMulTop H hg fun q ↦ ?_
  have hcard : 0 < Nat.card (QuotSMulTop g M) := Nat.card_pos
  have hc0 : (Nat.card (QuotSMulTop g M) : O) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  refine ⟨⟨(Nat.card (QuotSMulTop g M) : O), mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
  change (Nat.card (QuotSMulTop g M) : O) • q = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact card_nsmul_eq_zero'

/-- Let $\mathcal{O}$ be an $I$-adically complete integral domain of characteristic $0$ with
$p \cdot 1_{\mathcal{O}} \in I$ ($p$ prime), and let $M$ be a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module. If $M / ((1 + X)^{p^n} - 1) M$ is finite for some
$n \in \mathbb{N}$, then $M$ is a torsion $\mathcal{O}\llbracket X \rrbracket$-module. -/
theorem isTorsion_of_finite_quotSMulTop_one_add_X_pow_sub_one [CharZero O] {p : ℕ}
    (hp : p.Prime) (hpI : (p : O) ∈ I) {n : ℕ}
    (hfin : Finite (QuotSMulTop ((1 + X) ^ p ^ n - 1 : O⟦X⟧) M)) :
    Module.IsTorsion O⟦X⟧ M := by
  have hd := TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one hp hpI n
  have H := hd.isWeierstrassFactorizationAt
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_X] at H
  exact isTorsion_of_finite_quotSMulTop H (by simp) hfin

end Weierstrass

end CoinvariantTorsion

/-! ### 3. Iwasawa's $\mu = 0$ Characterization and Generic $K$-Rank Formula -/

section MuZero

private lemma not_finite_quotSMulTop_C_powerSeries {O : Type*} [CommRing O] {ϖ : O}
    (hϖ : Irreducible ϖ) : ¬ Finite (QuotSMulTop (C ϖ : O⟦X⟧) O⟦X⟧) := by
  intro _
  have hinj : Function.Injective
      (fun d : ℕ ↦ (Submodule.Quotient.mk ((X : O⟦X⟧) ^ d) : QuotSMulTop (C ϖ : O⟦X⟧) O⟦X⟧)) := by
    intro d₁ d₂ hd
    by_contra hne
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hd
    obtain ⟨f, _, hf⟩ := hd
    have hc := congrArg (coeff d₁) hf
    rw [smul_eq_mul, coeff_C_mul, map_sub, coeff_X_pow_self, coeff_X_pow, ite_eq_right hne,
      sub_zero] at hc
    exact hϖ.not_isUnit (.of_mul_eq_one (coeff d₁ f) hc)
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

private lemma not_finite_quotSMulTop_C_quotient_span_C_pow {O : Type*} [CommRing O] {ϖ : O}
    (hϖ : Irreducible ϖ) {m : ℕ} (hm : m ≠ 0) :
    ¬ Finite (QuotSMulTop (C ϖ : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)})) := by
  intro _
  have hinj : Function.Injective (fun d : ℕ ↦
      (Submodule.Quotient.mk (Ideal.Quotient.mk _ ((X : O⟦X⟧) ^ d)) :
        QuotSMulTop (C ϖ : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)}))) := by
    intro d₁ d₂ hd
    by_contra hne
    rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists] at hd
    obtain ⟨q, _, hq⟩ := hd
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hq' : Ideal.Quotient.mk (Ideal.span {C (ϖ ^ m)}) (C ϖ * f - (X ^ d₁ - X ^ d₂)) = 0 := by
      rw [map_sub, map_mul, map_sub]
      exact sub_eq_zero.mpr hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq'
    obtain ⟨g, hg⟩ := hq'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hc := congrArg (coeff d₁) hg
    rw [pow_succ', _root_.map_mul C, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul, map_sub,
      coeff_X_pow_self, coeff_X_pow, ite_eq_right hne, sub_zero] at hc
    have h1 : ϖ * (coeff d₁ f - coeff d₁ (C (ϖ ^ k) * g)) = 1 := by linear_combination hc
    exact hϖ.not_isUnit (.of_mul_eq_one _ h1)
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

private lemma isTorsion_pi {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (hN : ∀ i, Module.IsTorsion R (N i)) : Module.IsTorsion R (∀ i, N i) := by
  classical
  have := Fintype.ofFinite ι
  intro x
  have hall : ∀ i : ι, ∃ r : R, r ≠ 0 ∧ r • x i = 0 := by
    intro i
    obtain ⟨⟨r, hr⟩, hrx⟩ := @hN i (x i)
    exact ⟨r, nonZeroDivisors.ne_zero hr, hrx⟩
  choose r hr0 hrx using hall
  refine ⟨⟨∏ i, r i, mem_nonZeroDivisors_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr0 i)⟩, ?_⟩
  ext i
  change (∏ j, r j) • x i = 0
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul, hrx i, smul_zero]

private lemma subsingleton_tensor_fractionRing_of_finite {O T : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup T] [Module O T] [Finite T] :
    Subsingleton (FractionRing O ⊗[O] T) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [← TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct (FractionRing O)]
  intro t
  have hrep : ¬ Function.Injective (fun d : ℕ ↦ (ϖ ^ d) • t) := fun hinj ↦ by
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.not_injective_iff] at hrep
  obtain ⟨d₁, d₂, hd, hne⟩ := hrep
  wlog hlt : d₁ < d₂ generalizing d₁ d₂
  · exact this d₂ d₁ hd.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  obtain ⟨k, hk, rfl⟩ : ∃ k > 0, d₂ = d₁ + k :=
    ⟨d₂ - d₁, Nat.sub_pos_of_lt hlt, (Nat.add_sub_of_le hlt.le).symm⟩
  have hsub : (ϖ ^ d₁ * (1 - ϖ ^ k)) • t = 0 := by
    rw [mul_sub, mul_one, ← pow_add, sub_smul, hd, sub_self]
  have hu : IsUnit (1 - ϖ ^ k) := by
    by_contra hnu
    have hmem : 1 - ϖ ^ k ∈ maximalIdeal O := (mem_maximalIdeal _).mpr hnu
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hpow : ϖ ^ (j + 1) ∈ maximalIdeal O := by
      rw [pow_succ']
      exact (maximalIdeal O).mul_mem_right _ ((mem_maximalIdeal _).mpr hϖ.not_isUnit)
    have h1 : (1 : O) ∈ maximalIdeal O := by
      simpa using (maximalIdeal O).add_mem hmem hpow
    exact (maximalIdeal.isMaximal O).ne_top ((maximalIdeal O).eq_top_iff_one.mpr h1)
  refine ⟨⟨ϖ ^ d₁, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero d₁ hϖ.ne_zero)⟩, ?_⟩
  change (ϖ ^ d₁) • t = 0
  obtain ⟨u, hu_eq⟩ := hu
  have hsmul := congrArg ((u⁻¹ : Oˣ) • ·) hsub
  rw [Units.smul_def, smul_zero, smul_smul, mul_left_comm, ← hu_eq, Units.inv_mul,
    mul_one] at hsmul
  exact hsmul

private lemma bijective_baseChange_fractionRing_of_finite_ker_coker {O M N : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] (f : M →ₗ[O] N) [Finite (LinearMap.ker f)]
    [Finite (N ⧸ LinearMap.range f)] :
    Function.Bijective (f.baseChange (FractionRing O)) := by
  let K := FractionRing O
  have : Module.Flat O K := IsLocalization.flat K (nonZeroDivisors O)
  have : Subsingleton (K ⊗[O] LinearMap.ker f) := subsingleton_tensor_fractionRing_of_finite
  have : Subsingleton (K ⊗[O] (N ⧸ LinearMap.range f)) :=
    subsingleton_tensor_fractionRing_of_finite
  have hex1 : Function.Exact ((LinearMap.ker f).subtype.lTensor K) (f.lTensor K) :=
    Module.Flat.lTensor_exact K (LinearMap.exact_subtype_ker_map f)
  have hex2 : Function.Exact (f.lTensor K) ((LinearMap.range f).mkQ.lTensor K) :=
    lTensor_exact K (LinearMap.exact_map_mkQ_range f) (LinearMap.range f).mkQ_surjective
  rw [LinearMap.baseChange_eq_lTensor]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := (hex1 x).mp hx
    rw [Subsingleton.elim z 0, map_zero]
  · exact (hex2 y).mp (Subsingleton.elim _ 0)

private lemma finrank_tensor_fractionRing_pi_quotient {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {b : ℕ}
    {F : Fin b → O[X]} (hF : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O)) (n : Fin b → ℕ) :
    Module.finrank (FractionRing O)
      (FractionRing O ⊗[O] (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)})) =
      ∑ j, n j * (F j).natDegree := by
  let K := FractionRing O
  let N (j : Fin b) := O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}
  have hH (j : Fin b) := ((hF j).pow (n j)).isWeierstrassFactorizationAt
  have hfree (j : Fin b) : Module.Free O (N j) := (hH j).free_quotient
  have hfin (j : Fin b) : Module.Finite O (N j) := (hH j).finite_quotient
  let e : K ⊗[O] (∀ j, N j) ≃ₗ[K] ∀ j, K ⊗[O] N j :=
    TensorProduct.piRight O K K N
  rw [e.finrank_eq, Module.finrank_pi_fintype K]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.finrank_baseChange, (hH j).finrank_quotient, ((hF j).monic).natDegree_pow]

private lemma finite_quotSMulTop_C_of_module_finite {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    (hfin : Module.Finite O M) : Finite (QuotSMulTop (C ϖ : O⟦X⟧) M) := by
  have hfin_quot : Module.Finite (O ⧸ Ideal.span {ϖ}) (QuotSMulTop ϖ M) :=
    Module.Finite.of_restrictScalars_finite O _ _
  have : Finite (O ⧸ Ideal.span {ϖ}) := by
    rw [← hϖ.maximalIdeal_eq]
    change Finite (ResidueField O)
    infer_instance
  have : Finite (QuotSMulTop ϖ M) := Module.finite_of_finite (O ⧸ Ideal.span {ϖ})
  exact Finite.of_equiv _ (QuotSMulTop.restrictScalarsEquiv (A := O⟦X⟧) ϖ).symm.toEquiv

private lemma isTorsion_and_muInvariant_eq_zero_of_finite_quotSMulTop_C
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] {ϖ : O}
    (hϖ : Irreducible ϖ) (hfin : Finite (QuotSMulTop (C ϖ : O⟦X⟧) M)) :
    Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨r, a, b, m, F, n, hm, hFn, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  let V := ∀ i, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}
  let H := ∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}
  have hfinE : Finite (QuotSMulTop (C ϖ : O⟦X⟧) ((Fin r → O⟦X⟧) × V × H)) :=
    (hf.finite_quotSMulTop_iff hdim (C ϖ)).mp hfin
  have hr0 : r = 0 := by
    by_contra hr
    have i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hfst : Function.Surjective (LinearMap.fst O⟦X⟧ (Fin r → O⟦X⟧) (V × H)) :=
      Prod.fst_surjective
    have hfinF : Finite (QuotSMulTop (C ϖ : O⟦X⟧) (Fin r → O⟦X⟧)) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (C ϖ) hfst)
    have hproj : Function.Surjective (LinearMap.proj (R := O⟦X⟧) (φ := fun _ : Fin r ↦ O⟦X⟧) i₀) :=
      LinearMap.proj_surjective i₀
    have hfin1 : Finite (QuotSMulTop (C ϖ : O⟦X⟧) O⟦X⟧) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (C ϖ) hproj)
    exact not_finite_quotSMulTop_C_powerSeries hϖ hfin1
  have ha0 : a = 0 := by
    by_contra ha
    have i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha⟩
    have hsnd : Function.Surjective (LinearMap.snd O⟦X⟧ (Fin r → O⟦X⟧) (V × H)) :=
      Prod.snd_surjective
    have hfst : Function.Surjective (LinearMap.fst O⟦X⟧ V H) := Prod.fst_surjective
    have hfinR : Finite (QuotSMulTop (C ϖ : O⟦X⟧) (V × H)) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (C ϖ) hsnd)
    have hfinV : Finite (QuotSMulTop (C ϖ : O⟦X⟧) V) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (C ϖ) hfst)
    have hproj : Function.Surjective
        (LinearMap.proj (R := O⟦X⟧) (φ := fun i : Fin a ↦ O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) i₀) :=
      LinearMap.proj_surjective i₀
    have hfin1 : Finite (QuotSMulTop (C ϖ : O⟦X⟧) (O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i₀)})) :=
      Finite.of_surjective _ (QuotSMulTop.map_surjective (C ϖ) hproj)
    exact not_finite_quotSMulTop_C_quotient_span_C_pow hϖ (hm i₀) hfin1
  subst hr0 ha0
  have hE_tors : Module.IsTorsion O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ 0 m F n) := by
    refine Module.IsTorsion.prod (fun x ↦ ⟨1, Subsingleton.elim _ _⟩)
      (Module.IsTorsion.prod (fun x ↦ ⟨1, Subsingleton.elim _ _⟩) (isTorsion_pi fun j ↦ ?_))
    have hmon : ((F j ^ n j : O[X]) : O⟦X⟧) ≠ 0 :=
      Polynomial.coe_eq_zero_iff.not.mpr (((hFn j).1.pow (n j)).monic.ne_zero)
    exact Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hmon)
  have hker_tors : Module.IsTorsion O⟦X⟧ (LinearMap.ker f) := hf.isPseudoNull_ker.isTorsion
  have hM_tors : Module.IsTorsion O⟦X⟧ M := by
    intro x
    obtain ⟨a₁, ha₁⟩ := @hE_tors (f x)
    have hmem : a₁ • x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ha₁]
    obtain ⟨a₂, ha₂⟩ := @hker_tors ⟨a₁ • x, hmem⟩
    refine ⟨a₂ * a₁, ?_⟩
    rw [mul_smul]
    exact congrArg Subtype.val ha₂
  have hmu : TauCeti.Iwasawa.muInvariant O M = 0 := by
    rw [hf.muInvariant_eq_sum hϖ fun j ↦ (hFn j).1.monic]
    simp
  exact ⟨hM_tors, hmu⟩

private lemma exists_isPseudoIsomorphism_of_isTorsion_and_muInvariant_eq_zero
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] {ϖ : O}
    (hϖ : Irreducible ϖ) (h : Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (b : ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ),
      (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) ∧
      ∃ f : M →ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}),
        TauCeti.Iwasawa.IsPseudoIsomorphism f := by
  obtain ⟨hM_tors, hmu⟩ := h
  obtain ⟨r, a, b, m, F, n, hm, hFn, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hcoker_tors : Module.IsTorsion O⟦X⟧
      (TauCeti.Iwasawa.Elementary O ϖ r m F n ⧸ LinearMap.range f) :=
    hf.isPseudoNull_coker.isTorsion
  have hE_tors : Module.IsTorsion O⟦X⟧ (TauCeti.Iwasawa.Elementary O ϖ r m F n) := by
    intro y
    obtain ⟨c₁, hc₁⟩ := @hcoker_tors (Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hc₁
    obtain ⟨x, hx⟩ := hc₁
    obtain ⟨c₂, hc₂⟩ := @hM_tors x
    refine ⟨c₂ * c₁, ?_⟩
    rw [mul_smul, Submonoid.smul_def c₁, ← hx, Submonoid.smul_def, ← map_smul,
      ← Submonoid.smul_def, hc₂, map_zero]
  have hr0 : r = 0 := by
    by_contra hr
    have i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hfst : Function.Surjective
        (LinearMap.fst O⟦X⟧ (Fin r → O⟦X⟧)
          ((∀ i, O⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m i)}) ×
            (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}))) :=
      Prod.fst_surjective
    have hF_tors : Module.IsTorsion O⟦X⟧ (Fin r → O⟦X⟧) := hE_tors.of_surjective hfst
    have h1_tors : Module.IsTorsion O⟦X⟧ O⟦X⟧ :=
      hF_tors.of_surjective (LinearMap.proj_surjective i₀)
    obtain ⟨⟨s, hs⟩, hs1⟩ := @h1_tors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  have ha0 : a = 0 := by
    have hsum : ∑ i, m i = 0 := by
      rw [← hf.muInvariant_eq_sum hϖ fun j ↦ (hFn j).1.monic, hmu]
    by_contra ha
    have i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha⟩
    exact hm i₀ (Finset.sum_eq_zero_iff.mp hsum i₀ (Finset.mem_univ i₀))
  subst hr0 ha0
  let eProj : TauCeti.Iwasawa.Elementary O ϖ 0 m F n ≃ₗ[O⟦X⟧]
      (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) :=
    LinearEquiv.uniqueProd ≪≫ₗ LinearEquiv.uniqueProd
  exact ⟨b, F, n, hFn, eProj.toLinearMap ∘ₗ f,
    (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective eProj.bijective).comp hf⟩

private lemma module_finite_of_exists_isPseudoIsomorphism
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    {b : ℕ} {F : Fin b → O[X]} {n : Fin b → ℕ}
    (hFn : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0)
    {f : M →ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)})}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) : Module.Finite O M := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have ⟨hker_fin, _⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  let N (j : Fin b) := O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}
  have hN_fin (j : Fin b) : Module.Finite O (N j) :=
    (((hFn j).1.pow (n j)).isWeierstrassFactorizationAt).finite_quotient
  have : Module.Finite O (∀ j, N j) := inferInstance
  let fO : M →ₗ[O] ∀ j, N j := f.restrictScalars O
  have : Finite (LinearMap.ker fO) := hker_fin
  have : Module.Finite O (LinearMap.ker fO) := Module.Finite.of_finite
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker fO (IsNoetherian.noetherian _) ?_⟩
  rw [top_inf_eq]
  exact Module.Finite.iff_fg.mp inferInstance

variable {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
  [Module.Finite O⟦X⟧ M]

/-- **Iwasawa's $\mu = 0$ characterization.** Over a complete discrete valuation ring $\mathcal{O}$
with uniformizer $\varpi$ and finite residue field, the following four conditions on a finitely
generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ are equivalent:
1. $M$ is finitely generated as an $\mathcal{O}$-module;
2. the mod-$\varpi$ quotient $M / \varpi M$ is finite;
3. $M$ is a torsion $\mathcal{O}\llbracket X \rrbracket$-module with $\mu_{\mathcal{O}}(M) = 0$;
4. $M$ admits a pseudo-isomorphism onto a finite product of horizontal Weierstrass blocks
   $\prod_{j = 1}^b \mathcal{O}\llbracket X \rrbracket / (F_j^{n_j})$ with each $F_j$ irreducible
   and distinguished at $\mathfrak{m}$ and $n_j \neq 0$. -/
theorem tfae_module_finite_and_muInvariant_eq_zero {ϖ : O} (hϖ : Irreducible ϖ) :
    List.TFAE
      [Module.Finite O M,
       Finite (QuotSMulTop (C ϖ : O⟦X⟧) M),
       Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0,
       ∃ (b : ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ),
         (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) ∧
         ∃ f : M →ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}),
           TauCeti.Iwasawa.IsPseudoIsomorphism f] := by
  tfae_have 1 → 2 := finite_quotSMulTop_C_of_module_finite hϖ
  tfae_have 2 → 3 := isTorsion_and_muInvariant_eq_zero_of_finite_quotSMulTop_C hϖ
  tfae_have 3 → 4 := exists_isPseudoIsomorphism_of_isTorsion_and_muInvariant_eq_zero hϖ
  tfae_have 4 → 1 := fun ⟨_, _, _, hFn, _, hf⟩ ↦ module_finite_of_exists_isPseudoIsomorphism hFn hf
  tfae_finish

/-- Over a complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite
residue field, a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ is finitely
generated over $\mathcal{O}$ if and only if $M / \varpi M$ is finite. -/
theorem module_finite_iff_finite_quotSMulTop_C {ϖ : O} (hϖ : Irreducible ϖ) :
    Module.Finite O M ↔ Finite (QuotSMulTop (C ϖ : O⟦X⟧) M) :=
  (tfae_module_finite_and_muInvariant_eq_zero (M := M) hϖ).out 1 2

/-- Over a complete discrete valuation ring $\mathcal{O}$ with finite residue field, a finitely
generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ is finitely generated over $\mathcal{O}$
if and only if $M$ is $\mathcal{O}\llbracket X \rrbracket$-torsion and
$\mu_{\mathcal{O}}(M) = 0$. -/
theorem module_finite_iff_isTorsion_and_muInvariant_eq_zero :
    Module.Finite O M ↔ Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact (tfae_module_finite_and_muInvariant_eq_zero (M := M) hϖ).out 1 3

/-- Over a complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite
residue field, a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ has finite
mod-$\varpi$ quotient $M / \varpi M$ if and only if $M$ is
$\mathcal{O}\llbracket X \rrbracket$-torsion and $\mu_{\mathcal{O}}(M) = 0$. -/
theorem finite_quotSMulTop_C_iff_isTorsion_and_muInvariant_eq_zero {ϖ : O} (hϖ : Irreducible ϖ) :
    Finite (QuotSMulTop (C ϖ : O⟦X⟧) M) ↔
      Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0 :=
  (tfae_module_finite_and_muInvariant_eq_zero (M := M) hϖ).out 2 3

/-- Over a complete discrete valuation ring $\mathcal{O}$ with finite residue field, a finitely
generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ is torsion with
$\mu_{\mathcal{O}}(M) = 0$ if and only if it is pseudo-isomorphic to a finite product of horizontal
Weierstrass blocks $\prod_{j = 1}^b \mathcal{O}\llbracket X \rrbracket / (F_j^{n_j})$. -/
theorem isTorsion_and_muInvariant_eq_zero_iff_exists_isPseudoIsomorphism :
    (Module.IsTorsion O⟦X⟧ M ∧ TauCeti.Iwasawa.muInvariant O M = 0) ↔
      ∃ (b : ℕ) (F : Fin b → O[X]) (n : Fin b → ℕ),
        (∀ j, (F j).IsDistinguishedAt (maximalIdeal O) ∧ Irreducible (F j) ∧ n j ≠ 0) ∧
        ∃ f : M →ₗ[O⟦X⟧] (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}),
          TauCeti.Iwasawa.IsPseudoIsomorphism f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact (tfae_module_finite_and_muInvariant_eq_zero (M := M) hϖ).out 3 4

/-- **Generic $K$-rank formula for $\mu = 0$ Iwasawa modules.** Over a complete discrete valuation
ring $\mathcal{O}$ with finite residue field and fraction field $K = \mathrm{Frac}(\mathcal{O})$,
if $M$ is a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module with
$\mu_{\mathcal{O}}(M) = 0$, then $K \otimes_{\mathcal{O}} M$ has $K$-dimension
$\lambda_{\mathcal{O}}(M)$. -/
theorem finrank_tensorProduct_fractionRing_eq_lambdaInvariant
    (hM : Module.IsTorsion O⟦X⟧ M) (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    Module.finrank (FractionRing O) (FractionRing O ⊗[O] M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨b, F, n, hFn, f, hf⟩ :=
    exists_isPseudoIsomorphism_of_isTorsion_and_muInvariant_eq_zero hϖ ⟨hM, hμ⟩
  have ⟨hker_fin, hcoker_fin⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  let fO : M →ₗ[O] ∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)} := f.restrictScalars O
  have : Finite (LinearMap.ker fO) := hker_fin
  have : Finite ((∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) ⧸ LinearMap.range fO) :=
    hcoker_fin
  have hbij := bijective_baseChange_fractionRing_of_finite_ker_coker fO
  let eK := LinearEquiv.ofBijective (fO.baseChange (FractionRing O)) hbij
  have hlam : TauCeti.Iwasawa.lambdaInvariant O M = ∑ j, n j * (F j).natDegree := by
    rw [hf.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_pi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow (hFn j).1 (hFn j).2.1 (n j)
  rw [eK.finrank_eq, finrank_tensor_fractionRing_pi_quotient (fun j ↦ (hFn j).1) n, hlam]

/-- Over a complete discrete valuation ring $\mathcal{O}$ with finite residue field and fraction
field $K = \mathrm{Frac}(\mathcal{O})$, if a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ is finitely generated over $\mathcal{O}$, then
$\dim_K(K \otimes_{\mathcal{O}} M) = \lambda_{\mathcal{O}}(M)$. -/
theorem finrank_fractionRing_of_module_finite [Module.Finite O M] :
    Module.finrank (FractionRing O) (FractionRing O ⊗[O] M) =
      TauCeti.Iwasawa.lambdaInvariant O M := by
  obtain ⟨hM, hμ⟩ := module_finite_iff_isTorsion_and_muInvariant_eq_zero.mp ‹Module.Finite O M›
  exact finrank_tensorProduct_fractionRing_eq_lambdaInvariant hM hμ

end MuZero

/-! ### 4. Concrete Nontrivial Witnesses over $\mathbb{Z}_p\llbracket X \rrbracket$ -/

section PadicWitnesses

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$ ($p$ prime), the horizontal Eisenstein quotient
$M_1 = \mathbb{Z}_p\llbracket X \rrbracket / (X - p)$ is nontrivial, finitely generated over
$\mathbb{Z}_p$, and $\mathbb{Z}_p\llbracket X \rrbracket$-torsion with
$\mu_{\mathbb{Z}_p}(M_1) = 0$, $\lambda_{\mathbb{Z}_p}(M_1) = 1$, and
$\dim_{\mathbb{Q}_p}(\mathrm{Frac}(\mathbb{Z}_p) \otimes_{\mathbb{Z}_p} M_1) = 1$. -/
theorem padicInt_quotient_X_sub_p_mu_zero_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) ∧
      Module.Finite ℤ_[p]
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) ∧
      Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) ∧
      Module.IsTorsion ℤ_[p]⟦X⟧
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p]
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p]
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)}) = 1 ∧
      Module.finrank (FractionRing ℤ_[p]) (FractionRing ℤ_[p] ⊗[ℤ_[p]]
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {((.X - .C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)})) = 1 := by
  set F : ℤ_[p][X] := .X - .C (p : ℤ_[p])
  set M₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[p]) := by
    simpa [F] using TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible
      (PadicInt.irreducible_p (p := p)) Nat.one_pos
  have hdeg : F.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hmon : F.Monic := Polynomial.monic_X_sub_C _
  have hF : F.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hirr : Irreducible F :=
    hE.irreducible (maximalIdeal.isMaximal _).isPrime hmon.isPrimitive (by rw [hdeg]; norm_num)
  have hH := hF.isWeierstrassFactorizationAt
  have hfin : Module.Finite ℤ_[p] M₁ := hH.finite_quotient
  have hfree : Module.Free ℤ_[p] M₁ := hH.free_quotient
  have hrank1 : Module.finrank ℤ_[p] M₁ = 1 := hH.finrank_quotient.trans hdeg
  have hnontriv : Nontrivial M₁ := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.finrank ℤ_[p] M₁ = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨htors, hmu⟩ := (module_finite_iff_isTorsion_and_muInvariant_eq_zero (M := M₁)).mp hfin
  have hfinC : Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) M₁) :=
    (module_finite_iff_finite_quotSMulTop_C (M := M₁) PadicInt.irreducible_p).mp hfin
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₁ = 1 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF hirr 1
    rw [pow_one, one_mul, hdeg] at h1
    exact h1
  have hKrank : Module.finrank (FractionRing ℤ_[p]) (FractionRing ℤ_[p] ⊗[ℤ_[p]] M₁) = 1 :=
    (finrank_tensorProduct_fractionRing_eq_lambdaInvariant htors hmu).trans hlam
  exact ⟨hnontriv, hfin, hfinC, htors, hmu, hlam, hKrank⟩

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$ ($p$ prime), the vertical quotient
$M_2 = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ is nontrivial and
$\mathbb{Z}_p\llbracket X \rrbracket$-torsion with $\mu_{\mathbb{Z}_p}(M_2) = 1$ and
$\lambda_{\mathbb{Z}_p}(M_2) = 0$, while failing finite generation over $\mathbb{Z}_p$ and
finiteness of $M_2 / p M_2$. -/
theorem padicInt_quotient_C_p_mu_one_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) = 0 ∧
      ¬ Module.Finite ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) ∧
      ¬ Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])})) := by
  set M₂ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}
  have hϖ : Irreducible (p : ℤ_[p]) := PadicInt.irreducible_p
  have hprimeC : Prime (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) := prime_C_iff.mpr hϖ.prime
  have hnontriv : Nontrivial M₂ := by
    rw [Ideal.Quotient.nontrivial_iff, ne_eq, Ideal.span_singleton_eq_top]
    exact hprimeC.not_isUnit
  have htors : Module.IsTorsion ℤ_[p]⟦X⟧ M₂ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hprimeC.ne_zero)
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] M₂ = 1 := by
    have h1 := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow hϖ 1
    rwa [pow_one] at h1
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M₂ = 0 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_C_pow hϖ 1
    rwa [pow_one] at h1
  have hnotfin : ¬ Module.Finite ℤ_[p] M₂ := by
    rw [module_finite_iff_isTorsion_and_muInvariant_eq_zero, hmu]
    simp
  have hnotfinC : ¬ Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) M₂) := by
    rwa [← module_finite_iff_finite_quotSMulTop_C hϖ]
  exact ⟨hnontriv, htors, hmu, hlam, hnotfin, hnotfinC⟩

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$ ($p$ prime), the free rank-one module
$M_3 = \mathbb{Z}_p\llbracket X \rrbracket$ is nontrivial, has $\mu_{\mathbb{Z}_p}(M_3) = 0$ and
$\lambda_{\mathbb{Z}_p}(M_3) = 0$, and is non-torsion over $\mathbb{Z}_p\llbracket X \rrbracket$,
hence fails finite generation over $\mathbb{Z}_p$ and finiteness of $M_3 / p M_3$. -/
theorem padicInt_powerSeries_non_torsion_witness (p : ℕ) [Fact p.Prime] :
    Nontrivial ℤ_[p]⟦X⟧ ∧
      ¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 ∧
      ¬ Module.Finite ℤ_[p] ℤ_[p]⟦X⟧ ∧
      ¬ Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ℤ_[p]⟦X⟧) := by
  have hnontriv : Nontrivial ℤ_[p]⟦X⟧ := inferInstance
  have hnottors : ¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ := by
    intro htors
    obtain ⟨⟨s, hs⟩, hs1⟩ := @htors 1
    exact nonZeroDivisors.ne_zero hs (by simpa [Submonoid.smul_def] using hs1)
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 :=
    TauCeti.Iwasawa.muInvariant_eq_zero_of_isTorsionFree
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] ℤ_[p]⟦X⟧ = 0 :=
    TauCeti.Iwasawa.lambdaInvariant_eq_zero_of_isTorsionFree
  have hnotfin : ¬ Module.Finite ℤ_[p] ℤ_[p]⟦X⟧ := by
    rw [module_finite_iff_isTorsion_and_muInvariant_eq_zero]
    exact fun h ↦ hnottors h.1
  have hnotfinC : ¬ Finite (QuotSMulTop (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ℤ_[p]⟦X⟧) :=
    not_finite_quotSMulTop_C_powerSeries PadicInt.irreducible_p
  exact ⟨hnontriv, hnottors, hmu, hlam, hnotfin, hnotfinC⟩

end PadicWitnesses

end Iwasawa
