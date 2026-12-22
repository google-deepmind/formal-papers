module

public import PaperLib.CategoryTheory.Abelian.NoetherianObject
public import PaperLib.RingTheory.KrullDimension.ModuleSupport
public import PaperLib.RingTheory.Support.WeaklyLaskerian
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Minimax, Weakly Laskerian, and Support-Dimension Serre Subcategories

This module develops minimax modules (`Module.IsMinimax`), closure and Artinian/minimax
containment for weakly Laskerian modules (`Module.IsWeaklyLaskerian`), extension closure for
finite-length modules (`IsFiniteLength.of_exact`), realizes minimax, weakly Laskerian, finite
(`ModuleCat.isFG`), Artinian (`CategoryTheory.isArtinianObject`), finite-length, and bounded
support-dimension modules as Serre subcategories (`CategoryTheory.ObjectProperty.IsSerreClass`) of
`ModuleCat R`, establishes a general finite-filtration criterion for membership in any Serre class
of an abelian category, and exhibits separating intended-domain witnesses over `ℤ`.

## Main declarations

- `Module.IsMinimax`, `Module.isMinimax_def`, `Module.isMinimax_iff`,
  `Module.IsMinimax.of_finite`, `Module.IsMinimax.of_isNoetherian`,
  `Module.IsMinimax.of_isArtinian`, `Module.IsMinimax.subsingleton`, `Module.IsMinimax.bot`,
  `Module.IsMinimax.congr`, `LinearEquiv.isMinimax_iff`, `Module.IsMinimax.of_surjective`,
  `Module.IsMinimax.of_injective`, `Module.IsMinimax.of_exact`: minimax modules and their closure
  under isomorphisms, quotients, submodules (over left Noetherian rings), and extensions.
- `Module.IsWeaklyLaskerian.of_surjective`, `Module.IsWeaklyLaskerian.of_exact`,
  `Module.IsWeaklyLaskerian.of_finite`, `Module.finite_associatedPrimes_of_isArtinian`,
  `Module.IsWeaklyLaskerian.of_isArtinian`, `Module.IsWeaklyLaskerian.of_isMinimax`: surjective
  and extension permanence of weakly Laskerian modules over commutative rings, and containment of
  Artinian, finitely generated Noetherian, and minimax modules.
- `IsFiniteLength.of_exact`: extension closure for finite-length modules along exact sequences.
- `ModuleCat.isFG_eq_isNoetherianObject`, `ModuleCat.instIsSerreClassIsFG`,
  `ModuleCat.isMinimaxProperty`, `ModuleCat.isWeaklyLaskerianProperty`,
  `ModuleCat.supportDimLeProperty`, `ModuleCat.isFiniteLength_eq_inf`,
  `ModuleCat.isSerreClass_isFiniteLength`: `ObjectProperty (ModuleCat.{u} R)` realizations
  together with `CategoryTheory.ObjectProperty.IsSerreClass` closures and inclusion
  hierarchy.
- `CategoryTheory.ObjectProperty.prop_of_antitone_filtration`,
  `CategoryTheory.ObjectProperty.prop_of_monotone_filtration`: general finite-filtration criteria
  for Serre classes in an abelian category.
- Concrete separating witnesses over `ℤ` (`ZMod 2`, `ℤ`, `Rat.PruferGroup 2`,
  `ℤ × Rat.PruferGroup 2`, `ℕ →₀ ZMod 2`, `ℕ →₀ ℤ`, and `ℤ ⧸ Ideal.span {(2 : ℤ)}`), establishing
  strict inclusions across all Serre subcategories considered here.

## References

* Maryam Jahangiri, *Koszul cohomology of Čech cohomology modules*, arXiv:2608.20171 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### 1. Minimax, weakly Laskerian, and finite-length modules -/

namespace Module

section Minimax

/-- An `R`-module `M` is **minimax** if there exists a finitely generated submodule `N ≤ M`
such that the quotient `M ⧸ N` is Artinian. -/
class IsMinimax (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : Prop where
  /-- There exists a finitely generated submodule `N ≤ M` whose quotient `M ⧸ N` is Artinian. -/
  exists_fg_isArtinian : ∃ N : Submodule R M, N.FG ∧ IsArtinian R (M ⧸ N)

/-- Explicit characterization of `Module.IsMinimax`. -/
theorem isMinimax_def (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] :
    IsMinimax R M ↔ ∃ N : Submodule R M, N.FG ∧ IsArtinian R (M ⧸ N) :=
  ⟨fun h ↦ h.exists_fg_isArtinian, IsMinimax.mk⟩

/-- Simplification characterization of `Module.IsMinimax`. -/
@[simp, grind =]
theorem isMinimax_iff {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M] :
    IsMinimax R M ↔ ∃ N : Submodule R M, N.FG ∧ IsArtinian R (M ⧸ N) :=
  isMinimax_def R M

/-- Every finitely generated `R`-module is minimax (taking `N = ⊤`). -/
theorem IsMinimax.of_finite {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] : IsMinimax R M :=
  ⟨⟨⊤, Module.Finite.fg_top, isArtinian_of_finite⟩⟩

/-- Every left Noetherian `R`-module is minimax. -/
theorem IsMinimax.of_isNoetherian {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsNoetherian R M] : IsMinimax R M :=
  have := IsNoetherian.finite R M
  .of_finite

/-- Every Artinian `R`-module is minimax (taking `N = ⊥`). -/
theorem IsMinimax.of_isArtinian {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] : IsMinimax R M :=
  ⟨⟨⊥, Submodule.fg_bot, isArtinian_of_linearEquiv (Submodule.quotEquivOfEqBot ⊥ rfl).symm⟩⟩

/-- Every subsingleton `R`-module is minimax. -/
theorem IsMinimax.subsingleton {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : IsMinimax R M :=
  have := Module.Finite.of_finite (R := R) (M := M)
  .of_finite

/-- The zero submodule `(⊥ : Submodule R M)` is minimax. -/
theorem IsMinimax.bot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] :
    IsMinimax R (⊥ : Submodule R M) :=
  .subsingleton

/-- Minimaxness transfers across `R`-linear equivalences. -/
theorem IsMinimax.congr {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) (h : IsMinimax R M) : IsMinimax R N := by
  obtain ⟨K, hK_fg, hK_art⟩ := h.exists_fg_isArtinian
  refine ⟨⟨K.map (e : M →ₗ[R] N), hK_fg.map (e : M →ₗ[R] N), ?_⟩⟩
  exact isArtinian_of_linearEquiv (Submodule.Quotient.equiv K (K.map (e : M →ₗ[R] N)) e rfl)

end Minimax

end Module

/-- Linearly equivalent modules are simultaneously minimax. -/
theorem LinearEquiv.isMinimax_iff {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) : Module.IsMinimax R M ↔ Module.IsMinimax R N :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

namespace Module

section Minimax

/-- Any surjective `R`-linear image of a minimax module is minimax. -/
theorem IsMinimax.of_surjective {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] P) (hf : Function.Surjective f)
    [hM : IsMinimax R M] : IsMinimax R P := by
  obtain ⟨K, hK_fg, hK_art⟩ := hM.exists_fg_isArtinian
  let q : M ⧸ K →ₗ[R] P ⧸ K.map f := K.mapQ (K.map f) f (Submodule.le_comap_map f K)
  have hq_surj : Function.Surjective q := by
    intro y
    obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := hf y₀
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨⟨K.map f, hK_fg.map f, isArtinian_of_surjective (M ⧸ K) q hq_surj⟩⟩

/-- Over a left Noetherian ring `R`, any submodule (or injective linear preimage) of a minimax
module is minimax. -/
theorem IsMinimax.of_injective {R M P : Type*} [Ring R] [IsNoetherianRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup P] [Module R P] (f : M →ₗ[R] P) (hf : Function.Injective f)
    [hP : IsMinimax R P] : IsMinimax R M := by
  obtain ⟨K, hK_fg, hK_art⟩ := hP.exists_fg_isArtinian
  have hmap_fg : ((K.comap f).map f).FG := Submodule.FG.of_le hK_fg (Submodule.map_comap_le f K)
  have hcomap_fg : (K.comap f).FG := Submodule.fg_of_fg_map_injective f hf hmap_fg
  let q : M ⧸ K.comap f →ₗ[R] P ⧸ K := (K.comap f).mapQ K f le_rfl
  have hq_ker : LinearMap.ker q = ⊥ := by
    rw [Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self _
  have hq_inj : Function.Injective q := LinearMap.ker_eq_bot.mp hq_ker
  exact ⟨⟨K.comap f, hcomap_fg, isArtinian_of_injective q hq_inj⟩⟩

/-- Extension closure for minimax modules: in an exact sequence `M →ₗ[R] N →ₗ[R] P → 0`, if `M`
and `P` are minimax then `N` is minimax. -/
theorem IsMinimax.of_exact {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (hfg : Function.Exact f g) (hg : Function.Surjective g) [hM : IsMinimax R M]
    [hP : IsMinimax R P] : IsMinimax R N := by
  classical
  obtain ⟨K_M, hKM_fg, hKM_art⟩ := hM.exists_fg_isArtinian
  obtain ⟨K_P, hKP_fg, hKP_art⟩ := hP.exists_fg_isArtinian
  obtain ⟨S, hS⟩ := hKP_fg
  let lift : P → N := fun p ↦ Classical.choose (hg p)
  have hlift : ∀ p : P, g (lift p) = p := fun p ↦ Classical.choose_spec (hg p)
  let L : Submodule R N := Submodule.span R ((S.image lift : Finset N) : Set N)
  have hL_fg : L.FG := Submodule.fg_span (Finset.finite_toSet _)
  have hL_map : L.map g = K_P := by
    rw [Submodule.map_span, Finset.coe_image, ← Set.image_comp]
    have him : (g ∘ lift) '' (S : Set P) = (S : Set P) := by
      ext p
      simp [hlift]
    rw [him, hS]
  let K_N : Submodule R N := K_M.map f ⊔ L
  have hKN_fg : K_N.FG := (hKM_fg.map f).sup hL_fg
  have hKN_map : K_N.map g = K_P := by
    have hKM_zero : (K_M.map f).map g = ⊥ := by
      rw [← Submodule.map_comp, hfg.linearMap_comp_eq_zero, Submodule.map_zero]
    rw [Submodule.map_sup, hKM_zero, bot_sup_eq, hL_map]
  have hle_comap : K_M ≤ K_N.comap f := by
    intro x hx
    exact Submodule.mem_comap.mpr (Submodule.mem_sup_left (Submodule.mem_map_of_mem hx))
  have hfac_art : IsArtinian R (M ⧸ K_N.comap f) :=
    isArtinian_of_surjective (M ⧸ K_M) (Submodule.factor hle_comap)
      (Submodule.factor_surjective hle_comap)
  let fbar : M ⧸ K_N.comap f →ₗ[R] N ⧸ K_N := (K_N.comap f).mapQ K_N f le_rfl
  let gbar : N ⧸ K_N →ₗ[R] P ⧸ K_P :=
    K_N.mapQ K_P g (Submodule.map_le_iff_le_comap.mp hKN_map.le)
  have hrk : LinearMap.range fbar = LinearMap.ker gbar := by
    rw [Submodule.range_mapQ, Submodule.ker_mapQ, ← hKN_map, Submodule.comap_map_eq,
      hfg.linearMap_ker_eq.symm, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  exact ⟨⟨K_N, hKN_fg, isArtinian_of_range_eq_ker fbar gbar hrk⟩⟩

end Minimax

section WeaklyLaskerian

/-- Every surjective `R`-linear image of a weakly Laskerian module is weakly Laskerian. -/
theorem IsWeaklyLaskerian.of_surjective {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] P) (hf : Function.Surjective f)
    (hM : IsWeaklyLaskerian R M) : IsWeaklyLaskerian R P :=
  (f.quotKerEquivOfSurjective hf).isWeaklyLaskerian_iff.mp (hM.quotient (LinearMap.ker f))

/-- Extension closure for weakly Laskerian modules: if `M →ₗ[R] N →ₗ[R] P` is exact at `N` and
`M, P` are weakly Laskerian, then `N` is weakly Laskerian. -/
theorem IsWeaklyLaskerian.of_exact {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (hfg : Function.Exact f g)
    (hM : IsWeaklyLaskerian R M) (hP : IsWeaklyLaskerian R P) : IsWeaklyLaskerian R N := by
  intro K
  let fbar : M ⧸ K.comap f →ₗ[R] N ⧸ K := (K.comap f).mapQ K f le_rfl
  let gbar : N ⧸ K →ₗ[R] P ⧸ K.map g := K.mapQ (K.map g) g (Submodule.le_comap_map g K)
  have hfbar_inj : Function.Injective fbar := LinearMap.ker_eq_bot.mp <| by
    rw [Submodule.ker_mapQ]
    exact Submodule.mkQ_map_self _
  have hrk : LinearMap.range fbar = LinearMap.ker gbar := by
    rw [Submodule.range_mapQ, Submodule.ker_mapQ, Submodule.comap_map_eq,
      hfg.linearMap_ker_eq.symm, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  have hfgbar : Function.Exact fbar gbar := LinearMap.exact_iff.mpr hrk.symm
  exact ((hM.finite_associatedPrimes (K.comap f)).union
    (hP.finite_associatedPrimes (K.map g))).subset
    (associatedPrimes.subset_union_of_exact hfbar_inj hfgbar)

/-- Over a commutative Noetherian ring `R`, every finitely generated module is weakly
Laskerian. -/
theorem IsWeaklyLaskerian.of_finite {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] : IsWeaklyLaskerian R M :=
  have := isNoetherian_of_isNoetherianRing_of_finite R M
  isWeaklyLaskerian_of_isNoetherian

private lemma exists_colon_eq_of_isArtinian {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    p.IsMaximal ∧ ∃ y : M, y ≠ 0 ∧ p = (⊥ : Submodule R M).colon {y} := by
  obtain ⟨hp_prime, x, hpx⟩ := hp
  let I : Ideal R := (⊥ : Submodule R M).colon {x}
  have hI_ker : I = LinearMap.ker (LinearMap.toSpanSingleton R M x) := by
    ext r
    simp [I, Submodule.mem_colon_singleton]
  let ι : R ⧸ I →ₗ[R] M := I.liftQ (LinearMap.toSpanSingleton R M x) hI_ker.le
  have hι_inj : Function.Injective ι := LinearMap.ker_eq_bot.mp <|
    Submodule.ker_liftQ_eq_bot I _ hI_ker.le hI_ker.ge
  have : IsArtinian R (R ⧸ I) := isArtinian_of_injective ι hι_inj
  have : IsArtinianRing (R ⧸ I) := isArtinian_of_tower R this
  let q : Ideal (R ⧸ I) := p.map (Ideal.Quotient.mk I)
  have hIp : I ≤ p := hpx ▸ Ideal.le_radical
  have hmem_q : ∀ r : R, Ideal.Quotient.mk I r ∈ q ↔ r ∈ p := fun r ↦ by
    rw [Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
    refine ⟨?_, fun hr ↦ ⟨r, hr, rfl⟩⟩
    rintro ⟨y, hy, hyr⟩
    have hsub : r - y ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      rw [map_sub, hyr, sub_self]
    simpa using p.add_mem (hIp hsub) hy
  have hq_prime : q.IsPrime := by
    refine ⟨fun h1 ↦ hp_prime.ne_top ?_, fun {a b} hab ↦ ?_⟩
    · rw [Ideal.eq_top_iff_one]
      rw [Ideal.eq_top_iff_one, ← map_one (Ideal.Quotient.mk I), hmem_q] at h1
      exact h1
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, hmem_q] at hab
      simp only [hmem_q]
      exact hp_prime.mem_or_mem hab
  have hq_max : q.IsMaximal := IsArtinianRing.isMaximal_of_isPrime q
  have hp_max : p.IsMaximal := by
    have hcomap : q.comap (Ideal.Quotient.mk I) = p := by
      ext r
      exact hmem_q r
    rw [← hcomap]
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hq_le_jac : q ≤ Ring.jacobson (R ⧸ I) := by
    rw [← Ideal.jacobson_bot, Ideal.jacobson, le_sInf_iff]
    intro m ⟨_, hm_max⟩
    have hm_prime : (m.comap (Ideal.Quotient.mk I)).IsPrime :=
      hm_max.isPrime.comap (Ideal.Quotient.mk I)
    have hI_le_m : I ≤ m.comap (Ideal.Quotient.mk I) := fun r hr ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact m.zero_mem
    have hp_le_m : p ≤ m.comap (Ideal.Quotient.mk I) := by
      rw [hpx]
      exact hm_prime.radical_le_iff.mpr hI_le_m
    have hqm : q ≤ m := Ideal.map_le_iff_le_comap.mpr hp_le_m
    exact (hq_max.eq_of_le hm_max.ne_top hqm).le
  obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := R ⧸ I)
  have hp_pow : ∃ k : ℕ, p ^ k ≤ I := by
    refine ⟨m, fun r hr ↦ ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hmem_qm : Ideal.Quotient.mk I r ∈ q ^ m := by
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hr
    have hzero : q ^ m = ⊥ := le_bot_iff.mp ((Ideal.pow_right_mono hq_le_jac m).trans hm.le)
    rwa [hzero, Submodule.mem_bot] at hmem_qm
  classical
  let n := Nat.find hp_pow
  have hn_spec : p ^ n ≤ I := Nat.find_spec hp_pow
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    have htop : (⊤ : Ideal R) ≤ I := by simpa [hn0] using hn_spec
    exact hp_max.ne_top (top_le_iff.mp (htop.trans hIp))
  have hpred : ¬ p ^ (n - 1) ≤ I := Nat.find_min hp_pow (Nat.sub_lt hn_pos Nat.one_pos)
  obtain ⟨a, ha_pow, ha_not⟩ := not_le_iff_exists_mem_notMem.mp hpred
  refine ⟨hp_max, a • x, fun hax ↦ ha_not ?_, ?_⟩
  · simpa [I, Submodule.mem_colon_singleton] using hax
  · have hsub : p ≤ (⊥ : Submodule R M).colon {a • x} := by
      intro r hr
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← mul_smul]
      have hra : r * a ∈ p ^ n := by
        rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul hr ha_pow
      have hraI : r * a ∈ I := hn_spec hra
      simpa [I, Submodule.mem_colon_singleton] using hraI
    have hne_top : (⊥ : Submodule R M).colon {a • x} ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ (⊥ : Submodule R M).colon {a • x} := htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, one_smul, Submodule.mem_bot] at h1
      exact ha_not (by simpa [I, Submodule.mem_colon_singleton] using h1)
    exact hp_max.eq_of_le hne_top hsub

/-- Every Artinian module over an arbitrary commutative ring has only finitely many associated
primes. -/
theorem finite_associatedPrimes_of_isArtinian (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] : (associatedPrimes R M).Finite := by
  classical
  have hdata : ∀ p : associatedPrimes R M,
      p.val.IsMaximal ∧ ∃ y : M, y ≠ 0 ∧ p.val = (⊥ : Submodule R M).colon {y} :=
    fun p ↦ exists_colon_eq_of_isArtinian p.property
  let y : associatedPrimes R M → M := fun p ↦ (hdata p).2.choose
  have hy_ne : ∀ p, y p ≠ 0 := fun p ↦ (hdata p).2.choose_spec.1
  have hy_col : ∀ p, p.val = (⊥ : Submodule R M).colon {y p} := fun p ↦ (hdata p).2.choose_spec.2
  let S : associatedPrimes R M → Submodule R M := fun p ↦ Submodule.span R {y p}
  have hS_indep : iSupIndep S := by
    rw [iSupIndep_def]
    intro p
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro z ⟨hzp, hz⟩
    let U : Submodule R M :=
      { carrier := {w | ∃ F : Finset (associatedPrimes R M), p ∉ F ∧ w ∈ ⨆ q ∈ F, S q}
        zero_mem' := ⟨∅, Finset.notMem_empty p, Submodule.zero_mem _⟩
        add_mem' := fun {a b} ⟨Fa, hpa, ha⟩ ⟨Fb, hpb, hb⟩ ↦
          ⟨Fa ∪ Fb, Finset.notMem_union.mpr ⟨hpa, hpb⟩,
            Submodule.add_mem _
              (le_iff_mem_imp_mem.mp
                (biSup_mono (f := S) fun _ h ↦ Finset.subset_union_left h) ha)
              (le_iff_mem_imp_mem.mp
                (biSup_mono (f := S) fun _ h ↦ Finset.subset_union_right h) hb)⟩
        smul_mem' := fun r {a} ⟨Fa, hpa, ha⟩ ↦ ⟨Fa, hpa, Submodule.smul_mem _ r ha⟩ }
    have hzU : z ∈ U := (Submodule.mem_iSup _).mp hz U fun q ↦ iSup_le fun hqp w hw ↦
      ⟨{q}, Finset.notMem_singleton.mpr hqp.symm,
        Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self q) hw)⟩
    obtain ⟨F, hpF, hzF⟩ := hzU
    have hcop : IsCoprime p.val (⨅ q ∈ F, q.val) := Ideal.isCoprime_biInf fun q hq ↦
      Ideal.isCoprime_iff_sup_eq.mpr
        ((hdata p).1.coprime_of_ne (hdata q).1 fun heq ↦ hpF (Subtype.ext heq.symm ▸ hq))
    obtain ⟨v, hv, u, hu, hvu⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have hvz : v • z = 0 := by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzp
      rw [smul_comm]
      have hv_col : v ∈ (⊥ : Submodule R M).colon {y p} := (hy_col p) ▸ hv
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hv_col
      rw [hv_col, smul_zero]
    have huz : u • z = 0 := by
      have hu_ann : u ∈ (⨆ q ∈ F, S q).annihilator := by
        simp_rw [Submodule.annihilator_iSup]
        refine Ideal.mem_iInf.mpr fun q ↦ Ideal.mem_iInf.mpr fun hq ↦ ?_
        rw [Submodule.mem_annihilator]
        intro w hw
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
        have huq : u ∈ q.val := (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hu q)) hq
        have hu_col : u ∈ (⊥ : Submodule R M).colon {y q} := (hy_col q) ▸ huq
        rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hu_col
        rw [smul_comm, hu_col, smul_zero]
      exact (Submodule.mem_annihilator.mp hu_ann) z hzF
    calc
      z = (1 : R) • z := (one_smul R z).symm
      _ = (v + u) • z := by rw [hvu]
      _ = v • z + u • z := add_smul v u z
      _ = 0 := by rw [hvz, huz, add_zero]
  have hS_ne : ∀ p, S p ≠ ⊥ := fun p hbot ↦ hy_ne p <| by
    have : y p ∈ (⊥ : Submodule R M) := hbot ▸ Submodule.mem_span_singleton_self (y p)
    exact (Submodule.mem_bot R).mp this
  have hfin : Finite (associatedPrimes R M) := WellFoundedLT.finite_of_iSupIndep hS_indep hS_ne
  exact Set.finite_coe_iff.mp hfin

/-- Every Artinian module over an arbitrary commutative ring is weakly Laskerian. -/
theorem IsWeaklyLaskerian.of_isArtinian {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [IsArtinian R M] : IsWeaklyLaskerian R M :=
  fun N ↦ finite_associatedPrimes_of_isArtinian R (M ⧸ N)

/-- Over a commutative Noetherian ring `R`, every minimax module is weakly Laskerian. -/
theorem IsWeaklyLaskerian.of_isMinimax {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] (hM : IsMinimax R M) : IsWeaklyLaskerian R M := by
  obtain ⟨N, hN_fg, hN_art⟩ := hM.exists_fg_isArtinian
  have : Module.Finite R N := Module.Finite.iff_fg.mpr hN_fg
  exact IsWeaklyLaskerian.of_exact (LinearMap.exact_subtype_mkQ N) .of_finite .of_isArtinian

end WeaklyLaskerian

end Module

namespace IsFiniteLength

/-- Extension closure for finite-length modules along a short exact sequence. -/
theorem of_exact {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (hfg : Function.Exact f g) (hM : IsFiniteLength R M)
    (hP : IsFiniteLength R P) : IsFiniteLength R N := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hM hP ⊢
  have := hM.1; have := hM.2; have := hP.1; have := hP.2
  exact ⟨isNoetherian_of_range_eq_ker f g hfg.linearMap_ker_eq.symm,
    isArtinian_of_range_eq_ker f g hfg.linearMap_ker_eq.symm⟩

end IsFiniteLength

/-! ### 2. Serre subcategories in `ModuleCat R` -/

namespace ModuleCat

open CategoryTheory

section Properties

/-- Over a left Noetherian ring `R`, `ModuleCat.isFG R` coincides with
`CategoryTheory.isNoetherianObject`. -/
theorem isFG_eq_isNoetherianObject (R : Type v) [Ring R] [IsNoetherianRing R] :
    (isFG R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) =
      CategoryTheory.isNoetherianObject := by
  ext M
  rw [isFG_iff, ← ObjectProperty.is_iff (P := CategoryTheory.isNoetherianObject)]
  exact ⟨fun _ ↦ (ModuleCat.isNoetherianObject_iff M).mpr inferInstance,
    fun h ↦ have := (ModuleCat.isNoetherianObject_iff M).mp h; inferInstance⟩

/-- Over a left Noetherian ring `R`, finitely generated modules form a Serre subcategory of
`ModuleCat.{u} R`. -/
instance instIsSerreClassIsFG (R : Type v) [Ring R] [IsNoetherianRing R] :
    (isFG R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)).IsSerreClass := by
  rw [isFG_eq_isNoetherianObject]
  exact CategoryTheory.instIsSerreClassIsNoetherianObject_tauCeti

/-- `ModuleCat.isFiniteLength R` is the intersection
`CategoryTheory.isNoetherianObject ⊓ CategoryTheory.isArtinianObject`. -/
theorem isFiniteLength_eq_inf (R : Type v) [Ring R] :
    (isFiniteLength R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) =
      CategoryTheory.isNoetherianObject ⊓ CategoryTheory.isArtinianObject := by
  ext M
  rw [isFiniteLength_iff, isFiniteLength_iff_isNoetherian_isArtinian,
    ObjectProperty.prop_inf_iff,
    ← ObjectProperty.is_iff (P := CategoryTheory.isNoetherianObject),
    ← ObjectProperty.is_iff (P := CategoryTheory.isArtinianObject)]
  exact and_congr (ModuleCat.isNoetherianObject_iff M).symm
    (ModuleCat.isArtinianObject_iff M).symm

/-- Finite-length `R`-modules form a Serre subcategory of `ModuleCat.{u} R`. -/
theorem isSerreClass_isFiniteLength (R : Type v) [Ring R] :
    (isFiniteLength R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)).IsSerreClass where
  prop_of_epi {M N} f _ hM := by
    rw [isFiniteLength_iff] at hM ⊢
    exact IsFiniteLength.of_surjective hM ((ModuleCat.epi_iff_surjective f).mp inferInstance)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [isFiniteLength_iff] at h₁ h₃ ⊢
    exact IsFiniteLength.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact) h₁ h₃

/-- The object property of minimax `R`-modules in `ModuleCat.{u} R`. -/
@[expose]
def isMinimaxProperty (R : Type v) [Ring R] : CategoryTheory.ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ Module.IsMinimax R M

/-- Definitional formula for `ModuleCat.isMinimaxProperty`. -/
theorem isMinimaxProperty_def (R : Type v) [Ring R] :
    (isMinimaxProperty R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) =
      fun (M : ModuleCat.{u} R) ↦ Module.IsMinimax R M := rfl

/-- Characterization of membership in `ModuleCat.isMinimaxProperty`. -/
@[simp, grind =]
theorem isMinimaxProperty_iff {R : Type v} [Ring R] (M : ModuleCat.{u} R) :
    isMinimaxProperty R M ↔ Module.IsMinimax R M := Iff.rfl

/-- Over a left Noetherian ring `R`, minimax `R`-modules form a Serre subcategory of
`ModuleCat.{u} R`. -/
instance instIsSerreClassIsMinimaxProperty (R : Type v) [Ring R] [IsNoetherianRing R] :
    (isMinimaxProperty R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)).IsSerreClass where
  exists_zero := ⟨ModuleCat.of R PUnit.{u + 1}, ModuleCat.isZero_of_subsingleton _,
    Module.IsMinimax.subsingleton⟩
  prop_of_mono f _ hN := by
    rw [isMinimaxProperty_iff] at hN ⊢
    exact Module.IsMinimax.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)
  prop_of_epi f _ hM := by
    rw [isMinimaxProperty_iff] at hM ⊢
    exact Module.IsMinimax.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [isMinimaxProperty_iff] at h₁ h₃ ⊢
    exact Module.IsMinimax.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
      hS.moduleCat_surjective_g

/-- The object property of weakly Laskerian `R`-modules in `ModuleCat.{u} R`. -/
@[expose]
def isWeaklyLaskerianProperty (R : Type v) [CommRing R] :
    CategoryTheory.ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ Module.IsWeaklyLaskerian R M

/-- Definitional formula for `ModuleCat.isWeaklyLaskerianProperty`. -/
theorem isWeaklyLaskerianProperty_def (R : Type v) [CommRing R] :
    (isWeaklyLaskerianProperty R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) =
      fun (M : ModuleCat.{u} R) ↦ Module.IsWeaklyLaskerian R M := rfl

/-- Characterization of membership in `ModuleCat.isWeaklyLaskerianProperty`. -/
@[simp, grind =]
theorem isWeaklyLaskerianProperty_iff {R : Type v} [CommRing R] (M : ModuleCat.{u} R) :
    isWeaklyLaskerianProperty R M ↔ Module.IsWeaklyLaskerian R M := Iff.rfl

/-- Over any commutative ring `R`, weakly Laskerian `R`-modules form a Serre subcategory of
`ModuleCat.{u} R`. -/
instance instIsSerreClassIsWeaklyLaskerianProperty (R : Type v) [CommRing R] :
    (isWeaklyLaskerianProperty R :
      CategoryTheory.ObjectProperty (ModuleCat.{u} R)).IsSerreClass where
  exists_zero := ⟨ModuleCat.of R PUnit.{u + 1}, ModuleCat.isZero_of_subsingleton _,
    Module.isWeaklyLaskerian_of_subsingleton⟩
  prop_of_mono f _ hN := by
    rw [isWeaklyLaskerianProperty_iff] at hN ⊢
    exact Module.IsWeaklyLaskerian.of_injective
      ((ModuleCat.mono_iff_injective f).mp inferInstance) hN
  prop_of_epi f _ hM := by
    rw [isWeaklyLaskerianProperty_iff] at hM ⊢
    exact Module.IsWeaklyLaskerian.of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp inferInstance) hM
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [isWeaklyLaskerianProperty_iff] at h₁ h₃ ⊢
    exact Module.IsWeaklyLaskerian.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact) h₁ h₃

/-- The object property of `R`-modules whose support Krull dimension is at most
`t : WithBot ℕ∞`. -/
@[expose]
def supportDimLeProperty (R : Type v) [CommRing R] (t : WithBot ℕ∞) :
    CategoryTheory.ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ Module.supportDim R M ≤ t

/-- Definitional formula for `ModuleCat.supportDimLeProperty`. -/
theorem supportDimLeProperty_def (R : Type v) [CommRing R] (t : WithBot ℕ∞) :
    (supportDimLeProperty R t : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) =
      fun (M : ModuleCat.{u} R) ↦ Module.supportDim R M ≤ t := rfl

/-- Characterization of membership in `ModuleCat.supportDimLeProperty`. -/
@[simp, grind =]
theorem supportDimLeProperty_iff {R : Type v} [CommRing R] {t : WithBot ℕ∞}
    (M : ModuleCat.{u} R) :
    supportDimLeProperty R t M ↔ Module.supportDim R M ≤ t := Iff.rfl

/-- Monotonicity of `ModuleCat.supportDimLeProperty` in the dimension bound `t`. -/
theorem supportDimLeProperty_mono {R : Type v} [CommRing R] {t₁ t₂ : WithBot ℕ∞} (h : t₁ ≤ t₂) :
    (supportDimLeProperty R t₁ : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      supportDimLeProperty R t₂ :=
  fun _ hM ↦ hM.trans h

/-- For every commutative ring `R` and bound `t : WithBot ℕ∞`, modules with
`Module.supportDim R M ≤ t` form a Serre subcategory of `ModuleCat.{u} R`. -/
instance instIsSerreClassSupportDimLeProperty (R : Type v) [CommRing R] (t : WithBot ℕ∞) :
    (supportDimLeProperty R t :
      CategoryTheory.ObjectProperty (ModuleCat.{u} R)).IsSerreClass where
  exists_zero := ⟨ModuleCat.of R PUnit.{u + 1}, ModuleCat.isZero_of_subsingleton _, by
    rw [supportDimLeProperty_iff, Module.supportDim_eq_bot_of_subsingleton]
    exact bot_le⟩
  prop_of_mono f _ hN := by
    rw [supportDimLeProperty_iff] at hN ⊢
    exact (Module.supportDim_le_of_injective f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance)).trans hN
  prop_of_epi f _ hM := by
    rw [supportDimLeProperty_iff] at hM ⊢
    exact (Module.supportDim_le_of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp inferInstance)).trans hM
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rw [supportDimLeProperty_iff] at h₁ h₃ ⊢
    exact (Module.supportDim_le_max_of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)).trans
      (max_le h₁ h₃)

end Properties

section Hierarchy

/-- Finite-length modules are finitely generated. -/
theorem isFiniteLength_le_isFG (R : Type v) [Ring R] :
    (isFiniteLength R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      isFG R := fun _ hM ↦ by
  rw [isFiniteLength_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hM
  rw [isFG_iff]
  have := hM.1
  exact Module.IsNoetherian.finite R _

/-- Finite-length modules are Artinian. -/
theorem isFiniteLength_le_isArtinianObject (R : Type v) [Ring R] :
    (isFiniteLength R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      CategoryTheory.isArtinianObject :=
  (isFiniteLength_eq_inf R).le.trans inf_le_right

/-- Finitely generated modules are minimax. -/
theorem isFG_le_isMinimaxProperty (R : Type v) [Ring R] :
    (isFG R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      isMinimaxProperty R := fun _ hM ↦ by
  rw [isFG_iff] at hM
  rw [isMinimaxProperty_iff]
  have := hM
  exact Module.IsMinimax.of_finite

/-- Artinian modules are minimax. -/
theorem isArtinianObject_le_isMinimaxProperty (R : Type v) [Ring R] :
    (CategoryTheory.isArtinianObject : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      isMinimaxProperty R := fun M hM ↦ by
  rw [← ObjectProperty.is_iff (P := CategoryTheory.isArtinianObject)] at hM
  rw [isMinimaxProperty_iff]
  have := (ModuleCat.isArtinianObject_iff M).mp hM
  exact Module.IsMinimax.of_isArtinian

/-- Over a commutative Noetherian ring `R`, minimax modules are weakly Laskerian. -/
theorem isMinimaxProperty_le_isWeaklyLaskerianProperty (R : Type v) [CommRing R]
    [IsNoetherianRing R] :
    (isMinimaxProperty R : CategoryTheory.ObjectProperty (ModuleCat.{u} R)) ≤
      isWeaklyLaskerianProperty R := fun _ hM ↦ by
  rw [isMinimaxProperty_iff] at hM
  rw [isWeaklyLaskerianProperty_iff]
  exact Module.IsWeaklyLaskerian.of_isMinimax hM

end Hierarchy

end ModuleCat

/-! ### 3. General finite-filtration membership criterion for Serre subcategories -/

namespace CategoryTheory.ObjectProperty

open Limits

private lemma mono_subobject_ofLE {C : Type*} [Category* C] {A : C}
    {U V : Subobject A} (h : U ≤ V) : Mono (Subobject.ofLE U V h) :=
  mono_of_mono_fac (Subobject.ofLE_arrow h)

private noncomputable def cokernel_ofLE_iso {C : Type*} [Category* C] [Abelian C] {A : C}
    {U₁ U₂ V : Subobject A} (hU : U₁ = U₂) (h₁ : U₁ ≤ V) (h₂ : U₂ ≤ V) :
    cokernel (Subobject.ofLE U₁ V h₁) ≅ cokernel (Subobject.ofLE U₂ V h₂) := by
  subst hU
  exact Iso.refl _

/-- **Finite antitone filtration criterion for Serre classes**: if `P` is a Serre class in an
abelian category `C` and `F : ℤ → Subobject A` is an antitone filtration satisfying `F a = ⊤` and
`F b = ⊥` with `a ≤ b` whose successive quotients `F i / F (i + 1)` lie in `P` for all
`a ≤ i < b`, then `P A` holds. -/
theorem prop_of_antitone_filtration {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] {A : C} (F : ℤ → Subobject A) (hF : Antitone F)
    {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊤) (hb : F b = ⊥)
    (hgrad : ∀ i : ℤ, a ≤ i → i < b →
      P (cokernel (Subobject.ofLE (F (i + 1)) (F i) (hF (by omega))))) : P A := by
  have hstep : ∀ n (hnb : n ≤ b), a ≤ n → P ((F n : Subobject A) : C) := by
    refine Int.leInductionDown (m := b) (motive := fun n _ ↦ a ≤ n → P ((F n : Subobject A) : C))
      ?_ ?_
    · intro _
      exact P.prop_of_isZero (IsZero.of_iso (isZero_zero C)
        (Subobject.isoOfEq (F b) ⊥ hb ≪≫ Subobject.botCoeIsoZero))
    · intro n hnb ih han
      have hFn : P ((F n : Subobject A) : C) := ih (by omega)
      have hle : F n ≤ F (n - 1) := hF (by omega)
      have : Mono (Subobject.ofLE (F n) (F (n - 1)) hle) := mono_subobject_ofLE hle
      let S : ShortComplex C := ShortComplex.mk (Subobject.ofLE (F n) (F (n - 1)) hle)
        (cokernel.π (Subobject.ofLE (F n) (F (n - 1)) hle)) (cokernel.condition _)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
          inferInstance inferInstance
      have hq : P (cokernel (Subobject.ofLE (F n) (F (n - 1)) hle)) :=
        P.prop_of_iso (cokernel_ofLE_iso (congrArg F (show (n - 1) + 1 = n by omega))
          (hF (by omega)) hle) (hgrad (n - 1) han (by omega))
      exact P.prop_X₂_of_shortExact hS hFn hq
  have hFa : P ((F a : Subobject A) : C) := hstep a hab le_rfl
  exact P.prop_of_iso (Subobject.isoOfEq (F a) ⊤ ha ≪≫ asIso (⊤ : Subobject A).arrow) hFa

/-- **Finite monotone filtration criterion for Serre classes**: if `P` is a Serre class in an
abelian category `C` and `F : ℤ → Subobject A` is a monotone filtration satisfying `F a = ⊥` and
`F b = ⊤` with `a ≤ b` whose successive quotients `F (i + 1) / F i` lie in `P` for all
`a ≤ i < b`, then `P A` holds. -/
theorem prop_of_monotone_filtration {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] {A : C} (F : ℤ → Subobject A) (hF : Monotone F)
    {a b : ℤ} (hab : a ≤ b) (ha : F a = ⊥) (hb : F b = ⊤)
    (hgrad : ∀ i : ℤ, a ≤ i → i < b →
      P (cokernel (Subobject.ofLE (F i) (F (i + 1)) (hF (by omega))))) : P A := by
  have hstep : ∀ n (han : a ≤ n), n ≤ b → P ((F n : Subobject A) : C) := by
    refine Int.leInduction (m := a) (motive := fun n _ ↦ n ≤ b → P ((F n : Subobject A) : C))
      ?_ ?_
    · intro _
      exact P.prop_of_isZero (IsZero.of_iso (isZero_zero C)
        (Subobject.isoOfEq (F a) ⊥ ha ≪≫ Subobject.botCoeIsoZero))
    · intro n han ih hn1b
      have hFn : P ((F n : Subobject A) : C) := ih (by omega)
      have hle : F n ≤ F (n + 1) := hF (by omega)
      have : Mono (Subobject.ofLE (F n) (F (n + 1)) hle) := mono_subobject_ofLE hle
      let S : ShortComplex C := ShortComplex.mk (Subobject.ofLE (F n) (F (n + 1)) hle)
        (cokernel.π (Subobject.ofLE (F n) (F (n + 1)) hle)) (cokernel.condition _)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk'
          (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
          inferInstance inferInstance
      have hq : P (cokernel (Subobject.ofLE (F n) (F (n + 1)) hle)) :=
        hgrad n han (by omega)
      exact P.prop_X₂_of_shortExact hS hFn hq
  have hFb : P ((F b : Subobject A) : C) := hstep b hab le_rfl
  exact P.prop_of_iso (Subobject.isoOfEq (F b) ⊤ hb ≪≫ asIso (⊤ : Subobject A).arrow) hFb

end CategoryTheory.ObjectProperty

/-! ### 4. Concrete intended-domain witnesses and strict Serre subcategory separation -/

namespace Module

/-- Over `ℤ`, the nontrivial cyclic module `ZMod 2` has finite length. -/
theorem isFiniteLength_zmod_two : _root_.IsFiniteLength ℤ (ZMod 2) :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_finite ℤ (ZMod 2), isArtinian_of_finite⟩

/-- Over `ℤ`, the regular module `ℤ` is minimax. -/
theorem isMinimax_int_self : IsMinimax ℤ ℤ :=
  .of_finite

/-- Over `ℤ`, the regular module `ℤ` is not Artinian. -/
theorem not_isArtinian_int_self : ¬ IsArtinian ℤ ℤ :=
  (ModuleCat.isArtinianObject_iff (ModuleCat.of ℤ ℤ)).not.mp ModuleCat.not_isArtinianObject_int

/-- Over `ℤ`, the regular module `ℤ` is weakly Laskerian. -/
theorem isWeaklyLaskerian_int_self : IsWeaklyLaskerian ℤ ℤ :=
  isWeaklyLaskerian_of_isNoetherian

/-- The Prüfer `2`-group `Rat.PruferGroup 2` is Artinian over `ℤ`. -/
theorem isArtinian_pruferGroup_two : IsArtinian ℤ (Rat.PruferGroup 2) :=
  (ModuleCat.isArtinianObject_iff _).mp ModuleCat.isArtinianObject_pruferGroup_two

/-- The Prüfer `2`-group `Rat.PruferGroup 2` is minimax over `ℤ`. -/
theorem isMinimax_pruferGroup_two : IsMinimax ℤ (Rat.PruferGroup 2) :=
  have := isArtinian_pruferGroup_two
  .of_isArtinian

/-- The Prüfer `2`-group `Rat.PruferGroup 2` is not finitely generated over `ℤ`. -/
theorem not_finite_pruferGroup_two : ¬ Module.Finite ℤ (Rat.PruferGroup 2) := by
  intro hfin
  have : IsNoetherian ℤ (Rat.PruferGroup 2) := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact ModuleCat.not_isNoetherianObject_pruferGroup_two
    ((ModuleCat.isNoetherianObject_iff _).mpr this)

/-- The Prüfer `2`-group `Rat.PruferGroup 2` is weakly Laskerian over `ℤ`. -/
theorem isWeaklyLaskerian_pruferGroup_two : IsWeaklyLaskerian ℤ (Rat.PruferGroup 2) :=
  have := isArtinian_pruferGroup_two
  .of_isArtinian

/-- Over `ℤ`, `ℤ × Rat.PruferGroup 2` is minimax. -/
theorem isMinimax_int_prod_pruferGroup_two : IsMinimax ℤ (ℤ × Rat.PruferGroup 2) :=
  have := isMinimax_int_self
  have := isMinimax_pruferGroup_two
  IsMinimax.of_exact (Function.Exact.inl_snd (R := ℤ) (M := ℤ) (N := Rat.PruferGroup 2))
    Prod.snd_surjective

/-- Over `ℤ`, `ℤ × Rat.PruferGroup 2` is not finitely generated. -/
theorem not_finite_int_prod_pruferGroup_two : ¬ Module.Finite ℤ (ℤ × Rat.PruferGroup 2) :=
  fun _ ↦ not_finite_pruferGroup_two
    (Module.Finite.of_surjective (LinearMap.snd ℤ ℤ _) Prod.snd_surjective)

/-- Over `ℤ`, `ℤ × Rat.PruferGroup 2` is not Artinian. -/
theorem not_isArtinian_int_prod_pruferGroup_two : ¬ IsArtinian ℤ (ℤ × Rat.PruferGroup 2) :=
  fun _ ↦ not_isArtinian_int_self
    (isArtinian_of_injective (LinearMap.inl ℤ ℤ (Rat.PruferGroup 2))
      fun _ _ h ↦ (Prod.ext_iff.mp h).1)

private theorem not_isArtinian_finsupp_nat (R A : Type*) [Ring R] [AddCommGroup A] [Module R A]
    [Nontrivial A] : ¬ IsArtinian R (ℕ →₀ A) := by
  intro hwf
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  let V : ℕ → Submodule R (ℕ →₀ A) := fun n ↦
    { carrier := {f | ∀ k < n, f k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f g} hf hg k hk ↦ by simp [hf k hk, hg k hk]
      smul_mem' := fun r {f} hf k hk ↦ by simp [hf k hk] }
  refine not_strictAnti_of_wellFoundedLT V (strictAnti_nat_of_succ_lt fun n ↦ ?_)
  refine lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.lt_succ_of_lt hk)) fun heq ↦ ?_
  have hmem : Finsupp.single n a₀ ∈ V n := fun k hk ↦ Finsupp.single_eq_of_ne (Nat.ne_of_lt hk)
  rw [← heq] at hmem
  have hzero : (Finsupp.single n a₀) n = 0 := hmem n (Nat.lt_succ_self n)
  rw [Finsupp.single_eq_same] at hzero
  exact ha₀ hzero

/-- Over any ring `R`, `ℕ →₀ A` is not minimax whenever `A` is nontrivial. -/
theorem not_isMinimax_finsupp_nat (R A : Type*) [Ring R] [AddCommGroup A] [Module R A]
    [Nontrivial A] : ¬ IsMinimax R (ℕ →₀ A) := by
  rintro ⟨⟨N, hN_fg, hN_art⟩⟩
  obtain ⟨S, hS⟩ := hN_fg
  let k : ℕ := (S.biUnion Finsupp.support).sup Nat.succ
  have hS_supp : ∀ s ∈ (S : Set (ℕ →₀ A)), ∀ n ≥ k, s n = 0 := by
    intro s hs n hn
    by_contra hne
    have hn_mem : n ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hn_le : Nat.succ n ≤ k := Finset.le_sup (Finset.mem_biUnion.mpr ⟨s, hs, hn_mem⟩)
    omega
  have hN_supp : ∀ f ∈ N, ∀ n ≥ k, f n = 0 := by
    intro f hf
    have hf' : f ∈ Submodule.span R (S : Set (ℕ →₀ A)) := hS ▸ hf
    refine Submodule.span_induction hS_supp (fun _ _ ↦ rfl) ?_ ?_ hf'
    · intro x y _ _ hx hy n hn
      simp [hx n hn, hy n hn]
    · intro r x _ hx n hn
      simp [hx n hn]
  let shiftAdd : (ℕ →₀ A) →+ (ℕ →₀ A) :=
    Finsupp.comapDomain.addMonoidHom (add_left_injective k)
  let shift : (ℕ →₀ A) →ₗ[R] (ℕ →₀ A) :=
    { toFun := shiftAdd
      map_add' := shiftAdd.map_add
      map_smul' := fun r f ↦ by
        ext n
        rfl }
  have hker : N ≤ LinearMap.ker shift := fun f hf ↦ LinearMap.mem_ker.mpr <| Finsupp.ext fun n ↦
    hN_supp f hf (n + k) (Nat.le_add_left k n)
  have hsurj : Function.Surjective shift := fun g ↦
    ⟨g.mapDomain (· + k), Finsupp.comapDomain_mapDomain (· + k) (add_left_injective k) g⟩
  let q : (ℕ →₀ A) ⧸ N →ₗ[R] (ℕ →₀ A) := N.liftQ shift hker
  have hq_surj : Function.Surjective q := fun g ↦ by
    obtain ⟨f, rfl⟩ := hsurj g
    exact ⟨Submodule.Quotient.mk f, rfl⟩
  exact not_isArtinian_finsupp_nat R A (isArtinian_of_surjective ((ℕ →₀ A) ⧸ N) q hq_surj)

/-- Over `ℤ`, the direct sum `ℕ →₀ ZMod 2` is weakly Laskerian. -/
theorem isWeaklyLaskerian_finsupp_nat_zmod_two : IsWeaklyLaskerian ℤ (ℕ →₀ ZMod 2) := by
  intro N
  have htwo_kill : ∀ q : (ℕ →₀ ZMod 2) ⧸ N, (2 : ℤ) • q = 0 := by
    intro q
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul]
    have hf0 : (2 : ℤ) • f = 0 := by
      ext n
      change (2 : ℤ) • f n = 0
      rw [two_zsmul]
      exact CharTwo.add_self_eq_zero (f n)
    rw [hf0, Submodule.Quotient.mk_zero]
  have hsub : associatedPrimes ℤ ((ℕ →₀ ZMod 2) ⧸ N) ⊆ {Ideal.span {(2 : ℤ)}} := by
    intro P hP
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
    obtain ⟨hP_prime, q, rfl⟩ := hP
    have h2mem : (2 : ℤ) ∈ (⊥ : Submodule ℤ ((ℕ →₀ ZMod 2) ⧸ N)).colon {q} := by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
      exact htwo_kill q
    have hle : Ideal.span {(2 : ℤ)} ≤ (⊥ : Submodule ℤ ((ℕ →₀ ZMod 2) ⧸ N)).colon {q} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2mem)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hmax : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
    exact Set.mem_singleton_iff.mpr (hmax.eq_of_le hP_prime.ne_top hle).symm
  exact (Set.finite_singleton _).subset hsub

/-- Over `ℤ`, the direct sum `ℕ →₀ ZMod 2` is not minimax. -/
theorem not_isMinimax_finsupp_nat_zmod_two : ¬ IsMinimax ℤ (ℕ →₀ ZMod 2) :=
  not_isMinimax_finsupp_nat ℤ (ZMod 2)

/-- Over `ℤ`, the free countable module `ℕ →₀ ℤ` is not weakly Laskerian. -/
theorem not_isWeaklyLaskerian_finsupp_nat_int : ¬ IsWeaklyLaskerian ℤ (ℕ →₀ ℤ) := by
  intro hWL
  let N : Submodule ℤ (ℕ →₀ ℤ) :=
    { carrier := {f | ∀ n : ℕ, n.Prime → (n : ℤ) ∣ f n}
      zero_mem' := fun _ _ ↦ dvd_zero _
      add_mem' := fun {f g} hf hg n hn ↦ dvd_add (hf n hn) (hg n hn)
      smul_mem' := fun r {f} hf n hn ↦ dvd_mul_of_dvd_right (hf n hn) r }
  let assN := associatedPrimes ℤ ((ℕ →₀ ℤ) ⧸ N)
  have hmem : ∀ p : ℕ, p.Prime → Ideal.span {(p : ℤ)} ∈ assN := by
    intro p hp
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := Ideal.span_singleton_prime hp_int.ne_zero
      |>.mpr hp_int
    refine ⟨hp_prime, N.mkQ (Finsupp.single p (1 : ℤ)), ?_⟩
    rw [← hp_prime.radical]
    refine congrArg Ideal.radical ?_
    ext r
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot, Ideal.mem_span_singleton,
      ← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hr n hn ↦ ?_, fun hr ↦ ?_⟩
    · by_cases hnp : n = p
      · subst hnp
        simpa using hr
      · rw [FunLike.coe_smul, Pi.smul_apply, Finsupp.single_eq_of_ne hnp, smul_zero]
        exact dvd_zero _
    · have hdiv := hr p hp
      simpa using hdiv
  let φ : Nat.Primes → Ideal ℤ := fun p ↦ Ideal.span {((p : ℕ) : ℤ)}
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    change Ideal.span {((p : ℕ) : ℤ)} = Ideal.span {((q : ℕ) : ℤ)} at hpq
    have h1 : ((p : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) :=
      Ideal.mem_span_singleton.mp (hpq ▸ Ideal.mem_span_singleton_self _)
    have h2 : ((q : ℕ) : ℤ) ∣ ((p : ℕ) : ℤ) :=
      Ideal.mem_span_singleton.mp (hpq.symm ▸ Ideal.mem_span_singleton_self _)
    exact Subtype.ext (Nat.dvd_antisymm (Int.ofNat_dvd.mp h1) (Int.ofNat_dvd.mp h2))
  have hsub : Set.range φ ⊆ assN := by
    rintro _ ⟨p, rfl⟩
    exact hmem p.val p.property
  have hinf : (Set.range φ).Infinite := Set.infinite_range_of_injective hφ_inj
  exact hinf ((hWL.finite_associatedPrimes N).subset hsub)

/-- Over `ℤ`, the free countable module `ℕ →₀ ℤ` is not minimax. -/
theorem not_isMinimax_finsupp_nat_int : ¬ IsMinimax ℤ (ℕ →₀ ℤ) :=
  not_isMinimax_finsupp_nat ℤ ℤ

/-- Over `ℤ`, the regular module `ℤ` has support Krull dimension `1`. -/
theorem supportDim_int_self : Module.supportDim ℤ ℤ = 1 := by
  rw [Module.supportDim_self_eq_ringKrullDim]
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

/-- Over `ℤ`, the cyclic module `ℤ ⧸ Ideal.span {(2 : ℤ)}` has support Krull dimension `0`. -/
theorem supportDim_int_quotient_two : Module.supportDim ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 :=
  Module.supportDim_quotient_span_natPrime_int Nat.prime_two

end Module

namespace ModuleCat

/-- Strict inclusion `isFiniteLength ℤ < isFG ℤ` in `ModuleCat.{0} ℤ`,
witnessed by `ℤ`. -/
theorem isFiniteLength_lt_isFG_int :
    isFiniteLength.{0, 0} ℤ < isFG.{0, 0} ℤ := by
  refine lt_of_le_of_ne (isFiniteLength_le_isFG ℤ) fun heq ↦ ?_
  have hmem : isFG.{0, 0} ℤ (ModuleCat.of ℤ ℤ) :=
    (isFG_iff _).mpr inferInstance
  rw [← heq, isFiniteLength_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hmem
  exact Module.not_isArtinian_int_self hmem.2

/-- Strict inclusion `isFiniteLength ℤ < CategoryTheory.isArtinianObject` in `ModuleCat.{0} ℤ`,
witnessed by `Rat.PruferGroup 2`. -/
theorem isFiniteLength_lt_isArtinianObject_int :
    isFiniteLength.{0, 0} ℤ <
      (CategoryTheory.isArtinianObject : CategoryTheory.ObjectProperty (ModuleCat.{0} ℤ)) := by
  refine lt_of_le_of_ne (isFiniteLength_le_isArtinianObject ℤ) fun heq ↦ ?_
  have hmem : (CategoryTheory.isArtinianObject :
      CategoryTheory.ObjectProperty (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ (Rat.PruferGroup 2)) :=
    (CategoryTheory.ObjectProperty.is_iff _ _).mp ModuleCat.isArtinianObject_pruferGroup_two
  rw [← heq, isFiniteLength_iff, isFiniteLength_iff_isNoetherian_isArtinian] at hmem
  have := hmem.1
  exact Module.not_finite_pruferGroup_two (Module.IsNoetherian.finite ℤ _)

/-- Strict inclusion `isFG ℤ < isMinimaxProperty ℤ` in `ModuleCat.{0} ℤ`, witnessed
by `Rat.PruferGroup 2`. -/
theorem isFG_lt_isMinimaxProperty_int :
    isFG.{0, 0} ℤ < isMinimaxProperty.{0, 0} ℤ := by
  refine lt_of_le_of_ne (isFG_le_isMinimaxProperty ℤ) fun heq ↦ ?_
  have hmem : isMinimaxProperty.{0, 0} ℤ (ModuleCat.of ℤ (Rat.PruferGroup 2)) :=
    (isMinimaxProperty_iff _).mpr Module.isMinimax_pruferGroup_two
  rw [← heq, isFG_iff] at hmem
  exact Module.not_finite_pruferGroup_two hmem

/-- Strict inclusion `CategoryTheory.isArtinianObject < isMinimaxProperty ℤ` in `ModuleCat.{0} ℤ`,
witnessed by `ℤ`. -/
theorem isArtinianObject_lt_isMinimaxProperty_int :
    (CategoryTheory.isArtinianObject : CategoryTheory.ObjectProperty (ModuleCat.{0} ℤ)) <
      isMinimaxProperty.{0, 0} ℤ := by
  refine lt_of_le_of_ne (isArtinianObject_le_isMinimaxProperty ℤ) fun heq ↦ ?_
  have hmem : isMinimaxProperty.{0, 0} ℤ (ModuleCat.of ℤ ℤ) :=
    (isMinimaxProperty_iff _).mpr Module.isMinimax_int_self
  rw [← heq, ← CategoryTheory.ObjectProperty.is_iff (P := CategoryTheory.isArtinianObject)] at hmem
  exact ModuleCat.not_isArtinianObject_int hmem

/-- Strict inclusion `isMinimaxProperty ℤ < isWeaklyLaskerianProperty ℤ` in `ModuleCat.{0} ℤ`,
witnessed by `ℕ →₀ ZMod 2`. -/
theorem isMinimaxProperty_lt_isWeaklyLaskerianProperty_int :
    isMinimaxProperty.{0, 0} ℤ < isWeaklyLaskerianProperty.{0, 0} ℤ := by
  refine lt_of_le_of_ne (isMinimaxProperty_le_isWeaklyLaskerianProperty ℤ) fun heq ↦ ?_
  have hmem : isWeaklyLaskerianProperty.{0, 0} ℤ (ModuleCat.of ℤ (ℕ →₀ ZMod 2)) :=
    (isWeaklyLaskerianProperty_iff _).mpr Module.isWeaklyLaskerian_finsupp_nat_zmod_two
  rw [← heq, isMinimaxProperty_iff] at hmem
  exact Module.not_isMinimax_finsupp_nat_zmod_two hmem

/-- Strict inclusion `isWeaklyLaskerianProperty ℤ < ⊤` in `ModuleCat.{0} ℤ`, witnessed by
`ℕ →₀ ℤ`. -/
theorem isWeaklyLaskerianProperty_lt_top_int :
    isWeaklyLaskerianProperty.{0, 0} ℤ <
      (⊤ : CategoryTheory.ObjectProperty (ModuleCat.{0} ℤ)) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have hmem : (⊤ : CategoryTheory.ObjectProperty (ModuleCat.{0} ℤ)) (ModuleCat.of ℤ (ℕ →₀ ℤ)) :=
    trivial
  rw [← heq, isWeaklyLaskerianProperty_iff] at hmem
  exact Module.not_isWeaklyLaskerian_finsupp_nat_int hmem

/-- Strict inclusion `supportDimLeProperty ℤ ⊥ < supportDimLeProperty ℤ 0` in `ModuleCat.{0} ℤ`,
witnessed by `ℤ ⧸ Ideal.span {(2 : ℤ)}`. -/
theorem supportDimLeProperty_bot_lt_zero_int :
    supportDimLeProperty.{0, 0} ℤ ⊥ < supportDimLeProperty.{0, 0} ℤ 0 := by
  refine lt_of_le_of_ne (supportDimLeProperty_mono bot_le) fun heq ↦ ?_
  have hmem : supportDimLeProperty.{0, 0} ℤ 0 (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
    rw [supportDimLeProperty_iff, Module.supportDim_int_quotient_two]
  rw [← heq, supportDimLeProperty_iff, Module.supportDim_int_quotient_two] at hmem
  exact absurd hmem (by decide)

/-- Strict inclusion `supportDimLeProperty ℤ 0 < supportDimLeProperty ℤ 1` in `ModuleCat.{0} ℤ`,
witnessed by `ℤ`. -/
theorem supportDimLeProperty_zero_lt_one_int :
    supportDimLeProperty.{0, 0} ℤ 0 < supportDimLeProperty.{0, 0} ℤ 1 := by
  refine lt_of_le_of_ne (supportDimLeProperty_mono zero_le_one) fun heq ↦ ?_
  have hmem : supportDimLeProperty.{0, 0} ℤ 1 (ModuleCat.of ℤ ℤ) := by
    rw [supportDimLeProperty_iff, Module.supportDim_int_self]
  rw [← heq, supportDimLeProperty_iff, Module.supportDim_int_self] at hmem
  exact absurd hmem (by decide)

end ModuleCat

end
