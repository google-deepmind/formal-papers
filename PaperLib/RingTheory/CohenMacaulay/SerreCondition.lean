module

public import PaperLib.RingTheory.Gorenstein.MaximalCohenMacaulay

import PaperLib.RingTheory.Gorenstein.MCMCategory
import Mathlib.RingTheory.Int.Basic
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.Localization
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.SerreCondition.Localization

/-!
# Ambient Ring-Dimension Serre Condition `(S_n)`

`TauCeti.RingTheory.SerreCondition.Basic` defines the Stacks Project (Tag 031P) Serre condition
`(S_n)` for an `R`-module `M`: `min n (dim Supp M_p) ≤ depth_{R_p}(M_p)` for all primes `p` of
`R`, under which `(S_1)` means `Ass(M) = Min(Ann(M))` (no embedded primes).

By contrast, Bruns–Herzog, Leuschke–Wiegand, and Kosaka–Takahashi–Tanigawa use the **ambient
ring-dimension** Serre condition `(S_n)`: `min n (dim R_p) ≤ depth_{R_p}(M_p)` for all primes `p`
of `R`, under which `(S_1)` means `Ass(M) ⊆ Min(R)`. Over the regular module `R` itself the two
conditions coincide (`dim Supp R_p = dim R_p`). Over a general module `M`, the ambient condition is
strictly stronger: `ZMod 2` over `ℤ` satisfies `Module.SatisfiesSerreS 1 ℤ (ZMod 2)` yet fails
`Module.SatisfiesAmbientSerreS 1 ℤ (ZMod 2)`.

## Main declarations

* `Module.SatisfiesAmbientSerreS`, `Module.satisfiesAmbientSerreS_def`,
  `Module.satisfiesAmbientSerreS_iff`, `Module.satisfiesAmbientSerreS_iff_height`,
  `Module.satisfiesAmbientSerreS_zero`, `Module.satisfiesAmbientSerreS_of_subsingleton`,
  `Module.SatisfiesAmbientSerreS.mono`, `LinearEquiv.satisfiesAmbientSerreS_iff`,
  `Module.satisfiesAmbientSerreS_prod_iff`, `Module.SatisfiesAmbientSerreS.prod`.
* `Module.SatisfiesAmbientSerreS.satisfiesSerreS`, `Module.satisfiesAmbientSerreS_self_iff`,
  `Module.satisfiesAmbientSerreS_self_iff_satisfiesSerreS`,
  `Module.SatisfiesAmbientSerreS.localization_self`, `IsRegularRing.satisfiesAmbientSerreS`.
* `Module.satisfiesAmbientSerreS_one_iff`,
  `Module.forall_satisfiesAmbientSerreS_iff_forall_isMaximalCohenMacaulay`,
  `Module.IsMaximalCohenMacaulay.satisfiesAmbientSerreS_one`,
  `Module.satisfiesAmbientSerreS_one_iff_isMaximalCohenMacaulay`,
  `Module.IsMaximalCohenMacaulay.localizedModule`,
  `Module.IsMaximalCohenMacaulay.satisfiesAmbientSerreS`.
* `Module.satisfiesAmbientSerreS_int_self`, `Module.satisfiesSerreS_one_zmod_two`,
  `Module.not_satisfiesAmbientSerreS_one_zmod_two`.

## References

* Cinzia Casagrande, *Fano 4-folds with $b_2>12$ are products of surfaces*, arXiv:2301.11953
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

open IsLocalRing

namespace Module

section Basic

variable (n : ℕ) (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` satisfies the *ambient ring-dimension Serre condition* `(S_n)` if for every
prime `p` of `R`, `min n (dim R_p) ≤ depth_{R_p}(M_p)`. Unlike `Module.SatisfiesSerreS` (Stacks
Tag 031P, using `dim Supp M_p`), this compares `depth M_p` against the ambient Krull dimension
`dim R_p`. Since the zero module has depth `⊤`, primes outside `Supp M` impose no constraint. -/
def SatisfiesAmbientSerreS : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
      (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
        WithBot ℕ∞)

variable {n R M}

/-- Definitional expansion of `Module.SatisfiesAmbientSerreS`. -/
theorem satisfiesAmbientSerreS_def :
    SatisfiesAmbientSerreS n R M =
      ∀ (p : Ideal R) [p.IsPrime],
        min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
          (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
            WithBot ℕ∞) := rfl

/-- Unfolds `Module.SatisfiesAmbientSerreS`. -/
@[grind =]
theorem satisfiesAmbientSerreS_iff :
    SatisfiesAmbientSerreS n R M ↔
      ∀ (p : Ideal R) [p.IsPrime],
        min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
          (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
            WithBot ℕ∞) := Iff.rfl

/-- Reformulates `Module.SatisfiesAmbientSerreS` in terms of prime heights `p.height`. -/
theorem satisfiesAmbientSerreS_iff_height :
    SatisfiesAmbientSerreS n R M ↔
      ∀ (p : Ideal R) [p.IsPrime],
        min (n : WithBot ℕ∞) (p.height : WithBot ℕ∞) ≤
          (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) :
            WithBot ℕ∞) := by
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]

/-- Every module satisfies the ambient Serre condition `(S_0)`. -/
@[simp]
theorem satisfiesAmbientSerreS_zero : SatisfiesAmbientSerreS 0 R M := fun _ _ ↦
  (min_le_left _ _).trans (by exact_mod_cast zero_le)

/-- Every subsingleton (zero) module satisfies the ambient Serre condition `(S_n)` for all `n`. -/
@[simp]
theorem satisfiesAmbientSerreS_of_subsingleton [Subsingleton M] :
    SatisfiesAmbientSerreS n R M := fun _ _ ↦ by
  rw [depth_eq_top_of_subsingleton]; exact le_top

/-- The ambient Serre condition `(S_n)` implies `(S_m)` for `m ≤ n`. -/
theorem SatisfiesAmbientSerreS.mono {m : ℕ} (h : SatisfiesAmbientSerreS n R M) (hmn : m ≤ n) :
    SatisfiesAmbientSerreS m R M := fun p _ ↦
  (min_le_min_right _ (by exact_mod_cast hmn)).trans (h p)

/-- Ambient `(S_n)` implies the Stacks condition `Module.SatisfiesSerreS n R M`, since
`dim Supp M_p ≤ dim R_p` at every prime `p`. -/
theorem SatisfiesAmbientSerreS.satisfiesSerreS (h : SatisfiesAmbientSerreS n R M) :
    SatisfiesSerreS n R M :=
  satisfiesSerreS_iff.2 fun p _ ↦
    (min_le_min_left _ (supportDim_le_ringKrullDim (Localization.AtPrime p)
      (LocalizedModule p.primeCompl M))).trans (h p)

/-- For the regular module `R`, ambient `(S_n)` compares `min n (dim R_p)` with `depth R_p`. -/
theorem satisfiesAmbientSerreS_self_iff :
    SatisfiesAmbientSerreS n R R ↔
      ∀ (p : Ideal R) [p.IsPrime],
        min (n : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
          (depth (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p)) :
            WithBot ℕ∞) := by
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  rw [depth_eq_of_linearEquiv (LocalizedModule.equivLocalization p.primeCompl)]

/-- For the regular module `R`, ambient `(S_n)` coincides with `Module.SatisfiesSerreS n R R`. -/
theorem satisfiesAmbientSerreS_self_iff_satisfiesSerreS :
    SatisfiesAmbientSerreS n R R ↔ SatisfiesSerreS n R R :=
  satisfiesAmbientSerreS_self_iff.trans satisfiesSerreS_self_iff.symm

/-- Ambient Serre condition `(S_n)` for a ring passes to arbitrary localizations. -/
theorem SatisfiesAmbientSerreS.localization_self
    (h : SatisfiesAmbientSerreS n R R) (T : Submonoid R) (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization T S] : SatisfiesAmbientSerreS n S S :=
  satisfiesAmbientSerreS_self_iff_satisfiesSerreS.mpr
    ((satisfiesAmbientSerreS_self_iff_satisfiesSerreS.mp h).localization T S
      (Algebra.linearMap R S))

end Basic

end Module

/-- A regular ring satisfies the ambient Serre condition `(S_n)` for every `n`. -/
theorem IsRegularRing.satisfiesAmbientSerreS {R : Type u} [CommRing R] [IsRegularRing R]
    (n : ℕ) : Module.SatisfiesAmbientSerreS n R R :=
  Module.satisfiesAmbientSerreS_self_iff_satisfiesSerreS.mpr (IsRegularRing.satisfiesSerreS n)

section EquivAndProd

private noncomputable def localizedLinearEquiv {R : Type u} [CommRing R] (S : Submonoid R)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N :=
  LinearEquiv.ofLinearMap (LocalizedModule.map S e.toLinearMap)
    (LocalizedModule.map S e.symm.toLinearMap)
    (by rw [← LocalizedModule.map_comp]; simp) (by rw [← LocalizedModule.map_comp]; simp)

/-- Ambient `(S_n)` is invariant under `R`-linear equivalence across universes. -/
theorem LinearEquiv.satisfiesAmbientSerreS_iff {n : ℕ} {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Module.SatisfiesAmbientSerreS n R M ↔ Module.SatisfiesAmbientSerreS n R N := by
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_
  rw [depth_eq_of_linearEquiv (localizedLinearEquiv p.primeCompl e)]

private noncomputable def localizedProdEquiv {R : Type u} [CommRing R] (S : Submonoid R)
    (M N : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    LocalizedModule S (M × N) ≃ₗ[Localization S] LocalizedModule S M × LocalizedModule S N :=
  LinearEquiv.ofLinearMap
    ((LocalizedModule.map S (LinearMap.fst R M N)).prod
      (LocalizedModule.map S (LinearMap.snd R M N)))
    (LinearMap.coprod (LocalizedModule.map S (LinearMap.inl R M N))
      (LocalizedModule.map S (LinearMap.inr R M N)))
    (LinearMap.ext fun ⟨x, y⟩ ↦ by
      have step : ∀ {A : Type v} [AddCommGroup A] [Module R A] (f : M × N →ₗ[R] A),
          LocalizedModule.map S f
              (LocalizedModule.map S (LinearMap.inl R M N) x +
                LocalizedModule.map S (LinearMap.inr R M N) y) =
            LocalizedModule.map S (f ∘ₗ LinearMap.inl R M N) x +
              LocalizedModule.map S (f ∘ₗ LinearMap.inr R M N) y := fun f ↦ by
        rw [map_add, ← LinearMap.comp_apply, ← LocalizedModule.map_comp,
          ← LinearMap.comp_apply, ← LocalizedModule.map_comp]
      exact Prod.ext
        ((step (LinearMap.fst R M N)).trans (by
          change LocalizedModule.map S LinearMap.id x + LocalizedModule.map S 0 y = x; simp))
        ((step (LinearMap.snd R M N)).trans (by
          change LocalizedModule.map S 0 x + LocalizedModule.map S LinearMap.id y = y; simp)))
    (LinearMap.ext fun x ↦ by
      induction x using LocalizedModule.induction_on with
      | h mn s =>
        change LocalizedModule.map S (LinearMap.inl R M N)
            (LocalizedModule.map S (LinearMap.fst R M N) (LocalizedModule.mk mn s)) +
          LocalizedModule.map S (LinearMap.inr R M N)
            (LocalizedModule.map S (LinearMap.snd R M N) (LocalizedModule.mk mn s)) =
          LocalizedModule.mk mn s
        simp only [LocalizedModule.map_mk, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.inl_apply, LinearMap.inr_apply]
        have hs (p : M × N) : LocalizedModule.mk p s =
            Localization.mk 1 s • LocalizedModule.mkLinearMap S (M × N) p := by
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
        rw [hs (mn.1, 0), hs (0, mn.2), hs mn, ← smul_add, ← map_add]; simp)

/-- Over any commutative ring `R`, `M × N` satisfies ambient `(S_n)` iff both `M` and `N` do. -/
@[grind =]
theorem Module.satisfiesAmbientSerreS_prod_iff {n : ℕ} {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Module.SatisfiesAmbientSerreS n R (M × N) ↔
      Module.SatisfiesAmbientSerreS n R M ∧ Module.SatisfiesAmbientSerreS n R N := by
  simp only [Module.satisfiesAmbientSerreS_iff]
  have h (p : Ideal R) [p.IsPrime] :
      depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl (M × N))) =
        min (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)))
            (depth (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl N))) := by
    rw [depth_eq_of_linearEquiv (localizedProdEquiv p.primeCompl M N), depth_prod]
  refine ⟨fun hp ↦ ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩, fun ⟨hM, hN⟩ p _ ↦ ?_⟩
  · have := hp p; rw [h p, WithBot.coe_min, le_min_iff] at this; exact this.1
  · have := hp p; rw [h p, WithBot.coe_min, le_min_iff] at this; exact this.2
  · rw [h p, WithBot.coe_min, le_min_iff]; exact ⟨hM p, hN p⟩

/-- Binary product of modules satisfying ambient `(S_n)` satisfies ambient `(S_n)`. -/
theorem Module.SatisfiesAmbientSerreS.prod {n : ℕ} {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hM : Module.SatisfiesAmbientSerreS n R M) (hN : Module.SatisfiesAmbientSerreS n R N) :
    Module.SatisfiesAmbientSerreS n R (M × N) :=
  Module.satisfiesAmbientSerreS_prod_iff.mpr ⟨hM, hN⟩

end EquivAndProd

namespace Module

section Noetherian

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- **Characterization of ambient `(S_1)`**: over a Noetherian ring `R`, an `R`-module `M`
satisfies the ambient Serre condition `(S_1)` if and only if every associated prime of `M` is a
minimal prime of `R`. -/
theorem satisfiesAmbientSerreS_one_iff :
    SatisfiesAmbientSerreS 1 R M ↔ associatedPrimes R M ⊆ minimalPrimes R := by
  rw [satisfiesAmbientSerreS_iff_height]
  refine ⟨fun h p hp ↦ ?_, fun h p _ ↦ ?_⟩
  · have := hp.isPrime
    have h1 := h p
    rw [(Ideal.FG.depth_localizedModule_eq_zero_iff (IsNoetherian.noetherian p)).2 hp,
      WithBot.coe_zero, min_le_iff] at h1
    have hht : p.height ≤ 0 := by exact_mod_cast h1.resolve_left (by decide)
    exact Ideal.height_eq_zero_iff.1 (le_antisymm hht zero_le)
  · by_cases hp : p ∈ associatedPrimes R M
    · rw [Ideal.height_eq_zero_iff.2 (h hp)]
      exact (min_le_right _ _).trans (by exact_mod_cast zero_le)
    · refine (min_le_left _ _).trans ?_
      exact_mod_cast (Ideal.FG.one_le_depth_localizedModule_iff (IsNoetherian.noetherian p)).2 hp

/-- A finite module `M` over a Noetherian ring `R` satisfies ambient `(S_n)` for every `n` if and
only if its localization `M_p` at every prime `p` is maximal Cohen–Macaulay over `R_p`. -/
theorem forall_satisfiesAmbientSerreS_iff_forall_isMaximalCohenMacaulay [Module.Finite R M] :
    (∀ n, SatisfiesAmbientSerreS n R M) ↔
      ∀ (p : Ideal R) [p.IsPrime],
        IsMaximalCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  refine ⟨fun h p _ ↦ isMaximalCohenMacaulay_iff.mpr ?_,
    fun h n p _ ↦ (min_le_right _ _).trans (h p).ringKrullDim_le_depth⟩
  refine ⟨Module.Finite.of_isLocalizedModule p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M), ?_⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime (I := p))
  have hdim : ringKrullDim (Localization.AtPrime p) = (k : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), ← hk]; rfl
  simpa [hdim] using h k p

end Noetherian

section LocalMCM

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- Every maximal Cohen–Macaulay module over a Noetherian local ring `R` satisfies the ambient
Serre condition `(S_1)`. -/
theorem IsMaximalCohenMacaulay.satisfiesAmbientSerreS_one (h : IsMaximalCohenMacaulay R M) :
    SatisfiesAmbientSerreS 1 R M :=
  satisfiesAmbientSerreS_one_iff.2 h.associatedPrimes_subset_minimalPrimes

/-- Over a Noetherian local ring `R` with `ringKrullDim R ≤ 1`, a finite `R`-module `M` satisfies
the ambient Serre condition `(S_1)` if and only if `M` is maximal Cohen–Macaulay. -/
theorem satisfiesAmbientSerreS_one_iff_isMaximalCohenMacaulay [Module.Finite R M]
    (hdim : ringKrullDim R ≤ 1) :
    SatisfiesAmbientSerreS 1 R M ↔ IsMaximalCohenMacaulay R M := by
  refine ⟨fun h ↦ isMaximalCohenMacaulay_iff.mpr ⟨inferInstance, ?_⟩,
    IsMaximalCohenMacaulay.satisfiesAmbientSerreS_one⟩
  by_cases hm : maximalIdeal R ∈ minimalPrimes R
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, Ideal.height_eq_zero_iff.2 hm]
    exact_mod_cast zero_le
  · have hmass : maximalIdeal R ∉ associatedPrimes R M :=
      fun hmem ↦ hm (satisfiesAmbientSerreS_one_iff.1 h hmem)
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hpos : 1 ≤ depth (ModuleCat.of R M) := Order.one_le_iff_ne_zero.2 <|
      mt hfg.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.1 hmass
    exact hdim.trans (by exact_mod_cast hpos)

end LocalMCM

section CohenMacaulayLocalMCM

variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]

/-- Over a Cohen–Macaulay local ring `R`, the localization `M_p` of a maximal Cohen–Macaulay
module `M` at any prime `p` is maximal Cohen–Macaulay over `R_p`. -/
theorem IsMaximalCohenMacaulay.localizedModule (h : IsMaximalCohenMacaulay R M)
    (p : Ideal R) [p.IsPrime] :
    IsMaximalCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) := by
  have := h.finite
  refine isMaximalCohenMacaulay_iff.mpr ⟨Module.Finite.of_isLocalizedModule p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M), ?_⟩
  rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl M) with _ | _
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
    (annihilator_le_of_mem_support (p := ⟨p, ‹_›⟩) (mem_support_iff.2 ‹_›))
  have hqass := associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M hq
  have := hq.1.1
  have hdisj : Disjoint (p.primeCompl : Set R) q :=
    Set.disjoint_left.2 fun _ hx hxq ↦ hx (hqp hxq)
  set Q : Ideal (Localization.AtPrime p) := q.map (algebraMap R (Localization.AtPrime p))
  have hQ_under : Q.under R = q := IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj
  have hQass : IsAssociatedPrime Q (LocalizedModule p.primeCompl M) :=
    associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M) Q
      (by rwa [← Ideal.under_def, hQ_under])
  have := hQass.isPrime
  have hQht : Q.height = 0 := by
    rw [← IsLocalization.height_under p.primeCompl Q, hQ_under]
    exact Ideal.height_eq_zero_iff.2 (h.associatedPrimes_subset_minimalPrimes hqass)
  have hdim_eq : ringKrullDim (Localization.AtPrime p ⧸ Q) =
      ringKrullDim (Localization.AtPrime p) := by
    simpa [hQht] using (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p
      |>.height_add_ringKrullDim_quotient Q)
  rw [(h.isCohenMacaulay.localizedModule p).depth_eq, ← hdim_eq]
  exact hQass.ringKrullDim_quotient_le_supportDim

/-- Over a Cohen–Macaulay local ring `R`, every maximal Cohen–Macaulay module `M` satisfies the
ambient Serre condition `(S_n)` for every `n : ℕ`. -/
theorem IsMaximalCohenMacaulay.satisfiesAmbientSerreS (h : IsMaximalCohenMacaulay R M) (n : ℕ) :
    SatisfiesAmbientSerreS n R M :=
  have := h.finite
  forall_satisfiesAmbientSerreS_iff_forall_isMaximalCohenMacaulay.2
    (fun p _ ↦ h.localizedModule p) n

end CohenMacaulayLocalMCM

section Witnesses

private lemma annihilator_int_zmod_two : annihilator ℤ (ZMod 2) = Ideal.span {(2 : ℤ)} := by
  ext z
  simp only [mem_annihilator, Ideal.mem_span_singleton, zsmul_eq_mul]
  exact ⟨fun hz ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).1 (by simpa using hz 1),
    fun ⟨k, hk⟩ x ↦ by
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [hk, Int.cast_mul, h2, zero_mul, zero_mul]⟩

private lemma isMaximal_span_two_int : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    ((Int.prime_iff_natAbs_prime (k := (2 : ℤ))).2 Nat.prime_two).irreducible

/-- **Positive witness**: `ℤ` satisfies the ambient Serre condition `(S_n)` over itself for every
`n : ℕ`. -/
theorem satisfiesAmbientSerreS_int_self (n : ℕ) : SatisfiesAmbientSerreS n ℤ ℤ :=
  IsRegularRing.satisfiesAmbientSerreS n

/-- **Separation witness (Stacks 031P holds)**: `ZMod 2` over `ℤ` satisfies `SatisfiesSerreS 1 ℤ
(ZMod 2)`, because `Ass_ℤ(ZMod 2) = {(2)} = Min(Ann_ℤ(ZMod 2))`. -/
theorem satisfiesSerreS_one_zmod_two : SatisfiesSerreS 1 ℤ (ZMod 2) := by
  rw [satisfiesSerreS_one_iff]
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes ℤ (ZMod 2))
  have hmax := isMaximal_span_two_int
  have hle : Ideal.span {(2 : ℤ)} ≤ p := annihilator_int_zmod_two ▸
    (Submodule.annihilator_top (R := ℤ) (M := ZMod 2) ▸ hp.annihilator_le)
  rw [← hmax.eq_of_le hp.isPrime.ne_top hle, annihilator_int_zmod_two]
  exact ⟨⟨hmax.isPrime, le_rfl⟩, fun _ ⟨_, hq⟩ _ ↦ hq⟩

/-- **Separation witness (ambient `(S_1)` fails)**: `ZMod 2` over `ℤ` fails the ambient Serre
condition `SatisfiesAmbientSerreS 1 ℤ (ZMod 2)`, because `(2) ∈ Ass_ℤ(ZMod 2) \ Min(ℤ)`. -/
theorem not_satisfiesAmbientSerreS_one_zmod_two : ¬ SatisfiesAmbientSerreS 1 ℤ (ZMod 2) := by
  rw [satisfiesAmbientSerreS_one_iff]
  intro hsub
  have hmax := isMaximal_span_two_int
  have hmin : Ideal.span {(2 : ℤ)} ∈ (annihilator ℤ (ZMod 2)).minimalPrimes := by
    rw [annihilator_int_zmod_two]
    exact ⟨⟨hmax.isPrime, le_rfl⟩, fun _ ⟨_, hle⟩ _ ↦ hle⟩
  have hmem : Ideal.span {(2 : ℤ)} ∈ minimalPrimes ℤ :=
    hsub (associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes ℤ (ZMod 2) hmin)
  rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hmem
  have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hmem ▸ Ideal.mem_span_singleton_self (2 : ℤ)
  simp at h2

end Witnesses

end Module
