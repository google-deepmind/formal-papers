module

public import TauCeti.NumberTheory.Chebotarev.Density.SplitsCompletely
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.SplitsCompletely
public import TauCeti.NumberTheory.NumberField.SplittingField

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.GaloisGroups.Cubic

/-!
# Splitting Prime Sets and Bauer's Galois Rigidity Theorem

For a finite extension `E / K` of number fields, `NumberField.splittingPrimeSet K E` is the set of
height-one prime ideals `𝔭` of `𝓞 K` that split completely in `E`, meaning that `𝓞 E` has exactly
`[E : K]` prime ideals lying above `𝔭`. By the fundamental ramification–inertia identity, a full
complement of `[E : K]` primes above `𝔭` automatically forces `e = f = 1` at every prime above `𝔭`,
so complete splitting implies unramifiedness unconditionally without discarding any finite set of
exceptional primes.

Inside an ambient finite Galois extension `M / K`, complete-splitting prime sets satisfy exact
lattice, Galois-conjugacy, normal-closure, and Chebotarev density laws:

1. **Identity, tower antitonicity, and `AlgEquiv` invariance**: `splittingPrimeSet K K = Set.univ`,
   `splittingPrimeSet K (⊥ : IntermediateField K M) = Set.univ`, `splittingPrimeSet` is invariant
   under `K`-algebra isomorphisms (`splittingPrimeSet_congr`), and `splittingPrimeSet K E₂ ⊆
   splittingPrimeSet K E₁` in any tower `K → E₁ → E₂` (`splittingPrimeSet_subset_of_tower`,
   `splittingPrimeSet_antitone`).
2. **Exact compositum, conjugate, and normal-closure laws**: for intermediate fields of `M / K`,
   `splittingPrimeSet K ↥(E₁ ⊔ E₂) = splittingPrimeSet K E₁ ∩ splittingPrimeSet K E₂` (and the
   arbitrary join analogue `splittingPrimeSet_iSup`), `splittingPrimeSet K ↥(E.map σ) =
   splittingPrimeSet K E` for `σ ∈ Gal(M / K)`, and
   `splittingPrimeSet K (IntermediateField.normalClosure K E M) = splittingPrimeSet K E`.
3. **Dirichlet density, natural density, and infinitude**: `splittingPrimeSet K E` has both
   Dirichlet density and natural density `1 / [E^{\mathrm{nc}} : K] > 0`, and in particular is
   infinite (`infinite_splittingPrimeSet`).
4. **Bauer's containment criterion, Galois uniqueness, and non-normal sharpness**: `E₁ ≤
   E₂^{\mathrm{nc}}` (equivalently `E₁^{\mathrm{nc}} ≤ E₂^{\mathrm{nc}}`) is equivalent to exact
   inclusion `splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁`, to finiteness of
   `splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`, and to Dirichlet density `0` of that
   difference (`bauer_le_normalClosure_tfae`). When `E₂ / K` is normal, this characterizes `E₁ ≤ E₂`
   (`bauer_le_tfae`); when both `E₁ / K` and `E₂ / K` are normal, `E₁ = E₂` is characterized by
   equality, finite symmetric difference, or Dirichlet-density-zero symmetric difference of
   splitting prime sets (`bauer_eq_tfae`), yielding the base-field criterion `E = ⊥ ↔
   (Set.univ \ splittingPrimeSet K E).Finite`. Finally, in the `S₃` splitting field of
   `X ^ 3 - 2 ∈ ℚ[X]`, two distinct cubic root subfields have identical splitting prime sets while
   being incomparable under inclusion
   (`exists_splittingPrimeSet_eq_and_incomparable_X_pow_three_sub_two`), showing that normality of
   `E₂ / K` in Bauer's theorem is sharp.

## Main declarations

- `NumberField.splittingPrimeSet`, `NumberField.splittingPrimeSet_def`,
  `NumberField.mem_splittingPrimeSet_iff`: the set of height-one primes of `𝓞 K` with `[E : K]`
  primes of `𝓞 E` above them.
- `NumberField.isUnramifiedAt_of_mem_splittingPrimeSet`,
  `NumberField.mem_splittingPrimeSet_iff_of_isGalois`,
  `NumberField.splittingPrimeSet_eq_frobeniusPrimeSet_one`: unramifiedness and Galois Artin-fiber
  identifications for `splittingPrimeSet`.
- `NumberField.splittingPrimeSet_self`, `NumberField.splittingPrimeSet_congr`,
  `NumberField.splittingPrimeSet_bot`, `NumberField.splittingPrimeSet_top`,
  `NumberField.splittingPrimeSet_subset_of_tower`, `NumberField.splittingPrimeSet_antitone`:
  base-field identity, isomorphism invariance, and tower antitonicity.
- `NumberField.splittingPrimeSet_sup`, `NumberField.splittingPrimeSet_iSup`,
  `NumberField.splittingPrimeSet_map`, `NumberField.splittingPrimeSet_normalClosure`: exact
  compositum, Galois-conjugate, and normal-closure set equalities.
- `NumberField.hasDirichletDensity_splittingPrimeSet`,
  `NumberField.hasNaturalDensity_splittingPrimeSet`,
  `NumberField.hasDirichletDensity_splittingPrimeSet_of_isGalois`,
  `NumberField.hasNaturalDensity_splittingPrimeSet_of_isGalois`,
  `NumberField.infinite_splittingPrimeSet`, `NumberField.splittingPrimeSet_nonempty`: Dirichlet and
  natural densities `1 / [E^{\mathrm{nc}} : K]` and infinitude of `splittingPrimeSet`.
- `NumberField.bauer_le_normalClosure_tfae`, `NumberField.bauer_le_normalClosure_iff_subset`,
  `NumberField.bauer_le_normalClosure_iff_sdiff_finite`,
  `NumberField.bauer_le_normalClosure_iff_hasDirichletDensity_sdiff_zero`,
  `NumberField.bauer_normalClosure_le_normalClosure_iff_subset`: general normal-closure Bauer
  criterion.
- `NumberField.bauer_le_tfae`, `NumberField.bauer_le_iff_subset`,
  `NumberField.bauer_le_iff_sdiff_finite`,
  `NumberField.bauer_le_iff_hasDirichletDensity_sdiff_zero`: Bauer's theorem when `E₂ / K` is
  normal.
- `NumberField.bauer_eq_tfae`, `NumberField.bauer_eq_iff_eq`,
  `NumberField.bauer_eq_iff_symmDiff_finite`,
  `NumberField.bauer_eq_iff_hasDirichletDensity_symmDiff_zero`,
  `NumberField.bauer_eq_bot_iff_sdiff_univ_finite`,
  `NumberField.bauer_eq_bot_iff_compl_finite`: uniqueness of normal extensions and base-field
  characterization via splitting primes.
- `NumberField.exists_splittingPrimeSet_eq_and_incomparable_X_pow_three_sub_two`,
  `NumberField.splittingPrimeSet_X_pow_three_sub_two_ne_univ`,
  `NumberField.splittingPrimeSet_X_pow_three_sub_two_ne_empty`: sharpness witness in the `S₃`
  splitting field of `X ^ 3 - 2` over `ℚ` and nontrivial non-vacuity witnesses.
-/

public section

open IsDedekindDomain (HeightOneSpectrum)
open IntermediateField Polynomial
open scoped NumberField symmDiff

namespace NumberField

/-! ### Complete-splitting prime set and basic tower/isomorphism laws -/

section Defs

/-- The **complete-splitting prime set** of a field extension `E / K`: the set of height-one prime
ideals `𝔭` of `𝓞 K` above which `𝓞 E` has `[E : K]` prime ideals. In a finite extension of number
fields `E / K` (`[NumberField K] [NumberField E]`), `[E : K]` is finite and `𝓞 K`, `𝓞 E` are
Dedekind domains. -/
def splittingPrimeSet (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E}

/-- Explicit set-builder characterization of `NumberField.splittingPrimeSet`. -/
theorem splittingPrimeSet_def (K E : Type*) [Field K] [Field E] [Algebra K E] :
    splittingPrimeSet K E = {𝔭 | (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E} := by
  rfl

/-- Membership characterization for `NumberField.splittingPrimeSet`: `𝔭 ∈ splittingPrimeSet K E`
if and only if `𝓞 E` has `[E : K]` prime ideals lying over `𝔭`. -/
@[simp, grind =]
theorem mem_splittingPrimeSet_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ splittingPrimeSet K E ↔ (𝔭.asIdeal.primesOver (𝓞 E)).ncard = Module.finrank K E :=
  (Iff.rfl)

/-- Every prime ideal of `𝓞 E` lying over a prime `𝔭 ∈ splittingPrimeSet K E` is unramified over
`𝓞 K`, with no Galois hypothesis required. -/
theorem isUnramifiedAt_of_mem_splittingPrimeSet {K E : Type*} [Field K]
    [Field E] [NumberField E] [Algebra K E] {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : 𝔭 ∈ splittingPrimeSet K E) (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank 𝔭.asIdeal h𝔭 Q

end Defs

section GaloisCriterion

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- In a finite Galois extension `L / K` of number fields, a height-one prime `𝔭` of `𝓞 K` lies in
`splittingPrimeSet K L` if and only if its common ramification index and inertia degree in `𝓞 L`
are both `1`. -/
theorem mem_splittingPrimeSet_iff_of_isGalois {𝔭 : HeightOneSpectrum (𝓞 K)} :
    𝔭 ∈ splittingPrimeSet K L ↔
      𝔭.asIdeal.ramificationIdxIn (𝓞 L) = 1 ∧ 𝔭.asIdeal.inertiaDegIn (𝓞 L) = 1 :=
  ncard_primesOver_eq_finrank_iff_of_isGalois K L 𝔭.asIdeal

variable (K L) in
/-- In a finite Galois extension `L / K` of number fields, `splittingPrimeSet K L` coincides on the
nose with the identity Artin fiber `Chebotarev.frobeniusPrimeSet K L 1`. -/
theorem splittingPrimeSet_eq_frobeniusPrimeSet_one :
    splittingPrimeSet K L = Chebotarev.frobeniusPrimeSet K L 1 :=
  (Chebotarev.frobeniusPrimeSet_one_eq_setOf_ncard_primesOver_eq_finrank (K := K) (L := L)).symm

variable (K L) in
/-- In a finite Galois extension `L / K` of number fields, `splittingPrimeSet K L` has Dirichlet
density `1 / [L : K]`. -/
theorem hasDirichletDensity_splittingPrimeSet_of_isGalois :
    NumberField.Set.HasDirichletDensity (splittingPrimeSet K L) (1 / (Module.finrank K L : ℝ)) := by
  rw [splittingPrimeSet_eq_frobeniusPrimeSet_one]
  exact Chebotarev.hasDirichletDensity_frobeniusPrimeSet_one K L

variable (K L) in
/-- In a finite Galois extension `L / K` of number fields, `splittingPrimeSet K L` has natural
density `1 / [L : K]`. -/
theorem hasNaturalDensity_splittingPrimeSet_of_isGalois :
    NumberField.Set.HasNaturalDensity (splittingPrimeSet K L) (1 / (Module.finrank K L : ℝ)) := by
  rw [splittingPrimeSet_eq_frobeniusPrimeSet_one]
  exact Chebotarev.hasNaturalDensity_frobeniusPrimeSet_one K L

end GaloisCriterion

section TowerAndCongr

/-- Every height-one prime ideal of `𝓞 K` splits completely in the trivial extension `K / K`. -/
@[simp]
theorem splittingPrimeSet_self (K : Type*) [Field K] :
    splittingPrimeSet K K = Set.univ := by
  ext 𝔭
  simp only [mem_splittingPrimeSet_iff, Module.finrank_self, Set.mem_univ, iff_true]
  have hset : 𝔭.asIdeal.primesOver (𝓞 K) = {𝔭.asIdeal} := by
    ext Q
    simp only [Ideal.primesOver, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _⟩ ↦ ?_, fun hQ ↦ ?_⟩
    · ext x
      exact (Q.mem_of_liesOver 𝔭.asIdeal x).symm
    · subst hQ
      exact ⟨inferInstance, ⟨by ext x; rfl⟩⟩
  exact hset ▸ Set.ncard_singleton 𝔭.asIdeal

/-- Complete-splitting prime sets over `K` are invariant under `K`-algebra isomorphisms. -/
theorem splittingPrimeSet_congr {K L₁ L₂ : Type*} [Field K]
    [Field L₁] [Algebra K L₁] [Field L₂] [Algebra K L₂]
    (e : L₁ ≃ₐ[K] L₂) : splittingPrimeSet K L₁ = splittingPrimeSet K L₂ := by
  let φ : 𝓞 L₁ ≃ₐ[𝓞 K] 𝓞 L₂ := RingOfIntegers.mapAlgEquiv e
  ext 𝔭
  simp only [mem_splittingPrimeSet_iff, e.toLinearEquiv.finrank_eq]
  have hinj : Function.Injective (Ideal.comap (φ : 𝓞 L₁ →+* 𝓞 L₂)) := fun I J hIJ ↦ by
    ext x
    have hmem := SetLike.ext_iff.mp hIJ (φ.symm x)
    simpa [Ideal.mem_comap] using hmem
  have himg : 𝔭.asIdeal.primesOver (𝓞 L₁) =
      Ideal.comap (φ : 𝓞 L₁ →+* 𝓞 L₂) '' (𝔭.asIdeal.primesOver (𝓞 L₂)) := by
    ext Q
    simp only [Set.mem_image]
    refine ⟨fun ⟨_, _⟩ ↦ ⟨Ideal.comap (φ.symm : 𝓞 L₂ →+* 𝓞 L₁) Q,
        ⟨Ideal.IsPrime.comap _, Ideal.comap_liesOver Q 𝔭.asIdeal φ.symm.toAlgHom⟩, ?_⟩,
      fun ⟨R, ⟨_, _⟩, hQR⟩ ↦ ?_⟩
    · ext x
      simp [Ideal.mem_comap]
    · subst hQR
      exact ⟨Ideal.IsPrime.comap _, Ideal.comap_liesOver R 𝔭.asIdeal φ.toAlgHom⟩
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- Every height-one prime of `𝓞 K` splits completely in the bottom intermediate field `⊥`. -/
@[simp]
theorem splittingPrimeSet_bot (K M : Type*) [Field K] [Field M] [Algebra K M] :
    splittingPrimeSet K (⊥ : IntermediateField K M) = Set.univ := by
  rw [splittingPrimeSet_congr (IntermediateField.botEquiv K M), splittingPrimeSet_self]

/-- Complete splitting in the top intermediate field `⊤ : IntermediateField K M` agrees with
complete splitting in `M`. -/
@[simp]
theorem splittingPrimeSet_top (K M : Type*) [Field K] [Field M] [Algebra K M] :
    splittingPrimeSet K (⊤ : IntermediateField K M) = splittingPrimeSet K M :=
  splittingPrimeSet_congr IntermediateField.topEquiv

/-- In any tower `K → E₁ → E₂` of number fields, every prime of `𝓞 K` that splits completely in
`E₂` also splits completely in `E₁`. -/
theorem splittingPrimeSet_subset_of_tower (K E₁ E₂ : Type*) [Field K] [NumberField K]
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    [Algebra K E₁] [Algebra E₁ E₂] [Algebra K E₂] [IsScalarTower K E₁ E₂] :
    splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁ := by
  intro 𝔭 h𝔭
  rw [mem_splittingPrimeSet_iff] at h𝔭 ⊢
  have h𝔭' : (𝔭.asIdeal.primesOver (𝓞 E₂)).ncard = Module.finrank (𝓞 K) (𝓞 E₂) :=
    h𝔭.trans (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E₂) E₂)
  have h1 : (𝔭.asIdeal.primesOver (𝓞 E₁)).ncard = Module.finrank (𝓞 K) (𝓞 E₁) := by
    rw [Ideal.ncard_primesOver_eq_finrank_iff_forall_ramificationIdx_eq_one_and_inertiaDeg_eq_one]
    intro P ⟨_, _⟩
    obtain ⟨⟨Q, _, _⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 E₂)))
    have : Q.LiesOver 𝔭.asIdeal := Ideal.LiesOver.trans Q P 𝔭.asIdeal
    obtain ⟨heQ, hfQ⟩ :=
      Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
        𝔭.asIdeal Q h𝔭'
    have he : P.ramificationIdx (𝓞 K) * Q.ramificationIdx (𝓞 E₁) = 1 := by
      rw [← Ideal.ramificationIdx_tower P Q]
      exact heQ
    have hf : P.inertiaDeg (𝓞 K) * Q.inertiaDeg (𝓞 E₁) = 1 := by
      rw [← Ideal.inertiaDeg_tower P Q]
      exact hfQ
    exact ⟨(mul_eq_one.mp he).1, (mul_eq_one.mp hf).1⟩
  exact h1.trans (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E₁) E₁).symm

/-- Inclusion of intermediate fields reverses complete-splitting prime sets: if `E₁ ≤ E₂`, then
`splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁`. -/
theorem splittingPrimeSet_antitone {K M : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M] {E₁ E₂ : IntermediateField K M} (h : E₁ ≤ E₂) :
    splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁ := by
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact splittingPrimeSet_subset_of_tower K E₁ E₂

end TowerAndCongr

/-! ### Lattice, conjugacy, and Chebotarev density laws in a Galois ambient extension -/

section LatticeAndDensity

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra K M] [IsGalois K M]

/-- For intermediate fields `E₁, E₂` of a finite Galois extension `M / K` of number fields, a
prime splits completely in `E₁ ⊔ E₂` if and only if it splits completely in both `E₁` and `E₂`. -/
@[simp]
theorem splittingPrimeSet_sup (E₁ E₂ : IntermediateField K M) :
    splittingPrimeSet K ↥(E₁ ⊔ E₂) = splittingPrimeSet K E₁ ∩ splittingPrimeSet K E₂ := by
  ext 𝔭
  exact Ideal.ncard_primesOver_sup_eq_finrank_iff 𝔭.asIdeal E₁ E₂

/-- For any family `E` of intermediate fields of a finite Galois extension `M / K` of number
fields, complete splitting in `⨆ i, E i` equals the intersection of complete splitting in each
`E i`. -/
@[simp]
theorem splittingPrimeSet_iSup {ι : Sort*} (E : ι → IntermediateField K M) :
    splittingPrimeSet K ↥(⨆ i, E i) = ⋂ i, splittingPrimeSet K (E i) := by
  ext 𝔭
  simpa using Ideal.ncard_primesOver_iSup_eq_finrank_iff 𝔭.asIdeal E

/-- Galois-conjugate intermediate fields of `M / K` have identical complete-splitting prime sets. -/
@[simp]
theorem splittingPrimeSet_map (E : IntermediateField K M) (σ : M ≃ₐ[K] M) :
    splittingPrimeSet K ↥(E.map (σ : M →ₐ[K] M)) = splittingPrimeSet K E := by
  ext 𝔭
  exact Ideal.ncard_primesOver_map_eq_finrank_iff 𝔭.asIdeal E σ

/-- An intermediate field `E` of `M / K` and its normal closure in `M` have the exact same
complete-splitting prime set. -/
@[simp]
theorem splittingPrimeSet_normalClosure (E : IntermediateField K M) :
    splittingPrimeSet K (normalClosure K E M) = splittingPrimeSet K E := by
  ext 𝔭
  exact Ideal.ncard_primesOver_normalClosure_eq_finrank_iff 𝔭.asIdeal E

/-- For an intermediate field `E` of a finite Galois extension `M / K` of number fields,
`splittingPrimeSet K E` has Dirichlet density `1 / [normalClosure K E M : K]`. -/
theorem hasDirichletDensity_splittingPrimeSet (E : IntermediateField K M) :
    NumberField.Set.HasDirichletDensity (splittingPrimeSet K E)
      (1 / (Module.finrank K (normalClosure K E M) : ℝ)) :=
  Chebotarev.hasDirichletDensity_setOf_ncard_primesOver_eq_finrank E

/-- For an intermediate field `E` of a finite Galois extension `M / K` of number fields,
`splittingPrimeSet K E` has natural density `1 / [normalClosure K E M : K]`. -/
theorem hasNaturalDensity_splittingPrimeSet (E : IntermediateField K M) :
    NumberField.Set.HasNaturalDensity (splittingPrimeSet K E)
      (1 / (Module.finrank K (normalClosure K E M) : ℝ)) :=
  Chebotarev.hasNaturalDensity_setOf_ncard_primesOver_eq_finrank E

/-- For every intermediate field `E` of a finite Galois extension `M / K` of number fields,
infinitely many height-one prime ideals of `𝓞 K` split completely in `E`. -/
theorem infinite_splittingPrimeSet (E : IntermediateField K M) :
    (splittingPrimeSet K E).Infinite := by
  have hpos : (0 : ℝ) < 1 / (Module.finrank K (normalClosure K E M) : ℝ) := by
    have : 0 < Module.finrank K (normalClosure K E M) := Module.finrank_pos
    positivity
  exact (hasDirichletDensity_splittingPrimeSet E).infinite hpos.ne'

/-- In particular, `splittingPrimeSet K E` is nonempty for every intermediate field `E` of
`M / K`. -/
theorem splittingPrimeSet_nonempty (E : IntermediateField K M) :
    (splittingPrimeSet K E).Nonempty :=
  (infinite_splittingPrimeSet E).nonempty

/-! ### Bauer's splitting containment and Galois uniqueness theorems -/

private theorem le_normalClosure_of_hasDirichletDensity_sdiff_zero
    {E₁ E₂ : IntermediateField K M}
    (h : NumberField.Set.HasDirichletDensity
      (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0) :
    E₁ ≤ normalClosure K E₂ M := by
  set N₁ := normalClosure K E₁ M
  set N₂ := normalClosure K E₂ M
  set N := N₁ ⊔ N₂
  have hN_normal : Normal K N := IntermediateField.normal_sup K M N₁ N₂
  have hncN : normalClosure K N M = N := normalClosure_of_normal N
  have hinter : splittingPrimeSet K E₁ ∩ splittingPrimeSet K E₂ = splittingPrimeSet K N := by
    rw [splittingPrimeSet_sup, splittingPrimeSet_normalClosure, splittingPrimeSet_normalClosure]
  have hdN : NumberField.Set.HasDirichletDensity (splittingPrimeSet K N)
      (1 / (Module.finrank K N : ℝ)) := by
    have hd := hasDirichletDensity_splittingPrimeSet N
    rwa [hncN] at hd
  have hdN₂ : NumberField.Set.HasDirichletDensity (splittingPrimeSet K E₂)
      (1 / (Module.finrank K N₂ : ℝ)) :=
    hasDirichletDensity_splittingPrimeSet E₂
  have hdisj : Disjoint (splittingPrimeSet K N)
      (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) := by
    rw [← hinter]
    exact Set.disjoint_of_subset_left Set.inter_subset_left disjoint_sdiff_self_right
  have hunion : splittingPrimeSet K N ∪ (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) =
      splittingPrimeSet K E₂ := by
    rw [← hinter, Set.inter_comm]
    exact Set.inter_union_sdiff _ _
  have hd_sum : NumberField.Set.HasDirichletDensity (splittingPrimeSet K E₂)
      (1 / (Module.finrank K N : ℝ) + 0) := by
    rw [← hunion]
    exact hdN.union h hdisj
  rw [add_zero] at hd_sum
  have heq_dens : (1 : ℝ) / (Module.finrank K N : ℝ) = 1 / (Module.finrank K N₂ : ℝ) :=
    hd_sum.unique hdN₂
  have hcast_eq : (Module.finrank K N : ℝ) = (Module.finrank K N₂ : ℝ) := by
    rwa [one_div, one_div, inv_inj] at heq_dens
  have hfin_eq : Module.finrank K N₂ = Module.finrank K N :=
    Nat.cast_injective hcast_eq.symm
  have hN_eq : N₂ = N := IntermediateField.eq_of_le_of_finrank_eq le_sup_right hfin_eq
  exact (le_normalClosure E₁).trans (le_sup_left.trans hN_eq.symm.le)

/-- **General normal-closure Bauer criterion (`List.TFAE`)**: for intermediate fields `E₁, E₂` of a
finite Galois extension `M / K` of number fields, containment `E₁ ≤ normalClosure K E₂ M` (and
equivalently `normalClosure K E₁ M ≤ normalClosure K E₂ M`) is equivalent to exact inclusion
`splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁`, finiteness of
`splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`, and Dirichlet density zero of
`splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`. -/
theorem bauer_le_normalClosure_tfae (E₁ E₂ : IntermediateField K M) :
    [E₁ ≤ normalClosure K E₂ M,
      normalClosure K E₁ M ≤ normalClosure K E₂ M,
      splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁,
      (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁).Finite,
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0].TFAE := by
  tfae_have 1 ↔ 2 := normalClosure_le_iff_of_normal.symm
  tfae_have 1 → 3 := fun h ↦ by
    rw [← splittingPrimeSet_normalClosure E₂]
    exact splittingPrimeSet_antitone h
  tfae_have 3 → 4 := fun h ↦ by
    rw [Set.sdiff_eq_empty.mpr h]
    exact Set.finite_empty
  tfae_have 4 → 5 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 5 → 1 := le_normalClosure_of_hasDirichletDensity_sdiff_zero
  tfae_finish

/-- Normal-closure Bauer containment via exact inclusion of splitting prime sets. -/
theorem bauer_le_normalClosure_iff_subset (E₁ E₂ : IntermediateField K M) :
    E₁ ≤ normalClosure K E₂ M ↔ splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁ :=
  (bauer_le_normalClosure_tfae E₁ E₂).out 1 3

/-- Normal-closure Bauer containment between normal closures via exact inclusion of splitting prime
sets. -/
theorem bauer_normalClosure_le_normalClosure_iff_subset (E₁ E₂ : IntermediateField K M) :
    normalClosure K E₁ M ≤ normalClosure K E₂ M ↔
      splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁ :=
  (bauer_le_normalClosure_tfae E₁ E₂).out 2 3

/-- Normal-closure Bauer containment via finiteness of
`splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`. -/
theorem bauer_le_normalClosure_iff_sdiff_finite (E₁ E₂ : IntermediateField K M) :
    E₁ ≤ normalClosure K E₂ M ↔ (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁).Finite :=
  (bauer_le_normalClosure_tfae E₁ E₂).out 1 4

/-- Normal-closure Bauer containment via Dirichlet density zero of
`splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`. -/
theorem bauer_le_normalClosure_iff_hasDirichletDensity_sdiff_zero
    (E₁ E₂ : IntermediateField K M) :
    E₁ ≤ normalClosure K E₂ M ↔
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0 :=
  (bauer_le_normalClosure_tfae E₁ E₂).out 1 5

/-- **Bauer's theorem (`List.TFAE`)**: when `E₂ / K` is normal inside a finite Galois extension
`M / K` of number fields, `E₁ ≤ E₂` is equivalent to `splittingPrimeSet K E₂ ⊆
splittingPrimeSet K E₁`, to finiteness of `splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`, and to
Dirichlet density zero of `splittingPrimeSet K E₂ \ splittingPrimeSet K E₁`. -/
theorem bauer_le_tfae (E₁ E₂ : IntermediateField K M) [Normal K E₂] :
    [E₁ ≤ E₂,
      splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁,
      (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁).Finite,
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0].TFAE := by
  have hnc : normalClosure K E₂ M = E₂ := normalClosure_of_normal E₂
  tfae_have 1 ↔ 2 := by
    have h := bauer_le_normalClosure_iff_subset E₁ E₂
    rwa [hnc] at h
  tfae_have 2 → 3 := fun h ↦ by
    rw [Set.sdiff_eq_empty.mpr h]
    exact Set.finite_empty
  tfae_have 3 → 4 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 4 → 1 := fun h ↦ by
    rw [← hnc]
    exact le_normalClosure_of_hasDirichletDensity_sdiff_zero h
  tfae_finish

/-- **Bauer's containment theorem (exact inclusion form)**: for `[Normal K E₂]`, `E₁ ≤ E₂` holds if
and only if `splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁`. -/
theorem bauer_le_iff_subset (E₁ E₂ : IntermediateField K M) [Normal K E₂] :
    E₁ ≤ E₂ ↔ splittingPrimeSet K E₂ ⊆ splittingPrimeSet K E₁ :=
  (bauer_le_tfae E₁ E₂).out 1 2

/-- **Bauer's containment theorem (finite-exception form)**: for `[Normal K E₂]`, `E₁ ≤ E₂` holds
if and only if `splittingPrimeSet K E₂ \ splittingPrimeSet K E₁` is finite. -/
theorem bauer_le_iff_sdiff_finite (E₁ E₂ : IntermediateField K M) [Normal K E₂] :
    E₁ ≤ E₂ ↔ (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁).Finite :=
  (bauer_le_tfae E₁ E₂).out 1 3

/-- **Bauer's containment theorem (Dirichlet-density-zero form)**: for `[Normal K E₂]`, `E₁ ≤ E₂`
holds if and only if `splittingPrimeSet K E₂ \ splittingPrimeSet K E₁` has Dirichlet density `0`. -/
theorem bauer_le_iff_hasDirichletDensity_sdiff_zero (E₁ E₂ : IntermediateField K M)
    [Normal K E₂] :
    E₁ ≤ E₂ ↔
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0 :=
  (bauer_le_tfae E₁ E₂).out 1 4

/-- **Uniqueness of Galois extensions by splitting primes (`List.TFAE`)**: for normal intermediate
fields `E₁, E₂` of `M / K`, equality `E₁ = E₂` is equivalent to equality of complete-splitting
prime sets, finiteness of their symmetric difference, and Dirichlet density zero of their symmetric
difference. -/
theorem bauer_eq_tfae (E₁ E₂ : IntermediateField K M) [Normal K E₁] [Normal K E₂] :
    [E₁ = E₂,
      splittingPrimeSet K E₁ = splittingPrimeSet K E₂,
      (splittingPrimeSet K E₁ ∆ splittingPrimeSet K E₂).Finite,
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₁ ∆ splittingPrimeSet K E₂) 0].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by rw [h]
  tfae_have 2 → 3 := fun h ↦ by
    rw [h, symmDiff_self, Set.bot_eq_empty]
    exact Set.finite_empty
  tfae_have 3 → 4 := NumberField.Set.hasDirichletDensity_of_finite
  tfae_have 4 → 1 := fun h ↦ by
    have h12 : NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁) 0 :=
      h.zero_of_subset (by rw [Set.symmDiff_def]; exact Set.subset_union_right)
    have h21 : NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₁ \ splittingPrimeSet K E₂) 0 :=
      h.zero_of_subset (by rw [Set.symmDiff_def]; exact Set.subset_union_left)
    exact le_antisymm
      ((bauer_le_iff_hasDirichletDensity_sdiff_zero E₁ E₂).mpr h12)
      ((bauer_le_iff_hasDirichletDensity_sdiff_zero E₂ E₁).mpr h21)
  tfae_finish

/-- Normal intermediate fields of `M / K` are uniquely determined by their complete-splitting prime
sets. -/
theorem bauer_eq_iff_eq (E₁ E₂ : IntermediateField K M) [Normal K E₁] [Normal K E₂] :
    E₁ = E₂ ↔ splittingPrimeSet K E₁ = splittingPrimeSet K E₂ :=
  (bauer_eq_tfae E₁ E₂).out 1 2

/-- Normal intermediate fields of `M / K` coincide if and only if the symmetric difference of their
complete-splitting prime sets is finite. -/
theorem bauer_eq_iff_symmDiff_finite (E₁ E₂ : IntermediateField K M)
    [Normal K E₁] [Normal K E₂] :
    E₁ = E₂ ↔ (splittingPrimeSet K E₁ ∆ splittingPrimeSet K E₂).Finite :=
  (bauer_eq_tfae E₁ E₂).out 1 3

/-- Normal intermediate fields of `M / K` coincide if and only if the symmetric difference of their
complete-splitting prime sets has Dirichlet density `0`. -/
theorem bauer_eq_iff_hasDirichletDensity_symmDiff_zero (E₁ E₂ : IntermediateField K M)
    [Normal K E₁] [Normal K E₂] :
    E₁ = E₂ ↔
      NumberField.Set.HasDirichletDensity
        (splittingPrimeSet K E₁ ∆ splittingPrimeSet K E₂) 0 :=
  (bauer_eq_tfae E₁ E₂).out 1 4

/-- An intermediate field `E` of `M / K` equals the base field `⊥` if and only if
`Set.univ \ splittingPrimeSet K E` is finite (since `⊥ / K` is automatically normal). -/
theorem bauer_eq_bot_iff_sdiff_univ_finite (E : IntermediateField K M) :
    E = ⊥ ↔ (Set.univ \ splittingPrimeSet K E).Finite := by
  have : Normal K (⊥ : IntermediateField K M) :=
    Normal.of_algEquiv (IntermediateField.botEquiv K M).symm
  rw [← le_bot_iff, bauer_le_iff_sdiff_finite E ⊥, splittingPrimeSet_bot]

/-- An intermediate field `E` of `M / K` equals the base field `⊥` if and only if all but
finitely many height-one prime ideals of `𝓞 K` split completely in `E`. -/
theorem bauer_eq_bot_iff_compl_finite (E : IntermediateField K M) :
    E = ⊥ ↔ {𝔭 : HeightOneSpectrum (𝓞 K) | 𝔭 ∉ splittingPrimeSet K E}.Finite := by
  rw [bauer_eq_bot_iff_sdiff_univ_finite]
  have hset : Set.univ \ splittingPrimeSet K E = {𝔭 | 𝔭 ∉ splittingPrimeSet K E} := by
    ext 𝔭
    simp
  rw [hset]

end LatticeAndDensity

/-! ### Sharpness without normality and nontrivial witnesses in `SplittingField (X ^ 3 - 2)` -/

section CubicSharpness

/-- **Sharpness of normality in Bauer's containment theorem**: in the `S₃` splitting field `M` of
`X ^ 3 - 2 ∈ ℚ[X]`, there exist intermediate fields `E₁, E₂` of `M / ℚ` having identical
complete-splitting prime sets `splittingPrimeSet ℚ E₂ = splittingPrimeSet ℚ E₁` while `¬ (E₁ ≤ E₂)`
and `¬ (E₂ ≤ E₁)`. -/
theorem exists_splittingPrimeSet_eq_and_incomparable_X_pow_three_sub_two :
    let M := (X ^ 3 - 2 : ℚ[X]).SplittingField
    ∃ E₁ E₂ : IntermediateField ℚ M,
      splittingPrimeSet ℚ E₂ = splittingPrimeSet ℚ E₁ ∧ ¬ (E₁ ≤ E₂) ∧ ¬ (E₂ ≤ E₁) := by
  let f : ℚ[X] := X ^ 3 - 2
  let M := f.SplittingField
  have hirr : Irreducible f := TauCeti.irreducible_X_pow_three_sub_two
  have hsep : f.Separable := hirr.separable
  have : IsGalois ℚ M := IsGalois.of_separable_splitting_field hsep
  have hcard : Fintype.card (f.rootSet M) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hsep (SplittingField.splits f)]
    dsimp [f]; compute_degree; norm_num
  obtain ⟨⟨α₁, hα₁⟩, ⟨α₂, hα₂⟩, hne_sub⟩ :=
    Fintype.exists_pair_of_one_lt_card (by rw [hcard]; norm_num)
  have hne : α₁ ≠ α₂ := fun h ↦ hne_sub (Subtype.ext h)
  let E₁ : IntermediateField ℚ M := ℚ⟮α₁⟯
  let E₂ : IntermediateField ℚ M := ℚ⟮α₂⟯
  have hmin₁ : minpoly ℚ α₁ = f :=
    (minpoly.eq_of_irreducible_of_monic hirr (Polynomial.mem_rootSet.mp hα₁).2
      (by dsimp [f]; monicity; norm_num)).symm
  have hmin₂ : minpoly ℚ α₂ = f :=
    (minpoly.eq_of_irreducible_of_monic hirr (Polynomial.mem_rootSet.mp hα₂).2
      (by dsimp [f]; monicity; norm_num)).symm
  have hint₁ : IsIntegral ℚ α₁ := Algebra.IsIntegral.isIntegral α₁
  have hint₂ : IsIntegral ℚ α₂ := Algebra.IsIntegral.isIntegral α₂
  have hdegf : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hfin₁ : Module.finrank ℚ E₁ = 3 := by
    rw [IntermediateField.adjoin.finrank hint₁, hmin₁, hdegf]
  have hfin₂ : Module.finrank ℚ E₂ = 3 := by
    rw [IntermediateField.adjoin.finrank hint₂, hmin₂, hdegf]
  have hfinM : Module.finrank ℚ M = 6 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact TauCeti.natCard_gal_X_pow_three_sub_two
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic α₂)
    (by rw [hmin₂]; exact (Polynomial.mem_rootSet.mp hα₁).2)
  have hmap : E₁.map (σ : M →ₐ[ℚ] M) = E₂ := by
    change (IntermediateField.adjoin ℚ ({α₁} : Set M)).map (σ : M →ₐ[ℚ] M) =
      IntermediateField.adjoin ℚ ({α₂} : Set M)
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact congrArg (IntermediateField.adjoin ℚ) (congrArg singleton hσ)
  have hspl : splittingPrimeSet ℚ E₂ = splittingPrimeSet ℚ E₁ := by
    rw [← hmap, splittingPrimeSet_map]
  have hcube : ∀ {x : M}, x ∈ f.rootSet M → x ^ 3 = 2 := fun {x} hx ↦ by
    have h := (Polynomial.mem_rootSet_X_pow_sub_C (F := ℚ) (a := 2) (n := 3) (by norm_num)).mp
      (by simpa only [f, map_ofNat] using hx)
    simpa only [map_ofNat] using h
  have hnot_eq : E₁ ≠ E₂ := fun heq ↦ by
    have hm₁ : α₁ ∈ E₁ := IntermediateField.mem_adjoin_simple_self ℚ α₁
    have hm₂ : α₂ ∈ E₁ := heq.symm ▸ IntermediateField.mem_adjoin_simple_self ℚ α₂
    have htop : IntermediateField.adjoin ℚ (f.rootSet M) = ⊤ :=
      (isSplittingField_iff_intermediateField.mp inferInstance).2
    have hall : f.rootSet M ⊆ (E₁ : Set M) := fun γ hγ ↦ by
      have hpow₁ := hcube hα₁
      have hpow₂ := hcube hα₂
      have hpowγ := hcube hγ
      have hsub : (α₁ - α₂) * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) = 0 := by
        calc (α₁ - α₂) * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) = α₁ ^ 3 - α₂ ^ 3 := by ring
          _ = 2 - 2 := by rw [hpow₁, hpow₂]
          _ = 0 := sub_self 2
      have hsum_sq : α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2 = 0 :=
        (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      by_cases hγ1 : γ = α₁
      · exact hγ1 ▸ hm₁
      · by_cases hγ2 : γ = α₂
        · exact hγ2 ▸ hm₂
        · have hsubγ : (γ - α₁) * (γ ^ 2 + γ * α₁ + α₁ ^ 2) = 0 := by
            calc (γ - α₁) * (γ ^ 2 + γ * α₁ + α₁ ^ 2) = γ ^ 3 - α₁ ^ 3 := by ring
              _ = 2 - 2 := by rw [hpowγ, hpow₁]
              _ = 0 := sub_self 2
          have hsumγ : γ ^ 2 + γ * α₁ + α₁ ^ 2 = 0 :=
            (mul_eq_zero.mp hsubγ).resolve_left (sub_ne_zero.mpr hγ1)
          have hdiff : (γ - α₂) * (γ + α₁ + α₂) = 0 := by
            calc (γ - α₂) * (γ + α₁ + α₂)
                = (γ ^ 2 + γ * α₁ + α₁ ^ 2) - (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) := by ring
              _ = 0 - 0 := by rw [hsumγ, hsum_sq]
              _ = 0 := sub_self 0
          have hsum0 : γ + α₁ + α₂ = 0 :=
            (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hγ2)
          have hγ_eq : γ = -α₁ - α₂ := by linear_combination hsum0
          rw [hγ_eq]
          exact E₁.sub_mem (E₁.neg_mem hm₁) hm₂
    have hE₁_top : E₁ = ⊤ := top_unique (htop ▸ IntermediateField.adjoin_le_iff.mpr hall)
    have hdeg_top : Module.finrank ℚ E₁ = 6 := by
      rw [hE₁_top]
      exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans hfinM
    omega
  exact ⟨E₁, E₂, hspl,
    fun h12 ↦ hnot_eq (IntermediateField.eq_of_le_of_finrank_eq h12 (hfin₁.trans hfin₂.symm)),
    fun h21 ↦ hnot_eq (IntermediateField.eq_of_le_of_finrank_eq h21 (hfin₂.trans hfin₁.symm)).symm⟩

/-- Non-vacuity witness: in the degree-`6` splitting field of `X ^ 3 - 2` over `ℚ`, the
complete-splitting prime set is a proper subset of `Set.univ` (in fact its complement is
infinite). -/
theorem splittingPrimeSet_X_pow_three_sub_two_ne_univ :
    splittingPrimeSet ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField ≠ Set.univ := by
  let f : ℚ[X] := X ^ 3 - 2
  let M := f.SplittingField
  have : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  have : Normal ℚ (⊤ : IntermediateField ℚ M) :=
    Normal.of_algEquiv IntermediateField.topEquiv.symm
  intro huniv
  have htop_eq_bot : (⊤ : IntermediateField ℚ M) = ⊥ := by
    rw [bauer_eq_iff_eq (⊤ : IntermediateField ℚ M) ⊥, splittingPrimeSet_top, splittingPrimeSet_bot]
    exact huniv
  have hfin_top : Module.finrank ℚ (⊤ : IntermediateField ℚ M) = 6 :=
    IntermediateField.topEquiv.toLinearEquiv.finrank_eq.trans <| by
      rw [← IsGalois.card_aut_eq_finrank]
      exact TauCeti.natCard_gal_X_pow_three_sub_two
  have hfin_bot : Module.finrank ℚ (⊥ : IntermediateField ℚ M) = 1 :=
    (IntermediateField.botEquiv ℚ M).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  rw [htop_eq_bot] at hfin_top
  omega

/-- Non-vacuity witness: in the splitting field of `X ^ 3 - 2` over `ℚ`, the complete-splitting
prime set is nonempty (in fact infinite). -/
theorem splittingPrimeSet_X_pow_three_sub_two_ne_empty :
    splittingPrimeSet ℚ (X ^ 3 - 2 : ℚ[X]).SplittingField ≠ ∅ := by
  let f : ℚ[X] := X ^ 3 - 2
  let M := f.SplittingField
  have : IsGalois ℚ M :=
    IsGalois.of_separable_splitting_field TauCeti.irreducible_X_pow_three_sub_two.separable
  rw [← splittingPrimeSet_top ℚ M]
  exact (splittingPrimeSet_nonempty (⊤ : IntermediateField ℚ M)).ne_empty

end CubicSharpness

end NumberField
