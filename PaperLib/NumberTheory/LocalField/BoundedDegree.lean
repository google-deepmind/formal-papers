module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.LocalField.MassFormula.Main
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.IntermediateField

import TauCeti.FieldTheory.Kummer.Extension

/-!
# Finiteness of Bounded-Degree $p$-adic Extensions and Compactness of Integer Slices

For any nonarchimedean local field `K`, Krasner's finiteness theorem asserts that there are only
finitely many extensions of `K` of a fixed degree `n ≥ 1` inside a separable closure whenever
`(n : K) ≠ 0` (in particular, for every `n ≥ 1` when `CharZero K`), whereas equal-characteristic
local fields have infinitely many extensions of degree `n` whenever `ringChar K ∣ n`.

Specializing to `ℚ_[p]` and its algebraic closure `AlgebraicClosure ℚ_[p]`, every bounded-degree
subset `E ⊆ AlgebraicClosure ℚ_[p]` lies inside a single finite Galois extension `K / ℚ_[p]`.
Combined with the identification of `integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])` as the
spectral-norm closed unit ball `{x | ‖x‖ ≤ 1}` and the isometric closed embedding of every finite
extension `K` into `AlgebraicClosure ℚ_[p]`, every bounded-degree subset of
`integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])` is contained in a compact integral slice `𝒪[K]`.

## Main declarations

* `TauCeti.finite_intermediateField_separableClosure_finrank_eq`: finiteness of degree-`n`
  subextensions of `SeparableClosure K` when `0 < n` and `(n : K) ≠ 0`.
* `TauCeti.infinite_intermediateField_separableClosure_finrank_eq_of_ringChar_dvd`: infinitude in
  equal characteristic `p` when `p ∣ n`.
* `TauCeti.finite_intermediateField_algebraicClosure_finrank_eq`,
  `TauCeti.finite_intermediateField_algebraicClosure_finite_finrank_le`,
  `TauCeti.exists_finiteDimensional_sup_of_bddAbove_finrank_of_charZero`: finiteness and bounded-
  degree finite Galois compositum in `AlgebraicClosure K` for `[CharZero K]`.
* `TauCeti.finite_intermediateField_finrank_eq`,
  `TauCeti.finite_intermediateField_finite_finrank_le`,
  `TauCeti.exists_finiteDimensional_sup_of_bddAbove_finrank`,
  `TauCeti.exists_finiteDimensional_sup_of_bddAbove_minpoly_natDegree`: `ℚ_[p]` specializations.
* `TauCeti.mem_integralClosure_padicAlgCl_iff_norm_le_one`,
  `TauCeti.isometry_coe_finiteIntermediateField_padicAlgCl`,
  `TauCeti.isClosedEmbedding_coe_finiteIntermediateField_padicAlgCl`,
  `TauCeti.finiteIntermediateFieldTopology_padicAlgCl_eq`,
  `TauCeti.isCompact_integerRing_finiteIntermediateField`,
  `TauCeti.isCompact_inter_closedBall_padicAlgCl`,
  `TauCeti.isCompact_inter_integralClosure_padicAlgCl`: integral closure norm characterization and
  compactness of finite-extension integral slices in `AlgebraicClosure ℚ_[p]`.
* `TauCeti.finite_intermediateField_finrank_eq_one`,
  `TauCeti.finrank_top_algebraicClosure_padic_eq_zero`,
  `TauCeti.exists_root_pow_eq_padic_finrank_eq`,
  `TauCeti.not_bddAbove_finrank_padicAlgCl`,
  `TauCeti.exists_bddAbove_finrank_quadratic_witness`: `[Nontrivial]` positive and negative
  witnesses.

## References

* Giulio Peruginelli, *Polynomial Dedekind domains with finite residue fields of prime
  characteristic*, arXiv:2207.04280 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel Polynomial IntermediateField Topology
open scoped NNReal

namespace TauCeti

/-! ### 1. General finiteness of degree-`n` extensions of nonarchimedean local fields -/

section GeneralFiniteness

private lemma isSepClosure_intermediateField_separableClosure
    (K : Type*) [Field K] (U : IntermediateField K (SeparableClosure K)) :
    IsSepClosure U (SeparableClosure K) := by
  have : Algebra.IsSeparable U (SeparableClosure K) :=
    ⟨fun x ↦ IsSeparable.tower_top U (Algebra.IsSeparable.isSeparable K x)⟩
  exact ⟨SeparableClosure.isSepClosed K, this⟩

private lemma algHom_fieldRange_mem_totallyRamifiedOfDegree
    {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [ValuativeExtension F E] (htot : IsTotallyRamified F E)
    {m : ℕ} (hm : Module.finrank F E = m) (φ : E →ₐ[F] SeparableClosure F) :
    φ.fieldRange ∈ totallyRamifiedOfDegree F m := by
  have : Module.Finite F E := finite_of_valuativeExtension F E
  let L₂ : IntermediateField F (SeparableClosure F) := φ.fieldRange
  let eqE : E ≃ₐ[F] L₂ := φ.equivFieldRange
  have : Module.Finite F L₂ := Module.Finite.equiv eqE.toLinearEquiv
  have hdeg : Module.finrank F L₂ = m := eqE.toLinearEquiv.finrank_eq.symm.trans hm
  rw [mem_totallyRamifiedOfDegree_iff]
  refine ⟨hdeg, (IntermediateField.isTotallyRamified_iff L₂).2 ?_⟩
  let _ := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L₂
  let _ := finiteIntermediateFieldTopology F (SeparableClosure F) L₂
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L₂
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L₂
  rw [isTotallyRamified_iff_inertiaDegree_eq_one,
    ← TauCeti.inertiaDegree_eq_of_algEquiv F E L₂ eqE,
    IsTotallyRamified.inertiaDegree_eq_one htot]

private lemma range_mem_totallyRamifiedOfDegree_of_inclusion
    {K Ω S : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field Ω] [Algebra K Ω] [Field S] (U L : IntermediateField K Ω)
    [Module.Finite K U] [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeExtension K U] [IsUnramified K U]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeExtension K L]
    (e : Ω →+* S) [Algebra U S] (he : ∀ u : U, e u.val = algebraMap U S u)
    (ψ : S ≃ₐ[U] SeparableClosure U)
    {n f : ℕ} (hf : f ≠ 0) (hfinU : Module.finrank K U = f) (hdeg : Module.finrank K L = n)
    (hinertL : inertiaDegree K L = f) (hUL : U ≤ L) :
    letI : Algebra U L := (IntermediateField.inclusion hUL).toAlgebra
    ({ toRingHom := ψ.toRingHom.comp (e.comp L.val.toRingHom)
       commutes' := fun u ↦ by
         change ψ (e u.val) = algebraMap U (SeparableClosure U) u
         rw [he u, ψ.commutes] } : L →ₐ[U] SeparableClosure U).fieldRange ∈
      totallyRamifiedOfDegree U (n / f) := by
  let _ : Algebra U L := (IntermediateField.inclusion hUL).toAlgebra
  have : IsScalarTower K U L := .of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension U L := (IntermediateField.inclusion hUL).valuativeExtension
  have hmul_deg := Module.finrank_mul_finrank K U L
  rw [hfinU, hdeg, mul_comm] at hmul_deg
  have hdegU : Module.finrank U L = n / f := Nat.eq_div_of_mul_eq_left hf hmul_deg
  have hinertU : inertiaDegree K U = f :=
    (IsUnramified.inertiaDegree_eq_finrank (K := K) (L := U)).trans hfinU
  have hmul_inert := inertiaDegree_tower K U L
  rw [hinertL, hinertU] at hmul_inert
  have hfpos : 0 < f := Nat.pos_of_ne_zero hf
  have htotU : IsTotallyRamified U L :=
    (isTotallyRamified_iff_inertiaDegree_eq_one U L).2 (by nlinarith)
  exact algHom_fieldRange_mem_totallyRamifiedOfDegree htotU hdegU _

private lemma finite_intermediateField_finrank_eq_of_unramified
    {K Ω : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field Ω] [Algebra K Ω] (hsepΩ : ∀ U : IntermediateField K Ω, IsSepClosure U Ω)
    (U : IntermediateField K Ω) [Module.Finite K U]
    [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    [ValuativeExtension K U] [IsUnramified K U]
    {n f : ℕ} (hn : 0 < n) (hnK : (n : K) ≠ 0) (hf : f ≠ 0) (hfdvd : f ∣ n)
    (hfinU : Module.finrank K U = f)
    (P : IntermediateField K Ω → Prop)
    (hP_inert : ∀ L : IntermediateField K Ω, Module.finrank K L = n → P L →
      ∀ [Module.Finite K L],
        @inertiaDegree K L _ _ _ _ _
          (finiteIntermediateFieldValuativeRel K Ω L)
          (finiteIntermediateFieldTopology K Ω L)
          (finiteIntermediateField_isNonarchimedeanLocalField K Ω L)
          _ (finiteIntermediateField_valuativeExtension K Ω L) = f)
    (hU_le : ∀ L : IntermediateField K Ω, Module.finrank K L = n → P L → U ≤ L) :
    {L : IntermediateField K Ω | Module.finrank K L = n ∧ P L}.Finite := by
  have : IsSepClosure U Ω := hsepΩ U
  obtain ⟨ψ⟩ : Nonempty (Ω ≃ₐ[U] SeparableClosure U) :=
    ⟨IsSepClosure.equiv U Ω (SeparableClosure U)⟩
  have hdiv_pos : 0 < n / f := Nat.div_pos (Nat.le_of_dvd hn hfdvd) (Nat.pos_of_ne_zero hf)
  have hdiv_ne_zero : ((n / f : ℕ) : U) ≠ 0 := by
    have hdvd : (n / f) ∣ n := Nat.div_dvd_of_dvd hfdvd
    intro hzero
    obtain ⟨k, hk⟩ := hdvd
    have hnk : (n : U) = 0 := by rw [hk, Nat.cast_mul, hzero, zero_mul]
    rw [← map_natCast (algebraMap K U)] at hnk
    exact hnK ((algebraMap K U).injective (by simpa using hnk))
  have hfin_tot : (totallyRamifiedOfDegree U (n / f)).Finite := by
    rw [← Set.not_infinite, infinite_totallyRamifiedOfDegree_iff hdiv_pos]
    rintro ⟨hchar, hpdvd⟩
    have hch : CharP U (ringChar 𝓀[U]) := hchar ▸ ringChar.charP U
    exact hdiv_ne_zero ((CharP.cast_eq_zero_iff U (ringChar 𝓀[U]) (n / f)).2 hpdvd)
  have := hfin_tot.to_subtype
  let S := {L : IntermediateField K Ω | Module.finrank K L = n ∧ P L}
  let φMap (L : S) : @AlgHom U L.val (SeparableClosure U) _ _ _
      (IntermediateField.inclusion (hU_le L.val L.property.1 L.property.2)).toAlgebra _ :=
    letI : Algebra U L.val :=
      (IntermediateField.inclusion (hU_le L.val L.property.1 L.property.2)).toAlgebra
    { toRingHom := ψ.toRingHom.comp ((RingHom.id Ω).comp L.val.val.toRingHom)
      commutes' := fun u ↦ by
        change ψ u.val = algebraMap U (SeparableClosure U) u
        exact ψ.commutes u }
  have hmem_tot (L : S) :
      (@AlgHom.fieldRange U L.val (SeparableClosure U) _ _ _
        (IntermediateField.inclusion (hU_le L.val L.property.1 L.property.2)).toAlgebra _
          (φMap L)) ∈
        totallyRamifiedOfDegree U (n / f) := by
    have hfinL : Module.Finite K L.val :=
      Module.finite_of_finrank_pos (hn.trans_eq L.property.1.symm)
    let _ := finiteIntermediateFieldValuativeRel K Ω L.val
    let _ := finiteIntermediateFieldTopology K Ω L.val
    have := finiteIntermediateField_isNonarchimedeanLocalField K Ω L.val
    have := finiteIntermediateField_valuativeExtension K Ω L.val
    exact range_mem_totallyRamifiedOfDegree_of_inclusion U L.val (RingHom.id Ω) (fun _ ↦ rfl) ψ
      hf hfinU L.property.1 (hP_inert L.val L.property.1 L.property.2)
        (hU_le L.val L.property.1 L.property.2)
  let g : S → totallyRamifiedOfDegree U (n / f) := fun L ↦ ⟨_, hmem_tot L⟩
  have hg_coe (L : S) : ((g L).val : Set (SeparableClosure U)) =
      ψ.toEquiv '' (L.val : Set Ω) := by
    let _ : Algebra U L.val :=
      (IntermediateField.inclusion (hU_le L.val L.property.1 L.property.2)).toAlgebra
    ext y
    change y ∈ (φMap L).fieldRange ↔ y ∈ ψ.toEquiv '' (L.val : Set Ω)
    rw [AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hg_inj : Function.Injective g := by
    intro L₁ L₂ hL
    have hcoe : ψ.toEquiv '' (L₁.val : Set Ω) = ψ.toEquiv '' (L₂.val : Set Ω) := by
      rw [← hg_coe L₁, ← hg_coe L₂, hL]
    exact Subtype.ext (SetLike.coe_injective (ψ.toEquiv.injective.image_injective hcoe))
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg_inj)

private lemma finite_intermediateField_separableClosure_finrank_eq_and_inertiaDegree_eq
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n f : ℕ} (hn : 0 < n) (hnK : (n : K) ≠ 0) (hf : f ≠ 0) (hfdvd : f ∣ n) :
    {L : IntermediateField K (SeparableClosure K) |
      Module.finrank K L = n ∧ L.inertiaDegree = f}.Finite := by
  let U := unramifiedExtension K (SeparableClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) U
  let _ := finiteIntermediateFieldTopology K (SeparableClosure K) U
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) U
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) U
  have : IsUnramified K U := isUnramified_unramifiedExtension
  have hfinU : Module.finrank K U = f := finrank_unramifiedExtension hf
  refine finite_intermediateField_finrank_eq_of_unramified
    (isSepClosure_intermediateField_separableClosure K) U hn hnK hf hfdvd hfinU
    (fun L ↦ L.inertiaDegree = f)
    (fun L _ hfL _ ↦ L.inertiaDegree_eq.symm.trans hfL)
    fun L hL hfL ↦ ?_
  have : Module.Finite K L := Module.finite_of_finrank_pos (hn.trans_eq hL.symm)
  change unramifiedExtension K (SeparableClosure K) f ≤ L
  rw [← hfL]
  exact L.unramifiedExtension_inertiaDegree_le

/-- **Krasner finiteness in `SeparableClosure K`**: for every nonarchimedean local field `K` and
every positive integer `n > 0` with `(n : K) ≠ 0`, there are only finitely many intermediate fields
of `SeparableClosure K / K` of degree `n`. -/
theorem finite_intermediateField_separableClosure_finrank_eq
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (hn : 0 < n) (hnK : (n : K) ≠ 0) :
    {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n}.Finite := by
  have hsub : {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n} ⊆
      ⋃ f ∈ n.divisors, {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = n ∧ L.inertiaDegree = f} := by
    intro L hL
    have : Module.Finite K L := Module.finite_of_finrank_pos (hn.trans_eq hL.symm)
    let _ := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
    let _ := finiteIntermediateFieldTopology K (SeparableClosure K) L
    have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
    have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
    have hdvd : L.inertiaDegree ∣ n := by
      rw [L.inertiaDegree_eq, ← hL, ← ramificationIndex_mul_inertiaDegree K L]
      exact dvd_mul_left _ _
    exact Set.mem_iUnion₂.2 ⟨L.inertiaDegree, Nat.mem_divisors.2 ⟨hdvd, hn.ne'⟩, hL, rfl⟩
  refine (Set.Finite.biUnion n.divisors.finite_toSet fun f hf ↦ ?_).subset hsub
  have hfpos : f ≠ 0 := fun h0 ↦ by simp [h0, hn.ne'] at hf
  exact finite_intermediateField_separableClosure_finrank_eq_and_inertiaDegree_eq
    K hn hnK hfpos (Nat.dvd_of_mem_divisors hf)

/-- **Sharpness in equal characteristic**: when `K` has equal characteristic `p = ringChar 𝓀[K]`
and `p ∣ n` with `0 < n`, there are infinitely many intermediate fields of `SeparableClosure K / K`
of degree `n`. -/
theorem infinite_intermediateField_separableClosure_finrank_eq_of_ringChar_dvd
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} (hn : 0 < n) (hchar : ringChar K = ringChar 𝓀[K]) (hdvd : ringChar 𝓀[K] ∣ n) :
    {L : IntermediateField K (SeparableClosure K) | Module.finrank K L = n}.Infinite := by
  have hinf : (totallyRamifiedOfDegree K n).Infinite :=
    (infinite_totallyRamifiedOfDegree_iff hn).2 ⟨hchar, hdvd⟩
  exact hinf.mono fun L hL ↦ (mem_totallyRamifiedOfDegree_iff.1 hL).1

/-- In characteristic zero, for every `B : ℕ`, there are only finitely many finite-dimensional
intermediate fields of `SeparableClosure K / K` of degree at most `B`. The `Module.Finite K L`
guard excludes infinite-dimensional subfields whose `Module.finrank` takes the junk value `0`. -/
theorem finite_intermediateField_separableClosure_finite_finrank_le
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] (B : ℕ) :
    {L : IntermediateField K (SeparableClosure K) |
      Module.Finite K L ∧ Module.finrank K L ≤ B}.Finite := by
  have hsub : {L : IntermediateField K (SeparableClosure K) |
        Module.Finite K L ∧ Module.finrank K L ≤ B} ⊆
      ⋃ n ∈ Finset.Icc 1 B, {L : IntermediateField K (SeparableClosure K) |
        Module.finrank K L = n} := by
    rintro L ⟨_, hle⟩
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    exact Set.mem_iUnion₂.2 ⟨Module.finrank K L, Finset.mem_Icc.2 ⟨hpos, hle⟩, rfl⟩
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n hn ↦ ?_).subset hsub
  have hpos : 0 < n := (Finset.mem_Icc.1 hn).1
  exact finite_intermediateField_separableClosure_finrank_eq K hpos
    (Nat.cast_ne_zero.2 hpos.ne')

end GeneralFiniteness

/-! ### 2. Characteristic-zero algebraic closures, `ℚ_[p]`, and bounded-degree composita -/

section AlgebraicClosureAndPadic

/-- For any characteristic-zero nonarchimedean local field `K` and any `n > 0`, there are only
finitely many intermediate fields of `AlgebraicClosure K / K` of degree `n`. -/
theorem finite_intermediateField_algebraicClosure_finrank_eq
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] {n : ℕ} (hn : 0 < n) :
    {L : IntermediateField K (AlgebraicClosure K) | Module.finrank K L = n}.Finite := by
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure K ≃ₐ[K] SeparableClosure K) :=
    ⟨IsSepClosure.equiv K (AlgebraicClosure K) (SeparableClosure K)⟩
  have hfin : {M : IntermediateField K (SeparableClosure K) | Module.finrank K M = n}.Finite :=
    finite_intermediateField_separableClosure_finrank_eq K hn (Nat.cast_ne_zero.2 hn.ne')
  let mapL : IntermediateField K (AlgebraicClosure K) →
      IntermediateField K (SeparableClosure K) := fun L ↦ L.map e.toAlgHom
  have hinj : Function.Injective mapL := by
    intro L₁ L₂ hL
    have hset : e '' (L₁ : Set (AlgebraicClosure K)) = e '' (L₂ : Set (AlgebraicClosure K)) := by
      simpa [mapL] using congrArg (fun M : IntermediateField K (SeparableClosure K) ↦
        (M : Set (SeparableClosure K))) hL
    exact SetLike.coe_injective (e.injective.image_injective hset)
  have himg : Set.MapsTo mapL
      {L : IntermediateField K (AlgebraicClosure K) | Module.finrank K L = n}
      {M : IntermediateField K (SeparableClosure K) | Module.finrank K M = n} := by
    intro L hL
    dsimp [mapL] at hL ⊢
    rw [← (IntermediateField.equivMap L e.toAlgHom).toLinearEquiv.finrank_eq]
    exact hL
  exact Set.Finite.of_finite_image (hfin.subset (Set.image_subset_iff.2 himg)) hinj.injOn

/-- For any characteristic-zero nonarchimedean local field `K` and any bound `B : ℕ`, there are
only finitely many finite-dimensional intermediate fields of `AlgebraicClosure K / K` of degree
at most `B`. -/
theorem finite_intermediateField_algebraicClosure_finite_finrank_le
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] (B : ℕ) :
    {L : IntermediateField K (AlgebraicClosure K) |
      Module.Finite K L ∧ Module.finrank K L ≤ B}.Finite := by
  have hsub : {L : IntermediateField K (AlgebraicClosure K) |
        Module.Finite K L ∧ Module.finrank K L ≤ B} ⊆
      ⋃ n ∈ Finset.Icc 1 B, {L : IntermediateField K (AlgebraicClosure K) |
        Module.finrank K L = n} := by
    rintro L ⟨_, hle⟩
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    exact Set.mem_iUnion₂.2 ⟨Module.finrank K L, Finset.mem_Icc.2 ⟨hpos, hle⟩, rfl⟩
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n hn ↦ ?_).subset hsub
  exact finite_intermediateField_algebraicClosure_finrank_eq K (Finset.mem_Icc.1 hn).1

private lemma finite_finset_sup_of_forall_finite
    (K : Type*) [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω]
    (s : Finset (IntermediateField K Ω)) (hs : ∀ L ∈ s, Module.Finite K L) :
    Module.Finite K (s.sup id : IntermediateField K Ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    infer_instance
  | @insert L s hLs ih =>
    rw [Finset.sup_insert]
    have hL : Module.Finite K L := hs L (Finset.mem_insert_self L s)
    have hs' : Module.Finite K (s.sup id : IntermediateField K Ω) :=
      ih fun M hM ↦ hs M (Finset.mem_insert_of_mem hM)
    exact IntermediateField.finiteDimensional_sup L (s.sup id)

/-- For any characteristic-zero nonarchimedean local field `K`, any subset
`E ⊆ AlgebraicClosure K` of bounded degree over `K` is contained in a single finite Galois
intermediate field `L` of `AlgebraicClosure K / K`. -/
theorem exists_finiteDimensional_sup_of_bddAbove_finrank_of_charZero
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [CharZero K] {E : Set (AlgebraicClosure K)}
    (hE : ∃ d : ℕ, ∀ α ∈ E, Module.Finite K K⟮α⟯ ∧ Module.finrank K K⟮α⟯ ≤ d) :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Module.Finite K L ∧ IsGalois K L ∧ E ⊆ (L : Set (AlgebraicClosure K)) := by
  obtain ⟨d, hd⟩ := hE
  let S := {F : IntermediateField K (AlgebraicClosure K) |
    Module.Finite K F ∧ Module.finrank K F ≤ d}
  have hS : S.Finite := finite_intermediateField_algebraicClosure_finite_finrank_le K d
  let M : IntermediateField K (AlgebraicClosure K) := hS.toFinset.sup id
  have hMfin : Module.Finite K M :=
    finite_finset_sup_of_forall_finite K hS.toFinset fun F hF ↦ (hS.mem_toFinset.1 hF).1
  let L : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K M (AlgebraicClosure K)
  have hLfin : Module.Finite K L := normalClosure.is_finiteDimensional K M _
  have hLnorm : Normal K L := normalClosure.normal K M _
  have hLgal : IsGalois K L := {}
  refine ⟨L, hLfin, hLgal, fun α hα ↦ ?_⟩
  have hmemS : K⟮α⟯ ∈ S := hd α hα
  have hleM : K⟮α⟯ ≤ M := Finset.le_sup (f := id) (hS.mem_toFinset.2 hmemS)
  have hleL : M ≤ L := IntermediateField.le_normalClosure M
  exact hleL (hleM (IntermediateField.mem_adjoin_simple_self K α))

/-- **Finiteness of degree-`n` `p`-adic extensions**: for every prime `p` and every `n > 0`,
there are only finitely many intermediate fields of `AlgebraicClosure ℚ_[p] / ℚ_[p]` of degree
`n`. -/
theorem finite_intermediateField_finrank_eq {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    {L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) |
      Module.finrank ℚ_[p] L = n}.Finite :=
  finite_intermediateField_algebraicClosure_finrank_eq ℚ_[p] hn

/-- **Finiteness of bounded-degree `p`-adic extensions**: for every prime `p` and every bound
`B : ℕ`, there are only finitely many finite-dimensional intermediate fields of
`AlgebraicClosure ℚ_[p] / ℚ_[p]` of degree at most `B`. -/
theorem finite_intermediateField_finite_finrank_le {p : ℕ} [Fact p.Prime] (B : ℕ) :
    {L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) |
      Module.Finite ℚ_[p] L ∧ Module.finrank ℚ_[p] L ≤ B}.Finite :=
  finite_intermediateField_algebraicClosure_finite_finrank_le ℚ_[p] B

/-- Every bounded-degree subset `E ⊆ AlgebraicClosure ℚ_[p]` lies inside a single finite Galois
extension `K` of `ℚ_[p]` inside `AlgebraicClosure ℚ_[p]`. -/
theorem exists_finiteDimensional_sup_of_bddAbove_finrank {p : ℕ} [Fact p.Prime]
    {E : Set (AlgebraicClosure ℚ_[p])}
    (hE : ∃ d : ℕ, ∀ α ∈ E, Module.Finite ℚ_[p] ℚ_[p]⟮α⟯ ∧ Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ ≤ d) :
    ∃ K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      Module.Finite ℚ_[p] K ∧ IsGalois ℚ_[p] K ∧ E ⊆ (K : Set (AlgebraicClosure ℚ_[p])) :=
  exists_finiteDimensional_sup_of_bddAbove_finrank_of_charZero ℚ_[p] hE

/-- Alias of `exists_finiteDimensional_sup_of_bddAbove_finrank` stated in terms of `IsAlgebraic`
and `(minpoly ℚ_[p] α).natDegree ≤ d`. -/
theorem exists_finiteDimensional_sup_of_bddAbove_minpoly_natDegree {p : ℕ} [Fact p.Prime]
    {E : Set (AlgebraicClosure ℚ_[p])}
    (hE : ∃ d : ℕ, ∀ α ∈ E, IsAlgebraic ℚ_[p] α ∧ (minpoly ℚ_[p] α).natDegree ≤ d) :
    ∃ K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      Module.Finite ℚ_[p] K ∧ IsGalois ℚ_[p] K ∧ E ⊆ (K : Set (AlgebraicClosure ℚ_[p])) := by
  obtain ⟨d, hd⟩ := hE
  refine exists_finiteDimensional_sup_of_bddAbove_finrank ⟨d, fun α hα ↦ ?_⟩
  have hint : IsIntegral ℚ_[p] α := (hd α hα).1.isIntegral
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (hd α hα).2

end AlgebraicClosureAndPadic

/-! ### 3. Norm, integral closure, and compactness bridge on `AlgebraicClosure ℚ_[p]` -/

section NormIntegralCompact

private lemma valuation_integers_padicInt (p : ℕ) [Fact p.Prime] :
    (valuation ℚ_[p]).Integers ℤ_[p] where
  hom_inj := Subtype.val_injective
  map_le_one x := by
    rw [← map_one (valuation ℚ_[p]), _root_.Padic.valuation_le_valuation_iff_norm_le, norm_one]
    exact PadicInt.norm_le_one x
  exists_of_le_one {y} hy := by
    rw [← map_one (valuation ℚ_[p]), _root_.Padic.valuation_le_valuation_iff_norm_le,
      norm_one] at hy
    exact ⟨⟨y, hy⟩, rfl⟩

private lemma padic_norm_eq_normalizedAbsoluteValue {p : ℕ} [Fact p.Prime] (q : ℚ_[p]) :
    ‖q‖ = (normalizedAbsoluteValue ℚ_[p] q : ℝ) := by
  have h : (normalizedAbsoluteValue ℚ_[p] q : ℝ≥0) = ‖q‖₊ :=
    _root_.Padic.normalizedAbsoluteValue_eq_nnnorm p q
  exact (congrArg NNReal.toReal h).symm

/-- The Mathlib spectral norm `‖x‖` on `AlgebraicClosure ℚ_[p]` (`PadicAlgCl p`) coincides with
the norm of `TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])`. -/
theorem padicAlgCl_norm_eq_algebraicExtensionNormedField_norm {p : ℕ} [Fact p.Prime]
    (x : AlgebraicClosure ℚ_[p]) :
    @norm (AlgebraicClosure ℚ_[p])
      (algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])).toNorm x = ‖x‖ := by
  let f : AbsoluteValue (AlgebraicClosure ℚ_[p]) ℝ :=
    { toFun := fun z ↦ ‖z‖
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le }
  have hf : ∀ q : ℚ_[p], f (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) q) =
      normalizedAbsoluteValue ℚ_[p] q := fun q ↦ by
    change ‖(q : PadicAlgCl p)‖ = _
    rw [PadicAlgCl.norm_extends, padic_norm_eq_normalizedAbsoluteValue q]
  exact (algebraicExtensionNormedField_norm_unique ℚ_[p] hf x).symm

/-- An element of `AlgebraicClosure ℚ_[p]` is integral over `ℤ_[p]` if and only if its spectral
norm satisfies `‖x‖ ≤ 1`. -/
theorem mem_integralClosure_padicAlgCl_iff_norm_le_one {p : ℕ} [Fact p.Prime]
    (x : AlgebraicClosure ℚ_[p]) :
    x ∈ integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]) ↔ ‖x‖ ≤ 1 := by
  let _ := algebraicExtensionValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p])
  have := algebraicExtension_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [mem_integralClosure_iff,
    Valuation.Integers.isIntegral_iff_valuation_le_one (valuation_integers_padicInt p) x,
    ← padicAlgCl_norm_eq_algebraicExtensionNormedField_norm x]
  let _ := algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [← map_one (valuation (AlgebraicClosure ℚ_[p])),
    ← (valuation (AlgebraicClosure ℚ_[p])).vle_iff_le,
    vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p], norm_one]

/-- On any intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]`, the spectral norm
of `algebraicExtensionNormedField ℚ_[p] K` agrees with the norm inherited from
`AlgebraicClosure ℚ_[p]`. -/
theorem algebraicExtensionNormedField_padicAlgCl_norm_eq {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) (x : K) :
    @norm K (algebraicExtensionNormedField ℚ_[p] K).toNorm x =
      ‖(x : AlgebraicClosure ℚ_[p])‖ := by
  let f : AbsoluteValue K ℝ :=
    { toFun := fun z ↦ ‖(z : AlgebraicClosure ℚ_[p])‖
      map_mul' := fun y z ↦ by simp
      nonneg' := fun z ↦ norm_nonneg _
      eq_zero' := fun z ↦ by simp
      add_le' := fun y z ↦ by simpa using norm_add_le (y : AlgebraicClosure ℚ_[p]) z }
  have hf : ∀ q : ℚ_[p], f (algebraMap ℚ_[p] K q) = normalizedAbsoluteValue ℚ_[p] q := fun q ↦ by
    change ‖algebraMap K (AlgebraicClosure ℚ_[p]) (algebraMap ℚ_[p] K q)‖ = _
    have hcomp : algebraMap K (AlgebraicClosure ℚ_[p]) (algebraMap ℚ_[p] K q) =
        (q : PadicAlgCl p) := IsScalarTower.algebraMap_apply ℚ_[p] K (AlgebraicClosure ℚ_[p]) q
    rw [hcomp, PadicAlgCl.norm_extends, padic_norm_eq_normalizedAbsoluteValue q]
  exact (algebraicExtensionNormedField_norm_unique ℚ_[p] hf x).symm

private lemma isometry_of_ringHom_norm_eq {E F : Type*} [NormedField E] [NormedField F]
    (ι : E →+* F) (hnorm : ∀ x : E, ‖ι x‖ = ‖x‖) :
    Isometry ι :=
  Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, hnorm]

private lemma isClosedEmbedding_of_ringHom_norm_eq {E F : Type*} [NormedField E] [CompleteSpace E]
    [NormedField F] (ι : E →+* F) (hnorm : ∀ x : E, ‖ι x‖ = ‖x‖) :
    IsClosedEmbedding ι :=
  (isometry_of_ringHom_norm_eq ι hnorm).isClosedEmbedding

/-- The coercion `K → AlgebraicClosure ℚ_[p]` from an intermediate field equipped with
`algebraicExtensionNormedField ℚ_[p] K` is an isometry. -/
theorem isometry_coe_finiteIntermediateField_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) :
    @Isometry K (AlgebraicClosure ℚ_[p])
      (algebraicExtensionNormedField ℚ_[p] K).toPseudoMetricSpace.toPseudoEMetricSpace
      inferInstance ((↑) : K → AlgebraicClosure ℚ_[p]) :=
  @isometry_of_ringHom_norm_eq K (AlgebraicClosure ℚ_[p])
    (algebraicExtensionNormedField ℚ_[p] K) inferInstance K.val.toRingHom
    fun x ↦ (algebraicExtensionNormedField_padicAlgCl_norm_eq K x).symm

/-- The coercion `K → AlgebraicClosure ℚ_[p]` from a finite intermediate field equipped with
`finiteIntermediateFieldTopology` is a closed topological embedding. -/
theorem isClosedEmbedding_coe_finiteIntermediateField_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    @Topology.IsClosedEmbedding K (AlgebraicClosure ℚ_[p])
      (finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K) inferInstance
      ((↑) : K → AlgebraicClosure ℚ_[p]) := by
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  have := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  have := finiteIntermediateField_isValuativeTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  have htop : algebraicExtensionNormedFieldTopology ℚ_[p] K =
      finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K :=
    algebraicExtensionNormedFieldTopology_eq ℚ_[p] K
  rw [← htop]
  exact @isClosedEmbedding_of_ringHom_norm_eq K (AlgebraicClosure ℚ_[p])
    (algebraicExtensionNormedField ℚ_[p] K) (algebraicExtensionNormedField_completeSpace ℚ_[p] K)
    inferInstance K.val.toRingHom
    fun x ↦ (algebraicExtensionNormedField_padicAlgCl_norm_eq K x).symm

private lemma eq_induced_and_isClosed_range_of_isClosedEmbedding
    {X Y : Type*} (tX : TopologicalSpace X) [TopologicalSpace Y] {f : X → Y}
    (hf : @Topology.IsClosedEmbedding X Y tX _ f) :
    tX = TopologicalSpace.induced f ‹_› ∧ IsClosed (Set.range f) :=
  ⟨hf.isInducing.eq_induced, hf.isClosed_range⟩

/-- On any finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]`,
`finiteIntermediateFieldTopology` coincides with the subspace topology inherited from
`AlgebraicClosure ℚ_[p]`. -/
theorem finiteIntermediateFieldTopology_padicAlgCl_eq {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K =
      instTopologicalSpaceSubtype :=
  (eq_induced_and_isClosed_range_of_isClosedEmbedding
    (finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K)
    (isClosedEmbedding_coe_finiteIntermediateField_padicAlgCl K)).1

/-- Every finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]` is a closed subset of
`AlgebraicClosure ℚ_[p]`. -/
theorem isClosed_coe_finiteIntermediateField_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    IsClosed (K : Set (AlgebraicClosure ℚ_[p])) := by
  have h := (eq_induced_and_isClosed_range_of_isClosedEmbedding
    (finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K)
    (isClosedEmbedding_coe_finiteIntermediateField_padicAlgCl K)).2
  rwa [Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq] at h

/-- For any nonarchimedean local field `F`, any extension `Ω / F`, and any finite intermediate
field `K` of `Ω / F` equipped with `finiteIntermediateFieldValuativeRel` and
`finiteIntermediateFieldTopology`, the integer ring `(𝒪[K] : Set K)` is compact. -/
theorem isCompact_integerRing_finiteIntermediateField
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (Ω : Type*) [Field Ω] [Algebra F Ω] (K : IntermediateField F Ω) [Module.Finite F K] :
    let _ := finiteIntermediateFieldValuativeRel F Ω K
    let _ := finiteIntermediateFieldTopology F Ω K
    IsCompact (@SetLike.coe (Subring K) K _ 𝒪[K]) := by
  intro vr top
  let _ := vr
  let _ := top
  have := finiteIntermediateField_isNonarchimedeanLocalField F Ω K
  have heq : (@SetLike.coe (Subring K) K _ 𝒪[K]) = {x : K | valuation K x ≤ 1} := by
    ext x
    exact Valuation.mem_integer_iff _ x
  rw [heq]
  exact IsNonarchimedeanLocalField.isCompact_closedBall K (1 : ValueGroupWithZero K)

/-- For a finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]` equipped with
`finiteIntermediateFieldValuativeRel`, an element `x : K` lies in `𝒪[K]` if and only if
`‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1`. -/
theorem coe_mem_integerRing_iff_norm_le_one {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] (x : K) :
    let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) K
    x ∈ 𝒪[K] ↔ ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1 := by
  intro vr
  let _ := vr
  have := finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  let _ := algebraicExtensionNormedField ℚ_[p] K
  rw [Valuation.mem_integer_iff, ← map_one (valuation K), ← (valuation K).vle_iff_le,
    vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p], norm_one,
    algebraicExtensionNormedField_padicAlgCl_norm_eq K x]

/-- For a finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]` equipped with
`finiteIntermediateFieldTopology` (or equivalently the subspace topology), the unit ball
`{x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1}` is compact. -/
theorem isCompact_closedUnitBall_finiteIntermediateField_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    @IsCompact K (finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K)
      {x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1} := by
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  let _ := finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) K
  have heq : {x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1} = (𝒪[K] : Set K) := by
    ext x
    exact (coe_mem_integerRing_iff_norm_le_one K x).symm
  rw [heq]
  exact isCompact_integerRing_finiteIntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) K

/-- Under the subspace topology on a finite intermediate field `K` of
`AlgebraicClosure ℚ_[p] / ℚ_[p]`, `{x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1}` is compact. -/
theorem isCompact_closedUnitBall_subtype_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    IsCompact {x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1} := by
  rw [← finiteIntermediateFieldTopology_padicAlgCl_eq K]
  exact isCompact_closedUnitBall_finiteIntermediateField_padicAlgCl K

/-- For any finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]`, the integral slice
`(K : Set (AlgebraicClosure ℚ_[p])) ∩ {x | ‖x‖ ≤ 1}` is compact (and hence closed) in
`AlgebraicClosure ℚ_[p]`. -/
theorem isCompact_inter_closedBall_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    IsCompact ((K : Set (AlgebraicClosure ℚ_[p])) ∩ {x : AlgebraicClosure ℚ_[p] | ‖x‖ ≤ 1}) := by
  have hcomp := (isCompact_closedUnitBall_subtype_padicAlgCl K).image continuous_subtypeVal
  have himg : ((↑) : K → AlgebraicClosure ℚ_[p]) '' {x : K | ‖(x : AlgebraicClosure ℚ_[p])‖ ≤ 1} =
      (K : Set (AlgebraicClosure ℚ_[p])) ∩ {x : AlgebraicClosure ℚ_[p] | ‖x‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxK, hx1⟩
      exact ⟨⟨x, hxK⟩, hx1, rfl⟩
  rwa [← himg]

/-- For any finite intermediate field `K` of `AlgebraicClosure ℚ_[p] / ℚ_[p]`, the slice
`(K : Set (AlgebraicClosure ℚ_[p])) ∩ integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])` is
compact and closed in `AlgebraicClosure ℚ_[p]`. -/
theorem isCompact_inter_integralClosure_padicAlgCl {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] K] :
    IsCompact ((K : Set (AlgebraicClosure ℚ_[p])) ∩
      (integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]) : Set (AlgebraicClosure ℚ_[p]))) := by
  have heq : (integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]) : Set (AlgebraicClosure ℚ_[p])) =
      {x : AlgebraicClosure ℚ_[p] | ‖x‖ ≤ 1} := by
    ext x
    exact mem_integralClosure_padicAlgCl_iff_norm_le_one x
  rw [heq]
  exact isCompact_inter_closedBall_padicAlgCl K

end NormIntegralCompact

/-! ### 4. `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Positive witness: the set of degree-`1` subextensions of `AlgebraicClosure ℚ_[p] / ℚ_[p]` is
the singleton `{⊥}`. -/
theorem finite_intermediateField_finrank_eq_one {p : ℕ} [Fact p.Prime] :
    {L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) | Module.finrank ℚ_[p] L = 1} = {⊥} := by
  ext L
  exact IntermediateField.finrank_eq_one_iff

/-- Positive witness: the set of finite subextensions of `AlgebraicClosure ℚ_[p] / ℚ_[p]` of
degree at most `1` is the singleton `{⊥}`. -/
theorem finite_intermediateField_finite_finrank_le_one {p : ℕ} [Fact p.Prime] :
    {L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) |
      Module.Finite ℚ_[p] L ∧ Module.finrank ℚ_[p] L ≤ 1} = {⊥} := by
  ext L
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← IntermediateField.finrank_eq_one_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ le_antisymm hle Module.finrank_pos, fun h ↦ ?_⟩
  exact ⟨Module.finite_of_finrank_pos (h ▸ zero_lt_one), h.le⟩

/-- Guard witness: no finite-dimensional subextension has degree `≤ 0`. -/
theorem finite_intermediateField_finite_finrank_le_zero {p : ℕ} [Fact p.Prime] :
    {L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) |
      Module.Finite ℚ_[p] L ∧ Module.finrank ℚ_[p] L ≤ 0} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun L ⟨_, hle⟩ ↦ ?_
  exact (Module.finrank_pos (R := ℚ_[p]) (M := L)).not_ge hle

/-- **Eisenstein degree-`n` witness**: for every prime `p` and every `n ≥ 1`, the polynomial
`X ^ n - C (p : ℚ_[p])` is irreducible over `ℚ_[p]`, and any root `α` in `AlgebraicClosure ℚ_[p]`
satisfies `α ^ n = p`, `‖α‖ < 1`, `α ∈ integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])`,
`(minpoly ℚ_[p] α).natDegree = n`, and `Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ = n`. -/
theorem exists_root_pow_eq_padic_finrank_eq {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C (p : ℚ_[p])) ∧
      ∃ α : AlgebraicClosure ℚ_[p],
        α ^ n = (p : AlgebraicClosure ℚ_[p]) ∧
          ‖α‖ < 1 ∧
          α ∈ integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]) ∧
          (minpoly ℚ_[p] α).natDegree = n ∧
          Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ = n := by
  have hirr : Irreducible (X ^ n - C (p : ℚ_[p])) := by
    have h := X_pow_sub_C_irreducible_of_irreducible (R := 𝒪[ℚ_[p]]) (K := ℚ_[p])
      (_root_.TauCeti.Padic.irreducible_natCast_self p) hn.ne'
    simpa only [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq
      (ValuativeRel.valuation _) (ValuativeRel.valuation _), map_natCast] using h
  refine ⟨hirr, ?_⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (p : AlgebraicClosure ℚ_[p]) hn
  have hroot : aeval α (X ^ n - C (p : ℚ_[p])) = 0 := by simp [hα]
  have hint : IsIntegral ℚ_[p] α := Algebra.IsIntegral.isIntegral α
  have hmin : minpoly ℚ_[p] α = X ^ n - C (p : ℚ_[p]) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hn.ne')).symm
  have hdeg : (minpoly ℚ_[p] α).natDegree = n := by
    rw [hmin, natDegree_X_pow_sub_C]
  have hfin : Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ = n := by
    rw [IntermediateField.adjoin.finrank hint, hdeg]
  have hnorm : ‖α‖ < 1 := by
    have hpcoe : (p : AlgebraicClosure ℚ_[p]) = ((p : ℚ_[p]) : PadicAlgCl p) := by simp
    have hpow : ‖α‖ ^ n < 1 := by
      rw [← norm_pow, hα, hpcoe, PadicAlgCl.norm_extends, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    by_contra hge
    exact (one_le_pow₀ (not_lt.1 hge)).not_gt hpow
  exact ⟨α, hα, hnorm, (mem_integralClosure_padicAlgCl_iff_norm_le_one α).2 hnorm.le, hdeg, hfin⟩

/-- Sharpness witness for the `Module.Finite` guard: `AlgebraicClosure ℚ_[p]` is infinite-
dimensional over `ℚ_[p]`, so `⊤` has `Module.finrank ℚ_[p] ⊤ = 0 ≤ 0` while failing
`Module.Finite`. -/
theorem finrank_top_algebraicClosure_padic_eq_zero {p : ℕ} [Fact p.Prime] :
    ¬ Module.Finite ℚ_[p] (⊤ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) ∧
      Module.finrank ℚ_[p] (⊤ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) = 0 := by
  have hnotfin : ¬ Module.Finite ℚ_[p] (⊤ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) := by
    intro hfin
    set d := Module.finrank ℚ_[p] (⊤ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
    obtain ⟨_, α, -, -, -, -, hdeg⟩ :=
      exists_root_pow_eq_padic_finrank_eq (p := p) (n := d + 1) (Nat.succ_pos d)
    have hle : Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ ≤ d :=
      Submodule.finrank_mono (show ℚ_[p]⟮α⟯.toSubmodule ≤
        (⊤ : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])).toSubmodule from le_top)
    omega
  exact ⟨hnotfin, Module.finrank_of_infinite_dimensional hnotfin⟩

/-- Sharpness witness for `exists_finiteDimensional_sup_of_bddAbove_finrank`: the integral
closure `integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p])` has unbounded degree over `ℚ_[p]` and
is therefore not contained in any finite extension of `ℚ_[p]`. -/
theorem not_bddAbove_finrank_padicAlgCl {p : ℕ} [Fact p.Prime] (d : ℕ) :
    ∃ α ∈ integralClosure ℤ_[p] (AlgebraicClosure ℚ_[p]),
      d < Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ := by
  obtain ⟨_, α, -, -, hmem, -, hdeg⟩ :=
    exists_root_pow_eq_padic_finrank_eq (p := p) (n := d + 1) (Nat.succ_pos d)
  exact ⟨α, hmem, by omega⟩

/-- Positive `[Nontrivial]` witness for `exists_finiteDimensional_sup_of_bddAbove_finrank`: the
quadratic locus `{α : AlgebraicClosure ℚ_[p] | α ^ 2 = p}` is nonempty, contains elements of
degree `2`, and lies inside a finite Galois extension of `ℚ_[p]`. -/
theorem exists_bddAbove_finrank_quadratic_witness {p : ℕ} [Fact p.Prime] :
    ∃ K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      Module.Finite ℚ_[p] K ∧ IsGalois ℚ_[p] K ∧
        {α : AlgebraicClosure ℚ_[p] | α ^ 2 = (p : AlgebraicClosure ℚ_[p])} ⊆
          (K : Set (AlgebraicClosure ℚ_[p])) ∧
        1 < Module.finrank ℚ_[p] K := by
  have hbdd : ∃ d : ℕ, ∀ α ∈ {α : AlgebraicClosure ℚ_[p] |
      α ^ 2 = (p : AlgebraicClosure ℚ_[p])},
      Module.Finite ℚ_[p] ℚ_[p]⟮α⟯ ∧ Module.finrank ℚ_[p] ℚ_[p]⟮α⟯ ≤ d := by
    refine ⟨2, fun α hα ↦ ?_⟩
    have hint : IsIntegral ℚ_[p] α := Algebra.IsIntegral.isIntegral α
    refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
    rw [IntermediateField.adjoin.finrank hint]
    have hroot : aeval α (X ^ 2 - C (p : ℚ_[p])) = 0 := by
      have hα' : α ^ 2 = (p : AlgebraicClosure ℚ_[p]) := hα
      simp [hα']
    have hdvd := minpoly.dvd ℚ_[p] α hroot
    have hne : (X ^ 2 - C (p : ℚ_[p]) : ℚ_[p][X]) ≠ 0 :=
      (monic_X_pow_sub_C (p : ℚ_[p]) two_ne_zero).ne_zero
    exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans (by rw [natDegree_X_pow_sub_C])
  obtain ⟨K, hfin, hgal, hsub⟩ := exists_finiteDimensional_sup_of_bddAbove_finrank hbdd
  obtain ⟨_, α, hα, -, -, -, hdeg⟩ :=
    exists_root_pow_eq_padic_finrank_eq (p := p) (n := 2) two_pos
  have hle : ℚ_[p]⟮α⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.2 (hsub hα)
  have hfinle : 2 ≤ Module.finrank ℚ_[p] K := by
    rw [← hdeg]
    exact Submodule.finrank_mono (show ℚ_[p]⟮α⟯.toSubmodule ≤ K.toSubmodule from hle)
  exact ⟨K, hfin, hgal, hsub, by omega⟩

end Witnesses

end TauCeti
