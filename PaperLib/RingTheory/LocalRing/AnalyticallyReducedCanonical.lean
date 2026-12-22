module

public import PaperLib.RingTheory.Ideal.FractionalIdeal.Canonical
public import PaperLib.RingTheory.Gorenstein.CanonicalModule
public import PaperLib.RingTheory.LocalRing.AnalyticallyReduced
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.Conductor

import PaperLib.RingTheory.Artinian.QuasiFrobenius
import PaperLib.RingTheory.Filtration.EakinSathaye
import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
import PaperLib.RingTheory.KrullDimension.SystemOfParameters
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.Length
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Ideal.MinimalPrime.Finite

/-! # Canonical Ideals and Length Duality for One-Dimensional Analytically Reduced Local Rings

Unconditional canonical-ideal existence and duality theory for one-dimensional Noetherian
analytically reduced local rings without residual rationality hypotheses, covering:
1. Finite local Artinian Matlis-dual canonicity (`matlisDual_of_finite_local`).
2. Unconditional canonical fractional and integral ideals inside the normalization.
3. Conductor–canonical length duality and fractional-ideal colon identities.
4. Swanson–Huneke canonical generator bound, Barucci–Fröberg equality, and Sally's theorem.
5. Concrete `[Nontrivial]` witnesses on `PowerSeries ℚ`.

## Main declarations

- `Module.IsCanonicalModule.matlisDual_of_finite_local`
- `IsLocalRing.IsAnalyticallyReduced.isFractional_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.integralClosureFractionalIdeal`,
  `IsLocalRing.IsAnalyticallyReduced.exists_isCanonical_le_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.exists_isCanonical`,
  `IsLocalRing.IsAnalyticallyReduced.exists_isCanonical_ideal`
- `FractionalIdeal.IsCanonical.colon_integralClosure_eq_conductor_mul`,
  `FractionalIdeal.IsCanonical.length_quotient_conductor_mul_eq`,
  `FractionalIdeal.IsCanonical.colon_mul_eq_one_colon`,
  `FractionalIdeal.IsCanonical.conductor_mul_le_mul_iff_one_colon_le`
- `IsLocalRing.IsAnalyticallyReduced.length_conductor_add_spanFinrank_le_of_mul_integralClosure`,
  `IsLocalRing.IsAnalyticallyReduced.length_conductor_add_spanFinrank_eq_iff`,
  `IsLocalRing.IsAnalyticallyReduced.spanFinrank_canonical_add_length_conductor_le`,
  `IsLocalRing.not_nonempty_linearEquiv_canonical_maximalIdeal_of_not_isRegularLocalRing`
- `IsLocalRing.exists_isCanonical_ideal_powerSeries_rat`,
  `IsLocalRing.length_quotient_conductor_mul_powerSeries_rat`
## References
- Sarasij Maitra, *Partial Trace Ideals, Torsion and Canonical Module*,
  arXiv:2207.03243 (2022) (CC BY 4.0). -/

public section

open scoped nonZeroDivisors Pointwise

/-! ### 1. Finite local Artinian Matlis duality without residual rationality -/

section ArtinianMatlisDuality

private noncomputable def matlisDualPiEquiv {A E ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] [AddCommGroup E] [Module A E] (B : ι → Type*) [∀ i, CommRing (B i)]
    [∀ i, Algebra A (B i)] :
    TauCeti.MatlisDual A E (∀ i, B i) ≃ₗ[∀ i, B i] ∀ i, TauCeti.MatlisDual A E (B i) where
  toFun φ i := (TauCeti.MatlisDual.equivLinearMap A E (B i)).symm
    ((TauCeti.MatlisDual.equivLinearMap A E (∀ j, B j) φ).comp (LinearMap.single A B i))
  invFun ψ := (TauCeti.MatlisDual.equivLinearMap A E (∀ j, B j)).symm
    (∑ i, (TauCeti.MatlisDual.equivLinearMap A E (B i) (ψ i)).comp (LinearMap.proj i))
  left_inv φ := TauCeti.MatlisDual.ext fun b ↦ by
    simp only [LinearEquiv.apply_symm_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rw [← map_sum]; exact congrArg _ (funext fun i ↦ by simp [Finset.sum_apply])
  right_inv ψ := funext fun i ↦ TauCeti.MatlisDual.ext fun x ↦ by
    simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, LinearMap.single_apply]
    rw [Finset.sum_eq_single i] <;>
      [simp; (intro j _ hji; simp [hji.symm]); (intro hi; exact absurd (Finset.mem_univ i) hi)]
  map_add' _ _ := funext fun _ ↦ TauCeti.MatlisDual.ext fun _ ↦ by simp
  map_smul' b φ := funext fun i ↦ TauCeti.MatlisDual.ext fun x ↦ by
    change TauCeti.MatlisDual.equivLinearMap A E (B i)
        ((TauCeti.MatlisDual.equivLinearMap A E (B i)).symm _) x =
      TauCeti.MatlisDual.equivLinearMap A E (B i) (b i • _) x
    rw [LinearEquiv.apply_symm_apply, TauCeti.MatlisDual.smul_algebra_apply, LinearMap.comp_apply,
      LinearMap.single_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
      LinearMap.single_apply, TauCeti.MatlisDual.smul_algebra_apply]
    refine congrArg _ (funext fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]

/-- For an Artinian local ring `A` with canonical module `E` and any module-finite local
`A`-algebra `C`, `TauCeti.MatlisDual A E C` is a canonical module over `C` (without requiring
surjectivity on residue fields). -/
theorem Module.IsCanonicalModule.matlisDual_of_finite_local
    {A E C : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    [CommRing C] [IsLocalRing C] [Algebra A C] [Module.Finite A C]
    [IsLocalHom (algebraMap A C)] :
    Module.IsCanonicalModule C (TauCeti.MatlisDual A E C) := by
  have _ : Module.Finite A (TauCeti.MatlisDual A E C) := hE.finite_matlisDual (M := C)
  have hfinC : Module.Finite C (TauCeti.MatlisDual A E C) :=
    Module.Finite.of_restrictScalars_finite A C (TauCeti.MatlisDual A E C)
  have hbaerC : Module.Baer C (TauCeti.MatlisDual A E C) := hE.baer.matlisDual
  let mC_A : Submodule A C := (IsLocalRing.maximalIdeal C).restrictScalars A
  let M_C := Submodule.torsionBySet C (TauCeti.MatlisDual A E C) (IsLocalRing.maximalIdeal C)
  let M_CA : Submodule A (TauCeti.MatlisDual A E C) := M_C.restrictScalars A
  let eSocA : M_CA ≃ₗ[A] TauCeti.MatlisDual A E (C ⧸ mC_A) :=
    { toFun := fun φ ↦ (TauCeti.MatlisDual.equivLinearMap A E (C ⧸ mC_A)).symm
        (mC_A.liftQ (TauCeti.MatlisDual.equivLinearMap A E C φ.val) fun c hc ↦ by
          rw [LinearMap.mem_ker]
          have h0 := (Submodule.mem_torsionBySet_iff _ _).mp φ.property ⟨c, hc⟩
          have hc1 : TauCeti.MatlisDual.equivLinearMap A E C (c • φ.val) 1 =
              TauCeti.MatlisDual.equivLinearMap A E C φ.val c := by
            rw [TauCeti.MatlisDual.smul_algebra_apply, one_mul]
          rw [← hc1, h0, map_zero, LinearMap.zero_apply])
      invFun := fun ψ ↦
        ⟨(TauCeti.MatlisDual.equivLinearMap A E C).symm
          ((TauCeti.MatlisDual.equivLinearMap A E (C ⧸ mC_A) ψ).comp mC_A.mkQ), by
          change _ ∈ M_C; rw [Submodule.mem_torsionBySet_iff]; rintro ⟨m, hm⟩
          apply TauCeti.MatlisDual.ext; intro x
          rw [TauCeti.MatlisDual.smul_algebra_apply, LinearEquiv.apply_symm_apply, map_zero,
            LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero mC_A).mpr
              ((IsLocalRing.maximalIdeal C).mul_mem_left x hm), map_zero]⟩
      left_inv := fun φ ↦ Subtype.ext <| TauCeti.MatlisDual.ext fun x ↦ by
        rw [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
          LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]
      right_inv := fun ψ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply, LinearEquiv.apply_symm_apply,
          LinearMap.comp_apply, Submodule.mkQ_apply]
      map_add' := fun _ _ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q; simp [Submodule.liftQ_apply]
      map_smul' := fun _ _ ↦ TauCeti.MatlisDual.ext fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q; simp [Submodule.liftQ_apply] }
  let resLinA : C →ₗ[A] IsLocalRing.ResidueField C :=
    { toFun := IsLocalRing.residue C, map_add' := map_add _
      map_smul' := fun a c ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, Algebra.smul_def]; rfl }
  let e_mCA : (C ⧸ mC_A) ≃ₗ[A] IsLocalRing.ResidueField C :=
    { toFun := Submodule.liftQ mC_A resLinA fun c hc ↦
        (IsLocalRing.residue_eq_zero_iff c).mpr (show c ∈ IsLocalRing.maximalIdeal C from hc)
      invFun := fun k ↦ Submodule.Quotient.mk (IsLocalRing.residue_surjective k).choose
      left_inv := fun q ↦ by
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective mC_A q
        have hc := (IsLocalRing.residue_surjective (IsLocalRing.residue C c)).choose_spec
        have hdiff : (IsLocalRing.residue_surjective (IsLocalRing.residue C c)).choose - c ∈
            IsLocalRing.maximalIdeal C :=
          (IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hc, sub_self])
        exact (Submodule.Quotient.eq mC_A).mpr hdiff
      right_inv := fun k ↦ (IsLocalRing.residue_surjective k).choose_spec
      map_add' := map_add _, map_smul' := map_smul _ }
  have _ : Module.Finite A (C ⧸ mC_A) :=
    Module.Finite.of_surjective mC_A.mkQ (Submodule.mkQ_surjective mC_A)
  have _ : Module.Finite A (IsLocalRing.ResidueField C) := Module.Finite.equiv e_mCA
  have hlenA_eq : Module.length A M_C = Module.length A (IsLocalRing.ResidueField C) := by
    change Module.length A M_CA = _
    rw [eSocA.length_eq, hE.length_matlisDual_eq, e_mCA.length_eq]
  have hlenA_kC : Module.length A (IsLocalRing.ResidueField C) =
      Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) := by
    rw [IsLocalRing.length_restrictScalars A C (IsLocalRing.ResidueField C),
      TauCeti.length_residueField_eq_one, one_mul]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (show
      Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) ≠ ⊤ by
    rw [← hlenA_kC, Module.length_ne_top_iff]
    exact TauCeti.isFiniteLength_of_finite A (IsLocalRing.ResidueField C))
  have hd_pos : 0 < d := by_contra fun h0 ↦ by
    push Not at h0
    have hpos : 0 < Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField C) :=
      Module.length_pos
    rw [← hd, Nat.le_zero.mp h0, Nat.cast_zero] at hpos; exact lt_irrefl 0 hpos
  have hmul_eq : Module.length C M_C * (d : ℕ∞) = 1 * (d : ℕ∞) := by
    rw [hd, ← IsLocalRing.length_restrictScalars A C M_C, hlenA_eq, hlenA_kC, one_mul]
  have hMC_ne_top : Module.length C M_C ≠ ⊤ := fun htop ↦ by
    rw [htop, ENat.top_mul (by exact_mod_cast hd_pos.ne')] at hmul_eq
    exact ENat.natCast_ne_top d (by simpa using hmul_eq.symm)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hMC_ne_top
  have hmd : m * d = 1 * d :=
    Nat.cast_injective (by simpa only [Nat.cast_mul, Nat.cast_one, hm] using hmul_eq :
      ((m * d : ℕ) : ℕ∞) = ((1 * d : ℕ) : ℕ∞))
  refine ⟨IsArtinianRing.of_finite A C, hfinC, hbaerC, ?_⟩
  rw [Ideal.socle_eq_torsionBySet, ← hm, Nat.mul_right_cancel hd_pos hmd, Nat.cast_one]

private lemma nonempty_linearEquiv_self_matlisDual_of_pir
    {A E B : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    [CommRing B] [IsArtinianRing B] [IsPrincipalIdealRing B] [Algebra A B] [Module.Finite A B] :
    Nonempty (B ≃ₗ[B] TauCeti.MatlisDual A E B) := by
  classical
  let _ : Fintype (MaximalSpectrum B) := Fintype.ofFinite (MaximalSpectrum B)
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := B)
  have hn1 : nilradical B ^ (n + 1) = ⊥ := by rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot]
  let eAlg : B ≃ₐ[A] ∀ M : MaximalSpectrum B, B ⧸ M.asIdeal ^ (n + 1) :=
    (((AlgEquiv.quotientBot A B).symm.trans (Ideal.quotientEquivAlgOfEq A hn1.symm)).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi B (n + 1)).restrictScalars A))
  let C : MaximalSpectrum B → Type _ := fun M ↦ B ⧸ M.asIdeal ^ (n + 1)
  have hiso (M : MaximalSpectrum B) :
      let _ : IsLocalRing (C M) := have := M.isMaximal
        Ideal.isLocalRing_quotient_pow_of_isMaximal M.asIdeal (n + 1) (Nat.succ_ne_zero n)
      Nonempty (C M ≃ₗ[C M] TauCeti.MatlisDual A E (C M)) := by
    have := M.isMaximal
    let _ : IsLocalRing (C M) :=
      Ideal.isLocalRing_quotient_pow_of_isMaximal M.asIdeal (n + 1) (Nat.succ_ne_zero n)
    have : IsPrincipalIdealRing (C M) :=
      IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : Module.Finite A (C M) :=
      have : Module.Finite B (C M) :=
        Module.Finite.of_surjective (Algebra.linearMap B (C M)) Ideal.Quotient.mk_surjective
      Module.Finite.trans B (C M)
    have hself : Module.IsCanonicalModule (C M) (C M) :=
      (IsLocalRing.isCanonicalModule_self_iff_isGorensteinArtin (C M)).mpr <|
        (IsLocalRing.isGorensteinArtin_iff_isQuasiFrobeniusRing (S := C M)).mpr
          (IsQuasiFrobeniusRing.of_isPrincipalIdealRing (C M))
    have : IsLocalHom (algebraMap A (C M)) := ⟨fun a ha ↦ by_contra fun hna ↦ by
      have : ((IsLocalRing.maximalIdeal (C M)).comap (algebraMap A (C M))).IsPrime :=
        Ideal.IsPrime.comap _
      have heq : (IsLocalRing.maximalIdeal (C M)).comap (algebraMap A (C M)) =
          IsLocalRing.maximalIdeal A :=
        IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime _)
      exact (IsLocalRing.mem_maximalIdeal _).mp (Ideal.mem_comap.mp
        (heq.symm ▸ (IsLocalRing.mem_maximalIdeal a).mpr hna)) ha⟩
    exact ⟨hself.linearEquiv hE.matlisDual_of_finite_local⟩
  let eLoc (M : MaximalSpectrum B) : C M ≃ₗ[C M] TauCeti.MatlisDual A E (C M) :=
    Classical.choice (hiso M)
  let ePi : (∀ M, C M) ≃ₗ[∀ M, C M] ∀ M, TauCeti.MatlisDual A E (C M) :=
    { toFun := fun x M ↦ eLoc M (x M), invFun := fun y M ↦ (eLoc M).symm (y M)
      left_inv := fun x ↦ funext fun M ↦ (eLoc M).symm_apply_apply (x M)
      right_inv := fun y ↦ funext fun M ↦ (eLoc M).apply_symm_apply (y M)
      map_add' := fun x y ↦ funext fun M ↦ (eLoc M).map_add (x M) (y M)
      map_smul' := fun c x ↦ funext fun M ↦ (eLoc M).map_smul (c M) (x M) }
  let ePiDual := ePi.trans (matlisDualPiEquiv C).symm
  let eDualAlg := (TauCeti.MatlisDual.congr (R := A) (E := E) (A := A)
    eAlg.toLinearEquiv).restrictScalars A
  exact ⟨{
    toFun := fun b ↦ eDualAlg (ePiDual (eAlg b))
    invFun := fun ψ ↦ eAlg.symm (ePiDual.symm (eDualAlg.symm ψ))
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by simp
    map_smul' := fun b₁ b₂ ↦ by
      rw [RingHom.id_apply, smul_eq_mul, map_mul, ← smul_eq_mul (eAlg b₁), ePiDual.map_smul]
      apply TauCeti.MatlisDual.ext; intro x
      rw [LinearEquiv.restrictScalars_apply, TauCeti.MatlisDual.congr_apply,
        TauCeti.MatlisDual.smul_algebra_apply, LinearEquiv.restrictScalars_apply,
        TauCeti.MatlisDual.smul_algebra_apply, TauCeti.MatlisDual.congr_apply]
      exact congrArg (TauCeti.MatlisDual.equivLinearMap A E (∀ M, C M) (ePiDual (eAlg b₂)))
        (map_mul eAlg x b₁).symm }⟩

end ArtinianMatlisDuality

/-! ### 2. Unconditional existence of canonical fractional and integral ideals -/

namespace IsLocalRing.IsAnalyticallyReduced

private def matlisPerp {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (K U : Submodule A B) : Submodule A B where
  carrier := {b : B | ∀ u ∈ U, b * u ∈ K}
  add_mem' h₁ h₂ u hu := by rw [add_mul]; exact K.add_mem (h₁ u hu) (h₂ u hu)
  zero_mem' _ _ := by rw [zero_mul]; exact K.zero_mem
  smul_mem' a b hb u hu := by
    rw [show (a • b) * u = b * (a • u) by rw [Algebra.smul_def, Algebra.smul_def]; ring]
    exact hb _ (U.smul_mem a hu)

private lemma length_matlisPerp_quot_eq
    {A B E : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [AddCommGroup E] [Module A E] (hE : Module.IsCanonicalModule A E)
    (eB : B ≃ₗ[B] TauCeti.MatlisDual A E B)
    {Um U1 : Submodule A B} (hUm_le_U1 : Um ≤ U1) :
    let K : Submodule A B := LinearMap.ker (TauCeti.MatlisDual.equivLinearMap A E B (eB 1))
    Module.length A
        (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) =
      Module.length A (↥U1 ⧸ Um.comap U1.subtype) := by
  intro K
  have hperp_le : matlisPerp K U1 ≤ matlisPerp K Um := fun b hb u hu ↦ hb u (hUm_le_U1 hu)
  have heB_perp (U : Submodule A B) (b : B) :
      b ∈ matlisPerp K U ↔ eB b ∈ LinearMap.ker (TauCeti.MatlisDual.map U.subtype) := by
    rw [LinearMap.mem_ker]
    have hb_eq : eB b = b • eB 1 := by simpa only [smul_eq_mul, mul_one] using eB.map_smul b 1
    refine ⟨fun hb ↦ TauCeti.MatlisDual.ext fun u ↦ ?_, fun h0 u hu ↦ ?_⟩
    · rw [TauCeti.MatlisDual.map_apply, Submodule.coe_subtype, map_zero, LinearMap.zero_apply,
        hb_eq, TauCeti.MatlisDual.smul_algebra_apply, mul_comm u.val b]
      exact LinearMap.mem_ker.mp (hb u.val u.property)
    · rw [LinearMap.mem_ker, show TauCeti.MatlisDual.equivLinearMap A E B (eB 1) (b * u) =
          TauCeti.MatlisDual.equivLinearMap A E B (eB b) u by
        rw [hb_eq, TauCeti.MatlisDual.smul_algebra_apply, mul_comm u b]]
      simpa only [TauCeti.MatlisDual.map_apply, Submodule.coe_subtype, map_zero,
        LinearMap.zero_apply] using
        congrArg (fun g ↦ TauCeti.MatlisDual.equivLinearMap A E U g ⟨u, hu⟩) h0
  have hlen_perp (U : Submodule A B) :
      Module.length A ↥(matlisPerp K U) = Module.length A (B ⧸ U) := by
    let eA : B ≃ₗ[A] TauCeti.MatlisDual A E B := eB.restrictScalars A
    let mapSub := (TauCeti.MatlisDual.map (R := A) (E := E) U.subtype).restrictScalars A
    let mapMkQ := (TauCeti.MatlisDual.map (R := A) (E := E) U.mkQ).restrictScalars A
    have hexact : LinearMap.ker mapSub = LinearMap.range mapMkQ :=
      LinearMap.exact_iff.mp
        (TauCeti.MatlisDual.map_exact_of_exact hE.baer (LinearMap.exact_subtype_mkQ U))
    have hmap : (matlisPerp K U).map eA.toLinearMap = LinearMap.range mapMkQ := by
      rw [← hexact]; ext ψ
      exact ⟨fun ⟨b, hb, hψ⟩ ↦ hψ ▸ (heB_perp U b).mp hb,
        fun hψ ↦ ⟨eA.symm ψ, (heB_perp U (eA.symm ψ)).mpr (by simpa [eA, mapSub] using hψ),
          eA.apply_symm_apply ψ⟩⟩
    have h1 := ((eA.submoduleMap (matlisPerp K U)).trans (LinearEquiv.ofEq _ _ hmap)).length_eq
    have h2 := (LinearEquiv.ofInjective mapMkQ
      (TauCeti.MatlisDual.map_injective_of_surjective (Submodule.mkQ_surjective U))).length_eq
    have : Module.Finite A (B ⧸ U) := Module.Finite.of_surjective U.mkQ (Submodule.mkQ_surjective U)
    rw [h1, ← h2, hE.length_matlisDual_eq]
  have hlen_sub (P Q : Submodule A B) (hPQ : P ≤ Q) :
      Module.length A (↥Q ⧸ P.comap Q.subtype) + Module.length A ↥P = Module.length A ↥Q := by
    have hexact : Function.Exact (P.inclusion hPQ) (P.comap Q.subtype).mkQ := by
      rw [LinearMap.exact_iff, Submodule.ker_mkQ]; ext ⟨x, hx⟩
      refine ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨⟨y, hy⟩, hyeq⟩ ↦ ?_⟩
      have hyx : y = x := Subtype.ext_iff.mp hyeq; subst hyx; exact hy
    rw [Module.length_eq_add_of_exact _ _ (Submodule.inclusion_injective hPQ)
      (Submodule.mkQ_surjective _) hexact, add_comm]
  have hlen_quot_B (U : Submodule A B) :
      Module.length A (B ⧸ U) + Module.length A ↥U = Module.length A B := by
    rw [Module.length_eq_add_of_exact U.subtype U.mkQ (Submodule.subtype_injective U)
      (Submodule.mkQ_surjective U) (LinearMap.exact_subtype_mkQ U), add_comm]
  have hUm_fin : Module.length A ↥Um ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (TauCeti.isFiniteLength_of_finite A ↥Um)
  have hBU1_fin : Module.length A (B ⧸ U1) ≠ ⊤ := Module.length_ne_top_iff.mpr <|
    have : Module.Finite A (B ⧸ U1) :=
      Module.Finite.of_surjective U1.mkQ (Submodule.mkQ_surjective U1)
    TauCeti.isFiniteLength_of_finite A (B ⧸ U1)
  have hsum1 : (Module.length A
        (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) +
        Module.length A (B ⧸ U1)) + Module.length A ↥Um = Module.length A B := by
    rw [← hlen_perp U1, hlen_sub _ _ hperp_le, hlen_perp Um, hlen_quot_B Um]
  have hsum2 : (Module.length A (↥U1 ⧸ Um.comap U1.subtype) + Module.length A (B ⧸ U1)) +
      Module.length A ↥Um = Module.length A B := by
    calc _ = Module.length A (B ⧸ U1) +
            (Module.length A (↥U1 ⧸ Um.comap U1.subtype) + Module.length A ↥Um) := by ac_rfl
      _ = Module.length A B := by rw [hlen_sub _ _ hUm_le_U1, hlen_quot_B U1]
  exact WithTop.add_right_cancel hBU1_fin
    (WithTop.add_right_cancel hUm_fin (hsum1.trans hsum2.symm))

private lemma quot_colon_maximalIdeal_equiv_matlisPerp
    {R Q ST A B : Type*} [CommRing R] [IsLocalRing R]
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    [CommRing ST] [Algebra R ST]
    [CommRing A] [Algebra R A] [CommRing B] [Algebra ST B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [IsScalarTower R ST B]
    (hmkA_surj : Function.Surjective (algebraMap R A))
    (hmkB_surj : Function.Surjective (algebraMap ST B))
    (valS : ST →ₐ[R] Q) (hvalS_inj : Function.Injective valS)
    (c : R) (hc_reg : c ∈ R⁰)
    (hmkB_ker : RingHom.ker (algebraMap ST B) = Ideal.span {algebraMap R ST c})
    (hcS_le_m : ∀ s : ST, ∃ m ∈ maximalIdeal R,
      algebraMap R Q m = algebraMap R Q c * valS s)
    (K : Submodule A B) (hmem_K_iff_all : ∀ b : B, (∀ x : B, b * x ∈ K) ↔ b = 0)
    (ω : FractionalIdeal R⁰ Q)
    (hω_range : ∀ y ∈ (ω : Submodule R Q), y ∈ Set.range valS)
    (hω_valS_iff : ∀ s : ST, valS s ∈ (ω : Submodule R Q) ↔ algebraMap ST B s ∈ K)
    (hM_reg : PaperLib.FractionalIdeal.IsRegular (maximalIdeal R : FractionalIdeal R⁰ Q)) :
    let U1 : Submodule A B := LinearMap.range (Algebra.linearMap A B)
    let Um : Submodule A B :=
      Submodule.map (Algebra.linearMap A B) (Ideal.map (algebraMap R A) (maximalIdeal R))
    let ωm : Submodule R Q :=
      (PaperLib.FractionalIdeal.colon ω (maximalIdeal R : FractionalIdeal R⁰ Q) hM_reg :
        Submodule R Q)
    Nonempty ((↥ωm ⧸ (ω : Submodule R Q).comap ωm.subtype) ≃ₗ[R]
      (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype)) := by
  intro U1 Um ωm
  have hcolon_S : ∀ y : Q, (∀ s : ST, y * valS s ∈ (ω : Submodule R Q)) →
      ∃ s₀ : ST, y = algebraMap R Q c * valS s₀ := fun y hy ↦ by
    obtain ⟨sy, rfl⟩ := hω_range y (by simpa using hy 1)
    have hmk0 : algebraMap ST B sy = 0 := (hmem_K_iff_all _).mp fun x ↦ by
      obtain ⟨s, rfl⟩ := hmkB_surj x
      rw [← map_mul, ← hω_valS_iff, map_mul]; exact hy s
    obtain ⟨s₀, hs₀⟩ := Ideal.mem_span_singleton'.mp (hmkB_ker ▸ RingHom.mem_ker.mpr hmk0)
    exact ⟨s₀, by rw [← hs₀, map_mul, valS.commutes, mul_comm]⟩
  have hωm_range : ∀ y ∈ ωm, ∃ s : ST, valS s = y := fun y hy ↦ by
    obtain ⟨s₀, hs₀⟩ := hcolon_S (algebraMap R Q c * y) fun s ↦ by
      obtain ⟨m, hm, hm_eq⟩ := hcS_le_m s
      rw [show (algebraMap R Q c * y) * valS s = y * algebraMap R Q m by rw [hm_eq]; ring]
      exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hy) _
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hm)
    exact ⟨s₀, ((IsLocalization.map_units Q ⟨c, hc_reg⟩).mul_left_cancel hs₀).symm⟩
  have hU1_perp : matlisPerp K U1 = K := by
    ext b; refine ⟨fun h ↦ by simpa using h 1 ⟨1, by simp⟩, fun hb u ⟨a, ha⟩ ↦ ?_⟩
    subst ha
    rw [show b * Algebra.linearMap A B a = a • b by
      rw [Algebra.linearMap_apply, Algebra.smul_def, mul_comm]]
    exact K.smul_mem a hb
  have hω_iff (s : ST) : valS s ∈ (ω : Submodule R Q) ↔ algebraMap ST B s ∈ matlisPerp K U1 := by
    rw [hU1_perp, hω_valS_iff]
  have hωm_iff (s : ST) : valS s ∈ ωm ↔ algebraMap ST B s ∈ matlisPerp K Um := by
    refine ⟨fun hs u ⟨q, hq, hqu⟩ ↦ ?_, fun h ↦ ?_⟩
    · subst hqu
      obtain ⟨m, hm, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hmkA_surj).mp hq
      have hsm : valS (s * algebraMap R ST m) ∈ (ω : Submodule R Q) := by
        rw [map_mul, valS.commutes]
        exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hs) _
          (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hm)
      have heq : algebraMap ST B s * Algebra.linearMap A B (algebraMap R A m) =
          algebraMap ST B (s * algebraMap R ST m) := by
        rw [map_mul, Algebra.linearMap_apply, ← IsScalarTower.algebraMap_apply R A B,
          ← IsScalarTower.algebraMap_apply R ST B]
      exact heq ▸ (hω_valS_iff _).mp hsm
    · refine PaperLib.FractionalIdeal.mem_colon_iff.mpr fun z hz ↦ ?_
      obtain ⟨m, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hz
      change valS s * algebraMap R Q m ∈ (ω : Submodule R Q)
      rw [← valS.commutes m, ← map_mul, hω_valS_iff]
      have heq : algebraMap ST B (s * algebraMap R ST m) =
          algebraMap ST B s * Algebra.linearMap A B (algebraMap R A m) := by
        rw [map_mul, Algebra.linearMap_apply, ← IsScalarTower.algebraMap_apply R A B,
          ← IsScalarTower.algebraMap_apply R ST B]
      exact heq ▸ h _ ⟨algebraMap R A m, Ideal.mem_map_of_mem _ hm, rfl⟩
  let qPerp := (matlisPerp K U1).comap (matlisPerp K Um).subtype
  let liftS (y : ↥ωm) : ST := (hωm_range y.val y.property).choose
  have hliftS (y : ↥ωm) : valS (liftS y) = y.val := (hωm_range y.val y.property).choose_spec
  let Φ0 : ↥ωm →ₗ[R] ↥(matlisPerp K Um) :=
    { toFun := fun y ↦
        ⟨algebraMap ST B (liftS y), (hωm_iff (liftS y)).mp (by rw [hliftS]; exact y.property)⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        have heq : liftS (y₁ + y₂) = liftS y₁ + liftS y₂ := hvalS_inj <| by
          rw [map_add, hliftS, hliftS, hliftS]; rfl
        change algebraMap ST B (liftS (y₁ + y₂)) =
          algebraMap ST B (liftS y₁) + algebraMap ST B (liftS y₂)
        rw [heq, map_add]
      map_smul' := fun r y ↦ Subtype.ext <| by
        have heq : liftS (r • y) = r • liftS y := hvalS_inj <| by
          rw [map_smul, hliftS, hliftS]; rfl
        change algebraMap ST B (liftS (r • y)) = r • algebraMap ST B (liftS y)
        rw [heq, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R ST B,
          Algebra.smul_def] }
  let Φ : ↥ωm →ₗ[R] ↥(matlisPerp K Um) ⧸ qPerp := qPerp.mkQ.restrictScalars R ∘ₗ Φ0
  have hΦ_surj : Function.Surjective Φ := fun q ↦ by
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, rfl⟩ := hmkB_surj b
    have hs_mem : valS s ∈ ωm := (hωm_iff s).mpr hb
    refine ⟨⟨valS s, hs_mem⟩, congrArg (Submodule.Quotient.mk (p := qPerp)) (Subtype.ext ?_)⟩
    change algebraMap ST B (liftS ⟨valS s, hs_mem⟩) = algebraMap ST B s
    rw [hvalS_inj (hliftS ⟨valS s, hs_mem⟩)]
  have hΦ_ker : LinearMap.ker Φ = (ω : Submodule R Q).comap ωm.subtype := by
    ext y
    change (Submodule.Quotient.mk (Φ0 y) : ↥(matlisPerp K Um) ⧸ qPerp) = 0 ↔
      y.val ∈ (ω : Submodule R Q)
    rw [Submodule.Quotient.mk_eq_zero]
    change algebraMap ST B (liftS y) ∈ matlisPerp K U1 ↔ y.val ∈ (ω : Submodule R Q)
    rw [← hω_iff (liftS y), hliftS]
  exact ⟨Submodule.quotEquivOfEq _ _ hΦ_ker.symm ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective Φ hΦ_surj⟩

private lemma exists_isCanonical_of_artinian_bridge
    {R Q ST : Type*} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]
    (hdim : ringKrullDim R = 1)
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q]
    [CommRing ST] [Algebra R ST] [IsPrincipalIdealRing ST] [Module.Finite R ST]
    (valS : ST →ₐ[R] Q) (hvalS_inj : Function.Injective valS)
    (Sfrac : FractionalIdeal R⁰ Q)
    (hSfrac_mem : ∀ x : Q, x ∈ Sfrac ↔ x ∈ Set.range valS)
    (c : R) (hc_reg : c ∈ R⁰)
    (hcS_le_m : ∀ s : ST, ∃ m ∈ maximalIdeal R,
      algebraMap R Q m = algebraMap R Q c * valS s) :
    ∃ ω : FractionalIdeal R⁰ Q, PaperLib.FractionalIdeal.IsCanonical ω ∧ ω ≤ Sfrac := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let Ic : Ideal R := (Ideal.span {algebraMap R ST c}).comap (algebraMap R ST)
  have hc_mem_Ic : c ∈ Ic := Ideal.mem_comap.mpr (Ideal.mem_span_singleton_self _)
  have hIc_le_max : Ic ≤ maximalIdeal R := fun r hr ↦ by
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hr)
    obtain ⟨m, hm, hm_eq⟩ := hcS_le_m s
    exact (IsFractionRing.injective R Q (by
      rw [hm_eq, mul_comm, ← valS.commutes c, ← map_mul, hs, valS.commutes]) : r = m) ▸ hm
  let A := R ⧸ Ic
  have _ : IsLocalRing A :=
    have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (maximalIdeal.isMaximal R).ne_top (top_unique (htop ▸ hIc_le_max))
    IsLocalRing.of_surjective' (Ideal.Quotient.mk Ic) Ideal.Quotient.mk_surjective
  have _ : IsArtinianRing A :=
    have hfin : IsFiniteLength R (R ⧸ Ic) :=
      TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem Ic hc_mem_Ic hc_reg
    isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hfin).2
  let B := ST ⧸ Ideal.span {algebraMap R ST c}
  let φAB : A →+* B := Ideal.Quotient.lift Ic
    ((Ideal.Quotient.mk (Ideal.span {algebraMap R ST c})).comp (algebraMap R ST))
    (fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hr))
  let _ : Algebra A B := φAB.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hφAB_inj : Function.Injective φAB := (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  have _ : Module.Finite R B :=
    have : Module.Finite ST B := Module.Finite.of_surjective
      (Algebra.linearMap ST B) Ideal.Quotient.mk_surjective
    Module.Finite.trans ST B
  have _ : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  have _ : IsArtinianRing B := IsArtinianRing.of_finite A B
  have _ : IsPrincipalIdealRing B :=
    IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨E, _, _, hE⟩ := IsLocalRing.exists_isCanonicalModule A
  obtain ⟨eB⟩ := nonempty_linearEquiv_self_matlisDual_of_pir (B := B) hE
  let K : Submodule A B := LinearMap.ker (TauCeti.MatlisDual.equivLinearMap A E B (eB 1))
  have hmem_K_iff_all (b : B) : (∀ x : B, b * x ∈ K) ↔ b = 0 := by
    refine ⟨fun h ↦ ?_, fun hb x ↦ by rw [hb, zero_mul]; exact K.zero_mem⟩
    have hbφ : b • eB 1 = 0 := TauCeti.MatlisDual.ext fun x ↦ by
      rw [TauCeti.MatlisDual.smul_algebra_apply, mul_comm x b, map_zero, LinearMap.zero_apply]
      exact LinearMap.mem_ker.mp (h x)
    exact eB.injective ((by simpa only [smul_eq_mul, mul_one, hbφ] using eB.map_smul b 1 :
      eB b = 0).trans (map_zero eB).symm)
  let mkB : ST →ₗ[R] B := (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R ST c})).toLinearMap
  let Wsub : Submodule R Q := ((K.restrictScalars R).comap mkB).map valS.toLinearMap
  have hW_valS_iff (s : ST) : valS s ∈ Wsub ↔ algebraMap ST B s ∈ K :=
    ⟨fun ⟨s', hs', hs_eq⟩ ↦ hvalS_inj hs_eq ▸ hs', fun hs ↦ ⟨s, hs, rfl⟩⟩
  have hW_le_S : Wsub ≤ Sfrac := fun _ ⟨s, _, hs⟩ ↦ hs ▸ (hSfrac_mem (valS s)).mpr ⟨s, rfl⟩
  let ω : FractionalIdeal R⁰ Q := ⟨Wsub, FractionalIdeal.isFractional_of_le hW_le_S⟩
  have hω_reg : PaperLib.FractionalIdeal.IsRegular ω := by
    have hc1 : algebraMap R Q c ∈ (ω : Submodule R Q) := by
      change algebraMap R Q c ∈ Wsub; rw [← valS.commutes c, hW_valS_iff]
      change Ideal.Quotient.mk (Ideal.span {algebraMap R ST c}) (algebraMap R ST c) ∈ K
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact K.zero_mem
    exact PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mpr
      ⟨algebraMap R Q c, hc1, IsLocalization.map_units Q ⟨c, hc_reg⟩⟩
  have hM_reg : PaperLib.FractionalIdeal.IsRegular (maximalIdeal R : FractionalIdeal R⁰ Q) :=
    PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay hdim
  refine ⟨ω, ?_, hW_le_S⟩
  rw [PaperLib.FractionalIdeal.isCanonical_iff_length_colon_maximalIdeal_eq_one hdim hω_reg hM_reg]
  let U1 : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  let mA : Ideal A := Ideal.map (algebraMap R A) (maximalIdeal R)
  let Um : Submodule A B := Submodule.map (Algebra.linearMap A B) mA
  have hUm_le_U1 : Um ≤ U1 := fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  obtain ⟨eQuotR⟩ := quot_colon_maximalIdeal_equiv_matlisPerp Ideal.Quotient.mk_surjective
    Ideal.Quotient.mk_surjective valS hvalS_inj c hc_reg Ideal.mk_ker hcS_le_m K hmem_K_iff_all ω
    (fun y hy ↦ (hSfrac_mem y).mp (hW_le_S hy)) hW_valS_iff hM_reg
  have hlen_eq_U := length_matlisPerp_quot_eq hE eB hUm_le_U1
  let eAU1 : A ≃ₗ[A] ↥U1 := LinearEquiv.ofInjective (Algebra.linearMap A B) hφAB_inj
  have hU1_quot_len : Module.length A (↥U1 ⧸ Um.comap U1.subtype) = 1 := by
    let eQ : (A ⧸ mA) ≃ₗ[A] (↥U1 ⧸ Um.comap U1.subtype) :=
      Submodule.Quotient.equiv mA (Um.comap U1.subtype) eAU1 (by
        ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Um]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, Subtype.ext_iff.mp hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, Subtype.ext hyx⟩⟩)
    have hmA_max : mA = IsLocalRing.maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal
        (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hIc_le_max))
    rw [← eQ.length_eq, hmA_max, Ideal.length_quotient_eq_one]
  have : RingHomSurjective (algebraMap R A) := ⟨Ideal.Quotient.mk_surjective⟩
  let idSemilin : (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) →ₛₗ[
      algebraMap R A] (↥(matlisPerp K Um) ⧸ (matlisPerp K U1).comap (matlisPerp K Um).subtype) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul A r x).symm }
  rw [eQuotR.length_eq, LinearMap.length_eq_of_bijective idSemilin Function.bijective_id,
    hlen_eq_U, hU1_quot_len]

/-- The normalization `integralClosure R (FractionRing R)` of an analytically reduced Noetherian
local ring of Krull dimension at most `1` is a fractional `R`-submodule of `FractionRing R`. -/
theorem isFractional_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    IsFractional R⁰ (integralClosure R (FractionRing R)).toSubmodule :=
  FractionalIdeal.isFractional_of_fg <|
    (Module.Finite.iff_fg (N := (integralClosure R (FractionRing R)).toSubmodule)).mp
      hred.finite_integralClosure

/-- The normalization `integralClosure R (FractionRing R)` viewed as a fractional ideal of an
analytically reduced Noetherian local ring of Krull dimension at most `1`. -/
@[expose] noncomputable def integralClosureFractionalIdeal {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    FractionalIdeal R⁰ (FractionRing R) :=
  ⟨(integralClosure R (FractionRing R)).toSubmodule, hred.isFractional_integralClosure⟩

/-- Definitional unfolding of `IsAnalyticallyReduced.integralClosureFractionalIdeal`. -/
theorem integralClosureFractionalIdeal_def {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    hred.integralClosureFractionalIdeal =
      ⟨(integralClosure R (FractionRing R)).toSubmodule, hred.isFractional_integralClosure⟩ :=
  rfl

/-- Membership in `IsAnalyticallyReduced.integralClosureFractionalIdeal`. -/
@[simp, grind =]
theorem mem_integralClosureFractionalIdeal_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) {x : FractionRing R} :
    x ∈ hred.integralClosureFractionalIdeal ↔ x ∈ integralClosure R (FractionRing R) :=
  Iff.rfl

/-- `1 ≤ hred.integralClosureFractionalIdeal`. -/
theorem one_le_integralClosureFractionalIdeal {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    (1 : FractionalIdeal R⁰ (FractionRing R)) ≤ hred.integralClosureFractionalIdeal := by
  intro x hx
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hx
  exact (integralClosure R (FractionRing R)).algebraMap_mem r

/-- The normalization fractional ideal is regular. -/
theorem isRegular_integralClosureFractionalIdeal {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsAnalyticallyReduced R) :
    PaperLib.FractionalIdeal.IsRegular hred.integralClosureFractionalIdeal :=
  PaperLib.FractionalIdeal.isRegular_one.mono hred.one_le_integralClosureFractionalIdeal

/-- **Unconditional existence of canonical fractional ideals inside the normalization**: every
one-dimensional Noetherian analytically reduced local ring `R` admits a canonical fractional ideal
`ω` contained in `integralClosure R (FractionRing R)`. -/
theorem exists_isCanonical_le_integralClosure {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1) :
    let _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
    ∃ ω : FractionalIdeal R⁰ (FractionRing R),
      PaperLib.FractionalIdeal.IsCanonical ω ∧ ω ≤ hred.integralClosureFractionalIdeal := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsReduced R := hred.isReduced
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  have : IsPrincipalIdealRing ↥(integralClosure R (FractionRing R)) :=
    hred.isPrincipalIdealRing_integralClosure
  have : Module.Finite R ↥(integralClosure R (FractionRing R)) := hred.finite_integralClosure
  obtain ⟨m₀, hm₀_max, hm₀_reg⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdim
  obtain ⟨d₀, hd₀_reg, hd₀_frac⟩ := hred.isFractional_integralClosure
  refine exists_isCanonical_of_artinian_bridge hdim
    (integralClosure R (FractionRing R)).val Subtype.val_injective
    hred.integralClosureFractionalIdeal
    (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.property⟩)
    (m₀ * d₀) (mul_mem hm₀_reg hd₀_reg) fun s ↦ ?_
  obtain ⟨r, hr⟩ := hd₀_frac s.val s.property
  refine ⟨m₀ * r, (maximalIdeal R).mul_mem_right r hm₀_max, ?_⟩
  change algebraMap R (FractionRing R) (m₀ * r) =
    algebraMap R (FractionRing R) (m₀ * d₀) * s.val
  rw [map_mul, hr, Algebra.smul_def, map_mul, mul_assoc]

/-- **Unconditional existence of canonical fractional ideals**: every one-dimensional Noetherian
analytically reduced local ring `R` admits a canonical fractional ideal. -/
theorem exists_isCanonical {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1) :
    ∃ ω : FractionalIdeal R⁰ (FractionRing R), PaperLib.FractionalIdeal.IsCanonical ω := by
  obtain ⟨ω, hω, _⟩ := hred.exists_isCanonical_le_integralClosure hdim
  exact ⟨ω, hω⟩

/-- **Unconditional existence of canonical integral ideals**: every one-dimensional Noetherian
analytically reduced local ring `R` admits a regular ideal `ω : Ideal R` whose image in
`FractionRing R` is a canonical fractional ideal. -/
theorem exists_isCanonical_ideal {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1) :
    ∃ ω : Ideal R,
      PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)) := by
  obtain ⟨J, hJ⟩ := hred.exists_isCanonical hdim
  obtain ⟨d, hd, hJfrac⟩ := J.isFractional
  let ud : (FractionRing R)ˣ := (IsLocalization.map_units (FractionRing R) ⟨d, hd⟩).unit
  have hle1 : FractionalIdeal.spanSingleton R⁰ (ud : FractionRing R) * J ≤ 1 := by
    intro x hx
    have hx' : x ∈ (FractionalIdeal.spanSingleton R⁰ (ud : FractionRing R) :
        Submodule R (FractionRing R)) * (J : Submodule R (FractionRing R)) := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
      Submodule.mem_smul_pointwise_iff_exists] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    obtain ⟨a, ha⟩ := hJfrac y hy
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a, ?_⟩
    change algebraMap R (FractionRing R) a = algebraMap R (FractionRing R) d * y
    simpa only [Algebra.smul_def] using ha
  obtain ⟨ω, hω⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  exact ⟨ω, hω ▸ PaperLib.FractionalIdeal.IsCanonical.spanSingleton_mul hJ ud⟩

end IsLocalRing.IsAnalyticallyReduced

/-! ### 3. Conductor–canonical length duality and colon identities -/

section ConductorCanonicalDuality

private lemma colon_one_integralClosure_eq_coeIdeal_conductor
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    (hred : IsLocalRing.IsAnalyticallyReduced R) :
    PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
        hred.integralClosureFractionalIdeal hred.isRegular_integralClosureFractionalIdeal =
      ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) := by
  ext x; rw [PaperLib.FractionalIdeal.mem_colon_iff, FractionalIdeal.mem_coeIdeal]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp
      (hx 1 (integralClosure R (FractionRing R)).one_mem)
    rw [mul_one] at ha
    refine ⟨a, TauCeti.Algebra.mem_conductor_iff.mpr fun s ↦ ?_, ha⟩
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hx s.val s.property)
    exact ⟨c, Subtype.ext (by simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, ha]
      using hc)⟩
  · rintro ⟨a, ha, rfl⟩ y hy
    obtain ⟨c, hc⟩ := (TauCeti.Algebra.mem_conductor_iff.mp ha) ⟨y, hy⟩
    exact (FractionalIdeal.mem_one_iff R⁰).mpr ⟨c, by
      simpa only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul] using congrArg Subtype.val hc⟩

private lemma isRegular_conductor_integralClosure
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    (hred : IsLocalRing.IsAnalyticallyReduced R) :
    PaperLib.FractionalIdeal.IsRegular
      ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) := by
  rw [← colon_one_integralClosure_eq_coeIdeal_conductor hred]
  exact PaperLib.FractionalIdeal.isRegular_one.colon hred.isRegular_integralClosureFractionalIdeal

private lemma colon_one_conductor_eq_integralClosure
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [Ring.KrullDimLE 1 R]
    (hred : IsLocalRing.IsAnalyticallyReduced R) :
    PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R))
        ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
          FractionalIdeal R⁰ (FractionRing R))
        (isRegular_conductor_integralClosure hred) =
      hred.integralClosureFractionalIdeal := by
  let Q := FractionRing R
  let S := integralClosure R Q
  let cF : FractionalIdeal R⁰ Q :=
    ((TauCeti.Algebra.conductor R ↥S : Ideal R) : FractionalIdeal R⁰ Q)
  have hcF_eq : cF = PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q)
      hred.integralClosureFractionalIdeal hred.isRegular_integralClosureFractionalIdeal :=
    (colon_one_integralClosure_eq_coeIdeal_conductor hred).symm
  have hcF_reg : PaperLib.FractionalIdeal.IsRegular cF :=
    isRegular_conductor_integralClosure hred
  refine le_antisymm ?_ ?_
  · intro x hx
    have hmul_cF : ∀ y ∈ (cF : Submodule R Q), x * y ∈ (cF : Submodule R Q) := fun y hy ↦ by
      change x * y ∈ cF; rw [hcF_eq, PaperLib.FractionalIdeal.mem_colon_iff]
      intro s hs
      have hys : y * s ∈ cF := by
        have hy' : y ∈ cF := hy
        rw [hcF_eq, PaperLib.FractionalIdeal.mem_colon_iff] at hy' ⊢
        exact fun t ht ↦ by rw [mul_assoc]; exact hy' (s * t) (S.mul_mem hs ht)
      rw [mul_assoc]; exact (PaperLib.FractionalIdeal.mem_colon_iff.mp hx) (y * s) hys
    let A' : Subalgebra R Q :=
      { carrier := {q : Q | ∀ y ∈ (cF : Submodule R Q), q * y ∈ (cF : Submodule R Q)}
        mul_mem' := fun ha hb y hy ↦ by rw [mul_assoc]; exact ha _ (hb _ hy)
        one_mem' := fun y hy ↦ by rwa [one_mul]
        add_mem' := fun ha hb y hy ↦ by
          rw [add_mul]; exact (cF : Submodule R Q).add_mem (ha _ hy) (hb _ hy)
        zero_mem' := fun y _ ↦ by rw [zero_mul]; exact (cF : Submodule R Q).zero_mem
        algebraMap_mem' := fun r y hy ↦ by
          rw [← Algebra.smul_def]; exact (cF : Submodule R Q).smul_mem r hy }
    let f : A' →ₐ[R] Module.End R ↥(cF : Submodule R Q) :=
      AlgHom.ofLinearMap
        { toFun := fun q ↦
            { toFun := fun y ↦ ⟨q.val * y.val, q.property y.val y.property⟩
              map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
              map_smul' := fun r y ↦ Subtype.ext (by
                change q.val * (r • y.val) = r • (q.val * y.val); rw [mul_smul_comm]) }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_mul _ _ _)
          map_smul' := fun r q ↦ LinearMap.ext fun y ↦ Subtype.ext (by
            change (r • q.val) * y.val = r • (q.val * y.val); rw [smul_mul_assoc]) }
        (LinearMap.ext fun _ ↦ Subtype.ext (one_mul _))
        (fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (mul_assoc _ _ _))
    have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ by
      obtain ⟨u, hu, hu_unit⟩ := PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mp hcF_reg
      exact Subtype.ext (hu_unit.mul_right_cancel
        (congrArg (fun g : Module.End R ↥(cF : Submodule R Q) ↦ (g ⟨u, hu⟩ : Q)) hq))
    have : FaithfulSMul R Q :=
      ⟨fun h ↦ IsFractionRing.injective R Q (by simpa [Algebra.smul_def] using h 1)⟩
    have : Module.Finite R cF.num := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian cF.num)
    have : Module.Finite R ↥(cF : Submodule R Q) :=
      Module.Finite.equiv (FractionalIdeal.equivNumOfIsLocalization cF).symm
    change IsIntegral R (A'.val ⟨x, hmul_cF⟩)
    rw [isIntegral_algHom_iff A'.val Subtype.val_injective, ← isIntegral_algHom_iff f hf_inj]
    exact Algebra.IsIntegral.isIntegral (R := R) _
  · rw [PaperLib.FractionalIdeal.le_colon_iff hcF_reg, mul_comm, hcF_eq]
    exact PaperLib.FractionalIdeal.mul_colon_le 1 hred.integralClosureFractionalIdeal
      hred.isRegular_integralClosureFractionalIdeal

namespace FractionalIdeal.IsCanonical

/-- **Currying identity for canonical ideals**: for any canonical fractional ideal `ω` and any
regular fractional ideal `J`, `(ω :_Q (J * ω)) = (1 :_Q J)`. -/
theorem colon_mul_eq_one_colon {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]
    [IsFractionRing R Q] {ω J : FractionalIdeal R⁰ Q}
    (hω : PaperLib.FractionalIdeal.IsCanonical ω) (hJ : PaperLib.FractionalIdeal.IsRegular J) :
    PaperLib.FractionalIdeal.colon ω (J * ω) (hJ.mul hω.isRegular) =
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) J hJ := by
  have hcomm : PaperLib.FractionalIdeal.colon ω (J * ω) (hJ.mul hω.isRegular) =
      PaperLib.FractionalIdeal.colon ω (ω * J) (hω.isRegular.mul hJ) := by
    ext x; simp only [PaperLib.FractionalIdeal.mem_colon_iff, mul_comm J ω]
  rw [hcomm, PaperLib.FractionalIdeal.colon_mul ω ω J hω.isRegular hJ]
  have h1 : PaperLib.FractionalIdeal.colon ω ω hω.isRegular = 1 := hω.colon_self
  ext x; simp only [PaperLib.FractionalIdeal.mem_colon_iff, h1]

/-- **Conductor-colon identity**: over a one-dimensional Noetherian analytically reduced local ring
`R`, every canonical fractional ideal `ω` satisfies `(ω :_Q Rbar) = 𝔠 * ω`, where `Rbar` is the
normalization and `𝔠 = TauCeti.Algebra.conductor R Rbar`. -/
theorem colon_integralClosure_eq_conductor_mul {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsLocalRing.IsAnalyticallyReduced R)
    {ω : FractionalIdeal R⁰ (FractionRing R)} (hω : PaperLib.FractionalIdeal.IsCanonical ω) :
    PaperLib.FractionalIdeal.colon ω hred.integralClosureFractionalIdeal
        hred.isRegular_integralClosureFractionalIdeal =
      ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) * ω := by
  let cF : FractionalIdeal R⁰ (FractionRing R) :=
    ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
      FractionalIdeal R⁰ (FractionRing R))
  have hcF_reg : PaperLib.FractionalIdeal.IsRegular cF :=
    isRegular_conductor_integralClosure hred
  have hS_eq : hred.integralClosureFractionalIdeal =
      PaperLib.FractionalIdeal.colon ω (cF * ω) (hcF_reg.mul hω.isRegular) :=
    (colon_one_conductor_eq_integralClosure hred).symm.trans
      (FractionalIdeal.IsCanonical.colon_mul_eq_one_colon hω hcF_reg).symm
  have hcc := hω.colon_colon (hcF_reg.mul hω.isRegular)
  exact FractionalIdeal.coeToSubmodule_injective (by
    change PaperLib.FractionalIdeal.colonSubmodule (ω : Submodule R (FractionRing R))
        (hred.integralClosureFractionalIdeal : Submodule R (FractionRing R)) = _
    rw [hS_eq]; exact congrArg FractionalIdeal.coeToSubmodule hcc)

/-- **Double-colon conductor equivalence**: over a one-dimensional Noetherian analytically reduced
local ring `R`, for any canonical fractional ideal `ω` and any regular fractional ideal `J`,
`𝔠 * ω ≤ J * ω ↔ (1 :_Q J) ≤ Rbar`. -/
theorem conductor_mul_le_mul_iff_one_colon_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] (hred : IsLocalRing.IsAnalyticallyReduced R)
    {ω J : FractionalIdeal R⁰ (FractionRing R)}
    (hω : PaperLib.FractionalIdeal.IsCanonical ω) (hJ : PaperLib.FractionalIdeal.IsRegular J) :
    ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
        FractionalIdeal R⁰ (FractionRing R)) * ω ≤ J * ω ↔
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R)) J hJ ≤
        hred.integralClosureFractionalIdeal := by
  let cF : FractionalIdeal R⁰ (FractionRing R) :=
    ((TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) : Ideal R) :
      FractionalIdeal R⁰ (FractionRing R))
  have hcF_reg : PaperLib.FractionalIdeal.IsRegular cF :=
    isRegular_conductor_integralClosure hred
  have hS_eq : hred.integralClosureFractionalIdeal =
      PaperLib.FractionalIdeal.colon ω (cF * ω) (hcF_reg.mul hω.isRegular) :=
    (colon_one_conductor_eq_integralClosure hred).symm.trans
      (FractionalIdeal.IsCanonical.colon_mul_eq_one_colon hω hcF_reg).symm
  have h1J_eq : PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ (FractionRing R)) J hJ =
      PaperLib.FractionalIdeal.colon ω (J * ω) (hJ.mul hω.isRegular) :=
    (FractionalIdeal.IsCanonical.colon_mul_eq_one_colon hω hJ).symm
  refine ⟨fun hle ↦ by
    rw [h1J_eq, hS_eq]
    exact PaperLib.FractionalIdeal.colon_antitone_right ω (hcF_reg.mul hω.isRegular)
      (hJ.mul hω.isRegular) hle, fun hle ↦ ?_⟩
  rw [← FractionalIdeal.IsCanonical.colon_integralClosure_eq_conductor_mul hred hω]
  refine (PaperLib.FractionalIdeal.colon_antitone_right ω
    (PaperLib.FractionalIdeal.isRegular_one.colon hJ)
    hred.isRegular_integralClosureFractionalIdeal hle).trans fun x hx ↦ ?_
  have hcc := hω.colon_colon (hJ.mul hω.isRegular)
  have hx' : x ∈ PaperLib.FractionalIdeal.colon ω
      (PaperLib.FractionalIdeal.colon ω (J * ω) (hJ.mul hω.isRegular))
      (hω.isRegular.colon (hJ.mul hω.isRegular)) :=
    PaperLib.FractionalIdeal.mem_colon_iff.mpr fun y hy ↦
      PaperLib.FractionalIdeal.mem_colon_iff.mp hx y (h1J_eq.symm ▸ hy)
  rwa [hcc] at hx'

/-- **Conductor–canonical length duality**: over a one-dimensional Noetherian analytically reduced
local ring `R` with normalization `Rbar = integralClosure R (FractionRing R)` and conductor
`𝔠 = TauCeti.Algebra.conductor R Rbar`, every canonical ideal `ω : Ideal R` satisfies
`Module.length R (↥ω ⧸ (𝔠 * ω).comap ω.subtype) = Module.length R (↥Rbar ⧸ (1 : Submodule R Rbar))`.
-/
theorem length_quotient_conductor_mul_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hred : IsLocalRing.IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
      (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R))) :
    Module.length R
        (↥ω ⧸
          Submodule.comap ω.subtype
            (TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) * ω)) =
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsReduced R := hred.isReduced
  have : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  let Q := FractionRing R
  let S := integralClosure R Q
  let 𝔠 : Ideal R := TauCeti.Algebra.conductor R ↥S
  let ωF : FractionalIdeal R⁰ Q := (ω : FractionalIdeal R⁰ Q)
  let cF : FractionalIdeal R⁰ Q := (𝔠 : FractionalIdeal R⁰ Q)
  let SF : FractionalIdeal R⁰ Q := hred.integralClosureFractionalIdeal
  have hduality := hω.length_colon_eq hdim PaperLib.FractionalIdeal.isRegular_one
    hred.isRegular_integralClosureFractionalIdeal hred.one_le_integralClosureFractionalIdeal
  have hcol1 : PaperLib.FractionalIdeal.colon ωF 1 PaperLib.FractionalIdeal.isRegular_one = ωF :=
    PaperLib.FractionalIdeal.colon_one ωF
  have hcolS : PaperLib.FractionalIdeal.colon ωF SF hred.isRegular_integralClosureFractionalIdeal =
      cF * ωF :=
    FractionalIdeal.IsCanonical.colon_integralClosure_eq_conductor_mul hred hω
  have hcω_eq : ((𝔠 * ω : Ideal R) : FractionalIdeal R⁰ Q) = cF * ωF :=
    FractionalIdeal.coeIdeal_mul 𝔠 ω
  let eω : ↥ω ≃ₗ[R] ↥(ωF : Submodule R Q) :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R Q) (IsFractionRing.injective R Q) ω).trans
      (LinearEquiv.ofEq _ _ (by
        ext x; simp only [Submodule.mem_map, Algebra.linearMap_apply,
          FractionalIdeal.mem_coeToSubmodule,
          ωF, FractionalIdeal.mem_coeIdeal]))
  let e1 : ↥(ωF : Submodule R Q) ≃ₗ[R]
      ↥(PaperLib.FractionalIdeal.colon ωF 1 PaperLib.FractionalIdeal.isRegular_one :
        Submodule R Q) :=
    LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hcol1.symm)
  let eLHS : (↥ω ⧸ Submodule.comap ω.subtype (𝔠 * ω)) ≃ₗ[R]
      (↥(PaperLib.FractionalIdeal.colon ωF 1 PaperLib.FractionalIdeal.isRegular_one :
          Submodule R Q) ⧸
        (PaperLib.FractionalIdeal.colon ωF SF hred.isRegular_integralClosureFractionalIdeal :
          Submodule R Q).comap
          (PaperLib.FractionalIdeal.colon ωF 1 PaperLib.FractionalIdeal.isRegular_one :
            Submodule R Q).subtype) :=
    Submodule.Quotient.equiv _ _ (eω.trans e1) (by
      ext ⟨y, hy⟩
      change ⟨y, hy⟩ ∈ Submodule.map (eω.trans e1).toLinearMap
          (Submodule.comap ω.subtype (𝔠 * ω)) ↔ _
      rw [Submodule.mem_map]
      simp only [Submodule.mem_comap, Submodule.coe_subtype, FractionalIdeal.mem_coeToSubmodule,
        hcolS,
        ← hcω_eq, FractionalIdeal.mem_coeIdeal]
      constructor
      · rintro ⟨⟨a, _⟩, ha_cω, hay⟩
        exact ⟨a, ha_cω, congrArg Subtype.val hay⟩
      · rintro ⟨a, ha_cω, hay⟩
        exact ⟨⟨a, Ideal.mul_le_right ha_cω⟩, ha_cω, Subtype.ext hay⟩)
  let eRHS : (↥S ⧸ (1 : Submodule R ↥S)) ≃ₗ[R]
      (↥(SF : Submodule R Q) ⧸
        ((1 : FractionalIdeal R⁰ Q) : Submodule R Q).comap (SF : Submodule R Q).subtype) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.refl R ↥S) (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        Submodule.mem_one, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨⟨_, _⟩, ⟨r, hr⟩, hzy⟩ ↦ ⟨r, (congrArg Subtype.val hr).trans
          (congrArg Subtype.val hzy)⟩,
        fun ⟨r, hr⟩ ↦ ⟨⟨y, hy⟩, ⟨r, Subtype.ext hr⟩, rfl⟩⟩)
  rw [eLHS.length_eq, hduality, ← eRHS.length_eq]

end FractionalIdeal.IsCanonical

end ConductorCanonicalDuality

/-! ### 4. Canonical-ideal generator bound and Sally's theorem -/

section GeneratorBoundAndSally

private lemma length_quotient_ideal_smul_eq_self
    {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) {z : R} (hz : z ≠ 0) :
    Module.length R
        (↥(Ideal.span {z}) ⧸ Submodule.comap (Ideal.span {z}).subtype (Ideal.span {z} * I)) =
      Module.length R (R ⧸ I) := by
  let f : R →ₗ[R] ↥(Ideal.span {z}) :=
    { toFun := fun r ↦ ⟨z * r, Ideal.mem_span_singleton.mpr ⟨r, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c r ↦ Subtype.ext (by change z * (c * r) = c * (z * r); ring) }
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h ↦ mul_left_cancel₀ hz (congrArg Subtype.val h),
     fun y ↦ let ⟨r, hr⟩ := Ideal.mem_span_singleton.mp y.property; ⟨r, Subtype.ext hr.symm⟩⟩
  refine (Submodule.Quotient.equiv I (Submodule.comap (Ideal.span {z}).subtype (Ideal.span {z} * I))
    (LinearEquiv.ofBijective f hf_bij) ?_).length_eq.symm
  ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨fun ⟨r, hrI, hry⟩ ↦ ?_, fun hyzI ↦ ?_⟩
  · have hy_eq : z * r = y := congrArg Subtype.val hry
    rw [← hy_eq]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) hrI
  · obtain ⟨r, hrI, hry⟩ := Ideal.mem_span_singleton_mul.mp hyzI
    exact ⟨r, hrI, Subtype.ext hry⟩

private lemma length_quotient_sup_maximalIdeal_smul
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {ω : Ideal R} {z : R} (hzω : z ∈ ω) (hz_not : z ∉ IsLocalRing.maximalIdeal R * ω) :
    Module.length R
        (↥ω ⧸ Submodule.comap ω.subtype (Ideal.span {z} ⊔ IsLocalRing.maximalIdeal R * ω)) + 1 =
      (ω.spanFinrank : ℕ∞) := by
  let m := IsLocalRing.maximalIdeal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let mω : Submodule R ↥ω := Submodule.comap ω.subtype (m * ω)
  have hmω_eq : mω = m • (⊤ : Submodule R ↥ω) := by
    refine le_antisymm ?_ (Submodule.smul_le.mpr fun _ ha y _ ↦ Ideal.mul_mem_mul ha y.property)
    rintro ⟨x, hx⟩ hxm
    have hmap : (m • (⊤ : Submodule R ↥ω)).map ω.subtype = m * ω := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
    obtain ⟨y, hy, hyx⟩ := hmap.symm ▸ (show x ∈ m * ω from hxm)
    have hyeq : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact hyeq ▸ hy
  let V := ↥ω ⧸ m • (⊤ : Submodule R ↥ω)
  have _ : Module.Finite (R ⧸ m) V :=
    have : Module.Finite R ↥ω := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ω)
    have : Module.Finite R V := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
    Module.Finite.of_restrictScalars_finite R (R ⧸ m) V
  let v : V := Submodule.Quotient.mk ⟨z, hzω⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hmem : (⟨z, hzω⟩ : ↥ω) ∈ m • (⊤ : Submodule R ↥ω) :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [← hmω_eq] at hmem; exact hz_not hmem
  let L : Submodule (R ⧸ m) V := Submodule.span (R ⧸ m) {v}
  have hadd_finrank : Module.finrank (R ⧸ m) (V ⧸ L) + 1 = ω.spanFinrank := by
    rw [IsLocalRing.spanFinrank_eq_finrank_quotient ω (IsNoetherian.noetherian ω),
      ← finrank_span_singleton (K := R ⧸ m) hv_ne]
    exact Submodule.finrank_quotient_add_finrank L
  let P : Submodule R ↥ω := Submodule.comap ω.subtype (Ideal.span {z} ⊔ m * ω)
  have hmkQ_ker : LinearMap.ker ((L.mkQ.restrictScalars R).comp (m • (⊤ : Submodule R ↥ω)).mkQ) =
      P := by
    ext ⟨x, hx⟩
    change Submodule.Quotient.mk (Submodule.Quotient.mk ⟨x, hx⟩ : V) = (0 : V ⧸ L) ↔
      x ∈ Ideal.span {z} ⊔ m * ω
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hsmul : (Ideal.Quotient.mk m r : R ⧸ m) • v = Submodule.Quotient.mk (r • ⟨z, hzω⟩) := by
        change algebraMap R (R ⧸ m) r • v = _; rw [algebraMap_smul, ← Submodule.Quotient.mk_smul]
      rw [hsmul] at hc
      have hdiff : (⟨x, hx⟩ : ↥ω) - r • ⟨z, hzω⟩ ∈ m • (⊤ : Submodule R ↥ω) :=
        (Submodule.Quotient.eq _).mp hc.symm
      rw [← hmω_eq] at hdiff; rw [show x = r * z + (x - r * z) by ring]
      exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩) hdiff
    · intro hxP
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hxP
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨Ideal.Quotient.mk m r, ?_⟩
      change algebraMap R (R ⧸ m) r • v = _
      rw [algebraMap_smul, ← Submodule.Quotient.mk_smul]
      apply (Submodule.Quotient.eq _).mpr; rw [← hmω_eq]
      change r * z - (r * z + b) ∈ m * ω; simpa using (m * ω).neg_mem hb
  let eQ : (↥ω ⧸ P) ≃ₗ[R] (V ⧸ L) := (Submodule.quotEquivOfEq P _ hmkQ_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ ((Submodule.mkQ_surjective L).comp
      (Submodule.mkQ_surjective _)))
  have : RingHomSurjective (Ideal.Quotient.mk m) := ⟨Ideal.Quotient.mk_surjective⟩
  let idS : (V ⧸ L) →ₛₗ[Ideal.Quotient.mk m] (V ⧸ L) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul (R ⧸ m) r x).symm }
  rw [eQ.length_eq, LinearMap.length_eq_of_bijective idS Function.bijective_id,
    Module.length_eq_finrank (R ⧸ m) (V ⧸ L)]
  exact_mod_cast hadd_finrank

namespace IsLocalRing.IsAnalyticallyReduced

private lemma conductor_mul_eq_span_mul_conductor_of_mul_integralClosure
    {R : Type*} [CommRing R]
    {ω : Ideal R} {z : R} (hzω : z ∈ ω)
    (hzS : ω.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) z}) :
    TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) * ω =
      Ideal.span {z} * TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R)) := by
  let S := integralClosure R (FractionRing R)
  let 𝔠 : Ideal R := TauCeti.Algebra.conductor R ↥S
  refine le_antisymm ?_ (by
    rw [mul_comm (Ideal.span {z}) 𝔠]
    exact Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem ω).mpr hzω))
  rw [Ideal.mul_le]; intro c hc w hw
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hzS ▸ Ideal.mem_map_of_mem _ hw)
  obtain ⟨a, ha⟩ := (TauCeti.Algebra.mem_conductor_iff.mp hc) s
  have hcw : c * w = z * a := IsFractionRing.injective R (FractionRing R) <|
    congrArg Subtype.val (show algebraMap R ↥S (c * w) = algebraMap R ↥S (z * a) by
      rw [map_mul, map_mul, hs, ha]; ring)
  have ha_mem : a ∈ 𝔠 := TauCeti.Algebra.mem_conductor_iff.mpr fun t ↦ by
    obtain ⟨b, hb⟩ := (TauCeti.Algebra.mem_conductor_iff.mp hc) (s * t)
    exact ⟨b, by rw [hb, ha]; ring⟩
  rw [hcw]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) ha_mem

private lemma notMem_maximalIdeal_mul_of_mul_integralClosure
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {ω : Ideal R} (hω : ω ≠ ⊥) {z : R}
    (hzS : ω.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) z}) :
    z ∉ IsLocalRing.maximalIdeal R * ω := by
  let S := integralClosure R (FractionRing R)
  have hinj : Function.Injective (algebraMap R ↥S) :=
    Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R (FractionRing R))
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    subst h0; rw [map_zero, Ideal.span_singleton_zero] at hzS
    obtain ⟨w, hwω, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω
    exact hw0 (hinj ((Ideal.mem_bot.mp (hzS ▸ Ideal.mem_map_of_mem _ hwω)).trans (map_zero _).symm))
  intro hz_mem
  have hz_map : algebraMap R ↥S z ∈
      Ideal.span {algebraMap R ↥S z} * (IsLocalRing.maximalIdeal R).map (algebraMap R ↥S) := by
    rw [mul_comm, ← hzS, ← Ideal.map_mul]; exact Ideal.mem_map_of_mem _ hz_mem
  obtain ⟨u, hu, huz⟩ := Ideal.mem_span_singleton_mul.mp hz_map
  have hu1 : u = 1 :=
    mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hz_ne) (by rw [mul_one]; exact huz)
  have htop : (IsLocalRing.maximalIdeal R).map (algebraMap R ↥S) = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (hu1 ▸ hu)
  obtain ⟨M⟩ := IsLocalRing.nonempty_maximalSpectrum_integralClosure R
  have hunder : M.asIdeal.under R = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal M.asIdeal)
  exact M.isMaximal.ne_top (top_unique (htop ▸ (Ideal.map_le_iff_le_comap.mpr hunder.ge)))

private lemma length_Rbar_eq_length_conductor_add_quot_span
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
      (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)))
    {z : R} (hzω : z ∈ ω) (hz_ne : z ≠ 0)
    (hzS : ω.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) z}) :
    Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) =
      Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))) +
        Module.length R (↥ω ⧸ Submodule.comap ω.subtype (Ideal.span {z})) := by
  let S := integralClosure R (FractionRing R)
  let 𝔠 : Ideal R := TauCeti.Algebra.conductor R ↥S
  have hcω_eq : 𝔠 * ω = Ideal.span {z} * 𝔠 :=
    conductor_mul_eq_span_mul_conductor_of_mul_integralClosure hzω hzS
  have h2 : Ideal.span {z} ≤ ω := (Ideal.span_singleton_le_iff_mem ω).mpr hzω
  have hfil := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
    (M := ↥ω) (P := Submodule.comap ω.subtype (Ideal.span {z} * 𝔠))
    (N := Submodule.comap ω.subtype (Ideal.span {z}))
    (Submodule.comap_mono Ideal.mul_le_left)
  let eZ : ↥(Submodule.comap ω.subtype (Ideal.span {z})) ≃ₗ[R] ↥(Ideal.span {z}) :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun x ↦ ⟨⟨x.val, h2 x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have eQ := Submodule.Quotient.equiv
    ((Submodule.comap ω.subtype (Ideal.span {z} * 𝔠)).comap
      (Submodule.comap ω.subtype (Ideal.span {z})).subtype)
    (Submodule.comap (Ideal.span {z}).subtype (Ideal.span {z} * 𝔠)) eZ (by
      ext ⟨x, hx⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eZ,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ by
          have hv : a.val.val = x := congrArg Subtype.val hax; rwa [← hv],
        fun hxA ↦ ⟨⟨⟨x, h2 hx⟩, hx⟩, hxA, rfl⟩⟩)
  rw [← FractionalIdeal.IsCanonical.length_quotient_conductor_mul_eq hred hdim hω,
    (Submodule.quotEquivOfEq (Submodule.comap ω.subtype (𝔠 * ω))
      (Submodule.comap ω.subtype (Ideal.span {z} * 𝔠)) (congrArg _ hcω_eq)).length_eq,
    hfil, eQ.length_eq, length_quotient_ideal_smul_eq_self 𝔠 hz_ne]

/-- **Swanson–Huneke canonical generator bound (principal reduction form)**: over a one-dimensional
Noetherian analytically reduced local domain `R`, if `ω : Ideal R` is a canonical ideal and `z ∈ ω`
generates `ω * Rbar` over `Rbar = integralClosure R (FractionRing R)`, then
`ℓ(R / 𝔠) + μ(ω) ≤ ℓ(Rbar / R) + 1`. -/
theorem length_conductor_add_spanFinrank_le_of_mul_integralClosure
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
      (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)))
    {z : R} (hzω : z ∈ ω)
    (hzS : ω.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) z}) :
    Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))) +
        (ω.spanFinrank : ℕ∞) ≤
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) + 1 := by
  have hω_ne : ω ≠ ⊥ := fun hbot ↦ by
    have hreg := hω.isRegular; rw [hbot, FractionalIdeal.coeIdeal_bot] at hreg
    exact PaperLib.FractionalIdeal.not_isRegular_zero hreg
  have hz_not : z ∉ maximalIdeal R * ω :=
    notMem_maximalIdeal_mul_of_mul_integralClosure hω_ne hzS
  have hz_ne : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ zero_mem _)
  have hlen_Rbar := length_Rbar_eq_length_conductor_add_quot_span hred hdim hω hzω hz_ne hzS
  have hle_quot :
      Module.length R (↥ω ⧸ Submodule.comap ω.subtype (Ideal.span {z} ⊔ maximalIdeal R * ω)) ≤
        Module.length R (↥ω ⧸ Submodule.comap ω.subtype (Ideal.span {z})) :=
    TauCeti.length_quotient_anti (Submodule.comap_mono le_sup_left)
  rw [← length_quotient_sup_maximalIdeal_smul hzω hz_not, hlen_Rbar, add_assoc]
  exact add_le_add_right (add_le_add_left hle_quot 1) _

/-- **Barucci–Fröberg equality characterization**: under the hypotheses of
`length_conductor_add_spanFinrank_le_of_mul_integralClosure`, equality
`ℓ(R / 𝔠) + μ(ω) = ℓ(Rbar / R) + 1` holds if and only if `𝔪 * ω ≤ Ideal.span {z}`. -/
theorem length_conductor_add_spanFinrank_eq_iff
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
      (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)))
    {z : R} (hzω : z ∈ ω)
    (hzS : ω.map (algebraMap R ↥(integralClosure R (FractionRing R))) =
      Ideal.span {algebraMap R ↥(integralClosure R (FractionRing R)) z}) :
    Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))) +
        (ω.spanFinrank : ℕ∞) =
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) + 1 ↔
      maximalIdeal R * ω ≤ Ideal.span {z} := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let 𝔠 : Ideal R := TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))
  have hω_ne : ω ≠ ⊥ := fun hbot ↦ by
    have hreg := hω.isRegular; rw [hbot, FractionalIdeal.coeIdeal_bot] at hreg
    exact PaperLib.FractionalIdeal.not_isRegular_zero hreg
  have hz_not : z ∉ maximalIdeal R * ω :=
    notMem_maximalIdeal_mul_of_mul_integralClosure hω_ne hzS
  have hz_ne : z ≠ 0 := fun h0 ↦ hz_not (h0 ▸ zero_mem _)
  have hlen_Rbar := length_Rbar_eq_length_conductor_add_quot_span hred hdim hω hzω hz_ne hzS
  have hμ := length_quotient_sup_maximalIdeal_smul hzω hz_not
  have h𝔠_fin : Module.length R (R ⧸ 𝔠) ≠ ⊤ := by
    obtain ⟨r, hr0, hr𝔠⟩ :=
      (PaperLib.FractionalIdeal.isRegular_coeIdeal_iff 𝔠).mp
        (isRegular_conductor_integralClosure hred)
    exact Module.length_ne_top_iff.mpr
      (TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem 𝔠 hr𝔠 hr0)
  let Pz : Submodule R ↥ω := Submodule.comap ω.subtype (Ideal.span {z})
  let Qz : Submodule R ↥ω := Submodule.comap ω.subtype (Ideal.span {z} ⊔ maximalIdeal R * ω)
  have hzω_fin : Module.length R (↥ω ⧸ Pz) ≠ ⊤ := by
    have : Module.Finite R ↥ω := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ω)
    exact Module.length_ne_top_iff.mpr <|
      TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := z) (by
        rw [Module.mem_annihilator]; intro q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Pz q
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.mpr ⟨y.val, rfl⟩)
        (mem_nonZeroDivisors_of_ne_zero hz_ne)
  constructor
  · intro heq
    rw [hlen_Rbar, ← hμ, add_assoc] at heq
    have hlen_eq : Module.length R (↥ω ⧸ Qz) = Module.length R (↥ω ⧸ Pz) :=
      WithTop.add_right_cancel ENat.one_ne_top (WithTop.add_left_cancel h𝔠_fin heq)
    have hfil := TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
      (M := ↥ω) (P := Pz) (N := Qz) (Submodule.comap_mono le_sup_left)
    rw [← hlen_eq] at hfil
    have h0 : Module.length R (↥Qz ⧸ Pz.comap Qz.subtype) = 0 :=
      WithTop.add_right_cancel (hlen_eq.symm ▸ hzω_fin) (hfil.symm.trans (zero_add _).symm)
    have hsub : Subsingleton (↥Qz ⧸ Pz.comap Qz.subtype) := Module.length_eq_zero_iff.mp h0
    intro x hx
    have hxω : x ∈ ω := Ideal.mul_le_right hx
    have hxsup : (⟨x, hxω⟩ : ↥ω) ∈ Qz := Ideal.mem_sup_right hx
    have hmk0 : (Submodule.Quotient.mk (⟨⟨x, hxω⟩, hxsup⟩ : ↥Qz) :
        ↥Qz ⧸ Pz.comap Qz.subtype) = 0 := Subsingleton.elim _ 0
    exact (Submodule.Quotient.mk_eq_zero (Pz.comap Qz.subtype)).mp hmk0
  · intro hle
    rw [hlen_Rbar, ← hμ, sup_eq_left.mpr hle, add_assoc]

private lemma exists_span_singleton_isReduction_of_isMaximalPrimary
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Infinite (ResidueField R)]
    (hdim : ringKrullDim R = 1) {I : Ideal R} (hI : IsMaximalPrimary I) :
    ∃ x ∈ I, ∃ n : ℕ, I ^ (n + 1) = Ideal.span {x} * I ^ n := by
  obtain ⟨rs, hrs_len, hrs_sop⟩ :=
    exists_isListSystemOfParameters_of_ringKrullDim_eq (R := R) hdim
  obtain ⟨y, rfl⟩ : ∃ y : R, rs = [y] := by
    rcases rs with _ | ⟨y, _ | _⟩ <;> simp at hrs_len; exact ⟨y, rfl⟩
  have hy_prim : IsMaximalPrimary (Ideal.span {y}) := by
    have hset : Set.range ([y] : List R).get = {y} := by
      ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [isMaximalPrimary_iff, ← hset]; exact hrs_sop.1.2.1
  have hy_fin : Module.length R (R ⧸ Ideal.span {y}) ≠ ⊤ :=
    length_quotient_ne_top_of_isMaximalPrimary hy_prim
  let k := (Module.length R (R ⧸ Ideal.span {y})).toNat
  have hspan : (I ^ (k + 1)).spanFinrank < Nat.choose ((k + 1) + 1) 1 := by
    have hle := spanFinrank_le_length_quotient_span_singleton (hI.pow (Nat.succ_ne_zero k)) hy_prim
    rw [← ENat.natCast_toNat hy_fin] at hle
    have hnat : (I ^ (k + 1)).spanFinrank ≤ k := ENat.natCast_le_natCast.mp hle
    rw [Nat.choose_one_right]; omega
  obtain ⟨a, ha_mem, ha_prod⟩ := eakin_sathaye I 1 (Nat.le_add_left 1 k) hspan
  have hrange : Set.range a = {a 0} := by
    ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h ↦ ⟨0, h.symm⟩⟩
  refine ⟨a 0, ha_mem 0, k, ?_⟩
  rw [hrange, Nat.add_sub_cancel] at ha_prod; exact ha_prod.symm

/-- **Swanson–Huneke canonical generator bound**: over a one-dimensional Noetherian analytically
reduced local domain `R` with infinite residue field, every canonical ideal `ω : Ideal R` satisfies
`Module.length R (R ⧸ 𝔠) + ω.spanFinrank ≤ Module.length R (Rbar ⧸ 1) + 1`. -/
theorem spanFinrank_canonical_add_length_conductor_le
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [Infinite (ResidueField R)] (hred : IsAnalyticallyReduced R) (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
      (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R))) :
    Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))) +
        (ω.spanFinrank : ℕ∞) ≤
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) + 1 := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let S := integralClosure R (FractionRing R)
  have hω_ne : ω ≠ ⊥ := fun hbot ↦ by
    have hreg := hω.isRegular; rw [hbot, FractionalIdeal.coeIdeal_bot] at hreg
    exact PaperLib.FractionalIdeal.not_isRegular_zero hreg
  by_cases htop : ω = ⊤
  · subst htop
    have h1 : (⊤ : Ideal R).spanFinrank = 1 := by
      have hle : (⊤ : Ideal R).spanFinrank ≤ 1 := by
        rw [← Ideal.span_singleton_one]
        exact (Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
          (Set.finite_singleton (1 : R))).trans (by simp)
      refine le_antisymm hle (by_contra fun hlt ↦ ?_)
      push Not at hlt
      obtain ⟨s, hscard, hsspan⟩ :=
        (IsNoetherian.noetherian (⊤ : Ideal R)).exists_span_finset_card_eq_spanFinrank
      rw [Nat.lt_one_iff.mp hlt, Finset.card_eq_zero] at hscard
      rw [hscard, Finset.coe_empty, Submodule.span_empty] at hsspan
      exact one_ne_zero (Ideal.mem_bot.mp (hsspan ▸ Submodule.mem_top))
    have hlen_eq : Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥S) =
        Module.length R (↥S ⧸ (1 : Submodule R ↥S)) := by
      rw [← FractionalIdeal.IsCanonical.length_quotient_conductor_mul_eq hred hdim hω]
      let eT : R ≃ₗ[R] ↥(⊤ : Ideal R) := (Submodule.topEquiv (R := R) (M := R)).symm
      exact (Submodule.Quotient.equiv (TauCeti.Algebra.conductor R ↥S)
        (Submodule.comap (⊤ : Ideal R).subtype (TauCeti.Algebra.conductor R ↥S * ⊤)) eT
        (by ext ⟨x, _⟩; simp [eT, Ideal.mul_top])).length_eq
    rw [h1, Nat.cast_one, hlen_eq]
  · have hprim : IsMaximalPrimary ω := by
      rw [isMaximalPrimary_iff_isArtinianRing_quotient htop]
      obtain ⟨a, haω, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω_ne
      have hfl := TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem ω haω
        (mem_nonZeroDivisors_of_ne_zero ha0)
      exact isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
    obtain ⟨z, hzω, n, hn⟩ := exists_span_singleton_isReduction_of_isMaximalPrimary hdim hprim
    have hzS : ω.map (algebraMap R ↥S) = Ideal.span {algebraMap R ↥S z} := by
      refine le_antisymm ?_
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hzω))
      have hmap_pow : (ω.map (algebraMap R ↥S)) ^ (n + 1) =
          Ideal.span {algebraMap R ↥S z} * (ω.map (algebraMap R ↥S)) ^ n := by
        rw [← Ideal.map_pow, ← Ideal.map_pow, hn, Ideal.map_mul, Ideal.map_span,
          Set.image_singleton]
      have : IsPrincipalIdealRing ↥S := hred.isPrincipalIdealRing_integralClosure
      obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (ω.map (algebraMap R ↥S))
      rw [hg] at hmap_pow ⊢
      have hg_ne : g ≠ 0 := fun hg0 ↦ by
        rw [hg0, Submodule.span_zero_singleton] at hg
        obtain ⟨a, haω, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω_ne
        have hinj : Function.Injective (algebraMap R ↥S) :=
          Function.Injective.of_comp (f := Subtype.val)
            (IsFractionRing.injective R (FractionRing R))
        exact ha0 (hinj ((Ideal.mem_bot.mp (hg ▸ Ideal.mem_map_of_mem _ haω)).trans
          (map_zero _).symm))
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
        Ideal.span_singleton_mul_span_singleton] at hmap_pow
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
        (hmap_pow ▸ Ideal.mem_span_singleton_self (g ^ (n + 1)))
      have hgt : g = algebraMap R ↥S z * t := mul_right_cancel₀ (pow_ne_zero n hg_ne) <| by
        calc g * g ^ n = g ^ (n + 1) := by rw [pow_succ']
          _ = algebraMap R ↥S z * g ^ n * t := ht
          _ = algebraMap R ↥S z * t * g ^ n := by ring
      exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨t, hgt⟩)
    exact hred.length_conductor_add_spanFinrank_le_of_mul_integralClosure hdim hω hzω hzS

end IsLocalRing.IsAnalyticallyReduced

/-- **Sally's theorem**: over a one-dimensional Noetherian local domain `R` that is not a regular
local ring, no canonical fractional ideal is isomorphic as an `R`-module to `maximalIdeal R`. -/
theorem IsLocalRing.not_nonempty_linearEquiv_canonical_maximalIdeal_of_not_isRegularLocalRing
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    (hdim : ringKrullDim R = 1) (hnotreg : ¬ IsRegularLocalRing R)
    {ω : FractionalIdeal R⁰ (FractionRing R)} (hω : PaperLib.FractionalIdeal.IsCanonical ω) :
    ¬ Nonempty (↥(ω : Submodule R (FractionRing R)) ≃ₗ[R] ↥(maximalIdeal R)) := by
  rintro ⟨e⟩
  let Q := FractionRing R
  let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
  have hCM : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  have hm_ne : maximalIdeal R ≠ ⊥ := fun hbot ↦ by
    let _ : Field R := (isField_iff_maximalIdeal_eq.mpr hbot).toField
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField (Field.toIsField R)).symm.trans hdim)
  have hm_reg : PaperLib.FractionalIdeal.IsRegular mF :=
    PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay hdim
  let em : ↥(maximalIdeal R) ≃ₗ[R] ↥(mF : Submodule R Q) :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R Q) (IsFractionRing.injective R Q)
      (maximalIdeal R)).trans (LinearEquiv.ofEq _ _ (by
        ext x; simp only [Submodule.mem_map, Algebra.linearMap_apply,
          FractionalIdeal.mem_coeToSubmodule, mF, FractionalIdeal.mem_coeIdeal]))
  let φ : ↥(ω : Submodule R Q) ≃ₗ[R] ↥(mF : Submodule R Q) := e.trans em
  let uElem :=
    (PaperLib.FractionalIdeal.colonLinearEquivHom mF ω hω.isRegular).symm φ.toLinearMap
  let vElem := (PaperLib.FractionalIdeal.colonLinearEquivHom ω mF hm_reg).symm φ.symm.toLinearMap
  have huv : (uElem : Q) * (vElem : Q) = 1 := by
    obtain ⟨w, hw, hw_unit⟩ := PaperLib.FractionalIdeal.isRegular_iff_exists_isUnit.mp hm_reg
    apply hw_unit.mul_right_cancel
    rw [one_mul, mul_assoc,
      show (vElem : Q) * w = (φ.symm ⟨w, hw⟩ : Q) from
        PaperLib.FractionalIdeal.colonLinearEquivHom_symm_mul ω mF hm_reg φ.symm.toLinearMap
          ⟨w, hw⟩,
      show (uElem : Q) * (φ.symm ⟨w, hw⟩ : Q) = (φ (φ.symm ⟨w, hw⟩) : Q) from
        PaperLib.FractionalIdeal.colonLinearEquivHom_symm_mul mF ω hω.isRegular φ.toLinearMap _,
      φ.apply_symm_apply]
  let u : Qˣ := Units.mkOfMulEqOne (uElem : Q) (vElem : Q) huv
  have hmF_eq : mF = FractionalIdeal.spanSingleton R⁰ (u : Q) * ω := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmul : (u : Q) * (φ.symm ⟨x, hx⟩ : Q) = x := by
        have h1 : (uElem : Q) * (φ.symm ⟨x, hx⟩ : Q) = (φ (φ.symm ⟨x, hx⟩) : Q) :=
          PaperLib.FractionalIdeal.colonLinearEquivHom_symm_mul mF ω hω.isRegular φ.toLinearMap _
        simpa only [u, Units.val_mkOfMulEqOne, φ.apply_symm_apply] using h1
      rw [← hmul]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ (u : Q))
        (φ.symm ⟨x, hx⟩).property
    · have hx' : x ∈ (FractionalIdeal.spanSingleton R⁰ (u : Q) : Submodule R Q) *
          (ω : Submodule R Q) := by rwa [← FractionalIdeal.coeToSubmodule_mul]
      rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
        Submodule.mem_smul_pointwise_iff_exists] at hx'
      obtain ⟨y, hy, rfl⟩ := hx'; exact uElem.property y hy
  have hmF_can : PaperLib.FractionalIdeal.IsCanonical mF := hmF_eq ▸ hω.spanSingleton_mul u
  have hone_colon_m : PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hm_reg = 1 := by
    refine le_antisymm (fun q hq ↦ by_contra fun hq1 ↦ ?_) (by
      simpa only [PaperLib.FractionalIdeal.colon_one] using
        PaperLib.FractionalIdeal.colon_antitone_right (1 : FractionalIdeal R⁰ Q) hm_reg
          PaperLib.FractionalIdeal.isRegular_one FractionalIdeal.coeIdeal_le_one)
    have hq_not_mm : q ∉ PaperLib.FractionalIdeal.colon mF mF hm_reg := by
      rwa [hmF_can.colon_self]
    rw [PaperLib.FractionalIdeal.mem_colon_iff] at hq_not_mm; push Not at hq_not_mm
    obtain ⟨y, hy, hqy_not⟩ := hq_not_mm
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (hq y hy)
    have ha_unit : IsUnit a := by_contra fun hnu ↦
      hqy_not (ha ▸ FractionalIdeal.mem_coeIdeal_of_mem R⁰ ((mem_maximalIdeal a).mpr hnu))
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at ha
      exact ha_unit.ne_zero (IsFractionRing.injective R Q (ha.trans (map_zero _).symm))
    have hspan : maximalIdeal R = Ideal.span {m₀} := by
      refine le_antisymm (fun r hr ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hm₀)
      obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff R⁰).mp
        (hq (algebraMap R Q r) (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hr))
      obtain ⟨ua, rfl⟩ := ha_unit
      refine Ideal.mem_span_singleton.mpr ⟨(↑ua⁻¹ : R) * b, IsFractionRing.injective R Q <|
        mul_left_cancel₀ hq_ne ?_⟩
      calc q * algebraMap R Q r = algebraMap R Q b := hb.symm
        _ = (algebraMap R Q (ua : R) * algebraMap R Q (↑ua⁻¹ : R)) * algebraMap R Q b := by
            rw [← map_mul, Units.mul_inv, map_one, one_mul]
        _ = (q * algebraMap R Q m₀) * (algebraMap R Q (↑ua⁻¹ : R) * algebraMap R Q b) := by
            rw [ha, hm₀_eq]; ring
        _ = q * algebraMap R Q (m₀ * ((↑ua⁻¹ : R) * b)) := by rw [map_mul, map_mul]; ring
    exact hnotreg <| IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R <| by
      rw [hdim, hspan]
      exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
        (Set.finite_singleton m₀)).trans (by simp)
  obtain ⟨x, hx_max, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
  let A := R ⧸ Ideal.span {x}
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr hx_max))
  have : IsLocalRing A :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsArtinianRing A := isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp
    (TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem _ (Ideal.mem_span_singleton_self x)
      (mem_nonZeroDivisors_of_ne_zero hx0))).2
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  have hmax_le_nil : maximalIdeal A ≤ nilradical A := fun a ha ↦ by
    rw [nilradical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P ⟨_, hP⟩; rwa [IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime P)]
  have hpow0 : maximalIdeal A ^ n = ⊥ :=
    le_bot_iff.mp ((Ideal.pow_right_mono hmax_le_nil n).trans (by rw [hn, Ideal.zero_eq_bot]))
  classical
  let k := Nat.find (⟨n, hpow0⟩ : ∃ m, maximalIdeal A ^ m = ⊥)
  have hk0 : maximalIdeal A ^ k = ⊥ := Nat.find_spec (⟨n, hpow0⟩ : ∃ m, maximalIdeal A ^ m = ⊥)
  have hk_pos : 0 < k := by_contra fun h0 ↦ by
    push Not at h0
    rw [Nat.le_zero.mp h0, pow_zero, Ideal.one_eq_top] at hk0; exact top_ne_bot hk0
  have hk_ne : maximalIdeal A ^ (k - 1) ≠ ⊥ :=
    Nat.find_min (⟨n, hpow0⟩ : ∃ m, maximalIdeal A ^ m = ⊥) (by omega)
  obtain ⟨ybar, hybar_mem, hybar_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective ybar
  have hym_le : ∀ r ∈ maximalIdeal R, y * r ∈ Ideal.span {x} := fun r hr ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mp; rw [map_mul]
    have hrA : Ideal.Quotient.mk (Ideal.span {x}) r ∈ maximalIdeal A := by
      rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hr
    have hprod : Ideal.Quotient.mk (Ideal.span {x}) y * Ideal.Quotient.mk (Ideal.span {x}) r ∈
        maximalIdeal A ^ k := by
      rw [← Nat.sub_add_cancel hk_pos, pow_succ]; exact Ideal.mul_mem_mul hybar_mem hrA
    rwa [hk0, Ideal.mem_bot] at hprod
  let ux : Qˣ := (IsLocalization.map_units Q ⟨x, mem_nonZeroDivisors_of_ne_zero hx0⟩).unit
  have hq_mem : algebraMap R Q y * (↑ux⁻¹ : Q) ∈
      PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hm_reg := by
    rw [PaperLib.FractionalIdeal.mem_colon_iff]; intro z hz
    obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hz
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hym_le r hr)
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a, ux.isUnit.mul_left_cancel ?_⟩
    calc (ux : Q) * algebraMap R Q a = algebraMap R Q (x * a) := by rw [map_mul]; rfl
      _ = ((ux : Q) * (↑ux⁻¹ : Q)) * (algebraMap R Q y * algebraMap R Q r) := by
            rw [← ha, map_mul, Units.mul_inv, one_mul]
      _ = (ux : Q) * (algebraMap R Q y * (↑ux⁻¹ : Q) * algebraMap R Q r) := by ring
  rw [hone_colon_m] at hq_mem
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hq_mem
  have hy_eq : y = x * c := IsFractionRing.injective R Q <| by
    rw [map_mul]; change algebraMap R Q y = (ux : Q) * algebraMap R Q c
    rw [hc]; simp [mul_comm (ux : Q)]
  exact hybar_ne (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨c, hy_eq⟩))

end GeneratorBoundAndSally

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

namespace IsLocalRing

section Witnesses

/-- Positive `[Nontrivial]` witness: `PowerSeries ℚ` satisfies `exists_isCanonical_ideal` with
`ω = ⊤`. -/
theorem exists_isCanonical_ideal_powerSeries_rat :
    Nontrivial (PowerSeries ℚ) ∧
      ∃ ω : Ideal (PowerSeries ℚ),
        PaperLib.FractionalIdeal.IsCanonical
          (ω : FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) := by
  have h := isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat
  exact ⟨h.1, h.2.1.exists_isCanonical_ideal h.2.2⟩

/-- Positive `[Nontrivial]` witness: over `PowerSeries ℚ` with canonical ideal `ω = ⊤`, both
sides of `FractionalIdeal.IsCanonical.length_quotient_conductor_mul_eq` agree. -/
theorem length_quotient_conductor_mul_powerSeries_rat :
    Module.length (PowerSeries ℚ)
        (↥(⊤ : Ideal (PowerSeries ℚ)) ⧸
          Submodule.comap (⊤ : Ideal (PowerSeries ℚ)).subtype
            (TauCeti.Algebra.conductor (PowerSeries ℚ)
              ↥(integralClosure (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))) *
              (⊤ : Ideal (PowerSeries ℚ)))) =
      Module.length (PowerSeries ℚ)
        (↥(integralClosure (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))) ⧸
          (1 : Submodule (PowerSeries ℚ)
            ↥(integralClosure (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))))) := by
  have h := isAnalyticallyReduced_and_ringKrullDim_powerSeries_rat
  have hcan : PaperLib.FractionalIdeal.IsCanonical
      ((⊤ : Ideal (PowerSeries ℚ)) :
        FractionalIdeal (PowerSeries ℚ)⁰ (FractionRing (PowerSeries ℚ))) := by
    rw [FractionalIdeal.coeIdeal_top]
    exact PaperLib.FractionalIdeal.isCanonical_one_powerSeries_rat
  exact FractionalIdeal.IsCanonical.length_quotient_conductor_mul_eq h.2.1 h.2.2 hcan

end Witnesses

end IsLocalRing
