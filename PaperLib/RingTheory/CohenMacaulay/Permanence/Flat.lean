module

public import PaperLib.RingTheory.CohenMacaulay.Permanence.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Module
import TauCeti.RingTheory.RegularLocalRing.Descent

/-!
# Flat Base Change and Faithfully Flat Descent for Cohen–Macaulay Modules

Establishes module-level flat local depth and support-dimension additivity, local flat
Cohen–Macaulay equivalences, global flat ascent of Serre's condition `(S_n)` and global
Cohen–Macaulayness along flat algebras with `(S_n)` / Cohen–Macaulay fibres, and faithfully flat
descent of `(S_n)`, `(R_n)`, globally Cohen–Macaulay modules, and Cohen–Macaulay rings.

## Main declarations

* `IsLocalRing.depth_baseChange_eq_add_of_flat`,
  `Module.supportDim_tensorProduct_eq_add_of_flat`,
  `Module.isCohenMacaulay_tensorProduct_iff_isCohenMacaulay_of_flat`,
  `Module.isCohenMacaulay_tensorProduct_iff_of_flat`.
* `Module.SatisfiesSerreS.tensorProduct_of_flat`,
  `Module.IsGloballyCohenMacaulay.tensorProduct_of_flat`.
* `Module.SatisfiesSerreS.of_faithfullyFlat`, `Module.SatisfiesSerreS.self_of_faithfullyFlat`,
  `Ring.SatisfiesSerreR.of_faithfullyFlat`, `Module.IsGloballyCohenMacaulay.of_faithfullyFlat`,
  `TauCeti.Ring.IsCohenMacaulay.of_faithfullyFlat`.
-/

public section
universe u v w
open IsLocalRing TensorProduct Algebra.TensorProduct Pointwise

private noncomputable def localizedModuleCongr {R : Type u} [CommRing R] (S : Submonoid R)
    {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : LocalizedModule S M ≃ₗ[Localization S] LocalizedModule S N :=
  LinearEquiv.ofLinearMap (LocalizedModule.map S e.toLinearMap)
    (LocalizedModule.map S e.symm.toLinearMap)
    (by rw [← LocalizedModule.map_comp, e.comp_symm, LocalizedModule.map_id])
    (by rw [← LocalizedModule.map_comp, e.symm_comp, LocalizedModule.map_id])

/-! ### 1. Module-level flat base change and faithfully flat descent -/

namespace IsLocalRing
/-- Universe-polymorphic flat local depth formula for scalar extension `S ⊗[R] M`. -/
theorem depth_baseChange_eq_add_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S] [Small.{w} R]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    depth (ModuleCat.of S (S ⊗[R] M)) = depth (ModuleCat.of R M) +
      depth (ModuleCat.of S (S ⧸ (maximalIdeal R).map (algebraMap R S))) := by
  let N := ULift.{w} S; let M' := ULift.{v} M
  let eS : N ≃ₗ[S] S := ULift.moduleEquiv; let eM : M' ≃ₗ[R] M := ULift.moduleEquiv
  have : Module.Flat R N := .of_linearEquiv (ULift.moduleEquiv : N ≃ₗ[R] S)
  have : Module.Finite S N := .equiv eS.symm; have : Module.Finite R M' := .equiv eM.symm
  have : Small.{max v w} R :=
    let ⟨α, ⟨e⟩⟩ := Small.equiv_small (α := R); ⟨ULift.{v} α, ⟨e.trans Equiv.ulift.symm⟩⟩
  have h := IsLocalRing.depth_tensorProduct_eq_add_of_flat (R := R) (S := S) (N := N) (M := M')
  set J := (maximalIdeal R).map (algebraMap R S)
  let eQuot : (N ⧸ (J • ⊤ : Submodule S N)) ≃ₗ[S] (S ⧸ J) := Submodule.Quotient.equiv _ _ eS
    (by rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_eq_mul,
      Ideal.mul_top])
  rwa [depth_eq_of_linearEquiv (AlgebraTensorModule.congr eS eM), depth_eq_of_linearEquiv eM,
    depth_eq_of_linearEquiv eQuot] at h
end IsLocalRing

namespace Module
section LocalFlatBaseChange
/-- Support dimension additivity along a flat local homomorphism of Noetherian local rings. -/
theorem supportDim_tensorProduct_eq_add_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    supportDim S (S ⊗[R] M) =
      supportDim R M + ringKrullDim (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  have : Nontrivial (S ⊗[R] M) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right R S).mpr ‹_›
  set I := annihilator R M; set IS := I.map (algebraMap R S)
  have : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (annihilator_eq_top_iff.not.mpr (not_subsingleton M))
  have : Nontrivial (S ⧸ IS) := Ideal.Quotient.nontrivial_iff.mpr <| by
    rw [show IS = annihilator S (S ⊗[R] M) from TauCeti.annihilator_flat_baseChange.symm]
    exact annihilator_eq_top_iff.not.mpr (not_subsingleton _)
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (S ⧸ IS) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (R ⧸ I) :=
    isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (S ⧸ IS) :=
    isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap (R ⧸ I) (S ⧸ IS)) := ⟨fun x hx ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient] at hx
    have hrS : algebraMap R S r ∉ maximalIdeal S := fun hm ↦
      (mem_maximalIdeal _).mp (map_maximalIdeal_of_surjective (Ideal.Quotient.mk IS)
        Ideal.Quotient.mk_surjective ▸ Ideal.mem_map_of_mem _ hm) hx
    exact (notMem_maximalIdeal.mp fun hm ↦ hrS (map_nonunit (algebraMap R S) r hm)).map _⟩
  have : Module.Flat (R ⧸ I) (S ⧸ IS) :=
    .of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toLinearEquiv
  rw [supportDim_eq_ringKrullDim_quotient_annihilator, TauCeti.annihilator_flat_baseChange,
    TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal (R ⧸ I),
    TauCeti.ringKrullDim_quotient_map_maximalIdeal_quotient,
    ← supportDim_eq_ringKrullDim_quotient_annihilator]

/-- Module-level flat local Cohen–Macaulay equivalence (with closed fibre as `S`-module). -/
theorem isCohenMacaulay_tensorProduct_iff_isCohenMacaulay_of_flat {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] [Small.{w} R]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    IsCohenMacaulay S (S ⊗[R] M) ↔
      IsCohenMacaulay R M ∧ IsCohenMacaulay S (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  have : Nontrivial (S ⊗[R] M) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right R S).mpr ‹_›
  set I := (maximalIdeal R).map (algebraMap R S)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have hnat {d : ℕ∞} {n : ℕ} (h : (d : WithBot ℕ∞) ≤ n) : ∃ c : ℕ, c ≤ n ∧ d = c :=
    let ⟨c, hc, hcn⟩ := ENat.le_natCast_iff.mp (WithBot.coe_le_coe.mp h); ⟨c, hcn, hc⟩
  obtain ⟨a, ha⟩ := exists_supportDim_eq_natCast (R := R) (M := M)
  obtain ⟨b, hb⟩ := exists_supportDim_eq_natCast (R := S) (M := S ⧸ I)
  obtain ⟨c, hca, hc⟩ := hnat (ha ▸ depth_le_supportDim (R := R) (M := M))
  obtain ⟨d, hdb, hd⟩ := hnat (hb ▸ depth_le_supportDim (R := S) (M := S ⧸ I))
  rw [isCohenMacaulay_iff_depth_eq, isCohenMacaulay_iff_depth_eq, isCohenMacaulay_iff_depth_eq,
    supportDim_tensorProduct_eq_add_of_flat, ← supportDim_quotient_eq_ringKrullDim,
    IsLocalRing.depth_baseChange_eq_add_of_flat, ha, hb, hc, hd]; norm_cast; omega

/-- Module-level flat local Cohen–Macaulay equivalence (with closed fibre as ring). -/
theorem isCohenMacaulay_tensorProduct_iff_of_flat {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [IsLocalHom (algebraMap R S)] [Module.Flat R S] [Small.{w} R]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    IsCohenMacaulay S (S ⊗[R] M) ↔ IsCohenMacaulay R M ∧
      TauCeti.Ring.IsCohenMacaulay (S ⧸ (maximalIdeal R).map (algebraMap R S)) := by
  set I := (maximalIdeal R).map (algebraMap R S)
  have : Nontrivial (S ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap R S)).ne
  have : IsLocalRing (S ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (S ⧸ I) :=
    isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
  rw [isCohenMacaulay_tensorProduct_iff_isCohenMacaulay_of_flat,
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
    isCohenMacaulay_iff_isCohenMacaulay_of_surjective (R := S) (T := S ⧸ I)
      Ideal.Quotient.mk_surjective]
end LocalFlatBaseChange

section GlobalFlatAscentAndDescent
private noncomputable def localizedTensorEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] {M : Type w} [AddCommGroup M] [Module R M] (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)] :
    LocalizedModule q.primeCompl (S ⊗[R] M) ≃ₗ[Localization.AtPrime q]
      Localization.AtPrime q ⊗[Localization.AtPrime p] LocalizedModule p.primeCompl M :=
  LocalizedModule.equivTensorProduct q.primeCompl (S ⊗[R] M) ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange R S (Localization.AtPrime q) (Localization.AtPrime q) M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p) (Localization.AtPrime q)
      (Localization.AtPrime q) M).symm ≪≫ₗ
    AlgebraTensorModule.congr (.refl _ _) (LocalizedModule.equivTensorProduct p.primeCompl M).symm

private theorem depth_quotient_eq_zero_of_ringKrullDim_eq_zero {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] (I : Ideal A) (hI : I ≠ ⊤)
    (hdim : ringKrullDim (A ⧸ I) = 0) : depth (ModuleCat.of A (A ⧸ I)) = 0 := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (A ⧸ I) :=
    isNoetherianRing_of_surjective A _ _ Ideal.Quotient.mk_surjective
  rw [depth_eq_depth_of_surjective (R := A) (T := A ⧸ I) Ideal.Quotient.mk_surjective]
  have hdle := depth_le_supportDim (R := A ⧸ I) (M := A ⧸ I)
  rw [supportDim_self_eq_ringKrullDim, hdim] at hdle
  exact nonpos_iff_eq_zero.mp (by exact_mod_cast hdle)

/-- Global flat ascent of Serre's condition `(S_n)` for finitely generated modules. -/
theorem SatisfiesSerreS.tensorProduct_of_flat {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hM : SatisfiesSerreS n R M)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], SatisfiesSerreS n (p.Fiber S) (p.Fiber S)) :
    SatisfiesSerreS n S (S ⊗[R] M) := by
  rw [satisfiesSerreS_iff]; intro q _
  rcases subsingleton_or_nontrivial (LocalizedModule q.primeCompl (S ⊗[R] M)) with _ | _
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  obtain ⟨P, _, _⟩ : ∃ P : Ideal R, P.IsPrime ∧ q.LiesOver P := ⟨q.under R, inferInstance, ⟨rfl⟩⟩
  obtain ⟨Q, _, rfl⟩ :
      ∃ Q : Ideal (P.Fiber S), Q.IsPrime ∧ Q.comap (includeRight : S →ₐ[R] P.Fiber S) = q :=
    ⟨(PrimeSpectrum.primesOverOrderIsoFiber R S P ⟨q, ‹_›, ‹_›⟩).asIdeal,
      ((PrimeSpectrum.primesOverOrderIsoFiber R S P) ⟨q, ‹_›, ‹_›⟩).isPrime, by
        rw [← PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply, OrderIso.symm_apply_apply]⟩
  set r : Ideal S := Q.comap (includeRight : S →ₐ[R] P.Fiber S)
  let A := Localization.AtPrime P; let B := Localization.AtPrime r
  let := Localization.AtPrime.algebraOfLiesOver P r
  have : IsLocalHom (algebraMap A B) := Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp <|
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _
  let eLoc := localizedTensorEquiv (M := M) P r
  have : Nontrivial (B ⊗[A] LocalizedModule P.primeCompl M) := eLoc.symm.toEquiv.nontrivial
  have : Nontrivial (LocalizedModule P.primeCompl M) := not_subsingleton_iff_nontrivial.mp fun _ ↦
    not_subsingleton (B ⊗[A] LocalizedModule P.primeCompl M) inferInstance
  have hI : P.map (algebraMap R B) = (maximalIdeal A).map (algebraMap A B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  set I := (maximalIdeal A).map (algebraMap A B)
  have : Nontrivial (B ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne
  have : IsLocalRing (B ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (B ⧸ I) :=
    isNoetherianRing_of_surjective B _ _ Ideal.Quotient.mk_surjective
  let eFib₀ := (Ideal.quotEquivOfEq hI.symm).trans
    (Ideal.Fiber.localizationAlgEquivQuotient P Q).toRingEquiv.symm
  have hFibQ := (satisfiesSerreS_self_iff.mp (hfib P)) Q
  have hFib_depth := RingEquiv.depth_self_eq (R := B ⧸ I) (S := Localization.AtPrime Q)
    { toEquiv := eFib₀.toEquiv, map_mul' := eFib₀.map_mul, map_add' := eFib₀.map_add }
  rw [← depth_eq_depth_of_surjective (R := B) (T := B ⧸ I) Ideal.Quotient.mk_surjective]
    at hFib_depth
  have hFib_dim := ringKrullDim_eq_of_ringEquiv eFib₀
  rw [supportDim_eq_of_equiv eLoc, depth_eq_of_linearEquiv eLoc,
    supportDim_tensorProduct_eq_add_of_flat,
    IsLocalRing.depth_baseChange_eq_add_of_flat, hFib_dim, hFib_depth]
  obtain ⟨a, ha⟩ := exists_supportDim_eq_natCast (R := A) (M := LocalizedModule P.primeCompl M)
  obtain ⟨b, hb⟩ := exists_supportDim_eq_natCast (R := B ⧸ I) (M := B ⧸ I)
  rw [supportDim_self_eq_ringKrullDim, hFib_dim] at hb
  have hMP := satisfiesSerreS_iff.mp hM P; rw [ha] at hMP ⊢; rw [hb] at hFibQ ⊢
  have hcast (x y : ℕ) : min (x : WithBot ℕ∞) y = ((min x y : ℕ) : WithBot ℕ∞) := by
    rcases le_total x y with hxy | hyx
    · rw [Nat.min_eq_left hxy, min_eq_left (Nat.cast_le.mpr hxy)]
    · rw [Nat.min_eq_right hyx, min_eq_right (Nat.cast_le.mpr hyx)]
  have hmin : min (n : WithBot ℕ∞) ((a : WithBot ℕ∞) + b) ≤
      min (n : WithBot ℕ∞) a + min (n : WithBot ℕ∞) b := by
    rw [← Nat.cast_add, hcast, hcast, hcast, ← Nat.cast_add, Nat.cast_le]; omega
  exact hmin.trans (by rw [WithBot.coe_add]; exact add_le_add hMP hFibQ)

/-- Global flat ascent of Cohen–Macaulay modules along a flat Noetherian algebra with
Cohen–Macaulay prime fibres. -/
theorem IsGloballyCohenMacaulay.tensorProduct_of_flat {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing S] [Module.Flat R S] {M : Type w}
    [AddCommGroup M] [Module R M] (hM : IsGloballyCohenMacaulay R M)
    (hfib : ∀ (p : Ideal R) [p.IsPrime], TauCeti.Ring.IsCohenMacaulay (p.Fiber S)) :
    IsGloballyCohenMacaulay S (S ⊗[R] M) := by
  have := hM.isNoetherianRing; have := hM.finite
  refine isGloballyCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    (hM.satisfiesSerreS n).tensorProduct_of_flat fun p _ ↦ ?_
  have := hfib p; exact TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp ‹_› n

private theorem closedFiber_dim_and_depth_eq_zero_of_mem_minimalPrimes
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))]
    (hqmin : q ∈ (p.map (algebraMap R S)).minimalPrimes) :
    ringKrullDim (Localization.AtPrime q ⧸ (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))) = 0 ∧
    depth (ModuleCat.of (Localization.AtPrime q) (Localization.AtPrime q ⧸
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)))) = 0 := by
  let A := Localization.AtPrime p; let B := Localization.AtPrime q
  have hmax_map : (maximalIdeal A).map (algebraMap A B) =
      (p.map (algebraMap R S)).map (algebraMap S B) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq R S B]
  let Fq := B ⧸ (maximalIdeal A).map (algebraMap A B)
  have : Nontrivial Fq :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top (algebraMap A B)).ne
  have : IsLocalRing Fq := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hkrull0 : Ring.KrullDimLE 0 Fq := Ring.krullDimLE_zero_iff.mpr fun J hJ ↦ by
    let J' := J.comap (Ideal.Quotient.mk _); have hJ'p : J'.IsPrime := hJ.comap _
    have hmap_le : (p.map (algebraMap R S)).map (algebraMap S B) ≤ J' := by
      rw [← hmax_map, ← Ideal.mk_ker (I := (maximalIdeal A).map (algebraMap A B))]
      exact Ideal.ker_le_comap _
    have hunder_q : J'.under S ≤ q :=
      (Ideal.comap_mono (le_maximalIdeal hJ'p.ne_top)).trans_eq
        Localization.AtPrime.under_maximalIdeal
    have hJ'_max : J' = maximalIdeal B := Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
      (le_antisymm hunder_q (hqmin.2 ⟨Ideal.IsPrime.under S J',
        Ideal.map_le_iff_le_comap.mp hmap_le⟩ hunder_q))
    rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J,
      show J.comap _ = J' from rfl, hJ'_max,
      map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact maximalIdeal.isMaximal _
  have hfib_dim : ringKrullDim Fq = 0 :=
    le_antisymm (Ring.krullDimLE_iff.mp hkrull0) ringKrullDim_nonneg_of_nontrivial
  exact ⟨hfib_dim, depth_quotient_eq_zero_of_ringKrullDim_eq_zero _
    (map_maximalIdeal_lt_top (algebraMap A B)).ne hfib_dim⟩

private theorem exists_minimalPrime_liesOver {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] (p : Ideal R) [p.IsPrime] :
    ∃ (q : Ideal S) (_ : q.IsPrime) (_ : q.LiesOver p),
      q ∈ (p.map (algebraMap R S)).minimalPrimes := by
  obtain ⟨q₀, _, _⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) p
  obtain ⟨q, hqmin, hqq₀⟩ := Ideal.exists_minimalPrimes_le
    (Ideal.map_le_iff_le_comap.mpr (Ideal.over_def q₀ p).le)
  exact ⟨q, hqmin.1.1, ⟨(le_antisymm ((Ideal.comap_mono hqq₀).trans_eq (Ideal.over_def q₀ p).symm)
    (Ideal.map_le_iff_le_comap.mp hqmin.1.2)).symm⟩, hqmin⟩

/-- Faithfully flat descent of Serre's condition `(S_n)` for modules. -/
theorem SatisfiesSerreS.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing S] [Module.FaithfullyFlat R S]
    {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ}
    (hSM : SatisfiesSerreS n S (S ⊗[R] M)) : SatisfiesSerreS n R M := by
  have : IsNoetherianRing R := .of_faithfullyFlat S
  rw [satisfiesSerreS_iff]; intro p _
  rcases subsingleton_or_nontrivial (LocalizedModule p.primeCompl M) with _ | _
  · rw [depth_eq_top_of_subsingleton]; exact le_top
  obtain ⟨q, _, _, hqmin⟩ := exists_minimalPrime_liesOver (S := S) p
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  obtain ⟨hfib_dim, hfib_depth⟩ := closedFiber_dim_and_depth_eq_zero_of_mem_minimalPrimes p q hqmin
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    RingHom.flat_algebraMap_iff.mp <|
      RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _
  let eLoc := localizedTensorEquiv (M := M) p q; have hSMq := satisfiesSerreS_iff.mp hSM q
  rwa [supportDim_eq_of_equiv eLoc, depth_eq_of_linearEquiv eLoc,
    supportDim_tensorProduct_eq_add_of_flat, hfib_dim, add_zero,
    IsLocalRing.depth_baseChange_eq_add_of_flat, hfib_depth, add_zero] at hSMq

/-- Faithfully flat descent of Serre's condition `(S_n)` for rings. -/
theorem SatisfiesSerreS.self_of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing S] [Module.FaithfullyFlat R S] {n : ℕ}
    (hS : SatisfiesSerreS n S S) : SatisfiesSerreS n R R := by
  refine (satisfiesSerreS_iff.mpr fun q _ ↦ ?_ : SatisfiesSerreS n S (S ⊗[R] R)).of_faithfullyFlat S
  let eq := localizedModuleCongr q.primeCompl (AlgebraTensorModule.rid R S S)
  rw [supportDim_eq_of_equiv eq, depth_eq_of_linearEquiv eq]; exact satisfiesSerreS_iff.mp hS q
end GlobalFlatAscentAndDescent
end Module

namespace Ring
/-- Faithfully flat descent of Serre's regularity condition `(R_n)`. -/
theorem SatisfiesSerreR.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing S] [Module.FaithfullyFlat R S] {n : ℕ}
    (hS : SatisfiesSerreR n S) : SatisfiesSerreR n R := by
  have : IsNoetherianRing R := .of_faithfullyFlat S
  rw [satisfiesSerreR_iff] at hS ⊢; intro p _ hph
  obtain ⟨q, _, _, hqmin⟩ := Module.exists_minimalPrime_liesOver (S := S) p
  let A := Localization.AtPrime p; let B := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap A B) := Localization.isLocalHom_localRingHom _ _ _ _
  obtain ⟨hfib_dim, -⟩ := Module.closedFiber_dim_and_depth_eq_zero_of_mem_minimalPrimes p q hqmin
  have : Module.Flat A B := RingHom.flat_algebraMap_iff.mp <|
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) _ _ _
  have h1 : (q.height : WithBot ℕ∞) = (p.height : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q B,
      ← IsLocalization.AtPrime.ringKrullDim_eq_height p A,
      TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal A,
      hfib_dim, add_zero]
  have : IsRegularLocalRing B := hS q ((WithBot.coe_inj.mp h1).trans_le hph)
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := B)
end Ring

namespace Module
/-- Faithfully flat descent of global Cohen–Macaulayness for modules. -/
theorem IsGloballyCohenMacaulay.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] {M : Type w} [AddCommGroup M]
    [Module R M] (hSM : IsGloballyCohenMacaulay S (S ⊗[R] M)) : IsGloballyCohenMacaulay R M := by
  have := hSM.isNoetherianRing; have := hSM.finite
  have : IsNoetherianRing R := .of_faithfullyFlat S
  have : Module.Finite R M := .of_finite_tensorProduct_of_faithfullyFlat S
  exact isGloballyCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦
    (hSM.satisfiesSerreS n).of_faithfullyFlat S
end Module

namespace TauCeti.Ring
/-- Faithfully flat descent of Cohen–Macaulay rings. -/
theorem IsCohenMacaulay.of_faithfullyFlat {R : Type u} (S : Type v) [CommRing R] [CommRing S]
    [Algebra R S] [IsCohenMacaulay S] [Module.FaithfullyFlat R S] : IsCohenMacaulay R :=
  Module.isGloballyCohenMacaulay_self_iff.mp <|
    ((AlgebraTensorModule.rid R S S).symm.isGloballyCohenMacaulay_iff.mp
      (Module.isGloballyCohenMacaulay_self_iff.mpr inferInstance)).of_faithfullyFlat S
end TauCeti.Ring
end
