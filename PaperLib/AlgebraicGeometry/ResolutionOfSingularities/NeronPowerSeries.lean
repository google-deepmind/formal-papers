/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.RegularLocalRing.GeometricallyRegular

import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Completion Geometric Regularity, Multivariate Power Series, and Flatness of `p`-Power Subrings

Core characteristic-`p` ingredients for Néron–Popescu general desingularization: geometric
regularity of `𝔪`-adic completions, Cohen structure of multivariate power series
over fields, and flatness of `p`-power subrings in `MvPowerSeries (Fin D) κ`.

## Main declarations

* `Algebra.isLocalRing_tensorProduct_of_isPurelyInseparable`: purely inseparable field base change
  preserves local rings and induces a local homomorphism.
* `Algebra.geometricallyRegular_adicCompletion`: geometric regularity passes to `𝔪`-adic
  completions of Noetherian local algebras over a field.
* `Algebra.mvPowerSeries_equiv_of_isRegularLocalRing`: Cohen structure isomorphism for complete
  regular local rings of Krull dimension `D`.
* `Algebra.flat_of_injective_range_eq_mvPowerSeriesSubring`: flatness of `p`-power subrings in
  `MvPowerSeries (Fin D) κ`.
-/

public section

universe u

open scoped TensorProduct Pointwise

namespace Algebra

/-! ### Section 1: Geometric Regularity of `𝔪`-Adic Completion -/

section CompletionGeometricallyRegular

/-- For a local `k`-algebra `S` and a purely inseparable field extension `L / k`, the tensor
product `S ⊗[k] L` is a local ring and `S → S ⊗[k] L` is a local homomorphism. -/
theorem isLocalRing_tensorProduct_of_isPurelyInseparable {k L S : Type*} [Field k]
    [Field L] [Algebra k L] [IsPurelyInseparable k L] [CommRing S] [IsLocalRing S] [Algebra k S] :
    IsLocalRing (S ⊗[k] L) ∧ IsLocalHom (algebraMap S (S ⊗[k] L)) := by
  have hNontriv_SL : Nontrivial (S ⊗[k] L) :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := S) (B := L)
      (algebraMap k L).injective).nontrivial
  have hLocal : IsLocalHom (algebraMap S (S ⊗[k] L)) := by
    refine ⟨fun s hs ↦ ?_⟩
    by_contra hnot
    have hs_mem : s ∈ IsLocalRing.maximalIdeal S :=
      (IsLocalRing.mem_maximalIdeal s).mpr hnot
    let resAlg : S →ₐ[k] IsLocalRing.ResidueField S :=
      { toRingHom := IsLocalRing.residue S
        commutes' := fun _ ↦ rfl }
    let q : S ⊗[k] L →ₐ[k] IsLocalRing.ResidueField S ⊗[k] L :=
      Algebra.TensorProduct.map resAlg (AlgHom.id k L)
    have hq_unit : IsUnit (q (algebraMap S (S ⊗[k] L) s)) := hs.map q.toRingHom
    have hq_zero : q (algebraMap S (S ⊗[k] L) s) = 0 := by
      change q (s ⊗ₜ[k] (1 : L)) = 0
      rw [Algebra.TensorProduct.map_tmul]
      have : resAlg s = 0 :=
        (IsLocalRing.residue_eq_zero_iff s).mpr hs_mem
      rw [this, TensorProduct.zero_tmul]
    rw [hq_zero] at hq_unit
    have hNontriv_res : Nontrivial (IsLocalRing.ResidueField S ⊗[k] L) :=
      (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k)
        (A := IsLocalRing.ResidueField S) (B := L) (algebraMap k L).injective).nontrivial
    exact not_isUnit_zero hq_unit
  let q := ringExpChar k
  have hq_pos : 0 < q := by
    obtain h1 | h1 := expChar_is_prime_or_one k q
    · exact h1.pos
    · omega
  have hunit_iff (x : S ⊗[k] L) {n : ℕ} {s : S}
      (hx : algebraMap S (S ⊗[k] L) s = x ^ q ^ n) : IsUnit x ↔ IsUnit s := by
    constructor
    · intro hu
      exact hLocal.map_nonunit s (hx.symm ▸ hu.pow (q ^ n))
    · intro hu
      obtain ⟨u, hu'⟩ := (hu.map (algebraMap S (S ⊗[k] L)))
      refine isUnit_iff_exists_inv.mpr ⟨x ^ (q ^ n - 1) * (u⁻¹ : (S ⊗[k] L)ˣ), ?_⟩
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n q hq_pos),
        ← hx, ← hu', Units.mul_inv]
  have hLoc : IsLocalRing (S ⊗[k] L) := by
    refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ ?_
    obtain ⟨n₁, s₁, hs₁⟩ :=
      IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar (R := S) (K := L) q x
    obtain ⟨n₂, s₂, hs₂⟩ :=
      IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar (R := S) (K := L) q y
    have hns₁ : ¬ IsUnit s₁ := fun hu ↦ hx ((hunit_iff x hs₁).mpr hu)
    have hns₂ : ¬ IsUnit s₂ := fun hu ↦ hy ((hunit_iff y hs₂).mpr hu)
    let N := max n₁ n₂
    have hExpSL : ExpChar (S ⊗[k] L) q :=
      expChar_of_injective_ringHom (algebraMap k (S ⊗[k] L)).injective q
    have hxN : algebraMap S (S ⊗[k] L) (s₁ ^ q ^ (N - n₁)) = x ^ q ^ N := by
      rw [map_pow, hs₁, ← pow_mul, ← pow_add, Nat.add_sub_of_le (le_max_left n₁ n₂)]
    have hyN : algebraMap S (S ⊗[k] L) (s₂ ^ q ^ (N - n₂)) = y ^ q ^ N := by
      rw [map_pow, hs₂, ← pow_mul, ← pow_add, Nat.add_sub_of_le (le_max_right n₁ n₂)]
    have hxyN : algebraMap S (S ⊗[k] L) (s₁ ^ q ^ (N - n₁) + s₂ ^ q ^ (N - n₂)) =
        (x + y) ^ q ^ N := by
      rw [map_add, hxN, hyN, add_pow_expChar_pow]
    have hm₁ : s₁ ^ q ^ (N - n₁) ∈ IsLocalRing.maximalIdeal S :=
      Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal s₁).mpr hns₁) _ (Nat.pos_of_ne_zero
        (pow_ne_zero _ hq_pos.ne'))
    have hm₂ : s₂ ^ q ^ (N - n₂) ∈ IsLocalRing.maximalIdeal S :=
      Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal s₂).mpr hns₂) _ (Nat.pos_of_ne_zero
        (pow_ne_zero _ hq_pos.ne'))
    have hmsum : ¬ IsUnit (s₁ ^ q ^ (N - n₁) + s₂ ^ q ^ (N - n₂)) :=
      (IsLocalRing.mem_maximalIdeal _).mp (add_mem hm₁ hm₂)
    exact hmsum ((hunit_iff (x + y) hxyN).mp hxy)
  exact ⟨hLoc, hLocal⟩

/-- **Geometric Regularity of `𝔪`-Adic Completion**: If `R` is a Noetherian local algebra that
is geometrically regular over a field `k`, then its `𝔪`-adic completion `R̂` is geometrically
regular over `k`. -/
theorem geometricallyRegular_adicCompletion {k R : Type u} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    [TauCeti.Excellence.GeometricallyRegular k R] :
    TauCeti.Excellence.GeometricallyRegular k (AdicCompletion (IsLocalRing.maximalIdeal R) R) := by
  let Rhat := AdicCompletion (IsLocalRing.maximalIdeal R) R
  have hNoeth_hat : IsNoetherianRing Rhat := inferInstance
  refine ⟨hNoeth_hat, fun L _ _ _ _ ↦ ?_⟩
  let B := R ⊗[k] L
  let Bhat := Rhat ⊗[k] L
  suffices hReg : IsRegularRing Bhat from
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k Rhat L).toRingEquiv
  have hReg_B : IsRegularRing B :=
    IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k L R).toRingEquiv
  obtain ⟨hLoc_B, hLocHom_RB⟩ :=
    isLocalRing_tensorProduct_of_isPurelyInseparable (k := k) (L := L) (S := R)
  obtain ⟨hLoc_Bhat, hLocHom_RhatBhat⟩ :=
    isLocalRing_tensorProduct_of_isPurelyInseparable (k := k) (L := L) (S := Rhat)
  have hRegLoc_B : IsRegularLocalRing B :=
    @IsRegularLocalRing.of_isRegularRing_of_isLocalRing B _ hLoc_B hReg_B
  have hFin_Bhat : Module.Finite Rhat Bhat := inferInstance
  have hNoeth_Bhat : IsNoetherianRing Bhat :=
    isNoetherian_of_tower Rhat (isNoetherian_of_isNoetherianRing_of_finite Rhat Bhat)
  -- The canonical `k`-algebra map `f : B →ₐ[k] Bhat` is local and flat with `𝔪_B Bhat = 𝔪_{Bhat}`.
  let f : B →ₐ[k] Bhat :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R Rhat) (AlgHom.id k L)
  have hf_tmul (r : R) (l : L) : f (r ⊗ₜ[k] l) = algebraMap R Rhat r ⊗ₜ[k] l := by
    change Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R Rhat) (AlgHom.id k L)
      (r ⊗ₜ[k] l) = _
    rw [Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
  have hf_local : IsLocalHom f.toRingHom := by
    refine ⟨fun x hx ↦ ?_⟩
    let q := ringExpChar k
    have hq_pos : 0 < q := by
      obtain h1 | h1 := expChar_is_prime_or_one k q
      · exact h1.pos
      · omega
    obtain ⟨n, r, hr⟩ :=
      IsPurelyInseparable.exists_pow_pow_mem_range_tensorProduct_of_expChar (R := R) (K := L) q x
    have hf_pow : algebraMap Rhat Bhat (algebraMap R Rhat r) = (f x) ^ q ^ n := by
      rw [← map_pow, ← hr]
      change f (r ⊗ₜ[k] (1 : L)) = algebraMap Rhat Bhat (algebraMap R Rhat r)
      rw [hf_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    have hu_Rhat : IsUnit (algebraMap R Rhat r) :=
      hLocHom_RhatBhat.map_nonunit _ (hf_pow.symm ▸ hx.pow (q ^ n))
    have hu_R : IsUnit r := (inferInstance : IsLocalHom (algebraMap R Rhat)).map_nonunit r hu_Rhat
    have hpow : IsUnit (x ^ q ^ n) := hr ▸ hu_R.map (algebraMap R B)
    obtain ⟨u, hu'⟩ := hpow
    exact isUnit_iff_exists_inv.mpr ⟨x ^ (q ^ n - 1) * (u⁻¹ : Bˣ), by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow n q hq_pos),
        ← hu', Units.mul_inv]⟩
  have hmap_max : (IsLocalRing.maximalIdeal B).map f.toRingHom = IsLocalRing.maximalIdeal Bhat := by
    have hle_f : (IsLocalRing.maximalIdeal B).map f.toRingHom ≤ IsLocalRing.maximalIdeal Bhat :=
      Ideal.map_le_iff_le_comap.mpr fun b hb ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
        (IsLocalRing.mem_maximalIdeal b).mp hb (hf_local.map_nonunit b hu)
    refine le_antisymm hle_f fun z hz ↦ ?_
    -- Every `w : Bhat` differs from some `f b` by an element of `(maximalIdeal R) Bhat`.
    have happrox (w : Bhat) : ∃ b : B, w - f b ∈
        (IsLocalRing.maximalIdeal R).map ((algebraMap Rhat Bhat).comp (algebraMap R Rhat)) := by
      induction w using TensorProduct.inductionOn with
      | tmul rhat l =>
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
          (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R) rhat)
        have hker : rhat - algebraMap R Rhat r ∈
            RingHom.ker (AdicCompletion.evalOneₐ (IsLocalRing.maximalIdeal R)).toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
            AlgHom.commutes, Ideal.Quotient.algebraMap_eq, hr, sub_self]
        have hdiff : rhat - algebraMap R Rhat r ∈
            (IsLocalRing.maximalIdeal R).map (algebraMap R Rhat) := by
          rwa [AdicCompletion.ker_evalOneₐ_eq_map _ (IsNoetherian.noetherian _)] at hker
        refine ⟨r ⊗ₜ[k] l, ?_⟩
        have heq : rhat ⊗ₜ[k] l - f (r ⊗ₜ[k] l) =
            (rhat - algebraMap R Rhat r) ⊗ₜ[k] l := by
          rw [hf_tmul, TensorProduct.sub_tmul]
        rw [heq]
        have hmul : (rhat - algebraMap R Rhat r) ⊗ₜ[k] l =
            algebraMap Rhat Bhat (rhat - algebraMap R Rhat r) * ((1 : Rhat) ⊗ₜ[k] l) := by
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hmul]
        refine Ideal.mul_mem_right _ _ ?_
        rw [← Ideal.map_map]
        exact Ideal.mem_map_of_mem _ hdiff
      | add x y hx hy =>
        obtain ⟨b₁, hb₁⟩ := hx
        obtain ⟨b₂, hb₂⟩ := hy
        refine ⟨b₁ + b₂, ?_⟩
        rw [map_add, show x + y - (f b₁ + f b₂) = (x - f b₁) + (y - f b₂) by ring]
        exact add_mem hb₁ hb₂
    obtain ⟨b, hb⟩ := happrox z
    have hcomp : ((algebraMap Rhat Bhat).comp (algebraMap R Rhat)) =
        f.toRingHom.comp (algebraMap R B) := by
      ext r
      change algebraMap Rhat Bhat (algebraMap R Rhat r) = f (r ⊗ₜ[k] (1 : L))
      rw [hf_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    rw [hcomp, ← Ideal.map_map] at hb
    have hmap_RB : (IsLocalRing.maximalIdeal R).map (algebraMap R B) ≤
        IsLocalRing.maximalIdeal B :=
      Ideal.map_le_iff_le_comap.mpr fun r hr ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
        (IsLocalRing.mem_maximalIdeal r).mp hr (hLocHom_RB.map_nonunit r hu)
    have hmap_f : (IsLocalRing.maximalIdeal B).map f.toRingHom ≤
        IsLocalRing.maximalIdeal Bhat :=
      Ideal.map_le_iff_le_comap.mpr fun b hb ↦ (IsLocalRing.mem_maximalIdeal _).mpr fun hu ↦
        (IsLocalRing.mem_maximalIdeal b).mp hb (hf_local.map_nonunit b hu)
    have hsub_mem : z - f b ∈ (IsLocalRing.maximalIdeal B).map f.toRingHom :=
      Ideal.map_mono hmap_RB hb
    have hfb_max : f b ∈ IsLocalRing.maximalIdeal Bhat := by
      have h2 := sub_mem hz (hmap_f hsub_mem)
      rwa [sub_sub_cancel] at h2
    have hb_max : b ∈ IsLocalRing.maximalIdeal B :=
      (IsLocalRing.mem_maximalIdeal b).mpr fun hu ↦
        (IsLocalRing.mem_maximalIdeal (f b)).mp hfb_max (hu.map f.toRingHom)
    have hfb_mem : f b ∈ (IsLocalRing.maximalIdeal B).map f.toRingHom :=
      Ideal.mem_map_of_mem f.toRingHom hb_max
    have hz_eq : z = f b + (z - f b) := by ring
    rw [hz_eq]
    exact add_mem hfb_mem hsub_mem
  -- Flatness of `B → Bhat` via `Bhat ≃ B ⊗[R] Rhat` and flatness of `R → Rhat`.
  let : Algebra B Bhat := f.toRingHom.toAlgebra
  have hFlat_Rhat : Module.Flat R Rhat := AdicCompletion.flat_of_isNoetherian _
  have hFlat_BBhat : Module.Flat B Bhat := by
    have : IsScalarTower R B Bhat := .of_algebraMap_eq fun r ↦ by
      change algebraMap Rhat Bhat (algebraMap R Rhat r) = f (r ⊗ₜ[k] (1 : L))
      rw [hf_tmul, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
    let eBC : B ⊗[R] Rhat ≃ₐ[B] Bhat := by
      let g : Rhat →ₐ[R] Bhat :=
        { toRingHom := algebraMap Rhat Bhat
          commutes' := fun _ ↦ rfl }
      let fwd : B ⊗[R] Rhat →ₐ[B] Bhat :=
        { toRingHom :=
            (Algebra.TensorProduct.lift (Algebra.ofId B Bhat |>.restrictScalars R) g
              (fun _ _ ↦ Commute.all _ _)).toRingHom
          commutes' := fun b ↦ by
            change (Algebra.TensorProduct.lift (Algebra.ofId B Bhat |>.restrictScalars R) g
              (fun _ _ ↦ Commute.all _ _)) (b ⊗ₜ[R] 1) = algebraMap B Bhat b
            rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
            rfl }
      let bwdLin : Bhat →ₗ[k] B ⊗[R] Rhat :=
        _root_.TensorProduct.lift
          (LinearMap.mk₂ k (fun rhat l ↦ ((1 : R) ⊗ₜ[k] l) ⊗ₜ[R] rhat)
            (fun r₁ r₂ l ↦ by rw [TensorProduct.tmul_add])
            (fun c rhat l ↦ by
              rw [← algebraMap_smul R c rhat, ← TensorProduct.smul_tmul,
                algebraMap_smul, ← TensorProduct.smul_tmul'])
            (fun rhat l₁ l₂ ↦ by rw [TensorProduct.tmul_add, TensorProduct.add_tmul])
            (fun c rhat l ↦ by
              rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']))
      refine AlgEquiv.ofBijective fwd ⟨?_, ?_⟩
      · refine Function.LeftInverse.injective (g := bwdLin) fun z ↦ ?_
        induction z using TensorProduct.inductionOn with
        | tmul b rhat =>
          induction b using TensorProduct.inductionOn with
          | tmul r l =>
            have h1 : fwd ((r ⊗ₜ[k] l) ⊗ₜ[R] rhat) =
                (algebraMap R Rhat r * rhat) ⊗ₜ[k] l := by
              change f (r ⊗ₜ[k] l) * (rhat ⊗ₜ[k] (1 : L)) =
                (algebraMap R Rhat r * rhat) ⊗ₜ[k] l
              rw [hf_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
            rw [h1]
            change ((1 : R) ⊗ₜ[k] l) ⊗ₜ[R] (algebraMap R Rhat r * rhat) =
              (r ⊗ₜ[k] l) ⊗ₜ[R] rhat
            rw [← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
              Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          | add b₁ b₂ hb₁ hb₂ =>
            rw [TensorProduct.add_tmul, map_add, map_add, hb₁, hb₂]
        | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
      · refine Function.RightInverse.surjective (g := bwdLin) fun w ↦ ?_
        induction w using TensorProduct.inductionOn with
        | tmul rhat l =>
          change fwd (((1 : R) ⊗ₜ[k] l) ⊗ₜ[R] rhat) = rhat ⊗ₜ[k] l
          change f ((1 : R) ⊗ₜ[k] l) * (rhat ⊗ₜ[k] (1 : L)) = rhat ⊗ₜ[k] l
          rw [hf_tmul, map_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂]
    exact Module.Flat.of_linearEquiv eBC.symm.toLinearEquiv
  have hRegLoc_Bhat : IsRegularLocalRing Bhat :=
    TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq hmap_max
  exact TauCeti.isRegularRing_of_isRegularLocalRing

end CompletionGeometricallyRegular

/-! ### Section 2: Multivariate Power Series Regularity and Cohen Structure Isomorphism -/

section MvPowerSeriesStructure

/-- `MvPowerSeries (Fin D) κ` over a field `κ` is a regular local ring.
(Superseded by `TauCeti.MvPowerSeries.isRegularLocalRing`, whose `.olean` is absent from the
sparse upstream cache; kept `private` for internal use.) -/
private theorem mvPowerSeries_isRegularLocalRing (κ : Type u) [Field κ] (D : ℕ) :
    IsRegularLocalRing (MvPowerSeries (Fin D) κ) := by
  induction D with
  | zero =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) κ).symm.toRingEquiv
  | succ D ih =>
    have : IsRegularLocalRing (PowerSeries (MvPowerSeries (Fin D) κ)) :=
      TauCeti.PowerSeries.isRegularLocalRing
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.finSuccEquiv κ D).symm.toRingEquiv

/-- **Cohen Structure Isomorphism for Complete Regular Local Rings**: Let `R` be a complete
regular local ring of Krull dimension `D`, `s : κ →+* R` a homomorphism from a field `κ`
surjecting onto `R ⧸ 𝔪`, and `u : Fin D → R` a generating family of `𝔪`. Then there is a
ring isomorphism `MvPowerSeries (Fin D) κ ≃+* R` extending `s` on constants and sending `X i`
to `u i`. -/
theorem mvPowerSeries_equiv_of_isRegularLocalRing {κ R : Type u} [Field κ] [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    {D : ℕ} (hdim : ringKrullDim R = (D : WithBot ℕ∞))
    (s : κ →+* R) (hs : Function.Surjective ((IsLocalRing.residue R).comp s))
    (u : Fin D → R) (hu : Ideal.span (Set.range u) = IsLocalRing.maximalIdeal R) :
    ∃ e : MvPowerSeries (Fin D) κ ≃+* R,
      e.toRingHom.comp MvPowerSeries.C = s ∧ ∀ i : Fin D, e (MvPowerSeries.X i) = u i := by
  obtain ⟨φ, hφ_surj, hφ_C, hφ_X⟩ :=
    MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete s hs u hu
  have hReg_PS : IsRegularLocalRing (MvPowerSeries (Fin D) κ) :=
    mvPowerSeries_isRegularLocalRing κ D
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hg_mem : g ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) κ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu_g
      have h0 : IsUnit (0 : R) := hg ▸ hu_g.map φ
      exact not_isUnit_zero h0
    have hg_reg : IsSMulRegular (MvPowerSeries (Fin D) κ) g :=
      fun x y hxy ↦ mul_left_cancel₀ hg0 hxy
    have hdim_PS : ringKrullDim (MvPowerSeries (Fin D) κ) = (D : WithBot ℕ∞) := by
      rw [TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_isField (Field.toIsField κ), zero_add,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hdim_quot : ringKrullDim (MvPowerSeries (Fin D) κ ⧸ Ideal.span {g}) + 1 =
        (D : WithBot ℕ∞) := by
      rw [← hdim_PS]
      exact ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hg_reg hg_mem
    have hle : Ideal.span {g} ≤ RingHom.ker φ :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hg))
    let ψ : (MvPowerSeries (Fin D) κ ⧸ Ideal.span {g}) →+* R :=
      Ideal.Quotient.lift (Ideal.span {g}) φ (fun x hx ↦ hle hx)
    have hψ_surj : Function.Surjective ψ := fun r ↦ by
      obtain ⟨f, rfl⟩ := hφ_surj r
      exact ⟨Ideal.Quotient.mk _ f, rfl⟩
    have hle_dim : ringKrullDim R ≤ ringKrullDim (MvPowerSeries (Fin D) κ ⧸ Ideal.span {g}) :=
      ringKrullDim_le_of_surjective ψ hψ_surj
    rw [hdim] at hle_dim
    have hcontra : ((D : WithBot ℕ∞) + 1) ≤ (D : WithBot ℕ∞) := calc
      (D : WithBot ℕ∞) + 1 ≤ ringKrullDim (MvPowerSeries (Fin D) κ ⧸ Ideal.span {g}) + 1 :=
        add_le_add hle_dim le_rfl
      _ = (D : WithBot ℕ∞) := hdim_quot
    have hlt : (D : WithBot ℕ∞) < (D : WithBot ℕ∞) + 1 := by
      norm_cast
      exact Nat.lt_succ_self D
    exact not_lt_of_ge hcontra hlt
  exact ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ_C, hφ_X⟩

end MvPowerSeriesStructure

/-! ### Section 3: Flatness of `p`-Power Subrings in `MvPowerSeries (Fin D) κ` -/

section FlatMvPowerSeriesSubring

/-- Any field extension `f : F →+* K` induces a flat homomorphism
`MvPowerSeries (Fin D) F →+* MvPowerSeries (Fin D) K`.
(Superseded by `RingHom.faithfullyFlat_mvPowerSeries_map`, whose `.olean` is absent from the
sparse upstream cache; kept `private` for internal use.) -/
private theorem flat_mvPowerSeries_map_of_field {F K : Type u} [Field F] [Field K]
    (f : F →+* K) (D : ℕ) : (MvPowerSeries.map (σ := Fin D) f).Flat := by
  have hRegF : IsRegularLocalRing (MvPowerSeries (Fin D) F) :=
    mvPowerSeries_isRegularLocalRing F D
  have hRegK : IsRegularLocalRing (MvPowerSeries (Fin D) K) :=
    mvPowerSeries_isRegularLocalRing K D
  have hLoc : IsLocalHom (MvPowerSeries.map (σ := Fin D) f) := by
    refine ⟨fun g hg ↦ ?_⟩
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at hg ⊢
    rw [MvPowerSeries.constantCoeff_map] at hg
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, map_zero] at hg
    exact not_isUnit_zero hg
  have hlist : Ideal.ofList ((List.finRange D).map (MvPowerSeries.X : Fin D → _)) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) F) := by
    rw [Ideal.ofList, MvPowerSeries.maximalIdeal_eq_span_range_X]
    congr 1
    ext x
    simp
  have hcard : Nat.card (Fin D) ≤
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin D) K)).spanFinrank := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := MvPowerSeries (Fin D) K)
    rw [TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add] at h
    exact_mod_cast h.ge
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin D) K)
      (((List.finRange D).map (MvPowerSeries.X : Fin D → MvPowerSeries (Fin D) F)).map
        (MvPowerSeries.map (σ := Fin D) f)) := by
    rw [List.map_map]
    convert (TauCeti.IsRegularLocalRing.isRegular_map_of_span_range_eq_maximalIdeal
      MvPowerSeries.maximalIdeal_eq_span_range_X.symm hcard
      (List.nodup_finRange D)).toIsWeaklyRegular using 2
    funext i
    simp
  exact RingHom.Flat.of_isWeaklyRegular_map (MvPowerSeries.map (σ := Fin D) f) hlist hreg


/-- The canonical ring homomorphism `L ⊗[F] MvPowerSeries (Fin D) F →+* MvPowerSeries (Fin D) L`
sending `c ⊗ₜ g ↦ C c * map (algebraMap F L) g`. -/
private noncomputable def mvPowerSeriesTensorHom (F L : Type u) [Field F] [Field L] [Algebra F L]
    (D : ℕ) : L ⊗[F] MvPowerSeries (Fin D) F →+* MvPowerSeries (Fin D) L :=
  let f₁ : L →ₐ[F] MvPowerSeries (Fin D) L :=
    { toRingHom := MvPowerSeries.C
      commutes' := fun c ↦ by simp [MvPowerSeries.algebraMap_apply] }
  let f₂ : MvPowerSeries (Fin D) F →ₐ[F] MvPowerSeries (Fin D) L :=
    { toRingHom := MvPowerSeries.map (algebraMap F L)
      commutes' := fun c ↦ by
        change MvPowerSeries.map (algebraMap F L) (MvPowerSeries.C c) =
          algebraMap F (MvPowerSeries (Fin D) L) c
        simp [MvPowerSeries.algebraMap_apply] }
  (Algebra.TensorProduct.lift f₁ f₂ (fun _ _ ↦ Commute.all _ _)).toRingHom

private theorem mvPowerSeriesTensorHom_tmul (F L : Type u) [Field F] [Field L] [Algebra F L]
    (D : ℕ) (c : L) (g : MvPowerSeries (Fin D) F) :
    mvPowerSeriesTensorHom F L D (c ⊗ₜ[F] g) =
      MvPowerSeries.C c * MvPowerSeries.map (algebraMap F L) g := by
  dsimp only [mvPowerSeriesTensorHom]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul]
  rfl

/-- `mvPowerSeriesTensorHom F L D` is always injective for any field extension `L / F`. -/
private theorem mvPowerSeriesTensorHom_injective (F L : Type u) [Field F] [Field L] [Algebra F L]
    (D : ℕ) : Function.Injective (mvPowerSeriesTensorHom F L D) := by
  classical
  let b := Module.Basis.ofVectorSpace F L
  let coordsMap : L ⊗[F] MvPowerSeries (Fin D) F →ₗ[F]
      (Module.Basis.ofVectorSpaceIndex F L →₀ MvPowerSeries (Fin D) F) :=
    _root_.TensorProduct.lift
      (LinearMap.mk₂ F (fun c g ↦ (b.repr c).mapRange (fun a : F ↦ a • g) (zero_smul F g))
        (fun c₁ c₂ g ↦ by
          ext i
          simp only [map_add, Finsupp.mapRange_apply, add_apply, add_smul])
        (fun a c g ↦ by
          ext i
          simp only [map_smul, Finsupp.mapRange_apply, smul_apply, smul_eq_mul, mul_smul])
        (fun c g₁ g₂ ↦ by
          ext i
          simp only [Finsupp.mapRange_apply, add_apply, smul_add])
        (fun a c g ↦ by
          apply Finsupp.ext; intro i
          rw [Finsupp.mapRange_apply, smul_apply, Finsupp.mapRange_apply]
          exact smul_comm ((b.repr c) i) a g))
  have hsum_all (z : L ⊗[F] MvPowerSeries (Fin D) F) :
      z = (coordsMap z).sum fun i g ↦ b i ⊗ₜ[F] g := by
    induction z using TensorProduct.inductionOn with
    | tmul c g =>
      have h1 : coordsMap (c ⊗ₜ[F] g) =
          (b.repr c).mapRange (fun a : F ↦ a • g) (zero_smul F g) := rfl
      rw [h1, Finsupp.sum_mapRange_index (by intro _; simp)]
      have hc : (b.repr c).sum (fun i a ↦ a • b i) = c := by
        simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr c
      calc c ⊗ₜ[F] g = (b.repr c).sum (fun i a ↦ a • b i) ⊗ₜ[F] g := by rw [hc]
        _ = (b.repr c).sum (fun i a ↦ (a • b i) ⊗ₜ[F] g) := by
            rw [Finsupp.sum, TensorProduct.sum_tmul]; rfl
        _ = (b.repr c).sum (fun i a ↦ b i ⊗ₜ[F] (a • g)) := by
            refine Finsupp.sum_congr fun i _ ↦ TensorProduct.smul_tmul _ _ _
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, Finsupp.sum_add_index' (fun _ ↦ TensorProduct.tmul_zero _ _)
        (fun _ _ _ ↦ TensorProduct.tmul_add _ _ _), ← hz₁, ← hz₂]
  rw [injective_iff_map_eq_zero]
  intro z hz
  let coords := coordsMap z
  have hz_sum := hsum_all z
  have hzero : ∀ i, coords i = 0 := by
    intro i
    ext ν
    have hcoeff : MvPowerSeries.coeff ν (mvPowerSeriesTensorHom F L D z) = 0 := by
      rw [hz, map_zero]
    rw [hz_sum, Finsupp.sum, map_sum] at hcoeff
    have hsum : MvPowerSeries.coeff ν
        (∑ j ∈ coords.support, mvPowerSeriesTensorHom F L D (b j ⊗ₜ[F] coords j)) =
        ∑ j ∈ coords.support, (MvPowerSeries.coeff ν (coords j)) • b j := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mvPowerSeriesTensorHom_tmul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map,
        Algebra.smul_def, mul_comm]
    rw [hsum] at hcoeff
    have hlin := linearIndependent_iff'.mp b.linearIndependent coords.support
      (fun j ↦ MvPowerSeries.coeff ν (coords j)) hcoeff
    by_cases hi : i ∈ coords.support
    · exact hlin i hi
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
  rw [hz_sum, Finsupp.sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, TensorProduct.tmul_zero]

/-- For a finite field extension `L / F`, `mvPowerSeriesTensorHom F L D` is bijective. -/
private theorem mvPowerSeriesTensorHom_bijective_of_finite (F L : Type u) [Field F] [Field L]
    [Algebra F L] [Module.Finite F L] (D : ℕ) :
    Function.Bijective (mvPowerSeriesTensorHom F L D) := by
  refine ⟨mvPowerSeriesTensorHom_injective F L D, fun h ↦ ?_⟩
  let b := Module.finBasis F L
  let g (i : Fin (Module.finrank F L)) : MvPowerSeries (Fin D) F :=
    fun ν ↦ b.repr (MvPowerSeries.coeff ν h) i
  refine ⟨∑ i, b i ⊗ₜ[F] g i, ?_⟩
  ext ν
  rw [map_sum, map_sum]
  have hsum : ∑ i, MvPowerSeries.coeff ν (mvPowerSeriesTensorHom F L D (b i ⊗ₜ[F] g i)) =
      ∑ i, b.repr (MvPowerSeries.coeff ν h) i • b i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvPowerSeriesTensorHom_tmul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map,
      Algebra.smul_def, mul_comm]
    rfl
  rw [hsum, b.sum_repr]

/-- For an algebraic field extension `K' / F`, `mvPowerSeriesTensorHom F K' D` is flat. -/
private theorem flat_mvPowerSeriesTensorHom_of_isAlgebraic (F K' : Type u) [Field F] [Field K']
    [Algebra F K'] [Algebra.IsAlgebraic F K'] (D : ℕ) :
    (mvPowerSeriesTensorHom F K' D).Flat := by
  classical
  let R₀ := K' ⊗[F] MvPowerSeries (Fin D) F
  let S₀ := MvPowerSeries (Fin D) K'
  let : Algebra R₀ S₀ := (mvPowerSeriesTensorHom F K' D).toAlgebra
  change Module.Flat R₀ S₀
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hfx ↦ ?_
  -- Every tensor `f i` uses only finitely many elements of `K'`.
  have hfin_supp (z : R₀) : ∃ s : Finset K',
      ∃ w : (IntermediateField.adjoin F (s : Set K')) ⊗[F] MvPowerSeries (Fin D) F,
        Algebra.TensorProduct.map (IntermediateField.adjoin F (s : Set K')).val (AlgHom.id F _) w =
          z := by
    induction z using TensorProduct.inductionOn with
    | tmul c g =>
      refine ⟨{c},
        ⟨c, IntermediateField.subset_adjoin F _ (Finset.mem_singleton_self c)⟩ ⊗ₜ[F] g, ?_⟩
      simp
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨s₁, w₁, hw₁⟩ := h₁
      obtain ⟨s₂, w₂, hw₂⟩ := h₂
      let s := s₁ ∪ s₂
      let L₁ := IntermediateField.adjoin F (s₁ : Set K')
      let L₂ := IntermediateField.adjoin F (s₂ : Set K')
      let L := IntermediateField.adjoin F (s : Set K')
      have hle₁ : L₁ ≤ L := IntermediateField.adjoin.mono F _ _ (by simp [s])
      have hle₂ : L₂ ≤ L := IntermediateField.adjoin.mono F _ _ (by simp [s])
      let w₁' : L ⊗[F] MvPowerSeries (Fin D) F :=
        Algebra.TensorProduct.map (IntermediateField.inclusion hle₁) (AlgHom.id F _) w₁
      let w₂' : L ⊗[F] MvPowerSeries (Fin D) F :=
        Algebra.TensorProduct.map (IntermediateField.inclusion hle₂) (AlgHom.id F _) w₂
      refine ⟨s, w₁' + w₂', ?_⟩
      rw [map_add]
      have hcomp₁ : (Algebra.TensorProduct.map L.val (AlgHom.id F (MvPowerSeries (Fin D) F))).comp
          (Algebra.TensorProduct.map (IntermediateField.inclusion hle₁)
            (AlgHom.id F (MvPowerSeries (Fin D) F))) =
          Algebra.TensorProduct.map L₁.val (AlgHom.id F (MvPowerSeries (Fin D) F)) := by
        ext <;> rfl
      have hcomp₂ : (Algebra.TensorProduct.map L.val (AlgHom.id F (MvPowerSeries (Fin D) F))).comp
          (Algebra.TensorProduct.map (IntermediateField.inclusion hle₂)
            (AlgHom.id F (MvPowerSeries (Fin D) F))) =
          Algebra.TensorProduct.map L₂.val (AlgHom.id F (MvPowerSeries (Fin D) F)) := by
        ext <;> rfl
      change (Algebra.TensorProduct.map L.val (AlgHom.id F (MvPowerSeries (Fin D) F))).comp
          (Algebra.TensorProduct.map (IntermediateField.inclusion hle₁)
            (AlgHom.id F (MvPowerSeries (Fin D) F))) w₁ +
        (Algebra.TensorProduct.map L.val (AlgHom.id F (MvPowerSeries (Fin D) F))).comp
          (Algebra.TensorProduct.map (IntermediateField.inclusion hle₂)
            (AlgHom.id F (MvPowerSeries (Fin D) F))) w₂ = z₁ + z₂
      rw [hcomp₁, hcomp₂, hw₁, hw₂]
  choose s_i w_i hw_i using fun i : Fin l ↦ hfin_supp (f i)
  let s : Finset K' := Finset.univ.biUnion s_i
  let L : IntermediateField F K' := IntermediateField.adjoin F (s : Set K')
  have hFin_L : Module.Finite F L :=
    IntermediateField.finiteDimensional_adjoin fun c _ ↦ Algebra.IsIntegral.isIntegral c
  let ιL : L ⊗[F] MvPowerSeries (Fin D) F →ₐ[F] R₀ :=
    Algebra.TensorProduct.map L.val (AlgHom.id F _)
  let hle_i (i : Fin l) : IntermediateField.adjoin F (s_i i : Set K') ≤ L :=
    IntermediateField.adjoin.mono F _ _ (Finset.subset_biUnion_of_mem s_i (Finset.mem_univ i))
  let fL (i : Fin l) : L ⊗[F] MvPowerSeries (Fin D) F :=
    Algebra.TensorProduct.map (IntermediateField.inclusion (hle_i i)) (AlgHom.id F _) (w_i i)
  have hfL (i : Fin l) : ιL (fL i) = f i := by
    have hcomp : ιL.comp
        (Algebra.TensorProduct.map (IntermediateField.inclusion (hle_i i)) (AlgHom.id F _)) =
        Algebra.TensorProduct.map (IntermediateField.adjoin F (s_i i : Set K')).val
          (AlgHom.id F _) := by
      ext <;> rfl
    exact (AlgHom.congr_fun hcomp (w_i i)).trans (hw_i i)
  let ψL : L ⊗[F] MvPowerSeries (Fin D) F →+* S₀ :=
    (mvPowerSeriesTensorHom F K' D).comp ιL.toRingHom
  have hψL_eq : ψL = (MvPowerSeries.map L.val.toRingHom).comp (mvPowerSeriesTensorHom F L D) := by
    apply RingHom.ext; intro z
    induction z using TensorProduct.inductionOn with
    | tmul c g =>
      change mvPowerSeriesTensorHom F K' D (ιL (c ⊗ₜ[F] g)) =
        MvPowerSeries.map L.val.toRingHom (mvPowerSeriesTensorHom F L D (c ⊗ₜ[F] g))
      rw [show ιL (c ⊗ₜ[F] g) = (L.val c) ⊗ₜ[F] g from rfl,
        mvPowerSeriesTensorHom_tmul, mvPowerSeriesTensorHom_tmul,
        map_mul, MvPowerSeries.map_C, MvPowerSeries.map_map]
      rfl
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have hψL_flat : ψL.Flat := by
    rw [hψL_eq]
    exact (RingHom.Flat.of_bijective (mvPowerSeriesTensorHom_bijective_of_finite F L D)).comp
      (flat_mvPowerSeries_map_of_field L.val.toRingHom D)
  let : Algebra (L ⊗[F] MvPowerSeries (Fin D) F) S₀ := ψL.toAlgebra
  have hFlat_L : Module.Flat (L ⊗[F] MvPowerSeries (Fin D) F) S₀ := hψL_flat
  have hfxL : ∑ i : Fin l, fL i • x i = 0 := by
    have : ∀ i : Fin l, fL i • x i = f i • x i := fun i ↦ by
      change ψL (fL i) * x i = mvPowerSeriesTensorHom F K' D (f i) * x i
      rw [← hfL i]
      rfl
    simpa [this] using hfx
  obtain ⟨m, a, y, hay, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hfxL
  refine ⟨m, fun i j ↦ ιL (a i j), y, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 := hay i
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ψL (a i j) * y j = mvPowerSeriesTensorHom F K' D (ιL (a i j)) * y j
    rfl
  · rw [← map_zero ιL, ← hfa j, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hfL i]

/-- If `ι : A →+* B` is flat and `g : Polynomial A` is monic, then the induced map
`AdjoinRoot g →+* AdjoinRoot (g.map ι)` is flat and (when `ι` is injective) injective. -/
private theorem flat_and_injective_adjoinRoot_map {A B : Type u} [CommRing A] [CommRing B]
    (ι : A →+* B) (hι_flat : ι.Flat) (hι_inj : Function.Injective ι)
    (g : Polynomial A) (hg : g.Monic) :
    let mapG : AdjoinRoot g →+* AdjoinRoot (g.map ι) :=
      AdjoinRoot.lift ((AdjoinRoot.of (g.map ι)).comp ι) (AdjoinRoot.root (g.map ι)) (by
        rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])
    mapG.Flat ∧ Function.Injective mapG := by
  intro mapG
  by_cases hN : Nontrivial B
  · have hgB : (g.map ι).Monic := hg.map ι
    let pbA := AdjoinRoot.powerBasis' hg
    let pbB := AdjoinRoot.powerBasis' hgB
    have hdeg : pbB.dim = pbA.dim := hg.natDegree_map ι
    have hmapG_pow (k : ℕ) : mapG (AdjoinRoot.root g ^ k) = AdjoinRoot.root (g.map ι) ^ k := by
      rw [map_pow, AdjoinRoot.lift_root]
    have hmapG_of (a : A) : mapG (algebraMap A (AdjoinRoot g) a) =
        algebraMap B (AdjoinRoot (g.map ι)) (ι a) := AdjoinRoot.lift_of _
    have hpbA_basis (i : Fin pbA.dim) : pbA.basis i = AdjoinRoot.root g ^ i.val :=
      pbA.basis_eq_pow i
    have hpbB_basis (i : Fin pbB.dim) : pbB.basis i = AdjoinRoot.root (g.map ι) ^ i.val :=
      pbB.basis_eq_pow i
    have hinj : Function.Injective mapG := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      have hz_sum := pbA.basis.sum_repr z
      have hmap_sum : mapG z =
          ∑ i : Fin pbA.dim, algebraMap B (AdjoinRoot (g.map ι)) (ι (pbA.basis.repr z i)) *
            AdjoinRoot.root (g.map ι) ^ i.val := by
        conv_lhs => rw [← hz_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hpbA_basis i, Algebra.smul_def, map_mul, hmapG_of, hmapG_pow]
      rw [hz] at hmap_sum
      have hlin : ∑ i : Fin pbB.dim,
          ι (pbA.basis.repr z (Fin.cast hdeg i)) • pbB.basis i = 0 := by
        rw [hmap_sum]
        refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg i) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val h))
          (fun j _ ↦ ⟨Fin.cast hdeg.symm j, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
        rw [hpbB_basis, Algebra.smul_def]
        rfl
      have hzero := linearIndependent_iff'.mp pbB.basis.linearIndependent Finset.univ _ hlin
      rw [← hz_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : ι (pbA.basis.repr z i) = 0 := by
        have h := hzero (Fin.cast hdeg.symm i) (Finset.mem_univ _)
        have hcast : Fin.cast hdeg (Fin.cast hdeg.symm i) = i := Fin.ext rfl
        rw [hcast] at h
        exact h
      have hri0 : pbA.basis.repr z i = 0 := hι_inj (hi0.trans (map_zero ι).symm)
      rw [hri0, zero_smul]
    have hflat : mapG.Flat := by
      let : Algebra A B := ι.toAlgebra
      let : Algebra (AdjoinRoot g) (AdjoinRoot (g.map ι)) := mapG.toAlgebra
      let : Algebra A (AdjoinRoot (g.map ι)) := (mapG.comp (AdjoinRoot.of g)).toAlgebra
      have : Module.Flat A B := hι_flat
      have hFlatBase : Module.Flat (AdjoinRoot g) (AdjoinRoot g ⊗[A] B) := inferInstance
      let fA : AdjoinRoot g →ₐ[A] AdjoinRoot (g.map ι) :=
        { toRingHom := mapG, commutes' := fun _ ↦ rfl }
      let fB : B →ₐ[A] AdjoinRoot (g.map ι) :=
        { toRingHom := AdjoinRoot.of (g.map ι), commutes' := fun a ↦ (hmapG_of a).symm }
      let fwd : AdjoinRoot g ⊗[A] B →ₐ[AdjoinRoot g] AdjoinRoot (g.map ι) :=
        { toRingHom := (Algebra.TensorProduct.productMap fA fB).toRingHom
          commutes' := fun x ↦ by
            change (Algebra.TensorProduct.productMap fA fB) (x ⊗ₜ[A] 1) = mapG x
            rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]; rfl }
      have hfwd_tmul (x : AdjoinRoot g) (b : B) :
          fwd (x ⊗ₜ[A] b) = mapG x * algebraMap B (AdjoinRoot (g.map ι)) b := by
        change (Algebra.TensorProduct.productMap fA fB) (x ⊗ₜ[A] b) = _
        rw [Algebra.TensorProduct.productMap_apply_tmul]; rfl
      have hfwd_bij : Function.Bijective fwd := by
        let bwd : AdjoinRoot (g.map ι) → AdjoinRoot g ⊗[A] B := fun w ↦
          ∑ i : Fin pbB.dim, (AdjoinRoot.root g ^ i.val) ⊗ₜ[A] (pbB.basis.repr w i)
        refine ⟨Function.LeftInverse.injective (g := bwd) fun z ↦ ?_,
          Function.RightInverse.surjective (g := bwd) fun w ↦ ?_⟩
        · induction z using TensorProduct.inductionOn with
          | tmul x b =>
            rw [hfwd_tmul]
            have hx := pbA.basis.sum_repr x
            conv_rhs => rw [← hx]
            rw [TensorProduct.sum_tmul]
            have hfx : mapG x * algebraMap B (AdjoinRoot (g.map ι)) b =
                ∑ i : Fin pbB.dim,
                  (ι (pbA.basis.repr x (Fin.cast hdeg i)) * b) • pbB.basis i := by
              conv_lhs => rw [← hx]
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg.symm i)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val h))
                (fun j _ ↦ ⟨Fin.cast hdeg j, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
              rw [hpbA_basis i, hpbB_basis, Algebra.smul_def, Algebra.smul_def,
                map_mul, hmapG_of, hmapG_pow, map_mul]
              have hcast : Fin.cast hdeg (Fin.cast hdeg.symm i) = i := Fin.ext rfl
              rw [hcast, Fin.val_cast]; ring
            have hrep_sum (c : Fin pbB.dim → B) (i : Fin pbB.dim) :
                pbB.basis.repr (∑ j : Fin pbB.dim, c j • pbB.basis j) i = c i := by
              have haux (s : Finset (Fin pbB.dim)) :
                  pbB.basis.repr (∑ j ∈ s, c j • pbB.basis j) i = if i ∈ s then c i else 0 := by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.sum_insert ha, map_add, add_apply, map_smul,
                    pbB.basis.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul, ih]
                  by_cases hia : a = i
                  · subst hia; simp [ha]
                  · simp [Ne.symm hia]
              simpa using haux Finset.univ
            dsimp only [bwd]
            rw [hfx]
            refine Finset.sum_bij (fun i _ ↦ Fin.cast hdeg i)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val h))
              (fun j _ ↦ ⟨Fin.cast hdeg.symm j, Finset.mem_univ _, Fin.ext rfl⟩) fun i _ ↦ ?_
            rw [hrep_sum, hpbA_basis]
            change (AdjoinRoot.root g ^ i.val) ⊗ₜ[A]
                (algebraMap A B (pbA.basis.repr x (Fin.cast hdeg i)) * b) =
              (pbA.basis.repr x (Fin.cast hdeg i) • AdjoinRoot.root g ^ i.val) ⊗ₜ[A] b
            rw [← Algebra.smul_def, TensorProduct.smul_tmul]
          | add z₁ z₂ hz₁ hz₂ =>
            have hbwd_add (u v : AdjoinRoot (g.map ι)) : bwd (u + v) = bwd u + bwd v := by
              dsimp only [bwd]
              rw [map_add, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [add_apply, TensorProduct.tmul_add]
            rw [map_add, hbwd_add, hz₁, hz₂]
        · dsimp only [bwd]
          rw [map_sum]
          conv_rhs => rw [← pbB.basis.sum_repr w]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hfwd_tmul, hmapG_pow, hpbB_basis i, Algebra.smul_def]
          exact mul_comm _ _
      exact Module.Flat.of_linearEquiv (AlgEquiv.ofBijective fwd hfwd_bij).symm.toLinearEquiv
    exact ⟨hflat, hinj⟩
  · have hSubB : Subsingleton B := not_nontrivial_iff_subsingleton.mp hN
    have hSubA : Subsingleton A := hι_inj.subsingleton
    have hSubG : Subsingleton (AdjoinRoot g) := AdjoinRoot.mk_surjective.subsingleton
    have hSubGB : Subsingleton (AdjoinRoot (g.map ι)) := AdjoinRoot.mk_surjective.subsingleton
    have hbij : Function.Bijective mapG :=
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
    exact ⟨RingHom.Flat.of_bijective hbij, hbij.injective⟩

/-- Wrapper around `MvPowerSeries (Fin D) κ` used to carry the non-identity `expand p` algebra
structure without clashing with `Algebra.id`. -/
private structure ExpandRing (κ : Type u) (D : ℕ) where
  val : MvPowerSeries (Fin D) κ

private noncomputable instance instCommRingExpandRing (κ : Type u) [Field κ] (D : ℕ) :
    CommRing (ExpandRing κ D) :=
  Equiv.commRing ⟨ExpandRing.val, ExpandRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def expandRingEquiv (κ : Type u) [Field κ] (D : ℕ) :
    ExpandRing κ D ≃+* MvPowerSeries (Fin D) κ :=
  ⟨⟨ExpandRing.val, ExpandRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem prod_X_pow_eq_monomial {κ : Type u} [Field κ] {D : ℕ} (e : Fin D → ℕ) :
    ∏ j : Fin D, (MvPowerSeries.X j : MvPowerSeries (Fin D) κ) ^ e j =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm e) (1 : κ) := by
  have h (s : Finset (Fin D)) :
      ∏ j ∈ s, (MvPowerSeries.X j : MvPowerSeries (Fin D) κ) ^ e j =
        MvPowerSeries.monomial (∑ j ∈ s, Finsupp.single j (e j)) (1 : κ) := by
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [h Finset.univ]
  refine congrArg (fun μ ↦ MvPowerSeries.monomial μ (1 : κ)) ?_
  ext j
  have hsum (s : Finset (Fin D)) :
      (∑ k ∈ s, Finsupp.single k (e k)) j = if j ∈ s then e j else 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Finsupp.single_apply, ih]
      by_cases hja : a = j
      · subst hja; simp [ha]
      · simp [Ne.symm hja]
  simpa using hsum Finset.univ

/-- Predicate stating that `MvPowerSeries (Fin D) κ` is free over `TR` via `ψ` with basis
`{∏_{j ∉ l} X_j^{η(j)}}`. -/
private def HasPowerBasisComplement {κ TR : Type u} [Field κ] [CommRing TR] (p D : ℕ)
    (l : List (Fin D)) (ψ : TR →+* MvPowerSeries (Fin D) κ) : Prop :=
  let : Algebra TR (MvPowerSeries (Fin D) κ) := ψ.toAlgebra
  ∃ b : Module.Basis ({j : Fin D // j ∉ l} → Fin p) TR (MvPowerSeries (Fin D) κ),
    ∀ η, b η = ∏ j : {j : Fin D // j ∉ l}, MvPowerSeries.X j.val ^ (η j).val

/-- Inductive construction of a flat-injective map `ι : T →+* TR` and injective `ψ : TR →+* R`
with `R` free over `TR` and `range (ψ ∘ ι)` equal to the subring generated by `C '' K'`,
`p`-th powers of series, and `{X i | i ∈ l}`. -/
private theorem exists_flat_tower_mvPowerSeries {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime]
    [CharP κ p] (D : ℕ) (K' : Subfield κ) (hFK' : (frobenius κ p).fieldRange ≤ K')
    (l : List (Fin D)) (hl : l.Nodup) :
    ∃ (T : Type u) (_ : CommRing T) (TR : Type u) (_ : CommRing TR)
      (ι : T →+* TR) (ψ : TR →+* MvPowerSeries (Fin D) κ),
      ι.Flat ∧ Function.Injective ι ∧ Function.Injective ψ ∧
      HasPowerBasisComplement p D l ψ ∧
      Set.range (ψ.comp ι) =
        (Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
          Set.range (fun g : MvPowerSeries (Fin D) κ ↦ g ^ p) ∪
          MvPowerSeries.X '' {i : Fin D | i ∈ l}) : Set (MvPowerSeries (Fin D) κ)) := by
  classical
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have : ExpChar κ p := .prime hp
  let R := MvPowerSeries (Fin D) κ
  let F : Subfield κ := (frobenius κ p).fieldRange
  let : Algebra F K' := (Subfield.inclusion hFK').toAlgebra
  have hAlg : Algebra.IsAlgebraic F K' := by
    refine ⟨fun x ↦ ?_⟩
    have hxp : (x : κ) ^ p ∈ F := ⟨(x : κ), rfl⟩
    refine isAlgebraic_iff_isIntegral.mpr
      ⟨Polynomial.X ^ p - Polynomial.C ⟨(x : κ) ^ p, hxp⟩,
      Polynomial.monic_X_pow_sub_C _ hp0, ?_⟩
    apply Subtype.ext
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  induction l with
  | nil =>
    let : Algebra F κ := F.subtype.toAlgebra
    let : Algebra K' κ := K'.subtype.toAlgebra
    have : IsScalarTower F K' κ := .of_algebraMap_eq' rfl
    let T := K' ⊗[F] MvPowerSeries (Fin D) F
    let TR := ExpandRing κ D
    let eTR : TR ≃+* R := expandRingEquiv κ D
    let ι₀ : T →+* R :=
      (MvPowerSeries.map K'.subtype).comp (mvPowerSeriesTensorHom F K' D)
    let ι : T →+* TR := eTR.symm.toRingHom.comp ι₀
    have hι₀_flat : ι₀.Flat :=
      (flat_mvPowerSeriesTensorHom_of_isAlgebraic F K' D).comp
        (flat_mvPowerSeries_map_of_field K'.subtype D)
    have hι_flat : ι.Flat :=
      hι₀_flat.comp (RingHom.Flat.of_bijective eTR.symm.bijective)
    have hmap_inj : Function.Injective (MvPowerSeries.map (σ := Fin D) K'.subtype) := by
      intro f₁ f₂ h
      ext ν
      have h1 := congrArg (MvPowerSeries.coeff ν) h
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at h1
      exact h1
    have hι_inj : Function.Injective ι :=
      eTR.symm.injective.comp (hmap_inj.comp (mvPowerSeriesTensorHom_injective F K' D))
    let ψ : TR →+* R :=
      (MvPowerSeries.expand p hp0 (σ := Fin D) (R := κ)).toRingHom.comp eTR.toRingHom
    have hψ_inj : Function.Injective ψ := by
      intro f₁ f₂ h
      apply eTR.injective
      ext ν
      have h1 := congrArg (MvPowerSeries.coeff (p • ν)) h
      simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPowerSeries.coeff_expand_smul] at h1
      exact h1
    let : Algebra TR R := ψ.toAlgebra
    let toExp (e : Fin D → ℕ) : Fin D →₀ ℕ := Finsupp.equivFunOnFinite.symm e
    have htoExp (e : Fin D → ℕ) (j : Fin D) : toExp e j = e j := rfl
    let mon (η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p) : R :=
      ∏ j : {j : Fin D // j ∉ ([] : List (Fin D))}, MvPowerSeries.X j.val ^ (η j).val
    have hmon_eq (η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p) :
        mon η = MvPowerSeries.monomial (toExp fun j ↦ (η ⟨j, List.not_mem_nil⟩).val) (1 : κ) := by
      dsimp only [mon]
      rw [← prod_X_pow_eq_monomial]
      refine Finset.prod_bij (fun j _ ↦ j.val) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j _ ↦ ⟨⟨j, List.not_mem_nil⟩, Finset.mem_univ _, rfl⟩)
        fun j _ ↦ rfl
    have hcoeff_smul_mon (f : TR) (η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p)
        (ν : Fin D →₀ ℕ) :
        MvPowerSeries.coeff ν (f • mon η) =
          if ∀ j : Fin D, ν j % p = (η ⟨j, List.not_mem_nil⟩).val then
            MvPowerSeries.coeff (toExp fun j ↦ ν j / p) f.val
          else 0 := by
      change MvPowerSeries.coeff ν (MvPowerSeries.expand p hp0 f.val * mon η) = _
      rw [hmon_eq, mul_comm, MvPowerSeries.coeff_monomial_mul]
      let rem : Fin D →₀ ℕ := toExp fun j ↦ (η ⟨j, List.not_mem_nil⟩).val
      split_ifs with hle hmod hmod
      · rw [one_mul]
        have hdiv : ν - rem = p • toExp (fun j ↦ ν j / p) := by
          ext j
          simp only [Finsupp.tsub_apply, smul_apply, smul_eq_mul, rem, htoExp]
          have h1 := Nat.div_add_mod (ν j) p
          have h2 := hmod j
          omega
        rw [hdiv, MvPowerSeries.coeff_expand_smul]
      · rw [one_mul]
        push Not at hmod
        obtain ⟨j, hj⟩ := hmod
        refine MvPowerSeries.coeff_expand_of_not_dvd p hp0 f.val (i := j) fun hdvd ↦ hj ?_
        have hrem_j : rem j = (η ⟨j, List.not_mem_nil⟩).val := rfl
        have hle_j : (η ⟨j, List.not_mem_nil⟩).val ≤ ν j := hrem_j ▸ hle j
        have hsub_j : (ν - rem) j = ν j - (η ⟨j, List.not_mem_nil⟩).val := rfl
        rw [hsub_j] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hlt : (η ⟨j, List.not_mem_nil⟩).val < p := (η ⟨j, List.not_mem_nil⟩).isLt
        have hνj : ν j = (η ⟨j, List.not_mem_nil⟩).val + p * q := by omega
        rw [hνj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      · exfalso
        apply hle
        intro j
        change (η ⟨j, List.not_mem_nil⟩).val ≤ ν j
        rw [← hmod j]
        exact Nat.mod_le (ν j) p
      · rfl
    have hli : LinearIndependent TR mon := by
      rw [linearIndependent_iff']
      intro s c hc η hη
      apply eTR.injective
      ext ν
      let ν' : Fin D →₀ ℕ := p • ν + toExp fun j ↦ (η ⟨j, List.not_mem_nil⟩).val
      have h0 := congrArg (MvPowerSeries.coeff ν') hc
      rw [map_sum, map_zero] at h0
      have hterm : ∀ η' ∈ s, MvPowerSeries.coeff ν' (c η' • mon η') =
          if η' = η then MvPowerSeries.coeff ν (c η).val else 0 := by
        intro η' _
        rw [hcoeff_smul_mon]
        by_cases heq : η' = η
        · subst heq
          have hcond : ∀ j : Fin D, ν' j % p = (η' ⟨j, List.not_mem_nil⟩).val := by
            intro j
            change (p * ν j + (η' ⟨j, List.not_mem_nil⟩).val) % p = (η' ⟨j, List.not_mem_nil⟩).val
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (η' ⟨j, List.not_mem_nil⟩).isLt]
          simp only [hcond, implies_true, ↓reduceIte]
          refine congrArg (fun μ ↦ MvPowerSeries.coeff μ (c η').val) ?_
          ext j
          change (p * ν j + (η' ⟨j, List.not_mem_nil⟩).val) / p = ν j
          rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (η' ⟨j, List.not_mem_nil⟩).isLt, add_zero]
        · have hnot : ¬ ∀ j : Fin D, ν' j % p = (η' ⟨j, List.not_mem_nil⟩).val := by
            intro hcond
            apply heq
            ext j
            have hj := hcond j.val
            change (p * ν j.val + (η ⟨j.val, List.not_mem_nil⟩).val) % p = (η' j).val at hj
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (η ⟨j.val, List.not_mem_nil⟩).isLt] at hj
            exact hj.symm
          simp only [heq, hnot, ↓reduceIte]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      simp only [hη, ↓reduceIte] at h0
      exact h0
    have hsp : ⊤ ≤ Submodule.span TR (Set.range mon) := by
      intro f _
      let coeffSlice (η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p) : TR :=
        ⟨fun μ ↦ MvPowerSeries.coeff
          (p • μ + toExp fun j ↦ (η ⟨j, List.not_mem_nil⟩).val) f⟩
      have hdecomp : f = ∑ η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p,
          coeffSlice η • mon η := by
        ext ν
        rw [map_sum]
        let η₀ : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p :=
          fun j ↦ ⟨ν j.val % p, Nat.mod_lt _ hp.pos⟩
        have hterm (η : {j : Fin D // j ∉ ([] : List (Fin D))} → Fin p) :
            MvPowerSeries.coeff ν (coeffSlice η • mon η) =
              if η = η₀ then MvPowerSeries.coeff ν f else 0 := by
          rw [hcoeff_smul_mon]
          by_cases heq : η = η₀
          · subst heq
            have hcond : ∀ j : Fin D, ν j % p = (η₀ ⟨j, List.not_mem_nil⟩).val := fun _ ↦ rfl
            simp only [hcond, implies_true, ↓reduceIte]
            change MvPowerSeries.coeff
              (p • (toExp fun j ↦ ν j / p) + toExp fun j ↦ ν j % p) f = MvPowerSeries.coeff ν f
            refine congrArg (fun μ ↦ MvPowerSeries.coeff μ f) ?_
            ext j
            change p * (ν j / p) + ν j % p = ν j
            exact Nat.div_add_mod (ν j) p
          · have hnot : ¬ ∀ j : Fin D, ν j % p = (η ⟨j, List.not_mem_nil⟩).val := fun hcond ↦
              heq (funext fun j ↦ Fin.ext (hcond j.val).symm)
            simp only [heq, hnot, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun η _ ↦ hterm η), Finset.sum_ite_eq']
        simp
      rw [hdecomp]
      exact Submodule.sum_mem _ fun η _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨η, rfl⟩)
    let b := Module.Basis.mk hli hsp
    have hrange : Set.range (ψ.comp ι) =
        (Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
          Set.range (fun g : R ↦ g ^ p) ∪
          MvPowerSeries.X '' {i : Fin D | i ∈ ([] : List (Fin D))}) : Set R) := by
      have hempty : MvPowerSeries.X '' {i : Fin D | i ∈ ([] : List (Fin D))} = (∅ : Set R) := by
        simp
      rw [hempty, Set.union_empty]
      suffices hsr : (ψ.comp ι).range =
          Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
            Set.range (fun g : R ↦ g ^ p)) by
        exact congrArg SetLike.coe hsr
      have hcomp_tmul (c : K') (g : MvPowerSeries (Fin D) F) :
          (ψ.comp ι) (c ⊗ₜ[F] g) = MvPowerSeries.C c.val *
            MvPowerSeries.expand p hp0 (MvPowerSeries.map F.subtype g) := by
        change MvPowerSeries.expand p hp0
          (MvPowerSeries.map K'.subtype (mvPowerSeriesTensorHom F K' D (c ⊗ₜ[F] g))) = _
        rw [mvPowerSeriesTensorHom_tmul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_map,
          map_mul, MvPowerSeries.expand_C]
        rfl
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        induction z using TensorProduct.inductionOn with
        | tmul c g =>
          rw [hcomp_tmul]
          refine mul_mem (Subring.subset_closure (Or.inl ⟨c.val, c.property, rfl⟩)) ?_
          let h : R := fun ν ↦ (MvPowerSeries.coeff ν g).property.choose
          have hh (ν : Fin D →₀ ℕ) : (h ν) ^ p = (MvPowerSeries.coeff ν g).val :=
            (MvPowerSeries.coeff ν g).property.choose_spec
          have hmap_h : MvPowerSeries.map F.subtype g =
              MvPowerSeries.map (frobenius κ p) h := by
            ext ν
            rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, frobenius_def]
            exact (hh ν).symm
          rw [hmap_h, ← MvPowerSeries.map_expand, MvPowerSeries.map_frobenius_expand]
          exact Subring.subset_closure (Or.inr ⟨h, rfl⟩)
        | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      · rw [Subring.closure_le]
        rintro _ (⟨c, hc, rfl⟩ | ⟨h, rfl⟩)
        · refine ⟨⟨c, hc⟩ ⊗ₜ[F] 1, ?_⟩
          rw [hcomp_tmul, map_one, map_one, mul_one]
        · let g : MvPowerSeries (Fin D) F :=
            fun ν ↦ ⟨(MvPowerSeries.coeff ν h) ^ p, MvPowerSeries.coeff ν h, rfl⟩
          refine ⟨1 ⊗ₜ[F] g, ?_⟩
          rw [hcomp_tmul, OneMemClass.coe_one, map_one, one_mul]
          have hmap_h : MvPowerSeries.map F.subtype g = MvPowerSeries.map (frobenius κ p) h := by
            ext ν
            rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, frobenius_def]
            rfl
          rw [hmap_h, ← MvPowerSeries.map_expand, MvPowerSeries.map_frobenius_expand]
    exact ⟨T, inferInstance, TR, inferInstance, ι, ψ, hι_flat, hι_inj, hψ_inj,
      ⟨b, fun η ↦ Module.Basis.mk_apply hli hsp η⟩, hrange⟩
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hi_not_mem, hl_nodup⟩ := hl
    obtain ⟨T, _, TR, _, ι, ψ, hι_flat, hι_inj, hψ_inj, ⟨b, hb⟩, hrange⟩ := ih hl_nodup
    have hXp_mem : (MvPowerSeries.X i : R) ^ p ∈ Set.range (ψ.comp ι) := by
      rw [hrange]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨MvPowerSeries.X i, rfl⟩))
    obtain ⟨a, ha⟩ := hXp_mem
    let gA : Polynomial T := Polynomial.X ^ p - Polynomial.C a
    have hgA : gA.Monic := Polynomial.monic_X_pow_sub_C a hp0
    let T' := AdjoinRoot gA
    let TR' := AdjoinRoot (gA.map ι)
    let ι' : T' →+* TR' :=
      AdjoinRoot.lift ((AdjoinRoot.of (gA.map ι)).comp ι) (AdjoinRoot.root (gA.map ι)) (by
        rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])
    obtain ⟨hι'_flat, hι'_inj⟩ := flat_and_injective_adjoinRoot_map ι hι_flat hι_inj gA hgA
    have hgB_eval : (gA.map ι).eval₂ ψ (MvPowerSeries.X i) = 0 := by
      rw [Polynomial.eval₂_map, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C]
      exact sub_eq_zero.mpr ha.symm
    let ψ' : TR' →+* R := AdjoinRoot.lift ψ (MvPowerSeries.X i) hgB_eval
    have hN_TR : Nontrivial TR := RingHom.domain_nontrivial ψ
    have hN_T : Nontrivial T := RingHom.domain_nontrivial ι
    let pb := AdjoinRoot.powerBasis' (hgA.map ι)
    have hdeg_pb : pb.dim = p := by
      change (gA.map ι).natDegree = p
      rw [hgA.natDegree_map ι]
      exact Polynomial.natDegree_X_pow_sub_C a
    let eIdx : {j : Fin D // j ∉ l} ≃ Option {j : Fin D // j ∉ i :: l} :=
      { toFun := fun j ↦
          if hji : j.val = i then none
          else some ⟨j.val, fun h ↦ by
            rw [List.mem_cons] at h
            exact h.elim hji j.property⟩
        invFun := fun o ↦ match o with
          | none => ⟨i, hi_not_mem⟩
          | some j => ⟨j.val, fun h ↦ j.property (List.mem_cons_of_mem i h)⟩
        left_inv := fun j ↦ by
          by_cases hji : j.val = i
          · simp only [hji, ↓reduceDIte]; exact Subtype.ext hji.symm
          · simp only [hji, ↓reduceDIte]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some j =>
            have hne : j.val ≠ i := fun h ↦ j.property (by rw [h]; exact List.mem_cons_self)
            simp [hne] }
    let eFun : ({j : Fin D // j ∉ l} → Fin p) ≃
        Fin p × ({j : Fin D // j ∉ i :: l} → Fin p) :=
      { toFun := fun η ↦
          (η ⟨i, hi_not_mem⟩, fun j ↦ η ⟨j.val, fun h ↦ j.property (List.mem_cons_of_mem i h)⟩)
        invFun := fun ⟨k, η'⟩ j ↦
          if hji : j.val = i then k
          else η' ⟨j.val, fun h ↦ (List.mem_cons.mp h).elim hji j.property⟩
        left_inv := fun η ↦ by
          funext j
          by_cases hji : j.val = i
          · simp only [hji, ↓reduceDIte]
            exact congrArg η (Subtype.ext hji.symm)
          · simp only [hji, ↓reduceDIte]
        right_inv := fun ⟨k, η'⟩ ↦ by
          refine Prod.ext (by simp) (funext fun j ↦ ?_)
          have hne : j.val ≠ i := fun h ↦ j.property (by rw [h]; exact List.mem_cons_self)
          simp [hne] }
    let : Algebra TR R := ψ.toAlgebra
    let : Algebra TR' R := ψ'.toAlgebra
    have hmon_split (k : Fin p) (η' : {j : Fin D // j ∉ i :: l} → Fin p) :
        b (eFun.symm (k, η')) = MvPowerSeries.X i ^ k.val *
          ∏ j : {j : Fin D // j ∉ i :: l}, MvPowerSeries.X j.val ^ (η' j).val := by
      rw [hb]
      have hprod : ∏ j : {j : Fin D // j ∉ l}, (MvPowerSeries.X j.val : R) ^ (eFun.symm (k,
        η') j).val =
          ∏ o : Option {j : Fin D // j ∉ i :: l},
            (MvPowerSeries.X (eIdx.symm o).val : R) ^ (eFun.symm (k, η') (eIdx.symm o)).val :=
        (Equiv.prod_comp eIdx.symm _).symm
      rw [hprod, Fintype.prod_option]
      have hnone : eFun.symm (k, η') (eIdx.symm none) = k := by simp [eFun, eIdx]
      have hsome (j : {j : Fin D // j ∉ i :: l}) :
          eFun.symm (k, η') (eIdx.symm (some j)) = η' j := by
        have hne : j.val ≠ i := fun h ↦ j.property (by rw [h]; exact List.mem_cons_self)
        simp [eFun, eIdx, hne]
      rw [hnone]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hsome j]
      rfl
    have hψ'_of (r : TR) : ψ' (algebraMap TR TR' r) = ψ r := AdjoinRoot.lift_of _
    have hψ'_root : ψ' (AdjoinRoot.root (gA.map ι)) = MvPowerSeries.X i := AdjoinRoot.lift_root _
    have hpb_basis (j : Fin pb.dim) : pb.basis j = AdjoinRoot.root (gA.map ι) ^ j.val :=
      pb.basis_eq_pow j
    have hψ'_eq (z : TR') :
        ψ' z = ∑ k : Fin p,
          ψ (pb.basis.repr z (Fin.cast hdeg_pb.symm k)) * MvPowerSeries.X i ^ k.val := by
      conv_lhs => rw [← pb.basis.sum_repr z]
      rw [map_sum]
      refine Finset.sum_bij (fun j _ ↦ Fin.cast hdeg_pb j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨Fin.cast hdeg_pb.symm k, Finset.mem_univ _, Fin.ext rfl⟩) fun j _ ↦ ?_
      rw [hpb_basis j, Algebra.smul_def, map_mul, hψ'_of, map_pow, hψ'_root]
      have hcast : Fin.cast hdeg_pb.symm (Fin.cast hdeg_pb j) = j := Fin.ext rfl
      rw [hcast]
      rfl
    have hψ'_inj : Function.Injective ψ' := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      let η₀ : {j : Fin D // j ∉ i :: l} → Fin p := fun _ ↦ ⟨0, hp.pos⟩
      have h0 : ∑ k : Fin p,
          pb.basis.repr z (Fin.cast hdeg_pb.symm k) • b (eFun.symm (k, η₀)) = 0 := by
        rw [← hz, hψ'_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hmon_split]
        have hprod1 :
            ∏ j : {j : Fin D // j ∉ i :: l}, MvPowerSeries.X j.val ^ (η₀ j).val = (1 : R) := by
          simp [η₀]
        rw [hprod1, mul_one]
        rfl
      have hlin := linearIndependent_iff'.mp (b.linearIndependent.comp
        (fun k : Fin p ↦ eFun.symm (k, η₀)) (fun k₁ k₂ h ↦ by
          have := eFun.symm.injective h
          exact congrArg Prod.fst this)) Finset.univ _ h0
      rw [← pb.basis.sum_repr z]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := hlin (Fin.cast hdeg_pb j) (Finset.mem_univ _)
      have hcast : Fin.cast hdeg_pb.symm (Fin.cast hdeg_pb j) = j := Fin.ext rfl
      rw [hcast] at hj
      rw [hj, zero_smul]
    let mon' (η' : {j : Fin D // j ∉ i :: l} → Fin p) : R :=
      ∏ j : {j : Fin D // j ∉ i :: l}, MvPowerSeries.X j.val ^ (η' j).val
    have hli' : LinearIndependent TR' mon' := by
      rw [linearIndependent_iff']
      intro s c hc η' hη'
      have hflat_sum : ∑ p' ∈ Finset.univ ×ˢ s,
          (pb.basis.repr (c p'.2) (Fin.cast hdeg_pb.symm p'.1)) • b (eFun.symm p') = 0 := by
        rw [Finset.sum_product_right, ← hc]
        refine Finset.sum_congr rfl fun η'' _ ↦ ?_
        change (∑ k : Fin p, ψ (pb.basis.repr (c η'') (Fin.cast hdeg_pb.symm k)) *
            b (eFun.symm (k, η''))) = ψ' (c η'') * mon' η''
        rw [hψ'_eq (c η''), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hmon_split, mul_assoc]
      have hlin := linearIndependent_iff'.mp
        (b.linearIndependent.comp eFun.symm eFun.symm.injective) (Finset.univ ×ˢ s) _ hflat_sum
      rw [← pb.basis.sum_repr (c η')]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := hlin (Fin.cast hdeg_pb j, η')
        (Finset.mem_product.mpr ⟨Finset.mem_univ _, hη'⟩)
      have hcast : Fin.cast hdeg_pb.symm (Fin.cast hdeg_pb j) = j := Fin.ext rfl
      rw [hcast] at hj
      rw [hj, zero_smul]
    have hsp' : ⊤ ≤ Submodule.span TR' (Set.range mon') := by
      intro f _
      have hf := b.sum_repr f
      have hdecomp : f = ∑ η' : {j : Fin D // j ∉ i :: l} → Fin p,
          (∑ k : Fin p, AdjoinRoot.of (gA.map ι) (b.repr f (eFun.symm (k, η'))) *
            AdjoinRoot.root (gA.map ι) ^ k.val) • mon' η' := by
        conv_lhs => rw [← hf]
        rw [← Equiv.sum_comp eFun.symm, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun η' _ ↦ ?_
        change ∑ k : Fin p, ψ (b.repr f (eFun.symm (k, η'))) * b (eFun.symm (k, η')) =
          ψ' (∑ k : Fin p, AdjoinRoot.of (gA.map ι) (b.repr f (eFun.symm (k, η'))) *
            AdjoinRoot.root (gA.map ι) ^ k.val) * mon' η'
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, show ψ' (AdjoinRoot.of (gA.map ι) _) = ψ _ from AdjoinRoot.lift_of _,
          map_pow, hψ'_root, hmon_split, mul_assoc]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun η' _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨η', rfl⟩)
    let b' := Module.Basis.mk hli' hsp'
    have hrange' : Set.range (ψ'.comp ι') =
        (Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
          Set.range (fun g : R ↦ g ^ p) ∪
          MvPowerSeries.X '' {j : Fin D | j ∈ i :: l}) : Set R) := by
      suffices hsr : (ψ'.comp ι').range =
          Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
            Set.range (fun g : R ↦ g ^ p) ∪
            MvPowerSeries.X '' {j : Fin D | j ∈ i :: l}) by
        exact congrArg SetLike.coe hsr
      have hset_eq : (MvPowerSeries.C '' (K' : Set κ) ∪ Set.range (fun g : R ↦ g ^ p) ∪
          MvPowerSeries.X '' {j : Fin D | j ∈ i :: l}) =
          insert (MvPowerSeries.X i) (MvPowerSeries.C '' (K' : Set κ) ∪
            Set.range (fun g : R ↦ g ^ p) ∪
            MvPowerSeries.X '' {j : Fin D | j ∈ l}) := by
        ext x
        simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons,
          Set.mem_insert_iff]
        constructor
        · rintro ((h | h) | ⟨j, rfl | hj, rfl⟩)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨j, hj, rfl⟩)
        · rintro (rfl | (h | h) | ⟨j, hj, rfl⟩)
          · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨j, Or.inr hj, rfl⟩
      have hι'_of (t : T) : ι' (AdjoinRoot.of gA t) = AdjoinRoot.of (gA.map ι) (ι t) :=
        AdjoinRoot.lift_of _
      have hι'_root : ι' (AdjoinRoot.root gA) = AdjoinRoot.root (gA.map ι) :=
        AdjoinRoot.lift_root _
      have hcomp_of (t : T) : (ψ'.comp ι') (AdjoinRoot.of gA t) = (ψ.comp ι) t := by
        rw [RingHom.comp_apply, hι'_of]
        exact AdjoinRoot.lift_of _
      have hcomp_root : (ψ'.comp ι') (AdjoinRoot.root gA) = MvPowerSeries.X i := by
        rw [RingHom.comp_apply, hι'_root, hψ'_root]
      rw [hset_eq]
      refine le_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        induction z using AdjoinRoot.induction_on with
        | ih q =>
          induction q using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ =>
            rw [map_add, map_add]
            exact add_mem h₁ h₂
          | monomial n t =>
            have h1 : (ψ'.comp ι') (AdjoinRoot.mk gA (Polynomial.monomial n t)) =
                (ψ.comp ι) t * (MvPowerSeries.X i) ^ n := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul, map_pow, hcomp_of, hcomp_root]
            rw [h1]
            have ht_mem : (ψ.comp ι) t ∈ Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
                Set.range (fun g : R ↦ g ^ p) ∪ MvPowerSeries.X '' {j : Fin D | j ∈ l}) := by
              rw [← SetLike.mem_coe, ← hrange]
              exact ⟨t, rfl⟩
            exact mul_mem (Subring.closure_mono (Set.subset_insert _ _) ht_mem)
              (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) n)
      · rw [Subring.closure_le]
        rintro x (rfl | hx)
        · exact ⟨AdjoinRoot.root gA, hcomp_root⟩
        · have hsub : (MvPowerSeries.C '' (K' : Set κ) ∪ Set.range (fun g : R ↦ g ^ p) ∪
              MvPowerSeries.X '' {j : Fin D | j ∈ l}) ⊆ Set.range (ψ.comp ι) := by
            rw [hrange]
            exact Subring.subset_closure
          obtain ⟨t, rfl⟩ := hsub hx
          exact ⟨AdjoinRoot.of gA t, hcomp_of t⟩
    exact ⟨T', inferInstance, TR', inferInstance, ι', ψ', hι'_flat, hι'_inj, hψ'_inj,
      ⟨b', fun η' ↦ Module.Basis.mk_apply hli' hsp' η'⟩, hrange'⟩

/-- **Flatness of `p`-Power Subrings in `MvPowerSeries (Fin D) κ`**: Let `κ` be a field of prime
characteristic `p`, `K'` a subfield of `κ` containing `κ^p`, `S ⊆ Fin D`, and
`Φ : B →+* MvPowerSeries (Fin D) κ` an injective ring homomorphism whose range is the subring
generated by `C '' K'`, `p`-th powers of series, and `{X i | i ∈ S}`. Then `Φ` is flat. -/
theorem flat_of_injective_range_eq_mvPowerSeriesSubring
    {κ B : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (D : ℕ)
    (K' : Subfield κ) (hFK' : (frobenius κ p).fieldRange ≤ K')
    (S : Finset (Fin D)) [CommRing B] (Φ : B →+* MvPowerSeries (Fin D) κ)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_range : Set.range Φ =
      (Subring.closure (MvPowerSeries.C '' (K' : Set κ) ∪
        Set.range (fun g : MvPowerSeries (Fin D) κ ↦ g ^ p) ∪
        MvPowerSeries.X '' (S : Set (Fin D))) : Set (MvPowerSeries (Fin D) κ))) :
    Φ.Flat := by
  obtain ⟨T, _, TR, _, ι, ψ, hι_flat, hι_inj, hψ_inj, ⟨b, _⟩, hrange⟩ :=
    exists_flat_tower_mvPowerSeries p D K' hFK' S.toList S.nodup_toList
  have hψ_flat : ψ.Flat := by
    rw [RingHom.Flat]
    let : Algebra TR (MvPowerSeries (Fin D) κ) := ψ.toAlgebra
    have : Module.Free TR (MvPowerSeries (Fin D) κ) := Module.Free.of_basis b
    exact Module.Flat.of_free
  have hcomp_inj : Function.Injective (ψ.comp ι) := hψ_inj.comp hι_inj
  have hset : {i : Fin D | i ∈ S.toList} = (S : Set (Fin D)) := by ext i; simp [Finset.mem_toList]
  have hrange_eq : Set.range Φ = Set.range (ψ.comp ι) := hΦ_range.trans (hset ▸ hrange).symm
  choose eFun heFun using fun x : B ↦ show Φ x ∈ Set.range (ψ.comp ι) from hrange_eq ▸ ⟨x, rfl⟩
  let eHom : B →+* T :=
    { toFun := eFun
      map_one' := hcomp_inj (by rw [heFun, map_one, map_one])
      map_mul' := fun x y ↦ hcomp_inj (by rw [map_mul, heFun, heFun, heFun, map_mul])
      map_zero' := hcomp_inj (by rw [heFun, map_zero, map_zero])
      map_add' := fun x y ↦ hcomp_inj (by rw [map_add, heFun, heFun, heFun, map_add]) }
  have he_bij : Function.Bijective eFun :=
    ⟨fun x₁ x₂ h ↦ hΦ_inj (by rw [← heFun x₁, ← heFun x₂, h]), fun t ↦ by
      obtain ⟨x, hx⟩ : (ψ.comp ι) t ∈ Set.range Φ := hrange_eq.symm ▸ ⟨t, rfl⟩
      exact ⟨x, hcomp_inj ((heFun x).trans hx)⟩⟩
  let e : B ≃+* T := RingEquiv.ofBijective eHom he_bij
  rw [show Φ = (ψ.comp ι).comp e.toRingHom from RingHom.ext fun x ↦ (heFun x).symm]
  exact (RingHom.Flat.of_bijective e.bijective).comp (hι_flat.comp hψ_flat)

end FlatMvPowerSeriesSubring

end Algebra
