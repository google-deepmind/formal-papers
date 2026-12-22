module

public import PaperLib.AlgebraicGeometry.OpenImmersion.ChartOverlap
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousSubmonoid
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Logic.Small.Basic

import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Int
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Multigraded Projective Spectra (`MultigradedProj`)

Following Brenner--Schröer and Mayeux--Riche, this module constructs the multigraded projective
scheme $\mathrm{Proj}_{\mathcal{F}}(A)$ associated to an internally $\iota$-graded commutative
ring $(A, \mathcal{A})$ (for any additive commutative group $\iota$) and a family
$\mathcal{F} : \tau \to \mathrm{GoodPotionIngredient}(\mathcal{A})$ of good potion ingredients
over an index type $\tau$ satisfying `[Small.{max u v} τ]`, by gluing the affine charts
$\mathrm{Spec}\,\mathrm{Potion}(\mathcal{F}_i)$ along the overlaps
$\mathrm{Spec}\,\mathrm{Potion}(\mathcal{F}_i \vee \mathcal{F}_j)$ via `Scheme.GlueData`.

## Main declarations

- `GradedRing.HomogeneousSubmonoid.isLocalization_potion_sup_sup_mul`: for good potion ingredients
  `S, T, U`, `(S ⊔ T ⊔ U).Potion` is the localization of `S.Potion` away from the product
  `GoodPotionIngredient.awayElem S T * GoodPotionIngredient.awayElem S U`.
- `AlgebraicGeometry.MultigradedProj.glueData`: the `Scheme.GlueData` gluing the charts
  `Spec (.of (ℱ i).Potion)` along `Spec (.of (ℱ i ⊔ ℱ j).Potion)` for `[Small.{max u v} τ]`.
- `AlgebraicGeometry.MultigradedProj`: the glued scheme `(glueData ℱ).glued`.
- `AlgebraicGeometry.MultigradedProj.ι`, `AlgebraicGeometry.MultigradedProj.openCover`,
  `AlgebraicGeometry.MultigradedProj.ι_comp_of_le`,
  `AlgebraicGeometry.MultigradedProj.pullbackιIso`: chart open immersions, standard affine open
  cover, containment compatibility, and pairwise fiber product identification.
- `AlgebraicGeometry.MultigradedProj.toSpecZero`,
  `AlgebraicGeometry.MultigradedProj.ι_toSpecZero`,
  `AlgebraicGeometry.MultigradedProj.instOverSpecZero`: canonical structure morphism to
  `Spec (.of (ULift.{v, u} (𝒜 0)))`.
- `AlgebraicGeometry.MultigradedProj.sumOpenCoverHom`,
  `AlgebraicGeometry.MultigradedProj.sumOpenCoverHom_toSpecZero`: descent morphism
  `Spec (.of S_c.Potion) ⟶ MultigradedProj S_f` over `Spec (.of (ULift.{v, u} (𝒜 0)))` when
  `c = ∑ p, f p` for same-degree homogeneous elements.
- `AlgebraicGeometry.MultigradedProj.mvPolynomial_fin2_multigradedProj_witness`: nontrivial witness
  over `MvPolynomial (Fin 2) ℤ`.

## References

* A. Mayeux, *Projective blowups: a formal and multicentered proof*, arXiv:2609.28489 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open DirectSum SetLike
namespace GradedRing
namespace HomogeneousSubmonoid
section TripleOverlapLocalization
variable {ι A σ : Type*} [AddCommGroup ι] [DecidableEq ι] [CommRing A]
  [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜]

private lemma exists_pow_awayElem_eq_mul_of_mem (S T : GoodPotionIngredient 𝒜)
    {w : A} (hw : w ∈ T) {d du dv : ι} (hd : w ∈ 𝒜 d)
    {n : ℕ} {u₀ v₀ : A} (huS : u₀ ∈ S.toHomogeneousSubmonoid.saturation)
    (hvS : v₀ ∈ S.toHomogeneousSubmonoid.saturation)
    (hu : u₀ ∈ 𝒜 du) (hv : v₀ ∈ 𝒜 dv) (hdeg : n • d = du - dv) :
    let hwnv : w ^ n * v₀ ∈ 𝒜 du := by
      have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded n hd) hv
      rwa [hdeg, sub_add_cancel] at h
    let α : S.Potion := (equivSaturation S.toHomogeneousSubmonoid).symm
      (HomogeneousLocalization.mk ⟨du, ⟨w ^ n * v₀, hwnv⟩, ⟨u₀, hu⟩, huS⟩)
    ∃ (k : ℕ) (q : S.Potion), GoodPotionIngredient.awayElem S T ^ k = q * α := by
  intro hwnv α; let hST : S.toHomogeneousSubmonoid ≤ (S ⊔ T).toHomogeneousSubmonoid := le_sup_left
  let incl : S.Potion →+* (S ⊔ T).Potion := Potion.inclusion hST
  have hα_unit : IsUnit (incl α) := by
    have hinv_mem : w ^ n * v₀ ∈ (S ⊔ T).toHomogeneousSubmonoid.saturation :=
      mul_mem (pow_mem (le_saturation _ (le_sup_right (a := S.toHomogeneousSubmonoid) hw)) n)
        (saturation_mono hST hvS)
    have hsat_unit : IsUnit (equivSaturation (S ⊔ T).toHomogeneousSubmonoid (incl α)) := by
      refine isUnit_iff_exists_inv.mpr ⟨HomogeneousLocalization.mk
        ⟨du, ⟨u₀, hu⟩, ⟨w ^ n * v₀, hwnv⟩, hinv_mem⟩, ?_⟩
      have heq : equivSaturation (S ⊔ T).toHomogeneousSubmonoid (incl α) =
          HomogeneousLocalization.mk ⟨du, ⟨w ^ n * v₀, hwnv⟩, ⟨u₀, hu⟩,
            saturation_mono hST huS⟩ := by
        have hsat : Potion.inclusion (le_saturation S.toHomogeneousSubmonoid) α =
            HomogeneousLocalization.mk ⟨du, ⟨w ^ n * v₀, hwnv⟩, ⟨u₀, hu⟩, huS⟩ :=
          (equivSaturation S.toHomogeneousSubmonoid).apply_symm_apply _
        rw [equivSaturation_apply, Potion.inclusionₐ_apply, Potion.inclusion_inclusion,
          ← Potion.inclusion_inclusion (le_saturation S.toHomogeneousSubmonoid)
            (saturation_mono hST), hsat]; rfl
      rw [heq]; apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
        HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm (w ^ n * v₀) u₀]⟩
    simpa using hsat_unit.map (equivSaturation (S ⊔ T).toHomogeneousSubmonoid).symm.toRingHom
  obtain ⟨invα, hinvα⟩ := isUnit_iff_exists_inv.mp hα_unit
  let _ : Algebra S.Potion (S ⊔ T).Potion := incl.toAlgebra
  have _ : IsLocalization.Away (GoodPotionIngredient.awayElem S T) (S ⊔ T).Potion :=
    isLocalization_potion_sup S T
  obtain ⟨m, q, hmq⟩ := IsLocalization.Away.surj (GoodPotionIngredient.awayElem S T) invα
  have heq_ST : algebraMap S.Potion (S ⊔ T).Potion (GoodPotionIngredient.awayElem S T ^ m) =
      algebraMap S.Potion (S ⊔ T).Potion (q * α) := by
    change incl (GoodPotionIngredient.awayElem S T ^ m) = incl (q * α)
    have h1 : incl α * (invα * (algebraMap S.Potion (S ⊔ T).Potion
        (GoodPotionIngredient.awayElem S T)) ^ m) = incl α * algebraMap S.Potion _ q :=
      congr_arg (incl α * ·) (by simpa only [map_pow] using hmq)
    rw [← mul_assoc, hinvα, one_mul] at h1
    change incl (GoodPotionIngredient.awayElem S T) ^ m = incl α * incl q at h1
    rw [map_pow, map_mul, mul_comm (incl q) (incl α)]; exact h1
  obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq (GoodPotionIngredient.awayElem S T) heq_ST
  refine ⟨k + m, GoodPotionIngredient.awayElem S T ^ k * q, ?_⟩; rw [pow_add, hk]; ring

/-- For good potion ingredients `S, T, U`, `(S ⊔ T ⊔ U).Potion` is the localization of `S.Potion`
away from the product `GoodPotionIngredient.awayElem S T * GoodPotionIngredient.awayElem S U`. -/
theorem isLocalization_potion_sup_sup_mul (S T U : GoodPotionIngredient 𝒜) :
    @IsLocalization.Away S.Potion _
      (GoodPotionIngredient.awayElem S T * GoodPotionIngredient.awayElem S U)
      (S ⊔ T ⊔ U).Potion _
      (RingHom.toAlgebra (Potion.inclusion
        (le_sup_left.trans le_sup_left :
          S.toHomogeneousSubmonoid ≤ (S ⊔ T ⊔ U).toHomogeneousSubmonoid))) := by
  let gT := GoodPotionIngredient.awayElem S T; let gU := GoodPotionIngredient.awayElem S U
  let hST : S.toHomogeneousSubmonoid ≤ (S ⊔ T).toHomogeneousSubmonoid := le_sup_left
  let hSU : S.toHomogeneousSubmonoid ≤ (S ⊔ U).toHomogeneousSubmonoid := le_sup_left
  let hT_STU : (S ⊔ T).toHomogeneousSubmonoid ≤ (S ⊔ T ⊔ U).toHomogeneousSubmonoid := le_sup_left
  let hU_STU : (S ⊔ U).toHomogeneousSubmonoid ≤ (S ⊔ T ⊔ U).toHomogeneousSubmonoid :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  let hS_STU : S.toHomogeneousSubmonoid ≤ (S ⊔ T ⊔ U).toHomogeneousSubmonoid :=
    le_sup_left.trans le_sup_left
  let ι_STU : S.Potion →+* (S ⊔ T ⊔ U).Potion := Potion.inclusion hS_STU
  let _ := ι_STU.toAlgebra; change IsLocalization.Away (gT * gU) (S ⊔ T ⊔ U).Potion
  apply IsLocalization.Away.mk
  · have hgT_unit : IsUnit (Potion.inclusion hS_STU gT) := by
      have hu : IsUnit (Potion.inclusion hST gT) := by
        let _ : Algebra S.Potion (S ⊔ T).Potion := (Potion.inclusion hST).toAlgebra
        have _ : IsLocalization.Away gT (S ⊔ T).Potion := isLocalization_potion_sup S T
        exact IsLocalization.Away.algebraMap_isUnit gT
      simpa [Potion.inclusion_inclusion] using hu.map (Potion.inclusion hT_STU)
    have hgU_unit : IsUnit (Potion.inclusion hS_STU gU) := by
      have hu : IsUnit (Potion.inclusion hSU gU) := by
        let _ : Algebra S.Potion (S ⊔ U).Potion := (Potion.inclusion hSU).toAlgebra
        have _ : IsLocalization.Away gU (S ⊔ U).Potion := isLocalization_potion_sup S U
        exact IsLocalization.Away.algebraMap_isUnit gU
      simpa [Potion.inclusion_inclusion] using hu.map (Potion.inclusion hU_STU)
    simpa [RingHom.algebraMap_toAlgebra, map_mul] using hgT_unit.mul hgU_unit
  · intro z
    by_cases h0 : (0 : A) ∈ (S ⊔ T ⊔ U).toHomogeneousSubmonoid.toSubmonoid
    · have := HomogeneousLocalization.subsingleton 𝒜 h0; exact ⟨0, 0, Subsingleton.elim _ _⟩
    obtain ⟨⟨dz, nz, denz, hdenz⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    have hdenz0 : (denz : A) ∈ (S ⊔ T ⊔ U).toHomogeneousSubmonoid.toSubmonoid := hdenz
    have hdenz' : (denz : A) ∈ ((S.toHomogeneousSubmonoid.toSubmonoid ⊔
        T.toHomogeneousSubmonoid.toSubmonoid) ⊔ U.toHomogeneousSubmonoid.toSubmonoid) := hdenz
    rw [Submonoid.mem_sup] at hdenz'; obtain ⟨st, hst, wU, hwU, hstwU⟩ := hdenz'
    rw [Submonoid.mem_sup] at hst; obtain ⟨s, hs, wT, hwT, hsT⟩ := hst
    have hsw : s * wT * wU = (denz : A) := by rw [hsT, hstwU]
    obtain ⟨ds, hds⟩ := S.isHomogeneous s hs; obtain ⟨dT, hdT⟩ := T.isHomogeneous wT hwT
    obtain ⟨dU, hdU⟩ := U.isHomogeneous wU hwU
    have hdz : dz = ds + dT + dU := DirectSum.degree_eq_of_mem_mem 𝒜 denz.property
      (hsw ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded hds hdT) hdU) (fun h ↦ h0 (h ▸ hdenz0))
    obtain ⟨n, hn, hrel⟩ := S.relevant dU
    obtain ⟨u₀, huS, v₀, hvS, du, dv, hu, hv, hdeg⟩ :=
      (mem_addSubgroupClosure_degSet_saturation_iff S.toHomogeneousSubmonoid (n • dU)).mp hrel
    have hndU_du : n • dU + dv = du := by rw [hdeg, sub_add_cancel]
    have hnumT_deg : dz + (n - 1) • dU + dv = ds + dT + du := by
      have h1 : 1 • dU + (n - 1) • dU = n • dU := by rw [← add_nsmul, Nat.add_sub_of_le hn]
      rw [hdz]; calc ds + dT + dU + (n - 1) • dU + dv
          = ds + dT + (1 • dU + (n - 1) • dU + dv) := by simp only [one_nsmul]; abel
        _ = ds + dT + du := by rw [h1, hndU_du]
    have hnumT_mem : (nz : A) * wU ^ (n - 1) * v₀ ∈ 𝒜 (ds + dT + du) := hnumT_deg ▸
      SetLike.mul_mem_graded
        (SetLike.mul_mem_graded nz.property (SetLike.pow_mem_graded (n - 1) hdU)) hv
    have hdenT_mem : s * wT * u₀ ∈ 𝒜 (ds + dT + du) :=
      SetLike.mul_mem_graded (SetLike.mul_mem_graded hds hdT) hu
    have hdenT_sat : s * wT * u₀ ∈ (S ⊔ T).toHomogeneousSubmonoid.saturation :=
      mul_mem (mul_mem (le_saturation _ (le_sup_left (b := T.toHomogeneousSubmonoid) hs))
        (le_saturation _ (le_sup_right (a := S.toHomogeneousSubmonoid) hwT)))
        (saturation_mono hST huS)
    have hdenU_mem : wU ^ n * v₀ ∈ 𝒜 du :=
      hndU_du ▸ SetLike.mul_mem_graded (SetLike.pow_mem_graded n hdU) hv
    have hdenU_sat : wU ^ n * v₀ ∈ (S ⊔ U).toHomogeneousSubmonoid.saturation :=
      mul_mem (pow_mem (le_saturation _ (le_sup_right (a := S.toHomogeneousSubmonoid) hwU)) n)
        (saturation_mono hSU hvS)
    let yT_sat : (S ⊔ T).toHomogeneousSubmonoid.saturation.Potion := HomogeneousLocalization.mk
      ⟨ds + dT + du, ⟨_, hnumT_mem⟩, ⟨_, hdenT_mem⟩, hdenT_sat⟩
    let yU_sat : (S ⊔ U).toHomogeneousSubmonoid.saturation.Potion := HomogeneousLocalization.mk
      ⟨du, ⟨u₀, hu⟩, ⟨_, hdenU_mem⟩, hdenU_sat⟩
    let yT : (S ⊔ T).Potion := (equivSaturation (S ⊔ T).toHomogeneousSubmonoid).symm yT_sat
    let yU : (S ⊔ U).Potion := (equivSaturation (S ⊔ U).toHomogeneousSubmonoid).symm yU_sat
    have hyTU : Potion.inclusion hT_STU yT * Potion.inclusion hU_STU yU =
        HomogeneousLocalization.mk ⟨dz, nz, denz, hdenz⟩ := by
      apply (equivSaturation (S ⊔ T ⊔ U).toHomogeneousSubmonoid).injective; rw [map_mul]
      have hsat_incl : ∀ {W : GoodPotionIngredient 𝒜} (hW : (S ⊔ W).toHomogeneousSubmonoid ≤
          (S ⊔ T ⊔ U).toHomogeneousSubmonoid)
          (y_sat : (S ⊔ W).toHomogeneousSubmonoid.saturation.Potion),
          equivSaturation (S ⊔ T ⊔ U).toHomogeneousSubmonoid (Potion.inclusion hW
            ((equivSaturation (S ⊔ W).toHomogeneousSubmonoid).symm y_sat)) =
          Potion.inclusion (saturation_mono hW) y_sat := fun {W} hW y_sat ↦ by
        have hsat : Potion.inclusion (le_saturation (S ⊔ W).toHomogeneousSubmonoid)
            ((equivSaturation (S ⊔ W).toHomogeneousSubmonoid).symm y_sat) = y_sat :=
          (equivSaturation (S ⊔ W).toHomogeneousSubmonoid).apply_symm_apply y_sat
        rw [equivSaturation_apply, Potion.inclusionₐ_apply, Potion.inclusion_inclusion,
          ← Potion.inclusion_inclusion (le_saturation _) (saturation_mono hW), hsat]
      rw [hsat_incl hT_STU yT_sat, hsat_incl hU_STU yU_sat, equivSaturation_apply,
        Potion.inclusionₐ_apply]
      apply HomogeneousLocalization.val_injective
      simp only [HomogeneousLocalization.val_mul, Potion.inclusion_mk,
        HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists, yT_sat, yU_sat]
      refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      have hwUn : wU ^ n = wU * wU ^ (n - 1) := by
        conv_lhs => rw [← Nat.add_sub_of_le hn, pow_add, pow_one]
      rw [← hsw, hwUn]; ring
    have hsurjT : ∃ (mT : ℕ) (aT : S.Potion),
        yT * Potion.inclusion hST gT ^ mT = Potion.inclusion hST aT := by
      let _ : Algebra S.Potion (S ⊔ T).Potion := (Potion.inclusion hST).toAlgebra
      have _ : IsLocalization.Away gT (S ⊔ T).Potion := isLocalization_potion_sup S T
      simpa [RingHom.algebraMap_toAlgebra, map_pow] using IsLocalization.Away.surj gT yT
    have hsurjU : ∃ (mU : ℕ) (aU : S.Potion),
        yU * Potion.inclusion hSU gU ^ mU = Potion.inclusion hSU aU := by
      let _ : Algebra S.Potion (S ⊔ U).Potion := (Potion.inclusion hSU).toAlgebra
      have _ : IsLocalization.Away gU (S ⊔ U).Potion := isLocalization_potion_sup S U
      simpa [RingHom.algebraMap_toAlgebra, map_pow] using IsLocalization.Away.surj gU yU
    obtain ⟨mT, aT, haT⟩ := hsurjT; obtain ⟨mU, aU, haU⟩ := hsurjU
    refine ⟨mT + mU, aT * aU * gT ^ mU * gU ^ mT, ?_⟩
    have haT' : Potion.inclusion hT_STU yT * Potion.inclusion hS_STU gT ^ mT =
        Potion.inclusion hS_STU aT := by
      have := congr_arg (Potion.inclusion hT_STU) haT
      simpa [map_mul, map_pow, Potion.inclusion_inclusion] using this
    have haU' : Potion.inclusion hU_STU yU * Potion.inclusion hS_STU gU ^ mU =
        Potion.inclusion hS_STU aU := by
      have := congr_arg (Potion.inclusion hU_STU) haU
      simpa [map_mul, map_pow, Potion.inclusion_inclusion] using this
    simp only [RingHom.algebraMap_toAlgebra, ← hyTU, map_mul, map_pow]
    calc (Potion.inclusion hT_STU yT * Potion.inclusion hU_STU yU) *
          (ι_STU gT * ι_STU gU) ^ (mT + mU)
        = (Potion.inclusion hT_STU yT * Potion.inclusion hS_STU gT ^ mT) *
            (Potion.inclusion hU_STU yU * Potion.inclusion hS_STU gU ^ mU) *
            (ι_STU gT ^ mU * ι_STU gU ^ mT) := by rw [pow_add, mul_pow, mul_pow]; ring
      _ = ι_STU aT * ι_STU aU * (ι_STU gT ^ mU * ι_STU gU ^ mT) := by rw [haT', haU']
      _ = ι_STU aT * ι_STU aU * ι_STU gT ^ mU * ι_STU gU ^ mT := by ring
  · intro a b hab
    obtain ⟨ca, rfl⟩ := HomogeneousLocalization.mk_surjective a
    obtain ⟨cb, rfl⟩ := HomogeneousLocalization.mk_surjective b
    have hab' := congr_arg HomogeneousLocalization.val hab
    simp only [RingHom.algebraMap_toAlgebra, ι_STU, Potion.inclusion_mk,
      HomogeneousLocalization.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hab'
    obtain ⟨⟨c, hc⟩, hceq⟩ := hab'
    have hc' : c ∈ ((S.toHomogeneousSubmonoid.toSubmonoid ⊔
        T.toHomogeneousSubmonoid.toSubmonoid) ⊔ U.toHomogeneousSubmonoid.toSubmonoid) := hc
    rw [Submonoid.mem_sup] at hc'; obtain ⟨st, hst, wU, hwU, hstwU⟩ := hc'
    rw [Submonoid.mem_sup] at hst; obtain ⟨s, hs, wT, hwT, hsT⟩ := hst
    have hsw : s * wT * wU = c := by rw [hsT, hstwU]
    obtain ⟨dT, hdT⟩ := T.isHomogeneous wT hwT; obtain ⟨dU, hdU⟩ := U.isHomogeneous wU hwU
    obtain ⟨nT, hnT, hrelT⟩ := S.relevant dT
    obtain ⟨uT, huTS, vT, hvTS, duT, dvT, huT, hvT, hdegT⟩ :=
      (mem_addSubgroupClosure_degSet_saturation_iff S.toHomogeneousSubmonoid (nT • dT)).mp hrelT
    obtain ⟨nU, hnU, hrelU⟩ := S.relevant dU
    obtain ⟨uU, huUS, vU, hvUS, duU, dvU, huU, hvU, hdegU⟩ :=
      (mem_addSubgroupClosure_degSet_saturation_iff S.toHomogeneousSubmonoid (nU • dU)).mp hrelU
    have hwnT : wT ^ nT * vT ∈ 𝒜 duT := by
      have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded nT hdT) hvT
      rwa [hdegT, sub_add_cancel] at h
    have hwnU : wU ^ nU * vU ∈ 𝒜 duU := by
      have h := SetLike.mul_mem_graded (SetLike.pow_mem_graded nU hdU) hvU
      rwa [hdegU, sub_add_cancel] at h
    let αT : S.Potion := (equivSaturation S.toHomogeneousSubmonoid).symm
      (HomogeneousLocalization.mk ⟨duT, ⟨wT ^ nT * vT, hwnT⟩, ⟨uT, huT⟩, huTS⟩)
    let αU : S.Potion := (equivSaturation S.toHomogeneousSubmonoid).symm
      (HomogeneousLocalization.mk ⟨duU, ⟨wU ^ nU * vU, hwnU⟩, ⟨uU, huU⟩, huUS⟩)
    obtain ⟨kT, qT, hqT⟩ := exists_pow_awayElem_eq_mul_of_mem S T hwT hdT huTS hvTS huT hvT hdegT
    obtain ⟨kU, qU, hqU⟩ := exists_pow_awayElem_eq_mul_of_mem S U hwU hdU huUS hvUS huU hvU hdegU
    have hα_eq : αT * αU * HomogeneousLocalization.mk ca =
        αT * αU * HomogeneousLocalization.mk cb := by
      apply (equivSaturation S.toHomogeneousSubmonoid).injective
      simp only [map_mul, equivSaturation_apply, Potion.inclusionₐ_apply]
      have hαT' : Potion.inclusion (le_saturation S.toHomogeneousSubmonoid) αT =
          HomogeneousLocalization.mk ⟨duT, ⟨wT ^ nT * vT, hwnT⟩, ⟨uT, huT⟩, huTS⟩ :=
        (equivSaturation S.toHomogeneousSubmonoid).apply_symm_apply _
      have hαU' : Potion.inclusion (le_saturation S.toHomogeneousSubmonoid) αU =
          HomogeneousLocalization.mk ⟨duU, ⟨wU ^ nU * vU, hwnU⟩, ⟨uU, huU⟩, huUS⟩ :=
        (equivSaturation S.toHomogeneousSubmonoid).apply_symm_apply _
      rw [hαT', hαU']; apply HomogeneousLocalization.val_injective
      simp only [Potion.inclusion_mk, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      refine ⟨⟨s, le_saturation _ hs⟩, ?_⟩; simp only [Submonoid.coe_mul] at hceq ⊢
      have hwTn : wT ^ nT = wT ^ (nT - 1) * wT := by
        conv_lhs => rw [← Nat.sub_add_cancel hnT, pow_add, pow_one]
      have hwUn : wU ^ nU = wU ^ (nU - 1) * wU := by
        conv_lhs => rw [← Nat.sub_add_cancel hnU, pow_add, pow_one]
      have hl : ∀ d' n' : A, s * ((uT * uU * d') * (wT ^ nT * vT * (wU ^ nU * vU) * n')) =
          (uT * uU * vT * vU * wT ^ (nT - 1) * wU ^ (nU - 1)) * (c * (d' * n')) := fun _ _ ↦ by
        rw [← hsw, hwTn, hwUn]; ring
      rw [hl (cb.den : A) (ca.num : A), hl (ca.den : A) (cb.num : A), hceq]
    refine ⟨kT + kU, ?_⟩
    have hpow : (gT * gU) ^ (kT + kU) = (qT * qU * gT ^ kU * gU ^ kT) * (αT * αU) := by
      calc (gT * gU) ^ (kT + kU)
          = (gT ^ kT * gU ^ kU) * (gT ^ kU * gU ^ kT) := by rw [pow_add, mul_pow, mul_pow]; ring
        _ = (qT * αT * (qU * αU)) * (gT ^ kU * gU ^ kT) := by rw [← hqT, ← hqU]
        _ = (qT * qU * gT ^ kU * gU ^ kT) * (αT * αU) := by ring
    calc (gT * gU) ^ (kT + kU) * HomogeneousLocalization.mk ca
        = (qT * qU * gT ^ kU * gU ^ kT) * (αT * αU * HomogeneousLocalization.mk ca) := by
          rw [hpow, mul_assoc]
      _ = (qT * qU * gT ^ kU * gU ^ kT) * (αT * αU * HomogeneousLocalization.mk cb) := by
          rw [hα_eq]
      _ = (gT * gU) ^ (kT + kU) * HomogeneousLocalization.mk cb := by rw [← mul_assoc, ← hpow]

end TripleOverlapLocalization
end HomogeneousSubmonoid
end GradedRing

namespace AlgebraicGeometry
open CategoryTheory Limits TopologicalSpace GradedRing HomogeneousSubmonoid
universe u v w w'
section MultigradedProjGlue
variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ι → σ} [GradedRing 𝒜]
namespace MultigradedProj

private lemma glueT_comp_glueF {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j : τ) :
    Spec.map (CommRingCat.ofHom (Potion.equivOfEq
        (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
          (sup_comm (a := ℱ j) (b := ℱ i))) :
        (ℱ j ⊔ ℱ i).Potion →+* (ℱ i ⊔ ℱ j).Potion)) ≫
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ j ⊔ ℱ i).toHomogeneousSubmonoid))) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_right : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom, Potion.inclusion_comp]

/-- Inside the chart at `i`, the pairwise overlaps with `j` and `k` have fiber product
isomorphic to `Spec (.of (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion)`. -/
theorem tripleIsPullback {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid ≤
          (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid)))) := by
  let R := (ℱ i).Potion; let S := (ℱ i ⊔ ℱ j).Potion
  let S' := (ℱ i ⊔ ℱ k).Potion; let P := (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion
  let _ : Algebra R S := (Potion.inclusion
    (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid)).toAlgebra
  let _ : Algebra R S' := (Potion.inclusion
    (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid)).toAlgebra
  let _ : Algebra R P := (Potion.inclusion
    (le_sup_left.trans le_sup_left :
      (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid)).toAlgebra
  let gij := GoodPotionIngredient.awayElem (ℱ i) (ℱ j)
  let gik := GoodPotionIngredient.awayElem (ℱ i) (ℱ k)
  have _ : IsLocalization.Away gij S := isLocalization_potion_sup (ℱ i) (ℱ j)
  have _ : IsLocalization.Away gik S' := isLocalization_potion_sup (ℱ i) (ℱ k)
  have _ : IsLocalization.Away (gij * gik) P :=
    isLocalization_potion_sup_sup_mul (ℱ i) (ℱ j) (ℱ k)
  have hR : (IsLocalization.Away.awayToAwayRight gij gik : S →+* P) =
      Potion.inclusion (le_sup_left : (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid ≤
        (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid) := by
    apply IsLocalization.ringHom_ext (.powers gij); ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    dsimp only [R, S, P]
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, Potion.inclusion_inclusion]
  have hL : (IsLocalization.Away.awayToAwayLeft gik gij : S' →+* P) =
      Potion.inclusion (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
        (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid) := by
    apply IsLocalization.ringHom_ext (.powers gik); ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    dsimp only [R, S', P]
    rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra, Potion.inclusion_inclusion]
  have hpb := isPullback_specLocalizationAway_mul S S' P gij gik
  rw [show specAwayToAwayRightHom S P gij gik = Spec.map (CommRingCat.ofHom (Potion.inclusion
      (le_sup_left : (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid ≤
        (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) by rw [specAwayToAwayRightHom_def, hR],
    show specAwayToAwayLeftHom S' P gij gik = Spec.map (CommRingCat.ofHom (Potion.inclusion
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
        (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) by
      rw [specAwayToAwayLeftHom_def, hL]] at hpb
  exact hpb

/-- The map `Spec (.of (S ⊔ T).Potion) ⟶ Spec (.of S.Potion)` induced by inclusion is an open
immersion for any good potion ingredients `S, T`. -/
theorem isOpenImmersion_sup_left (S T : GoodPotionIngredient 𝒜) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Potion.inclusion
      (le_sup_left : S.toHomogeneousSubmonoid ≤ (S ⊔ T).toHomogeneousSubmonoid)))) := by
  let _ : Algebra S.Potion (S ⊔ T).Potion := (Potion.inclusion le_sup_left).toAlgebra
  have _ := isLocalization_potion_sup S T
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization (GoodPotionIngredient.awayElem S T)

/-- Canonical scheme isomorphism identifying the fiber product of `f i j` and `f i k` with
`Spec (.of (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion)`. -/
noncomputable def tripleIso {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ) :
    have _ := isOpenImmersion_sup_left (ℱ i) (ℱ j)
    pullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid)))) ≅
      Spec (.of (ℱ i ⊔ ℱ j ⊔ ℱ k).Potion) :=
  have _ := isOpenImmersion_sup_left (ℱ i) (ℱ j); (tripleIsPullback ℱ i j k).isoPullback.symm

@[reassoc (attr := simp)]
theorem tripleIso_inv_fst {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ)
    [HasPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid))))] :
    (tripleIso ℱ i j k).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid ≤
          (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) := by
  have _ := isOpenImmersion_sup_left (ℱ i) (ℱ j)
  exact (tripleIsPullback ℱ i j k).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem tripleIso_inv_snd {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ)
    [HasPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid))))] :
    (tripleIso ℱ i j k).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) := by
  have _ := isOpenImmersion_sup_left (ℱ i) (ℱ j)
  exact (tripleIsPullback ℱ i j k).isoPullback_hom_snd

@[reassoc (attr := simp)]
theorem tripleIso_hom_left {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ)
    [HasPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid))))] :
    (tripleIso ℱ i j k).hom ≫ Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid ≤
          (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) =
      pullback.fst _ _ := by rw [← tripleIso_inv_fst ℱ i j k, Iso.hom_inv_id_assoc]

@[reassoc (attr := simp)]
theorem tripleIso_hom_right {τ : Type w} (ℱ : τ → GoodPotionIngredient 𝒜) (i j k : τ)
    [HasPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid))))] :
    (tripleIso ℱ i j k).hom ≫ Spec.map (CommRingCat.ofHom (Potion.inclusion
        (sup_le (le_sup_left.trans le_sup_left) le_sup_right :
          (ℱ i ⊔ ℱ k).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j ⊔ ℱ k).toHomogeneousSubmonoid))) =
      pullback.snd _ _ := by rw [← tripleIso_inv_snd ℱ i j k, Iso.hom_inv_id_assoc]

/-- Scheme gluing data associated to a family of good potion ingredients `ℱ` indexed by a
small type `τ`. -/
noncomputable def glueData {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) : Scheme.GlueData.{max u v} :=
  let ℱ' : Shrink.{max u v} τ → GoodPotionIngredient 𝒜 :=
    fun i ↦ ℱ ((equivShrink.{max u v} τ).symm i)
  { J := Shrink.{max u v} τ
    U i := Spec (.of (ℱ' i).Potion)
    V p := Spec (.of (ℱ' p.1 ⊔ ℱ' p.2).Potion)
    f i j := Spec.map (CommRingCat.ofHom (Potion.inclusion
      (le_sup_left : (ℱ' i).toHomogeneousSubmonoid ≤ (ℱ' i ⊔ ℱ' j).toHomogeneousSubmonoid)))
    f_mono i j := have _ := isOpenImmersion_sup_left (ℱ' i) (ℱ' j); inferInstance
    f_hasPullback i j k := have _ := isOpenImmersion_sup_left (ℱ' i) (ℱ' j); inferInstance
    f_id i := by
      have heq : (ℱ' i ⊔ ℱ' i).toHomogeneousSubmonoid = (ℱ' i).toHomogeneousSubmonoid :=
        congrArg GoodPotionIngredient.toHomogeneousSubmonoid (sup_idem (a := ℱ' i))
      have hring : Potion.inclusion
          (le_sup_left : (ℱ' i).toHomogeneousSubmonoid ≤ (ℱ' i ⊔ ℱ' i).toHomogeneousSubmonoid) =
          (Potion.equivOfEq heq.symm : (ℱ' i).Potion →+* (ℱ' i ⊔ ℱ' i).Potion) := by
        rw [Potion.equivOfEq_toRingHom]
      have _ : IsIso (CommRingCat.ofHom
          (Potion.equivOfEq heq.symm : (ℱ' i).Potion →+* (ℱ' i ⊔ ℱ' i).Potion)) :=
        ⟨⟨CommRingCat.ofHom (Potion.equivOfEq heq : _ →+* _),
          by ext x; simp [Potion.inclusion_inclusion],
          by ext x; simp [Potion.inclusion_inclusion]⟩⟩
      change IsIso (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ' i).toHomogeneousSubmonoid ≤ (ℱ' i ⊔ ℱ' i).toHomogeneousSubmonoid))))
      rw [hring]; infer_instance
    t i j := Spec.map (CommRingCat.ofHom (Potion.equivOfEq
      (congrArg GoodPotionIngredient.toHomogeneousSubmonoid (sup_comm (a := ℱ' j) (b := ℱ' i))) :
      (ℱ' j ⊔ ℱ' i).Potion →+* (ℱ' i ⊔ ℱ' j).Potion))
    t_id i := by
      dsimp only
      rw [Potion.equivOfEq_toRingHom, Potion.inclusion_id, CommRingCat.ofHom_id, Spec.map_id]
    t' i j k :=
      (tripleIso ℱ' i j k).hom ≫
        Spec.map (CommRingCat.ofHom (Potion.equivOfEq
          ((sup_comm ((ℱ' j ⊔ ℱ' k).toHomogeneousSubmonoid) (ℱ' i).toHomogeneousSubmonoid).trans
            (sup_assoc _ _ _).symm) : _ →+* _)) ≫
        (tripleIso ℱ' j k i).inv
    t_fac i j k := by
      have _ := isOpenImmersion_sup_left (ℱ' i) (ℱ' j)
      have _ := isOpenImmersion_sup_left (ℱ' j) (ℱ' k)
      simp only [Category.assoc, tripleIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rw [← tripleIso_hom_left ℱ' i j k]
      simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Potion.equivOfEq_toRingHom, Potion.inclusion_comp]
    cocycle i j k := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom, Potion.equivOfEq_toRingHom,
        Potion.equivOfEq_toRingHom, Potion.inclusion_comp, Potion.inclusion_comp,
        Potion.inclusion_id, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, Iso.hom_inv_id]
    f_open i j := isOpenImmersion_sup_left (ℱ' i) (ℱ' j) }

@[simp] theorem glueData_J {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜) :
    (glueData ℱ).J = Shrink.{max u v} τ := rfl

@[simp] theorem glueData_U {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜)
    (i : Shrink.{max u v} τ) :
    (glueData ℱ).U i = Spec (.of (ℱ ((equivShrink.{max u v} τ).symm i)).Potion) := rfl

@[simp] theorem glueData_V {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜)
    (p : Shrink.{max u v} τ × Shrink.{max u v} τ) :
    (glueData ℱ).V p =
      Spec (.of (ℱ ((equivShrink.{max u v} τ).symm p.1) ⊔
        ℱ ((equivShrink.{max u v} τ).symm p.2)).Potion) := rfl

theorem glueData_f {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜)
    (i j : Shrink.{max u v} τ) :
    (glueData ℱ).f i j = Spec.map (CommRingCat.ofHom (Potion.inclusion
      (le_sup_left : (ℱ ((equivShrink.{max u v} τ).symm i)).toHomogeneousSubmonoid ≤
        (ℱ ((equivShrink.{max u v} τ).symm i) ⊔
          ℱ ((equivShrink.{max u v} τ).symm j)).toHomogeneousSubmonoid))) := rfl

theorem glueData_t {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜)
    (i j : Shrink.{max u v} τ) :
    (glueData ℱ).t i j = Spec.map (CommRingCat.ofHom (Potion.equivOfEq
      (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
        (sup_comm (a := ℱ ((equivShrink.{max u v} τ).symm j))
          (b := ℱ ((equivShrink.{max u v} τ).symm i)))) :
      (ℱ ((equivShrink.{max u v} τ).symm j) ⊔
        ℱ ((equivShrink.{max u v} τ).symm i)).Potion →+*
      (ℱ ((equivShrink.{max u v} τ).symm i) ⊔
        ℱ ((equivShrink.{max u v} τ).symm j)).Potion)) := rfl

end MultigradedProj
end MultigradedProjGlue

/-- The multigraded projective scheme $\mathrm{Proj}_{\mathcal{F}}(A)$ obtained by gluing the
affine charts $\mathrm{Spec}\,\mathrm{Potion}(\mathcal{F}_i)$ along a family
$\mathcal{F} : \tau \to \mathrm{GoodPotionIngredient}(\mathcal{A})$ with `[Small.{max u v} τ]`. -/
noncomputable def MultigradedProj {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) : Scheme.{max u v} :=
  (MultigradedProj.glueData ℱ).glued

namespace MultigradedProj

private lemma spec_equivOfEq_comp_id {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {S T : HomogeneousSubmonoid 𝒜} (h : S = T) :
    Spec.map (CommRingCat.ofHom (Potion.equivOfEq h : S.Potion →+* T.Potion)) ≫
      Spec.map (CommRingCat.ofHom (Potion.equivOfEq h.symm : T.Potion →+* S.Potion)) = 𝟙 _ := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
    Potion.equivOfEq_toRingHom, Potion.inclusion_comp, Potion.inclusion_id,
    CommRingCat.ofHom_id, Spec.map_id]

private noncomputable def specIsoOfEq {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {S T : HomogeneousSubmonoid 𝒜} (h : T = S) :
    Spec (.of S.Potion) ≅ Spec (.of T.Potion) where
  hom := Spec.map (CommRingCat.ofHom (Potion.equivOfEq h : T.Potion →+* S.Potion))
  inv := Spec.map (CommRingCat.ofHom (Potion.equivOfEq h.symm : S.Potion →+* T.Potion))
  hom_inv_id := spec_equivOfEq_comp_id h
  inv_hom_id := spec_equivOfEq_comp_id h.symm

private noncomputable def shrinkIso' {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) (i : τ) :
    Spec (.of (ℱ i).Potion) ≅
      Spec (.of (ℱ ((equivShrink.{max u v} τ).symm (equivShrink.{max u v} τ i))).Potion) :=
  specIsoOfEq (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
    (congrArg ℱ ((equivShrink.{max u v} τ).symm_apply_apply i)))

private noncomputable def shrinkSupIso' {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) (i j : τ) :
    Spec (.of (ℱ ((equivShrink.{max u v} τ).symm (equivShrink.{max u v} τ i)) ⊔
        ℱ ((equivShrink.{max u v} τ).symm (equivShrink.{max u v} τ j))).Potion) ≅
      Spec (.of (ℱ i ⊔ ℱ j).Potion) :=
  let eτ := equivShrink.{max u v} τ
  specIsoOfEq (congrArg GoodPotionIngredient.toHomogeneousSubmonoid
    (congrArg₂ (fun a b ↦ ℱ a ⊔ ℱ b) (eτ.symm_apply_apply i).symm (eτ.symm_apply_apply j).symm))

/-- The canonical open immersion of the `i`-th affine chart `Spec (.of (ℱ i).Potion)` into
`MultigradedProj ℱ`. -/
@[no_expose]
noncomputable def ι {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) (i : τ) : Spec (.of (ℱ i).Potion) ⟶ MultigradedProj ℱ :=
  (shrinkIso' ℱ i).hom ≫ (glueData ℱ).ι (equivShrink.{max u v} τ i)

section MultigradedProjProps

variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ι → σ} [GradedRing 𝒜]
variable {τ : Type w} [Small.{max u v} τ] (ℱ : τ → GoodPotionIngredient 𝒜)

instance instIsOpenImmersionι (i : τ) : IsOpenImmersion (MultigradedProj.ι ℱ i) := by
  dsimp only [MultigradedProj.ι]
  have h1 : IsOpenImmersion (shrinkIso' ℱ i).hom := inferInstance
  have h2 : IsOpenImmersion ((glueData ℱ).ι (equivShrink.{max u v} τ i)) :=
    Scheme.GlueData.ι_isOpenImmersion (glueData ℱ) (equivShrink.{max u v} τ i)
  exact @IsOpenImmersion.comp _ _ _ (shrinkIso' ℱ i).hom
    ((glueData ℱ).ι (equivShrink.{max u v} τ i)) h1 h2

private lemma ι_glueData_cast {j₁ j₂ : Shrink.{max u v} τ} (h : j₁ = j₂)
    (y : (glueData ℱ).U j₁) :
    ∃ y' : Spec (.of (ℱ ((equivShrink.{max u v} τ).symm j₂)).Potion),
      ((glueData ℱ).ι j₂ :
        Spec (.of (ℱ ((equivShrink.{max u v} τ).symm j₂)).Potion) ⟶ MultigradedProj ℱ) y' =
        (glueData ℱ).ι j₁ y := by
  subst h; exact ⟨y, rfl⟩

/-- The chart immersions `MultigradedProj.ι ℱ i` are jointly surjective on `MultigradedProj ℱ`. -/
theorem ι_jointly_surjective (x : MultigradedProj ℱ) :
    ∃ (i : τ) (y : Spec (.of (ℱ i).Potion)), MultigradedProj.ι ℱ i y = x := by
  obtain ⟨j, y', hy'⟩ := (glueData ℱ).ι_jointly_surjective x
  let eτ := equivShrink.{max u v} τ
  let i : τ := eτ.symm j
  obtain ⟨y'', hy''⟩ := ι_glueData_cast ℱ (eτ.apply_symm_apply j).symm y'
  refine ⟨i, (shrinkIso' ℱ i).inv y'', ?_⟩
  have hcomp : MultigradedProj.ι ℱ i ((shrinkIso' ℱ i).inv y'') =
      ((glueData ℱ).ι (eτ i) :
        Spec (.of (ℱ (eτ.symm (eτ i))).Potion) ⟶ MultigradedProj ℱ)
          ((shrinkIso' ℱ i).hom ((shrinkIso' ℱ i).inv y'')) := rfl
  rw [hcomp, Scheme.inv_hom_apply (shrinkIso' ℱ i) y'']
  exact hy''.trans hy'

/-- The canonical affine open cover of `MultigradedProj ℱ` by the charts
`Spec (.of (ℱ i).Potion)`. -/
noncomputable def openCover : (MultigradedProj ℱ).OpenCover where
  I₀ := τ
  X i := Spec (.of (ℱ i).Potion)
  f i := MultigradedProj.ι ℱ i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x ↦ ι_jointly_surjective ℱ x, inferInstance⟩

@[simp] theorem openCover_I₀ : (openCover ℱ).I₀ = τ := rfl

@[simp] theorem openCover_X (i : τ) : (openCover ℱ).X i = Spec (.of (ℱ i).Potion) := rfl

@[simp] theorem openCover_f (i : τ) : (openCover ℱ).f i = MultigradedProj.ι ℱ i := rfl

/-- Containment `ℱ i ≤ ℱ j` is compatible with the chart open immersions `MultigradedProj.ι ℱ i`
and `MultigradedProj.ι ℱ j`. -/
@[reassoc (attr := simp)]
theorem ι_comp_of_le {i j : τ} (h : ℱ i ≤ ℱ j) :
    Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫ MultigradedProj.ι ℱ i =
      MultigradedProj.ι ℱ j := by
  let eτ := equivShrink.{max u v} τ
  let ℱ' : Shrink.{max u v} τ → GoodPotionIngredient 𝒜 := fun k ↦ ℱ (eτ.symm k)
  let i' : (glueData ℱ).J := eτ i; let j' : (glueData ℱ).J := eτ j
  have h' : (ℱ' i').toHomogeneousSubmonoid ≤ (ℱ' j').toHomogeneousSubmonoid := by
    change (ℱ (eτ.symm (eτ i))).toHomogeneousSubmonoid ≤
      (ℱ (eτ.symm (eτ j))).toHomogeneousSubmonoid
    simpa [eτ] using (show (ℱ i).toHomogeneousSubmonoid ≤ (ℱ j).toHomogeneousSubmonoid from h)
  have heq : (ℱ' i' ⊔ ℱ' j').toHomogeneousSubmonoid = (ℱ' j').toHomogeneousSubmonoid :=
    sup_eq_right.mpr h'
  let α : (glueData ℱ).U j' ⟶ (glueData ℱ).V (i', j') :=
    Spec.map (CommRingCat.ofHom (Potion.equivOfEq heq : (ℱ' i' ⊔ ℱ' j').Potion →+* _))
  have hcond : α ≫ (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i' ≫ (glueData ℱ).ι j' =
      α ≫ (glueData ℱ).f i' j' ≫ (glueData ℱ).ι i' :=
    congr_arg (α ≫ ·) ((glueData ℱ).glue_condition i' j')
  have hlhs : α ≫ (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i' ≫ (glueData ℱ).ι j' =
      (glueData ℱ).ι j' := by
    have hcomp : α ≫ (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i' = 𝟙 ((glueData ℱ).U j') := by
      dsimp only [α]; rw [glueData_t, glueData_f]
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of (ℱ' j').Potion))
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        Potion.equivOfEq_toRingHom, Potion.equivOfEq_toRingHom, Potion.inclusion_comp,
        Potion.inclusion_comp, Potion.inclusion_id, CommRingCat.ofHom_id, Spec.map_id]
    have h1 : α ≫ (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i' ≫ (glueData ℱ).ι j' =
        (α ≫ (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i') ≫ (glueData ℱ).ι j' := by
      simp only [Category.assoc]
    rw [h1, hcomp, Category.id_comp]
  have hrhs : α ≫ (glueData ℱ).f i' j' ≫ (glueData ℱ).ι i' =
      Spec.map (CommRingCat.ofHom (Potion.inclusion h')) ≫ (glueData ℱ).ι i' := by
    have h1 : α ≫ (glueData ℱ).f i' j' = Spec.map (CommRingCat.ofHom (Potion.inclusion h')) := by
      dsimp only [α]; rw [glueData_f]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
        Potion.inclusion_comp]
    exact (Category.assoc α ((glueData ℱ).f i' j') ((glueData ℱ).ι i')).symm.trans
      (congrArg (· ≫ (glueData ℱ).ι i') h1)
  have hbase : Spec.map (CommRingCat.ofHom (Potion.inclusion h')) ≫ (glueData ℱ).ι i' =
      (glueData ℱ).ι j' :=
    hrhs.symm.trans (hcond.symm.trans hlhs)
  have hsq : Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫ (shrinkIso' ℱ i).hom =
      (shrinkIso' ℱ j).hom ≫ Spec.map (CommRingCat.ofHom (Potion.inclusion h')) := by
    dsimp only [shrinkIso', specIsoOfEq]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
      Potion.inclusion_comp]
  change Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫
      (shrinkIso' ℱ i).hom ≫ (glueData ℱ).ι i' =
    (shrinkIso' ℱ j).hom ≫ (glueData ℱ).ι j'
  have hL : Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫
        (shrinkIso' ℱ i).hom ≫ (glueData ℱ).ι i' =
      (Spec.map (CommRingCat.ofHom (Potion.inclusion h)) ≫ (shrinkIso' ℱ i).hom) ≫
        (glueData ℱ).ι i' := (Category.assoc _ _ _).symm
  rw [hL, hsq]
  exact (Category.assoc _ _ _).trans (congrArg ((shrinkIso' ℱ j).hom ≫ ·) hbase)

private theorem pullbackι_isPullback (i j : τ) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_right : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))))
      (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) := by
  let eτ := equivShrink.{max u v} τ
  let i' : Shrink.{max u v} τ := eτ i; let j' : Shrink.{max u v} τ := eτ j
  let _ : IsOpenImmersion ((glueData ℱ).ι i') := Scheme.GlueData.ι_isOpenImmersion (glueData ℱ) i'
  let _ : IsOpenImmersion ((glueData ℱ).ι j') := Scheme.GlueData.ι_isOpenImmersion (glueData ℱ) j'
  let f : Spec (.of (ℱ (eτ.symm i')).Potion) ⟶ MultigradedProj ℱ := (glueData ℱ).ι i'
  let g : Spec (.of (ℱ (eτ.symm j')).Potion) ⟶ MultigradedProj ℱ := (glueData ℱ).ι j'
  let fl : Spec (.of (ℱ (eτ.symm i') ⊔ ℱ (eτ.symm j')).Potion) ⟶
      Spec (.of (ℱ (eτ.symm i')).Potion) :=
    Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_left :
      (ℱ (eτ.symm i')).toHomogeneousSubmonoid ≤
        (ℱ (eτ.symm i') ⊔ ℱ (eτ.symm j')).toHomogeneousSubmonoid)))
  let fr : Spec (.of (ℱ (eτ.symm i') ⊔ ℱ (eτ.symm j')).Potion) ⟶
      Spec (.of (ℱ (eτ.symm j')).Potion) :=
    Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_right :
      (ℱ (eτ.symm j')).toHomogeneousSubmonoid ≤
        (ℱ (eτ.symm i') ⊔ ℱ (eτ.symm j')).toHomogeneousSubmonoid)))
  have hbase : IsPullback fl fr f g := by
    have hlim : IsPullback
        ((glueData ℱ).f i' j') ((glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i') f g :=
      IsPullback.of_isLimit ((glueData ℱ).vPullbackConeIsLimit i' j')
    have hfl : (glueData ℱ).f i' j' = fl := rfl
    have hfr : (glueData ℱ).t i' j' ≫ (glueData ℱ).f j' i' = fr :=
      glueT_comp_glueF (fun k ↦ ℱ (eτ.symm k)) i' j'
    rwa [hfl, hfr] at hlim
  refine hbase.of_iso (shrinkSupIso' ℱ i j) (shrinkIso' ℱ i).symm
      (shrinkIso' ℱ j).symm (Iso.refl (MultigradedProj ℱ)) ?_ ?_ ?_ ?_
  · dsimp only [fl, shrinkSupIso', shrinkIso', specIsoOfEq, Iso.symm_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
      Potion.inclusion_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
      Potion.inclusion_comp]
  · dsimp only [fr, shrinkSupIso', shrinkIso', specIsoOfEq, Iso.symm_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
      Potion.inclusion_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Potion.equivOfEq_toRingHom,
      Potion.inclusion_comp]
  · dsimp only [Iso.refl_hom, Iso.symm_hom]; rw [Category.comp_id]
    change f = (shrinkIso' ℱ i).inv ≫ (shrinkIso' ℱ i).hom ≫ f
    rw [← Category.assoc, (shrinkIso' ℱ i).inv_hom_id, Category.id_comp]
  · dsimp only [Iso.refl_hom, Iso.symm_hom]; rw [Category.comp_id]
    change g = (shrinkIso' ℱ j).inv ≫ (shrinkIso' ℱ j).hom ≫ g
    rw [← Category.assoc, (shrinkIso' ℱ j).inv_hom_id, Category.id_comp]

/-- Canonical isomorphism identifying `pullback (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j)`
with the overlap chart `Spec (.of (ℱ i ⊔ ℱ j).Potion)`. -/
@[no_expose]
noncomputable def pullbackιIso (i j : τ) :
    pullback (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≅ Spec (.of (ℱ i ⊔ ℱ j).Potion) :=
  (pullbackι_isPullback ℱ i j).isoPullback.symm

@[reassoc (attr := simp)]
theorem pullbackιIso_inv_fst (i j : τ) :
    (pullbackιIso ℱ i j).inv ≫ pullback.fst (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_left : (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))) :=
  (pullbackι_isPullback ℱ i j).isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem pullbackιIso_inv_snd (i j : τ) :
    (pullbackιIso ℱ i j).inv ≫ pullback.snd (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion
        (le_sup_right : (ℱ j).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))) :=
  (pullbackι_isPullback ℱ i j).isoPullback_hom_snd

/-- Universe-lifted degree-zero ring homomorphism `ULift.{v, u} (𝒜 0) →+* S.Potion`. -/
def fromZeroLiftedRingHom (S : HomogeneousSubmonoid 𝒜) : ULift.{v, u} (𝒜 0) →+* S.Potion :=
  (HomogeneousLocalization.fromZeroRingHom 𝒜 S.toSubmonoid).comp
    (@ULift.ringEquiv (𝒜 0) _).toRingHom

private lemma potion_inclusion_comp_fromZeroLiftedRingHom {S T : HomogeneousSubmonoid 𝒜}
    (h : S ≤ T) :
    (Potion.inclusion h).comp (fromZeroLiftedRingHom (𝒜 := 𝒜) S) =
      fromZeroLiftedRingHom (𝒜 := 𝒜) T := RingHom.ext fun _ ↦ rfl

/-- The canonical structure morphism `MultigradedProj ℱ ⟶ Spec (.of (ULift.{v, u} (𝒜 0)))`. -/
noncomputable def toSpecZero : MultigradedProj ℱ ⟶ Spec (.of (ULift.{v, u} (𝒜 0))) :=
  (openCover ℱ).glueMorphisms
    (fun i : τ ↦ Spec.map (CommRingCat.ofHom
      (fromZeroLiftedRingHom (𝒜 := 𝒜) (ℱ i).toHomogeneousSubmonoid)))
    (fun i' j' ↦ by
      let i : τ := i'; let j : τ := j'
      have _ : IsOpenImmersion (MultigradedProj.ι ℱ i) := instIsOpenImmersionι ℱ i
      change pullback.fst (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
          Spec.map (CommRingCat.ofHom
            (fromZeroLiftedRingHom (𝒜 := 𝒜) (ℱ i).toHomogeneousSubmonoid)) =
        pullback.snd (MultigradedProj.ι ℱ i) (MultigradedProj.ι ℱ j) ≫
          Spec.map (CommRingCat.ofHom
            (fromZeroLiftedRingHom (𝒜 := 𝒜) (ℱ j).toHomogeneousSubmonoid))
      rw [← cancel_epi (pullbackιIso ℱ i j).inv, pullbackιIso_inv_fst_assoc,
        pullbackιIso_inv_snd_assoc]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        potion_inclusion_comp_fromZeroLiftedRingHom])

/-- Restricting `toSpecZero ℱ` to the `i`-th affine chart yields the degree-zero structure
morphism on `Spec (.of (ℱ i).Potion)`. -/
@[reassoc (attr := simp)]
theorem ι_toSpecZero (i : τ) :
    MultigradedProj.ι ℱ i ≫ toSpecZero ℱ =
      Spec.map (CommRingCat.ofHom
        (fromZeroLiftedRingHom (𝒜 := 𝒜) (ℱ i).toHomogeneousSubmonoid)) :=
  (openCover ℱ).ι_glueMorphisms _ _ i

noncomputable instance instOverSpecZero :
    (MultigradedProj ℱ).Over (Spec (.of (ULift.{v, u} (𝒜 0)))) where hom := toSpecZero ℱ
end MultigradedProjProps
end MultigradedProj
section SumOpenCoverDescent
variable {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
variable {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ι → σ} [GradedRing 𝒜]
namespace MultigradedProj
/-- Package a single homogeneous element `c ∈ 𝒜 d` whose `powers` submonoid is relevant as a
`GoodPotionIngredient 𝒜`. -/
def powersGoodPotionIngredient {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant) : GoodPotionIngredient 𝒜 where
  toHomogeneousSubmonoid := HomogeneousSubmonoid.powers ⟨d, hc⟩
  fg := HomogeneousSubmonoid.fg_powers ⟨d, hc⟩; relevant := hcRel

private lemma isLocalization_potion_ofFinset_triple [DecidableEq A] {c a b : A} {d : ι}
    (hc : c ∈ 𝒜 d) (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) :
    let hc_hom : SetLike.IsHomogeneousElem 𝒜 c := ⟨d, hc⟩
    let hcab : ∀ x ∈ ({c, a, b} : Finset A), SetLike.IsHomogeneousElem 𝒜 x := fun _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨d, ‹_›⟩
    let fa : (powers hc_hom).Potion :=
      HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨c, hc⟩, ⟨1, pow_one c⟩⟩
    let fb : (powers hc_hom).Potion :=
      HomogeneousLocalization.mk ⟨d, ⟨b, hb⟩, ⟨c, hc⟩, ⟨1, pow_one c⟩⟩
    let hle : powers hc_hom ≤ ofFinset ({c, a, b} : Finset A) hcab :=
      powers_le_of_mem (subset_ofFinset (by simp))
    @IsLocalization.Away (powers hc_hom).Potion _ (fa * fb)
      (ofFinset ({c, a, b} : Finset A) hcab).Potion _
      (RingHom.toAlgebra (Potion.inclusion hle)) := by
  intro hc_hom hcab fa fb hle; let _ := (Potion.inclusion hle).toAlgebra
  change IsLocalization.Away (fa * fb) (ofFinset ({c, a, b} : Finset A) hcab).Potion
  have hQ_eq : (ofFinset ({c, a, b} : Finset A) hcab).toSubmonoid =
      Submonoid.powers c ⊔ (Submonoid.powers a ⊔ Submonoid.powers b) := by
    rw [toSubmonoid_ofFinset, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
      Set.insert_eq, Set.insert_eq, Submonoid.closure_union, Submonoid.closure_union]
    congr 1
    · ext y; simp [Submonoid.mem_closure_singleton, Submonoid.mem_powers_iff]
    · congr 1 <;> ext y <;> simp [Submonoid.mem_closure_singleton, Submonoid.mem_powers_iff]
  have mem_triple : ∀ {s : A}, s ∈ ofFinset ({c, a, b} : Finset A) hcab →
      ∃ i j k : ℕ, c ^ i * a ^ j * b ^ k = s := fun {s} hs ↦ by
    rw [← mem_toSubmonoid, hQ_eq, Submonoid.mem_sup] at hs
    obtain ⟨_, ⟨i, rfl⟩, _, hy, rfl⟩ := hs; rw [Submonoid.mem_sup] at hy
    obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩ := hy; exact ⟨i, j, k, by ring⟩
  apply IsLocalization.Away.mk
  · refine isUnit_iff_exists_inv.mpr ⟨HomogeneousLocalization.mk
      ⟨d + d, ⟨c * c, SetLike.mul_mem_graded hc hc⟩, ⟨a * b, SetLike.mul_mem_graded ha hb⟩,
        mul_mem (subset_ofFinset (by simp)) (subset_ofFinset (by simp))⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      RingHom.algebraMap_toAlgebra, map_mul, Potion.inclusion_mk, Potion.inclusion_mk,
      HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul]; ring⟩
  · intro z
    by_cases h0 : (0 : A) ∈ (ofFinset ({c, a, b} : Finset A) hcab).toSubmonoid
    · have := HomogeneousLocalization.subsingleton 𝒜 h0; exact ⟨0, 0, Subsingleton.elim _ _⟩
    obtain ⟨⟨dz, nz, denz, hdenz⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
    obtain ⟨i, j, k, hijk⟩ := mem_triple hdenz
    have hpow_mem : c ^ i * a ^ j * b ^ k ∈ 𝒜 ((i + j + k) • d) := by
      have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.pow_mem_graded i hc)
        (SetLike.pow_mem_graded j ha)) (SetLike.pow_mem_graded k hb)
      rwa [add_nsmul, add_nsmul]
    have hdz : dz = (i + j + k) • d :=
      DirectSum.degree_eq_of_mem_mem 𝒜 denz.property (hijk ▸ hpow_mem) (fun h ↦ h0 (h ▸ hdenz))
    have hnum_deg : dz + k • d + j • d = (i + 2 * (j + k)) • d := by
      rw [hdz, ← add_nsmul, ← add_nsmul]; congr 1; omega
    have hnum_mem : (nz : A) * a ^ k * b ^ j ∈ 𝒜 ((i + 2 * (j + k)) • d) :=
      hnum_deg ▸ SetLike.mul_mem_graded
        (SetLike.mul_mem_graded nz.property (SetLike.pow_mem_graded k ha))
            (SetLike.pow_mem_graded j hb)
    refine ⟨j + k, HomogeneousLocalization.mk ⟨(i + 2 * (j + k)) • d, ⟨_, hnum_mem⟩,
      ⟨c ^ (i + 2 * (j + k)), SetLike.pow_mem_graded _ hc⟩, ⟨i + 2 * (j + k), rfl⟩⟩, ?_⟩
    apply HomogeneousLocalization.val_injective
    simp only [RingHom.algebraMap_toAlgebra, map_mul, HomogeneousLocalization.val_mul,
      HomogeneousLocalization.val_pow, Potion.inclusion_mk, HomogeneousLocalization.val_mk,
      Localization.mk_pow, Localization.mk_mul, fa, fb]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]; refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow]
    rw [← hijk, show i + 2 * (j + k) = i + (j + k) + (j + k) by omega, pow_add, pow_add,
      show j + k = k + j by omega, pow_add, pow_add]; ring
  · intro x y hxy
    obtain ⟨⟨_, nx, _, ⟨ix, hix⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
    obtain ⟨⟨_, ny, _, ⟨iy, hiy⟩⟩, rfl⟩ := HomogeneousLocalization.mk_surjective y
    dsimp only at hix hiy; have hxy' := congr_arg HomogeneousLocalization.val hxy
    simp only [RingHom.algebraMap_toAlgebra, Potion.inclusion_mk, HomogeneousLocalization.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hxy'
    obtain ⟨⟨s, hs⟩, hseq⟩ := hxy'; obtain ⟨i, j, k, rfl⟩ := mem_triple hs
    refine ⟨j + k, ?_⟩; apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_mul, fa, fb]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]; refine ⟨⟨c ^ i, i, rfl⟩, ?_⟩
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at hseq ⊢; rw [← hix, ← hiy] at hseq ⊢
    have h1 : ∀ (u : ℕ) (m : A), c ^ i * (((c ^ (j + k) * c ^ (j + k)) * c ^ u) *
        ((a ^ (j + k) * b ^ (j + k)) * m)) = (c ^ (j + k) * c ^ (j + k)) * (a ^ k * b ^ j) *
          (c ^ i * a ^ j * b ^ k * (c ^ u * m)) := fun _ _ ↦ by
      rw [pow_add a j k, pow_add b j k]; ring
    rw [mul_pow, mul_pow, h1 iy nx, h1 ix ny, hseq]

private lemma sumOpenCover_span_eq_top {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (hsum : c = ∑ p, f p) :
    let hc_hom : SetLike.IsHomogeneousElem 𝒜 c := ⟨d, hc⟩
    let frac : κ → (powers hc_hom).Potion := fun p ↦
      HomogeneousLocalization.mk ⟨d, ⟨f p, hf p⟩, ⟨c, hc⟩, ⟨1, pow_one c⟩⟩
    Ideal.span (Set.range frac) = ⊤ := by
  classical
  intro hc_hom frac; rw [Ideal.eq_top_iff_one]
  have h1 : ∑ p : κ, frac p = 1 := by
    apply HomogeneousLocalization.val_injective
    have hsum_val : (∑ p : κ, frac p).val = ∑ p : κ, (frac p).val := by
      have h : ∀ s : Finset κ, (∑ p ∈ s, frac p).val = ∑ p ∈ s, (frac p).val := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, HomogeneousLocalization.val_zero]
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
            HomogeneousLocalization.val_add, ih]
      exact h Finset.univ
    rw [hsum_val, HomogeneousLocalization.val_one]
    let den_c : (powers hc_hom).toSubmonoid := ⟨c, ⟨1, pow_one c⟩⟩
    have hmk_sum : ∀ s : Finset κ,
        ∑ p ∈ s, (frac p).val = Localization.mk (∑ p ∈ s, f p) den_c := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, Localization.mk_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
        exact Localization.add_mk_self (f a) den_c (∑ p ∈ s, f p)
    rw [hmk_sum Finset.univ, ← hsum, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]; exact ⟨1, by simp [den_c]⟩
  rw [← h1]; exact Ideal.sum_mem _ fun p _ ↦ Ideal.subset_span ⟨p, rfl⟩

private def sumOpenCoverFrac {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p : κ) :
    (powersGoodPotionIngredient hc hcRel).Potion :=
  HomogeneousLocalization.mk ⟨d, ⟨f p, hf p⟩, ⟨c, hc⟩, ⟨1, pow_one c⟩⟩

private def sumOpenCoverPair [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p : κ) : HomogeneousSubmonoid 𝒜 :=
  ofFinset ({c, f p} : Finset A) fun _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact ⟨d, hc⟩; exact ⟨d, hf p⟩]

private lemma powers_le_sumOpenCoverPair_left [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p : κ) :
    (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid ≤ sumOpenCoverPair hc f hf p :=
  powers_le_of_mem (hx := ⟨d, hc⟩) (subset_ofFinset (by simp))

private lemma powers_le_sumOpenCoverPair_right [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (p : κ) :
    (powersGoodPotionIngredient (hf p) (hfRel p)).toHomogeneousSubmonoid ≤
      sumOpenCoverPair hc f hf p :=
  powers_le_of_mem (hx := ⟨d, hf p⟩) (subset_ofFinset (by simp))

private noncomputable def sumOpenCoverEquiv [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p : κ) :
    Localization.Away (sumOpenCoverFrac hc hcRel f hf p) ≃+*
      (sumOpenCoverPair hc f hf p).Potion :=
  let _ : Algebra (powersGoodPotionIngredient hc hcRel).Potion
      (sumOpenCoverPair hc f hf p).Potion :=
    (Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf p)).toAlgebra
  have _ : IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf p)
      (sumOpenCoverPair hc f hf p).Potion := isLocalization_potion_ofFinset_pair hc (hf p)
  (IsLocalization.algEquiv (.powers (sumOpenCoverFrac hc hcRel f hf p)) _ _).toRingEquiv

private lemma sumOpenCoverEquiv_symm_inclusion [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p : κ)
    (a : (powersGoodPotionIngredient hc hcRel).Potion) :
    (sumOpenCoverEquiv hc hcRel f hf p).symm
        (Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf p) a) =
      algebraMap (powersGoodPotionIngredient hc hcRel).Potion
        (Localization.Away (sumOpenCoverFrac hc hcRel f hf p)) a := by
  let _ : Algebra (powersGoodPotionIngredient hc hcRel).Potion
      (sumOpenCoverPair hc f hf p).Potion :=
    (Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf p)).toAlgebra
  have _ : IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf p)
      (sumOpenCoverPair hc f hf p).Potion := isLocalization_potion_ofFinset_pair hc (hf p)
  exact (IsLocalization.algEquiv (.powers (sumOpenCoverFrac hc hcRel f hf p))
    (Localization.Away (sumOpenCoverFrac hc hcRel f hf p))
    (sumOpenCoverPair hc f hf p).Potion).symm.commutes a

private noncomputable def sumOpenCoverChart [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (p : κ) :
    Spec (.of (Localization.Away (sumOpenCoverFrac hc hcRel f hf p))) ⟶
      MultigradedProj (fun q ↦ powersGoodPotionIngredient (hf q) (hfRel q)) :=
  Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf p).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Potion.inclusion
      (powers_le_sumOpenCoverPair_right hc f hf hfRel p))) ≫
    MultigradedProj.ι (fun q ↦ powersGoodPotionIngredient (hf q) (hfRel q)) p

private noncomputable def sumOpenCover {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (hsum : c = ∑ p, f p) :
    (Spec (.of (powersGoodPotionIngredient hc hcRel).Potion)).OpenCover :=
  (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := .of (powersGoodPotionIngredient hc hcRel).Potion)
    (sumOpenCoverFrac hc hcRel f hf) (sumOpenCover_span_eq_top hc f hf hsum)).openCover

private lemma sumOpenCoverCompat_ring_left [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p q : κ)
    {Qpq : HomogeneousSubmonoid 𝒜}
    (hle_cpq : (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid ≤ Qpq)
    (hle_pq_p : sumOpenCoverPair hc f hf p ≤ Qpq)
    [Algebra (powersGoodPotionIngredient hc hcRel).Potion Qpq.Potion]
    [IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf p * sumOpenCoverFrac hc hcRel f hf q)
      Qpq.Potion]
    (h_alg : algebraMap (powersGoodPotionIngredient hc hcRel).Potion Qpq.Potion =
      Potion.inclusion hle_cpq) :
    specAwayToAwayRightHom (Localization.Away (sumOpenCoverFrac hc hcRel f hf p)) Qpq.Potion
        (sumOpenCoverFrac hc hcRel f hf p) (sumOpenCoverFrac hc hcRel f hf q) ≫
      Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf p).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_p)) := by
  rw [specAwayToAwayRightHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  let _ : Algebra (powersGoodPotionIngredient hc hcRel).Potion
      (sumOpenCoverPair hc f hf p).Potion :=
    (Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf p)).toAlgebra
  have _ : IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf p)
      (sumOpenCoverPair hc f hf p).Potion := isLocalization_potion_ofFinset_pair hc (hf p)
  apply IsLocalization.ringHom_ext (.powers (sumOpenCoverFrac hc hcRel f hf p))
  refine RingHom.ext fun a ↦ ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.algebraMap_toAlgebra]
  rw [sumOpenCoverEquiv_symm_inclusion, IsLocalization.Away.awayToAwayRight_eq, h_alg,
    Potion.inclusion_inclusion]

private lemma sumOpenCoverCompat_ring_right [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d) (p q : κ)
    {Qpq : HomogeneousSubmonoid 𝒜}
    (hle_cpq : (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid ≤ Qpq)
    (hle_pq_q : sumOpenCoverPair hc f hf q ≤ Qpq)
    [Algebra (powersGoodPotionIngredient hc hcRel).Potion Qpq.Potion]
    [IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf p * sumOpenCoverFrac hc hcRel f hf q)
      Qpq.Potion]
    (h_alg : algebraMap (powersGoodPotionIngredient hc hcRel).Potion Qpq.Potion =
      Potion.inclusion hle_cpq) :
    specAwayToAwayLeftHom (Localization.Away (sumOpenCoverFrac hc hcRel f hf q)) Qpq.Potion
        (sumOpenCoverFrac hc hcRel f hf p) (sumOpenCoverFrac hc hcRel f hf q) ≫
      Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf q).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_q)) := by
  rw [specAwayToAwayLeftHom_def, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
  let _ : Algebra (powersGoodPotionIngredient hc hcRel).Potion
      (sumOpenCoverPair hc f hf q).Potion :=
    (Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf q)).toAlgebra
  have _ : IsLocalization.Away (sumOpenCoverFrac hc hcRel f hf q)
      (sumOpenCoverPair hc f hf q).Potion := isLocalization_potion_ofFinset_pair hc (hf q)
  apply IsLocalization.ringHom_ext (.powers (sumOpenCoverFrac hc hcRel f hf q))
  refine RingHom.ext fun a ↦ ?_
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingHom.algebraMap_toAlgebra]
  rw [sumOpenCoverEquiv_symm_inclusion, IsLocalization.Away.awayToAwayLeft_eq, h_alg,
    Potion.inclusion_inclusion]

private lemma sumOpenCoverCompat [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p)
    (p q : κ)
    [HasPullback ((sumOpenCover hc hcRel f hf hsum).f p)
      ((sumOpenCover hc hcRel f hf hsum).f q)] :
    pullback.fst ((sumOpenCover hc hcRel f hf hsum).f p)
          ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel p =
      pullback.snd ((sumOpenCover hc hcRel f hf hsum).f p)
          ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel q := by
  let hcfq : ∀ x ∈ ({c, f p, f q} : Finset A), SetLike.IsHomogeneousElem 𝒜 x := fun _ hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact ⟨d, hc⟩; exact ⟨d, hf p⟩; exact ⟨d, hf q⟩]
  let Qpq := ofFinset ({c, f p, f q} : Finset A) hcfq
  let hle_cpq : (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid ≤ Qpq :=
    powers_le_of_mem (hx := ⟨d, hc⟩) (subset_ofFinset (by simp))
  let hle_pq_p : sumOpenCoverPair hc f hf p ≤ Qpq := ofFinset_le.mpr fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact subset_ofFinset (by simp)
  let hle_pq_q : sumOpenCoverPair hc f hf q ≤ Qpq := ofFinset_le.mpr fun x hx ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact subset_ofFinset (by simp)
  let _ : Algebra (powersGoodPotionIngredient hc hcRel).Potion Qpq.Potion :=
    (Potion.inclusion hle_cpq).toAlgebra
  have _ : IsLocalization.Away
      (sumOpenCoverFrac hc hcRel f hf p * sumOpenCoverFrac hc hcRel f hf q) Qpq.Potion :=
    isLocalization_potion_ofFinset_triple hc (hf p) (hf q)
  let iso_pq := specLocalizationAwayMulIsoPullback
      (Localization.Away (sumOpenCoverFrac hc hcRel f hf p))
      (Localization.Away (sumOpenCoverFrac hc hcRel f hf q)) Qpq.Potion
      (sumOpenCoverFrac hc hcRel f hf p) (sumOpenCoverFrac hc hcRel f hf q)
  have hfst : iso_pq.hom ≫ pullback.fst ((sumOpenCover hc hcRel f hf hsum).f p)
        ((sumOpenCover hc hcRel f hf hsum).f q) ≫
      Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf p).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_p)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (specLocalizationAwayMulIsoPullback_hom_fst _ _ _ _ _)).trans
      (sumOpenCoverCompat_ring_left hc hcRel f hf p q hle_cpq hle_pq_p rfl))
  have hsnd : iso_pq.hom ≫ pullback.snd ((sumOpenCover hc hcRel f hf hsum).f p)
        ((sumOpenCover hc hcRel f hf hsum).f q) ≫
      Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf q).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_q)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (specLocalizationAwayMulIsoPullback_hom_snd _ _ _ _ _)).trans
      (sumOpenCoverCompat_ring_right hc hcRel f hf p q hle_cpq hle_pq_q rfl))
  let S_f := fun r ↦ powersGoodPotionIngredient (hf r) (hfRel r)
  have hι_compat : Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_p)) ≫
        Spec.map (CommRingCat.ofHom (Potion.inclusion
          (powers_le_sumOpenCoverPair_right hc f hf hfRel p))) ≫ MultigradedProj.ι S_f p =
      Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_q)) ≫
        Spec.map (CommRingCat.ofHom (Potion.inclusion
          (powers_le_sumOpenCoverPair_right hc f hf hfRel q))) ≫ MultigradedProj.ι S_f q := by
    have hsup_le : (S_f p ⊔ S_f q).toHomogeneousSubmonoid ≤ Qpq :=
      sup_le ((powers_le_sumOpenCoverPair_right hc f hf hfRel p).trans hle_pq_p)
        ((powers_le_sumOpenCoverPair_right hc f hf hfRel q).trans hle_pq_q)
    have hcond : Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_left :
          (S_f p).toHomogeneousSubmonoid ≤ (S_f p ⊔ S_f q).toHomogeneousSubmonoid))) ≫
          MultigradedProj.ι S_f p =
        Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_right :
          (S_f q).toHomogeneousSubmonoid ≤ (S_f p ⊔ S_f q).toHomogeneousSubmonoid))) ≫
          MultigradedProj.ι S_f q := by
      rw [← pullbackιIso_inv_fst S_f p q, ← pullbackιIso_inv_snd S_f p q,
        Category.assoc, Category.assoc, pullback.condition]
    have hstep := congrArg (Spec.map (CommRingCat.ofHom (Potion.inclusion hsup_le)) ≫ ·) hcond
    simpa only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Potion.inclusion_comp] using hstep
  have hL : iso_pq.hom ≫ pullback.fst ((sumOpenCover hc hcRel f hf hsum).f p)
        ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel p =
      iso_pq.hom ≫ pullback.snd ((sumOpenCover hc hcRel f hf hsum).f p)
        ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel q := by
    let tailP := Spec.map (CommRingCat.ofHom (Potion.inclusion
      (powers_le_sumOpenCoverPair_right hc f hf hfRel p))) ≫ MultigradedProj.ι S_f p
    let tailQ := Spec.map (CommRingCat.ofHom (Potion.inclusion
      (powers_le_sumOpenCoverPair_right hc f hf hfRel q))) ≫ MultigradedProj.ι S_f q
    have hchartP : sumOpenCoverChart hc hcRel f hf hfRel p =
        Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf p).symm.toRingHom) ≫
          tailP := rfl
    have hchartQ : sumOpenCoverChart hc hcRel f hf hfRel q =
        Spec.map (CommRingCat.ofHom (sumOpenCoverEquiv hc hcRel f hf q).symm.toRingHom) ≫
          tailQ := rfl
    have hlhs : iso_pq.hom ≫ pullback.fst ((sumOpenCover hc hcRel f hf hsum).f p)
          ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel p =
        Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_p)) ≫ tailP := by
      rw [hchartP]
      exact ((congrArg (iso_pq.hom ≫ ·) (Category.assoc _ _ tailP).symm).trans
        (Category.assoc _ _ tailP).symm).trans (congrArg (· ≫ tailP) hfst)
    have hrhs : iso_pq.hom ≫ pullback.snd ((sumOpenCover hc hcRel f hf hsum).f p)
          ((sumOpenCover hc hcRel f hf hsum).f q) ≫ sumOpenCoverChart hc hcRel f hf hfRel q =
        Spec.map (CommRingCat.ofHom (Potion.inclusion hle_pq_q)) ≫ tailQ := by
      rw [hchartQ]
      exact ((congrArg (iso_pq.hom ≫ ·) (Category.assoc _ _ tailQ).symm).trans
        (Category.assoc _ _ tailQ).symm).trans (congrArg (· ≫ tailQ) hsnd)
    exact hlhs.trans (hι_compat.trans hrhs.symm)
  exact (cancel_epi iso_pq.hom).mp hL

private noncomputable def sumOpenCoverHomAux [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p) :
    Spec (.of (powersGoodPotionIngredient hc hcRel).Potion) ⟶
      MultigradedProj (fun p ↦ powersGoodPotionIngredient (hf p) (hfRel p)) :=
  (sumOpenCover hc hcRel f hf hsum).glueMorphisms (sumOpenCoverChart hc hcRel f hf hfRel)
    (fun p q ↦ sumOpenCoverCompat hc hcRel f hf hfRel hsum p q)

private lemma sumOpenCoverHomAux_toSpecZero_chart [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p)
    (p : κ) :
    sumOpenCoverChart hc hcRel f hf hfRel p ≫
        toSpecZero (fun q ↦ powersGoodPotionIngredient (hf q) (hfRel q)) =
      (sumOpenCover hc hcRel f hf hsum).f p ≫
        Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
          (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid)) := by
  dsimp only [sumOpenCoverChart]
  simp only [Category.assoc, ι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    potion_inclusion_comp_fromZeroLiftedRingHom]
  change Spec.map (CommRingCat.ofHom _) =
    Spec.map (CommRingCat.ofHom (algebraMap (powersGoodPotionIngredient hc hcRel).Potion
      (Localization.Away (sumOpenCoverFrac hc hcRel f hf p)))) ≫
      Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
        (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; refine RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply]
  have hfrom : fromZeroLiftedRingHom (𝒜 := 𝒜) (sumOpenCoverPair hc f hf p) a =
      Potion.inclusion (powers_le_sumOpenCoverPair_left hc hcRel f hf p)
        (fromZeroLiftedRingHom (𝒜 := 𝒜)
          (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid a) := by
    rw [← potion_inclusion_comp_fromZeroLiftedRingHom
      (powers_le_sumOpenCoverPair_left hc hcRel f hf p)]; rfl
  change (sumOpenCoverEquiv hc hcRel f hf p).symm
      (fromZeroLiftedRingHom (𝒜 := 𝒜) (sumOpenCoverPair hc f hf p) a) = _
  rw [hfrom]; exact sumOpenCoverEquiv_symm_inclusion hc hcRel f hf p _

private lemma sumOpenCoverHomAux_toSpecZero [DecidableEq A] {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p) :
    sumOpenCoverHomAux hc hcRel f hf hfRel hsum ≫
        toSpecZero (fun p ↦ powersGoodPotionIngredient (hf p) (hfRel p)) =
      Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
        (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid)) := by
  apply (sumOpenCover hc hcRel f hf hsum).hom_ext; intro p; let q : κ := p
  have hglue : (sumOpenCover hc hcRel f hf hsum).f p ≫
        sumOpenCoverHomAux hc hcRel f hf hfRel hsum = sumOpenCoverChart hc hcRel f hf hfRel q :=
    (sumOpenCover hc hcRel f hf hsum).ι_glueMorphisms (sumOpenCoverChart hc hcRel f hf hfRel)
      (fun r s ↦ sumOpenCoverCompat hc hcRel f hf hfRel hsum r s) p
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ toSpecZero _) hglue)).trans
    (sumOpenCoverHomAux_toSpecZero_chart hc hcRel f hf hfRel hsum q)

/-- Finite-sum open cover descent: when `c = ∑ p, f p` in `𝒜 d` with `powers c` and each
`powers (f p)` relevant, `Spec (.of S_c.Potion)` maps canonically to `MultigradedProj S_f` over
`Spec (.of (ULift.{v, u} (𝒜 0)))`. -/
@[no_expose]
noncomputable def sumOpenCoverHom {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p) :
    Spec (.of (powersGoodPotionIngredient hc hcRel).Potion) ⟶
      MultigradedProj (fun p ↦ powersGoodPotionIngredient (hf p) (hfRel p)) := by
  classical exact sumOpenCoverHomAux hc hcRel f hf hfRel hsum

/-- `sumOpenCoverHom` is a morphism over `Spec (.of (ULift.{v, u} (𝒜 0)))`. -/
@[reassoc (attr := simp)]
theorem sumOpenCoverHom_toSpecZero {d : ι} {c : A} (hc : c ∈ 𝒜 d)
    (hcRel : (HomogeneousSubmonoid.powers ⟨d, hc⟩).IsRelevant)
    {κ : Type w'} [Fintype κ] (f : κ → A) (hf : ∀ p, f p ∈ 𝒜 d)
    (hfRel : ∀ p, (HomogeneousSubmonoid.powers ⟨d, hf p⟩).IsRelevant) (hsum : c = ∑ p, f p) :
    sumOpenCoverHom hc hcRel f hf hfRel hsum ≫
        toSpecZero (fun p ↦ powersGoodPotionIngredient (hf p) (hfRel p)) =
      Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
        (powersGoodPotionIngredient hc hcRel).toHomogeneousSubmonoid)) := by
  classical exact sumOpenCoverHomAux_toSpecZero hc hcRel f hf hfRel hsum
end MultigradedProj
end SumOpenCoverDescent
section Witness
namespace MultigradedProj

private lemma isRelevant_powers_one {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℤ → σ} [GradedRing 𝒜] {a : A} (ha : a ∈ 𝒜 1) :
    (HomogeneousSubmonoid.powers ⟨1, ha⟩).IsRelevant :=
  IsRelevant.of_range_subset (fun _ : Unit ↦ a) (fun _ ↦ (1 : ℤ)) (fun _ ↦ ha)
    (by rintro _ ⟨_, rfl⟩; exact le_saturation _ (self_mem_powers _))
    (by rw [eq_top_iff]; intro z _
        simpa only [smul_eq_mul, mul_one] using AddSubgroup.zsmul_mem
          (AddSubgroup.closure (Set.range fun _ : Unit ↦ (1 : ℤ)))
          (AddSubgroup.subset_closure ⟨(), rfl⟩) z)

private lemma not_mem_range_of_vanish_inv {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    (ℱ : τ → GoodPotionIngredient 𝒜) (i j : τ)
    (x : Spec (.of (ℱ i).Potion)) (f_ij : (ℱ i).Potion) (f_ji : (ℱ j ⊔ ℱ i).Potion)
    (hmem : f_ij ∈ x.asIdeal)
    (hinv : Potion.inclusion (le_sup_right : (ℱ i).toHomogeneousSubmonoid ≤
      (ℱ j ⊔ ℱ i).toHomogeneousSubmonoid) f_ij * f_ji = 1) :
    MultigradedProj.ι ℱ i x ∉ Set.range (MultigradedProj.ι ℱ j) := by
  rintro ⟨y, hy⟩
  have _ : IsOpenImmersion (MultigradedProj.ι ℱ i) := instIsOpenImmersionι ℱ i
  have _ : IsOpenImmersion (MultigradedProj.ι ℱ j) := instIsOpenImmersionι ℱ j
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
  let eq_ji : (ℱ j ⊔ ℱ i).toHomogeneousSubmonoid = (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid :=
    congrArg GoodPotionIngredient.toHomogeneousSubmonoid (sup_comm (a := ℱ j) (b := ℱ i))
  let sw : Spec (.of (ℱ i ⊔ ℱ j).Potion) ⟶ Spec (.of (ℱ j ⊔ ℱ i).Potion) :=
    Spec.map (CommRingCat.ofHom (Potion.equivOfEq eq_ji :
      (ℱ j ⊔ ℱ i).Potion →+* (ℱ i ⊔ ℱ j).Potion))
  let z' : Spec (.of (ℱ j ⊔ ℱ i).Potion) := sw ((pullbackιIso ℱ i j).hom z)
  let g1 : (ℱ i).Potion →+* (ℱ j ⊔ ℱ i).Potion :=
    Potion.inclusion (le_sup_right : (ℱ i).toHomogeneousSubmonoid ≤
      (ℱ j ⊔ ℱ i).toHomogeneousSubmonoid)
  have hx_eq : Spec.map (CommRingCat.ofHom g1) z' = x := by
    have hcomp : sw ≫ Spec.map (CommRingCat.ofHom g1) = Spec.map (CommRingCat.ofHom
        (Potion.inclusion (le_sup_left :
          (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid))) := by
      dsimp only [sw, g1]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
        Potion.equivOfEq_toRingHom, Potion.inclusion_comp]
    have hfst : Spec.map (CommRingCat.ofHom (Potion.inclusion (le_sup_left :
          (ℱ i).toHomogeneousSubmonoid ≤ (ℱ i ⊔ ℱ j).toHomogeneousSubmonoid)))
        ((pullbackιIso ℱ i j).hom z) = x := by
      rw [← pullbackιIso_inv_fst ℱ i j, Scheme.Hom.comp_apply,
        Scheme.hom_inv_apply (pullbackιIso ℱ i j) z, hz]
    exact (Scheme.Hom.comp_apply sw (Spec.map (CommRingCat.ofHom g1))
      ((pullbackιIso ℱ i j).hom z)).symm.trans
      ((congrArg (fun φ ↦ φ ((pullbackιIso ℱ i j).hom z)) hcomp).trans hfst)
  have hz'_mem : g1 f_ij ∈ z'.asIdeal := by
    change f_ij ∈ (Spec.map (CommRingCat.ofHom g1) z').asIdeal; rw [hx_eq]; exact hmem
  have htop : (1 : (ℱ j ⊔ ℱ i).Potion) ∈ z'.asIdeal := by
    rw [← hinv]; exact z'.asIdeal.mul_mem_right f_ji hz'_mem
  exact z'.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ htop isUnit_one)

private lemma eqToHom_comp_toSpecZero {ι : Type v} [AddCommGroup ι] [DecidableEq ι]
    {A : Type u} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {τ : Type w} [Small.{max u v} τ]
    {ℱ ℱ' : τ → GoodPotionIngredient 𝒜} (h : ℱ' = ℱ) :
    eqToHom (congrArg MultigradedProj h) ≫ toSpecZero ℱ = toSpecZero ℱ' := by subst h; simp

/-- Nontrivial witness over `MvPolynomial (Fin 2) ℤ` with standard `ℤ`-grading of weight `1`:
for the two standard charts `S₀ = powers (X 0)` and `S₁ = powers (X 1)`, `MultigradedProj ![S₀, S₁]`
contains distinct points outside the opposite chart, has nontrivial chart intersection
`pullback (MultigradedProj.ι ![S₀, S₁] 0) (MultigradedProj.ι ![S₀, S₁] 1)`, and admits the
finite-sum descent morphism from `Spec (.of (powers (X 0 + X 1)).Potion)` over
`Spec (.of (ULift (𝒜 0)))`. -/
theorem mvPolynomial_fin2_multigradedProj_witness :
    let w : Fin 2 → ℤ := fun _ ↦ 1
    let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℤ w
    let _ : GradedAlgebra 𝒜 := MvPolynomial.weightedGradedAlgebra ℤ w
    let hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈ 𝒜 1 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
        (MvPolynomial.isWeightedHomogeneous_X ℤ w 0)
    let hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈ 𝒜 1 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
        (MvPolynomial.isWeightedHomogeneous_X ℤ w 1)
    let hx01 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈ 𝒜 1 :=
      Submodule.add_mem _ hx0 hx1
    let hf_mem : ∀ p : Fin 2,
        (if p = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) else MvPolynomial.X 1) ∈
          𝒜 1 := fun p ↦ by fin_cases p <;> [exact hx0; exact hx1]
    ∃ (S₀ S₁ S₀₁ : GoodPotionIngredient 𝒜) (ℱ : Fin 2 → GoodPotionIngredient 𝒜),
      S₀.toHomogeneousSubmonoid = powers ⟨1, hx0⟩ ∧
      S₁.toHomogeneousSubmonoid = powers ⟨1, hx1⟩ ∧
      S₀₁ = S₀ ⊔ S₁ ∧ ℱ = ![S₀, S₁] ∧
      Nontrivial (MultigradedProj ℱ) ∧
      Nontrivial (pullback (MultigradedProj.ι ℱ 0) (MultigradedProj.ι ℱ 1) : Scheme) ∧
      (∃ (x₀ : Spec (.of (ℱ 0).Potion)) (x₁ : Spec (.of (ℱ 1).Potion)),
        MultigradedProj.ι ℱ 0 x₀ ∉ Set.range (MultigradedProj.ι ℱ 1) ∧
          MultigradedProj.ι ℱ 1 x₁ ∉ Set.range (MultigradedProj.ι ℱ 0)) ∧
      ∃ (hcRel : (powers ⟨1, hx01⟩).IsRelevant)
        (_ : ∀ p : Fin 2, (powers ⟨1, hf_mem p⟩).IsRelevant)
        (g : Spec (.of (powersGoodPotionIngredient hx01 hcRel).Potion) ⟶ MultigradedProj ℱ),
        g ≫ toSpecZero ℱ = Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
          (powersGoodPotionIngredient hx01 hcRel).toHomogeneousSubmonoid)) := by
  intro w 𝒜 _ hx0 hx1 hx01 hf_mem
  have hrel0 := isRelevant_powers_one hx0; have hrel1 := isRelevant_powers_one hx1
  have hrel01 := isRelevant_powers_one hx01
  let S₀ := powersGoodPotionIngredient hx0 hrel0; let S₁ := powersGoodPotionIngredient hx1 hrel1
  let S₀₁ := S₀ ⊔ S₁; let ℱ : Fin 2 → GoodPotionIngredient 𝒜 := ![S₀, S₁]
  have hfRel : ∀ p : Fin 2, (powers ⟨1, hf_mem p⟩).IsRelevant := fun p ↦ by
    fin_cases p <;> [exact hrel0; exact hrel1]
  have hsum : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      ∑ p : Fin 2, (if p = 0 then MvPolynomial.X 0 else MvPolynomial.X 1) := by
    simp [Fin.sum_univ_two]
  let ev11 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval (fun _ ↦ 1)
  have hev11_unit : ∀ s : S₀₁.toSubmonoid, IsUnit (ev11 s) := fun ⟨s, hs⟩ ↦ by
    have hs' : s ∈ S₀.toSubmonoid ⊔ S₁.toSubmonoid := hs
    rw [Submonoid.mem_sup] at hs'; obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := hs'; simp [ev11]
  let ev11Pot : S₀₁.Potion →+* ℤ := (IsLocalization.lift (M := S₀₁.toSubmonoid) hev11_unit).comp
    (algebraMap S₀₁.Potion (Localization S₀₁.toSubmonoid))
  have hev11_two :
      ev11Pot (HomogeneousLocalization.fromZeroRingHom 𝒜 S₀₁.toSubmonoid (2 : 𝒜 0)) = 2 := by
    rw [map_ofNat, map_ofNat]
  have hbot_prime : (⊥ : Ideal ℤ).IsPrime :=
    ⟨bot_ne_top, fun {a b} hab ↦ by simpa only [Ideal.mem_bot, mul_eq_zero] using hab⟩
  have htwo_prime : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by decide)]; exact _root_.Int.prime_two
  let q₀ : Spec (.of S₀₁.Potion) := PrimeSpectrum.comap ev11Pot ⟨⊥, hbot_prime⟩
  let q₂ : Spec (.of S₀₁.Potion) := PrimeSpectrum.comap ev11Pot ⟨Ideal.span {(2 : ℤ)}, htwo_prime⟩
  have hq_ne : q₀ ≠ q₂ := fun h ↦ by
    have h2 : HomogeneousLocalization.fromZeroRingHom 𝒜 S₀₁.toSubmonoid (2 : 𝒜 0) ∈ q₂.asIdeal := by
      change ev11Pot _ ∈ Ideal.span {(2 : ℤ)}; rw [hev11_two]; exact Ideal.mem_span_singleton_self 2
    rw [← h] at h2; change ev11Pot _ ∈ (⊥ : Ideal ℤ) at h2
    rw [hev11_two, Ideal.mem_bot] at h2; omega
  have hpb_nontriv :
      Nontrivial (pullback (MultigradedProj.ι ℱ 0) (MultigradedProj.ι ℱ 1) : Scheme) := by
    let iso := pullbackιIso ℱ 0 1; refine ⟨iso.inv q₀, iso.inv q₂, fun h ↦ hq_ne ?_⟩
    exact (Scheme.inv_hom_apply iso q₀).symm.trans ((congr_arg iso.hom h).trans
      (Scheme.inv_hom_apply iso q₂))
  let ev10 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![1, 0]
  have hev10_unit : ∀ s : (ℱ 0).toSubmonoid, IsUnit (ev10 s) := fun ⟨s, hs⟩ ↦ by
    obtain ⟨i, rfl⟩ := hs; simp [ev10]
  let ev10Pot : (ℱ 0).Potion →+* ℤ := (IsLocalization.lift (M := (ℱ 0).toSubmonoid) hev10_unit).comp
    (algebraMap (ℱ 0).Potion (Localization (ℱ 0).toSubmonoid))
  let x₀ : Spec (.of (ℱ 0).Potion) := PrimeSpectrum.comap ev10Pot ⟨⊥, hbot_prime⟩
  let frac10 : (ℱ 0).Potion := HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X 1, hx1⟩, ⟨MvPolynomial.X 0, hx0⟩, ⟨1, pow_one _⟩⟩
  have hx₀_not_range : MultigradedProj.ι ℱ 0 x₀ ∉ Set.range (MultigradedProj.ι ℱ 1) :=
    not_mem_range_of_vanish_inv ℱ 0 1 x₀ frac10
      (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, hx0⟩, ⟨MvPolynomial.X 1, hx1⟩,
        le_sup_left (a := (ℱ 1).toHomogeneousSubmonoid) (b := (ℱ 0).toHomogeneousSubmonoid)
          ⟨1, pow_one _⟩⟩)
      (by change IsLocalization.lift hev10_unit frac10.val = 0
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
          simp [ev10])
      (by apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, Potion.inclusion_mk,
            HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
            ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [mul_comm (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)]⟩)
  let ev01 : MvPolynomial (Fin 2) ℤ →+* ℤ := MvPolynomial.eval ![0, 1]
  have hev01_unit : ∀ s : (ℱ 1).toSubmonoid, IsUnit (ev01 s) := fun ⟨s, hs⟩ ↦ by
    obtain ⟨i, rfl⟩ := hs; simp [ev01]
  let ev01Pot : (ℱ 1).Potion →+* ℤ := (IsLocalization.lift (M := (ℱ 1).toSubmonoid) hev01_unit).comp
    (algebraMap (ℱ 1).Potion (Localization (ℱ 1).toSubmonoid))
  let x₁ : Spec (.of (ℱ 1).Potion) := PrimeSpectrum.comap ev01Pot ⟨⊥, hbot_prime⟩
  let frac01 : (ℱ 1).Potion := HomogeneousLocalization.mk
    ⟨1, ⟨MvPolynomial.X 0, hx0⟩, ⟨MvPolynomial.X 1, hx1⟩, ⟨1, pow_one _⟩⟩
  have hx₁_not_range : MultigradedProj.ι ℱ 1 x₁ ∉ Set.range (MultigradedProj.ι ℱ 0) :=
    not_mem_range_of_vanish_inv ℱ 1 0 x₁ frac01
      (HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, hx1⟩, ⟨MvPolynomial.X 0, hx0⟩,
        le_sup_left (a := (ℱ 0).toHomogeneousSubmonoid) (b := (ℱ 1).toHomogeneousSubmonoid)
          ⟨1, pow_one _⟩⟩)
      (by change IsLocalization.lift hev01_unit frac01.val = 0
          rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
          simp [ev01])
      (by apply HomogeneousLocalization.val_injective
          rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, Potion.inclusion_mk,
            HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, Localization.mk_mul,
            ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [mul_comm (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)]⟩)
  have hproj_nontriv : Nontrivial (MultigradedProj ℱ) :=
    ⟨MultigradedProj.ι ℱ 0 x₀, MultigradedProj.ι ℱ 1 x₁, fun h ↦ hx₀_not_range ⟨x₁, h.symm⟩⟩
  have hℱ_eq : (fun p : Fin 2 ↦ powersGoodPotionIngredient (hf_mem p) (hfRel p)) = ℱ := by
    funext p; fin_cases p <;> rfl
  let g : Spec (.of (powersGoodPotionIngredient hx01 hrel01).Potion) ⟶ MultigradedProj ℱ :=
    sumOpenCoverHom hx01 hrel01 _ hf_mem hfRel hsum ≫ eqToHom (congrArg MultigradedProj hℱ_eq)
  have hg : g ≫ toSpecZero ℱ = Spec.map (CommRingCat.ofHom (fromZeroLiftedRingHom (𝒜 := 𝒜)
      (powersGoodPotionIngredient hx01 hrel01).toHomogeneousSubmonoid)) := by
    rw [Category.assoc, eqToHom_comp_toSpecZero hℱ_eq]
    exact sumOpenCoverHom_toSpecZero hx01 hrel01 _ hf_mem hfRel hsum
  exact ⟨S₀, S₁, S₀₁, ℱ, rfl, rfl, rfl, rfl, hproj_nontriv, hpb_nontriv,
    ⟨x₀, x₁, hx₀_not_range, hx₁_not_range⟩, hrel01, hfRel, g, hg⟩
end MultigradedProj
end Witness
end AlgebraicGeometry
