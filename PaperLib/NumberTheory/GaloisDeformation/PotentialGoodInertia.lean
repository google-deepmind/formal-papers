module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.NumberTheory.LocalField.AdicCompletion

import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.TorsionCriterion
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Unramified

/-!
# Mod-`p` Inertia Image Under Potential Good Reduction

This module defines the local mod-`n` inertia image of an elliptic curve over a nonarchimedean
local field, bridges it to the global mod-`p` inertia image at a height-one prime `v`, and proves
the Serre–Tate inertia order bound for elliptic curves with potential good reduction at tame
primes `v ∤ p` (`p ≥ 5`).

## Main definitions

- `PaperLib.NumberTheory.localInertiaImage`: the image of the local inertia group
  `TauCeti.inertiaSubgroup F` under the mod-`n` Galois representation `W.modPGaloisRep F n`.

## Main results

- `PaperLib.NumberTheory.natCard_localInertiaImage_smul`: invariance of the cardinality of the
  local inertia image under admissible Weierstrass variable changes.
- `PaperLib.NumberTheory.natCard_modPInertiaImage_eq_local`: equality between the cardinality of
  the global mod-`p` inertia image at `v` and the local inertia image over `v.adicCompletion K`.
- `PaperLib.NumberTheory.not_dvd_inertia_of_hasPotentialGoodReduction_of_prime_ge_five`: at a
  prime `v ∤ p` (`p ≥ 5`) of potential good reduction, `p` does not divide
  `Nat.card (W.modPInertiaImage v p)`.

## References

- J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) 88 (1968),
  no. 3, 492–517. DOI: `10.2307/1970722`.
- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), no. 8, 1395–1415, Lemma 3.4.
  DOI: `10.1112/s0010437x14007957`.
-/

public section

universe u

open scoped NumberField

namespace PaperLib.NumberTheory

/-! ### Section 1: Group theory and torsion automorphism cardinality helpers -/

private lemma dvr_dvd_or_dvd {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (a b : R) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a = 0
  · exact Or.inr (ha ▸ dvd_zero b)
  by_cases hb : b = 0
  · exact Or.inl (hb ▸ dvd_zero a)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb hϖ
  rcases le_total m n with hmn | hnm
  · exact Or.inl (hm.dvd_iff_dvd_left.mpr (hn.dvd_iff_dvd_right.mpr (pow_dvd_pow ϖ hmn)))
  · exact Or.inr (hn.dvd_iff_dvd_left.mpr (hm.dvd_iff_dvd_right.mpr (pow_dvd_pow ϖ hnm)))

private lemma natCard_range_dvd_of_ker_le {G H₁ H₂ : Type*} [Group G] [Group H₁] [Group H₂]
    (φ : G →* H₁) (ψ : G →* H₂) (hker : φ.ker ≤ ψ.ker) [Finite φ.range] :
    Nat.card ψ.range ∣ Nat.card φ.range := by
  let e₁ : G ⧸ φ.ker ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  let e₂ : G ⧸ ψ.ker ≃* ψ.range := QuotientGroup.quotientKerEquivRange ψ
  have _ : Finite (G ⧸ φ.ker) := Finite.of_equiv φ.range e₁.symm.toEquiv
  let q : G ⧸ φ.ker →* G ⧸ ψ.ker := QuotientGroup.map φ.ker ψ.ker (MonoidHom.id G) hker
  have hsurj : Function.Surjective q := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hcard_q : Nat.card (G ⧸ ψ.ker) = Nat.card q.range := by
    rw [MonoidHom.range_eq_top.mpr hsurj]
    exact (Nat.card_congr (Equiv.Set.univ (G ⧸ ψ.ker))).symm
  have hdvd : Nat.card q.range ∣ Nat.card (G ⧸ φ.ker) := by
    have hmul := Subgroup.card_mul_index q.ker
    have hidx : q.ker.index = Nat.card q.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange q).toEquiv
    rw [hidx] at hmul
    exact ⟨Nat.card q.ker, by rw [mul_comm, hmul]⟩
  rw [← Nat.card_congr e₂.toEquiv, hcard_q, ← Nat.card_congr e₁.toEquiv]
  exact hdvd

private lemma natCard_addAut_fin2_zmod_eq (q : ℕ) [Fact q.Prime] :
    Nat.card (AddAut (Fin 2 → ZMod q)) =
      (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q × ZMod q ↦
        t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0).card := by
  let S := { t : ZMod q × ZMod q × ZMod q × ZMod q // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0 }
  let toS : AddAut (Fin 2 → ZMod q) → S := fun e ↦
    let f : (Fin 2 → ZMod q) ≃ₗ[ZMod q] (Fin 2 → ZMod q) :=
      { (AddMonoidHom.toZModLinearMap q e.toAddMonoidHom) with
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv }
    let M : Matrix (Fin 2) (Fin 2) (ZMod q) := LinearMap.toMatrix' f.toLinearMap
    let M' : Matrix (Fin 2) (Fin 2) (ZMod q) := LinearMap.toMatrix' f.symm.toLinearMap
    have hdet : M.det ≠ 0 := by
      intro h0
      have hmul : M * M' = 1 := by
        rw [← LinearMap.toMatrix'_mul]
        change LinearMap.toMatrix' (f.toLinearMap.comp f.symm.toLinearMap) = 1
        simp
      have h1 : (M * M').det = 1 := by rw [hmul, Matrix.det_one]
      rw [Matrix.det_mul, h0, zero_mul] at h1
      exact zero_ne_one h1
    ⟨(M 0 0, M 0 1, M 1 0, M 1 1), by simpa [Matrix.det_fin_two] using hdet⟩
  let ofS : S → AddAut (Fin 2 → ZMod q) := fun ⟨(a, b, c, d), h⟩ ↦
    let Δ := a * d - b * c
    have hΔ : Δ ≠ 0 := h
    { toFun := fun v ↦ ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      invFun := fun w ↦ ![Δ⁻¹ * (d * w 0 - b * w 1), Δ⁻¹ * (-c * w 0 + a * w 1)]
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · change Δ⁻¹ * (d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1)) = v 0
          have : d * (a * v 0 + b * v 1) - b * (c * v 0 + d * v 1) = Δ * v 0 := by
            dsimp [Δ]; ring
          rw [this, inv_mul_cancel_left₀ hΔ]
        · change Δ⁻¹ * (-c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1)) = v 1
          have : -c * (a * v 0 + b * v 1) + a * (c * v 0 + d * v 1) = Δ * v 1 := by
            dsimp [Δ]; ring
          rw [this, inv_mul_cancel_left₀ hΔ]
      right_inv := fun w ↦ by
        ext i; fin_cases i
        · change a * (Δ⁻¹ * (d * w 0 - b * w 1)) + b * (Δ⁻¹ * (-c * w 0 + a * w 1)) = w 0
          have : a * (Δ⁻¹ * (d * w 0 - b * w 1)) + b * (Δ⁻¹ * (-c * w 0 + a * w 1)) =
              Δ⁻¹ * Δ * w 0 := by dsimp [Δ]; ring
          rw [this, inv_mul_cancel₀ hΔ, one_mul]
        · change c * (Δ⁻¹ * (d * w 0 - b * w 1)) + d * (Δ⁻¹ * (-c * w 0 + a * w 1)) = w 1
          have : c * (Δ⁻¹ * (d * w 0 - b * w 1)) + d * (Δ⁻¹ * (-c * w 0 + a * w 1)) =
              Δ⁻¹ * Δ * w 1 := by dsimp [Δ]; ring
          rw [this, inv_mul_cancel₀ hΔ, one_mul]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  have eEquiv : AddAut (Fin 2 → ZMod q) ≃ S :=
    { toFun := toS
      invFun := ofS
      left_inv := fun e ↦ by
        let f : (Fin 2 → ZMod q) →ₗ[ZMod q] (Fin 2 → ZMod q) :=
          AddMonoidHom.toZModLinearMap q e.toAddMonoidHom
        ext v i
        have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
          ext j; fin_cases j <;> simp
        have hfv : e v = v 0 • e (Pi.single 0 1) + v 1 • e (Pi.single 1 1) := by
          change f v = v 0 • f (Pi.single 0 1) + v 1 • f (Pi.single 1 1)
          conv_lhs => rw [hv]
          rw [map_add, map_smul, map_smul]
        fin_cases i
        · change e (Pi.single 0 1) 0 * v 0 + e (Pi.single 1 1) 0 * v 1 = e v 0
          rw [hfv]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · change e (Pi.single 0 1) 1 * v 0 + e (Pi.single 1 1) 1 * v 1 = e v 1
          rw [hfv]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      right_inv := fun ⟨(a, b, c, d), h⟩ ↦ by
        ext <;>
          · simp only [toS, LinearMap.toMatrix'_apply, AddMonoidHom.toZModLinearMap]
            change (ofS ⟨(a, b, c, d), h⟩ (Pi.single _ 1)) _ = _
            simp [ofS] }
  rw [Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma not_dvd_natCard_addAut_of_card_eq_nine
    {M : Type*} [AddCommGroup M] (hcard : Nat.card M = 9) (htor : ∀ x : M, 3 • x = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ∣ Nat.card (AddAut M) := by
  let _ : Module (ZMod 3) M := AddCommGroup.zmodModule htor
  have _ : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have hfin : Module.finrank (ZMod 3) M = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := M)
    rw [hcard, Nat.card_zmod] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by simpa using h.symm)
  let e : M ≃+ (Fin 2 → ZMod 3) :=
    (Module.finBasisOfFinrankEq (ZMod 3) M hfin).equivFun.toAddEquiv
  let eAut : AddAut M ≃ AddAut (Fin 2 → ZMod 3) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  rw [Nat.card_congr eAut, natCard_addAut_fin2_zmod_eq 3]
  have h48 : (Finset.univ.filter fun t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 ↦
      t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0).card = 48 := by decide
  rw [h48]
  intro hdvd
  have hprime_dvd : p ∣ 2 ∨ p ∣ 3 := by
    have hfact : 48 = 2 ^ 4 * 3 := by norm_num
    rw [hfact] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h3
    · exact Or.inl (hp.dvd_of_dvd_pow h2)
    · exact Or.inr h3
  rcases hprime_dvd with h2 | h3
  · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  · exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)

private lemma not_dvd_natCard_addAut_of_card_eq_four
    {M : Type*} [AddCommGroup M] (hcard : Nat.card M = 4) (htor : ∀ x : M, 2 • x = 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ∣ Nat.card (AddAut M) := by
  let _ : Module (ZMod 2) M := AddCommGroup.zmodModule htor
  have _ : Finite M := Nat.finite_of_card_ne_zero (by omega)
  have hfin : Module.finrank (ZMod 2) M = 2 := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := M)
    rw [hcard, Nat.card_zmod] at h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by simpa using h.symm)
  let e : M ≃+ (Fin 2 → ZMod 2) :=
    (Module.finBasisOfFinrankEq (ZMod 2) M hfin).equivFun.toAddEquiv
  let eAut : AddAut M ≃ AddAut (Fin 2 → ZMod 2) :=
    { toFun := fun φ ↦ e.symm.trans (φ.trans e)
      invFun := fun ψ ↦ e.trans (ψ.trans e.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  rw [Nat.card_congr eAut, natCard_addAut_fin2_zmod_eq 2]
  have h6 : (Finset.univ.filter fun t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 ↦
      t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0).card = 6 := by decide
  rw [h6]
  intro hdvd
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases p
  · norm_num at hdvd
  · norm_num at hp

private lemma not_dvd_natCard_addAut_of_torsion_four
    {M : Type*} [AddCommGroup M] [Finite M]
    (htor4 : ∀ x : M, 4 • x = 0)
    (hcard2 : Nat.card (AddSubgroup.torsionBy M (2 : ℤ)) = 4)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ p ∣ Nat.card (AddAut M) := by
  let T₂ := AddSubgroup.torsionBy M (2 : ℤ)
  have hT₂_tor : ∀ x : T₂, 2 • x = 0 := fun x ↦ Subtype.ext (by
    rw [AddSubgroup.coe_nsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.property)
  let r : Multiplicative (AddAut M) →* Multiplicative (AddAut T₂) :=
    { toFun := fun φ ↦ Multiplicative.ofAdd
        (AddEquiv.torsionByCongr (Multiplicative.toAdd φ) (2 : ℤ))
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply AddEquiv.ext
        intro x
        apply Subtype.ext
        simp only [toAdd_ofAdd, toAdd_one]
        rw [AddEquiv.torsionByCongr_apply_coe]
        rfl
      map_mul' := fun φ ψ ↦ by
        apply Multiplicative.toAdd.injective
        apply AddEquiv.ext
        intro x
        apply Subtype.ext
        simp only [toAdd_ofAdd, toAdd_mul]
        rw [AddEquiv.torsionByCongr_apply_coe, AddAut.add_apply, AddAut.add_apply,
          AddEquiv.torsionByCongr_apply_coe, AddEquiv.torsionByCongr_apply_coe] }
  have _ : Finite (Multiplicative (AddAut M)) := by
    have : Finite (M → M) := inferInstance
    exact Finite.of_injective (fun φ : Multiplicative (AddAut M) ↦
      ((Multiplicative.toAdd φ : AddAut M) : M → M)) (fun φ ψ h ↦ by
      apply Multiplicative.toAdd.injective; exact DFunLike.ext' h)
  have hcard_mul : Nat.card (Multiplicative (AddAut M)) =
      Nat.card r.ker * Nat.card r.range := by
    have h := Subgroup.card_mul_index r.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange r).toEquiv] at h
    exact h.symm
  rw [show Nat.card (AddAut M) = Nat.card (Multiplicative (AddAut M)) from
    Nat.card_congr Multiplicative.ofAdd, hcard_mul]
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with hker | hrange
  · have _ : Fintype r.ker := Fintype.ofFinite r.ker
    have _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ :=
      exists_prime_orderOf_dvd_card (G := r.ker) p (by rwa [← Nat.card_eq_fintype_card])
    have hg_sq : g ^ 2 = 1 := by
      apply Subtype.ext
      apply Multiplicative.toAdd.injective
      ext x
      have hfix : ∀ y : M, 2 • y = 0 → Multiplicative.toAdd g.val y = y := by
        intro y hy
        have hyT : y ∈ T₂ := AddSubgroup.torsionBy.nsmul_iff.mpr hy
        have hmem : r g.val = 1 := g.property
        have h0 := congrArg (fun f ↦ ((Multiplicative.toAdd f) ⟨y, hyT⟩ : M)) hmem
        simp only [r, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
          AddAut.zero_apply] at h0
        rw [AddEquiv.torsionByCongr_apply_coe] at h0
        exact h0
      have hdiff_tor : 2 • (Multiplicative.toAdd g.val x - x) = 0 := by
        rw [smul_sub, ← map_nsmul]
        have h2x : 2 • (2 • x) = 0 := by rw [← mul_nsmul]; exact htor4 x
        rw [hfix (2 • x) h2x, sub_self]
      have hfix_diff : Multiplicative.toAdd g.val (Multiplicative.toAdd g.val x - x) =
          Multiplicative.toAdd g.val x - x := hfix _ hdiff_tor
      rw [map_sub] at hfix_diff
      have hcomp : ((Multiplicative.toAdd (g.val ^ 2) : AddAut M) x) =
          Multiplicative.toAdd g.val (Multiplicative.toAdd g.val x) := by
        rw [sq, toAdd_mul, AddAut.add_apply]
      rw [Subgroup.coe_pow, hcomp, show Multiplicative.toAdd g.val (Multiplicative.toAdd g.val x) =
          2 • (Multiplicative.toAdd g.val x - x) + x by
            rw [two_nsmul]; rw [sub_eq_iff_eq_add] at hfix_diff; rw [hfix_diff]; abel,
        hdiff_tor, zero_add]
      simp
    have hord_dvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg_sq
    rw [hg] at hord_dvd
    exact absurd (Nat.le_of_dvd (by norm_num) hord_dvd) (by omega)
  · have hdvd2 : Nat.card r.range ∣ Nat.card (AddAut T₂) := by
      have h := Subgroup.card_subgroup_dvd_card r.range
      rwa [Nat.card_congr Multiplicative.toAdd] at h
    exact not_dvd_natCard_addAut_of_card_eq_four hcard2 hT₂_tor hp hp5 (dvd_trans hrange hdvd2)

/-! ### Section 2: Local completion valuation and inertia bridges -/

private lemma valuedAdicCompletion_algebraMap {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = (v.valuation K) x := by
  rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
  exact IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

private lemma mem_integer_adicCompletion_algebraMap_iff {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    algebraMap K (v.adicCompletion K) x ∈ (ValuativeRel.valuation (v.adicCompletion K)).integer ↔
      (v.valuation K) x ≤ 1 := by
  have heq := ValuativeRel.isEquiv (Valued.v (R := v.adicCompletion K))
    (ValuativeRel.valuation (v.adicCompletion K))
  rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation (v.adicCompletion K)),
    ← heq, map_one, valuedAdicCompletion_algebraMap]

private lemma isInteger_localization_iff_valuation_le_one {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) x ↔ (v.valuation K) x ≤ 1 := by
  let R := Localization.AtPrime v.asIdeal
  have hmk_div : ∀ (a : 𝓞 K) (b : v.asIdeal.primeCompl),
      algebraMap R K (IsLocalization.mk' R a b) =
        algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b := by
    intro a b
    have h1 : algebraMap R K (IsLocalization.mk' R a b) * algebraMap (𝓞 K) K (b : 𝓞 K) =
        algebraMap (𝓞 K) K a := by
      have htb : algebraMap (𝓞 K) K (b : 𝓞 K) =
          algebraMap R K (algebraMap (𝓞 K) R (b : 𝓞 K)) :=
        IsScalarTower.algebraMap_apply (𝓞 K) R K (b : 𝓞 K)
      have hta : algebraMap (𝓞 K) K a = algebraMap R K (algebraMap (𝓞 K) R a) :=
        IsScalarTower.algebraMap_apply (𝓞 K) R K a
      rw [htb, hta, ← map_mul, mul_comm, IsLocalization.mk'_spec' R a b]
    have hb0 : algebraMap (𝓞 K) K (b : 𝓞 K) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective (𝓞 K) K)
        (v.asIdeal.primeCompl_le_nonZeroDivisors b.property)
    exact eq_div_of_mul_eq hb0 h1
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl y
    rw [hmk_div, Valuation.map_div,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    have hb : v.intValuation (b : 𝓞 K) = 1 :=
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr b.property
    rw [hb, div_one]
    exact v.intValuation_le_one a
  · intro hle
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    have hb0 : algebraMap (𝓞 K) K b ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective (𝓞 K) K) hb
    have hval : v.intValuation a ≤ v.intValuation b := by
      have hdiv : (v.valuation K) (algebraMap (𝓞 K) K a) /
          (v.valuation K) (algebraMap (𝓞 K) K b) ≤ 1 := by
        simpa [Valuation.map_div] using hle
      have hvb0 : (v.valuation K) (algebraMap (𝓞 K) K b) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr hb0
      rw [div_le_one₀ (pos_iff_ne_zero.mpr hvb0)] at hdiv
      simpa [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] using hdiv
    rcases dvr_dvd_or_dvd (algebraMap (𝓞 K) R b) (algebraMap (𝓞 K) R a) with
        ⟨c, hc⟩ | ⟨c, hc⟩
    · refine ⟨c, ?_⟩
      have h1 : algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K b * algebraMap R K c := by
        have := congrArg (algebraMap R K) hc
        simpa [IsScalarTower.algebraMap_apply (𝓞 K) R K] using this
      exact (div_eq_iff hb0).mpr (by rw [mul_comm, h1]) |>.symm
    · by_cases hcu : IsUnit c
      · obtain ⟨u, rfl⟩ := hcu
        refine ⟨(u⁻¹ : Rˣ), ?_⟩
        have h1 : algebraMap (𝓞 K) K b * algebraMap R K (u⁻¹ : Rˣ) = algebraMap (𝓞 K) K a := by
          have hc' : algebraMap (𝓞 K) R b * (u⁻¹ : Rˣ).val = algebraMap (𝓞 K) R a := by
            rw [hc, mul_assoc, Units.mul_inv, mul_one]
          have := congrArg (algebraMap R K) hc'
          simpa [IsScalarTower.algebraMap_apply (𝓞 K) R K] using this
        exact (div_eq_iff hb0).mpr (by rw [mul_comm, h1.symm]) |>.symm
      · exfalso
        obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl c
        have hr_mem : r ∈ v.asIdeal := by
          by_contra hr
          have hur : IsUnit (algebraMap (𝓞 K) R r) :=
            IsLocalization.map_units R (⟨r, hr⟩ : v.asIdeal.primeCompl)
          have hspec : algebraMap (𝓞 K) R (s : 𝓞 K) * IsLocalization.mk' R r s =
              algebraMap (𝓞 K) R r := IsLocalization.mk'_spec' R r s
          have hunit : IsUnit (IsLocalization.mk' R r s) :=
            isUnit_of_mul_isUnit_right (hspec.symm ▸ hur)
          exact hcu hunit
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0, map_zero, zero_mul] at hc
          have hb' : algebraMap (𝓞 K) K b = 0 := by
            have := congrArg (algebraMap R K) hc
            simpa [IsScalarTower.algebraMap_apply (𝓞 K) R K] using this
          exact hb0 hb'
        have h1 : algebraMap (𝓞 K) K b =
            algebraMap (𝓞 K) K a * (algebraMap (𝓞 K) K r / algebraMap (𝓞 K) K s) := by
          have := congrArg (algebraMap R K) hc
          simpa [IsScalarTower.algebraMap_apply (𝓞 K) R K, hmk_div] using this
        have hv_eq : v.intValuation b = v.intValuation a * v.intValuation r := by
          have := congrArg (v.valuation K) h1
          rw [Valuation.map_mul, Valuation.map_div,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
            IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr s.property,
            div_one] at this
          exact this
        have hr_lt : v.intValuation r < 1 :=
          lt_of_le_of_ne (v.intValuation_le_one r)
            (mt IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mp
              (not_not.mpr hr_mem))
        have hva_pos : 0 < v.intValuation a :=
          pos_iff_ne_zero.mpr (v.intValuation_ne_zero a ha0)
        have hlt : v.intValuation a * v.intValuation r < v.intValuation a * 1 :=
          mul_lt_mul_of_pos_left hr_lt hva_pos
        rw [mul_one, ← hv_eq] at hlt
        exact not_lt_of_ge hval hlt

/-- Potential good reduction of an elliptic curve `W` at the localization `𝒪_{K,v}` is equivalent
to potential good reduction of its base change over the completion `v.adicCompletion K`. -/
theorem hasPotentialGoodReduction_adicCompletion_iff {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal) ↔
      (W.baseChange (v.adicCompletion K)).HasPotentialGoodReduction
        (ValuativeRel.valuation (v.adicCompletion K)).integer := by
  have _ : (W.baseChange (v.adicCompletion K)).IsElliptic := inferInstance
  have hj : (W.baseChange (v.adicCompletion K)).j = algebraMap K (v.adicCompletion K) W.j :=
    WeierstrassCurve.map_j W (algebraMap K (v.adicCompletion K))
  rw [WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j,
    WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j,
    isInteger_localization_iff_valuation_le_one, hj,
    show IsLocalization.IsInteger (ValuativeRel.valuation (v.adicCompletion K)).integer
        (algebraMap K (v.adicCompletion K) W.j) ↔
      algebraMap K (v.adicCompletion K) W.j ∈
        (ValuativeRel.valuation (v.adicCompletion K)).integer from
      ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun h ↦ ⟨⟨_, h⟩, rfl⟩⟩,
    mem_integer_adicCompletion_algebraMap_iff]

/-- If `(p : 𝓞 K) ∉ v.asIdeal`, then `p` is nonzero in the residue field of the completion
`v.adicCompletion K`. -/
theorem natCast_ne_zero_residueField_adicCompletion {K : Type u} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {p : ℕ} (hvp : (p : 𝓞 K) ∉ v.asIdeal) :
    (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) ≠ 0 := by
  let K_v := v.adicCompletion K
  let O_v := ↥(ValuativeRel.valuation K_v).integer
  have hp_val : Valued.v (p : K_v) = 1 := by
    have h1 : (p : K_v) = algebraMap K K_v (algebraMap (𝓞 K) K (p : 𝓞 K)) := by simp
    rw [h1, valuedAdicCompletion_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
    exact hvp
  have hp_unit : IsUnit (p : O_v) := by
    have heq := ValuativeRel.isEquiv (Valued.v (R := K_v)) (ValuativeRel.valuation K_v)
    have hle1 : (ValuativeRel.valuation K_v) (p : K_v) ≤ 1 := by
      rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one, hp_val]
    have hge1 : 1 ≤ (ValuativeRel.valuation K_v) (p : K_v) := by
      rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one, hp_val]
    have hp_val_eq : (ValuativeRel.valuation K_v) (p : K_v) = 1 := le_antisymm hle1 hge1
    have hp_ne : (p : K_v) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hp_val_eq; exact zero_ne_one hp_val_eq
    have hinv_mem : (p : K_v)⁻¹ ∈ (ValuativeRel.valuation K_v).integer := by
      rw [Valuation.mem_integer_iff, map_inv₀, hp_val_eq, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(p : K_v)⁻¹, hinv_mem⟩, Subtype.ext ?_⟩
    change ((p : O_v) : K_v) * (p : K_v)⁻¹ = 1
    rw [Subring.coe_natCast, mul_inv_cancel₀ hp_ne]
  have hres_unit : IsUnit ((IsLocalRing.residue O_v) (p : O_v)) := hp_unit.map _
  simpa using hres_unit.ne_zero

/-- The additive normalized valuation on `v.adicCompletion K` agrees with `(v.valuation K).ord` on
nonzero elements of `K`. -/
theorem toAdd_normalizedValuation_adicCompletion_algebraMap
    {K : Type u} [Field K] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) :
    Multiplicative.toAdd (TauCeti.normalizedValuation (v.adicCompletion K)
      (Units.mk0 (algebraMap K (v.adicCompletion K) x)
        ((map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hx))) =
      (v.valuation K).ord x := by
  let K_v := v.adicCompletion K
  let w : K_vˣ →* Multiplicative ℤ :=
    { toFun := fun u ↦ Multiplicative.ofAdd (-(Valued.v (u : K_v)).log)
      map_one' := by simp
      map_mul' := fun a b ↦ by
        have ha : Valued.v (a : K_v) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
        have hb : Valued.v (b : K_v) ≠ 0 := (Valuation.ne_zero_iff _).mpr b.ne_zero
        simp only [Units.val_mul, map_mul, WithZero.log_mul ha hb, neg_add, ofAdd_add] }
  have heq := ValuativeRel.isEquiv (Valued.v (R := K_v)) (ValuativeRel.valuation K_v)
  have hw_unit : ∀ u : K_vˣ, (ValuativeRel.valuation K_v) ↑u = 1 → w u = 1 := by
    intro u hu
    have hvu : Valued.v (u : K_v) = 1 := by
      apply le_antisymm
      · rw [← map_one (Valued.v (R := K_v)), heq, map_one]; exact le_of_eq hu
      · rw [← map_one (Valued.v (R := K_v)), heq, map_one]; exact le_of_eq hu.symm
    simp [w, hvu]
  obtain ⟨π, hπ_unif⟩ := TauCeti.exists_isUniformizer K_v
  obtain ⟨ϖ, hϖ_irr, hϖ_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K_v π).mp hπ_unif
  have hϖ_ne : (ϖ : K_v) ≠ 0 := by rw [hϖ_eq]; exact π.ne_zero
  have hϖ_val : Valued.v (ϖ : K_v) = WithZero.exp (-1 : ℤ) := by
    have hlt1 : Valued.v (ϖ : K_v) < 1 := by
      have hle : Valued.v (ϖ : K_v) ≤ 1 := by
        rw [← map_one (Valued.v (R := K_v)), heq, map_one]
        exact Valuation.mem_integer_iff _ _ |>.mp ϖ.property
      refine lt_of_le_of_ne hle fun h1 ↦ hϖ_irr.not_isUnit ?_
      have hval1 : (ValuativeRel.valuation K_v) (ϖ : K_v) = 1 := by
        apply le_antisymm
        · rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one]; exact le_of_eq h1
        · rw [← map_one (ValuativeRel.valuation K_v), ← heq, map_one]; exact le_of_eq h1.symm
      refine isUnit_iff_exists_inv.mpr ⟨⟨(ϖ : K_v)⁻¹, ?_⟩, Subtype.ext ?_⟩
      · rw [Valuation.mem_integer_iff, map_inv₀, hval1, inv_one]
      · change (ϖ : K_v) * (ϖ : K_v)⁻¹ = 1
        exact mul_inv_cancel₀ hϖ_ne
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v
      (WithZero.exp (-1 : ℤ))
    have hy_mem : y ∈ (ValuativeRel.valuation K_v).integer := by
      rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation K_v), ← heq, map_one, hy]
      exact WithZero.exp_le_exp.mpr (by norm_num)
    have hy_not_unit : ¬ IsUnit (⟨y, hy_mem⟩ : ↥(ValuativeRel.valuation K_v).integer) := by
      rintro ⟨u, hu⟩
      have hy1 : Valued.v y = 1 := by
        have hval1 : (ValuativeRel.valuation K_v) y = 1 := by
          have h1 : (ValuativeRel.valuation K_v) (u : K_v) ≤ 1 := u.val.property
          have h2 : (ValuativeRel.valuation K_v) ((u⁻¹ : _ˣ) : K_v) ≤ 1 := (u⁻¹).val.property
          have hmul : (ValuativeRel.valuation K_v) (u : K_v) *
              (ValuativeRel.valuation K_v) ((u⁻¹ : _ˣ) : K_v) = 1 := by
            rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, Subring.coe_one, map_one]
          have hu1 : (ValuativeRel.valuation K_v) (u : K_v) = 1 := by
            apply le_antisymm h1
            by_contra hlt
            push Not at hlt
            have hle_lt : (ValuativeRel.valuation K_v) (u : K_v) *
                (ValuativeRel.valuation K_v) ((u⁻¹ : _ˣ) : K_v) < 1 :=
              lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
            rw [hmul] at hle_lt
            exact lt_irrefl _ hle_lt
          simpa [show ((u : ↥(ValuativeRel.valuation K_v).integer) : K_v) = y from
            congrArg Subtype.val hu] using hu1
        apply le_antisymm
        · rw [← map_one (Valued.v (R := K_v)), heq, map_one]; exact le_of_eq hval1
        · rw [← map_one (Valued.v (R := K_v)), heq, map_one]; exact le_of_eq hval1.symm
      rw [hy] at hy1
      have : (-1 : ℤ) = 0 := WithZero.exp_injective (by rw [hy1]; rfl)
      omega
    have hdvd : ϖ ∣ ⟨y, hy_mem⟩ := by
      rcases dvr_dvd_or_dvd ϖ ⟨y, hy_mem⟩ with h | ⟨c, hc⟩
      · exact h
      · have hcu : IsUnit c := (hϖ_irr.isUnit_or_isUnit hc).resolve_left hy_not_unit
        obtain ⟨u, rfl⟩ := hcu
        exact ⟨(u⁻¹ : _ˣ), by rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩
    obtain ⟨c, hc⟩ := hdvd
    have hle : Valued.v y ≤ Valued.v (ϖ : K_v) := by
      have hcy : y = (ϖ : K_v) * (c : K_v) := congrArg Subtype.val hc
      have hc_le : Valued.v (c : K_v) ≤ 1 := by
        rw [← map_one (Valued.v (R := K_v)), heq, map_one]
        exact Valuation.mem_integer_iff _ _ |>.mp c.property
      rw [hcy, map_mul]
      exact mul_le_of_le_one_right' hc_le
    rw [hy] at hle
    have hne0 : Valued.v (ϖ : K_v) ≠ 0 := (Valuation.ne_zero_iff _).mpr hϖ_ne
    have hlog_ge : (-1 : ℤ) ≤ (Valued.v (ϖ : K_v)).log := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hne0]
      exact hle
    have hlog_lt : (Valued.v (ϖ : K_v)).log < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hne0]
      simpa using hlt1
    have hlog_eq : (Valued.v (ϖ : K_v)).log = -1 := by omega
    rw [← WithZero.exp_log hne0, hlog_eq]
  have hw_eq : w = TauCeti.normalizedValuation K_v :=
    TauCeti.eq_normalizedValuation w hw_unit hϖ_irr (by
      simp only [w, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, hϖ_val, WithZero.log_exp,
        neg_neg])
  have hx_eq := congrArg (fun f : K_vˣ →* Multiplicative ℤ ↦
    Multiplicative.toAdd (f (Units.mk0 (algebraMap K K_v x)
      ((map_ne_zero_iff _ (algebraMap K K_v).injective).mpr hx)))) hw_eq
  rw [← hx_eq]
  simp only [w, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.val_mk0, Valuation.ord_def]
  rw [show Valued.v (algebraMap K K_v x) = (v.valuation K) x from
    valuedAdicCompletion_algebraMap v x]

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

/-- The image of the local inertia group `TauCeti.inertiaSubgroup F` under the mod-`n` Galois
representation of a Weierstrass curve `W` over a nonarchimedean local field `F`. -/
noncomputable def localInertiaImage (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (n : ℕ) :
    Subgroup (Multiplicative (AddAut (W.torsionPoints F n))) :=
  ((W.modPGaloisRep F n).comp (TauCeti.inertiaSubgroup F).subtype).range

/-- Membership characterization for `localInertiaImage`. -/
theorem mem_localInertiaImage_iff {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (n : ℕ)
    (g : Multiplicative (AddAut (W.torsionPoints F n))) :
    g ∈ localInertiaImage F W n ↔
      ∃ σ ∈ TauCeti.inertiaSubgroup F, W.modPGaloisRep F n σ = g := by
  simp only [localInertiaImage, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Subtype.exists, exists_prop]

/-- An admissible change of variables over `F` preserves the cardinality of the local mod-`n`
inertia image. -/
theorem natCard_localInertiaImage_smul {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F) (n : ℕ) :
    Nat.card (localInertiaImage F (C • W) n) = Nat.card (localInertiaImage F W n) := by
  let eC := W.pointEquivVariableChange (AlgebraicClosure F) C
  let e_tor : (C • W).torsionPoints F n ≃+ W.torsionPoints F n :=
    { toFun := fun P ↦ ⟨eC P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      invFun := fun Q ↦ ⟨eC.symm Q.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.property, map_zero])⟩
      left_inv := fun P ↦ Subtype.ext (eC.symm_apply_apply P.val)
      right_inv := fun Q ↦ Subtype.ext (eC.apply_symm_apply Q.val)
      map_add' := fun P Q ↦ Subtype.ext (map_add eC P.val Q.val) }
  let ϕ : Multiplicative (AddAut ((C • W).torsionPoints F n)) ≃*
      Multiplicative (AddAut (W.torsionPoints F n)) :=
    { toFun := fun ψ ↦
        Multiplicative.ofAdd (e_tor.symm.trans ((Multiplicative.toAdd ψ).trans e_tor))
      invFun := fun ψ ↦
        Multiplicative.ofAdd (e_tor.trans ((Multiplicative.toAdd ψ).trans e_tor.symm))
      left_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      right_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      map_mul' := fun ψ₁ ψ₂ ↦ by
        apply Multiplicative.toAdd.injective; ext x; simp [AddAut.add_def] }
  have hintertwine : ∀ σ : Field.absoluteGaloisGroup F,
      ϕ ((C • W).modPGaloisRep F n σ) = W.modPGaloisRep F n σ := by
    intro σ
    apply Multiplicative.toAdd.injective
    ext Q
    obtain ⟨P, rfl⟩ := e_tor.surjective Q
    simp only [ϕ, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply]
    change eC ((Multiplicative.toAdd ((C • W).modPGaloisRep F n σ) P :
      (C • W).torsionPoints F n) : ((C • W).baseChange (AlgebraicClosure F)).toAffine.Point) =
      ((Multiplicative.toAdd (W.modPGaloisRep F n σ) (e_tor P) : W.torsionPoints F n) :
        (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    rw [WeierstrassCurve.coe_modPGaloisRep_apply, WeierstrassCurve.coe_modPGaloisRep_apply]
    exact (WeierstrassCurve.map_pointEquivVariableChange W (AlgebraicClosure F) C σ.toAlgHom
      P.val).symm
  have hrange : (localInertiaImage F (C • W) n).map ϕ.toMonoidHom = localInertiaImage F W n := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_localInertiaImage_iff]
    constructor
    · rintro ⟨x, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, (hintertwine σ).symm⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨(C • W).modPGaloisRep F n σ, ⟨σ, hσ, rfl⟩, hintertwine σ⟩
  rw [← hrange]
  exact Nat.card_congr (ϕ.subgroupMap (localInertiaImage F (C • W) n)).toEquiv

/-- The global mod-`p` inertia image `W.modPInertiaImage v p` has the same cardinality as the
local inertia image of `W.baseChange (v.adicCompletion K)`. -/
theorem natCard_modPInertiaImage_eq_local
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) [DecidableEq (AlgebraicClosure (v.adicCompletion K))] :
    Nat.card (W.modPInertiaImage v p) =
      Nat.card (localInertiaImage (v.adicCompletion K) (W.baseChange (v.adicCompletion K)) p) := by
  let K_v := v.adicCompletion K
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K_v := IsAlgClosed.lift
  have heq : W.toAffine.baseChange (AlgebraicClosure K_v) =
      ((W.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine := by
    change (W.toAffine).map (algebraMap K (AlgebraicClosure K_v)) =
      ((W.map (algebraMap K K_v)).map (algebraMap K_v (AlgebraicClosure K_v))).toAffine
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq K K_v (AlgebraicClosure K_v)]
  let f_pt : (W.baseChange (AlgebraicClosure K)).toAffine.Point →+
      ((W.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine.Point :=
    (pointCast heq).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) ι)
  have hf_inj : Function.Injective f_pt :=
    (pointCast heq).injective.comp (WeierstrassCurve.Affine.Point.map_injective ι)
  let hmap : W.torsionPoints K p →+ (W.baseChange K_v).torsionPoints K_v p :=
    { toFun := fun P ↦ ⟨f_pt P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_pt)
      map_add' := fun P Q ↦ Subtype.ext (map_add f_pt P.val Q.val) }
  have hmap_inj : Function.Injective hmap := fun P Q h ↦
    Subtype.ext (hf_inj (congrArg Subtype.val h))
  have hpK : ((p : ℤ) : AlgebraicClosure K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpKv : ((p : ℤ) : AlgebraicClosure K_v) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcard1 : Nat.card (W.torsionPoints K p) = p ^ 2 := by
    convert (W.baseChange (AlgebraicClosure K)).natCard_torsionBy (n := (p : ℤ)) hpK
    exact (Int.natAbs_natCast p).symm
  have hcard2 : Nat.card ((W.baseChange K_v).torsionPoints K_v p) = p ^ 2 := by
    convert ((W.baseChange K_v).baseChange (AlgebraicClosure K_v)).natCard_torsionBy
      (n := (p : ℤ)) hpKv
    exact (Int.natAbs_natCast p).symm
  have _ : Finite (W.torsionPoints K p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard1]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite ((W.baseChange K_v).torsionPoints K_v p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero 2 hp.ne_zero)
  let e : W.torsionPoints K p ≃+ (W.baseChange K_v).torsionPoints K_v p :=
    AddEquiv.ofBijective hmap (hmap_inj.bijective_of_nat_card_le (by rw [hcard1, hcard2]))
  let ϕ : Multiplicative (AddAut (W.torsionPoints K p)) ≃*
      Multiplicative (AddAut ((W.baseChange K_v).torsionPoints K_v p)) :=
    { toFun := fun ψ ↦ Multiplicative.ofAdd (e.symm.trans ((Multiplicative.toAdd ψ).trans e))
      invFun := fun ψ ↦ Multiplicative.ofAdd (e.trans ((Multiplicative.toAdd ψ).trans e.symm))
      left_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      right_inv := fun ψ ↦ by apply Multiplicative.toAdd.injective; ext x; simp
      map_mul' := fun ψ₁ ψ₂ ↦ by
        apply Multiplicative.toAdd.injective; ext x; simp [AddAut.add_def] }
  have hcast : ∀ (σ : TauCeti.inertiaSubgroup K_v)
      (R : (W.baseChange (AlgebraicClosure K)).toAffine.Point),
      WeierstrassCurve.Affine.Point.map σ.val.toAlgHom (f_pt R) =
        f_pt (WeierstrassCurve.Affine.Point.map
          ((WeierstrassCurve.restrictInertiaHom K v σ) :
            Gal(AlgebraicClosure K/K)).toAlgHom R) := by
    intro σ R
    have hcomm : (σ.val.toAlgHom.restrictScalars K).comp ι =
        ι.comp ((WeierstrassCurve.restrictInertiaHom K v σ) :
          Gal(AlgebraicClosure K/K)).toAlgHom := by
      ext x
      exact (WeierstrassCurve.restrictInertiaHom_commutes K v σ x).symm
    have hmap_cast : ∀ Q : (W.toAffine.baseChange (AlgebraicClosure K_v)).Point,
        WeierstrassCurve.Affine.Point.map (W' := (W.baseChange K_v).toAffine) σ.val.toAlgHom
          (pointCast heq Q) =
          pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
            (σ.val.toAlgHom.restrictScalars K) Q) := by
      intro Q
      cases Q with
      | zero =>
        cases heq
        rfl
      | some h =>
        cases heq
        rfl
    change WeierstrassCurve.Affine.Point.map σ.val.toAlgHom
        (pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) ι R)) =
      pointCast heq (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) ι
        (WeierstrassCurve.Affine.Point.map (W' := W.toAffine)
          ((WeierstrassCurve.restrictInertiaHom K v σ) :
            Gal(AlgebraicClosure K/K)).toAlgHom R))
    rw [hmap_cast, WeierstrassCurve.Affine.Point.map_map,
      WeierstrassCurve.Affine.Point.map_map, hcomm]
  have he_coe : ∀ R : W.torsionPoints K p,
      ((e R : (W.baseChange K_v).torsionPoints K_v p) :
        ((W.baseChange K_v).baseChange (AlgebraicClosure K_v)).toAffine.Point) = f_pt R.val :=
    fun _ ↦ rfl
  have hintertwine : ∀ σ : TauCeti.inertiaSubgroup K_v,
      ϕ (((W.modPGaloisRep K p).comp (WeierstrassCurve.restrictInertiaHom K v)) σ) =
        (((W.baseChange K_v).modPGaloisRep K_v p).comp
          (TauCeti.inertiaSubgroup K_v).subtype) σ := by
    intro σ
    apply Multiplicative.toAdd.injective
    ext Q
    obtain ⟨P, rfl⟩ := e.surjective Q
    simp only [ϕ, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, AddEquiv.trans_apply,
      AddEquiv.symm_apply_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
    rw [he_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
      WeierstrassCurve.coe_modPGaloisRep_apply, he_coe, hcast σ P.val]
  have hrange : (W.modPInertiaImage v p).map ϕ.toMonoidHom =
      localInertiaImage K_v (W.baseChange K_v) p := by
    rw [WeierstrassCurve.modPInertiaImage_def, localInertiaImage]
    ext y
    constructor
    · rintro ⟨x, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, (hintertwine σ).symm⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, hintertwine σ⟩
  rw [← hrange]
  exact Nat.card_congr (ϕ.subgroupMap (W.modPInertiaImage v p)).toEquiv

/-! ### Section 3: Potential good reduction case -/

private lemma map_pointCast {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (f : K →ₐ[F] K)
    (P : (W₁.baseChange K).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map f P =
      (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h)).symm
        (WeierstrassCurve.Affine.Point.map f
          (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h) P)) := by
  subst h
  rfl

private lemma torsion_fixed_over_field_containing_torsion
    {F L : Type u} [Field F] [CharZero F] [Field L] [DecidableEq L] [Algebra F L]
    [DecidableEq (AlgebraicClosure L)]
    (W : WeierstrassCurve F) [W.IsElliptic] {N : ℕ} (hN : N ≠ 0)
    (hL_card : Nat.card (AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (N : ℤ)) = N ^ 2)
    (C : WeierstrassCurve.VariableChange L) (τ : Gal(AlgebraicClosure L/L))
    (P : ((C • W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point)
    (hP : N • P = 0) :
    WeierstrassCurve.Affine.Point.map τ.toAlgHom P = P := by
  let eC := (W.baseChange L).pointEquivVariableChange (AlgebraicClosure L) C
  let Q₀ : ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point := eC P
  have hNQ₀ : N • Q₀ = 0 := by rw [← map_nsmul, hP, map_zero]
  let f_L : (W.baseChange L).toAffine.Point →+
      ((W.baseChange L).baseChange (AlgebraicClosure L)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine)
      (Algebra.ofId L (AlgebraicClosure L))
  have hf_inj : Function.Injective f_L :=
    WeierstrassCurve.Affine.Point.map_injective (W' := (W.baseChange L).toAffine)
      (Algebra.ofId L (AlgebraicClosure L))
  let hmap : AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (N : ℤ) →+
      (W.baseChange L).torsionPoints L N :=
    { toFun := fun R ↦ ⟨f_L R.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp R.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f_L)
      map_add' := fun R₁ R₂ ↦ Subtype.ext (map_add f_L R₁.val R₂.val) }
  have hinj : Function.Injective hmap := fun R₁ R₂ h ↦ Subtype.ext (hf_inj (congrArg Subtype.val h))
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hNL : ((N : ℤ) : AlgebraicClosure L) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hN
  have hc2 : Nat.card ((W.baseChange L).torsionPoints L N) = N ^ 2 := by
    convert ((W.baseChange L).baseChange (AlgebraicClosure L)).natCard_torsionBy (n := (N : ℤ)) hNL
    exact (Int.natAbs_natCast N).symm
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (N : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hL_card]; positivity)
  have _ : Finite ((W.baseChange L).torsionPoints L N) :=
    Nat.finite_of_card_ne_zero (by rw [hc2]; positivity)
  have hbij : Function.Bijective hmap :=
    hinj.bijective_of_nat_card_le (by rw [hL_card, hc2])
  obtain ⟨R, hR⟩ := hbij.2 ⟨Q₀, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    simpa [natCast_zsmul] using hNQ₀)⟩
  have hQ₀_eq : Q₀ = f_L R.val := (congrArg Subtype.val hR).symm
  have hτ_fL : ∀ S : (W.baseChange L).toAffine.Point,
      WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine) τ.toAlgHom (f_L S) =
        f_L S := by
    intro S
    have hcomp : τ.toAlgHom.comp (Algebra.ofId L (AlgebraicClosure L)) =
        Algebra.ofId L (AlgebraicClosure L) := by
      ext
    change WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine) τ.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine)
          (Algebra.ofId L (AlgebraicClosure L))
          (pointCast
            (WeierstrassCurve.Affine.baseChange_self (W.baseChange L).toAffine).symm S)) =
      WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine)
        (Algebra.ofId L (AlgebraicClosure L))
        (pointCast (WeierstrassCurve.Affine.baseChange_self (W.baseChange L).toAffine).symm S)
    rw [WeierstrassCurve.Affine.Point.map_map, hcomp]
  have hτQ₀ : WeierstrassCurve.Affine.Point.map (W' := (W.baseChange L).toAffine)
      τ.toAlgHom Q₀ = Q₀ := by
    rw [hQ₀_eq]
    exact hτ_fL R.val
  have hP_eq : P = eC.symm Q₀ := (eC.symm_apply_apply P).symm
  rw [hP_eq, WeierstrassCurve.map_pointEquivVariableChange_symm, hτQ₀]

private lemma hasGoodReduction_minimal_of_torsion_rational
    {F L : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [Field L] [DecidableEq L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    (W : WeierstrassCurve F) [W.IsElliptic] {N : ℕ} (hN3 : 3 ≤ N)
    (hN_res : (N : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hpg : W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer)
    (hL_card : Nat.card (AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (N : ℤ)) = N ^ 2) :
    WeierstrassCurve.HasGoodReduction (↥(ValuativeRel.valuation L).integer)
      (WeierstrassCurve.minimal (↥(ValuativeRel.valuation L).integer) (W.baseChange L)) := by
  let O_L := ↥(ValuativeRel.valuation L).integer
  have hN0 : N ≠ 0 := by omega
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_minimal O_L (W.baseChange L)
  have _ : (W.baseChange L).IsElliptic := inferInstance
  have _ : (WeierstrassCurve.minimal O_L (W.baseChange L)).IsElliptic :=
    WeierstrassCurve.isElliptic_minimal O_L (W.baseChange L)
  have hpg_L : (WeierstrassCurve.minimal O_L (W.baseChange L)).HasPotentialGoodReduction O_L := by
    have hjL : (W.baseChange L).j = algebraMap F L W.j :=
      WeierstrassCurve.map_j W (algebraMap F L)
    rw [← hC, WeierstrassCurve.hasPotentialGoodReduction_smul,
      WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j, hjL]
    have hjF : IsLocalization.IsInteger (ValuativeRel.valuation F).integer W.j :=
      (WeierstrassCurve.hasPotentialGoodReduction_iff_isInteger_j _).mp hpg
    obtain ⟨r, hr⟩ := hjF
    have hr_val : (ValuativeRel.valuation F) W.j ≤ 1 := by
      rw [← hr, ← Valuation.mem_integer_iff]
      exact r.property
    have hvalL : (ValuativeRel.valuation L) (algebraMap F L W.j) ≤ 1 :=
      (ValuativeExtension.valuation_algebraMap_le_one_iff W.j).mpr hr_val
    exact ⟨⟨algebraMap F L W.j, hvalL⟩, rfl⟩
  have hN_res_L : (N : IsLocalRing.ResidueField O_L) ≠ 0 := by
    let k_F := IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer
    have h_inj := RingHom.injective (algebraMap k_F (IsLocalRing.ResidueField O_L))
    intro h0
    apply hN_res
    apply h_inj
    simpa [map_natCast] using h0
  let _ : DecidableEq (AlgebraicClosure L) := Classical.decEq _
  have hfix_WL : ∀ τ ∈ TauCeti.inertiaSubgroup L,
      ∀ P : ((WeierstrassCurve.minimal O_L (W.baseChange L)).baseChange
        (AlgebraicClosure L)).toAffine.Point,
        N • P = 0 → WeierstrassCurve.Affine.Point.map τ.toAlgHom P = P := by
    intro τ _ P hP
    let heq_WL := congrArg (fun E : WeierstrassCurve L ↦
      (E.baseChange (AlgebraicClosure L)).toAffine) hC.symm
    let P₁ := pointCast heq_WL P
    have hNP₁ : N • P₁ = 0 := by
      have hpc : pointCast heq_WL (N • P) = N • pointCast heq_WL P :=
        map_nsmul (pointCast heq_WL) N P
      rw [← hpc, hP, map_zero]
    have hτP₁ := torsion_fixed_over_field_containing_torsion W hN0 hL_card C τ P₁ hNP₁
    rw [map_pointCast hC.symm τ.toAlgHom P, hτP₁]
    exact (pointCast heq_WL).symm_apply_apply P
  exact hpg_L.hasGoodReduction_of_forall_mem_inertiaSubgroup hN3 hN_res_L hfix_WL

private lemma mem_fixingSubgroup_divisionField_of_ker
    {F : Type u} [Field F] [instD : DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) {N : ℕ}
    {σ : Field.absoluteGaloisGroup F}
    (hσ : W.modPGaloisRep F N σ = 1) :
    (σ : Gal(AlgebraicClosure F/F)) ∈ ((separableClosure F (AlgebraicClosure F)).val.comp
      (W.divisionField N).val).fieldRange.fixingSubgroup := by
  have hD : instD = Classical.decEq (AlgebraicClosure F) := Subsingleton.elim _ _
  subst hD
  classical
  let j := (separableClosure F (AlgebraicClosure F)).val
  let σe : Gal(AlgebraicClosure F/F) := σ
  let E_σ : IntermediateField F (SeparableClosure F) :=
    { carrier := { x : SeparableClosure F | σe (j x) = j x }
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; rw [hx, hy]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; rw [hx, hy]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      inv_mem' := fun {x} hx ↦ by simp only [Set.mem_ofPred_eq, map_inv₀] at hx ⊢; rw [hx]
      algebraMap_mem' := fun r ↦ by
        simp only [Set.mem_ofPred_eq, AlgHom.commutes]
        exact σe.commutes r }
  have hle : W.divisionField N ≤ E_σ := by
    rw [WeierstrassCurve.divisionField_le_iff]
    intro P hP
    let Q := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j P
    have hNQ : (N : ℤ) • Q = 0 := by
      have hNP : (N : ℤ) • P = 0 := by
        simpa [natCast_zsmul] using AddSubgroup.torsionBy.nsmul_iff.mp hP
      rw [← map_zsmul, hNP, map_zero]
    have hfixQ : WeierstrassCurve.Affine.Point.map σe.toAlgHom Q = Q := by
      let Q_tor : W.torsionPoints F N :=
        ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr (by simpa [natCast_zsmul] using hNQ)⟩
      have h0 := congrArg (fun f ↦ ((Multiplicative.toAdd f) Q_tor :
        (W.baseChange (AlgebraicClosure F)).toAffine.Point)) hσ
      simpa [σe, WeierstrassCurve.coe_modPGaloisRep_apply] using h0
    cases P with
    | zero =>
      change (0 : (W.baseChange (SeparableClosure F)).toAffine.Point).xCoord ∈ E_σ ∧
        (0 : (W.baseChange (SeparableClosure F)).toAffine.Point).yCoord ∈ E_σ
      rw [WeierstrassCurve.Affine.Point.xCoord_zero, WeierstrassCurve.Affine.Point.yCoord_zero]
      exact ⟨E_σ.zero_mem, E_σ.zero_mem⟩
    | @some x y h =>
      rw [WeierstrassCurve.Affine.Point.xCoord_some, WeierstrassCurve.Affine.Point.yCoord_some]
      change σe (j x) = j x ∧ σe (j y) = j y
      dsimp only [Q] at hfixQ
      rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some] at hfixQ
      injection hfixQ with hx hy
      exact ⟨hx, hy⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr ?_
  rintro x ⟨y, rfl⟩
  exact hle y.property

private lemma ker_inertia_le_of_good_reduction_ext
    {F L : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    [Field L] [DecidableEq L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {N p : ℕ} (hN3 : 3 ≤ N)
    (hN_res : (N : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hpg : W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer)
    (hL_card : Nat.card (AddSubgroup.torsionBy (W.baseChange L).toAffine.Point (N : ℤ)) = N ^ 2)
    (ι : L →ₐ[F] AlgebraicClosure F)
    (hfix : ∀ σ : Field.absoluteGaloisGroup F, W.modPGaloisRep F N σ = 1 →
      (σ : Gal(AlgebraicClosure F/F)) ∈ ι.fieldRange.fixingSubgroup) :
    ((W.modPGaloisRep F N).comp (TauCeti.inertiaSubgroup F).subtype).ker ≤
      ((W.modPGaloisRep F p).comp (TauCeti.inertiaSubgroup F).subtype).ker := by
  let O_L := ↥(ValuativeRel.valuation L).integer
  have hgood_L : WeierstrassCurve.HasGoodReduction O_L
      (WeierstrassCurve.minimal O_L (W.baseChange L)) :=
    hasGoodReduction_minimal_of_torsion_rational W hN3 hN_res hpg hL_card
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_minimal O_L (W.baseChange L)
  have hint_min : WeierstrassCurve.IsIntegral O_L
      (WeierstrassCurve.minimal O_L (W.baseChange L)) := by
    simpa [one_smul] using hgood_L.toIsMinimal.val_Δ_maximal.1
  have _ : WeierstrassCurve.IsIntegral O_L (C • W.baseChange L) := hC.symm ▸ hint_min
  have _ : (WeierstrassCurve.integralModel O_L (C • W.baseChange L)).IsElliptic := by
    have hgood_C : WeierstrassCurve.HasGoodReduction O_L (C • W.baseChange L) := hC.symm ▸ hgood_L
    exact WeierstrassCurve.IsElliptic.mk
      ((WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ O_L
        (C • W.baseChange L)).mp hgood_C)
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  have hσ_fix : (σ.val : Gal(AlgebraicClosure F/F)) ∈ ι.fieldRange.fixingSubgroup := hfix σ.val hσ
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro P
  apply Subtype.ext
  rw [toAdd_one, AddAut.zero_apply]
  change ((Multiplicative.toAdd (W.modPGaloisRep F p σ.val) P : W.torsionPoints F p) :
    (W.baseChange (AlgebraicClosure F)).toAffine.Point) = P.val
  rw [WeierstrassCurve.coe_modPGaloisRep_apply]
  have hpP : p • P.val = 0 := by
    rw [← natCast_zsmul]
    exact AddSubgroup.torsionBy.nsmul_iff.mp P.property
  have hmap_pP : WeierstrassCurve.Affine.Point.map σ.val.toAlgHom (p • P.val) = p • P.val := by
    rw [hpP, map_zero]
  exact WeierstrassCurve.Affine.Point.map_eq_self_of_mem_inertiaSubgroup_of_mem_fixingSubgroup
    ι C hp_res σ.property hσ_fix hmap_pP

private lemma ker_inertia_divisionField_le
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [instD : DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {N p : ℕ} (hN3 : 3 ≤ N)
    (hN_res : (N : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hpg : W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer) :
    ((W.modPGaloisRep F N).comp (TauCeti.inertiaSubgroup F).subtype).ker ≤
      ((W.modPGaloisRep F p).comp (TauCeti.inertiaSubgroup F).subtype).ker := by
  have hD : instD = Classical.decEq (AlgebraicClosure F) := Subsingleton.elim _ _
  subst hD
  classical
  let M := W.divisionField N
  have hN0 : N ≠ 0 := by omega
  have _ : NeZero N := ⟨hN0⟩
  have _ : FiniteDimensional F M := WeierstrassCurve.finiteDimensional_divisionField W N
  let _ : ValuativeRel M := TauCeti.algebraicExtensionValuativeRel F M
  let _ : TopologicalSpace M := TauCeti.algebraicExtensionNormedFieldTopology F M
  have _ : ValuativeExtension F M := TauCeti.algebraicExtension_valuativeExtension F M
  have _ : IsNonarchimedeanLocalField M := TauCeti.finiteExtension_isNonarchimedeanLocalField F M
  have hM_card : Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (N : ℤ)) =
      N ^ 2 := by
    have hNF : (N : F) ≠ 0 := by exact_mod_cast hN0
    exact WeierstrassCurve.natCard_torsionBy_of_divisionField_le hNF (le_refl M)
  let ι : M →ₐ[F] AlgebraicClosure F :=
    (separableClosure F (AlgebraicClosure F)).val.comp M.val
  exact ker_inertia_le_of_good_reduction_ext W hN3 hN_res hp_res hpg hM_card ι
    (fun _ hσ ↦ mem_fixingSubgroup_divisionField_of_ker W hσ)

private lemma dvd_natCard_addAut_torsionPoints_of_ker_le
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic] {N p : ℕ} (hN0 : N ≠ 0)
    (hker : ((W.modPGaloisRep F N).comp (TauCeti.inertiaSubgroup F).subtype).ker ≤
      ((W.modPGaloisRep F p).comp (TauCeti.inertiaSubgroup F).subtype).ker) :
    Nat.card (localInertiaImage F W p) ∣ Nat.card (AddAut (W.torsionPoints F N)) := by
  let φ_p := (W.modPGaloisRep F p).comp (TauCeti.inertiaSubgroup F).subtype
  let φ_N := (W.modPGaloisRep F N).comp (TauCeti.inertiaSubgroup F).subtype
  have hcardN : Nat.card (W.torsionPoints F N) = N ^ 2 := by
    have hNF : ((N : ℤ) : AlgebraicClosure F) ≠ 0 := by exact_mod_cast hN0
    convert (W.baseChange (AlgebraicClosure F)).natCard_torsionBy (n := (N : ℤ)) hNF
    exact (Int.natAbs_natCast N).symm
  have _ : Finite (W.torsionPoints F N) :=
    Nat.finite_of_card_ne_zero (by rw [hcardN]; positivity)
  have _ : Finite (AddAut (W.torsionPoints F N)) := by
    have : Finite (W.torsionPoints F N → W.torsionPoints F N) := inferInstance
    exact Finite.of_injective (fun f : AddAut (W.torsionPoints F N) ↦ (f : _ → _))
      (fun f g h ↦ DFunLike.ext' h)
  have _ : Finite (Multiplicative (AddAut (W.torsionPoints F N))) :=
    Finite.of_equiv (AddAut (W.torsionPoints F N)) Multiplicative.ofAdd
  have _ : Finite φ_N.range := inferInstance
  have hdvd1 := natCard_range_dvd_of_ker_le φ_N φ_p hker
  have hdvd2 : Nat.card φ_N.range ∣ Nat.card (AddAut (W.torsionPoints F N)) := by
    have h := Subgroup.card_subgroup_dvd_card φ_N.range
    rwa [Nat.card_congr Multiplicative.toAdd] at h
  exact dvd_trans hdvd1 hdvd2

/-- Over a characteristic-zero field, the geometric `N`-torsion subgroup of an elliptic curve has
cardinality `N ^ 2` for every nonzero `N`. -/
theorem natCard_torsionPoints_eq {F : Type u} [Field F] [CharZero F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) [W.IsElliptic]
    {N : ℕ} (hN : N ≠ 0) :
    Nat.card (W.torsionPoints F N) = N ^ 2 := by
  have hNF : ((N : ℤ) : AlgebraicClosure F) ≠ 0 := by exact_mod_cast hN
  convert (W.baseChange (AlgebraicClosure F)).natCard_torsionBy (n := (N : ℤ)) hNF
  exact (Int.natAbs_natCast N).symm

private lemma not_dvd_natCard_localInertiaImage_of_hasPotentialGoodReduction
    {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp_res : (p : IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer) ≠ 0)
    (hpg : W.HasPotentialGoodReduction (ValuativeRel.valuation F).integer) :
    ¬ p ∣ Nat.card (localInertiaImage F W p) := by
  let k_F := IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).integer
  intro hp_dvd
  by_cases h3 : (3 : k_F) = 0
  · have h4_res : ((4 : ℕ) : k_F) ≠ 0 := by
      have h4 : ((4 : ℕ) : k_F) = (3 : k_F) + 1 := by norm_num
      rw [h4, h3, zero_add]
      exact one_ne_zero
    have hker := ker_inertia_divisionField_le W (N := 4) (p := p) (by norm_num) h4_res hp_res hpg
    have hdvd := dvd_natCard_addAut_torsionPoints_of_ker_le W (N := 4) (by norm_num) hker
    have hp_aut : p ∣ Nat.card (AddAut (W.torsionPoints F 4)) := dvd_trans hp_dvd hdvd
    have hcard4 : Nat.card (W.torsionPoints F 4) = 16 := by
      simpa using natCard_torsionPoints_eq W (N := 4) (by norm_num)
    have _ : Finite (W.torsionPoints F 4) :=
      Nat.finite_of_card_ne_zero (by rw [hcard4]; norm_num)
    have htor4 : ∀ x : W.torsionPoints F 4, 4 • x = 0 := fun x ↦ Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp x.property)
    have hcard2 : Nat.card (AddSubgroup.torsionBy (W.torsionPoints F 4) (2 : ℤ)) = 4 := by
      have hc2 : Nat.card (W.torsionPoints F 2) = 4 := by
        simpa using natCard_torsionPoints_eq W (N := 2) (by norm_num)
      let e2 : W.torsionPoints F 2 ≃+ AddSubgroup.torsionBy (W.torsionPoints F 4) (2 : ℤ) :=
        { toFun := fun P ↦ ⟨⟨P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
            have hp2 : (2 : ℤ) • P.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.property
            change ((4 : ℤ)) • P.val = 0
            rw [show (4 : ℤ) = 2 * 2 from rfl, mul_zsmul, hp2, zsmul_zero])⟩,
            AddSubgroup.torsionBy.nsmul_iff.mpr (Subtype.ext (by
              simpa using AddSubgroup.torsionBy.nsmul_iff.mp P.property))⟩
          invFun := fun P ↦ ⟨P.val.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
            exact congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp P.property))⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      rw [← Nat.card_congr e2.toEquiv, hc2]
    exact not_dvd_natCard_addAut_of_torsion_four htor4 hcard2 hp hp5 hp_aut
  · have h3_res : ((3 : ℕ) : k_F) ≠ 0 := by simpa using h3
    have hker := ker_inertia_divisionField_le W (N := 3) (p := p) (by norm_num) h3_res hp_res hpg
    have hdvd := dvd_natCard_addAut_torsionPoints_of_ker_le W (N := 3) (by norm_num) hker
    have hp_aut : p ∣ Nat.card (AddAut (W.torsionPoints F 3)) := dvd_trans hp_dvd hdvd
    have hcard9 : Nat.card (W.torsionPoints F 3) = 9 := by
      simpa using natCard_torsionPoints_eq W (N := 3) (by norm_num)
    have htor3 : ∀ x : W.torsionPoints F 3, 3 • x = 0 := fun x ↦ Subtype.ext (by
      rw [AddSubgroup.coe_nsmul, ← natCast_zsmul]
      exact AddSubgroup.torsionBy.nsmul_iff.mp x.property)
    exact not_dvd_natCard_addAut_of_card_eq_nine hcard9 htor3 hp hp5 hp_aut

/-- At a prime `v ∤ p` (`p ≥ 5`) of potential good reduction, `p` does not divide the cardinality of
the mod-`p` inertia image `W.modPInertiaImage v p`. -/
theorem not_dvd_inertia_of_hasPotentialGoodReduction_of_prime_ge_five
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hvp : (p : 𝓞 K) ∉ v.asIdeal)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal)) :
    ¬ p ∣ Nat.card (W.modPInertiaImage v p) := by
  let _ : DecidableEq (AlgebraicClosure (v.adicCompletion K)) := Classical.decEq _
  rw [natCard_modPInertiaImage_eq_local W v hp]
  exact not_dvd_natCard_localInertiaImage_of_hasPotentialGoodReduction
    (W.baseChange (v.adicCompletion K)) hp hp5
    (natCast_ne_zero_residueField_adicCompletion v hvp)
    ((hasPotentialGoodReduction_adicCompletion_iff W v).mp hpg)

end PaperLib.NumberTheory
