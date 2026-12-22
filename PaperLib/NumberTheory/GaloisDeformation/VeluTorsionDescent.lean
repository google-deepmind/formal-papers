module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.Algebra.Module.Torsion.Basic

import PaperLib.NumberTheory.GaloisDeformation.PotentialGoodInertia
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny

/-!
# Vélu Isogeny Descent and Rational Torsion Transfer

Under standard Lean axioms, this module proves that an elliptic curve `E / ℚ` with full rational
`2`-torsion and a nontrivial proper `Gal(ℚ̄/ℚ)`-invariant `p`-torsion subgroup `H` (`p` odd) on
which (or on whose quotient `E[p] / H`) `Gal(ℚ̄/ℚ)` acts trivially admits an isogenous elliptic
curve `E' / ℚ` whose rational torsion subgroup contains a finite subgroup of order divisible by
`4 * p`.

## Main results

- `PaperLib.NumberTheory.exists_isogenous_four_mul_prime_dvd_torsion`

## References

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009).
  DOI: `10.1007/978-0-387-09494-6`.
- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331. DOI: `10.1007/bf01405086`.
-/

public section

open WeierstrassCurve TauCeti

namespace PaperLib.NumberTheory

private lemma exists_subgroup_four_mul_prime_dvd_of_two_and_prime_torsion
    (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (Q₁ Q₂ R : E.toAffine.Point) (hQ₁_ne : Q₁ ≠ 0) (hQ₂_ne : Q₂ ≠ 0) (hQ₁₂ : Q₁ ≠ Q₂)
    (hQ₁_2 : 2 • Q₁ = 0) (hQ₂_2 : 2 • Q₂ = 0) (hR_ne : R ≠ 0) (hR_p : p • R = 0) :
    ∃ S : AddSubgroup (AddCommGroup.torsion E.toAffine.Point), Finite S ∧ 4 * p ∣ Nat.card S := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let liftPt (n : ℕ) [NeZero n] (Q : E.toAffine.Point) (hn : n • Q = 0) :
      ZMod n →+ AddCommGroup.torsion E.toAffine.Point :=
    ZMod.lift n ⟨zmultiplesHom _ ⟨Q, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, NeZero.pos n, hn⟩⟩,
      Subtype.ext (by simpa [natCast_zsmul] using hn)⟩
  have hliftPt : ∀ (n : ℕ) [NeZero n] (Q : E.toAffine.Point) (hn : n • Q = 0) (a : ZMod n),
      (liftPt n Q hn a : E.toAffine.Point) = a.val • Q := fun n _ Q hn a ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast]
    dsimp only [liftPt]; rw [ZMod.lift_coe]
    change (((a.val : ℤ) • (⟨Q, _⟩ : AddCommGroup.torsion E.toAffine.Point)) : E.toAffine.Point) = _
    rw [natCast_zsmul]
  let ψ : ZMod 2 × ZMod 2 × ZMod p →+ AddCommGroup.torsion E.toAffine.Point :=
    { toFun := fun x ↦ liftPt 2 Q₁ hQ₁_2 x.1 + liftPt 2 Q₂ hQ₂_2 x.2.1 + liftPt p R hR_p x.2.2
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [map_add]; abel }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨a, b, c⟩ h0
    have hpt : a.val • Q₁ + b.val • Q₂ + c.val • R = 0 := by
      rw [← hliftPt 2 Q₁ hQ₁_2 a, ← hliftPt 2 Q₂ hQ₂_2 b, ← hliftPt p R hR_p c]
      exact congrArg Subtype.val h0
    have h2R : (2 * c.val) • R = 0 := by
      have h2 := congrArg (2 • ·) hpt; simp only [smul_add, smul_zero, ← mul_smul] at h2
      rw [mul_comm 2 a.val, mul_smul, hQ₁_2, smul_zero, zero_add,
        mul_comm 2 b.val, mul_smul, hQ₂_2, smul_zero, zero_add] at h2; exact h2
    have hordR : addOrderOf R = p :=
      (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero hR_p)).resolve_left fun h1 ↦
        hR_ne (by have h1' : 1 • R = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero R
                  simpa using h1')
    have hpdvd : p ∣ 2 * c.val := by
      have h := addOrderOf_dvd_of_nsmul_eq_zero h2R; rwa [hordR] at h
    have hc0 : c = 0 := (ZMod.val_eq_zero c).mp <| Nat.eq_zero_of_dvd_of_lt
      ((hp.coprime_iff_not_dvd.mpr fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).dvd_of_dvd_mul_left hpdvd)
      (ZMod.val_lt c)
    rw [hc0, ZMod.val_zero, zero_smul, add_zero] at hpt
    have ha_lt := ZMod.val_lt a; have hb_lt := ZMod.val_lt b
    have hab : a = 0 ∧ b = 0 := by
      rcases (show a.val = 0 ∨ a.val = 1 by omega) with ha0 | ha1 <;>
        rcases (show b.val = 0 ∨ b.val = 1 by omega) with hb0 | hb1
      · exact ⟨(ZMod.val_eq_zero a).mp ha0, (ZMod.val_eq_zero b).mp hb0⟩
      · exfalso; rw [ha0, hb1, zero_smul, one_smul, zero_add] at hpt; exact hQ₂_ne hpt
      · exfalso; rw [ha1, hb0, zero_smul, one_smul, add_zero] at hpt; exact hQ₁_ne hpt
      · exfalso; rw [ha1, hb1, one_smul, one_smul] at hpt
        have hneg : -Q₂ = Q₂ := neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hQ₂_2)
        exact hQ₁₂ (by rw [← hneg]; exact eq_neg_of_add_eq_zero_left hpt)
    exact Prod.ext hab.1 (Prod.ext hab.2 hc0)
  refine ⟨ψ.range, inferInstance, ?_⟩
  have hcard : Nat.card ψ.range = 4 * p := by
    have heq := Nat.card_congr (Equiv.ofBijective (fun x ↦ (⟨ψ x, ⟨x, rfl⟩⟩ : ψ.range))
      ⟨fun x y h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨y, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩⟩)
    rw [← heq, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring
  rw [hcard]

private noncomputable def mapToBaseChange [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) :
    E.toAffine.Point →+ (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point where
  toFun := Affine.Point.mapAlong (algebraMap ℚ (AlgebraicClosure ℚ))
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  map_zero' := Affine.Point.mapAlong_zero _ _; map_add' := Affine.Point.mapAlong_add _ _

private lemma exists_rat_point_of_forall_galois_fixed [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point)
    (hfix : ∀ σ : Field.absoluteGaloisGroup ℚ, Affine.Point.map σ.toAlgHom P = P) :
    ∃ Q : E.toAffine.Point, mapToBaseChange E Q = P := by
  let Ω := AlgebraicClosure ℚ; have hinj := (algebraMap ℚ Ω).injective
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | @some x y hns =>
    have hrat : ∀ z : Ω, (∀ σ : Gal(Ω/ℚ), σ z = z) → ∃ z₀ : ℚ, algebraMap ℚ Ω z₀ = z := by
      intro z hz
      let L₀ := IntermediateField.adjoin ℚ ({z} : Set Ω)
      have _ : FiniteDimensional ℚ L₀ :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
      let L := IntermediateField.normalClosure ℚ L₀ Ω
      have _ : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ L₀ Ω
      have _ : Normal ℚ L := normalClosure.normal ℚ L₀ Ω; have _ : IsGalois ℚ L := ⟨⟩
      have hzL : z ∈ L :=
        IntermediateField.le_normalClosure L₀ (IntermediateField.subset_adjoin _ _ rfl)
      have hmem : (⟨z, hzL⟩ : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/ℚ)) := by
        rintro ⟨τ, _⟩
        obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) (E := Ω) τ
        apply Subtype.ext; rw [← hσ]; exact (σ.restrictNormal_commutes L ⟨z, hzL⟩).trans (hz σ)
      rw [IsGalois.fixedField_top] at hmem; obtain ⟨z₀, hz₀⟩ := hmem
      exact ⟨z₀, congrArg Subtype.val hz₀⟩
    have hfix_xy : ∀ σ : Gal(Ω/ℚ), σ x = x ∧ σ y = y := fun σ ↦ by
      have h := hfix σ; rw [Affine.Point.map_some] at h; injection h with hx hy; exact ⟨hx, hy⟩
    obtain ⟨x₀, hx₀⟩ := hrat x (fun σ ↦ (hfix_xy σ).1)
    obtain ⟨y₀, hy₀⟩ := hrat y (fun σ ↦ (hfix_xy σ).2)
    have hns₀ : E.toAffine.Nonsingular x₀ y₀ := by
      have hns' : (E.map (algebraMap ℚ Ω)).toAffine.Nonsingular (algebraMap ℚ Ω x₀)
          (algebraMap ℚ Ω y₀) := by
        change (E.baseChange Ω).toAffine.Nonsingular _ _; rwa [hx₀, hy₀]
      rw [Affine.nonsingular_iff] at hns' ⊢
      refine ⟨?_, ?_⟩
      · rw [Affine.equation_iff] at hns' ⊢
        apply hinj; simpa only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
          map_add, map_mul, map_pow] using hns'.1
      · rcases hns'.2 with hdx | hdy
        · left; intro h0; apply hdx
          simpa only [map_a₁, map_a₂, map_a₄, map_add, map_mul, map_pow, map_ofNat] using
            congrArg (algebraMap ℚ Ω) h0
        · right; intro h0; apply hdy
          simpa only [map_a₁, map_a₃, map_sub, map_neg, map_mul] using congrArg (algebraMap ℚ Ω) h0
    refine ⟨.some x₀ y₀ hns₀, ?_⟩
    change Affine.Point.mapAlong (algebraMap ℚ Ω) hinj (.some x₀ y₀ hns₀) = _
    rw [Affine.Point.mapAlong_some]; congr 1

private lemma veluIsogeny_props_of_eq [DecidableEq (AlgebraicClosure ℚ)]
    (E E' : WeierstrassCurve ℚ) [E.IsElliptic] [E'.IsElliptic]
    (Φ : AddSubgroup (((E.baseChange (AlgebraicClosure ℚ)).baseChange
      (AlgebraicClosure ℚ)).toAffine.Point)) [Finite Φ]
    (hE' : E'.baseChange (AlgebraicClosure ℚ) =
      (E.baseChange (AlgebraicClosure ℚ)).toAffine.veluCurve Φ)
    (hΦ_inv : ∀ (σ : Gal(AlgebraicClosure ℚ/ℚ))
      (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point),
      Affine.Point.equivBaseChangeSelf _ P ∈ Φ →
      Affine.Point.equivBaseChangeSelf _ (Multiplicative.toAdd (E.pointGaloisAction σ) P) ∈ Φ) :
    ∃ (ψ : Isogeny (E.baseChange (AlgebraicClosure ℚ)).toAffine
        (E'.baseChange (AlgebraicClosure ℚ)).toAffine),
      Algebra.IsSeparable ψ.fieldPullback.fieldRange
        (E.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField ∧ ψ.ker = Φ ∧
      (∀ (σ : Gal(AlgebraicClosure ℚ/ℚ))
        (z : (E'.baseChange (AlgebraicClosure ℚ)).toAffine.FunctionField),
        E.functionFieldGaloisAction σ (ψ.fieldPullback z) =
          ψ.fieldPullback (E'.functionFieldGaloisAction σ z)) := by
  let Ω := AlgebraicClosure ℚ
  have haux : ∀ (W₂ : WeierstrassCurve Ω) [W₂.IsElliptic]
      (h : W₂ = (E.baseChange Ω).toAffine.veluCurve Φ),
      ∃ ψ : Isogeny (E.baseChange Ω).toAffine W₂.toAffine,
        Algebra.IsSeparable ψ.fieldPullback.fieldRange (E.baseChange Ω).toAffine.FunctionField ∧
        ψ.ker = Φ ∧ ψ.fieldPullback W₂.toAffine.genericX = (E.baseChange Ω).toAffine.veluX Φ ∧
        ψ.fieldPullback W₂.toAffine.genericY = (E.baseChange Ω).toAffine.veluY Φ := by
    intro W₂ _ h; subst h
    exact ⟨(E.baseChange Ω).toAffine.veluIsogeny Φ, Affine.isSeparable_veluIsogeny _ Φ,
      Affine.ker_veluIsogeny _ Φ, Affine.fieldPullback_veluIsogeny_genericX _ Φ,
      Affine.fieldPullback_veluIsogeny_genericY _ Φ⟩
  obtain ⟨ψ, hsep, hker, hX, hY⟩ := haux (E'.baseChange Ω) hE'
  refine ⟨ψ, hsep, hker, fun σ z ↦ ?_⟩
  have hring : (E.functionFieldGaloisAction σ).toRingHom.comp ψ.fieldPullback.toRingHom =
      ψ.fieldPullback.toRingHom.comp (E'.functionFieldGaloisAction σ).toRingHom := by
    apply Affine.FunctionField.ringHom_ext
    · intro c
      change E.functionFieldGaloisAction σ
          (ψ.fieldPullback (algebraMap Ω (E'.baseChange Ω).toAffine.FunctionField c)) =
        ψ.fieldPullback (E'.functionFieldGaloisAction σ
          (algebraMap Ω (E'.baseChange Ω).toAffine.FunctionField c))
      rw [AlgHom.commutes, functionFieldGaloisAction_algebraMap,
        functionFieldGaloisAction_algebraMap, AlgHom.commutes]
    · change E.functionFieldGaloisAction σ (ψ.fieldPullback (E'.baseChange Ω).toAffine.genericX) =
        ψ.fieldPullback (E'.functionFieldGaloisAction σ (E'.baseChange Ω).toAffine.genericX)
      rw [functionFieldGaloisAction_genericX, hX, functionFieldGaloisAction_veluX E Φ (hΦ_inv σ)]
    · change E.functionFieldGaloisAction σ (ψ.fieldPullback (E'.baseChange Ω).toAffine.genericY) =
        ψ.fieldPullback (E'.functionFieldGaloisAction σ (E'.baseChange Ω).toAffine.genericY)
      rw [functionFieldGaloisAction_genericY, hY, functionFieldGaloisAction_veluY E Φ (hΦ_inv σ)]
  exact RingHom.congr_fun hring z

/-- **Vélu isogeny descent and rational `4p`-torsion transfer**: if `E / ℚ` has full rational
`2`-torsion and a nontrivial proper `Gal(ℚ̄/ℚ)`-invariant subgroup `H ⊂ E[p]` for an odd prime `p`
on which (or on whose quotient `E[p] / H`) `Gal(ℚ̄/ℚ)` acts trivially, then there exists an
elliptic curve `E' / ℚ` admitting a finite rational torsion subgroup of order divisible by
`4 * p`. -/
theorem exists_isogenous_four_mul_prime_dvd_torsion
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (P₁ P₂ : E.toAffine.Point) (hP₁_ne : P₁ ≠ 0) (hP₂_ne : P₂ ≠ 0) (hP₁₂ : P₁ ≠ P₂)
    (hP₁_2 : 2 • P₁ = 0) (hP₂_2 : 2 • P₂ = 0)
    {H : AddSubgroup (E.torsionPoints ℚ p)} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P ∈ H)
    (htriv :
      (∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
        Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P = P) ∨
      (∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P : E.torsionPoints ℚ p,
        Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P - P ∈ H)) :
    ∃ (E' : WeierstrassCurve ℚ) (_ : E'.IsElliptic)
      (S : AddSubgroup (AddCommGroup.torsion E'.toAffine.Point)),
      Finite S ∧ 4 * p ∣ Nat.card S := by
  let Ω := AlgebraicClosure ℚ
  let mE := mapToBaseChange E
  have hmE_inj : Function.Injective mE :=
    Affine.Point.mapAlong_injective _ (algebraMap ℚ Ω).injective
  rcases htriv with hsub | hquot
  · obtain ⟨P₀, hP₀_mem, hP₀_ne⟩ : ∃ P ∈ H, P ≠ 0 := by
      by_contra h; push Not at h; exact hH_bot (eq_bot_iff.mpr fun x hx ↦ h x hx)
    have hfix : ∀ σ : Field.absoluteGaloisGroup ℚ,
        Affine.Point.map σ.toAlgHom P₀.val = P₀.val := fun σ ↦ by
      simpa [coe_modPGaloisRep_apply] using congrArg Subtype.val (hsub σ P₀ hP₀_mem)
    obtain ⟨R, hR⟩ := exists_rat_point_of_forall_galois_fixed E P₀.val hfix
    have hR_ne : R ≠ 0 := fun h0 ↦ hP₀_ne (Subtype.ext (by rw [← hR, h0, map_zero]; rfl))
    have hR_p : p • R = 0 := hmE_inj (by
      rw [map_nsmul, map_zero, hR, AddSubgroup.torsionBy.nsmul_iff.mp P₀.property])
    obtain ⟨S, hS_fin, hS_dvd⟩ := exists_subgroup_four_mul_prime_dvd_of_two_and_prime_torsion E hp
      hp2 P₁ P₂ R hP₁_ne hP₂_ne hP₁₂ hP₁_2 hP₂_2 hR_ne hR_p
    exact ⟨E, inferInstance, S, hS_fin, hS_dvd⟩
  · let eSelf := Affine.Point.equivBaseChangeSelf (E.baseChange Ω).toAffine
    let Φ : AddSubgroup (((E.baseChange Ω).baseChange Ω).toAffine.Point) :=
      (H.map (AddSubgroup.subtype _)).map eSelf.toAddMonoidHom
    have hcard_tor := natCard_torsionPoints_eq E hp.ne_zero
    have _ : Finite (E.torsionPoints ℚ p) :=
      Nat.finite_of_card_ne_zero (by rw [hcard_tor]; exact pow_ne_zero 2 hp.ne_zero)
    have _ : Finite Φ := Finite.of_surjective
      (fun x : H ↦ (⟨eSelf x.val.val, ⟨x.val.val, ⟨x.val, x.property, rfl⟩, rfl⟩⟩ : Φ))
      (fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, hy⟩⟩ ↦ ⟨⟨w, hw⟩, Subtype.ext hy⟩)
    have hΦ_inv : ∀ (σ : Gal(Ω/ℚ)) (P : (E.baseChange Ω).toAffine.Point),
        eSelf P ∈ Φ → eSelf (Multiplicative.toAdd (E.pointGaloisAction σ) P) ∈ Φ := by
      intro σ P ⟨z, ⟨w, hw, hzw⟩, heq⟩; rw [← hzw] at heq
      have hPz : P = w.val := eSelf.injective heq.symm
      let σg : Field.absoluteGaloisGroup ℚ := σ; rw [hPz, pointGaloisAction_apply]
      refine ⟨(Multiplicative.toAdd (E.modPGaloisRep ℚ p σg) w).val,
        ⟨Multiplicative.toAdd (E.modPGaloisRep ℚ p σg) w, hH_inv σg w hw, rfl⟩, ?_⟩
      change eSelf (Multiplicative.toAdd (E.modPGaloisRep ℚ p σg) w).val = _
      rw [coe_modPGaloisRep_apply]
    obtain ⟨E', hE'⟩ := exists_baseChange_eq_veluCurve E Φ hΦ_inv
    have _ : (E'.baseChange Ω).IsElliptic := by rw [hE']; exact Affine.isElliptic_veluCurve _ Φ
    have _ : E'.IsElliptic := by
      rw [isElliptic_iff, isUnit_iff_ne_zero]; intro h0
      have hΔ : (E'.baseChange Ω).Δ = 0 := by
        change (E'.map (algebraMap ℚ Ω)).Δ = 0; rw [map_Δ, h0, map_zero]
      exact (inferInstance : (E'.baseChange Ω).IsElliptic).isUnit.ne_zero hΔ
    obtain ⟨ψ, hψ_sep, hψ_ker_eq, hequiv⟩ := veluIsogeny_props_of_eq E E' Φ hE' hΦ_inv
    obtain ⟨φ, hφ_map, -⟩ := (Isogeny.existsUnique_map_eq_iff_galoisEquivariant E E' ψ).mpr hequiv
    let mE' := mapToBaseChange E'
    have hmE'_inj : Function.Injective mE' :=
      Affine.Point.mapAlong_injective _ (algebraMap ℚ Ω).injective
    let fφ : E.toAffine.Point → E'.toAffine.Point := (Isogeny.Hom.ofIsogeny φ).pointMap
    have hfφ_map : ∀ P : E.toAffine.Point, mE' (fφ P) = ψ.toPointHom (mE P) := fun P ↦ by
      have h1 := Isogeny.Hom.pointMap_map (Isogeny.Hom.ofIsogeny φ) (algebraMap ℚ Ω) P
      rw [Isogeny.Hom.ofIsogeny_map, hφ_map] at h1
      rw [← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ]; exact h1.symm
    have hψ_ker : ∀ P : (E.baseChange Ω).toAffine.Point, ψ.toPointHom P = 0 ↔ eSelf P ∈ Φ :=
      fun P ↦ by rw [← Isogeny.mem_ker_iff_toPointHom_eq_zero ψ P, hψ_ker_eq]
    have hcop2p : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)).symm
    have h2tor_inj : ∀ P : E.toAffine.Point, 2 • P = 0 → fφ P = 0 → P = 0 := fun P h2P hf0 ↦ by
      apply hmE_inj; rw [map_zero]
      have hpPΩ : p • mE P = 0 := by
        obtain ⟨z, ⟨w, _, hzw⟩, heq⟩ := (hψ_ker (mE P)).mp (by rw [← hfφ_map P, hf0, map_zero])
        rw [← hzw] at heq; rw [← eSelf.injective heq]; exact AddSubgroup.torsionBy.nsmul_iff.mp
            w.property
      have h2PΩ : 2 • mE P = 0 := by rw [← map_nsmul, h2P, map_zero]
      have h1 : (Nat.gcd 2 p) • mE P = 0 := by
        have hz : ((Nat.gcd 2 p : ℕ) : ℤ) • mE P = 0 := by
          rw [Nat.gcd_eq_gcd_ab 2 p, add_zsmul, mul_comm ((2 : ℕ) : ℤ), mul_zsmul, natCast_zsmul,
            h2PΩ, zsmul_zero, mul_comm ((p : ℕ) : ℤ), mul_zsmul, natCast_zsmul, hpPΩ, zsmul_zero,
            add_zero]
        simpa [natCast_zsmul] using hz
      rwa [hcop2p.gcd_eq_one, one_smul] at h1
    let Q₁ := fφ P₁; let Q₂ := fφ P₂
    have hQ₁_2 : 2 • Q₁ = 0 := hmE'_inj (by
      rw [map_nsmul, map_zero, hfφ_map, ← map_nsmul, ← map_nsmul, hP₁_2, map_zero, map_zero])
    have hQ₂_2 : 2 • Q₂ = 0 := hmE'_inj (by
      rw [map_nsmul, map_zero, hfφ_map, ← map_nsmul, ← map_nsmul, hP₂_2, map_zero, map_zero])
    have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hP₁_ne (h2tor_inj P₁ hP₁_2 h0)
    have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ hP₂_ne (h2tor_inj P₂ hP₂_2 h0)
    have hQ₁₂ : Q₁ ≠ Q₂ := fun h12 ↦ hP₁₂ (sub_eq_zero.mp (h2tor_inj (P₁ - P₂)
      (by rw [smul_sub, hP₁_2, hP₂_2, sub_self]) (hmE'_inj (by
        dsimp only [Q₁, Q₂] at h12
        rw [hfφ_map, map_sub, map_sub, map_zero, ← hfφ_map, ← hfφ_map, h12, sub_self]))))
    obtain ⟨P₀, hP₀_not⟩ : ∃ P : E.torsionPoints ℚ p, P ∉ H := by
      by_contra h; push Not at h; exact hH_top (eq_top_iff.mpr fun x _ ↦ h x)
    let RΩ := ψ.toPointHom P₀.val
    have hRΩ_ne : RΩ ≠ 0 := fun h0 ↦ by
      obtain ⟨z, ⟨w, hw, hzw⟩, heq⟩ := (hψ_ker P₀.val).mp h0; rw [← hzw] at heq
      exact hP₀_not ((Subtype.ext (eSelf.injective heq).symm : P₀ = w) ▸ hw)
    have hRΩ_p : p • RΩ = 0 := by
      dsimp [RΩ]; rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P₀.property, map_zero]
    have hRΩ_fix : ∀ σ : Field.absoluteGaloisGroup ℚ,
        Affine.Point.map σ.toAlgHom RΩ = RΩ := fun σ ↦ by
      have hgal : Affine.Point.map σ.toAlgHom (ψ.toPointHom P₀.val) =
          ψ.toPointHom (Affine.Point.map σ.toAlgHom P₀.val) := by
        have h := Isogeny.Hom.pointMap_map_algebraMap_map
            (Isogeny.Hom.ofIsogeny φ) σ.toAlgHom P₀.val
        rw [Isogeny.Hom.ofIsogeny_map, hφ_map] at h
        rw [← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ,
          ← Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom ψ]; exact h.symm
      dsimp [RΩ]; rw [hgal, ← sub_eq_zero, ← map_sub, hψ_ker]
      refine ⟨(Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P₀ - P₀).val,
        ⟨Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P₀ - P₀, hquot σ P₀, rfl⟩, ?_⟩
      change eSelf ((Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P₀).val - P₀.val) = _
      rw [coe_modPGaloisRep_apply]
    obtain ⟨R, hR⟩ := exists_rat_point_of_forall_galois_fixed E' RΩ hRΩ_fix
    have hR_ne : R ≠ 0 := fun h0 ↦ hRΩ_ne (by rw [← hR, h0, map_zero])
    have hR_p : p • R = 0 := hmE'_inj (by rw [map_nsmul, map_zero, hR, hRΩ_p])
    obtain ⟨S, hS_fin, hS_dvd⟩ := exists_subgroup_four_mul_prime_dvd_of_two_and_prime_torsion E' hp
      hp2 Q₁ Q₂ R hQ₁_ne hQ₂_ne hQ₁₂ hQ₁_2 hQ₂_2 hR_ne hR_p
    exact ⟨E', inferInstance, S, hS_fin, hS_dvd⟩

end PaperLib.NumberTheory
