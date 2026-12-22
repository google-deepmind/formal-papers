module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DoublyTransitive.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.LinearAlgebra.SymplecticGroup
import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Projective
import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.SymplecticTwo
import TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TwistedA.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Simple
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Action-Level to Socle–Degree Reduction for Almost Simple 2-Transitive Groups

This module proves unconditionally (under standard Lean axioms) that every explicit action-level
almost simple $2$-transitive permutation action (`MulAction.IsAlmostSimpleTwoTransitiveAction`,
Cameron Table 7.4) satisfies the socle–degree predicate
`PaperLib.MulAction.IsAlmostSimpleTwoTransitive`, including the uniqueness of the exceptional
$(\mathrm{PSL}_2(8), 28)$ automorphism condition (excluding $\mathfrak{A}_{28}$,
$\mathrm{PSL}_2(27)$, $\mathrm{Sp}_6(2)$, and $\mathrm{PSU}_3(3)$ as isomorphic copies of
$\mathrm{PSL}_2(8)$).

## Main declarations

- `PaperLib.MulAction.isAlmostSimpleTwoTransitive_of_isAlmostSimpleTwoTransitiveAction`

## References

- P. J. Cameron, *Finite permutation groups and finite simple groups*, Bull. London Math. Soc.
  **13** (1981), no. 1, 1–22, §5, DOI: `10.1112/blms/13.1.1`.
- P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts, vol. 45,
  Cambridge University Press, Cambridge (1999), §7.3–7.4 and Table 7.4 (pp. 196–198),
  ISBN: `978-0-521-65378-7`, DOI: `10.1017/CBO9780511623677`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, vol. 163,
  Springer-Verlag, New York (1996), §7.7 (pp. 235–245), ISBN: `978-0-387-94599-6`,
  DOI: `10.1007/978-1-4612-0731-3`.
-/

public section

namespace PaperLib

private lemma socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup {K : Type*} [Group K]
    (hK : Group.IsAlmostSimple K) (N : Subgroup K) [N.Normal] [IsSimpleGroup N] :
    Subgroup.socle K = N := by
  have hS := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hK
  have : IsSimpleGroup (Subgroup.socle K) := hS.isNonabelianSimple.toIsSimpleGroup
  have hInf : Subgroup.socle K ⊓ N ≠ ⊥ := by
    intro hbot
    have hcent : N ≤ Subgroup.centralizer (Subgroup.socle K : Set K) := by
      intro x hx y hy
      have hcomm : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.socle K ⊓ N := by
        refine ⟨?_, ?_⟩
        · exact Subgroup.mul_mem _ (hS.normal.conj_mem _ hy x) (Subgroup.inv_mem _ hy)
        · have h1 : x * (y * x⁻¹ * y⁻¹) ∈ N :=
            Subgroup.mul_mem _ hx (‹N.Normal›.conj_mem _ (Subgroup.inv_mem _ hx) y)
          rwa [← mul_assoc, ← mul_assoc] at h1
      rw [hbot, Subgroup.mem_bot] at hcomm
      calc y * x = (x * y * x⁻¹ * y⁻¹)⁻¹ * (x * y) := by group
        _ = 1⁻¹ * (x * y) := by rw [hcomm]
        _ = x * y := by simp
    have hNbot : N = ⊥ := eq_bot_iff.mpr (hcent.trans hS.centralizer_eq_bot.le)
    obtain ⟨a, b, hab⟩ := (inferInstance : Nontrivial N)
    exact hab (Subtype.ext ((Subgroup.mem_bot.mp (hNbot ▸ a.property)).trans
      (Subgroup.mem_bot.mp (hNbot ▸ b.property)).symm))
  have hNle : N ≤ Subgroup.socle K := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ((Subgroup.socle K).subgroupOf N) with h0 | h1
    · exfalso
      apply hInf
      rw [eq_bot_iff]
      intro x hx
      have hx' : (⟨x, hx.2⟩ : N) ∈ (Subgroup.socle K).subgroupOf N := hx.1
      rw [h0, Subgroup.mem_bot] at hx'
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')
    · intro x hx
      have hx' : (⟨x, hx⟩ : N) ∈ (Subgroup.socle K).subgroupOf N := h1.symm ▸ Subgroup.mem_top _
      exact hx'
  have hSle : Subgroup.socle K ≤ N := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.subgroupOf (Subgroup.socle K)) with h0 | h1
    · exfalso
      apply hInf
      rw [eq_bot_iff]
      intro x hx
      have hx' : (⟨x, hx.1⟩ : Subgroup.socle K) ∈ N.subgroupOf (Subgroup.socle K) := hx.2
      rw [h0, Subgroup.mem_bot] at hx'
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hx')
    · intro x hx
      have hx' : (⟨x, hx⟩ : Subgroup.socle K) ∈ N.subgroupOf (Subgroup.socle K) :=
        h1.symm ▸ Subgroup.mem_top _
      exact hx'
  exact le_antisymm hSle hNle

private lemma natCard_pslTwoEight_dvd_504 :
    Nat.card PaperLib.ValidLieTypeIndex.pslTwoEight.Group ∣ 504 := by
  let q8 : TauCeti.PrimePower := ⟨2, 3, Nat.prime_two, by decide⟩
  have hv8 : (TauCeti.LieTypeIndex.A 1 q8).Valid := PaperLib.ValidLieTypeIndex.pslTwoEight.property
  let d8 := TauCeti.TypeALieIndex.ofA 1 q8 hv8
  have hchar8 : d8.val.characteristic = 2 := TauCeti.LieTypeIndex.characteristic_A 1 q8
  have hexp8 : d8.val.fieldExponent = 3 := TauCeti.LieTypeIndex.fieldExponent_A 1 q8
  have : Fact d8.val.characteristic.Prime := ⟨by rw [hchar8]; exact Nat.prime_two⟩
  let F8 := GaloisField d8.val.characteristic d8.val.fieldExponent
  have : Fintype F8 := Fintype.ofFinite F8
  let eA : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8 ≃*
      PaperLib.ValidLieTypeIndex.pslTwoEight.Group :=
    TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 1 q8 hv8
  rw [← Nat.card_congr eA.toEquiv]
  let f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8 →* Matrix.ProjGenLinGroup (Fin 2) F8 :=
    QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F8))
      (Matrix.ProjGenLinGroup.mk.comp (Matrix.SpecialLinearGroup.mapGL F8)) <| by
        intro A hA
        have hker : A ∈ (Matrix.SpecialLinearGroup.toProjectiveGammaLinear 2 F8).ker := by
          rw [Matrix.SpecialLinearGroup.toProjectiveGammaLinear_ker]; exact hA
        rw [MonoidHom.mem_ker] at hker
        change QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 F8)
          (Matrix.linearToGammaLinear 2 F8 A.toGL) = 1 at hker
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hker
        obtain ⟨u, hu⟩ := hker
        have hleft : Matrix.GeneralLinearGroup.scalar (Fin 2) u = A.toGL :=
          congrArg SemidirectProduct.left hu
        change Matrix.ProjGenLinGroup.mk A.toGL = 1
        rw [← hleft]
        exact Matrix.ProjGenLinGroup.mk_scalar u
  have hinj : Function.Injective f := by
    rw [QuotientGroup.injective_lift_iff]
    apply le_antisymm
    · intro A hA
      rw [MonoidHom.mem_ker]
      have h1 : f (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8) = 1 := by
        rw [(QuotientGroup.eq_one_iff A).mpr hA, map_one]
      exact h1
    · intro A hA
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hA
      change Matrix.ProjGenLinGroup.mk A.toGL = 1 at hA
      rw [Matrix.ProjGenLinGroup.mk_eq_one,
        Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
      obtain ⟨u, hu⟩ := hA
      rw [← Matrix.SpecialLinearGroup.toProjectiveGammaLinear_ker 2 F8, MonoidHom.mem_ker]
      change QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 F8)
        (Matrix.linearToGammaLinear 2 F8 A.toGL) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨u, SemidirectProduct.ext hu rfl⟩
  have hdvd := Subgroup.card_dvd_of_injective f hinj
  have hcardF8 : Fintype.card F8 = 8 := by
    have hne : d8.val.fieldExponent ≠ 0 := by rw [hexp8]; decide
    have hc := GaloisField.card d8.val.characteristic d8.val.fieldExponent hne
    rw [Nat.card_eq_fintype_card] at hc
    exact hc.trans (by rw [hchar8, hexp8]; decide)
  have hcardPGL : Nat.card (Matrix.ProjGenLinGroup (Fin 2) F8) = 504 := by
    rw [TauCeti.natCard_PGL_fin_two F8, hcardF8]; decide
  rwa [hcardPGL] at hdvd

private lemma natCard_pslTwoEight_le_504 :
    Nat.card PaperLib.ValidLieTypeIndex.pslTwoEight.Group ≤ 504 :=
  Nat.le_of_dvd (by decide) natCard_pslTwoEight_dvd_504

private lemma pslTwoEight_sq_eq_one_of_pow_four_eq_one
    (g : PaperLib.ValidLieTypeIndex.pslTwoEight.Group) (hg : g ^ 4 = 1) : g ^ 2 = 1 := by
  let q8 : TauCeti.PrimePower := ⟨2, 3, Nat.prime_two, by decide⟩
  have hv8 : (TauCeti.LieTypeIndex.A 1 q8).Valid := PaperLib.ValidLieTypeIndex.pslTwoEight.property
  let d8 := TauCeti.TypeALieIndex.ofA 1 q8 hv8
  have hchar8 : d8.val.characteristic = 2 := TauCeti.LieTypeIndex.characteristic_A 1 q8
  have : Fact d8.val.characteristic.Prime := ⟨by rw [hchar8]; exact Nat.prime_two⟩
  let F8 := GaloisField d8.val.characteristic d8.val.fieldExponent
  let eA : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8 ≃*
      PaperLib.ValidLieTypeIndex.pslTwoEight.Group :=
    TauCeti.ValidLieTypeIndex.projectiveSpecialLinearEquivGroupA 1 q8 hv8
  suffices ∀ y : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8, y ^ 4 = 1 → y ^ 2 = 1 by
    have h4 : (eA.symm g) ^ 4 = 1 := by rw [← map_pow, hg, map_one]
    have h2 : (eA.symm g) ^ 2 = 1 := this (eA.symm g) h4
    calc g ^ 2 = (eA (eA.symm g)) ^ 2 := by rw [eA.apply_symm_apply]
      _ = eA ((eA.symm g) ^ 2) := (map_pow eA _ 2).symm
      _ = 1 := by rw [h2, map_one]
  intro y hy
  induction y using QuotientGroup.induction_on with | H A =>
  change ((A ^ 4 : Matrix.SpecialLinearGroup (Fin 2) F8) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8) = 1 at hy
  rw [QuotientGroup.eq_one_iff] at hy
  have hker : A ^ 4 ∈ (Matrix.SpecialLinearGroup.toProjectiveGammaLinear 2 F8).ker := by
    rw [Matrix.SpecialLinearGroup.toProjectiveGammaLinear_ker]; exact hy
  rw [MonoidHom.mem_ker] at hker
  change QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 F8)
    (Matrix.linearToGammaLinear 2 F8 (A ^ 4).toGL) = 1 at hker
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hker
  obtain ⟨u, hu⟩ := hker
  have hA4mat : (A.val ^ 4 : Matrix (Fin 2) (Fin 2) F8) = Matrix.scalar (Fin 2) (u : F8) := by
    have hleft : Matrix.GeneralLinearGroup.scalar (Fin 2) u = (A ^ 4).toGL :=
      congrArg SemidirectProduct.left hu
    have hval := congrArg (fun M : GL (Fin 2) F8 ↦ (M : Matrix (Fin 2) (Fin 2) F8)) hleft.symm
    simpa only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_pow,
      Matrix.GeneralLinearGroup.coe_scalar] using hval
  have hdet4 : ((u : F8)) ^ 2 = 1 := by
    have hd := congrArg Matrix.det hA4mat
    rw [Matrix.det_pow, A.property, one_pow, Matrix.scalar_apply, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
    exact hd.symm
  have hchar2 : (2 : F8) = 0 := by
    have h2 : ((2 : ℕ) : F8) = 0 := by
      rw [← hchar8]; exact CharP.cast_eq_zero F8 d8.val.characteristic
    exact_mod_cast h2
  have hu1 : (u : F8) = 1 := by
    have hsq : ((u : F8) + 1) ^ 2 = 0 := by
      calc ((u : F8) + 1) ^ 2
        _ = (u : F8) ^ 2 + 2 * (u : F8) + 1 := by ring
        _ = 1 + 0 * (u : F8) + 1 := by rw [hdet4, hchar2]
        _ = 2 := by ring
        _ = 0 := hchar2
    have hadd0 : (u : F8) + 1 = 0 := eq_zero_of_pow_eq_zero hsq
    calc (u : F8) = ((u : F8) + 1) + 1 - 2 := by ring
      _ = 0 + 1 - 0 := by rw [hadd0, hchar2]
      _ = 1 := by ring
  have hA4 : A.val ^ 4 = 1 := by
    rw [hA4mat, hu1, map_one]
  set a := A.val 0 0; set b := A.val 0 1; set c := A.val 1 0; set d := A.val 1 1
  have hdetA : a * d - b * c = 1 := by
    have := A.property; rwa [Matrix.det_fin_two] at this
  have hch : A.val ^ 2 = (a + d) • A.val + 1 := by
    have hbc : b * c = a * d + 1 := by
      calc b * c = a * d - (a * d - b * c) := by ring
        _ = a * d - 1 := by rw [hdetA]
        _ = a * d + 1 - 2 := by ring
        _ = a * d + 1 := by rw [hchar2, sub_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, a, d]
    · linear_combination hbc
    · ring
    · ring
    · linear_combination hbc
  have hA4_exp : A.val ^ 4 = (a + d) ^ 2 • A.val ^ 2 + 1 := by
    have h2smul : ∀ (M : Matrix (Fin 2) (Fin 2) F8), (2 : F8) • M = 0 := fun M ↦ by
      rw [hchar2, zero_smul]
    calc A.val ^ 4 = A.val ^ 2 * A.val ^ 2 := by rw [← pow_add]
      _ = ((a + d) • A.val + 1) * ((a + d) • A.val + 1) := by rw [hch]
      _ = ((a + d) ^ 2 • A.val ^ 2 + (a + d) • A.val) + ((a + d) • A.val + 1) := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, smul_mul_smul_comm, ← sq, ← sq]
      _ = (a + d) ^ 2 • A.val ^ 2 + ((2 : F8) • ((a + d) • A.val) + 1) := by
        rw [add_assoc, ← add_assoc ((a + d) • A.val), ← two_smul F8]
      _ = (a + d) ^ 2 • A.val ^ 2 + 1 := by rw [h2smul, zero_add]
  have htr_sq : (a + d) ^ 2 • A.val ^ 2 = 0 := by
    have h0 := hA4_exp.symm.trans hA4
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij ⊢
    exact add_right_cancel (hij.trans (zero_add _).symm)
  have htr0 : a + d = 0 := by
    by_contra hne
    have hne2 : (a + d) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    have hA2_zero : A.val ^ 2 = 0 := by
      ext i j
      have hij := congrFun (congrFun htr_sq i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mul_eq_zero] at hij
      exact hij.resolve_left hne2
    have hdet0 : Matrix.det (A.val ^ 2) = 0 := by rw [hA2_zero, Matrix.det_zero]
    rw [Matrix.det_pow, A.property, one_pow] at hdet0
    exact one_ne_zero hdet0
  have hA2_one : A ^ 2 = 1 := Subtype.ext <| by
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, hch, htr0,
      zero_smul, zero_add]
  change ((A ^ 2 : Matrix.SpecialLinearGroup (Fin 2) F8) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8) = 1
  rw [hA2_one, QuotientGroup.mk_one]

private lemma exists_order_four_in_psuThree_three (q : TauCeti.PrimePower) (hq : 3 ≤ q.card)
    (hq3 : q.card = 3) :
    ∃ g : (PaperLib.ValidLieTypeIndex.psuThree q hq).Group, g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
  have hp3 : q.p = 3 := by
    have hdvd : q.p ∣ 3 := by
      rw [← hq3, TauCeti.PrimePower.card_def]; exact dvd_pow_self q.p (Nat.ne_of_gt q.exponent_pos)
    exact (Nat.prime_dvd_prime_iff_eq q.prime_p Nat.prime_three).mp hdvd
  have hexp1 : q.exponent = 1 :=
    Nat.pow_right_injective (by decide : 2 ≤ 3) <| by
      dsimp only
      calc 3 ^ q.exponent = q.p ^ q.exponent := by rw [hp3]
        _ = q.card := (TauCeti.PrimePower.card_def q).symm
        _ = 3 ^ 1 := by rw [hq3, pow_one]
  have hv : (TauCeti.LieTypeIndex.twistedA 2 q).Valid :=
    (PaperLib.ValidLieTypeIndex.psuThree q hq).property
  let d := TauCeti.TypeALieIndex.ofTwistedA 2 q hv
  let eF := TauCeti.TypeALieIndex.specialUnitaryEquivFixedPoints 2 q hv
  let eG : TauCeti.DerivedCentralQuotient
      ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) ≃*
      (PaperLib.ValidLieTypeIndex.psuThree q hq).Group :=
    (TauCeti.DerivedCentralQuotient.congr eF).trans <|
      TauCeti.FixedPointCandidate.congr (MulEquiv.refl _) <|
        MonoidHom.ext <| DFunLike.congr_fun <|
          (TauCeti.GraphTwistedIndex.steinberg_twistedA hv).symm.trans
            (TauCeti.ValidLieTypeIndex.steinberg_twistedA hv).symm
  suffices ∃ g : TauCeti.DerivedCentralQuotient
      ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)), g ^ 4 = 1 ∧ g ^ 2 ≠ 1 by
    obtain ⟨g, h4, h2⟩ := this
    exact ⟨eG g, by rw [← map_pow, h4, map_one], fun h ↦ h2 (eG.injective (by
      rw [map_pow, map_one]; exact h))⟩
  have hchar_eq : d.val.characteristic = 3 :=
    (TauCeti.LieTypeIndex.characteristic_twistedA 2 q).trans hp3
  have hexp_eq : d.val.fieldExponent = 1 :=
    (TauCeti.LieTypeIndex.fieldExponent_twistedA 2 q).trans hexp1
  have : Fact d.val.characteristic.Prime := ⟨by rw [hchar_eq]; exact Nat.prime_three⟩
  let K := GaloisField d.val.characteristic (d.val.fieldExponent * 2)
  have : Fintype K := Fintype.ofFinite K
  have hford_eq : d.val.fieldOrder = 3 := by
    rw [d.val.fieldOrder_eq_characteristic_pow, hchar_eq, hexp_eq, pow_one]
  have hcardK : Nat.card K = 9 := by
    have h1 : d.val.fieldExponent * 2 ≠ 0 := by rw [hexp_eq]; decide
    have hc := GaloisField.card d.val.characteristic (d.val.fieldExponent * 2) h1
    exact hc.trans (by rw [hchar_eq, hexp_eq]; decide)
  have hchar3 : (3 : K) = 0 := by
    have h3 : ((3 : ℕ) : K) = 0 := by
      rw [← hchar_eq]; exact CharP.cast_eq_zero K d.val.characteristic
    exact_mod_cast h3
  have hneg1_ne : (-1 : K) ≠ 1 := by
    intro h
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = 3 - 2 := by ring
        _ = 0 - 0 := by rw [hchar3, h2]
        _ = 0 := sub_self 0
    exact one_ne_zero h1
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcardU : Nat.card Kˣ = 8 := by
    rw [Nat.card_units, hcardK]
  have hord : orderOf u = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcardU]
  let i : K := (u ^ 2 : Kˣ)
  have hi2 : i ^ 2 = -1 := by
    have hu4_ne : u ^ 4 ≠ 1 := fun h ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h
      rw [hord] at hdvd; omega
    have hu8 : (u ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * 2 = 8 by decide, ← hord, pow_orderOf_eq_one]
    have hsq : ((u ^ 4 : Kˣ) : K) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hu8
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · exact absurd (Units.ext h1) hu4_ne
    · simpa only [i, Units.val_pow_eq_pow_val, ← pow_mul] using hneg
  have hi3 : i ^ 3 = -i := by
    calc i ^ 3 = i ^ 2 * i := by ring
      _ = (-1) * i := by rw [hi2]
      _ = -i := by ring
  let Xmat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, i], ![0, 1, 0], ![0, 0, 1]]
  let Ymat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![i, 0, 1]]
  let Zmat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 1, -1], ![0, 1, 1], ![0, 0, 1]]
  have hdetX : Xmat.det = 1 := by rw [Matrix.det_fin_three]; simp [Xmat]
  have hdetY : Ymat.det = 1 := by rw [Matrix.det_fin_three]; simp [Ymat]
  have hdetZ : Zmat.det = 1 := by rw [Matrix.det_fin_three]; simp [Zmat]
  let Xsl : Matrix.SpecialLinearGroup (Fin 3) K := ⟨Xmat, hdetX⟩
  let Ysl : Matrix.SpecialLinearGroup (Fin 3) K := ⟨Ymat, hdetY⟩
  let Zsl : Matrix.SpecialLinearGroup (Fin 3) K := ⟨Zmat, hdetZ⟩
  have hQ : (TauCeti.typeAGraphConjugator 2 K : Matrix (Fin 3) (Fin 3) K) =
      Matrix.of ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]] := by
    ext r c
    rw [TauCeti.typeAGraphConjugator_apply]
    fin_cases r <;> fin_cases c <;> simp
  have hXmem : Xsl ∈ TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := by
    rw [TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff, hford_eq, hQ]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Xsl, Xmat, Matrix.mul_apply, Fin.sum_univ_three, hi3]
  have hYmem : Ysl ∈ TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := by
    rw [TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff, hford_eq, hQ]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Ysl, Ymat, Matrix.mul_apply, Fin.sum_univ_three, hi3]
  have hZmem : Zsl ∈ TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := by
    rw [TauCeti.ValidLieTypeIndex.mem_fixedSubgroup_galoisFieldTwistedFrobenius_iff, hford_eq, hQ]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Zsl, Zmat, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -hchar3
  let X : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := ⟨Xsl, hXmem⟩
  let Y : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := ⟨Ysl, hYmem⟩
  let Z : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := ⟨Zsl, hZmem⟩
  let gF : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) := X * Y * X⁻¹ * Y⁻¹
  have hgF_comm : gF ∈ commutator ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top X) (Subgroup.mem_top Y)
  have hXinv : (Xsl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val =
      Matrix.of ![![1, 0, -i], ![0, 1, 0], ![0, 0, 1]] := by
    let Xim : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, -i], ![0, 1, 0], ![0, 0, 1]]
    have hmul : Xmat * Xim = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Xmat, Xim, Matrix.mul_apply, Fin.sum_univ_three]
    have hdetXi : Xim.det = 1 := by rw [Matrix.det_fin_three]; simp [Xim]
    have h1 : Xsl * ⟨Xim, hdetXi⟩ = 1 := Subtype.ext hmul
    have hinv : Xsl⁻¹ = ⟨Xim, hdetXi⟩ := inv_eq_of_mul_eq_one_right h1
    exact congrArg Subtype.val hinv
  have hYinv : (Ysl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val =
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-i, 0, 1]] := by
    let Yim : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-i, 0, 1]]
    have hmul : Ymat * Yim = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Ymat, Yim, Matrix.mul_apply, Fin.sum_univ_three]
    have hdetYi : Yim.det = 1 := by rw [Matrix.det_fin_three]; simp [Yim]
    have h1 : Ysl * ⟨Yim, hdetYi⟩ = 1 := Subtype.ext hmul
    have hinv : Ysl⁻¹ = ⟨Yim, hdetYi⟩ := inv_eq_of_mul_eq_one_right h1
    exact congrArg Subtype.val hinv
  have hgMat : (gF.val : Matrix (Fin 3) (Fin 3) K) =
      Matrix.of ![![1, 0, i], ![0, 1, 0], ![-i, 0, -1]] := by
    have hi2' : i * i = -1 := by rw [← sq, hi2]
    have h2neg1 : (1 : K) + 1 = -1 := by linear_combination hchar3
    have hXY : Xmat * Ymat = Matrix.of ![![0, 0, i], ![0, 1, 0], ![i, 0, 1]] := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Xmat, Ymat, Matrix.mul_apply, Fin.sum_univ_three, hi2']
    have hXiYi : (Xsl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val *
        (Ysl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val =
        Matrix.of ![![0, 0, -i], ![0, 1, 0], ![-i, 0, 1]] := by
      rw [hXinv, hYinv]
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, hi2']
    change (Xsl * Ysl * Xsl⁻¹ * Ysl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val = _
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
    rw [← mul_assoc (Xsl : Matrix (Fin 3) (Fin 3) K), show (Xsl : Matrix (Fin 3) (Fin 3) K) = Xmat
      from rfl, show (Ysl : Matrix (Fin 3) (Fin 3) K) = Ymat from rfl, hXY, hXiYi]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hi2', h2neg1]
  have hg2Mat : ((gF ^ 2).val : Matrix (Fin 3) (Fin 3) K) =
      Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] := by
    rw [sq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hgMat]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination -hi2 + hchar3
    · linear_combination -hi2 + hchar3
  have hg4 : gF ^ 4 = 1 := Subtype.ext <| Subtype.ext <| by
    have h4 : gF ^ 4 = gF ^ 2 * gF ^ 2 := by rw [← pow_add]
    rw [h4, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hg2Mat]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  let hF : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2) :=
    gF ^ 2 * Z * (gF ^ 2)⁻¹ * Z⁻¹
  have hhF_comm : hF ∈ commutator ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top (gF ^ 2)) (Subgroup.mem_top Z)
  have hZinv : (Zsl⁻¹ : Matrix.SpecialLinearGroup (Fin 3) K).val =
      Matrix.of ![![1, -1, -1], ![0, 1, -1], ![0, 0, 1]] := by
    let Zim : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, -1, -1], ![0, 1, -1], ![0, 0, 1]]
    have hmul : Zmat * Zim = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Zmat, Zim, Matrix.mul_apply, Fin.sum_univ_three]
      linear_combination -hchar3
    have hdetZi : Zim.det = 1 := by rw [Matrix.det_fin_three]; simp [Zim]
    have h1 : Zsl * ⟨Zim, hdetZi⟩ = 1 := Subtype.ext hmul
    have hinv : Zsl⁻¹ = ⟨Zim, hdetZi⟩ := inv_eq_of_mul_eq_one_right h1
    exact congrArg Subtype.val hinv
  have hg2inv : ((gF ^ 2)⁻¹ : TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) =
      gF ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [← pow_add] using hg4
  have hh01 : (hF.val : Matrix (Fin 3) (Fin 3) K) 0 1 = 1 := by
    have hh_eq : hF = gF ^ 2 * Z * gF ^ 2 * Z⁻¹ := by
      change gF ^ 2 * Z * (gF ^ 2)⁻¹ * Z⁻¹ = _
      rw [hg2inv]
    rw [hh_eq, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, hg2Mat, Subgroup.coe_inv, hZinv]
    simp [Z, Zsl, Zmat, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -hchar3
  let gC : commutator ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) :=
    ⟨gF, hgF_comm⟩
  let hC : commutator ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) :=
    ⟨hF, hhF_comm⟩
  refine ⟨(gC : TauCeti.DerivedCentralQuotient _), ?_, ?_⟩
  · have h4C : gC ^ 4 = 1 := Subtype.ext hg4
    rw [← QuotientGroup.mk_pow, h4C, QuotientGroup.mk_one]
  · intro h2
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h2
    have hcomm : hC * gC ^ 2 = gC ^ 2 * hC := (Subgroup.mem_center_iff.mp h2) hC
    have hmat := congrFun (congrFun (congrArg (fun x :
        commutator ↥(TauCeti.fixedSubgroup (d.val.galoisFieldTwistedFrobenius 2)) ↦
        (x.val.val : Matrix (Fin 3) (Fin 3) K)) hcomm) 0) 1
    have hg2' : (gF.val : Matrix (Fin 3) (Fin 3) K) ^ 2 =
        Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] := by
      simpa only [Subgroup.coe_pow, Matrix.SpecialLinearGroup.coe_pow] using hg2Mat
    have hmat' : (hF.val : Matrix (Fin 3) (Fin 3) K) 0 1 =
        -(hF.val : Matrix (Fin 3) (Fin 3) K) 0 1 := by
      simpa [hC, gC, hg2', Matrix.mul_apply, Fin.sum_univ_three] using hmat
    rw [hh01] at hmat'
    exact hneg1_ne hmat'.symm

/-- Every action-level almost simple $2$-transitive permutation action
(`MulAction.IsAlmostSimpleTwoTransitiveAction`, Cameron Table 7.4) is almost simple
$2$-transitive (`PaperLib.MulAction.IsAlmostSimpleTwoTransitive`), with matching socle–degree pair
and $G \simeq^* \mathrm{Aut}(\mathrm{Soc}(G))$ at the exceptional pair
$(\mathrm{PSL}_2(8), 28)$. -/
theorem MulAction.isAlmostSimpleTwoTransitive_of_isAlmostSimpleTwoTransitiveAction
    {G Ω : Type*} [Group G] [_root_.MulAction G Ω]
    (hAct : _root_.MulAction.IsAlmostSimpleTwoTransitiveAction G Ω) :
    PaperLib.MulAction.IsAlmostSimpleTwoTransitive G Ω := by
  rw [_root_.MulAction.isAlmostSimpleTwoTransitiveAction_iff] at hAct
  obtain ⟨hfinΩ, hfaith, h2, hAS, hfam⟩ := hAct
  refine ⟨hfinΩ, hfaith, h2, hAS, ?_, ?_⟩
  · rcases hfam with ⟨h5, hAlt⟩ | ⟨h15, hA7⟩ | ⟨d, q, hd, hd2, K, hPSL, hIso⟩ |
        ⟨h11, hP11⟩ | ⟨h28, hP8, _⟩ | ⟨m, ε, hm3, hIso⟩ | ⟨q, hq, hdeg, hU⟩ |
        ⟨m, hm, hdeg, hSz⟩ | ⟨m, hm, hdeg, hRee⟩ | ⟨s, hs, hSp⟩
    · have : Fintype Ω := Fintype.ofFinite Ω
      have : DecidableEq Ω := Classical.decEq Ω
      have hAltLe : alternatingGroup Ω ≤ (_root_.MulAction.toPermHom G Ω).range := hAlt
      have eΩ : Ω ≃ Fin (Nat.card Ω) := Finite.equivFin Ω
      have : IsSimpleGroup (alternatingGroup Ω) := alternatingGroup.isSimpleGroup h5
      let R : Subgroup (Equiv.Perm Ω) := (_root_.MulAction.toPermHom G Ω).range
      have hIsoR : _root_.MulAction.IsPermActionEquiv G Ω R Ω :=
        _root_.MulAction.isPermActionEquiv_range_toPermHom G Ω
      obtain ⟨φR, _, _⟩ := hIsoR
      have hASR : Group.IsAlmostSimple R := Group.IsAlmostSimple.of_mulEquiv φR
      let A_sub : Subgroup R := (alternatingGroup Ω).subgroupOf R
      have : A_sub.Normal := by
        constructor
        intro x hx g
        change g.val * x.val * g.val⁻¹ ∈ alternatingGroup Ω
        exact (inferInstance : (alternatingGroup Ω).Normal).conj_mem x.val hx g.val
      let eA : A_sub ≃* alternatingGroup Ω :=
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun a ↦ ⟨⟨a.val, hAltLe a.property⟩, a.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have : IsSimpleGroup A_sub := eA.isSimpleGroup
      have hSocR : Subgroup.socle R = A_sub :=
        socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup hASR A_sub
      let eSoc : Subgroup.socle G ≃* alternatingGroup (Fin (Nat.card Ω)) :=
        (Subgroup.equivMapOfInjective _ φR.toMonoidHom φR.injective).trans <|
          (MulEquiv.subgroupCongr (φR.map_socle.trans hSocR)).trans <|
            eA.trans <|
              { toFun := fun a ↦ ⟨Equiv.permCongr eΩ a.val, by
                  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
                  exact Equiv.Perm.mem_alternatingGroup.mp a.property⟩
                invFun := fun a ↦ ⟨Equiv.permCongr eΩ.symm a.val, by
                  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
                  exact Equiv.Perm.mem_alternatingGroup.mp a.property⟩
                left_inv := fun a ↦ Subtype.ext (by ext x; simp)
                right_inv := fun a ↦ Subtype.ext (by ext x; simp)
                map_mul' := fun a b ↦ Subtype.ext (Equiv.permCongr_mul eΩ a.val b.val) }
      exact Or.inl ⟨h5, ⟨eSoc⟩⟩
    · exact Or.inr (Or.inl ⟨h15, hA7⟩)
    · have : Fact q.p.Prime := ⟨q.prime_p⟩
      obtain ⟨φK, eΩ, _⟩ := hIso
      have hqcard : Nat.card (GaloisField q.p q.exponent) = q.card := by
        rw [GaloisField.card q.p q.exponent (Nat.ne_of_gt q.exponent_pos),
          TauCeti.PrimePower.card_def]
      have hdeg : Nat.card Ω = (q.card ^ d - 1) / (q.card - 1) := by
        have hmul := Projectivization.natCard_fin_mul_sub_one (GaloisField q.p q.exponent) d
        rw [hqcard] at hmul
        have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
        rw [Nat.card_congr eΩ, ← hmul, Nat.mul_div_cancel _ (by omega : 0 < q.card - 1)]
      have hASK : Group.IsAlmostSimple K := Group.IsAlmostSimple.of_mulEquiv φK
      let fPSL := Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear d
        (GaloisField q.p q.exponent)
      have : fPSL.range.Normal :=
        Matrix.ProjectiveSpecialLinearGroup.instNormalRangeToProjectiveGammaLinear d
          (GaloisField q.p q.exponent)
      let P_sub : Subgroup K := fPSL.range.subgroupOf K
      have : P_sub.Normal := by
        constructor
        intro x hx g
        change g.val * x.val * g.val⁻¹ ∈ fPSL.range
        exact ‹fPSL.range.Normal›.conj_mem x.val hx g.val
      have : IsSimpleGroup
          (Matrix.ProjectiveSpecialLinearGroup (Fin d) (GaloisField q.p q.exponent)) := by
        rcases eq_or_lt_of_le hd with rfl | hd3
        · have hq4 : 4 ≤ Nat.card (GaloisField q.p q.exponent) := by
            rw [hqcard]; exact hd2 rfl
          exact Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard hq4
        · exact Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_three_le_card
            (by rw [Fintype.card_fin]; omega)
      let eP : Matrix.ProjectiveSpecialLinearGroup (Fin d) (GaloisField q.p q.exponent) ≃*
          P_sub :=
        (MonoidHom.ofInjective
          (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_injective d
            (GaloisField q.p q.exponent))).trans
          { toFun := fun x ↦ ⟨⟨x.val, hPSL x.property⟩, x.property⟩
            invFun := fun x ↦ ⟨x.val.val, x.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
      have : IsSimpleGroup P_sub := eP.symm.isSimpleGroup
      have hSocK : Subgroup.socle K = P_sub :=
        socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup hASK P_sub
      let eSoc : Subgroup.socle G ≃*
          Matrix.ProjectiveSpecialLinearGroup (Fin d) (GaloisField q.p q.exponent) :=
        ((Subgroup.equivMapOfInjective _ φK.toMonoidHom φK.injective).trans <|
          (MulEquiv.subgroupCongr (φK.map_socle.trans hSocK)).trans eP.symm)
      exact Or.inr (Or.inr (Or.inl ⟨d, q, hd, hd2, hdeg, ⟨eSoc⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, hP11⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h28, hP8⟩))))
    · obtain ⟨φS, eΩ, _⟩ := hIso
      have hdeg : Nat.card Ω = 2 ^ (m - 1) * (2 ^ m + 1) ∨
          Nat.card Ω = 2 ^ (m - 1) * (2 ^ m - 1) := by
        rw [Nat.card_congr eΩ, Matrix.SymplecticGroup.symplectic_quotient_natCard ε (by omega)]
        cases ε
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hASS : Group.IsAlmostSimple (Matrix.symplecticGroup (Fin m) (ZMod 2)) :=
        Group.IsAlmostSimple.of_mulEquiv φS
      let eGL := (TauCeti.GLSymplecticFin.mulEquivGLSymplectic m (ZMod 2)).trans
        (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin m) (ZMod 2))
      have : NeZero m := ⟨by omega⟩
      have : IsSimpleGroup (TauCeti.GLSymplecticFin m (ZMod 2) ⧸
          Subgroup.center (TauCeti.GLSymplecticFin m (ZMod 2))) :=
        TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center
          (TauCeti.GLSymplecticFin.commutator_eq_top_of_three_le hm3)
      have hCentS : Subgroup.center (Matrix.symplecticGroup (Fin m) (ZMod 2)) = ⊥ := by
        have hS := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hASS
        rw [eq_bot_iff]
        intro x hx
        have hxc : x ∈ Subgroup.centralizer
            (Subgroup.socle (Matrix.symplecticGroup (Fin m) (ZMod 2)) : Set _) :=
          fun y _ ↦ Subgroup.mem_center_iff.mp hx y
        exact hS.centralizer_eq_bot ▸ hxc
      have hCentGL : Subgroup.center (TauCeti.GLSymplecticFin m (ZMod 2)) = ⊥ := by
        have hm := Subgroup.map_center_eq eGL
        rw [hCentS] at hm
        rw [eq_bot_iff]
        intro x hx
        have hx' : eGL x ∈ (⊥ : Subgroup _) := hm ▸ ⟨x, hx, rfl⟩
        exact Subgroup.mem_bot.mpr
          (eGL.injective ((Subgroup.mem_bot.mp hx').trans (map_one eGL).symm))
      have : IsSimpleGroup (TauCeti.GLSymplecticFin m (ZMod 2)) :=
        (QuotientGroup.quotientMulEquivOfEq hCentGL |>.trans
          QuotientGroup.quotientBot).symm.isSimpleGroup
      have : IsSimpleGroup (Matrix.symplecticGroup (Fin m) (ZMod 2)) := eGL.symm.isSimpleGroup
      have hSocS : Subgroup.socle (Matrix.symplecticGroup (Fin m) (ZMod 2)) = ⊤ :=
        @socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup _ _ hASS ⊤ inferInstance
          Subgroup.topEquiv.isSimpleGroup
      let eSoc : Subgroup.socle G ≃* Matrix.symplecticGroup (Fin m) (ZMod 2) :=
        (Subgroup.equivMapOfInjective _ φS.toMonoidHom φS.injective).trans <|
          (MulEquiv.subgroupCongr (φS.map_socle.trans hSocS)).trans Subgroup.topEquiv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm3, hdeg, ⟨eSoc⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, hdeg, hU⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hm, hdeg, hSz⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨m, hm, hdeg, hRee⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨s, hs, hSp⟩))))))))
  · intro h28 ⟨e8⟩
    rcases hfam with ⟨h5, hAlt⟩ | ⟨h15, _⟩ | ⟨d, q, hd, hd2, K, hPSL, hIso⟩ |
        ⟨h11, _⟩ | ⟨_, _, hAut⟩ | ⟨m, ε, hm3, hIso⟩ | ⟨q, hq, hdeg, ⟨eU⟩⟩ |
        ⟨m, hm, hdeg, _⟩ | ⟨m, hm, hdeg, _⟩ | ⟨s, hs, _⟩
    · exfalso
      have : Fintype Ω := Fintype.ofFinite Ω
      have : DecidableEq Ω := Classical.decEq Ω
      have hAltLe : alternatingGroup Ω ≤ (_root_.MulAction.toPermHom G Ω).range := hAlt
      have : IsSimpleGroup (alternatingGroup Ω) := alternatingGroup.isSimpleGroup h5
      let R : Subgroup (Equiv.Perm Ω) := (_root_.MulAction.toPermHom G Ω).range
      obtain ⟨φR, _, _⟩ := _root_.MulAction.isPermActionEquiv_range_toPermHom G Ω
      have hASR : Group.IsAlmostSimple R := Group.IsAlmostSimple.of_mulEquiv φR
      let A_sub : Subgroup R := (alternatingGroup Ω).subgroupOf R
      have : A_sub.Normal := by
        constructor
        intro x hx g
        change g.val * x.val * g.val⁻¹ ∈ alternatingGroup Ω
        exact (inferInstance : (alternatingGroup Ω).Normal).conj_mem x.val hx g.val
      let eA : A_sub ≃* alternatingGroup Ω :=
        { toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun a ↦ ⟨⟨a.val, hAltLe a.property⟩, a.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have : IsSimpleGroup A_sub := eA.isSimpleGroup
      have hSocR : Subgroup.socle R = A_sub :=
        socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup hASR A_sub
      have hcardA : Nat.card (alternatingGroup Ω) = Nat.card (Subgroup.socle G) := by
        rw [← Nat.card_congr eA.toEquiv, ← hSocR, ← φR.map_socle]
        exact (Nat.card_congr
          (Subgroup.equivMapOfInjective _ φR.toMonoidHom φR.injective).toEquiv).symm
      have hcard28 : Nat.card (alternatingGroup Ω) = Nat.factorial 28 / 2 := by
        have : Nontrivial Ω :=
          Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card, h28]; omega)
        rw [nat_card_alternatingGroup, h28]
      have hle : Nat.card (alternatingGroup Ω) ≤ 504 := by
        rw [hcardA, Nat.card_congr e8.toEquiv]; exact natCard_pslTwoEight_le_504
      have hge : 2520 ≤ Nat.factorial 28 / 2 := by
        have h7 : Nat.factorial 7 ≤ Nat.factorial 28 := Nat.factorial_le (by omega)
        have h7val : Nat.factorial 7 = 5040 := by decide
        omega
      omega
    · omega
    · exfalso
      have : Fact q.p.Prime := ⟨q.prime_p⟩
      obtain ⟨φK, eΩ, _⟩ := hIso
      have hqcard : Nat.card (GaloisField q.p q.exponent) = q.card := by
        rw [GaloisField.card q.p q.exponent (Nat.ne_of_gt q.exponent_pos),
          TauCeti.PrimePower.card_def]
      have hmul := Projectivization.natCard_fin_mul_sub_one (GaloisField q.p q.exponent) d
      rw [hqcard, ← Nat.card_congr eΩ, h28] at hmul
      have hq2 : 2 ≤ q.card := q.isPrimePow_card.two_le
      have hd_eq : d = 2 := by
        by_contra hne
        have hd3 : 3 ≤ d := by omega
        by_cases hq5 : 5 ≤ q.card
        · have h1 : q.card ^ 3 ≤ q.card ^ d := Nat.pow_le_pow_right (by omega) hd3
          have h1d : 1 ≤ q.card ^ d := Nat.one_le_pow d q.card (by omega)
          have hmul' : 28 * (q.card - 1) + 1 = q.card ^ d := by omega
          have hq5' : 28 * (q.card - 1) + 1 < q.card ^ 3 := by
            set t := q.card - 5
            have ht : q.card = t + 5 := by omega
            have ht1 : q.card - 1 = t + 4 := by omega
            rw [ht1, ht]
            have hexp : (t + 5) ^ 3 = t ^ 3 + 15 * t ^ 2 + 75 * t + 125 := by ring
            omega
          omega
        · have hq234 : q.card = 2 ∨ q.card = 3 ∨ q.card = 4 := by omega
          rcases hq234 with hq2' | hq3' | hq4'
          · rw [hq2'] at hmul
            have h2d : 2 ^ d = 29 := by omega
            rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | h5'
            · norm_num at h2d
            · norm_num at h2d
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h5'; norm_num at this; omega
          · rw [hq3'] at hmul
            have h3d : 3 ^ d = 57 := by omega
            rcases (by omega : d = 3 ∨ 4 ≤ d) with rfl | h4'
            · norm_num at h3d
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h4'; norm_num at this; omega
          · rw [hq4'] at hmul
            have h4d : 4 ^ d = 85 := by omega
            rcases (by omega : d = 3 ∨ 4 ≤ d) with rfl | h4'
            · norm_num at h4d
            · have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) h4'; norm_num at this; omega
      subst hd_eq
      have hq27 : q.card = 27 := by
        have hsq : q.card ^ 2 - 1 = (q.card - 1) * (q.card + 1) := by
          simpa only [one_pow, mul_comm] using (Nat.sq_sub_sq q.card 1)
        rw [hsq] at hmul
        have hmul' : (q.card - 1) * 28 = (q.card - 1) * (q.card + 1) := by
          rw [mul_comm (q.card - 1) 28]; exact hmul
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q.card - 1) hmul'
        omega
      have hASK : Group.IsAlmostSimple K := Group.IsAlmostSimple.of_mulEquiv φK
      let fPSL := Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear 2
        (GaloisField q.p q.exponent)
      have : fPSL.range.Normal :=
        Matrix.ProjectiveSpecialLinearGroup.instNormalRangeToProjectiveGammaLinear 2
          (GaloisField q.p q.exponent)
      let P_sub : Subgroup K := fPSL.range.subgroupOf K
      have : P_sub.Normal := by
        constructor
        intro x hx g
        change g.val * x.val * g.val⁻¹ ∈ fPSL.range
        exact ‹fPSL.range.Normal›.conj_mem x.val hx g.val
      have : IsSimpleGroup
          (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent)) :=
        Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard (by omega)
      let eP : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent) ≃*
          P_sub :=
        (MonoidHom.ofInjective
          (Matrix.ProjectiveSpecialLinearGroup.toProjectiveGammaLinear_injective 2
            (GaloisField q.p q.exponent))).trans
          { toFun := fun x ↦ ⟨⟨x.val, hPSL x.property⟩, x.property⟩
            invFun := fun x ↦ ⟨x.val.val, x.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
      have : IsSimpleGroup P_sub := eP.symm.isSimpleGroup
      have hSocK : Subgroup.socle K = P_sub :=
        socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup hASK P_sub
      let ePSL : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField q.p q.exponent) ≃*
          PaperLib.ValidLieTypeIndex.pslTwoEight.Group :=
        (eP.trans <| (MulEquiv.subgroupCongr (φK.map_socle.trans hSocK)).symm.trans <|
          (Subgroup.equivMapOfInjective _ φK.toMonoidHom φK.injective).symm).trans e8
      let F27 := GaloisField q.p q.exponent
      let uMat : F27 → Matrix (Fin 2) (Fin 2) F27 := fun x ↦ Matrix.of ![![1, x], ![0, 1]]
      have huDet : ∀ x, (uMat x).det = 1 := fun x ↦ by rw [Matrix.det_fin_two]; simp [uMat]
      let uSL : Multiplicative F27 →* Matrix.SpecialLinearGroup (Fin 2) F27 :=
        { toFun := fun a ↦ ⟨uMat a.toAdd, huDet a.toAdd⟩
          map_one' := Subtype.ext <| by
            ext r c; fin_cases r <;> fin_cases c <;> simp [uMat]
          map_mul' := fun a b ↦ Subtype.ext <| by
            change uMat (a * b).toAdd = uMat a.toAdd * uMat b.toAdd
            ext r c; fin_cases r <;> fin_cases c <;>
              simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm] }
      let uHom : Multiplicative F27 →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F27 :=
        (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F27))).comp uSL
      have huInj : Function.Injective uHom := by
        intro a b hab
        have h1 : uHom (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
          ← Matrix.SpecialLinearGroup.toProjectiveGammaLinear_ker 2 F27, MonoidHom.mem_ker] at h1
        change QuotientGroup.mk' (Matrix.gammaScalarSubgroup 2 F27)
          (Matrix.linearToGammaLinear 2 F27 (uSL (a * b⁻¹)).toGL) = 1 at h1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
        obtain ⟨u, hu⟩ := h1
        have hleft := congrArg (fun M : GL (Fin 2) F27 ↦ (M : Matrix (Fin 2) (Fin 2) F27) 0 1)
          (congrArg SemidirectProduct.left hu)
        have hval : ((uSL (a * b⁻¹)).toGL : Matrix (Fin 2) (Fin 2) F27) 0 1 =
            (a * b⁻¹).toAdd := rfl
        have hsc : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u : GL (Fin 2) F27) :
            Matrix (Fin 2) (Fin 2) F27) 0 1 = 0 := by simp
        have hab0 : (a * b⁻¹).toAdd = 0 := hval.symm.trans (hleft.symm.trans hsc)
        rw [toAdd_mul, toAdd_inv, add_neg_eq_zero] at hab0
        exact Multiplicative.toAdd.injective hab0
      have hdvd27 : 27 ∣ Nat.card PaperLib.ValidLieTypeIndex.pslTwoEight.Group := by
        have hdvd := Subgroup.card_dvd_of_injective (ePSL.toMonoidHom.comp uHom)
          (ePSL.injective.comp huInj)
        rwa [Nat.card_congr Multiplicative.toAdd, hqcard, hq27] at hdvd
      have hdvd504 : 27 ∣ 504 := hdvd27.trans natCard_pslTwoEight_dvd_504
      omega
    · omega
    · exact hAut
    · exfalso
      obtain ⟨φS, eΩ, _⟩ := hIso
      have hdeg := Matrix.SymplecticGroup.symplectic_quotient_natCard ε (by omega : 1 ≤ m)
      rw [← Nat.card_congr eΩ, h28] at hdeg
      have hm_eq : m = 3 := by
        by_contra hne
        have hm4 : 4 ≤ m := by omega
        have h1 : 2 ^ 3 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4
        cases ε
        · simp only [Bool.false_eq_true, ↓reduceIte] at hdeg
          have := Nat.mul_le_mul h1 (by omega : 15 ≤ 2 ^ m - 1); omega
        · simp only [↓reduceIte] at hdeg
          have := Nat.mul_le_mul h1 (by omega : 17 ≤ 2 ^ m + 1); omega
      subst hm_eq
      have hASS : Group.IsAlmostSimple (Matrix.symplecticGroup (Fin 3) (ZMod 2)) :=
        Group.IsAlmostSimple.of_mulEquiv φS
      let eGL := (TauCeti.GLSymplecticFin.mulEquivGLSymplectic 3 (ZMod 2)).trans
        (TauCeti.GLSymplectic.mulEquivSymplecticGroup (Fin 3) (ZMod 2))
      have : IsSimpleGroup (TauCeti.GLSymplecticFin 3 (ZMod 2) ⧸
          Subgroup.center (TauCeti.GLSymplecticFin 3 (ZMod 2))) :=
        TauCeti.GLSymplecticFin.isSimpleGroup_quotient_center
          (TauCeti.GLSymplecticFin.commutator_eq_top_of_three_le le_rfl)
      have hCentS : Subgroup.center (Matrix.symplecticGroup (Fin 3) (ZMod 2)) = ⊥ := by
        have hS := Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hASS
        rw [eq_bot_iff]
        intro x hx
        have hxc : x ∈ Subgroup.centralizer
            (Subgroup.socle (Matrix.symplecticGroup (Fin 3) (ZMod 2)) : Set _) :=
          fun y _ ↦ Subgroup.mem_center_iff.mp hx y
        exact hS.centralizer_eq_bot ▸ hxc
      have hCentGL : Subgroup.center (TauCeti.GLSymplecticFin 3 (ZMod 2)) = ⊥ := by
        have hm := Subgroup.map_center_eq eGL
        rw [hCentS] at hm
        rw [eq_bot_iff]
        intro x hx
        have hx' : eGL x ∈ (⊥ : Subgroup _) := hm ▸ ⟨x, hx, rfl⟩
        exact Subgroup.mem_bot.mpr
          (eGL.injective ((Subgroup.mem_bot.mp hx').trans (map_one eGL).symm))
      have : IsSimpleGroup (TauCeti.GLSymplecticFin 3 (ZMod 2)) :=
        (QuotientGroup.quotientMulEquivOfEq hCentGL |>.trans
          QuotientGroup.quotientBot).symm.isSimpleGroup
      have : IsSimpleGroup (Matrix.symplecticGroup (Fin 3) (ZMod 2)) := eGL.symm.isSimpleGroup
      have hSocS : Subgroup.socle (Matrix.symplecticGroup (Fin 3) (ZMod 2)) = ⊤ :=
        @socle_eq_of_isAlmostSimple_of_normal_isSimpleGroup _ _ hASS ⊤ inferInstance
          Subgroup.topEquiv.isSimpleGroup
      let eSp : Matrix.symplecticGroup (Fin 3) (ZMod 2) ≃*
          PaperLib.ValidLieTypeIndex.pslTwoEight.Group :=
        (Subgroup.topEquiv.symm.trans <|
          (MulEquiv.subgroupCongr (φS.map_socle.trans hSocS)).symm.trans <|
            (Subgroup.equivMapOfInjective _ φS.toMonoidHom φS.injective).symm).trans e8
      let P : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
      let Q : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0]]
      let S : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
      let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) (ZMod 2) := Matrix.fromBlocks P Q 0 S
      have hM : M ∈ Matrix.symplecticGroup (Fin 3) (ZMod 2) := by
        rw [SymplecticGroup.mem_iff']; dsimp only [M, P, Q, S]; decide
      let gSp : Matrix.symplecticGroup (Fin 3) (ZMod 2) := ⟨M, hM⟩
      have hgSp4 : gSp ^ 4 = 1 := Subtype.ext <| by
        rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]; dsimp only [gSp, M, P, Q, S]; decide
      have hgSp2 : gSp ^ 2 ≠ 1 := fun h ↦ by
        have h' : M ^ 2 = 1 := by
          simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val h
        dsimp only [M, P, Q, S] at h'
        exact absurd h' (by decide)
      have h4' : (eSp gSp) ^ 4 = 1 := by rw [← map_pow, hgSp4, map_one]
      have h2' : (eSp gSp) ^ 2 = 1 := pslTwoEight_sq_eq_one_of_pow_four_eq_one (eSp gSp) h4'
      exact hgSp2 (eSp.injective (by rw [map_pow, map_one]; exact h2'))
    · exfalso
      have hq3 : q.card = 3 := by
        by_contra hne
        have hq4 : 4 ≤ q.card := by omega
        have := Nat.pow_le_pow_left hq4 3
        omega
      obtain ⟨g, hg4, hg2⟩ := exists_order_four_in_psuThree_three q hq hq3
      let eU8 : (PaperLib.ValidLieTypeIndex.psuThree q hq).Group ≃*
          PaperLib.ValidLieTypeIndex.pslTwoEight.Group := eU.symm.trans e8
      have h4' : (eU8 g) ^ 4 = 1 := by rw [← map_pow, hg4, map_one]
      have h2' : (eU8 g) ^ 2 = 1 := pslTwoEight_sq_eq_one_of_pow_four_eq_one (eU8 g) h4'
      exact hg2 (eU8.injective (by rw [map_pow, map_one]; exact h2'))
    · exfalso
      have h8 : 2 ^ 3 ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.pow_le_pow_left h8 2
      omega
    · exfalso
      have h27 : 3 ^ 3 ≤ 3 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.pow_le_pow_left h27 3
      omega
    · exfalso
      rcases hs with ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

end PaperLib
