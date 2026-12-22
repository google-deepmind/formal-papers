/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Permutation
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.NormalClosure

/-!
# Discriminant Tower and Normal-Closure Bounds

This file establishes the unconditional algebraic discriminant bounds used in Stark's 1974
effective zero-free region for Dedekind zeta functions:

* `TauCeti.LFunctions.natAbs_discr_pow_dvd_of_intermediateField`: for any tower `ℚ ⊆ E ⊆ L`,
  `|d_E| ^ [L : E] ∣ |d_L|`.
* `TauCeti.LFunctions.sqrt_natAbs_discr_le_rpow_of_finrank_eq_two`: for a quadratic subfield
  `E ⊆ L`, `√|d_E| ≤ |d_L| ^ (1 / [L : ℚ])`.
* `TauCeti.LFunctions.exists_normalClosure_discr_le`: every number field `L` embeds into a
  Galois number field `N / ℚ` with `[N : ℚ] ≤ [L : ℚ]!` and `|d_N| ≤ |d_L| ^ [N : ℚ]`.
-/

public section

open scoped NumberField

namespace TauCeti.LFunctions

/-- **Tower discriminant divisibility.** For any tower of number fields `ℚ ⊆ E ⊆ L`,
`|d_E| ^ [L : E] ∣ |d_L|`. -/
theorem natAbs_discr_pow_dvd_of_intermediateField
    (E L : Type*) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L] :
    (NumberField.discr E).natAbs ^ Module.finrank E L ∣ (NumberField.discr L).natAbs := by
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) L (𝓞 L)]
  exact dvd_mul_left _ _

/-- **Quadratic subfield discriminant bound.** If `E ⊆ L` with `[E : ℚ] = 2`, then
`√|d_E| ≤ |d_L| ^ (1 / [L : ℚ])`. -/
theorem sqrt_natAbs_discr_le_rpow_of_finrank_eq_two
    (E L : Type*) [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    (hE : Module.finrank ℚ E = 2) :
    Real.sqrt ((NumberField.discr E).natAbs : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) ^ ((Module.finrank ℚ L : ℝ)⁻¹) := by
  have hdvd : (NumberField.discr E).natAbs ^ Module.finrank E L ∣ (NumberField.discr L).natAbs :=
    natAbs_discr_pow_dvd_of_intermediateField E L
  have hL_pos : 0 < (NumberField.discr L).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
  have hE_nonneg : (0 : ℝ) ≤ ((NumberField.discr E).natAbs : ℝ) := Nat.cast_nonneg _
  have hdeg : Module.finrank ℚ L = 2 * Module.finrank E L := by
    rw [← hE, Module.finrank_mul_finrank ℚ E L]
  have hEL_pos : (0 : ℝ) < (Module.finrank E L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hLdeg_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hle_real : ((NumberField.discr E).natAbs : ℝ) ^ (Module.finrank E L : ℝ) ≤
      ((NumberField.discr L).natAbs : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_of_dvd hL_pos hdvd
  have hexp : (Module.finrank E L : ℝ) * (Module.finrank ℚ L : ℝ)⁻¹ = (1 : ℝ) / 2 := by
    rw [hdeg, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hEL_pos.ne']
  calc Real.sqrt ((NumberField.discr E).natAbs : ℝ)
      = ((NumberField.discr E).natAbs : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    _ = (((NumberField.discr E).natAbs : ℝ) ^ (Module.finrank E L : ℝ)) ^
          ((Module.finrank ℚ L : ℝ)⁻¹) := by
        rw [← Real.rpow_mul hE_nonneg, hexp]
    _ ≤ ((NumberField.discr L).natAbs : ℝ) ^ ((Module.finrank ℚ L : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hE_nonneg _) hle_real (inv_nonneg.mpr hLdeg_pos.le)

/-- **Finite-group union bound for ramification filtrations.** If `A ≤ G` meets `⋂ i, H i`
trivially, then `|A| - 1 ≤ ∑ i, (|A| - |A ⊓ H i|)`. -/
private theorem card_sub_one_le_sum_card_sub_inf {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) {ι : Type*} [Fintype ι] (H : ι → Subgroup G)
    (hinter : ∀ g ∈ A, (∀ i, g ∈ H i) → g = 1) :
    Nat.card A - 1 ≤ ∑ i : ι, (Nat.card A - Nat.card (A ⊓ H i : Subgroup G)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype A := Fintype.ofFinite A
  let _ : ∀ i, Fintype (A ⊓ H i : Subgroup G) := fun i ↦ Fintype.ofFinite _
  let S : Finset G := Finset.univ.filter (fun g : G ↦ g ∈ A ∧ g ≠ 1)
  have hA : (Finset.univ.filter (fun g : G ↦ g ∈ A)).card = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcardS : S.card = Nat.card A - 1 := by
    rw [show S = (Finset.univ.filter (fun g : G ↦ g ∈ A)).erase 1 by ext g; simp [S, and_comm],
      Finset.card_erase_of_mem (by simp), hA]
  have hcov : S ⊆ Finset.univ.biUnion
      (fun i : ι ↦ Finset.univ.filter (fun g ↦ g ∈ A ∧ g ∉ H i)) := fun g hg ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hnot : ¬ ∀ i, g ∈ H i := fun hall ↦ hg.2 (hinter g hg.1 hall)
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hg.1, hi]⟩
  have hpiece (i : ι) : (Finset.univ.filter (fun g : G ↦ g ∈ A ∧ g ∉ H i)).card =
      Nat.card A - Nat.card (A ⊓ H i : Subgroup G) := by
    have hsub : Finset.univ.filter (fun g : G ↦ g ∈ A ⊓ H i) ⊆
        Finset.univ.filter (fun g : G ↦ g ∈ A) := fun g hg ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgroup.mem_inf] at hg ⊢; exact hg.1
    rw [show Finset.univ.filter (fun g : G ↦ g ∈ A ∧ g ∉ H i) =
        (Finset.univ.filter (fun g : G ↦ g ∈ A)) \
          (Finset.univ.filter (fun g : G ↦ g ∈ A ⊓ H i)) by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Subgroup.mem_inf, not_and]; tauto,
      Finset.card_sdiff_of_subset hsub, hA]
    congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcardS]
  exact ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans_eq (by simp_rw [hpiece])

/-- **Normal-closure discriminant divisibility.** If `N / ℚ` is Galois and
`E : IntermediateField ℚ N` has `normalClosure ℚ E N = ⊤`, then `|d_N| ∣ |d_E| ^ [N : ℚ]`. -/
private theorem natAbs_discr_dvd_pow_of_normalClosure_eq_top
    {N : Type*} [Field N] [NumberField N] [IsGalois ℚ N]
    (E : IntermediateField ℚ N) (hE : IntermediateField.normalClosure ℚ E N = ⊤) :
    (NumberField.discr N).natAbs ∣ (NumberField.discr E).natAbs ^ Module.finrank ℚ N := by
  classical
  let G := N ≃ₐ[ℚ] N; let H : Subgroup G := E.fixingSubgroup
  have hfix : IntermediateField.fixedField H = E := IsGalois.fixedField_fixingSubgroup E
  have hcore : H.normalCore = ⊥ := by
    rw [← IntermediateField.fixingSubgroup_fixedField H.normalCore,
      ← IntermediateField.normalClosure_fixedField, hfix, hE, IntermediateField.fixingSubgroup_top]
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let rep : G ⧸ H → G := fun q ↦ Quotient.out q
  let Hq : G ⧸ H → Subgroup G := fun q ↦ Subgroup.map (MulAut.conj (rep q)).toMonoidHom H
  have hinter : ∀ g : G, (∀ q : G ⧸ H, g ∈ Hq q) → g = 1 := fun g hg ↦ by
    have hg_core : g ∈ H.normalCore := by
      rw [Subgroup.normalCore_eq_ker, MonoidHom.mem_ker]; ext q
      simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
      obtain ⟨h, hh, hgh⟩ := hg q
      have hconj : (rep q) * h * (rep q)⁻¹ = g := by simpa [MulAut.conj_apply] using hgh
      rw [(Quotient.out_eq q).symm]
      change QuotientGroup.mk (g * rep q) = QuotientGroup.mk (rep q)
      rw [QuotientGroup.eq, show (g * rep q)⁻¹ * rep q = h⁻¹ by rw [← hconj]; group]
      exact H.inv_mem hh
    exact Subgroup.mem_bot.mp (hcore ▸ hg_core)
  let Iq : G ⧸ H → Ideal (𝓞 N) := fun q ↦
    (differentIdeal ℤ (𝓞 ↥(IntermediateField.fixedField (Hq q)))).map
      (algebraMap (𝓞 ↥(IntermediateField.fixedField (Hq q))) (𝓞 N))
  have hIq_ne (q : G ⧸ H) : Iq q ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  have hprod_ne : (∏ q : G ⧸ H, Iq q) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]; exact fun q _ ↦ hIq_ne q
  have hdvd_diff : differentIdeal ℤ (𝓞 N) ∣ ∏ q : G ⧸ H, Iq q := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot]; intro P hP
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 N) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    have hfinN := FiniteMultiplicity.of_prime_left hP (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 N))
    have hfinProd := FiniteMultiplicity.of_prime_left hP hprod_ne
    rw [hfinN.emultiplicity_eq_multiplicity, hfinProd.emultiplicity_eq_multiplicity, Nat.cast_le]
    have hmult_prod : multiplicity P (∏ q : G ⧸ H, Iq q) = ∑ q : G ⧸ H, multiplicity P (Iq q) := by
      have hem : ∀ s : Finset (G ⧸ H),
          emultiplicity P (∏ q ∈ s, Iq q) = ∑ q ∈ s, emultiplicity P (Iq q) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact emultiplicity_eq_zero.mpr fun h ↦ hP.not_isUnit (isUnit_of_dvd_one h)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, emultiplicity_mul hP, ih]
      have hem_univ := hem Finset.univ
      rw [hfinProd.emultiplicity_eq_multiplicity, show (∑ q : G ⧸ H, emultiplicity P (Iq q)) =
        ((∑ q : G ⧸ H, multiplicity P (Iq q) : ℕ) : ℕ∞) by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun q _ ↦
            (FiniteMultiplicity.of_prime_left hP (hIq_ne q)).emultiplicity_eq_multiplicity]
        at hem_univ
      exact_mod_cast hem_univ
    have hmult_q (q : G ⧸ H) : multiplicity P (Iq q) =
        ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup G i) -
          Nat.card (w.asIdeal.ramificationGroup G i ⊓ Hq q : Subgroup G)) := by
      let Fq := IntermediateField.fixedField (Hq q); let u := w.under (𝓞 ↥Fq)
      let _ : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩; let _ : w.asIdeal.IsPrime := w.isPrime
      rw [show multiplicity P (Iq q) = w.asIdeal.ramificationIdx (𝓞 ↥Fq) *
          multiplicity u.asIdeal (differentIdeal ℤ (𝓞 ↥Fq)) from
          Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
            u.asIdeal w.asIdeal w.ne_bot (differentIdeal ℤ (𝓞 ↥Fq)),
        ← TauCeti.differentIdeal_ringOfIntegers_rat_eq_int]
      exact w.ramificationIdx_mul_multiplicity_differentIdeal_fixedField (K := ℚ) (Hq q)
    rw [hmult_prod, ← TauCeti.differentIdeal_ringOfIntegers_rat_eq_int,
      w.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one (K := ℚ)]
    simp_rw [hmult_q]
    let _ : FaithfulSMul G (𝓞 N) := IsGaloisGroup.faithful (𝓞 ℚ)
    obtain ⟨M, hM⟩ := Ideal.exists_forall_ramificationGroup_eq_bot (G := G) w.isPrime.ne_top
    have hsupp_N : (Function.support fun i : ℕ ↦
        Nat.card (w.asIdeal.ramificationGroup G i) - 1) ⊆ (Finset.range M : Set ℕ) := fun i hi ↦ by
      simp only [Finset.coe_range, Set.mem_Iio]; by_contra hge
      rw [Function.mem_support, hM i (Nat.le_of_not_lt hge), Nat.card_unique] at hi; exact hi rfl
    have hsupp_q (q : G ⧸ H) : (Function.support fun i : ℕ ↦
        Nat.card (w.asIdeal.ramificationGroup G i) -
          Nat.card (w.asIdeal.ramificationGroup G i ⊓ Hq q : Subgroup G)) ⊆
        (Finset.range M : Set ℕ) := fun i hi ↦ by
      simp only [Finset.coe_range, Set.mem_Iio]; by_contra hge
      rw [Function.mem_support, hM i (Nat.le_of_not_lt hge), bot_inf_eq, Nat.sub_self] at hi
      exact hi rfl
    rw [finsum_eq_sum_of_support_subset _ hsupp_N,
      show (∑ q : G ⧸ H, ∑ᶠ i : ℕ, (Nat.card (w.asIdeal.ramificationGroup G i) -
          Nat.card (w.asIdeal.ramificationGroup G i ⊓ Hq q : Subgroup G))) =
        ∑ i ∈ Finset.range M, ∑ q : G ⧸ H, (Nat.card (w.asIdeal.ramificationGroup G i) -
          Nat.card (w.asIdeal.ramificationGroup G i ⊓ Hq q : Subgroup G)) by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ finsum_eq_sum_of_support_subset _ (hsupp_q q)]
    exact Finset.sum_le_sum fun i _ ↦ card_sub_one_le_sum_card_sub_inf
      (w.asIdeal.ramificationGroup G i) Hq (fun g _ hg ↦ hinter g hg)
  have hnorm_dvd : (NumberField.discr N).natAbs ∣ ∏ q : G ⧸ H, Ideal.absNorm (Iq q) := by
    rw [← NumberField.absNorm_differentIdeal N (𝓞 N), ← map_prod]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd_diff)
  have hfactor (q : G ⧸ H) :
      Ideal.absNorm (Iq q) = (NumberField.discr E).natAbs ^ Module.finrank E N := by
    let Fq := IntermediateField.fixedField (Hq q)
    have hmem_Fq : ∀ x ∈ E, rep q x ∈ Fq := fun x hx ↦ by
      rw [IntermediateField.mem_fixedField_iff]; rintro σ ⟨h, hh, rfl⟩
      have hx_fix : h x = x := (hfix.symm ▸ hx) ⟨h, hh⟩
      change (rep q * h * (rep q)⁻¹) (rep q x) = rep q x
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply,
        hx_fix]
    have hmem_E : ∀ y ∈ Fq, (rep q).symm y ∈ E := fun y hy ↦ by
      rw [← hfix]; rintro ⟨h, hh⟩; change h ((rep q).symm y) = (rep q).symm y
      apply (rep q).injective; rw [AlgEquiv.apply_symm_apply]
      have h1 : (rep q * h * (rep q)⁻¹) y = y := by
        simpa [MulAut.conj_apply] using hy ⟨_, ⟨h, hh, rfl⟩⟩
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h1; exact h1
    let eEq : E ≃ₐ[ℚ] Fq :=
      AlgEquiv.ofCommutes
        { toFun := fun x ↦ ⟨rep q x.val, hmem_Fq x.val x.property⟩
          invFun := fun y ↦ ⟨(rep q).symm y.val, hmem_E y.val y.property⟩
          left_inv := fun x ↦ Subtype.ext ((rep q).symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext ((rep q).apply_symm_apply y.val)
          map_mul' := fun x y ↦ Subtype.ext (map_mul (rep q) x.val y.val)
          map_add' := fun x y ↦ Subtype.ext (map_add (rep q) x.val y.val) }
        fun r ↦ Subtype.ext ((rep q).commutes r)
    have hdeg_eq : Module.finrank Fq N = Module.finrank E N := by
      have := Module.finrank_mul_finrank ℚ E N; have := Module.finrank_mul_finrank ℚ Fq N
      have := eEq.toLinearEquiv.finrank_eq; have : 0 < Module.finrank ℚ E := Module.finrank_pos
      nlinarith
    have hmap_norm :
        Ideal.absNorm (Iq q) = (NumberField.discr Fq).natAbs ^ Module.finrank Fq N := by
      dsimp only [Iq, Fq]
      rw [Ideal.absNorm_algebraMap, NumberField.absNorm_differentIdeal ↥Fq (𝓞 ↥Fq),
        IsFractionRing.finrank_eq (𝓞 ↥Fq) ↥Fq (𝓞 N) N]
    rw [hmap_norm, ← NumberField.discr_eq_discr_of_algEquiv E eEq, hdeg_eq]
  have hcard_quot : Fintype.card (G ⧸ H) = Module.finrank ℚ E := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [IsGalois.card_aut_eq_finrank ℚ N,
      Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv,
      IsGalois.card_aut_eq_finrank (IntermediateField.fixedField H) N, hfix,
      Nat.card_eq_fintype_card] at hlag
    have := Module.finrank_mul_finrank ℚ E N; have : 0 < Module.finrank E N := Module.finrank_pos
    nlinarith
  rw [show (∏ q : G ⧸ H, Ideal.absNorm (Iq q)) =
      (NumberField.discr E).natAbs ^ Module.finrank ℚ N by
    simp_rw [hfactor]
    rw [Finset.prod_const, Finset.card_univ, hcard_quot, ← pow_mul, mul_comm,
      Module.finrank_mul_finrank ℚ E N]] at hnorm_dvd
  exact hnorm_dvd

/-- **Normal-closure discriminant bound.** Every number field `L` embeds into a Galois number
field `N / ℚ` with `[N : ℚ] ≤ [L : ℚ]!` and `|d_N| ≤ |d_L| ^ [N : ℚ]`. -/
theorem exists_normalClosure_discr_le (L : Type*) [Field L] [NumberField L] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra L N) (_ : IsGalois ℚ N),
      Module.finrank ℚ N ≤ (Module.finrank ℚ L).factorial ∧
      (NumberField.discr N).natAbs ≤ (NumberField.discr L).natAbs ^ Module.finrank ℚ N := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ L
  let p : Polynomial ℚ := minpoly ℚ α; let N : Type := p.SplittingField
  have hp_ne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have hN_normal : Normal ℚ N := Normal.of_isSplittingField p; have hN_gal : IsGalois ℚ N := {}
  obtain ⟨β, hβ_eval⟩ := (Polynomial.SplittingField.splits p).exists_eval_eq_zero (by
    rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hp_ne]
    exact_mod_cast (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)).ne')
  have hβ : β ∈ p.rootSet N :=
    (Polynomial.mem_rootSet_of_ne hp_ne).mpr (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map])
  let pbTop := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  let eTop : L ≃ₐ[ℚ] IntermediateField.adjoin ℚ ({α} : Set L) :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)
  have hmin_pb : minpoly ℚ pbTop.gen = p := by
    simpa [p, pbTop] using (minpoly.algHom_eq (IntermediateField.adjoin ℚ ({α} : Set L)).val
      (IntermediateField.adjoin ℚ ({α} : Set L)).val.injective pbTop.gen).symm
  let φ : L →ₐ[ℚ] N := (pbTop.lift β (by
    rw [hmin_pb]; exact (Polynomial.mem_rootSet_of_ne hp_ne).mp hβ)).comp eTop.toAlgHom
  have hnc_top : IntermediateField.normalClosure ℚ φ.fieldRange N = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.top_toSubalgebra, eq_top_iff,
      ← Polynomial.SplittingField.adjoin_rootSet, Algebra.adjoin_le_iff]
    intro r hr
    let ψ : L →ₐ[ℚ] N := (pbTop.lift r (by
      rw [hmin_pb]; exact (Polynomial.mem_rootSet_of_ne hp_ne).mp hr)).comp eTop.toAlgHom
    have hψα : ψ α = r := by have heα : eTop α = pbTop.gen := Subtype.ext rfl; simp [ψ, heα]
    exact AlgHom.fieldRange_le_normalClosure (ψ.comp φ.equivFieldRange.symm.toAlgHom)
      ⟨φ.equivFieldRange α, by simp [hψα]⟩
  have hdeg_le : Module.finrank ℚ N ≤ (Module.finrank ℚ L).factorial := by
    have _ : FaithfulSMul (N ≃ₐ[ℚ] N) (φ.fieldRange →ₐ[ℚ] N) :=
      TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top hnc_top
    have hcard_le := Nat.card_le_card_of_injective
      (MulAction.toPerm (α := N ≃ₐ[ℚ] N) (β := φ.fieldRange →ₐ[ℚ] N)) MulAction.toPerm_injective
    let _ : Fintype (φ.fieldRange →ₐ[ℚ] N) := minpoly.AlgHom.fintype ℚ φ.fieldRange N
    rw [IsGalois.card_aut_eq_finrank ℚ N, Nat.card_eq_fintype_card, Fintype.card_perm,
      AlgHom.card_of_normal, φ.equivFieldRange.symm.toLinearEquiv.finrank_eq] at hcard_le
    exact hcard_le
  have hdiscr_le :
      (NumberField.discr N).natAbs ≤ (NumberField.discr L).natAbs ^ Module.finrank ℚ N := by
    have hdvd := natAbs_discr_dvd_pow_of_normalClosure_eq_top φ.fieldRange hnc_top
    rw [← NumberField.discr_eq_discr_of_algEquiv L φ.equivFieldRange] at hdvd
    exact Nat.le_of_dvd (pow_pos (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)) _) hdvd
  exact ⟨N, inferInstance, inferInstance, φ.toRingHom.toAlgebra, hN_gal, hdeg_le, hdiscr_le⟩

end TauCeti.LFunctions
