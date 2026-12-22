/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterUnfolding
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight

import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Finite-conductor lattice weights for unitary Hecke characters

For a unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`) and a nonzero integral ideal
`J`, this file constructs the finite-conductor lattice weight `finiteCondLatticeWeight χ J` on
`idealLattice K (FractionalIdeal.mk0 K J)` and establishes:
1. Boundedness (`norm_finiteCondLatticeWeight_le_one`),
2. Periodicity modulo `idealLattice K (FractionalIdeal.mk0 K (J * 𝔣))`
   (`finiteCondLatticeWeight_add_mem`),
3. Unit compatibility with `archChar` when `heckeAvgImShift χ = 0`
   (`finiteCondLatticeWeight_unit_compat`),
4. Additive identification of the quotient `M ⧸ L` with `𝓞 K ⧸ χ.finiteConductor` when `J` is
   coprime to `χ.finiteConductor` (`latticeQuotientEquivQuotient`), and
5. Vanishing of the character sum over `M ⧸ L` whenever `χ.finiteConductor ≠ ⊤`
   (`sum_finiteCondLatticeWeight_eq_zero_of_finiteConductor_ne_top`).
-/

public noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  NumberField.Units Set Submodule
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  Topology
open scoped BigOperators NumberField nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Character orthogonality and local-to-global approximation -/

/-- Character orthogonality on a finite group: any nontrivial `ℂˣ`-valued homomorphism has sum
zero. -/
theorem sum_monoidHom_eq_zero_of_ne_one {G : Type*} [Group G] [Fintype G]
    (η : G →* ℂˣ) (hη : η ≠ 1) :
    (∑ g : G, (η g : ℂ)) = 0 := by
  have hex : ∃ g₀ : G, η g₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hη (MonoidHom.ext h)
  obtain ⟨g₀, hg₀⟩ := hex
  have hshift : (η g₀ : ℂ) * (∑ g : G, (η g : ℂ)) = ∑ g : G, (η g : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ ?_
    simp [map_mul]
  have hne : (η g₀ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hg₀ (Units.ext h))
  have hmul : ((η g₀ : ℂ) - 1) * (∑ g : G, (η g : ℂ)) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left hne

private theorem valued_algebraMap_ringOfIntegers (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) = v.intValuation a := by
  rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) a,
    HeightOneSpectrum.algebraMap_adicCompletion]
  simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [v.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]

private theorem algebraMap_adicCompletion_ne_zero_of_notMem {v : HeightOneSpectrum (𝓞 K)}
    {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    algebraMap (𝓞 K) (v.adicCompletion K) a ≠ 0 := by
  intro h0
  have hv0 : v.intValuation a = 0 := by
    rw [← valued_algebraMap_ringOfIntegers v a, h0, map_zero]
  exact ha ((v.intValuation_lt_one_iff_mem a).mp (by rw [hv0]; exact zero_lt_one))

private theorem exists_ringOfIntegers_sub_le_of_mem_unitFiltration_zero
    (v : HeightOneSpectrum (𝓞 K)) {u : (v.adicCompletion K)ˣ}
    (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0) {e : ℕ} (he : 0 < e) :
    ∃ a : 𝓞 K, a ∉ v.asIdeal ∧
      Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a - (u : v.adicCompletion K)) ≤
        WithZero.exp (-(e : ℤ)) := by
  have hu1 : Valued.v (u : v.adicCompletion K) = 1 :=
    ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp hu).1
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hπ_val : Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) :=
    v.isUniformizer_iff_valued_eq_exp_neg_one.mp hπ
  have hπe_val : Valued.v ((π : v.adicCompletion K) ^ e) = WithZero.exp (-(e : ℤ)) := by
    rw [map_pow, hπ_val, ← WithZero.exp_nsmul, nsmul_eq_mul]
    congr 1; ring
  have hπe0 : Valued.v.restrict ((π : v.adicCompletion K) ^ e) ≠ 0 := by
    intro h0
    have h1 : Valued.v ((π : v.adicCompletion K) ^ e) = 0 := by
      rw [← Valuation.embedding_restrict (Valued.v (R := v.adicCompletion K)), h0, map_zero]
    rw [hπe_val] at h1
    exact WithZero.exp_ne_zero h1
  have hopen : {y : v.adicCompletion K |
      Valued.v (y - (u : v.adicCompletion K)) < WithZero.exp (-(e : ℤ))} ∈
      𝓝 (u : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 (Valued.v.restrict ((π : v.adicCompletion K) ^ e)) hπe0, fun y hy ↦ ?_⟩
    change Valued.v (y - (u : v.adicCompletion K)) < WithZero.exp (-(e : ℤ))
    rw [← hπe_val]
    exact (Valued.v (R := v.adicCompletion K)).restrict_lt_iff.mp hy
  obtain ⟨b, hb⟩ := (v.denseRange_algebraMap (K := K)).exists_mem_open
    isOpen_interior ⟨(u : v.adicCompletion K), mem_interior_iff_mem_nhds.mpr hopen⟩
  have hb_lt : Valued.v (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) <
      WithZero.exp (-(e : ℤ)) := interior_subset hb
  have hexp_lt : WithZero.exp (-(e : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hb_val : Valued.v (algebraMap K (v.adicCompletion K) b) = 1 := by
    have hsub : algebraMap K (v.adicCompletion K) b =
        (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) +
          (u : v.adicCompletion K) := by ring
    rw [hsub]
    have hlt : Valued.v (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) <
        Valued.v (u : v.adicCompletion K) := by
      rw [hu1]; exact hb_lt.trans hexp_lt
    rw [Valuation.map_add_of_distinct_val Valued.v hlt.ne, max_eq_right hlt.le, hu1]
  have hbv : v.valuation K b = 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' b]; exact hb_val
  obtain ⟨r, s, hs0, hbs⟩ := IsFractionRing.div_surjective (A := 𝓞 K) b
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs0
  set k : ℕ :=
    (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({s} : Set (𝓞 K)))).factors
  have hvs : v.intValuation s = WithZero.exp (-(k : ℤ)) :=
    HeightOneSpectrum.intValuation_if_neg v hs_ne
  have hvk_dvd : v.asIdeal ^ k ∣ Ideal.span ({s} : Set (𝓞 K)) := by
    rw [← v.intValuation_le_pow_iff_dvd s k, hvs]
  obtain ⟨I, hI_eq⟩ := hvk_dvd
  have hnot_dvd : ¬ v.asIdeal ∣ I := by
    intro hdv
    have hpow : v.asIdeal ^ (k + 1) ∣ Ideal.span ({s} : Set (𝓞 K)) := by
      rw [pow_succ, hI_eq]; exact mul_dvd_mul_left (v.asIdeal ^ k) hdv
    have hle : v.intValuation s ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) :=
      (v.intValuation_le_pow_iff_dvd s (k + 1)).mpr hpow
    rw [hvs] at hle
    have := WithZero.exp_le_exp.mp hle
    omega
  have hsup : I ⊔ v.asIdeal = ⊤ := by
    by_contra hne
    have heq : I ⊔ v.asIdeal = v.asIdeal := (v.isMaximal.eq_of_le hne le_sup_right).symm
    exact hnot_dvd (Ideal.dvd_iff_le.mpr (le_sup_left.trans heq.le))
  obtain ⟨α, hαI, β, hβv, hαβ⟩ :=
    Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  have hα_not : α ∉ v.asIdeal := by
    intro hαv
    have h1v : (1 : 𝓞 K) ∈ v.asIdeal := hαβ ▸ v.asIdeal.add_mem hαv hβv
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  have hvr_le : v.intValuation r ≤ WithZero.exp (-(k : ℤ)) := by
    have hval_eq : v.valuation K b = v.intValuation r / v.intValuation s := by
      rw [← hbs, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap]
    rw [hbv] at hval_eq
    have hvs0 : v.intValuation s ≠ 0 := by rw [hvs]; exact WithZero.exp_ne_zero
    have hreq : v.intValuation r = v.intValuation s := by
      have h := congrArg (· * v.intValuation s) hval_eq.symm
      simpa [div_mul_cancel₀ _ hvs0] using h
    rw [hreq, hvs]
  have hr_mem : r ∈ v.asIdeal ^ k := (v.intValuation_le_pow_iff_mem r k).mp hvr_le
  have hαr_mem : α * r ∈ Ideal.span ({s} : Set (𝓞 K)) := by
    rw [hI_eq, mul_comm]
    exact Ideal.mul_mem_mul hαI hr_mem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hαr_mem
  have hα0 : algebraMap (𝓞 K) K α ≠ 0 := by
    intro h0
    have hαz : α = 0 := FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0)
    exact hα_not (hαz ▸ v.asIdeal.zero_mem)
  have hs0' : algebraMap (𝓞 K) K s ≠ 0 := by
    intro h0
    exact hs_ne (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using h0))
  have hb_eq : b = algebraMap (𝓞 K) K y / algebraMap (𝓞 K) K α := by
    rw [← hbs, div_eq_div_iff hs0' hα0]
    have hmap := congrArg (algebraMap (𝓞 K) K) hy
    simp only [map_mul] at hmap
    linear_combination hmap
  have hcop : Ideal.span ({α} : Set (𝓞 K)) ⊔ v.asIdeal ^ e = ⊤ := by
    refine Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_))
    by_contra hne
    have hle : Ideal.span ({α} : Set (𝓞 K)) ⊔ v.asIdeal = v.asIdeal :=
      (v.isMaximal.eq_of_le hne le_sup_right).symm
    exact hα_not (hle ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  obtain ⟨c, hc, d, hd, hcd⟩ :=
    Submodule.mem_sup.mp (hcop ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hc
  have hty : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
      (u : v.adicCompletion K)) ≤ WithZero.exp (-(e : ℤ)) := by
    have hdiff : algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
        algebraMap K (v.adicCompletion K) b =
        algebraMap (𝓞 K) (v.adicCompletion K) y *
          algebraMap (𝓞 K) (v.adicCompletion K) (α * t - 1) /
          algebraMap (𝓞 K) (v.adicCompletion K) α := by
      rw [hb_eq, map_div₀]
      have hcomp (z : 𝓞 K) : algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K z) =
          algebraMap (𝓞 K) (v.adicCompletion K) z :=
        (IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) z).symm
      rw [hcomp, hcomp]
      have hαc0 : algebraMap (𝓞 K) (v.adicCompletion K) α ≠ 0 :=
        algebraMap_adicCompletion_ne_zero_of_notMem hα_not
      rw [map_mul, map_sub, map_mul, map_one]
      field_simp [hαc0]
    have hv_ab : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
        algebraMap K (v.adicCompletion K) b) ≤ WithZero.exp (-(e : ℤ)) := by
      rw [hdiff, map_div₀, map_mul, valued_algebraMap_ringOfIntegers,
        valued_algebraMap_ringOfIntegers, valued_algebraMap_ringOfIntegers]
      have hα1 : v.intValuation α = 1 :=
        le_antisymm (v.intValuation_le_one α) (not_lt.mp ((v.intValuation_lt_one_iff_mem α).not.mpr
          hα_not))
      have hαt_mem : α * t - 1 ∈ v.asIdeal ^ e := by
        have heq : α * t - 1 = -d := by linear_combination hcd
        rw [heq]; exact (v.asIdeal ^ e).neg_mem hd
      have hαt_le : v.intValuation (α * t - 1) ≤ WithZero.exp (-(e : ℤ)) :=
        (v.intValuation_le_pow_iff_mem _ e).mpr hαt_mem
      rw [hα1, div_one]
      calc v.intValuation y * v.intValuation (α * t - 1)
          ≤ 1 * WithZero.exp (-(e : ℤ)) := mul_le_mul' (v.intValuation_le_one y) hαt_le
        _ = WithZero.exp (-(e : ℤ)) := one_mul _
    have htri : algebraMap (𝓞 K) (v.adicCompletion K) (t * y) - (u : v.adicCompletion K) =
        (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
          algebraMap K (v.adicCompletion K) b) +
        (algebraMap K (v.adicCompletion K) b - (u : v.adicCompletion K)) := by ring
    rw [htri]
    exact (Valuation.map_add Valued.v _ _).trans (max_le hv_ab hb_lt.le)
  refine ⟨t * y, ?_, hty⟩
  intro hmem
  have hlt1 : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y)) < 1 := by
    rw [valued_algebraMap_ringOfIntegers]
    exact (v.intValuation_lt_one_iff_mem _).mpr hmem
  have hlt_u : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y)) <
      Valued.v (u : v.adicCompletion K) := hu1.symm ▸ hlt1
  have hval_eq : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) (t * y) -
      (u : v.adicCompletion K)) = 1 := by
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val Valued.v
      (by rw [Valuation.map_neg]; exact hlt_u.ne), Valuation.map_neg, max_eq_right hlt_u.le, hu1]
  rw [hval_eq] at hty
  exact not_lt_of_ge hty hexp_lt

/-! ### 2. Finite-conductor ring and lattice weights -/

/-- The finite-conductor weight on `𝓞 K`: `∏_{v ∣ 𝔣} χ_v(a)⁻¹` if `a` is outside every prime
dividing `χ.finiteConductor`, and `0` otherwise. When `χ.finiteConductor = ⊤`, this is
identically `1`. -/
def finiteCondWeightRing (χ : HeckeCharacter K) (a : 𝓞 K) : ℂ :=
  if h : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal then
    ((∏ v ∈ (finiteConductorModulus χ).support.attach,
      χ.finiteComponent v.val (Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) a)
        (algebraMap_adicCompletion_ne_zero_of_notMem (h v.val v.property))))⁻¹ : ℂˣ)
  else 0

theorem norm_finiteCondWeightRing_le_one {χ : HeckeCharacter K} (hχ : χ.shift = 0) (a : 𝓞 K) :
    ‖finiteCondWeightRing χ a‖ ≤ 1 := by
  unfold finiteCondWeightRing
  split_ifs with h
  · rw [Units.val_inv_eq_inv_val, norm_inv, Units.coe_prod, norm_prod]
    have h1 : ∀ v ∈ (finiteConductorModulus χ).support.attach,
        ‖(χ.finiteComponent v.val (Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) a)
          (algebraMap_adicCompletion_ne_zero_of_notMem (h v.val v.property))) : ℂ)‖ = 1 :=
              fun v _ ↦ by
      rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hχ,
        Real.rpow_zero]
    rw [Finset.prod_eq_one h1, inv_one]
  · simp

theorem finiteCondWeightRing_eq_of_sub_mem (χ : HeckeCharacter K) {a b : 𝓞 K}
    (hab : a - b ∈ χ.finiteConductor) :
    finiteCondWeightRing χ a = finiteCondWeightRing χ b := by
  have hmem_iff (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ (finiteConductorModulus χ).support) :
      a ∉ v.asIdeal ↔ b ∉ v.asIdeal := by
    have hdvd : v.asIdeal ∣ χ.finiteConductor :=
      (mem_support_finiteConductorModulus_iff χ v).mp hv
    have hsub : a - b ∈ v.asIdeal := Ideal.le_of_dvd hdvd hab
    constructor
    · intro ha hb
      have heq : a = (a - b) + b := by ring
      exact ha (heq ▸ v.asIdeal.add_mem hsub hb)
    · intro hb ha
      have heq : b = a - (a - b) := by ring
      exact hb (heq ▸ v.asIdeal.sub_mem ha hsub)
  have hall_iff : (∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal) ↔
      (∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal) :=
    ⟨fun h v hv ↦ (hmem_iff v hv).mp (h v hv), fun h v hv ↦ (hmem_iff v hv).mpr (h v hv)⟩
  unfold finiteCondWeightRing
  by_cases ha : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
  · have hb : ∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal := hall_iff.mp ha
    rw [dite_eq_left ha, dite_eq_left hb]
    congr 2
    refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
    set ua := Units.mk0 (algebraMap (𝓞 K) (v.adicCompletion K) a)
      (algebraMap_adicCompletion_ne_zero_of_notMem (ha v hv))
    set ub := Units.mk0 (algebraMap (𝓞 K) (v.adicCompletion K) b)
      (algebraMap_adicCompletion_ne_zero_of_notMem (hb v hv))
    have hquot :
        ua * ub⁻¹ ∈ TauCeti.unitFiltration (v.adicCompletion K) (χ.conductorExponent v) := by
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      have hva : Valued.v (ua : v.adicCompletion K) = 1 := by
        change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) a) = 1
        rw [valued_algebraMap_ringOfIntegers]
        exact le_antisymm (v.intValuation_le_one a)
          (not_lt.mp ((v.intValuation_lt_one_iff_mem a).not.mpr (ha v hv)))
      have hvb : Valued.v (ub : v.adicCompletion K) = 1 := by
        change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) b) = 1
        rw [valued_algebraMap_ringOfIntegers]
        exact le_antisymm (v.intValuation_le_one b)
          (not_lt.mp ((v.intValuation_lt_one_iff_mem b).not.mpr (hb v hv)))
      refine ⟨by simp [hva, hvb], ?_⟩
      have hsub_val : ((ua * ub⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 =
          algebraMap (𝓞 K) (v.adicCompletion K) (a - b) /
            algebraMap (𝓞 K) (v.adicCompletion K) b := by
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, ua, ub, Units.val_mk0, map_sub]
        have hb0 : algebraMap (𝓞 K) (v.adicCompletion K) b ≠ 0 :=
          algebraMap_adicCompletion_ne_zero_of_notMem (hb v hv)
        field_simp [hb0]
      rw [hsub_val, map_div₀, valued_algebraMap_ringOfIntegers,
        show Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) b) = 1 from hvb, div_one]
      have hpow : v.asIdeal ^ χ.conductorExponent v ∣ χ.finiteConductor :=
        (HeckeCharacter.pow_dvd_finiteConductor_iff χ v _).mpr le_rfl
      exact (v.intValuation_le_pow_iff_mem (a - b) (χ.conductorExponent v)).mpr
        (Ideal.le_of_dvd hpow hab)
    have h1 := χ.finiteComponent_eq_one_of_mem_unitFiltration hquot
    rw [map_mul, map_inv] at h1
    exact eq_of_mul_inv_eq_one h1
  · have hb : ¬ ∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal :=
      fun h ↦ ha (hall_iff.mpr h)
    rw [dite_eq_right ha, dite_eq_right hb]

theorem finiteCondWeightRing_mul_of_coprime (χ : HeckeCharacter K) {a b : 𝓞 K}
    (ha : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal)
    (hb : ∀ v ∈ (finiteConductorModulus χ).support, b ∉ v.asIdeal) :
    finiteCondWeightRing χ (a * b) = finiteCondWeightRing χ a * finiteCondWeightRing χ b := by
  have hab : ∀ v ∈ (finiteConductorModulus χ).support, a * b ∉ v.asIdeal := fun v hv hmem ↦
    (v.isPrime.mem_or_mem hmem).elim (ha v hv) (hb v hv)
  unfold finiteCondWeightRing
  rw [dite_eq_left hab, dite_eq_left ha, dite_eq_left hb, ← Units.val_mul, ← mul_inv,
    ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
  rw [← map_mul]
  congr 1
  apply Units.ext
  simp [map_mul]

theorem finiteCondWeightRing_apply_of_ne_zero (χ : HeckeCharacter K) {a : 𝓞 K} (ha0 : a ≠ 0)
    (hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal) :
    finiteCondWeightRing χ a =
      ((∏ v ∈ (finiteConductorModulus χ).support,
        χ.finiteComponent v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom
          (Units.mk0 (a : K) (by exact_mod_cast ha0))))⁻¹ : ℂˣ) := by
  unfold finiteCondWeightRing
  rw [dite_eq_left hcop]
  congr 2
  rw [← Finset.prod_attach (finiteConductorModulus χ).support]
  refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
  congr 1
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) a).symm

theorem finiteCondWeightRing_apply_of_not_coprime (χ : HeckeCharacter K) {a : 𝓞 K}
    (hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal) :
    finiteCondWeightRing χ a = 0 := by
  unfold finiteCondWeightRing
  exact dite_eq_right hnot

theorem finiteCondWeightRing_eq_one_of_finiteConductor_eq_top {χ : HeckeCharacter K}
    (h𝔣 : χ.finiteConductor = ⊤) (a : 𝓞 K) :
    finiteCondWeightRing χ a = 1 := by
  have hsupp : (finiteConductorModulus χ).support = ∅ := by
    ext v
    simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty, iff_false]
    exact fun hdvd ↦ v.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
  have hall : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal := by simp [hsupp]
  unfold finiteCondWeightRing
  rw [dite_eq_left hall]
  have hprod : (∏ v ∈ (finiteConductorModulus χ).support.attach,
      χ.finiteComponent v.val (Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) a)
        (algebraMap_adicCompletion_ne_zero_of_notMem (hall v.val v.property)))) = 1 :=
    Finset.prod_eq_one fun ⟨v, hv⟩ _ ↦ by simp [hsupp] at hv
  rw [hprod, inv_one, Units.val_one]

private theorem exists_preimage_idealLattice (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    ∃ a : 𝓞 K, a ∈ (J : Ideal (𝓞 K)) ∧ mixedEmbedding K (a : K) = (x : mixedSpace K) := by
  obtain ⟨y, hy, hxy⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp x.property
  have hy' : y ∈ (FractionalIdeal.coeIdeal (J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa using hy
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hy'
  exact ⟨a, ha, hxy⟩

/-- The unique element of `J` mapping to `x ∈ idealLattice K (FractionalIdeal.mk0 K J)` under
`mixedEmbedding K`. -/
def idealLatticePreimage (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) : 𝓞 K :=
  Classical.choose (exists_preimage_idealLattice J x)

theorem idealLatticePreimage_spec (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    idealLatticePreimage J x ∈ (J : Ideal (𝓞 K)) ∧
      mixedEmbedding K (idealLatticePreimage J x : K) = (x : mixedSpace K) :=
  Classical.choose_spec (exists_preimage_idealLattice J x)

theorem idealLatticePreimage_eq_of_eq (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) {a : 𝓞 K}
    (ha : mixedEmbedding K (a : K) = (x : mixedSpace K)) :
    idealLatticePreimage J x = a := by
  apply RingOfIntegers.ext
  exact mixedEmbedding_injective K ((idealLatticePreimage_spec J x).2.trans ha.symm)

@[simp]
theorem idealLatticePreimage_zero (J : (Ideal (𝓞 K))⁰) :
    idealLatticePreimage J 0 = 0 :=
  idealLatticePreimage_eq_of_eq J 0 (by simp)

/-- The finite-conductor lattice weight on `idealLattice K (FractionalIdeal.mk0 K J)`. -/
def finiteCondLatticeWeight (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) : ℂ :=
  finiteCondWeightRing χ (idealLatticePreimage J x)

theorem finiteCondLatticeWeight_eq (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) {a : 𝓞 K}
    (ha : mixedEmbedding K (a : K) = (x : mixedSpace K)) :
    finiteCondLatticeWeight χ J x = finiteCondWeightRing χ a := by
  rw [finiteCondLatticeWeight, idealLatticePreimage_eq_of_eq J x ha]

theorem norm_finiteCondLatticeWeight_le_one {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (J : (Ideal (𝓞 K))⁰) (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    ‖finiteCondLatticeWeight χ J x‖ ≤ 1 :=
  norm_finiteCondWeightRing_le_one hχ _

theorem idealLattice_mul_le (J 𝔞 : (Ideal (𝓞 K))⁰) :
    idealLattice K (FractionalIdeal.mk0 K (J * 𝔞)) ≤
      idealLattice K (FractionalIdeal.mk0 K J) := by
  intro y hy
  rw [mem_idealLattice] at hy ⊢
  obtain ⟨z, hz, rfl⟩ := hy
  refine ⟨z, ?_, rfl⟩
  have h1 : ((FractionalIdeal.mk0 K (J * 𝔞) : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.coeIdeal ((J : Ideal (𝓞 K)) * (𝔞 : Ideal (𝓞 K))) := rfl
  have h2 : ((FractionalIdeal.mk0 K J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) = FractionalIdeal.coeIdeal (J : Ideal (𝓞 K)) := rfl
  rw [h1] at hz
  rw [h2]
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hz
  exact (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨a, Ideal.mul_le_left ha, rfl⟩

theorem finiteCondLatticeWeight_add_mem (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (x : idealLattice K (FractionalIdeal.mk0 K J))
    (y : idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
      mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))) :
    finiteCondLatticeWeight χ J (x + ⟨y.val, idealLattice_mul_le J _ y.property⟩) =
      finiteCondLatticeWeight χ J x := by
  have hx := idealLatticePreimage_spec J x
  have hy := idealLatticePreimage_spec _ y
  set ax : 𝓞 K := idealLatticePreimage J x
  set ay : 𝓞 K := idealLatticePreimage _ y
  have hsum : mixedEmbedding K (((ax + ay : 𝓞 K) : K)) =
      ((x + ⟨y.val, idealLattice_mul_le J _ y.property⟩ :
        idealLattice K (FractionalIdeal.mk0 K J)) : mixedSpace K) := by
    change mixedEmbedding K ((ax : K) + (ay : K)) = (x : mixedSpace K) + (y : mixedSpace K)
    rw [map_add, hx.2, hy.2]
  rw [finiteCondLatticeWeight_eq χ J _ hsum, finiteCondLatticeWeight]
  refine finiteCondWeightRing_eq_of_sub_mem χ ?_
  have hsub : ax + ay - ax = ay := by ring
  rw [hsub]
  exact Ideal.mul_le_right hy.1

omit [NumberField K] in
private theorem unit_smul_mixedEmbedding (u : (𝓞 K)ˣ) (y : K) :
    u • mixedEmbedding K y = mixedEmbedding K (((u : 𝓞 K) : K) * y) := by
  rw [mixedEmbedding.unitSMul_smul, ← map_mul]

/-- Unit compatibility of `finiteCondLatticeWeight` with `archChar` when `χ.shift = 0` and
`heckeAvgImShift χ = 0`. -/
theorem finiteCondLatticeWeight_unit_compat {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (J : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ)
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    finiteCondLatticeWeight χ J ((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) x) *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (u • (x : mixedSpace K)) =
      finiteCondLatticeWeight χ J x *
        archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ) (x : mixedSpace K) := by
  have hx := idealLatticePreimage_spec J x
  set a : 𝓞 K := idealLatticePreimage J x with ha_def
  have hux_emb : mixedEmbedding K (((u : 𝓞 K) * a : 𝓞 K) : K) =
      (((u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)) x :
        idealLattice K (FractionalIdeal.mk0 K J)) : mixedSpace K) := by
    rw [Units.unitSMulIdealLatticeEquiv_apply, ← hx.2, unit_smul_mixedEmbedding]
    simp
  rw [finiteCondLatticeWeight_eq χ J _ hux_emb, finiteCondLatticeWeight, ← ha_def]
  have hu_cop : ∀ v ∈ (finiteConductorModulus χ).support, (u : 𝓞 K) ∉ v.asIdeal := fun v _ hm ↦
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm u.isUnit)
  have huK : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
  set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK
  have hprin_u : toPrincipalIdeal (𝓞 K) K uK = 1 := by
    rw [toPrincipalIdeal_eq_iff, Units.val_one]
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
    rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
      FractionalIdeal.coeIdeal_top]
  have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
    rw [hprin_u]; exact Subgroup.one_mem _
  have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
  have h1 : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
    have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : idealsPrimeTo (finiteConductorModulus χ)) =
        1 := Subtype.ext hprin_u
    rw [heq, map_one, Units.val_one]
  have hu_prod : finiteCondWeightRing χ (u : 𝓞 K) *
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (uK : K)) = 1 := by
    rw [finiteCondWeightRing_apply_of_ne_zero χ u.ne_zero hu_cop,
      ← prod_infiniteComponent_inv_eq_archChar hχ havg uK, ← Units.val_mul, ← hu_id, h1]
  by_cases ha0 : a = 0
  · have hux0 : (u : 𝓞 K) * a = 0 := by rw [ha0, mul_zero]
    have hx0 : (x : mixedSpace K) = 0 := by simpa [ha0] using hx.2.symm
    rw [hux0, ha0, hx0, smul_zero]
  · by_cases hcop : ∀ v ∈ (finiteConductorModulus χ).support, a ∉ v.asIdeal
    · have harch_mul : archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (u • (x : mixedSpace K)) =
          archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (mixedEmbedding K (uK : K)) *
          archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
            (x : mixedSpace K) := by
        have hxa : (x : mixedSpace K) = mixedEmbedding K (a : K) := hx.2.symm
        have haK : (a : K) ≠ 0 := by exact_mod_cast ha0
        set aK : Kˣ := Units.mk0 (a : K) haK
        have huxa : u • (x : mixedSpace K) = mixedEmbedding K ((uK * aK : Kˣ) : K) := by
          rw [hxa, unit_smul_mixedEmbedding]
          rfl
        have hxaK : (x : mixedSpace K) = mixedEmbedding K (aK : K) := hxa
        rw [huxa, hxaK, ← prod_infiniteComponent_inv_eq_archChar hχ havg (uK * aK),
          ← prod_infiniteComponent_inv_eq_archChar hχ havg uK,
          ← prod_infiniteComponent_inv_eq_archChar hχ havg aK,
          ← Units.val_mul, ← mul_inv, ← Finset.prod_mul_distrib]
        congr 2
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [← map_mul, ← map_mul]
      rw [finiteCondWeightRing_mul_of_coprime χ hu_cop hcop, harch_mul]
      calc finiteCondWeightRing χ (u : 𝓞 K) * finiteCondWeightRing χ a *
            (archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (mixedEmbedding K (uK : K)) *
              archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (x : mixedSpace K))
          = (finiteCondWeightRing χ (u : 𝓞 K) *
              archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (mixedEmbedding K (uK : K))) *
            (finiteCondWeightRing χ a *
              archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
                (x : mixedSpace K)) := by ring
        _ = finiteCondWeightRing χ a *
            archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
              (x : mixedSpace K) := by rw [hu_prod, one_mul]
    · have hnot : ¬ ∀ v ∈ (finiteConductorModulus χ).support, (u : 𝓞 K) * a ∉ v.asIdeal := by
        intro h
        exact hcop fun v hv ha_mem ↦ h v hv (v.asIdeal.mul_mem_left (u : 𝓞 K) ha_mem)
      unfold finiteCondWeightRing
      rw [dite_eq_right hnot, dite_eq_right hcop, zero_mul, zero_mul]

/-! ### 3. Quotient identification and vanishing of the character sum -/

private def latticeQuotientMap (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰) :
    idealLattice K (FractionalIdeal.mk0 K J) →+ 𝓞 K ⧸ χ.finiteConductor where
  toFun x := Ideal.Quotient.mk χ.finiteConductor (idealLatticePreimage J x)
  map_zero' := by
    have h0 : idealLatticePreimage J 0 = 0 := idealLatticePreimage_eq_of_eq J 0 (by simp)
    rw [h0, map_zero]
  map_add' x y := by
    have hx := idealLatticePreimage_spec J x
    have hy := idealLatticePreimage_spec J y
    have hxy : idealLatticePreimage J (x + y) =
        idealLatticePreimage J x + idealLatticePreimage J y :=
      idealLatticePreimage_eq_of_eq J (x + y) (by simp [map_add, hx.2, hy.2])
    rw [hxy, map_add]

private theorem latticeQuotientMap_ker (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    (latticeQuotientMap χ J).ker =
      ((idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype).toAddSubgroup := by
  have hJ_sup : (J : Ideal (𝓞 K)) ⊔ χ.finiteConductor = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp hJ).2
  have hJ_inf : (J : Ideal (𝓞 K)) ⊓ χ.finiteConductor =
      (J : Ideal (𝓞 K)) * χ.finiteConductor :=
    (Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr hJ_sup)).symm
  ext x
  simp only [AddMonoidHom.mem_ker, latticeQuotientMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_toAddSubgroup, Submodule.mem_comap,
    Submodule.coe_subtype]
  have hx := idealLatticePreimage_spec J x
  constructor
  · intro hmem
    have hmul : idealLatticePreimage J x ∈ (J : Ideal (𝓞 K)) * χ.finiteConductor := by
      rw [← hJ_inf]; exact ⟨hx.1, hmem⟩
    rw [mem_idealLattice]
    refine ⟨(idealLatticePreimage J x : K), ?_, hx.2⟩
    have hcoe : (algebraMap (𝓞 K) K (idealLatticePreimage J x) : K) ∈
        (FractionalIdeal.coeIdeal ((J : Ideal (𝓞 K)) * χ.finiteConductor) :
          FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨idealLatticePreimage J x, hmul, rfl⟩
    exact hcoe
  · intro hxL
    rw [mem_idealLattice] at hxL
    obtain ⟨z, hz, hzx⟩ := hxL
    have hz' : z ∈ (FractionalIdeal.coeIdeal ((J : Ideal (𝓞 K)) * χ.finiteConductor) :
        FractionalIdeal (𝓞 K)⁰ K) := hz
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mp hz'
    have heq : idealLatticePreimage J x = a := idealLatticePreimage_eq_of_eq J x hzx
    rw [heq]
    exact Ideal.mul_le_right ha

private theorem latticeQuotientMap_surjective (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    Function.Surjective (latticeQuotientMap χ J) := by
  have hJ_sup : (J : Ideal (𝓞 K)) ⊔ χ.finiteConductor = ⊤ :=
    (Modulus.isCoprimeTo_iff_sup_eq_top.mp hJ).2
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr : r ∈ (J : Ideal (𝓞 K)) ⊔ χ.finiteConductor := by rw [hJ_sup]; exact Submodule.mem_top
  obtain ⟨j, hj, f, hf, hjf⟩ := Submodule.mem_sup.mp hr
  have hjM : mixedEmbedding K (j : K) ∈ idealLattice K (FractionalIdeal.mk0 K J) := by
    rw [mem_idealLattice]
    refine ⟨(j : K), ?_, rfl⟩
    exact (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨j, hj, rfl⟩
  refine ⟨⟨mixedEmbedding K (j : K), hjM⟩, ?_⟩
  change Ideal.Quotient.mk χ.finiteConductor
      (idealLatticePreimage J ⟨mixedEmbedding K (j : K), hjM⟩) =
    Ideal.Quotient.mk χ.finiteConductor r
  rw [idealLatticePreimage_eq_of_eq J _ rfl, Ideal.Quotient.eq]
  have hsub : j - r = -f := by linear_combination hjf
  rw [hsub]; exact χ.finiteConductor.neg_mem hf

private def latticeQuotientLift (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype) →+
      (𝓞 K ⧸ χ.finiteConductor) :=
  (Submodule.liftQ
    ((idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
      mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
      (idealLattice K (FractionalIdeal.mk0 K J)).subtype)
    (latticeQuotientMap χ J).toIntLinearMap
    (fun x hx ↦ by
      change x ∈ (latticeQuotientMap χ J).ker
      rw [latticeQuotientMap_ker χ J hJ]
      exact hx)).toAddMonoidHom

private theorem latticeQuotientLift_bijective (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    Function.Bijective (latticeQuotientLift χ J hJ) := by
  constructor
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [Submodule.Quotient.eq]
    change x₁ - x₂ ∈ (((idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
      mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
      (idealLattice K (FractionalIdeal.mk0 K J)).subtype).toAddSubgroup)
    rw [← latticeQuotientMap_ker χ J hJ, AddMonoidHom.mem_ker, map_sub]
    have hψ : latticeQuotientMap χ J x₁ = latticeQuotientMap χ J x₂ := hq
    rw [hψ, sub_self]
  · intro q
    obtain ⟨x, rfl⟩ := latticeQuotientMap_surjective χ J hJ q
    exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- The finite index quotient `M ⧸ L` for `M = idealLattice K J` and `L = idealLattice K (J * 𝔣)`
is equivalent as an additive group to `𝓞 K ⧸ 𝔣` whenever `J` is coprime to `𝔣`. -/
def latticeQuotientEquivQuotient (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K))) :
    (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype) ≃+
      (𝓞 K ⧸ χ.finiteConductor) :=
  AddEquiv.ofBijective (latticeQuotientLift χ J hJ) (latticeQuotientLift_bijective χ J hJ)

theorem latticeQuotientEquivQuotient_mk (χ : HeckeCharacter K) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    (x : idealLattice K (FractionalIdeal.mk0 K J)) :
    latticeQuotientEquivQuotient χ J hJ (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk χ.finiteConductor (idealLatticePreimage J x) := by
  rw [latticeQuotientEquivQuotient, AddEquiv.ofBijective_apply]
  rfl

/-- When `χ.finiteConductor ≠ ⊤` and `J` is coprime to `χ.finiteConductor`, the sum of
`finiteCondLatticeWeight χ J` over the finite quotient `M ⧸ L` vanishes by character
orthogonality on `(𝓞 K ⧸ χ.finiteConductor)ˣ`. -/
theorem sum_finiteCondLatticeWeight_eq_zero_of_finiteConductor_ne_top (χ : HeckeCharacter K)
    (h𝔣 : χ.finiteConductor ≠ ⊤) (J : (Ideal (𝓞 K))⁰)
    (hJ : (finiteConductorModulus χ).IsCoprimeTo (J : Ideal (𝓞 K)))
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)] :
    (∑ q : idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype,
      finiteCondLatticeWeight χ J q.out) = 0 := by
  set 𝔣 := χ.finiteConductor
  have hfin_quot : Finite (𝓞 K ⧸ 𝔣) :=
    Ring.HasFiniteQuotients.finiteQuotient χ.finiteConductor_ne_bot
  let _ : Fintype (𝓞 K ⧸ 𝔣) := Fintype.ofFinite _
  let e := latticeQuotientEquivQuotient χ J hJ
  have hdesc : ∀ r₁ r₂ : 𝓞 K, Ideal.Quotient.mk 𝔣 r₁ = Ideal.Quotient.mk 𝔣 r₂ →
      finiteCondWeightRing χ r₁ = finiteCondWeightRing χ r₂ := fun r₁ r₂ h ↦
    finiteCondWeightRing_eq_of_sub_mem χ (Ideal.Quotient.eq.mp h)
  let F : 𝓞 K ⧸ 𝔣 → ℂ := Quotient.lift (finiteCondWeightRing χ) (fun _ _ h ↦
    hdesc _ _ (Quotient.sound h))
  have hF_mk (r : 𝓞 K) : F (Ideal.Quotient.mk 𝔣 r) = finiteCondWeightRing χ r := rfl
  have hsum_eq :
      (∑ q : idealLattice K (FractionalIdeal.mk0 K J) ⧸
        (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
          mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
          (idealLattice K (FractionalIdeal.mk0 K J)).subtype,
        finiteCondLatticeWeight χ J q.out) = ∑ y : 𝓞 K ⧸ 𝔣, F y := by
    refine Fintype.sum_equiv e.toEquiv _ _ fun q ↦ ?_
    have he_eq : e.toEquiv q = Ideal.Quotient.mk 𝔣 (idealLatticePreimage J q.out) := by
      change e q = _
      have hq : Submodule.Quotient.mk q.out = q := Quotient.out_eq q
      conv_lhs => rw [← hq]
      exact latticeQuotientEquivQuotient_mk χ J hJ q.out
    rw [he_eq, hF_mk, finiteCondLatticeWeight]
  rw [hsum_eq]
  have hisUnit_iff (r : 𝓞 K) :
      IsUnit (Ideal.Quotient.mk 𝔣 r) ↔ ∀ v ∈ (finiteConductorModulus χ).support, r ∉ v.asIdeal := by
    constructor
    · intro hu v hv hr
      obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp hu
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
      have h1 : Ideal.Quotient.mk 𝔣 (r * s' - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hs, sub_self]
      have hmem : r * s' - 1 ∈ v.asIdeal :=
        Ideal.le_of_dvd ((mem_support_finiteConductorModulus_iff χ v).mp hv)
          (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      have h1v : (1 : 𝓞 K) ∈ v.asIdeal := by
        have h1eq : (1 : 𝓞 K) = r * s' - (r * s' - 1) := by ring
        rw [h1eq]
        exact v.asIdeal.sub_mem (v.asIdeal.mul_mem_right s' hr) hmem
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
    · intro hcop
      have hsup : Ideal.span ({r} : Set (𝓞 K)) ⊔ 𝔣 = ⊤ := by
        by_contra hne
        obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
        have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦
          χ.finiteConductor_ne_bot (le_bot_iff.mp (le_sup_right.trans (hb ▸ hle)))
        let v : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
        have hv_sup : v ∈ (finiteConductorModulus χ).support :=
          (mem_support_finiteConductorModulus_iff χ v).mpr
            (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))
        exact hcop v hv_sup ((le_sup_left.trans hle) (Ideal.subset_span rfl))
      obtain ⟨a, ha, f, hf, haf⟩ :=
        Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk 𝔣 s, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔣), Ideal.Quotient.eq]
      have hsub : r * s - 1 = -f := by linear_combination haf
      rw [hsub]; exact 𝔣.neg_mem hf
  have hF_zero_of_not_unit {y : 𝓞 K ⧸ 𝔣} (hy : ¬ IsUnit y) : F y = 0 := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hF_mk]
    unfold finiteCondWeightRing
    exact dite_eq_right (fun h ↦ hy ((hisUnit_iff r).mpr h))
  have hF_ne_zero_of_unit (u : (𝓞 K ⧸ 𝔣)ˣ) : F (u : 𝓞 K ⧸ 𝔣) ≠ 0 := by
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (u : 𝓞 K ⧸ 𝔣)
    rw [← hr, hF_mk]
    have hcop := (hisUnit_iff r).mp (hr.symm ▸ u.isUnit)
    unfold finiteCondWeightRing
    rw [dite_eq_left hcop]
    exact Units.ne_zero _
  let η : (𝓞 K ⧸ 𝔣)ˣ →* ℂˣ :=
    { toFun := fun u ↦ Units.mk0 (F (u : 𝓞 K ⧸ 𝔣)) (hF_ne_zero_of_unit u)
      map_one' := by
        apply Units.ext
        change F (Ideal.Quotient.mk 𝔣 1) = 1
        rw [hF_mk]
        have h1cop : ∀ v ∈ (finiteConductorModulus χ).support, (1 : 𝓞 K) ∉ v.asIdeal :=
          fun v _ h1 ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        unfold finiteCondWeightRing
        rw [dite_eq_left h1cop]
        have heq : (∏ v ∈ (finiteConductorModulus χ).support.attach,
            χ.finiteComponent v.val (Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) 1)
              (algebraMap_adicCompletion_ne_zero_of_notMem (h1cop v.val v.property)))) = 1 :=
          Finset.prod_eq_one fun v _ ↦ by
            have hu1 : Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) 1)
                (algebraMap_adicCompletion_ne_zero_of_notMem (h1cop v.val v.property)) = 1 := by
              apply Units.ext; simp
            rw [hu1, map_one]
        rw [heq, inv_one, Units.val_one]
      map_mul' := fun u₁ u₂ ↦ by
        apply Units.ext
        obtain ⟨r₁, hr₁⟩ := Ideal.Quotient.mk_surjective (u₁ : 𝓞 K ⧸ 𝔣)
        obtain ⟨r₂, hr₂⟩ := Ideal.Quotient.mk_surjective (u₂ : 𝓞 K ⧸ 𝔣)
        change F ((u₁ : 𝓞 K ⧸ 𝔣) * (u₂ : 𝓞 K ⧸ 𝔣)) = F (u₁ : 𝓞 K ⧸ 𝔣) * F (u₂ : 𝓞 K ⧸ 𝔣)
        rw [← hr₁, ← hr₂, ← map_mul, hF_mk, hF_mk, hF_mk]
        exact finiteCondWeightRing_mul_of_coprime χ ((hisUnit_iff r₁).mp (hr₁.symm ▸ u₁.isUnit))
          ((hisUnit_iff r₂).mp (hr₂.symm ▸ u₂.isUnit)) }
  have hsum_units : (∑ y : 𝓞 K ⧸ 𝔣, F y) = ∑ u : (𝓞 K ⧸ 𝔣)ˣ, (η u : ℂ) := by
    have h1 : (∑ y : 𝓞 K ⧸ 𝔣, F y) = ∑ y ∈ Finset.univ.filter IsUnit, F y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : IsUnit y
      · rw [ite_eq_left hy]
      · rw [ite_eq_right hy, hF_zero_of_not_unit hy]
    rw [h1]
    refine (Finset.sum_nbij (fun u : (𝓞 K ⧸ 𝔣)ˣ ↦ (u : 𝓞 K ⧸ 𝔣)) ?_ ?_ ?_ ?_).symm
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro y hy
      obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hy).2
      exact ⟨u, Finset.mem_univ _, rfl⟩
    · intro u _; rfl
  rw [hsum_units]
  refine sum_monoidHom_eq_zero_of_ne_one η ?_
  intro hη1
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal 𝔣 h𝔣
  have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))
  let v₀ : HeightOneSpectrum (𝓞 K) := ⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩
  have hv₀_sup : v₀ ∈ (finiteConductorModulus χ).support :=
    (mem_support_finiteConductorModulus_iff χ v₀).mpr (Ideal.dvd_iff_le.mpr hle)
  have he_pos : 0 < χ.conductorExponent v₀ :=
    Nat.pos_of_ne_zero ((HeckeCharacter.dvd_finiteConductor_iff χ v₀).mp (Ideal.dvd_iff_le.mpr hle))
  have hnot_triv : ¬ ∀ u ∈ TauCeti.unitFiltration (v₀.adicCompletion K) 0,
      χ.finiteComponent v₀ u = 1 := by
    intro hall
    have h0 := (HeckeCharacter.conductorExponent_eq_zero_iff χ v₀).mpr hall
    omega
  push Not at hnot_triv
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hnot_triv
  obtain ⟨a₀, ha₀_not, ha₀_approx⟩ :=
    exists_ringOfIntegers_sub_le_of_mem_unitFiltration_zero v₀ hu₀_mem he_pos
  set 𝔣' : Ideal (𝓞 K) := ∏ v ∈ (finiteConductorModulus χ).support.erase v₀,
    v.asIdeal ^ χ.conductorExponent v
  have hcop_v₀ : v₀.asIdeal ^ χ.conductorExponent v₀ ⊔ 𝔣' = ⊤ := by
    refine Ideal.isCoprime_iff_sup_eq.mp (IsCoprime.prod_right fun w hw ↦ ?_)
    have hne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
    refine IsCoprime.pow_left (IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_))
    by_contra hlt
    have h1 : v₀.asIdeal ⊔ w.asIdeal = w.asIdeal := (w.isMaximal.eq_of_le hlt le_sup_right).symm
    have h2 : v₀.asIdeal = w.asIdeal :=
      v₀.isMaximal.eq_of_le w.isPrime.ne_top (le_sup_left.trans h1.le)
    exact hne (HeightOneSpectrum.ext h2.symm)
  obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ :=
    Submodule.mem_sup.mp (hcop_v₀ ▸ Submodule.mem_top : (1 : 𝓞 K) ∈ _)
  set x : 𝓞 K := a₀ * c₂ + c₁
  have hx_v₀ : x - a₀ ∈ v₀.asIdeal ^ χ.conductorExponent v₀ := by
    have heq : x - a₀ = (1 - a₀) * c₁ := by linear_combination a₀ * hc₁₂
    rw [heq]; exact (v₀.asIdeal ^ χ.conductorExponent v₀).mul_mem_left _ hc₁
  have hx_other : x - 1 ∈ 𝔣' := by
    have heq : x - 1 = (a₀ - 1) * c₂ := by linear_combination hc₁₂
    rw [heq]; exact 𝔣'.mul_mem_left _ hc₂
  have hx_cop : ∀ v ∈ (finiteConductorModulus χ).support, x ∉ v.asIdeal := by
    intro v hv
    rcases eq_or_ne v v₀ with rfl | hne
    · intro hxv
      have hpow_le : v₀.asIdeal ^ χ.conductorExponent v₀ ≤ v₀.asIdeal :=
        Ideal.pow_le_self (by omega)
      have ha₀v : a₀ ∈ v₀.asIdeal := by
        have : a₀ = x - (x - a₀) := by ring
        rw [this]; exact v₀.asIdeal.sub_mem hxv (hpow_le hx_v₀)
      exact ha₀_not ha₀v
    · intro hxv
      have hmem_erase : v ∈ (finiteConductorModulus χ).support.erase v₀ :=
        Finset.mem_erase.mpr ⟨hne, hv⟩
      have hdvd : v.asIdeal ^ χ.conductorExponent v ∣ 𝔣' := Finset.dvd_prod_of_mem _ hmem_erase
      have hev_pos : 0 < χ.conductorExponent v :=
        Nat.pos_of_ne_zero ((HeckeCharacter.dvd_finiteConductor_iff χ v).mp
          ((mem_support_finiteConductorModulus_iff χ v).mp hv))
      have hx1v : x - 1 ∈ v.asIdeal :=
        (Ideal.pow_le_self (by omega)) (Ideal.le_of_dvd hdvd hx_other)
      have h1v : (1 : 𝓞 K) ∈ v.asIdeal := by
        have : (1 : 𝓞 K) = x - (x - 1) := by ring
        rw [this]; exact v.asIdeal.sub_mem hxv hx1v
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1v isUnit_one)
  obtain ⟨ux, hux⟩ := (hisUnit_iff x).mpr hx_cop
  have hηux : (η ux : ℂ) = 1 := by rw [hη1]; simp
  have hFx : finiteCondWeightRing χ x = 1 := by
    have hη_eq : (η ux : ℂ) = F (ux : 𝓞 K ⧸ 𝔣) := rfl
    rw [hux, hF_mk] at hη_eq
    exact hη_eq.symm.trans hηux
  unfold finiteCondWeightRing at hFx
  rw [dite_eq_left hx_cop] at hFx
  have hprod_eq : (∏ v ∈ (finiteConductorModulus χ).support.attach,
      χ.finiteComponent v.val (Units.mk0 (algebraMap (𝓞 K) (v.val.adicCompletion K) x)
        (algebraMap_adicCompletion_ne_zero_of_notMem (hx_cop v.val v.property)))) =
      χ.finiteComponent v₀ u₀ := by
    rw [Finset.prod_eq_single ⟨v₀, hv₀_sup⟩]
    · set ux0 := Units.mk0 (algebraMap (𝓞 K) (v₀.adicCompletion K) x)
        (algebraMap_adicCompletion_ne_zero_of_notMem (hx_cop v₀ hv₀_sup))
      have hquot : ux0 * u₀⁻¹ ∈
          TauCeti.unitFiltration (v₀.adicCompletion K) (χ.conductorExponent v₀) := by
        rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
        have hu1 : Valued.v (u₀ : v₀.adicCompletion K) = 1 :=
          ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v₀).mp hu₀_mem).1
        have hxv1 : Valued.v (ux0 : v₀.adicCompletion K) = 1 := by
          change Valued.v (algebraMap (𝓞 K) (v₀.adicCompletion K) x) = 1
          rw [valued_algebraMap_ringOfIntegers]
          exact le_antisymm (v₀.intValuation_le_one x)
            (not_lt.mp ((v₀.intValuation_lt_one_iff_mem x).not.mpr (hx_cop v₀ hv₀_sup)))
        refine ⟨by simp [hxv1, hu1], ?_⟩
        have hsub : ((ux0 * u₀⁻¹ : (v₀.adicCompletion K)ˣ) : v₀.adicCompletion K) - 1 =
            ((algebraMap (𝓞 K) (v₀.adicCompletion K) (x - a₀)) +
              (algebraMap (𝓞 K) (v₀.adicCompletion K) a₀ - (u₀ : v₀.adicCompletion K))) /
              (u₀ : v₀.adicCompletion K) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, ux0, Units.val_mk0, map_sub]
          field_simp [u₀.ne_zero]
          ring
        rw [hsub, map_div₀, hu1, div_one]
        have hvxa : Valued.v (algebraMap (𝓞 K) (v₀.adicCompletion K) (x - a₀)) ≤
            WithZero.exp (-(χ.conductorExponent v₀ : ℤ)) := by
          rw [valued_algebraMap_ringOfIntegers]
          exact (v₀.intValuation_le_pow_iff_mem _ _).mpr hx_v₀
        exact (Valuation.map_add Valued.v _ _).trans (max_le hvxa ha₀_approx)
      have h1 := χ.finiteComponent_eq_one_of_mem_unitFiltration hquot
      rw [map_mul, map_inv] at h1
      exact eq_of_mul_inv_eq_one h1
    · intro ⟨v, hv⟩ _ hne
      have hne' : v ≠ v₀ := fun h ↦ hne (Subtype.ext h)
      have hmem_erase : v ∈ (finiteConductorModulus χ).support.erase v₀ :=
        Finset.mem_erase.mpr ⟨hne', hv⟩
      have hdvd : v.asIdeal ^ χ.conductorExponent v ∣ 𝔣' := Finset.dvd_prod_of_mem _ hmem_erase
      refine χ.finiteComponent_eq_one_of_mem_unitFiltration ?_
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨?_, ?_⟩
      · change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) x) = 1
        rw [valued_algebraMap_ringOfIntegers]
        exact le_antisymm (v.intValuation_le_one x)
          (not_lt.mp ((v.intValuation_lt_one_iff_mem x).not.mpr (hx_cop v hv)))
      · change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) x - 1) ≤ _
        rw [← map_one (algebraMap (𝓞 K) (v.adicCompletion K)), ← map_sub,
          valued_algebraMap_ringOfIntegers]
        exact (v.intValuation_le_pow_iff_mem _ _).mpr (Ideal.le_of_dvd hdvd hx_other)
    · intro h; exact absurd (Finset.mem_attach _ _) h
  rw [hprod_eq] at hFx
  exact hu₀_ne (inv_eq_one.mp (Units.ext hFx))

end TauCeti.LFunctions
