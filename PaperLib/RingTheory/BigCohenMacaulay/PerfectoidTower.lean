module

public import PaperLib.RingTheory.BigCohenMacaulay.ResiduePerfection
public import PaperLib.RingTheory.Perfectoid.Untilt
public import PaperLib.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.LocalRing.CoefficientField
public import TauCeti.RingTheory.MvPowerSeries.Expand
public import TauCeti.RingTheory.WittVector.AdicLift

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Evaluation.IdealBounds
import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Perfectoid Tower Construction over Complete Mixed-Characteristic Regular Local Rings

Given a complete regular local ring `(R, 𝔪)` of mixed characteristic `(0, p)` whose residue field
`k = ResidueField R` is perfect (`PerfectRing k p`), this module constructs a `p`-torsion-free
integral perfectoid `R`-algebra `A` in the same universe that is `p`-completely faithfully flat
over `R` (meaning `A ⧸ (p ^ N) A` is faithfully flat over `R ⧸ (p ^ N)` for every `N : ℕ`) and
contains a compatible system of `p`-power roots of a unit multiple of `p` (`w : PreTilt A p` with
`w.untilt ^ p = u * p`).

## Construction

1. **BMS Lemma 3.10 (`DirectSummand.isIntegralPerfectoid_of_frobenius_bijective`)**: any nontrivial
   `p`-torsion-free `p`-adically complete ring `A` admitting `π` with `π ^ p = u * p` (`u ∈ Aˣ`),
   surjective Frobenius mod `p`, and `p ∣ y ^ p → π ∣ y` is integral perfectoid, and `π` is
   associated to `w.untilt` for some `w : PreTilt A p`.
2. **Unified Cohen presentation (`DirectSummand.exists_cohen_presentation`)**: lifting a
   coefficient field of `R ⧸ (p)` via `TauCeti.WittVector.adicLift` and sending variables to a
   regular system of parameters presents `R ≃+* W(k)⟦X₁, …, X_d⟧ ⧸ (p - g)` with
   `constantCoeff g = 0` and `¬ p ∣ g`, uniformly handling both ramified and unramified regular
   local rings without case splitting.
3. **Power-series expansion tower (`DirectSummand.TowerRing`)**: setting
   `A_n := W(k)⟦X⟧ ⧸ (p - expand (p ^ n) g)` with transition maps induced by `expand p`, each `A_n`
   is explicitly free of rank `p ^ (n * d)` over `A_0 ≃+* R` via
   `MvPowerSeries.coeff_sum_monomial_mul_expand`. At stage `1`, the Frobenius congruence
   `MvPowerSeries.natCast_dvd_pow_sub_expand_map` immediately produces `π₁` with `π₁ ^ p = u₁ * p`.
4. **Colimit and `p`-adic completion**
   (`DirectSummand.exists_perfectoidTower_of_perfectResidueField`): the directed colimit
   `A_∞^0 = colim A_n` is faithfully flat over `R`, `p`-torsion-free, and satisfies Frobenius
   surjectivity and UFD-based injectivity; its `p`-adic completion `A_∞` satisfies BMS Lemma 3.10
   and has `A_∞ ⧸ (p ^ N) ≃ₐ A_∞^0 ⧸ (p ^ N)` faithfully flat over `R ⧸ (p ^ N)` for every `N : ℕ`.
-/

public section

universe u

open IsLocalRing Ideal
open scoped TensorProduct

namespace DirectSummand

/-! ### Section 1: Faithful Flatness Base Change and BMS Lemma 3.10 -/

section FaithfulFlatHelpers

/-- If `B` is a faithfully flat `R`-algebra and `I : Ideal R`, then `B ⧸ I B` is faithfully flat
over `R ⧸ I`. -/
lemma faithfullyFlat_quotient_map {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Module.FaithfullyFlat R B] (I : Ideal R) :
    Module.FaithfullyFlat (R ⧸ I) (B ⧸ I.map (algebraMap R B)) :=
  Module.FaithfullyFlat.of_linearEquiv (R ⧸ I) ((R ⧸ I) ⊗[R] B)
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv

end FaithfulFlatHelpers

section BMSLemma310

variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A]

/-- Iterating `(frobeniusEquiv (PreTilt A p) p).symm` `k` times sends the `0`-th coordinate to the
`k`-th coordinate. -/
lemma PreTilt.coeff_zero_iterate_frobeniusEquiv_symm [Fact ¬IsUnit (p : A)] (x : PreTilt A p)
    (k : ℕ) :
    PreTilt.coeff 0 ((frobeniusEquiv (PreTilt A p) p).symm^[k] x) = PreTilt.coeff k x := by
  rw [_root_.PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

/-- **Bhatt–Morrow–Scholze Lemma 3.10** (`p`-torsion-free case): if `A` is nontrivial,
`p`-torsion-free, and `p`-adically complete, and admits `π ∈ A` with `π ^ p = u * p` (`u ∈ Aˣ`),
surjective Frobenius modulo `p`, and `p ∣ y ^ p → π ∣ y`, then `A` is integral perfectoid at `p`
and `π` is associated to `w.untilt` for some `w : PreTilt A p`. -/
theorem isIntegralPerfectoid_of_frobenius_bijective [Nontrivial A]
    [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hp_reg : ∀ x : A, (p : A) * x = 0 → x = 0)
    (π : A) (u : Aˣ) (hπp : π ^ p = (u : A) * (p : A))
    (hFrob_surj : ∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p)
    (hFrob_inj : ∀ y : A, (p : A) ∣ y ^ p → π ∣ y) :
    TauCeti.Perfectoid.IsIntegralPerfectoid p A ∧
      ∃ (_ : Fact ¬IsUnit (p : A)),
        ∃ (w : PreTilt A p) (u' : Aˣ), w.untilt ^ p = (u' : A) * (p : A) := by
  have hnu_p : ¬IsUnit (p : A) :=
    IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : A))
  let hFact : Fact ¬IsUnit (p : A) := ⟨hnu_p⟩
  have hspan_πp : Ideal.span {π} ^ p = Ideal.span {(p : A)} := by
    rw [Ideal.span_singleton_pow, hπp, mul_comm, Ideal.span_singleton_mul_right_unit u.isUnit]
  have hcomp_π : IsAdicComplete (Ideal.span {π}) A :=
    IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {(p : A)}) (J := Ideal.span {π})
      (k := p) (l := 1)
      (by rw [hspan_πp])
      (by rw [pow_one, ← hspan_πp]; exact Ideal.pow_le_self hp.out.ne_zero)
  have hπ_dvd : π ^ p ∣ (p : A) := ⟨(u⁻¹ : Aˣ), by
    rw [hπp, mul_comm (u : A) (p : A), mul_assoc, Units.mul_inv, mul_one]⟩
  have hp_dvd_πp : (p : A) ∣ π ^ p := ⟨(u : A), by rw [hπp, mul_comm]⟩
  have hπ_reg : π ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    apply hp_reg
    have h1 : (u : A) * ((p : A) * x) = 0 := by
      rw [← mul_assoc, ← hπp, ← Nat.sub_add_cancel hp.out.one_le, pow_succ, mul_assoc, hx, mul_zero]
    calc (p : A) * x = (u⁻¹ : Aˣ) * ((u : A) * ((p : A) * x)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have hbij : Function.Bijective (TauCeti.frobeniusModPow p hπ_dvd) := by
    refine ⟨(TauCeti.frobeniusModPow_injective_iff hπ_dvd).mpr fun y hy ↦
        hFrob_inj y (hp_dvd_πp.trans hy),
      (TauCeti.frobeniusModPow_surjective_iff hπ_dvd).mpr fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hFrob_surj x
    exact ⟨y, hπ_dvd.trans hy⟩
  have hPerf : TauCeti.Perfectoid.IsIntegralPerfectoid p A :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow hπ_reg hbij
  obtain ⟨w, -, v, hv⟩ := hPerf.exists_associated_untilt hπ_dvd
  refine ⟨hPerf, hFact, w, v ^ p * u, ?_⟩
  calc w.untilt ^ p = (π * (v : A)) ^ p := by rw [← hv]
    _ = π ^ p * (v : A) ^ p := mul_pow _ _ _
    _ = (u : A) * (p : A) * (v : A) ^ p := by rw [hπp]
    _ = ((v ^ p * u : Aˣ) : A) * (p : A) := by simp; ring

end BMSLemma310

/-! ### Section 2: Unified Cohen Presentation of Regular Local Rings -/

section CohenPresentation

variable (p : ℕ) [hp : Fact p.Prime]

/-- Witt vectors `WittVector p k` over a perfect field `k` of characteristic `p` form a regular
local ring of Krull dimension `1`. -/
lemma wittVector_isRegularLocalRing_and_dim (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    IsRegularLocalRing (WittVector p k) ∧ ringKrullDim (WittVector p k) = 1 := by
  have hdvr : IsDiscreteValuationRing (WittVector p k) := WittVector.isDiscreteValuationRing
  have hirr : Irreducible (p : WittVector p k) := WittVector.irreducible p
  have hmax : maximalIdeal (WittVector p k) = Ideal.span {(p : WittVector p k)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer (p : WittVector p k)).mp hirr
  have hp_reg : (p : WittVector p k) ∈ nonZeroDivisors (WittVector p k) :=
    mem_nonZeroDivisors_of_ne_zero (WittVector.p_ne_zero p k)
  have hreg : IsRegularLocalRing (WittVector p k) :=
    TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton hp_reg hmax
  have hdim : ringKrullDim (WittVector p k) = 1 := by
    have h1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      hp_reg (hmax ▸ Ideal.mem_span_singleton_self (p : WittVector p k))
    rw [← hmax, ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal _)),
      zero_add] at h1
    exact h1.symm
  exact ⟨hreg, hdim⟩

/-- If `⊥ < P < K` are prime ideals of a domain `Q`, then
`ringKrullDim (Q ⧸ K) + 2 ≤ ringKrullDim Q`. -/
private lemma ringKrullDim_quotient_add_two_le {Q : Type u} [CommRing Q] [IsDomain Q]
    {P K : Ideal Q} [P.IsPrime] [K.IsPrime] (h0P : (⊥ : Ideal Q) < P) (hPK : P < K) :
    ringKrullDim (Q ⧸ K) + 2 ≤ ringKrullDim Q := by
  have : Nonempty (LTSeries (PrimeSpectrum (Q ⧸ K))) :=
    ⟨RelSeries.singleton _ ⟨⊥, Ideal.isPrime_bot⟩⟩
  rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
  rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_add,
    WithBot.coe_le_coe, ENat.iSup_add]
  refine iSup_le fun l ↦ ?_
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk K)
  have hf_strict : StrictMono f := fun x y hxy ↦ by
    change Ideal.comap (Ideal.Quotient.mk K) x.asIdeal < Ideal.comap (Ideal.Quotient.mk K) y.asIdeal
    refine lt_of_le_of_ne (Ideal.comap_mono hxy.le) fun heq ↦ hxy.ne ?_
    ext z
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Set.ext_iff.mp (congrArg SetLike.coe heq) q
  let l' : LTSeries (PrimeSpectrum Q) := l.map f hf_strict
  have hK_le : K ≤ (l'.head).asIdeal := by
    intro q hq
    change Ideal.Quotient.mk K q ∈ (l.head).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    exact zero_mem _
  have hPl' : (⟨P, inferInstance⟩ : PrimeSpectrum Q) < l'.head :=
    show P < (l'.head).asIdeal from lt_of_lt_of_le hPK hK_le
  have h0Pl' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Q) < ⟨P, inferInstance⟩ := h0P
  let l1 : LTSeries (PrimeSpectrum Q) := l'.cons ⟨P, inferInstance⟩ hPl'
  let l2 : LTSeries (PrimeSpectrum Q) := l1.cons ⟨⊥, Ideal.isPrime_bot⟩ h0Pl'
  refine le_trans ?_ (le_iSup (fun s : LTSeries (PrimeSpectrum Q) ↦ (s.length : ℕ∞)) l2)
  have hlen : l2.length = l.length + 2 := by
    have h2 : l2.length = l1.length + 1 := by
      simpa only [Nat.zero_add] using RelSeries.cons_length l1 ⟨⊥, Ideal.isPrime_bot⟩ h0Pl'
    have h1 : l1.length = l'.length + 1 := by
      simpa only [Nat.zero_add] using RelSeries.cons_length l' ⟨P, inferInstance⟩ hPl'
    have h0 : l'.length = l.length := rfl
    omega
  rw [hlen]
  norm_cast

/-- **Unified Cohen Presentation**: every complete regular local ring `R` of mixed characteristic
`(0, p)` with perfect residue field `k = ResidueField R` is isomorphic to
`MvPowerSeries (Fin d) (WittVector p k) ⧸ Ideal.span {(p : _) - g}` for some `d : ℕ` and
`g : MvPowerSeries (Fin d) (WittVector p k)` with `constantCoeff g = 0` and `¬ (p : _) ∣ g`. -/
theorem exists_cohen_presentation {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ (d : ℕ) (g : MvPowerSeries (Fin d) (WittVector p (ResidueField R))),
      MvPowerSeries.constantCoeff g = 0 ∧
      ¬ (p : MvPowerSeries (Fin d) (WittVector p (ResidueField R))) ∣ g ∧
      Nonempty ((MvPowerSeries (Fin d) (WittVector p (ResidueField R)) ⧸
        Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p (ResidueField R))) - g}) ≃+* R) := by
  let k := ResidueField R
  let W := WittVector p k
  -- Step 1: `p ∈ maximalIdeal R`, so `R ⧸ (p)` is complete local of char `p` with residue `k`.
  have hp_mem : (p : R) ∈ maximalIdeal R := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hunit
    have h0 : IsLocalRing.residue R (p : R) = 0 := by
      rw [map_natCast, CharP.cast_eq_zero k p]
    exact not_isUnit_zero (h0 ▸ hunit.map (IsLocalRing.residue R))
  have hp_le : Ideal.span {(p : R)} ≤ maximalIdeal R :=
    (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  let R₀ := R ⧸ Ideal.span {(p : R)}
  have hnt_R₀ : Nontrivial R₀ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hp_le))
  have : IsLocalRing R₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {(p : R)}))
      Ideal.Quotient.mk_surjective
  have hfin_R₀ : Module.Finite R R₀ :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have hcomp_mR_R₀ : IsAdicComplete (maximalIdeal R) R₀ :=
    IsAdicComplete.of_finite (maximalIdeal R) R₀
  have hmax_R₀ : maximalIdeal R₀ = (maximalIdeal R).map (algebraMap R R₀) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hcomp_R₀ : IsAdicComplete (maximalIdeal R₀) R₀ := by
    rw [hmax_R₀]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) R₀).mpr hcomp_mR_R₀
  have hCharP_R₀ : CharP R₀ p :=
    CharP.quotient R p ((mem_maximalIdeal (p : R)).mp hp_mem)
  let _ : Algebra (ZMod p) R₀ := ZMod.algebra R₀ p
  -- Lift `k` into `R₀`, then lift `W = WittVector p k` into `R`.
  obtain ⟨s₀', hs₀'⟩ := TauCeti.exists_residueFieldSection (ZMod p) R₀
  let q : R₀ →+* k := Ideal.Quotient.lift (Ideal.span {(p : R)}) (IsLocalRing.residue R)
    fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hp_le ha)
  have hq_surj : Function.Surjective q :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hq_ker : RingHom.ker q = maximalIdeal R₀ := by
    have hmax_ker : (RingHom.ker q).IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact (RingHom.quotientKerEquivOfSurjective hq_surj).toMulEquiv.isField
        (Field.toIsField k)
    exact IsLocalRing.eq_maximalIdeal hmax_ker
  let resEquiv : ResidueField R₀ ≃+* k :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  let s₀ : k →+* R₀ := s₀'.comp resEquiv.symm.toRingHom
  have hq_s₀ : ∀ c : k, q (s₀ c) = c := fun c ↦ by
    have h1 : resEquiv (IsLocalRing.residue R₀ (s₀ c)) = c := by
      simp [s₀, hs₀']
    have h2 : ∀ z : R₀, resEquiv (IsLocalRing.residue R₀ z) = q z := fun z ↦ rfl
    rw [← h2, h1]
  have hcomp_p : IsAdicComplete (Ideal.span {(p : R)}) R :=
    IsAdicComplete.span_singleton_of_mem hp_mem
  let s : W →+* R := TauCeti.WittVector.adicLift (Ideal.span {(p : R)}) s₀
  have hs_res (w : W) : IsLocalRing.residue R (s w) = w.coeff 0 := by
    have h1 : Ideal.Quotient.mk (Ideal.span {(p : R)}) (s w) = s₀ (w.coeff 0) :=
      TauCeti.WittVector.mk_adicLift s₀ w
    calc IsLocalRing.residue R (s w)
        = q (Ideal.Quotient.mk (Ideal.span {(p : R)}) (s w)) := rfl
      _ = q (s₀ (w.coeff 0)) := by rw [h1]
      _ = w.coeff 0 := hq_s₀ (w.coeff 0)
  have hs_surj : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal R)).comp s) := fun c : k ↦
    ⟨WittVector.teichmuller p c, by
      change IsLocalRing.residue R (s (WittVector.teichmuller p c)) = c
      rw [hs_res, WittVector.teichmuller_coeff_zero]⟩
  -- Step 2: Generate `maximalIdeal R` by `d = spanFinrank (maximalIdeal R)` elements.
  let d : ℕ := (maximalIdeal R).spanFinrank
  obtain ⟨x, hx⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (IsNoetherian.noetherian (maximalIdeal R)) d).mp le_rfl
  let Q := MvPowerSeries (Fin d) W
  obtain ⟨φ, hφ_surj, hφ_C, hφ_X⟩ :=
    MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete s hs_surj x hx
  -- Step 3: Write `p = ∑ c_i x_i`, lift `c_i = φ(h_i)`, set `g = ∑ h_i X_i`.
  have hp_in_span : (p : R) ∈ Ideal.span (Set.range x) := by
    change (p : R) ∈ Submodule.span R (Set.range x)
    rw [hx]
    exact hp_mem
  rw [Ideal.mem_span_range_iff_exists_fun] at hp_in_span
  obtain ⟨c, hc⟩ := hp_in_span
  choose h hh using fun i : Fin d ↦ hφ_surj (c i)
  let g : Q := ∑ i : Fin d, h i * MvPowerSeries.X i
  have hg0 : MvPowerSeries.constantCoeff g = 0 := by
    simp [g, map_sum, map_mul, MvPowerSeries.constantCoeff_X]
  have hφg : φ g = (p : R) := by
    simp only [g, map_sum, map_mul, hh, hφ_X] at hc ⊢
    exact hc
  have hmem_ker : (p : Q) - g ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_natCast, hφg, sub_self]
  -- Step 4: `(p : Q) - g` is irreducible in the UFD `Q`, hence prime!
  obtain ⟨hreg_W, hdim_W⟩ := wittVector_isRegularLocalRing_and_dim p k
  have hreg_Q : IsRegularLocalRing Q := MvPowerSeries.isRegularLocalRing_fin d W
  have hufd_Q : UniqueFactorizationMonoid Q := MvPowerSeries.uniqueFactorizationMonoid W (Fin d)
  have hdom_Q : IsDomain Q := TauCeti.IsRegularLocalRing.isDomain
  have hpg_const : MvPowerSeries.constantCoeff ((p : Q) - g) = (p : W) := by
    rw [map_sub, map_natCast, hg0, sub_zero]
  have hpg_irr : Irreducible ((p : Q) - g) := by
    have hp_irr : Irreducible (p : W) := WittVector.irreducible p
    refine ⟨fun hu ↦ hp_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
    · rwa [MvPowerSeries.isUnit_iff_constantCoeff, hpg_const] at hu
    · have hconst : (p : W) = MvPowerSeries.constantCoeff a * MvPowerSeries.constantCoeff b := by
        rw [← hpg_const, hab, map_mul]
      rcases hp_irr.isUnit_or_isUnit hconst with ha | hb
      · exact Or.inl (MvPowerSeries.isUnit_iff_constantCoeff.mpr ha)
      · exact Or.inr (MvPowerSeries.isUnit_iff_constantCoeff.mpr hb)
  have hpg_prime : Prime ((p : Q) - g) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp hpg_irr
  have hpg_ne : (p : Q) - g ≠ 0 := hpg_prime.ne_zero
  let P : Ideal Q := Ideal.span {(p : Q) - g}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime hpg_ne).mpr hpg_prime
  have hP_le : P ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hmem_ker
  -- Step 5: `P = RingHom.ker φ` by Krull dimension (`dim Q = d + 1`, `dim (Q ⧸ ker φ) = d`).
  have hker_prime : (RingHom.ker φ).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact (RingHom.quotientKerEquivOfSurjective hφ_surj).toMulEquiv.isDomain R
  have hP_eq : P = RingHom.ker φ := by
    by_contra hne
    have hlt : P < RingHom.ker φ := lt_of_le_of_ne hP_le hne
    have h0P : (⊥ : Ideal Q) < P := bot_lt_iff_ne_bot.mpr fun hbot ↦
      hpg_ne (Ideal.span_singleton_eq_bot.mp hbot)
    have hineq : ringKrullDim (Q ⧸ RingHom.ker φ) + 2 ≤ ringKrullDim Q :=
      ringKrullDim_quotient_add_two_le h0P hlt
    have hdim_quot : ringKrullDim (Q ⧸ RingHom.ker φ) = (d : WithBot ℕ∞) := by
      rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ_surj)]
      exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
    have hdim_Q : ringKrullDim Q = (d : WithBot ℕ∞) + 1 := by
      rw [MvPowerSeries.ringKrullDim_fin_eq_add d W, hdim_W, add_comm]
    rw [hdim_quot, hdim_Q] at hineq
    have hnat : d + 2 ≤ d + 1 := by exact_mod_cast hineq
    omega
  -- Step 6: `¬ (p : Q) ∣ g`.
  have hg_ndvd : ¬ (p : Q) ∣ g := by
    rintro ⟨q₀, hq₀⟩
    have hq₀_const : MvPowerSeries.constantCoeff q₀ = 0 := by
      have h1 : (0 : W) = (p : W) * MvPowerSeries.constantCoeff q₀ := by
        rw [← hg0, hq₀, map_mul, map_natCast]
      exact (mul_eq_zero.mp h1.symm).resolve_left (WittVector.p_ne_zero p k)
    have hu : IsUnit ((1 : Q) - q₀) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hq₀_const, sub_zero]
      exact isUnit_one
    have hp_in_P : (p : Q) ∈ P := by
      have heq : (p : Q) - g = (p : Q) * ((1 : Q) - q₀) := by rw [hq₀]; ring
      rw [show P = Ideal.span {(p : Q) - g} from rfl, heq,
        Ideal.span_singleton_mul_right_unit hu]
      exact Ideal.mem_span_singleton_self (p : Q)
    rw [hP_eq, RingHom.mem_ker, map_natCast] at hp_in_P
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp_in_P
  exact ⟨d, g, hg0, hg_ndvd,
    ⟨(Ideal.quotEquivOfEq hP_eq).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)⟩⟩

end CohenPresentation

/-! ### Section 3: Expansion Freeness and Perfectoid Quotient Tower -/

section ExpansionFreeness

/-- For any commutative ring `B`, `d : ℕ`, `q ≠ 0`, and ring isomorphism
`e : Q' ≃+* MvPowerSeries (Fin d) B` whose induced algebra structure on `MvPowerSeries (Fin d) B`
is `MvPowerSeries.expand q hq ∘ e`, `MvPowerSeries (Fin d) B` is free of rank `q ^ d` over `Q'`. -/
noncomputable def mvPowerSeriesExpandEquiv {Q' : Type u} [CommRing Q'] (B : Type u) [CommRing B]
    (d q : ℕ) (hq : q ≠ 0) [Algebra Q' (MvPowerSeries (Fin d) B)]
    (e : Q' ≃+* MvPowerSeries (Fin d) B)
    (he : ∀ f : Q', algebraMap Q' (MvPowerSeries (Fin d) B) f = MvPowerSeries.expand q hq (e f)) :
    ((Fin d → Fin q) → Q') ≃ₗ[Q'] MvPowerSeries (Fin d) B := by
  have hpos : 0 < q := Nat.pos_of_ne_zero hq
  let fwd : ((Fin d → Fin q) → Q') →ₗ[Q'] MvPowerSeries (Fin d) B :=
    { toFun := fun c ↦ ∑ ν : Fin d → Fin q,
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) 1 *
          MvPowerSeries.expand q hq (e (c ν))
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun h c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def, he]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        ring }
  let bwd : MvPowerSeries (Fin d) B → ((Fin d → Fin q) → Q') :=
    fun f ν ↦ e.symm ((fun μ ↦
      MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f :
        MvPowerSeries (Fin d) B))
  have hleft : Function.LeftInverse bwd fwd := fun c ↦ by
    funext ν
    apply e.injective
    let g : MvPowerSeries (Fin d) B := fun μ ↦
      MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) (fwd c)
    change e (e.symm g) = e (c ν)
    rw [e.apply_symm_apply]
    ext μ
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (∑ ν' : Fin d → Fin q,
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν')) 1 *
            MvPowerSeries.expand q hq (e (c ν'))) = MvPowerSeries.coeff μ (e (c ν))
    exact MvPowerSeries.coeff_sum_monomial_mul_expand q hq (fun ν' ↦ e (c ν')) μ ν
  have hright : Function.RightInverse bwd fwd := fun f ↦ by
    ext α
    let μ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ α i / q)
    let ν : Fin d → Fin q := fun i ↦ ⟨α i % q, Nat.mod_lt (α i) hpos⟩
    have hα : α = q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν) := by
      ext i
      simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
        Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply]
      exact (Nat.div_add_mod (α i) q).symm
    conv_lhs => rw [hα]
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν))
        (∑ ν' : Fin d → Fin q,
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν')) 1 *
            MvPowerSeries.expand q hq (e (bwd f ν'))) = MvPowerSeries.coeff α f
    rw [MvPowerSeries.coeff_sum_monomial_mul_expand q hq (fun ν' ↦ e (bwd f ν')) μ ν]
    have hbe : e (bwd f ν) =
        ((fun μ' ↦ MvPowerSeries.coeff (q • μ' + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f :
          MvPowerSeries (Fin d) B)) :=
      e.apply_symm_apply _
    rw [hbe]
    change MvPowerSeries.coeff (q • μ + Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)) f =
      MvPowerSeries.coeff α f
    rw [← hα]
  exact LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- If an `A`-algebra `B` is `A`-linearly isomorphic to `ι → A` (`Finite ι`), then for any ideal
`I : Ideal A`, the quotient `B ⧸ I B` is free over `A ⧸ I`. -/
lemma quotient_free_of_linearEquiv_pi {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Finite ι] (e : (ι → A) ≃ₗ[A] B) (I : Ideal A) :
    Module.Free (A ⧸ I) (B ⧸ I.map (algebraMap A B)) := by
  classical
  have := Fintype.ofFinite ι
  let e1 : (B ⧸ I.map (algebraMap A B)) ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] B :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toLinearEquiv
  let e2 : (A ⧸ I) ⊗[A] B ≃ₗ[A ⧸ I] (A ⧸ I) ⊗[A] (ι → A) :=
    LinearEquiv.baseChange A (A ⧸ I) B (ι → A) e.symm
  let e3 : (A ⧸ I) ⊗[A] (ι → A) ≃ₗ[A ⧸ I] (ι → (A ⧸ I)) :=
    TensorProduct.piScalarRight A (A ⧸ I) (A ⧸ I) ι
  exact Module.Free.of_equiv (e1.trans (e2.trans e3)).symm

/-- Congruence helper for `MvPowerSeries.expand` when exponents are propositionally equal. -/
private lemma mvPowerSeries_expand_congr {B : Type*} [CommRing B] {σ : Type*} {a b : ℕ}
    (hab : a = b) (ha : a ≠ 0) (hb : b ≠ 0) (f : MvPowerSeries σ B) :
    MvPowerSeries.expand a ha f = MvPowerSeries.expand b hb f := by
  subst hab
  rfl

end ExpansionFreeness

section PerfectoidTowerConstructions

variable {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime]
variable {d : ℕ} (g : MvPowerSeries (Fin d) (WittVector p k))

/-- Ideal `(p - expand (p ^ n) g)` inside `MvPowerSeries (Fin d) (WittVector p k)`. -/
noncomputable def towerIdeal (n : ℕ) : Ideal (MvPowerSeries (Fin d) (WittVector p k)) :=
  Ideal.span {(p : MvPowerSeries (Fin d) (WittVector p k)) -
    MvPowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) g}

/-- The `n`-th stage `A_n := W(k)⟦X₁, …, X_d⟧ ⧸ (p - expand (p ^ n) g)` of the perfectoid tower. -/
abbrev TowerRing (n : ℕ) : Type u :=
  MvPowerSeries (Fin d) (WittVector p k) ⧸ towerIdeal p g n

/-- Transition ring homomorphism `TowerRing p g m →+* TowerRing p g n` for `m ≤ n`, induced by
`MvPowerSeries.expand (p ^ (n - m))`. -/
noncomputable def towerMap {m n : ℕ} (h : m ≤ n) :
    TowerRing p g m →+* TowerRing p g n :=
  Ideal.quotientMap (towerIdeal p g n)
    (MvPowerSeries.expand (p ^ (n - m)) (pow_ne_zero (n - m) hp.out.ne_zero)).toRingHom
    (by
      rw [towerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      change MvPowerSeries.expand (p ^ (n - m)) _
        ((p : MvPowerSeries (Fin d) (WittVector p k)) -
          MvPowerSeries.expand (p ^ m) _ g) ∈ towerIdeal p g n
      rw [map_sub, map_natCast, ← MvPowerSeries.expand_mul,
        mvPowerSeries_expand_congr (by rw [← pow_add, Nat.sub_add_cancel h]) _
          (pow_ne_zero n hp.out.ne_zero)]
      exact Ideal.mem_span_singleton_self _)

@[simp]
lemma towerMap_mk {m n : ℕ} (h : m ≤ n) (f : MvPowerSeries (Fin d) (WittVector p k)) :
    towerMap p g h (Ideal.Quotient.mk (towerIdeal p g m) f) =
      Ideal.Quotient.mk (towerIdeal p g n)
        (MvPowerSeries.expand (p ^ (n - m)) (pow_ne_zero (n - m) hp.out.ne_zero) f) := by
  unfold towerMap
  exact Ideal.quotientMap_mk

/-- `TowerRing p g` with `towerMap p g` forms a `DirectedSystem` over `ℕ`. -/
lemma towerMap_directedSystem :
    DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) where
  map_self n x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [towerMap_mk]
    congr 1
    rw [mvPowerSeries_expand_congr (by rw [Nat.sub_self, pow_zero]) _ one_ne_zero,
      MvPowerSeries.expand_one]
    rfl
  map_map k₁ k₂ k₃ h₁₂ h₂₃ x := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [towerMap_mk]
    congr 1
    rw [← MvPowerSeries.expand_mul]
    exact mvPowerSeries_expand_congr (by rw [← pow_add]; congr 1; omega) _ _ f

/-- Thin wrapper type for the base `MvPowerSeries (Fin d) B` to avoid self-module diamonds when
equipping `MvPowerSeries (Fin d) B` with the `MvPowerSeries.expand` algebra structure. -/
private structure ExpandBase (B : Type u) (d : ℕ) where
  val : MvPowerSeries (Fin d) B

private noncomputable def expandBaseEquiv (B : Type u) (d : ℕ) :
    ExpandBase B d ≃ MvPowerSeries (Fin d) B where
  toFun := ExpandBase.val
  invFun := ExpandBase.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each stage `TowerRing p g n` is a free `TowerRing p g 0`-module
(via `towerMap (Nat.zero_le n)`). -/
lemma towerRing_free_zero (n : ℕ) :
    let _ : Algebra (TowerRing p g 0) (TowerRing p g n) :=
      (towerMap p g (Nat.zero_le n)).toAlgebra
    Module.Free (TowerRing p g 0) (TowerRing p g n) := by
  let Q := MvPowerSeries (Fin d) (WittVector p k)
  let hpn : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  let Q₀ := ExpandBase (WittVector p k) d
  let _ : CommRing Q₀ := (expandBaseEquiv (WittVector p k) d).commRing
  let eQ : Q₀ ≃+* Q :=
    { toEquiv := expandBaseEquiv (WittVector p k) d
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Algebra Q₀ Q :=
    ((MvPowerSeries.expand (p ^ n) hpn).toRingHom.comp eQ.toRingHom).toAlgebra
  have hfreeQ : ((Fin d → Fin (p ^ n)) → Q₀) ≃ₗ[Q₀] Q :=
    mvPowerSeriesExpandEquiv (WittVector p k) d (p ^ n) hpn eQ fun _ ↦ rfl
  let I₀ : Ideal Q₀ := (towerIdeal p g 0).comap eQ.toRingHom
  have hmap_I₀ : I₀.map (algebraMap Q₀ Q) = towerIdeal p g n := by
    have hI0_eq : I₀ = Ideal.span {eQ.symm ((p : Q) - g)} := by
      ext x
      simp only [I₀, Ideal.mem_comap, towerIdeal, pow_zero, MvPowerSeries.expand_one,
        AlgHom.id_apply, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨eQ.symm c, eQ.injective ?_⟩
        simpa [map_mul, eQ.apply_symm_apply] using hc
      · rintro ⟨c, hc⟩
        refine ⟨eQ c, ?_⟩
        have h1 := congrArg eQ hc
        simpa [map_mul, eQ.apply_symm_apply] using h1
    rw [hI0_eq, Ideal.map_span, Set.image_singleton]
    change Ideal.span {MvPowerSeries.expand (p ^ n) hpn (eQ (eQ.symm ((p : Q) - g)))} = _
    rw [eQ.apply_symm_apply, map_sub, map_natCast]
    rfl
  have hfree_quot : Module.Free (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q)) :=
    quotient_free_of_linearEquiv_pi hfreeQ I₀
  -- Transfer freeness along `Q₀ ⧸ I₀ ≃+* TowerRing p g 0` and `Q ⧸ I₀.map ≃+* TowerRing p g n`.
  let eBase : Q₀ ⧸ I₀ ≃+* TowerRing p g 0 :=
    Ideal.quotientEquiv I₀ (towerIdeal p g 0) eQ
      (Ideal.map_comap_of_surjective eQ.toRingHom eQ.surjective (towerIdeal p g 0)).symm
  let _ : Algebra (TowerRing p g 0) (TowerRing p g n) := (towerMap p g (Nat.zero_le n)).toAlgebra
  let b0 := Module.Free.chooseBasis (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q))
  let eTop : (Q ⧸ I₀.map (algebraMap Q₀ Q)) ≃+* TowerRing p g n := Ideal.quotEquivOfEq hmap_I₀
  have hcompat (r : Q₀ ⧸ I₀) (x : Q ⧸ I₀.map (algebraMap Q₀ Q)) :
      eTop (r • x) = eBase r • eTop x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (towerIdeal p g n) (MvPowerSeries.expand (p ^ n) hpn (eQ a) * b) =
      towerMap p g (Nat.zero_le n) (Ideal.Quotient.mk (towerIdeal p g 0) (eQ a)) *
        Ideal.Quotient.mk (towerIdeal p g n) b
    rw [map_mul, towerMap_mk]
    simp only [Nat.sub_zero]
  let e_lin : (Module.Free.ChooseBasisIndex (Q₀ ⧸ I₀) (Q ⧸ I₀.map (algebraMap Q₀ Q)) →₀
      TowerRing p g 0) ≃ₗ[TowerRing p g 0] TowerRing p g n :=
    { toFun := fun c ↦ eTop (b0.repr.symm (c.mapRange eBase.symm (map_zero eBase.symm)))
      invFun := fun y ↦ (b0.repr (eTop.symm y)).mapRange eBase (map_zero eBase)
      left_inv := fun c ↦ by
        dsimp only
        rw [eTop.symm_apply_apply, LinearEquiv.apply_symm_apply]
        ext i
        simp
      right_inv := fun y ↦ by
        dsimp only
        have h1 : ((b0.repr (eTop.symm y)).mapRange eBase (map_zero eBase)).mapRange eBase.symm
            (map_zero eBase.symm) = b0.repr (eTop.symm y) := by
          ext i
          simp
        rw [h1, LinearEquiv.symm_apply_apply, eTop.apply_symm_apply]
      map_add' := fun c₁ c₂ ↦ by
        rw [Finsupp.mapRange_add (map_add eBase.symm), map_add, map_add]
      map_smul' := fun r c ↦ by
        have h1 : (r • c).mapRange eBase.symm (map_zero eBase.symm) =
            eBase.symm r • c.mapRange eBase.symm (map_zero eBase.symm) := by
          ext i
          simp [map_mul]
        rw [h1, map_smul, hcompat, eBase.apply_symm_apply, RingHom.id_apply] }
  exact Module.Free.of_equiv e_lin

variable [CharP k p] [PerfectRing k p]

/-- Every `w : WittVector p k` satisfies `p ∣ frobenius w - w ^ p`. -/
private lemma wittVector_p_dvd_frobenius_sub_pow (w : WittVector p k) :
    (p : WittVector p k) ∣ WittVector.frobenius w - w ^ p := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
    WittVector.sub_coeff_zero, WittVector.coeff_frobenius_charP,
    ← WittVector.constantCoeff_apply (w ^ p), map_pow, WittVector.constantCoeff_apply, sub_self]

/-- For every `f : MvPowerSeries (Fin d) (WittVector p k)`, setting
`f₁ := MvPowerSeries.map (WittVector.frobeniusEquiv p k).symm.toRingHom f` yields
`p ∣ f₁ ^ p - expand p f`. -/
private lemma mvPowerSeries_p_dvd_pow_sub_expand (f : MvPowerSeries (Fin d) (WittVector p k)) :
    (p : MvPowerSeries (Fin d) (WittVector p k)) ∣
      (MvPowerSeries.map (WittVector.frobeniusEquiv p k).symm.toRingHom f) ^ p -
        MvPowerSeries.expand p hp.out.ne_zero f := by
  let frobW : WittVector p k ≃+* WittVector p k := WittVector.frobeniusEquiv p k
  let f1 := MvPowerSeries.map frobW.symm.toRingHom f
  have hfrob_dvd (a : WittVector p k) : (p : WittVector p k) ∣ frobW.toRingHom a - a ^ p ^ 1 := by
    rw [pow_one]
    exact wittVector_p_dvd_frobenius_sub_pow p a
  have hcongr := MvPowerSeries.natCast_dvd_pow_sub_expand_map (A := WittVector p k) (σ := Fin d)
    (p := p) 1 (φ := frobW.toRingHom) hfrob_dvd f1
  have hmap_f1 : MvPowerSeries.map frobW.toRingHom f1 = f := by
    rw [MvPowerSeries.map_map]
    have hid : frobW.toRingHom.comp frobW.symm.toRingHom = RingHom.id (WittVector p k) := by
      apply RingHom.ext
      intro a
      exact frobW.apply_symm_apply a
    rw [hid, MvPowerSeries.map_id]
    rfl
  simpa only [pow_one, hmap_f1] using hcongr

/-- On the direct limit `A₀ := Ring.DirectLimit (TowerRing p g)`, there exist `π₀ : A₀` and
`u₀ : A₀ˣ` with `π₀ ^ p = u₀ * p`, surjective Frobenius mod `p`, and `p ∣ y ^ p → π₀ ∣ y`. -/
private lemma towerDirectLimit_frob_properties (hg0 : MvPowerSeries.constantCoeff g = 0) :
    let A₀ := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
    ∃ (π₀ : A₀) (u₀ : A₀ˣ),
      π₀ ^ p = (u₀ : A₀) * (p : A₀) ∧
      (∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p) ∧
      (∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y) := by
  let W := WittVector p k
  let Q := MvPowerSeries (Fin d) W
  let A₀ := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
  have hds : DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) :=
    towerMap_directedSystem p g
  let ofA₀ (n : ℕ) : TowerRing p g n →+* A₀ :=
    Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) n
  let frobW : W ≃+* W := WittVector.frobeniusEquiv p k
  let g1 : Q := MvPowerSeries.map frobW.symm.toRingHom g
  have hg1_const : MvPowerSeries.constantCoeff g1 = 0 := by
    rw [MvPowerSeries.constantCoeff_map, hg0, map_zero]
  obtain ⟨h_rem, hh_rem⟩ := mvPowerSeries_p_dvd_pow_sub_expand p g
  have hh_rem_const : MvPowerSeries.constantCoeff h_rem = 0 := by
    have h1 : (p : W) * MvPowerSeries.constantCoeff h_rem = 0 := by
      have h2 := congrArg MvPowerSeries.constantCoeff hh_rem
      rw [map_sub, map_pow, hg1_const, zero_pow hp.out.ne_zero, MvPowerSeries.constantCoeff_expand,
        hg0, sub_self, map_mul, map_natCast] at h2
      exact h2.symm
    exact (mul_eq_zero.mp h1).resolve_left (WittVector.p_ne_zero p k)
  have hu_rem : IsUnit ((1 : Q) + h_rem) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one, hh_rem_const, add_zero]
    exact isUnit_one
  let π₁ : TowerRing p g 1 := Ideal.Quotient.mk (towerIdeal p g 1) g1
  let u₁ : (TowerRing p g 1)ˣ := (hu_rem.map (Ideal.Quotient.mk (towerIdeal p g 1))).unit
  have hπ₁_pow : π₁ ^ p = (u₁ : TowerRing p g 1) * (p : TowerRing p g 1) := by
    have hrel : Ideal.Quotient.mk (towerIdeal p g 1) (MvPowerSeries.expand p hp.out.ne_zero g) =
        (p : TowerRing p g 1) := by
      rw [eq_comm, ← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk (towerIdeal p g 1)), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      simpa only [towerIdeal, pow_one] using
        Ideal.mem_span_singleton_self ((p : Q) - MvPowerSeries.expand p hp.out.ne_zero g)
    have hmul : g1 ^ p = MvPowerSeries.expand p hp.out.ne_zero g + (p : Q) * h_rem := by
      linear_combination hh_rem
    calc π₁ ^ p = Ideal.Quotient.mk (towerIdeal p g 1) (g1 ^ p) := (map_pow _ _ _).symm
      _ = Ideal.Quotient.mk (towerIdeal p g 1) (MvPowerSeries.expand p hp.out.ne_zero g) +
            (p : TowerRing p g 1) * Ideal.Quotient.mk (towerIdeal p g 1) h_rem := by
          rw [hmul, map_add, map_mul, map_natCast]
      _ = (p : TowerRing p g 1) +
            (p : TowerRing p g 1) * Ideal.Quotient.mk (towerIdeal p g 1) h_rem := by rw [hrel]
      _ = (u₁ : TowerRing p g 1) * (p : TowerRing p g 1) := by
          change _ = Ideal.Quotient.mk (towerIdeal p g 1) (1 + h_rem) * (p : TowerRing p g 1)
          rw [map_add, map_one]
          ring
  let π₀ : A₀ := ofA₀ 1 π₁
  let u₀ : A₀ˣ := Units.map (ofA₀ 1).toMonoidHom u₁
  have hπ₀_pow : π₀ ^ p = (u₀ : A₀) * (p : A₀) := by
    change (ofA₀ 1 π₁) ^ p = ofA₀ 1 u₁ * (p : A₀)
    rw [← map_pow, hπ₁_pow, map_mul, map_natCast]
  have hFrob_surj : ∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p := by
    intro x
    obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let f1 : Q := MvPowerSeries.map frobW.symm.toRingHom f
    obtain ⟨q₀, hq₀⟩ := mvPowerSeries_p_dvd_pow_sub_expand p f
    let mk1 : Q →+* TowerRing p g (n + 1) := Ideal.Quotient.mk (towerIdeal p g (n + 1))
    refine ⟨ofA₀ (n + 1) (mk1 f1), ⟨-ofA₀ (n + 1) (mk1 q₀), ?_⟩⟩
    have hexp : MvPowerSeries.expand (p ^ (n + 1 - n)) (pow_ne_zero (n + 1 - n) hp.out.ne_zero) f =
        MvPowerSeries.expand p hp.out.ne_zero f :=
      mvPowerSeries_expand_congr (by simp) _ hp.out.ne_zero f
    have hstep : ofA₀ n (Ideal.Quotient.mk (towerIdeal p g n) f) =
        ofA₀ (n + 1) (mk1 (MvPowerSeries.expand p hp.out.ne_zero f)) := by
      rw [← Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
        (Nat.le_succ n)]
      exact congrArg (ofA₀ (n + 1)) ((towerMap_mk p g (Nat.le_succ n) f).trans
        (congrArg mk1 hexp))
    have hq_eq : MvPowerSeries.expand p hp.out.ne_zero f - f1 ^ p = (p : Q) * (-q₀) := by
      linear_combination -hq₀
    rw [hstep, ← map_pow, ← map_sub, ← map_neg, ← map_natCast (ofA₀ (n + 1)), ← map_mul]
    apply congrArg (ofA₀ (n + 1))
    rw [← map_pow, ← map_sub, ← map_neg, ← map_natCast mk1, ← map_mul]
    exact congrArg mk1 hq_eq
  have hFrob_inj : ∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y := by
    intro y ⟨z, hz⟩
    obtain ⟨n₁, y₁, rfl⟩ := Ring.DirectLimit.exists_of y
    obtain ⟨n₂, z₂, rfl⟩ := Ring.DirectLimit.exists_of z
    let N : ℕ := max (max n₁ n₂) 1
    have h1N : n₁ ≤ N := le_trans (le_max_left n₁ n₂) (le_max_left _ 1)
    have h2N : n₂ ≤ N := le_trans (le_max_right n₁ n₂) (le_max_left _ 1)
    have h1_le_N : 1 ≤ N := le_max_right _ 1
    let yN : TowerRing p g N := towerMap p g h1N y₁
    let zN : TowerRing p g N := towerMap p g h2N z₂
    have heq_A₀ : ofA₀ N (yN ^ p - (p : TowerRing p g N) * zN) = 0 := by
      have hyN : ofA₀ N yN = ofA₀ n₁ y₁ :=
        Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h1N y₁
      have hzN : ofA₀ N zN = ofA₀ n₂ z₂ :=
        Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h2N z₂
      rw [map_sub, map_pow, map_mul, map_natCast, hyN, hzN, hz, sub_self]
    obtain ⟨M, hNM, hM⟩ := Ring.DirectLimit.of.zero_exact heq_A₀
    have h1_le_M : 1 ≤ M := le_trans h1_le_N hNM
    let yM : TowerRing p g M := towerMap p g hNM yN
    let zM : TowerRing p g M := towerMap p g hNM zN
    have hyM_eq : yM ^ p = (p : TowerRing p g M) * zM := by
      have h1 : towerMap p g hNM (yN ^ p - (p : TowerRing p g N) * zN) = 0 := hM
      rw [map_sub, map_pow, map_mul, map_natCast] at h1
      exact sub_eq_zero.mp h1
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective yM
    obtain ⟨wM, hwM⟩ := Ideal.Quotient.mk_surjective zM
    have hfp_mem : f ^ p - (p : Q) * wM ∈ towerIdeal p g M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_mul, map_natCast, hf, hwM,
        hyM_eq, sub_self]
    obtain ⟨qM, hqM⟩ := Ideal.mem_span_singleton.mp hfp_mem
    let red : Q →+* MvPowerSeries (Fin d) k := MvPowerSeries.map WittVector.constantCoeff
    let πQ : Q := MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero) g1
    have hπQ_pow : red πQ ^ p =
        red (MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g) := by
      have hexpM : MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero)
          (MvPowerSeries.expand p hp.out.ne_zero g) =
          MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
        rw [← MvPowerSeries.expand_mul]
        exact mvPowerSeries_expand_congr (by rw [← pow_succ, Nat.sub_add_cancel h1_le_M]) _ _ g
      have h1 : (p : Q) ∣ πQ ^ p -
          MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
        have h2 : MvPowerSeries.expand (p ^ (M - 1)) (pow_ne_zero (M - 1) hp.out.ne_zero)
            (g1 ^ p - MvPowerSeries.expand p hp.out.ne_zero g) =
            πQ ^ p - MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g := by
          rw [map_sub, map_pow, hexpM]
        rw [← h2, hh_rem, map_mul, map_natCast]
        exact dvd_mul_right _ _
      obtain ⟨c, hc⟩ := h1
      have hred_p : red (p : Q) = 0 := by
        rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := k)),
          CharP.cast_eq_zero k p, map_zero]
      have hsub0 : red πQ ^ p -
          red (MvPowerSeries.expand (p ^ M) (pow_ne_zero M hp.out.ne_zero) g) = 0 := by
        rw [← map_pow, ← map_sub, hc, map_mul, hred_p, zero_mul]
      exact sub_eq_zero.mp hsub0
    have hdvd_mod : red πQ ^ p ∣ red f ^ p := by
      have hred_p : red (p : Q) = 0 := by
        rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin d) (R := k)),
          CharP.cast_eq_zero k p, map_zero]
      have h1 := congrArg red hqM
      rw [map_sub, map_pow, map_mul, hred_p, zero_mul, sub_zero, map_mul, map_sub, hred_p,
        zero_sub, neg_mul, ← hπQ_pow] at h1
      exact ⟨-red qM, by linear_combination h1⟩
    have hufd_k : UniqueFactorizationMonoid (MvPowerSeries (Fin d) k) :=
      MvPowerSeries.uniqueFactorizationMonoid_field k (Fin d)
    have hdvd_k : red πQ ∣ red f :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hp.out.ne_zero).mp hdvd_mod
    obtain ⟨qbar, hqbar⟩ := hdvd_k
    have hred_surj : Function.Surjective red := fun s ↦ by
      refine ⟨fun α ↦ (WittVector.constantCoeff_surjective p (MvPowerSeries.coeff α s)).choose, ?_⟩
      ext α
      simp only [red]
      exact (WittVector.constantCoeff_surjective p (MvPowerSeries.coeff α s)).choose_spec
    obtain ⟨q, hq⟩ := hred_surj qbar
    have hker_red : (p : Q) ∣ f - πQ * q := by
      rw [← map_natCast (MvPowerSeries.C (σ := Fin d) (R := W)),
        MvPowerSeries.C_dvd_iff_dvd_coeff]
      intro α
      rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]
      have h1 : red (f - πQ * q) = 0 := by rw [map_sub, map_mul, hq, hqbar, sub_self]
      have h2 := congrArg (MvPowerSeries.coeff α) h1
      rw [MvPowerSeries.coeff_map, map_zero, map_sub] at h2
      exact h2
    obtain ⟨r, hr⟩ := hker_red
    have hπM_eq : towerMap p g h1_le_M π₁ = Ideal.Quotient.mk (towerIdeal p g M) πQ := by
      rw [towerMap_mk]
    have hπM_dvd_p : towerMap p g h1_le_M π₁ ∣ (p : TowerRing p g M) := by
      have hp1 : π₁ ∣ (p : TowerRing p g 1) :=
        (dvd_pow_self π₁ hp.out.ne_zero).trans ⟨(u₁⁻¹ : (TowerRing p g 1)ˣ), by
          rw [hπ₁_pow, mul_comm (u₁ : TowerRing p g 1), mul_assoc, Units.mul_inv, mul_one]⟩
      obtain ⟨c, hc⟩ := hp1
      exact ⟨towerMap p g h1_le_M c, by rw [← map_mul, ← hc, map_natCast]⟩
    have hπM_dvd_yM : towerMap p g h1_le_M π₁ ∣ yM := by
      let mkM : Q →+* TowerRing p g M := Ideal.Quotient.mk (towerIdeal p g M)
      have hf_eq : yM = towerMap p g h1_le_M π₁ * mkM q + (p : TowerRing p g M) * mkM r := by
        rw [← hf, hπM_eq, ← map_mul, ← map_natCast mkM, ← map_mul, ← map_add]
        exact congrArg mkM (by linear_combination hr)
      rw [hf_eq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hπM_dvd_p _)
    obtain ⟨cM, hcM⟩ := hπM_dvd_yM
    refine ⟨ofA₀ M cM, ?_⟩
    have hy_eq : ofA₀ n₁ y₁ = ofA₀ M yM :=
      (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) h1N y₁).symm
        |>.trans (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
          hNM yN).symm
    have hπ_eq : π₀ = ofA₀ M (towerMap p g h1_le_M π₁) :=
      (Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h)
        h1_le_M π₁).symm
    rw [hy_eq, hcM, map_mul, ← hπ_eq]
  exact ⟨π₀, u₀, hπ₀_pow, hFrob_surj, hFrob_inj⟩

/-- Lifting `p`-torsion-freeness and Frobenius hypotheses from `A₀` to its `p`-adic completion
`A := AdicCompletion (Ideal.span {(p : A₀)}) A₀`. -/
private lemma adicCompletion_frob_of_pre {A₀ : Type u} [CommRing A₀]
    (hp_reg_A₀ : ∀ x : A₀, (p : A₀) * x = 0 → x = 0)
    (π₀ : A₀) (u₀ : A₀ˣ) (hπ₀_pow : π₀ ^ p = (u₀ : A₀) * (p : A₀))
    (hFrob_surj_A₀ : ∀ x : A₀, ∃ y : A₀, (p : A₀) ∣ x - y ^ p)
    (hFrob_inj_A₀ : ∀ y : A₀, (p : A₀) ∣ y ^ p → π₀ ∣ y) :
    let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
    let A := AdicCompletion I₀ A₀
    IsAdicComplete (Ideal.span {(p : A)}) A ∧
      (∀ x : A, (p : A) * x = 0 → x = 0) ∧
      (algebraMap A₀ A π₀) ^ p =
        ((Units.map (algebraMap A₀ A).toMonoidHom u₀ : Aˣ) : A) * (p : A) ∧
      (∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p) ∧
      (∀ y : A, (p : A) ∣ y ^ p → algebraMap A₀ A π₀ ∣ y) := by
  let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
  have hI₀_fg : I₀.FG := Submodule.fg_span_singleton (p : A₀)
  let A := AdicCompletion I₀ A₀
  have hI₀_map : I₀.map (algebraMap A₀ A) = Ideal.span {(p : A)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomp_p : IsAdicComplete (Ideal.span {(p : A)}) A := by
    rw [← hI₀_map]
    exact AdicCompletion.isAdicComplete_self I₀ hI₀_fg
  have hp_reg_A : ∀ x : A, (p : A) * x = 0 → x = 0 := by
    intro x hx
    apply AdicCompletion.ext
    intro n
    have hsucc : (p : A₀) • x.val (n + 1) = 0 := by
      have h1 := congrArg (fun z : A ↦ z.val (n + 1)) hx
      change (p : A₀ ⧸ (I₀ ^ (n + 1) • ⊤ : Ideal A₀)) * x.val (n + 1) = 0 at h1
      simpa only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_natCast] using h1
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
    rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id,
      Ideal.span_singleton_pow] at hsucc
    have hsucc' : (p : A₀) * y ∈ Ideal.span {(p : A₀) ^ (n + 1)} := hsucc
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hsucc'
    have hy_eq : y = (p : A₀) ^ n * z := by
      apply sub_eq_zero.mp
      apply hp_reg_A₀
      rw [mul_sub, hz, pow_succ', mul_assoc, sub_self]
    have hxn : x.val n = AdicCompletion.transitionMap I₀ A₀ (Nat.le_succ n) (x.val (n + 1)) :=
      (x.property (Nat.le_succ n)).symm
    rw [hxn, ← hy]
    change Submodule.Quotient.mk y = 0
    rw [hy_eq, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Algebra.algebraMap_self,
      Ideal.map_id, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let π : A := algebraMap A₀ A π₀
  let u : Aˣ := Units.map (algebraMap A₀ A).toMonoidHom u₀
  have hπp : π ^ p = (u : A) * (p : A) := by
    change (algebraMap A₀ A π₀) ^ p = algebraMap A₀ A u₀ * (p : A)
    rw [← map_pow, hπ₀_pow, map_mul, map_natCast]
  have hmodP_lift (x : A) : ∃ x₀ : A₀, (p : A) ∣ x - algebraMap A₀ A x₀ := by
    obtain ⟨x₀, hx₀⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow hI₀_fg 1 x
    rw [pow_one, hI₀_map, Ideal.mem_span_singleton] at hx₀
    exact ⟨x₀, hx₀⟩
  have hmodP_inj (x₀ : A₀) (hx₀ : (p : A) ∣ algebraMap A₀ A x₀) : (p : A₀) ∣ x₀ := by
    have hmem : algebraMap A₀ A x₀ ∈ (I₀ ^ 1).map (algebraMap A₀ A) := by
      rw [pow_one, hI₀_map, Ideal.mem_span_singleton]
      exact hx₀
    have hmem₀ : x₀ ∈ I₀ ^ 1 := (AdicCompletion.algebraMap_mem_map_pow_iff 1).mp hmem
    rwa [pow_one, Ideal.mem_span_singleton] at hmem₀
  have hFrob_surj_A : ∀ x : A, ∃ y : A, (p : A) ∣ x - y ^ p := by
    intro x
    obtain ⟨x₀, hx₀⟩ := hmodP_lift x
    obtain ⟨y₀, hy₀⟩ := hFrob_surj_A₀ x₀
    refine ⟨algebraMap A₀ A y₀, ?_⟩
    have hy₀' : (p : A) ∣ algebraMap A₀ A x₀ - (algebraMap A₀ A y₀) ^ p := by
      obtain ⟨c, hc⟩ := hy₀
      exact ⟨algebraMap A₀ A c, by rw [← map_pow, ← map_sub, hc, map_mul, map_natCast]⟩
    simpa only [sub_add_sub_cancel] using dvd_add hx₀ hy₀'
  have hFrob_inj_A : ∀ y : A, (p : A) ∣ y ^ p → π ∣ y := by
    intro y hy
    obtain ⟨y₀, ⟨z, hz⟩⟩ := hmodP_lift y
    have hy₀p : (p : A) ∣ algebraMap A₀ A (y₀ ^ p) := by
      rw [map_pow]
      have h1 : y = algebraMap A₀ A y₀ + (p : A) * z := by linear_combination hz
      have h2 : (p : A) ∣ (algebraMap A₀ A y₀ + (p : A) * z) ^ p - (algebraMap A₀ A y₀) ^ p := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
          map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
          zero_mul, add_zero, map_pow, sub_self]
      rw [← h1] at h2
      simpa only [sub_sub_cancel] using dvd_sub hy h2
    obtain ⟨c₀, hc₀⟩ := hFrob_inj_A₀ y₀ (hmodP_inj (y₀ ^ p) hy₀p)
    have hπ_dvd_p : π ∣ (p : A) := (dvd_pow_self π hp.out.ne_zero).trans ⟨(u⁻¹ : Aˣ), by
      rw [hπp, mul_comm (u : A), mul_assoc, Units.mul_inv, mul_one]⟩
    have hy_eq : y = π * algebraMap A₀ A c₀ + (p : A) * z := by
      rw [← map_mul, ← hc₀]
      linear_combination hz
    rw [hy_eq]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hπ_dvd_p _)
  exact ⟨hcomp_p, hp_reg_A, hπp, hFrob_surj_A, hFrob_inj_A⟩

/-- **Main Perfectoid Tower Theorem**: every complete regular local ring `R : Type u` of mixed
characteristic `(0, p)` with perfect residue field admits an `R`-algebra `A : Type u` which is:
- nontrivial, `p`-torsion-free, and integral perfectoid at `p`,
- contains a unit-multiple `p`-th root of `p` arising from `w : PreTilt A p`
  (`w.untilt ^ p = u * p`), and
- `p`-completely faithfully flat: `A ⧸ (p ^ N) A` is faithfully flat over `R ⧸ (p ^ N)` for every
  `N : ℕ`. -/
theorem exists_perfectoidTower_of_perfectResidueField {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] [CharZero R]
    [CharP (ResidueField R) p] [PerfectRing (ResidueField R) p] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Nontrivial A) (_ : Algebra R A)
      (_ : TauCeti.Perfectoid.IsIntegralPerfectoid p A)
      (_ : Fact ¬IsUnit (p : A)),
      IsSMulRegular A (p : A) ∧
      (∃ (w : PreTilt A p) (u : Aˣ), w.untilt ^ p = (u : A) * (p : A)) ∧
      (∀ N : ℕ, Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A))) := by
  let k := ResidueField R
  let W := WittVector p k
  obtain ⟨d, g, hg0, _, ⟨e₀⟩⟩ := exists_cohen_presentation p (R := R)
  let Q := MvPowerSeries (Fin d) W
  have hI0 : towerIdeal p g 0 = Ideal.span {(p : Q) - g} := by
    simp only [towerIdeal, pow_zero, MvPowerSeries.expand_one, AlgHom.id_apply]
    rfl
  let eR : R ≃+* TowerRing p g 0 := e₀.symm.trans (Ideal.quotEquivOfEq hI0.symm)
  let algStage (n : ℕ) : Algebra R (TowerRing p g n) :=
    ((towerMap p g (Nat.zero_le n)).comp eR.toRingHom).toAlgebra
  have hfree_stage (n : ℕ) : let _ := algStage n; Module.Free R (TowerRing p g n) := by
    let _ := algStage n
    let _ : Algebra (TowerRing p g 0) (TowerRing p g n) := (towerMap p g (Nat.zero_le n)).toAlgebra
    have hfree0 : Module.Free (TowerRing p g 0) (TowerRing p g n) := towerRing_free_zero p g n
    let b0 := Module.Free.chooseBasis (TowerRing p g 0) (TowerRing p g n)
    let e_lin : (Module.Free.ChooseBasisIndex (TowerRing p g 0) (TowerRing p g n) →₀ R) ≃ₗ[R]
        TowerRing p g n :=
      { toFun := fun c ↦ b0.repr.symm (c.mapRange eR (map_zero eR))
        invFun := fun x ↦ (b0.repr x).mapRange eR.symm (map_zero eR.symm)
        left_inv := fun c ↦ by
          dsimp only
          rw [LinearEquiv.apply_symm_apply]
          ext i
          simp
        right_inv := fun x ↦ by
          dsimp only
          have h1 : ((b0.repr x).mapRange eR.symm (map_zero eR.symm)).mapRange eR (map_zero eR) =
              b0.repr x := by
            ext i
            simp
          rw [h1, LinearEquiv.symm_apply_apply]
        map_add' := fun c₁ c₂ ↦ by
          rw [Finsupp.mapRange_add (map_add eR), map_add]
        map_smul' := fun r c ↦ by
          have h1 : (r • c).mapRange eR (map_zero eR) = eR r • c.mapRange eR (map_zero eR) := by
            ext i
            simp [map_mul]
          rw [h1, map_smul, RingHom.id_apply]
          rfl }
    exact Module.Free.of_equiv e_lin
  have hflat_stage (n : ℕ) : let _ := algStage n; Module.Flat R (TowerRing p g n) := by
    let _ := algStage n
    have := hfree_stage n
    infer_instance
  have hp_reg_stage (n : ℕ) : ∀ x : TowerRing p g n, (p : TowerRing p g n) * x = 0 → x = 0 := by
    let _ := algStage n
    have := hfree_stage n
    have hp_ne : (p : R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    let b := Module.Free.chooseBasis R (TowerRing p g n)
    intro x hx
    have hsmul : (p : R) • x = 0 := by
      rw [Algebra.smul_def, map_natCast]
      exact hx
    apply b.repr.injective
    ext i
    rw [map_zero, zero_apply]
    have hi : (p : R) * (b.repr x i) = 0 := by
      have h1 := congrArg (fun f ↦ f i) (map_smul b.repr (p : R) x)
      rw [hsmul, map_zero, zero_apply, smul_apply, smul_eq_mul] at h1
      exact h1.symm
    exact (mul_eq_zero.mp hi).resolve_left hp_ne
  have hds : DirectedSystem (TowerRing p g) (fun _ _ h ↦ towerMap p g h) :=
    towerMap_directedSystem p g
  let fAlg : ∀ {m n : ℕ}, m ≤ n →
      let _ := algStage m; let _ := algStage n
      TowerRing p g m →ₐ[R] TowerRing p g n := fun {m n} h ↦
    let _ := algStage m
    let _ := algStage n
    { toRingHom := towerMap p g h
      commutes' := fun r ↦ by
        change towerMap p g h (towerMap p g (Nat.zero_le m) (eR r)) =
          towerMap p g (Nat.zero_le n) (eR r)
        exact hds.map_map (Nat.zero_le m) h (eR r) }
  have hds_alg : DirectedSystem (TowerRing p g) (fun _ _ h ↦ fAlg h) :=
    { map_self := hds.map_self, map_map := hds.map_map }
  let A₀ : Type u := Ring.DirectLimit (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
  let _ : Algebra R A₀ := ringDirectLimitAlgebra (TowerRing p g) (fun _ _ h ↦ fAlg h)
  have hflat_A₀ : Module.Flat R A₀ := flat_ringDirectLimit (TowerRing p g) (fun _ _ h ↦ fAlg h)
  let stageToK (n : ℕ) : TowerRing p g n →+* k :=
    Ideal.Quotient.lift (towerIdeal p g n)
      (WittVector.constantCoeff.comp MvPowerSeries.constantCoeff)
      (fun f hf ↦ by
        rw [towerIdeal, Ideal.mem_span_singleton] at hf
        obtain ⟨q₀, rfl⟩ := hf
        simp only [RingHom.comp_apply, map_mul, map_sub, map_natCast,
          MvPowerSeries.constantCoeff_expand, hg0, map_zero, sub_zero, CharP.cast_eq_zero,
          zero_mul])
  have hstageToK_compat : ∀ (m n : ℕ) (h : m ≤ n) (x : TowerRing p g m),
      stageToK n (towerMap p g h x) = stageToK m x := by
    intro m n h x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [towerMap_mk]
    change WittVector.constantCoeff (MvPowerSeries.constantCoeff
        (MvPowerSeries.expand (p ^ (n - m)) _ f)) =
      WittVector.constantCoeff (MvPowerSeries.constantCoeff f)
    rw [MvPowerSeries.constantCoeff_expand]
  let A₀ToK : A₀ →+* k := Ring.DirectLimit.lift (TowerRing p g) (fun _ _ h ↦ towerMap p g h)
    k stageToK hstageToK_compat
  have hFF_A₀ : Module.FaithfullyFlat R A₀ := by
    refine ⟨fun 𝔪 h𝔪 htop ↦ ?_⟩
    have h𝔪_eq : 𝔪 = maximalIdeal R := IsLocalRing.eq_maximalIdeal h𝔪
    subst h𝔪_eq
    have h1_mem : (1 : A₀) ∈ (maximalIdeal R).map (algebraMap R A₀) := by
      have h1 : (1 : A₀) ∈ maximalIdeal R • (⊤ : Submodule R A₀) := htop.symm ▸ trivial
      rwa [Ideal.smul_top_eq_map] at h1
    have hker_le : (maximalIdeal R).map (algebraMap R A₀) ≤ RingHom.ker A₀ToK := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      have h0 : stageToK 0 (eR r) = 0 := by
        obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (eR r)
        rw [← hf]
        change (MvPowerSeries.constantCoeff f).coeff 0 = 0
        by_contra hc
        have huW : IsUnit (MvPowerSeries.constantCoeff f) :=
          WittVector.isUnit_of_coeff_zero_ne_zero _ hc
        have huQ : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr huW
        have hur : IsUnit r := by
          have hu0 : IsUnit (eR r) := hf ▸ huQ.map (Ideal.Quotient.mk (towerIdeal p g 0))
          simpa using hu0.map eR.symm
        exact ((mem_maximalIdeal r).mp hr) hur
      have hcomp : A₀ToK (algebraMap R A₀ r) = stageToK 0 (eR r) := by
        have halg : algebraMap R A₀ r =
            Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) 0
              (towerMap p g (Nat.zero_le 0) (eR r)) :=
          (ringDirectLimit_of_algebraMap (TowerRing p g) (fun _ _ h ↦ fAlg h) 0 r).symm
        rw [halg, hds.map_self]
        exact Ring.DirectLimit.lift_of _ _ _ _ _
      exact hcomp.trans h0
    have h1_zero : A₀ToK 1 = 0 := RingHom.mem_ker.mp (hker_le h1_mem)
    rw [map_one] at h1_zero
    exact one_ne_zero h1_zero
  have hp_reg_A₀ : ∀ x : A₀, (p : A₀) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨n, y, rfl⟩ := Ring.DirectLimit.exists_of x
    have hzero : Ring.DirectLimit.of (TowerRing p g) (fun _ _ h ↦ towerMap p g h) n
        ((p : TowerRing p g n) * y) = 0 := by
      simpa only [map_mul, map_natCast] using hx
    obtain ⟨m, hnm, hm⟩ := Ring.DirectLimit.of.zero_exact hzero
    have hm' : (p : TowerRing p g m) * towerMap p g hnm y = 0 := by
      simpa only [map_mul, map_natCast] using hm
    have hy0 : towerMap p g hnm y = 0 := hp_reg_stage m _ hm'
    rw [← Ring.DirectLimit.of_f (G := TowerRing p g) (f := fun _ _ h ↦ towerMap p g h) hnm y,
      hy0, map_zero]
  obtain ⟨π₀, u₀, hπ₀_pow, hFrob_surj_A₀, hFrob_inj_A₀⟩ := towerDirectLimit_frob_properties p g hg0
  let I₀ : Ideal A₀ := Ideal.span {(p : A₀)}
  have hI₀_fg : I₀.FG := Submodule.fg_span_singleton (p : A₀)
  let A : Type u := AdicCompletion I₀ A₀
  let _ : Algebra R A := ((algebraMap A₀ A).comp (algebraMap R A₀)).toAlgebra
  obtain ⟨hcomp_p, hp_reg_A, hπp, hFrob_surj_A, hFrob_inj_A⟩ :=
    adicCompletion_frob_of_pre p hp_reg_A₀ π₀ u₀ hπ₀_pow hFrob_surj_A₀ hFrob_inj_A₀
  have hquot_equiv (N : ℕ) :
      (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) ≃ₐ[R ⧸ Ideal.span {(p : R) ^ N}]
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) := by
    have hmapA : (Ideal.span {(p : R) ^ N}).map (algebraMap R A) =
        (I₀ ^ N).map (algebraMap A₀ A) := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow,
        Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
    have hmapA₀ : (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀) = I₀ ^ N := by
      rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow]
    let eRing : (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) ≃+*
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) :=
      ((Ideal.quotEquivOfEq hmapA).trans
        (AdicCompletion.quotientMapPowAlgEquiv hI₀_fg N).toRingEquiv).trans
        (Ideal.quotEquivOfEq hmapA₀.symm)
    refine AlgEquiv.ofCommutes eRing fun x ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.quotEquivOfEq hmapA₀.symm
        (AdicCompletion.quotientMapPowAlgEquiv hI₀_fg N
          (Ideal.Quotient.mk ((I₀ ^ N).map (algebraMap A₀ A))
            (AdicCompletion.of I₀ A₀ (algebraMap R A₀ r)))) =
      Ideal.Quotient.mk ((Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) (algebraMap R A₀ r)
    rw [AdicCompletion.quotientMapPowAlgEquiv_mk, AdicCompletion.evalₐ_of]
    rfl
  have hFF_quot (N : ℕ) :
      Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A)) := by
    have : Module.FaithfullyFlat (R ⧸ Ideal.span {(p : R) ^ N})
        (A₀ ⧸ (Ideal.span {(p : R) ^ N}).map (algebraMap R A₀)) :=
      faithfullyFlat_quotient_map (Ideal.span {(p : R) ^ N})
    exact Module.FaithfullyFlat.of_linearEquiv _ _ (hquot_equiv N).toLinearEquiv
  have hnt_A : Nontrivial A := by
    have : Nontrivial (A₀ ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A₀)) := by
      have hp_ker : (Ideal.span {(p : R) ^ 1}).map (algebraMap R A₀) ≤ RingHom.ker A₀ToK := by
        rw [Ideal.map_span, Set.image_singleton, pow_one, map_natCast]
        exact (Ideal.span_singleton_le_iff_mem _).mpr
          (by rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero])
      let gK := Ideal.Quotient.lift _ A₀ToK (fun _ h ↦ RingHom.mem_ker.mp (hp_ker h))
      exact ⟨0, 1, fun h01 ↦
        (one_ne_zero : (1 : k) ≠ 0) (by simpa [gK] using congrArg gK h01.symm)⟩
    have hnt_Ap : Nontrivial (A ⧸ (Ideal.span {(p : R) ^ 1}).map (algebraMap R A)) :=
      (hquot_equiv 1).toEquiv.nontrivial
    obtain ⟨x, y, hxy⟩ := hnt_Ap.exists_pair_ne
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨a, b, fun hab ↦ hxy (congrArg _ hab)⟩
  obtain ⟨hPerf_A, hFact_A, w, u', hwp⟩ :=
    isIntegralPerfectoid_of_frobenius_bijective hp_reg_A (algebraMap A₀ A π₀)
      (Units.map (algebraMap A₀ A).toMonoidHom u₀) hπp hFrob_surj_A hFrob_inj_A
  have hsmul_reg : IsSMulRegular A (p : A) := fun a b hab ↦ by
    dsimp only at hab
    exact sub_eq_zero.mp (hp_reg_A (a - b) (by
      rw [mul_sub, ← smul_eq_mul, ← smul_eq_mul, hab, sub_self]))
  exact ⟨A, inferInstance, hnt_A, inferInstance, hPerf_A, hFact_A, hsmul_reg,
    ⟨w, u', hwp⟩, hFF_quot⟩

end PerfectoidTowerConstructions

end DirectSummand
