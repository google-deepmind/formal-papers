module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeZetaAux
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.ConjAverage
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Periods
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.Analysis.Analytic.Order
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Frobenius.FixedField.Inertia
import TauCeti.NumberTheory.NumberField.Frobenius.Tower
import TauCeti.NumberTheory.RamificationInertia.DoubleCoset.Invariant.DecompositionOrbits
import TauCeti.RepresentationTheory.Induction.Brauer.Induction
import TauCeti.RepresentationTheory.Induction.Monomial
import TauCeti.RepresentationTheory.Induction.Spanning
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Brauer Monomial Induction and Subgroup Artin–Hecke `L`-Function Orders

Under standard Lean axioms, analytic and representation-theoretic foundations for Heilbronn's
character theory and
Heilbronn–Stark descent.

For a finite Galois extension `L / F` of number fields, every subgroup `H ≤ Gal(L/F)` and linear
character `χ : H →* ℂˣ` yields a primitive abelian Hecke `L`-function `subCharL F L H χ` over
the fixed field `L^H` with vanishing order `subCharOrd F L β₁ H χ` at `(β₁ : ℂ)`. At every
unramified prime `𝔭` of `F`, the local logarithmic Euler factors match the Frobenius power sum of
the induced character `Ind_H^G χ`. By analytic continuation on `ℂ \ {1}`, any `ℤ`-linear character
relation `∑ c(H, χ) · Ind_H^G χ = 0` forces `∑ c(H, χ) · subCharOrd F L β₁ H χ = 0`, and
conjugation symmetry gives `subCharOrd F L β₁ H χ⁻¹ = subCharOrd F L β₁ H χ`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain _root_.NumberField Set
open scoped BigOperators NumberField Pointwise Topology

namespace TauCeti.LFunctions

/-! ### 1. Analytic and Representation-Theoretic Helpers -/

section AnalyticHelpers

theorem isPreconnected_compl_one : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 1).isPreconnected

private theorem analyticOnNhd_conj_comp_conj {f : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U)
    (hUsym : ∀ z ∈ U, (starRingEnd ℂ) z ∈ U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) U := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) U := by
    intro z hz
    have hfz : DifferentiableAt ℂ f ((starRingEnd ℂ) z) := (hf _ (hUsym z hz)).differentiableAt
    simpa only [Function.comp_def, Complex.conj_conj] using
      (hfz.conj_conj).differentiableWithinAt
  exact hdiff.analyticOnNhd hUo

private theorem analyticAt_conj_comp_conj {f : ℂ → ℂ} {β : ℝ} (hf : AnalyticAt ℂ f (β : ℂ)) :
    AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) (β : ℂ) := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hsym : ∀ z ∈ Metric.ball (β : ℂ) r, (starRingEnd ℂ) z ∈ Metric.ball (β : ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [← Complex.conj_ofReal β, Complex.dist_conj_conj]
    exact hz
  have hana : AnalyticOnNhd ℂ f (Metric.ball (β : ℂ) r) := fun z hz ↦
    hball (Metric.mem_ball.mp hz)
  exact analyticOnNhd_conj_comp_conj Metric.isOpen_ball hsym hana (β : ℂ) (Metric.mem_ball_self hr0)

private theorem analyticOrderNatAt_conj_comp_conj_ofReal {f : ℂ → ℂ} {β : ℝ}
    (hf : AnalyticAt ℂ f (β : ℂ)) (hne : analyticOrderAt f (β : ℂ) ≠ ⊤) :
    analyticOrderNatAt (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) (β : ℂ) =
      analyticOrderNatAt f (β : ℂ) := by
  set n : ℕ := analyticOrderNatAt f (β : ℂ)
  have hcast : analyticOrderAt f (β : ℂ) = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt hne).symm
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hcast
  have hconj_ev : (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) =ᶠ[𝓝 (β : ℂ)]
      fun z ↦ (z - (β : ℂ)) ^ n • (starRingEnd ℂ) (g ((starRingEnd ℂ) z)) := by
    have hcont : ContinuousAt (starRingEnd ℂ) (β : ℂ) := Complex.continuous_conj.continuousAt
    have hpre : ∀ᶠ z in 𝓝 (β : ℂ), f ((starRingEnd ℂ) z) =
        ((starRingEnd ℂ) z - (β : ℂ)) ^ n • g ((starRingEnd ℂ) z) :=
      hcont.eventually (by simpa only [Complex.conj_ofReal] using hfg)
    filter_upwards [hpre] with z hz
    rw [hz, smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj, Complex.conj_ofReal,
      smul_eq_mul]
  have hord : analyticOrderAt (fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))) (β : ℂ) =
      (n : ℕ∞) :=
    (analyticAt_conj_comp_conj hf).analyticOrderAt_eq_natCast.mpr
      ⟨fun z ↦ (starRingEnd ℂ) (g ((starRingEnd ℂ) z)), analyticAt_conj_comp_conj hg,
        by simpa only [Complex.conj_ofReal, map_ne_zero] using hg0, hconj_ev⟩
  simp [analyticOrderNatAt, hord]

theorem analyticOrderAt_ne_top_of_apply_two_ne_zero {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f {(1 : ℂ)}ᶜ) (h2 : f 2 ≠ 0) {β : ℝ} (hβ1 : β < 1) :
    analyticOrderAt f (β : ℂ) ≠ ⊤ := by
  intro htop
  have hβne1 : (β : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  have hev : f =ᶠ[𝓝 (β : ℂ)] 0 := analyticOrderAt_eq_top.mp htop
  exact h2 (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_compl_one
    hβne1 hev (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ))

private theorem analyticOrderAt_finsetProd_ne_top {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (z₀ : ℂ) (hA : ∀ i ∈ s, AnalyticAt ℂ (F i) z₀)
    (hT : ∀ i ∈ s, analyticOrderAt (F i) z₀ ≠ ⊤) :
    analyticOrderAt (fun z ↦ ∏ i ∈ s, F i z) z₀ ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) z₀ = 0 :=
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    simp [h1]
  | insert a s ha ih =>
    have hfun : (fun z ↦ ∏ i ∈ insert a s, F i z) = F a * (fun z ↦ ∏ i ∈ s, F i z) := by
      ext z; simp [Finset.prod_insert ha]
    rw [hfun, analyticOrderAt_mul (hA a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_prod s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))]
    exact WithTop.add_ne_top.mpr ⟨hT a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))⟩

theorem analyticOrderNatAt_finsetProd {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (z₀ : ℂ) (hA : ∀ i ∈ s, AnalyticAt ℂ (F i) z₀)
    (hT : ∀ i ∈ s, analyticOrderAt (F i) z₀ ≠ ⊤) :
    analyticOrderNatAt (fun z ↦ ∏ i ∈ s, F i z) z₀ = ∑ i ∈ s, analyticOrderNatAt (F i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [analyticOrderNatAt]
  | insert a s ha ih =>
    have hA_a : AnalyticAt ℂ (F a) z₀ := hA a (Finset.mem_insert_self a s)
    have hA_s : AnalyticAt ℂ (fun z ↦ ∏ i ∈ s, F i z) z₀ :=
      Finset.analyticAt_fun_prod s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hT_a : analyticOrderAt (F a) z₀ ≠ ⊤ := hT a (Finset.mem_insert_self a s)
    have hT_s : analyticOrderAt (fun z ↦ ∏ i ∈ s, F i z) z₀ ≠ ⊤ :=
      analyticOrderAt_finsetProd_ne_top s F z₀
        (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))
    have hmul := analyticOrderNatAt_mul (f := F a) (g := fun z ↦ ∏ i ∈ s, F i z)
      hA_a hA_s hT_a hT_s
    have hfun_ins : (fun z ↦ ∏ i ∈ insert a s, F i z) = F a * (fun z ↦ ∏ i ∈ s, F i z) := by
      ext z; simp [Finset.prod_insert ha]
    rw [hfun_ins, hmul, Finset.sum_insert ha,
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi))]

private theorem analyticOrderNatAt_pow {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (hT : analyticOrderAt f z₀ ≠ ⊤) (k : ℕ) :
    analyticOrderNatAt (fun z ↦ (f z) ^ k) z₀ = k * analyticOrderNatAt f z₀ := by
  have hfun : (fun z ↦ (f z) ^ k) = f ^ k := rfl
  rw [hfun, analyticOrderNatAt, analyticOrderAt_pow hf, analyticOrderNatAt]
  cases h : analyticOrderAt f z₀ with
  | top => exact absurd h hT
  | coe n => rw [nsmul_eq_mul, ← Nat.cast_mul]; simp

private theorem norm_absNorm_cpow_neg_lt_one {K : Type} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h1 : (1 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) :=
    Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm P)
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans h1), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_lt_zero.mpr hs)

end AnalyticHelpers

section RepresentationHelpers

theorem norm_monoidHom_units_eq_one {H : Type*} [Group H] [Finite H]
    (χ : H →* ℂˣ) (h : H) : ‖(χ h : ℂ)‖ = 1 := by
  have hpos : 0 < orderOf h := (isOfFinOrder_of_finite h).orderOf_pos
  have hpow : (χ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hnorm : ‖(χ h : ℂ)‖ ^ orderOf h = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm

private theorem star_monoidHom_units_eq_inv {H : Type*} [Group H] [Finite H]
    (χ : H →* ℂˣ) (h : H) : (starRingEnd ℂ) (χ h : ℂ) = ((χ⁻¹ h : ℂˣ) : ℂ) := by
  have hsq : Complex.normSq (χ h : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_monoidHom_units_eq_one χ h, one_pow]
  have hinv : (χ h : ℂ)⁻¹ = (starRingEnd ℂ) (χ h : ℂ) := by
    simp [Complex.inv_def, hsq]
  simpa [MonoidHom.inv_apply] using hinv.symm

theorem sum_monoidHom_units_eq_zero_of_ne_one {H : Type*} [Group H] [Fintype H]
    {χ : H →* ℂˣ} (hχ : χ ≠ 1) : ∑ h : H, (χ h : ℂ) = 0 := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, (χ h₀ : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext fun h ↦ Units.ext (hall h))
  have hmul : (χ h₀ : ℂ) * ∑ h : H, (χ h : ℂ) = ∑ h : H, (χ h : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ fun h ↦ ?_
    simp [map_mul]
  have hsub : ((χ h₀ : ℂ) - 1) * ∑ h : H, (χ h : ℂ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hh₀)

theorem exists_monoidHom_of_mem_irreducibleCharacters_deg_one {G : Type} [Group G]
    {f : G → ℂ} (hf : f ∈ TauCeti.irreducibleCharacters ℂ G) (h1 : f 1 = 1) :
    ∃ χ : G →* ℂˣ, ∀ g, f g = (χ g : ℂ) := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hf
  have hn : n = 1 := by
    have hchar1 : ρ.character 1 = (n : ℂ) := by
      rw [Representation.char_one, Module.finrank_fin_fun]
    exact Nat.cast_injective (R := ℂ) (hchar1.symm.trans (h1.trans Nat.cast_one.symm))
  subst hn
  have hcomm : ∀ g h : G, Commute (ρ g) (ρ h) := by
    intro g h
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hlin (A : Module.End ℂ (Fin 1 → ℂ)) (w : Fin 1 → ℂ) :
        A w 0 = w 0 * A (Pi.single 0 1) 0 := by
      conv_lhs =>
        rw [show w = w 0 • Pi.single (0 : Fin 1) (1 : ℂ) from funext fun j ↦ by
          rw [Subsingleton.elim j 0]; simp]
      simp [smul_eq_mul]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hlin (ρ g) ((ρ h) v), hlin (ρ h) v,
      hlin (ρ h) ((ρ g) v), hlin (ρ g) v]
    ring
  have hrep : Representation.IsIrreducible (FDRep.of ρ).ρ := by
    simpa only [FDRep.of_ρ'] using hρ
  have hsimp : CategoryTheory.Simple (FDRep.of ρ) := FDRep.simple_of_isIrreducible _
  obtain ⟨χ, hχ⟩ := FDRep.exists_character_eq_of_commute (FDRep.of ρ) hcomm
  exact ⟨χ, fun g ↦ congrFun hχ g⟩

/-- Additive homomorphism sending a formal `ℤ`-combination of pairs `(H, χ)` to the corresponding
`ℤ`-linear combination of monomial induced characters `Ind_H^G χ : G → ℂ`. -/
def monomialIndHom (G : Type) [Group G] [Finite G] :
    ((Σ H : Subgroup G, H →* ℂˣ) →₀ ℤ) →+ (G → ℂ) :=
  (Finsupp.linearCombination ℤ
    (fun p : (Σ H : Subgroup G, H →* ℂˣ) ↦
      Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ)))).toAddMonoidHom

theorem monomialIndHom_apply (G : Type) [Group G] [Finite G]
    (c : (Σ H : Subgroup G, H →* ℂˣ) →₀ ℤ) (g : G) :
    monomialIndHom G c g =
      ∑ p ∈ c.support, (c p : ℂ) * Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ)) g := by
  change (Finsupp.linearCombination ℤ
    (fun p : (Σ H : Subgroup G, H →* ℂˣ) ↦
      Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))) c) g = _
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, zsmul_eq_mul,
    Pi.mul_apply, Pi.intCast_apply]

@[simp]
theorem monomialIndHom_single (G : Type) [Group G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂˣ) :
    monomialIndHom G (Finsupp.single ⟨H, χ⟩ 1) = Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) := by
  simp [monomialIndHom]

/-- **Brauer monomial induction**: every complex virtual character of a finite group `G` is a
`ℤ`-linear combination of characters induced from linear characters of subgroups. -/
theorem mem_range_monomialIndHom_of_mem_virtualCharacters {G : Type} [Group G]
    [Finite G] {f : G → ℂ} (hf : f ∈ TauCeti.virtualCharacters ℂ G) :
    f ∈ (monomialIndHom G).range := by
  have hle : TauCeti.virtualCharacters ℂ G ≤ (monomialIndHom G).range := by
    rw [← TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary,
      TauCeti.ClassFunction.indVirtualCharacters_eq_indCharacterSpanInt
        (fun E _ ↦ isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
    refine TauCeti.ClassFunction.indCharacterSpanInt_le_iff.mpr fun E hE d ρ hρ ↦ ?_
    have hnil : Group.IsNilpotent E := hE.isNilpotent
    have hirr : Representation.IsIrreducible (FDRep.of ρ).ρ := by
      simpa only [FDRep.of_ρ'] using hρ
    have hsimp : CategoryTheory.Simple (FDRep.of ρ) := FDRep.simple_of_isIrreducible _
    obtain ⟨D, χ, hχ⟩ := (FDRep.of ρ).exists_character_eq_indClassFun_of_isNilpotent
    obtain ⟨H, hHE, rfl⟩ : ∃ H ≤ E, H.subgroupOf E = D :=
      ⟨D.map E.subtype, Subgroup.map_subtype_le D,
        Subgroup.comap_map_eq_self_of_injective E.subtype_injective D⟩
    let ψ : H →* ℂˣ := χ.comp (Subgroup.subgroupOfEquivOfLe hHE).symm.toMonoidHom
    refine ⟨Finsupp.single ⟨H, ψ⟩ 1, ?_⟩
    rw [monomialIndHom_single]
    have hρχ : ((TauCeti.ClassFunction.ofCharacter ρ : TauCeti.ClassFunction ℂ E) : E → ℂ) =
        (FDRep.of ρ).character := funext fun g ↦ by simp
    have hInd : ((Subgroup.indClassFunction E (TauCeti.ClassFunction.ofCharacter ρ) :
        TauCeti.ClassFunction ℂ G) : G → ℂ) =
        Subgroup.indClassFun E (TauCeti.ClassFunction.ofCharacter ρ) :=
      funext (Subgroup.indClassFunction_apply E (TauCeti.ClassFunction.ofCharacter ρ))
    rw [hInd, hρχ, hχ]
    symm
    convert Subgroup.indClassFun_indClassFun_subgroupOf H hHE
      (TauCeti.ClassFunction.mem_iff.mp (MonoidHom.comp_mem_classFunction ψ Units.val)) using 1
    simp [ψ]
  exact hle hf

/-- A linear character `χ : H →* ℂˣ` viewed as a class function on `H`. -/
def linearClassFunction {H : Type*} [Group H] (χ : H →* ℂˣ) : TauCeti.ClassFunction ℂ H :=
  ⟨fun h ↦ (χ h : ℂ), MonoidHom.comp_mem_classFunction χ Units.val⟩

@[simp]
theorem linearClassFunction_apply {H : Type*} [Group H] (χ : H →* ℂˣ) (h : H) :
    (linearClassFunction χ : H → ℂ) h = (χ h : ℂ) := (rfl)

theorem indClassFun_linear_mem_virtualCharacters {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂˣ) :
    Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) ∈ TauCeti.virtualCharacters ℂ G := by
  have heq : Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) =
      (TauCeti.indFDRep (FDRep.ofLinearCharacter χ)).character := by
    rw [← Subgroup.indClassFun_ofFDRep_character]
    congr 1
    exact funext fun h ↦ (FDRep.char_ofLinearCharacter χ h).symm
  rw [heq]
  exact TauCeti.character_mem_virtualCharacters _

private theorem star_indClassFun_linear {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    (starRingEnd ℂ) (Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) g) =
      Subgroup.indClassFun H (fun h ↦ ((χ⁻¹ h : ℂˣ) : ℂ)) g := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  rw [Subgroup.indClassFun_apply, Subgroup.indClassFun_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with hmem
  · exact star_monoidHom_units_eq_inv χ ⟨_, hmem⟩
  · exact map_zero (starRingEnd ℂ)

end RepresentationHelpers

/-! ### 2. Subgroup Linear-Character `L`-Functions and Euler-Factor Dictionary -/

section SubCharL

variable (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- Transport of a linear character `χ : H →* ℂˣ` along `H ≃* Gal(L/L^H)`. -/
private def subCharLift (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    Gal(L/IntermediateField.fixedField H) →* ℂˣ :=
  χ.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom

/-- The abelian intermediate field `E_χ = L^{ker χ}` over `K_H = L^H`. -/
private def subCharField (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    IntermediateField (IntermediateField.fixedField H) L :=
  IntermediateField.fixedField (subCharLift F L H χ).ker

private instance instIsGaloisFixedField (H : Subgroup Gal(L/F)) :
    IsGalois (IntermediateField.fixedField H) L :=
  IsGalois.of_fixed_field L H

private instance instIsGaloisSubCharField (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    IsGalois (IntermediateField.fixedField H) (subCharField F L H χ) :=
  IsGalois.of_fixedField_normal_subgroup (subCharLift F L H χ).ker

/-- The faithful descended character `Gal(E_χ/L^H) →* ℂˣ` attached to `χ : H →* ℂˣ`. -/
private def subCharDescend (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    Gal(subCharField F L H χ/IntermediateField.fixedField H) →* ℂˣ :=
  (AlgEquiv.restrictNormalHom (subCharField F L H χ)).liftOfSurjective
    (AlgEquiv.restrictNormalHom_surjective L) ⟨subCharLift F L H χ, by
      rw [IntermediateField.restrictNormalHom_ker, subCharField,
        IntermediateField.fixingSubgroup_fixedField]⟩

private theorem subCharDescend_restrictNormalHom (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    (τ : Gal(L/IntermediateField.fixedField H)) :
    subCharDescend F L H χ (AlgEquiv.restrictNormalHom (subCharField F L H χ) τ) =
      subCharLift F L H χ τ := by
  have hcomp : (subCharDescend F L H χ).comp
      (AlgEquiv.restrictNormalHom (subCharField F L H χ)) = subCharLift F L H χ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  exact DFunLike.congr_fun hcomp τ

private theorem subCharDescend_injective (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    Function.Injective (subCharDescend F L H χ) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  rw [MonoidHom.mem_ker, subCharDescend_restrictNormalHom] at hσ
  exact MonoidHom.mem_ker.mp <| by
    rw [IntermediateField.restrictNormalHom_ker, subCharField,
      IntermediateField.fixingSubgroup_fixedField]
    exact MonoidHom.mem_ker.mpr hσ

private instance instIsAbelianGaloisSubCharField (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    IsAbelianGalois (IntermediateField.fixedField H) (subCharField F L H χ) where
  is_comm := ⟨fun σ τ ↦ subCharDescend_injective F L H χ (by simp [mul_comm])⟩

private theorem subCharDescend_eq_one_iff (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharDescend F L H χ = 1 ↔ χ = 1 := by
  constructor
  · intro h1
    apply MonoidHom.ext
    intro h
    have heq := subCharDescend_restrictNormalHom F L H χ
      (IntermediateField.subgroupEquivAlgEquiv H h)
    rw [h1, MonoidHom.one_apply, subCharLift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] at heq
    exact heq.symm
  · rintro rfl
    apply MonoidHom.ext
    intro σ
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    rw [subCharDescend_restrictNormalHom, subCharLift, MonoidHom.one_comp, MonoidHom.one_apply,
      MonoidHom.one_apply]

/-- The primitive Hecke unitary ideal weight attached to `(H, χ)` over `L^H`. -/
private def subCharUnitaryWeight (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    TauCeti.UnitaryIdealWeight (IntermediateField.fixedField H) :=
  (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
    (subCharField F L H χ) (subCharDescend F L H χ)).character.toUnitaryIdealWeight

/-- The primitive Hecke multiplicative ideal weight attached to `(H, χ)` over `L^H`. -/
private def subCharWeight (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    TauCeti.MultiplicativeIdealWeight (IntermediateField.fixedField H) :=
  (subCharUnitaryWeight F L H χ).val

private theorem subCharWeight_eq (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharWeight F L H χ =
      (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
        (subCharField F L H χ) (subCharDescend F L H χ)).character.toMultiplicativeIdealWeight :=
  GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight _

/-- **Canonical primitive Hecke `L`-function attached to a subgroup linear character**:
for `H ≤ Gal(L/F)` and `χ : H →* ℂˣ`, `subCharL F L H χ` is the primitive abelian Hecke
`L`-function over `L^H` of the faithful descended character `Gal(L^{ker χ} / L^H) →* ℂˣ`. -/
def subCharL (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) : ℂ → ℂ :=
  abelianHeckeL (IntermediateField.fixedField H) (subCharField F L H χ) (subCharDescend F L H χ)

@[simp]
theorem subCharL_one (H : Subgroup Gal(L/F)) :
    subCharL F L H 1 = dedekindZetaC (IntermediateField.fixedField H) := by
  change abelianHeckeL _ _ (subCharDescend F L H 1) = _
  rw [(subCharDescend_eq_one_iff F L H 1).mpr rfl, abelianHeckeL_one]

/-- Analytic vanishing order of `subCharL F L H χ` at `(β₁ : ℂ)`. -/
def subCharOrd (β₁ : ℝ) (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) : ℕ :=
  analyticOrderNatAt (subCharL F L H χ) (β₁ : ℂ)

theorem subCharOrd_def (β₁ : ℝ) (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharOrd F L β₁ H χ = analyticOrderNatAt (subCharL F L H χ) (β₁ : ℂ) := (rfl)

@[simp]
theorem subCharOrd_one (β₁ : ℝ) (H : Subgroup Gal(L/F)) :
    subCharOrd F L β₁ H 1 = analyticOrderNatAt (dedekindZetaC (IntermediateField.fixedField H))
      (β₁ : ℂ) := by
  rw [subCharOrd_def, subCharL_one]

theorem subCharL_eq_abelianHeckeL_of_isAbelianGalois (H : Subgroup Gal(L/F))
    [IsAbelianGalois (IntermediateField.fixedField H) L] (χ : H →* ℂˣ) :
    subCharL F L H χ =
      abelianHeckeL (IntermediateField.fixedField H) L
        (χ.comp (IntermediateField.subgroupEquivAlgEquiv H).symm.toMonoidHom) := by
  set K_H := IntermediateField.fixedField H
  change abelianHeckeL K_H (subCharField F L H χ) (subCharDescend F L H χ) =
    abelianHeckeL K_H L (subCharLift F L H χ)
  rw [abelianHeckeL_def, abelianHeckeL_def]
  have hcomp : (subCharDescend F L H χ).comp
      ((subCharField F L H χ).val.restrictNormalHom) = subCharLift F L H χ := by
    apply MonoidHom.ext
    intro τ
    rw [MonoidHom.comp_apply, IntermediateField.restrictNormalHom_val,
      subCharDescend_restrictNormalHom]
  have hprim := ClassFieldTheory.primitiveArtinCharacter_comp_restrictNormalHom K_H L
    (subCharField F L H χ).val (subCharDescend F L H χ)
  rw [hcomp] at hprim
  rw [hprim]

theorem subCharL_analyticOnNhd
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    AnalyticOnNhd ℂ (subCharL F L H χ) {(1 : ℂ)}ᶜ := by
  by_cases hχ : χ = 1
  · subst hχ; rw [subCharL_one]; exact hζ_ana _
  · have hne : (ClassFieldTheory.primitiveArtinCharacter (IntermediateField.fixedField H)
        (subCharField F L H χ) (subCharDescend F L H χ)).character ≠ 1 :=
      mt (ClassFieldTheory.character_primitiveArtinCharacter_eq_one_iff _ _).mp
        (mt (subCharDescend_eq_one_iff F L H χ).mp hχ)
    intro z _
    change AnalyticAt ℂ (abelianHeckeL _ _ _) z
    rw [abelianHeckeL_def]
    exact (hL_diff hne).analyticAt z

private theorem subCharL_eq_LSeries
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    subCharL F L H χ s =
      LSeries (TauCeti.normCoeff (IntermediateField.fixedField H)
        (subCharWeight F L H χ).toIdealArithmeticFunction) s := by
  change abelianHeckeL _ _ _ s = _
  rw [abelianHeckeL_def, hL_eq _ hs,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
  rfl

/-! #### 2a. Frobenius-on-cosets identity at an unramified prime -/

private theorem pow_mem_iff_inertiaDeg_dvd {H : Subgroup Gal(L/F)} {Q : Ideal (𝓞 L)} [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 F) Q] {φ : Gal(L/F)} (hφ : IsArithFrobAt (𝓞 F) φ Q) (m : ℕ) :
    φ ^ m ∈ H ↔ (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 F) ∣ m := by
  set f := (Q.under (𝓞 ↥(IntermediateField.fixedField H))).inertiaDeg (𝓞 F)
  have hleast : IsLeast {n : ℕ | 0 < n ∧ φ ^ n ∈ H} f :=
    Ideal.isLeast_pow_mem_inertiaDeg_under_fixedField Q H hφ
  have hfpos : 0 < f := hleast.1.1
  have hfmem : φ ^ f ∈ H := hleast.1.2
  constructor
  · intro hm
    have hrem : φ ^ (m % f) ∈ H := by
      have hdiv : φ ^ (f * (m / f)) ∈ H := by rw [pow_mul]; exact H.pow_mem hfmem _
      have heq : φ ^ (m % f) = (φ ^ (f * (m / f)))⁻¹ * φ ^ m := by
        rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.div_add_mod]
      rw [heq]
      exact H.mul_mem (H.inv_mem hdiv) hm
    by_contra hndvd
    have hrpos : 0 < m % f := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hle : f ≤ m % f := hleast.2 ⟨hrpos, hrem⟩
    exact absurd hle (not_le.mpr (Nat.mod_lt m hfpos))
  · rintro ⟨r, rfl⟩
    rw [pow_mul]
    exact H.pow_mem hfmem r

private theorem subCharWeight_under_eq_apply_pow {H : Subgroup Gal(L/F)} (χ : H →* ℂˣ)
    {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQne : Q ≠ ⊥) [Algebra.IsUnramifiedAt (𝓞 F) Q]
    {φ : Gal(L/F)} (hφ : IsArithFrobAt (𝓞 F) φ Q)
    {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H))} (h𝔮 : Q.under _ = 𝔮)
    (hmem : φ ^ (𝔮.inertiaDeg (𝓞 F)) ∈ H) :
    subCharWeight F L H χ 𝔮 = (χ ⟨φ ^ (𝔮.inertiaDeg (𝓞 F)), hmem⟩ : ℂ) := by
  subst h𝔮
  set K_H := IntermediateField.fixedField H
  set E := subCharField F L H χ
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  let _ : IsScalarTower K_H E L := E.isScalarTower_mid'
  let _ : Algebra.IsUnramifiedAt (𝓞 K_H) Q := Algebra.IsUnramifiedAt.of_restrictScalars (𝓞 F) Q
  let _ : Algebra.IsUnramifiedAt (𝓞 K_H) (Q.under (𝓞 E)) :=
    Algebra.IsUnramifiedAt.of_liesOver (𝓞 K_H) (Q.under (𝓞 E)) Q
  let τ : Gal(L/K_H) :=
    IntermediateField.subgroupEquivAlgEquiv H ⟨φ ^ (Q.under (𝓞 K_H)).inertiaDeg (𝓞 F), hmem⟩
  have hτ_res : AlgEquiv.restrictScalars F τ = φ ^ (Q.under (𝓞 K_H)).inertiaDeg (𝓞 F) := by
    ext x; exact Subgroup.coe_subgroupEquivAlgEquiv H _ x
  have hτ : IsArithFrobAt (𝓞 K_H) τ Q :=
    (NumberField.isArithFrobAt_iff_restrictScalars_eq_pow_inertiaDeg hφ τ).mpr hτ_res
  have hτE : IsArithFrobAt (𝓞 K_H) (AlgEquiv.restrictNormalHom E τ) (Q.under (𝓞 E)) :=
    hτ.restrictNormal
  let 𝔮P : HeightOneSpectrum (𝓞 K_H) := ⟨Q.under (𝓞 K_H), inferInstance, Ideal.under_ne_bot _ hQne⟩
  let QE : HeightOneSpectrum (𝓞 E) := ⟨Q.under (𝓞 E), inferInstance, Ideal.under_ne_bot _ hQne⟩
  have hQE_over : QE.asIdeal.LiesOver 𝔮P.asIdeal := ⟨by simp [QE, 𝔮P, Ideal.under_under]⟩
  have hIbot : QE.asIdeal.inertia Gal(E/K_H) ≤ (subCharDescend F L H χ).ker := by
    rw [(Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := K_H) QE.asIdeal).mp inferInstance]
    exact bot_le
  have hw := ClassFieldTheory.primitiveArtinCharacter_weight_apply_of_inertia_le (K := K_H) (L := E)
    (subCharDescend F L H χ) (𝔭 := 𝔮P) QE hIbot hτE
  rw [subCharWeight_eq]
  change (ClassFieldTheory.primitiveArtinCharacter K_H E
      (subCharDescend F L H χ)).character.toMultiplicativeIdealWeight 𝔮P.asIdeal = _
  rw [hw, subCharDescend_restrictNormalHom, subCharLift, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

private theorem indClassFun_apply_pow_eq_sum_primesOver
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L)
    (Q₀ : HeightOneSpectrum (𝓞 L)) [Q₀.asIdeal.LiesOver 𝔭.asIdeal]
    {σ : Gal(L/F)} (hσ : IsArithFrobAt (𝓞 F) σ Q₀.asIdeal) (m : ℕ) :
    Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (σ ^ m) =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 ↥(IntermediateField.fixedField H)),
        if 𝔮.inertiaDeg (𝓞 F) ∣ m then
          (𝔮.inertiaDeg (𝓞 F) : ℂ) * (subCharWeight F L H χ 𝔮) ^ (m / 𝔮.inertiaDeg (𝓞 F))
        else 0 := by
  classical
  set K_H := IntermediateField.fixedField H
  let _ : IsScalarTower F K_H L := K_H.isScalarTower_mid'
  let _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let _ : Q₀.asIdeal.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q₀.asIdeal 𝔭.asIdeal
  have hur : ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal],
      Algebra.IsUnramifiedAt (𝓞 F) Q := by
    rw [NumberField.Chebotarev.mem_ramifiedPrimes_iff, not_not] at h𝔭
    exact h𝔭
  let _ : Algebra.IsUnramifiedAt (𝓞 F) Q₀.asIdeal := hur Q₀.asIdeal
  let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  let _ : Fintype (𝔭.asIdeal.primesOver (𝓞 K_H)) := Fintype.ofFinite _
  let Φ : Gal(L/F) ⧸ H → 𝔭.asIdeal.primesOver (𝓞 K_H) :=
    Ideal.primesOverOfCoset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H)
  rw [Subgroup.indClassFun_apply]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Gal(L/F) ⧸ H)))
    (t := (Finset.univ : Finset (𝔭.asIdeal.primesOver (𝓞 K_H))))
    (g := Φ) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun t ↦ if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
      (χ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0)
  rw [← hfib]
  have hsum_eq :
      (∑ 𝔮 : 𝔭.asIdeal.primesOver (𝓞 K_H),
          ∑ t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮),
            if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
              (χ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0) =
        ∑ 𝔮 : 𝔭.asIdeal.primesOver (𝓞 K_H),
          if 𝔮.val.inertiaDeg (𝓞 F) ∣ m then
            (𝔮.val.inertiaDeg (𝓞 F) : ℂ) *
              (subCharWeight F L H χ 𝔮.val) ^ (m / 𝔮.val.inertiaDeg (𝓞 F))
          else 0 := by
    refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    obtain ⟨t₀, ht₀⟩ := Ideal.primesOverOfCoset_surjective 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) 𝔮
    have hcard_fib : (Finset.univ.filter (fun t ↦ Φ t = 𝔮)).card = 𝔮.val.inertiaDeg (𝓞 F) := by
      have hset : (Finset.univ.filter (fun t ↦ Φ t = 𝔮) : Set (Gal(L/F) ⧸ H)) =
          MulAction.orbit (MulAction.stabilizer Gal(L/F) Q₀.asIdeal) t₀ := by
        ext t
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ← ht₀]
        exact Ideal.primesOverOfCoset_eq_iff 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t t₀
      have hncard := Ideal.card_orbit_stabilizer_coset 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) t₀
      rw [ht₀] at hncard
      have hram1 : 𝔮.val.ramificationIdx (𝓞 F) = 1 := by
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective t₀
        have h𝔮x : 𝔮.val = (x⁻¹ • Q₀.asIdeal).under (𝓞 K_H) := by
          rw [← ht₀, ← hx, Ideal.coe_primesOverOfCoset_mk]
        have hurx : Algebra.IsUnramifiedAt (𝓞 F) (x⁻¹ • Q₀.asIdeal) :=
          (Q₀.asIdeal.isUnramifiedAt_pointwise_smul_iff x⁻¹).mpr inferInstance
        have hurq : Algebra.IsUnramifiedAt (𝓞 F) ((x⁻¹ • Q₀.asIdeal).under (𝓞 K_H)) :=
          Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) _ (x⁻¹ • Q₀.asIdeal)
        rw [h𝔮x]
        exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
      rw [hram1, one_mul, ← hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hncard
      exact hncard
    have hterm_const : ∀ t ∈ Finset.univ.filter (fun t ↦ Φ t = 𝔮),
        (if h : (Quotient.out t)⁻¹ * σ ^ m * Quotient.out t ∈ H then
          (χ ⟨(Quotient.out t)⁻¹ * σ ^ m * Quotient.out t, h⟩ : ℂ) else 0) =
        (if 𝔮.val.inertiaDeg (𝓞 F) ∣ m then
          (subCharWeight F L H χ 𝔮.val) ^ (m / 𝔮.val.inertiaDeg (𝓞 F)) else 0) := by
      intro t ht
      have hΦt : Φ t = 𝔮 := (Finset.mem_filter.mp ht).2
      set x : Gal(L/F) := Quotient.out t
      have hQx_eq : (x⁻¹ • Q₀.asIdeal).under (𝓞 K_H) = 𝔮.val := by
        have hmk : (x : Gal(L/F) ⧸ H) = t := Quotient.out_eq t
        rw [← hΦt, ← hmk]
        exact (Ideal.coe_primesOverOfCoset_mk 𝔭.asIdeal Q₀.asIdeal H (𝓞 K_H) x).symm
      set Qx : Ideal (𝓞 L) := x⁻¹ • Q₀.asIdeal
      have hQx_ne : Qx ≠ ⊥ := by
        intro hbot
        have h0 : x • Qx = x • (⊥ : Ideal (𝓞 L)) := congrArg (x • ·) hbot
        rw [smul_inv_smul, Ideal.pointwise_smul_def, Ideal.map_bot] at h0
        exact Q₀.ne_bot h0
      have hurx : Algebra.IsUnramifiedAt (𝓞 F) Qx :=
        (Q₀.asIdeal.isUnramifiedAt_pointwise_smul_iff x⁻¹).mpr inferInstance
      have hφx : IsArithFrobAt (𝓞 F) (x⁻¹ * σ * x) Qx := by
        simpa only [inv_inv] using hσ.conj x⁻¹
      have hpow_conj : x⁻¹ * σ ^ m * x = (x⁻¹ * σ * x) ^ m := by
        simpa [MulAut.conj_apply] using map_pow (MulAut.conj x⁻¹) σ m
      have hmem_iff : x⁻¹ * σ ^ m * x ∈ H ↔ 𝔮.val.inertiaDeg (𝓞 F) ∣ m := by
        rw [hpow_conj, pow_mem_iff_inertiaDeg_dvd F L hφx m, hQx_eq]
      by_cases hdvd : 𝔮.val.inertiaDeg (𝓞 F) ∣ m
      · have hmem : x⁻¹ * σ ^ m * x ∈ H := hmem_iff.mpr hdvd
        simp only [hmem, hdvd, dite_true, ite_true]
        have hfmem : (x⁻¹ * σ * x) ^ 𝔮.val.inertiaDeg (𝓞 F) ∈ H := by
          rw [pow_mem_iff_inertiaDeg_dvd F L hφx, hQx_eq]
        have hw := subCharWeight_under_eq_apply_pow F L χ hQx_ne hφx hQx_eq hfmem
        have hpow_eq : (⟨x⁻¹ * σ ^ m * x, hmem⟩ : H) =
            (⟨(x⁻¹ * σ * x) ^ 𝔮.val.inertiaDeg (𝓞 F), hfmem⟩ : H) ^
              (m / 𝔮.val.inertiaDeg (𝓞 F)) := by
          ext
          simp only [Subgroup.coe_pow, ← pow_mul, Nat.mul_div_cancel' hdvd, hpow_conj]
        rw [hpow_eq, map_pow, Units.val_pow_eq_pow_val, hw]
      · have hnot : ¬ (x⁻¹ * σ ^ m * x ∈ H) := mt hmem_iff.mp hdvd
        simp only [hnot, hdvd, dite_false, ite_false]
    rw [Finset.sum_congr rfl hterm_const, Finset.sum_const, nsmul_eq_mul, hcard_fib]
    split_ifs <;> simp
  rw [hsum_eq]
  refine Finset.sum_bij (fun 𝔮 _ ↦ 𝔮.val)
    (fun 𝔮 _ ↦ (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mpr 𝔮.property)
    (fun 𝔮₁ _ 𝔮₂ _ h ↦ Subtype.ext h)
    (fun 𝔮 h𝔮 ↦ ⟨⟨𝔮, (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-! #### 2b. Stripped `L`-function and exponential prime-power identity -/

private def unramifiedFrob (𝔭 : HeightOneSpectrum (𝓞 F)) : Gal(L/F) :=
  let Q₀ := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  (NumberField.exists_isArithFrobAt F Q₀.asIdeal Q₀.ne_bot).choose

omit [NumberField F] in
private theorem unramifiedFrob_spec (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ∃ Q₀ : HeightOneSpectrum (𝓞 L), Q₀.asIdeal.LiesOver 𝔭.asIdeal ∧
      IsArithFrobAt (𝓞 F) (unramifiedFrob F L 𝔭) Q₀.asIdeal := by
  let Q₀ := (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose
  have hQ₀ : Q₀.under (𝓞 F) = 𝔭 :=
    (HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 L) 𝔭).choose_spec
  exact ⟨Q₀, HeightOneSpectrum.under_eq_iff_liesOver.mp hQ₀,
    (NumberField.exists_isArithFrobAt F Q₀.asIdeal Q₀.ne_bot).choose_spec⟩

/-- Local logarithm term at a prime `𝔭` of `F`:
`∑' m, (Ind_H^G χ)(σ_𝔭^(m+1)) / (m + 1) * N(𝔭)^(-s * (m + 1))`. -/
private def localLogTerm (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ :=
  ∑' m : ℕ, Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1)) /
    ((m : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)

/-- Local logarithm term masked to `0` at primes ramified in `L/F`. -/
private def unramifiedLocalLogTerm (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) (s : ℂ) : ℂ := by
  classical
  exact if 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L then 0 else localLogTerm F L H χ 𝔭 s

private theorem unramifiedLocalLogTerm_of_mem (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L) (s : ℂ) :
    unramifiedLocalLogTerm F L H χ 𝔭 s = 0 := by
  classical
  simp [unramifiedLocalLogTerm, h𝔭]

private theorem unramifiedLocalLogTerm_of_notMem (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L) (s : ℂ) :
    unramifiedLocalLogTerm F L H χ 𝔭 s = localLogTerm F L H χ 𝔭 s := by
  classical
  simp [unramifiedLocalLogTerm, h𝔭]

private theorem summable_localLogTerm_inner (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    (𝔭 : HeightOneSpectrum (𝓞 F)) {s : ℂ} (hs : 1 < s.re) :
    Summable fun m : ℕ ↦
      Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1)) /
        ((m : ℂ) + 1) * ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
  classical
  let _ : Fintype (Gal(L/F) ⧸ H) := Fintype.ofFinite _
  set q : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hq : ‖q‖ < 1 := norm_absNorm_cpow_neg_lt_one 𝔭 (zero_lt_one.trans hs)
  have hgeom : Summable fun m : ℕ ↦ (Fintype.card (Gal(L/F) ⧸ H) : ℝ) * ‖q‖ ^ m :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
  refine hgeom.of_norm_bounded fun m ↦ ?_
  have hind : ‖Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1))‖ ≤
      (Fintype.card (Gal(L/F) ⧸ H) : ℝ) := by
    rw [Subgroup.indClassFun_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ t : Gal(L/F) ⧸ H,
          ‖if h : (Quotient.out t)⁻¹ * unramifiedFrob F L 𝔭 ^ (m + 1) * Quotient.out t ∈ H then
            (χ ⟨_, h⟩ : ℂ) else 0‖
        ≤ ∑ _t : Gal(L/F) ⧸ H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          split_ifs with hmem
          · exact (norm_monoidHom_units_eq_one χ ⟨_, hmem⟩).le
          · simp
      _ = (Fintype.card (Gal(L/F) ⧸ H) : ℝ) := by simp
  have hm1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow : ‖q‖ ^ (m + 1) ≤ ‖q‖ ^ m := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hq.le
  rw [norm_mul, norm_div, norm_pow]
  calc ‖Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1))‖ /
        ‖(m : ℂ) + 1‖ * ‖q‖ ^ (m + 1)
      ≤ ‖Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1))‖ /
        1 * ‖q‖ ^ m := by gcongr
    _ ≤ (Fintype.card (Gal(L/F) ⧸ H) : ℝ) * ‖q‖ ^ m := by
      rw [div_one]; exact mul_le_mul_of_nonneg_right hind (pow_nonneg (norm_nonneg _) _)

private theorem localLogTerm_eq_sum_neg_log (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭 ∉ NumberField.Chebotarev.ramifiedPrimes F L)
    {s : ℂ} (hs : 1 < s.re) :
    localLogTerm F L H χ 𝔭 s =
      ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 ↥(IntermediateField.fixedField H)),
        -Complex.log (1 - subCharWeight F L H χ 𝔮 / (Ideal.absNorm 𝔮 : ℂ) ^ s) := by
  classical
  set K_H := IntermediateField.fixedField H
  obtain ⟨Q₀, hQ₀_over, hσ⟩ := unramifiedFrob_spec F L 𝔭
  set q : ℂ := (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)
  have hq : ‖q‖ < 1 := norm_absNorm_cpow_neg_lt_one 𝔭 (zero_lt_one.trans hs)
  have hterm (m : ℕ) :
      Subgroup.indClassFun H (fun h ↦ (χ h : ℂ)) (unramifiedFrob F L 𝔭 ^ (m + 1)) /
          ((m : ℂ) + 1) * q ^ (m + 1) =
        ∑ 𝔮 ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H),
          if 𝔮.inertiaDeg (𝓞 F) ∣ (m + 1) then
            (𝔮.inertiaDeg (𝓞 F) : ℂ) *
              (subCharWeight F L H χ 𝔮) ^ ((m + 1) / 𝔮.inertiaDeg (𝓞 F)) /
              ((m : ℂ) + 1) * q ^ (m + 1)
          else 0 := by
    rw [indClassFun_apply_pow_eq_sum_primesOver F L H χ h𝔭 Q₀ hσ (m + 1),
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun 𝔮 _ ↦ ?_
    split_ifs <;> simp
  have hw_le (𝔮 : Ideal (𝓞 K_H)) : ‖subCharWeight F L H χ 𝔮‖ ≤ 1 :=
    (subCharUnitaryWeight F L H χ).norm_le_one 𝔮
  have hsumm (𝔮 : Ideal (𝓞 K_H)) :
      Summable fun m : ℕ ↦
        if 𝔮.inertiaDeg (𝓞 F) ∣ (m + 1) then
          (𝔮.inertiaDeg (𝓞 F) : ℂ) *
            (subCharWeight F L H χ 𝔮) ^ ((m + 1) / 𝔮.inertiaDeg (𝓞 F)) /
            ((m : ℂ) + 1) * q ^ (m + 1)
        else 0 := by
    have hgeom : Summable fun m : ℕ ↦ (𝔮.inertiaDeg (𝓞 F) : ℝ) * ‖q‖ ^ m :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left _
    refine hgeom.of_norm_bounded fun m ↦ ?_
    split_ifs with hd
    · have hm1 : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
        have : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow : ‖q‖ ^ (m + 1) ≤ ‖q‖ ^ m := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hq.le
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      calc (𝔮.inertiaDeg (𝓞 F) : ℝ) * ‖subCharWeight F L H χ 𝔮‖ ^ _ /
            ‖(m : ℂ) + 1‖ * ‖q‖ ^ (m + 1)
          ≤ (𝔮.inertiaDeg (𝓞 F) : ℝ) * 1 / 1 * ‖q‖ ^ m := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) (hw_le 𝔮)
        _ = (𝔮.inertiaDeg (𝓞 F) : ℝ) * ‖q‖ ^ m := by ring
    · simp only [norm_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _)
  rw [localLogTerm]
  change (∑' m : ℕ, Subgroup.indClassFun H (fun h ↦ (χ h : ℂ))
      (unramifiedFrob F L 𝔭 ^ (m + 1)) / ((m : ℂ) + 1) * q ^ (m + 1)) = _
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun 𝔮 _ ↦ hsumm 𝔮)]
  refine Finset.sum_congr rfl fun 𝔮 h𝔮 ↦ ?_
  have h𝔮mem := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp h𝔮
  let _ : 𝔮.IsPrime := h𝔮mem.1
  let _ : 𝔮.LiesOver 𝔭.asIdeal := h𝔮mem.2
  set f : ℕ := 𝔮.inertiaDeg (𝓞 F)
  have hfpos : 0 < f := 𝔮.inertiaDeg_pos (𝓞 F)
  let emb : ℕ → ℕ := fun r ↦ f * (r + 1) - 1
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ h
    dsimp only [emb] at h
    have h1 : 1 ≤ f * (r₁ + 1) := Nat.mul_pos hfpos (Nat.succ_pos r₁)
    have h2 : 1 ≤ f * (r₂ + 1) := Nat.mul_pos hfpos (Nat.succ_pos r₂)
    have hmul : f * (r₁ + 1) = f * (r₂ + 1) := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hfpos hmul)
  have hsupp : Function.support (fun m : ℕ ↦
      if f ∣ (m + 1) then
        (f : ℂ) * (subCharWeight F L H χ 𝔮) ^ ((m + 1) / f) / ((m : ℂ) + 1) * q ^ (m + 1)
      else 0) ⊆ Set.range emb := by
    intro m hm
    rw [Function.mem_support] at hm
    have hd : f ∣ (m + 1) := by
      by_contra hnd; exact hm (by simp [hnd])
    have hqpos : 0 < (m + 1) / f := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) hd) hfpos
    refine ⟨(m + 1) / f - 1, ?_⟩
    change f * ((m + 1) / f - 1 + 1) - 1 = m
    rw [Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' hd, Nat.add_sub_cancel]
  rw [← hemb_inj.tsum_eq hsupp]
  have habsNorm : (Ideal.absNorm 𝔮 : ℂ) ^ (-s) = q ^ f := by
    rw [← Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal 𝔮, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hz_eq (r : ℕ) :
      (if f ∣ (emb r + 1) then
        (f : ℂ) * (subCharWeight F L H χ 𝔮) ^ ((emb r + 1) / f) /
          ((emb r : ℂ) + 1) * q ^ (emb r + 1)
      else 0) =
      (subCharWeight F L H χ 𝔮 / (Ideal.absNorm 𝔮 : ℂ) ^ s) ^ (r + 1) / ((r : ℂ) + 1) := by
    have he1 : emb r + 1 = f * (r + 1) := Nat.sub_add_cancel (Nat.mul_pos hfpos (Nat.succ_pos r))
    simp only [he1, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hfpos]
    have hcast : ((emb r : ℂ) + 1) = (f : ℂ) * ((r : ℂ) + 1) := by
      have : ((emb r + 1 : ℕ) : ℂ) = ((f * (r + 1) : ℕ) : ℂ) := congrArg Nat.cast he1
      simpa [Nat.cast_add, Nat.cast_mul] using this
    rw [hcast, pow_mul, ← habsNorm, Complex.cpow_neg, div_pow, inv_pow]
    have hfne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hfpos.ne'
    field_simp [hfne]
  simp_rw [hz_eq]
  have hz_lt : ‖subCharWeight F L H χ 𝔮 / (Ideal.absNorm 𝔮 : ℂ) ^ s‖ < 1 := by
    rw [div_eq_mul_inv, norm_mul, ← Complex.cpow_neg, habsNorm, norm_pow]
    calc ‖subCharWeight F L H χ 𝔮‖ * ‖q‖ ^ f ≤ 1 * ‖q‖ ^ f := by
          gcongr; exact hw_le 𝔮
      _ = ‖q‖ ^ f := one_mul _
      _ < 1 := pow_lt_one₀ (norm_nonneg _) hq hfpos.ne'
  exact (Complex.hasSum_taylorSeries_neg_log' hz_lt).tsum_eq

/-- Finite set of primes of `L^H` lying over primes of `F` ramified in `L`. -/
private def badPrimesOver (H : Subgroup Gal(L/F)) :
    Finset (HeightOneSpectrum (𝓞 ↥(IntermediateField.fixedField H))) := by
  classical
  exact (NumberField.Chebotarev.ramifiedPrimes F L).biUnion fun 𝔭 ↦
    (IsDedekindDomain.primesOverFinset 𝔭.asIdeal
      (𝓞 ↥(IntermediateField.fixedField H))).attach.image
      fun (𝔮 : {I : Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
          I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal
            (𝓞 ↥(IntermediateField.fixedField H))}) ↦
        have hmem := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot
          (𝓞 ↥(IntermediateField.fixedField H))).mp 𝔮.property
        let _ : 𝔮.val.LiesOver 𝔭.asIdeal := hmem.2
        ⟨𝔮.val, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot 𝔮.val⟩

omit [IsGalois F L] in
private theorem mem_badPrimesOver_iff (H : Subgroup Gal(L/F))
    (𝔮 : HeightOneSpectrum (𝓞 ↥(IntermediateField.fixedField H))) :
    𝔮 ∈ badPrimesOver F L H ↔ 𝔮.under (𝓞 F) ∈ NumberField.Chebotarev.ramifiedPrimes F L := by
  classical
  dsimp only [badPrimesOver]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨𝔭, h𝔭, hmemImg⟩
    rw [Finset.mem_image] at hmemImg
    rcases hmemImg with ⟨⟨I, hI⟩, -, hEq⟩
    have hmem := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot
      (𝓞 ↥(IntermediateField.fixedField H))).mp hI
    have hunder : 𝔮.under (𝓞 F) = 𝔭 := by
      apply HeightOneSpectrum.ext
      rw [HeightOneSpectrum.under_asIdeal, ← congrArg HeightOneSpectrum.asIdeal hEq]
      exact hmem.2.over.symm
    rwa [hunder]
  · intro hmem
    refine ⟨𝔮.under (𝓞 F), hmem, Finset.mem_image.mpr
      ⟨⟨𝔮.asIdeal,
        (IsDedekindDomain.mem_primesOverFinset_iff (𝔮.under (𝓞 F)).ne_bot
          (𝓞 ↥(IntermediateField.fixedField H))).mpr
          ⟨𝔮.isPrime, inferInstance⟩⟩, Finset.mem_attach _ _, HeightOneSpectrum.ext rfl⟩⟩

/-- `subCharL` multiplied by the finite product of inverse Euler factors over primes above
`ramifiedPrimes F L`. -/
private def subCharLStrip (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) (s : ℂ) : ℂ :=
  subCharL F L H χ s *
    ∏ 𝔮 ∈ badPrimesOver F L H,
      (1 - subCharWeight F L H χ 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s)

private theorem subCharLStrip_analyticOnNhd
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    AnalyticOnNhd ℂ (subCharLStrip F L H χ) {(1 : ℂ)}ᶜ := by
  intro z hz
  refine (subCharL_analyticOnNhd F L hζ_ana hL_diff H χ z hz).mul ?_
  refine Finset.analyticAt_fun_prod _ fun 𝔮 _ ↦ ?_
  have hcpow : Differentiable ℂ (fun w : ℂ ↦ (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ w) :=
    differentiable_id.const_cpow (Or.inl 𝔮.natCast_absNorm_ne_zero)
  have hne : ∀ w : ℂ, (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ w ≠ 0 := fun w ↦ by
    rw [Complex.cpow_def_of_ne_zero 𝔮.natCast_absNorm_ne_zero]
    exact Complex.exp_ne_zero _
  exact ((differentiable_const _).sub ((differentiable_const _).div hcpow hne)).analyticAt z

private theorem badFactor_ne_zero_of_re_pos (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ)
    {s : ℂ} (hs : 0 < s.re) :
    ∏ 𝔮 ∈ badPrimesOver F L H,
      (1 - subCharWeight F L H χ 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun 𝔮 _ hzero ↦ ?_
  have h1 : subCharWeight F L H χ 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm_lt : ‖subCharWeight F L H χ 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s‖ < 1 := by
    have hw : ‖subCharWeight F L H χ 𝔮.asIdeal‖ ≤ 1 :=
      (subCharUnitaryWeight F L H χ).norm_le_one 𝔮.asIdeal
    have hq : ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ < 1 := norm_absNorm_cpow_neg_lt_one 𝔮 hs
    rw [div_eq_mul_inv, norm_mul, ← Complex.cpow_neg]
    calc ‖subCharWeight F L H χ 𝔮.asIdeal‖ * ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖
        ≤ 1 * ‖(Ideal.absNorm 𝔮.asIdeal : ℂ) ^ (-s)‖ := by gcongr
      _ < 1 := by rwa [one_mul]
  rw [h1, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

private theorem exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦ unramifiedLocalLogTerm F L H χ 𝔭 s) ∧
    Complex.exp (∑' 𝔭 : HeightOneSpectrum (𝓞 F), unramifiedLocalLogTerm F L H χ 𝔭 s) =
      subCharLStrip F L H χ s := by
  classical
  set K_H := IntermediateField.fixedField H
  set wu := subCharUnitaryWeight F L H χ
  set w := subCharWeight F L H χ
  set S_H := badPrimesOver F L H
  set wu_s := wu.restrictAway (S_H : Set (HeightOneSpectrum (𝓞 K_H))) S_H.finite_toSet
  set w_s := w.restrictAway (S_H : Set (HeightOneSpectrum (𝓞 K_H))) S_H.finite_toSet
  have hsum_w : Summable (TauCeti.idealTerm K_H w.toIdealArithmeticFunction s) := by
    have hu := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re wu hs
    rwa [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hu
  have hsum_ws : Summable (TauCeti.idealTerm K_H w_s.toIdealArithmeticFunction s) := by
    have hu := TauCeti.summable_idealTerm_of_unitary_of_one_lt_re wu_s hs
    rwa [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
      TauCeti.UnitaryIdealWeight.val_restrictAway] at hu
  have hLstrip : LSeries (TauCeti.normCoeff K_H w_s.toIdealArithmeticFunction) s =
      subCharLStrip F L H χ s := by
    rw [subCharLStrip, subCharL_eq_LSeries F L hL_eq H χ hs]
    exact w.LSeries_restrictAway S_H hsum_w
  have hexp_ws := w_s.exp_tsum_neg_log_one_sub_eq_LSeries hsum_ws
  have hlog_summ := w_s.summable_neg_log_one_sub hsum_ws
  let e : (Σ 𝔭 : HeightOneSpectrum (𝓞 F),
      {I : Ideal (𝓞 K_H) // I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H)}) ≃
      HeightOneSpectrum (𝓞 K_H) :=
    Equiv.ofBijective
      (fun p ↦
        have hmem := (IsDedekindDomain.mem_primesOverFinset_iff p.1.ne_bot (𝓞 K_H)).mp p.2.property
        let _ : p.2.val.LiesOver p.1.asIdeal := hmem.2
        ⟨p.2.val, hmem.1, Ideal.ne_bot_of_liesOver_of_ne_bot p.1.ne_bot p.2.val⟩)
      ⟨fun ⟨𝔭₁, I₁, hI₁⟩ ⟨𝔭₂, I₂, hI₂⟩ h ↦ by
        have hI : I₁ = I₂ := congrArg HeightOneSpectrum.asIdeal h
        subst hI
        have hm₁ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₁.ne_bot (𝓞 K_H)).mp hI₁).2.over
        have hm₂ := ((IsDedekindDomain.mem_primesOverFinset_iff 𝔭₂.ne_bot (𝓞 K_H)).mp hI₂).2.over
        obtain rfl : 𝔭₁ = 𝔭₂ := HeightOneSpectrum.ext (hm₁.trans hm₂.symm)
        rfl,
       fun P ↦ ⟨⟨P.under (𝓞 F), P.asIdeal,
         (IsDedekindDomain.mem_primesOverFinset_iff (P.under (𝓞 F)).ne_bot (𝓞 K_H)).mpr
           ⟨P.isPrime, inferInstance⟩⟩, HeightOneSpectrum.ext rfl⟩⟩
  have he_asIdeal (𝔭 : HeightOneSpectrum (𝓞 F))
      (x : {I : Ideal (𝓞 K_H) // I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H)}) :
      (e ⟨𝔭, x⟩).asIdeal = x.val := rfl
  have hsum_sig := e.hasSum_iff.mpr hlog_summ.hasSum
  have houter := hsum_sig.sigma fun _ ↦ hasSum_fintype _
  have hfiber (𝔭 : HeightOneSpectrum (𝓞 F)) :
      unramifiedLocalLogTerm F L H χ 𝔭 s =
        ∑ x : {I : Ideal (𝓞 K_H) // I ∈ IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H)},
          ((fun P : HeightOneSpectrum (𝓞 K_H) ↦
            -Complex.log (1 - w_s P.asIdeal / (Ideal.absNorm P.asIdeal : ℂ) ^ s)) ∘ e) ⟨𝔭, x⟩ := by
    by_cases h𝔭 : 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L
    · rw [unramifiedLocalLogTerm_of_mem F L H χ h𝔭]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hmem : e ⟨𝔭, x⟩ ∈ S_H := by
        rw [mem_badPrimesOver_iff]
        have hunder : (e ⟨𝔭, x⟩).under (𝓞 F) = 𝔭 := by
          have hm := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp x.property
          exact HeightOneSpectrum.ext hm.2.over.symm
        rwa [hunder]
      simp [w_s, TauCeti.MultiplicativeIdealWeight.restrictAway_apply, hmem]
    · rw [unramifiedLocalLogTerm_of_notMem F L H χ h𝔭,
        localLogTerm_eq_sum_neg_log F L H χ h𝔭 hs,
        ← Finset.sum_coe_sort (IsDedekindDomain.primesOverFinset 𝔭.asIdeal (𝓞 K_H))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hnotmem : e ⟨𝔭, x⟩ ∉ S_H := by
        rw [mem_badPrimesOver_iff]
        have hunder : (e ⟨𝔭, x⟩).under (𝓞 F) = 𝔭 := by
          have hm := (IsDedekindDomain.mem_primesOverFinset_iff 𝔭.ne_bot (𝓞 K_H)).mp x.property
          exact HeightOneSpectrum.ext hm.2.over.symm
        rwa [hunder]
      have hgood : x.val.IsPrimeTo (S_H : Set (HeightOneSpectrum (𝓞 K_H))) := by
        rw [← he_asIdeal 𝔭 x]
        exact Ideal.isPrimeTo_asIdeal_iff.mpr (Finset.mem_coe.not.mpr hnotmem)
      simp only [Function.comp_apply, w_s, TauCeti.MultiplicativeIdealWeight.restrictAway_apply,
        he_asIdeal, hgood, ite_true, w]
  have houter' : HasSum (fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦ unramifiedLocalLogTerm F L H χ 𝔭 s)
      (∑' 𝔮 : HeightOneSpectrum (𝓞 K_H),
        -Complex.log (1 - w_s 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s)) :=
    houter.congr_fun hfiber
  refine ⟨houter'.summable, ?_⟩
  rw [houter'.tsum_eq, hexp_ws, hLstrip]

private theorem subCharLStrip_two_ne_zero
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharLStrip F L H χ 2 ≠ 0 := by
  rw [← (exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip F L hL_eq H χ (s := 2) (by norm_num)).2]
  exact Complex.exp_ne_zero _

theorem subCharL_two_ne_zero
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharL F L H χ 2 ≠ 0 := fun h0 ↦
  subCharLStrip_two_ne_zero F L hL_eq H χ (by simp [subCharLStrip, h0])

private theorem analyticOrderNatAt_subCharLStrip
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    analyticOrderNatAt (subCharLStrip F L H χ) (β₁ : ℂ) = subCharOrd F L β₁ H χ := by
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  let B : ℂ → ℂ := fun s ↦ ∏ 𝔮 ∈ badPrimesOver F L H,
    (1 - subCharWeight F L H χ 𝔮.asIdeal / (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ s)
  have hB_ana : AnalyticAt ℂ B (β₁ : ℂ) := by
    refine Finset.analyticAt_fun_prod _ fun 𝔮 _ ↦ ?_
    have hcpow : Differentiable ℂ (fun w : ℂ ↦ (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ w) :=
      differentiable_id.const_cpow (Or.inl 𝔮.natCast_absNorm_ne_zero)
    have hne : ∀ w : ℂ, (Ideal.absNorm 𝔮.asIdeal : ℂ) ^ w ≠ 0 := fun w ↦ by
      rw [Complex.cpow_def_of_ne_zero 𝔮.natCast_absNorm_ne_zero]
      exact Complex.exp_ne_zero _
    exact ((differentiable_const _).sub ((differentiable_const _).div hcpow hne)).analyticAt _
  have hB_ord : analyticOrderAt B (β₁ : ℂ) = 0 :=
    hB_ana.analyticOrderAt_eq_zero.mpr (badFactor_ne_zero_of_re_pos F L H χ (by simpa using hβ0))
  have hL_ana : AnalyticAt ℂ (subCharL F L H χ) (β₁ : ℂ) :=
    subCharL_analyticOnNhd F L hζ_ana hL_diff H χ (β₁ : ℂ) hβne1
  have hL_ne_top : analyticOrderAt (subCharL F L H χ) (β₁ : ℂ) ≠ ⊤ :=
    analyticOrderAt_ne_top_of_apply_two_ne_zero (subCharL_analyticOnNhd F L hζ_ana hL_diff H χ)
      (subCharL_two_ne_zero F L hL_eq H χ) hβ1
  have hfun : subCharLStrip F L H χ = subCharL F L H χ * B := rfl
  have hB_nat : analyticOrderNatAt B (β₁ : ℂ) = 0 := by
    rw [analyticOrderNatAt, hB_ord, ENat.toNat_zero]
  rw [hfun, analyticOrderNatAt_mul hL_ana hB_ana hL_ne_top (by simp [hB_ord]),
    hB_nat, add_zero, subCharOrd_def]

/-! #### 2c. Conjugation symmetry and linearity of `subCharOrd` -/

/-- **Conjugation symmetry of subgroup `L`-function orders**: at any real `β₁ ∈ (0, 1)`,
`subCharOrd F L β₁ H χ⁻¹ = subCharOrd F L β₁ H χ`. -/
theorem subCharOrd_inv
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1) (H : Subgroup Gal(L/F)) (χ : H →* ℂˣ) :
    subCharOrd F L β₁ H χ⁻¹ = subCharOrd F L β₁ H χ := by
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  let f : ℂ → ℂ := subCharLStrip F L H χ
  let g : ℂ → ℂ := subCharLStrip F L H χ⁻¹
  let fconj : ℂ → ℂ := fun z ↦ (starRingEnd ℂ) (f ((starRingEnd ℂ) z))
  have hf_ana : AnalyticOnNhd ℂ f {(1 : ℂ)}ᶜ := subCharLStrip_analyticOnNhd F L hζ_ana hL_diff H χ
  have hg_ana : AnalyticOnNhd ℂ g {(1 : ℂ)}ᶜ := subCharLStrip_analyticOnNhd F L hζ_ana hL_diff H χ⁻¹
  have hUsym : ∀ z ∈ ({(1 : ℂ)}ᶜ : Set ℂ), (starRingEnd ℂ) z ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    intro z hz h1
    apply hz
    have h2 : z = 1 := by
      have h3 := congrArg (starRingEnd ℂ) (Set.mem_singleton_iff.mp h1)
      simpa only [Complex.conj_conj, map_one] using h3
    exact Set.mem_singleton_iff.mpr h2
  have hfconj_ana : AnalyticOnNhd ℂ fconj {(1 : ℂ)}ᶜ :=
    analyticOnNhd_conj_comp_conj isOpen_compl_singleton hUsym hf_ana
  have heq_re : ∀ s : ℂ, 1 < s.re → g s = fconj s := by
    intro s hs
    have hs_star : 1 < ((starRingEnd ℂ) s).re := by simpa using hs
    have h1 := (exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip F L hL_eq H χ⁻¹ hs).2
    have h2 := (exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip F L hL_eq H χ hs_star).2
    dsimp only [fconj, g, f]
    rw [← h1, ← h2, ← Complex.exp_conj, RCLike.conj_tsum]
    congr 1
    refine tsum_congr fun 𝔭 ↦ ?_
    by_cases h𝔭 : 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L
    · rw [unramifiedLocalLogTerm_of_mem F L H χ⁻¹ h𝔭,
        unramifiedLocalLogTerm_of_mem F L H χ h𝔭, map_zero]
    · rw [unramifiedLocalLogTerm_of_notMem F L H χ⁻¹ h𝔭,
        unramifiedLocalLogTerm_of_notMem F L H χ h𝔭, localLogTerm, localLogTerm, RCLike.conj_tsum]
      refine tsum_congr fun m ↦ ?_
      have harg : ((Ideal.absNorm 𝔭.asIdeal : ℂ)).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
        exact Real.pi_pos.ne
      have hcpow_conj : (starRingEnd ℂ) ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-((starRingEnd ℂ) s))) =
          (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) := by
        have hcc := Complex.conj_cpow (Ideal.absNorm 𝔭.asIdeal : ℂ) (-s) harg
        rw [map_natCast, map_neg] at hcc
        exact hcc.symm
      rw [map_mul, map_div₀, map_pow, star_indClassFun_linear, map_add, map_natCast, map_one,
        hcpow_conj]
  have hev : g =ᶠ[𝓝 (2 : ℂ)] fconj := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_re z hz
  have hglobal : EqOn g fconj {(1 : ℂ)}ᶜ :=
    hg_ana.eqOn_of_preconnected_of_eventuallyEq hfconj_ana isPreconnected_compl_one
      (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hev
  have hevβ : g =ᶠ[𝓝 (β₁ : ℂ)] fconj :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hβne1) hglobal
  have hf_ne_top : analyticOrderAt f (β₁ : ℂ) ≠ ⊤ :=
    analyticOrderAt_ne_top_of_apply_two_ne_zero hf_ana
      (subCharLStrip_two_ne_zero F L hL_eq H χ) hβ1
  rw [← analyticOrderNatAt_subCharLStrip F L hζ_ana hL_diff hL_eq hβ0 hβ1 H χ⁻¹,
    ← analyticOrderNatAt_subCharLStrip F L hζ_ana hL_diff hL_eq hβ0 hβ1 H χ]
  exact (TauCeti.analyticOrderNatAt_congr hevβ).trans
    (analyticOrderNatAt_conj_comp_conj_ofReal (hf_ana (β₁ : ℂ) hβne1) hf_ne_top)

/-- **Linearity of `subCharOrd` with respect to character relations**: if a formal `ℤ`-combination
`c` of pairs `(H, χ)` satisfies `∑ c(H, χ) · Ind_H^G χ = 0`, then
`∑ c(H, χ) · subCharOrd F L β₁ H χ = 0`. -/
theorem sum_subCharOrd_eq_zero_of_monomialIndHom_eq_zero
    (hζ_ana : ∀ (K : Type) [Field K] [NumberField K],
      AnalyticOnNhd ℂ (dedekindZetaC K) {(1 : ℂ)}ᶜ)
    (hL_diff : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪},
      χ ≠ 1 → Differentiable ℂ (heckeLFunctionC χ))
    (hL_eq : ∀ {K : Type} [Field K] [NumberField K]
      {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) {s : ℂ},
      1 < s.re → heckeLFunctionC χ s =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s)
    {β₁ : ℝ} (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (c : (Σ H : Subgroup Gal(L/F), H →* ℂˣ) →₀ ℤ)
    (hc : monomialIndHom Gal(L/F) c = 0) :
    ∑ p ∈ c.support, c p * (subCharOrd F L β₁ p.1 p.2 : ℤ) = 0 := by
  classical
  have hβne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  let Spos := c.support.filter fun p ↦ 0 ≤ c p
  let Sneg := c.support.filter fun p ↦ ¬ (0 ≤ c p)
  let Fpos : ℂ → ℂ := fun z ↦ ∏ p ∈ Spos, (subCharLStrip F L p.1 p.2 z) ^ (c p).toNat
  let Fneg : ℂ → ℂ := fun z ↦ ∏ p ∈ Sneg, (subCharLStrip F L p.1 p.2 z) ^ (-c p).toNat
  have hFpos_ana : AnalyticOnNhd ℂ Fpos {(1 : ℂ)}ᶜ := fun z hz ↦
    Finset.analyticAt_fun_prod _ fun p _ ↦
      (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 z hz).pow _
  have hFneg_ana : AnalyticOnNhd ℂ Fneg {(1 : ℂ)}ᶜ := fun z hz ↦
    Finset.analyticAt_fun_prod _ fun p _ ↦
      (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 z hz).pow _
  have heq_re : ∀ s : ℂ, 1 < s.re → Fpos s = Fneg s := by
    intro s hs
    let Lterm (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) : ℂ :=
      ∑' 𝔭 : HeightOneSpectrum (𝓞 F), unramifiedLocalLogTerm F L p.1 p.2 𝔭 s
    have hL_summ (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
        Summable fun 𝔭 : HeightOneSpectrum (𝓞 F) ↦ unramifiedLocalLogTerm F L p.1 p.2 𝔭 s :=
      (exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip F L hL_eq p.1 p.2 hs).1
    have hL_exp (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
        Complex.exp (Lterm p) = subCharLStrip F L p.1 p.2 s :=
      (exp_tsum_unramifiedLocalLogTerm_eq_subCharLStrip F L hL_eq p.1 p.2 hs).2
    have hsum_zero : ∑ p ∈ c.support, (c p : ℂ) * Lterm p = 0 := by
      have htsum_eq : ∑ p ∈ c.support, (c p : ℂ) * Lterm p =
          ∑' 𝔭 : HeightOneSpectrum (𝓞 F),
            ∑ p ∈ c.support, (c p : ℂ) * unramifiedLocalLogTerm F L p.1 p.2 𝔭 s := by
        rw [Summable.tsum_finsetSum (fun p _ ↦ (hL_summ p).mul_left (c p : ℂ))]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact (tsum_mul_left (a := (c p : ℂ))).symm
      rw [htsum_eq]
      have hpoint (𝔭 : HeightOneSpectrum (𝓞 F)) :
          ∑ p ∈ c.support, (c p : ℂ) * unramifiedLocalLogTerm F L p.1 p.2 𝔭 s = 0 := by
        by_cases h𝔭 : 𝔭 ∈ NumberField.Chebotarev.ramifiedPrimes F L
        · refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [unramifiedLocalLogTerm_of_mem F L p.1 p.2 h𝔭, mul_zero]
        · have hrew : ∑ p ∈ c.support, (c p : ℂ) * unramifiedLocalLogTerm F L p.1 p.2 𝔭 s =
              ∑ p ∈ c.support, (c p : ℂ) * localLogTerm F L p.1 p.2 𝔭 s :=
            Finset.sum_congr rfl fun p _ ↦ by
              rw [unramifiedLocalLogTerm_of_notMem F L p.1 p.2 h𝔭]
          rw [hrew]
          have hinner : ∑ p ∈ c.support, (c p : ℂ) * localLogTerm F L p.1 p.2 𝔭 s =
              ∑' m : ℕ, ∑ p ∈ c.support, (c p : ℂ) *
                (Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))
                  (unramifiedFrob F L 𝔭 ^ (m + 1)) / ((m : ℂ) + 1) *
                  ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)) := by
            rw [Summable.tsum_finsetSum (fun p _ ↦
              (summable_localLogTerm_inner F L p.1 p.2 𝔭 hs).mul_left (c p : ℂ))]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact (tsum_mul_left (a := (c p : ℂ))).symm
          rw [hinner]
          have hm0 (m : ℕ) :
              ∑ p ∈ c.support, (c p : ℂ) *
                (Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))
                  (unramifiedFrob F L 𝔭 ^ (m + 1)) / ((m : ℂ) + 1) *
                  ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1)) = 0 := by
            have hrel : ∑ p ∈ c.support, (c p : ℂ) *
                Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))
                  (unramifiedFrob F L 𝔭 ^ (m + 1)) = 0 := by
              rw [← monomialIndHom_apply, hc, Pi.zero_apply]
            calc ∑ p ∈ c.support, (c p : ℂ) *
                  (Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))
                    (unramifiedFrob F L 𝔭 ^ (m + 1)) / ((m : ℂ) + 1) *
                    ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1))
                = (∑ p ∈ c.support, (c p : ℂ) *
                    Subgroup.indClassFun p.1 (fun h ↦ (p.2 h : ℂ))
                      (unramifiedFrob F L 𝔭 ^ (m + 1))) / ((m : ℂ) + 1) *
                    ((Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s)) ^ (m + 1) := by
                  rw [Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun p _ ↦ by ring
              _ = 0 := by rw [hrel, zero_div, zero_mul]
          simp [hm0]
      simp [hpoint]
    have hsplit : ∑ p ∈ Spos, ((c p).toNat : ℂ) * Lterm p =
        ∑ p ∈ Sneg, ((-c p).toNat : ℂ) * Lterm p := by
      have hadd := Finset.sum_filter_add_sum_filter_not c.support (fun p ↦ 0 ≤ c p)
        (fun p ↦ (c p : ℂ) * Lterm p)
      rw [hsum_zero] at hadd
      have hp1 : ∑ p ∈ Spos, (c p : ℂ) * Lterm p =
          ∑ p ∈ Spos, ((c p).toNat : ℂ) * Lterm p := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hcast : ((c p).toNat : ℂ) = (c p : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg (Finset.mem_filter.mp hp).2
        rw [hcast]
      have hp2 : ∑ p ∈ Sneg, (c p : ℂ) * Lterm p =
          -∑ p ∈ Sneg, ((-c p).toNat : ℂ) * Lterm p := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have h0 : 0 ≤ -c p := by linarith [(Finset.mem_filter.mp hp).2]
        have hcast : ((-c p).toNat : ℂ) = -(c p : ℂ) := by
          have : ((-c p).toNat : ℤ) = -c p := Int.toNat_of_nonneg h0
          exact_mod_cast this
        rw [hcast]; ring
      rw [hp1, hp2] at hadd
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hadd)
    dsimp only [Fpos, Fneg]
    have hexp_eq := congrArg Complex.exp hsplit
    rw [Complex.exp_sum, Complex.exp_sum] at hexp_eq
    simpa only [exp_natCast_mul, hL_exp] using hexp_eq
  have hev : Fpos =ᶠ[𝓝 (2 : ℂ)] Fneg := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_re z hz
  have hglobal : EqOn Fpos Fneg {(1 : ℂ)}ᶜ :=
    hFpos_ana.eqOn_of_preconnected_of_eventuallyEq hFneg_ana isPreconnected_compl_one
      (by norm_num : (2 : ℂ) ∈ {(1 : ℂ)}ᶜ) hev
  have hevβ : Fpos =ᶠ[𝓝 (β₁ : ℂ)] Fneg :=
    Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hβne1) hglobal
  have hord_eq : analyticOrderNatAt Fpos (β₁ : ℂ) = analyticOrderNatAt Fneg (β₁ : ℂ) :=
    TauCeti.analyticOrderNatAt_congr hevβ
  have hT_strip (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) :
      analyticOrderAt (subCharLStrip F L p.1 p.2) (β₁ : ℂ) ≠ ⊤ :=
    analyticOrderAt_ne_top_of_apply_two_ne_zero
      (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2)
      (subCharLStrip_two_ne_zero F L hL_eq p.1 p.2) hβ1
  have hT_pow (p : Σ H : Subgroup Gal(L/F), H →* ℂˣ) (k : ℕ) :
      analyticOrderAt (fun z ↦ (subCharLStrip F L p.1 p.2 z) ^ k) (β₁ : ℂ) ≠ ⊤ := by
    have hA := subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 (β₁ : ℂ) hβne1
    change analyticOrderAt ((subCharLStrip F L p.1 p.2) ^ k) (β₁ : ℂ) ≠ ⊤
    rw [analyticOrderAt_pow hA]
    cases hord : analyticOrderAt (subCharLStrip F L p.1 p.2) (β₁ : ℂ) with
    | top => exact absurd hord (hT_strip p)
    | coe n => rw [nsmul_eq_mul, ← Nat.cast_mul]; exact ENat.natCast_ne_top _
  have hord_pos : analyticOrderNatAt Fpos (β₁ : ℂ) =
      ∑ p ∈ Spos, (c p).toNat * subCharOrd F L β₁ p.1 p.2 := by
    dsimp only [Fpos]
    rw [analyticOrderNatAt_finsetProd Spos
      (fun p z ↦ (subCharLStrip F L p.1 p.2 z) ^ (c p).toNat) (β₁ : ℂ)
      (fun p _ ↦ (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 (β₁ : ℂ) hβne1).pow _)
      (fun p _ ↦ hT_pow p _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [analyticOrderNatAt_pow
        (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 (β₁ : ℂ) hβne1) (hT_strip p),
      analyticOrderNatAt_subCharLStrip F L hζ_ana hL_diff hL_eq hβ0 hβ1]
  have hord_neg : analyticOrderNatAt Fneg (β₁ : ℂ) =
      ∑ p ∈ Sneg, (-c p).toNat * subCharOrd F L β₁ p.1 p.2 := by
    dsimp only [Fneg]
    rw [analyticOrderNatAt_finsetProd Sneg
      (fun p z ↦ (subCharLStrip F L p.1 p.2 z) ^ (-c p).toNat) (β₁ : ℂ)
      (fun p _ ↦ (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 (β₁ : ℂ) hβne1).pow _)
      (fun p _ ↦ hT_pow p _)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [analyticOrderNatAt_pow
        (subCharLStrip_analyticOnNhd F L hζ_ana hL_diff p.1 p.2 (β₁ : ℂ) hβne1) (hT_strip p),
      analyticOrderNatAt_subCharLStrip F L hζ_ana hL_diff hL_eq hβ0 hβ1]
  rw [hord_pos, hord_neg] at hord_eq
  have hord_int : ((∑ p ∈ Spos, (c p).toNat * subCharOrd F L β₁ p.1 p.2 : ℕ) : ℤ) =
      ((∑ p ∈ Sneg, (-c p).toNat * subCharOrd F L β₁ p.1 p.2 : ℕ) : ℤ) :=
    congrArg Nat.cast hord_eq
  rw [← Finset.sum_filter_add_sum_filter_not c.support (fun p ↦ 0 ≤ c p)]
  have hs1 : ∑ p ∈ Spos, c p * (subCharOrd F L β₁ p.1 p.2 : ℤ) =
      ((∑ p ∈ Spos, (c p).toNat * subCharOrd F L β₁ p.1 p.2 : ℕ) : ℤ) := by
    push_cast
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Int.toNat_of_nonneg (Finset.mem_filter.mp hp).2]
  have hs2 : ∑ p ∈ Sneg, c p * (subCharOrd F L β₁ p.1 p.2 : ℤ) =
      -((∑ p ∈ Sneg, (-c p).toNat * subCharOrd F L β₁ p.1 p.2 : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h0 : 0 ≤ -c p := by linarith [(Finset.mem_filter.mp hp).2]
    rw [Int.toNat_of_nonneg h0]; ring
  change ∑ p ∈ Spos, c p * (subCharOrd F L β₁ p.1 p.2 : ℤ) +
      ∑ p ∈ Sneg, c p * (subCharOrd F L β₁ p.1 p.2 : ℤ) = 0
  rw [hs1, hs2, hord_int, add_neg_cancel]

end SubCharL

end TauCeti.LFunctions
