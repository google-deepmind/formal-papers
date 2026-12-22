module

public import PaperLib.RepresentationTheory.LapidRallisDoublingGamma.LocalFieldHaar
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.RingTheory.Valuation.ValuationRing.CompleteOverPrime
import TauCeti.RingTheory.Valuation.ValuationRing.Criterion
import TauCeti.RingTheory.Valuation.ValuationRing.Free
import TauCeti.RingTheory.Valuation.ValuationRing.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.NoetherianQuotient
import TauCeti.RingTheory.Valuation.ValuationRing.Overring

/-!
# Local Tate Gauss Sums, Epsilon Factors, and Gamma Factors

Self-contained local Tate epsilon and gamma factor package on non-archimedean local fields $F$:
finite-group local Tate Gauss sums $W(\psi, \chi)$ (unit-modulus for every conductor
$f(\chi) \ge 1$), local epsilon factors $\varepsilon_F(s, \chi, \psi)$, local gamma factors
$\gamma_F(s, \chi, \psi)$, functional equation, additive-character scaling, critical-line
unitarity, self-dual root-number sign theorem, and concrete $p$-adic ramified root-number
witnesses ($+1$ and $-1$ over $\mathbb{Q}_5$). All results are proved strictly under standard
Lean axioms.

## References

* Patrick Erik Bradley, Ángel Morán Ledezma, *Hearing the Serre invariant of a compact $p$-adic
  analytic manifold*, arXiv:2511.20631 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace UnitaryDoubling

open TauCeti
open scoped MeasureTheory NNReal ENNReal ValuativeRel Pointwise Topology

private lemma norm_one_conj_eq_inv {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp)

private lemma circle_coe_ne_zero (z : Circle) : (z : ℂ) ≠ 0 := fun h0 ↦ by
  have := Circle.norm_coe z; rw [h0, norm_zero] at this; norm_num at this

/-! ### 4. Local Tate Gauss Sum, Epsilon Factor, and Gamma Factor -/

section GaussSumAndEpsilon
universe u

/-- Finite unit-group quotient $U_F^{(0)} / U_F^{(f)}$. -/
abbrev UnitQuot (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (f : ℕ) :=
  unitFiltration F 0 ⧸ (unitFiltration F f).subgroupOf (unitFiltration F 0)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma sum_mul_char_eq_zero_of_ne_one {G : Type*} [Group G] [Fintype G]
    (φ : G →* ℂ) (h : ∃ g : G, φ g ≠ 1) : ∑ g : G, φ g = 0 := by
  rcases h with ⟨g₀, hg₀⟩
  have hs : ∑ g : G, φ (g₀ * g) = ∑ g : G, φ g := Equiv.sum_comp (Equiv.mulLeft g₀) φ
  have hmul : φ g₀ * ∑ g : G, φ g = ∑ g : G, φ g := by
    rw [Finset.mul_sum]; simpa only [map_mul] using hs
  exact (mul_eq_zero.mp (by linear_combination hmul)).resolve_left (sub_ne_zero.mpr hg₀)

private lemma sum_addChar_eq_ite {A : Type*} [AddGroup A] [Fintype A]
    (φ : AddChar A ℂ) [Decidable (∀ a : A, φ a = 1)] :
    ∑ a : A, φ a = if ∀ a : A, φ a = 1 then (Fintype.card A : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h; rcases h with ⟨a₀, ha₀⟩
    have hs : ∑ a : A, φ (a₀ + a) = ∑ a : A, φ a := Equiv.sum_comp (Equiv.addLeft a₀) φ
    have hmul : φ a₀ * ∑ a : A, φ a = ∑ a : A, φ a := by
      rw [Finset.mul_sum]; simpa only [φ.map_add_eq_mul] using hs
    exact (mul_eq_zero.mp (by linear_combination hmul)).resolve_left (sub_ne_zero.mpr ha₀)

private instance instFiniteUnitQuot (f : ℕ) : Finite (UnitQuot F f) := by
  have : (unitFiltration F f).IsFiniteRelIndex (unitFiltration F 0) :=
    TauCeti.unitFiltration_isFiniteRelIndex_zero f
  exact Subgroup.finite_quotient_of_finiteIndex

private lemma unitFiltration_zero_mem_valBall {u : Fˣ} (hu : u ∈ unitFiltration F 0) :
    (u : F) ∈ valBall F 0 := by
  rw [valBall_zero]; exact (mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
    (by rw [(normalizedValuation_eq_one_iff u).mpr ((mem_unitFiltration_zero u).mp hu), toAdd_one])

private lemma uniformizer_zpow_mem_valBall {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (e : ℤ) :
    ((ϖ : F) ^ e) ∈ valBall F e := by
  rw [mem_valBall_iff_le_toAdd (zpow_ne_zero e ϖ.ne_zero)]
  have hunit : Units.mk0 ((ϖ : F) ^ e) (zpow_ne_zero e ϖ.ne_zero) = ϖ ^ e := by ext; simp
  rw [hunit, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def (K := F) ϖ).mp hϖ) e,
    toAdd_ofAdd]

private lemma sub_one_mem_valBall_of_mem_unitFiltration {f : ℕ} (hf : 1 ≤ f) {v : Fˣ}
    (hv : v ∈ unitFiltration F f) : ((v : F) - 1) ∈ valBall F (f : ℤ) := by
  by_cases hv1 : (v : F) - 1 = 0
  · rw [hv1]; exact zero_mem_valBall _
  · obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F)
    obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := F) ϖ).mp hϖ
    have hle := (TauCeti.mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ_irr).mp hv
    rw [hπ_eq] at hle; rw [mem_valBall_iff_le_toAdd hv1]
    exact (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow
      ((isUniformizer_def (K := F) ϖ).mp hϖ) (f : ℤ) (Units.mk0 ((v : F) - 1) hv1)).mpr
      (by simpa [zpow_natCast] using hle)

private lemma mem_unitFiltration_of_sub_one_mem_valBall {m : ℕ} {u : Fˣ}
    (hu0 : u ∈ unitFiltration F 0) (hsub : ((u : F) - 1) ∈ valBall F (m : ℤ)) :
    u ∈ unitFiltration F m := by
  cases m with
  | zero => exact hu0
  | succ k =>
    obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer (K := F)
    obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := F) ϖ).mp hϖ
    rw [TauCeti.mem_unitFiltration_succ_valuation k u π hπ_irr, hπ_eq]
    by_cases h0 : (u : F) - 1 = 0
    · rw [h0, map_zero]; exact zero_le
    · rw [mem_valBall_iff_le_toAdd h0] at hsub
      have hle := (TauCeti.le_toAdd_normalizedValuation_iff_valuation_le_zpow
        ((isUniformizer_def (K := F) ϖ).mp hϖ) ((k + 1 : ℕ) : ℤ)
        (Units.mk0 ((u : F) - 1) h0)).mp hsub
      rw [zpow_natCast] at hle; simpa [map_pow] using hle

private lemma tateGaussSum_summand_congr {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {u u' : unitFiltration F 0}
    (heq : (QuotientGroup.mk u : UnitQuot F (charConductor χ)) = QuotientGroup.mk u') :
    (χ (u.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
        ψ ((u.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Fˣ) : F) =
      (χ (u'.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
        ψ ((u'.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Fˣ) : F) := by
  have hv : u.val⁻¹ * u'.val ∈ unitFiltration F (charConductor χ) :=
    (Subgroup.mem_subgroupOf).mp (QuotientGroup.eq.mp heq)
  set v : Fˣ := u.val⁻¹ * u'.val; have hu' : u'.val = u.val * v := by simp [v]
  set e : ℤ := addCharCond ψ - (charConductor χ : ℤ)
  have hχ_eq : χ (u'.val * ϖ ^ e) = χ (u.val * ϖ ^ e) := by
    rw [hu', mul_right_comm, map_mul, charConductor_spec χ v hv, mul_one]
  rw [hχ_eq]; congr 1
  have hdiff : ((u'.val * ϖ ^ e : Fˣ) : F) =
      ((u.val * ϖ ^ e : Fˣ) : F) + (u.val : F) * ((v : F) - 1) * ((ϖ : F) ^ e) := by
    rw [hu']; push_cast; ring
  rw [hdiff, ψ.map_add_eq_mul]
  have hprod := mul_mem_valBall (mul_mem_valBall (unitFiltration_zero_mem_valBall u.property)
    (sub_one_mem_valBall_of_mem_unitFiltration hf hv)) (uniformizer_zpow_mem_valBall hϖ e)
  rw [show (0 : ℤ) + (charConductor χ : ℤ) + e = addCharCond ψ by ring] at hprod
  rw [(addCharCond_spec hψ).1 _ hprod, mul_one]

/-- Raw finite-group local Tate Gauss sum $W(\psi, \chi, \varpi)$. -/
noncomputable def tateGaussSumRaw (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) (ϖ : Fˣ) : ℂ :=
  let _ : Fintype (UnitQuot F (charConductor χ)) := Fintype.ofFinite _
  ((Nat.card 𝓀[F] : ℂ) ^ (-(charConductor χ : ℂ) / 2)) *
    ∑ u : UnitQuot F (charConductor χ),
      (χ (u.out.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
        ψ ((u.out.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Fˣ) : F)

/-- Explicit finite-sum expansion of `tateGaussSumRaw` over `UnitQuot F (charConductor χ)`. -/
theorem tateGaussSumRaw_eq_sum_lift (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) (ϖ : Fˣ)
    [Fintype (UnitQuot F (charConductor χ))] :
    tateGaussSumRaw ψ χ ϖ =
      ((Nat.card 𝓀[F] : ℂ) ^ (-(charConductor χ : ℂ) / 2)) *
        ∑ u : UnitQuot F (charConductor χ),
          (χ (u.out.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
            ψ ((u.out.val * ϖ ^ (addCharCond ψ - (charConductor χ : ℤ)) : Fˣ) : F) := by
  unfold tateGaussSumRaw; convert rfl

theorem tateGaussSumRaw_eq_of_isUniformizer {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ)
    {ϖ₁ ϖ₂ : Fˣ} (hϖ₁ : IsUniformizer F ϖ₁) (hϖ₂ : IsUniformizer F ϖ₂) :
    tateGaussSumRaw ψ χ ϖ₁ = tateGaussSumRaw ψ χ ϖ₂ := by
  let _ : Fintype (UnitQuot F (charConductor χ)) := Fintype.ofFinite _
  rw [tateGaussSumRaw_eq_sum_lift, tateGaussSumRaw_eq_sum_lift]; congr 1
  set e : ℤ := addCharCond ψ - (charConductor χ : ℤ)
  have hw_mem := mul_inv_mem_unitFiltration_zero
    ((isUniformizer_def (K := F) ϖ₂).mp hϖ₂) ((isUniformizer_def (K := F) ϖ₁).mp hϖ₁)
  set w : unitFiltration F 0 := ⟨(ϖ₂ * ϖ₁⁻¹) ^ e, (unitFiltration F 0).zpow_mem hw_mem e⟩
  have hshift :
      (∑ u : UnitQuot F (charConductor χ),
          (χ ((u * QuotientGroup.mk w).out.val * ϖ₁ ^ e) : ℂ)⁻¹ *
            ψ (((u * QuotientGroup.mk w).out.val * ϖ₁ ^ e : Fˣ) : F)) =
        ∑ u : UnitQuot F (charConductor χ),
          (χ (u.out.val * ϖ₁ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ₁ ^ e : Fˣ) : F) :=
    Equiv.sum_comp (Equiv.mulRight (QuotientGroup.mk w : UnitQuot F (charConductor χ)))
      (fun u : UnitQuot F (charConductor χ) ↦
        (χ (u.out.val * ϖ₁ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ₁ ^ e : Fˣ) : F))
  rw [← hshift]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmk : (QuotientGroup.mk (u.out * w) : UnitQuot F (charConductor χ)) =
      u * QuotientGroup.mk w := by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  rw [← tateGaussSum_summand_congr hψ hf hϖ₁ (hmk.trans (QuotientGroup.out_eq' _).symm)]
  have hprod : (u.out * w).val * ϖ₁ ^ e = u.out.val * ϖ₂ ^ e := by
    change u.out.val * (ϖ₂ * ϖ₁⁻¹) ^ e * ϖ₁ ^ e = u.out.val * ϖ₂ ^ e
    rw [mul_zpow, mul_assoc, mul_assoc, inv_zpow, inv_mul_cancel, mul_one]
  rw [hprod]

theorem tateGaussSumRaw_scaleAddChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    (a : Fˣ) :
    tateGaussSumRaw (scaleAddChar (a : F) ψ) χ ϖ = (χ a : ℂ) * tateGaussSumRaw ψ χ ϖ := by
  let _ : Fintype (UnitQuot F (charConductor χ)) := Fintype.ofFinite _
  rw [tateGaussSumRaw_eq_sum_lift, tateGaussSumRaw_eq_sum_lift, mul_left_comm]
  congr 1; rw [Finset.mul_sum]
  set v : ℤ := (normalizedValuation F a).toAdd; set e : ℤ := addCharCond ψ - (charConductor χ : ℤ)
  have he' : addCharCond (scaleAddChar (a : F) ψ) - (charConductor χ : ℤ) = e - v := by
    rw [addCharCond_scaleAddChar a hψ]; ring
  set ua : unitFiltration F 0 :=
    ⟨a * ϖ ^ (-v), mul_zpow_neg_mem_unitFiltration_zero ((isUniformizer_def (K := F) ϖ).mp hϖ) a⟩
  have hshift :
      (∑ u : UnitQuot F (charConductor χ),
          (χ a : ℂ) * ((χ ((QuotientGroup.mk ua * u).out.val * ϖ ^ e) : ℂ)⁻¹ *
            ψ (((QuotientGroup.mk ua * u).out.val * ϖ ^ e : Fˣ) : F))) =
        ∑ u : UnitQuot F (charConductor χ),
          (χ a : ℂ) * ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)) :=
    Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk ua : UnitQuot F (charConductor χ)))
      (fun u : UnitQuot F (charConductor χ) ↦
        (χ a : ℂ) * ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)))
  rw [← hshift]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hmk : (QuotientGroup.mk (ua * u.out) : UnitQuot F (charConductor χ)) =
      QuotientGroup.mk ua * u := by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
  rw [← tateGaussSum_summand_congr hψ hf hϖ (hmk.trans (QuotientGroup.out_eq' _).symm)]
  have harg : (ua * u.out).val * ϖ ^ e = a * (u.out.val * ϖ ^ (e - v)) := by
    change (a * ϖ ^ (-v)) * u.out.val * ϖ ^ e = a * (u.out.val * ϖ ^ (e - v))
    rw [mul_assoc, mul_assoc, mul_left_comm (ϖ ^ (-v)), ← zpow_add, show -v + e = e - v by ring]
  rw [he', harg, scaleAddChar_apply, Units.val_mul, map_mul, Circle.coe_mul, mul_inv]
  field_simp [circle_coe_ne_zero (χ a)]
  simp only [Units.val_mul, map_mul, Circle.coe_mul, mul_assoc]; ring

theorem tateGaussSumRaw_conj {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (ϖ : Fˣ) :
    starRingEnd ℂ (tateGaussSumRaw ψ χ ϖ) = tateGaussSumRaw ψ⁻¹ χ⁻¹ ϖ := by
  have hcond_eq : charConductor χ⁻¹ = charConductor χ := charConductor_inv χ
  let _ : Fintype (UnitQuot F (charConductor χ)) := Fintype.ofFinite _
  let _ : Fintype (UnitQuot F (charConductor χ⁻¹)) := Fintype.ofFinite _
  rw [tateGaussSumRaw_eq_sum_lift, tateGaussSumRaw_eq_sum_lift, map_mul]; congr 1
  · have hq : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    rw [hcond_eq, ← Complex.ofReal_natCast,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hq.le, Complex.conj_ofReal]
    congr 2; simp only [map_div₀, map_neg, map_natCast, map_ofNat]
  · rw [map_sum]
    refine Finset.sum_equiv (Equiv.cast (congrArg (UnitQuot F) hcond_eq.symm))
      (fun _ ↦ by simp) (fun u _ ↦ ?_)
    have hcast_out : ∀ {n m : ℕ} (hnm : n = m) (x : UnitQuot F n),
        (Equiv.cast (congrArg (UnitQuot F) hnm) x).out = x.out := fun hnm x ↦ by subst hnm; rfl
    rw [hcast_out hcond_eq.symm u, hcond_eq, addCharCond_inv hψ, map_mul, map_inv₀,
      norm_one_conj_eq_inv (Circle.norm_coe _), inv_inv, norm_one_conj_eq_inv (hψ.2.1 _)]
    congr 1
    · change _ = (((χ _)⁻¹ : Circle) : ℂ)⁻¹
      rw [Circle.coe_inv_eq_conj, norm_one_conj_eq_inv (Circle.norm_coe _), inv_inv]
    · rw [← ψ.map_neg_eq_inv, AddChar.inv_apply]

private lemma sum_addChar_unitQuot_eq {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {f : ℕ} (hf : 1 ≤ f) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    [Fintype (UnitQuot F f)] (w : unitFiltration F 0)
    [Decidable (w.val ∈ unitFiltration F f)] [Decidable (w.val ∈ unitFiltration F (f - 1))] :
    ∑ u : UnitQuot F f,
        ψ ((u.out.val : F) * (1 - (w.val : F)) * (ϖ : F) ^ (addCharCond ψ - (f : ℤ))) =
      (if w.val ∈ unitFiltration F f then ((Nat.card 𝓀[F] : ℂ) ^ f) else 0) -
        (if w.val ∈ unitFiltration F (f - 1) then ((Nat.card 𝓀[F] : ℂ) ^ (f - 1)) else 0) := by
  classical
  set e : ℤ := addCharCond ψ - (f : ℤ); set α : F := (1 - (w.val : F)) * (ϖ : F) ^ e
  have hw0 : (w.val : F) ∈ (𝒪[F] : Set F) := by
    rw [← valBall_zero]; exact unitFiltration_zero_mem_valBall w.property
  have hw_int : (1 - (w.val : F)) ∈ (𝒪[F] : Set F) := (𝒪[F]).sub_mem (𝒪[F]).one_mem hw0
  have hα_mem : α ∈ valBall F e := by
    have h := mul_mem_valBall (by rwa [valBall_zero]) (uniformizer_zpow_mem_valBall hϖ e)
    rwa [zero_add] at h
  set I : Ideal 𝒪[F] := 𝓂[F] ^ f
  have hI_triv : ∀ z : 𝒪[F], z ∈ I → ψ ((z : F) * α) = 1 := fun z hz ↦ by
    have hprod := mul_mem_valBall
      (by rw [valBall_natCast_eq_image_maximalIdeal_pow]; exact ⟨z, hz, rfl⟩)
      hα_mem
    rw [show (f : ℤ) + e = addCharCond ψ by ring] at hprod; exact (addCharCond_spec hψ).1 _ hprod
  let φ : AddChar (𝒪[F] ⧸ I) ℂ :=
    { toFun := fun x ↦ Quotient.liftOn' x (fun z : 𝒪[F] ↦ ψ ((z : F) * α)) (fun x y hxy ↦ by
        rw [show ((x : 𝒪[F]) : F) * α = ((y : 𝒪[F]) : F) * α + (((x - y : 𝒪[F]) : F) * α) by
          push_cast; ring, ψ.map_add_eq_mul,
          hI_triv (x - y) ((Submodule.quotientRel_def I).mp hxy), mul_one])
      map_zero_eq_one' := by change ψ ((0 : F) * α) = 1; simp [ψ.map_zero_eq_one]
      map_add_eq_mul' := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ by
        change ψ (((x + y : 𝒪[F]) : F) * α) = ψ ((x : F) * α) * ψ ((y : F) * α)
        push_cast; rw [add_mul, ψ.map_add_eq_mul] }
  have hφ_mk : ∀ z : 𝒪[F], φ (Ideal.Quotient.mk I z) = ψ ((z : F) * α) := fun _ ↦ rfl
  have hcard_R : Nat.card (𝒪[F] ⧸ I) = Nat.card 𝓀[F] ^ f :=
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow f
  have : Finite (𝒪[F] ⧸ I) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_R]; exact pow_ne_zero f Nat.card_pos.ne')
  let _ : Fintype (𝒪[F] ⧸ I) := Fintype.ofFinite _
  set M_f : AddSubgroup (𝒪[F] ⧸ I) := (𝓂[F].map (Ideal.Quotient.mk I)).toAddSubgroup
  have hmem_Mf : ∀ z : 𝒪[F], Ideal.Quotient.mk I z ∈ M_f ↔ z ∈ 𝓂[F] := fun z ↦
    ⟨fun hz ↦ by
      rcases (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz with
        ⟨y, hy, heq⟩
      rw [show z = y + (z - y) by ring]
      exact 𝓂[F].add_mem hy (Ideal.pow_le_self (by omega) (Ideal.Quotient.eq.mp heq.symm)),
    fun hz ↦ Ideal.mem_map_of_mem _ hz⟩
  let toR : UnitQuot F f → {x : 𝒪[F] ⧸ I // x ∉ M_f} := fun u ↦
    ⟨Ideal.Quotient.mk I (TauCeti.unitFiltrationToIntegerUnits 0 u.out : 𝒪[F]),
      (hmem_Mf _).not.mpr ((IsLocalRing.notMem_maximalIdeal).mpr
        (TauCeti.unitFiltrationToIntegerUnits 0 u.out).isUnit)⟩
  have htoR_bij : Function.Bijective toR := ⟨fun u₁ u₂ h ↦ by
    have hdiff_ball : ((u₁.out.val : F) - (u₂.out.val : F)) ∈ valBall F (f : ℤ) := by
      rw [valBall_natCast_eq_image_maximalIdeal_pow]
      exact ⟨_, Ideal.Quotient.eq.mp (congrArg Subtype.val h),
        by simp [TauCeti.coe_unitFiltrationToIntegerUnits]⟩
    have hsub1 : ((u₂.out.val⁻¹ * u₁.out.val : Fˣ) : F) - 1 ∈ valBall F (f : ℤ) := by
      rw [show ((u₂.out.val⁻¹ * u₁.out.val : Fˣ) : F) - 1 =
        ((u₂.out.val⁻¹ : Fˣ) : F) * ((u₁.out.val : F) - (u₂.out.val : F)) by push_cast; field_simp]
      have h2 := mul_mem_valBall
        (unitFiltration_zero_mem_valBall ((unitFiltration F 0).inv_mem u₂.out.property)) hdiff_ball
      rwa [zero_add] at h2
    have hmem_uf := mem_unitFiltration_of_sub_one_mem_valBall
      ((unitFiltration F 0).mul_mem
          ((unitFiltration F 0).inv_mem u₂.out.property) u₁.out.property) hsub1
    have hrel : (u₁.out⁻¹ * u₂.out) ∈ (unitFiltration F f).subgroupOf (unitFiltration F 0) :=
      (Subgroup.mem_subgroupOf).mpr
        (by simpa [mul_inv_rev] using (unitFiltration F f).inv_mem hmem_uf)
    simpa [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hrel,
  fun ⟨x, hx⟩ ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hz_unit : IsUnit z := (IsLocalRing.notMem_maximalIdeal).mp (by rwa [← hmem_Mf])
    set u0 := TauCeti.unitFiltrationZeroEquivIntegerUnits.symm hz_unit.unit
    refine ⟨QuotientGroup.mk u0, Subtype.ext ?_⟩
    change Ideal.Quotient.mk I (TauCeti.unitFiltrationToIntegerUnits 0
      (QuotientGroup.mk u0 : UnitQuot F f).out : 𝒪[F]) = Ideal.Quotient.mk I z
    have hrel : u0⁻¹ * (QuotientGroup.mk u0 : UnitQuot F f).out ∈
        (unitFiltration F f).subgroupOf (unitFiltration F 0) :=
      QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
    have hdiff_F : (((TauCeti.unitFiltrationToIntegerUnits 0
        (QuotientGroup.mk u0 : UnitQuot F f).out : 𝒪[F]) - z : 𝒪[F]) : F) ∈ valBall F (f : ℤ) := by
      have hu0_eq : (u0.val : F) = (z : F) := by
        simp [u0, TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm]
      rw [show (((TauCeti.unitFiltrationToIntegerUnits 0
          (QuotientGroup.mk u0 : UnitQuot F f).out : 𝒪[F]) - z : 𝒪[F]) : F) =
          (z : F) * (((u0.val⁻¹ * (QuotientGroup.mk u0 : UnitQuot F f).out.val : Fˣ) : F) - 1) by
        rw [AddSubgroupClass.coe_sub, TauCeti.coe_unitFiltrationToIntegerUnits, ← hu0_eq]
        push_cast; field_simp]
      have h2 := mul_mem_valBall (by rw [valBall_zero]; exact z.property)
        (sub_one_mem_valBall_of_mem_unitFiltration hf hrel)
      rwa [zero_add] at h2
    rw [valBall_natCast_eq_image_maximalIdeal_pow] at hdiff_F
    rcases hdiff_F with ⟨y, hy, hy_eq⟩
    exact Ideal.Quotient.eq.mpr ((Subtype.ext hy_eq.symm : _ = y) ▸ hy)⟩
  have hsum_split : ∑ u : UnitQuot F f, ψ ((u.out.val : F) * α) =
      (∑ x : 𝒪[F] ⧸ I, φ x) - ∑ x : M_f, φ x.val := by
    have hcomp : ∑ u : UnitQuot F f, ψ ((u.out.val : F) * α) =
        ∑ x : {x : 𝒪[F] ⧸ I // x ∉ M_f}, φ x.val := by
      rw [← Equiv.sum_comp (Equiv.ofBijective toR htoR_bij) (fun x ↦ φ x.val)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change ψ ((u.out.val : F) * α) =
        φ (Ideal.Quotient.mk I (TauCeti.unitFiltrationToIntegerUnits 0 u.out : 𝒪[F]))
      rw [hφ_mk, TauCeti.coe_unitFiltrationToIntegerUnits]
    rw [hcomp]; exact eq_sub_of_add_eq' (Fintype.sum_subtype_add_sum_subtype (· ∈ M_f) φ)
  rw [show (∑ u : UnitQuot F f, ψ ((u.out.val : F) * (1 - (w.val : F)) * (ϖ : F) ^ e)) =
      ∑ u : UnitQuot F f, ψ ((u.out.val : F) * α) from
      Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc], hsum_split]
  have hsum_R : ∑ x : 𝒪[F] ⧸ I, φ x =
      if w.val ∈ unitFiltration F f then ((Nat.card 𝓀[F] : ℂ) ^ f) else 0 := by
    rw [sum_addChar_eq_ite φ]
    have hiff : (∀ x : 𝒪[F] ⧸ I, φ x = 1) ↔ w.val ∈ unitFiltration F f := ⟨fun hall ↦ by
      have hα_ball := mem_valBall_addCharCond_of_forall_integer hψ fun x hx ↦ by
        simpa [mul_comm, hφ_mk] using hall (Ideal.Quotient.mk I ⟨x, hx⟩)
      have h1 := neg_mem_valBall (mul_mem_valBall hα_ball (uniformizer_zpow_mem_valBall hϖ (-e)))
      rw [show -(α * (ϖ : F) ^ (-e)) = (w.val : F) - 1 by
          simp only [α, mul_assoc, ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, mul_one]; ring,
        show addCharCond ψ + -e = (f : ℤ) by ring] at h1
      exact mem_unitFiltration_of_sub_one_mem_valBall w.property h1,
    fun hwf x ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x; rw [hφ_mk]
      have hw_sub : (1 - (w.val : F)) ∈ valBall F (f : ℤ) := by
        simpa [neg_sub] using neg_mem_valBall (sub_one_mem_valBall_of_mem_unitFiltration hf hwf)
      have hprod := mul_mem_valBall (by rw [valBall_zero]; exact z.property)
        (mul_mem_valBall hw_sub (uniformizer_zpow_mem_valBall hϖ e))
      rw [show (0 : ℤ) + ((f : ℤ) + e) = addCharCond ψ by ring] at hprod
      exact (addCharCond_spec hψ).1 _ hprod⟩
    rw [if_congr hiff rfl rfl]; congr 1; rw [← Nat.card_eq_fintype_card, hcard_R, Nat.cast_pow]
  let φM : AddChar M_f ℂ :=
    { toFun := fun x ↦ φ x.val, map_zero_eq_one' := φ.map_zero_eq_one,
      map_add_eq_mul' := fun x y ↦ φ.map_add_eq_mul x.val y.val }
  have hcard_M : Nat.card M_f = Nat.card 𝓀[F] ^ (f - 1) := by
    have hrel := TauCeti.IsDiscreteValuationRing.relIndex_maximalIdeal_pow_add (S := 𝒪[F]) 1 (f - 1)
    rw [show 1 + (f - 1) = f by omega, pow_one] at hrel
    let g0 : 𝓂[F].toAddSubgroup →+ (𝒪[F] ⧸ I) :=
      (Ideal.Quotient.mk I).toAddMonoidHom.comp 𝓂[F].toAddSubgroup.subtype
    let g : 𝓂[F].toAddSubgroup →+ g0.range := g0.rangeRestrict
    have hg_ker : g.ker = I.toAddSubgroup.addSubgroupOf 𝓂[F].toAddSubgroup := by
      ext ⟨z, hz⟩; change g ⟨z, hz⟩ = 0 ↔ z ∈ I; rw [Subtype.ext_iff]
      exact Ideal.Quotient.eq_zero_iff_mem
    have heq_sub : M_f = g0.range := by
      ext x; simp only [M_f, g0, Submodule.mem_toAddSubgroup, AddMonoidHom.mem_range,
        AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, Subtype.exists,
        Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨a, ha, h1, h2⟩, fun ⟨a, ha, h1, h2⟩ ↦ ⟨a, ha, h1, h2⟩⟩
    rw [heq_sub, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g
      (AddMonoidHom.rangeRestrict_surjective _)).toEquiv, hg_ker]; exact hrel
  have hsum_M : ∑ x : M_f, φ x.val =
      if w.val ∈ unitFiltration F (f - 1) then ((Nat.card 𝓀[F] : ℂ) ^ (f - 1)) else 0 := by
    change ∑ x : M_f, φM x = _; rw [sum_addChar_eq_ite φM]
    obtain ⟨π, hπ_irr, hπ_eq⟩ := (isUniformizer_iff_exists_irreducible (K := F) ϖ).mp hϖ
    have hiff : (∀ x : M_f, φM x = 1) ↔ w.val ∈ unitFiltration F (f - 1) := ⟨fun hall ↦ by
      have hϖα : (ϖ : F) * α ∈ valBall F (addCharCond ψ) :=
        mem_valBall_addCharCond_of_forall_integer hψ fun x hx ↦ by
          have hπx : π * ⟨x, hx⟩ ∈ 𝓂[F] := by
            rw [Irreducible.maximalIdeal_eq_of_preValuationRing hπ_irr, Ideal.mem_span_singleton]
            exact dvd_mul_right π _
          have h1 := hall ⟨Ideal.Quotient.mk I (π * ⟨x, hx⟩), (hmem_Mf _).mpr hπx⟩
          change ψ (((π * ⟨x, hx⟩ : 𝒪[F]) : F) * α) = 1 at h1
          rw [Subring.coe_mul, hπ_eq] at h1
          rwa [show (ϖ : F) * x * α = (ϖ : F) * α * x by ring] at h1
      have h1 := neg_mem_valBall (mul_mem_valBall hϖα (uniformizer_zpow_mem_valBall hϖ (-(e + 1))))
      have h2 : -((ϖ : F) * α * (ϖ : F) ^ (-(e + 1))) = (w.val : F) - 1 := by
        simp only [α]
        have hz : (ϖ : F) * ((1 - (w.val : F)) * (ϖ : F) ^ e) * (ϖ : F) ^ (-(e + 1)) =
            (1 - (w.val : F)) * ((ϖ : F) ^ (1 : ℤ) * (ϖ : F) ^ e * (ϖ : F) ^ (-(e + 1))) := by
          rw [zpow_one]; ring
        rw [hz, ← zpow_add₀ ϖ.ne_zero, ← zpow_add₀ ϖ.ne_zero,
          show (1 : ℤ) + e + -(e + 1) = 0 by ring, zpow_zero, mul_one]; ring
      rw [h2, show addCharCond ψ + -(e + 1) = ((f - 1 : ℕ) : ℤ) by omega] at h1
      exact mem_unitFiltration_of_sub_one_mem_valBall w.property h1,
    fun hw_pred ⟨x, hx⟩ ↦ by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hz_ball : (z : F) ∈ valBall F 1 := by
        have h := valBall_natCast_eq_image_maximalIdeal_pow (F := F) 1
        rw [Nat.cast_one, pow_one] at h; rw [h]; exact ⟨z, (hmem_Mf z).mp hx, rfl⟩
      have hw_sub : (1 - (w.val : F)) ∈ valBall F ((f - 1 : ℕ) : ℤ) := by
        by_cases hf1 : f = 1
        · subst hf1; simpa [valBall_zero] using hw_int
        · simpa [neg_sub] using neg_mem_valBall
            (sub_one_mem_valBall_of_mem_unitFiltration (by omega) hw_pred)
      have hprod := mul_mem_valBall hz_ball
        (mul_mem_valBall hw_sub (uniformizer_zpow_mem_valBall hϖ e))
      rw [show (1 : ℤ) + (((f - 1 : ℕ) : ℤ) + e) = addCharCond ψ by omega] at hprod
      exact (addCharCond_spec hψ).1 _ hprod⟩
    rw [if_congr hiff rfl rfl]; congr 1; rw [← Nat.card_eq_fintype_card, hcard_M, Nat.cast_pow]
  rw [hsum_R, hsum_M]

/-- **Exact magnitude theorem for local Tate Gauss sums**: $\|W(\psi, \chi, \varpi)\| = 1$. -/
theorem norm_tateGaussSumRaw {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    ‖tateGaussSumRaw ψ χ ϖ‖ = 1 := by
  classical
  let _ : Fintype (UnitQuot F (charConductor χ)) := Fintype.ofFinite _
  set f := charConductor χ; set e : ℤ := addCharCond ψ - (f : ℤ)
  set q : ℂ := (Nat.card 𝓀[F] : ℂ)
  set S : ℂ := ∑ u : UnitQuot F f,
    (χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)
  have hS_star : S * starRingEnd ℂ S = q ^ f := by
    have hstar : starRingEnd ℂ S = ∑ v : UnitQuot F f,
        (χ (v.out.val * ϖ ^ e) : ℂ) * ψ (-((v.out.val * ϖ ^ e : Fˣ) : F)) := by
      simp only [S, map_sum, map_mul, map_inv₀]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [norm_one_conj_eq_inv (Circle.norm_coe _), inv_inv,
          norm_one_conj_eq_inv (hψ.2.1 _), ← ψ.map_neg_eq_inv]
    rw [hstar, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hstep1 :
        ∑ u : UnitQuot F f, ∑ v : UnitQuot F f,
          ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)) *
            ((χ (v.out.val * ϖ ^ e) : ℂ) * ψ (-((v.out.val * ϖ ^ e : Fˣ) : F))) =
        ∑ u : UnitQuot F f, ∑ w : UnitQuot F f,
          (χ w.out.val : ℂ) * ψ ((u.out.val : F) * (1 - (w.out.val : F)) * (ϖ : F) ^ e) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hshift :
          (∑ w : UnitQuot F f,
            ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)) *
              ((χ ((w * u).out.val * ϖ ^ e) : ℂ) * ψ (-(((w * u).out.val * ϖ ^ e : Fˣ) : F)))) =
          ∑ v : UnitQuot F f,
            ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)) *
              ((χ (v.out.val * ϖ ^ e) : ℂ) * ψ (-((v.out.val * ϖ ^ e : Fˣ) : F))) :=
        Equiv.sum_comp (Equiv.mulRight u) (fun v : UnitQuot F f ↦
          ((χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * ψ ((u.out.val * ϖ ^ e : Fˣ) : F)) *
            ((χ (v.out.val * ϖ ^ e) : ℂ) * ψ (-((v.out.val * ϖ ^ e : Fˣ) : F))))
      rw [← hshift]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hrel : (w * u).out⁻¹ * (w.out * u.out) ∈
          (unitFiltration F f).subgroupOf (unitFiltration F 0) :=
        QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq', QuotientGroup.mk_mul,
          QuotientGroup.out_eq', QuotientGroup.out_eq'])
      set δ : Fˣ := (w * u).out.val⁻¹ *
          (w.out.val * u.out.val); have hδ : δ ∈ unitFiltration F f := hrel
      have hwu : (w * u).out.val = w.out.val * u.out.val * δ⁻¹ := by
        simp [δ, mul_assoc, mul_left_comm, mul_comm]
      have hχ_eq : (χ (u.out.val * ϖ ^ e) : ℂ)⁻¹ * (χ ((w * u).out.val * ϖ ^ e) : ℂ) =
          (χ w.out.val : ℂ) := by
        have hχm : χ ((w * u).out.val * ϖ ^ e) = χ w.out.val * χ (u.out.val * ϖ ^ e) := by
          rw [show (w * u).out.val * ϖ ^ e = w.out.val * (u.out.val * ϖ ^ e) * δ⁻¹ by
            rw [hwu]; simp [mul_assoc, mul_comm, mul_left_comm],
            map_mul, map_mul, map_inv, charConductor_spec χ δ hδ, inv_one, mul_one]
        rw [hχm, Circle.coe_mul, mul_comm (χ w.out.val : ℂ),
          inv_mul_cancel_left₀ (circle_coe_ne_zero _)]
      have hψ_eq : ψ ((u.out.val * ϖ ^ e : Fˣ) : F) * ψ (-(((w * u).out.val * ϖ ^ e : Fˣ) : F)) =
          ψ ((u.out.val : F) * (1 - (w.out.val : F)) * (ϖ : F) ^ e) := by
        rw [← ψ.map_add_eq_mul,
          show ((u.out.val * ϖ ^ e : Fˣ) : F) + -(((w * u).out.val * ϖ ^ e : Fˣ) : F) =
            (u.out.val : F) * (1 - (w.out.val : F)) * (ϖ : F) ^ e +
              (w.out.val : F) * (u.out.val : F) * (1 - ((δ⁻¹ : Fˣ) : F)) * (ϖ : F) ^ e by
            rw [hwu]; push_cast; ring, ψ.map_add_eq_mul]
        have hδ_ball : (1 - ((δ⁻¹ : Fˣ) : F)) ∈ valBall F (f : ℤ) := by
          simpa [neg_sub] using neg_mem_valBall
            (sub_one_mem_valBall_of_mem_unitFiltration hf ((unitFiltration F f).inv_mem hδ))
        have hprod := mul_mem_valBall (mul_mem_valBall (mul_mem_valBall
          (unitFiltration_zero_mem_valBall w.out.property)
              (unitFiltration_zero_mem_valBall u.out.property))
          hδ_ball) (uniformizer_zpow_mem_valBall hϖ e)
        rw [show (0 : ℤ) + 0 + (f : ℤ) + e = addCharCond ψ by ring] at hprod
        rw [(addCharCond_spec hψ).1 _ hprod, mul_one]
      rw [mul_mul_mul_comm, hχ_eq, hψ_eq]
    rw [hstep1, Finset.sum_comm]
    have hinner : ∀ w : UnitQuot F f,
        ∑ u : UnitQuot F f,
          (χ w.out.val : ℂ) * ψ ((u.out.val : F) * (1 - (w.out.val : F)) * (ϖ : F) ^ e) =
          (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F f then q ^ f else 0) -
          (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F (f - 1) then q ^ (f - 1) else 0) :=
      fun w ↦ by rw [← Finset.mul_sum, sum_addChar_unitQuot_eq hψ hf hϖ, mul_sub]
    rw [Finset.sum_congr rfl fun w _ ↦ hinner w, Finset.sum_sub_distrib]
    have hsum1 : ∑ w : UnitQuot F f,
        (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F f then q ^ f else 0) = q ^ f := by
      have hterm : ∀ w : UnitQuot F f,
          (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F f then q ^ f else 0) =
            if w = 1 then q ^ f else 0 := fun w ↦ by
        have hiff : w.out.val ∈ unitFiltration F f ↔ w = 1 := by
          have hq := QuotientGroup.eq_one_iff
            (N := (unitFiltration F f).subgroupOf (unitFiltration F 0)) w.out
          rw [QuotientGroup.out_eq'] at hq; exact hq.symm
        by_cases hw : w = 1
        · rw [ite_eq_left (hiff.mpr hw), ite_eq_left hw,
            charConductor_spec χ w.out.val (hiff.mpr hw), Circle.coe_one, one_mul]
        · rw [ite_eq_right (fun h ↦ hw (hiff.mp h)), ite_eq_right hw, mul_zero]
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w]; simp
    have hsum2 : ∑ w : UnitQuot F f,
        (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F (f - 1) then q ^ (f - 1) else 0) =
            0 := by
      set H : Subgroup (UnitQuot F f) :=
        ((unitFiltration F (f - 1)).subgroupOf (unitFiltration F 0)).map
          (QuotientGroup.mk' ((unitFiltration F f).subgroupOf (unitFiltration F 0)))
      have hmem_H : ∀ w : UnitQuot F f, w ∈ H ↔ w.out.val ∈ unitFiltration F (f - 1) := fun w ↦
        ⟨fun ⟨x, hx, hxq⟩ ↦ by
          have hrel : x.val⁻¹ * w.out.val ∈ unitFiltration F f := (Subgroup.mem_subgroupOf).mp
            (QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq']; exact hxq))
          simpa [mul_inv_cancel_left] using (unitFiltration F (f - 1)).mul_mem hx
            (unitFiltration_antitone (by omega : f - 1 ≤ f) hrel),
        fun hw ↦ ⟨w.out, hw, QuotientGroup.out_eq' w⟩⟩
      have hterm : ∑ w : UnitQuot F f,
          (χ w.out.val : ℂ) * (if w.out.val ∈ unitFiltration F (f - 1) then q ^ (f - 1) else 0) =
          q ^ (f - 1) * ∑ w : H, (χ w.val.out.val : ℂ) := by
        rw [Finset.mul_sum]
        have hfilt : ∑ w : H, q ^ (f - 1) * (χ w.val.out.val : ℂ) =
            ∑ w : UnitQuot F f, if w ∈ H then q ^ (f - 1) * (χ w.out.val : ℂ) else 0 := by
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H)
            (fun w : UnitQuot F f ↦ if w ∈ H then q ^ (f - 1) * (χ w.out.val : ℂ) else 0),
            Finset.sum_eq_zero (s := Finset.univ) (f := fun w : {x : UnitQuot F f // ¬ x ∈ H} ↦
              if w.val ∈ H then q ^ (f - 1) * (χ w.val.out.val : ℂ) else 0)
              (fun w _ ↦ ite_eq_right w.property), add_zero]
          exact Finset.sum_congr rfl fun w _ ↦ (ite_eq_left w.property).symm
        rw [hfilt]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hw : w ∈ H
        · rw [ite_eq_left ((hmem_H w).mp hw), ite_eq_left hw, mul_comm]
        · rw [ite_eq_right (fun h ↦ hw ((hmem_H w).mpr h)), ite_eq_right hw, mul_zero]
      rw [hterm]
      let φH : H →* ℂ :=
        { toFun := fun w ↦ (χ w.val.out.val : ℂ)
          map_one' := by
            have h1 : (1 : UnitQuot F f).out.val ∈ unitFiltration F f :=
              (QuotientGroup.eq_one_iff (N := (unitFiltration F f).subgroupOf
                (unitFiltration F 0)) (1 : UnitQuot F f).out).mp (QuotientGroup.out_eq' _)
            change (χ (1 : UnitQuot F f).out.val : ℂ) = 1
            rw [charConductor_spec χ _ h1, Circle.coe_one]
          map_mul' := fun w₁ w₂ ↦ by
            have hrel : (w₁.val * w₂.val).out⁻¹ * (w₁.val.out * w₂.val.out) ∈
                (unitFiltration F f).subgroupOf (unitFiltration F 0) :=
              QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq', QuotientGroup.mk_mul,
                QuotientGroup.out_eq', QuotientGroup.out_eq'])
            have h1 : χ ((w₁.val * w₂.val).out.val⁻¹ * (w₁.val.out.val * w₂.val.out.val)) = 1 :=
              charConductor_spec χ _ hrel
            rw [map_mul, map_inv, inv_mul_eq_one] at h1
            exact congrArg (fun z : Circle ↦ (z : ℂ)) (h1.trans (map_mul χ _ _)) }
      have hφH_ne : ∃ w : H, φH w ≠ 1 := by
        obtain ⟨u, hu_mem, hu_ne⟩ := exists_unitFiltration_pred_ne_one hf
        have hu0 : u ∈ unitFiltration F 0 := unitFiltration_antitone (Nat.zero_le _) hu_mem
        set q0 : UnitQuot F f := QuotientGroup.mk ⟨u, hu0⟩
        refine ⟨⟨q0, ⟨⟨u, hu0⟩, hu_mem, rfl⟩⟩, ?_⟩
        have hrel : q0.out⁻¹ * ⟨u, hu0⟩ ∈
            (unitFiltration F f).subgroupOf (unitFiltration F 0) :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' q0)
        have h1 : χ (q0.out.val⁻¹ * u) = 1 := charConductor_spec χ _ hrel
        rw [map_mul, map_inv, inv_mul_eq_one] at h1
        change (χ q0.out.val : ℂ) ≠ 1; rw [h1]; exact fun h ↦ hu_ne (Subtype.ext h)
      rw [show (∑ w : H, (χ w.val.out.val : ℂ)) = ∑ w : H, φH w from rfl,
        sum_mul_char_eq_zero_of_ne_one φH hφH_ne, mul_zero]
    rw [hsum1, hsum2, sub_zero]
  have hS_norm_sq : ‖S‖ ^ 2 = (Nat.card 𝓀[F] : ℝ) ^ f := by
    have h := congrArg Complex.re hS_star
    dsimp only [q] at h
    rw [Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re] at h; exact h
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hS_norm : ‖S‖ = (Nat.card 𝓀[F] : ℝ) ^ ((f : ℝ) / 2) := by
    have hsq : ((Nat.card 𝓀[F] : ℝ) ^ ((f : ℝ) / 2)) ^ 2 = (Nat.card 𝓀[F] : ℝ) ^ f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
        show ((f : ℝ) / 2) * (2 : ℕ) = (f : ℝ) by push_cast; ring, Real.rpow_natCast]
    nlinarith [norm_nonneg S, Real.rpow_nonneg hq_pos.le ((f : ℝ) / 2)]
  rw [tateGaussSumRaw_eq_sum_lift, norm_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos,
    hS_norm, show (-(f : ℂ) / 2).re = -((f : ℝ) / 2) by simp; ring,
    ← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero]

theorem tateGaussSumRaw_mul_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    tateGaussSumRaw ψ χ ϖ * tateGaussSumRaw ψ⁻¹ χ⁻¹ ϖ = 1 := by
  rw [← tateGaussSumRaw_conj hψ χ ϖ, Complex.mul_conj, ← Complex.sq_norm,
    norm_tateGaussSumRaw hψ hf hϖ, one_pow, Complex.ofReal_one]

/-- Uniformizer-independent local Tate Gauss sum $W(\psi, \chi)$ for ramified $\chi$. -/
noncomputable def tateGaussSum (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) : ℂ :=
  tateGaussSumRaw ψ χ (Classical.choose (exists_isUniformizer (K := F)))

theorem tateGaussSum_eq_raw {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) :
    tateGaussSum ψ χ = tateGaussSumRaw ψ χ ϖ :=
  tateGaussSumRaw_eq_of_isUniformizer hψ hf
    (Classical.choose_spec (exists_isUniformizer (K := F))) hϖ

theorem norm_tateGaussSum {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) : ‖tateGaussSum ψ χ‖ = 1 :=
  norm_tateGaussSumRaw hψ hf (Classical.choose_spec (exists_isUniformizer (K := F)))

theorem tateGaussSum_mul_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) :
    tateGaussSum ψ χ * tateGaussSum ψ⁻¹ χ⁻¹ = 1 :=
  tateGaussSumRaw_mul_inv hψ hf (Classical.choose_spec (exists_isUniformizer (K := F)))

theorem tateGaussSum_scaleAddChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hf : 1 ≤ charConductor χ) (a : Fˣ) :
    tateGaussSum (scaleAddChar (a : F) ψ) χ = (χ a : ℂ) * tateGaussSum ψ χ :=
  tateGaussSumRaw_scaleAddChar hψ hf (Classical.choose_spec (exists_isUniformizer (K := F))) a

/-- Local Tate epsilon factor $\varepsilon_F(s, \chi, \psi)$ for unramified and ramified $\chi$. -/
noncomputable def tateEpsilonFactor (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  if charConductor χ = 0 then
    (frobEigenval χ) ^ (-addCharCond ψ) *
      (Nat.card 𝓀[F] : ℂ) ^ ((addCharCond ψ : ℂ) * (s - 1 / 2))
  else
    (Nat.card 𝓀[F] : ℂ) ^ ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s)) *
      tateGaussSum ψ χ

theorem tateEpsilonFactor_of_isUnramified (ψ : AddChar F ℂ) {χ : PontryaginDual Fˣ}
    (hχ : IsUnramifiedChar χ) (s : ℂ) :
    tateEpsilonFactor ψ χ s = (frobEigenval χ) ^ (-addCharCond ψ) *
        (Nat.card 𝓀[F] : ℂ) ^ ((addCharCond ψ : ℂ) * (s - 1 / 2)) := by
  simp [tateEpsilonFactor, (charConductor_eq_zero_iff χ).mpr hχ]

theorem tateEpsilonFactor_of_isUnramified_cond_zero {ψ : AddChar F ℂ}
    (hcond : addCharCond ψ = 0) {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ) (s : ℂ) :
    tateEpsilonFactor ψ χ s = 1 := by
  rw [tateEpsilonFactor_of_isUnramified ψ hχ, hcond]; simp

theorem tateEpsilonFactor_of_ramified (ψ : AddChar F ℂ) {χ : PontryaginDual Fˣ}
    (hf : 1 ≤ charConductor χ) (s : ℂ) :
    tateEpsilonFactor ψ χ s =
      (Nat.card 𝓀[F] : ℂ) ^ ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s)) *
        tateGaussSum ψ χ := by
  have hne : charConductor χ ≠ 0 := by omega
  simp [tateEpsilonFactor, hne]

/-- **Functional equation of the local Tate epsilon factor**:
$\varepsilon_F(s, \chi, \psi) \varepsilon_F(1 - s, \chi^{-1}, \psi^{-1}) = 1$. -/
theorem tateEpsilonFactor_mul_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (s : ℂ) :
    tateEpsilonFactor ψ χ s * tateEpsilonFactor ψ⁻¹ χ⁻¹ (1 - s) = 1 := by
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  by_cases hf : charConductor χ = 0
  · have hχ := (charConductor_eq_zero_iff χ).mp hf
    rw [tateEpsilonFactor_of_isUnramified ψ hχ,
      tateEpsilonFactor_of_isUnramified ψ⁻¹ (isUnramifiedChar_inv_iff.mpr hχ),
      addCharCond_inv hψ, frobEigenval_inv, inv_zpow, mul_mul_mul_comm,
      mul_inv_cancel₀ (zpow_ne_zero _ (frobEigenval_ne_zero χ)), one_mul,
      ← Complex.cpow_add _ _ hq_ne,
      show (addCharCond ψ : ℂ) * (s - 1 / 2) + (addCharCond ψ : ℂ) * (1 - s - 1 / 2) = 0 by ring,
      Complex.cpow_zero]
  · have hf1 : 1 ≤ charConductor χ := Nat.pos_of_ne_zero hf
    rw [tateEpsilonFactor_of_ramified ψ hf1,
      tateEpsilonFactor_of_ramified ψ⁻¹ (by rwa [charConductor_inv]),
      charConductor_inv, addCharCond_inv hψ, mul_mul_mul_comm, ← Complex.cpow_add _ _ hq_ne,
      show (((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s) +
        (((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - (1 - s)) = 0 by ring,
      Complex.cpow_zero, one_mul, tateGaussSum_mul_inv hψ hf1]

theorem tateEpsilonFactor_ne_zero {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (s : ℂ) : tateEpsilonFactor ψ χ s ≠ 0 := fun h0 ↦ by
  have h := tateEpsilonFactor_mul_inv hψ χ s; rw [h0, zero_mul] at h; exact zero_ne_one h

/-- Exact scaling law for `tateEpsilonFactor` under $\psi \mapsto \psi_a$. -/
theorem tateEpsilonFactor_scaleAddChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (a : Fˣ) (s : ℂ) :
    tateEpsilonFactor (scaleAddChar (a : F) ψ) χ s =
      (χ a : ℂ) * ((normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) ^ (s - 1 / 2) *
        tateEpsilonFactor ψ χ s := by
  have hq_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  set v : ℤ := (normalizedValuation F a).toAdd
  have habs_cpow : ((normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) ^ (s - 1 / 2) =
      (Nat.card 𝓀[F] : ℂ) ^ ((-v : ℂ) * (s - 1 / 2)) := by
    rw [normalizedAbsoluteValue_coe a]; push_cast
    rw [Complex.cpow_def_of_ne_zero (zpow_ne_zero (-v) hq_ne),
      Complex.cpow_def_of_ne_zero hq_ne]
    congr 1
    rw [show Complex.log ((Nat.card 𝓀[F] : ℂ) ^ (-v)) =
        (-v : ℂ) * Complex.log (Nat.card 𝓀[F] : ℂ) by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_zpow,
        ← Complex.ofReal_log (zpow_pos hq_pos (-v)).le, ← Complex.ofReal_log hq_pos.le,
        Real.log_zpow]; push_cast; ring]; ring
  rw [habs_cpow]
  by_cases hf : charConductor χ = 0
  · have hχ := (charConductor_eq_zero_iff χ).mp hf
    rw [tateEpsilonFactor_of_isUnramified _ hχ, tateEpsilonFactor_of_isUnramified _ hχ,
      addCharCond_scaleAddChar a hψ, apply_eq_frobEigenval_zpow hχ a,
      show frobEigenval χ ^ (-(addCharCond ψ - v)) =
        frobEigenval χ ^ v * frobEigenval χ ^ (-addCharCond ψ) by
          rw [← zpow_add₀ (frobEigenval_ne_zero χ)]; congr 1; ring,
      show (Nat.card 𝓀[F] : ℂ) ^ (((addCharCond ψ - v : ℤ) : ℂ) * (s - 1 / 2)) =
        (Nat.card 𝓀[F] : ℂ) ^ ((-v : ℂ) * (s - 1 / 2)) *
          (Nat.card 𝓀[F] : ℂ) ^ ((addCharCond ψ : ℂ) * (s - 1 / 2)) by
          rw [← Complex.cpow_add _ _ hq_ne]; congr 1; push_cast; ring]; ring
  · have hf1 : 1 ≤ charConductor χ := Nat.pos_of_ne_zero hf
    rw [tateEpsilonFactor_of_ramified _ hf1, tateEpsilonFactor_of_ramified _ hf1,
      addCharCond_scaleAddChar a hψ, tateGaussSum_scaleAddChar hψ hf1 a,
      show (Nat.card 𝓀[F] : ℂ) ^
          ((((charConductor χ : ℤ) - (addCharCond ψ - v) : ℤ) : ℂ) * (1 / 2 - s)) =
        (Nat.card 𝓀[F] : ℂ) ^ ((-v : ℂ) * (s - 1 / 2)) *
          (Nat.card 𝓀[F] : ℂ) ^
            ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) * (1 / 2 - s)) by
          rw [← Complex.cpow_add _ _ hq_ne]; congr 1; push_cast; ring]; ring

theorem tateEpsilonFactor_inv_addChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (s : ℂ) :
    tateEpsilonFactor ψ⁻¹ χ s = (χ (-1) : ℂ) * tateEpsilonFactor ψ χ s := by
  rw [← scaleAddChar_neg_one_eq_inv]
  have h := tateEpsilonFactor_scaleAddChar hψ χ (-1 : Fˣ) s
  have hneg : normalizedAbsoluteValue F ((-1 : Fˣ) : F) = 1 := by
    rw [normalizedAbsoluteValue_coe, normalizedValuation_neg, map_one, toAdd_one,
      neg_zero, zpow_zero]
  rwa [hneg, NNRat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one] at h

/-- Critical-line unit modulus: $\|\varepsilon_F(1/2 + it, \chi, \psi)\| = 1$. -/
theorem norm_tateEpsilonFactor_critical {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (t : ℝ) :
    ‖tateEpsilonFactor ψ χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ = 1 := by
  by_cases hf : charConductor χ = 0
  · rw [tateEpsilonFactor_of_isUnramified ψ ((charConductor_eq_zero_iff χ).mp hf),
      norm_mul, norm_zpow, norm_frobEigenval, one_zpow, one_mul,
      Complex.norm_natCast_cpow_of_pos Nat.card_pos,
      show ((addCharCond ψ : ℂ) * (1 / 2 + (t : ℂ) * Complex.I - 1 / 2)).re = 0 by simp,
      Real.rpow_zero]
  · have hf1 : 1 ≤ charConductor χ := Nat.pos_of_ne_zero hf
    rw [tateEpsilonFactor_of_ramified ψ hf1, norm_mul, norm_tateGaussSum hψ hf1, mul_one,
      Complex.norm_natCast_cpow_of_pos Nat.card_pos,
      show ((((charConductor χ : ℤ) - addCharCond ψ : ℤ) : ℂ) *
        (1 / 2 - (1 / 2 + (t : ℂ) * Complex.I))).re = 0 by simp, Real.rpow_zero]

/-- Root-number sign theorem: if $\chi^{-1} = \chi$ and $\chi(-1) = 1$, then
$\varepsilon_F(1/2, \chi, \psi)^2 = 1$. -/
theorem tateEpsilonFactor_half_sq_eq_one_of_selfDual {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    {χ : PontryaginDual Fˣ} (hdual : χ⁻¹ = χ) (heven : χ (-1) = 1) :
    tateEpsilonFactor ψ χ (1 / 2) ^ 2 = 1 := by
  have hfe := tateEpsilonFactor_mul_inv hψ χ (1 / 2)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring, hdual,
    tateEpsilonFactor_inv_addChar hψ χ (1 / 2), heven, Circle.coe_one, one_mul] at hfe
  simpa [sq] using hfe

theorem tateEpsilonFactor_half_eq_one_or_neg_one_of_selfDual {ψ : AddChar F ℂ}
    (hψ : IsSmoothAddChar ψ) {χ : PontryaginDual Fˣ} (hdual : χ⁻¹ = χ) (heven : χ (-1) = 1) :
    tateEpsilonFactor ψ χ (1 / 2) = 1 ∨ tateEpsilonFactor ψ χ (1 / 2) = -1 :=
  sq_eq_one_iff.mp (tateEpsilonFactor_half_sq_eq_one_of_selfDual hψ hdual heven)

/-- Local Tate gamma factor
$\gamma_F(s, \chi, \psi) = \varepsilon_F(s, \chi, \psi) L_F(1 - s, \chi^{-1}) / L_F(s, \chi)$. -/
noncomputable def tateGammaFactor (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) (s : ℂ) : ℂ :=
  tateEpsilonFactor ψ χ s * tateEulerFactor χ⁻¹ (1 - s) / tateEulerFactor χ s

theorem tateGammaFactor_def (ψ : AddChar F ℂ) (χ : PontryaginDual Fˣ) (s : ℂ) :
    tateGammaFactor ψ χ s =
      tateEpsilonFactor ψ χ s * tateEulerFactor χ⁻¹ (1 - s) / tateEulerFactor χ s := by rfl

theorem tateGammaFactor_of_isUnramified_cond_zero {ψ : AddChar F ℂ} (hcond : addCharCond ψ = 0)
    {χ : PontryaginDual Fˣ} (hχ : IsUnramifiedChar χ) (s : ℂ) :
    tateGammaFactor ψ χ s = tateEulerFactor χ⁻¹ (1 - s) / tateEulerFactor χ s := by
  rw [tateGammaFactor_def, tateEpsilonFactor_of_isUnramified_cond_zero hcond hχ, one_mul]

/-- **Functional equation of the local Tate gamma factor**:
$\gamma_F(s, \chi, \psi) \gamma_F(1 - s, \chi^{-1}, \psi^{-1}) = 1$. -/
theorem tateGammaFactor_mul_inv {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (s : ℂ)
    (hL : tateEulerFactor χ s ≠ 0) (hL_inv : tateEulerFactor χ⁻¹ (1 - s) ≠ 0) :
    tateGammaFactor ψ χ s * tateGammaFactor ψ⁻¹ χ⁻¹ (1 - s) = 1 := by
  simp only [tateGammaFactor_def, inv_inv, sub_sub_cancel]
  calc _ = (tateEpsilonFactor ψ χ s * tateEpsilonFactor ψ⁻¹ χ⁻¹ (1 - s)) *
          ((tateEulerFactor χ⁻¹ (1 - s) / tateEulerFactor χ⁻¹ (1 - s)) *
            (tateEulerFactor χ s / tateEulerFactor χ s)) := by ring
    _ = 1 := by
      rw [tateEpsilonFactor_mul_inv hψ χ s, div_self hL_inv, div_self hL, mul_one, mul_one]

theorem tateGammaFactor_scaleAddChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (a : Fˣ) (s : ℂ) :
    tateGammaFactor (scaleAddChar (a : F) ψ) χ s =
      (χ a : ℂ) * ((normalizedAbsoluteValue F (a : F) : ℝ) : ℂ) ^ (s - 1 / 2) *
        tateGammaFactor ψ χ s := by
  simp only [tateGammaFactor_def, tateEpsilonFactor_scaleAddChar hψ χ a s]; ring

theorem tateGammaFactor_inv_addChar {ψ : AddChar F ℂ} (hψ : IsSmoothAddChar ψ)
    (χ : PontryaginDual Fˣ) (s : ℂ) :
    tateGammaFactor ψ⁻¹ χ s = (χ (-1) : ℂ) * tateGammaFactor ψ χ s := by
  simp only [tateGammaFactor_def, tateEpsilonFactor_inv_addChar hψ χ s]; ring
end GaussSumAndEpsilon

/-! ### 5. Concrete $p$-adic Additive Character and Ramified Root-Number Witnesses -/

section PadicWitnesses

private noncomputable def padicDenomExp (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℕ :=
  (-x.valuation).toNat

private lemma padic_pow_mul_mem_integer (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {n : ℕ}
    (hn : padicDenomExp p x ≤ n) : ‖(p : ℚ_[p]) ^ n * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx,
      ← Real.rpow_natCast, ← Real.rpow_intCast, inv_eq_one_div, one_div,
      Real.inv_rpow hp_pos.le, ← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
    simp only [padicDenomExp] at hn
    have h1 : ((-x.valuation : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : -x.valuation ≤ n)
    exact (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith :
      -(n : ℝ) + ((-x.valuation : ℤ) : ℝ) ≤ 0)).trans (by rw [Real.rpow_zero])

private noncomputable def padicScaledInt (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {n : ℕ}
    (hn : padicDenomExp p x ≤ n) : ℤ_[p] := ⟨(p : ℚ_[p]) ^ n * x, padic_pow_mul_mem_integer p x hn⟩

private noncomputable def padicFrac (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℝ :=
  (PadicInt.appr (padicScaledInt p x le_rfl) (padicDenomExp p x) : ℝ) /
    ((p : ℝ) ^ padicDenomExp p x)

private lemma padicFracReal_indep (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) {m n : ℕ}
    (hm : padicDenomExp p x ≤ m) (hmn : m ≤ n) :
    (PadicInt.appr (padicScaledInt p x (hm.trans hmn)) n : ℝ) / ((p : ℝ) ^ n) =
      (PadicInt.appr (padicScaledInt p x hm) m : ℝ) / ((p : ℝ) ^ m) := by
  set k := n - m; have hn_eq : n = k + m := by omega
  set wm := padicScaledInt p x hm; set wn := padicScaledInt p x (hm.trans hmn)
  have hwn_eq : wn = (p : ℤ_[p]) ^ k * wm := Subtype.ext (by
    rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
    change (p : ℚ_[p]) ^ n * x = (p : ℚ_[p]) ^ k * ((p : ℚ_[p]) ^ m * x)
    rw [← mul_assoc, ← pow_add, ← hn_eq])
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hlt : p ^ k * PadicInt.appr wm m < p ^ n := by
    rw [hn_eq, pow_add]; exact Nat.mul_lt_mul_of_pos_left (PadicInt.appr_lt wm m) (pow_pos hp_pos k)
  have hdvd : (p : ℤ_[p]) ^ n ∣ wn - ((p ^ k * PadicInt.appr wm m : ℕ) : ℤ_[p]) := by
    rw [hwn_eq, Nat.cast_mul, Nat.cast_pow, ← mul_sub, hn_eq, pow_add]
    exact mul_dvd_mul_left ((p : ℤ_[p]) ^ k) (PadicInt.dvd_sub_appr wm m)
  have hnorm : ‖wn - ((p ^ k * PadicInt.appr wm m : ℕ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rcases hdvd with ⟨c, hc⟩
    rw [hc, norm_mul, norm_pow, PadicInt.norm_p, zpow_neg, zpow_natCast, inv_pow]
    have hnn : (0 : ℝ) ≤ ((p : ℝ) ^ n)⁻¹ := by positivity
    nlinarith [PadicInt.norm_le_one c]
  rw [(PadicInt.appr_eq_iff_norm_sub_le wn hlt).mpr hnorm, Nat.cast_mul, Nat.cast_pow, hn_eq,
    pow_add]
  field_simp [pow_ne_zero k (Nat.cast_ne_zero.mpr hp_pos.ne' : (p : ℝ) ≠ 0)]

/-- Standard unitary additive character $\psi_p(x) = \exp(2\pi i\,\mathrm{frac}_p(x))$ on
$\mathbb{Q}_p$, trivial on $\mathbb{Z}_p$ and nontrivial on $p^{-1}\mathbb{Z}_p$. -/
noncomputable def padicStdAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I * (padicFrac p x : ℂ))
  map_zero_eq_one' := by simp [padicFrac, padicDenomExp, PadicInt.appr_zero_right]
  map_add_eq_mul' x y := by
    set N := max (padicDenomExp p x) (max (padicDenomExp p y) (padicDenomExp p (x + y)))
    have hNx : padicDenomExp p x ≤ N := le_max_left _ _
    have hNy : padicDenomExp p y ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hNxy : padicDenomExp p (x + y) ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    simp only [padicFrac]
    rw [← padicFracReal_indep p x le_rfl hNx, ← padicFracReal_indep p y le_rfl hNy,
      ← padicFracReal_indep p (x + y) le_rfl hNxy, ← Complex.exp_add]
    set zx := padicScaledInt p x hNx; set zy := padicScaledInt p y hNy
    set zxy := padicScaledInt p (x + y) hNxy
    have hzxy_eq : zxy = zx + zy := Subtype.ext (by
      rw [PadicInt.coe_add]
      change (p : ℚ_[p]) ^ N * (x + y) = (p : ℚ_[p]) ^ N * x + (p : ℚ_[p]) ^ N * y; ring)
    have hdiv : ((p ^ N : ℕ) : ℤ) ∣
        ((PadicInt.appr zxy N : ℤ) - ((PadicInt.appr zx N : ℤ) + (PadicInt.appr zy N : ℤ))) := by
      have hmod : PadicInt.appr zxy N ≡ PadicInt.appr zx N + PadicInt.appr zy N [MOD p ^ N] := by
        rw [hzxy_eq]; exact PadicInt.appr_add_modEq zx zy N
      simpa [Nat.cast_add] using Nat.modEq_iff_dvd.mp hmod.symm
    rcases hdiv with ⟨q, hq⟩
    set fx : ℝ := (PadicInt.appr zx N : ℝ) / ((p : ℝ) ^ N)
    set fy : ℝ := (PadicInt.appr zy N : ℝ) / ((p : ℝ) ^ N)
    have hq_real : (PadicInt.appr zxy N : ℝ) / ((p : ℝ) ^ N) = fx + fy + (q : ℝ) := by
      have hpN : ((p : ℝ) ^ N) ≠ 0 :=
        pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      have hq' : (PadicInt.appr zxy N : ℝ) -
          ((PadicInt.appr zx N : ℝ) + (PadicInt.appr zy N : ℝ)) =
          ((p : ℝ) ^ N) * (q : ℝ) := by exact_mod_cast hq
      simp only [fx, fy]; field_simp [hpN]; linarith
    have hcast : (((PadicInt.appr zxy N : ℝ) / ((p : ℝ) ^ N) : ℝ) : ℂ) =
        (fx : ℂ) + (fy : ℂ) + (q : ℂ) := by exact_mod_cast hq_real
    rw [hcast, show 2 * ↑Real.pi * Complex.I * ((fx : ℂ) + (fy : ℂ) + (q : ℂ)) =
        (2 * ↑Real.pi * Complex.I * (fx : ℂ) + 2 * ↑Real.pi * Complex.I * (fy : ℂ)) +
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `padicStdAddChar p` is trivial on $\mathcal{O}_{\mathbb{Q}_p} = \mathbb{Z}_p$. -/
theorem padicStdAddChar_of_mem_integer (p : ℕ) [Fact p.Prime] {x : ℚ_[p]}
    (hx : x ∈ (𝒪[ℚ_[p]] : Set ℚ_[p])) : padicStdAddChar p x = 1 := by
  have hval : 0 ≤ x.valuation := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have h := (mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx0)).mp hx
      rwa [Padic.toAdd_normalizedValuation_eq_valuation] at h
  have hn0 : padicDenomExp p x = 0 := by simp [padicDenomExp]; omega
  change Complex.exp (2 * Real.pi * Complex.I * (padicFrac p x : ℂ)) = 1
  simp [padicFrac, hn0, PadicInt.appr_zero_right]

/-- Explicit value of `padicStdAddChar p` at $k / p$ for $0 \le k < p$. -/
theorem padicStdAddChar_div_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    padicStdAddChar p ((k : ℚ_[p]) / (p : ℚ_[p])) =
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / (p : ℝ) : ℝ) : ℂ)) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hle : padicDenomExp p ((k : ℚ_[p]) / (p : ℚ_[p])) ≤ 1 := by
    by_cases hk0 : k = 0
    · subst hk0; simp [padicDenomExp]
    · have hval : ((k : ℚ_[p]) / (p : ℚ_[p])).valuation = -1 := by
        rw [div_eq_mul_inv, Padic.valuation_mul (Nat.cast_ne_zero.mpr hk0) (inv_ne_zero hp_ne),
          Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast,
          multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk)]
        simp
      simp [padicDenomExp, hval]
  change Complex.exp (2 * Real.pi * Complex.I * (padicFrac p _ : ℂ)) = _
  simp only [padicFrac]
  rw [← padicFracReal_indep p ((k : ℚ_[p]) / (p : ℚ_[p])) le_rfl hle,
    show padicScaledInt p ((k : ℚ_[p]) / (p : ℚ_[p])) hle = (k : ℤ_[p]) from
      Subtype.ext (by simp [padicScaledInt, pow_one, mul_div_cancel₀ _ hp_ne]),
    PadicInt.appr_natCast, pow_one, pow_one, Nat.mod_eq_of_lt hk]

private lemma exp_two_pi_I_div_prime_ne_one (p : ℕ) [Fact p.Prime] :
    Complex.exp (2 * Real.pi * Complex.I * (((1 : ℝ) / (p : ℝ) : ℝ) : ℂ)) ≠ 1 := by
  intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨n, hn⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hqr : (1 : ℝ) / (p : ℝ) = (n : ℝ) := by
    exact_mod_cast (mul_left_cancel₀ hpi (by linear_combination hn) :
      (((1 : ℝ) / (p : ℝ) : ℝ) : ℂ) = (n : ℂ))
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast (hqr ▸ div_pos zero_lt_one (by linarith))
  have hn_lt1 : n < (1 : ℤ) := by exact_mod_cast (hqr ▸ (div_lt_one (by linarith)).mpr hp_gt1)
  omega

/-- `padicStdAddChar p` is a smooth unitary additive character of $\mathbb{Q}_p$. -/
theorem isSmoothAddChar_padicStdAddChar (p : ℕ) [Fact p.Prime] :
    IsSmoothAddChar (padicStdAddChar p) := by
  refine ⟨?_, fun x ↦ ?_, (1 : ℚ_[p]) / (p : ℚ_[p]), ?_⟩
  · rw [continuous_iff_continuousAt]; intro x
    have hmem : (x +ᵥ (𝒪[ℚ_[p]] : Set ℚ_[p])) ∈ 𝓝 x :=
      (Valuation.isOpen_integer.vadd x).mem_nhds ⟨0, (𝒪[ℚ_[p]]).zero_mem, by simp⟩
    refine Filter.Tendsto.congr' (f₁ := fun _ ↦ padicStdAddChar p x) ?_ tendsto_const_nhds
    filter_upwards [hmem] with y hy; rcases hy with ⟨z, hz, rfl⟩
    simp only [vadd_eq_add, (padicStdAddChar p).map_add_eq_mul,
      padicStdAddChar_of_mem_integer p hz, mul_one]
  · change ‖Complex.exp (2 * Real.pi * Complex.I * (padicFrac p x : ℂ))‖ = 1
    rw [show 2 * ↑Real.pi * Complex.I * (padicFrac p x : ℂ) =
      ↑(2 * Real.pi * padicFrac p x) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · have heval := padicStdAddChar_div_prime p (Fact.out : p.Prime).one_lt
    simp only [Nat.cast_one] at heval; rw [heval]; exact exp_two_pi_I_div_prime_ne_one p

/-- The standard $p$-adic additive character has conductor $0$. -/
@[simp] theorem addCharCond_padicStdAddChar (p : ℕ) [Fact p.Prime] :
    addCharCond (padicStdAddChar p) = 0 := by
  refine addCharCond_eq_of_spec (isSmoothAddChar_padicStdAddChar p)
    (fun x hx ↦ padicStdAddChar_of_mem_integer p (by rwa [valBall_zero] at hx))
    ⟨(1 : ℚ_[p]) / (p : ℚ_[p]), ?_, ?_⟩
  · rw [mem_valBall_iff_le_toAdd
      (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)),
      Padic.toAdd_normalizedValuation_eq_valuation]; simp [div_eq_mul_inv]
  · have heval := padicStdAddChar_div_prime p (Fact.out : p.Prime).one_lt
    simp only [Nat.cast_one] at heval; rw [heval]; exact exp_two_pi_I_div_prime_ne_one p

private noncomputable def padicUnitPart (p : ℕ) [Fact p.Prime] :
    ℚ_[p]ˣ →* unitFiltration ℚ_[p] 0 :=
  (MonoidHom.snd (Multiplicative ℤ) (unitFiltration ℚ_[p] 0)).comp
    (TauCeti.unitsEquivIntProd ℚ_[p] (TauCeti.padicPrimeUnit p)
      ((isUniformizer_def (K := ℚ_[p]) _).mp (TauCeti.isUniformizer_padicPrimeUnit p))).toMonoidHom

private noncomputable def padicUnitToZModUnits (p : ℕ) [Fact p.Prime] :
    unitFiltration ℚ_[p] 0 →* (ZMod p)ˣ :=
  (Units.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toMonoidHom).comp
    ((Units.map (Padic.integerRingEquiv p).toMonoidHom).comp
      (TauCeti.unitFiltrationToIntegerUnits 0))

private lemma padicUnitToZModUnits_coe_eq (p : ℕ) [Fact p.Prime] (u : unitFiltration ℚ_[p] 0)
    (z : ℤ_[p]) (h : (u.val : ℚ_[p]) = (z : ℚ_[p])) :
    (padicUnitToZModUnits p u : ZMod p) = PadicInt.toZMod z := by
  change PadicInt.toZMod (Padic.integerRingEquiv p
    (TauCeti.unitFiltrationToIntegerUnits 0 u : 𝒪[ℚ_[p]])) = PadicInt.toZMod z
  congr 1; apply Subtype.ext
  rw [Padic.coe_integerRingEquiv_apply, TauCeti.coe_unitFiltrationToIntegerUnits, h]

private lemma padicUnitToZModUnits_eq_one_of_mem_one (p : ℕ) [Fact p.Prime]
    (w : unitFiltration ℚ_[p] 0) (hw : w.val ∈ unitFiltration ℚ_[p] 1) :
    padicUnitToZModUnits p w = 1 := by
  ext; rw [Units.val_one]; change PadicInt.toZMod _ = 1
  have hw_sub := sub_one_mem_valBall_of_mem_unitFiltration le_rfl hw
  set z : ℤ_[p] := Padic.integerRingEquiv p (TauCeti.unitFiltrationToIntegerUnits 0 w : 𝒪[ℚ_[p]])
  have hw_norm : ‖z - 1‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one,
      Padic.coe_integerRingEquiv_apply, TauCeti.coe_unitFiltrationToIntegerUnits]
    by_cases h0 : (w.val : ℚ_[p]) - 1 = 0
    · rw [h0, norm_zero]; positivity
    · rw [mem_valBall_iff_le_toAdd h0, Padic.toAdd_normalizedValuation_eq_valuation,
        Units.val_mk0] at hw_sub
      rw [Padic.norm_eq_zpow_neg_valuation h0]
      exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
  have hto1 : PadicInt.toZModPow 1 z = 1 := PadicInt.toZModPow_eq_one_of_norm_sub_one_le hw_norm
  have hcast := PadicInt.cast_toZModPow_eq_toZMod (p := p) one_ne_zero z
  rw [hto1, ZMod.cast_one (by simp : p ∣ p ^ 1)] at hcast; exact hcast.symm

private noncomputable def zmodQuadCharToCircle (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* Circle where
  toFun u := ⟨(quadraticChar (ZMod p) (u : ZMod p) : ℂ), by
    change (quadraticChar (ZMod p) (u : ZMod p) : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rcases quadraticChar_dichotomy (F := ZMod p) u.ne_zero with h | h <;> simp [h]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change (quadraticChar (ZMod p) ((u * v : (ZMod p)ˣ) : ZMod p) : ℂ) =
      (quadraticChar (ZMod p) (u : ZMod p) : ℂ) * (quadraticChar (ZMod p) (v : ZMod p) : ℂ)
    rw [Units.val_mul, map_mul, Int.cast_mul])

/-- Ramified Legendre quadratic character $\chi_p \in \widehat{\mathbb{Q}_p^\times}$ of
conductor $1$ for an odd prime $p$. -/
noncomputable def padicQuadRamChar (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) :
    PontryaginDual ℚ_[p]ˣ where
  toMonoidHom := ((zmodQuadCharToCircle p).comp (padicUnitToZModUnits p)).comp (padicUnitPart p)
  continuous_toFun := by
    have hcont_snd : Continuous (padicUnitPart p) :=
      continuous_snd.comp
        (TauCeti.unitsEquivIntProd ℚ_[p] (TauCeti.padicPrimeUnit p) _).continuous
    have hcont_hom : Continuous ((zmodQuadCharToCircle p).comp (padicUnitToZModUnits p)) := by
      rw [continuous_iff_continuousAt]; intro u
      have hmem : (u • (Subtype.val ⁻¹' (unitFiltration ℚ_[p] 1 : Set ℚ_[p]ˣ) :
          Set (unitFiltration ℚ_[p] 0))) ∈ 𝓝 u :=
        (((TauCeti.isOpen_unitFiltration 1).preimage continuous_subtypeVal).smul u).mem_nhds
          ⟨1, (unitFiltration ℚ_[p] 1).one_mem, mul_one u⟩
      refine Filter.Tendsto.congr'
        (f₁ := fun _ ↦ (zmodQuadCharToCircle p) (padicUnitToZModUnits p u)) ?_ tendsto_const_nhds
      filter_upwards [hmem] with v hv; rcases hv with ⟨w, hw, rfl⟩
      change (zmodQuadCharToCircle p) (padicUnitToZModUnits p u) =
        (zmodQuadCharToCircle p) (padicUnitToZModUnits p (u * w))
      rw [map_mul, map_mul, padicUnitToZModUnits_eq_one_of_mem_one p w hw, map_one, mul_one]
    exact hcont_hom.comp hcont_snd

/-- Evaluation of `padicQuadRamChar p hp` on a unit $u \in U_{\mathbb{Q}_p}^{(0)}$. -/
private theorem padicQuadRamChar_apply_of_mem_unitFiltration_zero (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) {u : ℚ_[p]ˣ} (hu : u ∈ unitFiltration ℚ_[p] 0) :
    (padicQuadRamChar p hp u : ℂ) =
      (quadraticChar (ZMod p) (padicUnitToZModUnits p ⟨u, hu⟩ : ZMod p) : ℂ) := by
  have hsnd : padicUnitPart p u = ⟨u, hu⟩ := Subtype.ext (by
    change ((TauCeti.unitsEquivIntProd ℚ_[p] (TauCeti.padicPrimeUnit p) _ u).2 : ℚ_[p]ˣ) = u
    rw [TauCeti.coe_unitsEquivIntProd_apply_snd]
    simp [TauCeti.normalizedValuation_coe_unitFiltration_zero (K := ℚ_[p]) ⟨u, hu⟩])
  change ((zmodQuadCharToCircle p (padicUnitToZModUnits p (padicUnitPart p u)) : Circle) : ℂ) = _
  rw [hsnd]; rfl

/-- `padicQuadRamChar p hp` is trivial at the uniformizer $p$. -/
@[simp] theorem padicQuadRamChar_apply_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    padicQuadRamChar p hp (TauCeti.padicPrimeUnit p) = 1 := by
  have hsnd : padicUnitPart p (TauCeti.padicPrimeUnit p) = 1 := Subtype.ext (by
    change ((TauCeti.unitsEquivIntProd ℚ_[p] (TauCeti.padicPrimeUnit p) _
      (TauCeti.padicPrimeUnit p)).2 : ℚ_[p]ˣ) = 1
    rw [TauCeti.coe_unitsEquivIntProd_apply_snd,
      (isUniformizer_def (K := ℚ_[p]) _).mp (TauCeti.isUniformizer_padicPrimeUnit p),
      toAdd_ofAdd, zpow_neg_one, mul_inv_cancel])
  change zmodQuadCharToCircle p
    (padicUnitToZModUnits p (padicUnitPart p (TauCeti.padicPrimeUnit p))) = 1
  rw [hsnd, map_one, map_one]

/-- `padicQuadRamChar p hp` is quadratic: $\chi_p^2 = 1$. -/
theorem padicQuadRamChar_sq_eq_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    padicQuadRamChar p hp ^ 2 = 1 := by
  refine ContinuousMonoidHom.ext fun x ↦ Subtype.ext ?_
  change (quadraticChar (ZMod p) (padicUnitToZModUnits p (padicUnitPart p x) : ZMod p) : ℂ) ^ 2 = 1
  rw [← Int.cast_pow, quadraticChar_sq_one (padicUnitToZModUnits p (padicUnitPart p x)).ne_zero,
    Int.cast_one]

/-- `padicQuadRamChar p hp` is self-dual: $\chi_p^{-1} = \chi_p$. -/
theorem padicQuadRamChar_inv (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (padicQuadRamChar p hp)⁻¹ = padicQuadRamChar p hp :=
  inv_eq_of_mul_eq_one_left (by simpa [sq] using padicQuadRamChar_sq_eq_one p hp)

/-- `padicQuadRamChar p hp` has conductor $1$. -/
theorem charConductor_padicQuadRamChar (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    charConductor (padicQuadRamChar p hp) = 1 := by
  refine charConductor_eq_of_spec (fun u hu ↦ ?_) (fun _ ↦ ?_)
  · have hu0 : u ∈ unitFiltration ℚ_[p] 0 := unitFiltration_antitone (Nat.zero_le 1) hu
    apply Subtype.ext
    rw [padicQuadRamChar_apply_of_mem_unitFiltration_zero p hp hu0,
      padicUnitToZModUnits_eq_one_of_mem_one p ⟨u, hu0⟩ hu, Units.val_one, map_one,
      Int.cast_one, Circle.coe_one]
  · obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    set k : ℕ := (a : ZMod p).val
    have hk_ndvd : ¬ (p : ℤ) ∣ (k : ℤ) := fun hdvd ↦ a.ne_zero (by
      have h0 : ((k : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (k : ℤ) p).mpr hdvd
      rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at h0)
    set u0 := TauCeti.unitFiltrationZeroEquivIntegerUnits.symm
      (Padic.isUnit_intCast_integerRing hk_ndvd).unit
    refine ⟨u0.val, u0.property, fun h1 ↦ ?_⟩
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h1
    rw [padicQuadRamChar_apply_of_mem_unitFiltration_zero p hp u0.property, Circle.coe_one,
      padicUnitToZModUnits_coe_eq p u0 (k : ℤ_[p]) (by
        simp [u0, TauCeti.coe_unitFiltrationZeroEquivIntegerUnits_symm]),
      map_natCast, ZMod.natCast_zmod_val, ha] at hc; norm_num at hc

/-- Concrete witness for $p = 5$: the ramified Legendre character $\chi_5$ is even. -/
theorem padicQuadRamChar_five_neg_one :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    padicQuadRamChar 5 (by decide) (-1) = 1 := by
  intro _
  have hmem : (-1 : ℚ_[5]ˣ) ∈ unitFiltration ℚ_[5] 0 := by rw [mem_unitFiltration_zero]; simp
  apply Subtype.ext
  rw [padicQuadRamChar_apply_of_mem_unitFiltration_zero 5 (by decide) hmem, Circle.coe_one,
    padicUnitToZModUnits_coe_eq 5 ⟨-1, hmem⟩ (-1 : ℤ_[5]) (by simp), map_neg, map_one,
    (quadraticChar_one_iff_isSquare (by decide : (-1 : ZMod 5) ≠ 0)).mpr ⟨2, by decide⟩,
    Int.cast_one]

private lemma padicQuadRamChar_nat (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    (padicQuadRamChar p hp (Units.mk0 (k : ℚ_[p]) (Nat.cast_ne_zero.mpr hk0.ne')) : ℂ) =
      (quadraticChar (ZMod p) (k : ZMod p) : ℂ) := by
  have hunit : IsUnit ((k : ℤ) : 𝒪[ℚ_[p]]) := Padic.isUnit_intCast_integerRing
    (fun h ↦ Nat.not_dvd_of_pos_of_lt hk0 hkp (Int.ofNat_dvd.mp h))
  have hmem : Units.mk0 (k : ℚ_[p]) (Nat.cast_ne_zero.mpr hk0.ne') ∈ unitFiltration ℚ_[p] 0 := by
    rw [mem_unitFiltration_zero]
    exact (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mp
      (by simpa using TauCeti.normalizedAbsoluteValue_coe_unit hunit.unit)
  rw [padicQuadRamChar_apply_of_mem_unitFiltration_zero p hp hmem,
    padicUnitToZModUnits_coe_eq p ⟨_, hmem⟩ (k : ℤ_[p]) (by simp), map_natCast]

private lemma quadraticChar_zmod5_two :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := by
  intro _
  rw [quadraticChar_eq_neg_one_iff_not_one (by decide), quadraticChar_one_iff_isSquare (by decide)]
  rintro ⟨x, hx⟩; revert hx; fin_cases x <;> decide

/-- **Concrete ramified root-number witness ($+1$)**:
$\varepsilon_{\mathbb{Q}_5}(1/2, \chi_5, \psi_5) = 1$. -/
theorem tateEpsilonFactor_padic_five_half :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    tateEpsilonFactor (padicStdAddChar 5) (padicQuadRamChar 5 (by decide)) (1 / 2) = 1 := by
  intro _
  set ψ := padicStdAddChar 5; set χ := padicQuadRamChar 5 (by decide)
  have hψ := isSmoothAddChar_padicStdAddChar 5
  have hf : charConductor χ = 1 := charConductor_padicQuadRamChar 5 (by decide)
  have hcond : addCharCond ψ = 0 := addCharCond_padicStdAddChar 5
  rcases tateEpsilonFactor_half_eq_one_or_neg_one_of_selfDual hψ
      (padicQuadRamChar_inv 5 (by decide)) padicQuadRamChar_five_neg_one with h1 | hm1
  · exact h1
  · exfalso
    have heps : tateEpsilonFactor ψ χ (1 / 2) =
        tateGaussSumRaw ψ χ (TauCeti.padicPrimeUnit 5) := by
      rw [tateEpsilonFactor_of_ramified ψ (by omega), sub_self, mul_zero, Complex.cpow_zero,
        one_mul, tateGaussSum_eq_raw hψ (by omega) (TauCeti.isUniformizer_padicPrimeUnit 5)]
    let _ : Fintype (UnitQuot ℚ_[5] (charConductor χ)) := Fintype.ofFinite _
    rw [tateGaussSumRaw_eq_sum_lift] at heps
    have hcard_q : Fintype.card (UnitQuot ℚ_[5] (charConductor χ)) = 4 := by
      rw [← Nat.card_eq_fintype_card, hf]
      have hrel := TauCeti.relIndex_unitFiltration_one_zero (K := ℚ_[5])
      rw [Padic.natCard_residueField] at hrel; exact hrel
    let mkU : Fin 4 → unitFiltration ℚ_[5] 0 := fun i ↦
      have hunit : IsUnit (((i.val + 1 : ℕ) : ℤ) : 𝒪[ℚ_[5]]) :=
        Padic.isUnit_intCast_integerRing (by omega)
      ⟨Units.mk0 ((i.val + 1 : ℕ) : ℚ_[5]) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)), by
        rw [mem_unitFiltration_zero]
        exact (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mp
          (by simpa using TauCeti.normalizedAbsoluteValue_coe_unit hunit.unit)⟩
    let eFin : Fin 4 → UnitQuot ℚ_[5] (charConductor χ) := fun i ↦ QuotientGroup.mk (mkU i)
    have hmkU_zmod : ∀ i : Fin 4, (padicUnitToZModUnits 5 (mkU i) : ZMod 5) =
        ((i.val + 1 : ℕ) : ZMod 5) := fun i ↦ by
      rw [padicUnitToZModUnits_coe_eq 5 (mkU i) ((i.val + 1 : ℕ) : ℤ_[5]) (by simp [mkU]),
        map_natCast]
    have heFin_inj : Function.Injective eFin := fun i j hij ↦ by
      have hrel := QuotientGroup.eq.mp hij; rw [hf] at hrel
      have h1 := padicUnitToZModUnits_eq_one_of_mem_one 5 ((mkU i)⁻¹ * mkU j) hrel
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      have h2 : ((i.val + 1 : ℕ) : ZMod 5) = ((j.val + 1 : ℕ) : ZMod 5) := by
        rw [← hmkU_zmod i, ← hmkU_zmod j, h1]
      revert h2; fin_cases i <;> fin_cases j <;> decide
    have heFin_bij := (Fintype.bijective_iff_injective_and_card eFin).mpr
      ⟨heFin_inj, by simp [hcard_q]⟩
    have hsum_eq :
        (∑ u : UnitQuot ℚ_[5] (charConductor χ),
          (χ (u.out.val *
            (TauCeti.padicPrimeUnit 5) ^ (addCharCond ψ - (charConductor χ : ℤ))) : ℂ)⁻¹ *
            ψ ((u.out.val *
              (TauCeti.padicPrimeUnit 5) ^ (addCharCond ψ - (charConductor χ : ℤ)) : ℚ_[5]ˣ) :
              ℚ_[5])) =
        ∑ i : Fin 4, (quadraticChar (ZMod 5) ((i.val + 1 : ℕ) : ZMod 5) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((((i.val + 1 : ℕ) : ℝ) / (5 : ℝ) : ℝ) : ℂ)) := by
      rw [← Equiv.sum_comp (Equiv.ofBijective eFin heFin_bij)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [Equiv.ofBijective_apply]
      rw [tateGaussSum_summand_congr hψ (by omega) (TauCeti.isUniformizer_padicPrimeUnit 5)
        (QuotientGroup.out_eq' (eFin i)),
        show addCharCond ψ - (charConductor χ : ℤ) = -1 by omega, zpow_neg_one, map_mul, map_inv,
        padicQuadRamChar_apply_prime 5 (by decide), inv_one, mul_one]
      have hχinv : (χ (mkU i).val : ℂ)⁻¹ =
          (quadraticChar (ZMod 5) ((i.val + 1 : ℕ) : ZMod 5) : ℂ) := by
        have hχi := padicQuadRamChar_nat 5 (by decide) (k := i.val + 1) (Nat.succ_pos _) (by omega)
        have hmk : (mkU i).val =
            Units.mk0 ((i.val +
                1 : ℕ) : ℚ_[5]) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)) := rfl
        rw [hmk, hχi]
        exact inv_eq_of_mul_eq_one_left (by
          have hsqc : (quadraticChar (ZMod 5) ((i.val + 1 : ℕ) : ZMod 5) : ℂ) ^ 2 = 1 := by
            exact_mod_cast quadraticChar_sq_one (F := ZMod 5) (a := ((i.val + 1 : ℕ) : ZMod 5))
              (by fin_cases i <;> decide)
          simpa [sq] using hsqc)
      rw [hχinv]; congr 1
      rw [show (((mkU i).val * (TauCeti.padicPrimeUnit 5)⁻¹ : ℚ_[5]ˣ) : ℚ_[5]) =
        ((i.val + 1 : ℕ) : ℚ_[5]) / (5 : ℚ_[5]) by
          simp [mkU, TauCeti.coe_padicPrimeUnit, div_eq_mul_inv]]
      exact padicStdAddChar_div_prime 5 (by omega)
    rw [hsum_eq, Padic.natCard_residueField, hf] at heps
    have hre_sum : (∑ i : Fin 4, (quadraticChar (ZMod 5) ((i.val + 1 : ℕ) : ZMod 5) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((i.val + 1 : ℕ) : ℝ) / (5 : ℝ) : ℝ) : ℂ))).re > 0 := by
      rw [Fin.sum_univ_four]
      have hq1 : quadraticChar (ZMod 5) (1 : ZMod 5) = 1 := map_one _
      have hq2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := quadraticChar_zmod5_two
      have hq4 : quadraticChar (ZMod 5) (4 : ZMod 5) = 1 :=
        (quadraticChar_one_iff_isSquare (by decide)).mpr ⟨2, by decide⟩
      have hq3 : quadraticChar (ZMod 5) (3 : ZMod 5) = -1 := by
        rw [show (3 : ZMod 5) = 2 * 4 by decide, map_mul, hq2, hq4, mul_one]
      have hre_exp : ∀ r : ℝ,
          (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))).re = Real.cos (2 * Real.pi * r) :=
        fun r ↦ by
          rw [show 2 * ↑Real.pi * Complex.I * (r : ℂ) = ↑(2 * Real.pi * r) * Complex.I by
            push_cast; ring, Complex.exp_ofReal_mul_I_re]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.reduceAdd,
        Nat.cast_one, Nat.cast_ofNat, hq1, hq2, hq3, hq4, Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul, Complex.add_re, Complex.neg_re, hre_exp]
      have hc1 : 0 < Real.cos (2 * Real.pi * ((1 : ℝ) / 5)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hc2 : Real.cos (2 * Real.pi * ((2 : ℝ) / 5)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hc3 : Real.cos (2 * Real.pi * ((3 : ℝ) / 5)) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hc4 : 0 < Real.cos (2 * Real.pi * ((4 : ℝ) / 5)) := by
        rwa [show 2 * Real.pi * ((4 : ℝ) / 5) = 2 * Real.pi - 2 * Real.pi * ((1 : ℝ) / 5) by ring,
          Real.cos_two_pi_sub]
      linarith
    have hpow_pos : (0 : ℝ) < (5 : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hpow_real : ((5 : ℕ) : ℂ) ^ (-(1 : ℂ) / 2) = (((5 : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Nat.cast_ofNat, ← Complex.ofReal_ofNat,
        show (-(1 : ℂ) / 2) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by norm_num)]
    rw [hm1, Nat.cast_one, hpow_real] at heps
    have hre := congrArg Complex.re heps
    simp only [Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    nlinarith

/-- **Concrete ramified root-number witness ($-1$)**:
$\varepsilon_{\mathbb{Q}_5}(1/2, \chi_5, \psi_{5, 2}) = -1$. -/
theorem tateEpsilonFactor_padic_five_scale_two_half :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    tateEpsilonFactor (scaleAddChar (2 : ℚ_[5]) (padicStdAddChar 5))
      (padicQuadRamChar 5 (by decide)) (1 / 2) = -1 := by
  intro _
  set u2 : ℚ_[5]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[5]) (Nat.cast_ne_zero.mpr (by decide))
  have hscale := tateEpsilonFactor_scaleAddChar (isSmoothAddChar_padicStdAddChar 5)
    (padicQuadRamChar 5 (by decide)) u2 (1 / 2)
  have hχ2 : (padicQuadRamChar 5 (by decide) u2 : ℂ) = -1 := by
    rw [padicQuadRamChar_nat 5 (by decide) (by decide) (by decide), Nat.cast_ofNat]
    have hq2 : quadraticChar (ZMod 5) (2 : ZMod 5) = -1 := quadraticChar_zmod5_two
    simp [hq2]
  have hu2_coe : (u2 : ℚ_[5]) = 2 := by simp [u2]
  rw [← hu2_coe, hscale, tateEpsilonFactor_padic_five_half, hχ2, sub_self, Complex.cpow_zero,
    mul_one, mul_one]

end PadicWitnesses

end UnitaryDoubling
