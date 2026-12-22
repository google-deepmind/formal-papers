module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
public import TauCeti.Analysis.Complex.RiemannSurface.Degree
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
public import TauCeti.NumberTheory.ModularForms.SturmBound

import Mathlib.Data.Finset.NatDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
import TauCeti.Analysis.Complex.Fuchsian.Compactification.LevelOne
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.RamificationDegree
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Cofinite
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Signature
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Degree
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.Cusps.Codimension
import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Cusp-Form Dimension Upper Bounds for `Γ₀(N)` and `q`-Expansion Independence

This module establishes sharp valence-formula and Riemann-surface dimension upper bounds for the
space $S_k(\Gamma_0(N))$ of weight-$k$ cusp forms on $\Gamma_0(N)$, together with
$q$-expansion determinant independence and basis-completion utilities.

1. **Valence bound on $S_k(\Gamma_0(N))$**: Using the general-level valence formula
   `TauCeti.ModularForm.valence_formula_finiteIndex`, the identification of cusp translation orbits
   with projective cusps for $-I \in \Gamma_0(N)$ (`ModularForm.card_cuspTranslationOrbit_Gamma0`),
   and the cusp-order lower bound `1 ≤ orderAtCuspTranslationOrbit f c`, we prove
   `CuspForm.finrank_Gamma0_le` unconditionally for all $N \ge 1$ and $k \in \mathbb{N}$:
   $$\dim S_k(\Gamma_0(N)) \le \lfloor k \mu(N) / 12 \rfloor + 1 - \varepsilon_\infty(N).$$
   We also prove the subtraction-free versions
   `CuspForm.finrank_Gamma0_add_cusps_le_of_finrank_pos`, `CuspForm.finrank_Gamma0_add_cusps_le`
   (under $\varepsilon_\infty(N) \le \lfloor k\mu(N)/12\rfloor + 1$), and
   `CuspForm.finrank_Gamma0_add_cusps_le_of_six_le` (unconditionally for $k \ge 6$ and $N \ge 1$,
   via `CongruenceSubgroup.two_mul_card_cuspOrbit_Gamma0_le_index_add_one`). Note that when
   $S_k(\Gamma_0(N)) = \{0\}$ in weights $k \in \{0, 2\}$ (such as $k = 0, N = 2$ or
   $k = 2, N = 4$), $\varepsilon_\infty(N)$ can exceed $\lfloor k\mu(N)/12\rfloor + 1$.
2. **Positive-genus sharpening**: Combining
   `TauCeti.RiemannSurface.FiniteHolomorphicMap.neg_two_mul_degree_add_ramificationDegree_eq` with
   `TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub` shows that no
   degree-$1$ finite holomorphic map $X_0(N) \to \mathbb{P}^1$ exists whenever
   $6\varepsilon_\infty(N) + 3\nu_2(N) + 4\nu_3(N) \le \mu(N)$
   (`ModularForm.not_exists_degree_one_Gamma0`). If equality held in the valence bound, two extremal
   cusp forms $f, h \in S_k(\Gamma_0(N))$ would yield a meromorphic function $h / f$ on $X_0(N)$
   with a single simple pole at $\infty$, giving a degree-$1$ map to $\mathbb{P}^1$ — contradiction.
   Hence `CuspForm.finrank_Gamma0_add_cusps_le_of_genus_pos` sharpens the upper bound by $1$
   whenever $12 \mid k\mu(N)$, $\varepsilon_\infty(N) < k\mu(N)/12$, and
   $6\varepsilon_\infty(N) + 3\nu_2(N) + 4\nu_3(N) \le \mu(N)$.
3. **Basis-completion and linear independence**:
   `CuspForm.linearIndependent_of_qExpansion_det_ne_zero` and
   `CuspForm.linearIndependent_of_qExpansion_matrix_det_ne_zero` infer linear independence from a
   nonvanishing matrix of $q$-expansion coefficients, while
   `CuspForm.finrank_eq_of_linearIndependent_of_le`,
   `CuspForm.span_eq_top_of_linearIndependent_of_finrank_le`, and
   `CuspForm.basisOfLinearIndependentOfFinrankLe` upgrade linear independence plus a matching
   dimension upper bound to an exact dimension equality, spanning, and a `Module.Basis`.

## Main declarations

- `ModularForm.cuspTranslationOrbitEquivCuspOrbit`, `ModularForm.card_cuspTranslationOrbit_Gamma0`:
  equivalence between cusp translation orbits and projective cusp orbits when `-1 ∈ H`, and cusp
  count for `Γ₀(N)`.
- `CuspForm.one_le_orderAtCuspTranslationOrbit`,
  `CuspForm.orderAtCuspTranslationOrbit_infty_Gamma0`: cusp-order lower bound and identification
  at `∞`.
- `CongruenceSubgroup.two_mul_card_cuspOrbit_Gamma0_le_index_add_one`: `2 * ε_∞(N) ≤ μ(N) + 1`.
- `CuspForm.finrank_Gamma0_le`, `CuspForm.finrank_Gamma0_add_cusps_le_of_finrank_pos`,
  `CuspForm.finrank_Gamma0_add_cusps_le`, `CuspForm.finrank_Gamma0_add_cusps_le_of_six_le`:
  valence-formula cusp-form dimension upper bounds for `Γ₀(N)`.
- `ModularForm.not_exists_degree_one_Gamma0`,
  `CuspForm.finrank_Gamma0_add_cusps_le_of_genus_pos`: nonexistence of degree-one maps on
  positive-genus modular curves `X₀(N)` and the sharpened bound.
- `CuspForm.linearIndependent_of_qExpansion_det_ne_zero`,
  `CuspForm.linearIndependent_of_qExpansion_matrix_det_ne_zero`,
  `CuspForm.finrank_eq_of_linearIndependent_of_le`,
  `CuspForm.span_eq_top_of_linearIndependent_of_finrank_le`,
  `CuspForm.basisOfLinearIndependentOfFinrankLe`: $q$-expansion determinant independence and basis
  completion.
- `CuspForm.finrank_Gamma0_three_six_le`, `CuspForm.finrank_Gamma0_fourteen_six_le`: concrete
  non-vacuity benchmarks (`dim S_6(Γ₀(3)) ≤ 1` and `dim S_6(Γ₀(14)) ≤ 8`).

## References

* Ebénézer Ntienjem, *Evaluation of Convolution Sums entailing mixed Divisor Functions for a
  Class of Levels*, arXiv:1903.06019 (2019) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Complex CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  TauCeti TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Topology

section CuspOrbitsAndWidth

private lemma toGL_map_intCast_eq_mapGL (g : SL(2, ℤ)) :
    toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) g) = mapGL ℝ g := rfl

private noncomputable def sl2zEquivSLReal : SL(2, ℤ) ≃* 𝒮ℒ :=
  MulEquiv.ofBijective (mapGL ℝ).rangeRestrict
    ⟨fun _ _ h ↦ mapGL_injective (congrArg Subtype.val h), (mapGL ℝ).rangeRestrict_surjective⟩

private lemma sl2zEquivSLReal_apply (γ : SL(2, ℤ)) :
    sl2zEquivSLReal γ = (mapGL ℝ).rangeRestrict γ := (rfl)

namespace ModularForm

variable (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]

private noncomputable def cuspTranslationOrbitToCuspOrbit
    (c : CuspTranslationOrbit (H.map (mapGL ℝ))) : (H.map sl2zToPSL2R).CuspOrbit :=
  Quotient.liftOn c
    (fun q ↦ Quotient.liftOn q
      (fun x ↦ H.cuspOrbitOfSL2Z (sl2zEquivSLReal.symm x)⁻¹)
      fun a b hab ↦ by
        have hq : (QuotientGroup.mk a : 𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ) =
            QuotientGroup.mk b := Quotient.sound hab
        have hγ := congrArg (fun u : 𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ ↦
          (⟦u⟧ : CuspTranslationOrbit (H.map (mapGL ℝ)))) hq
        have ha : a = (mapGL ℝ).rangeRestrict (sl2zEquivSLReal.symm a) :=
          (sl2zEquivSLReal.apply_symm_apply a).symm
        have hb : b = (mapGL ℝ).rangeRestrict (sl2zEquivSLReal.symm b) :=
          (sl2zEquivSLReal.apply_symm_apply b).symm
        rw [ha, hb] at hγ
        exact cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq hγ)
    fun q₁ q₂ hq ↦ by
      induction q₁ using Quotient.inductionOn with
      | h x₁ =>
        induction q₂ using Quotient.inductionOn with
        | h x₂ =>
          have hγ : (⟦QuotientGroup.mk x₁⟧ : CuspTranslationOrbit (H.map (mapGL ℝ))) =
              ⟦QuotientGroup.mk x₂⟧ := Quotient.sound hq
          have hx₁ : x₁ = (mapGL ℝ).rangeRestrict (sl2zEquivSLReal.symm x₁) :=
            (sl2zEquivSLReal.apply_symm_apply x₁).symm
          have hx₂ : x₂ = (mapGL ℝ).rangeRestrict (sl2zEquivSLReal.symm x₂) :=
            (sl2zEquivSLReal.apply_symm_apply x₂).symm
          rw [hx₁, hx₂] at hγ
          exact cuspOrbitOfSL2Z_inv_eq_of_cuspTranslationOrbit_mk_eq hγ

private lemma cuspTranslationOrbitToCuspOrbit_mk (γ : SL(2, ℤ)) :
    cuspTranslationOrbitToCuspOrbit H
        (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit (H.map (mapGL ℝ))) =
      H.cuspOrbitOfSL2Z γ⁻¹ := by
  change H.cuspOrbitOfSL2Z (sl2zEquivSLReal.symm ((mapGL ℝ).rangeRestrict γ))⁻¹ = _
  rw [← sl2zEquivSLReal_apply, MulEquiv.symm_apply_apply]

/-- When `-1 ∈ H`, the cusp translation orbits of `H` are in canonical bijection with the
projective cusp orbits of `H.map sl2zToPSL2R`. -/
def cuspTranslationOrbitEquivCuspOrbit (hneg : (-1 : SL(2, ℤ)) ∈ H) :
    CuspTranslationOrbit (H.map (mapGL ℝ)) ≃ (H.map sl2zToPSL2R).CuspOrbit := by
  refine Equiv.ofBijective (cuspTranslationOrbitToCuspOrbit H) ⟨?_, ?_⟩
  · intro c₁ c₂ hc
    induction c₁ using CuspTranslationOrbit.induction_on with
    | h γ₁ =>
      induction c₂ using CuspTranslationOrbit.induction_on with
      | h γ₂ =>
        rw [cuspTranslationOrbitToCuspOrbit_mk, cuspTranslationOrbitToCuspOrbit_mk] at hc
        obtain ⟨h, hh, hc0⟩ := (H.cuspOrbitOfSL2Z_eq_iff γ₁⁻¹ γ₂⁻¹).mp hc
        rw [inv_inv] at hc0
        have hex : ∃ (h' : SL(2, ℤ)) (j : ℤ),
            h' ∈ H ∧ γ₁ * h' * γ₂⁻¹ = ModularGroup.T ^ j := by
          rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hT | hT
          · exact ⟨h, (γ₁ * h * γ₂⁻¹) 0 1, hh, hT⟩
          · refine ⟨-h, -((γ₁ * h * γ₂⁻¹) 0 1), ?_, ?_⟩
            · simpa only [neg_mul, one_mul] using H.mul_mem hneg hh
            · calc γ₁ * (-h) * γ₂⁻¹ = -(γ₁ * h * γ₂⁻¹) := by simp
                _ = -(-ModularGroup.T ^ (-((γ₁ * h * γ₂⁻¹) 0 1))) := congrArg Neg.neg hT
                _ = ModularGroup.T ^ (-((γ₁ * h * γ₂⁻¹) 0 1)) := neg_neg _
        obtain ⟨h', j, hh', hj⟩ := hex
        have hmem : h'⁻¹ ∈ H := H.inv_mem hh'
        have hprod : (ModularGroup.T ^ j * γ₂)⁻¹ * γ₁ = h'⁻¹ := by
          have hmul : γ₁ * h' = ModularGroup.T ^ j * γ₂ := by
            calc γ₁ * h' = (γ₁ * h' * γ₂⁻¹) * γ₂ := by group
              _ = ModularGroup.T ^ j * γ₂ := by rw [hj]
          calc (ModularGroup.T ^ j * γ₂)⁻¹ * γ₁ = (γ₁ * h')⁻¹ * γ₁ := by rw [hmul]
            _ = h'⁻¹ := by group
        have hquot : (QuotientGroup.mk (TSL ^ j * (mapGL ℝ).rangeRestrict γ₂) :
            𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ) =
            QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ₁) := by
          rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
          have hcoe : (↑((TSL ^ j * (mapGL ℝ).rangeRestrict γ₂)⁻¹ *
              (mapGL ℝ).rangeRestrict γ₁ : 𝒮ℒ) : GL (Fin 2) ℝ) = mapGL ℝ h'⁻¹ := by
            simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_TSL_zpow,
              MonoidHom.coe_rangeRestrict, toGL_map_intCast_eq_mapGL]
            rw [← map_mul, ← map_inv, ← map_mul, hprod]
          rw [hcoe]
          exact Subgroup.mem_map_of_mem _ hmem
        refine Quotient.sound ⟨⟨TSL ^ j, Subgroup.mem_zpowers_iff.mpr ⟨j, rfl⟩⟩, ?_⟩
        simpa only [Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul] using hquot
  · intro C
    obtain ⟨γ, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    refine ⟨⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧, ?_⟩
    rw [cuspTranslationOrbitToCuspOrbit_mk, inv_inv]

@[simp]
theorem cuspTranslationOrbitEquivCuspOrbit_mk (hneg : (-1 : SL(2, ℤ)) ∈ H) (γ : SL(2, ℤ)) :
    cuspTranslationOrbitEquivCuspOrbit H hneg
        (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ : CuspTranslationOrbit (H.map (mapGL ℝ))) =
      H.cuspOrbitOfSL2Z γ⁻¹ :=
  cuspTranslationOrbitToCuspOrbit_mk H γ

@[simp]
theorem cuspTranslationOrbitEquivCuspOrbit_symm_cuspOrbitOfSL2Z (hneg : (-1 : SL(2, ℤ)) ∈ H)
    (γ : SL(2, ℤ)) :
    (cuspTranslationOrbitEquivCuspOrbit H hneg).symm (H.cuspOrbitOfSL2Z γ) =
      ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
        𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ := by
  rw [Equiv.symm_apply_eq, cuspTranslationOrbitEquivCuspOrbit_mk, inv_inv]

/-- The number of cusp translation orbits of `Γ₀(N)` equals `∑ d ∣ N, φ(gcd(d, N / d))`. -/
theorem card_cuspTranslationOrbit_Gamma0 (N : ℕ) [NeZero N] :
    Nat.card (CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) =
      ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) := by
  rw [Nat.card_congr (cuspTranslationOrbitEquivCuspOrbit (Gamma0 N) neg_one_mem_Gamma0),
    card_cuspOrbit_Gamma0]

end ModularForm

namespace CuspForm

private lemma card_cosets_Gamma0 (N : ℕ) :
    Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
    MonoidHom.range_eq_map (mapGL ℝ), ← Subgroup.relIndex_comap,
    Subgroup.comap_map_eq_self_of_injective mapGL_injective, Subgroup.relIndex_top_right]

private lemma integerCuspWidth_Gamma0 (N : ℕ) :
    TauCeti.Subgroup.integerCuspWidth ((Gamma0 N).map (mapGL ℝ)) = 1 :=
  Nat.dvd_one.mp <| TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp <| by
    simpa only [Nat.cast_one] using TauCeti.one_mem_strictPeriods_Gamma0_map N

/-- For a nonzero cusp form on a finite-index subgroup `H ≤ SL(2, ℤ)`, the order at every cusp
translation orbit is at least `1`. -/
theorem one_le_orderAtCuspTranslationOrbit (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] {k : ℤ}
    {f : CuspForm (H.map (mapGL ℝ)) k} (hf : f ≠ 0)
    (c : CuspTranslationOrbit (H.map (mapGL ℝ))) :
    (1 : ℤ) ≤ orderAtCuspTranslationOrbit f c := by
  have hfne : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf (DFunLike.coe_injective h0)
  induction c using CuspTranslationOrbit.induction_on with
  | h γ =>
    let q : 𝒮ℒ ⧸ (H.map (mapGL ℝ)).subgroupOf 𝒮ℒ :=
      QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ)
    have hw_pos : 0 < minimalPeriod (TSL • ·) q := by
      have hpos := cuspTranslationOrbitWidth_pos (⟦q⟧ : CuspTranslationOrbit (H.map (mapGL ℝ)))
      rwa [cuspTranslationOrbitWidth_mk] at hpos
    have hwR : (0 : ℝ) < (minimalPeriod (TSL • ·) q : ℕ) := by exact_mod_cast hw_pos
    have hper := periodic_quotientFunc f q
    have hhol := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f q
    have hbdd := TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f q
    have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction
        ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (SlashInvariantForm.quotientFunc f q)) 0 :=
      analyticAt_cuspFunction_zero hwR hper hhol hbdd
    have hq_ne : qExpansion ((minimalPeriod (TSL • ·) q : ℕ) : ℝ)
        (SlashInvariantForm.quotientFunc f q) ≠ 0 := by
      rw [Ne, qExpansion_eq_zero_iff hwR hper hhol hbdd]
      exact (TauCeti.SlashInvariantForm.quotientFunc_eq_zero_iff q).not.mpr hfne
    have htop : analyticOrderAt (UpperHalfPlane.cuspFunction
        ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (SlashInvariantForm.quotientFunc f q)) 0 ≠ ⊤ := by
      rw [← qExpansion_order_eq_analyticOrderAt_cuspFunction han, Ne, PowerSeries.order_eq_top]
      exact hq_ne
    have hslash : SlashInvariantForm.quotientFunc f q = (⇑f ∣[k] γ⁻¹) := by
      rw [SlashInvariantForm.quotientFunc_mk, MonoidHom.coe_rangeRestrict, ← map_inv,
        _root_.ModularForm.SL_slash]
      rfl
    have hzero : UpperHalfPlane.cuspFunction
        ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (SlashInvariantForm.quotientFunc f q) 0 = 0 := by
      rw [UpperHalfPlane.cuspFunction_apply_zero hwR han hper, hslash]
      exact (CuspFormClass.zero_at_infty_slash f γ⁻¹).valueAtInfty_eq_zero
    have hpos : 0 < qExpansionOrderAtCusp
        ((minimalPeriod (TSL • ·) q : ℕ) : ℝ) (SlashInvariantForm.quotientFunc f q) :=
      (TauCeti.qExpansionOrderAtCusp_pos_iff han htop).mpr hzero
    have hmk : orderAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit (H.map (mapGL ℝ))) =
        qExpansionOrderAtCusp ((minimalPeriod (TSL • ·) q : ℕ) : ℝ)
          (SlashInvariantForm.quotientFunc f q) :=
      orderAtCuspTranslationOrbit_mk f q
    change (1 : ℤ) ≤ orderAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit (H.map (mapGL ℝ)))
    rw [hmk]
    omega

/-- At the base cusp translation orbit `∞` of `Γ₀(N)`, the order of a cusp form equals the order
of its width-`1` `q`-expansion. -/
theorem orderAtCuspTranslationOrbit_infty_Gamma0 (N : ℕ) [NeZero N] {k : ℤ}
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k) :
    orderAtCuspTranslationOrbit f
        (⟦(QuotientGroup.mk 1 :
          𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) =
      ((qExpansion 1 ⇑f).order.toNat : ℤ) := by
  rw [orderAtCuspTranslationOrbit_mk_one, integerCuspWidth_Gamma0 N, Nat.cast_one,
    qExpansionOrderAtCusp_def]

end CuspForm

end CuspOrbitsAndWidth

section CuspCountBound

private def gamma0CuspCount (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, Nat.totient (Nat.gcd d (n / d))

private lemma gcd_mul_eq_mul_gcd_of_coprime {a b d₁ d₂ : ℕ} (hab : a.Coprime b)
    (hd₁ : d₁ ∣ a) (hd₂ : d₂ ∣ b) :
    Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂)) = Nat.gcd d₁ (a / d₁) * Nat.gcd d₂ (b / d₂) := by
  have hdvd : Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂)) ∣ a * b :=
    (Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul hd₁ hd₂)
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  rw [← (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).mpr hdvd]
  refine Nat.mul_dvd_mul (Nat.dvd_gcd ?_ ?_) (Nat.dvd_gcd ?_ ?_)
  · have h1 : Nat.gcd (Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂))) a ∣ d₁ * d₂ :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    exact ((hab.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      hd₂).dvd_of_dvd_mul_right h1
  · have h2 : Nat.gcd (Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂))) a ∣ a / d₁ * (b / d₂) :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact ((hab.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hd₂)).dvd_of_dvd_mul_right h2
  · have h3 : Nat.gcd (Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂))) b ∣ d₁ * d₂ :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    exact ((hab.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      hd₁).dvd_of_dvd_mul_left h3
  · have h4 : Nat.gcd (Nat.gcd (d₁ * d₂) (a / d₁ * (b / d₂))) b ∣ a / d₁ * (b / d₂) :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact ((hab.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right
      (Nat.div_dvd_of_dvd hd₁)).dvd_of_dvd_mul_left h4

private lemma gamma0CuspCount_mul {a b : ℕ} (hab : a.Coprime b) :
    gamma0CuspCount (a * b) = gamma0CuspCount a * gamma0CuspCount b := by
  simp only [gamma0CuspCount]
  rw [hab.divisors_mul, Finset.sum_map]
  change ∑ p ∈ (a.divisors ×ˢ b.divisors).attach,
      Nat.totient (Nat.gcd (p.val.1 * p.val.2) (a * b / (p.val.1 * p.val.2))) = _
  rw [Finset.sum_attach (a.divisors ×ˢ b.divisors)
    (fun p : ℕ × ℕ ↦ Nat.totient (Nat.gcd (p.1 * p.2) (a * b / (p.1 * p.2)))),
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
  obtain ⟨hd₁a, -⟩ := Nat.mem_divisors.mp hd₁
  obtain ⟨hd₂b, -⟩ := Nat.mem_divisors.mp hd₂
  have hdiv : a * b / (d₁ * d₂) = (a / d₁) * (b / d₂) := by
    rcases hd₁a with ⟨u, rfl⟩
    rcases hd₂b with ⟨v, rfl⟩
    rcases eq_or_ne d₁ 0 with rfl | hd1
    · simp at hd₁
    rcases eq_or_ne d₂ 0 with rfl | hd2
    · simp at hd₂
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd1),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd2),
      show d₁ * u * (d₂ * v) = (d₁ * d₂) * (u * v) by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd1) (Nat.pos_of_ne_zero hd2))]
  rw [hdiv, gcd_mul_eq_mul_gcd_of_coprime hab hd₁a hd₂b]
  exact Nat.totient_mul (Nat.Coprime.of_dvd
    ((Nat.gcd_dvd_left d₁ (a / d₁)).trans hd₁a) ((Nat.gcd_dvd_left d₂ (b / d₂)).trans hd₂b) hab)

private lemma gamma0CuspCount_prime_pow {p k : ℕ} (hp : p.Prime) :
    gamma0CuspCount (p ^ k) = ∑ i ∈ Finset.range (k + 1), Nat.totient (p ^ min i (k - i)) := by
  rw [gamma0CuspCount, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.pow_div hik hp.pos]
  rcases le_total i (k - i) with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma sum_totient_prime_pow_range {p m : ℕ} (hp : p.Prime) :
    ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ i) = p ^ m := by
  rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]

private lemma sum_totient_prime_pow_Ico {p m a : ℕ} (hp : p.Prime) (hm : a ≤ 2 * m + 1)
    (hma : m < a) :
    ∑ i ∈ Finset.Ico (m + 1) (a + 1), Nat.totient (p ^ min i (a - i)) = p ^ (a - m - 1) := by
  have hle : ∀ i ∈ Finset.Ico (m + 1) (a + 1), min i (a - i) = a - i := fun i hi ↦ by
    have h1 := (Finset.mem_Ico.mp hi).1
    have h2 : a - i ≤ i := Nat.sub_le_iff_le_add.mpr (by omega)
    exact min_eq_right h2
  calc ∑ i ∈ Finset.Ico (m + 1) (a + 1), Nat.totient (p ^ min i (a - i))
      = ∑ i ∈ Finset.Ico (m + 1) (a + 1), Nat.totient (p ^ (a - i)) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hle i hi]
    _ = ∑ j ∈ Finset.range (a - m), Nat.totient (p ^ j) := by
        refine Finset.sum_nbij' (fun i ↦ a - i) (fun j ↦ a - j)
          (fun i hi ↦ Finset.mem_range.mpr (by
            have h1 := (Finset.mem_Ico.mp hi).1; have h2 := (Finset.mem_Ico.mp hi).2; omega))
          (fun j hj ↦ Finset.mem_Ico.mpr (by
            have h1 := Finset.mem_range.mp hj
            exact ⟨by omega, by omega⟩))
          (fun i hi ↦ Nat.sub_sub_self (Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2))
          (fun j hj ↦ Nat.sub_sub_self (by have := Finset.mem_range.mp hj; omega))
          fun _ _ ↦ rfl
    _ = p ^ (a - m - 1) := by
        rw [show a - m = (a - m - 1) + 1 by omega]
        exact sum_totient_prime_pow_range hp

private lemma gamma0CuspCount_prime {p : ℕ} (hp : p.Prime) :
    gamma0CuspCount p = 2 := by
  simpa using (gamma0CuspCount_prime_pow hp (k := 1)).trans (by simp [Finset.sum_range_succ])

private lemma gamma0CuspCount_prime_pow_le_half {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (h21 : ¬ (p = 2 ∧ k = 1)) :
    2 * gamma0CuspCount (p ^ k) ≤ (Gamma0 (p ^ k)).index := by
  rw [Gamma0_prime_power_index p hp k hk, gamma0CuspCount_prime_pow hp]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hsum : ∑ i ∈ Finset.range 2, Nat.totient (p ^ min i (1 - i)) = 2 := by
      simp [Finset.sum_range_succ]
    rw [hsum]
    simp only [Nat.sub_self, pow_zero, one_mul]
    omega
  · have hrange (m a : ℕ) (hma : 2 * m ≤ a) :
        ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ min i (a - i)) = p ^ m := by
      calc ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ min i (a - i))
          = ∑ i ∈ Finset.range (m + 1), Nat.totient (p ^ i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [min_eq_left (by omega)]
        _ = p ^ m := sum_totient_prime_pow_range hp
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      rw [show m + m = 2 * m by ring,
        ← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * m + 1 by omega),
        hrange m (2 * m) le_rfl, sum_totient_prime_pow_Ico hp (by omega) (by omega),
        show 2 * m - m - 1 = m - 1 by omega]
      have hpm : p ^ m = p ^ (m - 1) * p := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have hpow_le : 2 * p ^ (m - 1) ≤ p ^ (2 * m - 1) := by
        have hpm2 : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        calc 2 * p ^ (m - 1) ≤ p ^ m * p ^ (m - 1) := Nat.mul_le_mul_right _ hpm2
          _ = p ^ (m + (m - 1)) := (pow_add _ _ _).symm
          _ = p ^ (2 * m - 1) := by congr 1; omega
      calc 2 * (p ^ m + p ^ (m - 1)) = (2 * p ^ (m - 1)) * (p + 1) := by rw [hpm]; ring
        _ ≤ p ^ (2 * m - 1) * (p + 1) := Nat.mul_le_mul_right _ hpow_le
    · have hm : 1 ≤ m := by omega
      rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ 2 * m + 1 + 1 by omega),
        hrange m (2 * m + 1) (by omega), sum_totient_prime_pow_Ico hp le_rfl (by omega),
        show 2 * m + 1 - m - 1 = m by omega]
      have h6 : 4 ≤ p ^ m * (p + 1) := by
        have h1' : 2 ≤ p ^ m := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have h2' : 3 ≤ p + 1 := by have := hp.two_le; omega
        nlinarith
      calc 2 * (p ^ m + p ^ m) = 4 * p ^ m := by ring
        _ ≤ (p ^ m * (p + 1)) * p ^ m := Nat.mul_le_mul_right _ h6
        _ = p ^ (2 * m + 1 - 1) * (p + 1) := by
            rw [Nat.add_sub_cancel, show 2 * m = m + m by ring, pow_add]
            ring

private lemma gamma0CuspCount_le_index {n : ℕ} (hn : n ≠ 0) :
    gamma0CuspCount n ≤ (Gamma0 n).index := by
  rw [Nat.multiplicative_factorization gamma0CuspCount (fun _ _ ↦ gamma0CuspCount_mul) (by
    simp [gamma0CuspCount]) hn,
    Gamma0_index_eq_prod_factorization hn]
  have hprod_le : (∏ p ∈ n.primeFactors, gamma0CuspCount (p ^ n.factorization p)) ≤
      ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p + 1)) := by
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpk : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle : gamma0CuspCount (p ^ n.factorization p) ≤
        (Gamma0 (p ^ n.factorization p)).index := by
      by_cases h21 : p = 2 ∧ n.factorization p = 1
      · rcases h21 with ⟨rfl, hk1⟩
        rw [hk1, pow_one, gamma0CuspCount_prime Nat.prime_two, Gamma0_prime_index 2 Nat.prime_two]
        omega
      · have := gamma0CuspCount_prime_pow_le_half hpp hpk h21
        omega
    simpa only [Gamma0_prime_power_index p hpp _ hpk] using hle
  exact hprod_le

private lemma two_mul_gamma0CuspCount_le_of_odd {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    2 * gamma0CuspCount m ≤ (Gamma0 m).index := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
  have hpk : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm0 hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
  have hsplit : m = p ^ m.factorization p * (m / p ^ m.factorization p) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hcop : (p ^ m.factorization p).Coprime (m / p ^ m.factorization p) :=
    (Nat.coprime_ordCompl hp hm0).pow_left _
  have hq0 : m / p ^ m.factorization p ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.ordProj_dvd m p))
      (pow_pos hp.pos _))
  rw [hsplit, gamma0CuspCount_mul hcop, Gamma0_index_mul_of_coprime hcop, ← mul_assoc]
  exact Nat.mul_le_mul (gamma0CuspCount_prime_pow_le_half hp hpk fun h ↦ hp2 h.1)
    (gamma0CuspCount_le_index hq0)

/-- Across all levels `N ≥ 1`, twice the number of cusps of `Γ₀(N)` is at most
`[SL₂(ℤ) : Γ₀(N)] + 1`. -/
theorem _root_.CongruenceSubgroup.two_mul_card_cuspOrbit_Gamma0_le_index_add_one
    (N : ℕ) [NeZero N] :
    2 * (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) ≤ (Gamma0 N).index + 1 := by
  change 2 * gamma0CuspCount N ≤ (Gamma0 N).index + 1
  have hN0 : N ≠ 0 := NeZero.ne N
  let a := N.factorization 2
  let m := N / 2 ^ a
  have hsplit : N = 2 ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)).symm
  have hcop : (2 ^ a).Coprime m := (Nat.coprime_ordCompl Nat.prime_two hN0).pow_left _
  have hm0 : m ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.ordProj_dvd N 2)) (by positivity))
  have hm_odd : Odd m := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact Nat.not_dvd_ordCompl Nat.prime_two hN0
  rcases Nat.lt_trichotomy a 1 with ha0 | ha1 | ha2
  · have ha : a = 0 := by omega
    rw [ha, pow_zero, one_mul] at hsplit
    rw [hsplit]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)) with hm1 | hm1
    · rw [← hm1]; simp [gamma0CuspCount]
    · exact (two_mul_gamma0CuspCount_le_of_odd hm_odd hm1).trans (Nat.le_succ _)
  · rw [hsplit, gamma0CuspCount_mul hcop, Gamma0_index_mul_of_coprime hcop, ha1, pow_one,
      gamma0CuspCount_prime Nat.prime_two, Gamma0_prime_index 2 Nat.prime_two]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm0)) with hm1 | hm1
    · rw [← hm1]; simp [gamma0CuspCount]
    · have h2m := two_mul_gamma0CuspCount_le_of_odd hm_odd hm1
      nlinarith
  · have h2a := gamma0CuspCount_prime_pow_le_half Nat.prime_two (Nat.le_of_lt ha2)
      (fun h ↦ by omega)
    have hm_le := gamma0CuspCount_le_index hm0
    rw [hsplit, gamma0CuspCount_mul hcop, Gamma0_index_mul_of_coprime hcop, ← mul_assoc]
    exact (Nat.mul_le_mul h2a hm_le).trans (Nat.le_succ _)

end CuspCountBound

namespace CuspForm

section ValenceBound

private lemma qExpansion_ne_zero_of_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    {f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hf : f ≠ 0) :
    qExpansion 1 ⇑f ≠ 0 := by
  have h1 := TauCeti.one_mem_strictPeriods_Gamma0_map N
  rw [Ne, UpperHalfPlane.qExpansion_eq_zero_iff one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f h1) (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f)]
  exact fun h0 ↦ hf (DFunLike.coe_injective h0)

/-- If `S_k(Γ₀(N))` is nontrivial, then
`dim S_k(Γ₀(N)) + ε_∞(N) ≤ (k * [SL₂(ℤ) : Γ₀(N)]) / 12 + 1`. -/
theorem finrank_Gamma0_add_cusps_le_of_finrank_pos (N : ℕ) [NeZero N] (k : ℕ)
    (hpos : 0 < Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) +
        ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ≤
      k * (Gamma0 N).index / 12 + 1 := by
  classical
  let 𝒢 := (Gamma0 N).map (mapGL ℝ)
  let d := Module.finrank ℂ (CuspForm 𝒢 k)
  let T : CuspForm 𝒢 k →ₗ[ℂ] Fin (d - 1) → ℂ :=
    LinearMap.pi fun i ↦ qExpansionCoeffₗ one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      k (i.val + 1)
  have hlt : Module.finrank ℂ (Fin (d - 1) → ℂ) < Module.finrank ℂ (CuspForm 𝒢 k) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact Nat.sub_lt hpos zero_lt_one
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hker
    exact hlt.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker))
  obtain ⟨f, hfker, hf0⟩ := (Submodule.ne_bot_iff _).mp hker_ne
  rw [LinearMap.mem_ker] at hfker
  have hcoeff : ∀ n < d, (qExpansion 1 ⇑f).coeff n = 0 := by
    intro n hn
    rcases n with _ | m
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
    · have hm : m < d - 1 := by omega
      simpa [T, qExpansionCoeffₗ_apply] using congrFun hfker ⟨m, hm⟩
  have hne_top : (qExpansion 1 ⇑f).order ≠ ⊤ :=
    mt PowerSeries.order_eq_top.mp (qExpansion_ne_zero_of_ne_zero hf0)
  have hord_nat : d ≤ (qExpansion 1 ⇑f).order.toNat := by
    have h1 : (d : ℕ∞) ≤ ((qExpansion 1 ⇑f).order.toNat : ℕ∞) := by
      rw [ENat.natCast_toNat hne_top]
      exact PowerSeries.nat_le_order _ _ hcoeff
    exact_mod_cast h1
  let infty : CuspTranslationOrbit 𝒢 := ⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧
  have hinfty : (d : ℤ) ≤ orderAtCuspTranslationOrbit f infty := by
    rw [orderAtCuspTranslationOrbit_infty_Gamma0 N f]
    exact_mod_cast hord_nat
  have hf_coe : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf0 (DFunLike.coe_injective h0)
  have hother : ∀ c ∈ Finset.univ.erase infty,
      (1 : ℤ) ≤ orderAtCuspTranslationOrbit f c := fun c _ ↦
    one_le_orderAtCuspTranslationOrbit (Gamma0 N) hf0 c
  have hsum_Z : (d : ℤ) + ((Finset.univ.erase infty).card : ℤ) ≤
      ∑ c : CuspTranslationOrbit 𝒢, orderAtCuspTranslationOrbit f c := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ infty)]
    have hsum2 : ((Finset.univ.erase infty).card : ℤ) ≤
        ∑ c ∈ Finset.univ.erase infty, orderAtCuspTranslationOrbit f c := by
      simpa using Finset.sum_le_sum hother
    linarith
  have hcard_c : (Finset.univ : Finset (CuspTranslationOrbit 𝒢)).card =
      ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact ModularForm.card_cuspTranslationOrbit_Gamma0 N
  have herase : (Finset.univ.erase infty).card + 1 =
      ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) := by
    rw [← hcard_c]
    exact Finset.card_erase_add_one (Finset.mem_univ infty)
  have hval := TauCeti.ModularForm.valence_formula_finiteIndex (Γ := Gamma0 N) f hf_coe
  have hint : (0 : ℚ) ≤ ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
      weightedOrderOfVanishingOnSubgroupOrbit f o :=
    finsum_nonneg (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  rw [card_cosets_Gamma0 N] at hval
  have hsum_Q : (d : ℚ) + ((Finset.univ.erase infty).card : ℚ) ≤
      ((k : ℤ) : ℚ) * ((Gamma0 N).index : ℚ) / 12 := by
    have h1 : (d : ℚ) + ((Finset.univ.erase infty).card : ℚ) ≤
        ∑ c : CuspTranslationOrbit 𝒢, (orderAtCuspTranslationOrbit f c : ℚ) := by
      exact_mod_cast hsum_Z
    linarith
  have hmul : (d + (Finset.univ.erase infty).card) * 12 ≤ k * (Gamma0 N).index := by
    have hq : ((d + (Finset.univ.erase infty).card : ℕ) : ℚ) * 12 ≤
        ((k * (Gamma0 N).index : ℕ) : ℚ) := by
      push_cast at hsum_Q ⊢
      linarith
    exact_mod_cast hq
  have hdiv : d + (Finset.univ.erase infty).card ≤ k * (Gamma0 N).index / 12 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr hmul
  change d + ∑ g ∈ N.divisors, Nat.totient (Nat.gcd g (N / g)) ≤ k * (Gamma0 N).index / 12 + 1
  omega

/-- General valence-formula cusp-form dimension upper bound for `Γ₀(N)` (valid unconditionally for
all `N ≥ 1` and `k : ℕ`). -/
theorem finrank_Gamma0_le (N : ℕ) [NeZero N] (k : ℕ) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) ≤
      k * (Gamma0 N).index / 12 + 1 - ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) := by
  by_cases hpos : 0 < Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
  · have h := finrank_Gamma0_add_cusps_le_of_finrank_pos N k hpos
    omega
  · have h0 : Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) = 0 := by omega
    rw [h0]
    exact Nat.zero_le _

/-- Additive valence-formula cusp-form dimension upper bound for `Γ₀(N)` whenever the cusp count
is at most `k * [SL₂(ℤ) : Γ₀(N)] / 12 + 1`. -/
theorem finrank_Gamma0_add_cusps_le (N : ℕ) [NeZero N] (k : ℕ)
    (hcusps : ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ≤
      k * (Gamma0 N).index / 12 + 1) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) +
        ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ≤
      k * (Gamma0 N).index / 12 + 1 := by
  by_cases hpos : 0 < Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
  · exact finrank_Gamma0_add_cusps_le_of_finrank_pos N k hpos
  · have h0 : Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) = 0 := by omega
    simpa only [h0, zero_add] using hcusps

/-- Unconditional additive valence-formula cusp-form dimension upper bound for `Γ₀(N)` in weight
`k ≥ 6`. -/
theorem finrank_Gamma0_add_cusps_le_of_six_le (N : ℕ) [NeZero N] {k : ℕ} (hk : 6 ≤ k) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) +
        ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ≤
      k * (Gamma0 N).index / 12 + 1 := by
  refine finrank_Gamma0_add_cusps_le N k ?_
  have h2 := two_mul_card_cuspOrbit_Gamma0_le_index_add_one N
  have h6 : 6 * (Gamma0 N).index ≤ k * (Gamma0 N).index := Nat.mul_le_mul_right _ hk
  omega

end ValenceBound

end CuspForm

section PositiveGenus

private lemma ramificationDegree_eq_zero_of_degree_eq_one
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
    (f : FiniteHolomorphicMap X Y) (hf : degree f = 1) :
    ramificationDegree f = 0 := by
  have hmult : ∀ x : X, localMultiplicity f x = 1 := fun x ↦ by
    have h1 := localMultiplicity_pos f x
    have h2 := (localMultiplicity_le_degree f x).trans_eq hf
    omega
  rw [ramificationDegree_def]
  exact finsum_eq_zero_of_forall_eq_zero fun x ↦ by rw [hmult x, Nat.sub_self]

private lemma finsum_ellipticDefect_Gamma0 (N : ℕ) [NeZero N] :
    ∑ᶠ q ∈ ((Gamma0 N).map sl2zToPSL2R).ellipticOrbits,
        (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2} : ℝ) * (1 / 2) +
        (Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} : ℝ) * (2 / 3) := by
  classical
  let Δ := (Gamma0 N).map sl2zToPSL2R
  let E2 : Set (orbitRel.Quotient Δ ℍ) := {q | cardStabilizerOnOrbit q = 2}
  let E3 : Set (orbitRel.Quotient Δ ℍ) := {q | cardStabilizerOnOrbit q = 3}
  have hE_fin : Δ.ellipticOrbits.Finite := (TauCeti.isCofinite_Gamma0 N).finite_ellipticOrbits
  have hsplit : Δ.ellipticOrbits = E2 ∪ E3 := by
    ext q
    induction q using Quotient.inductionOn with
    | h z =>
      rw [Subgroup.quotientMk_mem_ellipticOrbits_iff, mem_freeLocus, ← Subgroup.card_eq_one]
      simp only [Set.mem_union, Set.mem_ofPred_eq, cardStabilizerOnOrbit_mk, E2, E3]
      constructor
      · intro hne
        rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one hne with
          ⟨_, _, h2⟩ | ⟨_, _, h3⟩
        · exact Or.inl h2
        · exact Or.inr h3
      · rintro (h2 | h3) <;> omega
  have hdisj : Disjoint E2 E3 := Set.disjoint_left.mpr fun q h2 h3 ↦ by
    have h2' : cardStabilizerOnOrbit q = 2 := h2
    have h3' : cardStabilizerOnOrbit q = 3 := h3
    omega
  have hE2_fin : E2.Finite := hE_fin.subset (hsplit ▸ Set.subset_union_left)
  have hE3_fin : E3.Finite := hE_fin.subset (hsplit ▸ Set.subset_union_right)
  rw [hsplit, finsum_mem_union hdisj hE2_fin hE3_fin]
  have hsum2 : ∑ᶠ q ∈ E2, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 2} : ℝ) * (1 / 2) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hE2_fin]
    have hcongr : ∑ q ∈ hE2_fin.toFinset, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
        ∑ _q ∈ hE2_fin.toFinset, (1 / 2 : ℝ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq2 : cardStabilizerOnOrbit q = 2 := hE2_fin.mem_toFinset.mp hq
      rw [hq2]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hE2_fin,
      Set.ncard_ofPred]
  have hsum3 : ∑ᶠ q ∈ E3, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
      (Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 3} : ℝ) * (2 / 3) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hE3_fin]
    have hcongr : ∑ q ∈ hE3_fin.toFinset, (1 - (cardStabilizerOnOrbit q : ℝ)⁻¹) =
        ∑ _q ∈ hE3_fin.toFinset, (2 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq3 : cardStabilizerOnOrbit q = 3 := hE3_fin.mem_toFinset.mp hq
      rw [hq3]
      norm_num
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hE3_fin,
      Set.ncard_ofPred]
  rw [hsum2, hsum3]

namespace ModularForm

/-- When `6 ε_∞(N) + 3 ν₂(N) + 4 ν₃(N) ≤ [SL₂(ℤ) : Γ₀(N)]` (equivalently `g(X₀(N)) ≥ 1`), there is
no degree-`1` finite holomorphic map from the compactified modular curve `X₀(N)` to `OnePoint ℂ`. -/
theorem not_exists_degree_one_Gamma0 (N : ℕ) [NeZero N]
    (hgenus : 6 * (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) +
        3 * Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2} +
        4 * Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} ≤
      (Gamma0 N).index) :
    ¬ ∃ f : FiniteHolomorphicMap (((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient)
        (OnePoint ℂ), degree f = 1 := by
  rintro ⟨f, hf1⟩
  let Δ := (Gamma0 N).map sl2zToPSL2R
  have hle : Δ ≤ psl2zToPSL2R.range := (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hcof_Δ : Δ.IsCofinite := TauCeti.isCofinite_Gamma0 N
  have hcof_Γ : psl2zToPSL2R.range.IsCofinite := TauCeti.ModularGroup.isCofinite_psl2zToPSL2RRange
  have hcomp_Δ : CompactSpace Δ.CompactifiedQuotient :=
    Subgroup.IsCofinite.compactSpace_compactifiedQuotient hcof_Δ
  let π : FiniteHolomorphicMap Δ.CompactifiedQuotient psl2zToPSL2R.range.CompactifiedQuotient :=
    TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hle
  let g : FiniteHolomorphicMap Δ.CompactifiedQuotient (OnePoint ℂ) :=
    TauCeti.ModularGroup.jFiniteHolomorphicMap.comp π
  have hj_deg : degree TauCeti.ModularGroup.jFiniteHolomorphicMap = 1 := by
    rw [TauCeti.ModularGroup.coe_jFiniteHolomorphicMap, TauCeti.ModularGroup.degree_jSphere]
  have hj_ram : ramificationDegree TauCeti.ModularGroup.jFiniteHolomorphicMap = 0 :=
    ramificationDegree_eq_zero_of_degree_eq_one TauCeti.ModularGroup.jFiniteHolomorphicMap hj_deg
  have hf_ram : ramificationDegree f = 0 := ramificationDegree_eq_zero_of_degree_eq_one f hf1
  have hπ_deg : degree π = (Gamma0 N).index := by
    change degree (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap hle) = _
    rw [TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]
    exact degree_compactifiedQuotientMap_Gamma0 N
  have hg_deg : degree g = (Gamma0 N).index := by
    change degree (TauCeti.ModularGroup.jFiniteHolomorphicMap.comp π) = _
    rw [degree_comp, hj_deg, one_mul, hπ_deg]
  have hg_ram : ramificationDegree g =
      ramificationDegree (Subgroup.compactifiedQuotientMap hle) := by
    change ramificationDegree (TauCeti.ModularGroup.jFiniteHolomorphicMap.comp π) = _
    rw [ramificationDegree_comp, hj_ram, mul_zero, add_zero]
    exact congrArg ramificationDegree
      (TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap hle)
  have hrh := FiniteHolomorphicMap.neg_two_mul_degree_add_ramificationDegree_eq f g
  rw [hf1, hf_ram, hg_deg, hg_ram] at hrh
  have hram : (ramificationDegree (Subgroup.compactifiedQuotientMap hle) : ℝ) =
      2 * ((Gamma0 N).index : ℝ) - 2 := by
    have hZ : (ramificationDegree (Subgroup.compactifiedQuotientMap hle) : ℤ) =
        2 * ((Gamma0 N).index : ℤ) - 2 := by
      have hrh' : (-2 : ℤ) * 1 + 0 =
          -2 * ((Gamma0 N).index : ℤ) +
            (ramificationDegree (Subgroup.compactifiedQuotientMap hle) : ℤ) := by
        simpa using hrh
      linarith
    exact_mod_cast hZ
  have hram2 := TauCeti.Fuchsian.ramificationDegree_eq_index_mul_cusps_add_elliptic_sub hle hcof_Γ
  have hidx : ((Δ.subgroupOf psl2zToPSL2R.range).index : ℝ) = ((Gamma0 N).index : ℝ) := by
    have hEq : (Δ.subgroupOf psl2zToPSL2R.range).index = (Gamma0 N).index := by
      rw [← Subgroup.relIndex, Subgroup.relIndex_map_sl2zToPSL2R,
        le_antisymm (withCenter_le_Gamma0 le_rfl) (Gamma0 N).le_withCenter]
    exact_mod_cast hEq
  have hcusp_one : (Nat.card psl2zToPSL2R.range.CuspOrbit : ℝ) = 1 := by
    rw [Nat.card_unique]
    norm_num
  rw [hram, hidx, hcusp_one, TauCeti.ModularGroup.finsum_mem_ellipticOrbits_psl2zToPSL2RRange,
    card_cuspOrbit_Gamma0, finsum_ellipticDefect_Gamma0] at hram2
  have hR : 6 * ((∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) : ℕ) : ℝ) +
      3 * (Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 2} : ℝ) +
      4 * (Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 3} : ℝ) =
      ((Gamma0 N).index : ℝ) + 12 := by linarith
  have hNat : 6 * (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) +
      3 * Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 2} +
      4 * Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 3} =
      (Gamma0 N).index + 12 := by
    exact_mod_cast hR
  change 6 * (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) +
      3 * Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 2} +
      4 * Nat.card {q : orbitRel.Quotient Δ ℍ // cardStabilizerOnOrbit q = 3} ≤
    (Gamma0 N).index at hgenus
  omega

end ModularForm

section GenusPosSharpBound

private lemma cuspDatum_width_eq_cuspTranslationOrbitWidth (N : ℕ) [NeZero N] (γ : SL(2, ℤ))
    (D : ((Gamma0 N).map sl2zToPSL2R).CuspDatum)
    (hDc : D.cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ))
    (hDσ : D.scaling = sl2zToPSL2R γ⁻¹) :
    D.width = (cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹) :
        𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
        CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) : ℝ) := by
  let Δ := (Gamma0 N).map sl2zToPSL2R
  let 𝒢 := (Gamma0 N).map (mapGL ℝ)
  let q₀ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ := QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)
  let w : ℕ := minimalPeriod (TSL • ·) q₀
  have hcw : cuspTranslationOrbitWidth (⟦q₀⟧ : CuspTranslationOrbit 𝒢) = w :=
    cuspTranslationOrbitWidth_mk q₀
  rw [hcw]
  have hmem_w : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma0 N := by
    have hdvd : minimalPeriod (TSL • ·) q₀ ∣ w := dvd_rfl
    rw [minimalPeriod_TSL_dvd_iff] at hdvd
    have hcoe : (((((mapGL ℝ).rangeRestrict γ⁻¹)⁻¹ * TSL ^ w *
        (mapGL ℝ).rangeRestrict γ⁻¹ : 𝒮ℒ) : GL (Fin 2) ℝ)) =
        mapGL ℝ (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, ← zpow_natCast, coe_TSL_zpow,
        MonoidHom.coe_rangeRestrict, toGL_map_intCast_eq_mapGL, ← map_inv,
        inv_inv, ← map_mul, ← map_mul]
    rw [hcoe] at hdvd
    obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp hdvd
    rwa [← mapGL_injective hae]
  let g_w : Δ := ⟨sl2zToPSL2R (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹),
    Subgroup.mem_map_of_mem _ hmem_w⟩
  have hstab_w : g_w ∈ stabilizer Δ D.cusp := by
    rw [mem_stabilizer_iff, Subgroup.smul_def, hDc]
    dsimp only [g_w]
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
      TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  obtain ⟨m, hm⟩ := D.mem_stabilizer_iff_conj.mp hstab_w
  rw [hDσ, ← map_inv, inv_inv] at hm
  change sl2zToPSL2R γ⁻¹ * sl2zToPSL2R (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) * sl2zToPSL2R γ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (↑m * D.width) at hm
  rw [← map_mul, ← map_mul, show γ⁻¹ * (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) * γ =
      ModularGroup.T ^ (w : ℤ) by group,
    TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow] at hm
  have hw_eq_m : (w : ℝ) = (m : ℤ) * D.width :=
    Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hm
  obtain ⟨a, ha, ha_gen⟩ := D.generator.property
  have hgen_conj : sl2zToPSL2R (γ⁻¹ * a * γ) =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom D.width := by
    have hsc := D.scaling_mul_generator_mul_inv
    rw [hDσ, ← ha_gen, ← map_inv, inv_inv, ← map_mul, ← map_mul] at hsc
    exact hsc
  have hfix_infty : sl2zToPSL2R (γ⁻¹ * a * γ) • (∞ : OnePoint ℝ) = ∞ := by
    rw [hgen_conj, Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  have hc0 : (γ⁻¹ * a * γ) 1 0 = 0 :=
    (TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff _).mp hfix_infty
  have hex_k : ∃ (k : ℤ) (a' : SL(2, ℤ)),
      a' ∈ Gamma0 N ∧ γ⁻¹ * a' * γ = ModularGroup.T ^ k ∧ D.width = (k : ℝ) := by
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc0 with hT | hT
    · refine ⟨(γ⁻¹ * a * γ) 0 1, a, ha, hT, ?_⟩
      have h1 : Matrix.ProjectiveSpecialLinearGroup.upperRightHom D.width =
          Matrix.ProjectiveSpecialLinearGroup.upperRightHom (((γ⁻¹ * a * γ) 0 1 : ℤ) : ℝ) := by
        rw [← hgen_conj]
        conv_lhs => rw [hT]
        rw [TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]
      exact Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective h1
    · refine ⟨-((γ⁻¹ * a * γ) 0 1), -a, ?_, ?_, ?_⟩
      · simpa only [neg_mul, one_mul] using (Gamma0 N).mul_mem neg_one_mem_Gamma0 ha
      · calc γ⁻¹ * (-a) * γ = -(γ⁻¹ * a * γ) := by simp
          _ = -(-ModularGroup.T ^ (-((γ⁻¹ * a * γ) 0 1))) := congrArg Neg.neg hT
          _ = ModularGroup.T ^ (-((γ⁻¹ * a * γ) 0 1)) := neg_neg _
      · have h1 : Matrix.ProjectiveSpecialLinearGroup.upperRightHom D.width =
            Matrix.ProjectiveSpecialLinearGroup.upperRightHom
              ((-((γ⁻¹ * a * γ) 0 1) : ℤ) : ℝ) := by
          rw [← hgen_conj]
          conv_lhs => rw [hT]
          rw [sl2zToPSL2R_neg, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]
        exact Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective h1
  obtain ⟨k, a', ha', hka', hwk⟩ := hex_k
  have hk_pos : 0 < k := by
    have hkR : (0 : ℝ) < (k : ℝ) := hwk ▸ D.width_pos
    exact_mod_cast hkR
  let n : ℕ := k.toNat
  have hn_cast : (n : ℤ) = k := Int.toNat_of_nonneg hk_pos.le
  have hmem_n : (((((mapGL ℝ).rangeRestrict γ⁻¹)⁻¹ * TSL ^ n *
      (mapGL ℝ).rangeRestrict γ⁻¹ : 𝒮ℒ) : GL (Fin 2) ℝ)) ∈ 𝒢 := by
    have hconj_n : γ * ModularGroup.T ^ (n : ℕ) * γ⁻¹ = a' := by
      calc γ * ModularGroup.T ^ (n : ℕ) * γ⁻¹ = γ * ModularGroup.T ^ k * γ⁻¹ := by
            rw [← zpow_natCast, hn_cast]
        _ = γ * (γ⁻¹ * a' * γ) * γ⁻¹ := by rw [hka']
        _ = a' := by group
    have hcoe : (((((mapGL ℝ).rangeRestrict γ⁻¹)⁻¹ * TSL ^ n *
        (mapGL ℝ).rangeRestrict γ⁻¹ : 𝒮ℒ) : GL (Fin 2) ℝ)) =
        mapGL ℝ (γ * ModularGroup.T ^ (n : ℕ) * γ⁻¹) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, ← zpow_natCast, coe_TSL_zpow,
        MonoidHom.coe_rangeRestrict, toGL_map_intCast_eq_mapGL, ← map_inv,
        inv_inv, ← map_mul, ← map_mul, zpow_natCast]
    rw [hcoe, hconj_n]
    exact Subgroup.mem_map_of_mem _ ha'
  have hwdvd : w ∣ n := (minimalPeriod_TSL_dvd_iff ((mapGL ℝ).rangeRestrict γ⁻¹) n).mpr hmem_n
  have hwn_real : (w : ℝ) = (m : ℝ) * (n : ℝ) := by
    rw [hw_eq_m, hwk, ← hn_cast]
    norm_cast
  have hm_pos : 0 < m := by
    have hw_pos' : 0 < w := by
      have hp := cuspTranslationOrbitWidth_pos (⟦q₀⟧ : CuspTranslationOrbit 𝒢)
      rwa [cuspTranslationOrbitWidth_mk] at hp
    have : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by rw [← hwn_real]; exact_mod_cast hw_pos'
    exact_mod_cast pos_of_mul_pos_left this (Nat.cast_nonneg n)
  have hn_dvd_w : n ∣ w := by
    refine ⟨m.toNat, ?_⟩
    have hm_cast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_pos.le
    have hwn_Z : (w : ℤ) = m * (n : ℤ) := by exact_mod_cast hwn_real
    rw [← hm_cast] at hwn_Z
    have hwn_N : w = m.toNat * n := by exact_mod_cast hwn_Z
    linarith
  have hweqn : w = n := Nat.dvd_antisymm hwdvd hn_dvd_w
  rw [hweqn, hwk, ← hn_cast]
  norm_cast

private lemma sum_eq_card_imp_forall_eq_one {ι : Type*} (s : Finset ι) (g : ι → ℤ)
    (hge : ∀ x ∈ s, (1 : ℤ) ≤ g x) (hsum : ∑ x ∈ s, g x = (s.card : ℤ)) :
    ∀ x ∈ s, g x = 1 := by
  have hzero : ∑ x ∈ s, (g x - 1) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, sub_self]
  have hnonneg : ∀ x ∈ s, (0 : ℤ) ≤ g x - 1 := fun x hx ↦ sub_nonneg.mpr (hge x hx)
  intro x hx
  have hsub := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero x hx
  omega

private lemma extremal_cuspForm_order {N : ℕ} [NeZero N] {k : ℕ} {M j : ℕ} (hj : j < M + 1)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) k)
    (hfΦ : LinearMap.pi (fun i : Fin (M + 1) ↦ CuspForm.qExpansionCoeffₗ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map N) (k : ℤ) (i.val + 1)) f =
        Pi.single ⟨j, hj⟩ 1) :
    f ≠ 0 ∧
      orderAtCuspTranslationOrbit f
          (⟦(QuotientGroup.mk 1 :
            𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) = (j + 1 : ℕ) := by
  have hf_coeff_lt : ∀ n < j + 1, (qExpansion 1 ⇑f).coeff n = 0 := by
    intro n hn
    rcases n with _ | m
    · exact CuspFormClass.qExpansion_coeff_zero f one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
    · have hm : m < M + 1 := by omega
      have hne : (⟨m, hm⟩ : Fin (M + 1)) ≠ ⟨j, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      have h0 := congrFun hfΦ ⟨m, hm⟩
      simpa [CuspForm.qExpansionCoeffₗ_apply, Pi.single_apply, ite_eq_right_iff, hne] using h0
  have hf_coeff_eq : (qExpansion 1 ⇑f).coeff (j + 1) = 1 := by
    have h0 := congrFun hfΦ ⟨j, hj⟩
    simpa [CuspForm.qExpansionCoeffₗ_apply] using h0
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hc := hf_coeff_eq
    simp [h0, FunLike.coe_zero, qExpansion_zero] at hc
  have hf_order : (qExpansion 1 ⇑f).order = ((j + 1 : ℕ) : ℕ∞) :=
    PowerSeries.order_eq_nat.mpr ⟨by rw [hf_coeff_eq]; exact one_ne_zero, hf_coeff_lt⟩
  refine ⟨hf_ne, ?_⟩
  rw [CuspForm.orderAtCuspTranslationOrbit_infty_Gamma0 N f, hf_order, ENat.toNat_natCast]

private lemma quotient_cusp_meromorphicOrderAt {N : ℕ} [NeZero N] {k : ℕ}
    {f h : CuspForm ((Gamma0 N).map (mapGL ℝ)) k} (hf_ne : f ≠ 0) (hh_ne : h ≠ 0)
    {q : ℍ → ℂ} (hq_eq : ∀ z : ℍ, q z = h z / f z)
    {QFun : ((Gamma0 N).map sl2zToPSL2R).CompactifiedQuotient → ℂ}
    (hQFun_pull : ∀ z : ℍ, QFun (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk _ z)) = q z)
    (C : ((Gamma0 N).map sl2zToPSL2R).CuspOrbit) :
    ∃ (γ : SL(2, ℤ)), (Gamma0 N).cuspOrbitOfSL2Z γ = C ∧
      RiemannSurface.MeromorphicAt QFun (Subgroup.CompactifiedQuotient.ofCusp C) ∧
      RiemannSurface.meromorphicOrderAt QFun (Subgroup.CompactifiedQuotient.ofCusp C) =
        ((orderAtCuspTranslationOrbit h
            (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
              CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) -
          orderAtCuspTranslationOrbit f
            (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
              CuspTranslationOrbit ((Gamma0 N).map (mapGL ℝ))) : ℤ) :
          WithTop ℤ) := by
  let 𝒢 := (Gamma0 N).map (mapGL ℝ)
  have hf_coe_ne : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf_ne (DFunLike.coe_injective h0)
  have hh_coe_ne : (⇑h : ℍ → ℂ) ≠ 0 := fun h0 ↦ hh_ne (DFunLike.coe_injective h0)
  obtain ⟨γ, hγC⟩ := (Gamma0 N).cuspOrbitOfSL2Z_surjective C
  have hσ : sl2zToPSL2R γ⁻¹ • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = ∞ := by
    rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  obtain ⟨D, hDc, hDσ⟩ :=
    ((Gamma0 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ).exists_cuspDatum hσ
  have hDC : D.cuspOrbit = C := by
    rw [← hγC]
    exact Subtype.ext (by simp [hDc])
  let q₀ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ := QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)
  let w : ℕ := cuspTranslationOrbitWidth (⟦q₀⟧ : CuspTranslationOrbit 𝒢)
  have hDw : D.width = (w : ℝ) := cuspDatum_width_eq_cuspTranslationOrbitWidth N γ D hDc hDσ
  have hw_pos : 0 < w := cuspTranslationOrbitWidth_pos (⟦q₀⟧ : CuspTranslationOrbit 𝒢)
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw_pos
  have hper_f := periodic_quotientFunc f q₀
  have hper_h := periodic_quotientFunc h q₀
  rw [← cuspTranslationOrbitWidth_mk q₀] at hper_f hper_h
  have hhol_f := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f q₀
  have hhol_h := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc h q₀
  have hbdd_f := TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f q₀
  have hbdd_h := TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc h q₀
  have han_f : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ)
      (SlashInvariantForm.quotientFunc f q₀)) 0 :=
    analyticAt_cuspFunction_zero hwR hper_f hhol_f hbdd_f
  have han_h : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ)
      (SlashInvariantForm.quotientFunc h q₀)) 0 :=
    analyticAt_cuspFunction_zero hwR hper_h hhol_h hbdd_h
  have htop_f : analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
      (SlashInvariantForm.quotientFunc f q₀)) 0 ≠ ⊤ := by
    rw [← qExpansion_order_eq_analyticOrderAt_cuspFunction han_f, Ne, PowerSeries.order_eq_top,
      qExpansion_eq_zero_iff hwR hper_f hhol_f hbdd_f]
    exact (TauCeti.SlashInvariantForm.quotientFunc_eq_zero_iff q₀).not.mpr hf_coe_ne
  have htop_h : analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
      (SlashInvariantForm.quotientFunc h q₀)) 0 ≠ ⊤ := by
    rw [← qExpansion_order_eq_analyticOrderAt_cuspFunction han_h, Ne, PowerSeries.order_eq_top,
      qExpansion_eq_zero_iff hwR hper_h hhol_h hbdd_h]
    exact (TauCeti.SlashInvariantForm.quotientFunc_eq_zero_iff q₀).not.mpr hh_coe_ne
  have hpull_eq : (fun z : ℍ ↦ q (D.scaling⁻¹ • z)) =
      fun z : ℍ ↦ SlashInvariantForm.quotientFunc h q₀ z /
        SlashInvariantForm.quotientFunc f q₀ z := by
    funext z
    have hsc : D.scaling⁻¹ • z = mapGL ℝ γ • z := by
      rw [hDσ, ← map_inv, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
      rfl
    have hslash_eq : ∀ (g : CuspForm 𝒢 (k : ℤ)), SlashInvariantForm.quotientFunc g q₀ z =
        g (mapGL ℝ γ • z) * denom (mapGL ℝ γ) z ^ (-(k : ℤ)) := fun g ↦ by
      rw [SlashInvariantForm.quotientFunc_mk, MonoidHom.coe_rangeRestrict, map_inv, inv_inv,
        _root_.ModularForm.slash_apply_of_det_pos (k : ℤ)
          (det_pos_of_mem_slGL ⟨γ, rfl⟩) ⇑g z,
        det_mapGL, Units.val_one, abs_one, Complex.ofReal_one, _root_.one_zpow, mul_one]
    have hden : denom (mapGL ℝ γ) (z : ℂ) ^ (-(k : ℤ)) ≠ 0 :=
      zpow_ne_zero _ (denom_ne_zero (mapGL ℝ γ) z)
    rw [hslash_eq f, hslash_eq h, mul_div_mul_right _ _ hden, hsc, hq_eq]
  have hev : TauCeti.Subgroup.CuspDatum.cuspExtension D q =ᶠ[𝓝[≠] 0]
      fun p ↦ UpperHalfPlane.cuspFunction (w : ℝ) (SlashInvariantForm.quotientFunc h q₀) p /
        UpperHalfPlane.cuspFunction (w : ℝ) (SlashInvariantForm.quotientFunc f q₀) p := by
    rw [TauCeti.Subgroup.CuspDatum.cuspExtension_def, hDw, hpull_eq]
    exact TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·)
      (SlashInvariantForm.quotientFunc h q₀) (SlashInvariantForm.quotientFunc f q₀)
  have hord_of_an : ∀ {g : CuspForm 𝒢 (k : ℤ)},
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ)
        (SlashInvariantForm.quotientFunc g q₀)) 0 →
      analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
        (SlashInvariantForm.quotientFunc g q₀)) 0 ≠ ⊤ →
      _root_.meromorphicOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
        (SlashInvariantForm.quotientFunc g q₀)) 0 =
        (orderAtCuspTranslationOrbit g (⟦q₀⟧ : CuspTranslationOrbit 𝒢) : WithTop ℤ) := by
    intro g hg_an hg_top
    rw [hg_an.meromorphicOrderAt_eq, orderAtCuspTranslationOrbit_mk,
      ← cuspTranslationOrbitWidth_mk q₀, qExpansionOrderAtCusp_eq_analyticOrderAt hg_an]
    cases h_eq : analyticOrderAt (UpperHalfPlane.cuspFunction (w : ℝ)
        (SlashInvariantForm.quotientFunc g q₀)) 0 with
    | top => exact absurd h_eq hg_top
    | coe n => simp
  refine ⟨γ, hγC, ?_, ?_⟩
  · rw [← hDC, Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D hQFun_pull]
    exact (han_h.meromorphicAt.div han_f.meromorphicAt).congr hev.symm
  · rw [← hDC, Subgroup.CompactifiedQuotient.meromorphicOrderAt_ofCusp D hQFun_pull,
      _root_.meromorphicOrderAt_congr hev,
      _root_.fun_meromorphicOrderAt_div han_h.meromorphicAt han_f.meromorphicAt,
      hord_of_an han_h htop_h, hord_of_an han_f htop_f]
    rfl

end GenusPosSharpBound

namespace CuspForm

/-- **Positive-genus cusp-form dimension sharpening for `Γ₀(N)`.** When `12 ∣ k * μ(N)`,
`ε_∞(N) < k * μ(N) / 12`, and `6 * ε_∞(N) + 3 * ν₂(N) + 4 * ν₃(N) ≤ μ(N)` (`g(X₀(N)) ≥ 1`),
`dim S_k(Γ₀(N)) + ε_∞(N) ≤ k * [SL₂(ℤ) : Γ₀(N)] / 12`. -/
theorem finrank_Gamma0_add_cusps_le_of_genus_pos (N : ℕ) [NeZero N] (k : ℕ)
    (hdvd : 12 ∣ k * (Gamma0 N).index)
    (hlt : ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) < k * (Gamma0 N).index / 12)
    (hgenus : 6 * (∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))) +
        3 * Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 2} +
        4 * Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
          cardStabilizerOnOrbit q = 3} ≤
      (Gamma0 N).index) :
    Module.finrank ℂ (CuspForm ((Gamma0 N).map (mapGL ℝ)) k) +
        ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d)) ≤
      k * (Gamma0 N).index / 12 := by
  classical
  by_contra! hgt
  let 𝒢 := (Gamma0 N).map (mapGL ℝ)
  let Δ := (Gamma0 N).map sl2zToPSL2R
  let ε : ℕ := ∑ d ∈ N.divisors, Nat.totient (Nat.gcd d (N / d))
  have hle : Module.finrank ℂ (CuspForm 𝒢 k) + ε ≤ k * (Gamma0 N).index / 12 + 1 :=
    finrank_Gamma0_add_cusps_le N k (by change ε ≤ k * (Gamma0 N).index / 12 + 1; omega)
  let M : ℕ := k * (Gamma0 N).index / 12 - ε
  have hM_pos : 1 ≤ M := by change 1 ≤ k * (Gamma0 N).index / 12 - ε; omega
  have hMeps : M + ε = k * (Gamma0 N).index / 12 := by
    change k * (Gamma0 N).index / 12 - ε + ε = k * (Gamma0 N).index / 12; omega
  have hfin_eq : Module.finrank ℂ (CuspForm 𝒢 k) = M + 1 := by
    change Module.finrank ℂ (CuspForm 𝒢 k) + ε ≤ _ at hle
    change _ < Module.finrank ℂ (CuspForm 𝒢 k) + ε at hgt
    omega
  let Φ : CuspForm 𝒢 k →ₗ[ℂ] Fin (M + 1) → ℂ :=
    LinearMap.pi fun i ↦ qExpansionCoeffₗ one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      k (i.val + 1)
  let infty : CuspTranslationOrbit 𝒢 := ⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ)⟧
  have hcard_c : (Finset.univ : Finset (CuspTranslationOrbit 𝒢)).card = ε := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact ModularForm.card_cuspTranslationOrbit_Gamma0 N
  have herase : (Finset.univ.erase infty).card + 1 = ε := by
    rw [← hcard_c]; exact Finset.card_erase_add_one (Finset.mem_univ infty)
  have hdiv_eq : ((k : ℚ) * ((Gamma0 N).index : ℚ) / 12) = ((M + ε : ℕ) : ℚ) := by
    obtain ⟨q, hq⟩ := hdvd
    have hq_Q : (k : ℚ) * ((Gamma0 N).index : ℚ) = 12 * (q : ℚ) := by exact_mod_cast hq
    have hMeps_Q : (M : ℚ) + (ε : ℚ) = (q : ℚ) := by
      exact_mod_cast (by rw [hMeps, hq, Nat.mul_div_right _ (by norm_num)] : M + ε = q)
    push_cast; linarith
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    have hcoeff : ∀ n < M + 2, (qExpansion 1 ⇑g).coeff n = 0 := fun n hn ↦ by
      rcases n with _ | m
      · exact CuspFormClass.qExpansion_coeff_zero g one_pos
          (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      · simpa [Φ, qExpansionCoeffₗ_apply] using congrFun hg ⟨m, by omega⟩
    have hne_top : (qExpansion 1 ⇑g).order ≠ ⊤ :=
      mt PowerSeries.order_eq_top.mp (qExpansion_ne_zero_of_ne_zero hg0)
    have hord_g : M + 2 ≤ (qExpansion 1 ⇑g).order.toNat := by
      have h1 : ((M + 2 : ℕ) : ℕ∞) ≤ (qExpansion 1 ⇑g).order := PowerSeries.nat_le_order _ _ hcoeff
      rw [← ENat.natCast_toNat hne_top] at h1
      exact_mod_cast h1
    have hinfty_g : (M + 2 : ℤ) ≤ orderAtCuspTranslationOrbit g infty := by
      rw [orderAtCuspTranslationOrbit_infty_Gamma0 N g]; exact_mod_cast hord_g
    have hsum_g : (M + 2 : ℤ) + ((Finset.univ.erase infty).card : ℤ) ≤
        ∑ c : CuspTranslationOrbit 𝒢, orderAtCuspTranslationOrbit g c := by
      have hother_g : ∀ c ∈ Finset.univ.erase infty,
          (1 : ℤ) ≤ orderAtCuspTranslationOrbit g c := fun c _ ↦
        one_le_orderAtCuspTranslationOrbit (Gamma0 N) hg0 c
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ infty)]
      have h2 : ((Finset.univ.erase infty).card : ℤ) ≤
          ∑ c ∈ Finset.univ.erase infty, orderAtCuspTranslationOrbit g c := by
        simpa using Finset.sum_le_sum hother_g
      linarith
    have hval := TauCeti.ModularForm.valence_formula_finiteIndex (Γ := Gamma0 N) g
      (fun h0 ↦ hg0 (DFunLike.coe_injective h0))
    have hint : (0 : ℚ) ≤ ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
        weightedOrderOfVanishingOnSubgroupOrbit g o :=
      finsum_nonneg (weightedOrderOfVanishingOnSubgroupOrbit_nonneg g)
    rw [card_cosets_Gamma0 N] at hval
    have hval' : ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
          weightedOrderOfVanishingOnSubgroupOrbit g o +
        ∑ c : CuspTranslationOrbit 𝒢, (orderAtCuspTranslationOrbit g c : ℚ) =
        ((M + ε : ℕ) : ℚ) := by simpa only [← hdiv_eq, Int.cast_natCast] using hval
    have h1 : (M + 2 : ℚ) + ((Finset.univ.erase infty).card : ℚ) ≤
        ∑ c : CuspTranslationOrbit 𝒢, (orderAtCuspTranslationOrbit g c : ℚ) := by
      exact_mod_cast hsum_g
    have herase_Q : ((Finset.univ.erase infty).card : ℚ) + 1 = (ε : ℚ) := by exact_mod_cast herase
    push_cast at hval'; linarith
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp <|
    Submodule.eq_top_of_finrank_eq <| (LinearMap.finrank_range_of_inj hΦ_inj).trans <| by
      rw [hfin_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨f, hfΦ⟩ := hΦ_surj (Pi.single ⟨M, Nat.lt_succ_self M⟩ 1)
  obtain ⟨h, hhΦ⟩ := hΦ_surj (Pi.single ⟨M - 1, by omega⟩ 1)
  obtain ⟨hf_ne, hf_infty⟩ := extremal_cuspForm_order (Nat.lt_succ_self M) f hfΦ
  obtain ⟨hh_ne, hh_infty_raw⟩ := extremal_cuspForm_order (by omega : M - 1 < M + 1) h hhΦ
  have hh_infty : orderAtCuspTranslationOrbit h infty = (M : ℤ) := by
    rw [hh_infty_raw]; exact_mod_cast (by omega : M - 1 + 1 = M)
  have hf_coe_ne : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hf_ne (DFunLike.coe_injective h0)
  have hf_val := TauCeti.ModularForm.valence_formula_finiteIndex (Γ := Gamma0 N) f hf_coe_ne
  rw [card_cosets_Gamma0 N] at hf_val
  have hf_val' : ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
        weightedOrderOfVanishingOnSubgroupOrbit f o +
      ∑ c : CuspTranslationOrbit 𝒢, (orderAtCuspTranslationOrbit f c : ℚ) =
      ((M + ε : ℕ) : ℚ) := by simpa only [← hdiv_eq, Int.cast_natCast] using hf_val
  have hf_other_ge : ∀ c ∈ Finset.univ.erase infty,
      (1 : ℤ) ≤ orderAtCuspTranslationOrbit f c := fun c _ ↦
    one_le_orderAtCuspTranslationOrbit (Gamma0 N) hf_ne c
  have hf_sum_ge : ((Finset.univ.erase infty).card : ℤ) ≤
      ∑ c ∈ Finset.univ.erase infty, orderAtCuspTranslationOrbit f c := by
    simpa using Finset.sum_le_sum hf_other_ge
  have hf_int_nonneg : (0 : ℚ) ≤
      ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
        weightedOrderOfVanishingOnSubgroupOrbit f o :=
    finsum_nonneg (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have hf_cusp_split : ∑ c : CuspTranslationOrbit 𝒢, (orderAtCuspTranslationOrbit f c : ℚ) =
      ((M + 1 : ℕ) : ℚ) +
        ∑ c ∈ Finset.univ.erase infty, (orderAtCuspTranslationOrbit f c : ℚ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ infty), hf_infty]; push_cast; ring
  have herase_Q : ((Finset.univ.erase infty).card : ℚ) + 1 = (ε : ℚ) := by exact_mod_cast herase
  have hf_sum_ge_Q : ((Finset.univ.erase infty).card : ℚ) ≤
      ∑ c ∈ Finset.univ.erase infty, (orderAtCuspTranslationOrbit f c : ℚ) := by
    exact_mod_cast hf_sum_ge
  have hf_int_zero : ∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
      weightedOrderOfVanishingOnSubgroupOrbit f o = 0 := by
    rw [hf_cusp_split] at hf_val'; push_cast at hf_val'; linarith
  have hf_other_sum : ∑ c ∈ Finset.univ.erase infty, orderAtCuspTranslationOrbit f c =
      ((Finset.univ.erase infty).card : ℤ) := by
    have h1 : ∑ c ∈ Finset.univ.erase infty, (orderAtCuspTranslationOrbit f c : ℚ) =
        ((Finset.univ.erase infty).card : ℚ) := by
      rw [hf_cusp_split, hf_int_zero, zero_add] at hf_val'; push_cast at hf_val'; linarith
    exact_mod_cast h1
  have hf_other_eq_one : ∀ c ≠ infty, orderAtCuspTranslationOrbit f c = 1 := fun c hc ↦
    sum_eq_card_imp_forall_eq_one (Finset.univ.erase infty) (orderAtCuspTranslationOrbit f)
      hf_other_ge hf_other_sum c (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  have hf_ne_zero : ∀ z : ℍ, f z ≠ 0 := fun z ↦ by
    have hsupp := hasFiniteSupport_weightedOrderOfVanishingOnSubgroupOrbit (Γ := Gamma0 N) f
    have hwo : weightedOrderOfVanishingOnSubgroupOrbit f (Quotient.mk'' z) = 0 :=
      le_antisymm ((single_le_finsum (Quotient.mk'' z) hsupp
        (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)).trans_eq hf_int_zero)
        (weightedOrderOfVanishingOnSubgroupOrbit_nonneg f _)
    rw [weightedOrderOfVanishingOnSubgroupOrbit_mk] at hwo
    have hcard_ne : (Nat.card (stabilizer (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) z) : ℚ) ≠ 0 := by
      have h0 := cardStabilizerOnOrbit_ne_zero
        (Quotient.mk'' z : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ)
      rw [cardStabilizerOnOrbit_mk] at h0; exact_mod_cast h0
    have hord_z : orderOfVanishingAt ⇑f z = 0 := by
      exact_mod_cast (show (orderOfVanishingAt ⇑f z : ℚ) = 0 by field_simp at hwo; linarith)
    exact (orderOfVanishingAt_eq_zero_iff f.holo' hf_coe_ne).mp hord_z
  -- Descend `q := h / f` to a meromorphic function on `X₀(N)`.
  let q : ℍ → ℂ := fun z ↦ h z / f z
  have hq_holo : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) q := fun z ↦ by
    have hne_z : (⇑f ∘ UpperHalfPlane.ofComplex) (z : ℂ) ≠ 0 := by
      simpa only [Function.comp_apply, UpperHalfPlane.ofComplex_apply] using hf_ne_zero z
    rw [UpperHalfPlane.mdifferentiableAt_iff]
    exact ((UpperHalfPlane.mdifferentiableAt_iff.mp (h.holo' z)).div
      (UpperHalfPlane.mdifferentiableAt_iff.mp (f.holo' z)) hne_z).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by simp [q])
  have hq_inv : ∀ (g : Δ) (z : ℍ), q (g • z) = q z := by
    rintro ⟨_, γ, hγ, rfl⟩ z
    have hsmul : (⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩ : Δ) • z = γ • z := by
      rw [Subgroup.smul_def, UpperHalfPlane.sl2zToPSL2R_smul]
    have hgl_f := SlashInvariantForm.slash_action_eqn'' f (Subgroup.mem_map_of_mem _ hγ) z
    have hgl_h := SlashInvariantForm.slash_action_eqn'' h (Subgroup.mem_map_of_mem _ hγ) z
    have hden : denom (mapGL ℝ γ) (z : ℂ) ^ (k : ℤ) ≠ 0 :=
      zpow_ne_zero _ (denom_ne_zero (mapGL ℝ γ) z)
    rw [hsmul]
    have hgf : f (γ • z) = denom (mapGL ℝ γ) (z : ℂ) ^ (k : ℤ) * f z := hgl_f
    have hgh : h (γ • z) = denom (mapGL ℝ γ) (z : ℂ) ^ (k : ℤ) * h z := hgl_h
    simp only [q]; rw [hgh, hgf]; field_simp [hden]
  have hq_mero : ∀ z : ℍ, RiemannSurface.MeromorphicAt q z := fun z ↦
    RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hq_holo)
  obtain ⟨descended, ⟨hdesc_mero, hdesc_pull⟩, -⟩ :=
    Δ.existsUnique_meromorphicAt_quotientMk q hq_inv hq_mero
  let QFun : Δ.CompactifiedQuotient → ℂ := fun x ↦
    Sum.elim descended 0 (Subgroup.CompactifiedQuotient.equivSum Δ x)
  have hQFun_pull : ∀ z : ℍ, QFun (Subgroup.CompactifiedQuotient.ofQuotient
      (Quotient.mk _ z)) = q z := fun z ↦ by
    have hz : descended (Quotient.mk (orbitRel Δ ℍ) z) = q z := congrFun hdesc_pull z
    simpa only [QFun, Subgroup.CompactifiedQuotient.equivSum_ofQuotient, Sum.elim_inl] using hz
  have hQFun_cusp := quotient_cusp_meromorphicOrderAt hf_ne hh_ne (fun _ ↦ rfl) hQFun_pull
  have hQFun_mero : ∀ x : Δ.CompactifiedQuotient, RiemannSurface.MeromorphicAt QFun x := fun x ↦ by
    cases x with
    | ofQuotient p =>
      rw [Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_iff]
      refine (hdesc_mero p).congr (.of_forall fun y ↦ ?_)
      simp [QFun]
    | ofCusp C => obtain ⟨_, _, hM, -⟩ := hQFun_cusp C; exact hM
  have hcof_Δ : Δ.IsCofinite := TauCeti.isCofinite_Gamma0 N
  have hcomp_Δ : CompactSpace Δ.CompactifiedQuotient :=
    Subgroup.IsCofinite.compactSpace_compactifiedQuotient hcof_Δ
  let Q : MeromorphicFunction Δ.CompactifiedQuotient :=
    MeromorphicFunction.ofMeromorphic hQFun_mero
  have hQ_order_eq (x : Δ.CompactifiedQuotient) :
      MeromorphicFunction.order x Q = RiemannSurface.meromorphicOrderAt QFun x := by
    rw [MeromorphicFunction.order_apply]
    exact RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq hQFun_mero x)
  have hQ_interior : ∀ p : orbitRel.Quotient Δ ℍ,
      Q (Subgroup.CompactifiedQuotient.ofQuotient p) ≠ ∞ := fun p ↦ by
    induction p using Quotient.inductionOn with
    | h z =>
      rw [← MeromorphicFunction.order_nonneg_iff, hQ_order_eq]
      have hcomp := Subgroup.CompactifiedQuotient.meromorphicOrderAt_comp_ofQuotient_mk QFun z
      have hpull_eq : QFun ∘ Subgroup.CompactifiedQuotient.ofQuotient ∘
          Quotient.mk (orbitRel Δ ℍ) = q := funext hQFun_pull
      rw [hpull_eq] at hcomp
      have hnonneg_q : 0 ≤ RiemannSurface.meromorphicOrderAt q z :=
        RiemannSurface.meromorphicOrderAt_nonneg_of_continuousAt (hq_holo z).continuousAt
      rw [hcomp] at hnonneg_q
      have hpos_stab : 0 < Nat.card (stabilizer Δ z) := Nat.card_pos
      cases ho : RiemannSurface.meromorphicOrderAt QFun
          (Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' z)) with
      | top => simp
      | coe a =>
        rw [ho] at hnonneg_q
        have hmul : (0 : ℤ) ≤ (Nat.card (stabilizer Δ z) : ℤ) * a := by
          exact_mod_cast (by simpa using hnonneg_q :
            ((0 : ℤ) : WithTop ℤ) ≤ ((Nat.card (stabilizer Δ z) : ℤ) : WithTop ℤ) * a)
        exact_mod_cast (by nlinarith : 0 ≤ a)
  let C_infty : Δ.CuspOrbit := (Gamma0 N).cuspOrbitOfSL2Z 1
  have hQ_cusp_infty :
      MeromorphicFunction.order (Subgroup.CompactifiedQuotient.ofCusp C_infty) Q = (-1 : ℤ) := by
    obtain ⟨γ, hγC, -, hordC⟩ := hQFun_cusp C_infty
    rw [hQ_order_eq, hordC]
    have hq0_eq : (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
        CuspTranslationOrbit 𝒢) = infty := by
      rw [← ModularForm.cuspTranslationOrbitEquivCuspOrbit_symm_cuspOrbitOfSL2Z
        (Gamma0 N) neg_one_mem_Gamma0 γ, hγC]
      have h1 : (ModularForm.cuspTranslationOrbitEquivCuspOrbit
          (Gamma0 N) neg_one_mem_Gamma0).symm ((Gamma0 N).cuspOrbitOfSL2Z 1) = infty := by
        simpa only [infty, map_one, inv_one] using
          (ModularForm.cuspTranslationOrbitEquivCuspOrbit_symm_cuspOrbitOfSL2Z
            (Gamma0 N) neg_one_mem_Gamma0 1)
      exact h1
    rw [hq0_eq, hh_infty, hf_infty]; norm_num
  have hQ_cusp_ne : ∀ C : Δ.CuspOrbit,
      C ≠ C_infty → Q (Subgroup.CompactifiedQuotient.ofCusp C) ≠ ∞ := fun C hC ↦ by
    rw [← MeromorphicFunction.order_nonneg_iff, hQ_order_eq]
    obtain ⟨γ, hγC, -, hordC⟩ := hQFun_cusp C
    rw [hordC]
    have hq0_ne : (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ :
        CuspTranslationOrbit 𝒢) ≠ infty := fun heq ↦ by
      apply hC; rw [← hγC, ← inv_inv γ]
      have heq' := congrArg (ModularForm.cuspTranslationOrbitEquivCuspOrbit
        (Gamma0 N) neg_one_mem_Gamma0) heq
      have hL' : ModularForm.cuspTranslationOrbitEquivCuspOrbit (Gamma0 N) neg_one_mem_Gamma0
          (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ : CuspTranslationOrbit 𝒢) =
          (Gamma0 N).cuspOrbitOfSL2Z γ⁻¹⁻¹ :=
        ModularForm.cuspTranslationOrbitEquivCuspOrbit_mk (Gamma0 N) neg_one_mem_Gamma0 γ⁻¹
      have hR' : ModularForm.cuspTranslationOrbitEquivCuspOrbit (Gamma0 N) neg_one_mem_Gamma0
          infty = (Gamma0 N).cuspOrbitOfSL2Z (1 : SL(2, ℤ))⁻¹ := by
        simpa only [infty, map_one] using
          ModularForm.cuspTranslationOrbitEquivCuspOrbit_mk (Gamma0 N) neg_one_mem_Gamma0 1
      rw [hL', hR', inv_one] at heq'
      exact heq'
    have hf1 := hf_other_eq_one _ hq0_ne
    have hh1 := one_le_orderAtCuspTranslationOrbit (Gamma0 N) hh_ne
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ : CuspTranslationOrbit 𝒢)
    rw [hf1]
    exact_mod_cast (by omega : (0 : ℤ) ≤ orderAtCuspTranslationOrbit h
      (⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ⁻¹)⟧ : CuspTranslationOrbit 𝒢) - 1)
  have hQ_infty_eq : Q (Subgroup.CompactifiedQuotient.ofCusp C_infty) = ∞ :=
    MeromorphicFunction.order_neg_iff.mp
      (by rw [hQ_cusp_infty]; exact WithTop.coe_lt_coe.mpr (by omega))
  have hQ_ne_const : ∃ x x' : Δ.CompactifiedQuotient, Q x ≠ Q x' :=
    ⟨Subgroup.CompactifiedQuotient.ofCusp C_infty,
      Subgroup.CompactifiedQuotient.ofQuotient (Quotient.mk'' UpperHalfPlane.I),
      by rw [hQ_infty_eq]; exact (hQ_interior _).symm⟩
  let Φ_Q : FiniteHolomorphicMap Δ.CompactifiedQuotient (OnePoint ℂ) :=
    FiniteHolomorphicMap.ofMDifferentiable Q.mdifferentiable hQ_ne_const
  have hfiber : Φ_Q ⁻¹' {(∞ : OnePoint ℂ)} = {Subgroup.CompactifiedQuotient.ofCusp C_infty} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Φ_Q,
      FiniteHolomorphicMap.coe_ofMDifferentiable]
    constructor
    · intro hx
      cases x with
      | ofQuotient p => exact absurd hx (hQ_interior p)
      | ofCusp C => by_contra hne; exact hQ_cusp_ne C (fun h ↦ hne (congrArg _ h)) hx
    · rintro rfl; exact hQ_infty_eq
  have hmult_infty :
      localMultiplicity Φ_Q (Subgroup.CompactifiedQuotient.ofCusp C_infty) = 1 := by
    have hcomap : MeromorphicFunction.comap Φ_Q Φ_Q.holomorphic Φ_Q.nonconstant
        MeromorphicFunction.coordinate = Q := by
      ext x; simp [Φ_Q]
    have hord_comap := MeromorphicFunction.meromorphicOrderAt_finitePart_comap
      Φ_Q Φ_Q.holomorphic Φ_Q.nonconstant MeromorphicFunction.coordinate
      (Subgroup.CompactifiedQuotient.ofCusp C_infty)
    rw [hcomap] at hord_comap
    have hL : RiemannSurface.meromorphicOrderAt Q.finitePart
        (Subgroup.CompactifiedQuotient.ofCusp C_infty) = (-1 : ℤ) := by
      rw [← MeromorphicFunction.order_apply]; exact hQ_cusp_infty
    have hR : RiemannSurface.meromorphicOrderAt MeromorphicFunction.coordinate.finitePart
        (Φ_Q (Subgroup.CompactifiedQuotient.ofCusp C_infty)) = (-1 : ℤ) := by
      rw [FiniteHolomorphicMap.coe_ofMDifferentiable, hQ_infty_eq,
        ← MeromorphicFunction.order_apply, MeromorphicFunction.order_coordinate_infty]
      rfl
    rw [hL, hR] at hord_comap
    have hZ : (-1 : ℤ) = (-1 : ℤ) *
        (localMultiplicity Φ_Q (Subgroup.CompactifiedQuotient.ofCusp C_infty) : ℤ) := by
      exact_mod_cast hord_comap
    omega
  have hdeg_one : degree Φ_Q = 1 := by
    have hfinset : (Φ_Q.finite_fiber (∞ : OnePoint ℂ)).toFinset =
        {Subgroup.CompactifiedQuotient.ofCusp C_infty} := by
      ext x
      simp only [Set.Finite.mem_toFinset, hfiber, Set.mem_singleton_iff, Finset.mem_singleton]
    rw [degree_eq_fiber_sum Φ_Q (∞ : OnePoint ℂ), hfinset, Finset.sum_singleton, hmult_infty]
  exact ModularForm.not_exists_degree_one_Gamma0 N hgenus ⟨Φ_Q, hdeg_one⟩

end CuspForm

section LinearIndependenceAndBasis

namespace CuspForm

/-- A family of cusp forms `v : Fin m → CuspForm 𝒢 k` is `ℂ`-linearly independent whenever some
`m × m` matrix of their `q`-expansion coefficients at width `h` has nonzero determinant. -/
theorem linearIndependent_of_qExpansion_det_ne_zero {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    [𝒢.HasDetOne] {h : ℝ} (hh : 0 < h) (h𝒢 : h ∈ 𝒢.strictPeriods) {k : ℤ} {m : ℕ}
    (v : Fin m → CuspForm 𝒢 k) (idx : Fin m → ℕ)
    (hdet : (Matrix.of fun i j ↦ (qExpansion h ⇑(v j)).coeff (idx i)).det ≠ 0) :
    LinearIndependent ℂ v := by
  let T : CuspForm 𝒢 k →ₗ[ℂ] (Fin m → ℂ) :=
    LinearMap.pi fun i ↦ qExpansionCoeffₗ hh h𝒢 k (idx i)
  have hcol : T ∘ v = (Matrix.of fun i j ↦ (qExpansion h ⇑(v j)).coeff (idx i)).col := by
    ext j i; simp [T, Matrix.col, qExpansionCoeffₗ_apply]
  exact ((by rw [hcol]; exact Matrix.linearIndependent_cols_of_det_ne_zero hdet :
    LinearIndependent ℂ (T ∘ v))).of_comp T

theorem linearIndependent_of_qExpansion_matrix_det_ne_zero {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    [𝒢.HasDetOne] (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods) {k : ℤ} {m : ℕ}
    (v : Fin m → CuspForm 𝒢 k) (idx : Fin m → ℕ)
    (hdet : (Matrix.of fun i j ↦ (qExpansion 1 ⇑(v j)).coeff (idx i)).det ≠ 0) :
    LinearIndependent ℂ v :=
  linearIndependent_of_qExpansion_det_ne_zero one_pos h𝒢 v idx hdet

theorem finrank_eq_of_linearIndependent_of_le {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne]
    {k : ℤ} [Module.Finite ℂ (CuspForm 𝒢 k)] {m : ℕ} {v : Fin m → CuspForm 𝒢 k}
    (hv : LinearIndependent ℂ v) (hle : Module.finrank ℂ (CuspForm 𝒢 k) ≤ m) :
    Module.finrank ℂ (CuspForm 𝒢 k) = m :=
  le_antisymm hle (by simpa using hv.fintype_card_le_finrank)

theorem span_eq_top_of_linearIndependent_of_finrank_le {𝒢 : Subgroup (GL (Fin 2) ℝ)}
    [𝒢.HasDetOne] {k : ℤ} [Module.Finite ℂ (CuspForm 𝒢 k)] {m : ℕ} {v : Fin m → CuspForm 𝒢 k}
    (hv : LinearIndependent ℂ v) (hle : Module.finrank ℂ (CuspForm 𝒢 k) ≤ m) :
    Submodule.span ℂ (Set.range v) = ⊤ :=
  hv.span_eq_top_of_card_eq_finrank'
    (by simpa using (finrank_eq_of_linearIndependent_of_le hv hle).symm)

/-- A linearly independent `m`-tuple in `CuspForm 𝒢 k` is a basis whenever
`finrank ℂ (CuspForm 𝒢 k) ≤ m`. -/
def basisOfLinearIndependentOfFinrankLe {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne]
    {k : ℤ} [Module.Finite ℂ (CuspForm 𝒢 k)] {m : ℕ} (v : Fin m → CuspForm 𝒢 k)
    (hv : LinearIndependent ℂ v) (hle : Module.finrank ℂ (CuspForm 𝒢 k) ≤ m) :
    Module.Basis (Fin m) ℂ (CuspForm 𝒢 k) :=
  basisOfLinearIndependentOfCardEqFinrank' v hv
    (by simpa using (finrank_eq_of_linearIndependent_of_le hv hle).symm)

@[simp]
theorem coe_basisOfLinearIndependentOfFinrankLe {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.HasDetOne]
    {k : ℤ} [Module.Finite ℂ (CuspForm 𝒢 k)] {m : ℕ} (v : Fin m → CuspForm 𝒢 k)
    (hv : LinearIndependent ℂ v) (hle : Module.finrank ℂ (CuspForm 𝒢 k) ≤ m) :
    ⇑(basisOfLinearIndependentOfFinrankLe v hv hle) = v :=
  coe_basisOfLinearIndependentOfCardEqFinrank' v hv _

end CuspForm

end LinearIndependenceAndBasis

section ConcreteChecks

namespace CuspForm

/-- Genus-`0` non-vacuity check: `dim S_6(Γ₀(3)) ≤ 1`. -/
theorem finrank_Gamma0_three_six_le :
    Module.finrank ℂ (CuspForm ((Gamma0 3).map (mapGL ℝ)) 6) ≤ 1 := by
  have h := finrank_Gamma0_le 3 6
  have hidx : (Gamma0 3).index = 4 := Gamma0_prime_index 3 (by decide)
  have hcusp : ∑ d ∈ (3 : ℕ).divisors, Nat.totient (Nat.gcd d (3 / d)) = 2 := by decide
  rw [hidx, hcusp] at h; omega

/-- Genus-`1` non-vacuity check: `dim S_6(Γ₀(14)) ≤ 8`. -/
theorem finrank_Gamma0_fourteen_six_le :
    Module.finrank ℂ (CuspForm ((Gamma0 14).map (mapGL ℝ)) 6) ≤ 8 := by
  have hidx : (Gamma0 14).index = 24 := by
    have hcop : Nat.Coprime 2 7 := by decide
    rw [show (14 : ℕ) = 2 * 7 by norm_num, Gamma0_index_mul_of_coprime hcop,
      Gamma0_prime_index 2 (by decide), Gamma0_prime_index 7 (by decide)]
  have hcusp : ∑ d ∈ (14 : ℕ).divisors, Nat.totient (Nat.gcd d (14 / d)) = 4 := by decide
  have hν₂ : Nat.card {q : orbitRel.Quotient ((Gamma0 14).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = 0 := by
    rw [card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]; decide
  have hν₃ : Nat.card {q : orbitRel.Quotient ((Gamma0 14).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 0 := by
    rw [card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]; decide
  have h := finrank_Gamma0_add_cusps_le_of_genus_pos 14 6
    (by rw [hidx]; decide) (by rw [hidx, hcusp]; norm_num)
    (by rw [hidx, hcusp, hν₂, hν₃])
  rw [hidx, hcusp] at h
  change Module.finrank ℂ (CuspForm ((Gamma0 14).map (mapGL ℝ)) 6) + 4 ≤ 6 * 24 / 12 at h
  omega

end CuspForm

end ConcreteChecks
