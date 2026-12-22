module

public import PaperLib.AlgebraicGeometry.ModularCurve.AnalyticGenus
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width

import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Fiber
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.Fuchsian.Ramification
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Cusp Translation Widths of `Γ₁(N)`, Level-3 `X₁(3)` Geometry, and Degree-1 Biholomorphisms

This module develops cusp translation widths for the congruence subgroups $\Gamma_1(N)$ across all
levels, the complete arithmetic and complex-analytic geometry of the genus-$0$ modular curve
$X_1(3) := ((\Gamma_1(3)).\mathrm{map}\;\mathrm{sl2zToPSL2R}).\mathrm{CompactifiedQuotient}$,
and a Riemann–Hurwitz degree-$1$ biholomorphism criterion specializing to
$\widehat{\mathbb{C}} \simeq X_1(3)$.

## Main declarations

* `TauCeti.conj_T_zpow_mem_Gamma1_iff_width_dvd`,
  `TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma1`: exact translation-membership criteria and
  cusp translation orbit widths $N / \gcd(N, \lvert c \rvert)$ for $\Gamma_1(N)$.
* `CongruenceSubgroup.Gamma1_three_withCenter`, `CongruenceSubgroup.Gamma1_three_map_sl2zToPSL2R`,
  `CongruenceSubgroup.Gamma1_three_index`, `CongruenceSubgroup.Gamma1_three_withCenter_index`,
  `CongruenceSubgroup.orderTwoEllipticCount_Gamma1_three`,
  `CongruenceSubgroup.orderThreeEllipticCount_Gamma1_three`,
  `CongruenceSubgroup.cuspCount_Gamma1_three`, `CongruenceSubgroup.modularCurveGenus_Gamma1_three`,
  `CongruenceSubgroup.eulerChar_compactifiedQuotient_Gamma1_three`: exact level-3 invariants of
  $\Gamma_1(3)$ and $X_1(3)$.
* `CongruenceSubgroup.cuspInftyGamma1Three`, `CongruenceSubgroup.cuspZeroGamma1Three`,
  `CongruenceSubgroup.cuspInftyGamma1Three_ne_cuspZeroGamma1Three`,
  `CongruenceSubgroup.range_ofCusp_Gamma1_three`,
  `CongruenceSubgroup.localMultiplicity_compactifiedQuotientMap_cuspInftyGamma1Three`,
  `CongruenceSubgroup.localMultiplicity_compactifiedQuotientMap_cuspZeroGamma1Three`: the two
  cusps of $X_1(3)$ (widths $1$ and $3$) and their exhaustion of `range ofCusp`.
* `CongruenceSubgroup.ellipticPointThreeZ`, `CongruenceSubgroup.ellipticPointThreeMatrix`,
  `CongruenceSubgroup.ellipticPointThreeZ_eq_smul_ρ`,
  `CongruenceSubgroup.ellipticPointThreeGamma1Three`,
  `CongruenceSubgroup.card_stabilizer_Gamma1_three_ellipticPointThreeZ`,
  `CongruenceSubgroup.localMultiplicity_ofQuotient_comp_quotientMk_ellipticPointThreeZ`,
  `CongruenceSubgroup.elliptic_eq_ellipticPointThreeGamma1Three_of_one_lt_card_stabilizer`:
  the unique order-$3$ elliptic point of $X_1(3)$.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.localMultiplicity_eq_one_of_eulerChar_pair`,
  `CongruenceSubgroup.degree_eq_one_of_onePoint_to_Gamma1_three`,
  `CongruenceSubgroup.onePointBiholomorphGamma1Three`: Riemann–Hurwitz degree-$1$ criterion and
  specialization yielding $\widehat{\mathbb{C}} \simeq X_1(3)$.

## References

* Eduard Looijenga, Yunpeng Zi, *Monodromy and period map of the Winger Pencil*,
  arXiv:2109.01810 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open CongruenceSubgroup Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint Set
  Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups

/-! ### General `Γ₁(N)` cusp translation widths -/

namespace TauCeti

/-- The exponents of the translations in $\Gamma_1(N)$ fixing $\gamma \infty$ are precisely the
multiples of $N / \gcd(N, \lvert \gamma_{1, 0} \rvert)$. -/
theorem conj_T_zpow_mem_Gamma1_iff_width_dvd (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (j : ℤ) :
    γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma1 N ↔
      ((N / Nat.gcd N (γ 1 0).natAbs : ℕ) : ℤ) ∣ j := by
  rw [conj_T_zpow_mem_Gamma1_iff]
  have hiff : ((N : ℤ) ∣ j * γ 0 0 * γ 1 0 ∧ (N : ℤ) ∣ j * γ 1 0 ^ 2) ↔
      (N : ℤ) ∣ j * γ 1 0 := by
    constructor
    · rintro ⟨ha, hc⟩
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 :=
        Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
      have hid : j * γ 1 0 = (j * γ 0 0 * γ 1 0) * γ 1 1 - (j * γ 1 0 ^ 2) * γ 0 1 := by
        calc j * γ 1 0 = j * γ 1 0 * 1 := (mul_one _).symm
          _ = j * γ 1 0 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by rw [hdet]
          _ = (j * γ 0 0 * γ 1 0) * γ 1 1 - (j * γ 1 0 ^ 2) * γ 0 1 := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hc _)
    · intro h
      refine ⟨?_, ?_⟩
      · rw [show j * γ 0 0 * γ 1 0 = (j * γ 1 0) * γ 0 0 by ring]
        exact dvd_mul_of_dvd_left h _
      · rw [show j * γ 1 0 ^ 2 = (j * γ 1 0) * γ 1 0 by ring]
        exact dvd_mul_of_dvd_left h _
  rw [hiff, Int.natCast_dvd, Int.natAbs_mul, Int.natCast_dvd]
  have hg : 0 < Nat.gcd N (γ 1 0).natAbs := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) hg]
  simpa only [gcd_eq_nat_gcd, mul_comm j.natAbs] using
    (dvd_gcd_mul_iff_dvd_mul (k := N) (m := (γ 1 0).natAbs) (n := j.natAbs)).symm

namespace ModularForm

/-- The width of a $\Gamma_1(N)$ cusp translation orbit at the coset of $\gamma$ equals
$N / \gcd(N, \lvert \gamma_{1, 0} \rvert)$. -/
@[simp↓ high]
theorem cuspTranslationOrbitWidth_Gamma1 (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma1 N).map (mapGL ℝ))) =
      N / Nat.gcd N (γ 1 0).natAbs := by
  rw [cuspTranslationOrbitWidth_mk]
  have hc : (γ⁻¹ 1 0).natAbs = (γ 1 0).natAbs := by simp
  have hperiod (m : ℕ) :
      minimalPeriod (TSL • ·)
        (QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
          𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) ∣ m ↔
        N / Nat.gcd N (γ 1 0).natAbs ∣ m := by
    rw [minimalPeriod_TSL_dvd_iff]
    have hconj :
        (((((mapGL ℝ).rangeRestrict γ)⁻¹ * TSL ^ m *
            (mapGL ℝ).rangeRestrict γ) : 𝒮ℒ) : GL (Fin 2) ℝ) =
          mapGL ℝ (γ⁻¹ * ModularGroup.T ^ (m : ℤ) * γ) := by
      have hT : ((TSL ^ m : 𝒮ℒ) : GL (Fin 2) ℝ) =
          mapGL ℝ (ModularGroup.T ^ (m : ℤ)) := by
        rw [← zpow_natCast, coe_TSL_zpow, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
      simp only [InvMemClass.coe_inv, Subgroup.coe_mul, MonoidHom.coe_rangeRestrict,
        map_inv, hT, map_mul]
    rw [hconj, Subgroup.mem_map_iff_mem mapGL_injective]
    simpa only [inv_inv, hc, Int.natCast_dvd_natCast] using
      conj_T_zpow_mem_Gamma1_iff_width_dvd N γ⁻¹ (m : ℤ)
  exact Nat.dvd_antisymm ((hperiod _).mpr dvd_rfl) ((hperiod _).mp dvd_rfl)

/-- The cusp translation orbit width of $\Gamma_1(N)$ at the identity coset (representing $\infty$)
is $1$. -/
theorem cuspTranslationOrbitWidth_Gamma1_one (N : ℕ) [NeZero N] :
    cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict (1 : SL(2, ℤ))) :
        𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma1 N).map (mapGL ℝ))) = 1 := by
  rw [cuspTranslationOrbitWidth_Gamma1]
  simp [Nat.div_self (NeZero.pos N)]

/-- The cusp translation orbit width of $\Gamma_1(N)$ at the coset of $S$ (representing $0$)
is $N$. -/
theorem cuspTranslationOrbitWidth_Gamma1_S (N : ℕ) [NeZero N] :
    cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict ModularGroup.S) :
        𝒮ℒ ⧸ ((Gamma1 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit ((Gamma1 N).map (mapGL ℝ))) = N := by
  rw [cuspTranslationOrbitWidth_Gamma1]
  simp

end ModularForm

end TauCeti

/-! ### Level-3 `Γ₁(3)` and `X₁(3)` geometry -/

namespace CongruenceSubgroup

/-- At level $3$, adjoining the center $\{ \pm I \}$ to $\Gamma_1(3)$ yields $\Gamma_0(3)$. -/
@[simp]
theorem Gamma1_three_withCenter : (Gamma1 3).withCenter = Gamma0 3 := by
  apply le_antisymm
  · exact withCenter_le_Gamma0 (Gamma1_le_Gamma0 3)
  · intro γ hγ
    rw [Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg]
    have hmul : ((γ 1 1 : ℤ) : ZMod 3) * ((γ 0 0 : ℤ) : ZMod 3) = 1 := by
      rw [mul_comm]
      exact intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ
    have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod 3) := IsUnit.of_mul_eq_one _ hmul
    have hcases : ((γ 1 1 : ℤ) : ZMod 3) = 1 ∨ ((γ 1 1 : ℤ) : ZMod 3) = -1 := by
      generalize ((γ 1 1 : ℤ) : ZMod 3) = d at hunit ⊢
      revert d hunit; decide
    rcases hcases with hd | hd
    · exact ⟨γ, mem_Gamma1_iff.mpr ⟨hγ, hd⟩, Or.inl rfl⟩
    · refine ⟨-γ, mem_Gamma1_iff.mpr ⟨?_, ?_⟩, Or.inr (neg_neg γ).symm⟩
      · simpa only [neg_one_mul] using (Gamma0 3).mul_mem (neg_one_mem_Gamma0 (N := 3)) hγ
      · simp [hd]

/-- At level $3$, $\Gamma_1(3)$ and $\Gamma_0(3)$ have the exact same effective image in
$\mathrm{PSL}_2(\mathbb{R})$. -/
@[simp]
theorem Gamma1_three_map_sl2zToPSL2R :
    (Gamma1 3).map sl2zToPSL2R = (Gamma0 3).map sl2zToPSL2R := by
  apply le_antisymm
  · exact Subgroup.map_mono (Gamma1_le_Gamma0 3)
  · rintro _ ⟨γ, hγ, rfl⟩
    have hmem : γ ∈ (Gamma1 3).withCenter := Gamma1_three_withCenter.symm ▸ hγ
    obtain ⟨γ', hγ', hγ_eq⟩ := Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg.mp hmem
    rcases hγ_eq with h1 | h1
    · exact ⟨γ', hγ', by rw [h1]⟩
    · exact ⟨γ', hγ', by rw [h1, sl2zToPSL2R_neg]⟩

/-- Evaluation $[\mathrm{SL}_2(\mathbb{Z}) : \Gamma_1(3)] = 8$. -/
@[simp]
theorem Gamma1_three_index : (Gamma1 3).index = 8 := by
  rw [Gamma1_index_congruence_index, Nat.totient_prime Nat.prime_three, Nat.dedekindPsi_three]

/-- Evaluation $[\mathrm{SL}_2(\mathbb{Z}) : \pm \Gamma_1(3)] = 4$. -/
theorem Gamma1_three_withCenter_index : (Gamma1 3).withCenter.index = 4 := by
  rw [Gamma1_three_withCenter, ← Nat.dedekindPsi_def, Nat.dedekindPsi_three]

private theorem card_stabilizer_orbit_congr {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)} (h : Γ₁ = Γ₂) (m : ℕ) :
    Nat.card {q : orbitRel.Quotient Γ₁ ℍ // cardStabilizerOnOrbit q = m} =
      Nat.card {q : orbitRel.Quotient Γ₂ ℍ // cardStabilizerOnOrbit q = m} := by
  subst h; rfl

/-- Evaluation $\varepsilon_2(\Gamma_1(3)) = 0$. -/
@[simp]
theorem orderTwoEllipticCount_Gamma1_three : (Gamma1 3).orderTwoEllipticCount = 0 := by
  have h0 : (Gamma0 3).orderTwoEllipticCount = 0 := by
    rw [orderTwoEllipticCount_Gamma0]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ by revert x hx; decide⟩)
  rw [Subgroup.orderTwoEllipticCount_def,
    card_stabilizer_orbit_congr Gamma1_three_map_sl2zToPSL2R 2,
    ← Subgroup.orderTwoEllipticCount_def]
  exact h0

/-- Evaluation $\varepsilon_3(\Gamma_1(3)) = 1$. -/
@[simp]
theorem orderThreeEllipticCount_Gamma1_three : (Gamma1 3).orderThreeEllipticCount = 1 := by
  have h0 : (Gamma0 3).orderThreeEllipticCount = 1 := by
    rw [orderThreeEllipticCount_Gamma0, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  rw [Subgroup.orderThreeEllipticCount_def,
    card_stabilizer_orbit_congr Gamma1_three_map_sl2zToPSL2R 3,
    ← Subgroup.orderThreeEllipticCount_def]
  exact h0

/-- Evaluation $\varepsilon_\infty(\Gamma_1(3)) = 2$. -/
@[simp]
theorem cuspCount_Gamma1_three : (Gamma1 3).cuspCount = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa only [Subgroup.cuspCount_def] using card_cuspOrbit_Gamma1_of_prime (p := 3) (by decide)

/-- Evaluation $g(X_1(3)) = 0$. -/
@[simp]
theorem modularCurveGenus_Gamma1_three : (Gamma1 3).modularCurveGenus = 0 := by
  rw [← gamma1Genus_def, gamma1Genus_three]

/-- The Euler characteristic of $X_1(3)$ is $2$. -/
@[simp]
theorem eulerChar_compactifiedQuotient_Gamma1_three :
    eulerChar ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient = 2 := by
  rw [Subgroup.eulerChar_compactifiedQuotient_eq_two_sub_bettiOne,
    Subgroup.modularCurveBettiOne_eq_two_mul_modularCurveGenus,
    modularCurveGenus_Gamma1_three]
  norm_num

/-- The cusp $\infty = 1 \cdot \infty$ on $X_1(3)$. -/
def cuspInftyGamma1Three : ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient :=
  ofCusp ((Gamma1 3).cuspOrbitOfSL2Z 1)

/-- Unfolded definition of `CongruenceSubgroup.cuspInftyGamma1Three`. -/
theorem cuspInftyGamma1Three_def :
    cuspInftyGamma1Three = ofCusp ((Gamma1 3).cuspOrbitOfSL2Z 1) := by
  rfl

/-- The cusp $0 = S \cdot \infty$ on $X_1(3)$. -/
def cuspZeroGamma1Three : ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient :=
  ofCusp ((Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S)

/-- Unfolded definition of `CongruenceSubgroup.cuspZeroGamma1Three`. -/
theorem cuspZeroGamma1Three_def :
    cuspZeroGamma1Three = ofCusp ((Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S) := by
  rfl

/-- The two cusps $\infty$ and $0$ of $X_1(3)$ are distinct. -/
theorem cuspInftyGamma1Three_ne_cuspZeroGamma1Three :
    cuspInftyGamma1Three ≠ cuspZeroGamma1Three := by
  rw [cuspInftyGamma1Three_def, cuspZeroGamma1Three_def]
  intro h
  have hC : (Gamma1 3).cuspOrbitOfSL2Z 1 = (Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S :=
    ofCusp.inj h
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff] at hC
  rcases hC with ⟨j, ⟨hc, -⟩ | ⟨hc, -⟩⟩ <;>
    simp only [ModularGroup.coe_S, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Int.cast_one] at hc
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

/-- Every cusp orbit of $\Gamma_1(3)$ is represented by $1$ (giving $\infty$) or $S$
(giving $0$). -/
theorem cuspOrbit_Gamma1_three_eq_one_or_S (C : ((Gamma1 3).map sl2zToPSL2R).CuspOrbit) :
    C = (Gamma1 3).cuspOrbitOfSL2Z 1 ∨ C = (Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S := by
  obtain ⟨γ, rfl⟩ := (Gamma1 3).cuspOrbitOfSL2Z_surjective C
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 3) γ
  have hc_cases : ((γ 1 0 : ℤ) : ZMod 3) = 0 ∨ ((γ 1 0 : ℤ) : ZMod 3) = 1 ∨
      ((γ 1 0 : ℤ) : ZMod 3) = -1 := by
    generalize ((γ 1 0 : ℤ) : ZMod 3) = c
    revert c; decide
  rcases hc_cases with hc | hc | hc
  · left
    symm
    rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
    have hd_cases : ((γ 1 1 : ℤ) : ZMod 3) = 1 ∨ ((γ 1 1 : ℤ) : ZMod 3) = -1 := by
      rw [hc, mul_zero, sub_zero] at hdet
      have hmul : ((γ 1 1 : ℤ) : ZMod 3) * ((γ 0 0 : ℤ) : ZMod 3) = 1 := by
        rw [mul_comm]; exact hdet
      have hu : IsUnit ((γ 1 1 : ℤ) : ZMod 3) := IsUnit.of_mul_eq_one _ hmul
      generalize ((γ 1 1 : ℤ) : ZMod 3) = d at hu ⊢
      revert d hu; decide
    rcases hd_cases with hd | hd
    · refine ⟨0, Or.inl ⟨by simp [hc], by simp [hd]⟩⟩
    · refine ⟨0, Or.inr ⟨by simp [hc], by simp [hd]⟩⟩
  · right
    symm
    rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
    refine ⟨γ 1 1, Or.inl ⟨by simp [hc, ModularGroup.coe_S], ?_⟩⟩
    simp [ModularGroup.coe_S]
  · right
    symm
    rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
    refine ⟨-γ 1 1, Or.inr ⟨by simp [hc, ModularGroup.coe_S], ?_⟩⟩
    simp [ModularGroup.coe_S]

/-- The cusps of $X_1(3)$ are precisely `cuspInftyGamma1Three` and `cuspZeroGamma1Three`. -/
@[simp]
theorem range_ofCusp_Gamma1_three :
    Set.range (ofCusp : ((Gamma1 3).map sl2zToPSL2R).CuspOrbit →
      ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient) =
      {cuspInftyGamma1Three, cuspZeroGamma1Three} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C, rfl⟩
    rcases cuspOrbit_Gamma1_three_eq_one_or_S C with rfl | rfl
    · exact Or.inl cuspInftyGamma1Three_def.symm
    · exact Or.inr cuspZeroGamma1Three_def.symm
  · rintro (rfl | rfl)
    · exact ⟨(Gamma1 3).cuspOrbitOfSL2Z 1, cuspInftyGamma1Three_def.symm⟩
    · exact ⟨(Gamma1 3).cuspOrbitOfSL2Z ModularGroup.S, cuspZeroGamma1Three_def.symm⟩

/-- At the cusp $\infty$ of $X_1(3)$, the covering $X_1(3) \to X(1)$ is unramified
(`localMultiplicity = 1`, matching cusp width $1$). -/
@[simp]
theorem localMultiplicity_compactifiedQuotientMap_cuspInftyGamma1Three :
    localMultiplicity
      (compactifiedQuotientMap (Gamma1 3).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      cuspInftyGamma1Three = 1 := by
  let c : ((Gamma1 3).map sl2zToPSL2R).cuspPoints :=
    ⟨OnePoint.infty, mem_cuspPoints.mpr (by
      simpa using (Gamma1 3).isCuspPoint_map_sl2zToPSL2R_smul_infty 1)⟩
  have hC : ((Gamma1 3).map sl2zToPSL2R).cuspOrbitMk c = (Gamma1 3).cuspOrbitOfSL2Z 1 := by
    apply Subtype.ext
    rw [Subgroup.cuspOrbitOfSL2Z_val, Subgroup.cuspOrbitMk_val]
    simp [c]
  rw [cuspInftyGamma1Three_def, ← hC, localMultiplicity_compactifiedQuotientMap_ofCusp_cuspOrbitMk]
  refine Subgroup.relIndex_eq_one.mpr ?_
  intro g hg
  obtain ⟨a, ha⟩ := g.property
  induction a using QuotientGroup.induction_on with
  | H a =>
    have ha' : sl2zToPSL2R a = g.val := by
      simpa only [psl2zToPSL2R_mk] using ha
    have hfix : (sl2zToPSL2R a) • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
      rw [ha']
      exact mem_stabilizer_iff.mp hg
    have hc : a 1 0 = 0 := (sl2zToPSL2R_smul_infty_eq_infty_iff a).mp hfix
    change (g : PSL(2, ℝ)) ∈ (Gamma1 3).map sl2zToPSL2R
    rw [← ha']
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with ha0 | ha0
    · exact ⟨a, ha0 ▸ T_zpow_mem_Gamma1 3 _, rfl⟩
    · refine ⟨ModularGroup.T ^ (-a 0 1), T_zpow_mem_Gamma1 3 _, ?_⟩
      conv_rhs => rw [ha0]
      rw [sl2zToPSL2R_neg]

/-- At the cusp $0 = S \cdot \infty$ of $X_1(3)$, the covering $X_1(3) \to X(1)$ has ramification
index `localMultiplicity = 3` (matching cusp width $3$). -/
@[simp]
theorem localMultiplicity_compactifiedQuotientMap_cuspZeroGamma1Three :
    localMultiplicity
      (compactifiedQuotientMap (Gamma1 3).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      cuspZeroGamma1Three = 3 := by
  classical
  let hle := (Gamma1 3).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hsum := sum_localMultiplicity_compactifiedQuotientMap_fiber_ofCusp hle
    TauCeti.ModularGroup.cuspOrbitInfty
  have hidx : (((Gamma1 3).map sl2zToPSL2R).subgroupOf psl2zToPSL2R.range).index = 4 := by
    rw [← Subgroup.relIndex, Subgroup.relIndex_map_sl2zToPSL2R, Gamma1_three_withCenter_index]
  let S₀ : Set ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient :=
    {y | compactifiedQuotientMap hle y = ofCusp TauCeti.ModularGroup.cuspOrbitInfty}
  have hS₀ : S₀ = {cuspInftyGamma1Three, cuspZeroGamma1Three} := by
    ext y
    simp only [S₀, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases y with
    | ofQuotient p =>
      simp only [compactifiedQuotientMap_ofQuotient]
      constructor
      · intro h; cases h
      · intro h
        exfalso
        rcases h with h | h
        · rw [cuspInftyGamma1Three_def] at h; cases h
        · rw [cuspZeroGamma1Three_def] at h; cases h
    | ofCusp C =>
      simp only [compactifiedQuotientMap_ofCusp]
      constructor
      · intro _
        rcases cuspOrbit_Gamma1_three_eq_one_or_S C with rfl | rfl
        · exact Or.inl cuspInftyGamma1Three_def.symm
        · exact Or.inr cuspZeroGamma1Three_def.symm
      · intro _
        rw [Subsingleton.elim (cuspOrbitMap hle C) TauCeti.ModularGroup.cuspOrbitInfty]
  have hfin : S₀.Finite := finite_fiber_compactifiedQuotientMap hle _
  have hfinset : hfin.toFinset = {cuspInftyGamma1Three, cuspZeroGamma1Three} := by
    ext y; simp [hS₀]
  have hfinsum : (∑ᶠ y ∈ S₀, localMultiplicity (compactifiedQuotientMap hle) y) =
      localMultiplicity (compactifiedQuotientMap hle) cuspInftyGamma1Three +
        localMultiplicity (compactifiedQuotientMap hle) cuspZeroGamma1Three := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hfinset,
      Finset.sum_pair cuspInftyGamma1Three_ne_cuspZeroGamma1Three]
  have hcast : (∑ᶠ (y : {y // compactifiedQuotientMap hle y =
        ofCusp TauCeti.ModularGroup.cuspOrbitInfty}),
      localMultiplicity (compactifiedQuotientMap hle) y.val) =
      ∑ᶠ y ∈ S₀, localMultiplicity (compactifiedQuotientMap hle) y := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    have : Finite {y // y ∈ S₀} := hfin.to_subtype
    have hft := Fintype.ofFinite {y // y ∈ S₀}
    have hmap : hfin.toFinset =
        (Finset.univ : Finset {y // y ∈ S₀}).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext y; simp [S₀]
    rw [finsum_eq_sum_of_fintype, hmap, Finset.sum_map]
    rfl
  rw [hidx, hcast, hfinsum, localMultiplicity_compactifiedQuotientMap_cuspInftyGamma1Three] at hsum
  omega

/-- The unique order-$3$ elliptic point representative $(3 + \sqrt{3}\,i)/6 \in \mathbb{H}$ for
$\Gamma_1(3)$. -/
def ellipticPointThreeZ : ℍ :=
  ⟨(3 + Real.sqrt 3 * Complex.I) / 6, by
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.im_ofNat,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, zero_add]
    positivity⟩

/-- Coordinate formula for `CongruenceSubgroup.ellipticPointThreeZ`. -/
theorem coe_ellipticPointThreeZ :
    (ellipticPointThreeZ : ℂ) = (3 + Real.sqrt 3 * Complex.I) / 6 := by
  rfl

/-- The modular matrix $\begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$ carrying $\rho$ to `ellipticPointThreeZ`. -/
def ellipticPointThreeMatrix : SL(2, ℤ) :=
  ⟨!![1, 1; 1, 2], by simp [det_fin_two_of]⟩

/-- Unfolded matrix definition of `CongruenceSubgroup.ellipticPointThreeMatrix`. -/
theorem ellipticPointThreeMatrix_def :
    ellipticPointThreeMatrix = ⟨!![1, 1; 1, 2], by simp [det_fin_two_of]⟩ := by
  rfl

/-- The elliptic point representative `ellipticPointThreeZ` is the
$\mathrm{SL}_2(\mathbb{Z})$-translate $\begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix}
\cdot \rho$. -/
theorem ellipticPointThreeZ_eq_smul_ρ :
    ellipticPointThreeZ = ellipticPointThreeMatrix • ρ := by
  apply UpperHalfPlane.ext
  rw [coe_ellipticPointThreeZ, UpperHalfPlane.coe_specialLinearGroup_apply]
  have hρ : (ρ : ℂ) = (-1 + Real.sqrt 3 * Complex.I) / 2 := by
    apply Complex.ext <;> simp [ρ]
  have hden : ((algebraMap ℤ ℝ (ellipticPointThreeMatrix 1 0) : ℂ) * (ρ : ℂ) +
      (algebraMap ℤ ℝ (ellipticPointThreeMatrix 1 1) : ℂ)) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [ellipticPointThreeMatrix, hρ] at him
  rw [eq_div_iff hden, hρ]
  simp only [ellipticPointThreeMatrix, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, map_one, Complex.ofReal_one, map_ofNat]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc (3 + (Real.sqrt 3 : ℂ) * Complex.I) / 6 * (1 * ((-1 + Real.sqrt 3 * Complex.I) / 2) + 2)
      = (3 + (Real.sqrt 3 : ℂ) * Complex.I) * (3 + Real.sqrt 3 * Complex.I) / 12 := by ring
    _ = (9 + 6 * Real.sqrt 3 * Complex.I + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 12 := by ring
    _ = (6 + 6 * Real.sqrt 3 * Complex.I) / 12 := by rw [hsq, Complex.I_sq]; ring
    _ = 1 * ((-1 + Real.sqrt 3 * Complex.I) / 2) + 1 := by ring

/-- The unique order-$3$ elliptic point on $X_1(3)$. -/
def ellipticPointThreeGamma1Three : ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient :=
  ofQuotient (Quotient.mk'' ellipticPointThreeZ)

/-- Unfolded definition of `CongruenceSubgroup.ellipticPointThreeGamma1Three`. -/
theorem ellipticPointThreeGamma1Three_def :
    ellipticPointThreeGamma1Three = ofQuotient (Quotient.mk'' ellipticPointThreeZ) := by
  rfl

/-- The stabilizer of `ellipticPointThreeZ` in the effective image of $\Gamma_1(3)$
has order $3$. -/
theorem card_stabilizer_Gamma1_three_ellipticPointThreeZ :
    Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) ellipticPointThreeZ) = 3 := by
  rw [Gamma1_three_map_sl2zToPSL2R, ellipticPointThreeZ_eq_smul_ρ,
    Subgroup.card_stabilizer_map_smul_ρ]
  have hdvd : ellipticPointThreeMatrix * (ModularGroup.T⁻¹ * ModularGroup.S) *
      ellipticPointThreeMatrix⁻¹ ∈ Gamma0 3 := by
    rw [Matrix.SpecialLinearGroup.conj_T_inv_mul_S_mem_Gamma0_iff]
    simp [ellipticPointThreeMatrix]
  simp [hdvd]

/-- The quotient projection $\mathbb{H} \to X_1(3)$ has local multiplicity $3$ at
`ellipticPointThreeZ`. -/
@[simp]
theorem localMultiplicity_ofQuotient_comp_quotientMk_ellipticPointThreeZ :
    localMultiplicity
      (ofQuotient ∘ (Quotient.mk'' : ℍ → orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ))
      ellipticPointThreeZ = 3 := by
  change localMultiplicity
    (fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel ((Gamma1 3).map sl2zToPSL2R) ℍ) σ) :
      ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient))
    ellipticPointThreeZ = 3
  rw [TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient_quotientMk,
    card_stabilizer_Gamma1_three_ellipticPointThreeZ]

/-- Every nontrivial stabilizer in the effective image of $\Gamma_1(3)$ has order $3$. -/
theorem card_stabilizer_eq_three_of_one_lt_Gamma1_three {z : ℍ}
    (hz : 1 < Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) z)) :
    Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) z) = 3 := by
  rcases (Gamma1 3).exists_smul_eq_of_card_stabilizer_ne_one (z := z) (Nat.ne_of_gt hz) with
    ⟨γ, rfl, h2⟩ | ⟨_, -, h3⟩
  · exfalso
    have hmem : γ * ModularGroup.S * γ⁻¹ ∈ Gamma0 3 := by
      have h2' : Nat.card (stabilizer ((Gamma0 3).map sl2zToPSL2R) (γ • UpperHalfPlane.I)) = 2 := by
        rw [← Gamma1_three_map_sl2zToPSL2R]
        exact h2
      rw [Subgroup.card_stabilizer_map_smul_I] at h2'
      split_ifs at h2' with h
      · exact h
      · omega
    rw [Matrix.SpecialLinearGroup.conj_S_mem_Gamma0_iff,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
    have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 3) γ
    push_cast at hmem
    generalize ((γ 0 0 : ℤ) : ZMod 3) = a, ((γ 0 1 : ℤ) : ZMod 3) = b,
      ((γ 1 0 : ℤ) : ZMod 3) = c, ((γ 1 1 : ℤ) : ZMod 3) = d at hdet hmem
    revert a b c d hdet hmem
    decide
  · exact h3

/-- Any point $z \in \mathbb{H}$ with nontrivial stabilizer in the effective image of $\Gamma_1(3)$
lies in the orbit of `ellipticPointThreeZ`. -/
theorem quotientMk_eq_ellipticPointThreeZ_of_one_lt_card_stabilizer {z : ℍ}
    (hz : 1 < Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) z)) :
    (Quotient.mk'' z : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ) =
      Quotient.mk'' ellipticPointThreeZ := by
  have h3 : cardStabilizerOnOrbit
      (Quotient.mk'' z : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ) = 3 := by
    rw [cardStabilizerOnOrbit_mk]
    exact card_stabilizer_eq_three_of_one_lt_Gamma1_three hz
  have h3e : cardStabilizerOnOrbit
      (Quotient.mk'' ellipticPointThreeZ :
        orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ) = 3 := by
    rw [cardStabilizerOnOrbit_mk, card_stabilizer_Gamma1_three_ellipticPointThreeZ]
  have hcard : Nat.card {q : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = 1 := by
    simpa only [Subgroup.orderThreeEllipticCount_def] using orderThreeEllipticCount_Gamma1_three
  have : Subsingleton {q : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨Quotient.mk'' z, h3⟩ :
      {q : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3})
      ⟨Quotient.mk'' ellipticPointThreeZ, h3e⟩)

/-- Any point $z \in \mathbb{H}$ with nontrivial stabilizer in the effective image of $\Gamma_1(3)$
projects to `ellipticPointThreeGamma1Three` on $X_1(3)$. -/
theorem elliptic_eq_ellipticPointThreeGamma1Three_of_one_lt_card_stabilizer {z : ℍ}
    (hz : 1 < Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) z)) :
    (ofQuotient (Quotient.mk'' z) :
      ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient) = ellipticPointThreeGamma1Three :=
  congrArg ofQuotient (quotientMk_eq_ellipticPointThreeZ_of_one_lt_card_stabilizer hz)

end CongruenceSubgroup

/-! ### Riemann–Hurwitz degree-1 biholomorphism criterion and `X₁(3) ≃ P¹(ℂ)` -/

namespace TauCeti.RiemannSurface.FiniteHolomorphicMap

universe u

/-- **Riemann–Hurwitz unramifiedness away from two totally ramified fibers.** For a finite
holomorphic map $f : X \to Y$ between compact connected Riemann surfaces of Euler characteristic
$2$, if two distinct points $c_1 \neq c_2$ have total preimage $f^{-1}\{c_1, c_2\} = \{x_1, x_2\}$
with $x_1 \neq x_2$, $f(x_1) = c_1$, and $f(x_2) = c_2$, then $f$ is unramified everywhere away from
$\{x_1, x_2\}$. -/
theorem localMultiplicity_eq_one_of_eulerChar_pair
    {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    [CompactSpace X] [T2Space X] [T2Space Y] [PreconnectedSpace Y]
    [FiniteCWType X] [FiniteCWType Y]
    (f : FiniteHolomorphicMap X Y)
    (hχX : eulerChar X = 2) (hχY : eulerChar Y = 2)
    {x₁ x₂ : X} {c₁ c₂ : Y} (hxne : x₁ ≠ x₂) (hcne : c₁ ≠ c₂)
    (hf₁ : f x₁ = c₁) (hf₂ : f x₂ = c₂) (hpre : f ⁻¹' {c₁, c₂} = {x₁, x₂}) :
    ∀ x, x ≠ x₁ → x ≠ x₂ → localMultiplicity f x = 1 := by
  classical
  have hfib₁ : f ⁻¹' {c₁} = {x₁} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hf₁⟩
    have hx12 : x ∈ ({x₁, x₂} : Set X) := by
      rw [← hpre]
      exact Or.inl hx
    rcases hx12 with rfl | rfl
    · rfl
    · exact absurd (hf₂.symm.trans hx).symm hcne
  have hfib₂ : f ⁻¹' {c₂} = {x₂} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hf₂⟩
    have hx12 : x ∈ ({x₁, x₂} : Set X) := by
      rw [← hpre]
      exact Or.inr hx
    rcases hx12 with rfl | rfl
    · exact absurd (hf₁.symm.trans hx).symm hcne.symm
    · rfl
  have hdeg₁ : localMultiplicity f x₁ = degree f := by
    have h := degree_eq_fiber_sum f c₁
    have hft : (f.finite_fiber c₁).toFinset = {x₁} := by
      ext x; simp [hfib₁]
    rw [hft, Finset.sum_singleton] at h
    exact h.symm
  have hdeg₂ : localMultiplicity f x₂ = degree f := by
    have h := degree_eq_fiber_sum f c₂
    have hft : (f.finite_fiber c₂).toFinset = {x₂} := by
      ext x; simp [hfib₂]
    rw [hft, Finset.sum_singleton] at h
    exact h.symm
  have hrh := f.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree
  rw [hχX, hχY] at hrh
  have hram_eq : ramificationDegree f = 2 * degree f - 2 := by
    have hpos := degree_pos f
    omega
  have hsupp := f.finite_support_localMultiplicity_sub_one
  have hsum_eq : ramificationDegree f =
      ∑ x ∈ hsupp.toFinset, (localMultiplicity f x - 1) := by
    rw [ramificationDegree_def, finsum_eq_sum_of_support_subset (s := hsupp.toFinset)]
    intro x hx
    exact hsupp.mem_toFinset.mpr hx
  let T : Finset X := insert x₁ (insert x₂ hsupp.toFinset)
  have hsum_T : ramificationDegree f = ∑ x ∈ T, (localMultiplicity f x - 1) := by
    rw [hsum_eq]
    refine Finset.sum_subset (Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)) ?_
    intro x _ hxn
    have : x ∉ support fun z ↦ localMultiplicity f z - 1 := fun h ↦ hxn (hsupp.mem_toFinset.mpr h)
    simpa only [Function.mem_support, not_not] using this
  have hx₁T : x₁ ∈ T := Finset.mem_insert_self _ _
  have hx₂T : x₂ ∈ T.erase x₁ := Finset.mem_erase.mpr
    ⟨hxne.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hsplit := T.add_sum_erase (fun x ↦ localMultiplicity f x - 1) hx₁T
  have hsplit₂ := (T.erase x₁).add_sum_erase (fun x ↦ localMultiplicity f x - 1) hx₂T
  rw [← hsplit₂, ← hsum_T, hdeg₁, hdeg₂, hram_eq] at hsplit
  have hdeg_pos : 1 ≤ degree f := degree_pos f
  have hrest : ∑ x ∈ (T.erase x₁).erase x₂, (localMultiplicity f x - 1) = 0 := by omega
  intro x hx₁ hx₂
  have hx_pos := localMultiplicity_pos f x
  by_cases hxT : x ∈ T
  · have hxT' : x ∈ (T.erase x₁).erase x₂ :=
      Finset.mem_erase.mpr ⟨hx₂, Finset.mem_erase.mpr ⟨hx₁, hxT⟩⟩
    have hz : localMultiplicity f x - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest) x hxT'
    omega
  · have : x ∉ support fun z ↦ localMultiplicity f z - 1 := fun h ↦
      hxT (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsupp.mem_toFinset.mpr h)))
    have hz : localMultiplicity f x - 1 = 0 := by
      simpa only [Function.mem_support, not_not] using this
    omega

end TauCeti.RiemannSurface.FiniteHolomorphicMap

namespace CongruenceSubgroup

/-- **Degree-1 criterion for `OnePoint ℂ → X₁(3)`**: if a finite holomorphic map
$f : \widehat{\mathbb{C}} \to X_1(3)$ has preimage of the two cusps $\{x_1, x_2\}$, sends $x_0$
to `ellipticPointThreeGamma1Three`, and near every other preimage of `ellipticPointThreeGamma1Three`
locally factors holomorphically through $\mathbb{H} \to X_1(3)$, then $\deg f = 1$. -/
theorem degree_eq_one_of_onePoint_to_Gamma1_three
    (f : FiniteHolomorphicMap (OnePoint ℂ) ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)
    {x₀ x₁ x₂ : OnePoint ℂ} (hxne : x₁ ≠ x₂)
    (hf₀ : f x₀ = ellipticPointThreeGamma1Three)
    (hf₁ : f x₁ = cuspInftyGamma1Three)
    (hf₂ : f x₂ = cuspZeroGamma1Three)
    (hpre : f ⁻¹' {cuspInftyGamma1Three, cuspZeroGamma1Three} = {x₁, x₂})
    (hloc : ∀ x, x ≠ x₀ → x ≠ x₁ → x ≠ x₂ → f x = ellipticPointThreeGamma1Three →
      ∃ φ : OnePoint ℂ → ℍ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧
        f =ᶠ[𝓝 x] (ofQuotient ∘ (Quotient.mk'' : ℍ →
          orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ)) ∘ φ) :
    degree f = 1 := by
  classical
  have hχX : eulerChar (OnePoint ℂ) = 2 := by
    rw [eulerChar_onePoint, Complex.finrank_real_complex]
    norm_num
  have hunram : ∀ x, x ≠ x₁ → x ≠ x₂ → localMultiplicity f x = 1 :=
    f.localMultiplicity_eq_one_of_eulerChar_pair hχX
      eulerChar_compactifiedQuotient_Gamma1_three hxne
      cuspInftyGamma1Three_ne_cuspZeroGamma1Three hf₁ hf₂ hpre
  have hfib_eq : f ⁻¹' {ellipticPointThreeGamma1Three} = {x₀} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hf₀⟩
    by_contra hxx₀
    have hxne₁ : x ≠ x₁ := by
      rintro rfl
      rw [hf₁, cuspInftyGamma1Three_def, ellipticPointThreeGamma1Three_def] at hx
      cases hx
    have hxne₂ : x ≠ x₂ := by
      rintro rfl
      rw [hf₂, cuspZeroGamma1Three_def, ellipticPointThreeGamma1Three_def] at hx
      cases hx
    obtain ⟨φ, hφ_diff, hφ_eq⟩ := hloc x hxx₀ hxne₁ hxne₂ hx
    have hmul₁ : localMultiplicity f x = 1 := hunram x hxne₁ hxne₂
    have hq_eq : (Quotient.mk'' (φ x) :
        orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ) =
        Quotient.mk'' ellipticPointThreeZ := by
      apply ofQuotient_injective
      have h0 := hφ_eq.self_of_nhds
      rw [← ellipticPointThreeGamma1Three_def, ← hx, h0]
      rfl
    have hcard_φ : Nat.card (stabilizer ((Gamma1 3).map sl2zToPSL2R) (φ x)) = 3 := by
      have hc := congrArg cardStabilizerOnOrbit hq_eq
      rw [cardStabilizerOnOrbit_mk, cardStabilizerOnOrbit_mk,
        card_stabilizer_Gamma1_three_ellipticPointThreeZ] at hc
      exact hc
    have hπ_diff : ∀ᶠ q in 𝓝 (φ x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun σ : ℍ ↦ (ofQuotient (Quotient.mk (orbitRel ((Gamma1 3).map sl2zToPSL2R) ℍ) σ) :
          ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)) q :=
      .of_forall fun z ↦
        (mdifferentiable_ofQuotient _).comp z (mdifferentiable_quotientMk _ z)
    have hmul₃ : localMultiplicity f x = 3 * localMultiplicity φ x := by
      rw [localMultiplicity_congr hφ_eq]
      change localMultiplicity ((fun σ : ℍ ↦
        (ofQuotient (Quotient.mk (orbitRel ((Gamma1 3).map sl2zToPSL2R) ℍ) σ) :
          ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)) ∘ φ) x = _
      rw [localMultiplicity_comp_of_eventually_mdifferentiableAt hπ_diff hφ_diff,
        TauCeti.Subgroup.CompactifiedQuotient.localMultiplicity_ofQuotient_quotientMk,
        hcard_φ]
    omega
  have hx₀_ne₁ : x₀ ≠ x₁ := by
    rintro rfl
    rw [hf₁, cuspInftyGamma1Three_def, ellipticPointThreeGamma1Three_def] at hf₀
    cases hf₀
  have hx₀_ne₂ : x₀ ≠ x₂ := by
    rintro rfl
    rw [hf₂, cuspZeroGamma1Three_def, ellipticPointThreeGamma1Three_def] at hf₀
    cases hf₀
  have hft : (f.finite_fiber ellipticPointThreeGamma1Three).toFinset = {x₀} := by
    ext x; simp [hfib_eq]
  rw [degree_eq_fiber_sum f ellipticPointThreeGamma1Three, hft, Finset.sum_singleton]
  exact hunram x₀ hx₀_ne₁ hx₀_ne₂

/-- Biholomorphism $\widehat{\mathbb{C}} \xrightarrow{\sim} X_1(3)$ produced from a finite
holomorphic map satisfying the hypotheses of `degree_eq_one_of_onePoint_to_Gamma1_three`. -/
def onePointBiholomorphGamma1Three
    (f : FiniteHolomorphicMap (OnePoint ℂ) ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)
    {x₀ x₁ x₂ : OnePoint ℂ} (hxne : x₁ ≠ x₂)
    (hf₀ : f x₀ = ellipticPointThreeGamma1Three)
    (hf₁ : f x₁ = cuspInftyGamma1Three)
    (hf₂ : f x₂ = cuspZeroGamma1Three)
    (hpre : f ⁻¹' {cuspInftyGamma1Three, cuspZeroGamma1Three} = {x₁, x₂})
    (hloc : ∀ x, x ≠ x₀ → x ≠ x₁ → x ≠ x₂ → f x = ellipticPointThreeGamma1Three →
      ∃ φ : OnePoint ℂ → ℍ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧
        f =ᶠ[𝓝 x] (ofQuotient ∘ (Quotient.mk'' : ℍ →
          orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ)) ∘ φ) :
    OnePoint ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient :=
  biholomorphOfDegreeEqOne f
    (degree_eq_one_of_onePoint_to_Gamma1_three f hxne hf₀ hf₁ hf₂ hpre hloc)

/-- Underlying function of `onePointBiholomorphGamma1Three`. -/
@[simp]
theorem onePointBiholomorphGamma1Three_toFun
    (f : FiniteHolomorphicMap (OnePoint ℂ) ((Gamma1 3).map sl2zToPSL2R).CompactifiedQuotient)
    {x₀ x₁ x₂ : OnePoint ℂ} (hxne : x₁ ≠ x₂)
    (hf₀ : f x₀ = ellipticPointThreeGamma1Three)
    (hf₁ : f x₁ = cuspInftyGamma1Three)
    (hf₂ : f x₂ = cuspZeroGamma1Three)
    (hpre : f ⁻¹' {cuspInftyGamma1Three, cuspZeroGamma1Three} = {x₁, x₂})
    (hloc : ∀ x, x ≠ x₀ → x ≠ x₁ → x ≠ x₂ → f x = ellipticPointThreeGamma1Three →
      ∃ φ : OnePoint ℂ → ℍ, (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y) ∧
        f =ᶠ[𝓝 x] (ofQuotient ∘ (Quotient.mk'' : ℍ →
          orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ)) ∘ φ) :
    ⇑(onePointBiholomorphGamma1Three f hxne hf₀ hf₁ hf₂ hpre hloc) = f := by
  rw [onePointBiholomorphGamma1Three, biholomorphOfDegreeEqOne_toFun]

end CongruenceSubgroup

/-! ### Non-vacuity and concrete arithmetic witnesses -/

namespace CongruenceSubgroup

/-- Positive and negative translation-membership witness at level $3$: at $0 = S \cdot \infty$,
$S T^3 S^{-1} \in \Gamma_1(3)$ while $S T^1 S^{-1} \notin \Gamma_1(3)$, whereas
$T \in \Gamma_1(3)$. -/
theorem conj_T_zpow_mem_Gamma1_three_witness :
    ModularGroup.S * ModularGroup.T ^ (3 : ℤ) * ModularGroup.S⁻¹ ∈ Gamma1 3 ∧
      ModularGroup.S * ModularGroup.T ^ (1 : ℤ) * ModularGroup.S⁻¹ ∉ Gamma1 3 ∧
      (1 : SL(2, ℤ)) * ModularGroup.T ^ (1 : ℤ) * (1 : SL(2, ℤ))⁻¹ ∈ Gamma1 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [TauCeti.conj_T_zpow_mem_Gamma1_iff]
    simp

/-- Concrete level-4 witness separating $\Gamma_0(4)$ and $\Gamma_1(4)$ cusp translation widths:
for $\gamma = \begin{psmallmatrix} 1 & 0 \\ 2 & 1 \end{psmallmatrix}$ (representing $1/2$), the
$\Gamma_0(4)$ cusp width is $1$ whereas the $\Gamma_1(4)$ translation orbit width is $2$. -/
theorem cuspTranslationOrbitWidth_Gamma1_four_ne_Gamma0_four_witness :
    let γ : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by simp [det_fin_two_of]⟩
    TauCeti.ModularForm.cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ ((Gamma1 4).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          TauCeti.ModularForm.CuspTranslationOrbit ((Gamma1 4).map (mapGL ℝ))) = 2 ∧
    TauCeti.ModularForm.cuspTranslationOrbitWidth
      (⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
        𝒮ℒ ⧸ ((Gamma0 4).map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ :
          TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 4).map (mapGL ℝ))) = 1 := by
  intro γ
  rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma1,
    TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma0, TauCeti.cuspWidthGamma0_def]
  norm_num [γ]

/-- Non-vacuity witness on $X_1(3)$: `X₁(3)` is nontrivial with distinct cusps
`cuspInftyGamma1Three` and `cuspZeroGamma1Three`, distinct from `ellipticPointThreeGamma1Three`. -/
theorem nontrivial_X1_three_witness :
    cuspInftyGamma1Three ≠ cuspZeroGamma1Three ∧
      ellipticPointThreeGamma1Three ≠ cuspInftyGamma1Three ∧
      ellipticPointThreeGamma1Three ≠ cuspZeroGamma1Three := by
  refine ⟨cuspInftyGamma1Three_ne_cuspZeroGamma1Three, ?_, ?_⟩
  · intro h
    rw [ellipticPointThreeGamma1Three_def, cuspInftyGamma1Three_def] at h
    cases h
  · intro h
    rw [ellipticPointThreeGamma1Three_def, cuspZeroGamma1Three_def] at h
    cases h

end CongruenceSubgroup

end
