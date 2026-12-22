module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
public import TauCeti.AlgebraicGeometry.EllipticCurve.Szpiro
public import TauCeti.AlgebraicGeometry.EllipticCurve.WorkedExamples

import Mathlib.RingTheory.Radical.NatInt
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.Radical.Ideal

/-!
# The Semistable Szpiro Conjecture over `ℚ`

This module defines the canonical open-conjecture predicate
`WeierstrassCurve.SemistableSzpiroConjecture`, restricting Szpiro's inequality
$|\Delta_{\min}(E)| \ll_\varepsilon N_E^{6 + \varepsilon}$ (`TauCeti.AlgorithmicSzpiroConjecture`)
to semistable elliptic curves over $\mathbb{Q}$ (`WeierstrassCurve.IsSemistable ℤ E`). For a
semistable elliptic curve over $\mathbb{Q}$, the algorithmic conductor equals the radical of the
minimal discriminant ideal, so the semistable Szpiro conjecture is equivalently stated directly in
terms of $\mathrm{rad}(|\Delta_{\min}(E)|)$
(`WeierstrassCurve.semistableSzpiroConjecture_iff_radical`).

## Main declarations

* `WeierstrassCurve.absNorm_radical_minimalDiscriminantIdeal`,
  `WeierstrassCurve.absNorm_algorithmicConductor_eq_radical_ideal`,
  `WeierstrassCurve.absNorm_algorithmicConductor_eq_radical`: over $\mathbb{Q}$, a semistable
  elliptic curve has algorithmic conductor norm equal to $\mathrm{rad}(|\Delta_{\min}|)$.
* `WeierstrassCurve.SemistableSzpiroConjecture`: for every $\varepsilon > 0$, there exists
  $C \in \mathbb{R}$ such that every semistable elliptic curve $E / \mathbb{Q}$ satisfies
  $|\Delta_{\min}(E)| \le C N_E^{6 + \varepsilon}$.
* `WeierstrassCurve.semistableSzpiroConjecture_def`,
  `WeierstrassCurve.semistableSzpiroConjecture_iff`,
  `WeierstrassCurve.semistableSzpiroConjecture_iff_radical_ideal`,
  `WeierstrassCurve.semistableSzpiroConjecture_iff_radical`: definitional unfolding and radical
  characterizations of `WeierstrassCurve.SemistableSzpiroConjecture`.
* `WeierstrassCurve.semistableSzpiroConjecture_of_algorithmicSzpiroConjecture`: full Szpiro
  implies semistable Szpiro.
* `WeierstrassCurve.isSemistable_curve11a2`, `WeierstrassCurve.isSemistable_curve37a1`,
  `WeierstrassCurve.curve37a1_szpiro_bound`, `WeierstrassCurve.isGlobalMinimal_curveX3SubX`,
  `WeierstrassCurve.hasAdditiveReduction_curveX3SubX_two`,
  `WeierstrassCurve.not_isSemistable_curveX3SubX`: unconditional (under standard Lean axioms)
  semistability and non-semistability witnesses on LMFDB/Cremona curves $11\text{a}2$,
  $37\text{a}1$, and $y^2 = x^3 - x$.

## References

* R. Laniewski, K. Müller, *Weak Hall's conjecture, approximation gains, and continued
  fractions*, arXiv:2609.35252 (2026) (source licensed under CC0 1.0).
-/

public section

open UniqueFactorizationMonoid IsDedekindDomain TauCeti

namespace WeierstrassCurve

/-- For an elliptic curve $E / \mathbb{Q}$, the norm of the radical of the minimal discriminant
ideal equals the radical of the minimal discriminant norm $|\Delta_{\min}(E)|$. -/
theorem absNorm_radical_minimalDiscriminantIdeal (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Ideal.absNorm (radical (minimalDiscriminantIdeal ℤ E)) =
      radical (Ideal.absNorm (minimalDiscriminantIdeal ℤ E)) := by
  conv_lhs => rw [← Int.ideal_span_absNorm_eq_self (minimalDiscriminantIdeal ℤ E)]
  rw [radical_span_singleton, Int.absNorm_span_singleton, Int.radical_natCast,
    Int.natAbs_natCast]

/-- For a semistable elliptic curve $E / \mathbb{Q}$, the norm of the algorithmic conductor equals
the norm of the radical of the minimal discriminant ideal. -/
theorem absNorm_algorithmicConductor_eq_radical_ideal {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : IsSemistable ℤ E) :
    Ideal.absNorm (algorithmicConductor ℤ E) =
      Ideal.absNorm (radical (minimalDiscriminantIdeal ℤ E)) := by
  rw [(isSemistable_iff_algorithmicConductor_eq_radical E).1 h]

/-- For a semistable elliptic curve $E / \mathbb{Q}$, the norm of the algorithmic conductor equals
$\mathrm{rad}(|\Delta_{\min}(E)|)$. -/
theorem absNorm_algorithmicConductor_eq_radical {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (h : IsSemistable ℤ E) :
    Ideal.absNorm (algorithmicConductor ℤ E) =
      radical (Ideal.absNorm (minimalDiscriminantIdeal ℤ E)) :=
  (absNorm_algorithmicConductor_eq_radical_ideal h).trans
    (absNorm_radical_minimalDiscriminantIdeal E)

/-! ### Semistable Szpiro conjecture over `ℚ` -/

/-- **The semistable Szpiro conjecture over $\mathbb{Q}$**: for every $\varepsilon > 0$, there is a
constant $C \in \mathbb{R}$ such that every semistable elliptic curve $E / \mathbb{Q}$ satisfies
$|\Delta_{\min}(E)| \le C N_E^{6 + \varepsilon}$, where $|\Delta_{\min}(E)|$ is the norm of the
minimal discriminant ideal over $\mathbb{Z}$ and $N_E$ is the norm of the algorithmic conductor.

This open conjecture (Szpiro 1990; Oesterlé 1988, §I.2) is recorded strictly as a `Prop` predicate
following the `RiemannHypothesis` pattern; it is neither proved nor asserted as an axiom. -/
def SemistableSzpiroConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    IsSemistable ℤ E →
      (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) ≤
        C * (Ideal.absNorm (algorithmicConductor ℤ E) : ℝ) ^ (6 + ε)

/-- Definitional unfolding of `WeierstrassCurve.SemistableSzpiroConjecture`. -/
theorem semistableSzpiroConjecture_def :
    SemistableSzpiroConjecture =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
        IsSemistable ℤ E →
          (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) ≤
            C * (Ideal.absNorm (algorithmicConductor ℤ E) : ℝ) ^ (6 + ε)) := (rfl)

/-- Predicate characterization of `WeierstrassCurve.SemistableSzpiroConjecture`. -/
@[simp, grind =]
theorem semistableSzpiroConjecture_iff :
    SemistableSzpiroConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
        IsSemistable ℤ E →
          (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) ≤
            C * (Ideal.absNorm (algorithmicConductor ℤ E) : ℝ) ^ (6 + ε) := (Iff.rfl)

/-- Ideal-radical characterization of `WeierstrassCurve.SemistableSzpiroConjecture`: on semistable
curves, the algorithmic conductor equals `radical (minimalDiscriminantIdeal ℤ E)`. -/
theorem semistableSzpiroConjecture_iff_radical_ideal :
    SemistableSzpiroConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
        IsSemistable ℤ E →
          (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) ≤
            C * (Ideal.absNorm (radical (minimalDiscriminantIdeal ℤ E)) : ℝ) ^ (6 + ε) := by
  rw [semistableSzpiroConjecture_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun C ↦
    forall₂_congr fun E _ ↦ forall_congr' fun hsem ↦ ?_
  rw [absNorm_algorithmicConductor_eq_radical_ideal hsem]

/-- Natural-number radical characterization of `WeierstrassCurve.SemistableSzpiroConjecture`: on
semistable curves over $\mathbb{Q}$, $N_E = \mathrm{rad}(|\Delta_{\min}(E)|)$. -/
theorem semistableSzpiroConjecture_iff_radical :
    SemistableSzpiroConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
        IsSemistable ℤ E →
          (Ideal.absNorm (minimalDiscriminantIdeal ℤ E) : ℝ) ≤
            C * ((radical (Ideal.absNorm (minimalDiscriminantIdeal ℤ E)) : ℕ) : ℝ) ^ (6 + ε) := by
  rw [semistableSzpiroConjecture_iff]
  refine forall₂_congr fun ε _ ↦ exists_congr fun C ↦
    forall₂_congr fun E _ ↦ forall_congr' fun hsem ↦ ?_
  rw [absNorm_algorithmicConductor_eq_radical hsem]

/-- The full Szpiro conjecture (`TauCeti.AlgorithmicSzpiroConjecture`) implies the semistable
Szpiro conjecture (`WeierstrassCurve.SemistableSzpiroConjecture`) with the same constants. -/
theorem semistableSzpiroConjecture_of_algorithmicSzpiroConjecture
    (h : AlgorithmicSzpiroConjecture) : SemistableSzpiroConjecture := by
  rw [semistableSzpiroConjecture_iff]
  intro ε hε
  obtain ⟨C, hC⟩ := algorithmicSzpiroConjecture_iff.1 h ε hε
  exact ⟨C, fun E _ _ ↦ hC E⟩

/-! ### Unconditional semistability and non-semistability witnesses -/

private theorem isCoprime_curve11a2_Δ_c₄ :
    IsCoprime WorkedExamples.curve11a2.Δ WorkedExamples.curve11a2.c₄ :=
  ⟨-243, -78902, by rw [WorkedExamples.Δ_curve11a2, WorkedExamples.c₄_curve11a2]; norm_num⟩

/-- Curve $11\text{a}2$ (`WorkedExamples.curve11a2`) is semistable over $\mathbb{Z}$. -/
theorem isSemistable_curve11a2 :
    IsSemistable ℤ (WorkedExamples.curve11a2.baseChange ℚ) :=
  isSemistable_baseChange_of_isCoprime WorkedExamples.curve11a2 isCoprime_curve11a2_Δ_c₄

private theorem isCoprime_curve37a1_Δ_c₄ :
    IsCoprime WorkedExamples.curve37a1.Δ WorkedExamples.curve37a1.c₄ :=
  ⟨13, -10, by rw [WorkedExamples.Δ_curve37a1, WorkedExamples.c₄_curve37a1]; norm_num⟩

private theorem isGlobalMinimal_curve37a1 :
    IsGlobalMinimal ℤ (WorkedExamples.curve37a1.baseChange ℚ) :=
  isGlobalMinimal_baseChange_of_isCoprime WorkedExamples.curve37a1 isCoprime_curve37a1_Δ_c₄

/-- Curve $37\text{a}1$ (`WorkedExamples.curve37a1`) is semistable over $\mathbb{Z}$. -/
theorem isSemistable_curve37a1 :
    IsSemistable ℤ (WorkedExamples.curve37a1.baseChange ℚ) :=
  isSemistable_baseChange_of_isCoprime WorkedExamples.curve37a1 isCoprime_curve37a1_Δ_c₄

private theorem absNorm_minimalDiscriminantIdeal_curve37a1 :
    Ideal.absNorm (minimalDiscriminantIdeal ℤ (WorkedExamples.curve37a1.baseChange ℚ)) = 37 := by
  have hmin : minimalDiscriminantIdeal ℤ (WorkedExamples.curve37a1.baseChange ℚ) =
      Ideal.span {WorkedExamples.curve37a1.Δ} :=
    minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal isGlobalMinimal_curve37a1
      (by rw [baseChange, map_Δ, algebraMap_int_eq, eq_intCast])
  rw [hmin, Int.absNorm_span_singleton, WorkedExamples.Δ_curve37a1]
  norm_num

private theorem absNorm_algorithmicConductor_curve37a1 :
    Ideal.absNorm (algorithmicConductor ℤ (WorkedExamples.curve37a1.baseChange ℚ)) = 37 := by
  rw [absNorm_algorithmicConductor_eq_radical isSemistable_curve37a1,
    absNorm_minimalDiscriminantIdeal_curve37a1]
  have h37 : Nat.Prime 37 := by decide
  rw [radical_of_prime h37.prime, normalize_eq]

/-- Witness that curve $37\text{a}1$ satisfies Szpiro's inequality with constant $C = 1$ for every
$\varepsilon > 0$. -/
theorem curve37a1_szpiro_bound {ε : ℝ} (hε : 0 < ε) :
    (Ideal.absNorm (minimalDiscriminantIdeal ℤ (WorkedExamples.curve37a1.baseChange ℚ)) : ℝ) ≤
      1 * (Ideal.absNorm (algorithmicConductor ℤ (WorkedExamples.curve37a1.baseChange ℚ)) : ℝ) ^
        (6 + ε) := by
  rw [absNorm_minimalDiscriminantIdeal_curve37a1, absNorm_algorithmicConductor_curve37a1, one_mul]
  have hle : (1 : ℝ) ≤ 6 + ε := by linarith
  have h37 : (1 : ℝ) ≤ (37 : ℝ) := by norm_num
  calc ((37 : ℕ) : ℝ) = (37 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 37).symm
    _ ≤ (37 : ℝ) ^ (6 + ε) := Real.rpow_le_rpow_of_exponent_le h37 hle

/-- The integral equation $y^2 = x^3 - x$ (`CurveX3SubX.curve ℚ`) is globally minimal over
$\mathbb{Z}$, because $2^{12} \nmid \Delta = 64$. -/
theorem isGlobalMinimal_curveX3SubX :
    IsGlobalMinimal ℤ (CurveX3SubX.curve ℚ) := by
  have hbase : (CurveX3SubX.curve ℤ).baseChange ℚ = CurveX3SubX.curve ℚ :=
    CurveX3SubX.map_curve (algebraMap ℤ ℚ)
  have : ((CurveX3SubX.curve ℤ).baseChange ℚ).IsElliptic := hbase.symm ▸ inferInstance
  have hmin : IsGlobalMinimal ℤ ((CurveX3SubX.curve ℤ).baseChange ℚ) := by
    refine IsGlobalMinimal.of_forall_isMinimal fun v ↦ ?_
    refine isMinimal_baseChange_of_not_pow_twelve_dvd_span_Δ (CurveX3SubX.curve ℤ) fun hdvd ↦ ?_
    have hnorm : Ideal.absNorm (v.asIdeal ^ 12) ∣
        Ideal.absNorm (Ideal.span {(CurveX3SubX.curve ℤ).Δ}) :=
      Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rw [map_pow, Int.absNorm_span_singleton, CurveX3SubX.Δ_curve] at hnorm
    have hle : (Ideal.absNorm v.asIdeal) ^ 12 ≤ 64 := Nat.le_of_dvd (by norm_num) hnorm
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 v.isPrime.ne_top
    have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by omega
    have hpow : 2 ^ 12 ≤ (Ideal.absNorm v.asIdeal) ^ 12 := Nat.pow_le_pow_left h2 12
    norm_num at hpow
    omega
  convert hmin using 2
  exact hbase.symm

/-- At the prime $(2)$, the globally minimal model $y^2 = x^3 - x$ satisfies $2 \mid \Delta = 64$
and $2 \mid c_4 = 48$, hence has additive reduction. -/
theorem hasAdditiveReduction_curveX3SubX_two :
    ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {2} ∧
      ((CurveX3SubX.curve ℚ).minimal (Localization.AtPrime v.asIdeal)).HasAdditiveReduction
        (Localization.AtPrime v.asIdeal) := by
  let v₂ : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩
  refine ⟨v₂, rfl, ?_⟩
  have hbase : (CurveX3SubX.curve ℤ).baseChange ℚ = CurveX3SubX.curve ℚ :=
    CurveX3SubX.map_curve (algebraMap ℤ ℚ)
  rw [isGlobalMinimal_curveX3SubX.hasAdditiveReduction_minimal_iff hbase v₂]
  have hc₄ : (CurveX3SubX.curve ℤ).c₄ = 48 := by
    simp [c₄, b₂, b₄]
  rw [CurveX3SubX.Δ_curve, hc₄, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact ⟨⟨32, by norm_num⟩, ⟨24, by norm_num⟩⟩

/-- Sharpness witness for the semistability hypothesis: the curve $y^2 = x^3 - x$ is not
semistable over $\mathbb{Z}$ because it has additive reduction at $2$. -/
theorem not_isSemistable_curveX3SubX : ¬ IsSemistable ℤ (CurveX3SubX.curve ℚ) := by
  intro hsem
  obtain ⟨v, -, hadd⟩ := hasAdditiveReduction_curveX3SubX_two
  exact (isSemistable_iff.1 hsem v) hadd

end WeierstrassCurve

end
