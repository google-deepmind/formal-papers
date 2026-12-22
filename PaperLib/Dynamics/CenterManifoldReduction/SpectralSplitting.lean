module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Algebra.Polynomial.Semiconj
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining

/-!
# Spectral Trichotomy, Coupled Vector Fields, and Graph Invariance Calculus

Linear spectral trichotomy and nonlinear graph-invariance foundations of center manifold reduction:
pairwise coprime factorization $p = p_c p_s p_u$ of nonzero real polynomials across the imaginary
axis and open half-planes with three-factor Bézout cofactors, subexponential bounds
$\|\exp(t A_c)\| \le K_c e^{\gamma |t|}$ on imaginary-axis spectral subspaces, unconditional
finite-dimensional `Dynamics.HasExponentialTrichotomy`, and coupled/reduced vector-field invariance
calculus on product spaces $E_c \times E_h$.

## Main declarations
- `Polynomial.exists_trichotomy_mul_eq`, `Polynomial.exists_bezout_three`,
  `Polynomial.exists_trichotomy_bezout`: polynomial trichotomy and three-factor Bézout identity.
- `ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_re_eq_zero`,
  `ContinuousLinearMap.exists_norm_exp_smul_apply_le_of_aeval_mul_re_eq_zero`: subexponential
  two-sided norm estimates on imaginary-axis spectral subspaces.
- `Dynamics.HasExponentialTrichotomy`, `Dynamics.HasExponentialTrichotomy.neg`,
  `Dynamics.HasExponentialTrichotomy.prodMap`, `Dynamics.exists_hasExponentialTrichotomy`:
  exponential trichotomy predicate, permanence laws, and finite-dimensional existence.
- `Dynamics.coupledVectorField`, `Dynamics.centerGraph`, `Dynamics.localCenterGraph`,
  `Dynamics.centerGraphHomeomorph`, `Dynamics.centerStraighteningHomeomorph`,
  `Dynamics.reducedVectorField`, `Dynamics.hasFDerivAt_reducedVectorField_zero`,
  `Dynamics.invarianceDefect`: coupled/reduced vector fields, graphs, and invariance PDE defect.
- `Dynamics.isIntegralCurveOn_coupledVectorField_of_invarianceDefect_eq_zero`,
  `Dynamics.isIntegralCurveOn_reducedVectorField_of_mem_centerGraph`,
  `Dynamics.invarianceDefect_eq_zero_of_hasDerivAt_mem_centerGraph`: lifting, projection, and
  pointwise PDE necessity for integral curves.

## References

* Heinrich Freistuhler, *Non-Existence and Existence of Shock Profiles in the
  Bemfica-Disconzi-Noronha Model*, arXiv:2103.16661 (2021) (source licensed under CC BY 4.0).
-/
@[expose] public section
open Polynomial NormedSpace Filter Set Topology
open scoped NNReal
/-! ### Part 1: Three-way real polynomial factorization and imaginary-axis growth -/

namespace Polynomial

/-- Three-factor Bézout identity: for pairwise coprime elements `a`, `b`, `c` of a commutative
ring, the pairwise products `b * c`, `a * c`, and `a * b` generate the unit ideal. -/
theorem exists_bezout_three {R : Type*} [CommRing R] {a b c : R}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c) :
    ∃ ea eb ec : R, ea * (b * c) + eb * (a * c) + ec * (a * b) = 1 := by
  obtain ⟨u, ea, hu⟩ := hab.mul_right hac
  obtain ⟨x, y, hxy⟩ := hbc
  exact ⟨ea, u * y, u * x, by linear_combination hu + u * a * hxy⟩

/-- **Center--stable--unstable factorization of a nonzero real polynomial.** Factors `p ≠ 0` into
pairwise coprime real polynomials `pc * ps * pu` with complex roots satisfying `z.re = 0`,
`z.re < 0`, and `0 < z.re`. -/
theorem exists_trichotomy_mul_eq {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ pc ps pu : ℝ[X],
      IsCoprime pc ps ∧ IsCoprime pc pu ∧ IsCoprime ps pu ∧
      pc * ps * pu = p ∧
      (∀ z : ℂ, aeval z pc = 0 → z.re = 0) ∧
      (∀ z : ℂ, aeval z ps = 0 → z.re < 0) ∧
      (∀ z : ℂ, aeval z pu = 0 → 0 < z.re) := by
  classical
  let C0 : ℝ[X] → Prop := fun q ↦ ∀ z : ℂ, aeval z q = 0 → z.re = 0
  let F := UniqueFactorizationMonoid.normalizedFactors p
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have hroot (s : Multiset ℝ[X]) (z : ℂ) (h : aeval z s.prod = 0) : ∃ q ∈ s, aeval z q = 0 := by
    rwa [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
  set pc : ℝ[X] := (F.filter C0).prod
  set ph : ℝ[X] := (F.filter (¬C0 ·)).prod * (u : ℝ[X])
  have hpc_roots (z : ℂ) (hz : aeval z pc = 0) : z.re = 0 := by
    obtain ⟨q, hq, hqz⟩ := hroot _ z hz
    exact (Multiset.mem_filter.mp hq).2 z hqz
  have hph_roots (z : ℂ) (hz : aeval z ph = 0) : z.re ≠ 0 := by
    rw [map_mul] at hz
    obtain ⟨q, hq, hqz⟩ :=
      hroot _ z ((mul_eq_zero.mp hz).resolve_right (u.isUnit.map (aeval z)).ne_zero)
    obtain ⟨hqF, hqC⟩ := Multiset.mem_filter.mp hq
    obtain ⟨w, hw, hwre⟩ : ∃ w : ℂ, aeval w q = 0 ∧ w.re ≠ 0 := by simpa [C0] using hqC
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqF
      ).re_eq_of_aeval_eq_zero hqz hw ▸ hwre
  obtain ⟨ps, pu, hcop_su, hmul_su, hps_roots, hpu_roots⟩ :=
    ph.exists_isCoprime_mul_eq_of_re_ne_zero hph_roots
  have hcop_cs : IsCoprime pc ps :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦
      if hz : aeval z pc = 0 then .inr fun hz' ↦ (hps_roots z hz').ne (hpc_roots z hz) else .inl hz
  have hcop_cu : IsCoprime pc pu :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z ↦
      if hz : aeval z pc = 0 then .inr fun hz' ↦ (hpu_roots z hz').ne' (hpc_roots z hz) else .inl hz
  have hmul : pc * ps * pu = p := by
    rw [mul_assoc, hmul_su, ← mul_assoc, Multiset.prod_filter_mul_prod_filter_not, hu]
  exact ⟨pc, ps, pu, hcop_cs, hcop_cu, hcop_su, hmul, hpc_roots, hps_roots, hpu_roots⟩

/-- Spectral trichotomy factorization and three-factor Bézout cofactors `ec`, `es`, `eu` for a
nonzero real polynomial `p`, satisfying `ec * (ps * pu) + es * (pc * pu) + eu * (pc * ps) = 1`. -/
theorem exists_trichotomy_bezout {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ pc ps pu ec es eu : ℝ[X],
      pc * ps * pu = p ∧
      ec * (ps * pu) + es * (pc * pu) + eu * (pc * ps) = 1 ∧
      (∀ z : ℂ, aeval z pc = 0 → z.re = 0) ∧
      (∀ z : ℂ, aeval z ps = 0 → z.re < 0) ∧
      (∀ z : ℂ, aeval z pu = 0 → 0 < z.re) := by
  obtain ⟨pc, ps, pu, hcs, hcu, hsu, hmul, hrc, hrs, hru⟩ := exists_trichotomy_mul_eq hp
  obtain ⟨ec, es, eu, hbez⟩ := exists_bezout_three hcs hcu hsu
  exact ⟨pc, ps, pu, ec, es, eu, hmul, hbez, hrc, hrs, hru⟩
end Polynomial
namespace ContinuousLinearMap
section ImaginaryAxisGrowth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private lemma norm_exp_smul_proj_le {A B P : E →L[ℝ] E} (hBc : Commute B P) (hBP : B * P = A * P)
    (t : ℝ) (v : E) {M : ℝ} (hM0 : 0 ≤ M) (hB : ‖exp (t • B)‖ ≤ M) :
    ‖exp (t • A) (P v)‖ ≤ M * (‖P‖ + 1) * ‖v‖ := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hsc : SemiconjBy P (t • B) (t • A) :=
    (hBc.smul_left t).eq.symm.trans (by rw [smul_mul_assoc, smul_mul_assoc, hBP])
  have hexp : exp (t • A) * P = exp (t • B) * P := by
    rw [← hsc.exp_right.eq, (hBc.smul_left t).exp_left.eq]
  have hPv : ‖P v‖ ≤ (‖P‖ + 1) * ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))
  rw [← mul_apply_eq_comp, hexp, mul_apply_eq_comp]
  exact ((le_opNorm _ _).trans (mul_le_mul hB hPv (norm_nonneg _) hM0)).trans_eq (by ring)

private lemma exists_norm_exp_smul_le_of_aeval_re_eq_zero_nonneg (Ac : E →L[ℝ] E) {pc : ℝ[X]}
    (hpc : aeval Ac pc = 0) (hroots : ∀ z : ℂ, aeval z pc = 0 → z.re = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ Kc : ℝ, 0 < Kc ∧ ∀ t : ℝ, 0 ≤ t → ‖exp (t • Ac)‖ ≤ Kc * Real.exp (γ * t) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  set B : E →L[ℝ] E := Ac - γ • 1 with hB
  set q : ℝ[X] := pc.comp (X + C γ) with hq
  have hBq : aeval B q = 0 := by
    rw [hq, aeval_comp, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, hB,
      sub_add_cancel, hpc]
  have hq_roots (z : ℂ) (hz : aeval z q = 0) : z.re < 0 := by
    rw [hq, aeval_comp, map_add, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
    have hre := hroots (z + γ) hz
    rw [Complex.add_re, Complex.ofReal_re] at hre; linarith
  obtain ⟨K, α, hK, hα, h⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hBq hq_roots
  refine ⟨K, hK, fun t ht ↦ ?_⟩
  have hsplit : t • Ac = t • B + (γ * t) • (1 : E →L[ℝ] E) := by
    rw [hB, smul_sub, smul_smul, mul_comm t γ, sub_add_cancel]
  rw [hsplit, exp_add_of_commute ((Commute.one_right _).smul_right _),
    NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
  have hBt : ‖exp (t • B)‖ ≤ K := by
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (h t ht).trans (by nlinarith)
  exact mul_le_mul_of_nonneg_right hBt (Real.exp_nonneg _)

/-- **Subexponential two-sided norm growth on the imaginary axis.** If `aeval Ac pc = 0` and all
complex roots of `pc` satisfy `z.re = 0`, then every `γ > 0` admits `Kc > 0` with
`‖exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|)` for all `t : ℝ`. -/
theorem exists_norm_exp_smul_le_of_aeval_re_eq_zero (Ac : E →L[ℝ] E) {pc : ℝ[X]}
    (hpc : aeval Ac pc = 0) (hroots : ∀ z : ℂ, aeval z pc = 0 → z.re = 0) {γ : ℝ} (hγ : 0 < γ) :
    ∃ Kc : ℝ, 0 < Kc ∧ ∀ t : ℝ, ‖exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|) := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_norm_exp_smul_le_of_aeval_re_eq_zero_nonneg Ac hpc hroots hγ
  have hpc_neg : aeval (-Ac) (pc.comp (-X)) = 0 := by
    rw [aeval_comp, map_neg, aeval_X, neg_neg, hpc]
  have hroots_neg (z : ℂ) (hz : aeval z (pc.comp (-X)) = 0) : z.re = 0 := by
    rw [aeval_comp, map_neg, aeval_X] at hz; simpa using hroots (-z) hz
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_norm_exp_smul_le_of_aeval_re_eq_zero_nonneg (-Ac) hpc_neg hroots_neg hγ
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, fun t ↦ ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact (h₁ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · rw [abs_of_neg ht, show t • Ac = (-t) • (-Ac) by rw [neg_smul_neg]]
    exact (h₂ (-t) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

/-- **Subexponential two-sided norm growth on a center projection subspace.** If `Pc` is an
idempotent commuting with `A` and `aeval A pc * Pc = 0` for `pc` with purely imaginary roots, then
every `γ > 0` admits `Kc > 0` with `‖exp (t • A) (Pc v)‖ ≤ Kc * Real.exp (γ * |t|) * ‖v‖`. -/
theorem exists_norm_exp_smul_apply_le_of_aeval_mul_re_eq_zero {A Pc : E →L[ℝ] E}
    (hPc : IsIdempotentElem Pc) (hAPc : Commute A Pc) {pc : ℝ[X]}
    (hpc : aeval A pc * Pc = 0) (hroots : ∀ z : ℂ, aeval z pc = 0 → z.re = 0)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ Kc : ℝ, 0 < Kc ∧ ∀ t : ℝ, ∀ v : E,
      ‖exp (t • A) (Pc v)‖ ≤ Kc * Real.exp (γ * |t|) * ‖v‖ := by
  set B : E →L[ℝ] E := A * Pc with hB
  have hBPc : B * Pc = A * Pc := by rw [hB, mul_assoc, hPc.eq]
  have hBc : Commute B Pc := hAPc.mul_left (Commute.refl Pc)
  have hq : aeval B (pc * X) = 0 := by
    have hsc : SemiconjBy Pc A B := hAPc.eq.symm.trans hBPc.symm
    have hpBPc : aeval B pc * Pc = aeval A pc * Pc := by
      rw [aeval_eq_smeval, aeval_eq_smeval, ← (hsc.smeval_right pc).eq,
        (hAPc.symm.smeval_right pc).eq]
    have hPcA : B = Pc * A := hB.trans hAPc.eq
    rw [map_mul, aeval_X]; nth_rw 2 [hPcA]; rw [← mul_assoc, hpBPc, hpc, zero_mul]
  have hq_roots (z : ℂ) (hz : aeval z (pc * X) = 0) : z.re = 0 := by
    rw [map_mul, aeval_X, mul_eq_zero] at hz
    exact hz.elim (hroots z) fun h0 ↦ h0 ▸ Complex.zero_re
  obtain ⟨K, hK, h⟩ := exists_norm_exp_smul_le_of_aeval_re_eq_zero B hq hq_roots hγ
  refine ⟨K * (‖Pc‖ + 1), mul_pos hK (by positivity), fun t v ↦ ?_⟩
  simpa only [mul_right_comm _ (‖Pc‖ + 1)] using
    norm_exp_smul_proj_le hBc hBPc t v (by positivity) (h t)
end ImaginaryAxisGrowth
end ContinuousLinearMap
/-! ### Part 2: Exponential trichotomy and finite-dimensional existence -/
namespace Dynamics
section TrichotomyDefs
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- **Exponential trichotomy** of a bounded linear operator `A : X →L[ℝ] X` with center, stable,
and unstable projections `Pc`, `Ps`, `Pu`, constants `Kc, Kh > 0`, and rates `0 ≤ γ < α`. -/
def HasExponentialTrichotomy (A Pc Ps Pu : X →L[ℝ] X) (Kc Kh γ α : ℝ) : Prop :=
  IsIdempotentElem Pc ∧ IsIdempotentElem Ps ∧ IsIdempotentElem Pu ∧
  Pc * Ps = 0 ∧ Ps * Pc = 0 ∧ Pc * Pu = 0 ∧ Pu * Pc = 0 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧
  Pc + Ps + Pu = 1 ∧
  Commute A Pc ∧ Commute A Ps ∧ Commute A Pu ∧
  0 < Kc ∧ 0 < Kh ∧ 0 ≤ γ ∧ γ < α ∧
  (∀ t : ℝ, ∀ v : X, ‖NormedSpace.exp (t • A) (Pc v)‖ ≤ Kc * Real.exp (γ * |t|) * ‖v‖) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖NormedSpace.exp (t • A) (Ps v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖) ∧
  (∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖NormedSpace.exp (t • A) (Pu v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖)

/-- Definitional equivalence for `Dynamics.HasExponentialTrichotomy`. -/
lemma hasExponentialTrichotomy_def (A Pc Ps Pu : X →L[ℝ] X) (Kc Kh γ α : ℝ) :
    HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α ↔
      IsIdempotentElem Pc ∧ IsIdempotentElem Ps ∧ IsIdempotentElem Pu ∧
      Pc * Ps = 0 ∧ Ps * Pc = 0 ∧ Pc * Pu = 0 ∧ Pu * Pc = 0 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧
      Pc + Ps + Pu = 1 ∧ Commute A Pc ∧ Commute A Ps ∧ Commute A Pu ∧
      0 < Kc ∧ 0 < Kh ∧ 0 ≤ γ ∧ γ < α ∧
      (∀ t : ℝ, ∀ v : X, ‖NormedSpace.exp (t • A) (Pc v)‖ ≤ Kc * Real.exp (γ * |t|) * ‖v‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖NormedSpace.exp (t • A) (Ps v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖NormedSpace.exp (t • A) (Pu v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖) :=
  Iff.rfl

/-- Equivalence characterization of `Dynamics.HasExponentialTrichotomy`. -/
@[simp, grind =]
lemma hasExponentialTrichotomy_iff {A Pc Ps Pu : X →L[ℝ] X} {Kc Kh γ α : ℝ} :
    HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α ↔
      IsIdempotentElem Pc ∧ IsIdempotentElem Ps ∧ IsIdempotentElem Pu ∧
      Pc * Ps = 0 ∧ Ps * Pc = 0 ∧ Pc * Pu = 0 ∧ Pu * Pc = 0 ∧ Ps * Pu = 0 ∧ Pu * Ps = 0 ∧
      Pc + Ps + Pu = 1 ∧ Commute A Pc ∧ Commute A Ps ∧ Commute A Pu ∧
      0 < Kc ∧ 0 < Kh ∧ 0 ≤ γ ∧ γ < α ∧
      (∀ t : ℝ, ∀ v : X, ‖NormedSpace.exp (t • A) (Pc v)‖ ≤ Kc * Real.exp (γ * |t|) * ‖v‖) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : X, ‖NormedSpace.exp (t • A) (Ps v)‖ ≤ Kh * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : X, ‖NormedSpace.exp (t • A) (Pu v)‖ ≤ Kh * Real.exp (α * t) * ‖v‖) :=
  Iff.rfl

namespace HasExponentialTrichotomy
variable {A Pc Ps Pu : X →L[ℝ] X} {Kc Kh γ α : ℝ}
/-- Under an exponential trichotomy, the hyperbolic decay rate `α` is strictly positive. -/
theorem rate_pos (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) : 0 < α :=
  lt_of_le_of_lt h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Under an exponential trichotomy, `Pu = 1 - Pc - Ps`. -/
theorem proj_unstable_eq (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    Pu = 1 - Pc - Ps := by rw [← h.2.2.2.2.2.2.2.2.2.1]; abel

/-- Every vector decomposes as `Pc v + Ps v + Pu v = v`. -/
theorem proj_add_apply (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) (v : X) :
    Pc v + Ps v + Pu v = v := by
  simpa only [add_apply, one_apply_eq_self] using congrArg (· v) h.2.2.2.2.2.2.2.2.2.1

/-- The combined hyperbolic projection `Ps + Pu` equals `1 - Pc`. -/
theorem hyperbolic_eq_one_sub_center (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    Ps + Pu = 1 - Pc := by rw [← h.2.2.2.2.2.2.2.2.2.1]; abel

/-- The combined hyperbolic projection `Ps + Pu` is idempotent. -/
theorem isIdempotentElem_hyperbolic (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    IsIdempotentElem (Ps + Pu) := h.hyperbolic_eq_one_sub_center ▸ h.1.one_sub

/-- The combined hyperbolic projection `Ps + Pu` commutes with `A`. -/
theorem commute_hyperbolic (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    Commute A (Ps + Pu) := h.2.2.2.2.2.2.2.2.2.2.2.1.add_right h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Monotonicity of `HasExponentialTrichotomy` in the constants `Kc`, `Kh` and center rate `γ`. -/
theorem mono (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α)
    {Kc' Kh' γ' : ℝ} (hKc : Kc ≤ Kc') (hKh : Kh ≤ Kh') (hγ : γ ≤ γ') (hγα : γ' < α) :
    HasExponentialTrichotomy A Pc Ps Pu Kc' Kh' γ' α := by
  rcases h with ⟨hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum,
    hcA, hsA, huA, hKc0, hKh0, hγ0, _, hbound_c, hbound_s, hbound_u⟩
  refine ⟨hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum, hcA, hsA, huA,
    lt_of_lt_of_le hKc0 hKc, lt_of_lt_of_le hKh0 hKh, le_trans hγ0 hγ, hγα, ?_, ?_, ?_⟩
  · intro t v
    refine (hbound_c t v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    refine mul_le_mul hKc (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_right hγ (abs_nonneg t)
  · intro t ht v
    exact (hbound_s t ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKh (Real.exp_nonneg _)) (norm_nonneg v))
  · intro t ht v
    exact (hbound_u t ht v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKh (Real.exp_nonneg _)) (norm_nonneg v))

/-- **Time reversal of an exponential trichotomy**: replacing `A` by `-A` preserves the center
projection `Pc` and swaps the stable and unstable projections `Ps` and `Pu`. -/
theorem neg (h : HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α) :
    HasExponentialTrichotomy (-A) Pc Pu Ps Kc Kh γ α := by
  rcases h with ⟨hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum,
    hcA, hsA, huA, hKc, hKh, hγ, hγα, hbound_c, hbound_s, hbound_u⟩
  refine ⟨hPc, hPu, hPs, hcu, huc, hcs, hsc, hus, hsu, by rw [← hsum]; abel,
    hcA.neg_left, huA.neg_left, hsA.neg_left, hKc, hKh, hγ, hγα, ?_, ?_, ?_⟩
  · intro t v
    rw [show t • (-A) = (-t) • A by rw [smul_neg, neg_smul], ← abs_neg t]
    simpa only [neg_neg] using hbound_c (-t) v
  · intro t ht v
    rw [show t • (-A) = (-t) • A by rw [smul_neg, neg_smul]]
    simpa only [mul_neg, neg_mul] using hbound_u (-t) (by linarith) v
  · intro t ht v
    rw [show t • (-A) = (-t) • A by rw [smul_neg, neg_smul]]
    simpa only [neg_mul, mul_neg, neg_neg] using hbound_s (-t) (by linarith) v
end HasExponentialTrichotomy
end TrichotomyDefs
section BlockProductTrichotomy
variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

private lemma exp_prodMap_apply (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh) (z : Ec × Eh) :
    NormedSpace.exp (Ac.prodMap Ah) z =
      (NormedSpace.exp Ac z.1, NormedSpace.exp Ah z.2) := by
  have hpow (n : ℕ) : (Ac.prodMap Ah ^ n) z = ((Ac ^ n) z.1, (Ah ^ n) z.2) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          mul_apply_eq_comp, ih]; rfl
  have hop := (exp_series_hasSum_exp' (𝕂 := ℝ) (Ac.prodMap Ah)).mapL
    (ContinuousLinearMap.apply ℝ (Ec × Eh) z)
  have hprod := ((exp_series_hasSum_exp' (𝕂 := ℝ) Ac).mapL
    (ContinuousLinearMap.apply ℝ Ec z.1)).prodMk
    ((exp_series_hasSum_exp' (𝕂 := ℝ) Ah).mapL (ContinuousLinearMap.apply ℝ Eh z.2))
  have hfun : (fun n : ℕ ↦ ((ContinuousLinearMap.apply ℝ (Ec × Eh) z)
      ((n.factorial : ℝ)⁻¹ • Ac.prodMap Ah ^ n))) =
      fun n : ℕ ↦ (((ContinuousLinearMap.apply ℝ Ec z.1) ((n.factorial : ℝ)⁻¹ • Ac ^ n)),
        ((ContinuousLinearMap.apply ℝ Eh z.2) ((n.factorial : ℝ)⁻¹ • Ah ^ n))) := by
    funext n; simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, Prod.smul_mk]
  exact (hfun ▸ hop).unique hprod

/-- **Block-product exponential trichotomy** on `Ec × Eh` for `Ac.prodMap Ah` from subexponential
growth of `Ac` at rate `γ` and hyperbolic dichotomy of `Ah` with projection `Ps` at rate `α > γ`. -/
theorem HasExponentialTrichotomy.prodMap {Ac : Ec →L[ℝ] Ec} {Ah Ps : Eh →L[ℝ] Eh}
    {Kc Kh γ α : ℝ} (hPs : IsIdempotentElem Ps) (hAhPs : Commute Ah Ps)
    (hKc : 0 < Kc) (hKh : 0 < Kh) (hγ : 0 ≤ γ) (hγα : γ < α)
    (hc : ∀ t : ℝ, ∀ x : Ec, ‖NormedSpace.exp (t • Ac) x‖ ≤ Kc * Real.exp (γ * |t|) * ‖x‖)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ y : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps y)‖ ≤ Kh * Real.exp (-α * t) * ‖y‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ y : Eh,
      ‖NormedSpace.exp (t • Ah) ((1 - Ps) y)‖ ≤ Kh * Real.exp (α * t) * ‖y‖) :
    HasExponentialTrichotomy (Ac.prodMap Ah)
      ((1 : Ec →L[ℝ] Ec).prodMap (0 : Eh →L[ℝ] Eh))
      ((0 : Ec →L[ℝ] Ec).prodMap Ps)
      ((0 : Ec →L[ℝ] Ec).prodMap (1 - Ps))
      Kc Kh γ α := by
  have hPu : IsIdempotentElem (1 - Ps) := hPs.one_sub
  have hPsPu : Ps * (1 - Ps) = 0 := by rw [mul_sub, mul_one, hPs.eq, sub_self]
  have hPuPs : (1 - Ps) * Ps = 0 := by rw [sub_mul, one_mul, hPs.eq, sub_self]
  have hAhPu : Commute Ah (1 - Ps) := (Commute.one_right Ah).sub_right hAhPs
  have hsmul (t : ℝ) : t • Ac.prodMap Ah = (t • Ac).prodMap (t • Ah) := by
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp
  have hp0 {T₁ T₂ : Eh →L[ℝ] Eh} (hT : T₁ * T₂ = T₂) :
      ((0 : Ec →L[ℝ] Ec).prodMap T₁) * ((0 : Ec →L[ℝ] Ec).prodMap T₂) =
        (0 : Ec →L[ℝ] Ec).prodMap T₂ :=
    ContinuousLinearMap.ext fun ⟨_, y⟩ ↦ Prod.ext (by simp) (DFunLike.congr_fun hT y)
  have hz0 {T₁ T₂ : Eh →L[ℝ] Eh} (hT : T₁ * T₂ = 0) :
      ((0 : Ec →L[ℝ] Ec).prodMap T₁) * ((0 : Ec →L[ℝ] Ec).prodMap T₂) = 0 :=
    ContinuousLinearMap.ext fun ⟨_, y⟩ ↦ Prod.ext (by simp) (DFunLike.congr_fun hT y)
  have hc0 {T : Eh →L[ℝ] Eh} (hT : Commute Ah T) :
      Commute (Ac.prodMap Ah) ((0 : Ec →L[ℝ] Ec).prodMap T) :=
    ContinuousLinearMap.ext fun ⟨_, y⟩ ↦ Prod.ext (by simp) (DFunLike.congr_fun hT.eq y)
  refine ⟨ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp, hp0 hPs.eq, hp0 hPu.eq,
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp, ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp,
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp, ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp,
    hz0 hPsPu, hz0 hPuPs, ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp,
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp, hc0 hAhPs, hc0 hAhPu,
    hKc, hKh, hγ, hγα, ?_, ?_, ?_⟩
  · intro t z
    rw [hsmul t, show ((1 : Ec →L[ℝ] Ec).prodMap (0 : Eh →L[ℝ] Eh)) z = (z.1, 0) from rfl,
      exp_prodMap_apply, map_zero, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact (hc t z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (by positivity))
  · intro t ht z
    rw [hsmul t, show ((0 : Ec →L[ℝ] Ec).prodMap Ps) z = (0, Ps z.2) from rfl, exp_prodMap_apply,
      map_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact (hs t ht z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
  · intro t ht z
    rw [hsmul t, show ((0 : Ec →L[ℝ] Ec).prodMap (1 - Ps)) z = (0, (1 - Ps) z.2) from rfl,
      exp_prodMap_apply, map_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact (hu t ht z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
end BlockProductTrichotomy
section FiniteDimensionalTrichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private lemma exists_norm_exp_smul_apply_le_of_aeval_mul_re_lt_zero {A Ps : E →L[ℝ] E}
    (hPs : IsIdempotentElem Ps) (hAPs : Commute A Ps) {ps : ℝ[X]}
    (hps : aeval A ps * Ps = 0) (hroots : ∀ z : ℂ, aeval z ps = 0 → z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (Ps v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := by
  set B : E →L[ℝ] E := A * Ps - (1 - Ps) with hB
  have hBPs : B * Ps = A * Ps := by
    rw [hB, sub_mul, mul_assoc, hPs.eq, sub_mul, one_mul, hPs.eq, sub_self, sub_zero]
  have hBc : Commute B Ps :=
    (hAPs.mul_left (Commute.refl Ps)).sub_left ((Commute.one_left Ps).sub_left (Commute.refl Ps))
  have hq : aeval B (ps * (X + 1)) = 0 := by
    have h1 : B + 1 = Ps * (A + 1) := by rw [hB, mul_add, mul_one, ← hAPs.eq]; abel
    have hsc : SemiconjBy Ps A B := hAPs.eq.symm.trans hBPs.symm
    have hpBPs : aeval B ps * Ps = aeval A ps * Ps := by
      rw [aeval_eq_smeval, aeval_eq_smeval, ← (hsc.smeval_right ps).eq,
        (hAPs.symm.smeval_right ps).eq]
    rw [map_mul, map_add, aeval_X, map_one, h1, ← mul_assoc, hpBPs, hps, zero_mul]
  have hq_roots (z : ℂ) (hz : aeval z (ps * (X + 1)) = 0) : z.re < 0 := by
    rw [map_mul, map_add, aeval_X, map_one, mul_eq_zero] at hz
    exact hz.elim (hroots z) fun h1 ↦ by rw [eq_neg_of_add_eq_zero_left h1]; norm_num
  obtain ⟨K, α, hK, hα, h⟩ := B.exists_norm_exp_smul_le_of_aeval_eq_zero hq hq_roots
  refine ⟨K * (‖Ps‖ + 1), α, mul_pos hK (by positivity), hα, fun t ht v ↦ ?_⟩
  simpa only [mul_right_comm _ (‖Ps‖ + 1)] using
    ContinuousLinearMap.norm_exp_smul_proj_le hBc hBPs t v (by positivity) (h t ht)

/-- **Exponential trichotomy from a nonzero annihilating polynomial.** For `aeval A p = 0` with
`p ≠ 0` on a finite-dimensional real normed space `E`, there exist `Pc`, `Ps`, `Pu` and `Kh, α > 0`
such that every `0 < γ < α` admits `Kc > 0` with `HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α`. -/
theorem exists_hasExponentialTrichotomy_of_aeval_eq_zero (A : E →L[ℝ] E) {p : ℝ[X]}
    (hp0 : p ≠ 0) (hpA : aeval A p = 0) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ), 0 < Kh ∧ 0 < α ∧
      ∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧ HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α := by
  obtain ⟨pc, ps, pu, ec, es, eu, hmul, hbez, hrc, hrs, hru⟩ :=
    Polynomial.exists_trichotomy_bezout hp0
  set Pc : E →L[ℝ] E := aeval A (ec * (ps * pu)) with hPc_def
  set Ps : E →L[ℝ] E := aeval A (es * (pc * pu)) with hPs_def
  set Pu : E →L[ℝ] E := aeval A (eu * (pc * ps)) with hPu_def
  have hvan (q : ℝ[X]) : aeval A (q * p) = 0 := by rw [map_mul, hpA, mul_zero]
  have hsum : Pc + Ps + Pu = 1 := by
    rw [hPc_def, hPs_def, hPu_def, ← map_add, ← map_add, hbez, map_one]
  have hann {q₁ q₂ r : ℝ[X]} (hr : q₁ * q₂ = r * p) : aeval A q₁ * aeval A q₂ = 0 := by
    rw [← map_mul, hr, hvan]
  have hcs : Pc * Ps = 0 := hann (r := ec * es * pu) (by rw [← hmul]; ring)
  have hsc : Ps * Pc = 0 := hann (r := ec * es * pu) (by rw [← hmul]; ring)
  have hcu : Pc * Pu = 0 := hann (r := ec * eu * ps) (by rw [← hmul]; ring)
  have huc : Pu * Pc = 0 := hann (r := ec * eu * ps) (by rw [← hmul]; ring)
  have hsu : Ps * Pu = 0 := hann (r := es * eu * pc) (by rw [← hmul]; ring)
  have hus : Pu * Ps = 0 := hann (r := es * eu * pc) (by rw [← hmul]; ring)
  have hidem {P Q R : E →L[ℝ] E} (hPQR : P + Q + R = 1) (hPQ : P * Q = 0) (hPR : P * R = 0) :
      IsIdempotentElem P := by
    have h1 := congrArg (P * ·) hPQR
    rwa [mul_add, mul_add, mul_one, hPQ, hPR, add_zero, add_zero] at h1
  have hPc : IsIdempotentElem Pc := hidem hsum hcs hcu
  have hPs : IsIdempotentElem Ps := hidem (by rw [← hsum]; abel) hsc hsu
  have hPu : IsIdempotentElem Pu := hidem (by rw [← hsum]; abel) huc hus
  have hcomm (q : ℝ[X]) : Commute A (aeval A q) := by
    simpa only [aeval_X] using (Commute.all X q).map (aeval A)
  have hcA : Commute A Pc := hcomm _
  have hsA : Commute A Ps := hcomm _
  have huA : Commute A Pu := hcomm _
  have hpc_ann : aeval A pc * Pc = 0 := hann (r := ec) (by rw [← hmul]; ring)
  have hps_ann : aeval A ps * Ps = 0 := hann (r := es) (by rw [← hmul]; ring)
  have hpu_ann : aeval (-A) (pu.comp (-X)) * Pu = 0 := by
    rw [aeval_comp, map_neg, aeval_X, neg_neg, hPu_def, ← map_mul,
      show pu * (eu * (pc * ps)) = eu * p by rw [← hmul]; ring, hvan]
  have hpu_neg_roots (z : ℂ) (hz : aeval z (pu.comp (-X)) = 0) : z.re < 0 := by
    rw [aeval_comp, map_neg, aeval_X] at hz; simpa using hru (-z) hz
  obtain ⟨K₁, α₁, hK₁, hα₁, hbound_s⟩ :=
    exists_norm_exp_smul_apply_le_of_aeval_mul_re_lt_zero hPs hsA hps_ann hrs
  obtain ⟨K₂, α₂, hK₂, hα₂, hbound_u_neg⟩ :=
    exists_norm_exp_smul_apply_le_of_aeval_mul_re_lt_zero hPu huA.neg_left hpu_ann hpu_neg_roots
  refine ⟨Pc, Ps, Pu, max K₁ K₂, min α₁ α₂, lt_max_of_lt_left hK₁, lt_min hα₁ hα₂,
    fun γ hγ hγα ↦ ?_⟩
  obtain ⟨Kc, hKc, hbound_c⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_apply_le_of_aeval_mul_re_eq_zero
      hPc hcA hpc_ann hrc hγ
  refine ⟨Kc, hKc, hPc, hPs, hPu, hcs, hsc, hcu, huc, hsu, hus, hsum, hcA, hsA, huA,
    hKc, lt_max_of_lt_left hK₁, hγ.le, hγα, hbound_c, fun t ht v ↦ ?_, fun t ht v ↦ ?_⟩
  · refine (hbound_s t ht v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    nlinarith [min_le_left α₁ α₂]
  · rw [show t • A = (-t) • (-A) by rw [neg_smul_neg]]
    refine (hbound_u_neg (-t) (by linarith) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      (by positivity)
    nlinarith [min_le_right α₁ α₂]

/-- **Unconditional finite-dimensional exponential trichotomy.** Every `A : E →L[ℝ] E` on a
finite-dimensional real normed space `E` admits spectral projections `Pc`, `Ps`, `Pu` and
`Kh, α > 0` such that every `0 < γ < α` admits `Kc > 0` with `HasExponentialTrichotomy`. -/
theorem exists_hasExponentialTrichotomy (A : E →L[ℝ] E) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ), 0 < Kh ∧ 0 < α ∧
      ∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧ HasExponentialTrichotomy A Pc Ps Pu Kc Kh γ α := by
  refine exists_hasExponentialTrichotomy_of_aeval_eq_zero A
    (LinearMap.charpoly_monic (A : E →ₗ[ℝ] E)).ne_zero (ContinuousLinearMap.coe_injective ?_)
  rw [ContinuousLinearMap.toLinearMap_aeval, ContinuousLinearMap.toLinearMap_zero]
  exact LinearMap.aeval_self_charpoly (A : E →ₗ[ℝ] E)
end FiniteDimensionalTrichotomy
section TrichotomyWitnesses
/-- Positive non-vacuity witness on a `[Nontrivial]` space: the zero operator on `ℝ` admits an
exact exponential trichotomy with `Pc = 1`, `Ps = 0`, `Pu = 0`, `Kc = Kh = 1`, `γ = 0`, `α = 1`. -/
theorem exists_nontrivial_hasExponentialTrichotomy :
    ∃ A Pc Ps Pu : ℝ →L[ℝ] ℝ, HasExponentialTrichotomy A Pc Ps Pu 1 1 0 1 := by
  refine ⟨0, 1, 0, 0, IsIdempotentElem.one, IsIdempotentElem.zero, IsIdempotentElem.zero,
    mul_zero _, zero_mul _, mul_zero _, zero_mul _, mul_zero _, zero_mul _, by simp,
    Commute.zero_left _, Commute.zero_left _, Commute.zero_left _,
    one_pos, one_pos, le_rfl, zero_lt_one, fun t v ↦ by simp,
    fun t _ v ↦ by rw [zero_apply, map_zero, norm_zero]; positivity,
    fun t _ v ↦ by rw [zero_apply, map_zero, norm_zero]; positivity⟩

/-- Negative non-tautology witness on a `[Nontrivial]` space: on any nontrivial real normed space
`X`, choosing `Pc = Ps = Pu = 0` never yields an exponential trichotomy. -/
theorem exists_nontrivial_not_hasExponentialTrichotomy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ∃ A Pc Ps Pu : X →L[ℝ] X, ¬HasExponentialTrichotomy A Pc Ps Pu 1 1 0 1 := by
  refine ⟨0, 0, 0, 0, fun h ↦ ?_⟩
  have hsum : (0 : X →L[ℝ] X) = 1 := by simpa using h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (by simpa using (DFunLike.congr_fun hsum x).symm)
end TrichotomyWitnesses
/-! ### Part 3: Coupled vector fields, graph geometry, and invariance calculus -/
section CoupledVectorField
variable {Ec Eh : Type*}
/-- The **coupled semilinear vector field** `(Ac z.1 + fc z, Ah z.2 + fh z)` on `Ec × Eh`. -/
def coupledVectorField [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
    [TopologicalSpace Eh] [AddCommMonoid Eh] [Module ℝ Eh]
    (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (z : Ec × Eh) : Ec × Eh :=
  (Ac z.1 + fc z, Ah z.2 + fh z)
section TopologicalModule
variable [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
  [TopologicalSpace Eh] [AddCommMonoid Eh] [Module ℝ Eh]

/-- Definitional expansion of `Dynamics.coupledVectorField`. -/
lemma coupledVectorField_def (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) :
    coupledVectorField Ac Ah fc fh = fun z ↦ (Ac z.1 + fc z, Ah z.2 + fh z) := rfl

/-- Pointwise evaluation of `Dynamics.coupledVectorField`. -/
@[simp, grind =] lemma coupledVectorField_apply (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (z : Ec × Eh) :
    coupledVectorField Ac Ah fc fh z = (Ac z.1 + fc z, Ah z.2 + fh z) := rfl

/-- First (center) component of `Dynamics.coupledVectorField`. -/
lemma coupledVectorField_fst (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (z : Ec × Eh) :
    (coupledVectorField Ac Ah fc fh z).1 = Ac z.1 + fc z := rfl

/-- Second (hyperbolic) component of `Dynamics.coupledVectorField`. -/
lemma coupledVectorField_snd (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (z : Ec × Eh) :
    (coupledVectorField Ac Ah fc fh z).2 = Ah z.2 + fh z := rfl

/-- The origin is an equilibrium of `Dynamics.coupledVectorField` whenever `fc 0 = 0` and
`fh 0 = 0`. -/
lemma coupledVectorField_zero_of_apply_zero (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} (hfc : fc 0 = 0) (hfh : fh 0 = 0) :
    coupledVectorField Ac Ah fc fh 0 = 0 := by simp [hfc, hfh]
end TopologicalModule
section NormedCoupled
variable [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]
/-- Global Lipschitz bound for `coupledVectorField` from Lipschitz bounds on `fc` and `fh`. -/
theorem lipschitzWith_coupledVectorField (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {Lc Lh : ℝ≥0}
    (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh) :
    LipschitzWith (max (‖Ac‖₊ + Lc) (‖Ah‖₊ + Lh)) (coupledVectorField Ac Ah fc fh) := by
  refine LipschitzWith.prodMk ?_ ?_
  · have hAcL : LipschitzWith (‖Ac‖₊ * 1) (fun z : Ec × Eh ↦ Ac z.1) :=
      Ac.lipschitzWith.comp LipschitzWith.prod_fst
    rw [mul_one] at hAcL; exact hAcL.add hfc
  · have hAhL : LipschitzWith (‖Ah‖₊ * 1) (fun z : Ec × Eh ↦ Ah z.2) :=
      Ah.lipschitzWith.comp LipschitzWith.prod_snd
    rw [mul_one] at hAhL; exact hAhL.add hfh

/-- Fréchet derivative of `coupledVectorField` at `(0, 0)`: when `fc` and `fh` have zero derivative
at the origin, the linearization of `coupledVectorField Ac Ah fc fh` at `0` is `Ac.prodMap Ah`. -/
theorem hasFDerivAt_coupledVectorField_zero (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    (hfc : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0)
    (hfh : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) :
    HasFDerivAt (coupledVectorField Ac Ah fc fh) (Ac.prodMap Ah) 0 := by
  have h1 := (Ac.hasFDerivAt.comp (0 : Ec × Eh)
    (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt).add hfc
  have h2 := (Ah.hasFDerivAt.comp (0 : Ec × Eh)
    (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt).add hfh
  rw [add_zero] at h1 h2
  have heq : (Ac.comp (ContinuousLinearMap.fst ℝ Ec Eh)).prod
      (Ah.comp (ContinuousLinearMap.snd ℝ Ec Eh)) = Ac.prodMap Ah :=
    ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl
  exact heq ▸ h1.prodMk h2
end NormedCoupled
end CoupledVectorField
section CenterGraphGeometry
variable {Ec Eh : Type*}
/-- The **global center graph** `{z : Ec × Eh | z.2 = φ z.1}` of a map `φ : Ec → Eh`. -/
def centerGraph (φ : Ec → Eh) : Set (Ec × Eh) := {z : Ec × Eh | z.2 = φ z.1}

/-- Definitional expansion of `Dynamics.centerGraph`. -/
lemma centerGraph_def (φ : Ec → Eh) : centerGraph φ = {z : Ec × Eh | z.2 = φ z.1} := rfl

/-- Membership criterion for `Dynamics.centerGraph`. -/
@[simp, grind =] lemma mem_centerGraph_iff {φ : Ec → Eh} {z : Ec × Eh} :
    z ∈ centerGraph φ ↔ z.2 = φ z.1 := Iff.rfl

/-- Pair membership criterion for `Dynamics.centerGraph`. -/
lemma mk_mem_centerGraph_iff {φ : Ec → Eh} {x : Ec} {y : Eh} :
    (x, y) ∈ centerGraph φ ↔ y = φ x := Iff.rfl

/-- Every graph point `(x, φ x)` belongs to `Dynamics.centerGraph φ`. -/
lemma mk_mem_centerGraph (φ : Ec → Eh) (x : Ec) : (x, φ x) ∈ centerGraph φ := rfl

/-- Parameterized range characterization of `centerGraph φ`. -/
theorem centerGraph_eq_range (φ : Ec → Eh) : centerGraph φ = range fun x ↦ (x, φ x) :=
  Set.ext fun ⟨_, _⟩ ↦ by simp [eq_comm]

/-- The **local center graph** `{z : Ec × Eh | z.1 ∈ U ∧ z.2 = φ z.1}` of `φ` over `U : Set Ec`. -/
def localCenterGraph (φ : Ec → Eh) (U : Set Ec) : Set (Ec × Eh) :=
  {z : Ec × Eh | z.1 ∈ U ∧ z.2 = φ z.1}

/-- Definitional expansion of `Dynamics.localCenterGraph`. -/
lemma localCenterGraph_def (φ : Ec → Eh) (U : Set Ec) :
    localCenterGraph φ U = {z : Ec × Eh | z.1 ∈ U ∧ z.2 = φ z.1} := rfl

/-- Membership criterion for `Dynamics.localCenterGraph`. -/
@[simp, grind =] lemma mem_localCenterGraph_iff {φ : Ec → Eh} {U : Set Ec} {z : Ec × Eh} :
    z ∈ localCenterGraph φ U ↔ z.1 ∈ U ∧ z.2 = φ z.1 := Iff.rfl

/-- The local center graph over `Set.univ` coincides with `Dynamics.centerGraph`. -/
@[simp] lemma localCenterGraph_univ (φ : Ec → Eh) : localCenterGraph φ univ = centerGraph φ :=
  Set.ext fun _ ↦ by simp

/-- Every local center graph `localCenterGraph φ U` is contained in `centerGraph φ`. -/
theorem localCenterGraph_subset_centerGraph (φ : Ec → Eh) (U : Set Ec) :
    localCenterGraph φ U ⊆ centerGraph φ := fun _ hz ↦ hz.2

/-- Image parameterization of `localCenterGraph φ U` by `x ↦ (x, φ x)` over `U`. -/
theorem localCenterGraph_eq_image (φ : Ec → Eh) (U : Set Ec) :
    localCenterGraph φ U = (fun x ↦ (x, φ x)) '' U := by ext ⟨x, y⟩; simp [eq_comm]
section GraphTopology
variable [TopologicalSpace Ec] [TopologicalSpace Eh]
/-- When `φ : Ec → Eh` is continuous and `Eh` is Hausdorff, `centerGraph φ` is closed. -/
theorem isClosed_centerGraph [T2Space Eh] {φ : Ec → Eh} (hφ : Continuous φ) :
    IsClosed (centerGraph φ) :=
  isClosed_eq continuous_snd (hφ.comp continuous_fst)

/-- Homeomorphism `Ec ≃ₜ centerGraph φ` between the center base space and the graph of a continuous
map `φ : Ec → Eh`, with inverse given by first-coordinate projection. -/
def centerGraphHomeomorph {φ : Ec → Eh} (hφ : Continuous φ) : Ec ≃ₜ centerGraph φ :=
  { toFun := fun x ↦ ⟨(x, φ x), rfl⟩, invFun := fun z ↦ z.val.1, left_inv := fun _ ↦ rfl
    right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
    continuous_toFun := (continuous_id.prodMk hφ).subtype_mk fun _ ↦ rfl
    continuous_invFun := continuous_fst.comp continuous_subtypeVal }

/-- Definitional expansion of `Dynamics.centerGraphHomeomorph`. -/
lemma centerGraphHomeomorph_def {φ : Ec → Eh} (hφ : Continuous φ) : centerGraphHomeomorph hφ =
    { toFun := fun x ↦ ⟨(x, φ x), rfl⟩, invFun := fun z ↦ z.val.1, left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
      continuous_toFun := (continuous_id.prodMk hφ).subtype_mk fun _ ↦ rfl
      continuous_invFun := continuous_fst.comp continuous_subtypeVal } := rfl

/-- Underlying pair evaluation of `Dynamics.centerGraphHomeomorph`. -/
@[simp, grind =] lemma coe_centerGraphHomeomorph_apply {φ : Ec → Eh} (hφ : Continuous φ) (x : Ec) :
    (centerGraphHomeomorph hφ x : Ec × Eh) = (x, φ x) := rfl

/-- Inverse evaluation of `Dynamics.centerGraphHomeomorph`. -/
@[simp, grind =] lemma centerGraphHomeomorph_symm_apply {φ : Ec → Eh} (hφ : Continuous φ)
    (z : centerGraph φ) : (centerGraphHomeomorph hφ).symm z = z.val.1 := rfl

/-- **Graph-straightening ambient homeomorphism** `(x, y) ↦ (x, y - φ x)` on `Ec × Eh`, mapping
`centerGraph φ` onto the zero section `Ec × {0}`. -/
def centerStraighteningHomeomorph [AddGroup Eh] [IsTopologicalAddGroup Eh]
    {φ : Ec → Eh} (hφ : Continuous φ) : (Ec × Eh) ≃ₜ (Ec × Eh) :=
  { toFun := fun z ↦ (z.1, z.2 - φ z.1), invFun := fun w ↦ (w.1, w.2 + φ w.1)
    left_inv := fun z ↦ Prod.ext rfl (sub_add_cancel z.2 (φ z.1))
    right_inv := fun w ↦ Prod.ext rfl (add_sub_cancel_right w.2 (φ w.1))
    continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hφ.comp continuous_fst))
    continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hφ.comp continuous_fst)) }

/-- Definitional expansion of `Dynamics.centerStraighteningHomeomorph`. -/
lemma centerStraighteningHomeomorph_def [AddGroup Eh] [IsTopologicalAddGroup Eh]
    {φ : Ec → Eh} (hφ : Continuous φ) : centerStraighteningHomeomorph hφ =
    { toFun := fun z ↦ (z.1, z.2 - φ z.1), invFun := fun w ↦ (w.1, w.2 + φ w.1)
      left_inv := fun z ↦ Prod.ext rfl (sub_add_cancel z.2 (φ z.1))
      right_inv := fun w ↦ Prod.ext rfl (add_sub_cancel_right w.2 (φ w.1))
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hφ.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hφ.comp continuous_fst)) } :=
  rfl

/-- Pointwise evaluation of `Dynamics.centerStraighteningHomeomorph`. -/
@[simp, grind =] lemma centerStraighteningHomeomorph_apply [AddGroup Eh] [IsTopologicalAddGroup Eh]
    {φ : Ec → Eh} (hφ : Continuous φ) (z : Ec × Eh) :
    centerStraighteningHomeomorph hφ z = (z.1, z.2 - φ z.1) := rfl

/-- Inverse evaluation of `Dynamics.centerStraighteningHomeomorph`. -/
@[simp, grind =] lemma centerStraighteningHomeomorph_symm_apply [AddGroup Eh]
    [IsTopologicalAddGroup Eh] {φ : Ec → Eh} (hφ : Continuous φ) (w : Ec × Eh) :
    (centerStraighteningHomeomorph hφ).symm w = (w.1, w.2 + φ w.1) := rfl

/-- Membership in `centerGraph φ` holds iff the straightened vertical coordinate vanishes. -/
theorem centerStraighteningHomeomorph_snd_eq_zero_iff [AddGroup Eh]
    [IsTopologicalAddGroup Eh] {φ : Ec → Eh} (hφ : Continuous φ) {z : Ec × Eh} :
    (centerStraighteningHomeomorph hφ z).2 = 0 ↔ z ∈ centerGraph φ := by simp [sub_eq_zero]

/-- At the zero map `φ = 0`, `centerStraighteningHomeomorph` is the identity homeomorphism. -/
@[simp] theorem centerStraighteningHomeomorph_zero [AddGroup Eh] [IsTopologicalAddGroup Eh] :
    centerStraighteningHomeomorph (continuous_const : Continuous (fun _ : Ec ↦ (0 : Eh))) =
      Homeomorph.refl (Ec × Eh) := by ext ⟨x, y⟩ <;> simp

/-- Straightening along `φ₁ + φ₂` factors as straightening along `φ₁` followed by `φ₂`. -/
theorem centerStraighteningHomeomorph_add [AddCommGroup Eh] [IsTopologicalAddGroup Eh]
    {φ₁ φ₂ : Ec → Eh} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    centerStraighteningHomeomorph (hφ₁.add hφ₂) =
      (centerStraighteningHomeomorph hφ₁).trans (centerStraighteningHomeomorph hφ₂) :=
  Homeomorph.ext fun ⟨x, y⟩ ↦ Prod.ext rfl (sub_add_eq_sub_sub y (φ₁ x) (φ₂ x))
end GraphTopology
end CenterGraphGeometry
section ReducedVectorFieldAndInvariance
variable {Ec Eh : Type*}
/-- The **reduced center vector field** `x ↦ Ac x + fc (x, φ x)` induced on `Ec` by restricting
`coupledVectorField Ac Ah fc fh` to `centerGraph φ`. -/
def reducedVectorField [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
    (Ac : Ec →L[ℝ] Ec) (fc : Ec × Eh → Ec) (φ : Ec → Eh) (x : Ec) : Ec :=
  Ac x + fc (x, φ x)
section BasicReduced
variable [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
/-- Definitional expansion of `Dynamics.reducedVectorField`. -/
lemma reducedVectorField_def (Ac : Ec →L[ℝ] Ec) (fc : Ec × Eh → Ec) (φ : Ec → Eh) :
    reducedVectorField Ac fc φ = fun x ↦ Ac x + fc (x, φ x) := rfl

/-- Pointwise evaluation of `Dynamics.reducedVectorField`. -/
@[simp, grind =] lemma reducedVectorField_apply (Ac : Ec →L[ℝ] Ec) (fc : Ec × Eh → Ec)
    (φ : Ec → Eh) (x : Ec) : reducedVectorField Ac fc φ x = Ac x + fc (x, φ x) := rfl

/-- With zero center nonlinearity `fc = 0`, `Dynamics.reducedVectorField` reduces to `Ac`. -/
@[simp] lemma reducedVectorField_zero (Ac : Ec →L[ℝ] Ec) (φ : Ec → Eh) :
    reducedVectorField Ac (0 : Ec × Eh → Ec) φ = Ac := by ext x; simp

/-- The origin is an equilibrium of `Dynamics.reducedVectorField` when `φ 0 = 0` and `fc 0 = 0`. -/
lemma reducedVectorField_zero_of_apply_zero [Zero Eh] (Ac : Ec →L[ℝ] Ec) {fc : Ec × Eh → Ec}
    {φ : Ec → Eh} (hφ : φ 0 = 0) (hfc : fc 0 = 0) : reducedVectorField Ac fc φ 0 = 0 := by
  rw [reducedVectorField_apply, map_zero, zero_add, hφ, Prod.mk_zero_zero, hfc]
end BasicReduced

/-- The **quasilinear invariance defect**
`φ' (Ac x + fc (x, φ x)) - Ah (φ x) - fh (x, φ x)` measuring failure of `centerGraph φ` (with
candidate derivative `φ'`) to be tangent to `coupledVectorField Ac Ah fc fh` at `(x, φ x)`. -/
def invarianceDefect [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
    [TopologicalSpace Eh] [AddCommGroup Eh] [Module ℝ Eh]
    (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh) (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh)
    (φ : Ec → Eh) (φ' : Ec →L[ℝ] Eh) (x : Ec) : Eh :=
  φ' (Ac x + fc (x, φ x)) - Ah (φ x) - fh (x, φ x)
section BasicDefect
variable [TopologicalSpace Ec] [AddCommMonoid Ec] [Module ℝ Ec]
  [TopologicalSpace Eh] [AddCommGroup Eh] [Module ℝ Eh]

/-- Definitional expansion of `Dynamics.invarianceDefect`. -/
lemma invarianceDefect_def (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (φ : Ec → Eh) (φ' : Ec →L[ℝ] Eh) :
    invarianceDefect Ac Ah fc fh φ φ' =
      fun x ↦ φ' (Ac x + fc (x, φ x)) - Ah (φ x) - fh (x, φ x) := rfl

/-- Pointwise evaluation of `Dynamics.invarianceDefect`. -/
@[simp, grind =] lemma invarianceDefect_apply (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    (fc : Ec × Eh → Ec) (fh : Ec × Eh → Eh) (φ : Ec → Eh) (φ' : Ec →L[ℝ] Eh) (x : Ec) :
    invarianceDefect Ac Ah fc fh φ φ' x =
      φ' (Ac x + fc (x, φ x)) - Ah (φ x) - fh (x, φ x) := rfl

/-- With zero nonlinearities and the flat graph `φ = 0`, `φ' = 0`, the invariance defect
vanishes identically. -/
@[simp] lemma invarianceDefect_zero_nonlinear_zero_graph (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh) :
    invarianceDefect Ac Ah (0 : Ec × Eh → Ec) (0 : Ec × Eh → Eh) (0 : Ec → Eh) (0 : Ec →L[ℝ] Eh) =
      0 := by ext x; simp

/-- The invariance defect vanishes at the origin whenever `φ 0 = 0`, `fc 0 = 0`, and `fh 0 = 0`. -/
lemma invarianceDefect_zero_at_origin (Ac : Ec →L[ℝ] Ec) (Ah : Eh →L[ℝ] Eh)
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {φ : Ec → Eh} (φ' : Ec →L[ℝ] Eh)
    (hφ : φ 0 = 0) (hfc : fc 0 = 0) (hfh : fh 0 = 0) :
    invarianceDefect Ac Ah fc fh φ φ' 0 = 0 := by
  simp [hφ, Prod.mk_zero_zero, hfc, hfh]

/-- Vanishing invariance defect at `x` rewrites `φ' (reducedVectorField Ac fc φ x)` as
`Ah (φ x) + fh (x, φ x)`. -/
lemma eq_of_invarianceDefect_eq_zero {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh}
    {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh} {φ : Ec → Eh} {φ' : Ec →L[ℝ] Eh} {x : Ec}
    (h : invarianceDefect Ac Ah fc fh φ φ' x = 0) :
    φ' (reducedVectorField Ac fc φ x) = Ah (φ x) + fh (x, φ x) :=
  sub_eq_zero.mp (by rwa [invarianceDefect_apply, sub_sub] at h)
end BasicDefect
section ReducedLipschitz
variable [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [PseudoMetricSpace Eh]
/-- Global Lipschitz bound for `reducedVectorField Ac fc φ` when `fc` and `φ` are Lipschitz. -/
theorem lipschitzWith_reducedVectorField (Ac : Ec →L[ℝ] Ec)
    {fc : Ec × Eh → Ec} {φ : Ec → Eh} {Lc Lφ : ℝ≥0}
    (hfc : LipschitzWith Lc fc) (hφ : LipschitzWith Lφ φ) :
    LipschitzWith (‖Ac‖₊ + Lc * max 1 Lφ) (reducedVectorField Ac fc φ) :=
  Ac.lipschitzWith.add (hfc.comp (LipschitzWith.id.prodMk hφ))
end ReducedLipschitz
section NormedInvarianceEquivalence
variable [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]
/-- **Tangent linearization preservation**: when `φ 0 = 0`, `HasFDerivAt φ 0 0`, and
`HasFDerivAt fc 0 0`, `reducedVectorField Ac fc φ` has Fréchet derivative `Ac` at `0`. -/
theorem hasFDerivAt_reducedVectorField_zero (Ac : Ec →L[ℝ] Ec)
    {fc : Ec × Eh → Ec} {φ : Ec → Eh}
    (hφ0 : φ 0 = 0) (hφ' : HasFDerivAt φ (0 : Ec →L[ℝ] Eh) 0)
    (hfc' : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) 0) :
    HasFDerivAt (reducedVectorField Ac fc φ) Ac 0 := by
  have hinl : (ContinuousLinearMap.id ℝ Ec).prod (0 : Ec →L[ℝ] Eh) =
      ContinuousLinearMap.inl ℝ Ec Eh := ContinuousLinearMap.ext fun _ ↦ rfl
  have hgraph : HasFDerivAt (fun x : Ec ↦ (x, φ x)) (ContinuousLinearMap.inl ℝ Ec Eh) 0 :=
    hinl ▸ (hasFDerivAt_id (0 : Ec)).prodMk hφ'
  have hfc0 : HasFDerivAt fc (0 : (Ec × Eh) →L[ℝ] Ec) (0, φ 0) := by rwa [hφ0, Prod.mk_zero_zero]
  have hc : HasFDerivAt (fun x : Ec ↦ fc (x, φ x))
      ((0 : (Ec × Eh) →L[ℝ] Ec).comp (ContinuousLinearMap.inl ℝ Ec Eh)) 0 :=
    hfc0.comp (0 : Ec) hgraph
  rw [ContinuousLinearMap.zero_comp] at hc
  have hsum : HasFDerivAt (reducedVectorField Ac fc φ) (Ac + 0) 0 := Ac.hasFDerivAt.add hc
  rwa [add_zero] at hsum

/-- **Trajectory lifting on a time domain**: an integral curve `u` of `reducedVectorField Ac fc φ`
on `s` mapping into `U` lifts to an integral curve `t ↦ (u t, φ (u t))` of `coupledVectorField`
when `φ` has derivative `φ' x` with `invarianceDefect = 0` on `U`. -/
theorem isIntegralCurveOn_coupledVectorField_of_invarianceDefect_eq_zero
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {φ' : Ec → Ec →L[ℝ] Eh} {U : Set Ec} {s : Set ℝ} {u : ℝ → Ec}
    (hu : IsIntegralCurveOn u (fun _ ↦ reducedVectorField Ac fc φ) s) (hU : MapsTo u s U)
    (hφ' : ∀ x ∈ U, HasFDerivAt φ (φ' x) x)
    (hdef : ∀ x ∈ U, invarianceDefect Ac Ah fc fh φ (φ' x) x = 0) :
    IsIntegralCurveOn (fun t ↦ (u t, φ (u t))) (fun _ ↦ coupledVectorField Ac Ah fc fh) s := by
  intro t ht
  have hut : HasDerivWithinAt u (reducedVectorField Ac fc φ (u t)) s t := hu t ht
  have hxU : u t ∈ U := hU ht
  have hφt : HasDerivWithinAt (fun τ ↦ φ (u τ))
      ((φ' (u t)) (reducedVectorField Ac fc φ (u t))) s t :=
    (hφ' (u t) hxU).comp_hasDerivWithinAt t hut
  rw [eq_of_invarianceDefect_eq_zero (hdef (u t) hxU)] at hφt
  exact hut.prodMk hφt

/-- **Global trajectory lifting**: a global integral curve `u` of `reducedVectorField Ac fc φ`
valued in `U` lifts to a global integral curve `t ↦ (u t, φ (u t))` of `coupledVectorField` when
`invarianceDefect = 0` on `U`. -/
theorem isIntegralCurve_coupledVectorField_of_invarianceDefect_eq_zero
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {φ' : Ec → Ec →L[ℝ] Eh} {U : Set Ec} {u : ℝ → Ec}
    (hu : IsIntegralCurve u (fun _ ↦ reducedVectorField Ac fc φ)) (hU : ∀ t : ℝ, u t ∈ U)
    (hφ' : ∀ x ∈ U, HasFDerivAt φ (φ' x) x)
    (hdef : ∀ x ∈ U, invarianceDefect Ac Ah fc fh φ (φ' x) x = 0) :
    IsIntegralCurve (fun t ↦ (u t, φ (u t))) (fun _ ↦ coupledVectorField Ac Ah fc fh) :=
  isIntegralCurveOn_univ.mp <| isIntegralCurveOn_coupledVectorField_of_invarianceDefect_eq_zero
    (hu.isIntegralCurveOn univ) (fun t _ ↦ hU t) hφ' hdef

/-- **Trajectory projection on a time domain**: an integral curve `z` of `coupledVectorField` on
`s` confined to `centerGraph φ` projects to an integral curve `t ↦ (z t).1` on `s`. -/
theorem isIntegralCurveOn_reducedVectorField_of_mem_centerGraph
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {s : Set ℝ} {z : ℝ → Ec × Eh}
    (hz : IsIntegralCurveOn z (fun _ ↦ coupledVectorField Ac Ah fc fh) s)
    (hgraph : ∀ t ∈ s, z t ∈ centerGraph φ) :
    IsIntegralCurveOn (fun t ↦ (z t).1) (fun _ ↦ reducedVectorField Ac fc φ) s := by
  intro t ht
  have hfst : HasDerivWithinAt (fun τ ↦ (z τ).1) (Ac (z t).1 + fc (z t)) s t :=
    (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have hzt : z t = ((z t).1, φ (z t).1) := Prod.ext rfl (hgraph t ht)
  simpa only [reducedVectorField_apply, ← hzt] using hfst

/-- **Global trajectory projection**: a global integral curve `z` of `coupledVectorField` lying in
`centerGraph φ` projects to a global integral curve `t ↦ (z t).1` of `reducedVectorField`. -/
theorem isIntegralCurve_reducedVectorField_of_mem_centerGraph
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {z : ℝ → Ec × Eh}
    (hz : IsIntegralCurve z (fun _ ↦ coupledVectorField Ac Ah fc fh))
    (hgraph : ∀ t : ℝ, z t ∈ centerGraph φ) :
    IsIntegralCurve (fun t ↦ (z t).1) (fun _ ↦ reducedVectorField Ac fc φ) :=
  isIntegralCurveOn_univ.mp <| isIntegralCurveOn_reducedVectorField_of_mem_centerGraph
    (hz.isIntegralCurveOn univ) (fun t _ ↦ hgraph t)

/-- **Pointwise PDE necessity of invariance**: a trajectory `z` tangent to `coupledVectorField` at
`t₀` and locally in `centerGraph φ` forces `invarianceDefect Ac Ah fc fh φ φ' (z t₀).1 = 0`. -/
theorem invarianceDefect_eq_zero_of_hasDerivAt_mem_centerGraph
    {Ac : Ec →L[ℝ] Ec} {Ah : Eh →L[ℝ] Eh} {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
    {φ : Ec → Eh} {φ' : Ec →L[ℝ] Eh} {z : ℝ → Ec × Eh} {t₀ : ℝ}
    (hz : HasDerivAt z (coupledVectorField Ac Ah fc fh (z t₀)) t₀)
    (hgraph : ∀ᶠ t in 𝓝 t₀, z t ∈ centerGraph φ)
    (hφ' : HasFDerivAt φ φ' (z t₀).1) :
    invarianceDefect Ac Ah fc fh φ φ' (z t₀).1 = 0 := by
  have hfst : HasDerivAt (fun t ↦ (z t).1) (Ac (z t₀).1 + fc (z t₀)) t₀ :=
    (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t₀ hz
  have hsnd : HasDerivAt (fun t ↦ (z t).2) (Ah (z t₀).2 + fh (z t₀)) t₀ :=
    (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t₀ hz
  have hsnd' : HasDerivAt (fun t ↦ (z t).2) (φ' (Ac (z t₀).1 + fc (z t₀))) t₀ :=
    (hφ'.comp_hasDerivAt t₀ hfst).congr_of_eventuallyEq hgraph
  have hz0 : (z t₀).2 = φ (z t₀).1 := hgraph.self_of_nhds
  have hzt0 : z t₀ = ((z t₀).1, φ (z t₀).1) := Prod.ext rfl hz0
  rw [invarianceDefect_apply, ← hzt0, hsnd'.unique hsnd, hz0, sub_sub, sub_self]
end NormedInvarianceEquivalence
end ReducedVectorFieldAndInvariance
section PlanarInvarianceWitnesses
/-- Positive non-vacuity witness on `ℝ × ℝ`: for `x' = 0`, `y' = -y + x^2`, `φ(x) = x^2` satisfies
`invarianceDefect = 0` and lifts constant trajectories to global integral curves `(x, x^2)`. -/
theorem invarianceDefect_planarQuadratic_eq_zero (x : ℝ) :
    invarianceDefect (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      (fun s : ℝ ↦ s ^ 2) ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x = 0 ∧
    IsIntegralCurve (fun _ : ℝ ↦ (x, x ^ 2))
      (fun _ ↦ coupledVectorField (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
        (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun z : ℝ × ℝ ↦ z.1 ^ 2)) := by
  refine ⟨by simp, ?_⟩
  refine isIntegralCurve_coupledVectorField_of_invarianceDefect_eq_zero
    (Ac := (0 : ℝ →L[ℝ] ℝ)) (Ah := -ContinuousLinearMap.id ℝ ℝ)
    (fc := fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fh := fun z : ℝ × ℝ ↦ z.1 ^ 2)
    (φ := fun s : ℝ ↦ s ^ 2) (φ' := fun s ↦ (2 * s) • ContinuousLinearMap.id ℝ ℝ)
    (U := univ) (u := fun _ : ℝ ↦ x)
    (fun t ↦ by simpa using hasDerivAt_const t x) (fun _ ↦ mem_univ _)
    (fun s _ ↦ ?_) (fun s _ ↦ by simp)
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ (2 * s) =
      (2 * s) • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro r; simp [mul_comm]
  exact hclm ▸ hd.hasFDerivAt

/-- Negative non-tautology witness on `ℝ × ℝ`: for `x' = 0`, `y' = -y + x^2`, the flat graph
`φ(x) = 0` has nonzero invariance defect `-x^2` at every `x ≠ 0`. -/
theorem invarianceDefect_planarZero_ne_zero {x : ℝ} (hx : x ≠ 0) :
    invarianceDefect (0 : ℝ →L[ℝ] ℝ) (-ContinuousLinearMap.id ℝ ℝ)
      (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) x ≠ 0 := by
  simp [pow_ne_zero 2 hx]
end PlanarInvarianceWitnesses
end Dynamics
