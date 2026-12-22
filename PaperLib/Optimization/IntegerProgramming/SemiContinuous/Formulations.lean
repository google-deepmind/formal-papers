module

public import PaperLib.Optimization.IntegerProgramming.SemiContinuous.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Big-$M$ and Indicator Formulations of Semi-Continuous Variables

Reusable optimization infrastructure comparing Big-$M$ and indicator formulations (and
their continuous LP relaxations) for semi-continuous variables `y ∈ semiContDomain s u`:

- **Big-$M$ formulation and LP relaxation** (`PaperLib.Optimization.SatisfiesSemiContBigM`,
  `PaperLib.Optimization.SatisfiesSemiContBigMLPRelax`): exact representation of
  `semiContDomain s (u : ℝ)` whenever `0 < s ≤ u ≤ M`, unique binary indicator recovery
  `z = if y = 0 then 0 else 1`, exact linearization of the discontinuous setup cost
  `semiContCost d e y`, artificial cutoff of valid solutions `y > M` under finite `M`, lower bound
  `y / M ≤ z` on the LP relaxation, and the numerical-precision phenomenon whereby an arbitrarily
  small positive indicator `z = ε > 0` permits arbitrarily large `y = M * ε ≥ T` when
  `M ≥ T / ε`.
- **Indicator formulation and LP relaxation** (`PaperLib.Optimization.SatisfiesSemiContInd`,
  `PaperLib.Optimization.SatisfiesSemiContIndLPRelax`): uniform exact representation of
  `semiContDomain s u` for both bounded (`u = (U : ℝ)`) and unbounded (`u = ⊤`) domains whenever
  `0 < s` and `(s : WithTop ℝ) ≤ u`, unique binary indicator recovery, exact setup-cost
  linearization, equivalence with Big-$M$ on bounded domains when `U ≤ M`, and complete
  characterization of the indicator LP relaxation showing that `z = 0` is feasible for *every*
  `y ∈ [0, u]`.
- **Strict relaxation weakness of indicator LP vs. Big-$M$ LP**: inclusion of the Big-$M$ LP
  relaxation inside the indicator LP relaxation, explicit feasibility of `(y, 0)` in the indicator
  LP relaxation (violating the Big-$M$ LP relaxation whenever `y > 0`), and strict LP objective
  gap `d * y + e * 0 < d * y + e * z` (with quantitative lower bound `d * y + e * (y / M)`) for
  any positive setup cost `e > 0`.

## Main definitions

- `PaperLib.Optimization.SatisfiesSemiContBigM`: Big-$M$ mixed-binary formulation of a bounded
  semi-continuous variable.
- `PaperLib.Optimization.SatisfiesSemiContBigMLPRelax`: continuous LP relaxation of the Big-$M$
  formulation.
- `PaperLib.Optimization.SatisfiesSemiContInd`: logical indicator formulation for bounded or
  unbounded semi-continuous variables.
- `PaperLib.Optimization.SatisfiesSemiContIndLPRelax`: continuous LP relaxation of the indicator
  formulation.

## Main results

- **Big-$M$ formulation & LP relaxation**:
  `PaperLib.Optimization.satisfiesSemiContBigM_iff`,
  `PaperLib.Optimization.satisfiesSemiContBigMLPRelax_iff`,
  `PaperLib.Optimization.exists_satisfiesSemiContBigM_iff`,
  `PaperLib.Optimization.SatisfiesSemiContBigM.eq_indicator`,
  `PaperLib.Optimization.SatisfiesSemiContBigM.cost_eq`,
  `PaperLib.Optimization.not_exists_satisfiesSemiContBigM_of_lt`,
  `PaperLib.Optimization.SatisfiesSemiContBigM.lpRelax`,
  `PaperLib.Optimization.SatisfiesSemiContBigMLPRelax.div_le_z`,
  `PaperLib.Optimization.SatisfiesSemiContBigMLPRelax.mem_Icc_y`,
  `PaperLib.Optimization.exists_large_y_with_small_z_bigM`.
- **Indicator formulation & LP relaxation**:
  `PaperLib.Optimization.satisfiesSemiContInd_iff`,
  `PaperLib.Optimization.satisfiesSemiContIndLPRelax_iff`,
  `PaperLib.Optimization.exists_satisfiesSemiContInd_iff`,
  `PaperLib.Optimization.SatisfiesSemiContInd.eq_indicator`,
  `PaperLib.Optimization.SatisfiesSemiContInd.cost_eq`,
  `PaperLib.Optimization.satisfiesSemiContBigM_iff_satisfiesSemiContInd`,
  `PaperLib.Optimization.SatisfiesSemiContInd.lpRelax`,
  `PaperLib.Optimization.satisfiesSemiContIndLPRelax_zero_iff`,
  `PaperLib.Optimization.exists_satisfiesSemiContIndLPRelax_iff`.
- **LP relaxation comparison & objective gap**:
  `PaperLib.Optimization.SatisfiesSemiContBigMLPRelax.toIndLPRelax`,
  `PaperLib.Optimization.exists_indLPRelax_not_bigMLPRelax`,
  `PaperLib.Optimization.indLPRelax_obj_lt_bigMLPRelax_obj`.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- L. A. Wolsey, *Integer Programming*, 2nd ed., John Wiley & Sons, 2020,
  `doi:10.1002/9781119606475`.
- J. P. Vielma, "Mixed Integer Linear Programming Formulation Techniques", *SIAM Review* 57(1),
  2015, pp. 3–57, `doi:10.1137/130915303`.
- P. Belotti, P. Bonami, M. Fischetti, A. Lodi, M. Monaci, A. Nogales-Gómez, and D. Salvagnin,
  "On handling indicator constraints in mixed integer programming", *Computational Optimization
  and Applications* 65(3), 2016, pp. 545–566, `doi:10.1007/s10589-016-9847-8`.
- A. Frangioni and C. Gentile, "Perspective cuts for a class of convex 0-1 mixed integer
  programs", *Mathematical Programming* 106(2), 2006, pp. 225–236,
  `doi:10.1007/s10107-005-0594-3`.
* Katrin Halbig, Alexander Hoen, Ambros Gleixner, Jakob Witzig, Dieter Weninger, *A diving
  heuristic for mixed-integer problems with unbounded semi-continuous variables*,
  arXiv:2403.19411 (2024) (source licensed under CC BY 4.0).
-/

public section

open Optimization (IsBinary isBinary_zero isBinary_one)

namespace PaperLib.Optimization

/-! ### Big-$M$ formulation and LP relaxation -/

section BigMFormulation

/-- Big-$M$ mixed-binary formulation of a bounded semi-continuous variable `y ∈ {0} ∪ [s, u]`
with Big-$M$ constant `M`: `z ∈ {0, 1}`, `y ≤ M * z`, `s * z ≤ y`, and `y ≤ u`. -/
def SatisfiesSemiContBigM (s u M y z : ℝ) : Prop :=
  IsBinary z ∧ y ≤ M * z ∧ s * z ≤ y ∧ y ≤ u

/-- Equivalence unfolding `SatisfiesSemiContBigM` into its defining constraints. -/
@[grind =]
lemma satisfiesSemiContBigM_iff {s u M y z : ℝ} :
    SatisfiesSemiContBigM s u M y z ↔
      IsBinary z ∧ y ≤ M * z ∧ s * z ≤ y ∧ y ≤ u := Iff.rfl

/-- Continuous LP relaxation of `SatisfiesSemiContBigM`, replacing `IsBinary z` by `0 ≤ z ≤ 1`. -/
def SatisfiesSemiContBigMLPRelax (s u M y z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ y ≤ M * z ∧ s * z ≤ y ∧ y ≤ u

/-- Equivalence unfolding `SatisfiesSemiContBigMLPRelax` into its defining linear constraints. -/
@[grind =]
lemma satisfiesSemiContBigMLPRelax_iff {s u M y z : ℝ} :
    SatisfiesSemiContBigMLPRelax s u M y z ↔
      0 ≤ z ∧ z ≤ 1 ∧ y ≤ M * z ∧ s * z ≤ y ∧ y ≤ u := Iff.rfl

/-- When `0 < s`, `s ≤ u`, and `u ≤ M`, the Big-$M$ formulation projects onto `y` as
`semiContDomain s (u : WithTop ℝ)`. -/
theorem exists_satisfiesSemiContBigM_iff {s u M y : ℝ}
    (hs : 0 < s) (hsu : s ≤ u) (huM : u ≤ M) :
    (∃ z : ℝ, SatisfiesSemiContBigM s u M y z) ↔ y ∈ semiContDomain s (u : WithTop ℝ) := by
  rw [semiContDomain_coe]
  constructor
  · rintro ⟨z, hz, hyM, hsz, hyu⟩
    rcases hz with rfl | rfl
    · left
      exact Set.mem_singleton_iff.mpr (by linarith)
    · right
      exact ⟨by linarith, hyu⟩
  · rintro (rfl | ⟨hsy, hyu⟩)
    · refine ⟨0, isBinary_zero, by simp, by simp, le_trans hs.le hsu⟩
    · refine ⟨1, isBinary_one, by linarith, by linarith, hyu⟩

/-- When `0 < s`, any pair `(y, z)` satisfying `SatisfiesSemiContBigM s u M y z` uniquely determines
`z` as the activation indicator `if y = 0 then 0 else 1`. -/
theorem SatisfiesSemiContBigM.eq_indicator {s u M y z : ℝ}
    (hs : 0 < s) (h : SatisfiesSemiContBigM s u M y z) :
    z = if y = 0 then 0 else 1 := by
  rcases h with ⟨hz, hyM, hsz, _⟩
  rcases hz with rfl | rfl
  · have hy0 : y = 0 := by linarith
    simp [hy0]
  · have hy_ne : y ≠ 0 := by linarith
    simp [hy_ne]

/-- When `0 < s`, the linear objective `d * y + e * z` under `SatisfiesSemiContBigM s u M y z`
equals the discontinuous setup-charge cost `semiContCost d e y`. -/
theorem SatisfiesSemiContBigM.cost_eq {s u M d e y z : ℝ}
    (hs : 0 < s) (h : SatisfiesSemiContBigM s u M y z) :
    d * y + e * z = semiContCost d e y := by
  rw [h.eq_indicator hs]
  by_cases hy : y = 0
  · subst hy
    simp
  · simp [hy, semiContCost_of_ne_zero hy]

/-- Big-$M$ cutoff phenomenon: any finite constant `M` cuts off every positive point `y > M`
(`0 < y` and `M < y`), showing why no finite Big-$M$ constant can represent an unbounded
semi-continuous domain. -/
theorem not_exists_satisfiesSemiContBigM_of_lt {s u M y : ℝ}
    (hy0 : 0 < y) (hMy : M < y) :
    ¬ ∃ z : ℝ, SatisfiesSemiContBigM s u M y z := by
  rintro ⟨z, hz, hyM, _, _⟩
  rcases hz with rfl | rfl <;> linarith

/-- Every MIP-feasible Big-$M$ pair `(y, z)` satisfies the continuous Big-$M$ LP relaxation. -/
theorem SatisfiesSemiContBigM.lpRelax {s u M y z : ℝ}
    (h : SatisfiesSemiContBigM s u M y z) :
    SatisfiesSemiContBigMLPRelax s u M y z :=
  ⟨h.1.nonneg, h.1.le_one, h.2.1, h.2.2.1, h.2.2.2⟩

/-- In the Big-$M$ LP relaxation with `0 < M`, the binary relaxation variable satisfies the
fractional lower bound `y / M ≤ z`. -/
theorem SatisfiesSemiContBigMLPRelax.div_le_z {s u M y z : ℝ}
    (hM : 0 < M) (h : SatisfiesSemiContBigMLPRelax s u M y z) :
    y / M ≤ z :=
  (div_le_iff₀ hM).mpr (by linarith [h.2.2.1])

/-- In the Big-$M$ LP relaxation with `0 ≤ s`, `y` lies in `[0, u]`. -/
theorem SatisfiesSemiContBigMLPRelax.mem_Icc_y {s u M y z : ℝ}
    (hs : 0 ≤ s) (h : SatisfiesSemiContBigMLPRelax s u M y z) :
    y ∈ Set.Icc 0 u :=
  ⟨le_trans (mul_nonneg hs h.1) h.2.2.2.1, h.2.2.2.2⟩

/-- Numerical-precision / solver-tolerance phenomenon for large Big-$M$: for any arbitrarily small
tolerance `ε ∈ (0, 1]` and any target magnitude `T ≥ s * ε`, whenever `M ≥ T / ε` and `u ≥ M * ε`,
the fractional pair `(y, z) = (M * ε, ε)` is LP-relaxation feasible with `z = ε` yet `y ≥ T`. -/
theorem exists_large_y_with_small_z_bigM {s u M ε T : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hsT : s * ε ≤ T) (hM : T / ε ≤ M) (hu : M * ε ≤ u) :
    ∃ y : ℝ, T ≤ y ∧ SatisfiesSemiContBigMLPRelax s u M y ε := by
  have hTM : T ≤ M * ε := (div_le_iff₀ hε0).mp hM
  refine ⟨M * ε, hTM, hε0.le, hε1, le_rfl, le_trans hsT hTM, hu⟩

end BigMFormulation

/-! ### Indicator formulation, LP relaxation, and comparison with Big-$M$ -/

section IndicatorFormulation

/-- Indicator-constraint formulation of a semi-continuous variable `y ∈ semiContDomain s u` for
arbitrary extended upper bound `u : WithTop ℝ` (bounded or `⊤`):
`z ∈ {0, 1}`, `(z = 0 → y ≤ 0)`, `s * z ≤ y`, and `(y : WithTop ℝ) ≤ u`. -/
def SatisfiesSemiContInd (s : ℝ) (u : WithTop ℝ) (y z : ℝ) : Prop :=
  IsBinary z ∧ (z = 0 → y ≤ 0) ∧ s * z ≤ y ∧ (y : WithTop ℝ) ≤ u

/-- Equivalence unfolding `SatisfiesSemiContInd` into its defining indicator constraints. -/
@[grind =]
lemma satisfiesSemiContInd_iff {s : ℝ} {u : WithTop ℝ} {y z : ℝ} :
    SatisfiesSemiContInd s u y z ↔
      IsBinary z ∧ (z = 0 → y ≤ 0) ∧ s * z ≤ y ∧ (y : WithTop ℝ) ≤ u := Iff.rfl

/-- Continuous LP relaxation of the indicator formulation obtained by dropping the logical
implication `z = 0 → y ≤ 0` and relaxing `z ∈ {0, 1}` to `0 ≤ z ≤ 1`:
`0 ≤ z ≤ 1`, `s * z ≤ y`, and `(y : WithTop ℝ) ≤ u`. -/
def SatisfiesSemiContIndLPRelax (s : ℝ) (u : WithTop ℝ) (y z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ s * z ≤ y ∧ (y : WithTop ℝ) ≤ u

/-- Equivalence unfolding `SatisfiesSemiContIndLPRelax` into its defining linear constraints. -/
@[grind =]
lemma satisfiesSemiContIndLPRelax_iff {s : ℝ} {u : WithTop ℝ} {y z : ℝ} :
    SatisfiesSemiContIndLPRelax s u y z ↔
      0 ≤ z ∧ z ≤ 1 ∧ s * z ≤ y ∧ (y : WithTop ℝ) ≤ u := Iff.rfl

/-- Uniform exactness of the indicator formulation across BOTH bounded (`u = (U : ℝ)`) and
unbounded (`u = ⊤`) semi-continuous domains whenever `0 < s` and `(s : WithTop ℝ) ≤ u`. -/
theorem exists_satisfiesSemiContInd_iff {s : ℝ} {u : WithTop ℝ} {y : ℝ}
    (hs : 0 < s) (hsu : (s : WithTop ℝ) ≤ u) :
    (∃ z : ℝ, SatisfiesSemiContInd s u y z) ↔ y ∈ semiContDomain s u := by
  rw [mem_semiContDomain_iff]
  constructor
  · rintro ⟨z, hz, himp, hsz, hyu⟩
    rcases hz with rfl | rfl
    · left
      have hy_nonpos : y ≤ 0 := himp rfl
      have hy_nonneg : 0 ≤ y := by simpa using hsz
      exact le_antisymm hy_nonpos hy_nonneg
    · right
      exact ⟨by simpa using hsz, hyu⟩
  · rintro (rfl | ⟨hsy, hyu⟩)
    · have h0u : ((0 : ℝ) : WithTop ℝ) ≤ u :=
        le_trans (WithTop.coe_le_coe.mpr hs.le) hsu
      exact ⟨0, isBinary_zero, fun _ ↦ le_rfl, by simp, h0u⟩
    · exact ⟨1, isBinary_one, fun h ↦ absurd h one_ne_zero, by simpa using hsy, hyu⟩

/-- When `0 < s`, any pair `(y, z)` satisfying `SatisfiesSemiContInd s u y z` uniquely determines
`z = if y = 0 then 0 else 1`. -/
theorem SatisfiesSemiContInd.eq_indicator {s : ℝ} {u : WithTop ℝ} {y z : ℝ}
    (hs : 0 < s) (h : SatisfiesSemiContInd s u y z) :
    z = if y = 0 then 0 else 1 := by
  rcases h with ⟨hz, himp, hsz, _⟩
  rcases hz with rfl | rfl
  · have hy0 : y = 0 := le_antisymm (himp rfl) (by simpa using hsz)
    simp [hy0]
  · have hy_pos : 0 < y := lt_of_lt_of_le hs (by simpa using hsz)
    simp [hy_pos.ne']

/-- When `0 < s`, the linear objective `d * y + e * z` under `SatisfiesSemiContInd s u y z`
equals the discontinuous setup-charge cost `semiContCost d e y`. -/
theorem SatisfiesSemiContInd.cost_eq {s d e y z : ℝ} {u : WithTop ℝ}
    (hs : 0 < s) (h : SatisfiesSemiContInd s u y z) :
    d * y + e * z = semiContCost d e y := by
  rw [h.eq_indicator hs]
  by_cases hy : y = 0
  · subst hy
    simp
  · simp [hy, semiContCost_of_ne_zero hy]

/-- On bounded domains (`u = (U : ℝ)`) with `U ≤ M`, the Big-$M$ and indicator formulations are
pointwise equivalent on `(y, z)`. -/
theorem satisfiesSemiContBigM_iff_satisfiesSemiContInd {s U M y z : ℝ} (hUM : U ≤ M) :
    SatisfiesSemiContBigM s U M y z ↔ SatisfiesSemiContInd s (U : WithTop ℝ) y z := by
  simp only [satisfiesSemiContBigM_iff, satisfiesSemiContInd_iff, WithTop.coe_le_coe]
  constructor
  · rintro ⟨hz, hyM, hsz, hyU⟩
    refine ⟨hz, fun hz0 ↦ ?_, hsz, hyU⟩
    subst hz0
    linarith
  · rintro ⟨hz, himp, hsz, hyU⟩
    refine ⟨hz, ?_, hsz, hyU⟩
    rcases hz with rfl | rfl
    · simpa using himp rfl
    · linarith

/-- Every MIP-feasible indicator pair `(y, z)` satisfies the continuous indicator LP relaxation. -/
theorem SatisfiesSemiContInd.lpRelax {s : ℝ} {u : WithTop ℝ} {y z : ℝ}
    (h : SatisfiesSemiContInd s u y z) :
    SatisfiesSemiContIndLPRelax s u y z :=
  ⟨h.1.nonneg, h.1.le_one, h.2.2.1, h.2.2.2⟩

/-- Setting `z = 0` in the indicator LP relaxation is feasible for *every* `y` satisfying
`0 ≤ y` and `(y : WithTop ℝ) ≤ u` — completely decoupling `y` from the setup indicator `z`. -/
theorem satisfiesSemiContIndLPRelax_zero_iff {s : ℝ} {u : WithTop ℝ} {y : ℝ} :
    SatisfiesSemiContIndLPRelax s u y 0 ↔ 0 ≤ y ∧ (y : WithTop ℝ) ≤ u := by
  simp [satisfiesSemiContIndLPRelax_iff]

/-- When `0 ≤ s`, the projection of the indicator LP relaxation onto `y` is
`{y | 0 ≤ y ∧ (y : WithTop ℝ) ≤ u}`. -/
theorem exists_satisfiesSemiContIndLPRelax_iff {s : ℝ} {u : WithTop ℝ} {y : ℝ} (hs : 0 ≤ s) :
    (∃ z : ℝ, SatisfiesSemiContIndLPRelax s u y z) ↔ 0 ≤ y ∧ (y : WithTop ℝ) ≤ u := by
  constructor
  · rintro ⟨z, hz0, _, hsz, hyu⟩
    exact ⟨le_trans (mul_nonneg hs hz0) hsz, hyu⟩
  · intro hy
    exact ⟨0, satisfiesSemiContIndLPRelax_zero_iff.mpr hy⟩

/-- Inclusion of LP relaxations: every Big-$M$ LP-relaxation feasible pair `(y, z)` is also
indicator LP-relaxation feasible. -/
theorem SatisfiesSemiContBigMLPRelax.toIndLPRelax {s U M y z : ℝ}
    (h : SatisfiesSemiContBigMLPRelax s U M y z) :
    SatisfiesSemiContIndLPRelax s (U : WithTop ℝ) y z :=
  ⟨h.1, h.2.1, h.2.2.2.1, WithTop.coe_le_coe.mpr h.2.2.2.2⟩

/-- Strict weakness of the indicator LP relaxation: for any `0 < y` with `y ≤ U`, `(y, 0)` is
feasible in the indicator LP relaxation while violating the Big-$M$ LP relaxation for every `M`. -/
theorem exists_indLPRelax_not_bigMLPRelax {s U M y : ℝ}
    (hy0 : 0 < y) (hyU : (y : WithTop ℝ) ≤ (U : WithTop ℝ)) :
    SatisfiesSemiContIndLPRelax s (U : WithTop ℝ) y 0 ∧
      ¬ SatisfiesSemiContBigMLPRelax s U M y 0 := by
  refine ⟨satisfiesSemiContIndLPRelax_zero_iff.mpr ⟨hy0.le, hyU⟩, ?_⟩
  intro hbig
  have hy_nonpos : y ≤ 0 := by simpa using hbig.2.2.1
  linarith

/-- Strict LP objective gap between the indicator LP relaxation and the Big-$M$ LP relaxation:
for any positive setup charge `0 < e`, `0 < M`, and `0 < y ≤ U`, `(y, 0)` is feasible in the
indicator LP relaxation with objective `d * y + e * 0 = d * y`, whereas every Big-$M$ LP-feasible
pair `(y, z)` incurs at least `d * y + e * (y / M) > d * y + e * 0`. -/
theorem indLPRelax_obj_lt_bigMLPRelax_obj {s U M d e y z : ℝ}
    (he : 0 < e) (hM : 0 < M) (hy0 : 0 < y) (hyU : y ≤ U)
    (hBig : SatisfiesSemiContBigMLPRelax s U M y z) :
    SatisfiesSemiContIndLPRelax s (U : WithTop ℝ) y 0 ∧
      d * y + e * (y / M) ≤ d * y + e * z ∧
      d * y + e * 0 < d * y + e * z := by
  have hdiv : y / M ≤ z := hBig.div_le_z hM
  have hdiv_pos : 0 < y / M := div_pos hy0 hM
  refine ⟨satisfiesSemiContIndLPRelax_zero_iff.mpr ⟨hy0.le, WithTop.coe_le_coe.mpr hyU⟩, ?_, ?_⟩
  · nlinarith
  · nlinarith

end IndicatorFormulation

/-! ### Concrete non-vacuity and separation benchmarks -/

section Benchmarks

example : SatisfiesSemiContBigM 2 10 10 5 1 := by
  rw [satisfiesSemiContBigM_iff]
  exact ⟨isBinary_one, by norm_num, by norm_num, by norm_num⟩

example : SatisfiesSemiContInd 2 ⊤ 25 1 := by
  rw [satisfiesSemiContInd_iff]
  exact ⟨isBinary_one, fun h ↦ absurd h one_ne_zero, by norm_num, le_top⟩

example {z : ℝ} (hBig : SatisfiesSemiContBigMLPRelax 2 10 10 5 z) :
    SatisfiesSemiContIndLPRelax 2 ((10 : ℝ) : WithTop ℝ) 5 0 ∧
      (17 : ℝ) ≤ 3 * 5 + 4 * z := by
  obtain ⟨hind, hquant, _⟩ :=
    indLPRelax_obj_lt_bigMLPRelax_obj (d := 3) (e := 4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hBig
  exact ⟨hind, by linarith⟩

end Benchmarks

end PaperLib.Optimization
