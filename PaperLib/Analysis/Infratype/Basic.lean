module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import PaperLib.Analysis.BanachLocalTheory.Khintchine
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Minimum Sign-Sum Norms, Pisier Infratype, B-Convexity, and Artstein--Kadets Convexification

This module develops Pisier's notion of infratype and Beck's notion of B-convexity for normed
spaces, together with their fundamental permanence properties, Rademacher-type equivalences,
quantitative $\ell^1_n$ obstructions, concrete sequence-space witnesses, and the Artstein--Kadets /
Maurey convexification bound:

1. **Minimum Rademacher sign-sum norm (`PaperLib.Infratype.minSignSumNorm`)**: minimum of
   `‖∑ i, ε i • x i‖` over all sign choices `ε : ι → ℤˣ` on any finite index type `ι`, attainment,
   reindexing invariance, and comparison with the Rademacher second moment and the $\ell^1$ sum
   of norms.
2. **Pisier infratype and B-convexity (`PaperLib.Infratype.HasInfratypeWith`,
   `PaperLib.Infratype.HasInfratype`, `PaperLib.Infratype.HasNontrivialInfratype`,
   `PaperLib.Infratype.IsBConvex`)**: infratype `p` with positive constant `C`, existence of an
   infratype constant, nontrivial infratype (`p > 1`), and B-convexity as
   non-finite-representability of `lp (fun _ : ℕ ↦ 𝕜) 1`, along with Beck's geometric cancellation
   characterization over `ℝ`.
3. **Permanence, Rademacher-type equivalence, and $\ell^1$ obstruction**: trivial infratype `1`
   with constant `1`, monotonicity in constant and exponent, invariance along linear isometries and
   topological linear equivalences, equivalence of B-convexity with nontrivial Rademacher type
   `1 < p ≤ 2` and `1 < typeIndex E`, the quantitative distortion bound
   `(1 - ε) * n ≤ C * (1 + ε) * n ^ (1 / p)` for `PiLp 1 (fun _ : Fin n ↦ 𝕜)` embeddings, and
   witnesses on `ℝ`, `lp _ r` (`1 < r ≤ 2`), `lp _ 1`, and `lp _ ∞`.
4. **Artstein--Kadets / Maurey convexification bound**: quantitative $O(r n^{-(1 - 1 / p)})$
   Hausdorff-distance decay between Minkowski averages and convexified averages in type-`p` and
   B-convex normed spaces, together with a non-decaying sharpness counterexample on `lp _ 1`.

## Main definitions

- `PaperLib.Infratype.minSignSumNorm`, `PaperLib.Infratype.HasInfratypeWith`,
  `PaperLib.Infratype.HasInfratype`, `PaperLib.Infratype.HasNontrivialInfratype`,
  `PaperLib.Infratype.IsBConvex`.

## Main results

- `PaperLib.Infratype.minSignSumNorm_def`,
  `PaperLib.Infratype.exists_units_norm_sum_eq_minSignSumNorm`,
  `PaperLib.Infratype.minSignSumNorm_le_norm_sum`, `PaperLib.Infratype.le_minSignSumNorm_iff`,
  `PaperLib.Infratype.minSignSumNorm_nonneg`, `PaperLib.Infratype.minSignSumNorm_zero`,
  `PaperLib.Infratype.minSignSumNorm_of_isEmpty`, `PaperLib.Infratype.minSignSumNorm_comp_equiv`,
  `PaperLib.Infratype.minSignSumNorm_le_rademacherSecondMoment`,
  `PaperLib.Infratype.minSignSumNorm_le_sum_norm`.
- `PaperLib.Infratype.hasInfratypeWith_def`, `PaperLib.Infratype.hasInfratypeWith_iff`,
  `PaperLib.Infratype.hasInfratype_def`, `PaperLib.Infratype.hasInfratype_iff`,
  `PaperLib.Infratype.hasNontrivialInfratype_def`, `PaperLib.Infratype.hasNontrivialInfratype_iff`,
  `PaperLib.Infratype.isBConvex_def`, `PaperLib.Infratype.isBConvex_iff`,
  `PaperLib.Infratype.HasInfratypeWith.pos`, `PaperLib.Infratype.HasInfratypeWith.hasInfratype`,
  `PaperLib.Infratype.HasInfratypeWith.minSignSumNorm_le`,
  `PaperLib.Infratype.HasInfratypeWith.exists_units_norm_sum_le`,
  `PaperLib.Infratype.hasInfratypeWith_one`, `PaperLib.Infratype.hasInfratype_one`,
  `PaperLib.Infratype.HasInfratypeWith.mono_const`,
  `PaperLib.Infratype.HasInfratypeWith.mono_exponent`,
  `PaperLib.Infratype.HasInfratype.mono_exponent`.
- `PaperLib.Infratype.HasInfratypeWith.of_linearIsometry`,
  `PaperLib.Infratype.HasInfratype.of_linearIsometry`,
  `PaperLib.Infratype.HasNontrivialInfratype.of_linearIsometry`,
  `PaperLib.Infratype.HasInfratypeWith.of_continuousLinearEquiv`,
  `PaperLib.Infratype.hasInfratype_iff_of_continuousLinearEquiv`,
  `PaperLib.Infratype.hasNontrivialInfratype_iff_of_continuousLinearEquiv`,
  `PaperLib.Infratype.HasType.hasInfratypeWith_of_pos`,
  `PaperLib.Infratype.HasType.hasInfratypeWith`, `PaperLib.Infratype.HasType.hasInfratype`,
  `PaperLib.Infratype.hasInfratypeWith_two_of_innerProductSpace`,
  `PaperLib.Infratype.hasInfratype_two_of_innerProductSpace`,
  `PaperLib.Infratype.hasNontrivialInfratype_of_innerProductSpace`,
  `PaperLib.Infratype.hasInfratype_two_of_finiteDimensional`,
  `PaperLib.Infratype.hasNontrivialInfratype_of_finiteDimensional`.
- `PaperLib.Infratype.HasInfratypeWith.one_sub_mul_nat_le`,
  `PaperLib.Infratype.HasInfratype.isBConvex`,
  `PaperLib.Infratype.HasNontrivialInfratype.isBConvex`,
  `PaperLib.Infratype.isBConvex_of_innerProductSpace`,
  `PaperLib.Infratype.isBConvex_of_finiteDimensional`,
  `PaperLib.Infratype.isBConvex_of_subsingleton`, `PaperLib.Infratype.IsBConvex.of_linearIsometry`,
  `PaperLib.Infratype.IsBConvex.submodule`,
  `PaperLib.Infratype.IsBConvex.exists_hasType`, `PaperLib.Infratype.IsBConvex.of_hasType_gt_one`,
  `PaperLib.Infratype.isBConvex_iff_exists_hasType`,
  `PaperLib.Infratype.isBConvex_iff_one_lt_typeIndex`,
  `PaperLib.Infratype.IsBConvex.of_continuousLinearEquiv`,
  `PaperLib.Infratype.isBConvex_iff_of_continuousLinearEquiv`,
  `PaperLib.Infratype.isBConvex_iff_exists_units_norm_sum_le`,
  `PaperLib.Infratype.isBConvex_real`, `PaperLib.Infratype.isBConvex_lp_of_one_lt_le_two`,
  `PaperLib.Infratype.isBConvex_lp_two`, `PaperLib.Infratype.not_isBConvex_lp_one`,
  `PaperLib.Infratype.not_isBConvex_lp_top`, `PaperLib.Infratype.not_hasInfratype_lp_one`,
  `PaperLib.Infratype.not_hasNontrivialInfratype_lp_one`.
- `PaperLib.Infratype.hausdorffDist_avg_conv_le_of_hasType`,
  `PaperLib.Infratype.exists_convexification_bound_of_isBConvex`,
  `PaperLib.Infratype.hausdorffDist_avg_conv_lp_one_ge_half`.

## References

- Anatole Beck, *A convexity condition in Banach spaces and the strong law of large numbers*,
  Proc. Amer. Math. Soc. **13** (1962), 329--334, DOI `10.1090/S0002-9939-1962-0133857-9`.
- Daniel P. Giesy, *On a convexity condition in normed linear spaces*, Trans. Amer. Math. Soc.
  **125** (1966), 114--146, DOI `10.1090/S0002-9947-1966-0205031-7`.
- Gilles Pisier, *Martingales with values in uniformly convex spaces*, Israel J. Math. **20**
  (1975), 326--350, DOI `10.1007/BF02760337`.
- Bernard Maurey and Gilles Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. **58** (1976), 45--90,
  DOI `10.4064/sm-58-1-45-90`.
- Michel Ledoux and Michel Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3), Vol. 23, Springer, Berlin, 1991, DOI `10.1007/978-3-642-20212-4`.
- Tuomas Hytönen, Jan van Neerven, Mark Veraar, and Lutz Weis, *Analysis in Banach Spaces.
  Volume I: Martingales and Littlewood--Paley Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), Vol. 63, Springer, Cham, 2016, DOI `10.1007/978-3-319-48520-1`.
* Vladimir Kadets, Artur Kulykov, Olha Shevchenko, *Connection between the Riemann integrability
  of a multi-valued function and of its convex hull*, arXiv:2105.10681 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Metric Set
open scoped BigOperators ENNReal NNReal Pointwise

namespace PaperLib.Infratype

/-! ### Minimum Rademacher sign-sum norm -/

section MinSignSumNorm

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]

/-- The minimum Rademacher sign-sum norm `min_{ε ∈ {-1, +1}^ι} ‖∑ i, ε i • x i‖` of a finite
family `x : ι → E` in a seminormed abelian group. -/
def minSignSumNorm (x : ι → E) : ℝ := by
  classical
  exact (Finset.univ : Finset (ι → ℤˣ)).inf' Finset.univ_nonempty (fun ε ↦ ‖∑ i, ε i • x i‖)

/-- Definitional expansion of `PaperLib.Infratype.minSignSumNorm` as the `Finset.inf'` over the
sign cube `Finset.univ : Finset (ι → ℤˣ)`. -/
theorem minSignSumNorm_def [DecidableEq ι] (x : ι → E) :
    minSignSumNorm x =
      (Finset.univ : Finset (ι → ℤˣ)).inf' Finset.univ_nonempty (fun ε ↦ ‖∑ i, ε i • x i‖) := by
  rw [minSignSumNorm]
  congr!

/-- For every finite family `x : ι → E`, there exists a sign tuple `ε : ι → ℤˣ` attaining
`minSignSumNorm x`. -/
theorem exists_units_norm_sum_eq_minSignSumNorm (x : ι → E) :
    ∃ ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ = minSignSumNorm x := by
  classical
  rw [minSignSumNorm_def]
  obtain ⟨ε, -, hε⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun ε : ι → ℤˣ ↦ ‖∑ i, ε i • x i‖)
  exact ⟨ε, hε.symm⟩

/-- `minSignSumNorm x` bounds the norm of every signed sum `∑ i, ε i • x i` from below. -/
theorem minSignSumNorm_le_norm_sum (x : ι → E) (ε : ι → ℤˣ) :
    minSignSumNorm x ≤ ‖∑ i, ε i • x i‖ := by
  classical
  rw [minSignSumNorm_def]
  exact Finset.inf'_le (fun δ : ι → ℤˣ ↦ ‖∑ i, δ i • x i‖) (Finset.mem_univ ε)

/-- Universal lower-bound characterization of `minSignSumNorm`: `c ≤ minSignSumNorm x` if and only
if `c ≤ ‖∑ i, ε i • x i‖` for every sign choice `ε : ι → ℤˣ`. -/
@[grind =]
theorem le_minSignSumNorm_iff {c : ℝ} {x : ι → E} :
    c ≤ minSignSumNorm x ↔ ∀ ε : ι → ℤˣ, c ≤ ‖∑ i, ε i • x i‖ := by
  classical
  rw [minSignSumNorm_def, Finset.le_inf'_iff]
  simp

/-- The minimum sign-sum norm of a finite family is nonnegative. -/
theorem minSignSumNorm_nonneg (x : ι → E) : 0 ≤ minSignSumNorm x :=
  le_minSignSumNorm_iff.2 fun _ ↦ norm_nonneg _

/-- The zero family has minimum sign-sum norm zero. -/
@[simp, grind =]
theorem minSignSumNorm_zero : minSignSumNorm (0 : ι → E) = 0 :=
  le_antisymm (by simpa using minSignSumNorm_le_norm_sum (0 : ι → E) 1) (minSignSumNorm_nonneg _)

/-- Over an empty index type, the minimum sign-sum norm vanishes. -/
@[simp, grind =]
theorem minSignSumNorm_of_isEmpty [IsEmpty ι] (x : ι → E) : minSignSumNorm x = 0 := by
  rw [Subsingleton.elim x 0, minSignSumNorm_zero]

private lemma minSignSumNorm_le_comp_equiv (e : κ ≃ ι) (x : ι → E) :
    minSignSumNorm x ≤ minSignSumNorm (x ∘ e) := by
  refine le_minSignSumNorm_iff.2 fun δ ↦ ?_
  have hsum : ∑ k : κ, δ k • x (e k) = ∑ i : ι, δ (e.symm i) • x i := by
    rw [← e.sum_comp (fun i ↦ δ (e.symm i) • x i)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  exact (minSignSumNorm_le_norm_sum x fun i ↦ δ (e.symm i)).trans_eq (congrArg norm hsum.symm)

/-- Reindexing a finite family along an equivalence preserves `minSignSumNorm`. -/
theorem minSignSumNorm_comp_equiv (e : κ ≃ ι) (x : ι → E) :
    minSignSumNorm (x ∘ e) = minSignSumNorm x := by
  refine le_antisymm ?_ (minSignSumNorm_le_comp_equiv e x)
  have h := minSignSumNorm_le_comp_equiv e.symm (x ∘ e)
  have hcomp : (x ∘ e) ∘ e.symm = x := by ext i; simp
  rwa [hcomp] at h

/-- The minimum sign-sum norm is bounded above by the Rademacher second moment
`TauCeti.rademacherSecondMoment x`. -/
theorem minSignSumNorm_le_rademacherSecondMoment [DecidableEq ι] (x : ι → E) :
    minSignSumNorm x ≤ TauCeti.rademacherSecondMoment x := by
  refine (sq_le_sq₀ (minSignSumNorm_nonneg x)
    (TauCeti.rademacherSecondMoment_nonneg x)).1 ?_
  rw [TauCeti.rademacherSecondMoment_sq]
  exact Finset.le_expect Finset.univ_nonempty fun ε _ ↦
    pow_le_pow_left₀ (minSignSumNorm_nonneg x) (minSignSumNorm_le_norm_sum x ε) 2

/-- The minimum sign-sum norm is bounded above by the sum of the member norms. -/
theorem minSignSumNorm_le_sum_norm (x : ι → E) :
    minSignSumNorm x ≤ ∑ i, ‖x i‖ :=
  (minSignSumNorm_le_norm_sum x 1).trans (by simpa using norm_sum_le Finset.univ x)

end MinSignSumNorm

/-! ### Pisier infratype and B-convexity -/

section Defs

/-- A seminormed abelian group `E` has *Pisier infratype `p` with constant `C`* if `0 < C` and
every nonempty finite family `x : Fin n → E` (`0 < n`) admits a sign cancellation bound
`minSignSumNorm x ≤ C * (∑ i, ‖x i‖ ^ p) ^ (1 / p)`. -/
def HasInfratypeWith (E : Type*) [SeminormedAddCommGroup E] (p C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : Fin n → E,
    minSignSumNorm x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)

/-- Definitional expansion of `PaperLib.Infratype.HasInfratypeWith`. -/
theorem hasInfratypeWith_def (E : Type*) [SeminormedAddCommGroup E] (p C : ℝ) :
    HasInfratypeWith E p C ↔
      0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : Fin n → E,
        minSignSumNorm x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) :=
  Iff.rfl

/-- Characterization of `PaperLib.Infratype.HasInfratypeWith` in terms of `0 < C` and finite
families indexed by `Fin n` (`0 < n`). -/
@[grind =]
theorem hasInfratypeWith_iff {E : Type*} [SeminormedAddCommGroup E] {p C : ℝ} :
    HasInfratypeWith E p C ↔
      0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ x : Fin n → E,
        minSignSumNorm x ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) :=
  Iff.rfl

/-- A seminormed abelian group `E` has *Pisier infratype `p`* if it has infratype `p` with some
positive constant `C`. -/
def HasInfratype (E : Type*) [SeminormedAddCommGroup E] (p : ℝ) : Prop :=
  ∃ C : ℝ, HasInfratypeWith E p C

/-- Definitional expansion of `PaperLib.Infratype.HasInfratype`. -/
theorem hasInfratype_def (E : Type*) [SeminormedAddCommGroup E] (p : ℝ) :
    HasInfratype E p ↔ ∃ C : ℝ, HasInfratypeWith E p C :=
  Iff.rfl

/-- Existential characterization of `PaperLib.Infratype.HasInfratype`. -/
@[grind =]
theorem hasInfratype_iff {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} :
    HasInfratype E p ↔ ∃ C : ℝ, HasInfratypeWith E p C :=
  Iff.rfl

/-- A seminormed abelian group `E` has *nontrivial Pisier infratype* if there exists an exponent
`p > 1` such that `E` has infratype `p`. -/
def HasNontrivialInfratype (E : Type*) [SeminormedAddCommGroup E] : Prop :=
  ∃ p : ℝ, 1 < p ∧ HasInfratype E p

/-- Definitional expansion of `PaperLib.Infratype.HasNontrivialInfratype`. -/
theorem hasNontrivialInfratype_def (E : Type*) [SeminormedAddCommGroup E] :
    HasNontrivialInfratype E ↔ ∃ p : ℝ, 1 < p ∧ HasInfratype E p :=
  Iff.rfl

/-- Existential characterization of `PaperLib.Infratype.HasNontrivialInfratype`. -/
@[grind =]
theorem hasNontrivialInfratype_iff {E : Type*} [SeminormedAddCommGroup E] :
    HasNontrivialInfratype E ↔ ∃ p : ℝ, 1 < p ∧ HasInfratype E p :=
  Iff.rfl

/-- A normed `𝕜`-space `E` is *B-convex* if the sequence space `lp (fun _ : ℕ ↦ 𝕜) 1` is not
finitely representable in `E`. -/
def IsBConvex (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop :=
  ¬ TauCeti.FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) E

/-- Definitional expansion of `PaperLib.Infratype.IsBConvex`. -/
theorem isBConvex_def (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsBConvex 𝕜 E ↔ ¬ TauCeti.FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) E :=
  Iff.rfl

/-- Characterization of `PaperLib.Infratype.IsBConvex` as negated finite representability of
`lp (fun _ : ℕ ↦ 𝕜) 1`. -/
@[grind =]
theorem isBConvex_iff {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    IsBConvex 𝕜 E ↔ ¬ TauCeti.FinitelyRepresentable 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) E :=
  Iff.rfl

/-- An infratype constant `C` witnessing `HasInfratypeWith E p C` is strictly positive. -/
theorem HasInfratypeWith.pos {E : Type*} [SeminormedAddCommGroup E] {p C : ℝ}
    (h : HasInfratypeWith E p C) : 0 < C :=
  h.1

/-- `HasInfratypeWith E p C` implies `HasInfratype E p`. -/
theorem HasInfratypeWith.hasInfratype {E : Type*} [SeminormedAddCommGroup E] {p C : ℝ}
    (h : HasInfratypeWith E p C) : HasInfratype E p :=
  ⟨C, h⟩

/-- When `0 < p`, the infratype-`p` inequality holds for families indexed by any finite type `ι`
(including empty index types). -/
theorem HasInfratypeWith.minSignSumNorm_le {E : Type*} [SeminormedAddCommGroup E] {p C : ℝ}
    (h : HasInfratypeWith E p C) (hp : 0 < p) {ι : Type*} [Fintype ι] (x : ι → E) :
    minSignSumNorm x ≤ C * (∑ i : ι, ‖x i‖ ^ p) ^ (1 / p) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [minSignSumNorm_of_isEmpty, Finset.univ_eq_empty, Finset.sum_empty,
      Real.zero_rpow (one_div_ne_zero hp.ne'), mul_zero]
  · let e := Fintype.equivFin ι
    have hx := h.2 (Fintype.card ι) Fintype.card_pos (x ∘ e.symm)
    rw [minSignSumNorm_comp_equiv] at hx
    refine hx.trans_eq ?_
    congr 2
    exact Fintype.sum_equiv e.symm (fun j ↦ ‖x (e.symm j)‖ ^ p) (fun i ↦ ‖x i‖ ^ p) fun _ ↦ rfl

/-- When `0 < p` and `HasInfratypeWith E p C`, every finite family `x : ι → E` admits a sign tuple
`ε : ι → ℤˣ` with `‖∑ i, ε i • x i‖ ≤ C * (∑ i, ‖x i‖ ^ p) ^ (1 / p)`. -/
theorem HasInfratypeWith.exists_units_norm_sum_le {E : Type*} [SeminormedAddCommGroup E]
    {p C : ℝ} (h : HasInfratypeWith E p C) (hp : 0 < p) {ι : Type*} [Fintype ι] (x : ι → E) :
    ∃ ε : ι → ℤˣ, ‖∑ i, ε i • x i‖ ≤ C * (∑ i : ι, ‖x i‖ ^ p) ^ (1 / p) := by
  obtain ⟨ε, hε⟩ := exists_units_norm_sum_eq_minSignSumNorm x
  exact ⟨ε, hε.trans_le (h.minSignSumNorm_le hp x)⟩

end Defs

/-! ### Trivial infratype 1 and monotonicity -/

section Monotonicity

/-- Every seminormed abelian group has trivial Pisier infratype `1` with constant `1`. -/
theorem hasInfratypeWith_one (E : Type*) [SeminormedAddCommGroup E] : HasInfratypeWith E 1 1 :=
  ⟨zero_lt_one, fun _ _ x ↦ by simpa using minSignSumNorm_le_sum_norm x⟩

/-- Every seminormed abelian group has Pisier infratype `1`. -/
theorem hasInfratype_one (E : Type*) [SeminormedAddCommGroup E] : HasInfratype E 1 :=
  ⟨1, hasInfratypeWith_one E⟩

/-- Enlarging the constant from `C` to `C' ≥ C` preserves `HasInfratypeWith`. -/
theorem HasInfratypeWith.mono_const {E : Type*} [SeminormedAddCommGroup E] {p C C' : ℝ}
    (h : HasInfratypeWith E p C) (hC : C ≤ C') : HasInfratypeWith E p C' :=
  ⟨h.pos.trans_le hC, fun n hn x ↦ (h.2 n hn x).trans <|
    mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)⟩

/-- **Exponent monotonicity of `HasInfratypeWith`.** If `0 < q ≤ p` and `E` has infratype `p` with
constant `C`, then `E` has infratype `q` with the same constant `C`. -/
theorem HasInfratypeWith.mono_exponent {E : Type*} [SeminormedAddCommGroup E] {p q C : ℝ}
    (h : HasInfratypeWith E p C) (hq : 0 < q) (hqp : q ≤ p) : HasInfratypeWith E q C := by
  have hp : 0 < p := hq.trans_le hqp
  refine ⟨h.pos, fun n hn x ↦ (h.2 n hn x).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)⟩
  set S : ℝ := (∑ i : Fin n, ‖x i‖ ^ q) ^ (1 / q)
  have hsum_q_nn : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ q :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hS_nn : 0 ≤ S := Real.rpow_nonneg hsum_q_nn _
  have hS_pow : S ^ q = ∑ i : Fin n, ‖x i‖ ^ q := by
    rw [← Real.rpow_mul hsum_q_nn, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hcoord (i : Fin n) : ‖x i‖ ≤ S :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) hS_nn hq).1 <|
      hS_pow.symm ▸ Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.mem_univ i)
  have hsplit (t : ℝ) (ht : 0 ≤ t) : t ^ p = t ^ (p - q) * t ^ q := by
    rw [← Real.rpow_add' ht (by rw [sub_add_cancel]; exact hp.ne'), sub_add_cancel]
  have hsum_p_le : ∑ i : Fin n, ‖x i‖ ^ p ≤ S ^ p := by
    calc ∑ i : Fin n, ‖x i‖ ^ p
        = ∑ i : Fin n, ‖x i‖ ^ (p - q) * ‖x i‖ ^ q :=
          Finset.sum_congr rfl fun i _ ↦ hsplit _ (norm_nonneg _)
      _ ≤ ∑ i : Fin n, S ^ (p - q) * ‖x i‖ ^ q :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hcoord i) (sub_nonneg.2 hqp))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = S ^ p := by rw [← Finset.mul_sum, ← hS_pow, ← hsplit S hS_nn]
  calc (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)
      ≤ (S ^ p) ^ (1 / p) := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        hsum_p_le (one_div_nonneg.2 hp.le)
    _ = S := by rw [← Real.rpow_mul hS_nn, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Exponent monotonicity of `HasInfratype`.** If `0 < q ≤ p` and `E` has infratype `p`, then
`E` has infratype `q`. -/
theorem HasInfratype.mono_exponent {E : Type*} [SeminormedAddCommGroup E] {p q : ℝ}
    (h : HasInfratype E p) (hq : 0 < q) (hqp : q ≤ p) : HasInfratype E q :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.mono_exponent hq hqp⟩

end Monotonicity

/-! ### Isometric and isomorphic invariance -/

section Invariance

private lemma minSignSumNorm_le_mul_map {ι E F 𝓕 : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [FunLike 𝓕 E F]
    [AddMonoidHomClass 𝓕 E F] (f : 𝓕) {K : ℝ}
    (hK : ∀ x, ‖x‖ ≤ K * ‖f x‖) (x : ι → E) :
    minSignSumNorm x ≤ K * minSignSumNorm (fun i ↦ f (x i)) := by
  obtain ⟨ε, hε⟩ := exists_units_norm_sum_eq_minSignSumNorm (fun i ↦ f (x i))
  calc minSignSumNorm x
      ≤ ‖∑ i, ε i • x i‖ := minSignSumNorm_le_norm_sum x ε
    _ ≤ K * ‖f (∑ i, ε i • x i)‖ := hK _
    _ = K * ‖∑ i, ε i • f (x i)‖ := by simp [map_sum, Units.smul_def, map_zsmul]
    _ = K * minSignSumNorm (fun i ↦ f (x i)) := by rw [hε]

/-- `HasInfratypeWith` pulls back along a linear isometry with the same constant `C`. -/
theorem HasInfratypeWith.of_linearIsometry {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
    {p C : ℝ} (h : HasInfratypeWith F p C) (f : E →ₗᵢ[R] F) :
    HasInfratypeWith E p C := by
  refine ⟨h.pos, fun n hn x ↦ ?_⟩
  have hmin := minSignSumNorm_le_mul_map f (K := 1) (fun v ↦ by simp) x
  rw [one_mul] at hmin
  refine hmin.trans ((h.2 n hn (fun i ↦ f (x i))).trans_eq ?_)
  simp [f.norm_map]

/-- `HasInfratype` pulls back along a linear isometry. -/
theorem HasInfratype.of_linearIsometry {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
    {p : ℝ} (h : HasInfratype F p) (f : E →ₗᵢ[R] F) :
    HasInfratype E p :=
  let ⟨C, hC⟩ := h
  ⟨C, hC.of_linearIsometry f⟩

/-- `HasNontrivialInfratype` pulls back along a linear isometry. -/
theorem HasNontrivialInfratype.of_linearIsometry {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
    (h : HasNontrivialInfratype F) (f : E →ₗᵢ[R] F) :
    HasNontrivialInfratype E :=
  let ⟨p, hp, hpF⟩ := h
  ⟨p, hp, hpF.of_linearIsometry f⟩

/-- For `0 < p`, `HasInfratypeWith` pulls back along a topological linear equivalence
`T : E ≃L[𝕜] F`, scaling the constant by `max ‖T⁻¹‖ 1` and `max ‖T‖ 1`. -/
theorem HasInfratypeWith.of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {p C : ℝ} (h : HasInfratypeWith F p C) (hp : 0 < p) (T : E ≃L[𝕜] F) :
    HasInfratypeWith E p (max ‖(T.symm : F →L[𝕜] E)‖ 1 * C * max ‖(T : E →L[𝕜] F)‖ 1) := by
  set K : ℝ := max ‖(T.symm : F →L[𝕜] E)‖ 1
  set M : ℝ := max ‖(T : E →L[𝕜] F)‖ 1
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨mul_pos (mul_pos hK_pos h.pos) hM_pos, fun n hn x ↦ ?_⟩
  have hlow (v : E) : ‖v‖ ≤ K * ‖T v‖ := by
    calc ‖v‖ = ‖(T.symm : F →L[𝕜] E) (T v)‖ := by simp
      _ ≤ ‖(T.symm : F →L[𝕜] E)‖ * ‖T v‖ := (T.symm : F →L[𝕜] E).le_opNorm (T v)
      _ ≤ K * ‖T v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hup (v : E) : ‖T v‖ ≤ M * ‖v‖ :=
    ((T : E →L[𝕜] F).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsum_T : (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p) ≤
      M * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖x i‖ ^ p :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p)
        ≤ (∑ i : Fin n, (M * ‖x i‖) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hup (x i)) hp.le)
            (one_div_nonneg.2 hp.le)
      _ = (M ^ p * ∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
          simp_rw [Real.mul_rpow hM_pos.le (norm_nonneg _), ← Finset.mul_sum]
      _ = M * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM_pos.le _) hsum_nn,
            ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  calc minSignSumNorm x
      ≤ K * minSignSumNorm (fun i ↦ T (x i)) := minSignSumNorm_le_mul_map T hlow x
    _ ≤ K * (C * (∑ i : Fin n, ‖T (x i)‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left (h.2 n hn _) hK_pos.le
    _ ≤ K * (C * (M * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_T h.pos.le) hK_pos.le
    _ = (K * C * M) * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by ring

/-- For `0 < p`, Pisier infratype `p` is invariant under topological linear equivalences. -/
theorem hasInfratype_iff_of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (T : E ≃L[𝕜] F) {p : ℝ} (hp : 0 < p) :
    HasInfratype E p ↔ HasInfratype F p :=
  ⟨fun ⟨_, hC⟩ ↦ ⟨_, hC.of_continuousLinearEquiv hp T.symm⟩,
   fun ⟨_, hC⟩ ↦ ⟨_, hC.of_continuousLinearEquiv hp T⟩⟩

/-- Nontrivial Pisier infratype is invariant under topological linear equivalences. -/
theorem hasNontrivialInfratype_iff_of_continuousLinearEquiv {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (T : E ≃L[𝕜] F) :
    HasNontrivialInfratype E ↔ HasNontrivialInfratype F :=
  ⟨fun ⟨p, hp, hpE⟩ ↦ ⟨p, hp, (hasInfratype_iff_of_continuousLinearEquiv T (zero_lt_one.trans hp)).1
      hpE⟩,
   fun ⟨p, hp, hpF⟩ ↦ ⟨p, hp, (hasInfratype_iff_of_continuousLinearEquiv T (zero_lt_one.trans hp)).2
      hpF⟩⟩

end Invariance

/-! ### Inheritance from Rademacher type, Hilbert spaces, and finite-dimensional spaces -/

section TypeInheritance

private lemma minSignSumNorm_le_of_hasType {E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    {C₀ : ℝ≥0} (h : TauCeti.HasType E (ENNReal.ofReal p) C₀) (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) :
    minSignSumNorm x ≤ (C₀ : ℝ) * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp
  calc minSignSumNorm x
      ≤ TauCeti.rademacherSecondMoment x := minSignSumNorm_le_rademacherSecondMoment x
    _ ≤ (C₀ : ℝ) * ‖WithLp.toLp (ENNReal.ofReal p) x‖ := TauCeti.hasType_iff.1 h n x
    _ = (C₀ : ℝ) * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := by
        rw [PiLp.norm_eq_sum hp_pos, hp_toReal]

/-- If `0 < p`, `0 < C₀`, and `E` has Rademacher type `ENNReal.ofReal p` with constant `C₀`, then
`E` has Pisier infratype `p` with the same constant `C₀`. -/
theorem HasType.hasInfratypeWith_of_pos {E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    {C₀ : ℝ≥0} (h : TauCeti.HasType E (ENNReal.ofReal p) C₀) (hp : 0 < p) (hC₀ : 0 < C₀) :
    HasInfratypeWith E p C₀ :=
  ⟨NNReal.coe_pos.2 hC₀, fun _ _ x ↦ minSignSumNorm_le_of_hasType h hp x⟩

/-- If `0 < p` and `E` has Rademacher type `ENNReal.ofReal p` with constant `C₀`, then `E` has
Pisier infratype `p` with positive constant `max (C₀ : ℝ) 1`. -/
theorem HasType.hasInfratypeWith {E : Type*} [SeminormedAddCommGroup E] {p : ℝ}
    {C₀ : ℝ≥0} (h : TauCeti.HasType E (ENNReal.ofReal p) C₀) (hp : 0 < p) :
    HasInfratypeWith E p (max (C₀ : ℝ) 1) :=
  ⟨zero_lt_one.trans_le (le_max_right _ _), fun _ _ x ↦
    (minSignSumNorm_le_of_hasType h hp x).trans <|
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)⟩

/-- Rademacher type `ENNReal.ofReal p` (`0 < p`) implies Pisier infratype `p`. -/
theorem HasType.hasInfratype {E : Type*} [SeminormedAddCommGroup E] {p : ℝ} {C₀ : ℝ≥0}
    (h : TauCeti.HasType E (ENNReal.ofReal p) C₀) (hp : 0 < p) :
    HasInfratype E p :=
  ⟨max (C₀ : ℝ) 1, HasType.hasInfratypeWith h hp⟩

/-- Every inner product space over `ℝ` or `ℂ` has Pisier infratype `2` with constant `1`. -/
theorem hasInfratypeWith_two_of_innerProductSpace (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : HasInfratypeWith E 2 1 := by
  have htype : TauCeti.HasType E (ENNReal.ofReal 2) 1 := by
    simpa using TauCeti.hasType_two_of_innerProductSpace 𝕜 E
  simpa using HasType.hasInfratypeWith_of_pos htype zero_lt_two zero_lt_one

/-- Every inner product space over `ℝ` or `ℂ` has Pisier infratype `2`. -/
theorem hasInfratype_two_of_innerProductSpace (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : HasInfratype E 2 :=
  ⟨1, hasInfratypeWith_two_of_innerProductSpace 𝕜 E⟩

/-- Every inner product space over `ℝ` or `ℂ` has nontrivial Pisier infratype. -/
theorem hasNontrivialInfratype_of_innerProductSpace (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : HasNontrivialInfratype E :=
  ⟨2, one_lt_two, hasInfratype_two_of_innerProductSpace 𝕜 E⟩

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has Pisier infratype `2`. -/
theorem hasInfratype_two_of_finiteDimensional (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] : HasInfratype E 2 := by
  let b := Module.finBasis 𝕜 E
  let eₗ : E ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 𝕜 (Fin (Module.finrank 𝕜 E) → 𝕜)).symm
  exact (hasInfratype_iff_of_continuousLinearEquiv eₗ.toContinuousLinearEquiv zero_lt_two).2
    (hasInfratype_two_of_innerProductSpace 𝕜 _)

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has nontrivial Pisier infratype. -/
theorem hasNontrivialInfratype_of_finiteDimensional (𝕜 E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    HasNontrivialInfratype E :=
  ⟨2, one_lt_two, hasInfratype_two_of_finiteDimensional 𝕜 E⟩

end TypeInheritance

/-! ### Quantitative $\ell^1_n$ obstruction, B-convexity, and failure on $\ell^1$ -/

section L1Obstruction

private lemma memℓp_lpOneFinEmbed {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (x : PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    Memℓp (fun k : ℕ ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) 1 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
  have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
  simp [hnot]

private def lpOneFinEmbed (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 where
  toFun x := ⟨fun k ↦ if hk : k < n then x.ofLp ⟨k, hk⟩ else 0, memℓp_lpOneFinEmbed x⟩
  map_add' x y := by
    ext k
    change (if hk : k < n then (x + y).ofLp ⟨k, hk⟩ else 0) =
      (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0) + (if hk : k < n then y.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext k
    change (if hk : k < n then (c • x).ofLp ⟨k, hk⟩ else 0) =
      c • (if hk : k < n then x.ofLp ⟨k, hk⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal), PiLp.norm_eq_of_L1]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ ?_, ← Fin.sum_univ_eq_sum_range _ n]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    · have hnot : ¬ k < n := by simpa [Finset.mem_range] using hk
      simp [hnot]

/-- **Quantitative $\ell^1_n$ distortion obstruction under infratype `p > 1`.** Over `ℝ` or `ℂ`,
if `E` has infratype `p > 1` with constant `C` and `T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] E`
(`0 < n`, `0 < ε < 1`) satisfies `(1 - ε) * ‖a‖ ≤ ‖T a‖ ≤ (1 + ε) * ‖a‖` for all `a`, then
`(1 - ε) * n ≤ C * (1 + ε) * n ^ (1 / p)`. -/
theorem HasInfratypeWith.one_sub_mul_nat_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p C : ℝ} (h : HasInfratypeWith E p C) (hp : 1 < p) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] E)
    (hT : ∀ a, (1 - ε) * ‖a‖ ≤ ‖T a‖ ∧ ‖T a‖ ≤ (1 + ε) * ‖a‖) :
    (1 - ε) * (n : ℝ) ≤ C * (1 + ε) * (n : ℝ) ^ (1 / p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have h1ε_nn : 0 ≤ 1 + ε := by linarith [hε₀]
  have h1mε_nn : 0 ≤ 1 - ε := by linarith [hε₁]
  let e : Fin n → PiLp 1 (fun _ : Fin n ↦ 𝕜) := fun i ↦ PiLp.single 1 i (1 : 𝕜)
  let x : Fin n → E := fun i ↦ T (e i)
  have hlow : (1 - ε) * (n : ℝ) ≤ minSignSumNorm x := by
    refine le_minSignSumNorm_iff.2 fun δ ↦ ?_
    let a : PiLp 1 (fun _ : Fin n ↦ 𝕜) := WithLp.toLp 1 (fun j : Fin n ↦ ((δ j : ℤ) : 𝕜))
    have ha_sum : ∑ i : Fin n, δ i • e i = a := by
      ext j
      change (∑ i : Fin n, δ i • e i).ofLp j = ((δ j : ℤ) : 𝕜)
      have hcoord : (∑ i : Fin n, δ i • e i).ofLp j = ∑ i : Fin n, δ i • (e i).ofLp j := by
        simp [Units.smul_def]
      rw [hcoord]
      simp [e, Units.smul_def]
    have ha_norm : (n : ℝ) ≤ ‖a‖ := by
      rw [PiLp.norm_eq_of_L1]
      have hunit (j : Fin n) : (1 : ℝ) ≤ ‖a j‖ := by
        change (1 : ℝ) ≤ ‖((δ j : ℤ) : 𝕜)‖
        rcases Int.units_eq_one_or (δ j) with hδ | hδ <;> simp [hδ]
      simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hunit j
    have hTa : T a = ∑ i : Fin n, δ i • x i := by
      rw [← ha_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [x, Units.smul_def, map_zsmul]
    calc (1 - ε) * (n : ℝ)
        ≤ (1 - ε) * ‖a‖ := mul_le_mul_of_nonneg_left ha_norm h1mε_nn
      _ ≤ ‖T a‖ := (hT a).1
      _ = ‖∑ i : Fin n, δ i • x i‖ := by rw [hTa]
  have hxi_le (i : Fin n) : ‖x i‖ ≤ 1 + ε := by
    have hei : ‖e i‖ = 1 := by simp [e]
    simpa [x, hei] using (hT (e i)).2
  have hsum_x : (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) ≤ (1 + ε) * (n : ℝ) ^ (1 / p) := by
    calc (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p)
        ≤ (∑ _ : Fin n, (1 + ε) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hxi_le i) hp₀.le)
            (one_div_nonneg.2 hp₀.le)
      _ = ((n : ℝ) * (1 + ε) ^ p) ^ (1 / p) := by simp
      _ = (n : ℝ) ^ (1 / p) * ((1 + ε) ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg n) (Real.rpow_nonneg h1ε_nn _)
      _ = (1 + ε) * (n : ℝ) ^ (1 / p) := by
          rw [← Real.rpow_mul h1ε_nn, mul_one_div_cancel hp₀.ne', Real.rpow_one, mul_comm]
  calc (1 - ε) * (n : ℝ)
      ≤ minSignSumNorm x := hlow
    _ ≤ C * (∑ i : Fin n, ‖x i‖ ^ p) ^ (1 / p) := h.2 n hn x
    _ ≤ C * ((1 + ε) * (n : ℝ) ^ (1 / p)) := mul_le_mul_of_nonneg_left hsum_x h.pos.le
    _ = C * (1 + ε) * (n : ℝ) ^ (1 / p) := by ring

/-- Every normed space over `ℝ` or `ℂ` having Pisier infratype `p > 1` is B-convex. -/
theorem HasInfratype.isBConvex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ} (h : HasInfratype E p) (hp : 1 < p) :
    IsBConvex 𝕜 E := by
  obtain ⟨C, hC⟩ := h
  rw [isBConvex_iff]
  intro hFR
  have hexp : (1 : ℝ) ≤ 1 / p :=
    TauCeti.le_of_forall_rpow_le_mul_rpow (C := 3 * C) fun m ↦ by
      let j := lpOneFinEmbed 𝕜 (m + 1)
      let S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) := LinearMap.range j.toLinearMap
      have hS : FiniteDimensional 𝕜 S := LinearMap.finiteDimensional_range j.toLinearMap
      obtain ⟨T₀, hT₀⟩ := hFR.exists_continuousLinearMap S (ε := 1 / 2) (by norm_num)
      let jR : PiLp 1 (fun _ : Fin (m + 1) ↦ 𝕜) →L[𝕜] S :=
        j.toContinuousLinearMap.codRestrict S fun a ↦ LinearMap.mem_range_self _ a
      have hT : ∀ a, (1 - 1 / 2) * ‖a‖ ≤ ‖(T₀.comp jR) a‖ ∧
          ‖(T₀.comp jR) a‖ ≤ (1 + 1 / 2) * ‖a‖ := fun a ↦ by
        have hja : ‖jR a‖ = ‖a‖ := j.norm_map a
        simpa [ContinuousLinearMap.comp_apply, hja] using hT₀ (jR a)
      have hbound := hC.one_sub_mul_nat_le hp (Nat.succ_pos m)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (T₀.comp jR) hT
      rw [Real.rpow_one]
      push_cast at hbound
      linarith
  have hp_le : p ≤ 1 := by
    have := (le_div_iff₀ (zero_lt_one.trans hp)).1 hexp
    linarith
  exact not_lt_of_ge hp_le hp

/-- Every normed space over `ℝ` or `ℂ` having nontrivial Pisier infratype is B-convex. -/
theorem HasNontrivialInfratype.isBConvex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (h : HasNontrivialInfratype E) : IsBConvex 𝕜 E :=
  let ⟨_, hp, hpE⟩ := h
  hpE.isBConvex hp

/-- Every inner product space over `ℝ` or `ℂ` is B-convex. -/
theorem isBConvex_of_innerProductSpace (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] : IsBConvex 𝕜 E :=
  (hasNontrivialInfratype_of_innerProductSpace 𝕜 E).isBConvex

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` is B-convex. -/
theorem isBConvex_of_finiteDimensional (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] : IsBConvex 𝕜 E :=
  isBConvex_iff.2 TauCeti.not_finitelyRepresentable_lp_of_finiteDimensional

/-- The sequence space `lp (fun _ : ℕ ↦ 𝕜) 1` is not B-convex over any normed field `𝕜`. -/
theorem not_isBConvex_lp_one {𝕜 : Type*} [NormedField 𝕜] :
    ¬ IsBConvex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  fun h ↦ h (TauCeti.FinitelyRepresentable.refl 𝕜 _)

/-- For every `p > 1`, the sequence space `lp (fun _ : ℕ ↦ 𝕜) 1` over `ℝ` or `ℂ` does not have
Pisier infratype `p`. -/
theorem not_hasInfratype_lp_one {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp : 1 < p) :
    ¬ HasInfratype (lp (fun _ : ℕ ↦ 𝕜) 1) p :=
  fun h ↦ not_isBConvex_lp_one (h.isBConvex hp)

/-- The sequence space `lp (fun _ : ℕ ↦ 𝕜) 1` over `ℝ` or `ℂ` does not have nontrivial Pisier
infratype. -/
theorem not_hasNontrivialInfratype_lp_one {𝕜 : Type*} [RCLike 𝕜] :
    ¬ HasNontrivialInfratype (lp (fun _ : ℕ ↦ 𝕜) 1) :=
  fun h ↦ not_isBConvex_lp_one h.isBConvex

end L1Obstruction

/-! ### B-convexity permanence, Rademacher-type equivalence, and Beck's criterion -/

section BConvexTheory

/-- Every subsingleton normed space over `ℝ` or `ℂ` is B-convex. -/
theorem isBConvex_of_subsingleton (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Subsingleton E] : IsBConvex 𝕜 E :=
  isBConvex_of_finiteDimensional 𝕜 E

/-- B-convexity pulls back along linear isometries over any normed field `𝕜`. -/
theorem IsBConvex.of_linearIsometry {𝕜 E F : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (hF : IsBConvex 𝕜 F)
    (f : E →ₗᵢ[𝕜] F) : IsBConvex 𝕜 E :=
  fun hFR ↦ hF (hFR.trans f.finitelyRepresentable)

/-- B-convexity is inherited by linear subspaces over any normed field `𝕜`. -/
theorem IsBConvex.submodule {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (h : IsBConvex 𝕜 E) (S : Submodule 𝕜 E) : IsBConvex 𝕜 S :=
  h.of_linearIsometry S.subtypeₗᵢ

/-- Every B-convex normed space over `ℝ` or `ℂ` has nontrivial Rademacher type `p ∈ (1, 2]`. -/
theorem IsBConvex.exists_hasType {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (h : IsBConvex 𝕜 E) :
    ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, TauCeti.HasType E p C :=
  (TauCeti.exists_nontrivial_type_iff_not_finitelyRepresentable_lp_one (𝕜 := 𝕜) (X := E)).2
    (isBConvex_iff.1 h)

/-- Any normed space over `ℝ` or `ℂ` with Rademacher type `p ∈ (1, 2]` is B-convex. -/
theorem IsBConvex.of_hasType_gt_one {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hT : TauCeti.HasType E p C) : IsBConvex 𝕜 E :=
  isBConvex_iff.2 ((TauCeti.exists_nontrivial_type_iff_not_finitelyRepresentable_lp_one
    (𝕜 := 𝕜) (X := E)).1 ⟨p, hp1, hp2, C, hT⟩)

/-- A normed space over `ℝ` or `ℂ` is B-convex if and only if it has nontrivial Rademacher type
`p ∈ (1, 2]`. -/
theorem isBConvex_iff_exists_hasType {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :
    IsBConvex 𝕜 E ↔ ∃ p : ℝ≥0∞, 1 < p ∧ p ≤ 2 ∧ ∃ C : ℝ≥0, TauCeti.HasType E p C :=
  ⟨IsBConvex.exists_hasType, fun ⟨_, hp1, hp2, _, hT⟩ ↦ IsBConvex.of_hasType_gt_one hp1 hp2 hT⟩

/-- A normed space over `ℝ` or `ℂ` is B-convex if and only if its Rademacher type index exceeds
`1`. -/
theorem isBConvex_iff_one_lt_typeIndex {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : IsBConvex 𝕜 E ↔ 1 < TauCeti.typeIndex E :=
  isBConvex_iff_exists_hasType.trans TauCeti.one_lt_typeIndex_iff.symm

/-- B-convexity pulls back across continuous linear equivalences over `ℝ` or `ℂ`. -/
theorem IsBConvex.of_continuousLinearEquiv {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hF : IsBConvex 𝕜 F) (U : E ≃L[𝕜] F) : IsBConvex 𝕜 E := by
  obtain ⟨p, hp1, hp2, C, hT⟩ := hF.exists_hasType
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  exact IsBConvex.of_hasType_gt_one hp1 hp2 (hT.of_continuousLinearEquiv U)

/-- B-convexity is invariant under continuous linear equivalences over `ℝ` or `ℂ`. -/
theorem isBConvex_iff_of_continuousLinearEquiv {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (U : E ≃L[𝕜] F) :
    IsBConvex 𝕜 E ↔ IsBConvex 𝕜 F :=
  ⟨fun hE ↦ hE.of_continuousLinearEquiv U.symm, fun hF ↦ hF.of_continuousLinearEquiv U⟩

private lemma abs_unit_int_cast (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma unit_smul_eq_cast (u : ℤˣ) {M : Type*} [AddCommGroup M] [Module ℝ M] (v : M) :
    u • v = ((u : ℤ) : ℝ) • v := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

private lemma piLp_one_unit_signs_norm {k : ℕ} (θ : Fin k → ℤˣ) :
    ‖∑ i : Fin k, θ i • (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin k ↦ ℝ))‖ = (k : ℝ) := by
  rw [PiLp.norm_eq_of_L1]
  have hcoord (j : Fin k) :
      ‖(∑ i : Fin k, θ i • (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin k ↦ ℝ))).ofLp j‖ =
        1 := by
    have hval :
        (∑ i : Fin k, θ i • (PiLp.single 1 i (1 : ℝ) : PiLp 1 (fun _ : Fin k ↦ ℝ))).ofLp j =
          ((θ j : ℤ) : ℝ) := by
      simp_rw [unit_smul_eq_cast, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply]
      simp
    rw [hval, Real.norm_eq_abs, abs_unit_int_cast]
  exact (Finset.sum_congr rfl fun j _ ↦ hcoord j).trans (by simp)

private lemma one_sub_lt_div_of_min {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 3) :
    1 - ε < (1 - δ) / (1 + δ) := by
  have hpos : 0 < 1 + δ := by linarith
  rw [lt_div_iff₀ hpos]
  nlinarith

private lemma exists_piLp_one_embedding_of_not_beck {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (hnot : ¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin k → E, (∀ i, ‖x i‖ ≤ 1) →
      ∃ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ≤ (k : ℝ) * (1 - ε))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : PiLp 1 (fun _ : Fin n ↦ ℝ) →L[ℝ] E,
      ∀ z, (1 - ε) * ‖z‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ (1 + ε) * ‖z‖ := by
  classical
  have hnt : Nontrivial E := by
    by_contra hss
    rw [not_nontrivial_iff_subsingleton] at hss
    exact hnot ⟨2, le_rfl, 1 / 2, by norm_num, fun _ _ ↦ ⟨fun _ ↦ 1, by
      rw [Subsingleton.elim (∑ _, _) (0 : E), norm_zero]; norm_num⟩⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    refine ⟨0, fun z ↦ by simp [Subsingleton.elim z 0]⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u : E := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let L : PiLp 1 (fun _ : Fin 1 ↦ ℝ) →ₗ[ℝ] E :=
      { toFun := fun z ↦ z 0 • u
        map_add' := fun z w ↦ by simp [add_smul]
        map_smul' := fun c z ↦ by simp [smul_smul] }
    have hnorm (z : PiLp 1 (fun _ : Fin 1 ↦ ℝ)) : ‖L z‖ = ‖z‖ := by
      change ‖z 0 • u‖ = ‖z‖
      rw [norm_smul, hu, mul_one, PiLp.norm_eq_of_L1, Fin.sum_univ_one]
    refine ⟨L.mkContinuous 1 fun z ↦ by rw [one_mul]; exact (hnorm z).le, fun z ↦ ?_⟩
    change (1 - ε) * ‖z‖ ≤ ‖L z‖ ∧ ‖L z‖ ≤ (1 + ε) * ‖z‖
    rw [hnorm z]
    constructor <;> nlinarith [norm_nonneg z]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    set δ : ℝ := min (1 / 2) (ε / (n : ℝ))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hn_pos)
    have hnδ_le : (n : ℝ) * δ ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le).trans_eq
        (mul_div_cancel₀ _ hn_pos.ne')
    have hneg : ∀ (k : ℕ), 2 ≤ k → ∀ (r : ℝ), 0 < r →
        ∃ x : Fin k → E, (∀ i, ‖x i‖ ≤ 1) ∧
          ∀ θ : Fin k → ℤˣ, (k : ℝ) * (1 - r) < ‖∑ i, θ i • x i‖ := by
      simpa using hnot
    obtain ⟨x, hx_norm, hx_lb⟩ := hneg n hn2 δ hδ_pos
    let L : PiLp 1 (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] E :=
      { toFun := fun z ↦ ∑ i : Fin n, z i • x i
        map_add' := fun z w ↦ by simp only [PiLp.add_apply, add_smul, sum_add_distrib]
        map_smul' := fun c z ↦ by
          simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_sum, smul_smul] }
    have hL_le (z : PiLp 1 (fun _ : Fin n ↦ ℝ)) : ‖L z‖ ≤ ‖z‖ := by
      change ‖∑ i : Fin n, z i • x i‖ ≤ ‖z‖
      rw [PiLp.norm_eq_of_L1]
      calc ‖∑ i : Fin n, z i • x i‖ ≤ ∑ i : Fin n, ‖z i‖ * ‖x i‖ := by
            simpa only [norm_smul] using norm_sum_le univ (fun i : Fin n ↦ z i • x i)
        _ ≤ ∑ i : Fin n, ‖z i‖ := sum_le_sum fun i _ ↦
            mul_le_of_le_one_right (norm_nonneg _) (hx_norm i)
    refine ⟨L.mkContinuous 1 fun z ↦ by simpa [one_mul] using hL_le z, fun z ↦ ?_⟩
    change (1 - ε) * ‖z‖ ≤ ‖L z‖ ∧ ‖L z‖ ≤ (1 + ε) * ‖z‖
    refine ⟨?_, (hL_le z).trans (le_mul_of_one_le_left (norm_nonneg z) (by linarith))⟩
    have hne_fin : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    let a : Fin n → ℝ := fun i ↦ z i
    set M : ℝ := univ.sup' hne_fin fun i ↦ |a i|
    have hM_nonneg : 0 ≤ M :=
      le_trans (abs_nonneg _) (le_sup' (fun i ↦ |a i|) (mem_univ ⟨0, by omega⟩))
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · have ha0 : ∀ i : Fin n, z i = 0 := fun i ↦
        abs_eq_zero.1 (le_antisymm (hM0 ▸ le_sup' (fun j ↦ |a j|) (mem_univ i)) (abs_nonneg _))
      have hz0 : z = 0 := by ext i; exact ha0 i
      simp [hz0]
    · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' hne_fin fun i ↦ |a i|
      let θ : Fin n → ℤˣ := fun i ↦ if 0 ≤ a i then 1 else -1
      let y : Fin n → E := fun i ↦ θ i • x i
      let b : Fin n → ℝ := fun i ↦ |a i| / M
      have hb0 (i : Fin n) : 0 ≤ b i := div_nonneg (abs_nonneg _) hM_nonneg
      have hb1 (i : Fin n) : b i ≤ 1 :=
        (div_le_one hM_pos).2 (le_sup' (fun j ↦ |a j|) (mem_univ i))
      have hbi₀ : b i₀ = 1 := by dsimp [b]; rw [← hi₀, div_self hM_pos.ne']
      have hsum_b_ge_one : 1 ≤ ∑ i : Fin n, b i :=
        hbi₀ ▸ single_le_sum (fun i _ ↦ hb0 i) (mem_univ i₀)
      have hy_norm (i : Fin n) : ‖y i‖ ≤ 1 := by
        simpa [y, unit_smul_eq_cast, norm_smul, abs_unit_int_cast] using hx_norm i
      have hdiff_le :
          ‖∑ i : Fin n, y i - ∑ i : Fin n, b i • y i‖ ≤ (n : ℝ) - ∑ i : Fin n, b i := by
        rw [← sum_sub_distrib]
        calc ‖∑ i : Fin n, (y i - b i • y i)‖
            ≤ ∑ i : Fin n, ‖(1 - b i) • y i‖ := by
              refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ ↦ ?_)
              rw [sub_smul, one_smul]
          _ ≤ ∑ i : Fin n, (1 - b i) := sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hb1 i))]
              exact mul_le_of_le_one_right (sub_nonneg.2 (hb1 i)) (hy_norm i)
          _ = (n : ℝ) - ∑ i : Fin n, b i := by simp [sum_sub_distrib]
      have hy_lb : (n : ℝ) * (1 - δ) < ‖∑ i : Fin n, y i‖ := hx_lb θ
      have htri : ‖∑ i : Fin n, y i‖ ≤
          ‖∑ i : Fin n, b i • y i‖ + ‖∑ i : Fin n, y i - ∑ i : Fin n, b i • y i‖ := by
        simpa using norm_add_le (∑ i : Fin n, b i • y i)
          (∑ i : Fin n, y i - ∑ i : Fin n, b i • y i)
      have hscaled_lb : (1 - (n : ℝ) * δ) * (∑ i : Fin n, b i) ≤ ‖∑ i : Fin n, b i • y i‖ := by
        have hmul : (n : ℝ) * δ ≤ (n : ℝ) * δ * ∑ i : Fin n, b i :=
          le_mul_of_one_le_right (mul_nonneg hn_pos.le hδ_pos.le) hsum_b_ge_one
        linarith
      have hterm (i : Fin n) : a i • x i = (M * b i) • y i := by
        rw [show M * b i = |a i| from mul_div_cancel₀ _ hM_pos.ne']
        by_cases hai : 0 ≤ a i
        · simp [y, θ, hai, abs_of_nonneg hai]
        · push Not at hai
          simp [y, θ, not_le.2 hai, abs_of_neg hai, neg_smul]
      have hLz_eq : L z = M • ∑ i : Fin n, b i • y i := by
        change ∑ i : Fin n, a i • x i = M • ∑ i : Fin n, b i • y i
        simp_rw [hterm, smul_sum, smul_smul]
      have hnorm_z : ‖z‖ = M * ∑ i : Fin n, b i := by
        rw [PiLp.norm_eq_of_L1, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        exact (mul_div_cancel₀ _ hM_pos.ne').symm
      rw [hLz_eq, norm_smul, Real.norm_of_nonneg hM_pos.le, hnorm_z]
      calc (1 - ε) * (M * ∑ i : Fin n, b i)
          ≤ (1 - (n : ℝ) * δ) * (M * ∑ i : Fin n, b i) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg hM_pos.le (sum_nonneg fun i _ ↦ hb0 i))
        _ = M * ((1 - (n : ℝ) * δ) * ∑ i : Fin n, b i) := by ring
        _ ≤ M * ‖∑ i : Fin n, b i • y i‖ := mul_le_mul_of_nonneg_left hscaled_lb hM_pos.le

/-- **Beck--Giesy sign-cancellation characterization of B-convexity.** A real normed space `E` is
B-convex if and only if there exist `k ≥ 2` and `ε > 0` such that every `k`-tuple of vectors in
the closed unit ball admits signs `θ : Fin k → ℤˣ` with
`‖∑ i, θ i • x i‖ ≤ (k : ℝ) * (1 - ε)`. -/
theorem isBConvex_iff_exists_units_norm_sum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsBConvex ℝ E ↔ ∃ k : ℕ, 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin k → E, (∀ i, ‖x i‖ ≤ 1) →
      ∃ θ : Fin k → ℤˣ, ‖∑ i, θ i • x i‖ ≤ (k : ℝ) * (1 - ε) := by
  constructor
  · intro hB
    by_contra hnot
    exact isBConvex_iff.1 hB
      (TauCeti.finitelyRepresentable_lp_iff.2 (exists_piLp_one_embedding_of_not_beck hnot))
  · rintro ⟨k, hk, ε, hε, hbound⟩ hFR
    set δ : ℝ := min (1 / 2) (ε / 3)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    obtain ⟨T, hT⟩ := TauCeti.finitelyRepresentable_lp_iff.1 hFR k hδ_pos
    let e : Fin k → PiLp 1 (fun _ : Fin k ↦ ℝ) := fun i ↦ PiLp.single 1 i (1 : ℝ)
    have h1δ_pos : 0 < 1 + δ := by linarith
    let x : Fin k → E := fun i ↦ (1 + δ)⁻¹ • T (e i)
    have hx_norm (i : Fin k) : ‖x i‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1δ_pos.le), inv_mul_le_iff₀ h1δ_pos,
        mul_one]
      have he_up := (hT (e i)).2
      rwa [PiLp.norm_single, norm_one, mul_one] at he_up
    obtain ⟨θ, hθ⟩ := hbound x hx_norm
    have hsum_eq : ∑ i : Fin k, θ i • x i = (1 + δ)⁻¹ • T (∑ i : Fin k, θ i • e i) := by
      rw [map_sum, smul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [x]
      rw [unit_smul_eq_cast, unit_smul_eq_cast, map_smul, smul_comm]
    have hnorm_sum_ge : ((1 - δ) / (1 + δ)) * (k : ℝ) ≤ ‖∑ i : Fin k, θ i • x i‖ := by
      rw [hsum_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1δ_pos.le), div_eq_inv_mul,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h1δ_pos.le)
      have hsn := (hT (∑ i : Fin k, θ i • e i)).1
      rwa [piLp_one_unit_signs_norm θ] at hsn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hlt : (k : ℝ) * (1 - ε) < ((1 - δ) / (1 + δ)) * (k : ℝ) := by
      rw [mul_comm (k : ℝ)]
      exact mul_lt_mul_of_pos_right (one_sub_lt_div_of_min hε hδ_pos (min_le_right _ _)) hk_pos
    linarith

/-- The real line `ℝ` is B-convex. -/
theorem isBConvex_real : IsBConvex ℝ ℝ :=
  isBConvex_of_innerProductSpace ℝ ℝ

/-- Every sequence space `lp (fun _ : ℕ ↦ 𝕜) r` with `1 < r ≤ 2` over `ℝ` or `ℂ` is B-convex. -/
theorem isBConvex_lp_of_one_lt_le_two {𝕜 : Type*} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr1 : 1 < r) (hr2 : r ≤ 2) : IsBConvex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) r) :=
  IsBConvex.of_hasType_gt_one hr1 hr2 (TauCeti.hasType_lp hr2)

/-- The Hilbert sequence space `lp (fun _ : ℕ ↦ 𝕜) 2` over `ℝ` or `ℂ` is B-convex. -/
theorem isBConvex_lp_two {𝕜 : Type*} [RCLike 𝕜] : IsBConvex 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
  isBConvex_lp_of_one_lt_le_two (by norm_num) le_rfl

/-- The sequence space `lp (fun _ : ℕ ↦ ℝ) ∞` is not B-convex. -/
theorem not_isBConvex_lp_top : ¬ IsBConvex ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) := by
  classical
  intro hB
  obtain ⟨k, hk, ε, hε, hbound⟩ := isBConvex_iff_exists_units_norm_sum_le.1 hB
  have hcard : Fintype.card (Fin k → ℤˣ) = 2 ^ k := by
    have h2 : Fintype.card ℤˣ = 2 := by
      rw [Fintype.card, TauCeti.univ_units_int, card_pair (by decide)]
    rw [Fintype.card_fun, Fintype.card_fin, h2]
  let e : (Fin k → ℤˣ) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq hcard
  have hmem (i : Fin k) :
      Memℓp (fun m : ℕ ↦ if hm : m < 2 ^ k then ((e.symm ⟨m, hm⟩ i : ℤ) : ℝ) else 0) ∞ := by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split_ifs with hm
    · rw [Real.norm_eq_abs, abs_unit_int_cast]
    · simp
  let x : Fin k → lp (fun _ : ℕ ↦ ℝ) ∞ := fun i ↦
    ⟨fun m ↦ if hm : m < 2 ^ k then ((e.symm ⟨m, hm⟩ i : ℤ) : ℝ) else 0, hmem i⟩
  have hx_norm (i : Fin k) : ‖x i‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
    change ‖if hm : m < 2 ^ k then ((e.symm ⟨m, hm⟩ i : ℤ) : ℝ) else 0‖ ≤ 1
    split_ifs with hm
    · rw [Real.norm_eq_abs, abs_unit_int_cast]
    · simp
  obtain ⟨θ, hθ⟩ := hbound x hx_norm
  set m₀ : ℕ := (e θ).val
  have hm₀ : m₀ < 2 ^ k := (e θ).isLt
  have heval : (∑ i : Fin k, θ i • x i) m₀ = (k : ℝ) := by
    let ev := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) ∞ m₀
    rw [show (∑ i : Fin k, θ i • x i) m₀ = ∑ i : Fin k, (θ i • x i) m₀ from
      map_sum ev (fun i : Fin k ↦ θ i • x i) univ]
    have hterm (i : Fin k) : (θ i • x i) m₀ = 1 := by
      rw [unit_smul_eq_cast, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hxm : (x i) m₀ = ((θ i : ℤ) : ℝ) := by
        change (if hm : m₀ < 2 ^ k then ((e.symm ⟨m₀, hm⟩ i : ℤ) : ℝ) else 0) = _
        simp only [hm₀, ↓reduceDIte, show (⟨m₀, hm₀⟩ : Fin (2 ^ k)) = e θ from rfl,
          e.symm_apply_apply]
      rw [hxm]
      rcases Int.units_eq_one_or (θ i) with h1 | h1 <;> simp [h1]
    simp [hterm]
  have hnorm_ge : (k : ℝ) ≤ ‖∑ i : Fin k, θ i • x i‖ := by
    have hle := lp.norm_apply_le_norm (p := ∞) ENNReal.top_ne_zero (∑ i : Fin k, θ i • x i) m₀
    rwa [heval, Real.norm_of_nonneg (Nat.cast_nonneg k)] at hle
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  nlinarith

end BConvexTheory

/-! ### Artstein--Kadets / Maurey convexification bound -/

section ArtsteinKadets

private lemma finset_product_weight_sum {n : ℕ} {ι : Fin n → Type} [∀ i, Fintype (ι i)]
    (w : ∀ i, ι i → ℝ) (hw1 : ∀ i, ∑ j, w i j = 1) :
    ∑ ω : (∀ i, ι i), (∏ i : Fin n, w i (ω i)) = 1 := by
  rw [← Fintype.prod_sum (fun i j ↦ w i j)]
  simp [hw1]

private lemma finset_product_marginal_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {ι : Fin n → Type} [∀ i, Fintype (ι i)]
    (w : ∀ i, ι i → ℝ) (hw1 : ∀ i, ∑ j, w i j = 1) (i₀ : Fin n) (g : ι i₀ → E) :
    ∑ ω : (∀ i, ι i), (∏ i : Fin n, w i (ω i)) • g (ω i₀) = ∑ j : ι i₀, w i₀ j • g j := by
  let Ω := ∀ i : Fin n, ι i
  let Ω' := ∀ i : {i : Fin n // i ≠ i₀}, ι i.val
  let e : Ω ≃ ι i₀ × Ω' := Equiv.piSplitAt i₀ ι
  have heq : ∑ ω : Ω, (∏ i : Fin n, w i (ω i)) • g (ω i₀) =
      ∑ p : ι i₀ × Ω', (w i₀ p.1 * ∏ i : {i : Fin n // i ≠ i₀}, w i.val (p.2 i)) • g p.1 := by
    refine Fintype.sum_equiv e (fun ω : Ω ↦ (∏ i : Fin n, w i (ω i)) • g (ω i₀))
      (fun p : ι i₀ × Ω' ↦ (w i₀ p.1 * ∏ i : {i : Fin n // i ≠ i₀}, w i.val (p.2 i)) • g p.1)
      fun ω ↦ ?_
    change (∏ i : Fin n, w i (ω i)) • g (ω i₀) =
      (w i₀ (ω i₀) * ∏ i : {i : Fin n // i ≠ i₀}, w i.val (ω i.val)) • g (ω i₀)
    congr 1
    rw [← Finset.mul_prod_erase univ (fun i ↦ w i (ω i)) (Finset.mem_univ i₀)]
    congr 1
    exact Finset.prod_subtype (p := fun i : Fin n ↦ i ≠ i₀) (univ.erase i₀)
      (fun _ ↦ by simp) (fun i ↦ w i (ω i))
  rw [heq, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ ↦ ?_
  have hsmul : ∑ ω' : Ω', (w i₀ j * ∏ i, w i.val (ω' i)) • g j =
      (∑ ω' : Ω', ∏ i : {i : Fin n // i ≠ i₀}, w i.val (ω' i)) • (w i₀ j • g j) := by
    rw [sum_smul]
    exact sum_congr rfl fun ω' _ ↦ by rw [mul_comm, mul_smul]
  rw [hsmul, ← Fintype.prod_sum (fun i : {i : Fin n // i ≠ i₀} ↦ fun k ↦ w i.val k)]
  simp [hw1]

private lemma product_symmetrization_rpow {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {ι : Fin n → Type} [∀ i, Fintype (ι i)]
    (w : ∀ i, ι i → ℝ) (Z : ∀ i : Fin n, ι i → E)
    {q : ℝ} (ε : Fin n → ℤˣ) :
    ∑ ω : (∀ i, ι i), ∑ ω' : (∀ i, ι i),
      (∏ i, w i (ω i)) * (∏ i, w i (ω' i)) * ‖∑ i, (Z i (ω i) - Z i (ω' i))‖ ^ q =
    ∑ ω : (∀ i, ι i), ∑ ω' : (∀ i, ι i),
      (∏ i, w i (ω i)) * (∏ i, w i (ω' i)) * ‖∑ i, ε i • (Z i (ω i) - Z i (ω' i))‖ ^ q := by
  let Ω := ∀ i : Fin n, ι i
  let f : Ω × Ω → Ω × Ω := fun p ↦
    (fun i ↦ if ε i = 1 then p.1 i else p.2 i, fun i ↦ if ε i = 1 then p.2 i else p.1 i)
  have hinv : Function.Involutive f := fun ⟨ω, ω'⟩ ↦ Prod.ext
    (funext fun i ↦ by by_cases h : ε i = 1 <;> simp [f, h])
    (funext fun i ↦ by by_cases h : ε i = 1 <;> simp [f, h])
  let σ : Ω × Ω ≃ Ω × Ω := hinv.toPerm f
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv σ _ _ fun ⟨ω, ω'⟩ ↦ ?_).symm
  have hP : (∏ i, w i ((σ (ω, ω')).1 i)) * (∏ i, w i ((σ (ω, ω')).2 i)) =
      (∏ i, w i (ω i)) * (∏ i, w i (ω' i)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    change (w i (if ε i = 1 then ω i else ω' i)) * (w i (if ε i = 1 then ω' i else ω i)) = _
    split_ifs <;> ring
  have hsum : ∑ i : Fin n, (Z i ((σ (ω, ω')).1 i) - Z i ((σ (ω, ω')).2 i)) =
      ∑ i : Fin n, ε i • (Z i (ω i) - Z i (ω' i)) := by
    refine sum_congr rfl fun i _ ↦ ?_
    change Z i (if ε i = 1 then ω i else ω' i) - Z i (if ε i = 1 then ω' i else ω i) = _
    rcases Int.units_eq_one_or (ε i) with h1 | h1
    · simp [h1]
    · simp [h1, neg_sub]
  dsimp only
  rw [hP, hsum]

private lemma exists_le_of_sum_mul_le {Ω : Type*} [Fintype Ω] (P g : Ω → ℝ)
    (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) {B : ℝ} (hsum : ∑ ω, P ω * g ω ≤ B) :
    ∃ ω : Ω, g ω ≤ B := by
  by_contra! hgt
  have hex : ∃ ω₀ : Ω, 0 < P ω₀ := by
    by_contra! hle
    have h0 : ∑ ω : Ω, P ω = 0 := sum_eq_zero fun ω _ ↦ le_antisymm (hle ω) (hP0 ω)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex
  have hlt : B < ∑ ω : Ω, P ω * g ω := by
    calc B = ∑ ω : Ω, P ω * B := by rw [← sum_mul, hP1, one_mul]
      _ < ∑ ω : Ω, P ω * g ω :=
          sum_lt_sum (fun ω _ ↦ mul_le_mul_of_nonneg_left (hgt ω).le (hP0 ω))
            ⟨ω₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hgt ω₀) hω₀⟩
  linarith

/-- **Artstein--Kadets / Maurey convexification bound (type-`p` form).** If `E` has Rademacher
type `p ∈ (1, 2]` with constant `C`, then for every `n ≥ 1` and every family of nonempty sets
`A : Fin n → Set E` contained in the closed ball of radius `r ≥ 0`, the Hausdorff distance between
the Minkowski average `(n : ℝ)⁻¹ • ∑ i, A i` and its convexified average
`(n : ℝ)⁻¹ • ∑ i, convexHull ℝ (A i)` is at most `4 * C * r * n ^ (-(1 - 1 / p.toReal))`. -/
theorem hausdorffDist_avg_conv_le_of_hasType {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {C : ℝ≥0} (hp1 : 1 < p) (hp2 : p ≤ 2) (hT : TauCeti.HasType E p C)
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (A : Fin n → Set E)
    (hAne : ∀ i, (A i).Nonempty) (hAbdd : ∀ i, ∀ x ∈ A i, ‖x‖ ≤ r) :
    Metric.hausdorffDist ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i)) ≤
      4 * (C : ℝ) * r * (n : ℝ) ^ (-(1 - 1 / p.toReal)) := by
  classical
  have hp_ne_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  set q : ℝ := p.toReal
  have hq1 : 1 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).2 hp1
    simpa [q] using this
  have hq2 : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
  have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set S : Set E := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  set T : Set E := (n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i)
  have hS_sub_T : S ⊆ T :=
    Set.smul_set_mono (Set.finsetSum_subset_finsetSum univ _ _ fun i _ ↦ subset_convexHull ℝ (A i))
  choose a₀ ha₀ using hAne
  have hS_ne : S.Nonempty :=
    ⟨(n : ℝ)⁻¹ • ∑ i : Fin n, a₀ i,
      Set.smul_mem_smul_set (Set.finsetSum_mem_finsetSum univ _ _ fun i _ ↦ ha₀ i)⟩
  have hT_ne : T.Nonempty := hS_ne.mono hS_sub_T
  set B : ℝ := 2 * (C : ℝ) * r * (n : ℝ) ^ (-(1 - 1 / q))
  have hB_nn : 0 ≤ B := by positivity
  have h2_le : Metric.hausdorffDist S T ≤ B := by
    refine Metric.hausdorffDist_le_of_infDist hB_nn (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · exact (Metric.infDist_zero_of_mem (hS_sub_T hx)).trans_le (hT_ne.elim fun _ _ ↦ hB_nn)
    · obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hy
      obtain ⟨yvec, hyvec, rfl⟩ := (Set.mem_fintype_sum (fun i ↦ convexHull ℝ (A i)) z).1 hz
      have hy_repr : ∀ i : Fin n, ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (a : ι → E),
          (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ (∀ j, a j ∈ A i) ∧ ∑ j, w j • a j = yvec i :=
        fun i ↦ (mem_convexHull_iff_exists_fintype).1 (hyvec i)
      choose ι instF w a hw0 hw1 ha hysum using hy_repr
      let Ω := ∀ i : Fin n, ι i
      let P : Ω → ℝ := fun ω ↦ ∏ i : Fin n, w i (ω i)
      let Z : ∀ i : Fin n, ι i → E := fun i j ↦ a i j - yvec i
      have hP0 (ω : Ω) : 0 ≤ P ω := prod_nonneg fun i _ ↦ hw0 i (ω i)
      have hP1 : ∑ ω : Ω, P ω = 1 := finset_product_weight_sum w hw1
      have hZ_mean (i : Fin n) : ∑ ω : Ω, P ω • Z i (ω i) = 0 := by
        rw [finset_product_marginal_smul w hw1 i (Z i)]
        simp_rw [Z, smul_sub, sum_sub_distrib, ← sum_smul, hw1 i, one_smul, hysum i, sub_self]
      have hf_mean : ∑ ω' : Ω, P ω' • (∑ i : Fin n, Z i (ω' i)) = 0 := by
        simp_rw [smul_sum]
        rw [sum_comm]
        exact sum_eq_zero fun i _ ↦ hZ_mean i
      have hcenter (ω : Ω) :
          ∑ i : Fin n, Z i (ω i) = ∑ ω' : Ω, P ω' • (∑ i : Fin n, (Z i (ω i) - Z i (ω' i))) := by
        have hsub : ∑ ω' : Ω, P ω' • (∑ i : Fin n, (Z i (ω i) - Z i (ω' i))) =
            (∑ ω' : Ω, P ω') • (∑ i : Fin n, Z i (ω i)) -
              ∑ ω' : Ω, P ω' • (∑ i : Fin n, Z i (ω' i)) := by
          simp_rw [sum_sub_distrib, smul_sub]
          rw [sum_sub_distrib, sum_smul]
        rw [hsub, hP1, one_smul, hf_mean, sub_zero]
      have hjensen (ω : Ω) :
          ‖∑ i : Fin n, Z i (ω i)‖ ^ q ≤
            ∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q := by
        have htri : ‖∑ i : Fin n, Z i (ω i)‖ ≤
            ∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ := by
          rw [hcenter ω]
          calc ‖∑ ω' : Ω, P ω' • ∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖
              ≤ ∑ ω' : Ω, ‖P ω' • ∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ := norm_sum_le _ _
            _ = ∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ :=
                sum_congr rfl fun ω' _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hP0 ω')]
        calc ‖∑ i : Fin n, Z i (ω i)‖ ^ q
            ≤ (∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖) ^ q :=
              Real.rpow_le_rpow (norm_nonneg _) htri hq_pos.le
          _ ≤ ∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q :=
              Real.rpow_arith_mean_le_arith_mean_rpow univ P
                (fun ω' ↦ ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖)
                (fun ω' _ ↦ hP0 ω') hP1 (fun _ _ ↦ norm_nonneg _) hq1.le
      have hsum_jensen :
          ∑ ω : Ω, P ω * ‖∑ i : Fin n, Z i (ω i)‖ ^ q ≤
            ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q := by
        calc ∑ ω : Ω, P ω * ‖∑ i : Fin n, Z i (ω i)‖ ^ q
            ≤ ∑ ω : Ω, P ω * ∑ ω' : Ω, P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q :=
              sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hjensen ω) (hP0 ω)
          _ = ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q := by
              refine sum_congr rfl fun ω _ ↦ ?_
              rw [mul_sum]
              exact sum_congr rfl fun ω' _ ↦ by ring
      have hsym_avg :
          ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q =
            ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' *
              𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (Z i (ω i) - Z i (ω' i))‖ ^ q := by
        have hconst :
            ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q =
              𝔼 ε : Fin n → ℤˣ, ∑ ω : Ω, ∑ ω' : Ω,
                P ω * P ω' * ‖∑ i : Fin n, ε i • (Z i (ω i) - Z i (ω' i))‖ ^ q := by
          rw [← expect_const (univ_nonempty : (univ : Finset (Fin n → ℤˣ)).Nonempty)
            (∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ‖∑ i : Fin n, (Z i (ω i) - Z i (ω' i))‖ ^ q)]
          refine expect_congr rfl fun ε _ ↦ ?_
          simpa [P, mul_assoc] using product_symmetrization_rpow w Z ε
        rw [hconst]
        simp_rw [expect_sum_comm, ← mul_expect]
      have hrad_pair (ω ω' : Ω) :
          𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (Z i (ω i) - Z i (ω' i))‖ ^ q ≤
            (2 * (C : ℝ) * r) ^ q * (n : ℝ) := by
        let u : Fin n → E := fun i ↦ Z i (ω i) - Z i (ω' i)
        have hu_norm (i : Fin n) : ‖u i‖ ≤ 2 * r := by
          have hui : u i = a i (ω i) - a i (ω' i) := by simp [u, Z]
          rw [hui]
          calc ‖a i (ω i) - a i (ω' i)‖ ≤ ‖a i (ω i)‖ + ‖a i (ω' i)‖ := norm_sub_le _ _
            _ ≤ r + r := add_le_add (hAbdd i _ (ha i (ω i))) (hAbdd i _ (ha i (ω' i)))
            _ = 2 * r := by ring
        have hmom_le : TauCeti.rademacherMomentKhintchine q u ≤ (C : ℝ) * ‖WithLp.toLp p u‖ := by
          calc TauCeti.rademacherMomentKhintchine q u
              ≤ TauCeti.rademacherMomentKhintchine 2 u :=
                TauCeti.rademacherMoment_mono hq_pos hq2 u
            _ = TauCeti.rademacherSecondMoment u :=
                TauCeti.rademacherMoment_two_eq_rademacherSecondMoment u
            _ ≤ (C : ℝ) * ‖WithLp.toLp p u‖ := (TauCeti.hasType_iff.1 hT) n u
        have hpow_le : 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • u i‖ ^ q ≤
            ((C : ℝ) * ‖WithLp.toLp p u‖) ^ q := by
          rw [← TauCeti.rademacherMoment_rpow_khintchine hq_pos.ne']
          exact Real.rpow_le_rpow (TauCeti.rademacherMoment_nonneg_khintchine q u) hmom_le hq_pos.le
        have hpiLp_pow : ‖WithLp.toLp p u‖ ^ q = ∑ i : Fin n, ‖u i‖ ^ q := by
          rw [PiLp.norm_eq_sum hq_pos,
            ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        calc 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • u i‖ ^ q
            ≤ ((C : ℝ) * ‖WithLp.toLp p u‖) ^ q := hpow_le
          _ = (C : ℝ) ^ q * ∑ i : Fin n, ‖u i‖ ^ q := by
              rw [Real.mul_rpow C.coe_nonneg (PiLp.norm_nonneg' _), hpiLp_pow]
          _ ≤ (C : ℝ) ^ q * ∑ _i : Fin n, (2 * r) ^ q := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
                (Real.rpow_nonneg C.coe_nonneg _)
              exact Real.rpow_le_rpow (norm_nonneg _) (hu_norm i) hq_pos.le
          _ = (2 * (C : ℝ) * r) ^ q * (n : ℝ) := by
              rw [sum_const, card_fin, nsmul_eq_mul, mul_comm (n : ℝ), ← mul_assoc,
                ← Real.mul_rpow C.coe_nonneg (by positivity)]
              congr 2; ring
      have htotal :
          ∑ ω : Ω, P ω * ‖∑ i : Fin n, Z i (ω i)‖ ^ q ≤ (2 * (C : ℝ) * r) ^ q * (n : ℝ) := by
        calc ∑ ω : Ω, P ω * ‖∑ i : Fin n, Z i (ω i)‖ ^ q
            ≤ ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' *
                𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (Z i (ω i) - Z i (ω' i))‖ ^ q :=
              hsum_jensen.trans_eq hsym_avg
          _ ≤ ∑ ω : Ω, ∑ ω' : Ω, P ω * P ω' * ((2 * (C : ℝ) * r) ^ q * (n : ℝ)) := by
              refine sum_le_sum fun ω _ ↦ sum_le_sum fun ω' _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hrad_pair ω ω') (mul_nonneg (hP0 ω) (hP0 ω'))
          _ = (2 * (C : ℝ) * r) ^ q * (n : ℝ) := by
              simp_rw [← sum_mul]
              simp_rw [← mul_sum, hP1, mul_one]
              rw [hP1, one_mul]
      obtain ⟨ω₀, hω₀⟩ := exists_le_of_sum_mul_le P (fun ω ↦ ‖∑ i : Fin n, Z i (ω i)‖ ^ q)
        hP0 hP1 htotal
      have hZ_norm : ‖∑ i : Fin n, Z i (ω₀ i)‖ ≤ 2 * (C : ℝ) * r * (n : ℝ) ^ (1 / q) := by
        have hpow_back := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hω₀
          (inv_nonneg.2 hq_pos.le)
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
          Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hn_pos.le,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hpow_back
        simpa [one_div] using hpow_back
      have hx₀_mem : (n : ℝ)⁻¹ • ∑ i : Fin n, a i (ω₀ i) ∈ S :=
        Set.smul_mem_smul_set (Set.finsetSum_mem_finsetSum univ _ _ fun i _ ↦ ha i (ω₀ i))
      have hdiff : (n : ℝ)⁻¹ • ∑ i : Fin n, yvec i - (n : ℝ)⁻¹ • ∑ i : Fin n, a i (ω₀ i) =
          -((n : ℝ)⁻¹ • ∑ i : Fin n, Z i (ω₀ i)) := by
        rw [← smul_sub, ← smul_neg]
        congr 1
        rw [← sum_sub_distrib, ← sum_neg_distrib]
        exact sum_congr rfl fun i _ ↦ by simp [Z]
      have hdist_le :
          dist ((n : ℝ)⁻¹ • ∑ i : Fin n, yvec i) ((n : ℝ)⁻¹ • ∑ i : Fin n, a i (ω₀ i)) ≤ B := by
        rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
        calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, Z i (ω₀ i)‖
            ≤ (n : ℝ)⁻¹ * (2 * (C : ℝ) * r * (n : ℝ) ^ (1 / q)) :=
              mul_le_mul_of_nonneg_left hZ_norm (inv_nonneg.2 hn_pos.le)
          _ = 2 * (C : ℝ) * r * ((n : ℝ)⁻¹ * (n : ℝ) ^ (1 / q)) := by ring
          _ = B := by
              congr 1
              rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
              congr 1; ring
      exact (Metric.infDist_le_dist_of_mem hx₀_mem).trans (hS_ne.elim fun _ _ ↦ hdist_le)
  linarith

/-- **Artstein--Kadets convexification bound in B-convex spaces.** Every B-convex real normed
space `E` admits an exponent `1 < p ≤ 2` and a constant `K ≥ 0` such that for all `n ≥ 1` and
bounded nonempty sets `A : Fin n → Set E` of radius at most `r ≥ 0`, the Hausdorff distance between
the Minkowski average of `A` and the Minkowski average of its convex hulls is at most
`K * r * n ^ (-(1 - 1 / p))`. -/
theorem exists_convexification_bound_of_isBConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : IsBConvex ℝ E) :
    ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ {n : ℕ}, 0 < n → ∀ {r : ℝ}, 0 ≤ r → ∀ A : Fin n → Set E,
        (∀ i, (A i).Nonempty) → (∀ i, ∀ x ∈ A i, ‖x‖ ≤ r) →
        Metric.hausdorffDist ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
          ((n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i)) ≤
          K * r * (n : ℝ) ^ (-(1 - 1 / p)) := by
  obtain ⟨p₀, hp1, hp2, C, hT⟩ := hE.exists_hasType
  have hp_ne_top : p₀ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp2
  refine ⟨p₀.toReal, (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_ne_top).2 hp1,
    by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2, 4 * (C : ℝ), by positivity, ?_⟩
  intro n hn r hr A hAne hAbdd
  exact hausdorffDist_avg_conv_le_of_hasType hp1 hp2 hT hn hr A hAne hAbdd

/-- **Sharpness witness (`B`-convexity is necessary for convexification decay).** In `ℓ¹(ℕ, ℝ)`,
for every `n ≥ 1`, the sets `A i = {0, e_i}` lie in the unit ball, yet the Hausdorff distance
between their Minkowski average and the Minkowski average of their convex hulls is at least `1 / 2`
independently of `n`. -/
theorem hausdorffDist_avg_conv_lp_one_ge_half {n : ℕ} (hn : 0 < n) :
    let e : Fin n → lp (fun _ : ℕ ↦ ℝ) 1 := fun i ↦ lp.single 1 (i : ℕ) (1 : ℝ)
    let A : Fin n → Set (lp (fun _ : ℕ ↦ ℝ) 1) := fun i ↦ {0, e i}
    1 / 2 ≤ Metric.hausdorffDist ((n : ℝ)⁻¹ • ∑ i : Fin n, A i)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i)) := by
  intro e A
  set S : Set (lp (fun _ : ℕ ↦ ℝ) 1) := (n : ℝ)⁻¹ • ∑ i : Fin n, A i
  set T : Set (lp (fun _ : ℕ ↦ ℝ) 1) := (n : ℝ)⁻¹ • ∑ i : Fin n, convexHull ℝ (A i)
  have hS_ne : S.Nonempty := by
    refine ⟨(n : ℝ)⁻¹ • ∑ _i : Fin n, (0 : lp (fun _ : ℕ ↦ ℝ) 1),
      Set.smul_mem_smul_set (Set.finsetSum_mem_finsetSum univ _ _ fun i _ ↦ ?_)⟩
    simp [A]
  have hT_ne : T.Nonempty :=
    hS_ne.mono (Set.smul_set_mono (Set.finsetSum_subset_finsetSum univ _ _ fun i _ ↦
      subset_convexHull ℝ (A i)))
  have hS_bdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hx
    obtain ⟨a, ha, rfl⟩ := (Set.mem_fintype_sum A z).1 hz
    have ha_norm (i : Fin n) : ‖a i‖ ≤ 1 := by
      rcases ha i with h0 | h1
      · simp [h0]
      · rw [h1, lp.norm_single (by norm_num)]; simp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, a i‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖a i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ha_norm i)
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = 1 := by simp [hn.ne']
  have hT_bdd : Bornology.IsBounded T := by
    refine isBounded_iff_forall_norm_le.2 ⟨1, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hy
    obtain ⟨b, hb, rfl⟩ := (Set.mem_fintype_sum (fun i ↦ convexHull ℝ (A i)) z).1 hz
    have hball (i : Fin n) : convexHull ℝ (A i) ⊆ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 1) 1 := by
      refine convexHull_min (fun x hx ↦ mem_closedBall_zero_iff.2 ?_) (convex_closedBall 0 1)
      rcases hx with rfl | rfl
      · simp
      · rw [lp.norm_single (by norm_num)]; simp
    have hb_norm (i : Fin n) : ‖b i‖ ≤ 1 := mem_closedBall_zero_iff.1 (hball i (hb i))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, b i‖ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖b i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 (Nat.cast_nonneg n))
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hb_norm i)
            (inv_nonneg.2 (Nat.cast_nonneg n))
      _ = 1 := by simp [hn.ne']
  have hfin : Metric.hausdorffEDist T S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hT_ne hS_ne hT_bdd hS_bdd
  let y₀ : lp (fun _ : ℕ ↦ ℝ) 1 := (n : ℝ)⁻¹ • ∑ i : Fin n, (1 / 2 : ℝ) • e i
  have hy₀ : y₀ ∈ T := by
    refine Set.smul_mem_smul_set (Set.finsetSum_mem_finsetSum univ _ _ fun i _ ↦ ?_)
    have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 1) ∈ convexHull ℝ (A i) :=
      subset_convexHull ℝ (A i) (by simp [A])
    have he : e i ∈ convexHull ℝ (A i) :=
      subset_convexHull ℝ (A i) (by simp [A])
    have hmid := (convex_convexHull ℝ (A i)) h0 he (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_zero, zero_add] using hmid
  have hdist_ge : ∀ x ∈ S, 1 / 2 ≤ dist y₀ x := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.1 hx
    obtain ⟨a, ha, rfl⟩ := (Set.mem_fintype_sum A z).1 hz
    let ev : ℕ → lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] ℝ := fun m ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 m
    have he_self (k : Fin n) : ev (k : ℕ) (e k) = 1 :=
      lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 (k : ℕ) (1 : ℝ)
    have he_ne {i k : Fin n} (hik : i ≠ k) : ev (k : ℕ) (e i) = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (1 : ℝ) (Fin.val_ne_of_ne hik.symm)
    have hcoord (k : Fin n) :
        ‖(y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) (k : ℕ)‖ = (n : ℝ)⁻¹ * (1 / 2) := by
      have ha_other (i : Fin n) (hik : i ≠ k) : ev (k : ℕ) (a i) = 0 := by
        rcases ha i with h0 | h1
        · simp [h0]
        · rw [h1, he_ne hik]
      have hy₀_k : ev (k : ℕ) y₀ = (n : ℝ)⁻¹ * (1 / 2) := by
        dsimp [y₀]
        rw [map_smul, map_sum, smul_eq_mul,
          Finset.sum_eq_single k (fun i _ hik ↦ by rw [map_smul, he_ne hik, smul_zero])
            (fun hk ↦ absurd (Finset.mem_univ k) hk),
          map_smul, he_self k, smul_eq_mul, mul_one]
      have hx_k : ev (k : ℕ) ((n : ℝ)⁻¹ • ∑ i : Fin n, a i) = (n : ℝ)⁻¹ * ev (k : ℕ) (a k) := by
        rw [map_smul, map_sum, smul_eq_mul,
          Finset.sum_eq_single k (fun i _ hik ↦ ha_other i hik)
            (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      have heval_diff :
          (y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) (k : ℕ) =
            ev (k : ℕ) y₀ - ev (k : ℕ) ((n : ℝ)⁻¹ • ∑ i : Fin n, a i) := by
        rw [← map_sub]; rfl
      rw [heval_diff, hy₀_k, hx_k, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
      congr 1
      rcases ha k with h0 | h1
      · simp [h0]
      · rw [h1, he_self k]; norm_num
    have hsum_range :
        ∑ m ∈ Finset.range n, ‖(y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) m‖ ^ (1 : ℝ≥0∞).toReal ≤
          ‖y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i‖ ^ (1 : ℝ≥0∞).toReal :=
      lp.sum_rpow_le_norm_rpow (by simp) _ (Finset.range n)
    simp only [ENNReal.toReal_one, Real.rpow_one] at hsum_range
    have hlhs : ∑ m ∈ Finset.range n, ‖(y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) m‖ = 1 / 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ‖(y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) m‖) n]
      calc ∑ k : Fin n, ‖(y₀ - (n : ℝ)⁻¹ • ∑ i : Fin n, a i) (k : ℕ)‖
          = ∑ _k : Fin n, (n : ℝ)⁻¹ * (1 / 2) := sum_congr rfl fun k _ ↦ hcoord k
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * (1 / 2)) := by simp
        _ = 1 / 2 := by rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]
    rw [dist_eq_norm]
    exact hlhs.symm.trans_le hsum_range
  calc 1 / 2 ≤ Metric.infDist y₀ S := (Metric.le_infDist hS_ne).2 hdist_ge
    _ ≤ Metric.hausdorffDist T S := Metric.infDist_le_hausdorffDist_of_mem hy₀ hfin
    _ = Metric.hausdorffDist S T := Metric.hausdorffDist_comm

end ArtsteinKadets

end PaperLib.Infratype

end
