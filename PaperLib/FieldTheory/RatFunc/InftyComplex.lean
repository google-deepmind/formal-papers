module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Field.Dense
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.Topology.Algebra.Valued.NormedValued

import PaperLib.FieldTheory.RatFunc.ProjectiveLattice
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect

/-!
# The Complete Algebraically Closed Field $C_\infty$ over a Finite Field

This module constructs the normed completion $K_\infty = F((T^{-1}))$ of $F(T)$ at infinity over
a finite field $F$ ($q = |F| \ge 2$), normalized by $\|T\| = q$, together with its algebraic
closure $\overline{K_\infty}$ under the spectral norm and its completion
$C_\infty = \widehat{\overline{K_\infty}}$. In positive characteristic $p = \mathrm{char}(F) > 0$,
we prove under standard Lean axioms that $C_\infty$ is perfect (lifting $p$-th roots along the
Frobenius map on
$\overline{K_\infty}$) and algebraically closed via Krasner's lemma, determine the rational value
group $q^{\mathbb{Q}} \cup \{0\}$, and establish the valuation subring $\mathcal{O}_{C_\infty}$,
residue reduction, canonical $\overline{F}$-lift, and unique decomposition $z = \bar{z} + x$
($\|x\| < 1$).

## Main declarations

- `RatFunc.inftyAbs`: nonarchimedean real absolute value on $F(T)$ with $\|X\|_\infty = |F|$.
- `RatFunc.InftyField`: complete ultrametric field $K_\infty = F((T^{-1}))$ with value group
  $q^{\mathbb{Z}} \cup \{0\}$ and unique decomposition $K_\infty = F[T] \oplus \mathfrak{m}_\infty$.
- `RatFunc.InftyAlgCl`: algebraic closure $\overline{K_\infty}$ with the spectral norm.
- `RatFunc.InftyComplex`, `RatFunc.inftyComplexInt`: complete algebraically closed field $C_\infty$
  with `PerfectField`, `IsAlgClosed`, `CharP`, value group $q^{\mathbb{Q}} \cup \{0\}$, valuation
  subring, residue reduction `InftyComplex.residueMap`, lift `InftyComplex.algClosureLift`, and
  unique decomposition $z = \bar{z} + x$ ($\|x\| < 1$).
- `RatFunc.witness_zmod2`, `RatFunc.witness_zmod3`: non-vacuity witnesses.

## References

* Ernst-Ulrich Gekeler, *Modular forms for \(\mathrm{GL}(r, \mathbb{F}_{q}[T])\): Hecke
  operators and growth of expansion coefficients*, arXiv:2511.01712 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Polynomial Valuation
open scoped Polynomial NNReal

namespace RatFunc

/-! ### Real absolute value at infinity on $F(T)$ -/

section InftyAbs

variable (F : Type*) [Field F] [Finite F]

private lemma one_lt_natCard_real : (1 : ℝ) < (Nat.card F : ℝ) := by
  exact_mod_cast (Finite.one_lt_card (α := F))

private lemma natCard_real_pos : (0 : ℝ) < (Nat.card F : ℝ) :=
  zero_lt_one.trans (one_lt_natCard_real F)

private lemma natCard_real_ne_zero : (Nat.card F : ℝ) ≠ 0 :=
  (natCard_real_pos F).ne'

private lemma inftyAbs_add_le_max_aux (x y : RatFunc F) :
    (by classical exact if x + y = 0 then (0 : ℝ) else (Nat.card F : ℝ) ^ (x + y).intDegree) ≤
      max (by classical exact if x = 0 then (0 : ℝ) else (Nat.card F : ℝ) ^ x.intDegree)
          (by classical exact if y = 0 then (0 : ℝ) else (Nat.card F : ℝ) ^ y.intDegree) := by
  classical
  by_cases hxy : x + y = 0
  · simp only [hxy, ↓reduceIte]
    exact le_max_of_le_left (by split_ifs <;> positivity)
  · by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp only [hxy, hx, hy, ↓reduceIte]
        rcases le_max_iff.mp (RatFunc.intDegree_add_le hxy) with hle | hle
        · exact le_max_of_le_left (zpow_le_zpow_right₀ (one_lt_natCard_real F).le hle)
        · exact le_max_of_le_right (zpow_le_zpow_right₀ (one_lt_natCard_real F).le hle)

/-- The real absolute value at infinity on $F(T)$ over a finite field $F$, sending $0 \mapsto 0$
and nonzero $x \in F(T)$ to $|F|^{\mathrm{intDegree}(x)}$. -/
def inftyAbs : AbsoluteValue (RatFunc F) ℝ where
  toFun x := by
    classical
    exact if x = 0 then 0 else (Nat.card F : ℝ) ^ x.intDegree
  map_mul' x y := by
    classical
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hy : y = 0
      · simp [hy]
      · simp [hx, hy, mul_ne_zero hx hy, RatFunc.intDegree_mul hx hy,
          zpow_add₀ (natCard_real_ne_zero F)]
  nonneg' x := by
    classical
    split_ifs
    · exact le_rfl
    · exact zpow_nonneg (natCard_real_pos F).le _
  eq_zero' x := by
    classical
    split_ifs with hx
    · simp [hx]
    · exact ⟨fun h ↦ (zpow_ne_zero _ (natCard_real_ne_zero F) h).elim, fun h ↦ (hx h).elim⟩
  add_le' x y := by
    classical
    exact (inftyAbs_add_le_max_aux F x y).trans
      (max_le_add_of_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))

/-- Evaluation formula for `inftyAbs` at nonzero elements. -/
@[simp, grind =]
theorem inftyAbs_of_ne_zero {x : RatFunc F} (hx : x ≠ 0) :
    inftyAbs F x = (Nat.card F : ℝ) ^ x.intDegree := by
  classical
  change (if x = 0 then (0 : ℝ) else (Nat.card F : ℝ) ^ x.intDegree) = _
  simp [hx]

/-- The real absolute value `inftyAbs` is nonarchimedean. -/
theorem isNonarchimedean_inftyAbs : IsNonarchimedean (inftyAbs F) :=
  inftyAbs_add_le_max_aux F

/-- Normalization of `inftyAbs` at the indeterminate $X$: $\|X\|_\infty = |F|$. -/
@[simp, grind =]
theorem inftyAbs_X : inftyAbs F RatFunc.X = (Nat.card F : ℝ) := by
  rw [inftyAbs_of_ne_zero F RatFunc.X_ne_zero, RatFunc.intDegree_X, zpow_one]

/-- Value of `inftyAbs` on a nonzero polynomial $p \in F[X]$: $\|p\|_\infty = |F|^{\deg p}$. -/
@[grind =]
theorem inftyAbs_polynomial {p : F[X]} (hp : p ≠ 0) :
    inftyAbs F (algebraMap F[X] (RatFunc F) p) = (Nat.card F : ℝ) ^ p.natDegree := by
  rw [inftyAbs_of_ne_zero F (RatFunc.algebraMap_ne_zero hp), RatFunc.intDegree_polynomial,
    zpow_natCast]

/-- Value of `inftyAbs` on a nonzero constant $c \in F$: $\|C(c)\|_\infty = 1$. -/
@[grind =]
theorem inftyAbs_C {c : F} (hc : c ≠ 0) : inftyAbs F (RatFunc.C c) = 1 := by
  have hc_ne : RatFunc.C c ≠ (0 : RatFunc F) := by
    rw [← RatFunc.algebraMap_C]
    exact RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
  rw [inftyAbs_of_ne_zero F hc_ne, RatFunc.intDegree_C, zpow_zero]

/-- Strict unit ball criterion: $\|x\|_\infty < 1$ iff $x = 0$ or $\mathrm{intDegree}(x) < 0$. -/
theorem inftyAbs_lt_one_iff (x : RatFunc F) :
    inftyAbs F x < 1 ↔ x = 0 ∨ x.intDegree < 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [inftyAbs_of_ne_zero F hx, ← zpow_zero (Nat.card F : ℝ),
      zpow_lt_zpow_iff_right₀ (one_lt_natCard_real F)]
    simp [hx]

/-- Closed unit ball criterion: $\|x\|_\infty \le 1$ iff $\mathrm{intDegree}(x) \le 0$. -/
theorem inftyAbs_le_one_iff (x : RatFunc F) :
    inftyAbs F x ≤ 1 ↔ x.intDegree ≤ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [inftyAbs_of_ne_zero F hx, ← zpow_zero (Nat.card F : ℝ),
      zpow_le_zpow_iff_right₀ (one_lt_natCard_real F)]

end InftyAbs

/-! ### The normed completion $K_\infty = F((T^{-1}))$ -/

/-- The complete ultrametric field $K_\infty = F((T^{-1}))$ obtained by completing $F(T)$ with
respect to the real absolute value `inftyAbs F` normalized by $\|T\| = |F|$. -/
abbrev InftyField (F : Type*) [Field F] [Finite F] :=
  UniformSpace.Completion (WithAbs (inftyAbs F))

namespace InftyField

variable (F : Type*) [Field F] [Finite F]

/-- The underlying normed field `WithAbs (inftyAbs F)` is ultrametric. -/
instance instIsUltrametricDistWithAbs : IsUltrametricDist (WithAbs (inftyAbs F)) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ by
    simpa [WithAbs.norm_eq_apply_ofAbs] using isNonarchimedean_inftyAbs F x.ofAbs y.ofAbs

/-- The norm on `InftyField F` is nonarchimedean. -/
theorem isNonarchimedean : IsNonarchimedean (norm : InftyField F → ℝ) := by
  intro x y
  refine UniformSpace.Completion.induction_on₂ x y ?_ fun a b ↦ ?_
  · exact isClosed_le
      (continuous_norm.comp (continuous_fst.add continuous_snd))
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact isNonarchimedean_inftyAbs F a.ofAbs b.ofAbs

/-- `InftyField F` is an ultrametric normed field. -/
instance instIsUltrametricDist : IsUltrametricDist (InftyField F) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (isNonarchimedean F)

/-- `InftyField F` is a nontrivially normed field (witnessed by $\|T\| = |F| > 1$). -/
instance instNontriviallyNormedField : NontriviallyNormedField (InftyField F) :=
  { (inferInstance : NormedField (InftyField F)) with
    non_trivial := by
      refine ⟨(WithAbs.toAbs (inftyAbs F) RatFunc.X : InftyField F), ?_⟩
      rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]
      simpa using one_lt_natCard_real F }

/-- `InftyField F` inherits the characteristic of $F$. -/
instance instCharP (p : ℕ) [CharP F p] : CharP (InftyField F) p :=
  (algebraMap F (InftyField F)).charP_iff_charP p |>.mp inferInstance

/-- Uniform continuity of `RatFunc F`-scalar multiplication on `WithAbs (inftyAbs F)`. -/
instance instUniformContinuousConstSMulRatFunc :
    UniformContinuousConstSMul (RatFunc F) (WithAbs (inftyAbs F)) where
  uniformContinuous_const_smul r := by
    have : (fun x : WithAbs (inftyAbs F) ↦ r • x) =
        fun x ↦ WithAbs.toAbs (inftyAbs F) r * x := by
      ext x
      exact WithAbs.ofAbs_injective (inftyAbs F) rfl
    rw [this]
    exact (Ring.uniformContinuousConstSMul (WithAbs (inftyAbs F))).uniformContinuous_const_smul _

/-- `InftyField F` is a `RatFunc F`-algebra via `WithAbs.toAbs` and completion coercion. -/
instance instAlgebraRatFunc : Algebra (RatFunc F) (InftyField F) :=
  @UniformSpace.Completion.algebra (WithAbs (inftyAbs F)) _ _ _ _ (RatFunc F) _
    (WithAbs.instAlgebra (inftyAbs F)) (instUniformContinuousConstSMulRatFunc F)

/-- Formula for `algebraMap (RatFunc F) (InftyField F)`. -/
theorem algebraMap_ratFunc_apply (x : RatFunc F) :
    algebraMap (RatFunc F) (InftyField F) x = (WithAbs.toAbs (inftyAbs F) x : InftyField F) :=
  rfl

/-- Norm of any rational function embedded in `InftyField F`. -/
@[simp, grind =]
theorem norm_algebraMap_ratFunc (x : RatFunc F) :
    ‖algebraMap (RatFunc F) (InftyField F) x‖ = inftyAbs F x := by
  rw [algebraMap_ratFunc_apply, UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs]

/-- Norm of the indeterminate $T$ in `InftyField F`: $\|T\| = |F|$. -/
@[grind =]
theorem norm_T :
    ‖algebraMap (RatFunc F) (InftyField F) RatFunc.X‖ = (Nat.card F : ℝ) := by
  rw [norm_algebraMap_ratFunc, inftyAbs_X]

/-- Norm of a nonzero polynomial $p \in F[X]$ embedded in `InftyField F`. -/
@[simp, grind =]
theorem norm_polynomial {p : F[X]} (hp : p ≠ 0) :
    ‖algebraMap F[X] (InftyField F) p‖ = (Nat.card F : ℝ) ^ p.natDegree := by
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) (InftyField F), norm_algebraMap_ratFunc,
    inftyAbs_polynomial F hp]

/-- Norm of a nonzero constant $c \in F$ embedded in `InftyField F`. -/
@[simp, grind =]
theorem norm_algebraMap_field {c : F} (hc : c ≠ 0) :
    ‖algebraMap F (InftyField F) c‖ = 1 := by
  rw [IsScalarTower.algebraMap_apply F (RatFunc F) (InftyField F), RatFunc.algebraMap_eq_C,
    norm_algebraMap_ratFunc, inftyAbs_C F hc]

private lemma norm_eq_of_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    (hna : IsNonarchimedean (norm : E → ℝ)) {x y : E} (h : ‖x - y‖ < ‖x‖) : ‖x‖ = ‖y‖ := by
  have hle : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa [sub_add_cancel] using hna (x - y) y
  have hge : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa [sub_add_cancel] using hna (y - x) x
  have hsub' : ‖y - x‖ < ‖x‖ := by rwa [norm_sub_rev]
  exact le_antisymm ((le_max_iff.mp hle).resolve_left (not_le_of_gt h))
    (hge.trans (max_le hsub'.le le_rfl))

/-- Value group of `InftyField F`: every nonzero element has norm $|F|^k$ for some
$k \in \mathbb{Z}$. -/
theorem norm_eq_q_zpow {x : InftyField F} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = (Nat.card F : ℝ) ^ k := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp
    (UniformSpace.Completion.denseRange_coe x) ‖x‖ hx_pos
  have hnorm_eq : ‖x‖ = ‖(a : InftyField F)‖ :=
    norm_eq_of_norm_sub_lt (isNonarchimedean F) (by simpa [dist_eq_norm] using ha)
  have ha_ne : a.ofAbs ≠ 0 := by
    intro h0
    have : ‖(a : InftyField F)‖ = 0 := by
      rw [UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs, h0, map_zero]
    linarith
  refine ⟨a.ofAbs.intDegree, ?_⟩
  rw [hnorm_eq, UniformSpace.Completion.norm_coe, WithAbs.norm_eq_apply_ofAbs,
    inftyAbs_of_ne_zero F ha_ne]

/-- Euclidean decomposition $K_\infty = F[T] \oplus \mathfrak{m}_\infty$: every element of
`InftyField F` decomposes uniquely as a polynomial in $F[T]$ plus an element of norm $< 1$. -/
theorem existsUnique_polynomial_add_norm_lt_one (x : InftyField F) :
    ∃! p : F[X], ‖x - algebraMap F[X] (InftyField F) p‖ < 1 := by
  classical
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp
    (UniformSpace.Completion.denseRange_coe x) 1 zero_lt_one
  have hxa : ‖x - (a : InftyField F)‖ < 1 := by simpa [dist_eq_norm] using ha
  obtain ⟨p, t, hdecomp⟩ :=
    RatFunc.exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring a.ofAbs
  have ha_sub_p : ‖(a : InftyField F) - algebraMap F[X] (InftyField F) p‖ < 1 := by
    have hsub_eq : (a : InftyField F) - algebraMap F[X] (InftyField F) p =
        algebraMap (RatFunc F) (InftyField F) ((RatFunc.X : RatFunc F)⁻¹ * (t : RatFunc F)) := by
      have ha_eq : (a : InftyField F) = algebraMap (RatFunc F) (InftyField F) a.ofAbs := by
        rw [algebraMap_ratFunc_apply]
      rw [ha_eq, IsScalarTower.algebraMap_apply F[X] (RatFunc F) (InftyField F), ← _root_.map_sub,
        hdecomp, add_sub_cancel_left]
    rw [hsub_eq, norm_algebraMap_ratFunc, map_mul, map_inv₀, inftyAbs_X]
    have ht_le : inftyAbs F (t : RatFunc F) ≤ 1 := by
      have ht_val := (Valuation.mem_valuationSubring_iff (RatFunc.inftyValuation F) _).mp t.property
      rw [inftyAbs_le_one_iff]
      rcases eq_or_ne (t : RatFunc F) 0 with h0 | hne
      · simp [h0]
      · rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero F hne,
          ← WithZero.exp_zero, WithZero.exp_le_exp] at ht_val
        exact ht_val
    calc (Nat.card F : ℝ)⁻¹ * inftyAbs F (t : RatFunc F)
        ≤ (Nat.card F : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ht_le (inv_nonneg.mpr (natCard_real_pos F).le)
      _ < 1 := by simpa using inv_lt_one_of_one_lt₀ (one_lt_natCard_real F)
  have hxp_lt : ‖x - algebraMap F[X] (InftyField F) p‖ < 1 := by
    rw [show x - algebraMap F[X] (InftyField F) p =
      (x - (a : InftyField F)) + ((a : InftyField F) - algebraMap F[X] (InftyField F) p) by ring]
    exact (isNonarchimedean F _ _).trans_lt (max_lt hxa ha_sub_p)
  refine ⟨p, hxp_lt, fun q hq ↦ ?_⟩
  by_contra hne
  have hnorm_ge : 1 ≤ ‖algebraMap F[X] (InftyField F) (q - p)‖ := by
    rw [norm_polynomial F (sub_ne_zero.mpr hne)]
    exact one_le_pow₀ (one_lt_natCard_real F).le
  have hnorm_lt : ‖algebraMap F[X] (InftyField F) (q - p)‖ < 1 := by
    rw [show algebraMap F[X] (InftyField F) (q - p) =
      (x - algebraMap F[X] (InftyField F) p) + (-(x - algebraMap F[X] (InftyField F) q)) by
        rw [_root_.map_sub]; ring]
    exact (isNonarchimedean F _ _).trans_lt (max_lt hxp_lt (by rwa [norm_neg]))
  linarith

end InftyField

/-! ### The algebraic closure $\overline{K_\infty}$ with the spectral norm -/

/-- A fixed algebraic closure $\overline{K_\infty}$ of `InftyField F`. -/
abbrev InftyAlgCl (F : Type*) [Field F] [Finite F] :=
  AlgebraicClosure (InftyField F)

namespace InftyAlgCl

variable (F : Type*) [Field F] [Finite F]

/-- `InftyAlgCl F` is an algebraic extension of `InftyField F`. -/
instance isAlgebraic : Algebra.IsAlgebraic (InftyField F) (InftyAlgCl F) :=
  AlgebraicClosure.isAlgebraic _

/-- `InftyAlgCl F` is a normed field with the unique spectral norm extending `InftyField F`. -/
instance normedField : NormedField (InftyAlgCl F) :=
  spectralNorm.normedField (InftyField F) (InftyAlgCl F)

/-- The spectral norm on `InftyAlgCl F` is nonarchimedean. -/
theorem isNonarchimedean : IsNonarchimedean (norm : InftyAlgCl F → ℝ) :=
  isNonarchimedean_spectralNorm (K := InftyField F) (L := InftyAlgCl F)

/-- `InftyAlgCl F` is a normed algebra over `InftyField F`. -/
instance normedAlgebra : NormedAlgebra (InftyField F) (InftyAlgCl F) :=
  spectralNorm.normedAlgebra (InftyField F) (InftyAlgCl F)

/-- The norm on `InftyAlgCl F` agrees with `spectralNorm`. -/
@[simp]
theorem spectralNorm_eq (x : InftyAlgCl F) :
    spectralNorm (InftyField F) (InftyAlgCl F) x = ‖x‖ := rfl

/-- The norm on `InftyAlgCl F` extends the norm on `InftyField F`. -/
theorem norm_algebraMap (x : InftyField F) :
    ‖algebraMap (InftyField F) (InftyAlgCl F) x‖ = ‖x‖ :=
  spectralNorm_extends x

/-- `InftyAlgCl F` is ultrametric. -/
instance isUltrametricDist : IsUltrametricDist (InftyAlgCl F) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (isNonarchimedean F)

/-- `InftyAlgCl F` is a nontrivially normed field. -/
instance nontriviallyNormedField : NontriviallyNormedField (InftyAlgCl F) :=
  { (inferInstance : NormedField (InftyAlgCl F)) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := InftyField F)
      refine ⟨algebraMap (InftyField F) (InftyAlgCl F) x, ?_⟩
      rwa [norm_algebraMap] }

/-- Uniform continuity of scalar multiplication on `InftyAlgCl F` for any `CommSemiring` acting
through `InftyField F`. -/
instance instUniformContinuousConstSMul {R : Type*} [CommSemiring R] [Algebra R (InftyField F)] :
    UniformContinuousConstSMul R (InftyAlgCl F) where
  uniformContinuous_const_smul r := by
    rw [show (fun x : InftyAlgCl F ↦ r • x) = (algebraMap R (InftyAlgCl F) r * ·) by
      ext x; exact Algebra.smul_def r x]
    exact (Ring.uniformContinuousConstSMul (InftyAlgCl F)).uniformContinuous_const_smul _

/-- Value group of `InftyAlgCl F`: every nonzero element has norm $|F|^r$ ($r \in \mathbb{Q}$). -/
theorem norm_eq_q_rpow {x : InftyAlgCl F} (hx : x ≠ 0) :
    ∃ r : ℚ, ‖x‖ = (Nat.card F : ℝ) ^ (r : ℝ) := by
  have hsp := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow
    (K := InftyField F) (L := InftyAlgCl F) x
  rw [spectralNorm_eq] at hsp
  have hdeg_pos : 0 < (minpoly (InftyField F) x).natDegree :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hc0_ne : (minpoly (InftyField F) x).coeff 0 ≠ 0 := fun h0 ↦
    hx (norm_eq_zero.mp (by rw [hsp, h0, norm_zero, Real.zero_rpow (by positivity)]))
  obtain ⟨k, hk⟩ := InftyField.norm_eq_q_zpow F hc0_ne
  refine ⟨(k : ℚ) / ((minpoly (InftyField F) x).natDegree : ℚ), ?_⟩
  rw [hsp, hk, ← Real.rpow_intCast, ← Real.rpow_mul (natCard_real_pos F).le]
  congr 1; push_cast; ring

end InftyAlgCl

/-! ### The complete algebraically closed field $C_\infty = \widehat{\overline{K_\infty}}$ -/

/-- The complete algebraically closed ultrametric field $C_\infty$ over a finite field $F$,
defined as the metric completion of $\overline{K_\infty}$. -/
abbrev InftyComplex (F : Type*) [Field F] [Finite F] :=
  UniformSpace.Completion (InftyAlgCl F)

namespace InftyComplex

variable (F : Type*) [Field F] [Finite F]

/-- `InftyComplex F` is a normed field extending `InftyAlgCl F`. -/
instance normedField : NormedField (InftyComplex F) := inferInstance

/-- `InftyComplex F` is a normed algebra over `InftyField F`. -/
instance normedAlgebra : NormedAlgebra (InftyField F) (InftyComplex F) := inferInstance

/-- The norm on `InftyComplex F` extends the norm on `InftyAlgCl F`. -/
theorem norm_coe (x : InftyAlgCl F) : ‖(x : InftyComplex F)‖ = ‖x‖ :=
  UniformSpace.Completion.norm_coe x

/-- The norm on `InftyComplex F` extends the norm on `InftyField F`. -/
theorem norm_algebraMap_inftyField (x : InftyField F) :
    ‖algebraMap (InftyField F) (InftyComplex F) x‖ = ‖x‖ := by
  rw [UniformSpace.Completion.algebraMap_def, norm_coe, InftyAlgCl.norm_algebraMap]

/-- `InftyComplex F` is ultrametric. -/
instance isUltrametricDist : IsUltrametricDist (InftyComplex F) :=
  IsUltrametricDist.of_normedAlgebra (InftyField F)

/-- The norm on `InftyComplex F` is nonarchimedean. -/
theorem isNonarchimedean : IsNonarchimedean (norm : InftyComplex F → ℝ) :=
  IsUltrametricDist.norm_add_le_max

/-- `InftyComplex F` is a nontrivially normed field. -/
instance nontriviallyNormedField : NontriviallyNormedField (InftyComplex F) :=
  { (inferInstance : NormedField (InftyComplex F)) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := InftyField F)
      exact ⟨algebraMap (InftyField F) (InftyComplex F) x, by rwa [norm_algebraMap_inftyField]⟩ }

/-- `InftyComplex F` inherits the characteristic of $F$. -/
instance instCharP (p : ℕ) [CharP F p] : CharP (InftyComplex F) p :=
  (algebraMap F (InftyComplex F)).charP_iff_charP p |>.mp inferInstance

/-- Scalar tower `InftyField F` → `InftyAlgCl F` → `InftyComplex F`. -/
instance instIsScalarTowerInftyFieldAlgCl :
    IsScalarTower (InftyField F) (InftyAlgCl F) (InftyComplex F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Value group of `InftyComplex F`: every nonzero element has norm $|F|^r$ ($r \in \mathbb{Q}$). -/
theorem norm_eq_q_rpow {x : InftyComplex F} (hx : x ≠ 0) :
    ∃ r : ℚ, ‖x‖ = (Nat.card F : ℝ) ^ (r : ℝ) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp
    (UniformSpace.Completion.denseRange_coe x) ‖x‖ hx_pos
  have hnorm_eq : ‖x‖ = ‖a‖ := by
    rw [← norm_coe F a]
    exact InftyField.norm_eq_of_norm_sub_lt (isNonarchimedean F) (by simpa [dist_eq_norm] using ha)
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_eq; linarith
  rw [hnorm_eq]
  exact InftyAlgCl.norm_eq_q_rpow F ha_ne

/-! #### Perfection and algebraic closedness in positive characteristic -/

/-- `InftyComplex F` is a perfect field: in characteristic $p = \mathrm{char}(F) > 0$,
extracting $p$-th roots on the dense algebraically closed subfield $\overline{K_\infty}$ preserves
Cauchy sequences because $\|u^p - v^p\| = \|u - v\|^p$. -/
instance instPerfectField : PerfectField (InftyComplex F) := by
  obtain ⟨p, hp_char⟩ := CharP.exists F
  have hp_ne_zero : p ≠ 0 := by
    rintro rfl
    have : CharZero F := CharP.charP_to_charZero F
    exact (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective).not_finite ‹Finite F›
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne_zero
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP (InftyAlgCl F) p :=
    (algebraMap F (InftyAlgCl F)).charP_iff_charP p |>.mp inferInstance
  have : CharP (InftyComplex F) p := instCharP F p
  have : ExpChar (InftyAlgCl F) p := ExpChar.prime hp_prime
  have : ExpChar (InftyComplex F) p := ExpChar.prime hp_prime
  have : PerfectRing (InftyAlgCl F) p := inferInstance
  have hsurj : Function.Surjective (frobenius (InftyComplex F) p) := by
    intro y
    have happrox : ∀ n : ℕ, ∃ a : InftyAlgCl F, ‖y - (a : InftyComplex F)‖ < (1 / 2 : ℝ) ^ n := by
      intro n
      obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp
        (UniformSpace.Completion.denseRange_coe y) ((1 / 2 : ℝ) ^ n) (by positivity)
      exact ⟨a, by simpa [dist_eq_norm] using ha⟩
    choose a ha using happrox
    let b : ℕ → InftyAlgCl F := fun n ↦ (frobeniusEquiv (InftyAlgCl F) p).symm (a n)
    have hb_pow : ∀ n, (b n) ^ p = a n := fun n ↦ frobeniusEquiv_symm_pow_p _ _ _
    have hcauchy : CauchySeq (fun n ↦ (b n : InftyComplex F)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos hε p) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hnorm_pow : ‖(b m : InftyComplex F) - (b n : InftyComplex F)‖ ^ p =
          ‖(a m : InftyComplex F) - (a n : InftyComplex F)‖ := by
        rw [← UniformSpace.Completion.coe_sub, ← UniformSpace.Completion.coe_sub,
          norm_coe, norm_coe, ← norm_pow, sub_pow_char, hb_pow, hb_pow]
      have ham_an : ‖(a m : InftyComplex F) - (a n : InftyComplex F)‖ < ε ^ p := by
        rw [show (a m : InftyComplex F) - (a n : InftyComplex F) =
          (y - (a n : InftyComplex F)) + (-(y - (a m : InftyComplex F))) by ring]
        refine ((isNonarchimedean F _ _).trans_lt ?_).trans hN
        rw [norm_neg]
        exact max_lt ((ha n).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn))
          ((ha m).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm))
      rw [dist_eq_norm]
      by_contra hge
      push Not at hge
      linarith [pow_le_pow_left₀ hε.le hge p]
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨z, ?_⟩
    have hpow_lim : Filter.Tendsto (fun n ↦ ((b n : InftyComplex F)) ^ p) Filter.atTop
        (nhds (z ^ p)) := (continuous_pow p).continuousAt.tendsto.comp hz
    have ha_lim : Filter.Tendsto (fun n ↦ (a n : InftyComplex F)) Filter.atTop (nhds y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact ((ha n).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)).trans hN
    have hpow_eq : (fun n ↦ ((b n : InftyComplex F)) ^ p) = fun n ↦ (a n : InftyComplex F) := by
      ext n
      change (UniformSpace.Completion.coeRingHom (b n)) ^ p = UniformSpace.Completion.coeRingHom _
      rw [← map_pow, hb_pow]
    rw [hpow_eq] at hpow_lim
    exact tendsto_nhds_unique hpow_lim ha_lim
  have : PerfectRing (InftyComplex F) p := PerfectRing.ofSurjective _ p hsurj
  exact PerfectRing.toPerfectField (InftyComplex F) p

/-- `InftyComplex F` is algebraically closed.

Over a perfect complete ultrametric field, every irreducible polynomial is separable, so the
Krasner-lemma + root-continuity transfer from the dense algebraically closed subfield
`InftyAlgCl F` succeeds in positive characteristic without requiring `CharZero`. -/
instance isAlgClosed : IsAlgClosed (InftyComplex F) := by
  apply IsAlgClosed.of_exists_root
  intro f fmon firr
  have fnatdeg0 : f.natDegree ≠ 0 := (Irreducible.natDegree_pos firr).ne'
  let E := f.SplittingField
  let : NormedField E := spectralNorm.normedField (InftyComplex F) E
  let : NormedAlgebra (InftyComplex F) E := spectralNorm.normedAlgebra (InftyComplex F) E
  let a := rootOfSplits (SplittingField.splits f)
    (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  have fa0 : f.aeval a = 0 := by
    rw [← eval_map_algebraMap]
    exact eval_rootOfSplits (SplittingField.splits f)
      (by simpa using degree_ne_of_natDegree_ne fnatdeg0)
  classical
  let S : Finset E := {x ∈ (f.rootSet E).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x ↦ ‖a - x‖)
      (Finset.image_nonempty.mpr hS) else 1
  have norm_sub_le : ∀ a' : E, IsConjRoot (InftyComplex F) a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x ↦ ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [minpoly.eq_of_irreducible_of_monic firr fa0 fmon, Finset.mem_filter,
        Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
        Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet ⟨f, fmon, fa0⟩,
        ← minpoly.eq_of_irreducible_of_monic firr fa0 fmon] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      exact norm_pos_iff.mpr (sub_ne_zero.mpr ha'.2.symm)
    · linarith
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g, gmon, gdeg, gcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
      (K := InftyAlgCl F) (L := InftyComplex F) UniformSpace.Completion.denseRange_coe fmon hε
  have hgsplitsE : ((g.map (algebraMap (InftyAlgCl F) (InftyComplex F))).map
      (algebraMap (InftyComplex F) E)).Splits := by
    rw [Polynomial.map_map]
    exact (IsAlgClosed.splits g).map
      ((algebraMap (InftyComplex F) E).comp (algebraMap (InftyAlgCl F) (InftyComplex F)))
  obtain ⟨b, hb, hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
      hε fa0 fmon (gmon.map _) (gdeg ▸ g.natDegree_map _) gcoeff hgsplitsE
  have hab : ‖a - b‖ < δ := by
    have hmax_pos : (0 : ℝ) < max ‖a‖ 1 := by positivity
    rw [← Real.rpow_natCast, ← mul_comm_div, div_self, one_mul,
        ← Real.rpow_mul (div_pos δpos hmax_pos).le, mul_inv_cancel₀] at hab
    · simpa [mul_assoc, div_mul_cancel₀ _ hmax_pos.ne'] using hab
    · simp [fnatdeg0]
    · positivity
  have bbot : b ∈ (⊥ : IntermediateField (InftyComplex F) E) := by
    rw [Polynomial.aroots_def, Splits.roots_map ((IsAlgClosed.splits g).map _),
        Multiset.mem_map] at hb
    obtain ⟨bC, _, hbC⟩ := hb
    exact IntermediateField.mem_bot.mpr ⟨bC, hbC⟩
  simp only [Polynomial.mem_roots', ne_eq, Polynomial.map_eq_zero, Polynomial.IsRoot.def,
    Polynomial.eval_map_algebraMap] at hb
  have hsep : (minpoly (InftyComplex F) a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ⟨f, fmon, fa0⟩)
  have abot : a ∈ (⊥ : IntermediateField (InftyComplex F) E) := by
    have masp : ((minpoly (InftyComplex F) a).map (algebraMap (InftyComplex F) E)).Splits := by
      simpa [minpoly.eq_of_irreducible_of_monic firr fa0 fmon] using SplittingField.splits f
    simpa [IntermediateField.adjoin_simple_eq_bot_iff.mpr bbot] using
      IsKrasner.krasner hsep masp ⟨g.map _, gmon.map _, hb.2⟩
        fun a' h1 h2 ↦ lt_of_lt_of_le hab (norm_sub_le a' h1 h2)
  obtain ⟨aC, haC⟩ := IntermediateField.mem_bot.mp abot
  refine ⟨aC, ?_⟩
  apply_fun algebraMap (InftyComplex F) E
  · rwa [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, haC, map_zero]
  · exact RingHom.injective _

end InftyComplex

/-! ### Valuation subring $\mathcal{O}_{C_\infty}$, residue reduction, and $\overline{F}$-lift -/

/-- The valuation subring $\mathcal{O}_{C_\infty} = \{z \in C_\infty : \|z\| \le 1\}$. -/
def inftyComplexInt (F : Type*) [Field F] [Finite F] : ValuationSubring (InftyComplex F) :=
  (NormedField.valuation (K := InftyComplex F)).valuationSubring

namespace InftyComplex

variable (F : Type*) [Field F] [Finite F]

/-- Membership in $\mathcal{O}_{C_\infty}$ is characterized by $\|z\| \le 1$. -/
@[simp, grind =]
theorem mem_inftyComplexInt_iff {z : InftyComplex F} :
    z ∈ inftyComplexInt F ↔ ‖z‖ ≤ 1 := by
  change (NormedField.valuation (K := InftyComplex F) z : ℝ≥0) ≤ 1 ↔ ‖z‖ ≤ 1
  simp [NormedField.valuation_apply, ← NNReal.coe_le_coe]

/-- Membership in the maximal ideal $\mathfrak{m}_{C_\infty}$ is characterized by $\|z\| < 1$. -/
@[grind =]
theorem mem_maximalIdeal_inftyComplexInt_iff {z : inftyComplexInt F} :
    z ∈ IsLocalRing.maximalIdeal (inftyComplexInt F) ↔ ‖(z : InftyComplex F)‖ < 1 := by
  have h : z ∈ IsLocalRing.maximalIdeal
      (NormedField.valuation (K := InftyComplex F)).valuationSubring ↔
      NormedField.valuation (K := InftyComplex F) (z : InftyComplex F) < 1 :=
    Valuation.mem_maximalIdeal_iff (v := NormedField.valuation (K := InftyComplex F)) (a := z)
  rw [NormedField.valuation_apply, ← NNReal.coe_lt_coe] at h
  exact h

/-- The residue reduction homomorphism $\mathcal{O}_{C_\infty} \to k_{C_\infty}$. -/
def residueMap : inftyComplexInt F →+* IsLocalRing.ResidueField (inftyComplexInt F) :=
  IsLocalRing.residue (inftyComplexInt F)

/-- Kernel criterion for `residueMap`: $\mathrm{residueMap}(z) = 0$ iff $\|z\| < 1$. -/
@[simp, grind =]
theorem residueMap_eq_zero_iff (z : inftyComplexInt F) :
    residueMap F z = 0 ↔ ‖(z : InftyComplex F)‖ < 1 := by
  rw [residueMap, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_inftyComplexInt_iff]

/-- Every element of `InftyComplex F` that is algebraic over $F$ has norm $0$ or $1$. -/
theorem norm_eq_one_of_isIntegral_field {z : InftyComplex F} (hz : z ≠ 0)
    (halg : IsIntegral F z) : ‖z‖ = 1 := by
  let E := IntermediateField.adjoin F ({z} : Set (InftyComplex F))
  have : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional halg
  have : Finite E := Module.finite_of_finite F
  have hzE : (⟨z, IntermediateField.mem_adjoin_simple_self F z⟩ : E) ≠ 0 :=
    fun h0 ↦ hz (congrArg Subtype.val h0)
  let u : Eˣ := Units.mk0 ⟨z, IntermediateField.mem_adjoin_simple_self F z⟩ hzE
  have hzn : z ^ orderOf u = 1 :=
    congrArg (fun x : Eˣ ↦ ((x : E) : InftyComplex F)) (pow_orderOf_eq_one u)
  have hpow1 : ‖z‖ ^ orderOf u = 1 := by rw [← norm_pow, hzn, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (orderOf_pos u).ne').mp hpow1

/-- Any element algebraic over $F$ in `InftyComplex F` lies in $\mathcal{O}_{C_\infty}$. -/
theorem mem_inftyComplexInt_of_isIntegral_field {z : InftyComplex F} (halg : IsIntegral F z) :
    z ∈ inftyComplexInt F := by
  rw [mem_inftyComplexInt_iff]
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_eq_one_of_isIntegral_field F hz halg]

/-- Canonical $F$-algebra embedding of `AlgebraicClosure F` into `InftyComplex F`. -/
def algClosureEmbed : AlgebraicClosure F →ₐ[F] InftyComplex F :=
  IsAlgClosed.lift

/-- The canonical embedding of `AlgebraicClosure F` into `InftyComplex F` takes norm $1$ on
nonzero elements. -/
theorem norm_algClosureEmbed {α : AlgebraicClosure F} (hα : α ≠ 0) :
    ‖algClosureEmbed F α‖ = 1 :=
  norm_eq_one_of_isIntegral_field F (by simpa using hα)
    ((Algebra.IsAlgebraic.isAlgebraic α).isIntegral.map (algClosureEmbed F))

/-- Canonical lift of `AlgebraicClosure F` into the valuation subring $\mathcal{O}_{C_\infty}$. -/
def algClosureLift : AlgebraicClosure F →+* inftyComplexInt F :=
  (algClosureEmbed F).toRingHom.codRestrict (inftyComplexInt F) fun α ↦
    mem_inftyComplexInt_of_isIntegral_field F
      ((Algebra.IsAlgebraic.isAlgebraic α).isIntegral.map (algClosureEmbed F))

/-- Coercing `algClosureLift F α` back to `InftyComplex F` yields `algClosureEmbed F α`. -/
@[simp, grind =]
theorem coe_algClosureLift (α : AlgebraicClosure F) :
    ((algClosureLift F α : inftyComplexInt F) : InftyComplex F) = algClosureEmbed F α := rfl

/-- The valuation subring $\mathcal{O}_{C_\infty}$ is an $F$-algebra via the constant embedding. -/
instance instAlgebraFieldInftyComplexInt : Algebra F (inftyComplexInt F) :=
  ((algebraMap F (InftyComplex F)).codRestrict (inftyComplexInt F) fun _ ↦
    mem_inftyComplexInt_of_isIntegral_field F isIntegral_algebraMap).toAlgebra

/-- The residue field of $\mathcal{O}_{C_\infty}$ is an $F$-algebra. -/
instance instAlgebraFieldResidueField :
    Algebra F (IsLocalRing.ResidueField (inftyComplexInt F)) :=
  ((residueMap F).comp (algebraMap F (inftyComplexInt F))).toAlgebra

private lemma exists_field_sub_norm_lt_one_inftyField {x : InftyField F} (hx : ‖x‖ ≤ 1) :
    ∃ c : F, ‖x - algebraMap F (InftyField F) c‖ < 1 := by
  obtain ⟨p, hp, _⟩ := InftyField.existsUnique_polynomial_add_norm_lt_one F x
  have hp_deg : p.natDegree = 0 := by
    by_contra hpos
    have hp_ne : p ≠ 0 := fun h0 ↦ hpos (by simp [h0])
    have hp_gt : (1 : ℝ) < ‖algebraMap F[X] (InftyField F) p‖ := by
      rw [InftyField.norm_polynomial F hp_ne]
      exact one_lt_pow₀ (one_lt_natCard_real F) hpos
    have hp_le : ‖algebraMap F[X] (InftyField F) p‖ ≤ 1 := by
      have : algebraMap F[X] (InftyField F) p = x + (-(x - algebraMap F[X] (InftyField F) p)) := by
        ring
      rw [this]
      exact (InftyField.isNonarchimedean F _ _).trans (max_le hx (by rw [norm_neg]; exact hp.le))
    linarith
  refine ⟨p.coeff 0, ?_⟩
  have hmap : algebraMap F (InftyField F) (p.coeff 0) = algebraMap F[X] (InftyField F) p := by
    rw [IsScalarTower.algebraMap_apply F F[X] (InftyField F)]
    exact congrArg (algebraMap F[X] (InftyField F))
      (Polynomial.eq_C_of_natDegree_eq_zero hp_deg).symm
  rwa [hmap]

private lemma exists_root_sub_norm_lt_one_of_eval_lt {a : InftyComplex F} {g : F[X]}
    (hg_monic : g.Monic) (heval : ‖(g.map (algebraMap F (InftyComplex F))).eval a‖ < 1) :
    ∃ r : AlgebraicClosure F, ‖a - algClosureEmbed F r‖ < 1 := by
  have hgsplits : (g.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have hgC_eq : g.map (algebraMap F (InftyComplex F)) =
      (g.map (algebraMap F (AlgebraicClosure F))).map (algClosureEmbed F).toRingHom := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact ((algClosureEmbed F).commutes x).symm
  have hfac : (g.map (algebraMap F (InftyComplex F))).eval a =
      ((g.map (algebraMap F (AlgebraicClosure F))).roots.map
        fun r ↦ a - algClosureEmbed F r).prod := by
    have hpoly := hgsplits.eq_prod_roots_of_monic (hg_monic.map (algebraMap F _))
    rw [hgC_eq, hpoly, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map]
  rw [hfac] at heval
  have hprod_lt : ((g.map (algebraMap F (AlgebraicClosure F))).roots.map
      fun r ↦ ‖a - algClosureEmbed F r‖).prod < 1 := by
    simpa [NormedField.toMulRingNorm, Multiset.prod_hom'] using heval
  by_contra hge
  push Not at hge
  have h1 : (1 : ℝ≥0) ≤ ((g.map (algebraMap F (AlgebraicClosure F))).roots.map
      fun r ↦ ‖a - algClosureEmbed F r‖₊).prod :=
    Multiset.one_le_prod_of_one_le fun x hx ↦ by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
      exact NNReal.coe_le_coe.mp (hge r)
  have h1' : (1 : ℝ) ≤ ((g.map (algebraMap F (AlgebraicClosure F))).roots.map
      fun r ↦ ‖a - algClosureEmbed F r‖).prod := by
    simpa [NNReal.coe_multiset_prod, Multiset.map_map, Function.comp_def] using
      (NNReal.coe_le_coe.mpr h1)
  linarith

private lemma exists_algClosure_sub_norm_lt_one_aux {z : InftyComplex F} (hz : ‖z‖ ≤ 1) :
    ∃ α : AlgebraicClosure F, ‖z - algClosureEmbed F α‖ < 1 := by
  by_cases hlt : ‖z‖ < 1
  · exact ⟨0, by simpa using hlt⟩
  · obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp
      (UniformSpace.Completion.denseRange_coe z) 1 zero_lt_one
    have hza : ‖z - (a : InftyComplex F)‖ < 1 := by simpa [dist_eq_norm] using ha
    have ha_le : ‖a‖ ≤ 1 := by
      have : (a : InftyComplex F) = z + (-(z - (a : InftyComplex F))) := by ring
      rw [← norm_coe F a, this]
      exact (isNonarchimedean F _ _).trans (max_le hz (by rw [norm_neg]; exact hza.le))
    set f := minpoly (InftyField F) a
    have hf_monic : f.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    have hf_coeff_le : ∀ i, ‖f.coeff i‖ ≤ 1 := (spectralValue_le_one_iff hf_monic).mp ha_le
    choose c hc using fun i ↦ exists_field_sub_norm_lt_one_inftyField F (hf_coeff_le i)
    let g : F[X] :=
      ∑ i ∈ Finset.range f.natDegree, Polynomial.C (c i) * (Polynomial.X : F[X]) ^ i +
        (Polynomial.X : F[X]) ^ f.natDegree
    have hg_deg_lt :
        (∑ i ∈ Finset.range f.natDegree, Polynomial.C (c i) * (Polynomial.X : F[X]) ^ i).degree <
        ((Polynomial.X : F[X]) ^ f.natDegree).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe f.natDegree)).mpr fun i hi ↦
          (Polynomial.degree_C_mul_X_pow_le i (c i)).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))
    have hg_monic : g.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt hg_deg_lt]
      exact Polynomial.monic_X_pow _
    have hg_natDeg : g.natDegree = f.natDegree := by
      rw [Polynomial.natDegree_add_eq_right_of_degree_lt hg_deg_lt, Polynomial.natDegree_X_pow]
    set gC : (InftyComplex F)[X] := g.map (algebraMap F (InftyComplex F))
    set fC : (InftyComplex F)[X] := f.map (algebraMap (InftyField F) (InftyComplex F))
    have hfaC : fC.eval (a : InftyComplex F) = 0 := by
      have h1 : Polynomial.aeval a f = 0 := minpoly.aeval (InftyField F) a
      have hcomp : algebraMap (InftyField F) (InftyComplex F) =
          (UniformSpace.Completion.coeRingHom : InftyAlgCl F →+* InftyComplex F).comp
            (algebraMap (InftyField F) (InftyAlgCl F)) := rfl
      have h2 : fC.eval (a : InftyComplex F) =
          UniformSpace.Completion.coeRingHom (Polynomial.aeval a f) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        change (f.map (algebraMap (InftyField F) (InftyComplex F))).eval
          (UniformSpace.Completion.coeRingHom a) = _
        rw [hcomp, ← Polynomial.map_map, Polynomial.eval_map_apply]
      rw [h2, h1, map_zero]
    have hdiff_coeff : ∀ i, ‖gC.coeff i - fC.coeff i‖ < 1 := by
      intro i
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      by_cases hi : i < f.natDegree
      · have hgc : g.coeff i = c i := by
          simp [g, Polynomial.coeff_X_pow, hi.ne, Finset.mem_range.mpr hi]
        rw [hgc, IsScalarTower.algebraMap_apply F (InftyField F) (InftyComplex F),
          ← _root_.map_sub, norm_algebraMap_inftyField, norm_sub_rev]
        exact hc i
      · by_cases heq : i = f.natDegree
        · subst heq
          rw [← hg_natDeg, hg_monic.coeff_natDegree, hg_natDeg, hf_monic.coeff_natDegree,
            map_one, map_one, sub_self, norm_zero]
          exact zero_lt_one
        · have hgt : f.natDegree < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg_natDeg.symm ▸ hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, map_zero, sub_self, norm_zero]
          exact zero_lt_one
    have hgC_eval_lt : ‖gC.eval (a : InftyComplex F)‖ < 1 := by
      have hdeg_le : (gC - fC).natDegree < f.natDegree + 1 :=
        (Polynomial.natDegree_sub_le gC fC).trans_lt
          ((max_le (Polynomial.natDegree_map_le.trans hg_natDeg.le)
            Polynomial.natDegree_map_le).trans_lt (Nat.lt_succ_self _))
      rw [show gC.eval (a : InftyComplex F) = (gC - fC).eval (a : InftyComplex F) by
        rw [Polynomial.eval_sub, hfaC, sub_zero],
        (gC - fC).as_sum_range' (f.natDegree + 1) hdeg_le, Polynomial.eval_finsetSum]
      refine (Finset.Nonempty.norm_sum_le_sup'_norm Finset.nonempty_range_add_one _).trans_lt ?_
      rw [Finset.sup'_lt_iff]
      intro i _
      rw [Polynomial.eval_monomial, Polynomial.coeff_sub, norm_mul, norm_pow, norm_coe]
      calc ‖gC.coeff i - fC.coeff i‖ * ‖a‖ ^ i
          ≤ ‖gC.coeff i - fC.coeff i‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg a) ha_le) (norm_nonneg _)
        _ < 1 := by simpa using hdiff_coeff i
    obtain ⟨r, hr⟩ := exists_root_sub_norm_lt_one_of_eval_lt F hg_monic hgC_eval_lt
    refine ⟨r, ?_⟩
    rw [show z - algClosureEmbed F r =
      (z - (a : InftyComplex F)) + ((a : InftyComplex F) - algClosureEmbed F r) by ring]
    exact (isNonarchimedean F _ _).trans_lt (max_lt hza hr)

/-- Unique Teichmüller-type decomposition on $\mathcal{O}_{C_\infty}$: every $z \in C_\infty$ with
$\|z\| \le 1$ decomposes uniquely as $z = \bar{z} + x$ with $\bar{z} \in \overline{F}$ (embedded
via `algClosureEmbed F`) and $\|x\| < 1$. -/
theorem existsUnique_algClosure_add_norm_lt_one {z : InftyComplex F} (hz : ‖z‖ ≤ 1) :
    ∃! α : AlgebraicClosure F, ‖z - algClosureEmbed F α‖ < 1 := by
  obtain ⟨α, hα⟩ := exists_algClosure_sub_norm_lt_one_aux F hz
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  by_contra hne
  have hnorm1 : ‖algClosureEmbed F (β - α)‖ = 1 :=
    norm_algClosureEmbed F (sub_ne_zero.mpr hne)
  have hlt1 : ‖algClosureEmbed F (β - α)‖ < 1 := by
    rw [show algClosureEmbed F (β - α) =
      (z - algClosureEmbed F α) + (-(z - algClosureEmbed F β)) by rw [_root_.map_sub]; ring]
    exact (isNonarchimedean F _ _).trans_lt (max_lt hα (by rwa [norm_neg]))
  linarith

/-- The composite map `AlgebraicClosure F →+* ResidueField (inftyComplexInt F)` is bijective
(identifying the residue field of $C_\infty$ with $\overline{F}$). -/
theorem bijective_residueMap_comp_algClosureLift :
    Function.Bijective ((residueMap F).comp (algClosureLift F)) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨α, hα, _⟩ := existsUnique_algClosure_add_norm_lt_one F
    ((mem_inftyComplexInt_iff F).mp z.property)
  refine ⟨α, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero]
  change residueMap F (algClosureLift F α) - residueMap F z = 0
  rw [← (residueMap F).map_sub, residueMap_eq_zero_iff]
  simpa [coe_algClosureLift, norm_sub_rev] using hα

/-- Canonical ring isomorphism identifying `AlgebraicClosure F` with the residue field of
`InftyComplex F`. -/
def algClosureEquivResidueField :
    AlgebraicClosure F ≃+* IsLocalRing.ResidueField (inftyComplexInt F) :=
  RingEquiv.ofBijective ((residueMap F).comp (algClosureLift F))
    (bijective_residueMap_comp_algClosureLift F)

/-- Evaluation of `algClosureEquivResidueField F` as `residueMap F ∘ algClosureLift F`. -/
@[simp, grind =]
theorem algClosureEquivResidueField_apply (α : AlgebraicClosure F) :
    algClosureEquivResidueField F α = residueMap F (algClosureLift F α) := rfl

end InftyComplex

/-! ### Non-vacuity witnesses over $\mathbb{F}_2$ and $\mathbb{F}_3$ -/

section Witnesses

/-- Non-vacuity witness over $\mathbb{F}_2$: $\|T\|_\infty = 2$ in $K_\infty(\mathbb{F}_2)$,
`InftyComplex (ZMod 2)` has characteristic $2$, is complete, ultrametric, perfect, and
algebraically closed, and carries compatible algebra towers from $\mathbb{F}_2[X]$ and
$\mathbb{F}_2(X)$. -/
theorem witness_zmod2 :
    ‖algebraMap (RatFunc (ZMod 2)) (InftyField (ZMod 2)) RatFunc.X‖ = 2 ∧
      CharP (InftyComplex (ZMod 2)) 2 ∧
      PerfectField (InftyComplex (ZMod 2)) ∧
      IsAlgClosed (InftyComplex (ZMod 2)) ∧
      CompleteSpace (InftyComplex (ZMod 2)) ∧
      IsUltrametricDist (InftyComplex (ZMod 2)) ∧
      IsScalarTower (ZMod 2) (RatFunc (ZMod 2)) (InftyComplex (ZMod 2)) ∧
      IsScalarTower (ZMod 2)[X] (InftyField (ZMod 2)) (InftyComplex (ZMod 2)) := by
  refine ⟨?_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  rw [InftyField.norm_T]
  norm_num

/-- Non-vacuity witness over $\mathbb{F}_3$: $\|T\|_\infty = 3$ in $K_\infty(\mathbb{F}_3)$ and
`InftyComplex (ZMod 3)` has characteristic $3$, is complete, ultrametric, perfect, and
algebraically closed, and carries compatible algebra towers from $\mathbb{F}_3[X]$ and
$\mathbb{F}_3(X)$. -/
theorem witness_zmod3 :
    ‖algebraMap (RatFunc (ZMod 3)) (InftyField (ZMod 3)) RatFunc.X‖ = 3 ∧
      CharP (InftyComplex (ZMod 3)) 3 ∧
      PerfectField (InftyComplex (ZMod 3)) ∧
      IsAlgClosed (InftyComplex (ZMod 3)) ∧
      CompleteSpace (InftyComplex (ZMod 3)) ∧
      IsUltrametricDist (InftyComplex (ZMod 3)) ∧
      IsScalarTower (ZMod 3) (RatFunc (ZMod 3)) (InftyComplex (ZMod 3)) ∧
      IsScalarTower (ZMod 3)[X] (InftyField (ZMod 3)) (InftyComplex (ZMod 3)) := by
  refine ⟨?_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  rw [InftyField.norm_T]
  norm_num

end Witnesses

end RatFunc
