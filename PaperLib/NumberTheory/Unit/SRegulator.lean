module

public import TauCeti.NumberTheory.Height.Absolute
public import TauCeti.NumberTheory.NumberField.SUnits.Rat.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.Algebra.Order.BigOperators.Factorial
import TauCeti.Algebra.Polynomial.Card.RootSetUnion
import TauCeti.Analysis.Convex.L1Ball
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Effective Height Gaps and $S$-Regulator Bounds for Number Fields

For an algebraic number field $K$ of degree $d = [K : \mathbb{Q}]$ and unit rank
$r = \mathrm{rank}(\mathcal{O}_K^\times)$, and for a finite set $S$ of height-one prime ideals of
$\mathcal{O}_K$, the $S$-unit lattice $\Lambda_S(K) = \ell_S(\mathcal{O}_{K, S}^\times)$ is a full
$\mathbb{Z}$-lattice of rank $t = r + |S|$ in the $S$-logarithmic coordinate space $V_S(K)$ with
Lebesgue covolume equal to the $S$-regulator $R_S(K) > 0$.

This module establishes unconditional, closed-form lower and upper bounds for logarithmic heights
of nontorsion algebraic elements, reduced fundamental systems of $S$-units, and $S$-regulators:

1. **Explicit Northcott–Mahler count and height gap**: Mignotte's coefficient bound for integer
   polynomials of degree at most $d$ and Mahler measure at most $2$ bounds the number of algebraic
   elements $z$ of degree at most $d$ with $M(z) \le 2$ in any characteristic-zero field by
   `PaperLib.mahlerPowerCountBound` $d = d \prod_{i=0}^d (4 \binom{d}{i} + 1)$. Applying the
   pigeonhole principle to powers $1, x, \dots, x^{N_{\mathrm{Mah}}(d)}$ yields an explicit
   degree-only absolute logarithmic height gap `PaperLib.algAbsHeightLowerBound` $d \le h(x)$ for
   every nonzero algebraic element $x$ of infinite multiplicative order, together with the relative
   logarithmic height gap `PaperLib.algRelHeightLowerBound` $d \le h_K(x)$ on number fields and
   nontorsion $S$-units.
2. **Hadamard upper bounds and Bugeaud–Győry reduced fundamental $S$-systems**: Combining the
   determinant formula for $R_S(K)$ with Hadamard's $\ell^1$ row-sum determinant inequality bounds
   $R_S(K)$ above by $(2 d)^t \prod_i h(\varepsilon_i)$ for every fundamental system $\varepsilon$
   of $S$-units. Conversely, Minkowski's second theorem for the $\ell^1$ unit cross-polytope of
   volume $2^t / t!$ in $V_S(K)$ and Cassels' gauge-basis lemma produce a reduced fundamental
   system $\varepsilon$ of $S$-units with
   $\prod_{i=1}^t h(\varepsilon_i) \le \frac{(t!)^2}{2^{t - 1} d^t} R_S(K)$.
3. **Explicit $S$-regulator lower bound and sharpness over $\mathbb{Q}$**: Combining the successive
   minima $S$-units with the relative height gap yields the unconditional positive lower bound
   `PaperLib.NumberField.SUnit.sRegulatorLowerBound` $d\,t = c_{\mathrm{rel}}(d)^t / t! \le R_S(K)$,
   with sharp evaluations over $\mathbb{Q}$ at $S = \emptyset$ and $S = \{v_p\}$.

## Main declarations

* `PaperLib.mahlerPowerCountBound`, `PaperLib.algAbsHeightLowerBound`,
  `PaperLib.algRelHeightLowerBound`: explicit Northcott–Mahler root count at threshold $2$ and the
  resulting absolute and relative logarithmic height-gap functions.
* `PaperLib.ncard_setOf_mahlerMeasure_le_two`,
  `PaperLib.finite_and_ncard_setOf_mahlerMeasure_le_two`: explicit finiteness and cardinality bound
  $\le N_{\mathrm{Mah}}(d)$ for algebraic elements of degree $\le d$ and Mahler measure $\le 2$.
* `PaperLib.algAbsHeightLowerBound_le_absLogHeight₁`,
  `PaperLib.algAbsHeightLowerBound_le_absLogHeight₁_of_numberField`,
  `PaperLib.algRelHeightLowerBound_le_logHeight₁`,
  `PaperLib.NumberField.SUnit.algRelHeightLowerBound_le_logHeight₁`,
  `PaperLib.NumberField.SUnit.algRelHeightLowerBound_le_sum_abs_logEmbedding`: explicit absolute and
  relative logarithmic height gaps for nontorsion algebraic elements and $S$-units.
* `PaperLib.NumberField.SUnit.regulator_le_prod_sum_abs_logEmbedding`,
  `PaperLib.NumberField.SUnit.regulator_le_prod_logHeight₁`,
  `PaperLib.NumberField.SUnit.regulator_le_prod_absLogHeight₁`: Hadamard $\ell^1$ and Weil-height
  upper bounds on the $S$-regulator for any fundamental system of $S$-units.
* `PaperLib.NumberField.SUnit.exists_linearIndependent_prod_sum_abs_logEmbedding_le`,
  `PaperLib.NumberField.SUnit.exists_isFundSystem_prod_logHeight₁_le`,
  `PaperLib.NumberField.SUnit.exists_isFundSystem_prod_absLogHeight₁_le`: Minkowski
  successive-minima $S$-units and Bugeaud–Győry reduced fundamental systems of $S$-units.
* `PaperLib.NumberField.SUnit.sRegulatorLowerBound`,
  `PaperLib.NumberField.SUnit.sRegulatorLowerBound_le_regulator`,
  `PaperLib.NumberField.SUnit.sRegulatorLowerBound_rat_empty_eq_regulator`,
  `PaperLib.NumberField.SUnit.regulator_rat_singleton`,
  `PaperLib.NumberField.SUnit.absLogHeight₁_primeUnit_rat_singleton`: explicit degree-and-rank lower
  bound for $R_S(K)$ and exact sharpness evaluations over $\mathbb{Q}$.

## References

* Peter Koymans, Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups*,
  arXiv:2309.07204 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Height IntermediateField IsDedekindDomain Module NumberField
  NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem Polynomial
  Rat.HeightOneSpectrum TauCeti.SUnit

namespace PaperLib

/-! ### Explicit Mahler-measure root count and algebraic height-gap constants -/

/-- Explicit upper bound $N_{\mathrm{Mah}}(d) = d \prod_{i=0}^d (4 \binom{d}{i} + 1)$ on the number
of algebraic elements of degree at most $d$ and Mahler measure at most $2$ in a characteristic-zero
field. -/
def mahlerPowerCountBound (d : ℕ) : ℕ :=
  d * ∏ i ∈ Finset.range (d + 1), (4 * d.choose i + 1)

/-- Defining formula for `PaperLib.mahlerPowerCountBound`. -/
theorem mahlerPowerCountBound_def (d : ℕ) :
    mahlerPowerCountBound d = d * ∏ i ∈ Finset.range (d + 1), (4 * d.choose i + 1) :=
  (rfl)

/-- At degree $d = 0$, the explicit Mahler-measure root-count bound vanishes. -/
@[simp, grind =]
theorem mahlerPowerCountBound_zero : mahlerPowerCountBound 0 = 0 := by
  simp [mahlerPowerCountBound]

/-- For $d \ge 1$, the Mahler-measure root-count bound $N_{\mathrm{Mah}}(d)$ is strictly
positive. -/
theorem mahlerPowerCountBound_pos {d : ℕ} (hd : 1 ≤ d) : 0 < mahlerPowerCountBound d := by
  rw [mahlerPowerCountBound_def]
  exact Nat.mul_pos hd (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)

/-- Explicit degree-only lower bound $c_{\mathrm{abs}}(d)$ on the absolute logarithmic Weil height
of any nonzero nontorsion algebraic number of degree at most $d$, equal to
$\frac{\log 2}{d(N_{\mathrm{Mah}}(d) + 1)}$ for $d \ge 1$ and $\log 2$ at $d = 0$. -/
noncomputable def algAbsHeightLowerBound (d : ℕ) : ℝ :=
  if d = 0 then Real.log 2 else Real.log 2 / ((d : ℝ) * (mahlerPowerCountBound d + 1))

/-- Defining formula for `PaperLib.algAbsHeightLowerBound`. -/
theorem algAbsHeightLowerBound_def (d : ℕ) :
    algAbsHeightLowerBound d =
      if d = 0 then Real.log 2 else Real.log 2 / ((d : ℝ) * (mahlerPowerCountBound d + 1)) :=
  (rfl)

/-- At degree $d = 0$, the explicit absolute logarithmic height-gap bound evaluates to $\log 2$. -/
@[simp, grind =]
theorem algAbsHeightLowerBound_zero : algAbsHeightLowerBound 0 = Real.log 2 := by
  simp [algAbsHeightLowerBound]

/-- For every nonzero degree $d \ne 0$, `algAbsHeightLowerBound d` equals
$\frac{\log 2}{d(N_{\mathrm{Mah}}(d) + 1)}$. -/
theorem algAbsHeightLowerBound_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    algAbsHeightLowerBound d = Real.log 2 / ((d : ℝ) * (mahlerPowerCountBound d + 1)) := by
  simp [algAbsHeightLowerBound, hd]

/-- The explicit absolute logarithmic height-gap bound $c_{\mathrm{abs}}(d)$ is strictly positive
for every $d \in \mathbb{N}$. -/
theorem algAbsHeightLowerBound_pos (d : ℕ) : 0 < algAbsHeightLowerBound d := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact Real.log_pos one_lt_two
  · rw [algAbsHeightLowerBound_of_ne_zero hd]
    have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    exact div_pos (Real.log_pos one_lt_two) (by positivity)

/-- Explicit degree-only lower bound
$c_{\mathrm{rel}}(d) = \frac{\log 2}{N_{\mathrm{Mah}}(d) + 1}$ on the relative logarithmic Weil
height $h_K(x) = [K : \mathbb{Q}]\, h(x)$ of a nonzero nontorsion element of a degree-$d$ number
field. -/
noncomputable def algRelHeightLowerBound (d : ℕ) : ℝ :=
  Real.log 2 / (mahlerPowerCountBound d + 1)

/-- Defining formula for `PaperLib.algRelHeightLowerBound`. -/
theorem algRelHeightLowerBound_def (d : ℕ) :
    algRelHeightLowerBound d = Real.log 2 / (mahlerPowerCountBound d + 1) :=
  (rfl)

/-- At degree $d = 0$, the explicit relative logarithmic height-gap bound evaluates to $\log 2$. -/
@[simp, grind =]
theorem algRelHeightLowerBound_zero : algRelHeightLowerBound 0 = Real.log 2 := by
  simp [algRelHeightLowerBound]

/-- The explicit relative logarithmic height-gap bound $c_{\mathrm{rel}}(d)$ is strictly positive
for every $d \in \mathbb{N}$. -/
theorem algRelHeightLowerBound_pos (d : ℕ) : 0 < algRelHeightLowerBound d :=
  div_pos (Real.log_pos one_lt_two) (by positivity)

/-- For every nonzero degree $d \ne 0$, multiplying the absolute height-gap bound by $d$ recovers
the relative height-gap bound. -/
@[simp]
theorem mul_algAbsHeightLowerBound {d : ℕ} (hd : d ≠ 0) :
    (d : ℝ) * algAbsHeightLowerBound d = algRelHeightLowerBound d := by
  rw [algAbsHeightLowerBound_of_ne_zero hd, algRelHeightLowerBound_def]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp

/-- For every nonzero degree $d \ne 0$, the absolute height-gap bound equals the relative
height-gap bound divided by $d$. -/
theorem algAbsHeightLowerBound_eq_div {d : ℕ} (hd : d ≠ 0) :
    algAbsHeightLowerBound d = algRelHeightLowerBound d / d := by
  rw [← mul_algAbsHeightLowerBound hd]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp

/-! ### Explicit Northcott–Mahler count and height gap on fields -/

section Field

open TauCeti (mahlerMeasure primitiveMinpoly natDegree_primitiveMinpoly mahlerMeasure_def
  primitiveMinpoly_ne_zero aeval_primitiveMinpoly finite_setOf_mahlerMeasure_le
  log_mahlerMeasure_eq_mul_absLogHeight₁ one_le_mahlerMeasure)

variable {F : Type*} [Field F] [CharZero F]

/-- In any characteristic-zero field $F$, the set of algebraic elements $z \in F$ over $\mathbb{Q}$
of degree at most $d$ and Mahler measure at most $2$ has cardinality at most
$N_{\mathrm{Mah}}(d)$. -/
theorem ncard_setOf_mahlerMeasure_le_two (d : ℕ) :
    {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2}.ncard ≤
      mahlerPowerCountBound d := by
  classical
  set t : Set ℤ[X] :=
    {p : ℤ[X] | p.natDegree ≤ d ∧ (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (2 : NNReal)}
  have ht_fin : t.Finite := Polynomial.finite_mahlerMeasure_le d 2
  have ht_card : t.ncard ≤ ∏ i ∈ Finset.range (d + 1), (4 * d.choose i + 1) := by
    refine (Polynomial.card_mahlerMeasure_le_prod d 2).trans_eq ?_
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfl : ⌊(d.choose i : NNReal) * (2 : NNReal)⌋₊ = 2 * d.choose i := by
      have hcast : (d.choose i : NNReal) * (2 : NNReal) = ((2 * d.choose i : ℕ) : NNReal) := by
        push_cast
        ring
      rw [hcast, Nat.floor_natCast]
    rw [hfl]
    omega
  have hsub : {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2} ⊆
      ⋃ f ∈ t, ((f.map (Int.castRingHom F)).roots.toFinset : Set F) := by
    rintro z ⟨hz, hdeg, hM⟩
    refine Set.mem_biUnion (x := primitiveMinpoly z)
      ⟨by rwa [natDegree_primitiveMinpoly], by simpa [mahlerMeasure_def] using hM⟩ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots_map_of_injective
      (Int.castRingHom F).injective_int (primitiveMinpoly_ne_zero z)]
    simpa [aeval_def] using aeval_primitiveMinpoly hz
  have hu_fin : (⋃ f ∈ t, ((f.map (Int.castRingHom F)).roots.toFinset : Set F)).Finite :=
    ht_fin.biUnion fun _ _ ↦ Finset.finite_toSet _
  calc {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2}.ncard
      ≤ (⋃ f ∈ t, ((f.map (Int.castRingHom F)).roots.toFinset : Set F)).ncard :=
        Set.ncard_le_ncard hsub hu_fin
    _ ≤ t.ncard * d :=
        TauCeti.Polynomial.ncard_biUnion_roots_map_le (Int.castRingHom F) ht_fin fun _ hf ↦ hf.1
    _ = d * t.ncard := mul_comm _ _
    _ ≤ mahlerPowerCountBound d := by
        rw [mahlerPowerCountBound_def]
        exact Nat.mul_le_mul_left d ht_card

/-- Explicit Northcott theorem at Mahler-measure threshold $2$: in any characteristic-zero field
$F$, the set of algebraic elements over $\mathbb{Q}$ of degree at most $d$ and Mahler measure at
most $2$ is finite of cardinality at most $N_{\mathrm{Mah}}(d)$. -/
theorem finite_and_ncard_setOf_mahlerMeasure_le_two (d : ℕ) :
    {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2}.Finite ∧
      {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2}.ncard ≤
        mahlerPowerCountBound d :=
  ⟨finite_setOf_mahlerMeasure_le d 2, ncard_setOf_mahlerMeasure_le_two d⟩

/-- **Explicit absolute logarithmic height gap.** In a characteristic-zero field $F$, every nonzero
element $x \in F$ algebraic over $\mathbb{Q}$ of degree at most $d$ ($d \ge 1$ is automatic from
algebraicity) and infinite multiplicative order satisfies
$c_{\mathrm{abs}}(d) \le h(x)$. -/
theorem algAbsHeightLowerBound_le_absLogHeight₁ {x : F} (hx : IsAlgebraic ℚ x) (hx0 : x ≠ 0)
    (hxord : ¬IsOfFinOrder x) {d : ℕ} (hdeg : (minpoly ℚ x).natDegree ≤ d) :
    algAbsHeightLowerBound d ≤ absLogHeight₁ x := by
  classical
  have hd_pos : 0 < d := (minpoly.natDegree_pos hx.isIntegral).trans_le hdeg
  have hd_ne : d ≠ 0 := hd_pos.ne'
  rw [algAbsHeightLowerBound_of_ne_zero hd_ne]
  set N := mahlerPowerCountBound d
  set S := {z : F | IsAlgebraic ℚ z ∧ (minpoly ℚ z).natDegree ≤ d ∧ mahlerMeasure z ≤ 2}
  have hS_fin : S.Finite := finite_setOf_mahlerMeasure_le d 2
  have hS_card : S.ncard ≤ N := ncard_setOf_mahlerMeasure_le_two d
  by_contra! hsmall
  have hdN_pos : (0 : ℝ) < (d : ℝ) * (N + 1) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    positivity
  have hmul : (d : ℝ) * (N + 1) * absLogHeight₁ x < Real.log 2 :=
    (lt_div_iff₀' hdN_pos).mp hsmall
  have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have hpow_mem (j : ℕ) (hj : j < N + 1) : x ^ j ∈ S := by
    have hxj_int : IsIntegral ℚ (x ^ j) := hx.isIntegral.pow j
    have hxj_deg : (minpoly ℚ (x ^ j)).natDegree ≤ d := by
      have hsub : (ℚ⟮x ^ j⟯).toSubmodule ≤ (ℚ⟮x⟯).toSubmodule :=
        adjoin_simple_le_iff.mpr (Subsemiring.pow_mem _ (mem_adjoin_simple_self ℚ x) j)
      calc (minpoly ℚ (x ^ j)).natDegree
          = finrank ℚ ℚ⟮x ^ j⟯ := (adjoin.finrank hxj_int).symm
        _ = finrank ℚ (ℚ⟮x ^ j⟯).toSubmodule := rfl
        _ ≤ finrank ℚ (ℚ⟮x⟯).toSubmodule := Submodule.finrank_mono hsub
        _ = finrank ℚ ℚ⟮x⟯ := rfl
        _ = (minpoly ℚ x).natDegree := adjoin.finrank hx.isIntegral
        _ ≤ d := hdeg
    refine ⟨hxj_int.isAlgebraic, hxj_deg, ?_⟩
    have hlog : Real.log (mahlerMeasure (x ^ j)) < Real.log 2 := by
      rw [log_mahlerMeasure_eq_mul_absLogHeight₁, absLogHeight₁_pow]
      have h1 : ((minpoly ℚ (x ^ j)).natDegree : ℝ) ≤ d := Nat.cast_le.mpr hxj_deg
      have h2 : (j : ℝ) ≤ N + 1 := by exact_mod_cast hj.le
      have hh : 0 ≤ absLogHeight₁ x := zero_le_absLogHeight₁ x
      calc ((minpoly ℚ (x ^ j)).natDegree : ℝ) * ((j : ℝ) * absLogHeight₁ x)
          ≤ (d : ℝ) * ((N + 1 : ℝ) * absLogHeight₁ x) := by gcongr
        _ = (d : ℝ) * (N + 1) * absLogHeight₁ x := by ring
        _ < Real.log 2 := hmul
    have hM_pos : 0 < mahlerMeasure (x ^ j) := zero_lt_one.trans_le (one_le_mahlerMeasure _)
    exact ((Real.log_lt_log_iff hM_pos zero_lt_two).mp hlog).le
  have hinj : Function.Injective fun j : ℕ ↦ x ^ j := by
    have hxord' : ¬IsOfFinOrder (Units.mk0 x hx0) := by
      simpa only [← Units.isOfFinOrder_val, Units.val_mk0] using hxord
    intro i j hij
    apply injective_pow_iff_not_isOfFinOrder.mpr hxord'
    apply Units.val_injective
    simpa using hij
  have := Set.le_ncard_of_inj_on_range (fun j ↦ x ^ j) hpow_mem
    (fun _ _ _ _ h ↦ hinj h) hS_fin
  omega

end Field

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Every nonzero element $x$ of infinite multiplicative order in a number field $K$ satisfies
$c_{\mathrm{abs}}([K : \mathbb{Q}]) \le h(x)$. -/
theorem algAbsHeightLowerBound_le_absLogHeight₁_of_numberField {x : K} (hx0 : x ≠ 0)
    (hxord : ¬IsOfFinOrder x) :
    algAbsHeightLowerBound (finrank ℚ K) ≤ absLogHeight₁ x :=
  algAbsHeightLowerBound_le_absLogHeight₁ (Algebra.IsAlgebraic.isAlgebraic x) hx0 hxord
    (minpoly.natDegree_le x)

/-- Every nonzero element $x$ of infinite multiplicative order in a number field $K$ satisfies
$c_{\mathrm{rel}}([K : \mathbb{Q}]) \le h_K(x)$. -/
theorem algRelHeightLowerBound_le_logHeight₁ {x : K} (hx0 : x ≠ 0) (hxord : ¬IsOfFinOrder x) :
    algRelHeightLowerBound (finrank ℚ K) ≤ logHeight₁ x := by
  have hd_ne : finrank ℚ K ≠ 0 := finrank_pos.ne'
  have h := mul_le_mul_of_nonneg_left
    (algAbsHeightLowerBound_le_absLogHeight₁_of_numberField hx0 hxord)
    (Nat.cast_nonneg (finrank ℚ K))
  rw [mul_algAbsHeightLowerBound hd_ne, absLogHeight₁_eq_div,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd_ne)] at h
  exact h

end NumberField

end PaperLib

namespace PaperLib.NumberField.SUnit

open TauCeti.NumberField.SUnit

/-! ### Height gaps, Hadamard upper bounds, and reduced fundamental systems for $S$-units -/

section General

variable {K : Type*} [Field K] [NumberField K]

/-- Every nontorsion $S$-unit $u \in \mathcal{O}_{K, S}^\times \setminus
\mathcal{O}_{K, S, \mathrm{tors}}^\times$ has relative logarithmic Weil height at least
$c_{\mathrm{rel}}([K : \mathbb{Q}])$. -/
theorem algRelHeightLowerBound_le_logHeight₁
    {S : Set (HeightOneSpectrum (𝓞 K))} {u : S.unit K}
    (hu : u ∉ CommGroup.torsion (S.unit K)) :
    PaperLib.algRelHeightLowerBound (finrank ℚ K) ≤ logHeight₁ ((u : Kˣ) : K) := by
  refine PaperLib.algRelHeightLowerBound_le_logHeight₁ (u : Kˣ).ne_zero fun hord ↦ hu ?_
  rw [CommGroup.mem_torsion]
  exact Submonoid.isOfFinOrder_coe.mp (Units.isOfFinOrder_val.mp hord)

/-- Every nontorsion $S$-unit $u$ has $S$-logarithmic $\ell^1$ norm at least
$c_{\mathrm{rel}}([K : \mathbb{Q}])$. -/
theorem algRelHeightLowerBound_le_sum_abs_logEmbedding
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    [Fintype ({w : InfinitePlace K // w ≠ w₀} ⊕ S)]
    {u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hu : u ∉ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K)) :
    PaperLib.algRelHeightLowerBound (finrank ℚ K) ≤
      ∑ k, |logEmbedding S (Additive.ofMul u) k| := by
  refine (algRelHeightLowerBound_le_logHeight₁ hu).trans ?_
  classical
  convert logHeight₁_le_sum_abs_logEmbedding S u

/-- **Hadamard's $\ell^1$ bound for the $S$-regulator.** For any fundamental system $\varepsilon$
of $S$-units of $K$, the $S$-regulator is bounded above by the product of the $\ell^1$ norms of
the $S$-logarithmic embeddings $\ell_S(\varepsilon_i)$. -/
theorem regulator_le_prod_sum_abs_logEmbedding
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    [Fintype ({w : InfinitePlace K // w ≠ w₀} ⊕ S)]
    {ι : Type*} [Fintype ι]
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    regulator S ≤ ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (ε i)) k| := by
  classical
  have hcard : Fintype.card ι = Fintype.card ({w : InfinitePlace K // w ≠ w₀} ⊕ S) := by
    rw [← Nat.card_eq_fintype_card, hε.card_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      ← Module.finrank_fintype_fun_eq_card ℝ, finrank_logSpace]
  let e : ι ≃ ({w : InfinitePlace K // w ≠ w₀} ⊕ S) := Fintype.equivOfCardEq hcard
  rw [regulator_eq_abs_det hε.closure_sup_torsion_eq_top w₀ e]
  refine (Matrix.abs_det_le_prod_sum_abs _).trans_eq ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Fintype.sum_equiv e _ _ fun k ↦ by rcases hk : e k with w | v <;> simp [hk]

/-- **Hadamard's relative-height bound for the $S$-regulator.** For any fundamental system
$\varepsilon$ of $S$-units of $K$, one has
$R_S(K) \le 2^{r + |S|} \prod_i h_K(\varepsilon_i)$. -/
theorem regulator_le_prod_logHeight₁
    {S : Finset (HeightOneSpectrum (𝓞 K))} {ι : Type*} [Fintype ι]
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    regulator S ≤ 2 ^ (NumberField.Units.rank K + #S) *
      ∏ i, logHeight₁ ((ε i : Kˣ) : K) := by
  classical
  have hcard : Fintype.card ι = NumberField.Units.rank K + #S := by
    rw [← Nat.card_eq_fintype_card, hε.card_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  calc regulator S
      ≤ ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (ε i)) k| :=
        regulator_le_prod_sum_abs_logEmbedding hε
    _ ≤ ∏ i, 2 * logHeight₁ ((ε i : Kˣ) : K) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          fun i _ ↦ sum_abs_logEmbedding_le_two_mul_logHeight₁ S (ε i)
    _ = 2 ^ (NumberField.Units.rank K + #S) * ∏ i, logHeight₁ ((ε i : Kˣ) : K) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]

/-- **Hadamard's absolute-height bound for the $S$-regulator.** For any fundamental system
$\varepsilon$ of $S$-units of $K$, one has
$R_S(K) \le (2 [K : \mathbb{Q}])^{r + |S|} \prod_i h(\varepsilon_i)$. -/
theorem regulator_le_prod_absLogHeight₁
    {S : Finset (HeightOneSpectrum (𝓞 K))} {ι : Type*} [Fintype ι]
    {ε : ι → (S : Set (HeightOneSpectrum (𝓞 K))).unit K}
    (hε : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε) :
    regulator S ≤ (2 * finrank ℚ K : ℝ) ^ (NumberField.Units.rank K + #S) *
      ∏ i, absLogHeight₁ ((ε i : Kˣ) : K) := by
  have hd : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hcard : Fintype.card ι = NumberField.Units.rank K + #S := by
    rw [← Nat.card_eq_fintype_card, hε.card_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hrel (x : K) : logHeight₁ x = (finrank ℚ K : ℝ) * absLogHeight₁ x := by
    rw [absLogHeight₁_eq_div]
    field_simp
  refine (regulator_le_prod_logHeight₁ hε).trans_eq ?_
  simp_rw [hrel, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [mul_pow]
  ring

private theorem exists_linearIndependent_prod_sum_abs_logEmbedding_le_aux
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    let _ : Fintype ({w : InfinitePlace K // w ≠ w₀} ⊕ S) := by classical exact inferInstance
    ∃ u : Fin (NumberField.Units.rank K + #S) → (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      LinearIndependent ℝ (fun i ↦ logEmbedding S (Additive.ofMul (u i))) ∧
        ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (u i)) k| ≤
          (NumberField.Units.rank K + #S).factorial * regulator S := by
  classical
  dsimp only
  let ι := {w : InfinitePlace K // w ≠ w₀} ⊕ S
  let B : ConvexBody (logSpace S) :=
    ⟨TauCeti.l1Ball ι, TauCeti.convex_l1Ball ι, TauCeti.isCompact_l1Ball ι,
      ⟨0, by simp [TauCeti.mem_l1Ball]⟩⟩
  have hBc : (B : Set (logSpace S)) = TauCeti.l1Ball ι := ConvexBody.coe_mk _ _ _ _
  have hB0 : (0 : logSpace S) ∈ interior (B : Set (logSpace S)) :=
    hBc ▸ TauCeti.zero_mem_interior_l1Ball ι
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin
    (unitLattice S) hB0
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (unitLattice S) (K := B) (hKs := fun x hx ↦ by
      rw [← SetLike.mem_coe, hBc] at hx ⊢
      exact (TauCeti.neg_mem_l1Ball ι x).2 hx)
  let e : Fin (finrank ℝ (logSpace S)) ≃ Fin (NumberField.Units.rank K + #S) :=
    finCongr (finrank_logSpace S)
  choose u hu using fun i ↦ mem_unitLattice_iff.1 (haL (e.symm i)).1
  have hprod : ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (u i)) k| =
      ∏ i, ZLattice.successiveMin (unitLattice S) B i := by
    rw [← e.symm.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hu, ← TauCeti.gauge_l1Ball ι, ← hBc, (haL (e.symm i)).2]
  refine ⟨u, ?_, ?_⟩
  · have hfun : (fun i ↦ logEmbedding S (Additive.ofMul (u i))) = a ∘ e.symm := funext hu
    rw [hfun]
    exact ha.comp _ e.symm.injective
  · have hcard : Fintype.card ι = NumberField.Units.rank K + #S := by
      rw [← Module.finrank_fintype_fun_eq_card ℝ, finrank_logSpace]
    have hvol : MeasureTheory.volume.real (B : Set (logSpace S)) =
        (2 : ℝ) ^ (NumberField.Units.rank K + #S) /
          (NumberField.Units.rank K + #S).factorial := by
      rw [MeasureTheory.measureReal_def, hBc, TauCeti.volume_l1Ball ι, hcard,
        ENNReal.toReal_ofReal (by positivity)]
    rw [hvol, ← hprod, finrank_logSpace S, ← le_div_iff₀ (by positivity)] at hmink
    refine hmink.trans_eq ?_
    rw [← regulator_def]
    field_simp

/-- **Minkowski's second theorem for the $S$-unit lattice.** There exist $t = r + |S|$ $S$-units
$u_1, \dots, u_t \in \mathcal{O}_{K, S}^\times$ with $\mathbb{R}$-linearly independent
$S$-logarithmic images satisfying $\prod_{i=1}^t \|\ell_S(u_i)\|_1 \le t!\, R_S(K)$. -/
theorem exists_linearIndependent_prod_sum_abs_logEmbedding_le
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    [Fintype ({w : InfinitePlace K // w ≠ w₀} ⊕ S)] :
    ∃ u : Fin (NumberField.Units.rank K + #S) → (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      LinearIndependent ℝ (fun i ↦ logEmbedding S (Additive.ofMul (u i))) ∧
        ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (u i)) k| ≤
          (NumberField.Units.rank K + #S).factorial * regulator S := by
  obtain ⟨u, hu, hprod⟩ := exists_linearIndependent_prod_sum_abs_logEmbedding_le_aux S
  refine ⟨u, hu, ?_⟩
  convert hprod

/-- **Bugeaud–Győry reduced fundamental system of $S$-units (relative height).** For any finite
set $S$ of finite places of $K$ and $t = r + |S|$, there exists a fundamental system $\varepsilon$
of $S$-units of $K$ such that
$\prod_{i=1}^t h_K(\varepsilon_i) \le \frac{(t!)^2}{2^{t - 1}} R_S(K)$. -/
theorem exists_isFundSystem_prod_logHeight₁_le
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ ε : Fin (NumberField.Units.rank K + #S) → (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε ∧
        ∏ i, logHeight₁ ((ε i : Kˣ) : K) ≤
          (((NumberField.Units.rank K + #S).factorial : ℝ) ^ 2 /
              2 ^ (NumberField.Units.rank K + #S - 1)) *
            regulator S := by
  classical
  let ι := {w : InfinitePlace K // w ≠ w₀} ⊕ S
  set t := NumberField.Units.rank K + #S
  obtain ⟨u, hu, hprod⟩ := exists_linearIndependent_prod_sum_abs_logEmbedding_le S
  let n : Fin t → ℝ := fun i ↦ ∑ k, |logEmbedding S (Additive.ofMul (u i)) k|
  have hmono : Monotone fun i ↦ gauge (TauCeti.l1Ball ι)
      (logEmbedding S (Additive.ofMul ((u ∘ Tuple.sort n) i))) := by
    intro i j hij
    dsimp only [Function.comp_apply]
    rw [TauCeti.gauge_l1Ball ι, TauCeti.gauge_l1Ball ι]
    exact Tuple.monotone_sort n hij
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_gauge_le_max_one_mul (unitLattice S)
    (TauCeti.convex_l1Ball ι) (fun x ↦ (TauCeti.neg_mem_l1Ball ι x).2)
    (TauCeti.absorbent_l1Ball ι) (finrank_logSpace S).symm
    (a := fun i ↦ logEmbedding S (Additive.ofMul ((u ∘ Tuple.sort n) i)))
    (fun i ↦ logEmbedding_mem_unitLattice S _)
    (hu.comp _ (Tuple.sort n).injective) hmono
  choose ε hε using fun j ↦ mem_unitLattice_iff.1 (b j).property
  have hfund : IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε :=
    isFundSystem_iff_exists_basis ε |>.mpr ⟨b, fun j ↦ (hε j).symm⟩
  refine ⟨ε, hfund, ?_⟩
  have hstep : ∏ j, logHeight₁ ((ε j : Kˣ) : K) ≤
      ((t.factorial : ℝ) / 2 ^ (t - 1)) * ∏ i, n i := by
    rw [← Equiv.prod_comp (Tuple.sort n) n, ← TauCeti.prod_max_one_add_one_div_two,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_logHeight₁ _) fun j _ ↦ ?_
    refine (logHeight₁_le_sum_abs_logEmbedding S (ε j)).trans ?_
    have hbj := hb j
    rw [TauCeti.gauge_l1Ball ι, TauCeti.gauge_l1Ball ι, ← hε j] at hbj
    exact hbj
  refine hstep.trans ?_
  calc ((t.factorial : ℝ) / 2 ^ (t - 1)) * ∏ i, n i
      ≤ ((t.factorial : ℝ) / 2 ^ (t - 1)) * ((t.factorial : ℝ) * regulator S) := by
        gcongr
    _ = (((t.factorial : ℝ) ^ 2 / 2 ^ (t - 1)) * regulator S) := by ring

/-- **Bugeaud–Győry reduced fundamental system of $S$-units (absolute height).** For any finite
set $S$ of finite places of $K$, $d = [K : \mathbb{Q}]$, and $t = r + |S|$, there exists a
fundamental system $\varepsilon$ of $S$-units of $K$ such that
$\prod_{i=1}^t h(\varepsilon_i) \le \frac{(t!)^2}{2^{t - 1} d^t} R_S(K)$. -/
theorem exists_isFundSystem_prod_absLogHeight₁_le
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ ε : Fin (NumberField.Units.rank K + #S) → (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
      IsFundSystem (S : Set (HeightOneSpectrum (𝓞 K))) ε ∧
        ∏ i, absLogHeight₁ ((ε i : Kˣ) : K) ≤
          (((NumberField.Units.rank K + #S).factorial : ℝ) ^ 2 /
              (2 ^ (NumberField.Units.rank K + #S - 1) *
                (finrank ℚ K : ℝ) ^ (NumberField.Units.rank K + #S))) *
            regulator S := by
  obtain ⟨ε, hε, hle⟩ := exists_isFundSystem_prod_logHeight₁_le (K := K) S
  refine ⟨ε, hε, ?_⟩
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  simp_rw [absLogHeight₁_eq_div, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [div_le_iff₀ (by positivity)]
  calc ∏ i, logHeight₁ ((ε i : Kˣ) : K)
      ≤ (((NumberField.Units.rank K + #S).factorial : ℝ) ^ 2 /
            2 ^ (NumberField.Units.rank K + #S - 1)) *
          regulator S := hle
    _ = _ := by field_simp

end General

/-! ### Explicit $S$-regulator lower bound and sharp evaluations on $\mathbb{Q}$ -/

/-- Explicit positive lower bound $B_{S\text{-reg}}(d, t) = c_{\mathrm{rel}}(d)^t / t!$ on the
$S$-regulator of a degree-$d$ number field with $S$-unit rank $t = r + |S|$. -/
noncomputable def sRegulatorLowerBound (d t : ℕ) : ℝ :=
  PaperLib.algRelHeightLowerBound d ^ t / t.factorial

/-- Defining formula for `PaperLib.NumberField.SUnit.sRegulatorLowerBound`. -/
theorem sRegulatorLowerBound_def (d t : ℕ) :
    sRegulatorLowerBound d t = PaperLib.algRelHeightLowerBound d ^ t / t.factorial :=
  (rfl)

/-- The explicit $S$-regulator lower bound $B_{S\text{-reg}}(d, t)$ is strictly positive for all
$d, t \in \mathbb{N}$. -/
theorem sRegulatorLowerBound_pos (d t : ℕ) : 0 < sRegulatorLowerBound d t :=
  div_pos (pow_pos (PaperLib.algRelHeightLowerBound_pos d) t) (by positivity)

/-- At $S$-unit rank $t = 0$, the explicit $S$-regulator lower bound evaluates to $1$. -/
@[simp, grind =]
theorem sRegulatorLowerBound_zero_right (d : ℕ) : sRegulatorLowerBound d 0 = 1 := by
  simp [sRegulatorLowerBound]

/-- **Explicit degree-and-rank lower bound for the $S$-regulator.** For every number field $K$ and
every finite set $S$ of height-one prime ideals of $\mathcal{O}_K$,
$B_{S\text{-reg}}([K : \mathbb{Q}],\, \mathrm{rank}(\mathcal{O}_K^\times) + |S|) \le R_S(K)$. -/
theorem sRegulatorLowerBound_le_regulator {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sRegulatorLowerBound (finrank ℚ K) (NumberField.Units.rank K + #S) ≤ regulator S := by
  classical
  set t := NumberField.Units.rank K + #S
  obtain ⟨u, hu, hprod⟩ := exists_linearIndependent_prod_sum_abs_logEmbedding_le S
  have hlow (i : Fin t) :
      PaperLib.algRelHeightLowerBound (finrank ℚ K) ≤
        ∑ k, |logEmbedding S (Additive.ofMul (u i)) k| := by
    have hut : u i ∉ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) :=
      fun hmem ↦ hu.ne_zero i ((logEmbedding_eq_zero_iff S).mpr hmem)
    exact algRelHeightLowerBound_le_sum_abs_logEmbedding hut
  rw [sRegulatorLowerBound_def, div_le_iff₀ (by positivity)]
  calc PaperLib.algRelHeightLowerBound (finrank ℚ K) ^ t
      = ∏ _i : Fin t, PaperLib.algRelHeightLowerBound (finrank ℚ K) := by simp
    _ ≤ ∏ i, ∑ k, |logEmbedding S (Additive.ofMul (u i)) k| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (PaperLib.algRelHeightLowerBound_pos _).le)
          fun i _ ↦ hlow i
    _ ≤ regulator S * (t.factorial : ℝ) := by simpa only [mul_comm] using hprod

/-- Over $\mathbb{Q}$ at $S = \emptyset$ ($d = 1$, $t = 0$), the explicit $S$-regulator lower
bound $B_{S\text{-reg}}(1, 0)$ attains exact equality with $R_\emptyset(\mathbb{Q}) = 1$. -/
theorem sRegulatorLowerBound_rat_empty_eq_regulator :
    sRegulatorLowerBound (finrank ℚ ℚ)
        (NumberField.Units.rank ℚ + #(∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) =
      regulator (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) ∧
    regulator (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) = 1 := by
  have hr : NumberField.Units.rank ℚ = 0 :=
    NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (finrank_self ℚ)
  have hreg : regulator (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) = 1 := by
    rw [regulator_rat_eq_prod_log, Finset.prod_empty]
  refine ⟨?_, hreg⟩
  rw [hr, Finset.card_empty, add_zero, sRegulatorLowerBound_zero_right, hreg]

/-- Over $\mathbb{Q}$ at a singleton prime set $S = \{v\}$, the $S$-regulator equals
$\log p_v$, where $p_v$ is the positive rational prime generator of $v$. -/
@[simp]
theorem regulator_rat_singleton (v : HeightOneSpectrum (𝓞 ℚ)) :
    regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) = Real.log (natGenerator v) := by
  rw [regulator_rat_eq_prod_log, Finset.prod_singleton]

/-- Sharpness of the Bugeaud–Győry reduced-system height bound over $\mathbb{Q}$ at any singleton
set $S = \{v\}$ ($d = 1$, $t = 1$): the fundamental $\{v\}$-unit `primeUnit {v}` has absolute
logarithmic height $\log p_v$, matching $\frac{(1!)^2}{2^0 \cdot 1^1} R_{\{v\}}(\mathbb{Q})$ with
exact equality. -/
theorem absLogHeight₁_primeUnit_rat_singleton (v : HeightOneSpectrum (𝓞 ℚ)) :
    (∏ i : ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))),
        absLogHeight₁ ((primeUnit {v} i : ℚˣ) : ℚ)) =
      (((NumberField.Units.rank ℚ +
            #({v} : Finset (HeightOneSpectrum (𝓞 ℚ)))).factorial : ℝ) ^ 2 /
          (2 ^ (NumberField.Units.rank ℚ + #({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) - 1) *
            (finrank ℚ ℚ : ℝ) ^
              (NumberField.Units.rank ℚ + #({v} : Finset (HeightOneSpectrum (𝓞 ℚ)))))) *
        regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) ∧
    absLogHeight₁ (natGenerator v : ℚ) =
      (((1 : ℕ).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ 0 * (1 : ℝ) ^ 1)) *
        regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) ∧
    regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) = Real.log (natGenerator v) := by
  have hr : NumberField.Units.rank ℚ = 0 :=
    NumberField.Units.rank_eq_zero_of_finrank_eq_one ℚ (finrank_self ℚ)
  have hd : finrank ℚ ℚ = 1 := finrank_self ℚ
  have hreg : regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) = Real.log (natGenerator v) :=
    regulator_rat_singleton v
  have hval : absLogHeight₁ (natGenerator v : ℚ) =
      (((1 : ℕ).factorial : ℝ) ^ 2 / ((2 : ℝ) ^ 0 * (1 : ℝ) ^ 1)) *
        regulator ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [absLogHeight₁_natCast, hreg]
    norm_num
  refine ⟨?_, hval, hreg⟩
  rw [Finset.univ_unique, Finset.prod_singleton]
  have hdef : (default : ({v} : Finset (HeightOneSpectrum (𝓞 ℚ)))) =
      ⟨v, Finset.mem_singleton_self v⟩ := Subsingleton.elim _ _
  rw [hdef, coe_primeUnit, hval, hr, hd, Finset.card_singleton]
  norm_num

end PaperLib.NumberField.SUnit
