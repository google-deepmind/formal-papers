module

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz
public import PaperLib.NumberTheory.UnitEquation.RatSUnit
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.DiophantineApproximation.YuPadicProof
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.NumberTheory.Height.NumberField

/-!
# Kunrui Yu's $p$-Adic Linear Forms in Logarithms and Coates–Győry Effective $S$-Unit Bounds

This module registers Kunrui Yu's (2007) explicit $\mathfrak{p}$-adic valuation bound for
multiplicative forms $\prod_{j=1}^n \alpha_j^{b_j} - 1$ over number fields as a canonical
`PaperLib` megatheorem, develops its (under standard Lean axioms) additive valuation, modified
height, and
structural-constant API, proves unconditional (under standard Lean axioms) base-case witnesses and
hypothesis-sharpness
counterexamples (multiplicative dependence and a Lifting-the-Exponent unbounded-order family), and
deduces `@[megatheorem_corollary]` consequences including the rational specialization, direct
discharge of `TauCeti.abs_padicValRat_le_of_add_eq_one` for rational $S$-unit equations, and the
Coates–Győry effective upper bounds for coprime $S$-smooth integer triples $a + b = c$, reduced
`abc` triples, and heights of solutions to the rational $S$-unit equation $u + v = 1$.

## Main declarations

- `NumberField.padicOrder`, `NumberField.padicOrder_def`,
  `NumberField.padicOrder_rat_eq_padicValRat`, `NumberField.under_int_asIdeal_rat`,
  `NumberField.ramificationIdx_int_rat`, `NumberField.inertiaDeg_int_rat`: proved in Lean with
  standard axioms, additive
  $\mathfrak{p}$-adic valuation $\mathrm{ord}_{\mathfrak{p}}(x) = -\log(v(x))$ on any number field
  $K$, with algebraic rules and canonical identification over $\mathbb{Q}$ with `padicValRat`.
- `NumberField.yuMaxExponent`, `NumberField.yuModifiedLogHeight`, `NumberField.yuPadicConst`,
  `NumberField.ratSUnitPadicConst`, `NumberField.sUnitLogConst`, `NumberField.sUnitPillaiBound`:
  proved under standard Lean axioms, definitions of Yu's modified exponent $B(b) = \max(\max_j
  |b_j|, 3)$, modified height
  $h'_{\mathfrak{p}}(\alpha) = \max(h(\alpha), f_{\mathfrak{p}} (\log p) / d, 1 / d)$, explicit
  structural constant $C_{\mathrm{Yu}}(n, d, e, f, p)$, and the derived rational $S$-unit and
  Coates–Győry bounds, together with positivity and monotonicity APIs.
- `NumberField.yu_padicLogarithms_bound`: canonical `megatheorem` asserting Kunrui Yu's
  $\mathfrak{p}$-adic upper bound
  $\mathrm{ord}_{\mathfrak{p}}(\prod_j \alpha_j^{b_j} - 1) \le C_{\mathrm{Yu}}(n, d, e, f, p)
  (\log B(b)) \prod_j h'_{\mathfrak{p}}(\alpha_j)$.
- `NumberField.yu_padicLogarithms_bound_rat_two_three`,
  `NumberField.yu_padicLogarithms_bound_rat_three_two_five`: proved under standard Lean axioms,
  unconditional base-case
  witnesses over $\mathbb{Q}$ for $n = 1, p = 2$ and $n = 2, p = 3$.
- `NumberField.exists_prod_zpow_sub_one_eq_zero`,
  `NumberField.succ_le_padicValNat_one_add_prime_pow_prime_pow`,
  `NumberField.exists_padicOrder_gt_const`: proved under standard Lean axioms,
  hypothesis-sharpness counterexamples showing
  that neither the nonvanishing hypothesis $\prod_j \alpha_j^{b_j} - 1 \ne 0$ nor the dependence on
  the exponent size $B(b)$ can be dropped.
- `Rat.yu_padicValRat_prod_zpow_sub_one_le`, `NumberField.ratSUnit_padicNorm_sub_one_ge`,
  `NumberField.abs_padicValRat_le_of_mem_ratSUnitSolutionSet`,
  `NumberField.sUnit_max_le_sUnitPillaiBound`,
  `NumberField.ratSUnitAbcTriple_max_le_sUnitPillaiBound`,
  `NumberField.sUnit_absLogHeight₁_le`: `@[megatheorem_corollary]` consequences specializing Yu's
  bound to $\mathbb{Q}$, discharging `TauCeti.abs_padicValRat_le_of_add_eq_one`, and establishing
  Coates–Győry effective bounds for coprime $S$-smooth triples and rational $S$-unit equations.
-/

public section

open IsDedekindDomain
open scoped IntermediateField NumberField

namespace NumberField

/-! ### standard Lean axioms Additive Valuation and Rational Place Bridge -/

/-- Additive $\mathfrak{p}$-adic valuation $\mathrm{ord}_{\mathfrak{p}}(x) \in \mathbb{Z}$ at a
height-one prime `v` of `𝓞 K`, defined as `-WithZero.log (v.valuation K x)` (with convention
`padicOrder v 0 = 0`). -/
noncomputable def padicOrder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (v.valuation K x)

/-- Defining formula for `NumberField.padicOrder`. -/
theorem padicOrder_def {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    padicOrder v x = -WithZero.log (v.valuation K x) :=
  (rfl)

/-- By convention, `NumberField.padicOrder v 0 = 0`. -/
@[simp]
theorem padicOrder_zero {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    padicOrder v 0 = 0 := by simp [padicOrder_def]

/-- The additive valuation at `v` of `1` is `0`. -/
@[simp]
theorem padicOrder_one {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    padicOrder v 1 = 0 := by simp [padicOrder_def]

/-- Additive valuation is invariant under negation. -/
@[simp]
theorem padicOrder_neg {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    padicOrder v (-x) = padicOrder v x := by simp [padicOrder_def]

/-- Additive valuation reverses sign under multiplicative inversion. -/
@[simp]
theorem padicOrder_inv {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    padicOrder v x⁻¹ = -padicOrder v x := by simp [padicOrder_def]

/-- Additivity of `NumberField.padicOrder` on nonzero products. -/
theorem padicOrder_mul {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicOrder v (x * y) = padicOrder v x + padicOrder v y := by
  rw [padicOrder_def, padicOrder_def, padicOrder_def, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

/-- Additive valuation of a quotient of nonzero elements equals the difference of valuations. -/
theorem padicOrder_div {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicOrder v (x / y) = padicOrder v x - padicOrder v y := by
  rw [padicOrder_def, padicOrder_def, padicOrder_def, map_div₀,
    WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

/-- Multiplicativity of `NumberField.padicOrder` under natural powers. -/
theorem padicOrder_pow {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℕ) :
    padicOrder v (x ^ n) = (n : ℤ) * padicOrder v x := by simp [padicOrder_def, map_pow]

/-- Multiplicativity of `NumberField.padicOrder` under integer powers. -/
theorem padicOrder_zpow {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : K) (n : ℤ) :
    padicOrder v (x ^ n) = n * padicOrder v x := by simp [padicOrder_def, map_zpow₀]

private theorem algebraMap_int_ringOfIntegers_rat_eq_symm :
    algebraMap ℤ (𝓞 ℚ) = (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom := by
  ext; simp

/-- For a height-one prime `v` of `𝓞 ℚ`, the ideal `v.asIdeal.under ℤ` equals the principal ideal
generated by the corresponding rational prime `Rat.HeightOneSpectrum.primesEquiv v`. -/
theorem under_int_asIdeal_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.under ℤ v.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ)} := by
  change Ideal.comap (algebraMap ℤ (𝓞 ℚ)) v.asIdeal =
    Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}
  rw [Rat.HeightOneSpectrum.span_natGenerator v]
  ext x
  rw [Ideal.mem_comap, algebraMap_int_ringOfIntegers_rat_eq_symm]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h1 := Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) : 𝓞 ℚ →+* ℤ) hx
    have h2 : (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ) : 𝓞 ℚ →+* ℤ)
        ((Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm.toRingHom x) = x :=
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).apply_symm_apply x
    rwa [h2] at h1
  · obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).surjective).mp hx
    change (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm x ∈ v.asIdeal
    rw [← hyx, RingHom.coe_coe, RingEquiv.symm_apply_apply]
    exact hy

private theorem ramificationIdx_mul_inertiaDeg_int_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ = 1 := by
  classical
  set p := v.asIdeal.under ℤ
  have : p.IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hfin : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [(Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).toAddEquiv.toIntLinearEquiv.finrank_eq,
      Module.finrank_self]
  have hsum : ∑ q : p.primesOver (𝓞 ℚ), q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ = 1 := by
    simpa [hfin] using Ideal.sum_ramification_inertia_eq_finrank p (𝓞 ℚ)
  have hterm : v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ 1 := by
    have h := Finset.single_le_sum
      (f := fun q : p.primesOver (𝓞 ℚ) ↦ q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨v.asIdeal, ⟨v.isPrime, ⟨rfl⟩⟩⟩)
    simpa [hsum] using h
  have hge : 1 ≤ v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ :=
    Nat.mul_pos (v.asIdeal.ramificationIdx_pos ℤ) (v.asIdeal.inertiaDeg_pos ℤ)
  omega

/-- Every height-one prime of `𝓞 ℚ` has ramification index `1` over `ℤ`. -/
@[simp]
theorem ramificationIdx_int_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.ramificationIdx ℤ = 1 :=
  (mul_eq_one.mp (ramificationIdx_mul_inertiaDeg_int_rat v)).1

/-- Every height-one prime of `𝓞 ℚ` has inertia degree `1` over `ℤ`. -/
@[simp]
theorem inertiaDeg_int_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal.inertiaDeg ℤ = 1 :=
  (mul_eq_one.mp (ramificationIdx_mul_inertiaDeg_int_rat v)).2

private theorem valuation_rat_primesEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ) = WithZero.exp (-1 : ℤ) := by
  set p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  set pO : 𝓞 ℚ := algebraMap ℤ (𝓞 ℚ) (p : ℤ)
  have hp_cast : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ pO := by simp [pO]
  have hpO_ne : pO ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr (Rat.HeightOneSpectrum.primesEquiv v).property.ne_zero
      (by rw [hp_cast, h0, map_zero])
  have hspan : (Ideal.span {pO} : Ideal (𝓞 ℚ)) = v.asIdeal := by
    let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
    have h1 : (Ideal.span {(Rat.HeightOneSpectrum.natGenerator v : ℤ)}).map (e.symm : ℤ →+* 𝓞 ℚ) =
        (v.asIdeal.map (e : 𝓞 ℚ →+* ℤ)).map (e.symm : ℤ →+* 𝓞 ℚ) :=
      congrArg (Ideal.map (e.symm : ℤ →+* 𝓞 ℚ)) (Rat.HeightOneSpectrum.span_natGenerator v)
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_map] at h1
    have hcomp : (e.symm : ℤ →+* 𝓞 ℚ).comp (e : 𝓞 ℚ →+* ℤ) = RingHom.id (𝓞 ℚ) := by ext x; simp
    rw [hcomp, Ideal.map_id] at h1
    have hpO_eq : pO = (e.symm : ℤ →+* 𝓞 ℚ) (Rat.HeightOneSpectrum.natGenerator v : ℤ) := by
      change algebraMap ℤ (𝓞 ℚ) (Rat.HeightOneSpectrum.natGenerator v : ℤ) = _
      rw [algebraMap_int_ringOfIntegers_rat_eq_symm]
      rfl
    rw [hpO_eq]
    exact h1
  rw [hp_cast, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_if_neg _ hpO_ne, hspan,
    Associates.count_self v.associates_irreducible]
  simp

/-- Over `ℚ`, `NumberField.padicOrder v x` coincides with `padicValRat (primesEquiv v) x`. -/
@[simp]
theorem padicOrder_rat_eq_padicValRat (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    padicOrder v x = padicValRat (Rat.HeightOneSpectrum.primesEquiv v) x := by
  set p : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).property
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · set k : ℤ := padicValRat p x
    have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hu_ne : x / (p : ℚ) ^ k ≠ 0 := div_ne_zero hx (zpow_ne_zero k hpQ)
    have hu_val : padicValRat p (x / (p : ℚ) ^ k) = 0 := by
      simp [padicValRat.div hx (zpow_ne_zero k hpQ), padicValRat.zpow,
        padicValRat.self hp.one_lt, k]
    have hvu : v.valuation ℚ (x / (p : ℚ) ^ k) = 1 :=
      (Rat.HeightOneSpectrum.valuation_eq_one_iff_padicValRat_eq_zero v hu_ne).2 hu_val
    have hxu : x = (x / (p : ℚ) ^ k) * (p : ℚ) ^ k := (div_mul_cancel₀ x (zpow_ne_zero k hpQ)).symm
    rw [hxu, padicOrder_def, map_mul, hvu, one_mul, map_zpow₀, valuation_rat_primesEquiv]
    simp [k]

/-! ### standard Lean axioms Yu Parameters and Structural Constants -/

/-- Kunrui Yu's modified exponent bound $B(b) = \max\bigl(\max_j |b_j|, 3\bigr) \in \mathbb{N}$ for
an integer tuple `b : Fin n → ℤ`. -/
def yuMaxExponent {n : ℕ} (b : Fin n → ℤ) : ℕ :=
  max (Finset.univ.sup fun j ↦ (b j).natAbs) 3

/-- Defining formula for `NumberField.yuMaxExponent`. -/
theorem yuMaxExponent_def {n : ℕ} (b : Fin n → ℤ) :
    yuMaxExponent b = max (Finset.univ.sup fun j ↦ (b j).natAbs) 3 := (rfl)

/-- For the zero exponent tuple, `NumberField.yuMaxExponent 0` equals `3`. -/
@[simp]
theorem yuMaxExponent_zero {n : ℕ} : yuMaxExponent (0 : Fin n → ℤ) = 3 := by
  have hsup : (Finset.univ.sup fun j : Fin n ↦ ((0 : Fin n → ℤ) j).natAbs) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ ↦ le_rfl)
  rw [yuMaxExponent_def, hsup]
  decide

/-- Negating the exponent tuple leaves `NumberField.yuMaxExponent` unchanged. -/
@[simp]
theorem yuMaxExponent_neg {n : ℕ} (b : Fin n → ℤ) : yuMaxExponent (-b) = yuMaxExponent b := by
  simp [yuMaxExponent_def]

/-- `NumberField.yuMaxExponent b` is always at least `3`. -/
theorem three_le_yuMaxExponent {n : ℕ} (b : Fin n → ℤ) : 3 ≤ yuMaxExponent b := le_max_right _ _

/-- Every coordinate magnitude `(b j).natAbs` is bounded above by `NumberField.yuMaxExponent b`. -/
theorem natAbs_le_yuMaxExponent {n : ℕ} (b : Fin n → ℤ) (j : Fin n) :
    (b j).natAbs ≤ yuMaxExponent b :=
  (Finset.le_sup (f := fun i ↦ (b i).natAbs) (Finset.mem_univ j)).trans (le_max_left _ _)

/-- Upper-bound characterization for `NumberField.yuMaxExponent b ≤ m`. -/
theorem yuMaxExponent_le_iff {n : ℕ} {b : Fin n → ℤ} {m : ℕ} :
    yuMaxExponent b ≤ m ↔ (∀ j, (b j).natAbs ≤ m) ∧ 3 ≤ m := by
  simp [yuMaxExponent_def, Finset.sup_le_iff]

/-- Since $B(b) \ge 3 > e$, $\log B(b) > 1$. -/
theorem one_lt_log_yuMaxExponent {n : ℕ} (b : Fin n → ℤ) :
    1 < Real.log (yuMaxExponent b : ℝ) := by
  have h3 : (3 : ℝ) ≤ (yuMaxExponent b : ℝ) := by exact_mod_cast three_le_yuMaxExponent b
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (hexp.trans_le h3)

/-- Strict positivity of `Real.log (yuMaxExponent b)`. -/
theorem log_yuMaxExponent_pos {n : ℕ} (b : Fin n → ℤ) : 0 < Real.log (yuMaxExponent b : ℝ) :=
  zero_lt_one.trans (one_lt_log_yuMaxExponent b)

/-- Kunrui Yu's $\mathfrak{p}$-adic modified logarithmic Weil height
$h'_{\mathfrak{p}}(\alpha) = \max\bigl(h(\alpha), f (\log p) / d, 1 / d\bigr)$. -/
noncomputable def yuModifiedLogHeight {K : Type*} [Field K] [CharZero K]
    (d f p : ℕ) (α : K) : ℝ :=
  max (absLogHeight₁ α) (max ((f : ℝ) * Real.log (p : ℝ) / (d : ℝ)) (1 / (d : ℝ)))

/-- Defining formula for `NumberField.yuModifiedLogHeight`. -/
theorem yuModifiedLogHeight_def {K : Type*} [Field K] [CharZero K] (d f p : ℕ) (α : K) :
    yuModifiedLogHeight d f p α =
      max (absLogHeight₁ α) (max ((f : ℝ) * Real.log (p : ℝ) / (d : ℝ)) (1 / (d : ℝ))) := (rfl)

/-- Inversion invariance of `NumberField.yuModifiedLogHeight`. -/
@[simp]
theorem yuModifiedLogHeight_inv {K : Type*} [Field K] [CharZero K] (d f p : ℕ) (α : K) :
    yuModifiedLogHeight d f p α⁻¹ = yuModifiedLogHeight d f p α := by
  rw [yuModifiedLogHeight_def, yuModifiedLogHeight_def, absLogHeight₁_inv]

private theorem absLogHeight₁_nonneg {K : Type*} [Field K] [CharZero K] (α : K) :
    0 ≤ absLogHeight₁ α := by
  rw [absLogHeight₁, absMulHeight₁]
  split_ifs with h
  · have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional h
    have : NumberField ℚ⟮α⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

/-- At degree `d = 0`, `NumberField.yuModifiedLogHeight 0 f p α` collapses to `absLogHeight₁ α`. -/
@[simp]
theorem yuModifiedLogHeight_zero_left {K : Type*} [Field K] [CharZero K] (f p : ℕ) (α : K) :
    yuModifiedLogHeight 0 f p α = absLogHeight₁ α := by
  rw [yuModifiedLogHeight_def, Nat.cast_zero, div_zero, div_zero, max_self]
  exact max_eq_left (absLogHeight₁_nonneg α)

/-- The absolute logarithmic Weil height is bounded above by `NumberField.yuModifiedLogHeight`. -/
theorem absLogHeight₁_le_yuModifiedLogHeight {K : Type*} [Field K] [CharZero K]
    (d f p : ℕ) (α : K) : absLogHeight₁ α ≤ yuModifiedLogHeight d f p α := le_max_left _ _

/-- The normalized residue-degree logarithm `(f : ℝ) * Real.log p / d` is bounded above by
`NumberField.yuModifiedLogHeight`. -/
theorem mul_log_div_le_yuModifiedLogHeight {K : Type*} [Field K] [CharZero K]
    (d f p : ℕ) (α : K) : (f : ℝ) * Real.log (p : ℝ) / (d : ℝ) ≤ yuModifiedLogHeight d f p α :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The reciprocal degree `1 / d` is bounded above by `NumberField.yuModifiedLogHeight`. -/
theorem one_div_le_yuModifiedLogHeight {K : Type*} [Field K] [CharZero K]
    (d f p : ℕ) (α : K) : 1 / (d : ℝ) ≤ yuModifiedLogHeight d f p α :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Componentwise upper-bound characterization of `NumberField.yuModifiedLogHeight`. -/
theorem yuModifiedLogHeight_le_iff {K : Type*} [Field K] [CharZero K] {d f p : ℕ} {α : K} {B : ℝ} :
    yuModifiedLogHeight d f p α ≤ B ↔
      absLogHeight₁ α ≤ B ∧ (f : ℝ) * Real.log (p : ℝ) / (d : ℝ) ≤ B ∧ 1 / (d : ℝ) ≤ B := by
  rw [yuModifiedLogHeight_def, max_le_iff, max_le_iff]

/-- Nonnegativity of `NumberField.yuModifiedLogHeight`. -/
theorem yuModifiedLogHeight_nonneg {K : Type*} [Field K] [CharZero K] (d f p : ℕ) (α : K) :
    0 ≤ yuModifiedLogHeight d f p α :=
  (absLogHeight₁_nonneg α).trans (absLogHeight₁_le_yuModifiedLogHeight d f p α)

/-- Strict positivity of `NumberField.yuModifiedLogHeight` whenever `1 ≤ d`. -/
theorem yuModifiedLogHeight_pos {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 1 ≤ d) (f p : ℕ) (α : K) : 0 < yuModifiedLogHeight d f p α :=
  (one_div_pos.mpr (Nat.cast_pos.mpr hd)).trans_le (one_div_le_yuModifiedLogHeight d f p α)

/-- Explicit (under standard Lean axioms) structural constant
$C_{\mathrm{Yu}}(n, d, e, f, p) = 16 \bigl(20 (n + 1) d\bigr)^{2n + 4} e \, p^f \log(2(n + 1)d)$
unconditionally dominating the constant in Kunrui Yu (2007, *Forum Math.* 19, Main Theorem,
p. 190) for all $n \ge 1, d \ge 1, e \ge 1, f \ge 1$, and primes $p$. -/
noncomputable def yuPadicConst (n d e f p : ℕ) : ℝ :=
  16 * (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) *
    (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ))

/-- Defining formula for `NumberField.yuPadicConst`. -/
theorem yuPadicConst_def (n d e f p : ℕ) :
    yuPadicConst n d e f p =
      16 * (20 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) ^ (2 * n + 4) *
        (e : ℝ) * (p : ℝ) ^ f * Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := (rfl)

/-- At degree `d = 0`, `NumberField.yuPadicConst` vanishes. -/
@[simp]
theorem yuPadicConst_zero_d (n e f p : ℕ) : yuPadicConst n 0 e f p = 0 := by simp [yuPadicConst_def]

/-- At ramification index `e = 0`, `NumberField.yuPadicConst` vanishes. -/
@[simp]
theorem yuPadicConst_zero_e (n d f p : ℕ) : yuPadicConst n d 0 f p = 0 := by simp [yuPadicConst_def]

/-- Strict positivity of `NumberField.yuPadicConst` for `d ≥ 1`, `e ≥ 1`, and `p ≥ 1`. -/
theorem yuPadicConst_pos {n d e f p : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hp : 1 ≤ p) :
    0 < yuPadicConst n d e f p := by
  rw [yuPadicConst_def]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hlog : 0 < Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := Real.log_pos (by nlinarith)
  positivity

/-- Nonnegativity of `NumberField.yuPadicConst` for all natural number parameters. -/
theorem yuPadicConst_nonneg (n d e f p : ℕ) : 0 ≤ yuPadicConst n d e f p := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [yuPadicConst_def]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hlog : 0 ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity

/-- Monotonicity of `NumberField.yuPadicConst` in the prime parameter `p`. -/
theorem yuPadicConst_mono_prime {n d e f p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) :
    yuPadicConst n d e f p₁ ≤ yuPadicConst n d e f p₂ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [yuPadicConst_def, yuPadicConst_def]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hlog : 0 ≤ Real.log (2 * ((n + 1 : ℕ) : ℝ) * (d : ℝ)) := Real.log_nonneg (by nlinarith)
    have hpow : (p₁ : ℝ) ^ f ≤ (p₂ : ℝ) ^ f :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hp) f
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hlog

/-- Explicit (under standard Lean axioms) constant supplying the $p$-adic lower-bound hypothesis of
`TauCeti.abs_padicValRat_le_of_add_eq_one` for any finite set `S` of rational primes. -/
noncomputable def ratSUnitPadicConst (S : Finset ℕ) : ℝ :=
  let s := S.card
  let P := S.sup id
  let H := max (Real.log (P : ℝ)) 1
  max H (2 * Real.log (P : ℝ) * yuPadicConst s 1 1 1 P * H ^ s)

/-- Defining formula for `NumberField.ratSUnitPadicConst`. -/
theorem ratSUnitPadicConst_def (S : Finset ℕ) :
    ratSUnitPadicConst S =
      max (max (Real.log ((S.sup id : ℕ) : ℝ)) 1)
        (2 * Real.log ((S.sup id : ℕ) : ℝ) * yuPadicConst S.card 1 1 1 (S.sup id) *
          max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card) := (rfl)

/-- `NumberField.ratSUnitPadicConst S` is at least `1`. -/
theorem one_le_ratSUnitPadicConst (S : Finset ℕ) : 1 ≤ ratSUnitPadicConst S :=
  (le_max_right _ 1).trans (le_max_left _ _)

/-- Nonnegativity of `NumberField.ratSUnitPadicConst`. -/
theorem ratSUnitPadicConst_nonneg (S : Finset ℕ) : 0 ≤ ratSUnitPadicConst S :=
  zero_le_one.trans (one_le_ratSUnitPadicConst S)

/-- Intermediate Coates–Győry logarithmic constant $C_0(S) \ge 4$ combining
`bakerWustholzConst` and `yuPadicConst`. -/
noncomputable def sUnitLogConst (S : Finset ℕ) : ℝ :=
  let s := S.card
  let P := S.sup id
  let H := max (Real.log (P : ℝ)) 1
  max 4 (max (2 + 2 * bakerWustholzConst s 1 * H ^ s)
    (2 * (s : ℝ) * Real.log (P : ℝ) * yuPadicConst s 1 1 1 P * H ^ s))

/-- Defining formula for `NumberField.sUnitLogConst`. -/
theorem sUnitLogConst_def (S : Finset ℕ) :
    sUnitLogConst S =
      max 4 (max (2 + 2 * bakerWustholzConst S.card 1 *
          max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card)
        (2 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ) *
          yuPadicConst S.card 1 1 1 (S.sup id) *
          max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card)) := (rfl)

/-- On the empty set of primes, `NumberField.sUnitLogConst ∅` evaluates to `4`. -/
@[simp]
theorem sUnitLogConst_empty : sUnitLogConst ∅ = 4 := by simp [sUnitLogConst_def]; norm_num

/-- `NumberField.sUnitLogConst S` is at least `4` for every prime set `S`. -/
theorem four_le_sUnitLogConst (S : Finset ℕ) : 4 ≤ sUnitLogConst S := le_max_left _ _

/-- Explicit Coates–Győry upper bound
$Z_{\max}(S) = \exp\bigl(\max(4, 3 s \log P, 4 C_0(S)^2 / \log 2)\bigr) > 0$
for coprime $S$-smooth positive integer solutions $a + b = c$. -/
noncomputable def sUnitPillaiBound (S : Finset ℕ) : ℝ :=
  Real.exp (max 4 (max (3 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ))
    (4 * sUnitLogConst S ^ 2 / Real.log 2)))

/-- Defining formula for `NumberField.sUnitPillaiBound`. -/
theorem sUnitPillaiBound_def (S : Finset ℕ) :
    sUnitPillaiBound S =
      Real.exp (max 4 (max (3 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ))
        (4 * sUnitLogConst S ^ 2 / Real.log 2))) := (rfl)

/-- On the empty set of primes, `NumberField.sUnitPillaiBound ∅` evaluates to `exp (64 / log 2)`. -/
@[simp]
theorem sUnitPillaiBound_empty : sUnitPillaiBound ∅ = Real.exp (64 / Real.log 2) := by
  rw [sUnitPillaiBound_def, sUnitLogConst_empty]
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 : (4 : ℝ) ≤ 4 * 4 ^ 2 / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by linarith [Real.log_two_lt_d9])
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ 4 * 4 ^ 2 / Real.log 2), max_eq_right h4]
  norm_num

/-- Strict positivity of `NumberField.sUnitPillaiBound`. -/
theorem sUnitPillaiBound_pos (S : Finset ℕ) : 0 < sUnitPillaiBound S := Real.exp_pos _

/-- `NumberField.sUnitPillaiBound S` is at least `1` for every prime set `S`. -/
theorem one_le_sUnitPillaiBound (S : Finset ℕ) : 1 ≤ sUnitPillaiBound S :=
  Real.one_le_exp (le_trans (by norm_num) (le_max_left 4 _))

/-! ### Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

/-- **Under standard Lean axioms, concrete $n = 1, p = 2$ base case**: over $\mathbb{Q}$, the pair
$\alpha = (3)$,
$b = (1)$ at the $2$-adic place satisfies the exact Yu bound unconditionally, since
$\mathrm{ord}_2(3^1 - 1) = 1$. -/
theorem yu_padicLogarithms_bound_rat_two_three :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    (padicOrder v ((∏ j : Fin 1, (![(3 : ℚ)] j) ^ (![(1 : ℤ)] j)) - 1) : ℝ) ≤
      yuPadicConst 1 (Module.finrank ℚ ℚ) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) 2 *
        Real.log (yuMaxExponent ![(1 : ℤ)] : ℝ) *
        ∏ j : Fin 1,
          yuModifiedLogHeight (Module.finrank ℚ ℚ) (v.asIdeal.inertiaDeg ℤ) 2 (![(3 : ℚ)] j) := by
  intro v
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨2, Nat.prime_two⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hprod : (∏ j : Fin 1, (![(3 : ℚ)] j) ^ (![(1 : ℤ)] j)) - 1 = (2 : ℚ) := by norm_num
  rw [hprod, padicOrder_rat_eq_padicValRat, hv_p, Module.finrank_self,
    ramificationIdx_int_rat, inertiaDeg_int_rat]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  rw [hval, Int.cast_one]
  have hH_ge : (1 : ℝ) ≤ ∏ j : Fin 1, yuModifiedLogHeight 1 1 2 (![(3 : ℚ)] j) := by
    simpa using one_div_le_yuModifiedLogHeight 1 1 2 (3 : ℚ)
  have hC : 1 ≤ yuPadicConst 1 1 1 1 2 := by
    rw [yuPadicConst_def]
    have hlog4 : (1 / 2 : ℝ) < Real.log 4 :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log (by norm_num) (by norm_num))
    have heq : 16 * (20 * ((1 + 1 : ℕ) : ℝ) * (1 : ℕ)) ^ (2 * 1 + 4) * (1 : ℕ) * (2 : ℕ) ^ 1 *
        Real.log (2 * ((1 + 1 : ℕ) : ℝ) * (1 : ℕ)) = 131072000000 * Real.log 4 := by
      push_cast; norm_num
    rw [heq]; linarith
  exact (hC.trans (le_mul_of_one_le_right (by linarith) (one_lt_log_yuMaxExponent _).le)).trans
    (le_mul_of_one_le_right (by positivity) hH_ge)

/-- **Under standard Lean axioms, concrete $n = 2, p = 3$ base case**: over $\mathbb{Q}$, the
tuple $\alpha = (2, 5)$,
$b = (1, 1)$ at the $3$-adic place satisfies the exact Yu bound unconditionally, since
$\mathrm{ord}_3(2^1 \cdot 5^1 - 1) = \mathrm{ord}_3(9) = 2$. -/
theorem yu_padicLogarithms_bound_rat_three_two_five :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨3, Nat.prime_three⟩ : Nat.Primes)
    (padicOrder v ((∏ j : Fin 2, (![(2 : ℚ), 5] j) ^ (![(1 : ℤ), 1] j)) - 1) : ℝ) ≤
      yuPadicConst 2 (Module.finrank ℚ ℚ) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) 3 *
        Real.log (yuMaxExponent ![(1 : ℤ), 1] : ℝ) *
        ∏ j : Fin 2,
          yuModifiedLogHeight (Module.finrank ℚ ℚ) (v.asIdeal.inertiaDeg ℤ) 3
            (![(2 : ℚ), 5] j) := by
  intro v
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 3 := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨3, Nat.prime_three⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hprod : (∏ j : Fin 2, (![(2 : ℚ), 5] j) ^ (![(1 : ℤ), 1] j)) - 1 = (3 : ℚ) ^ (2 : ℕ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  rw [hprod, padicOrder_rat_eq_padicValRat, hv_p, Module.finrank_self,
    ramificationIdx_int_rat, inertiaDeg_int_rat]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hval : padicValRat 3 ((3 : ℚ) ^ (2 : ℕ)) = 2 := by
    rw [padicValRat.pow,
      show padicValRat 3 (3 : ℚ) = 1 from by simpa using padicValRat.self (p := 3) (by norm_num)]
    norm_num
  rw [hval, Int.cast_ofNat]
  have hH_ge : (1 : ℝ) ≤ ∏ j : Fin 2, yuModifiedLogHeight 1 1 3 (![(2 : ℚ), 5] j) := by
    rw [Fin.prod_univ_two]
    exact one_le_mul_of_one_le_of_one_le
      (by simpa using one_div_le_yuModifiedLogHeight 1 1 3 (2 : ℚ))
      (by simpa using one_div_le_yuModifiedLogHeight 1 1 3 (5 : ℚ))
  have hC : 2 ≤ yuPadicConst 2 1 1 1 3 := by
    rw [yuPadicConst_def]
    have hlog6 : (1 / 2 : ℝ) < Real.log 6 :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log (by norm_num) (by norm_num))
    have heq : 16 * (20 * ((2 + 1 : ℕ) : ℝ) * (1 : ℕ)) ^ (2 * 2 + 4) * (1 : ℕ) * (3 : ℕ) ^ 1 *
        Real.log (2 * ((2 + 1 : ℕ) : ℝ) * (1 : ℕ)) = 8062156800000000 * Real.log 6 := by
      push_cast; norm_num
    rw [heq]; linarith
  exact (hC.trans (le_mul_of_one_le_right (by linarith) (one_lt_log_yuMaxExponent _).le)).trans
    (le_mul_of_one_le_right (by positivity) hH_ge)

/-- **Sharpness (under standard Lean axioms) counterexample (nonvanishing hypothesis
$\prod \alpha_j^{b_j} - 1 \ne 0$)**: over $\mathbb{Q}$, the tuple $\alpha = (2, 4)$ and nonzero
exponent vector $b = (2, -1)$ satisfy $\alpha_j \ne 0, 1$ and $b \ne 0$, yet
$\prod_j \alpha_j^{b_j} - 1 = 0$. -/
theorem exists_prod_zpow_sub_one_eq_zero :
    ∃ (α : Fin 2 → ℚ) (b : Fin 2 → ℤ),
      (∀ j, α j ≠ 0) ∧ (∀ j, α j ≠ 1) ∧ b ≠ 0 ∧ (∏ j, α j ^ b j) - 1 = 0 := by
  refine ⟨![(2 : ℚ), 4], ![(2 : ℤ), -1], ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · intro h0; have := congrFun h0 0; norm_num at this
  · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

private theorem prime_pow_succ_dvd_one_add_prime_pow_prime_pow (p k : ℕ) :
    p ^ (k + 1) ∣ (1 + p) ^ (p ^ k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1le : 1 ≤ (1 + p) ^ (p ^ k) := Nat.one_le_pow _ _ (by omega)
    obtain ⟨m, hm⟩ := ih
    have hx : (1 + p) ^ (p ^ k) = 1 + p ^ (k + 1) * m := by omega
    have hpow : (1 + p) ^ (p ^ (k + 1)) = (p ^ (k + 1) * m + 1) ^ p := by
      conv_lhs => rw [pow_succ, pow_mul, hx, add_comm]
    rw [hpow, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    rw [Nat.add_sub_cancel]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases i with _ | i
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      exact ⟨m, by rw [Nat.cast_id, pow_succ]; ring⟩
    · rw [mul_pow]
      have hexp : k + 2 ≤ (k + 1) * (i + 2) := by nlinarith
      have hdvd : p ^ (k + 2) ∣ (p ^ (k + 1)) ^ (i + 2) := by
        rw [← pow_mul]; exact pow_dvd_pow p hexp
      exact hdvd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))

/-- **standard Lean axioms Lifting-the-Exponent lower bound**: for every prime `p` and every `k
: ℕ`,
`k + 1 ≤ padicValNat p ((1 + p) ^ (p ^ k) - 1)`. -/
theorem succ_le_padicValNat_one_add_prime_pow_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    k + 1 ≤ padicValNat p ((1 + p) ^ (p ^ k) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < 1 + p := by have := hp.pos; omega
  have hgt : 1 < (1 + p) ^ (p ^ k) := one_lt_pow₀ hp1 (pow_ne_zero k hp.ne_zero)
  have hne : (1 + p) ^ (p ^ k) - 1 ≠ 0 := by omega
  rw [Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le hne).mp (prime_pow_succ_dvd_one_add_prime_pow_prime_pow p k)

/-- **Sharpness (under standard Lean axioms) counterexample (necessity of `log (yuMaxExponent b)`
growth)**: for every
prime `p` and every real constant `C`, there exists a nonzero integer exponent `b : Fin 1 → ℤ`
such that `(1 + p) ^ (b 0) - 1 ≠ 0` and its $p$-adic order strictly exceeds `C`, refuting any
exponent-independent upper bound. -/
theorem exists_padicOrder_gt_const {p : ℕ} (hp : p.Prime) (C : ℝ) :
    let v : HeightOneSpectrum (𝓞 ℚ) :=
      (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
    ∃ b : Fin 1 → ℤ, b ≠ 0 ∧
      (∏ j : Fin 1, (![(1 + p : ℚ)] j) ^ b j) - 1 ≠ 0 ∧
      C < (padicOrder v ((∏ j : Fin 1, (![(1 + p : ℚ)] j) ^ b j) - 1) : ℝ) := by
  intro v
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let b : Fin 1 → ℤ := ![(p ^ k : ℕ)]
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨p, hp⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hp1 : 1 < 1 + p := by have := hp.pos; omega
  have hgt : 1 < (1 + p) ^ (p ^ k) := one_lt_pow₀ hp1 (pow_ne_zero k hp.ne_zero)
  have hprod : (∏ j : Fin 1, (![(1 + p : ℚ)] j) ^ b j) - 1 =
      (((1 + p) ^ (p ^ k) - 1 : ℕ) : ℚ) := by
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, b, zpow_natCast]
    rw [Nat.cast_sub hgt.le, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 0
    simp only [b, Matrix.cons_val_zero, Pi.zero_apply, Nat.cast_eq_zero] at this
    exact pow_ne_zero k hp.ne_zero this
  · rw [hprod]; exact Nat.cast_ne_zero.mpr (by omega)
  · rw [hprod, padicOrder_rat_eq_padicValRat, hv_p, padicValRat.of_nat, Int.cast_natCast]
    have hle := succ_le_padicValNat_one_add_prime_pow_prime_pow hp k
    rw [Nat.padicValNat_def] at hle
    have hleR : ((k + 1 : ℕ) : ℝ) ≤ (multiplicity p ((1 + p) ^ (p ^ k) - 1) : ℝ) :=
      Nat.cast_le.mpr hle
    push_cast at hleR
    linarith

/-! ### Kunrui Yu's $p$-Adic Linear Forms in Logarithms (Canonical Megatheorem) -/

/-- **Kunrui Yu's $p$-adic linear forms in logarithms bound**: for any number field $K$ of degree
$d = [K : \mathbb{Q}]$, any height-one prime $v$ of $\mathcal{O}_K$ lying above a rational prime
$p$ with ramification index $e = e_v$ and residue degree $f = f_v$, any $n \ge 1$ nonzero elements
$\alpha_1, \dots, \alpha_n \in K^\times$, and any nonzero integer vector $b \in \mathbb{Z}^n
\setminus \{0\}$ such that $\prod_{j=1}^n \alpha_j^{b_j} - 1 \ne 0$,
\[
  \mathrm{ord}_v\Bigl(\prod_{j=1}^n \alpha_j^{b_j} - 1\Bigr) \le
    C_{\mathrm{Yu}}(n, d, e, f, p) \, (\log B(b)) \,
    \prod_{j=1}^n \max\Bigl(h(\alpha_j),\, \frac{f \log p}{d},\, \frac{1}{d}\Bigr).
\]

Reference: Kunrui Yu (2007), *$p$-adic logarithmic forms and group varieties III*, Forum Math. 19,
187–280, Main Theorem (p. 190). -/
theorem yu_padicLogarithms_bound
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K))
    {p : ℕ} (hp : p.Prime)
    (hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)})
    {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → K) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hb : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0) :
    (padicOrder v ((∏ j, α j ^ b j) - 1) : ℝ) ≤
      yuPadicConst n (Module.finrank ℚ K) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) p *
        Real.log (yuMaxExponent b : ℝ) *
        ∏ j, yuModifiedLogHeight (Module.finrank ℚ K) (v.asIdeal.inertiaDeg ℤ) p (α j) := by
  have h := NumberField.YuPadic.yu_padicLogarithms_bound_core v hp hv hn α hα b hb hΞ
  have hconst :
      yuPadicConst n (Module.finrank ℚ K) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) p =
        NumberField.YuPadic.yuTargetConst n (Module.finrank ℚ K) (v.asIdeal.ramificationIdx ℤ)
          (v.asIdeal.inertiaDeg ℤ) p := by
    rw [yuPadicConst_def, NumberField.YuPadic.yuTargetConst_def]
  simpa only [padicOrder_def, hconst, yuMaxExponent_def, yuModifiedLogHeight_def] using h

end NumberField

/-! ### Rational Specialization of Kunrui Yu's Bound -/

namespace Rat

/-- **Rational specialization of Kunrui Yu's $p$-adic bound**: for every prime $p$, $n \ge 1$
nonzero rationals $\alpha_1, \dots, \alpha_n \in \mathbb{Q}^\times$, and nonzero integer vector
$b \in \mathbb{Z}^n \setminus \{0\}$ with $\prod_j \alpha_j^{b_j} - 1 \ne 0$,
\[
  v_p\Bigl(\prod_{j=1}^n \alpha_j^{b_j} - 1\Bigr) \le
    C_{\mathrm{Yu}}(n, 1, 1, 1, p) \, (\log B(b)) \,
    \prod_{j=1}^n h'_{1,1,p}(\alpha_j).
\] -/
theorem yu_padicValRat_prod_zpow_sub_one_le
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 1 ≤ n)
    (α : Fin n → ℚ) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (hb : b ≠ 0)
    (hΞ : (∏ j, α j ^ b j) - 1 ≠ 0) :
    (padicValRat p ((∏ j, α j ^ b j) - 1) : ℝ) ≤
      NumberField.yuPadicConst n 1 1 1 p *
        Real.log (NumberField.yuMaxExponent b : ℝ) *
        ∏ j, NumberField.yuModifiedLogHeight 1 1 p (α j) := by
  let v : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨p, hp⟩ : Nat.Primes)
  have hv_p : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    have h := Equiv.apply_symm_apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ))
      (⟨p, hp⟩ : Nat.Primes)
    exact congrArg Subtype.val h
  have hv : Ideal.under ℤ v.asIdeal = Ideal.span {(p : ℤ)} := by
    rw [NumberField.under_int_asIdeal_rat, hv_p]
  have hbound := NumberField.yu_padicLogarithms_bound v hp hv hn α hα b hb hΞ
  simpa only [NumberField.padicOrder_rat_eq_padicValRat, hv_p, Module.finrank_self,
    NumberField.ramificationIdx_int_rat, NumberField.inertiaDeg_int_rat] using hbound

end Rat

/-! ### Direct Discharge of `TauCeti.abs_padicValRat_le_of_add_eq_one` and Coates–Győry Bounds -/

namespace NumberField

private theorem prod_orderEmbOfFin {α β : Type*} [CommMonoid β] [LinearOrder α]
    (S : Finset α) (f : α → β) :
    (∏ j : Fin S.card, f (S.orderEmbOfFin rfl j)) = ∏ x ∈ S, f x := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext x; simp
  conv_rhs => rw [← hmap, Finset.prod_map]
  rfl

private theorem sum_orderEmbOfFin {α β : Type*} [AddCommMonoid β] [LinearOrder α]
    (S : Finset α) (f : α → β) :
    (∑ j : Fin S.card, f (S.orderEmbOfFin rfl j)) = ∑ x ∈ S, f x := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S := by ext x; simp
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

private theorem yuModifiedLogHeight_prime_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p ∈ S) (j : Fin S.card) :
    yuModifiedLogHeight 1 1 p (S.orderEmbOfFin rfl j : ℚ) ≤
      max (Real.log ((S.sup id : ℕ) : ℝ)) 1 := by
  set q := S.orderEmbOfFin rfl j
  have hq_mem : q ∈ S := Finset.orderEmbOfFin_mem S rfl j
  have hq_log : Real.log (q : ℝ) ≤ Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (hS q hq_mem).pos)
      (Nat.cast_le.mpr (Finset.le_sup (f := id) hq_mem))
  have hp_log : Real.log (p : ℝ) ≤ Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (hS p hp).pos)
      (Nat.cast_le.mpr (Finset.le_sup (f := id) hp))
  refine yuModifiedLogHeight_le_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [absLogHeight₁_natCast]; exact hq_log.trans (le_max_left _ 1)
  · simp only [Nat.cast_one, one_mul, div_one]; exact hp_log.trans (le_max_left _ 1)
  · simp only [Nat.cast_one, div_one]; exact le_max_right _ 1

private theorem prod_yuModifiedLogHeight_prime_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p ∈ S) :
    (∏ j : Fin S.card, yuModifiedLogHeight 1 1 p (S.orderEmbOfFin rfl j : ℚ)) ≤
      max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card := by
  calc (∏ j : Fin S.card, yuModifiedLogHeight 1 1 p (S.orderEmbOfFin rfl j : ℚ))
    _ ≤ ∏ _ : Fin S.card, max (Real.log ((S.sup id : ℕ) : ℝ)) 1 :=
        Finset.prod_le_prod₀ (fun j _ ↦ yuModifiedLogHeight_nonneg 1 1 p _)
          (fun j _ ↦ yuModifiedLogHeight_prime_le hS hp j)
    _ = max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card := by simp

private theorem padicValRat_prod_eq_sum {ι : Type*} (t : Finset ι) {p : ℕ} [Fact p.Prime]
    (f : ι → ℚ) (hf : ∀ i ∈ t, f i ≠ 0) :
    padicValRat p (∏ i ∈ t, f i) = ∑ i ∈ t, padicValRat p (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has,
      padicValRat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem padicValRat_prod_primes_eq_zero {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (p : S) (b : S → ℤ) (hbp : b p = 0) :
    padicValRat p (∏ q : S, ((q : ℕ) : ℚ) ^ b q) = 0 := by
  have : Fact (p : ℕ).Prime := ⟨hS p p.property⟩
  rw [padicValRat_prod_eq_sum (t := (Finset.univ : Finset S))
    (f := fun q : S ↦ ((q : ℕ) : ℚ) ^ b q)
    (fun q _ ↦ zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hS q q.property).ne_zero))]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [padicValRat.zpow]
  rcases eq_or_ne q p with rfl | hqp
  · simp [hbp]
  · have : Fact (q : ℕ).Prime := ⟨hS q q.property⟩
    have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hqp (Subtype.ext h.symm)
    rw [padicValRat.of_nat, multiplicity_primes hne]; simp

/-- **Yu $p$-adic lower bound in the exact form required by
`TauCeti.abs_padicValRat_le_of_add_eq_one`**: for any finite set `S` of primes, any `p ∈ S`, any
sign `ε : ℤˣ`, and any `b : S → ℤ` with `b p = 0` and `z = ε ∏_{q ∈ S} q ^ b q ≠ 1`,
\[
  \bigl(e \cdot \max(1, \max_{q \in S} |b_q|)\bigr)^{-C(S)} \le |z - 1|_p.
\] -/
theorem ratSUnit_padicNorm_sub_one_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (p : S) (ε : ℤˣ) (b : S → ℤ) (hbp : b p = 0)
    (hz1 : (ε : ℚ) * ∏ q : S, ((q : ℕ) : ℚ) ^ b q ≠ 1) :
    (Real.exp 1 * max 1 ((Finset.univ.sup fun q ↦ (b q).natAbs : ℕ) : ℝ)) ^
        (-ratSUnitPadicConst S) ≤
      (padicNorm p ((ε : ℚ) * ∏ q : S, ((q : ℕ) : ℚ) ^ b q - 1) : ℝ) := by
  have hp_prime : (p : ℕ).Prime := hS p p.property
  have : Fact (p : ℕ).Prime := ⟨hp_prime⟩
  set z : ℚ := (ε : ℚ) * ∏ q : S, ((q : ℕ) : ℚ) ^ b q
  set Sb : ℕ := Finset.univ.sup fun q : S ↦ (b q).natAbs
  set M : ℝ := max 1 (Sb : ℝ)
  set C : ℝ := ratSUnitPadicConst S
  set P : ℕ := S.sup id
  set H : ℝ := max (Real.log (P : ℝ)) 1
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hEM_ge_e : Real.exp 1 ≤ Real.exp 1 * M :=
    le_mul_of_one_le_right (Real.exp_pos 1).le hM_ge1
  have hEM_pos : 0 < Real.exp 1 * M := (Real.exp_pos 1).trans_le hEM_ge_e
  have hlogEM_ge1 : 1 ≤ Real.log (Real.exp 1 * M) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hEM_ge_e)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hp_prime.one_lt)
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (Nat.cast_le.mpr (Finset.le_sup (f :=
        id) p.property))
  have hz_sub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hnorm_eq : (padicNorm p (z - 1) : ℝ) =
      Real.exp (-(padicValRat p (z - 1) : ℝ) * Real.log (p : ℝ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero hz_sub_ne, Rat.cast_zpow, Rat.cast_natCast,
      ← Real.rpow_intCast, Real.rpow_def_of_pos (Nat.cast_pos.mpr hp_prime.pos)]
    simp [mul_comm]
  rw [Real.rpow_def_of_pos hEM_pos, hnorm_eq]
  refine Real.exp_le_exp.mpr ?_
  suffices hkey : (padicValRat p (z - 1) : ℝ) * Real.log (p : ℝ) ≤
      C * Real.log (Real.exp 1 * M) by linarith
  by_cases hz_neg1 : z = -1
  · have hval_le1 : padicValRat p (z - 1) ≤ 1 := by
      rw [hz_neg1, show (-1 - 1 : ℚ) = -((2 : ℕ) : ℚ) by norm_num, padicValRat.neg,
        padicValRat.of_nat]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rcases eq_or_ne (p : ℕ) 2 with hp2 | hp2
      · rw [hp2, Nat.multiplicity_self one_lt_two]; simp
      · rw [multiplicity_primes hp2]; simp
    have hvalR : (padicValRat p (z - 1) : ℝ) ≤ 1 := by exact_mod_cast hval_le1
    have hlogp_C : Real.log (p : ℝ) ≤ C :=
      (hlogp_le.trans (le_max_left _ 1)).trans (le_max_left _ _)
    calc (padicValRat p (z - 1) : ℝ) * Real.log (p : ℝ)
      _ ≤ 1 * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hvalR hlogp_pos.le
      _ ≤ C := by linarith
      _ ≤ C * Real.log (Real.exp 1 * M) :=
          le_mul_of_one_le_right (ratSUnitPadicConst_nonneg S) hlogEM_ge1
  · have hz_add_ne : z + 1 ≠ 0 := fun h ↦ hz_neg1 (by linarith)
    have hprod_ne : (∏ q : S, ((q : ℕ) : ℚ) ^ b q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q _ ↦
        zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hS q q.property).ne_zero)
    have hz_val : padicValRat p z = 0 := by
      rw [padicValRat.mul (Int.cast_ne_zero.mpr ε.ne_zero) hprod_ne,
        padicValRat_prod_primes_eq_zero hS p b hbp, add_zero]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    have hval_le_sq : padicValRat p (z - 1) ≤ padicValRat p (z ^ 2 - 1) := by
      have hadd_nn : 0 ≤ padicValRat p (z + 1) := by
        simpa [hz_val] using padicValRat.min_le_padicValRat_add (p := p) hz_add_ne
      rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring, padicValRat.mul hz_sub_ne hz_add_ne]
      linarith
    have hε_sq : ((ε : ℚ) ^ 2) = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
    let α : Fin S.card → ℚ := fun j ↦ (S.orderEmbOfFin rfl j : ℚ)
    let b' : Fin S.card → ℤ := fun j ↦
      2 * b ⟨S.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S rfl j⟩
    have hz_sq_eq : z ^ 2 = ∏ j : Fin S.card, α j ^ b' j := by
      have hsq : z ^ 2 = ∏ q : S, ((q : ℕ) : ℚ) ^ (2 * b q) := by
        simp only [z, mul_pow, hε_sq, one_mul, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm (b q)]; rfl
      rw [hsq]
      classical
      have h1 : (∏ j : Fin S.card, α j ^ b' j) =
          ∏ j : Fin S.card,
            (if h : (S.orderEmbOfFin rfl j) ∈ S
              then ((S.orderEmbOfFin rfl j : ℕ) : ℚ) ^ (2 * b ⟨S.orderEmbOfFin rfl j, h⟩)
              else 1) :=
        Finset.prod_congr rfl fun j _ ↦ by simp [α, b', Finset.orderEmbOfFin_mem]
      rw [h1, prod_orderEmbOfFin S (fun q : ℕ ↦
        if h : q ∈ S then (q : ℚ) ^ (2 * b ⟨q, h⟩) else 1), ← Finset.prod_attach S]
      exact (Finset.prod_congr rfl fun q _ ↦ by simp [q.property]).symm
    have hΞ_ne : (∏ j : Fin S.card, α j ^ b' j) - 1 ≠ 0 := by
      rw [← hz_sq_eq, show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
      exact mul_ne_zero hz_sub_ne hz_add_ne
    have hb'_ne : b' ≠ 0 := fun h0 ↦ hΞ_ne (by simp [h0])
    have hyu := Rat.yu_padicValRat_prod_zpow_sub_one_le hp_prime
        (Finset.card_pos.mpr ⟨p.val, p.property⟩) α
      (fun j ↦ Nat.cast_ne_zero.mpr (hS _ (Finset.orderEmbOfFin_mem S rfl j)).ne_zero)
      b' hb'_ne hΞ_ne
    rw [← hz_sq_eq] at hyu
    have hlogB' : Real.log (yuMaxExponent b' : ℝ) ≤ 2 * Real.log (Real.exp 1 * M) := by
      have hB'_le : (yuMaxExponent b' : ℝ) ≤ (Real.exp 1 * M) ^ 2 := by
        have h3M : (yuMaxExponent b' : ℝ) ≤ 3 * M := by
          rw [yuMaxExponent_def, Nat.cast_max, Nat.cast_ofNat]
          refine max_le ?_ (by linarith)
          have hsup_le : (Finset.univ.sup fun j : Fin S.card ↦ (b' j).natAbs) ≤ 2 * Sb := by
            refine Finset.sup_le fun j _ ↦ ?_
            dsimp only [b']
            rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 by rfl]
            let qj : S := ⟨S.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem S rfl j⟩
            exact Nat.mul_le_mul_left 2
              (Finset.le_sup (f := fun q : S ↦ (b q).natAbs) (Finset.mem_univ qj))
          have hsupR : ((Finset.univ.sup fun j : Fin S.card ↦ (b' j).natAbs : ℕ) : ℝ) ≤
              2 * (Sb : ℝ) := by exact_mod_cast hsup_le
          linarith [le_max_right (1 : ℝ) (Sb : ℝ)]
        have he2 : (3 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_one_gt_d9]
        nlinarith [h3M, he2]
      have hB'_pos : (0 : ℝ) < (yuMaxExponent b' : ℝ) := by
        exact_mod_cast (by linarith [three_le_yuMaxExponent b'] : 0 < yuMaxExponent b')
      calc Real.log (yuMaxExponent b' : ℝ)
        _ ≤ Real.log ((Real.exp 1 * M) ^ 2) := Real.log_le_log hB'_pos hB'_le
        _ = 2 * Real.log (Real.exp 1 * M) := by rw [Real.log_pow]; norm_num
    have hC_yu_le : yuPadicConst S.card 1 1 1 p ≤ yuPadicConst S.card 1 1 1 P :=
      yuPadicConst_mono_prime (Finset.le_sup (f := id) p.property)
    have hvalR : (padicValRat p (z - 1) : ℝ) ≤ (padicValRat p (z ^ 2 - 1) : ℝ) := by
      exact_mod_cast hval_le_sq
    have hord_bound : (padicValRat p (z - 1) : ℝ) ≤
        2 * yuPadicConst S.card 1 1 1 P * H ^ S.card * Real.log (Real.exp 1 * M) := by
      have h1 : yuPadicConst S.card 1 1 1 p * Real.log (yuMaxExponent b' : ℝ) ≤
          yuPadicConst S.card 1 1 1 P * (2 * Real.log (Real.exp 1 * M)) :=
        mul_le_mul hC_yu_le hlogB' (log_yuMaxExponent_pos b').le (yuPadicConst_nonneg _ _ _ _ _)
      have h2 := mul_le_mul h1 (prod_yuModifiedLogHeight_prime_le hS p.property)
        (Finset.prod_nonneg fun j _ ↦ yuModifiedLogHeight_nonneg 1 1 p _)
        (mul_nonneg (yuPadicConst_nonneg _ _ _ _ _) (by linarith))
      linarith
    have hstep : (padicValRat p (z - 1) : ℝ) * Real.log (p : ℝ) ≤
        (2 * Real.log (P : ℝ) * yuPadicConst S.card 1 1 1 P * H ^ S.card) *
          Real.log (Real.exp 1 * M) := by
      have h1 := mul_le_mul_of_nonneg_right hord_bound hlogp_pos.le
      have hH_nn : 0 ≤ H := zero_le_one.trans (le_max_right _ 1)
      have h2 := mul_le_mul_of_nonneg_left hlogp_le
        (show 0 ≤ 2 * yuPadicConst S.card 1 1 1 P * H ^ S.card * Real.log (Real.exp 1 * M) from
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (yuPadicConst_nonneg _ _ _ _ _))
            (pow_nonneg hH_nn _)) (by linarith))
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

/-- **Effective $p$-adic valuation bound for rational $S$-unit solutions** (direct discharge of
`TauCeti.abs_padicValRat_le_of_add_eq_one` via Kunrui Yu's theorem): for every finite set `S` of
rational primes, every `(x, y) ∈ TauCeti.ratSUnitSolutionSet S`, and every prime `p`,
\[
  |v_p(x)| \le \max\Bigl(1,\, \frac{2 C(S)}{\log 2} \log\frac{2 C(S)}{\log 2}\Bigr).
\] -/
theorem abs_padicValRat_le_of_mem_ratSUnitSolutionSet
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {x y : ℚˣ} (hxy : (x, y) ∈ TauCeti.ratSUnitSolutionSet S)
    {p : ℕ} (hp : p.Prime) :
    (|padicValRat p (x : ℚ)| : ℝ) ≤
      max 1 (2 * ratSUnitPadicConst S / Real.log 2 *
        Real.log (2 * ratSUnitPadicConst S / Real.log 2)) :=
  TauCeti.abs_padicValRat_le_of_add_eq_one hS (ratSUnitPadicConst_nonneg S)
    (fun q ε b hbq hz1 ↦ ratSUnit_padicNorm_sub_one_ge hS q ε b hbq hz1)
    hxy.1 hxy.2.1 hxy.2.2 hp

/-! ### Coates–Győry Effective Bounds for Coprime $S$-Smooth Triples and Rational $S$-Units -/

private def sUnitExpDiff (S : Finset ℕ) (y z : ℕ) (j : Fin S.card) : ℤ :=
  (z.factorization (S.orderEmbOfFin rfl j) : ℤ) -
    (y.factorization (S.orderEmbOfFin rfl j) : ℤ)

private theorem prod_finset_factorization_eq {S : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hsupp : ∀ p, p.Prime → p ∣ n → p ∈ S) :
    (∏ p ∈ S, p ^ n.factorization p) = n := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hsub : n.factorization.support ⊆ S := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hsupp p hp.1 hp.2.1
  calc (∏ p ∈ S, p ^ n.factorization p)
    _ = n.factorization.prod (fun p k ↦ p ^ k) :=
        (Finsupp.prod_of_support_subset _ hsub _ (fun _ _ ↦ pow_zero _)).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn0

private theorem sum_factorization_mul_log_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {n : ℕ} (hn : 1 ≤ n) (hsupp : ∀ p, p.Prime → p ∣ n → p ∈ S) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ) := by
  have hprod : (∏ p ∈ S, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast prod_finset_factorization_eq hn hsupp
  rw [← hprod, Real.log_prod fun p hp ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)]
  exact Finset.sum_congr rfl fun p _ ↦ (Real.log_pow _ _).symm

private theorem prod_rat_zpow_sUnitExpDiff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {y z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hysupp : ∀ p, p.Prime → p ∣ y → p ∈ S) (hzsupp : ∀ p, p.Prime → p ∣ z → p ∈ S) :
    (∏ j : Fin S.card, (S.orderEmbOfFin rfl j : ℚ) ^ sUnitExpDiff S y z j) =
      (z : ℚ) / (y : ℚ) := by
  simp only [sUnitExpDiff]
  rw [prod_orderEmbOfFin S
    (fun p : ℕ ↦ (p : ℚ) ^ ((z.factorization p : ℤ) - (y.factorization p : ℤ)))]
  have hdiv : (∏ p ∈ S, (p : ℚ) ^ ((z.factorization p : ℤ) - (y.factorization p : ℤ))) =
      ∏ p ∈ S, ((p : ℚ) ^ z.factorization p / (p : ℚ) ^ y.factorization p) :=
    Finset.prod_congr rfl fun p hp ↦ by
      rw [zpow_sub₀ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero), zpow_natCast, zpow_natCast]
  rw [hdiv, Finset.prod_div_distrib,
    show (∏ p ∈ S, (p : ℚ) ^ z.factorization p) = (z : ℚ) from
      by exact_mod_cast prod_finset_factorization_eq hz hzsupp,
    show (∏ p ∈ S, (p : ℚ) ^ y.factorization p) = (y : ℚ) from
      by exact_mod_cast prod_finset_factorization_eq hy hysupp]

private theorem sum_real_mul_log_sUnitExpDiff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {y z : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hysupp : ∀ p, p.Prime → p ∣ y → p ∈ S) (hzsupp : ∀ p, p.Prime → p ∣ z → p ∈ S) :
    (∑ j : Fin S.card, (sUnitExpDiff S y z j : ℝ) * Real.log (S.orderEmbOfFin rfl j : ℝ)) =
      Real.log ((z : ℝ) / (y : ℝ)) := by
  simp only [sUnitExpDiff]
  rw [sum_orderEmbOfFin S
    (fun p : ℕ ↦ (((z.factorization p : ℤ) - (y.factorization p : ℤ) : ℤ) : ℝ) * Real.log (p : ℝ))]
  have hsub : (∑ p ∈ S, (((z.factorization p : ℤ) - (y.factorization p : ℤ) : ℤ) : ℝ) *
      Real.log (p : ℝ)) =
      (∑ p ∈ S, (z.factorization p : ℝ) * Real.log (p : ℝ)) -
        ∑ p ∈ S, (y.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by push_cast; ring
  rw [hsub, sum_factorization_mul_log_eq hS hz hzsupp, sum_factorization_mul_log_eq hS hy hysupp,
    ← Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]

private theorem sUnitExpDiff_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {y z : ℕ} (hy : 1 ≤ y) (hyz : y < z)
    (hysupp : ∀ p, p.Prime → p ∣ y → p ∈ S) (hzsupp : ∀ p, p.Prime → p ∣ z → p ∈ S) :
    sUnitExpDiff S y z ≠ 0 := by
  intro h0
  have hprod := prod_rat_zpow_sUnitExpDiff hS hy (hy.trans hyz.le) hysupp hzsupp
  rw [h0] at hprod
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one] at hprod
  exact hyz.ne' (Nat.cast_injective
    ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))).mp hprod.symm))

private theorem factorization_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    (n.factorization p : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases h0 : n.factorization p = 0
  · rw [h0, Nat.cast_zero]; exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) hlog2.le
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors
      (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    have hpow_le : 2 ^ n.factorization p ≤ n :=
      (Nat.pow_le_pow_left hp.two_le _).trans (Nat.le_of_dvd hn (Nat.ordProj_dvd n p))
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.factorization p)
      (by exact_mod_cast hpow_le : (2 : ℝ) ^ n.factorization p ≤ (n : ℝ))
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2).mpr hlog

private theorem yuMaxExponent_sUnitExpDiff_le {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime) {y z : ℕ} (hy : 1 ≤ y) (hyz : y ≤ z)
    (hlogz : 3 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ) < Real.log (z : ℝ)) :
    (yuMaxExponent (sUnitExpDiff S y z) : ℝ) ≤ Real.log (z : ℝ) / Real.log 2 := by
  have hz : 1 ≤ z := hy.trans hyz
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨p₀, hp₀⟩ := hSne
  have hlog2_le_P : Real.log 2 ≤ Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_le_log zero_lt_two
      (Nat.ofNat_le_cast.mpr ((hS p₀ hp₀).two_le.trans (Finset.le_sup (f := id) hp₀)))
  have hs1 : (1 : ℝ) ≤ (S.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨p₀, hp₀⟩)
  set r : ℝ := Real.log (z : ℝ) / Real.log 2
  have h3_le : ((3 : ℕ) : ℝ) ≤ r := (le_div_iff₀ hlog2).mpr (by push_cast; nlinarith)
  have hB_le : yuMaxExponent (sUnitExpDiff S y z) ≤ ⌊r⌋₊ := by
    refine yuMaxExponent_le_iff.mpr ⟨fun j ↦ ?_, Nat.le_floor h3_le⟩
    set p := S.orderEmbOfFin rfl j
    have hdiff : (sUnitExpDiff S y z j).natAbs ≤ max (z.factorization p) (y.factorization p) := by
      simp only [sUnitExpDiff, p]; omega
    refine hdiff.trans (Nat.le_floor ?_)
    rw [Nat.cast_max]
    exact max_le (factorization_le_log_div_log_two hz p)
      ((factorization_le_log_div_log_two hy p).trans
        (div_le_div_of_nonneg_right
          (Real.log_le_log (Nat.cast_pos.mpr hy) (Nat.cast_le.mpr hyz)) hlog2.le))
  exact (Nat.cast_le.mpr hB_le).trans (Nat.floor_le ((Nat.cast_nonneg 3).trans h3_le))

private theorem bakerModifiedHeight_prime_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (j : Fin S.card) :
    bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ))
        (S.orderEmbOfFin rfl j : ℚ) ≤
      max (Real.log ((S.sup id : ℕ) : ℝ)) 1 := by
  set p := S.orderEmbOfFin rfl j
  have hp_mem : p ∈ S := Finset.orderEmbOfFin_mem S rfl j
  have hp1 : 1 ≤ p := (hS p hp_mem).one_lt.le
  have hlog_le : Real.log (p : ℝ) ≤ Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hp1) (Nat.cast_le.mpr (Finset.le_sup (f := id) hp_mem))
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hp1)
  rw [bakerModifiedHeight_def, Module.finrank_self, Nat.cast_one, div_one, div_one]
  refine max_le ?_ (max_le ?_ (le_max_right _ 1))
  · rw [absLogHeight₁_natCast]; exact hlog_le.trans (le_max_left _ 1)
  · simp only [map_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p),
      Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    exact hlog_le.trans (le_max_left _ 1)

private theorem log_log_div_le_of_add_eq {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz4 : 4 ≤ z)
    (hxyz : x + y = z) (hcase1 : (x : ℝ) ≤ Real.sqrt (z : ℝ)) :
    Real.log (Real.log ((z : ℝ) / (y : ℝ))) ≤ Real.log 2 - (1 / 2 : ℝ) * Real.log (z : ℝ) := by
  have hyR_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  have hzR_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1lt_zy : 1 < (z : ℝ) / (y : ℝ) := (one_lt_div hyR_pos).mpr (Nat.cast_lt.mpr (by omega))
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (z : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hz4)
  have hxyzR : (x : ℝ) + (y : ℝ) = (z : ℝ) := by exact_mod_cast hxyz
  have hy_ge_half : (z : ℝ) / 2 ≤ (y : ℝ) := by nlinarith [Real.mul_self_sqrt hzR_pos.le]
  have hzy : (z : ℝ) / (y : ℝ) = (x : ℝ) / (y : ℝ) + 1 := by field_simp [hyR_pos.ne']; linarith
  have hxy_le : (x : ℝ) / (y : ℝ) ≤ 2 / Real.sqrt (z : ℝ) := by
    rw [div_le_div_iff₀ hyR_pos (by positivity)]
    nlinarith [Real.mul_self_sqrt hzR_pos.le]
  have hΛ_upper : Real.log ((z : ℝ) / (y : ℝ)) ≤ 2 / Real.sqrt (z : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans h1lt_zy), hzy]
  have hle := Real.log_le_log (Real.log_pos h1lt_zy) hΛ_upper
  rw [Real.log_div two_ne_zero (by positivity), Real.log_sqrt hzR_pos.le] at hle
  linarith

@[megatheorem_corollary]
private theorem sUnit_case_one_archimedean {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime) {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz4 : 4 ≤ z)
    (hxyz : x + y = z) (hysupp : ∀ p, p.Prime → p ∣ y → p ∈ S)
    (hzsupp : ∀ p, p.Prime → p ∣ z → p ∈ S) (hcase1 : (x : ℝ) ≤ Real.sqrt (z : ℝ)) :
    Real.log (z : ℝ) ≤
      (2 + 2 * bakerWustholzConst S.card 1 *
        max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card) *
        Real.log (yuMaxExponent (sUnitExpDiff S y z) : ℝ) := by
  set s := S.card
  set b := sUnitExpDiff S y z
  let α : Fin s → ℚ := fun j ↦ (S.orderEmbOfFin rfl j : ℚ)
  have hΛ_eq : (∑ j : Fin s, (b j : ℝ) * Real.log (Rat.castHom ℝ (α j))) =
      Real.log ((z : ℝ) / (y : ℝ)) := by
    simpa [α] using sum_real_mul_log_sUnitExpDiff hS hy (by omega) hysupp hzsupp
  have hΛ_pos : 0 < Real.log ((z : ℝ) / (y : ℝ)) :=
    Real.log_pos ((one_lt_div (Nat.cast_pos.mpr hy)).mpr (Nat.cast_lt.mpr (by omega)))
  have hbw := Real.bakerWustholz_linearForm_log (Rat.castHom ℝ) (Finset.card_pos.mpr hSne) α
    (fun j ↦ by
      dsimp only [α]
      rw [map_natCast]
      exact Nat.cast_pos.mpr (hS _ (Finset.orderEmbOfFin_mem S rfl j)).pos)
    b (by rw [hΛ_eq]; exact hΛ_pos.ne')
  rw [hΛ_eq, abs_of_pos hΛ_pos, Module.finrank_self] at hbw
  have hprod_le : (∏ j : Fin s,
      bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α j)) ≤
      max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ s := by
    calc (∏ j : Fin s, bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α j))
      _ ≤ ∏ _ : Fin s, max (Real.log ((S.sup id : ℕ) : ℝ)) 1 :=
          Finset.prod_le_prod₀ (fun j _ ↦ bakerModifiedHeight_nonneg _ _)
            (fun j _ ↦ bakerModifiedHeight_prime_le hS j)
      _ = max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ s := by simp
  have hB_le : bakerCoeffBound b ≤ (yuMaxExponent b : ℝ) := by
    rw [bakerCoeffBound_def, yuMaxExponent_def, Nat.cast_max, Nat.cast_ofNat]
    exact max_le ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (le_max_right _ _))
      (le_max_left _ _)
  have hC_nn : 0 ≤ bakerWustholzConst s 1 := bakerWustholzConst_nonneg s 1
  have hrhs_le : bakerWustholzConst s 1 *
        (∏ j : Fin s, bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α j)) *
        Real.log (bakerCoeffBound b) ≤
      bakerWustholzConst s 1 * max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ s *
        Real.log (yuMaxExponent b : ℝ) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hprod_le hC_nn)
      (Real.log_le_log (bakerCoeffBound_pos b) hB_le)
      (zero_le_one.trans (one_le_log_bakerCoeffBound b))
      (mul_nonneg hC_nn (pow_nonneg (zero_le_one.trans (le_max_right _ 1)) s))
  nlinarith [log_log_div_le_of_add_eq hx hy hz4 hxyz hcase1, one_lt_log_yuMaxExponent b,
    Real.log_two_lt_d9]

private theorem exists_prime_factorization_gt {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ p ∈ S, p.Prime) {x z : ℕ} (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hxsupp : ∀ p, p.Prime → p ∣ x → p ∈ S) (hcase2 : Real.sqrt (z : ℝ) < (x : ℝ)) :
    ∃ p ∈ S, Real.log (z : ℝ) / (2 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ)) <
      (x.factorization p : ℝ) := by
  have hs_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  obtain ⟨p₀, hp₀⟩ := hSne
  have hlogP_pos : 0 < Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr
      ((hS p₀ hp₀).one_lt.trans_le (Finset.le_sup (f := id) hp₀)))
  have hzR_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have hlog_lt : (1 / 2 : ℝ) * Real.log (z : ℝ) < Real.log (x : ℝ) := by
    have h := Real.log_lt_log (Real.sqrt_pos.mpr hzR_pos) hcase2
    rw [Real.log_sqrt hzR_pos.le] at h; linarith
  have hx_sum := (sum_factorization_mul_log_eq hS hx hxsupp).symm
  by_contra hnot
  push Not at hnot
  have hsum_le : (∑ p ∈ S, (x.factorization p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ _ ∈ S, Real.log (z : ℝ) / (2 * (S.card : ℝ)) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log ((S.sup id : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (hS p hp).pos)
        (Nat.cast_le.mpr (Finset.le_sup (f := id) hp))
    calc (x.factorization p : ℝ) * Real.log (p : ℝ)
      _ ≤ (x.factorization p : ℝ) * Real.log ((S.sup id : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlogp_le (Nat.cast_nonneg _)
      _ ≤ (Real.log (z : ℝ) / (2 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ))) *
            Real.log ((S.sup id : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (hnot p hp) hlogP_pos.le
      _ = Real.log (z : ℝ) / (2 * (S.card : ℝ)) := by field_simp [hlogP_pos.ne']
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hrhs : (S.card : ℝ) * (Real.log (z : ℝ) / (2 * (S.card : ℝ))) =
      (1 / 2 : ℝ) * Real.log (z : ℝ) := by field_simp [hs_pos.ne']
  linarith [hx_sum, hrhs]

private theorem sUnit_case_two_padic {S : Finset ℕ} (hSne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime)
    {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hxyz : x + y = z)
    (hgcd : Nat.gcd (Nat.gcd x y) z = 1)
    (hxsupp : ∀ p, p.Prime → p ∣ x → p ∈ S) (hysupp : ∀ p, p.Prime → p ∣ y → p ∈ S)
    (hzsupp : ∀ p, p.Prime → p ∣ z → p ∈ S) (hcase2 : Real.sqrt (z : ℝ) < (x : ℝ)) :
    Real.log (z : ℝ) ≤
      (2 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ) *
        yuPadicConst S.card 1 1 1 (S.sup id) *
        max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ S.card) *
        Real.log (yuMaxExponent (sUnitExpDiff S y z) : ℝ) := by
  set s := S.card
  set b := sUnitExpDiff S y z
  have hs_pos_nat : 1 ≤ s := Finset.card_pos.mpr hSne
  have hz1 : 1 ≤ z := by omega
  have hb : b ≠ 0 := sUnitExpDiff_ne_zero hS hy (by omega) hysupp hzsupp
  obtain ⟨p, hp_mem, hp_gt⟩ := exists_prime_factorization_gt hSne hS hx hz1 hxsupp hcase2
  have hp_prime : p.Prime := hS p hp_mem
  have : Fact p.Prime := ⟨hp_prime⟩
  have hlogP_pos : 0 < Real.log ((S.sup id : ℕ) : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (hp_prime.one_lt.trans_le (Finset.le_sup (f := id) hp_mem)))
  have hfac_pos : x.factorization p ≠ 0 := fun h0 ↦
    not_le_of_gt (by rwa [h0, Nat.cast_zero] at hp_gt)
      (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hz1)) (by positivity))
  have hp_dvd_x : p ∣ x := Nat.dvd_of_factorization_pos hfac_pos
  have hp_ndvd_y : ¬ p ∣ y := fun hpy ↦ hp_prime.not_dvd_one
    (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd hp_dvd_x hpy) (hxyz ▸ dvd_add hp_dvd_x hpy))
  have hΞ_eq : (∏ j : Fin s, (S.orderEmbOfFin rfl j : ℚ) ^ b j) - 1 = (x : ℚ) / (y : ℚ) := by
    rw [prod_rat_zpow_sUnitExpDiff hS hy hz1 hysupp hzsupp]
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hxyzQ : (x : ℚ) + (y : ℚ) = (z : ℚ) := by exact_mod_cast hxyz
    field_simp [hy0]; linarith
  have hΞ_ne : (∏ j : Fin s, (S.orderEmbOfFin rfl j : ℚ) ^ b j) - 1 ≠ 0 :=
    hΞ_eq ▸ div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  have hyu := Rat.yu_padicValRat_prod_zpow_sub_one_le hp_prime hs_pos_nat
    (fun j ↦ (S.orderEmbOfFin rfl j : ℚ))
    (fun j ↦ Nat.cast_ne_zero.mpr (hS _ (Finset.orderEmbOfFin_mem S rfl j)).ne_zero)
    b hb hΞ_ne
  have hval_div : padicValRat p ((x : ℚ) / (y : ℚ)) = (x.factorization p : ℤ) := by
    rw [padicValRat.div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega)),
      padicValRat.of_nat, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hp_ndvd_y,
      Nat.cast_zero, sub_zero, Nat.factorization_def x hp_prime]
  rw [hΞ_eq, hval_div, Int.cast_natCast] at hyu
  have hlogB_pos := log_yuMaxExponent_pos b
  have hord_le : (x.factorization p : ℝ) ≤
      yuPadicConst s 1 1 1 (S.sup id) * max (Real.log ((S.sup id : ℕ) : ℝ)) 1 ^ s *
        Real.log (yuMaxExponent b : ℝ) := by
    have h1 := hyu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (yuPadicConst_mono_prime (Finset.le_sup (f := id) hp_mem))
        hlogB_pos.le)
      (Finset.prod_nonneg fun j _ ↦ yuModifiedLogHeight_nonneg 1 1 p _))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (prod_yuModifiedLogHeight_prime_le hS hp_mem)
      (mul_nonneg (yuPadicConst_nonneg _ _ _ _ _) hlogB_pos.le))
    linarith
  exact (div_le_iff₀ (by positivity)).mp (hp_gt.le.trans hord_le) |>.trans_eq (by ring)

private theorem le_four_sq_of_le_mul_log {t C₀ : ℝ} (ht : 0 < t) (hC₀ : 0 ≤ C₀)
    (h : t ≤ C₀ * Real.log (t / Real.log 2)) : t ≤ 4 * C₀ ^ 2 / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u : ℝ := t / Real.log 2
  have hu : 0 < u := div_pos ht hlog2
  have hlog_u : Real.log u ≤ 2 * Real.sqrt u := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu)
    rw [Real.log_sqrt hu.le] at h1; linarith
  have hsqrt_t : Real.sqrt t ≤ 2 * C₀ / Real.sqrt (Real.log 2) := by
    have hstep : t ≤ 2 * C₀ * (Real.sqrt t / Real.sqrt (Real.log 2)) := by
      calc t ≤ C₀ * Real.log u := h
        _ ≤ C₀ * (2 * Real.sqrt u) := mul_le_mul_of_nonneg_left hlog_u hC₀
        _ = 2 * C₀ * (Real.sqrt t / Real.sqrt (Real.log 2)) := by rw [Real.sqrt_div ht.le]; ring
    have hmul : Real.sqrt t * Real.sqrt t ≤ Real.sqrt t * (2 * C₀ / Real.sqrt (Real.log 2)) := by
      rw [Real.mul_self_sqrt ht.le]
      linarith [show 2 * C₀ * (Real.sqrt t / Real.sqrt (Real.log 2)) =
        Real.sqrt t * (2 * C₀ / Real.sqrt (Real.log 2)) by ring]
    exact le_of_mul_le_mul_left hmul (Real.sqrt_pos.mpr ht)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg t) hsqrt_t 2
  rw [Real.sq_sqrt ht.le, div_pow, Real.sq_sqrt hlog2.le] at hsq
  linarith [show (2 * C₀) ^ 2 / Real.log 2 = 4 * C₀ ^ 2 / Real.log 2 by ring]

/-- **Coates–Győry effective bound for coprime $S$-smooth integer triples**: for any finite set `S`
of rational primes and any positive integers $a, b, c \ge 1$ with $a + b = c$, $\gcd(a, b, c) = 1$,
and all prime divisors of $a b c$ in `S`,
\[
  \max(a, b, c) \le Z_{\max}(S).
\] -/
@[megatheorem_corollary]
theorem sUnit_max_le_sUnitPillaiBound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (habc : a + b = c) (hgcd : Nat.gcd (Nat.gcd a b) c = 1)
    (hsupp : ∀ p, p.Prime → p ∣ a * b * c → p ∈ S) :
    ((max a (max b c) : ℕ) : ℝ) ≤ sUnitPillaiBound S := by
  have hSne : S.Nonempty := by
    obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (by omega : c ≠ 1)
    exact ⟨p, hsupp p hp (hpc.trans (dvd_mul_left c (a * b)))⟩
  wlog hab : a ≤ b generalizing a b
  · rw [show max a (max b c) = max b (max a c) by omega]
    exact this hb ha (by omega) (by rwa [Nat.gcd_comm b a])
      (fun p hp hdvd ↦ hsupp p hp (by rwa [mul_comm a b])) (by omega)
  rw [show max a (max b c) = c by omega]
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  rw [← Real.exp_log hc_pos, sUnitPillaiBound_def]
  refine Real.exp_le_exp.mpr ?_
  by_cases hc4 : c < 4
  · have hc_le4 : (c : ℝ) ≤ 4 := by exact_mod_cast hc4.le
    have h4 : (4 : ℝ) ≤ max 4 (max (3 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ))
        (4 * sUnitLogConst S ^ 2 / Real.log 2)) := le_max_left 4 _
    exact (Real.log_le_sub_one_of_pos hc_pos).trans (by linarith)
  · push Not at hc4
    by_cases hlog3 : Real.log (c : ℝ) ≤ 3 * (S.card : ℝ) * Real.log ((S.sup id : ℕ) : ℝ)
    · exact hlog3.trans ((le_max_left _ _).trans (le_max_right 4 _))
    · push Not at hlog3
      have hasupp : ∀ p, p.Prime → p ∣ a → p ∈ S := fun p hp hd ↦
        hsupp p hp ((hd.trans (dvd_mul_right a b)).trans (dvd_mul_right (a * b) c))
      have hbsupp : ∀ p, p.Prime → p ∣ b → p ∈ S := fun p hp hd ↦
        hsupp p hp ((hd.trans (dvd_mul_left b a)).trans (dvd_mul_right (a * b) c))
      have hcsupp : ∀ p, p.Prime → p ∣ c → p ∈ S := fun p hp hd ↦
        hsupp p hp (hd.trans (dvd_mul_left c (a * b)))
      have hlogB_le : Real.log (yuMaxExponent (sUnitExpDiff S b c) : ℝ) ≤
          Real.log (Real.log (c : ℝ) / Real.log 2) :=
        Real.log_le_log (Nat.cast_pos.mpr
          (by linarith [three_le_yuMaxExponent (sUnitExpDiff S b c)]))
          (yuMaxExponent_sUnitExpDiff_le hSne hS hb (by omega) hlog3)
      have hC0_nn : 0 ≤ sUnitLogConst S := by linarith [four_le_sUnitLogConst S]
      have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
      have hself :
          Real.log (c : ℝ) ≤ sUnitLogConst S * Real.log (Real.log (c : ℝ) / Real.log 2) := by
        by_cases hcase1 : (a : ℝ) ≤ Real.sqrt (c : ℝ)
        · exact (sUnit_case_one_archimedean hSne hS ha hb hc4 habc hbsupp hcsupp hcase1).trans
            ((mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 4 _))
              (log_yuMaxExponent_pos _).le).trans (mul_le_mul_of_nonneg_left hlogB_le hC0_nn))
        · push Not at hcase1
          exact (sUnit_case_two_padic hSne hS ha hb habc hgcd hasupp hbsupp hcsupp hcase1).trans
            ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right 4 _))
              (log_yuMaxExponent_pos _).le).trans (mul_le_mul_of_nonneg_left hlogB_le hC0_nn))
      exact (le_four_sq_of_le_mul_log hlogc_pos hC0_nn hself).trans
        ((le_max_right _ _).trans (le_max_right 4 _))

/-- **Coates–Győry effective bound on reduced coprime `abc` triples**: every triple
`t = (u, v, w) ∈ TauCeti.ratSUnitAbcTripleSet S` satisfies
`max (max |u| |v|) w ≤ sUnitPillaiBound S`. -/
@[megatheorem_corollary]
theorem ratSUnitAbcTriple_max_le_sUnitPillaiBound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {t : ℤ × ℤ × ℤ} (ht : t ∈ TauCeti.ratSUnitAbcTripleSet S) :
    max (max |(t.1 : ℝ)| |(t.2.1 : ℝ)|) (t.2.2 : ℝ) ≤ sUnitPillaiBound S := by
  obtain ⟨huvw, hw_pos, huv, huS, hvS, hwS⟩ := ht
  have hu0 : t.1 ≠ 0 := Int.natAbs_ne_zero.mp (Nat.ne_zero_of_mem_factoredNumbers huS)
  have hv0 : t.2.1 ≠ 0 := Int.natAbs_ne_zero.mp (Nat.ne_zero_of_mem_factoredNumbers hvS)
  have hu_pos : 1 ≤ t.1.natAbs := Int.natAbs_pos.mpr hu0
  have hv_pos : 1 ≤ t.2.1.natAbs := Int.natAbs_pos.mpr hv0
  have hw_nat_pos : 1 ≤ t.2.2.natAbs := Int.natAbs_pos.mpr hw_pos.ne'
  have hgcd : Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1 := by
    rw [(Int.isCoprime_iff_nat_coprime.mp huv).gcd_eq_one, Nat.gcd_one_left]
  have hsupp_all : ∀ p, p.Prime → p ∣ t.1.natAbs * t.2.1.natAbs * t.2.2.natAbs → p ∈ S := by
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with huv_d | hw_d
    · rcases hp.dvd_mul.mp huv_d with hu_d | hv_d
      · exact (Nat.mem_factoredNumbers'.mp huS) p hp hu_d
      · exact (Nat.mem_factoredNumbers'.mp hvS) p hp hv_d
    · exact (Nat.mem_factoredNumbers'.mp hwS) p hp hw_d
  have hmax_cast : max (max |(t.1 : ℝ)| |(t.2.1 : ℝ)|) (t.2.2 : ℝ) =
      ((max t.1.natAbs (max t.2.1.natAbs t.2.2.natAbs) : ℕ) : ℝ) := by
    rw [Nat.cast_max, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs,
      Nat.cast_natAbs, Int.cast_abs, abs_of_pos (Int.cast_pos.mpr hw_pos), max_assoc]
  rw [hmax_cast]
  rcases lt_trichotomy t.1 0 with hu_neg | hu_zero | hu_posZ
  · exact (Nat.cast_le.mpr (by omega)).trans (sUnit_max_le_sUnitPillaiBound hS hu_pos hw_nat_pos
      hv_pos (by omega) (by rw [Nat.gcd_right_comm]; exact hgcd)
      (fun p hp hdvd ↦ hsupp_all p hp (by convert hdvd using 1; ring)))
  · exact absurd hu_zero hu0
  · rcases lt_trichotomy t.2.1 0 with hv_neg | hv_zero | hv_posZ
    · exact (Nat.cast_le.mpr (by omega)).trans (sUnit_max_le_sUnitPillaiBound hS hv_pos hw_nat_pos
        hu_pos (by omega)
        (by rw [Nat.gcd_comm t.1.natAbs t.2.1.natAbs, Nat.gcd_right_comm] at hgcd; exact hgcd)
        (fun p hp hdvd ↦ hsupp_all p hp (by convert hdvd using 1; ring)))
    · exact absurd hv_zero hv0
    · exact sUnit_max_le_sUnitPillaiBound hS hu_pos hv_pos hw_nat_pos (by omega) hgcd hsupp_all

/-- **Coates–Győry effective height bound for the rational $S$-unit equation $u + v = 1$**: for
every finite set `S` of rational primes and every `(u, v) ∈ TauCeti.ratSUnitSolutionSet S`,
\[
  \max\bigl(h(u),\, h(v)\bigr) \le \log Z_{\max}(S).
\] -/
@[megatheorem_corollary]
theorem sUnit_absLogHeight₁_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {u v : ℚˣ} (huv : (u, v) ∈ TauCeti.ratSUnitSolutionSet S) :
    max (absLogHeight₁ (u : ℚ)) (absLogHeight₁ (v : ℚ)) ≤ Real.log (sUnitPillaiBound S) := by
  have ht : ((u : ℚ).num, (v : ℚ).num, ((u : ℚ).den : ℤ)) ∈ TauCeti.ratSUnitAbcTripleSet S :=
    TauCeti.bijOn_num_num_den_of_add_eq_one.mapsTo huv
  have hmax_H :
      max (Height.mulHeight₁ (u : ℚ)) (Height.mulHeight₁ (v : ℚ)) ≤ sUnitPillaiBound S := by
    rw [TauCeti.max_mulHeight₁_of_mem_ratSUnitSolutionSet huv]
    exact ratSUnitAbcTriple_max_le_sUnitPillaiBound hS ht
  refine max_le ?_ ?_
  · rw [← Rat.cast_id (u : ℚ), absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (Height.mulHeight₁_pos _) ((le_max_left _ _).trans hmax_H)
  · rw [← Rat.cast_id (v : ℚ), absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (Height.mulHeight₁_pos _) ((le_max_right _ _).trans hmax_H)

end NumberField
