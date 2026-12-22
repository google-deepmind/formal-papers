module

public import PaperLib.Dynamics.Circle.ConvergentError

/-!
# Irrationality Measure Functions and Continued-Fraction Tail Equivalence

This module develops the piecewise-constant irrationality measure function
`Real.irrationalityMeasureFun` ($\psi_\alpha(x) = \min_{1 \le q \le \lfloor x \rfloor}
\|q\alpha\|_{\mathbb{Z}}$ for $x \ge 1$, and $0$ for $x < 1$) alongside continued-fraction tail
equivalence `Real.IsCFEquiv` ($\exists n, m \ge 1,\ \alpha_n = \beta_m$):

- **Irrationality measure function (`Real.irrationalityMeasureFun`)**: finite-minimum definition via
  `Finset.inf'`, step evaluation at `⌊x⌋₊`, nonnegativity, strict positivity for irrational `α` on
  `[1, ∞)`, antitonicity on `[1, ∞)`, invariance under integer shifts and negation, equality
  `ψ_α = ψ_β` when `α ± β ∈ ℤ`, and the universal Dirichlet upper bound `ψ_α(x) ≤ 1 / x` for all
  `α : ℝ` and `1 ≤ x`.
- **Convergent plateaus, reciprocal formulas, ratios, and Kan–Moshchevitin inequality**: plateau
  identifications `ψ_α(x) = ‖q_n(α) α‖_ℤ = D_n(α)` for `q_n(α) ≤ x < q_{n+1}(α)`, the last
  convergent denominator index `Dynamics.lastConvDenIdx`, exact complete-quotient reciprocal
  formulas `ψ_α(x) = 1 / (q_r α_{r+1} + q_{r-1}) = 1 / (q_{r+1} + q_r / α_{r+2})`, the consecutive
  convergent ratio `ψ_α(q_{n-1}) / ψ_α(q_n) = α_{n+1}` when `q_{n-1} < q_n` (and for all `n ≥ 2`,
  with a sharpness counterexample at `n = 1` for `φ - 1`), and the Kan–Moshchevitin inequality
  `ψ_β(q_{s-1}(β)) < ψ_α(q_{n-1}(α))` when `n, s ≥ 2` and `q_{n+1}(α) ≤ q_s(β)`.
- **Continued-fraction tail equivalence (`Real.IsCFEquiv`)**: equivalence-relation API, equivalence
  with unrestricted `∃ n m, cfIter α n = cfIter β m`, invariance under integer shifts, negation,
  and inversion on irrationals, eventual partial-quotient characterization on irrationals, fixed
  complete-quotient and partial-quotient characterizations of `Real.goldenRatio` and `√2`,
  membership in `ℚ(√5)` and `ℚ(√2)`, tail inequivalence `¬ IsCFEquiv Real.goldenRatio (√2)`, and
  integer-sum/difference separation `α ± β ≠ z` when `α ~ φ` and `β ~ √2`.

## Main declarations

- `Real.irrationalityMeasureFun`, `Real.irrationalityMeasureFun_le_one_div`,
  `Real.irrationalityMeasureFun_eq_of_add_or_sub_intCast`: irrationality measure function,
  symmetries, and universal Dirichlet upper bound.
- `Dynamics.lastConvDenIdx`, `Irrational.irrationalityMeasureFun_eq_distInt_convDen`,
  `Irrational.irrationalityMeasureFun_eq_cfApproxDist`,
  `Irrational.irrationalityMeasureFun_eq_one_div_lastConvDenIdx`,
  `Irrational.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx`: convergent plateau
  identification, last convergent denominator index, and exact complete-quotient reciprocal
  formulas.
- `Dynamics.cfApproxDist_pred_div_eq_cfIter`, `Irrational.irrationalityMeasureFun_convDen_pred_div`,
  `Irrational.irrationalityMeasureFun_convDen_pred_div_of_two_le`,
  `Real.irrationalityMeasureFun_convDen_div_goldenRatio_sub_one_ne`,
  `Irrational.irrationalityMeasureFun_convDen_lt_of_convDen_le`: consecutive convergent ratio,
  boundary sharpness at `n = 1`, and Kan–Moshchevitin inequality.
- `Real.IsCFEquiv`, `Real.equivalence_isCFEquiv`, `Irrational.isCFEquiv_neg`,
  `Irrational.isCFEquiv_inv`, `Irrational.isCFEquiv_iff_exists_cfPartQuot_eq`: continued-fraction
  tail equivalence, symmetries, and eventual partial-quotient criterion.
- `Real.isCFEquiv_goldenRatio_iff`, `Real.isCFEquiv_sqrt_two_iff`,
  `Real.IsCFEquiv.exists_rat_eq_add_mul_sqrt_five`,
  `Real.IsCFEquiv.exists_rat_eq_add_mul_sqrt_two`,
  `Real.not_isCFEquiv_goldenRatio_sqrt_two`,
  `Real.add_ne_intCast_and_sub_ne_intCast_of_isCFEquiv_goldenRatio_sqrt_two`: characterizations of
  `φ` and `√2` equivalence classes, quadratic-field membership, and linear disjointness.

## References

* Viktoria Rudykh, Nikita Shulga, *Difference of irrationality measure functions*,
  arXiv:2305.10264 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter

namespace Real

/-! ### 1. Irrationality measure function `irrationalityMeasureFun` -/

/-- The irrationality measure function `ψ_α(x)` of `α : ℝ` at threshold `x : ℝ`, equal to
`min_{1 ≤ q ≤ ⌊x⌋₊} ‖q α‖_ℤ` when `1 ≤ x` and `0` when `x < 1`. -/
noncomputable def irrationalityMeasureFun (α x : ℝ) : ℝ :=
  if hx : 1 ≤ x then
    (Finset.Icc 1 ⌊x⌋₊).inf' (Finset.nonempty_Icc.mpr (Nat.le_floor (mod_cast hx)))
      fun q ↦ distInt ((q : ℝ) * α)
  else 0

/-- Definitional formula for `Real.irrationalityMeasureFun`. -/
theorem irrationalityMeasureFun_def (α x : ℝ) :
    α.irrationalityMeasureFun x =
      if hx : 1 ≤ x then
        (Finset.Icc 1 ⌊x⌋₊).inf' (Finset.nonempty_Icc.mpr (Nat.le_floor (mod_cast hx)))
          fun q ↦ distInt ((q : ℝ) * α)
      else 0 := by rfl

private lemma irrationalityMeasureFun_eq_inf' (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x =
      (Finset.Icc 1 ⌊x⌋₊).inf' (Finset.nonempty_Icc.mpr (Nat.le_floor (mod_cast hx)))
        fun q ↦ distInt ((q : ℝ) * α) := by
  rw [irrationalityMeasureFun_def]; simp only [hx, ↓reduceDIte]

/-- Below threshold `1`, `α.irrationalityMeasureFun x = 0`. -/
@[simp, grind =] theorem irrationalityMeasureFun_of_lt_one (α : ℝ) {x : ℝ} (hx : x < 1) :
    α.irrationalityMeasureFun x = 0 := by
  rw [irrationalityMeasureFun_def]; simp only [hx.not_ge, ↓reduceDIte]

/-- At `x = 1`, `α.irrationalityMeasureFun 1 = distInt α`. -/
@[simp, grind =] theorem irrationalityMeasureFun_one (α : ℝ) :
    α.irrationalityMeasureFun 1 = distInt α := by
  rw [irrationalityMeasureFun_eq_inf' α le_rfl]; simp

/-- Step-function identity `ψ_α(x) = ψ_α(⌊x⌋₊)` for `1 ≤ x`. -/
theorem irrationalityMeasureFun_eq_natFloor (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x = α.irrationalityMeasureFun ⌊x⌋₊ := by
  have hcast1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := mod_cast Nat.le_floor (mod_cast hx)
  rw [irrationalityMeasureFun_eq_inf' α hx, irrationalityMeasureFun_eq_inf' α hcast1]
  congr 1; simp

/-- Explicit `Finset.inf'` evaluation of `α.irrationalityMeasureFun n` for natural `1 ≤ n`. -/
theorem irrationalityMeasureFun_natCast_eq_inf' (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    α.irrationalityMeasureFun n =
      (Finset.Icc 1 n).inf' (Finset.nonempty_Icc.mpr hn) fun q ↦ distInt ((q : ℝ) * α) := by
  rw [irrationalityMeasureFun_eq_inf' α (mod_cast hn)]; congr 1; simp

/-- Nonnegativity `0 ≤ α.irrationalityMeasureFun x` for all `α, x : ℝ`. -/
theorem irrationalityMeasureFun_nonneg (α x : ℝ) : 0 ≤ α.irrationalityMeasureFun x := by
  rw [irrationalityMeasureFun_def]
  split_ifs with hx
  · exact Finset.le_inf' _ _ fun _ _ ↦ distInt_nonneg _
  · exact le_rfl

/-- Universal upper bound `α.irrationalityMeasureFun x ≤ 1 / 2` for all `α, x : ℝ`. -/
theorem irrationalityMeasureFun_le_half (α x : ℝ) : α.irrationalityMeasureFun x ≤ 1 / 2 := by
  rw [irrationalityMeasureFun_def]
  split_ifs with hx
  · exact (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (mod_cast hx)⟩)).trans
      (distInt_le_half _)
  · norm_num

/-- For irrational `α` and `1 ≤ x`, `0 < α.irrationalityMeasureFun x`. -/
theorem _root_.Irrational.irrationalityMeasureFun_pos {α : ℝ} (hα : Irrational α) {x : ℝ}
    (hx : 1 ≤ x) : 0 < α.irrationalityMeasureFun x := by
  rw [irrationalityMeasureFun_eq_inf' α hx, Finset.lt_inf'_iff]
  intro q hq
  exact PaperLib.Irrational.distInt_pos
    (hα.natCast_mul (by have := (Finset.mem_Icc.mp hq).1; omega))

/-- Pointwise upper bound `ψ_α(x) ≤ ‖q α‖_ℤ` whenever `1 ≤ q` and `(q : ℝ) ≤ x`. -/
theorem irrationalityMeasureFun_le_distInt (α : ℝ) {q : ℕ} {x : ℝ} (hq : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) : α.irrationalityMeasureFun x ≤ distInt ((q : ℝ) * α) := by
  rw [irrationalityMeasureFun_eq_inf' α ((show (1 : ℝ) ≤ q from mod_cast hq).trans hqx)]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqx⟩)

/-- Greatest-lower-bound characterization of `c ≤ α.irrationalityMeasureFun x` for `1 ≤ x`. -/
theorem le_irrationalityMeasureFun_iff {α x c : ℝ} (hx : 1 ≤ x) :
    c ≤ α.irrationalityMeasureFun x ↔
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ x → c ≤ distInt ((q : ℝ) * α) := by
  rw [irrationalityMeasureFun_eq_inf' α hx, Finset.le_inf'_iff]
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨fun h q hq1 hqx ↦ h q (Finset.mem_Icc.mpr ⟨hq1, (Nat.le_floor_iff hx0).mpr hqx⟩),
    fun h q hq ↦ ?_⟩
  obtain ⟨hq1, hqx⟩ := Finset.mem_Icc.mp hq
  exact h q hq1 ((Nat.le_floor_iff hx0).mp hqx)

/-- Attainment of the minimum: for `1 ≤ x`, some `q ∈ Finset.Icc 1 ⌊x⌋₊` satisfies
`ψ_α(x) = ‖q α‖_ℤ`. -/
theorem exists_mem_Icc_irrationalityMeasureFun_eq (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∃ q ∈ Finset.Icc 1 ⌊x⌋₊, α.irrationalityMeasureFun x = distInt ((q : ℝ) * α) := by
  have hn1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (mod_cast hx)
  rw [irrationalityMeasureFun_eq_inf' α hx]
  obtain ⟨q, hq, heq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.mpr hn1) fun q ↦ distInt ((q : ℝ) * α)
  exact ⟨q, hq, heq⟩

/-- Antitonicity of `α.irrationalityMeasureFun` on `Set.Ici 1`. -/
theorem antitoneOn_irrationalityMeasureFun (α : ℝ) :
    AntitoneOn α.irrationalityMeasureFun (Set.Ici 1) :=
  fun _ hx _ _ hxy ↦ (le_irrationalityMeasureFun_iff hx).mpr fun _ hq1 hqx ↦
    irrationalityMeasureFun_le_distInt α hq1 (hqx.trans hxy)

/-- Antitonicity `ψ_α(y) ≤ ψ_α(x)` for `1 ≤ x ≤ y`. -/
theorem irrationalityMeasureFun_anti (α : ℝ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    α.irrationalityMeasureFun y ≤ α.irrationalityMeasureFun x :=
  antitoneOn_irrationalityMeasureFun α hx (hx.trans hxy) hxy

/-- Right integer-shift invariance `ψ_{α + z}(x) = ψ_α(x)`. -/
@[simp, grind =] theorem irrationalityMeasureFun_add_intCast (α : ℝ) (z : ℤ) (x : ℝ) :
    (α + z).irrationalityMeasureFun x = α.irrationalityMeasureFun x := by
  rw [irrationalityMeasureFun_def, irrationalityMeasureFun_def]
  split_ifs with hx
  · refine Finset.inf'_congr (Finset.nonempty_Icc.mpr (Nat.le_floor (mod_cast hx))) rfl fun q _ ↦ ?_
    rw [show (q : ℝ) * (α + z) = (q : ℝ) * α + ((q * z : ℤ) : ℝ) by push_cast; ring,
      distInt_add_intCast]
  · rfl

/-- Left integer-shift invariance `ψ_{z + α}(x) = ψ_α(x)`. -/
@[simp, grind =] theorem irrationalityMeasureFun_intCast_add (z : ℤ) (α x : ℝ) :
    ((z : ℝ) + α).irrationalityMeasureFun x = α.irrationalityMeasureFun x := by
  rw [add_comm, irrationalityMeasureFun_add_intCast]

/-- Integer-subtraction invariance `ψ_{α - z}(x) = ψ_α(x)`. -/
@[simp, grind =] theorem irrationalityMeasureFun_sub_intCast (α : ℝ) (z : ℤ) (x : ℝ) :
    (α - z).irrationalityMeasureFun x = α.irrationalityMeasureFun x := by
  simpa [sub_eq_add_neg] using irrationalityMeasureFun_add_intCast α (-z) x

/-- Evenness `ψ_{-α}(x) = ψ_α(x)` in the real parameter `α`. -/
@[simp, grind =] theorem irrationalityMeasureFun_neg (α x : ℝ) :
    (-α).irrationalityMeasureFun x = α.irrationalityMeasureFun x := by
  rw [irrationalityMeasureFun_def, irrationalityMeasureFun_def]
  split_ifs with hx
  · refine Finset.inf'_congr (Finset.nonempty_Icc.mpr (Nat.le_floor (mod_cast hx))) rfl fun q _ ↦ ?_
    rw [mul_neg, distInt_neg]
  · rfl

/-- If `α + β` or `α - β` is an integer, then `irrationalityMeasureFun α` and
`irrationalityMeasureFun β` coincide identically on `ℝ`. -/
theorem irrationalityMeasureFun_eq_of_add_or_sub_intCast {α β : ℝ}
    (h : ∃ z : ℤ, α + β = z ∨ α - β = z) :
    irrationalityMeasureFun α = irrationalityMeasureFun β := by
  ext x
  obtain ⟨z, hz | hz⟩ := h
  · rw [show α = -β + z by linarith, irrationalityMeasureFun_add_intCast,
      irrationalityMeasureFun_neg]
  · rw [show α = β + z by linarith, irrationalityMeasureFun_add_intCast]

/-- Strict universal Dirichlet bound `ψ_α(x) < 1 / x` for every `α : ℝ` (rational or irrational)
and every `1 ≤ x`. -/
theorem irrationalityMeasureFun_lt_one_div (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x < 1 / x := by
  obtain ⟨k, hk_pos, hkn, hk_approx⟩ :=
    exists_nat_abs_mul_sub_round_le α (Nat.le_floor (mod_cast hx))
  have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff (zero_le_one.trans hx)).mp hkn
  calc α.irrationalityMeasureFun x
      ≤ distInt ((k : ℝ) * α) := irrationalityMeasureFun_le_distInt α hk_pos hkx
    _ ≤ 1 / ((⌊x⌋₊ : ℝ) + 1) := by rwa [distInt_def]
    _ < 1 / x := one_div_lt_one_div_of_lt (zero_lt_one.trans_le hx) (Nat.lt_floor_add_one x)

/-- Universal Dirichlet bound `ψ_α(x) ≤ 1 / x` for every `α : ℝ` (rational or irrational) and
every `1 ≤ x`. -/
theorem irrationalityMeasureFun_le_one_div (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x ≤ 1 / x :=
  (irrationalityMeasureFun_lt_one_div α hx).le

end Real

/-! ### 2. Convergent plateaus, `lastConvDenIdx`, reciprocal formulas, and Kan–Moshchevitin -/

namespace Dynamics

open PaperLib.Dynamics

/-- Strict denominator increase `q_n(α) < q_{n+1}(α)` for irrational `α` and every `1 ≤ n`. -/
theorem convDen_lt_succ_of_one_le {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    convDen α n < convDen α (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [convDen_add_two]
  have h1 := one_le_convDen hα m
  have hmul : convDen α (m + 1) ≤ cfPartQuotNat α (m + 2) * convDen α (m + 1) := by
    simpa using Nat.mul_le_mul_right (convDen α (m + 1)) (one_le_cfPartQuotNat_succ hα (m + 1))
  omega

private lemma cfPartQuotNat_succ_cast_real {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ((cfPartQuotNat α (k + 1) : ℕ) : ℝ) = (cfPartQuot α (k + 1) : ℝ) := by
  rw [cfPartQuotNat_def, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by linarith [one_le_cfPartQuot_succ hα k])]

private lemma fract_cfIter_ne_zero {α : ℝ} (hα : Irrational α) (k : ℕ) :
    Int.fract (cfIter α k) ≠ 0 := fun h0 ↦ by
  obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0
  exact irrational_cfIter hα k ⟨m, by simpa using hm⟩

private lemma cfIter_succ_eq_cfPartQuotNat_add_one_div {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfIter α (k + 1) = (cfPartQuotNat α (k + 1) : ℝ) + 1 / cfIter α (k + 2) := by
  rw [cfPartQuotNat_succ_cast_real hα k, cfPartQuot_def, cfIter_succ α (k + 1), one_div, inv_inv,
    Int.floor_add_fract]

/-- Shifted exact reciprocal formula `D_k(α) = 1 / (q_{k+1}(α) + q_k(α) / α_{k+2})` for irrational
`α` and every `k : ℕ`. -/
theorem cfApproxDist_eq_one_div_convDen_succ_add {α : ℝ} (hα : Irrational α) (k : ℕ) :
    cfApproxDist α k = 1 / ((convDen α (k + 1) : ℝ) + (convDen α k : ℝ) / cfIter α (k + 2)) := by
  rw [cfApproxDist_eq_one_div hα k, cfIter_succ_eq_cfPartQuotNat_add_one_div hα k]
  congr 1; rw [convDen_succ_eq]; push_cast; ring
end Dynamics

namespace Real
/-- Convergent plateau law (`Real.distInt` form): for irrational `α` and `q_n(α) ≤ x < q_{n+1}(α)`,
`α.irrationalityMeasureFun x = Real.distInt (q_n(α) * α)`. -/
theorem _root_.Irrational.irrationalityMeasureFun_eq_distInt_convDen {α : ℝ} (hα : Irrational α)
    {n : ℕ} {x : ℝ} (hnx : (Dynamics.convDen α n : ℝ) ≤ x)
    (hxn : x < (Dynamics.convDen α (n + 1) : ℝ)) :
    α.irrationalityMeasureFun x = distInt ((Dynamics.convDen α n : ℝ) * α) := by
  have hqn1 : 1 ≤ Dynamics.convDen α n := Dynamics.one_le_convDen hα n
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ Dynamics.convDen α n from mod_cast hqn1).trans hnx
  refine le_antisymm (irrationalityMeasureFun_le_distInt α hqn1 hnx)
    ((le_irrationalityMeasureFun_iff hx1).mpr fun q hq1 hqx ↦ ?_)
  exact PaperLib.Dynamics.distInt_convDen_le_of_lt hα n hq1 (by exact_mod_cast hqx.trans_lt hxn)

/-- Convergent plateau law (`PaperLib.Dynamics.cfApproxDist` form): for irrational `α` and
`q_n(α) ≤ x < q_{n+1}(α)`, `α.irrationalityMeasureFun x = PaperLib.Dynamics.cfApproxDist α n`. -/
theorem _root_.Irrational.irrationalityMeasureFun_eq_cfApproxDist {α : ℝ} (hα : Irrational α)
    {n : ℕ} {x : ℝ} (hnx : (Dynamics.convDen α n : ℝ) ≤ x)
    (hxn : x < (Dynamics.convDen α (n + 1) : ℝ)) :
    α.irrationalityMeasureFun x = PaperLib.Dynamics.cfApproxDist α n := by
  have hlt : Dynamics.convDen α n < Dynamics.convDen α (n + 1) := mod_cast hnx.trans_lt hxn
  have hqn1 : 1 ≤ Dynamics.convDen α n := Dynamics.one_le_convDen hα n
  rw [hα.irrationalityMeasureFun_eq_distInt_convDen hnx hxn,
    PaperLib.Dynamics.distInt_convDen_eq_cfApproxDist hα (by omega)]
end Real

namespace Dynamics

open PaperLib.Dynamics
/-- For irrational `α` and `1 ≤ x`, `lastConvDenIdx α x` is the largest index `r : ℕ` satisfying
`(convDen α r : ℝ) ≤ x` (`0` when `α` is rational or `x < 1`). -/
noncomputable def lastConvDenIdx (α x : ℝ) : ℕ :=
  sSup {r : ℕ | Irrational α ∧ 1 ≤ x ∧ (convDen α r : ℝ) ≤ x}

/-- Definitional formula for `Dynamics.lastConvDenIdx`. -/
theorem lastConvDenIdx_def (α x : ℝ) :
    lastConvDenIdx α x = sSup {r : ℕ | Irrational α ∧ 1 ≤ x ∧ (convDen α r : ℝ) ≤ x} := by rfl

/-- Below threshold `1`, `lastConvDenIdx α x = 0`. -/
@[simp, grind =] theorem lastConvDenIdx_of_lt_one {α x : ℝ} (hx : x < 1) :
    lastConvDenIdx α x = 0 := by simp [lastConvDenIdx_def, hx.not_ge]

/-- For non-irrational `α`, `lastConvDenIdx α x = 0`. -/
@[simp, grind =] theorem lastConvDenIdx_of_not_irrational {α : ℝ} (hα : ¬ Irrational α) (x : ℝ) :
    lastConvDenIdx α x = 0 := by simp [lastConvDenIdx_def, hα]

private lemma bddAbove_convDen_le_set (α x : ℝ) :
    BddAbove {r : ℕ | Irrational α ∧ 1 ≤ x ∧ (convDen α r : ℝ) ≤ x} := by
  refine ⟨2 * (⌊x⌋₊ + 1), fun r ⟨hα, _, hrx⟩ ↦ ?_⟩
  by_contra! hgt
  have hpow : ⌊x⌋₊ + 1 ≤ 2 ^ (⌊x⌋₊ + 1) := (Nat.lt_two_pow_self).le
  have hmon : Monotone (convDen α) := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hconv : 2 ^ (⌊x⌋₊ + 1) ≤ convDen α r := by
    calc 2 ^ (⌊x⌋₊ + 1) = 2 ^ (⌊x⌋₊ + 1) * convDen α 0 := by rw [convDen_zero, mul_one]
      _ ≤ convDen α (0 + 2 * (⌊x⌋₊ + 1)) := two_pow_mul_convDen_le hα 0 (⌊x⌋₊ + 1)
      _ ≤ convDen α r := hmon (by omega)
  have hle : (⌊x⌋₊ + 1 : ℝ) ≤ (convDen α r : ℝ) := mod_cast hpow.trans hconv
  linarith [Nat.lt_floor_add_one x]

private lemma nonempty_convDen_le_set {α : ℝ} (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) :
    {r : ℕ | Irrational α ∧ 1 ≤ x ∧ (convDen α r : ℝ) ≤ x}.Nonempty :=
  ⟨0, hα, hx, by simpa using hx⟩

/-- Lower plateau bound `(convDen α (lastConvDenIdx α x) : ℝ) ≤ x` for irrational `α` and
`1 ≤ x`. -/
theorem convDen_lastConvDenIdx_le {α : ℝ} (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) :
    (convDen α (lastConvDenIdx α x) : ℝ) ≤ x := by
  rw [lastConvDenIdx_def]
  exact (Nat.sSup_mem (nonempty_convDen_le_set hα hx) (bddAbove_convDen_le_set α x)).2.2

/-- Maximality of `lastConvDenIdx α x`: for irrational `α`, if `(convDen α n : ℝ) ≤ x`, then
`n ≤ lastConvDenIdx α x`. -/
theorem le_lastConvDenIdx_of_convDen_le {α : ℝ} (hα : Irrational α) {n : ℕ} {x : ℝ}
    (hnx : (convDen α n : ℝ) ≤ x) : n ≤ lastConvDenIdx α x := by
  have hx : 1 ≤ x := (show (1 : ℝ) ≤ convDen α n from mod_cast one_le_convDen hα n).trans hnx
  rw [lastConvDenIdx_def]
  exact le_csSup (bddAbove_convDen_le_set α x) ⟨hα, hx, hnx⟩

/-- Upper plateau bound `x < (convDen α (lastConvDenIdx α x + 1) : ℝ)` for irrational `α` and
every `x : ℝ`. -/
theorem lt_convDen_lastConvDenIdx_succ {α : ℝ} (hα : Irrational α) (x : ℝ) :
    x < (convDen α (lastConvDenIdx α x + 1) : ℝ) := by
  by_contra! hle
  exact (Nat.lt_succ_self (lastConvDenIdx α x)).not_ge (le_lastConvDenIdx_of_convDen_le hα hle)

/-- For irrational `α` and `1 ≤ x`, `2 ≤ convDen α (lastConvDenIdx α x + 1)`. -/
theorem two_le_convDen_lastConvDenIdx_succ {α : ℝ} (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) :
    2 ≤ convDen α (lastConvDenIdx α x + 1) := by
  have hlt : convDen α (lastConvDenIdx α x) < convDen α (lastConvDenIdx α x + 1) :=
    mod_cast (convDen_lastConvDenIdx_le hα hx).trans_lt (lt_convDen_lastConvDenIdx_succ hα x)
  have h1 := one_le_convDen hα (lastConvDenIdx α x)
  omega

/-- Uniqueness characterization of `lastConvDenIdx α x` for irrational `α` and `1 ≤ x`. -/
theorem lastConvDenIdx_eq_iff {α : ℝ} (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) {n : ℕ} :
    lastConvDenIdx α x = n ↔ (convDen α n : ℝ) ≤ x ∧ x < (convDen α (n + 1) : ℝ) := by
  refine ⟨fun h ↦ h ▸ ⟨convDen_lastConvDenIdx_le hα hx, lt_convDen_lastConvDenIdx_succ hα x⟩,
    fun ⟨hnx, hxn⟩ ↦ le_antisymm ?_ (le_lastConvDenIdx_of_convDen_le hα hnx)⟩
  by_contra! hlt
  have hmon : Monotone (convDen α) := monotone_nat_of_le_succ (convDen_le_succ hα)
  have hle : (convDen α (n + 1) : ℝ) ≤ (convDen α (lastConvDenIdx α x) : ℝ) := mod_cast hmon hlt
  exact hxn.not_ge (hle.trans (convDen_lastConvDenIdx_le hα hx))

/-- If `(convDen α n : ℝ) ≤ x < (convDen α (n + 1) : ℝ)` for irrational `α`, then
`lastConvDenIdx α x = n`. -/
theorem lastConvDenIdx_eq_of_mem_Ico {α : ℝ} (hα : Irrational α) {n : ℕ} {x : ℝ}
    (hnx : (convDen α n : ℝ) ≤ x) (hxn : x < (convDen α (n + 1) : ℝ)) :
    lastConvDenIdx α x = n := by
  have hx : 1 ≤ x := (show (1 : ℝ) ≤ convDen α n from mod_cast one_le_convDen hα n).trans hnx
  exact (lastConvDenIdx_eq_iff hα hx).mpr ⟨hnx, hxn⟩

/-- Exact product relation `D_{n-1}(α) = α_{n+1} * D_n(α)` (`D_{-1}(α) = 1`) for irrational `α` and
every `n : ℕ`. -/
theorem cfApproxDistPred_eq_cfIter_mul {α : ℝ} (hα : Irrational α) (n : ℕ) :
    cfApproxDistPred α n = cfIter α (n + 1) * cfApproxDist α n := by
  induction n with
  | zero =>
    have hfr0 : Int.fract α ≠ 0 := by simpa using fract_cfIter_ne_zero hα 0
    rw [cfApproxDistPred_zero, cfIter_succ, cfIter_zero, cfApproxDist_zero, inv_mul_cancel₀ hfr0]
  | succ n ih =>
    have hrec := cfApproxDist_succ_add_mul_eq hα n
    have hstep : cfApproxDist α (n + 1) = Int.fract (cfIter α (n + 1)) * cfApproxDist α n := by
      rw [ih, cfPartQuotNat_succ_cast_real hα n, cfPartQuot_def] at hrec
      rw [Int.fract]; linarith
    rw [cfApproxDistPred_succ, hstep, cfIter_succ α (n + 1), ← mul_assoc,
      inv_mul_cancel₀ (fract_cfIter_ne_zero hα (n + 1)), one_mul]

/-- Consecutive linear-form error ratio `D_{n-1}(α) / D_n(α) = α_{n+1}` for irrational `α` and
`1 ≤ n`. -/
theorem cfApproxDist_pred_div_eq_cfIter {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n) :
    cfApproxDist α (n - 1) / cfApproxDist α n = cfIter α (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmul := cfApproxDistPred_eq_cfIter_mul hα (m + 1)
  rw [cfApproxDistPred_succ] at hmul
  rw [Nat.add_sub_cancel, hmul, mul_div_cancel_right₀ _ (cfApproxDist_pos hα (m + 1)).ne']

end Dynamics

namespace Real

/-- First exact complete-quotient reciprocal formula for `α.irrationalityMeasureFun x`: for
irrational `α` and `1 ≤ x`, setting `r = Dynamics.lastConvDenIdx α x`,
`ψ_α(x) = 1 / (q_r(α) * α_{r+1} + q_{r-1}(α))`. -/
theorem _root_.Irrational.irrationalityMeasureFun_eq_one_div_lastConvDenIdx {α : ℝ}
    (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x =
      1 / ((Dynamics.convDen α (Dynamics.lastConvDenIdx α x) : ℝ) *
        Dynamics.cfIter α (Dynamics.lastConvDenIdx α x + 1) +
        (Dynamics.convDenPred α (Dynamics.lastConvDenIdx α x) : ℝ)) := by
  rw [hα.irrationalityMeasureFun_eq_cfApproxDist (Dynamics.convDen_lastConvDenIdx_le hα hx)
      (Dynamics.lt_convDen_lastConvDenIdx_succ hα x),
    PaperLib.Dynamics.cfApproxDist_eq_one_div hα, mul_comm]

/-- Second exact complete-quotient reciprocal formula for `α.irrationalityMeasureFun x`: for
irrational `α` and `1 ≤ x`, setting `r = Dynamics.lastConvDenIdx α x`,
`ψ_α(x) = 1 / (q_{r+1}(α) + q_r(α) / α_{r+2})`. -/
theorem _root_.Irrational.irrationalityMeasureFun_eq_one_div_succ_lastConvDenIdx {α : ℝ}
    (hα : Irrational α) {x : ℝ} (hx : 1 ≤ x) :
    α.irrationalityMeasureFun x =
      1 / ((Dynamics.convDen α (Dynamics.lastConvDenIdx α x + 1) : ℝ) +
        (Dynamics.convDen α (Dynamics.lastConvDenIdx α x) : ℝ) /
          Dynamics.cfIter α (Dynamics.lastConvDenIdx α x + 2)) := by
  rw [hα.irrationalityMeasureFun_eq_cfApproxDist (Dynamics.convDen_lastConvDenIdx_le hα hx)
      (Dynamics.lt_convDen_lastConvDenIdx_succ hα x),
    Dynamics.cfApproxDist_eq_one_div_convDen_succ_add hα]

/-- Consecutive convergent ratio `ψ_α(q_{n-1}(α)) / ψ_α(q_n(α)) = α_{n+1}` for irrational `α`
whenever `q_{n-1}(α) < q_n(α)`. -/
theorem _root_.Irrational.irrationalityMeasureFun_convDen_pred_div {α : ℝ} (hα : Irrational α)
    {n : ℕ} (hq : Dynamics.convDen α (n - 1) < Dynamics.convDen α n) :
    α.irrationalityMeasureFun (Dynamics.convDen α (n - 1)) /
        α.irrationalityMeasureFun (Dynamics.convDen α n) =
      Dynamics.cfIter α (n + 1) := by
  have hn1 : 1 ≤ n := by by_contra! h0; interval_cases n; exact lt_irrefl _ hq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  rw [Nat.add_sub_cancel] at hq ⊢
  have hqm : (Dynamics.convDen α m : ℝ) < (Dynamics.convDen α (m + 1) : ℝ) := mod_cast hq
  have hqm1 : (Dynamics.convDen α (m + 1) : ℝ) < (Dynamics.convDen α (m + 2) : ℝ) :=
    mod_cast Dynamics.convDen_lt_succ_of_one_le hα (Nat.le_add_left 1 m)
  rw [hα.irrationalityMeasureFun_eq_cfApproxDist le_rfl hqm,
    hα.irrationalityMeasureFun_eq_cfApproxDist le_rfl hqm1]
  simpa using Dynamics.cfApproxDist_pred_div_eq_cfIter hα (Nat.le_add_left 1 m)

/-- Unconditional consecutive convergent ratio `ψ_α(q_{n-1}(α)) / ψ_α(q_n(α)) = α_{n+1}` for
irrational `α` and every `2 ≤ n`. -/
theorem _root_.Irrational.irrationalityMeasureFun_convDen_pred_div_of_two_le {α : ℝ}
    (hα : Irrational α) {n : ℕ} (hn : 2 ≤ n) :
    α.irrationalityMeasureFun (Dynamics.convDen α (n - 1)) /
        α.irrationalityMeasureFun (Dynamics.convDen α n) =
      Dynamics.cfIter α (n + 1) := by
  refine hα.irrationalityMeasureFun_convDen_pred_div ?_
  have hlt := Dynamics.convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
  rwa [show n - 1 + 1 = n by omega] at hlt

/-- **Kan–Moshchevitin inequality**: for irrational `α, β : ℝ`, `2 ≤ n`, `2 ≤ s`, and
`q_{n+1}(α) ≤ q_s(β)`, one has `ψ_β(q_{s-1}(β)) < ψ_α(q_{n-1}(α))`. -/
theorem _root_.Irrational.irrationalityMeasureFun_convDen_lt_of_convDen_le {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s)
    (hconv : Dynamics.convDen α (n + 1) ≤ Dynamics.convDen β s) :
    β.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) <
      α.irrationalityMeasureFun (Dynamics.convDen α (n - 1)) := by
  have hqs_lt : (Dynamics.convDen β (s - 1) : ℝ) < (Dynamics.convDen β s : ℝ) := by
    have h := Dynamics.convDen_lt_succ_of_one_le hβ (by omega : 1 ≤ s - 1)
    rw [show s - 1 + 1 = s by omega] at h; exact_mod_cast h
  have hqn_lt : (Dynamics.convDen α (n - 1) : ℝ) < (Dynamics.convDen α n : ℝ) := by
    have h := Dynamics.convDen_lt_succ_of_one_le hα (by omega : 1 ≤ n - 1)
    rw [show n - 1 + 1 = n by omega] at h; exact_mod_cast h
  have hβ_eq : β.irrationalityMeasureFun (Dynamics.convDen β (s - 1)) =
      distInt ((Dynamics.convDen β (s - 1) : ℝ) * β) :=
    hβ.irrationalityMeasureFun_eq_distInt_convDen (n := s - 1) le_rfl
      (by rwa [show s - 1 + 1 = s by omega])
  have hα_eq : α.irrationalityMeasureFun (Dynamics.convDen α (n - 1)) =
      PaperLib.Dynamics.cfApproxDist α (n - 1) :=
    hα.irrationalityMeasureFun_eq_cfApproxDist (n := n - 1) le_rfl
      (by rwa [show n - 1 + 1 = n by omega])
  have hsum_le : Dynamics.convDen α n + Dynamics.convDen α (n - 1) ≤ Dynamics.convDen β s := by
    refine le_trans ?_ hconv
    have hrec := Dynamics.convDen_succ_eq α n
    have hpred : Dynamics.convDenPred α n = Dynamics.convDen α (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n); simp
    have hmul : Dynamics.convDen α n ≤ Dynamics.cfPartQuotNat α (n + 1) * Dynamics.convDen α n := by
      simpa using Nat.mul_le_mul_right (Dynamics.convDen α n)
        (Dynamics.one_le_cfPartQuotNat_succ hα n)
    omega
  have hpos : (0 : ℝ) < (Dynamics.convDen α n : ℝ) + (Dynamics.convDen α (n - 1) : ℝ) := by
    have := Dynamics.one_le_convDen hα n; have := Dynamics.one_le_convDen hα (n - 1); positivity
  rw [hβ_eq, hα_eq]
  calc distInt ((Dynamics.convDen β (s - 1) : ℝ) * β)
      < 1 / (Dynamics.convDen β s : ℝ) := by
        simpa [show s - 1 + 1 = s by omega] using
          PaperLib.Dynamics.distInt_convDen_lt_one_div hβ (s - 1)
    _ ≤ 1 / ((Dynamics.convDen α n : ℝ) + (Dynamics.convDen α (n - 1) : ℝ)) :=
        one_div_le_one_div_of_le hpos (mod_cast hsum_le)
    _ < PaperLib.Dynamics.cfApproxDist α (n - 1) := by
        simpa [show n - 1 + 1 = n by omega] using
          PaperLib.Dynamics.one_div_convDen_add_lt_cfApproxDist hα (n - 1)

end Real

/-! ### 3. Continued-fraction tail equivalence `Real.IsCFEquiv` -/

namespace Dynamics

open PaperLib.Dynamics

private lemma cfIter_add (α : ℝ) (j k : ℕ) : cfIter α (j + k) = cfIter (cfIter α j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, cfIter_succ, ih, ← cfIter_succ]

private lemma cfPartQuot_add (α : ℝ) (j k : ℕ) :
    cfPartQuot α (j + k) = cfPartQuot (cfIter α j) k := by
  rw [cfPartQuot_def, cfPartQuot_def, cfIter_add]

/-- A complete quotient `cfIter α n` is irrational if and only if `α` is irrational. -/
theorem irrational_cfIter_iff {α : ℝ} {n : ℕ} : Irrational (cfIter α n) ↔ Irrational α := by
  refine ⟨fun h ↦ ?_, fun h ↦ irrational_cfIter h n⟩
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [cfIter_succ] at h
    refine ih fun ⟨q, hq⟩ ↦ ?_
    have hfr : Int.fract (cfIter α n) = ((q - ⌊(q : ℝ)⌋ : ℚ) : ℝ) := by
      rw [← hq, Int.fract]; push_cast; rfl
    exact (hfr ▸ h).ne_rat (q - ⌊(q : ℝ)⌋)⁻¹ (by push_cast; rfl)

/-- Uniqueness of infinite regular continued-fraction expansions: if two irrational numbers have
identical integer partial quotients at all indices `k : ℕ`, then they are equal. -/
theorem eq_of_forall_cfPartQuot_eq {α β : ℝ} (hα : Irrational α) (hβ : Irrational β)
    (h : ∀ k : ℕ, cfPartQuot α k = cfPartQuot β k) : α = β := by
  have hpq_nat : ∀ k : ℕ, cfPartQuotNat α k = cfPartQuotNat β k := fun k ↦ by
    rw [cfPartQuotNat_def, cfPartQuotNat_def, h k]
  have hden : ∀ k : ℕ, convDen α k = convDen β k := fun k ↦ by
    rw [convDen_def, convDen_def]; exact GenContFract.cfDen_congr fun j _ ↦ hpq_nat (j + 1)
  have hnum : ∀ k : ℕ, convNum α k = convNum β k := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      rcases k with _ | _ | k
      · rw [convNum_zero, convNum_zero, h 0]
      · rw [convNum_one, convNum_one, h 0, h 1]
      · rw [convNum_add_two, convNum_add_two, h (k + 2), ih (k + 1) (by omega), ih k (by omega)]
  by_contra hne
  have hpos : 0 < |α - β| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set m : ℕ := ⌊2 / |α - β|⌋₊ + 1
  have hm_mul : 2 < (m : ℝ) * |α - β| :=
    (div_lt_iff₀ hpos).mp (by push_cast [m]; exact Nat.lt_floor_add_one (2 / |α - β|))
  have hqm : m ≤ convDen α (2 * m) := by
    calc m ≤ 2 ^ m := (Nat.lt_two_pow_self).le
      _ = 2 ^ m * convDen α 0 := by rw [convDen_zero, mul_one]
      _ ≤ convDen α (0 + 2 * m) := two_pow_mul_convDen_le hα 0 m
      _ = convDen α (2 * m) := by rw [zero_add]
  set k := 2 * m
  have hDα : cfApproxDist α k < 1 := (cfApproxDist_lt_one_div_convDen hα k).trans_le
    (div_le_one_of_le₀ (mod_cast one_le_convDen hα (k + 1)) (Nat.cast_nonneg _))
  have hDβ : cfApproxDist β k < 1 := (cfApproxDist_lt_one_div_convDen hβ k).trans_le
    (div_le_one_of_le₀ (mod_cast one_le_convDen hβ (k + 1)) (Nat.cast_nonneg _))
  have htri : (convDen α k : ℝ) * |α - β| ≤ cfApproxDist α k + cfApproxDist β k := by
    calc (convDen α k : ℝ) * |α - β|
        = |(convDen α k : ℝ) * (α - β)| :=
          (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (convDen α k))] :
            |(convDen α k : ℝ) * (α - β)| = _).symm
      _ = |((convDen α k : ℝ) * α - convNum α k) - ((convDen β k : ℝ) * β - convNum β k)| := by
          rw [hden k, hnum k]; ring_nf
      _ ≤ |(convDen α k : ℝ) * α - convNum α k| + |(convDen β k : ℝ) * β - convNum β k| :=
          abs_sub _ _
      _ = cfApproxDist α k + cfApproxDist β k := by rw [cfApproxDist_def, cfApproxDist_def]
  have hle : (m : ℝ) * |α - β| ≤ (convDen α k : ℝ) * |α - β| :=
    mul_le_mul_of_nonneg_right (mod_cast hqm) hpos.le
  linarith

end Dynamics

namespace Real

/-- Continued-fraction tail equivalence `α ~_CF β`: there exist indices `1 ≤ n` and `1 ≤ m` at
which the complete quotients `Dynamics.cfIter α n` and `Dynamics.cfIter β m` agree. -/
def IsCFEquiv (α β : ℝ) : Prop :=
  ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Dynamics.cfIter α n = Dynamics.cfIter β m

/-- Definitional equality for `Real.IsCFEquiv`. -/
theorem isCFEquiv_def (α β : ℝ) :
    IsCFEquiv α β = (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Dynamics.cfIter α n = Dynamics.cfIter β m) := by
  rfl

/-- Unfolding equivalence for `Real.IsCFEquiv`. -/
@[grind =] theorem isCFEquiv_iff {α β : ℝ} :
    IsCFEquiv α β ↔ ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ Dynamics.cfIter α n = Dynamics.cfIter β m := by
  rfl

/-- `IsCFEquiv α β` holds if and only if some complete quotients `Dynamics.cfIter α n` and
`Dynamics.cfIter β m` (allowing `n = 0` or `m = 0`) are equal. -/
theorem isCFEquiv_iff_exists_cfIter_eq {α β : ℝ} :
    IsCFEquiv α β ↔ ∃ n m : ℕ, Dynamics.cfIter α n = Dynamics.cfIter β m :=
  ⟨fun h ↦ let ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp h; ⟨n, m, heq⟩,
    fun ⟨n, m, h⟩ ↦ isCFEquiv_iff.mpr ⟨n + 1, m + 1, Nat.le_add_left 1 n, Nat.le_add_left 1 m,
      by rw [Dynamics.cfIter_succ, Dynamics.cfIter_succ, h]⟩⟩

/-- Reflexivity of `Real.IsCFEquiv`. -/
@[refl] theorem IsCFEquiv.refl (α : ℝ) : IsCFEquiv α α :=
  isCFEquiv_iff.mpr ⟨1, 1, le_rfl, le_rfl, rfl⟩

/-- Symmetry of `Real.IsCFEquiv`. -/
@[symm] theorem IsCFEquiv.symm {α β : ℝ} (h : IsCFEquiv α β) : IsCFEquiv β α := by
  obtain ⟨n, m, hn, hm, heq⟩ := isCFEquiv_iff.mp h; exact isCFEquiv_iff.mpr ⟨m, n, hm, hn, heq.symm⟩

/-- Transitivity of `Real.IsCFEquiv`. -/
@[trans] theorem IsCFEquiv.trans {α β γ : ℝ} (h₁ : IsCFEquiv α β) (h₂ : IsCFEquiv β γ) :
    IsCFEquiv α γ := by
  obtain ⟨n₁, m₁, hn₁, hm₁, heq₁⟩ := isCFEquiv_iff.mp h₁
  obtain ⟨n₂, m₂, hn₂, hm₂, heq₂⟩ := isCFEquiv_iff.mp h₂
  rcases le_total m₁ n₂ with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    refine isCFEquiv_iff.mpr ⟨n₁ + d, m₂, by omega, hm₂, ?_⟩
    rw [Dynamics.cfIter_add α n₁ d, heq₁, ← Dynamics.cfIter_add β m₁ d, heq₂]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    refine isCFEquiv_iff.mpr ⟨n₁, m₂ + d, hn₁, by omega, ?_⟩
    rw [heq₁, Dynamics.cfIter_add β n₂ d, heq₂, ← Dynamics.cfIter_add γ m₂ d]

/-- `Real.IsCFEquiv` is an equivalence relation on `ℝ`. -/
theorem equivalence_isCFEquiv : Equivalence IsCFEquiv :=
  ⟨IsCFEquiv.refl, IsCFEquiv.symm, IsCFEquiv.trans⟩

/-- Continued-fraction tail equivalence preserves irrationality. -/
theorem IsCFEquiv.irrational_iff {α β : ℝ} (h : IsCFEquiv α β) : Irrational α ↔ Irrational β := by
  obtain ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp h
  rw [← Dynamics.irrational_cfIter_iff (n := n), heq, Dynamics.irrational_cfIter_iff]

/-- Right integer translation preserves `IsCFEquiv`. -/
theorem isCFEquiv_add_intCast (α : ℝ) (z : ℤ) : IsCFEquiv (α + z) α :=
  isCFEquiv_iff.mpr ⟨1, 1, le_rfl, le_rfl, by simp [Int.fract_add_intCast]⟩

/-- Left integer translation preserves `IsCFEquiv`. -/
theorem isCFEquiv_intCast_add (z : ℤ) (α : ℝ) : IsCFEquiv (z + α) α := by
  rw [add_comm]; exact isCFEquiv_add_intCast α z

/-- Integer subtraction preserves `IsCFEquiv`. -/
theorem isCFEquiv_sub_intCast (α : ℝ) (z : ℤ) : IsCFEquiv (α - z) α := by
  simpa [sub_eq_add_neg] using isCFEquiv_add_intCast α (-z)

private lemma fract_neg_of_irrational {α : ℝ} (hα : Irrational α) :
    Int.fract (-α) = 1 - Int.fract α := by
  have hpos : 0 < Int.fract α := (Int.fract_nonneg α).lt_of_ne' fun h0 ↦ by
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.mp h0; exact hα ⟨m, by simpa using hm⟩
  have hlt1 : Int.fract α < 1 := Int.fract_lt_one α
  have heq : -α = (1 - Int.fract α) + ((-⌊α⌋ - 1 : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

private lemma isCFEquiv_neg_of_half_lt_fract {α : ℝ} (hα : Irrational α)
    (hf : 1 / 2 < Int.fract α) : IsCFEquiv (-α) α := by
  set f := Int.fract α
  have hf_lt1 : f < 1 := Int.fract_lt_one α
  have hf_pos : 0 < f := by linarith
  have hsub_pos : 0 < 1 - f := by linarith
  have hfloor_inv : ⌊f⁻¹⌋ = 1 := by
    rw [Int.floor_eq_iff]
    refine ⟨by push_cast; exact (one_le_inv₀ hf_pos).mpr hf_lt1.le, ?_⟩
    push_cast; rw [show (1 : ℝ) + 1 = 2 by norm_num, inv_lt_comm₀ hf_pos two_pos]
    simpa [one_div] using hf
  have hfract_inv : Int.fract f⁻¹ = (1 - f) / f := by
    rw [Int.fract, hfloor_inv, Int.cast_one]; field_simp
  have hiter2 : Dynamics.cfIter α 2 = (1 - f)⁻¹ - 1 := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_succ, Dynamics.cfIter_zero,
      show Int.fract α = f from rfl, hfract_inv, inv_div]
    field_simp; ring
  have hiter_neg1 : Dynamics.cfIter (-α) 1 = Dynamics.cfIter α 2 + (1 : ℤ) := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, fract_neg_of_irrational hα,
      show Int.fract α = f from rfl, hiter2, Int.cast_one]; ring
  refine isCFEquiv_iff.mpr ⟨2, 3, by omega, by omega, ?_⟩
  rw [Dynamics.cfIter_succ (-α) 1, hiter_neg1, Int.fract_add_intCast, ← Dynamics.cfIter_succ α 2]

/-- For every irrational `α : ℝ`, `-α` is continued-fraction tail equivalent to `α`. -/
theorem _root_.Irrational.isCFEquiv_neg {α : ℝ} (hα : Irrational α) : IsCFEquiv (-α) α := by
  have hne : Int.fract α ≠ 1 / 2 := fun h ↦ by
    have hrat : α = ((⌊α⌋ + 1 / 2 : ℚ) : ℝ) := by
      have := Int.floor_add_fract α; rw [h] at this; push_cast; linarith
    exact hα.ne_rat (⌊α⌋ + 1 / 2) hrat
  rcases hne.lt_or_gt with hlt | hgt
  · have hgt' : 1 / 2 < Int.fract (-α) := by rw [fract_neg_of_irrational hα]; linarith
    simpa using (isCFEquiv_neg_of_half_lt_fract hα.neg hgt').symm
  · exact isCFEquiv_neg_of_half_lt_fract hα hgt

private lemma isCFEquiv_inv_of_pos {α : ℝ} (hα : Irrational α) (hpos : 0 < α) :
    IsCFEquiv α⁻¹ α := by
  have hne1 : α ≠ 1 := mod_cast hα.ne_int 1
  rcases hne1.lt_or_gt with hlt1 | hgt1
  · exact isCFEquiv_iff_exists_cfIter_eq.mpr ⟨0, 1, by
      rw [Dynamics.cfIter_zero, Dynamics.cfIter_succ, Dynamics.cfIter_zero,
        Int.fract_eq_self.mpr ⟨hpos.le, hlt1⟩]⟩
  · exact (isCFEquiv_iff_exists_cfIter_eq.mpr ⟨0, 1, by
      rw [Dynamics.cfIter_zero, Dynamics.cfIter_succ, Dynamics.cfIter_zero,
        Int.fract_eq_self.mpr ⟨(inv_pos.mpr hpos).le, inv_lt_one_of_one_lt₀ hgt1⟩, inv_inv]⟩).symm

/-- For every irrational `α : ℝ`, `α⁻¹` is continued-fraction tail equivalent to `α`. -/
theorem _root_.Irrational.isCFEquiv_inv {α : ℝ} (hα : Irrational α) : IsCFEquiv α⁻¹ α := by
  rcases hα.ne_zero.lt_or_gt with hneg | hpos
  · have h1 : IsCFEquiv α⁻¹ (-α)⁻¹ := by
      rw [show α⁻¹ = -((-α)⁻¹) by rw [inv_neg, neg_neg]]; exact hα.neg.inv.isCFEquiv_neg
    exact (h1.trans (isCFEquiv_inv_of_pos hα.neg (neg_pos.mpr hneg))).trans hα.isCFEquiv_neg
  · exact isCFEquiv_inv_of_pos hα hpos

/-- Eventual partial-quotient characterization of `Real.IsCFEquiv` on irrationals: for irrational
`α`, `α.IsCFEquiv β` holds if and only if `β` is irrational and there exist `1 ≤ n` and `1 ≤ m`
such that `cfPartQuot α (n + k) = cfPartQuot β (m + k)` for all `k : ℕ`. -/
theorem _root_.Irrational.isCFEquiv_iff_exists_cfPartQuot_eq {α β : ℝ} (hα : Irrational α) :
    α.IsCFEquiv β ↔
      Irrational β ∧ ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
        ∀ k : ℕ, Dynamics.cfPartQuot α (n + k) = Dynamics.cfPartQuot β (m + k) := by
  refine ⟨fun h ↦ ⟨h.irrational_iff.mp hα, ?_⟩, fun ⟨hβ, n, m, hn, hm, hpq⟩ ↦ ?_⟩
  · obtain ⟨n, m, hn, hm, heq⟩ := isCFEquiv_iff.mp h
    exact ⟨n, m, hn, hm, fun k ↦ by rw [Dynamics.cfPartQuot_add, Dynamics.cfPartQuot_add, heq]⟩
  · refine isCFEquiv_iff.mpr ⟨n, m, hn, hm, Dynamics.eq_of_forall_cfPartQuot_eq
      (Dynamics.irrational_cfIter hα n) (Dynamics.irrational_cfIter hβ m) fun k ↦ ?_⟩
    rw [← Dynamics.cfPartQuot_add, ← Dynamics.cfPartQuot_add]; exact hpq k

end Real

/-! ### 4. Golden ratio, `√2`, quadratic field membership, and linear disjointness -/

namespace Dynamics

private lemma fract_goldenRatio : Int.fract Real.goldenRatio = Real.goldenRatio - 1 := by
  have hfloor : ⌊Real.goldenRatio⌋ = 1 := Int.floor_eq_iff.mpr
    ⟨by push_cast; exact Real.one_lt_goldenRatio.le,
      by push_cast; linarith [Real.goldenRatio_lt_two]⟩
  rw [Int.fract, hfloor, Int.cast_one]

/-- Every complete quotient of `Real.goldenRatio` equals `Real.goldenRatio`. -/
@[grind =] theorem cfIter_goldenRatio (n : ℕ) : cfIter Real.goldenRatio n = Real.goldenRatio := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cfIter_succ, ih, fract_goldenRatio]
    exact inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)

/-- Every integer partial quotient of `Real.goldenRatio` equals `1`. -/
@[grind =] theorem cfPartQuot_goldenRatio (n : ℕ) : cfPartQuot Real.goldenRatio n = 1 := by
  rw [cfPartQuot_def, cfIter_goldenRatio]
  exact Int.floor_eq_iff.mpr ⟨by push_cast; exact Real.one_lt_goldenRatio.le,
    by push_cast; linarith [Real.goldenRatio_lt_two]⟩

/-- Every natural partial quotient of `Real.goldenRatio` equals `1`. -/
@[grind =] theorem cfPartQuotNat_goldenRatio (n : ℕ) : cfPartQuotNat Real.goldenRatio n = 1 := by
  rw [cfPartQuotNat_def, cfPartQuot_goldenRatio]; rfl

private lemma one_lt_sqrt_two : (1 : ℝ) < √2 :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma sqrt_two_lt_two : √2 < (2 : ℝ) :=
  Real.sqrt_sq zero_le_two ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma fract_sqrt_two_add_one : Int.fract (√2 + 1) = √2 - 1 := by
  have hfloor : ⌊√2 + 1⌋ = 2 := Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [one_lt_sqrt_two], by push_cast; linarith [sqrt_two_lt_two]⟩
  rw [Int.fract, hfloor, Int.cast_ofNat]; ring

/-- Every complete quotient of `√2 + 1` equals `√2 + 1`. -/
@[grind =] theorem cfIter_sqrt_two_add_one (n : ℕ) : cfIter (√2 + 1) n = √2 + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cfIter_succ, ih, fract_sqrt_two_add_one]
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    exact inv_eq_of_mul_eq_one_right (by linear_combination hsq)

/-- Every integer partial quotient of `√2 + 1` equals `2`. -/
@[grind =] theorem cfPartQuot_sqrt_two_add_one (n : ℕ) : cfPartQuot (√2 + 1) n = 2 := by
  rw [cfPartQuot_def, cfIter_sqrt_two_add_one]
  exact Int.floor_eq_iff.mpr
    ⟨by push_cast; linarith [one_lt_sqrt_two], by push_cast; linarith [sqrt_two_lt_two]⟩

/-- Every natural partial quotient of `√2 + 1` equals `2`. -/
@[grind =] theorem cfPartQuotNat_sqrt_two_add_one (n : ℕ) : cfPartQuotNat (√2 + 1) n = 2 := by
  rw [cfPartQuotNat_def, cfPartQuot_sqrt_two_add_one]; rfl
end Dynamics

namespace Real

/-- Sharpness witness at `n = 1` for `Irrational.irrationalityMeasureFun_convDen_pred_div`: at
`α = Real.goldenRatio - 1`, `q_0(α) = q_1(α) = 1`, so `ψ_α(q_0(α)) / ψ_α(q_1(α)) = 1 ≠ α_2`. -/
theorem irrationalityMeasureFun_convDen_div_goldenRatio_sub_one_ne :
    (goldenRatio - 1).irrationalityMeasureFun (Dynamics.convDen (goldenRatio - 1) 0) /
        (goldenRatio - 1).irrationalityMeasureFun (Dynamics.convDen (goldenRatio - 1) 1) ≠
      Dynamics.cfIter (goldenRatio - 1) 2 := by
  have hirr : Irrational (goldenRatio - 1) := by simpa using goldenRatio_irrational.sub_intCast 1
  have hfr : Int.fract (goldenRatio - 1) = goldenRatio - 1 :=
    Int.fract_eq_self.mpr ⟨by linarith [one_lt_goldenRatio], by linarith [goldenRatio_lt_two]⟩
  have hinv : (goldenRatio - 1)⁻¹ = goldenRatio :=
    inv_eq_of_mul_eq_one_right (by linear_combination goldenRatio_sq)
  have hiter1 : Dynamics.cfIter (goldenRatio - 1) 1 = goldenRatio := by
    rw [Dynamics.cfIter_succ, Dynamics.cfIter_zero, hfr, hinv]
  have hiter2 : Dynamics.cfIter (goldenRatio - 1) 2 = goldenRatio := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Dynamics.cfIter_add, hiter1, Dynamics.cfIter_goldenRatio]
  have hq1 : Dynamics.convDen (goldenRatio - 1) 1 = 1 := by
    rw [Dynamics.convDen_one, Dynamics.cfPartQuotNat_def, Dynamics.cfPartQuot_def, hiter1,
      ← Dynamics.cfIter_zero goldenRatio, ← Dynamics.cfPartQuot_def,
      Dynamics.cfPartQuot_goldenRatio]
    rfl
  have hpos : 0 < (goldenRatio - 1).irrationalityMeasureFun 1 :=
    hirr.irrationalityMeasureFun_pos le_rfl
  rw [Dynamics.convDen_zero, hq1, Nat.cast_one, div_self hpos.ne', hiter2]
  exact one_lt_goldenRatio.ne

/-- `√2 + 1` is continued-fraction tail equivalent to `√2`. -/
theorem isCFEquiv_sqrt_two_add_one_sqrt_two : IsCFEquiv (√2 + 1) (√2) := by
  simpa using isCFEquiv_add_intCast (√2) 1

private lemma isCFEquiv_of_fixed_cfIter {α γ : ℝ} (hγ : Irrational γ)
    (hiter : ∀ n : ℕ, Dynamics.cfIter γ n = γ) {c : ℤ}
    (hpq : ∀ n : ℕ, Dynamics.cfPartQuot γ n = c) :
    IsCFEquiv α γ ↔ Irrational α ∧ ∀ᶠ k in atTop, Dynamics.cfPartQuot α k = c := by
  refine ⟨fun h ↦ ?_, fun ⟨hα, hev⟩ ↦ ?_⟩
  · obtain ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp h
    rw [hiter] at heq
    refine ⟨h.irrational_iff.mpr hγ, eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Dynamics.cfPartQuot_add, heq, hpq]
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact (hα.isCFEquiv_iff_exists_cfPartQuot_eq).mpr ⟨hγ, max N 1, 1, le_max_right N 1, le_rfl,
      fun k ↦ by rw [hN _ ((le_max_left N 1).trans (Nat.le_add_right _ k)), hpq]⟩

/-- Characterization of tail equivalence to `Real.goldenRatio` via eventual integer partial
quotients `cfPartQuot α k = 1`. -/
theorem isCFEquiv_goldenRatio_iff {α : ℝ} :
    IsCFEquiv α goldenRatio ↔ Irrational α ∧ ∀ᶠ k in atTop, Dynamics.cfPartQuot α k = 1 :=
  isCFEquiv_of_fixed_cfIter goldenRatio_irrational Dynamics.cfIter_goldenRatio
    Dynamics.cfPartQuot_goldenRatio

/-- Characterization of tail equivalence to `Real.goldenRatio` via eventual natural partial
quotients `cfPartQuotNat α k = 1`. -/
theorem isCFEquiv_goldenRatio_iff_cfPartQuotNat {α : ℝ} :
    IsCFEquiv α goldenRatio ↔ Irrational α ∧ ∀ᶠ k in atTop, Dynamics.cfPartQuotNat α k = 1 := by
  rw [isCFEquiv_goldenRatio_iff]
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun k ↦ ?_)
  rw [Dynamics.cfPartQuotNat_def]; omega

/-- Characterization of tail equivalence to `√2` via eventual integer partial quotients
`cfPartQuot α k = 2`. -/
theorem isCFEquiv_sqrt_two_iff {α : ℝ} :
    IsCFEquiv α (√2) ↔ Irrational α ∧ ∀ᶠ k in atTop, Dynamics.cfPartQuot α k = 2 := by
  have hirr2 : Irrational (√2 + 1) := by simpa using irrational_sqrt_two.add_intCast 1
  exact ⟨fun h ↦ (isCFEquiv_of_fixed_cfIter hirr2 Dynamics.cfIter_sqrt_two_add_one
      Dynamics.cfPartQuot_sqrt_two_add_one).mp (h.trans isCFEquiv_sqrt_two_add_one_sqrt_two.symm),
    fun h ↦ ((isCFEquiv_of_fixed_cfIter hirr2 Dynamics.cfIter_sqrt_two_add_one
      Dynamics.cfPartQuot_sqrt_two_add_one).mpr h).trans isCFEquiv_sqrt_two_add_one_sqrt_two⟩

/-- Characterization of tail equivalence to `√2` via eventual natural partial quotients
`cfPartQuotNat α k = 2`. -/
theorem isCFEquiv_sqrt_two_iff_cfPartQuotNat {α : ℝ} :
    IsCFEquiv α (√2) ↔ Irrational α ∧ ∀ᶠ k in atTop, Dynamics.cfPartQuotNat α k = 2 := by
  rw [isCFEquiv_sqrt_two_iff]
  refine and_congr_right fun _ ↦ eventually_congr (Eventually.of_forall fun k ↦ ?_)
  rw [Dynamics.cfPartQuotNat_def]; omega

private lemma rat_add_mul_eq_zero {γ : ℝ} (hγ : Irrational γ) {a b : ℚ}
    (h : (a : ℝ) + (b : ℝ) * γ = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h; exact ⟨h, rfl⟩
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
    exact hγ.ne_rat (-a / b) (by push_cast; field_simp; linarith)

private lemma exists_rat_inv_add_mul_sqrt {d : ℕ} (hd : Irrational √(d : ℝ)) (p q : ℚ) :
    ∃ p' q' : ℚ, ((p : ℝ) + (q : ℝ) * √(d : ℝ))⁻¹ = (p' : ℝ) + (q' : ℝ) * √(d : ℝ) := by
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩; exact ⟨0, 0, by simp⟩
  · set N : ℚ := p ^ 2 - (d : ℚ) * q ^ 2
    have hN : N ≠ 0 := fun h0 ↦ by
      by_cases hq : q = 0
      · subst hq; exact hpq ⟨sq_eq_zero_iff.mp (by simpa [N] using h0), rfl⟩
      · have hsq : ((p / q : ℚ) : ℝ) ^ 2 = (d : ℝ) := by
          have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
          have h0R : (N : ℝ) = 0 := mod_cast h0
          simp only [N, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast] at h0R
          push_cast; field_simp; linarith
        exact hd.ne_rat |p / q| (by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hsq])
    refine ⟨p / N, -q / N, ?_⟩
    have hNR : (N : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hN
    have hnum : ((p : ℝ) + (q : ℝ) * √(d : ℝ)) * ((p : ℝ) - (q : ℝ) * √(d : ℝ)) = (N : ℝ) := by
      have hsq : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      simp only [N, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast]
      linear_combination -(q : ℝ) ^ 2 * hsq
    have hprod : ((p : ℝ) + (q : ℝ) * √(d : ℝ)) *
        (((p / N : ℚ) : ℝ) + ((-q / N : ℚ) : ℝ) * √(d : ℝ)) = 1 := by
      rw [show (((p / N : ℚ) : ℝ) + ((-q / N : ℚ) : ℝ) * √(d : ℝ)) =
          ((p : ℝ) - (q : ℝ) * √(d : ℝ)) / (N : ℝ) by push_cast; ring,
        ← mul_div_assoc, hnum, div_self hNR]
    exact inv_eq_of_mul_eq_one_right hprod

private lemma exists_rat_of_cfIter_eq_add_mul_sqrt {d : ℕ} (hd : Irrational √(d : ℝ)) :
    ∀ (n : ℕ) {α : ℝ}, Irrational α →
      (∃ p q : ℚ, Dynamics.cfIter α n = (p : ℝ) + (q : ℝ) * √(d : ℝ)) →
      ∃ p q : ℚ, α = (p : ℝ) + (q : ℝ) * √(d : ℝ)
  | 0, _, _, ⟨p, q, h⟩ => ⟨p, q, h⟩
  | n + 1, α, hα, ⟨p, q, h⟩ => by
    have hirr' : Irrational (Int.fract α)⁻¹ := (hα.sub_intCast ⌊α⌋).inv
    rw [Dynamics.cfIter_succ_eq_cfIter_inv_fract] at h
    obtain ⟨p₁, q₁, h₁⟩ := exists_rat_of_cfIter_eq_add_mul_sqrt hd n hirr' ⟨p, q, h⟩
    obtain ⟨p₂, q₂, h₂⟩ := exists_rat_inv_add_mul_sqrt hd p₁ q₁
    have hfr_eq : Int.fract α = (p₂ : ℝ) + (q₂ : ℝ) * √(d : ℝ) := by
      rw [← inv_inv (Int.fract α), h₁, h₂]
    refine ⟨⌊α⌋ + p₂, q₂, ?_⟩
    have := Int.floor_add_fract α; push_cast; linarith

private lemma irrational_sqrt_five : Irrational √(5 : ℝ) := by
  simpa using Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)

private lemma irrational_sqrt_ten : Irrational √(10 : ℝ) := by
  rw [irrational_sqrt_ofNat_iff]
  rintro ⟨k, hk⟩
  rcases le_or_gt k 3 with hk3 | hk3
  · interval_cases k <;> omega
  · nlinarith

/-- Every `α : ℝ` continued-fraction tail equivalent to `Real.goldenRatio` belongs to `ℚ(√5)`,
i.e., `α = p + q * √5` for some `p, q : ℚ`. -/
theorem IsCFEquiv.exists_rat_eq_add_mul_sqrt_five {α : ℝ} (h : IsCFEquiv α goldenRatio) :
    ∃ p q : ℚ, α = p + q * √5 := by
  have hα : Irrational α := h.irrational_iff.mpr goldenRatio_irrational
  obtain ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp h
  rw [Dynamics.cfIter_goldenRatio] at heq
  exact exists_rat_of_cfIter_eq_add_mul_sqrt irrational_sqrt_five n hα
    ⟨1 / 2, 1 / 2, by rw [heq, goldenRatio]; push_cast; ring⟩

/-- Every `α : ℝ` continued-fraction tail equivalent to `√2` belongs to `ℚ(√2)`, i.e.,
`α = p + q * √2` for some `p, q : ℚ`. -/
theorem IsCFEquiv.exists_rat_eq_add_mul_sqrt_two {α : ℝ} (h : IsCFEquiv α (√2)) :
    ∃ p q : ℚ, α = p + q * √2 := by
  have h' : IsCFEquiv α (√2 + 1) := h.trans isCFEquiv_sqrt_two_add_one_sqrt_two.symm
  have hirr2 : Irrational (√2 + 1) := by simpa using irrational_sqrt_two.add_intCast 1
  have hα : Irrational α := h'.irrational_iff.mpr hirr2
  obtain ⟨n, m, _, _, heq⟩ := isCFEquiv_iff.mp h'
  rw [Dynamics.cfIter_sqrt_two_add_one] at heq
  exact exists_rat_of_cfIter_eq_add_mul_sqrt (by simpa using irrational_sqrt_two) n hα
    ⟨1, 1, by rw [heq]; push_cast; ring⟩

private lemma rat_lin_indep_one_sqrt_five_sqrt_two {r a b : ℚ}
    (h : (r : ℝ) + (a : ℝ) * √5 + (b : ℝ) * √2 = 0) : r = 0 ∧ a = 0 ∧ b = 0 := by
  have hsq : ((r ^ 2 + 5 * a ^ 2 - 2 * b ^ 2 : ℚ) : ℝ) + ((2 * r * a : ℚ) : ℝ) * √5 = 0 := by
    have h1 : (r : ℝ) + (a : ℝ) * √5 = -(b : ℝ) * √2 := by linarith
    have h2 := congrArg (· ^ 2) h1
    have hs5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast; linear_combination h2 - (a : ℝ) ^ 2 * hs5 + (b : ℝ) ^ 2 * hs2
  obtain ⟨hquad, hprod⟩ := rat_add_mul_eq_zero irrational_sqrt_five hsq
  have hra : r = 0 ∨ a = 0 := by
    rcases mul_eq_zero.mp hprod with h2r | ha
    · exact Or.inl ((mul_eq_zero.mp h2r).resolve_left (by norm_num))
    · exact Or.inr ha
  rcases hra with rfl | rfl
  · by_cases hb : b = 0
    · subst hb; exact ⟨rfl, sq_eq_zero_iff.mp (by linarith : a ^ 2 = 0), rfl⟩
    · exfalso
      have h10 : ((5 * a / b : ℚ) : ℝ) ^ 2 = 10 := by
        have hbR : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb
        have hqR : (5 : ℝ) * (a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2 = 0 := by
          simpa using congrArg (Rat.cast (K := ℝ)) hquad
        push_cast; field_simp; linarith
      exact irrational_sqrt_ten.ne_rat |5 * a / b|
        (by rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, h10])
  · simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨hr0, hb0⟩ := rat_add_mul_eq_zero irrational_sqrt_two h
    exact ⟨hr0, rfl, hb0⟩

/-- `Real.goldenRatio` and `√2` are not continued-fraction tail equivalent. -/
theorem not_isCFEquiv_goldenRatio_sqrt_two : ¬ IsCFEquiv goldenRatio (√2) := by
  rw [isCFEquiv_sqrt_two_iff]
  rintro ⟨_, hev⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have h12 := hN N le_rfl
  rw [Dynamics.cfPartQuot_goldenRatio] at h12; omega

/-- If `α` is continued-fraction tail equivalent to `Real.goldenRatio` and `β` is tail equivalent
to `√2`, then neither `α + β` nor `α - β` is an integer. -/
theorem add_ne_intCast_and_sub_ne_intCast_of_isCFEquiv_goldenRatio_sqrt_two {α β : ℝ}
    (hα : IsCFEquiv α goldenRatio) (hβ : IsCFEquiv β (√2)) (z : ℤ) :
    α + β ≠ z ∧ α - β ≠ z := by
  have hirrα : Irrational α := hα.irrational_iff.mpr goldenRatio_irrational
  obtain ⟨p₁, q₁, rfl⟩ := hα.exists_rat_eq_add_mul_sqrt_five
  obtain ⟨p₂, q₂, rfl⟩ := hβ.exists_rat_eq_add_mul_sqrt_two
  have hq₁ : q₁ ≠ 0 := fun h0 ↦ hirrα.ne_rat p₁ (by simp [h0])
  refine ⟨fun hadd ↦ hq₁ ?_, fun hsub ↦ hq₁ ?_⟩
  · have h0 : ((p₁ + p₂ - z : ℚ) : ℝ) + (q₁ : ℝ) * √5 + (q₂ : ℝ) * √2 = 0 := by
      push_cast; linarith
    exact (rat_lin_indep_one_sqrt_five_sqrt_two h0).2.1
  · have h0 : ((p₁ - p₂ - z : ℚ) : ℝ) + (q₁ : ℝ) * √5 + ((-q₂ : ℚ) : ℝ) * √2 = 0 := by
      push_cast; linarith
    exact (rat_lin_indep_one_sqrt_five_sqrt_two h0).2.1

end Real
