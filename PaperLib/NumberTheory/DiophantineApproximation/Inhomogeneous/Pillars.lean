module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.ConvergentMeasure
public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation

import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.KimLiao
import TauCeti.MeasureTheory.Measure.Hausdorff
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Singular Matrix and Uniform Irrational Rotation Hausdorff Dimension Pillars

This module records the Das–Fishman–Simmons–Urbański dimension pillar as a
`megatheorem` and proves the Kim–Liao dimension formula and its consequences.
The Kim–Liao proof is by Chunqing Liu and Chuyu Liu.

1. The Das–Fishman–Simmons–Urbański variational-principle dimension formula for singular and very
   singular $m \times n$ matrices ($mn > 1$), together with its projections and countable-union
   corollaries.
2. The Kim–Liao exact Hausdorff dimension formula for one-dimensional uniform inhomogeneous
   irrational rotation sets $\mathcal{U}_\tau[\alpha]$, together with its open-interval and
   boundary telescoping dimension bounds (Kim–Liao Theorem 3).
3. Unmarked base-case and hypothesis-sharpness witnesses proved under standard Lean axioms showing
   failure of the singular dimension formula at $(m, n) = (1, 1)$, failure of full dimension at the
   rational parameter $\alpha = 0$, and full dimension at the $\tau = 0$ endpoint.

## Main declarations

- `PaperLib.DiophantineApproximation.dfsu_dimH_singular_and_verySingular`:
  Das–Fishman–Simmons–Urbański (2024) exact Hausdorff dimension of
  $\mathbf{Sing}_{m,n}^{\bm{0}}(1)$ and $\mathbf{VSing}_{m,n}^{\bm{0}}$ for $mn > 1$.
- `PaperLib.DiophantineApproximation.dfsu_dimH_inhomSingularMat_one`,
  `PaperLib.DiophantineApproximation.dfsu_dimH_verySingularMat`,
  `PaperLib.DiophantineApproximation.dfsu_dimH_iUnion_inhomSingularMat`: `@[megatheorem_corollary]`
  projections and union corollaries.
- `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet`: Kim–Liao (2019) exact
  Hausdorff dimension formula for $\mathcal{U}_\tau[\alpha]$ in four open regimes of $\tau > 0$.
- `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet_eq_one`,
  `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet_eq_zero`,
  `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet_subcritical_ge`,
  `PaperLib.DiophantineApproximation.kim_liao_dimH_uniformInhomApproxSet_supercritical_le`:
  Regime projections and subcritical/supercritical telescoping bounds
  (including the boundary cases $\tau = 1 / w$ and $\tau = w$).
- `PaperLib.DiophantineApproximation.dimH_inhomSingularMat_one_one_ne_dfsu_formula`,
  `PaperLib.DiophantineApproximation.dimH_verySingularMat_one_one_ne_dfsu_formula`,
  `PaperLib.DiophantineApproximation.dimH_uniformInhomApproxSet_zero_ne_one`,
  `PaperLib.DiophantineApproximation.dimH_uniformInhomApproxSet_tau_zero`: unmarked base-case and
  hypothesis-sharpness witnesses proved under standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Measure Metric Set DiophantineApproximation
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise DiophantineApproximation

namespace PaperLib.DiophantineApproximation

/-! ### Das–Fishman–Simmons–Urbański Variational-Principle Dimension Pillar -/

/-- **Das–Fishman–Simmons–Urbański variational-principle dimension theorem**: for all positive
integers $m, n$ with $mn > 1$, the homogeneous $1$-singular matrix set
$\mathbf{Sing}_{m,n}^{\bm{0}}(1)$ and the very singular matrix set $\mathbf{VSing}_{m,n}^{\bm{0}}$
both have Hausdorff dimension $mn\bigl(1 - \frac{1}{m + n}\bigr)$.

Reference: T. Das, L. Fishman, D. Simmons, and M. Urbański, *A variational principle in the
parametric geometry of numbers*, Adv. Math. **437** (2024), Paper No. 109435, Theorems 3.1 and
3.4. -/
megatheorem dfsu_dimH_singular_and_verySingular {m n : ℕ} (hmn : 1 < m * n) :
    dimH (inhomSingularMat m n 0 1) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))) ∧
    dimH (verySingularMat m n) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ)))

/-- Hausdorff dimension of homogeneous $1$-singular matrices $\mathbf{Sing}_{m,n}^{\bm{0}}(1)$ for
$mn > 1$, projected from `PaperLib.DiophantineApproximation.dfsu_dimH_singular_and_verySingular`. -/
@[megatheorem_corollary]
theorem dfsu_dimH_inhomSingularMat_one {m n : ℕ} (hmn : 1 < m * n) :
    dimH (inhomSingularMat m n 0 1) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))) :=
  (dfsu_dimH_singular_and_verySingular hmn).1

/-- Hausdorff dimension of very singular matrices $\mathbf{VSing}_{m,n}^{\bm{0}}$ for $mn > 1$,
projected from `PaperLib.DiophantineApproximation.dfsu_dimH_singular_and_verySingular`. -/
@[megatheorem_corollary]
theorem dfsu_dimH_verySingularMat {m n : ℕ} (hmn : 1 < m * n) :
    dimH (verySingularMat m n) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))) :=
  (dfsu_dimH_singular_and_verySingular hmn).2

/-- Hausdorff dimension of the union $\bigcup_{\kappa > 1} \mathbf{Sing}_{m,n}^{\bm{0}}(\kappa)$
for $mn > 1$, combining `DiophantineApproximation.verySingularMat_eq_iUnion_inhomSingularMat` with
`PaperLib.DiophantineApproximation.dfsu_dimH_verySingularMat`. -/
@[megatheorem_corollary]
theorem dfsu_dimH_iUnion_inhomSingularMat {m n : ℕ} (hmn : 1 < m * n) :
    dimH (⋃ (κ : ℝ) (_ : 1 < κ), inhomSingularMat m n 0 κ) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))) := by
  rw [← verySingularMat_eq_iUnion_inhomSingularMat]
  exact dfsu_dimH_verySingularMat hmn


/-! ### Kim–Liao Uniform Irrational Rotation Hausdorff Dimension Theorem -/

/-- **Kim–Liao Hausdorff dimension theorem for uniform inhomogeneous irrational rotations**: for
every irrational $\alpha \in [0, 1)$ with $w(\alpha) > 1$ and every $\tau > 0$,
$\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha])$ equals $1$ for $\tau < 1 / w(\alpha)$, $0$ for
$\tau > w(\alpha)$, and the respective continued-fraction `liminf` formulas on the subcritical
interval $1 / w(\alpha) < \tau < 1$ and supercritical interval $1 < \tau < w(\alpha)$.

Reference: D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*, Int. Math. Res.
Not. IMRN **2019** (2019), no. 24, 7691–7732, Theorem 1. -/
theorem kim_liao_dimH_uniformInhomApproxSet {α τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw : 1 < TauCeti.simultaneousExponent ![α]) (hτ : 0 < τ) :
    (ENNReal.ofReal τ < (TauCeti.simultaneousExponent ![α])⁻¹ →
      dimH (uniformInhomApproxSet α τ) = 1) ∧
    ((TauCeti.simultaneousExponent ![α])⁻¹ < ENNReal.ofReal τ → τ < 1 →
      dimH (uniformInhomApproxSet α τ) =
        Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
          (Real.log ((kimLiaoSubseqSub α τ k : ℝ) ^ (1 + 1 / τ) *
              ∏ j ∈ Finset.range k,
                (kimLiaoSubseqSub α τ j : ℝ) ^ (1 / τ) *
                  Real.distInt ((kimLiaoSubseqSub α τ j : ℝ) * α)) /
            Real.log ((kimLiaoSubseqSub α τ k : ℝ) *
              (Real.distInt ((kimLiaoSubseqSub α τ k : ℝ) * α))⁻¹)))
          Filter.atTop) ∧
    (1 < τ → ENNReal.ofReal τ < TauCeti.simultaneousExponent ![α] →
      dimH (uniformInhomApproxSet α τ) =
        Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
          (-Real.log (∏ j ∈ Finset.range k,
              (kimLiaoSubseqSup α τ j : ℝ) *
                Real.distInt ((kimLiaoSubseqSup α τ j : ℝ) * α) ^ (1 / τ)) /
            Real.log ((kimLiaoSubseqSup α τ k : ℝ) *
              (Real.distInt ((kimLiaoSubseqSup α τ k : ℝ) * α))⁻¹)))
          Filter.atTop) ∧
    (TauCeti.simultaneousExponent ![α] < ENNReal.ofReal τ →
      dimH (uniformInhomApproxSet α τ) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hi : (TauCeti.simultaneousExponent ![α])⁻¹ < 1 := by
      simpa using ENNReal.inv_lt_inv.mpr hw
    have ht : τ < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using h.trans hi)
    rw [KimLiao.full_set hα hτ ht h]
    have hpos := hα_mem.1.lt_of_ne hα.ne_zero.symm
    have hmem : Ico (0 : ℝ) 1 ∈ 𝓝 α :=
      mem_of_superset (Ioo_mem_nhds hpos hα_mem.2) Ioo_subset_Ico_self
    simpa using Real.dimH_of_mem_nhds hmem
  · intro h ht
    exact KimLiao.sub_formula hα hτ ht (by simpa using ENNReal.inv_lt_inv.mpr h)
  · intro ht h
    exact KimLiao.sup_formula hα ht h
  · intro h
    rw [KimLiao.orbit_set hα hτ h]
    exact ((to_countable (Ici (1 : ℕ))).image _).dimH_zero

/-- Full Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha]) = 1$ in the regime
$0 < \tau < 1 / w(\alpha)$. -/
theorem kim_liao_dimH_uniformInhomApproxSet_eq_one {α τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw : 1 < TauCeti.simultaneousExponent ![α]) (hτ : 0 < τ)
    (hτw : ENNReal.ofReal τ < (TauCeti.simultaneousExponent ![α])⁻¹) :
    dimH (uniformInhomApproxSet α τ) = 1 :=
  (kim_liao_dimH_uniformInhomApproxSet hα_mem hα hw hτ).1 hτw

/-- Zero Hausdorff dimension $\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha]) = 0$ in the regime
$\tau > w(\alpha)$. -/
theorem kim_liao_dimH_uniformInhomApproxSet_eq_zero {α τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw : 1 < TauCeti.simultaneousExponent ![α]) (hτ : 0 < τ)
    (hτw : TauCeti.simultaneousExponent ![α] < ENNReal.ofReal τ) :
    dimH (uniformInhomApproxSet α τ) = 0 :=
  (kim_liao_dimH_uniformInhomApproxSet hα_mem hα hw hτ).2.2.2 hτw


/-! ### Continued-Fraction Telescoping Bounds for Kim–Liao Theorem 3 -/

private lemma distInt_natMul_pos_of_irrational {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 1 ≤ q) :
    0 < Real.distInt ((q : ℝ) * α) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h0
  exact hα.ne_rat (p / q) (by push_cast; field_simp [hqR.ne']; linarith)

private lemma distInt_eq_abs_sub_int_of_le_half {x : ℝ} {p : ℤ} (h : |x - p| ≤ 1 / 2) :
    Real.distInt x = |x - p| := by
  apply le_antisymm (Real.distInt_le_abs_sub_int x p)
  rw [Real.distInt_def]
  by_cases hkp : round x = p
  · rw [hkp]
  · have hdiff : (1 : ℝ) ≤ |((round x : ℝ) - p)| := by
      have hne : round x - p ≠ 0 := sub_ne_zero.mpr hkp
      have h1 : (1 : ℤ) ≤ |round x - p| := Int.one_le_abs hne
      exact_mod_cast h1
    have htri : |((round x : ℝ) - p)| ≤ |x - p| + |x - round x| := by
      calc |((round x : ℝ) - p)| = |(x - p) - (x - round x)| := by ring_nf
        _ ≤ |x - p| + |x - round x| := abs_sub _ _
    linarith

private lemma distInt_convergent_den_gt {α : ℝ} (hα : Irrational α) {m n' : ℕ}
    (hm : 2 ≤ (α.convergent (m + 1)).den) (hmn' : (α.convergent (m + 1)).den ≤ n') :
    1 / (2 * (n' : ℝ)) < Real.distInt (((α.convergent m).den : ℝ) * α) := by
  set q : ℕ := (α.convergent m).den
  set q' : ℕ := (α.convergent (m + 1)).den
  set p : ℤ := (α.convergent m).num
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (α.convergent m).pos
  have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (α.convergent (m + 1)).pos
  have hmul : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (α.convergent m : ℝ)| := by
    calc |(q : ℝ) * α - (p : ℝ)|
        = |(q : ℝ) * (α - (α.convergent m : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent m : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  have hub : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / 2 := by
    rw [hmul]
    calc (q : ℝ) * |α - (α.convergent m : ℝ)|
        ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α m) hq_pos.le
      _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [distInt_eq_abs_sub_int_of_le_half hub, hmul]
  have hcf := Real.one_div_lt_abs_sub_convergent hα m
  have hqq' : (q : ℝ) ≤ q' := by exact_mod_cast Real.monotone_den_convergent α m.le_succ
  have hq'n' : (q' : ℝ) ≤ n' := by exact_mod_cast hmn'
  have hlow : 1 / ((q : ℝ) + q') < (q : ℝ) * |α - (α.convergent m : ℝ)| := by
    have h := mul_lt_mul_of_pos_left hcf hq_pos
    field_simp [hq_pos.ne'] at h ⊢
    linarith
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hlow

private lemma neg_log_distInt_lt_log_succ_add_log_two {α : ℝ} (hα : Irrational α)
    {seq : ℕ → ℕ} (hstrict : StrictMono seq)
    (hconv : ∀ j, ∃ m : ℕ, 1 ≤ m ∧ seq j = (α.convergent m).den) {j : ℕ} (hj : 1 ≤ j) :
    -Real.log (Real.distInt ((seq j : ℝ) * α)) < Real.log (seq (j + 1) : ℝ) + Real.log 2 := by
  obtain ⟨m₁, _, hm₁⟩ := hconv j
  obtain ⟨m₂, _, hm₂⟩ := hconv (j + 1)
  obtain ⟨m₀, _, hm₀⟩ := hconv 0
  have hlt_seq : seq j < seq (j + 1) := hstrict (Nat.lt_succ_self j)
  have hm₁₂ : m₁ + 1 ≤ m₂ := by
    by_contra hnot
    have hle : m₂ ≤ m₁ := by omega
    have hden : (α.convergent m₂).den ≤ (α.convergent m₁).den :=
      Real.monotone_den_convergent α hle
    omega
  have hq0_pos : 1 ≤ seq 0 := hm₀.symm ▸ (α.convergent m₀).pos
  have hqj_ge2 : 2 ≤ seq j := by
    have := hstrict (Nat.pos_of_ne_zero (by omega : j ≠ 0))
    omega
  have hqm1_ge2 : 2 ≤ (α.convergent (m₁ + 1)).den :=
    (hm₁ ▸ hqj_ge2).trans (Real.monotone_den_convergent α m₁.le_succ)
  have hqm1_le : (α.convergent (m₁ + 1)).den ≤ seq (j + 1) :=
    hm₂.symm ▸ Real.monotone_den_convergent α hm₁₂
  have hgt : 1 / (2 * (seq (j + 1) : ℝ)) < Real.distInt ((seq j : ℝ) * α) := by
    rw [hm₁]
    exact distInt_convergent_den_gt hα hqm1_ge2 hqm1_le
  have hpos_next : (0 : ℝ) < seq (j + 1) := by exact_mod_cast (by omega : 0 < seq (j + 1))
  have hlog := Real.log_lt_log (by positivity) hgt
  rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hpos_next.ne'] at hlog
  linarith

private lemma eventually_neg_log_distInt_lt_mul_log {α w u : ℝ}
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal w) (hw : 0 ≤ w) (hwu : w < u) :
    ∀ᶠ q : ℕ in Filter.atTop, -Real.log (Real.distInt ((q : ℝ) * α)) < u * Real.log (q : ℝ) := by
  let S : Set ℕ := {q : ℕ | 0 < q ∧ Real.distInt ((q : ℝ) * α) ≤ (q : ℝ) ^ (-u)}
  have hfin : S.Finite := by
    by_contra hinf
    have hsub : S ⊆ TauCeti.simultaneousApproximationDenominators ![α] u := by
      rintro q ⟨hq, hd⟩
      rw [TauCeti.mem_simultaneousApproximationDenominators]
      refine ⟨hq, ![round ((q : ℝ) * α)], fun i ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simpa [Real.distInt_def] using hd
    have hle : ENNReal.ofReal u ≤ TauCeti.simultaneousExponent ![α] :=
      TauCeti.le_simultaneousExponent_of_infinite (Set.Infinite.mono hsub hinf)
    rw [hw_eq] at hle
    have hu_le : u ≤ w := (ENNReal.ofReal_le_ofReal_iff hw).mp hle
    linarith
  obtain ⟨Q₀, hQ₀⟩ := hfin.bddAbove
  filter_upwards [Filter.eventually_ge_atTop (max (Q₀ + 1) 2)] with q hq
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hnot_mem : q ∉ S := fun hmem ↦ by
    have := hQ₀ hmem
    omega
  have hgt : (q : ℝ) ^ (-u) < Real.distInt ((q : ℝ) * α) := by
    by_contra hle
    exact hnot_mem ⟨hq1, not_lt.mp hle⟩
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hqR (-u)) hgt
  rw [Real.log_rpow hqR] at hlog
  linarith

private lemma quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, 1 + (m : ℝ) * δ + (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := quad_le_one_add_pow hδ m
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        cases m with
        | zero => simp
        | succ k => push_cast; rw [add_sub_cancel_right]; positivity
      have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + δ)
      have hpow : (1 + δ) ^ (m + 1) = (1 + δ) * (1 + δ) ^ m := by rw [pow_succ, mul_comm]
      rw [hpow]
      push_cast
      nlinarith [sq_nonneg δ, mul_nonneg hm_nn (pow_nonneg hδ 3)]

private lemma tendsto_const_div_add_two (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_nat_div_of_exp_growth {x : ℕ → ℝ} {r C : ℝ} (hr : 1 < r)
    (hx_top : Tendsto x atTop atTop)
    (hstep : ∀ᶠ j : ℕ in atTop, r * x j - C ≤ x (j + 1)) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) / x k) atTop (𝓝 0) := by
  let δ : ℝ := (r - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hev : ∀ᶠ j : ℕ in atTop,
      r * x j - C ≤ x (j + 1) ∧ C ≤ δ * x j ∧ 1 ≤ x j :=
    hstep.and <|
      ((hx_top.const_mul_atTop hδ).eventually_ge_atTop C).and (hx_top.eventually_ge_atTop 1)
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp hev
  have hgeom : ∀ m : ℕ, (1 + δ) ^ m ≤ x (j₁ + m) := fun m ↦ by
    induction m with
    | zero => simpa using (hj₁ j₁ le_rfl).2.2
    | succ m ih =>
        obtain ⟨hst, hC, _⟩ := hj₁ (j₁ + m) (Nat.le_add_right j₁ m)
        have hstep_m : (1 + δ) * x (j₁ + m) ≤ x (j₁ + m + 1) := by
          have : (1 + δ) * x (j₁ + m) = r * x (j₁ + m) - δ * x (j₁ + m) := by dsimp [δ]; ring
          linarith
        calc (1 + δ) ^ (m + 1) = (1 + δ) * (1 + δ) ^ m := by rw [pow_succ, mul_comm]
          _ ≤ (1 + δ) * x (j₁ + m) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ x (j₁ + (m + 1)) := by simpa [Nat.add_assoc] using hstep_m
  have hbound : ∀ᶠ k : ℕ in atTop, 0 ≤ (k : ℝ) / x k ∧
      (k : ℝ) / x k ≤ (16 / δ ^ 2) / (k : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 * j₁ + 4)] with k hk
    let m : ℕ := k - j₁
    have hkm : j₁ + m = k := Nat.add_sub_of_le (by omega)
    have hxm : (1 + δ) ^ m ≤ x k := hkm ▸ hgeom m
    have hquad := quad_le_one_add_pow hδ.le m
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hmk : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * m)
    have hmk1 : (k : ℝ) ≤ 4 * ((m : ℝ) - 1) := by
      have : (k : ℝ) ≤ 4 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 4 * (m - 1))
      rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at this
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hden_le : (k : ℝ) ^ 2 * δ ^ 2 / 16 ≤ x k := by
      have h1 : (k : ℝ) ^ 2 ≤ 8 * ((m : ℝ) * ((m : ℝ) - 1)) := by nlinarith
      have h2 : (k : ℝ) ^ 2 * δ ^ 2 / 16 ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 * δ ^ 2 := by
        nlinarith [sq_nonneg δ]
      have h3 : 0 ≤ 1 + (m : ℝ) * δ := by positivity
      linarith
    have hxk_pos : 0 < x k := lt_of_lt_of_le (by positivity) hden_le
    refine ⟨div_nonneg hk_pos.le hxk_pos.le, ?_⟩
    rw [div_le_div_iff₀ hxk_pos hk_pos]
    have hmul := mul_le_mul_of_nonneg_left hden_le (show 0 ≤ 16 / δ ^ 2 by positivity)
    have hsimp : 16 / δ ^ 2 * ((k : ℝ) ^ 2 * δ ^ 2 / 16) = (k : ℝ) * (k : ℝ) := by
      field_simp [hδ.ne']
    linarith
  have htend_rhs : Tendsto (fun k : ℕ ↦ (16 / δ ^ 2) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (16 / δ ^ 2)
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) htend_rhs

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih => rw [Finset.sum_Ico_succ_top hka, ih]; ring

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hka ih => rw [Finset.sum_Ico_succ_top hka, ih]; ring

private lemma exists_gt_convergent_den_distInt_lt' {α u : ℝ} (hα : Irrational α)
    (huw : ENNReal.ofReal u < TauCeti.simultaneousExponent ![α]) (N : ℕ) :
    ∃ j : ℕ, 1 ≤ j ∧ N < (α.convergent j).den ∧
      Real.distInt (((α.convergent j).den : ℝ) * α) < ((α.convergent j).den : ℝ) ^ (-u) := by
  set L := Filter.limsup (fun j : ℕ ↦ ENNReal.ofReal
    (Real.log (α.convergent (j + 1)).den / Real.log (α.convergent j).den)) Filter.atTop
  have h1w : 1 + TauCeti.simultaneousExponent ![α] = 1 + L := by
    rw [add_comm, hα.simultaneousExponent_add_one,
      TauCeti.irrationalityExponent_eq_one_add_limsup hα]
  have h1u : 1 + ENNReal.ofReal u < 1 + L :=
    h1w ▸ (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mpr huw
  have huL : ENNReal.ofReal u < L := (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp h1u
  have hfreq : ∃ᶠ j : ℕ in Filter.atTop,
      u < Real.log (α.convergent (j + 1)).den / Real.log (α.convergent j).den :=
    (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) huL).mono fun _ hj ↦
      (ENNReal.ofReal_lt_ofReal_iff'.mp hj).1
  have hev : ∀ᶠ j : ℕ in Filter.atTop, 1 ≤ j ∧ max N 2 < (α.convergent j).den :=
    (Filter.eventually_ge_atTop 1).and
      ((Real.tendsto_den_convergent hα).eventually_gt_atTop (max N 2))
  obtain ⟨j, hlog_div, hj1, hj_gt⟩ := (hfreq.and_eventually hev).exists
  set q : ℕ := (α.convergent j).den
  set q' : ℕ := (α.convergent (j + 1)).den
  have hq_gt2 : 2 < q := (le_max_right N 2).trans_lt hj_gt
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq_gt1
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (α.convergent (j + 1)).pos
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hqu : (q : ℝ) ^ u < (q' : ℝ) := by
    rw [lt_div_iff₀ hlog_pos] at hlog_div
    rw [← Real.exp_log hq'_pos, Real.rpow_def_of_pos hq_pos, mul_comm]
    exact Real.exp_lt_exp.mpr hlog_div
  let p : ℤ := (α.convergent j).num
  have hconv : |(q : ℝ) * α - (p : ℝ)| = (q : ℝ) * |α - (α.convergent j : ℝ)| := by
    calc |(q : ℝ) * α - (p : ℝ)|
        = |(q : ℝ) * (α - (α.convergent j : ℝ))| := by
            rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hq_pos.ne']
      _ = (q : ℝ) * |α - (α.convergent j : ℝ)| := by rw [abs_mul, abs_of_pos hq_pos]
  have habs_le : |(q : ℝ) * α - (p : ℝ)| ≤ 1 / (q' : ℝ) := by
    rw [hconv]
    calc (q : ℝ) * |α - (α.convergent j : ℝ)|
        ≤ (q : ℝ) * (1 / ((q : ℝ) * (q' : ℝ))) :=
            mul_le_mul_of_nonneg_left (Real.abs_sub_convergent_le α j) hq_pos.le
      _ = 1 / (q' : ℝ) := by field_simp [hq_pos.ne']
  refine ⟨j, hj1, (le_max_left N 2).trans_lt hj_gt, ?_⟩
  calc Real.distInt ((q : ℝ) * α)
      ≤ |(q : ℝ) * α - (p : ℝ)| := Real.distInt_le_abs_sub_int _ p
    _ ≤ 1 / (q' : ℝ) := habs_le
    _ < 1 / (q : ℝ) ^ u := one_div_lt_one_div_of_lt (by positivity) hqu
    _ = (q : ℝ) ^ (-u) := by rw [one_div, Real.rpow_neg hq_pos.le]

/-- Subcritical convex-combination telescoping lower bound on the Kim–Liao `liminf` formula,
proved under standard Lean axioms. -/
private lemma liminf_kimLiaoSub_ge {α w τ : ℝ} (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal w) (hw : 1 < w)
    (hτ_lo : 1 / w < τ) (hτ_hi : τ < 1) :
    ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)) ≤
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log ((kimLiaoSubseqSub α τ k : ℝ) ^ (1 + 1 / τ) *
            ∏ j ∈ Finset.range k,
              (kimLiaoSubseqSub α τ j : ℝ) ^ (1 / τ) *
                Real.distInt ((kimLiaoSubseqSub α τ j : ℝ) * α)) /
          Real.log ((kimLiaoSubseqSub α τ k : ℝ) *
            (Real.distInt ((kimLiaoSubseqSub α τ k : ℝ) * α))⁻¹)))
        Filter.atTop := by
  have hτ_pos : 0 < τ := (one_div_pos.mpr (zero_lt_one.trans hw)).trans hτ_lo
  have hinv_lt_w : τ⁻¹ < w := by
    rw [inv_lt_iff_one_lt_mul₀ hτ_pos]
    have := (div_lt_iff₀ (zero_lt_one.trans hw)).mp hτ_lo
    linarith
  have hτw : (ENNReal.ofReal τ)⁻¹ < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq, ← ENNReal.ofReal_inv_of_pos hτ_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hinv_lt_w
  let seq : ℕ → ℕ := kimLiaoSubseqSub α τ
  let x : ℕ → ℝ := fun j ↦ Real.log (seq j : ℝ)
  let y : ℕ → ℝ := fun j ↦ -Real.log (Real.distInt ((seq j : ℝ) * α))
  have hstrict : StrictMono seq := strictMono_kimLiaoSubseqSub hα hτ_pos hτw
  have hmem : ∀ j, seq j ∈ kimLiaoSubseqSetSub α τ := kimLiaoSubseqSub_mem hα hτ_pos hτw
  have hconv : ∀ j, ∃ m : ℕ, 1 ≤ m ∧ seq j = (α.convergent m).den := fun j ↦
    (mem_kimLiaoSubseqSetSub.mp (hmem j)).1
  have hseq_pos : ∀ j, 1 ≤ seq j := fun j ↦ by
    obtain ⟨m, _, hm⟩ := hconv j; exact hm.symm ▸ (α.convergent m).pos
  have hd_pos : ∀ j, 0 < Real.distInt ((seq j : ℝ) * α) := fun j ↦
    distInt_natMul_pos_of_irrational hα (hseq_pos j)
  have hxy_sub : ∀ j, (1 / τ) * x j < y j := fun j ↦ by
    have hq_pos : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
    have hlt1 : (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ τ < 1 :=
      (mem_kimLiaoSubseqSetSub.mp (hmem j)).2
    have hlog := Real.log_lt_log (mul_pos hq_pos (Real.rpow_pos_of_pos (hd_pos j) τ)) hlt1
    rw [Real.log_one, Real.log_mul hq_pos.ne' (Real.rpow_pos_of_pos (hd_pos j) τ).ne',
      Real.log_rpow (hd_pos j)] at hlog
    dsimp [x, y]
    rw [one_div, inv_mul_lt_iff₀ hτ_pos]
    linarith
  have hstep_cf : ∀ j, 1 ≤ j → y j < x (j + 1) + Real.log 2 := fun j hj ↦
    neg_log_distInt_lt_log_succ_add_log_two hα hstrict hconv hj
  have hx_top : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hstrict.tendsto_atTop)
  have hk_div_x : Tendsto (fun k : ℕ ↦ (k : ℝ) / x k) atTop (𝓝 0) := by
    refine tendsto_nat_div_of_exp_growth (r := 1 / τ) (C := Real.log 2)
      ((one_lt_div hτ_pos).mpr hτ_hi) hx_top ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    linarith [hxy_sub j, hstep_cf j hj]
  have hrew : ∀ k : ℕ,
      Real.log ((seq k : ℝ) ^ (1 + 1 / τ) *
          ∏ j ∈ Finset.range k, (seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α)) /
        Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹) =
      ((1 + 1 / τ) * x k + ∑ j ∈ Finset.range k, ((1 / τ) * x j - y j)) / (x k + y k) := fun k ↦ by
    have hqk_pos : (0 : ℝ) < seq k := by exact_mod_cast hseq_pos k
    have hprod_pos : 0 < ∏ j ∈ Finset.range k,
        (seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α) :=
      Finset.prod_pos fun j _ ↦ mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hseq_pos j) _)
        (hd_pos j)
    have hnum : Real.log ((seq k : ℝ) ^ (1 + 1 / τ) *
        ∏ j ∈ Finset.range k, (seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α)) =
        (1 + 1 / τ) * x k + ∑ j ∈ Finset.range k, ((1 / τ) * x j - y j) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hqk_pos _).ne' hprod_pos.ne',
        Real.log_rpow hqk_pos,
        Real.log_prod fun j _ ↦
          (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast hseq_pos j) _) (hd_pos j)).ne']
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hqj_pos : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
      rw [Real.log_mul (Real.rpow_pos_of_pos hqj_pos _).ne' (hd_pos j).ne', Real.log_rpow hqj_pos]
      dsimp [x, y]; ring
    have hden : Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹) = x k + y k := by
      dsimp [x, y]
      rw [Real.log_mul hqk_pos.ne' (inv_pos.mpr (hd_pos k)).ne', Real.log_inv]
    rw [hnum, hden]
  set L := Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
    (Real.log ((seq k : ℝ) ^ (1 + 1 / τ) *
        ∏ j ∈ Finset.range k, (seq j : ℝ) ^ (1 / τ) * Real.distInt ((seq j : ℝ) * α)) /
      Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹))) Filter.atTop
  have hbound_u : ∀ u : ℝ, w < u → ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal ((u / τ - 1) / (u ^ 2 - 1) - ε) ≤ L := fun u hwu ε hε ↦ by
    have hu1 : 1 < u := hw.trans hwu
    have hu_sub : 0 < u - 1 := by linarith
    have hu_add : 0 < u + 1 := by linarith
    have hev_u : ∀ᶠ j : ℕ in atTop, y j < u * x j :=
      hstrict.tendsto_atTop.eventually
        (eventually_neg_log_distInt_lt_mul_log hw_eq (zero_le_one.trans hw.le) hwu)
    obtain ⟨j₀', hj₀'⟩ := Filter.eventually_atTop.mp hev_u
    let j₀ : ℕ := max j₀' 1
    have hj₀1 : 1 ≤ j₀ := le_max_right _ _
    have hy_le : ∀ j, j₀ ≤ j → y j < u * x j := fun j hj ↦ hj₀' j ((le_max_left _ _).trans hj)
    let c : ℝ := (u - 1 / τ) / (u - 1)
    have hc_pos : 0 < c := div_pos (by rw [one_div]; linarith) hu_sub
    have hc_lt1 : c < 1 := by
      rw [div_lt_one hu_sub]; linarith [(one_lt_div hτ_pos).mpr hτ_hi]
    have hcoeff1 : 1 / τ - c = (1 - c) * u := by
      dsimp [c]; field_simp [hu_sub.ne']; ring
    have hcoeff2 : 1 + 1 / τ - c = (u / τ - 1) / (u - 1) := by
      dsimp [c]; field_simp [hu_sub.ne', hτ_pos.ne']; ring
    let S₀ : ℝ := ∑ j ∈ Finset.range j₀, ((1 / τ) * x j - y j)
    let M : ℝ := -(S₀ + c * x j₀)
    let A : ℝ := (u / τ - 1) / (u - 1)
    have hA_pos : 0 < A := by
      dsimp [A]
      refine div_pos ?_ hu_sub
      rw [sub_pos, one_lt_div hτ_pos]; linarith [hinv_lt_w]
    let δ : ℝ := min A ((1 + u) * ε)
    have hδ_pos : 0 < δ := lt_min hA_pos (by positivity)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have htend_err : Tendsto (fun k : ℕ ↦ M / x k + c * Real.log 2 * ((k : ℝ) / x k))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hx_top).add (hk_div_x.const_mul (c * Real.log 2))
    dsimp [L]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop j₀, hx_top.eventually_gt_atTop 0,
      htend_err.eventually (ge_mem_nhds hδ_pos)] with k hkj₀ hxk_pos herr
    rw [hrew k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum_ge : S₀ + c * (x j₀ - x k) - c * Real.log 2 * (k : ℝ) ≤
        ∑ j ∈ Finset.range k, ((1 / τ) * x j - y j) := by
      rw [← Finset.sum_range_add_sum_Ico _ hkj₀]
      have hIco : c * (x j₀ - x k) - c * Real.log 2 * (k : ℝ) ≤
          ∑ j ∈ Finset.Ico j₀ k, ((1 / τ) * x j - y j) := by
        calc c * (x j₀ - x k) - c * Real.log 2 * (k : ℝ)
            ≤ c * (x j₀ - x k) - c * Real.log 2 * ((k - j₀ : ℕ) : ℝ) := by
                have hk_sub : ((k - j₀ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j₀
                nlinarith [mul_nonneg hc_pos.le hlog2_nn]
          _ = ∑ j ∈ Finset.Ico j₀ k, (c * (x j - x (j + 1)) - c * Real.log 2) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_sub_succ x hkj₀,
                  Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
          _ ≤ ∑ j ∈ Finset.Ico j₀ k, ((1 / τ) * x j - y j) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hjj₀ : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
                have hcf := hstep_cf j (hj₀1.trans hjj₀)
                have hyu := hy_le j hjj₀
                have hid : (1 / τ) * x j - y j =
                    c * (x j - y j) + (1 - c) * (u * x j - y j) := by
                  linear_combination x j * hcoeff1
                rw [hid]
                nlinarith [hc_pos, hc_lt1]
      dsimp [S₀]; linarith
    have hnum_ge : (A - δ) * x k ≤
        (1 + 1 / τ) * x k + ∑ j ∈ Finset.range k, ((1 / τ) * x j - y j) := by
      have herr_mul : M + c * Real.log 2 * (k : ℝ) ≤ δ * x k := by
        have h1 := mul_le_mul_of_nonneg_right herr hxk_pos.le
        have h2 : (M / x k + c * Real.log 2 * ((k : ℝ) / x k)) * x k =
            M + c * Real.log 2 * (k : ℝ) := by field_simp [hxk_pos.ne']
        linarith
      have hA_eq : A = 1 + 1 / τ - c := hcoeff2.symm
      rw [hA_eq]
      dsimp [M] at herr_mul
      linarith
    have hyk_pos : 0 < y k := by
      have hhalf : Real.distInt ((seq k : ℝ) * α) ≤ 1 / 2 := Real.distInt_le_half _
      have hlog := Real.log_lt_log (hd_pos k) (hhalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))
      rw [Real.log_one] at hlog; dsimp [y]; linarith
    have hden_pos : 0 < x k + y k := add_pos hxk_pos hyk_pos
    have hden_le : x k + y k ≤ (1 + u) * x k := by linarith [hy_le k hkj₀]
    have hAd_nn : 0 ≤ (A - δ) * x k := mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) hxk_pos.le
    calc (u / τ - 1) / (u ^ 2 - 1) - ε
        ≤ (A - δ) / (1 + u) := by
            have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
            have hA_div : A / (1 + u) = (u / τ - 1) / (u ^ 2 - 1) := by
              dsimp [A]; field_simp [hu_sub.ne', hu_add.ne', hu2_ne]; ring
            have hδ_le : δ / (1 + u) ≤ ε :=
              (div_le_iff₀ (show 0 < 1 + u by linarith)).mpr
                ((min_le_right _ _).trans_eq (mul_comm _ _))
            rw [← hA_div, sub_div]; linarith
      _ = ((A - δ) * x k) / ((1 + u) * x k) := by field_simp [hxk_pos.ne']
      _ ≤ ((A - δ) * x k) / (x k + y k) := div_le_div_of_nonneg_left hAd_nn hden_pos hden_le
      _ ≤ ((1 + 1 / τ) * x k + ∑ j ∈ Finset.range k, ((1 / τ) * x j - y j)) / (x k + y k) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
  let seq_u : ℕ → ℝ := fun n ↦ w + 1 / ((n : ℝ) + 1)
  let seq_ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend_u : Tendsto seq_u atTop (𝓝 w) := by
    simpa [seq_u, one_div] using
      (tendsto_const_nhds (x := w)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_ε : Tendsto seq_ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw2_ne : w ^ 2 - 1 ≠ 0 := by nlinarith
  have htend_val : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((seq_u n / τ - 1) / (seq_u n ^ 2 - 1) - seq_ε n)) atTop
      (𝓝 (ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)))) := by
    have hreal : Tendsto (fun n : ℕ ↦ (seq_u n / τ - 1) / (seq_u n ^ 2 - 1) - seq_ε n) atTop
        (𝓝 ((w / τ - 1) / (w ^ 2 - 1))) := by
      simpa using (((htend_u.div_const τ).sub tendsto_const_nhds).div
        ((htend_u.pow 2).sub tendsto_const_nhds) hw2_ne).sub htend_ε
    exact ENNReal.tendsto_ofReal hreal
  exact le_of_tendsto_of_tendsto' htend_val tendsto_const_nhds fun n ↦
    hbound_u (seq_u n) (by dsimp [seq_u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      (seq_ε n) (by dsimp [seq_ε]; positivity)

/-- Supercritical convex-combination telescoping upper bound on the Kim–Liao `liminf` formula,
proved under standard Lean axioms. -/
private lemma liminf_kimLiaoSup_le {α w τ : ℝ} (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal w) (hw : 1 < w)
    (hτ_lo : 1 < τ) (hτ_hi : τ < w) :
    Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (-Real.log (∏ j ∈ Finset.range k,
          (kimLiaoSubseqSup α τ j : ℝ) *
            Real.distInt ((kimLiaoSubseqSup α τ j : ℝ) * α) ^ (1 / τ)) /
        Real.log ((kimLiaoSubseqSup α τ k : ℝ) *
          (Real.distInt ((kimLiaoSubseqSup α τ k : ℝ) * α))⁻¹)))
      Filter.atTop ≤ ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)) := by
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ_lo
  have hτw : ENNReal.ofReal τ < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hτ_hi
  let seq : ℕ → ℕ := kimLiaoSubseqSup α τ
  let x : ℕ → ℝ := fun j ↦ Real.log (seq j : ℝ)
  let y : ℕ → ℝ := fun j ↦ -Real.log (Real.distInt ((seq j : ℝ) * α))
  have hstrict : StrictMono seq := strictMono_kimLiaoSubseqSup hα hτw
  have hmem : ∀ j, seq j ∈ kimLiaoSubseqSetSup α τ := kimLiaoSubseqSup_mem hα hτw
  have hconv : ∀ j, ∃ m : ℕ, 1 ≤ m ∧ seq j = (α.convergent m).den := fun j ↦
    (mem_kimLiaoSubseqSetSup.mp (hmem j)).1
  have hseq_pos : ∀ j, 1 ≤ seq j := fun j ↦ by
    obtain ⟨m, _, hm⟩ := hconv j; exact hm.symm ▸ (α.convergent m).pos
  have hd_pos : ∀ j, 0 < Real.distInt ((seq j : ℝ) * α) := fun j ↦
    distInt_natMul_pos_of_irrational hα (hseq_pos j)
  have hxy_sup : ∀ j, τ * x j - Real.log 2 < y j := fun j ↦ by
    have hq_pos : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
    have hlt2 : (seq j : ℝ) ^ τ * Real.distInt ((seq j : ℝ) * α) < 2 :=
      (mem_kimLiaoSubseqSetSup.mp (hmem j)).2
    have hlog := Real.log_lt_log (mul_pos (Real.rpow_pos_of_pos hq_pos τ) (hd_pos j)) hlt2
    rw [Real.log_mul (Real.rpow_pos_of_pos hq_pos τ).ne' (hd_pos j).ne',
      Real.log_rpow hq_pos] at hlog
    dsimp [x, y]; linarith
  have hstep_cf : ∀ j, 1 ≤ j → y j < x (j + 1) + Real.log 2 := fun j hj ↦
    neg_log_distInt_lt_log_succ_add_log_two hα hstrict hconv hj
  have hx_top : Tendsto x atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hstrict.tendsto_atTop)
  have hk_div_x : Tendsto (fun k : ℕ ↦ (k : ℝ) / x k) atTop (𝓝 0) := by
    refine tendsto_nat_div_of_exp_growth (r := τ) (C := 2 * Real.log 2) hτ_lo hx_top ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    linarith [hxy_sup j, hstep_cf j hj]
  have hrew : ∀ k : ℕ,
      -Real.log (∏ j ∈ Finset.range k,
          (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) /
        Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹) =
      (∑ j ∈ Finset.range k, ((1 / τ) * y j - x j)) / (x k + y k) := fun k ↦ by
    have hqk_pos : (0 : ℝ) < seq k := by exact_mod_cast hseq_pos k
    have hnum : -Real.log (∏ j ∈ Finset.range k,
        (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) =
        ∑ j ∈ Finset.range k, ((1 / τ) * y j - x j) := by
      rw [Real.log_prod fun j _ ↦
            (mul_pos (by exact_mod_cast hseq_pos j) (Real.rpow_pos_of_pos (hd_pos j) _)).ne',
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hqj_pos : (0 : ℝ) < seq j := by exact_mod_cast hseq_pos j
      rw [Real.log_mul hqj_pos.ne' (Real.rpow_pos_of_pos (hd_pos j) _).ne',
        Real.log_rpow (hd_pos j)]
      dsimp [x, y]; ring
    have hden : Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹) = x k + y k := by
      dsimp [x, y]
      rw [Real.log_mul hqk_pos.ne' (inv_pos.mpr (hd_pos k)).ne', Real.log_inv]
    rw [hnum, hden]
  set L := Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
    (-Real.log (∏ j ∈ Finset.range k,
        (seq j : ℝ) * Real.distInt ((seq j : ℝ) * α) ^ (1 / τ)) /
      Real.log ((seq k : ℝ) * (Real.distInt ((seq k : ℝ) * α))⁻¹))) Filter.atTop
  have hbound_uv : ∀ u : ℝ, w < u → ∀ v : ℝ, τ < v → v < w → ∀ ε : ℝ, 0 < ε →
      L ≤ ENNReal.ofReal ((u / τ - 1) / ((u - 1) * (v + 1)) + ε) := fun u hwu v hτv hvw ε hε ↦ by
    have hu1 : 1 < u := hw.trans hwu
    have hu_sub : 0 < u - 1 := by linarith
    have hv_add : 0 < v + 1 := by linarith
    have hev_u : ∀ᶠ j : ℕ in atTop, y j < u * x j :=
      hstrict.tendsto_atTop.eventually
        (eventually_neg_log_distInt_lt_mul_log hw_eq (zero_le_one.trans hw.le) hwu)
    obtain ⟨j₀', hj₀'⟩ := Filter.eventually_atTop.mp hev_u
    let j₀ : ℕ := max j₀' 1
    have hj₀1 : 1 ≤ j₀ := le_max_right _ _
    have hy_le : ∀ j, j₀ ≤ j → y j < u * x j := fun j hj ↦ hj₀' j ((le_max_left _ _).trans hj)
    let θ : ℝ := (u - τ) / (u - 1)
    have hθ_pos : 0 < θ := div_pos (by linarith) hu_sub
    have hθ_lt1 : θ < 1 := (div_lt_one hu_sub).mpr (by linarith)
    have hθ_id : (1 - θ) * u / τ - 1 = -(θ / τ) := by
      dsimp [θ]; field_simp [hu_sub.ne', hτ_pos.ne']; ring
    have hθ_div : θ / τ = (u / τ - 1) / (u - 1) := by
      dsimp [θ]; field_simp [hu_sub.ne', hτ_pos.ne']
    let S₀ : ℝ := ∑ j ∈ Finset.range j₀, ((1 / τ) * y j - x j)
    let M : ℝ := S₀ - (θ / τ) * x j₀
    let A : ℝ := (u / τ - 1) / (u - 1)
    have hA_pos : 0 < A := by
      dsimp [A]; refine div_pos ?_ hu_sub; rw [sub_pos, one_lt_div hτ_pos]; linarith
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    have htend_err : Tendsto (fun k : ℕ ↦ M / x k + (θ / τ) * Real.log 2 * ((k : ℝ) / x k))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hx_top).add
        (hk_div_x.const_mul ((θ / τ) * Real.log 2))
    have hev_upper : ∀ᶠ k : ℕ in atTop,
        0 < x k ∧
        ∑ j ∈ Finset.range k, ((1 / τ) * y j - x j) ≤ (A + (v + 1) * ε) * x k := by
      filter_upwards [Filter.eventually_ge_atTop j₀, hx_top.eventually_gt_atTop 0,
        htend_err.eventually (ge_mem_nhds (mul_pos hv_add hε))] with k hkj₀ hxk_pos herr
      refine ⟨hxk_pos, ?_⟩
      have hsum_le : ∑ j ∈ Finset.range k, ((1 / τ) * y j - x j) ≤
          A * x k + M + (θ / τ) * Real.log 2 * (k : ℝ) := by
        rw [← Finset.sum_range_add_sum_Ico _ hkj₀]
        have hIco : ∑ j ∈ Finset.Ico j₀ k, ((1 / τ) * y j - x j) ≤
            (θ / τ) * (x k - x j₀) + (θ / τ) * Real.log 2 * (k : ℝ) := by
          calc ∑ j ∈ Finset.Ico j₀ k, ((1 / τ) * y j - x j)
              ≤ ∑ j ∈ Finset.Ico j₀ k, ((θ / τ) * (x (j + 1) - x j) + (θ / τ) * Real.log 2) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  have hjj₀ : j₀ ≤ j := (Finset.mem_Ico.mp hj).1
                  have hcf := hstep_cf j (hj₀1.trans hjj₀)
                  have hyu := hy_le j hjj₀
                  have hy_comb : y j ≤ (1 - θ) * (u * x j) + θ * (x (j + 1) + Real.log 2) := by
                    nlinarith [hθ_pos, hθ_lt1]
                  have hdiv := mul_le_mul_of_nonneg_left hy_comb (one_div_nonneg.mpr hτ_pos.le)
                  have halg : (1 / τ) * ((1 - θ) * (u * x j) + θ * (x (j + 1) + Real.log 2)) -
                      x j = (θ / τ) * (x (j + 1) - x j) + (θ / τ) * Real.log 2 := by
                    linear_combination x j * hθ_id
                  linarith
            _ = (θ / τ) * (x k - x j₀) + (θ / τ) * Real.log 2 * ((k - j₀ : ℕ) : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Ico_succ_sub x hkj₀,
                    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
            _ ≤ (θ / τ) * (x k - x j₀) + (θ / τ) * Real.log 2 * (k : ℝ) := by
                  have hk_sub : ((k - j₀ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k j₀
                  nlinarith [mul_nonneg (div_nonneg hθ_pos.le hτ_pos.le) hlog2_nn]
        have hA_eq : θ / τ = A := hθ_div
        rw [← hA_eq]
        dsimp [S₀, M]; linarith
      have herr_mul : M + (θ / τ) * Real.log 2 * (k : ℝ) ≤ (v + 1) * ε * x k := by
        have h1 := mul_le_mul_of_nonneg_right herr hxk_pos.le
        have h2 : (M / x k + (θ / τ) * Real.log 2 * ((k : ℝ) / x k)) * x k =
            M + (θ / τ) * Real.log 2 * (k : ℝ) := by field_simp [hxk_pos.ne']
        linarith
      linarith
    have hfreq_v : ∃ᶠ k : ℕ in atTop, v * x k < y k := by
      classical
      rw [Filter.frequently_atTop]
      intro K
      have hvw_enn : ENNReal.ofReal v < TauCeti.simultaneousExponent ![α] := by
        rw [hw_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hvw
      obtain ⟨m, hm1, hm_gt, hmdist⟩ := exists_gt_convergent_den_distInt_lt' hα hvw_enn (seq K)
      set q : ℕ := (α.convergent m).den
      have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (α.convergent m).pos
      have hq_pos : (0 : ℝ) < q := zero_lt_one.trans_le hq_ge1
      have hq_mem : q ∈ kimLiaoSubseqSetSup α τ := by
        rw [mem_kimLiaoSubseqSetSup]
        refine ⟨⟨m, hm1, rfl⟩, ?_⟩
        calc (q : ℝ) ^ τ * Real.distInt ((q : ℝ) * α)
            < (q : ℝ) ^ τ * (q : ℝ) ^ (-v) := mul_lt_mul_of_pos_left hmdist (by positivity)
          _ = (q : ℝ) ^ (τ - v) := by rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith)
          _ < 2 := one_lt_two
      let k : ℕ := Nat.count (· ∈ kimLiaoSubseqSetSup α τ) q
      have hseq_k : seq k = q := by
        dsimp [seq, k]
        rw [kimLiaoSubseqSup_def]
        exact Nat.nth_count hq_mem
      have hKk : K ≤ k := (hstrict.lt_iff_lt.mp (hseq_k.symm ▸ hm_gt)).le
      refine ⟨k, hKk, ?_⟩
      have hlog := Real.log_lt_log (hd_pos k) (hseq_k.symm ▸ hmdist)
      rw [Real.log_rpow (by exact_mod_cast hseq_pos k)] at hlog
      dsimp [x, y]; linarith
    dsimp [L]
    refine Filter.liminf_le_of_frequently_le' ?_
    refine (hfreq_v.and_eventually hev_upper).mono fun k ⟨hvk, hxk_pos, hnum_le⟩ ↦ ?_
    rw [hrew k]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden_gt : (v + 1) * x k < x k + y k := by linarith
    have hden_pos : 0 < x k + y k := (mul_pos hv_add hxk_pos).trans hden_gt
    have hrhs_pos : 0 ≤ (A + (v + 1) * ε) * x k := by positivity
    calc (∑ j ∈ Finset.range k, ((1 / τ) * y j - x j)) / (x k + y k)
        ≤ ((A + (v + 1) * ε) * x k) / (x k + y k) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ ((A + (v + 1) * ε) * x k) / ((v + 1) * x k) :=
          div_le_div_of_nonneg_left hrhs_pos (mul_pos hv_add hxk_pos) hden_gt.le
      _ = (u / τ - 1) / ((u - 1) * (v + 1)) + ε := by
          dsimp [A]; field_simp [hu_sub.ne', hv_add.ne', hxk_pos.ne']
  let seq_u : ℕ → ℝ := fun n ↦ w + 1 / ((n : ℝ) + 1)
  let seq_v : ℕ → ℝ := fun n ↦ w - (w - τ) / ((n : ℝ) + 2)
  let seq_ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend_u : Tendsto seq_u atTop (𝓝 w) := by
    simpa [seq_u, one_div] using
      (tendsto_const_nhds (x := w)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_v : Tendsto seq_v atTop (𝓝 w) := by
    simpa [seq_v] using (tendsto_const_nhds (x := w)).sub (tendsto_const_div_add_two (w - τ))
  have htend_ε : Tendsto seq_ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hden_ne : (w - 1) * (w + 1) ≠ 0 := by nlinarith
  have htend_val : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((seq_u n / τ - 1) / ((seq_u n - 1) * (seq_v n + 1)) + seq_ε n)) atTop
      (𝓝 (ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)))) := by
    have hreal : Tendsto (fun n : ℕ ↦
        (seq_u n / τ - 1) / ((seq_u n - 1) * (seq_v n + 1)) + seq_ε n) atTop
        (𝓝 ((w / τ - 1) / (w ^ 2 - 1))) := by
      have heq : (w - 1) * (w + 1) = w ^ 2 - 1 := by ring
      rw [← heq]
      simpa using (((htend_u.div_const τ).sub tendsto_const_nhds).div
        ((htend_u.sub tendsto_const_nhds).mul (htend_v.add tendsto_const_nhds)) hden_ne).add
        htend_ε
    exact ENNReal.tendsto_ofReal hreal
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend_val fun n ↦
    hbound_uv (seq_u n)
      (by dsimp [seq_u]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      (seq_v n)
      (by
        dsimp [seq_v]
        have hlt : (w - τ) / ((n : ℝ) + 2) < w - τ := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [show (0 : ℝ) ≤ n by positivity]
        linarith)
      (by
        dsimp [seq_v]
        have hpos : 0 < (w - τ) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith)
      (seq_ε n) (by dsimp [seq_ε]; positivity)

/-- **Kim–Liao Theorem 3 subcritical Hausdorff dimension lower bound**: for irrational
$\alpha \in [0, 1)$ with finite simultaneous exponent $w(\alpha) = w > 1$ and
$1 / w \le \tau < 1$,
$\frac{w / \tau - 1}{w^2 - 1} \le \dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha])$. -/
theorem kim_liao_dimH_uniformInhomApproxSet_subcritical_ge {α w τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal w) (hw : 1 < w)
    (hτ_lo : 1 / w ≤ τ) (hτ_hi : τ < 1) :
    ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)) ≤ dimH (uniformInhomApproxSet α τ) := by
  have hw_enn : 1 < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hw
  have hstrict_case : ∀ τ' : ℝ, 1 / w < τ' → τ' < 1 →
      ENNReal.ofReal ((w / τ' - 1) / (w ^ 2 - 1)) ≤ dimH (uniformInhomApproxSet α τ') := by
    intro τ' hlo hhi
    have hτ'_pos : 0 < τ' := (one_div_pos.mpr (zero_lt_one.trans hw)).trans hlo
    have hinv_lt : (TauCeti.simultaneousExponent ![α])⁻¹ < ENNReal.ofReal τ' := by
      rw [hw_eq, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hw), ← one_div]
      exact (ENNReal.ofReal_lt_ofReal_iff hτ'_pos).mpr hlo
    rw [(kim_liao_dimH_uniformInhomApproxSet hα_mem hα hw_enn hτ'_pos).2.1 hinv_lt hhi]
    exact liminf_kimLiaoSub_ge hα hw_eq hw hlo hhi
  rcases eq_or_lt_of_le hτ_lo with rfl | hτ_lt
  · let seq_τ : ℕ → ℝ := fun n ↦ 1 / w + (1 - 1 / w) / ((n : ℝ) + 2)
    have h1w_lt1 : 1 / w < 1 := (div_lt_one (zero_lt_one.trans hw)).mpr hw
    have htend_τ : Tendsto seq_τ atTop (𝓝 (1 / w)) := by
      simpa [seq_τ] using
        (tendsto_const_nhds (x := 1 / w)).add (tendsto_const_div_add_two (1 - 1 / w))
    have h1w_ne : (1 / w : ℝ) ≠ 0 := (one_div_pos.mpr (zero_lt_one.trans hw)).ne'
    have htend_val : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((w / seq_τ n - 1) / (w ^ 2 - 1))) atTop
        (𝓝 (ENNReal.ofReal ((w / (1 / w) - 1) / (w ^ 2 - 1)))) :=
      ENNReal.tendsto_ofReal
        ((((tendsto_const_nhds.div htend_τ h1w_ne).sub tendsto_const_nhds).div_const (w ^ 2 - 1)))
    refine le_of_tendsto_of_tendsto' htend_val tendsto_const_nhds fun n ↦ ?_
    have hlo_n : 1 / w < seq_τ n := by
      dsimp [seq_τ]; linarith [div_pos (sub_pos.mpr h1w_lt1) (by positivity : (0 : ℝ) < n + 2)]
    have hhi_n : seq_τ n < 1 := by
      dsimp [seq_τ]
      have hlt : (1 - 1 / w) / ((n : ℝ) + 2) < 1 - 1 / w := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr h1w_lt1, show (0 : ℝ) ≤ n by positivity]
      linarith
    exact (hstrict_case (seq_τ n) hlo_n hhi_n).trans
      (dimH_mono (uniformInhomApproxSet_anti α hlo_n.le))
  · exact hstrict_case τ hτ_lt hτ_hi

/-- **Kim–Liao Theorem 3 supercritical Hausdorff dimension upper bound**: for irrational
$\alpha \in [0, 1)$ with finite simultaneous exponent $w(\alpha) = w > 1$ and
$1 < \tau \le w$,
$\dim_{\mathrm{H}}(\mathcal{U}_\tau[\alpha]) \le \frac{w / \tau - 1}{w^2 - 1}$. -/
theorem kim_liao_dimH_uniformInhomApproxSet_supercritical_le {α w τ : ℝ}
    (hα_mem : α ∈ Set.Ico (0 : ℝ) 1) (hα : Irrational α)
    (hw_eq : TauCeti.simultaneousExponent ![α] = ENNReal.ofReal w) (hw : 1 < w)
    (hτ_lo : 1 < τ) (hτ_hi : τ ≤ w) :
    dimH (uniformInhomApproxSet α τ) ≤ ENNReal.ofReal ((w / τ - 1) / (w ^ 2 - 1)) := by
  have hw_enn : 1 < TauCeti.simultaneousExponent ![α] := by
    rw [hw_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hw
  have hstrict_case : ∀ τ' : ℝ, 1 < τ' → τ' < w →
      dimH (uniformInhomApproxSet α τ') ≤ ENNReal.ofReal ((w / τ' - 1) / (w ^ 2 - 1)) := by
    intro τ' hlo hhi
    have hτ'_pos : 0 < τ' := zero_lt_one.trans hlo
    have hτ'_lt : ENNReal.ofReal τ' < TauCeti.simultaneousExponent ![α] := by
      rw [hw_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hw)).mpr hhi
    rw [(kim_liao_dimH_uniformInhomApproxSet hα_mem hα hw_enn hτ'_pos).2.2.1 hlo hτ'_lt]
    exact liminf_kimLiaoSup_le hα hw_eq hw hlo hhi
  rcases eq_or_lt_of_le hτ_hi with hτ_eq | hτ_lt
  · rw [hτ_eq]
    let seq_τ : ℕ → ℝ := fun n ↦ w - (w - 1) / ((n : ℝ) + 2)
    have htend_τ : Tendsto seq_τ atTop (𝓝 w) := by
      simpa [seq_τ] using (tendsto_const_nhds (x := w)).sub (tendsto_const_div_add_two (w - 1))
    have hw_ne : w ≠ 0 := (zero_lt_one.trans hw).ne'
    have htend_val : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((w / seq_τ n - 1) / (w ^ 2 - 1))) atTop
        (𝓝 (ENNReal.ofReal ((w / w - 1) / (w ^ 2 - 1)))) :=
      ENNReal.tendsto_ofReal
        (((tendsto_const_nhds.div htend_τ hw_ne).sub tendsto_const_nhds).div_const (w ^ 2 - 1))
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend_val fun n ↦ ?_
    have hlo_n : 1 < seq_τ n := by
      dsimp [seq_τ]
      have hlt : (w - 1) / ((n : ℝ) + 2) < w - 1 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [show (0 : ℝ) ≤ n by positivity]
      linarith
    have hhi_n : seq_τ n < w := by
      dsimp [seq_τ]; linarith [div_pos (sub_pos.mpr hw) (by positivity : (0 : ℝ) < n + 2)]
    exact (dimH_mono (uniformInhomApproxSet_anti α hhi_n.le)).trans
      (hstrict_case (seq_τ n) hlo_n hhi_n)
  · exact hstrict_case τ hτ_lo hτ_lt


/-! ### Base-Case and Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

/-- **Hypothesis sharpness for the singular matrix dimension formula** (under standard Lean
axioms): at $(m, n) = (1, 1)$ (where $mn = 1$ violates $mn > 1$),
$\dim_{\mathrm{H}}(\mathbf{Sing}_{1,1}^{\bm{0}}(1)) = 0 \neq \frac{1}{2}$. -/
theorem dimH_inhomSingularMat_one_one_ne_dfsu_formula :
    dimH (inhomSingularMat 1 1 0 1) ≠
      ENNReal.ofReal ((1 * 1 : ℝ) * (1 - 1 / ((1 + 1 : ℕ) : ℝ))) := by
  rw [dimH_inhomSingularMat_one_one_zero_one]
  exact ne_of_lt (ENNReal.ofReal_pos.mpr (by norm_num))

/-- **Hypothesis sharpness for the very singular matrix dimension formula** (under standard Lean
axioms): at $(m, n) = (1, 1)$,
$\dim_{\mathrm{H}}(\mathbf{VSing}_{1,1}^{\bm{0}}) = 0 \neq \frac{1}{2}$. -/
theorem dimH_verySingularMat_one_one_ne_dfsu_formula :
    dimH (verySingularMat 1 1) ≠
      ENNReal.ofReal ((1 * 1 : ℝ) * (1 - 1 / ((1 + 1 : ℕ) : ℝ))) := by
  rw [dimH_verySingularMat_one_one]
  exact ne_of_lt (ENNReal.ofReal_pos.mpr (by norm_num))

/-- **Irrationality sharpness witness for uniform inhomogeneous rotations** (under standard Lean
axioms): at the rational parameter $\alpha = 0$ and $\tau = 1 / 2$,
$\dim_{\mathrm{H}}(\mathcal{U}_{1/2}[0]) = 0 \neq 1$. -/
theorem dimH_uniformInhomApproxSet_zero_ne_one :
    dimH (uniformInhomApproxSet 0 (1 / 2)) ≠ 1 := by
  rw [dimH_uniformInhomApproxSet_zero (by norm_num)]
  exact zero_ne_one

/-- **Unconditional $\tau = 0$ base case** (under standard Lean axioms): for every
$\alpha \in \mathbb{R}$, $\dim_{\mathrm{H}}(\mathcal{U}_0[\alpha]) = 1$. -/
theorem dimH_uniformInhomApproxSet_tau_zero (α : ℝ) :
    dimH (uniformInhomApproxSet α 0) = 1 := by
  rw [uniformInhomApproxSet_tau_zero]
  have hmH : μH[(1 : ℝ)] (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [hausdorffMeasure_real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.coe_one]
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_ <;>
    rw [NNReal.coe_one, hmH] <;> simp

end PaperLib.DiophantineApproximation
