/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.PowerBounded
public import PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.TransferMatrix

import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear Stability Thresholds of Self-Adjoint Splitting and Force-Gradient Integrators

Developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module
establishes the algebraic and spectral theory of linear stability thresholds for self-adjoint
splitting and force-gradient time integrators applied to the scalar harmonic oscillator
$y'' = -\omega^2 y$, uniting
`PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.TransferMatrix` and
`PaperLib.NumericalAnalysis.TimeIntegration.LinearStabilityThreshold.PowerBounded` with the
Blanes–Casas–Murua root-multiplicity characterization and exact sharpness witnesses:
1. Stability threshold $z_*$ (`stabilityThreshold`) and polynomial stability bound $z^*$
   (`polyStabilityBound`), with the universal inequality $z_* \le z^*$ for all self-adjoint stage
   lists (`stabilityThreshold_le_polyStabilityBound`).
2. Local extremum parity lemma (`even_rootMultiplicity_of_nonpos_nhds`) for real polynomials.
3. Exact characterization of $z_*$ via the interior roots of $\mathfrak{p}(z)^2 - 1$ of even
   multiplicity (`violatingEvenRoots`, `mem_violatingEvenRoots_iff`,
   `stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero`,
   `stabilityThreshold_eq_min_violating_even_root`,
   `stabilityThreshold_eq_sInf_violatingEvenRoots`).
4. Explicit benchmark and sharpness stage-triple witnesses (`strangBABTriples`,
   `doubleStrangTriples`, `jordanDefectTriples`).

## Main definitions

- `NumericalAnalysis.stabilityThreshold`: supremum of $z_0 \ge 0$ on which $K(z)$ is power-bounded
  over $[0, z_0)$.
- `NumericalAnalysis.polyStabilityBound`: supremum of $z_0 \ge 0$ on which $|p(z)| \le 1$ over
  $[0, z_0)$.
- `NumericalAnalysis.violatingEvenRoots`: interior roots of $\mathfrak{p}(z)^2 - 1$ in $(0, z^*)$
  of even multiplicity at which $(K_{01}(z), K_{10}(z)) \ne (0, 0)$.
- `NumericalAnalysis.strangBABTriples`: two-stage Strang $\mathrm{BAB}$ scheme with
  $z_* = z^* = 2$.
- `NumericalAnalysis.doubleStrangTriples`: three-stage double-Strang scheme with benign interior
  even-multiplicity root $z_1 = 2\sqrt{2} \in (0, 4)$ and $z_* = z^* = 4$.
- `NumericalAnalysis.jordanDefectTriples`: three-stage force-gradient scheme with Jordan-defective
  interior even-multiplicity root $z_1 = 2$ and strict gap $z_* = 2 < \sqrt{2 + 2\sqrt{5}} = z^*$.

## Main results

- `NumericalAnalysis.stabilityThreshold_le_polyStabilityBound`: universal inequality $z_* \le z^*$.
- `NumericalAnalysis.even_rootMultiplicity_of_nonpos_nhds`: even root multiplicity at local
  nonpositive extrema of real polynomials.
- `NumericalAnalysis.stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero`:
  optimality criterion $z_* = z^*$ when all interior even-multiplicity roots have vanishing
  off-diagonal transfer entries.
- `NumericalAnalysis.stabilityThreshold_eq_min_violating_even_root`,
  `NumericalAnalysis.stabilityThreshold_eq_sInf_violatingEvenRoots`: defect formula equating $z_*$
  to the smallest violating interior even-multiplicity root.
- `NumericalAnalysis.stabilityThreshold_strangBABTriples`,
  `NumericalAnalysis.doubleStrangTriples_benign_even_root`,
  `NumericalAnalysis.stabilityThreshold_doubleStrangTriples`,
  `NumericalAnalysis.jordanDefectTriples_two_mem_violatingEvenRoots`,
  `NumericalAnalysis.stabilityThreshold_jordanDefectTriples`,
  `NumericalAnalysis.not_isPowerBoundedMatrix_jordanDefectTriples_at_two`: exact values and
  Jordan-defect separation on the three canonical stage-triple witnesses.

## References

- S. Blanes, F. Casas, and A. Murua, linear stability threshold analysis for self-adjoint
  splitting and force-gradient integrators (universal bound $z_* \le z^*$, even-multiplicity
  Jordan-defect characterization of $z_*$, and double-Strang / force-gradient examples).
* Kevin Schäfers, Jacob Finkenrath, Michael Günther, Francesco Knechtli, *Numerical stability of
  force-gradient integrators and their Hessian-free variants in lattice QCD simulations*,
  arXiv:2506.08813 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Matrix

namespace NumericalAnalysis

/-! ### 1. Stability Thresholds $z_* \le z^*$ and Root-Multiplicity Characterization -/

section StabilityThresholds

/-- Linear stability threshold $z_*$ of a $2 \times 2$ real transfer-matrix family $K(z)$:
supremum of $z_0 \ge 0$ such that $K(z)$ is power-bounded for all $z \in [0, z_0)$. -/
@[expose] noncomputable def stabilityThreshold (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (K z) }

/-- Definitional unfolding of `stabilityThreshold`. -/
lemma stabilityThreshold_def (K : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    stabilityThreshold K =
      sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (K z) } := rfl

/-- Polynomial stability bound $z^*$ of a stability polynomial $p$: supremum of $z_0 \ge 0$ such
that $|p(z)| \le 1$ for all $z \in [0, z_0)$. -/
@[expose] noncomputable def polyStabilityBound (p : Polynomial ℝ) : ℝ :=
  sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 }

/-- Definitional unfolding of `polyStabilityBound`. -/
lemma polyStabilityBound_def (p : Polynomial ℝ) :
    polyStabilityBound p =
      sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 } := rfl

private lemma selfAdjoint_half_trace_eq {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) (z : ℝ) :
    (stabilityMatrix stages z 0 0 + stabilityMatrix stages z 1 1) / 2 =
      (stabilityPoly stages).eval z := by
  have hdiag := stabilityMatrixPoly_diag_eq hsym
  rw [stabilityMatrix_apply, stabilityMatrix_apply, hdiag.1, hdiag.2]
  ring

private lemma stabilitySet_subset_polyStabilitySet {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (stabilityMatrix stages z) } ⊆
      { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |(stabilityPoly stages).eval z| ≤ 1 } := by
  intro z₀ ⟨hz₀, hpb⟩
  refine ⟨hz₀, fun z hz ↦ ?_⟩
  have htr := selfAdjoint_half_trace_eq hsym z
  rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z)).mp (hpb z hz)
    with hlt | heq | heq
  · rw [htr] at hlt; exact le_of_lt hlt
  · rw [← htr, heq]; norm_num
  · rw [← htr, heq]; norm_num

private lemma eq_zero_of_eval_eq_zero_on_Ioo {q : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ z ∈ Set.Ioo a b, q.eval z = 0) : q = 0 := by
  by_contra hne
  have hfin : (q.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  have hsub_roots : Set.Ioo a b ⊆ (q.roots.toFinset : Set ℝ) := by
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot.def]
    exact h z hz
  exact (Set.Ioo_infinite hab) (hfin.subset hsub_roots)

private lemma bddAbove_polyStabilitySet_of_natDegree_pos {p : Polynomial ℝ} (hp : 0 < p.natDegree) :
    BddAbove { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 } := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp
  have htend := p.tendsto_norm_atTop hdeg tendsto_norm_atTop_atTop
  have hev : ∀ᶠ x : ℝ in Filter.atTop, 1 < |p.eval x| := by
    filter_upwards [htend.eventually (Filter.eventually_gt_atTop 1)] with x hx
    simpa [Real.norm_eq_abs] using hx
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max M 0, fun z₀ hz₀ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : max M 0 ∈ Set.Ico 0 z₀ := ⟨le_max_right M 0, hlt⟩
  have hle : |p.eval (max M 0)| ≤ 1 := hz₀.2 (max M 0) hmem
  have hgt : 1 < |p.eval (max M 0)| := hM (max M 0) (le_max_left M 0)
  linarith

/-- Universal inequality $z_* \le z^*$ between the transfer-matrix stability threshold and the
polynomial stability bound for every self-adjoint stage list. -/
theorem stabilityThreshold_le_polyStabilityBound {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    stabilityThreshold (stabilityMatrix stages) ≤ polyStabilityBound (stabilityPoly stages) := by
  rw [stabilityThreshold_def, polyStabilityBound_def]
  set SK : Set ℝ :=
    { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (stabilityMatrix stages z) }
  set Sp : Set ℝ :=
    { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |(stabilityPoly stages).eval z| ≤ 1 }
  have h0K : (0 : ℝ) ∈ SK := ⟨le_refl 0, by simp⟩
  have hsub : SK ⊆ Sp := stabilitySet_subset_polyStabilitySet hsym
  -- Step 1: if Sp is bounded above, monotonicity of sSup finishes immediately.
  by_cases hbdd : BddAbove Sp
  · exact csSup_le_csSup hbdd ⟨0, h0K⟩ hsub
  · -- Step 2: when Sp is unbounded above, deg p = 0 so p = 1 identically.
    rw [Real.sSup_of_not_bddAbove hbdd]
    by_cases hpos : ∃ z₀ ∈ SK, 0 < z₀
    · rcases hpos with ⟨z₀, hz₀_mem, hz₀_pos⟩
      have hdeg0 : (stabilityPoly stages).natDegree = 0 := by
        by_contra hne
        exact hbdd (bddAbove_polyStabilitySet_of_natDegree_pos (Nat.pos_of_ne_zero hne))
      have hp0 : (stabilityPoly stages).coeff 0 = 1 := stabilityPoly_coeff_zero hsym
      have hp_eq : stabilityPoly stages = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hp0, map_one]
      -- Step 3: z₀ > 0 in SK forces off-diagonal entries to vanish on (0, z₀), hence identically.
      have hvanish : ∀ z ∈ Set.Ioo 0 z₀,
          (stabilityMatrixPoly stages 0 1).eval z = 0 ∧
            (stabilityMatrixPoly stages 1 0).eval z = 0 := by
        intro z hz
        have hpb := hz₀_mem.2 z ⟨le_of_lt hz.1, hz.2⟩
        have htr := selfAdjoint_half_trace_eq hsym z
        rw [hp_eq, Polynomial.eval_one] at htr
        rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z)).mp hpb
          with hlt | heq | heq
        · rw [htr] at hlt; norm_num at hlt
        · exact ⟨by simpa [stabilityMatrix_apply] using congr_fun (congr_fun heq 0) 1,
            by simpa [stabilityMatrix_apply] using congr_fun (congr_fun heq 1) 0⟩
        · have h00 := congr_fun (congr_fun heq 0) 0
          have h11 := congr_fun (congr_fun heq 1) 1
          simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h00 h11
          linarith
      have hq01 : stabilityMatrixPoly stages 0 1 = 0 :=
        eq_zero_of_eval_eq_zero_on_Ioo hz₀_pos fun z hz ↦ (hvanish z hz).1
      have hq10 : stabilityMatrixPoly stages 1 0 = 0 :=
        eq_zero_of_eval_eq_zero_on_Ioo hz₀_pos fun z hz ↦ (hvanish z hz).2
      have hdiag := stabilityMatrixPoly_diag_eq hsym
      have hSK_eq : SK = Set.Ici 0 := by
        ext w
        simp only [SK, Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
        intro _ z _
        have hM1 : stabilityMatrix stages z = 1 := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;>
            simp [stabilityMatrix_apply, hdiag.1, hdiag.2, hp_eq, hq01, hq10]
        rw [hM1]
        exact (isPowerBoundedMatrix_iff_abs_lt_one_or (by simp)).mpr (Or.inr (Or.inl rfl))
      rw [hSK_eq, Real.sSup_of_not_bddAbove (not_bddAbove_Ici (a := (0 : ℝ)))]
    · push Not at hpos
      exact csSup_le ⟨0, h0K⟩ hpos

/-- If a nonzero real polynomial `f` is nonpositive on a neighborhood of `z`, then the root
multiplicity of `z` in `f` is even. -/
theorem even_rootMultiplicity_of_nonpos_nhds {f : Polynomial ℝ} (hf : f ≠ 0) {z : ℝ}
    (hnonpos : ∀ᶠ w in 𝓝 z, f.eval w ≤ 0) :
    Even (f.rootMultiplicity z) := by
  by_contra hodd_not
  have hodd : Odd (f.rootMultiplicity z) := Nat.not_even_iff_odd.mp hodd_not
  -- Step 1: factor f(X) = (X - z)^m * g(X) with m odd and g(z) ≠ 0.
  set m : ℕ := f.rootMultiplicity z
  set g : Polynomial ℝ := f /ₘ (Polynomial.X - Polynomial.C z) ^ m
  have hfac : (Polynomial.X - Polynomial.C z) ^ m * g = f :=
    f.pow_mul_divByMonic_rootMultiplicity_eq z
  have hg_ne : g.eval z ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z hf
  -- Step 2: evaluate on the left or right of z according to the sign of g(z) to force f(w) > 0.
  rcases lt_trichotomy (g.eval z) 0 with hg_neg | hg_eq | hg_pos
  · have hg_ev : ∀ᶠ w in 𝓝 z, g.eval w < 0 :=
      (g.continuous.tendsto z).eventually (Iio_mem_nhds hg_neg)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hnonpos.and hg_ev)
    let w : ℝ := z - δ / 2
    have hw_dist : dist w z < δ := by
      rw [Real.dist_eq]
      simp only [w, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]
      linarith
    obtain ⟨hf_le, hg_lt⟩ := hδ hw_dist
    have hval : f.eval w = (-(δ / 2)) ^ m * g.eval w := by
      have h := congr_arg (Polynomial.eval w) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, w] at h
      have hsub : z - δ / 2 - z = -(δ / 2) := by ring
      rw [hsub] at h
      exact h.symm
    have hpow_neg : (-(δ / 2)) ^ m < 0 := by
      rw [hodd.neg_pow]
      exact neg_lt_zero.mpr (pow_pos (half_pos hδ_pos) m)
    linarith [hf_le, hval, mul_pos_of_neg_of_neg hpow_neg hg_lt]
  · exact hg_ne hg_eq
  · have hg_ev : ∀ᶠ w in 𝓝 z, 0 < g.eval w :=
      (g.continuous.tendsto z).eventually (Ioi_mem_nhds hg_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hnonpos.and hg_ev)
    let w : ℝ := z + δ / 2
    have hw_dist : dist w z < δ := by
      rw [Real.dist_eq]
      simp only [w, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith
    obtain ⟨hf_le, hg_gt⟩ := hδ hw_dist
    have hval : f.eval w = (δ / 2) ^ m * g.eval w := by
      have h := congr_arg (Polynomial.eval w) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, w, add_sub_cancel_left] at h
      exact h.symm
    linarith [hf_le, hval, mul_pos (pow_pos (half_pos hδ_pos) m) hg_gt]

private lemma consistent_selfAdjoint_poly_props {stages : List (ℝ × ℝ × ℝ)}
    (hcons : IsConsistentStageTriples stages) (hsym : IsSelfAdjointStageTriples stages) :
    0 < polyStabilityBound (stabilityPoly stages) ∧
      BddAbove { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |(stabilityPoly stages).eval z| ≤ 1 } ∧
      (stabilityPoly stages) ^ 2 - 1 ≠ 0 ∧
      ∀ z ∈ Set.Icc 0 (polyStabilityBound (stabilityPoly stages)),
        |(stabilityPoly stages).eval z| ≤ 1 := by
  set p : Polynomial ℝ := stabilityPoly stages
  obtain ⟨hp0, hp2, _, _⟩ := stabilityPoly_consistent_coeffs hcons hsym
  have hp1 : p.coeff 1 = 0 := by simpa [p] using stabilityPoly_coeff_odd hsym 0
  -- Step 1: degree >= 2 gives boundedness of Sp and nonvanishing of p^2 - 1.
  have hdeg_pos : 0 < p.natDegree := by
    have h2 : 2 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hp2]; norm_num)
    omega
  have hbdd : BddAbove { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 } :=
    bddAbove_polyStabilitySet_of_natDegree_pos hdeg_pos
  have hf_ne : p ^ 2 - 1 ≠ 0 := by
    intro hzero
    have hc2 := congr_arg (fun q : Polynomial ℝ ↦ q.coeff 2) hzero
    have hanti : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have hp0' : p.coeff 0 = 1 := hp0
    have hp2' : p.coeff 2 = -(1 / 2) := hp2
    simp only [pow_two, Polynomial.coeff_sub, Polynomial.coeff_mul, hanti,
      Finset.sum_insert (by decide : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_pair (by decide : (1, 1) ≠ (2, 0)),
      hp0', hp1, hp2', Polynomial.coeff_one, Polynomial.coeff_zero] at hc2
    norm_num at hc2
  -- Step 2: 4th-order consistency expansion implies |p(z)| <= 1 on [0, delta), so 0 < z*.
  have hpos_bound : 0 < polyStabilityBound p := by
    obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp
      (stabilityPoly_sub_quadratic_isBigO hcons hsym)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hC_ev
    set C' : ℝ := max C 0
    have hC'_nonneg : 0 ≤ C' := le_max_right C 0
    let δ : ℝ := min (δ₁ / 2) (min (1 / 2) (1 / (4 * (C' + 1))))
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff]
      exact ⟨half_pos hδ₁_pos, by norm_num, by positivity⟩
    have hδ_mem : δ ∈ { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 } := by
      refine ⟨le_of_lt hδ_pos, fun z ⟨hz0, hz_lt⟩ ↦ ?_⟩
      have hz_d1 : dist z 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]
        have : δ ≤ δ₁ / 2 := min_le_left _ _
        linarith
      have hbig : |p.eval z - (1 - z ^ 2 / 2)| ≤ C * |z ^ 4| := by
        simpa [p, Real.norm_eq_abs] using hδ₁ hz_d1
      rw [abs_of_nonneg (pow_nonneg hz0 4)] at hbig
      have hbig' : |p.eval z - (1 - z ^ 2 / 2)| ≤ C' * z ^ 4 :=
        hbig.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hz0 4))
      have hz_half : z < 1 / 2 := lt_of_lt_of_le hz_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hz_c : z < 1 / (4 * (C' + 1)) :=
        lt_of_lt_of_le hz_lt ((min_le_right _ _).trans (min_le_right _ _))
      have hCz2 : C' * z ^ 2 ≤ 1 / 4 := by
        have h1 : z * (4 * (C' + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (le_of_lt hz_c)
        have h2 : z ^ 2 ≤ z := by nlinarith
        nlinarith
      have hCz4 : C' * z ^ 4 ≤ z ^ 2 / 4 := by
        calc
          C' * z ^ 4 = (C' * z ^ 2) * z ^ 2 := by ring
          _ ≤ (1 / 4) * z ^ 2 := mul_le_mul_of_nonneg_right hCz2 (sq_nonneg z)
          _ = z ^ 2 / 4 := by ring
      obtain ⟨hlow, hhigh⟩ := abs_le.mp hbig'
      have hz2_le : z ^ 2 ≤ 1 / 4 := by nlinarith
      rw [abs_le]
      constructor <;> linarith
    exact lt_of_lt_of_le hδ_pos (le_csSup hbdd hδ_mem)
  -- Step 3: continuity of p extends |p(z)| <= 1 to the closed interval [0, z*].
  have hIcc : ∀ z ∈ Set.Icc 0 (polyStabilityBound p), |p.eval z| ≤ 1 := by
    intro z ⟨hz0, hz_le⟩
    rcases eq_or_lt_of_le hz_le with rfl | hz_lt
    · by_contra hgt
      push Not at hgt
      have hev : ∀ᶠ w in 𝓝 (polyStabilityBound p), 1 < |p.eval w| :=
        (p.continuous.norm.tendsto _).eventually (Ioi_mem_nhds hgt)
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hev
      let w : ℝ := max 0 (polyStabilityBound p - ε / 2)
      have hw_lt : w < polyStabilityBound p := by
        simp only [w, max_lt_iff]
        exact ⟨hpos_bound, by linarith⟩
      have hw_dist : dist w (polyStabilityBound p) < ε := by
        rw [Real.dist_eq, abs_lt]
        simp only [w]
        constructor
        · have : polyStabilityBound p - ε / 2 ≤ max 0 (polyStabilityBound p - ε / 2) :=
            le_max_right _ _
          linarith
        · linarith
      obtain ⟨z₁, hz₁_mem, hw_lt_z₁⟩ := exists_lt_of_lt_csSup
        (s := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 })
        ⟨0, le_refl 0, by simp⟩ hw_lt
      have hw_le1 : |p.eval w| ≤ 1 := hz₁_mem.2 w ⟨le_max_left _ _, hw_lt_z₁⟩
      have hw_gt1 : 1 < |p.eval w| := hε hw_dist
      linarith
    · obtain ⟨z₁, hz₁_mem, hz_lt_z₁⟩ := exists_lt_of_lt_csSup
        (s := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 })
        ⟨0, le_refl 0, by simp⟩ hz_lt
      exact hz₁_mem.2 z ⟨hz0, hz_lt_z₁⟩
  exact ⟨hpos_bound, hbdd, hf_ne, hIcc⟩

/-- Interior roots of $\mathfrak{p}(z)^2 - 1$ in $(0, z^*)$ of even multiplicity where the
off-diagonal transfer entries do not both vanish ($K_{01}(z) \ne 0$ or $K_{10}(z) \ne 0$). -/
@[expose] noncomputable def violatingEvenRoots (stages : List (ℝ × ℝ × ℝ)) : Set ℝ :=
  { z : ℝ | z ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly stages)) ∧
    ((stabilityPoly stages) ^ 2 - 1).IsRoot z ∧
    Even (((stabilityPoly stages) ^ 2 - 1).rootMultiplicity z) ∧
    (stabilityMatrix stages z 0 1 ≠ 0 ∨ stabilityMatrix stages z 1 0 ≠ 0) }

/-- Definitional unfolding of `violatingEvenRoots`. -/
lemma violatingEvenRoots_def (stages : List (ℝ × ℝ × ℝ)) :
    violatingEvenRoots stages =
      { z : ℝ | z ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly stages)) ∧
        ((stabilityPoly stages) ^ 2 - 1).IsRoot z ∧
        Even (((stabilityPoly stages) ^ 2 - 1).rootMultiplicity z) ∧
        (stabilityMatrix stages z 0 1 ≠ 0 ∨ stabilityMatrix stages z 1 0 ≠ 0) } := rfl

private lemma powerBounded_at_zero (stages : List (ℝ × ℝ × ℝ)) :
    IsPowerBoundedMatrix (stabilityMatrix stages 0) := by
  rw [stabilityMatrix_zero stages]
  exact (isPowerBoundedMatrix_iff_abs_lt_one_or (by simp)).mpr (Or.inr (Or.inl rfl))

private lemma powerBounded_of_not_violating {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages)
    (hf_ne : (stabilityPoly stages) ^ 2 - 1 ≠ 0)
    (hIcc : ∀ z ∈ Set.Icc 0 (polyStabilityBound (stabilityPoly stages)),
      |(stabilityPoly stages).eval z| ≤ 1)
    {z : ℝ} (hz_mem : z ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly stages)))
    (hnot_viol : z ∉ violatingEvenRoots stages) :
    IsPowerBoundedMatrix (stabilityMatrix stages z) := by
  set p : Polynomial ℝ := stabilityPoly stages
  have hle1 : |p.eval z| ≤ 1 := hIcc z ⟨le_of_lt hz_mem.1, le_of_lt hz_mem.2⟩
  -- Step 1: if |p(z)| < 1, strict half-trace bound yields power-boundedness directly.
  rcases lt_or_eq_of_le hle1 with hlt1 | heq1
  · refine (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z)).mpr (Or.inl ?_)
    rw [selfAdjoint_half_trace_eq hsym z]
    exact hlt1
  · -- Step 2: when |p(z)| = 1 inside (0, z*), p^2 - 1 <= 0 nearby forces even multiplicity;
    -- excluding z from violatingEvenRoots kills both off-diagonal entries, yielding ±I₂.
    have hroot : (p ^ 2 - 1).IsRoot z := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
      have hsq : (p.eval z) ^ 2 = 1 := by
        have h := congr_arg (fun x : ℝ ↦ x ^ 2) heq1
        simpa [sq_abs] using h
      linarith
    have hnonpos : ∀ᶠ w in 𝓝 z, (p ^ 2 - 1).eval w ≤ 0 := by
      have hopen : Set.Ioo 0 (polyStabilityBound p) ∈ 𝓝 z := Ioo_mem_nhds hz_mem.1 hz_mem.2
      filter_upwards [hopen] with w hw
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
      have hw_le : |p.eval w| ≤ 1 := hIcc w ⟨le_of_lt hw.1, le_of_lt hw.2⟩
      have hw_sq : (p.eval w) ^ 2 ≤ 1 := by
        have h1 : |p.eval w| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (p.eval w)]
        rwa [sq_abs, one_pow] at h1
      linarith
    have heven : Even ((p ^ 2 - 1).rootMultiplicity z) :=
      even_rootMultiplicity_of_nonpos_nhds hf_ne hnonpos
    have hoff_zero : stabilityMatrix stages z 0 1 = 0 ∧ stabilityMatrix stages z 1 0 = 0 := by
      by_contra hnot
      push Not at hnot
      have hviol : z ∈ violatingEvenRoots stages := by
        refine ⟨hz_mem, hroot, heven, ?_⟩
        by_cases h01 : stabilityMatrix stages z 0 1 = 0
        · exact Or.inr (hnot h01)
        · exact Or.inl h01
      exact hnot_viol hviol
    have hdiag := stabilityMatrixPoly_diag_eq hsym
    have h01_eq : stabilityMatrix stages z 0 1 = 0 := hoff_zero.1
    have h10_eq : stabilityMatrix stages z 1 0 = 0 := hoff_zero.2
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1)).mp heq1 with hp1 | hm1
    · have hp1' : (stabilityPoly stages).eval z = 1 := hp1
      have hM1 : stabilityMatrix stages z = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j
        · simp [stabilityMatrix_apply, hdiag.1, hp1']
        · simpa [h01_eq]
        · simpa [h10_eq]
        · simp [stabilityMatrix_apply, hdiag.2, hp1']
      exact (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z)).mpr
        (Or.inr (Or.inl hM1))
    · have hm1' : (stabilityPoly stages).eval z = -1 := hm1
      have hMm1 : stabilityMatrix stages z = -1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j
        · simp [stabilityMatrix_apply, hdiag.1, hm1']
        · simpa [h01_eq]
        · simpa [h10_eq]
        · simp [stabilityMatrix_apply, hdiag.2, hm1']
      exact (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z)).mpr
        (Or.inr (Or.inr hMm1))

/-- Optimality criterion for the linear stability threshold (Proposition 2, first part, of
Blanes–Casas–Murua): if $K_{01}(z) = K_{10}(z) = 0$ at every interior zero $z \in (0, z^*)$ of
$\mathfrak{p}(z)^2 - 1$ having even multiplicity, then $z_* = z^*$. -/
theorem stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero
    {stages : List (ℝ × ℝ × ℝ)} (hcons : IsConsistentStageTriples stages)
    (hsym : IsSelfAdjointStageTriples stages)
    (hzero : ∀ z ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly stages)),
      ((stabilityPoly stages) ^ 2 - 1).IsRoot z →
      Even (((stabilityPoly stages) ^ 2 - 1).rootMultiplicity z) →
      stabilityMatrix stages z 0 1 = 0 ∧ stabilityMatrix stages z 1 0 = 0) :
    stabilityThreshold (stabilityMatrix stages) = polyStabilityBound (stabilityPoly stages) := by
  refine le_antisymm (stabilityThreshold_le_polyStabilityBound hsym) ?_
  obtain ⟨hpos_bound, hbdd_p, hf_ne, hIcc⟩ := consistent_selfAdjoint_poly_props hcons hsym
  have hempty : violatingEvenRoots stages = ∅ := by
    ext z
    simp only [violatingEvenRoots, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz hroot heven
    obtain ⟨h01, h10⟩ := hzero z hz hroot heven
    rintro (h | h) <;> exact h (by assumption)
  set SK : Set ℝ :=
    { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (stabilityMatrix stages z) }
  have hbdd_K : BddAbove SK := by
    rcases hbdd_p with ⟨M, hM⟩
    exact ⟨M, fun z₀ hz₀ ↦ hM (stabilitySet_subset_polyStabilitySet hsym hz₀)⟩
  have hmem_K : polyStabilityBound (stabilityPoly stages) ∈ SK := by
    refine ⟨le_of_lt hpos_bound, fun z ⟨hz0, hz_lt⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · exact powerBounded_at_zero stages
    · refine powerBounded_of_not_violating hsym hf_ne hIcc ⟨hz_pos, hz_lt⟩ ?_
      rw [hempty]
      simp
  exact le_csSup hbdd_K hmem_K

/-- Defect criterion for the linear stability threshold (Proposition 2, second part, of
Blanes–Casas–Murua): if there exists an interior zero of $\mathfrak{p}(z)^2 - 1$ in $(0, z^*)$ of
even multiplicity at which $(K_{01}(z), K_{10}(z)) \ne (0, 0)$, then $z_*$ equals the smallest
such root. -/
theorem stabilityThreshold_eq_min_violating_even_root
    {stages : List (ℝ × ℝ × ℝ)} (hcons : IsConsistentStageTriples stages)
    (hsym : IsSelfAdjointStageTriples stages)
    (hne : (violatingEvenRoots stages).Nonempty) :
    ∃ z₁ ∈ violatingEvenRoots stages,
      (∀ z ∈ violatingEvenRoots stages, z₁ ≤ z) ∧
      stabilityThreshold (stabilityMatrix stages) = z₁ := by
  obtain ⟨_, _, hf_ne, hIcc⟩ := consistent_selfAdjoint_poly_props hcons hsym
  -- Step 1: extract the minimum z₁ of the nonempty finite set of violating roots.
  have hfin : (violatingEvenRoots stages).Finite := by
    have hroots : (((stabilityPoly stages) ^ 2 - 1).roots.toFinset : Set ℝ).Finite :=
      Finset.finite_toSet _
    refine hroots.subset fun z hz ↦ ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf_ne]
    exact hz.2.1
  let S_fin : Finset ℝ := hfin.toFinset
  have hne_fin : S_fin.Nonempty := hfin.toFinset_nonempty.mpr hne
  let z₁ : ℝ := S_fin.min' hne_fin
  have hz₁_mem : z₁ ∈ violatingEvenRoots stages :=
    hfin.mem_toFinset.mp (Finset.min'_mem S_fin hne_fin)
  have hz₁_min : ∀ z ∈ violatingEvenRoots stages, z₁ ≤ z :=
    fun z hz ↦ Finset.min'_le S_fin z (hfin.mem_toFinset.mpr hz)
  -- Step 2: K(z₁) is not power-bounded, giving z_* <= z₁.
  have hnot_pb : ¬ IsPowerBoundedMatrix (stabilityMatrix stages z₁) := by
    intro hpb
    have htr := selfAdjoint_half_trace_eq hsym z₁
    have hroot := hz₁_mem.2.1
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
      at hroot
    rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix stages z₁)).mp hpb
      with hlt | heq | heq
    · rw [htr] at hlt
      have hsq : ((stabilityPoly stages).eval z₁) ^ 2 < 1 := by
        have h1 : |(stabilityPoly stages).eval z₁| ^ 2 < 1 ^ 2 := by
          nlinarith [abs_nonneg ((stabilityPoly stages).eval z₁)]
        rwa [sq_abs, one_pow] at h1
      linarith
    · rcases hz₁_mem.2.2.2 with h01 | h10
      · exact h01 (by simpa using congr_fun (congr_fun heq 0) 1)
      · exact h10 (by simpa using congr_fun (congr_fun heq 1) 0)
    · rcases hz₁_mem.2.2.2 with h01 | h10
      · exact h01 (by simpa using congr_fun (congr_fun heq 0) 1)
      · exact h10 (by simpa using congr_fun (congr_fun heq 1) 0)
  set SK : Set ℝ :=
    { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (stabilityMatrix stages z) }
  have hub_K : ∀ z₀ ∈ SK, z₀ ≤ z₁ := by
    intro z₀ hz₀
    by_contra hgt
    push Not at hgt
    exact hnot_pb (hz₀.2 z₁ ⟨le_of_lt hz₁_mem.1.1, hgt⟩)
  -- Step 3: minimality of z₁ guarantees power-boundedness on [0, z₁), giving z₁ <= z_*.
  have hmem_K : z₁ ∈ SK := by
    refine ⟨le_of_lt hz₁_mem.1.1, fun z ⟨hz0, hz_lt⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · exact powerBounded_at_zero stages
    · refine powerBounded_of_not_violating hsym hf_ne hIcc
        ⟨hz_pos, lt_trans hz_lt hz₁_mem.1.2⟩ fun hviol ↦ ?_
      linarith [hz₁_min z hviol]
  refine ⟨z₁, hz₁_mem, hz₁_min, le_antisymm ?_ ?_⟩
  · exact csSup_le ⟨0, le_refl 0, by simp⟩ hub_K
  · exact le_csSup ⟨z₁, hub_K⟩ hmem_K

/-- Infimum formulation of `stabilityThreshold_eq_min_violating_even_root`. -/
theorem stabilityThreshold_eq_sInf_violatingEvenRoots
    {stages : List (ℝ × ℝ × ℝ)} (hcons : IsConsistentStageTriples stages)
    (hsym : IsSelfAdjointStageTriples stages)
    (hne : (violatingEvenRoots stages).Nonempty) :
    stabilityThreshold (stabilityMatrix stages) = sInf (violatingEvenRoots stages) := by
  obtain ⟨z₁, hz₁_mem, hz₁_min, hthresh⟩ :=
    stabilityThreshold_eq_min_violating_even_root hcons hsym hne
  have hbdd : BddBelow (violatingEvenRoots stages) := ⟨0, fun z hz ↦ le_of_lt hz.1.1⟩
  have heq : sInf (violatingEvenRoots stages) = z₁ :=
    le_antisymm (csInf_le hbdd hz₁_mem) (le_csInf hne hz₁_min)
  exact hthresh.trans heq.symm

end StabilityThresholds

/-! ### 2. Canonical Strang, Double-Strang, and Jordan-Defect Sharpness Witnesses -/

section SharpnessWitnesses

private lemma polyStabilityBound_eq_of_mem_of_gt {p : Polynomial ℝ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR_le : ∀ z ∈ Set.Ico 0 R, |p.eval z| ≤ 1)
    (hgt : ∀ z₀ : ℝ, R < z₀ → ∃ w ∈ Set.Ico 0 z₀, 1 < |p.eval w|) :
    polyStabilityBound p = R := by
  rw [polyStabilityBound_def]
  set S : Set ℝ := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 }
  have hR_mem : R ∈ S := ⟨hR0, hR_le⟩
  have hub : ∀ z₀ ∈ S, z₀ ≤ R := by
    intro z₀ hz₀
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw_mem, hw_gt⟩ := hgt z₀ hlt
    exact absurd hw_gt (not_lt.mpr (hz₀.2 w hw_mem))
  exact le_antisymm (csSup_le ⟨0, le_refl 0, by simp⟩ hub) (le_csSup ⟨R, hub⟩ hR_mem)

private lemma rootMultiplicity_eq_two_of_factor {f q : Polynomial ℝ} {z : ℝ}
    (hfac : f = (Polynomial.X - Polynomial.C z) ^ 2 * q) (hq : q.eval z ≠ 0) :
    f.rootMultiplicity z = 2 ∧ f.IsRoot z := by
  have hq_ne : q ≠ 0 := fun h ↦ hq (by simp [h])
  have hmult : f.rootMultiplicity z = 2 := by
    rw [hfac, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow hq_ne,
      Polynomial.rootMultiplicity_eq_zero hq, zero_add]
  have hroot : f.IsRoot z := by
    rw [← Polynomial.rootMultiplicity_pos (fun h ↦ by simp [h] at hmult), hmult]
    norm_num
  exact ⟨hmult, hroot⟩

/-- Two-stage Strang $\mathrm{BAB}$ (velocity-Verlet) stage triples
$[(0, 1/2, 0), (1, 1/2, 0)]$. -/
@[expose] noncomputable def strangBABTriples : List (ℝ × ℝ × ℝ) :=
  [(0, 1 / 2, 0), (1, 1 / 2, 0)]

/-- Definitional unfolding of `strangBABTriples`. -/
lemma strangBABTriples_def :
    strangBABTriples = [(0, 1 / 2, 0), (1, 1 / 2, 0)] := rfl

/-- First-order consistency of `strangBABTriples`. -/
lemma strangBABTriples_consistent : IsConsistentStageTriples strangBABTriples := by
  simp only [strangBABTriples, isConsistentStageTriples_iff, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  norm_num

/-- Velocity symmetry of `strangBABTriples`. -/
lemma strangBABTriples_velocitySymmetric : IsVelocitySymmetricTriples strangBABTriples := by
  rw [strangBABTriples_def, isVelocitySymmetricTriples_cons]
  simp

/-- Self-adjointness of `strangBABTriples`. -/
lemma strangBABTriples_selfAdjoint : IsSelfAdjointStageTriples strangBABTriples :=
  Or.inl strangBABTriples_velocitySymmetric

/-- Explicit polynomial transfer matrix of `strangBABTriples`. -/
lemma stabilityMatrixPoly_strangBABTriples :
    stabilityMatrixPoly strangBABTriples =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 else Polynomial.X)
        else
          (if j = 0 then -Polynomial.X + (1 / 4 : ℝ) • Polynomial.X ^ 3
           else 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    refine Polynomial.funext fun x ↦ ?_ <;>
    simp [strangBABTriples, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
      stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Explicit stability polynomial $1 - \frac{1}{2} X^2$ of `strangBABTriples`. -/
lemma stabilityPoly_strangBABTriples :
    stabilityPoly strangBABTriples = 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 := by
  rw [← (stabilityMatrixPoly_diag_eq strangBABTriples_selfAdjoint).1,
    stabilityMatrixPoly_strangBABTriples]
  simp

/-- Polynomial stability bound $z^* = 2$ for `strangBABTriples`. -/
lemma polyStabilityBound_strangBABTriples :
    polyStabilityBound (stabilityPoly strangBABTriples) = 2 := by
  rw [stabilityPoly_strangBABTriples]
  set p : Polynomial ℝ := 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2
  have hp_eval : ∀ z : ℝ, p.eval z = 1 - z ^ 2 / 2 := by
    intro z
    simp only [p, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_smul,
      Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
    ring
  refine polyStabilityBound_eq_of_mem_of_gt (by norm_num) (fun z ⟨hz0, hz2⟩ ↦ ?_)
    (fun z₀ hz₀ ↦ ?_)
  · rw [hp_eval, abs_le]
    constructor <;> nlinarith
  · let w : ℝ := (2 + z₀) / 2
    refine ⟨w, ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩, ?_⟩
    rw [hp_eval, lt_abs]
    right
    dsimp only [w]
    nlinarith

/-- Absence of violating interior even-multiplicity roots for `strangBABTriples`. -/
lemma violatingEvenRoots_strangBABTriples : violatingEvenRoots strangBABTriples = ∅ := by
  ext z
  rw [violatingEvenRoots_def, polyStabilityBound_strangBABTriples, stabilityPoly_strangBABTriples]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Polynomial.IsRoot.def, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro ⟨hz0, hz2⟩ hroot _ _
  have hfac : z ^ 2 * (z ^ 2 - 4) = 0 := by linear_combination 4 * hroot
  rcases mul_eq_zero.mp hfac with hz0' | h4 <;> nlinarith

/-- Exact linear stability threshold $z_* = 2$ for `strangBABTriples`. -/
theorem stabilityThreshold_strangBABTriples :
    stabilityThreshold (stabilityMatrix strangBABTriples) = 2 := by
  rw [stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero
      strangBABTriples_consistent strangBABTriples_selfAdjoint,
    polyStabilityBound_strangBABTriples]
  intro z hz hroot heven
  exfalso
  have hmem : z ∈ violatingEvenRoots strangBABTriples := by
    refine ⟨hz, hroot, heven, ?_⟩
    rw [polyStabilityBound_strangBABTriples] at hz
    rw [Polynomial.IsRoot.def, stabilityPoly_strangBABTriples] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_smul,
      Polynomial.eval_X, smul_eq_mul] at hroot
    have hfac : z ^ 2 * (z ^ 2 - 4) = 0 := by linear_combination 4 * hroot
    rcases mul_eq_zero.mp hfac with hz0' | h4 <;> nlinarith [hz.1, hz.2]
  rw [violatingEvenRoots_strangBABTriples] at hmem
  exact absurd hmem (by simp)

/-- Three-stage double-Strang stage triples
$[(0, 1/4, 0), (1/2, 1/2, 0), (1/2, 1/4, 0)]$, representing two half-steps of Strang $\mathrm{BAB}$
and exhibiting a benign interior root $z_1 = 2\sqrt{2} \in (0, 4)$ of even multiplicity where
$K_{01}(z_1) = K_{10}(z_1) = 0$. -/
@[expose] noncomputable def doubleStrangTriples : List (ℝ × ℝ × ℝ) :=
  [(0, 1 / 4, 0), (1 / 2, 1 / 2, 0), (1 / 2, 1 / 4, 0)]

/-- Definitional unfolding of `doubleStrangTriples`. -/
lemma doubleStrangTriples_def :
    doubleStrangTriples = [(0, 1 / 4, 0), (1 / 2, 1 / 2, 0), (1 / 2, 1 / 4, 0)] := rfl

/-- First-order consistency of `doubleStrangTriples`. -/
lemma doubleStrangTriples_consistent : IsConsistentStageTriples doubleStrangTriples := by
  simp only [doubleStrangTriples, isConsistentStageTriples_iff, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  norm_num

/-- Velocity symmetry of `doubleStrangTriples`. -/
lemma doubleStrangTriples_velocitySymmetric : IsVelocitySymmetricTriples doubleStrangTriples := by
  rw [doubleStrangTriples_def, isVelocitySymmetricTriples_cons]
  simp

/-- Self-adjointness of `doubleStrangTriples`. -/
lemma doubleStrangTriples_selfAdjoint : IsSelfAdjointStageTriples doubleStrangTriples :=
  Or.inl doubleStrangTriples_velocitySymmetric

/-- Explicit polynomial transfer matrix of `doubleStrangTriples`. -/
lemma stabilityMatrixPoly_doubleStrangTriples :
    stabilityMatrixPoly doubleStrangTriples =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 32 : ℝ) • Polynomial.X ^ 4
           else Polynomial.X - (1 / 8 : ℝ) • Polynomial.X ^ 3)
        else
          (if j = 0 then
            -Polynomial.X + (3 / 16 : ℝ) • Polynomial.X ^ 3 - (1 / 128 : ℝ) • Polynomial.X ^ 5
           else 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 32 : ℝ) • Polynomial.X ^ 4) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    refine Polynomial.funext fun x ↦ ?_ <;>
    simp [doubleStrangTriples, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
      stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Explicit stability polynomial $1 - \frac{1}{2} X^2 + \frac{1}{32} X^4$ of
`doubleStrangTriples`. -/
lemma stabilityPoly_doubleStrangTriples :
    stabilityPoly doubleStrangTriples =
      1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 32 : ℝ) • Polynomial.X ^ 4 := by
  rw [← (stabilityMatrixPoly_diag_eq doubleStrangTriples_selfAdjoint).1,
    stabilityMatrixPoly_doubleStrangTriples]
  simp

/-- Polynomial stability bound $z^* = 4$ for `doubleStrangTriples`. -/
lemma polyStabilityBound_doubleStrangTriples :
    polyStabilityBound (stabilityPoly doubleStrangTriples) = 4 := by
  rw [stabilityPoly_doubleStrangTriples]
  set p : Polynomial ℝ := 1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 + (1 / 32 : ℝ) • Polynomial.X ^ 4
  have hp_eval : ∀ z : ℝ, p.eval z = 1 - z ^ 2 / 2 + z ^ 4 / 32 := by
    intro z
    simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
    ring
  refine polyStabilityBound_eq_of_mem_of_gt (by norm_num) (fun z ⟨hz0, hz4⟩ ↦ ?_)
    (fun z₀ hz₀ ↦ ?_)
  · rw [hp_eval, abs_le]
    have hz2 : 0 ≤ z ^ 2 ∧ z ^ 2 ≤ 16 := ⟨sq_nonneg z, by nlinarith⟩
    constructor
    · have : 0 ≤ (z ^ 2 - 8) ^ 2 := sq_nonneg _
      linarith
    · have : z ^ 2 * (z ^ 2 - 16) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz2.1 (by linarith)
      linarith
  · let w : ℝ := (4 + z₀) / 2
    refine ⟨w, ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩, ?_⟩
    rw [hp_eval, lt_abs]
    left
    have hw_gt4 : 4 < w := by dsimp only [w]; linarith
    have hw2_gt : 16 < w ^ 2 := by nlinarith
    have hpos : 0 < w ^ 2 * (w ^ 2 - 16) := mul_pos (by positivity) (by linarith)
    linarith

/-- Benign interior root $z_1 = 2\sqrt{2} \in (0, 4)$ of multiplicity $2$ for
`doubleStrangTriples`, where both off-diagonal transfer entries vanish. -/
lemma doubleStrangTriples_benign_even_root :
    2 * Real.sqrt 2 ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly doubleStrangTriples)) ∧
      ((stabilityPoly doubleStrangTriples) ^ 2 - 1).IsRoot (2 * Real.sqrt 2) ∧
      ((stabilityPoly doubleStrangTriples) ^ 2 - 1).rootMultiplicity (2 * Real.sqrt 2) = 2 ∧
      stabilityMatrix doubleStrangTriples (2 * Real.sqrt 2) 0 1 = 0 ∧
      stabilityMatrix doubleStrangTriples (2 * Real.sqrt 2) 1 0 = 0 := by
  set z₁ : ℝ := 2 * Real.sqrt 2
  have hz₁_sq : z₁ ^ 2 = 8 := by
    dsimp only [z₁]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hz₁_pos : 0 < z₁ := by positivity
  have hz₁_lt4 : z₁ < 4 := by
    have hsq : z₁ ^ 2 < 4 ^ 2 := by rw [hz₁_sq]; norm_num
    nlinarith [hsq]
  have hz₁_Ioo : z₁ ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly doubleStrangTriples)) := by
    rw [polyStabilityBound_doubleStrangTriples]
    exact ⟨hz₁_pos, hz₁_lt4⟩
  set f : Polynomial ℝ := (stabilityPoly doubleStrangTriples) ^ 2 - 1
  set q : Polynomial ℝ :=
    (1 / 1024 : ℝ) • Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 16) *
      (Polynomial.X + Polynomial.C z₁) ^ 2
  have hf_fac : f = (Polynomial.X - Polynomial.C z₁) ^ 2 * q := by
    rw [show f = (stabilityPoly doubleStrangTriples) ^ 2 - 1 from rfl,
      stabilityPoly_doubleStrangTriples]
    refine Polynomial.funext fun x ↦ ?_
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_smul, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_C, smul_eq_mul]
    have hsq_diff : (x - z₁) ^ 2 * (x + z₁) ^ 2 = (x ^ 2 - 8) ^ 2 := by
      calc
        (x - z₁) ^ 2 * (x + z₁) ^ 2 = (x ^ 2 - z₁ ^ 2) ^ 2 := by ring
        _ = (x ^ 2 - 8) ^ 2 := by rw [hz₁_sq]
    calc
      (1 - 1 / 2 * x ^ 2 + 1 / 32 * x ^ 4) ^ 2 - 1
        = (x ^ 2 - 8) ^ 2 * (1 / 1024 * x ^ 2 * (x ^ 2 - 16)) := by ring
      _ = ((x - z₁) ^ 2 * (x + z₁) ^ 2) * (1 / 1024 * x ^ 2 * (x ^ 2 - 16)) := by rw [hsq_diff]
      _ = (x - z₁) ^ 2 * (1 / 1024 * x ^ 2 * (x ^ 2 - 16) * (x + z₁) ^ 2) := by ring
  have hq_eval : q.eval z₁ ≠ 0 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_add,
      Polynomial.eval_C, smul_eq_mul, hz₁_sq]
    have h2z : z₁ + z₁ = 2 * z₁ := by ring
    rw [h2z, mul_pow, hz₁_sq]
    norm_num
  obtain ⟨hmult, hroot⟩ := rootMultiplicity_eq_two_of_factor hf_fac hq_eval
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have h01 : stabilityMatrix doubleStrangTriples z₁ 0 1 = 0 := by
    rw [stabilityMatrix_apply, stabilityMatrixPoly_doubleStrangTriples]
    simp only [Matrix.of_apply, ↓reduceIte, h10_ne, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_smul, Polynomial.eval_pow, smul_eq_mul]
    have hpow3 : z₁ ^ 3 = z₁ * z₁ ^ 2 := by ring
    rw [hpow3, hz₁_sq]
    ring
  have h10 : stabilityMatrix doubleStrangTriples z₁ 1 0 = 0 := by
    rw [stabilityMatrix_apply, stabilityMatrixPoly_doubleStrangTriples]
    simp only [Matrix.of_apply, ↓reduceIte, h10_ne, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_smul, Polynomial.eval_pow,
      smul_eq_mul]
    have hpow3 : z₁ ^ 3 = z₁ * z₁ ^ 2 := by ring
    have hpow5 : z₁ ^ 5 = z₁ * (z₁ ^ 2) ^ 2 := by ring
    rw [hpow3, hpow5, hz₁_sq]
    ring
  exact ⟨hz₁_Ioo, hroot, hmult, h01, h10⟩

/-- Absence of violating interior even-multiplicity roots for `doubleStrangTriples`. -/
lemma violatingEvenRoots_doubleStrangTriples : violatingEvenRoots doubleStrangTriples = ∅ := by
  ext z
  rw [violatingEvenRoots_def, polyStabilityBound_doubleStrangTriples,
    stabilityPoly_doubleStrangTriples]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro ⟨hz0, hz4⟩ hroot _
  have hfac : z ^ 2 * (z ^ 2 - 16) * (z ^ 2 - 8) ^ 2 = 0 := by linear_combination 1024 * hroot
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0.ne'
  have hz16_ne : z ^ 2 - 16 ≠ 0 := by nlinarith
  have hz8 : z ^ 2 = 8 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h16
      · exact absurd h0 hz2_ne
      · exact absurd h16 hz16_ne
    · nlinarith
  have hz_eq : z = 2 * Real.sqrt 2 := by
    have hsq : z ^ 2 = (2 * Real.sqrt 2) ^ 2 := by
      rw [hz8, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  subst hz_eq
  obtain ⟨_, _, _, h01, h10⟩ := doubleStrangTriples_benign_even_root
  rintro (h | h)
  · exact h h01
  · exact h h10

/-- Exact linear stability threshold $z_* = 4$ for `doubleStrangTriples`. -/
theorem stabilityThreshold_doubleStrangTriples :
    stabilityThreshold (stabilityMatrix doubleStrangTriples) = 4 := by
  rw [stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero
      doubleStrangTriples_consistent doubleStrangTriples_selfAdjoint,
    polyStabilityBound_doubleStrangTriples]
  intro z hz hroot heven
  by_contra hnot
  push Not at hnot
  have hmem : z ∈ violatingEvenRoots doubleStrangTriples := by
    refine ⟨hz, hroot, heven, ?_⟩
    by_cases h01 : stabilityMatrix doubleStrangTriples z 0 1 = 0
    · exact Or.inr (hnot h01)
    · exact Or.inl h01
  rw [violatingEvenRoots_doubleStrangTriples] at hmem
  exact absurd hmem (by simp)

/-- Three-stage force-gradient stage triples
$[(0, -1/2, 0), (1/2, 2, 1/8), (1/2, -1/2, 0)]$, providing a sharpness witness with a
Jordan-defective interior even-multiplicity root $z_1 = 2 \in (0, \sqrt{2 + 2\sqrt{5}})$ where
$K_{01}(2) = 0$ but $K_{10}(2) = -4 \ne 0$, strictly separating
$z_* = 2 < \sqrt{2 + 2\sqrt{5}} = z^*$. -/
@[expose] noncomputable def jordanDefectTriples : List (ℝ × ℝ × ℝ) :=
  [(0, -1 / 2, 0), (1 / 2, 2, 1 / 8), (1 / 2, -1 / 2, 0)]

/-- Definitional unfolding of `jordanDefectTriples`. -/
lemma jordanDefectTriples_def :
    jordanDefectTriples = [(0, -1 / 2, 0), (1 / 2, 2, 1 / 8), (1 / 2, -1 / 2, 0)] := rfl

/-- First-order consistency of `jordanDefectTriples`. -/
lemma jordanDefectTriples_consistent : IsConsistentStageTriples jordanDefectTriples := by
  simp only [jordanDefectTriples, isConsistentStageTriples_iff, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  norm_num

/-- Velocity symmetry of `jordanDefectTriples`. -/
lemma jordanDefectTriples_velocitySymmetric : IsVelocitySymmetricTriples jordanDefectTriples := by
  rw [jordanDefectTriples_def, isVelocitySymmetricTriples_cons]
  simp

/-- Self-adjointness of `jordanDefectTriples`. -/
lemma jordanDefectTriples_selfAdjoint : IsSelfAdjointStageTriples jordanDefectTriples :=
  Or.inl jordanDefectTriples_velocitySymmetric

/-- Explicit polynomial transfer matrix of `jordanDefectTriples`. -/
lemma stabilityMatrixPoly_jordanDefectTriples :
    stabilityMatrixPoly jordanDefectTriples =
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then
            1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 8 : ℝ) • Polynomial.X ^ 4 +
              (1 / 32 : ℝ) • Polynomial.X ^ 6
           else Polynomial.X - (1 / 2 : ℝ) • Polynomial.X ^ 3 + (1 / 16 : ℝ) • Polynomial.X ^ 5)
        else
          (if j = 0 then
            -Polynomial.X - (1 / 2 : ℝ) • Polynomial.X ^ 3 + (1 / 64 : ℝ) • Polynomial.X ^ 7
           else
            1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 8 : ℝ) • Polynomial.X ^ 4 +
              (1 / 32 : ℝ) • Polynomial.X ^ 6) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    refine Polynomial.funext fun x ↦ ?_ <;>
    simp [jordanDefectTriples, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
      stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Explicit stability polynomial $1 - \frac{1}{2} X^2 - \frac{1}{8} X^4 + \frac{1}{32} X^6$
of `jordanDefectTriples`. -/
lemma stabilityPoly_jordanDefectTriples :
    stabilityPoly jordanDefectTriples =
      1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 8 : ℝ) • Polynomial.X ^ 4 +
        (1 / 32 : ℝ) • Polynomial.X ^ 6 := by
  rw [← (stabilityMatrixPoly_diag_eq jordanDefectTriples_selfAdjoint).1,
    stabilityMatrixPoly_jordanDefectTriples]
  simp

/-- Polynomial stability bound $z^* = \sqrt{2 + 2\sqrt{5}}$ for `jordanDefectTriples`. -/
lemma polyStabilityBound_jordanDefectTriples :
    polyStabilityBound (stabilityPoly jordanDefectTriples) = Real.sqrt (2 + 2 * Real.sqrt 5) := by
  rw [stabilityPoly_jordanDefectTriples]
  set R : ℝ := Real.sqrt (2 + 2 * Real.sqrt 5)
  set p : Polynomial ℝ :=
    1 - (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 8 : ℝ) • Polynomial.X ^ 4 +
      (1 / 32 : ℝ) • Polynomial.X ^ 6
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = 2 + 2 * Real.sqrt 5 := Real.sq_sqrt (by positivity)
  have hR_sub : (R ^ 2 - 2) ^ 2 = 20 := by
    rw [hR2]
    ring_nf
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hp_eval : ∀ z : ℝ, p.eval z = 1 - z ^ 2 / 2 - z ^ 4 / 8 + z ^ 6 / 32 := by
    intro z
    simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
    ring
  refine polyStabilityBound_eq_of_mem_of_gt (le_of_lt hR_pos) (fun z ⟨hz0, hzR⟩ ↦ ?_)
    (fun z₀ hz₀ ↦ ?_)
  · rw [hp_eval, abs_le]
    have hz2_lt : z ^ 2 < R ^ 2 := by nlinarith
    have hlow_fac : 0 ≤ (z ^ 2 - 4) ^ 2 * (z ^ 2 + 4) := by positivity
    have hsub_le : (z ^ 2 - 2) ^ 2 ≤ 20 := by
      have h1 : z ^ 2 - 2 < R ^ 2 - 2 := by linarith [hz2_lt]
      have h2 : -(R ^ 2 - 2) ≤ z ^ 2 - 2 := by rw [hR2]; nlinarith [sq_nonneg z]
      have h3 : (z ^ 2 - 2) ^ 2 ≤ (R ^ 2 - 2) ^ 2 := by nlinarith [h1, h2]
      linarith [h3, hR_sub]
    have hhigh_fac : z ^ 2 * ((z ^ 2 - 2) ^ 2 - 20) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) (by linarith)
    constructor <;> linarith
  · let w : ℝ := (R + z₀) / 2
    have hw_pos : 0 < w := by dsimp only [w]; linarith
    refine ⟨w, ⟨le_of_lt hw_pos, by dsimp only [w]; linarith⟩, ?_⟩
    rw [hp_eval, lt_abs]
    left
    have hw_gtR : R < w := by dsimp only [w]; linarith
    have hw2_gt : R ^ 2 < w ^ 2 := by nlinarith
    have hR2_gt2 : 2 < R ^ 2 := by
      rw [hR2]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
    have hsub_gt : 20 < (w ^ 2 - 2) ^ 2 := by
      have hsq_gt : (R ^ 2 - 2) ^ 2 < (w ^ 2 - 2) ^ 2 := by nlinarith [hw2_gt, hR2_gt2]
      linarith [hsq_gt, hR_sub]
    have hpos : 0 < w ^ 2 * ((w ^ 2 - 2) ^ 2 - 20) := mul_pos (pow_pos hw_pos 2) (by linarith)
    linarith

/-- Witness showing that $z_1 = 2$ belongs to `violatingEvenRoots jordanDefectTriples` with root
multiplicity $2$, $K_{01}(2) = 0$, and $K_{10}(2) = -4$. -/
lemma jordanDefectTriples_two_mem_violatingEvenRoots :
    (2 : ℝ) ∈ violatingEvenRoots jordanDefectTriples ∧
      ((stabilityPoly jordanDefectTriples) ^ 2 - 1).rootMultiplicity 2 = 2 ∧
      stabilityMatrix jordanDefectTriples 2 0 1 = 0 ∧
      stabilityMatrix jordanDefectTriples 2 1 0 = -4 := by
  have hsqrt5_gt1 : 1 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h2_lt_R : (2 : ℝ) < polyStabilityBound (stabilityPoly jordanDefectTriples) := by
    rw [polyStabilityBound_jordanDefectTriples, Real.lt_sqrt (by norm_num)]
    linarith
  set f : Polynomial ℝ := (stabilityPoly jordanDefectTriples) ^ 2 - 1
  set q : Polynomial ℝ :=
    (1 / 1024 : ℝ) • Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C 2) ^ 2 *
      (Polynomial.X ^ 2 + 4) * (Polynomial.X ^ 4 - 4 • Polynomial.X ^ 2 - 16)
  have hf_fac : f = (Polynomial.X - Polynomial.C 2) ^ 2 * q := by
    rw [show f = (stabilityPoly jordanDefectTriples) ^ 2 - 1 from rfl,
      stabilityPoly_jordanDefectTriples]
    refine Polynomial.funext fun x ↦ ?_
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_smul, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_C, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hq_eval : q.eval 2 ≠ 0 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_ofNat,
      Polynomial.eval_sub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    norm_num
  obtain ⟨hmult, hroot⟩ := rootMultiplicity_eq_two_of_factor hf_fac hq_eval
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have h01 : stabilityMatrix jordanDefectTriples 2 0 1 = 0 := by
    rw [stabilityMatrix_apply, stabilityMatrixPoly_jordanDefectTriples]
    simp only [Matrix.of_apply, ↓reduceIte, h10_ne, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_smul, Polynomial.eval_pow, smul_eq_mul]
    norm_num
  have h10 : stabilityMatrix jordanDefectTriples 2 1 0 = -4 := by
    rw [stabilityMatrix_apply, stabilityMatrixPoly_jordanDefectTriples]
    simp only [Matrix.of_apply, ↓reduceIte, h10_ne, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_smul, Polynomial.eval_pow,
      smul_eq_mul]
    norm_num
  refine ⟨⟨⟨by norm_num, h2_lt_R⟩, hroot, ?_, Or.inr (by rw [h10]; norm_num)⟩, hmult, h01, h10⟩
  rw [hmult]
  decide

/-- Exact identification `violatingEvenRoots jordanDefectTriples = {2}`. -/
lemma violatingEvenRoots_jordanDefectTriples : violatingEvenRoots jordanDefectTriples = {2} := by
  ext z
  constructor
  · intro hz
    rw [Set.mem_singleton_iff]
    have hz_Ioo := hz.1
    rw [polyStabilityBound_jordanDefectTriples] at hz_Ioo
    have hroot := hz.2.1
    rw [Polynomial.IsRoot.def, stabilityPoly_jordanDefectTriples] at hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul] at hroot
    have hfac : z ^ 2 * (z ^ 2 - 4) ^ 2 * (z ^ 2 + 4) * ((z ^ 2 - 2) ^ 2 - 20) = 0 := by
      linear_combination 1024 * hroot
    have hz2_lt : z ^ 2 < 2 + 2 * Real.sqrt 5 := by
      have hsq : z ^ 2 < (Real.sqrt (2 + 2 * Real.sqrt 5)) ^ 2 := by
        nlinarith [hz_Ioo.1, hz_Ioo.2, Real.sqrt_pos.mpr
          (by positivity : 0 < 2 + 2 * Real.sqrt 5)]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hquad_neg : (z ^ 2 - 2) ^ 2 - 20 < 0 := by
      have hsqrt5_gt1 : 1 < Real.sqrt 5 :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have h1 : z ^ 2 - 2 < 2 * Real.sqrt 5 := by linarith [hz2_lt]
      have h2 : -(2 * Real.sqrt 5) < z ^ 2 - 2 := by nlinarith [sq_nonneg z, hsqrt5_gt1]
      have h3 : (z ^ 2 - 2) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by nlinarith [h1, h2]
      have h4 : (2 * Real.sqrt 5) ^ 2 = 20 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linarith
    rcases mul_eq_zero.mp hfac with h1 | hquad0
    · rcases mul_eq_zero.mp h1 with h2 | hplus0
      · rcases mul_eq_zero.mp h2 with hz0 | h40
        · exact absurd (by nlinarith : z = 0) hz_Ioo.1.ne'
        · have hz2_4 : z ^ 2 = 4 := sub_eq_zero.mp (sq_eq_zero_iff.mp h40)
          nlinarith [hz_Ioo.1]
      · nlinarith [sq_nonneg z]
    · linarith
  · rintro rfl
    exact jordanDefectTriples_two_mem_violatingEvenRoots.1

/-- Strict separation $z_* = 2 < \sqrt{2 + 2\sqrt{5}} = z^*$ for `jordanDefectTriples`. -/
theorem stabilityThreshold_jordanDefectTriples :
    stabilityThreshold (stabilityMatrix jordanDefectTriples) = 2 ∧
      stabilityThreshold (stabilityMatrix jordanDefectTriples) <
        polyStabilityBound (stabilityPoly jordanDefectTriples) := by
  have hne : (violatingEvenRoots jordanDefectTriples).Nonempty :=
    ⟨2, jordanDefectTriples_two_mem_violatingEvenRoots.1⟩
  have hthresh : stabilityThreshold (stabilityMatrix jordanDefectTriples) = 2 := by
    rw [stabilityThreshold_eq_sInf_violatingEvenRoots jordanDefectTriples_consistent
      jordanDefectTriples_selfAdjoint hne, violatingEvenRoots_jordanDefectTriples, csInf_singleton]
  refine ⟨hthresh, ?_⟩
  rw [hthresh]
  exact jordanDefectTriples_two_mem_violatingEvenRoots.1.1.2

/-- Non-power-boundedness of the Jordan-defective transfer matrix of `jordanDefectTriples`
at $z = 2$. -/
theorem not_isPowerBoundedMatrix_jordanDefectTriples_at_two :
    ¬ IsPowerBoundedMatrix (stabilityMatrix jordanDefectTriples 2) := by
  intro hpb
  obtain ⟨_, _, _, h10⟩ := jordanDefectTriples_two_mem_violatingEvenRoots
  have htr := selfAdjoint_half_trace_eq jordanDefectTriples_selfAdjoint 2
  have hp2 : (stabilityPoly jordanDefectTriples).eval 2 = -1 := by
    rw [stabilityPoly_jordanDefectTriples]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]
    norm_num
  rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_stabilityMatrix jordanDefectTriples 2)).mp hpb
    with hlt | heq | heq
  · rw [htr, hp2] at hlt
    norm_num at hlt
  · have h := congr_fun (congr_fun heq 1) 0
    change stabilityMatrix jordanDefectTriples 2 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 at h
    rw [h10] at h
    simp at h
  · have h := congr_fun (congr_fun heq 1) 0
    change stabilityMatrix jordanDefectTriples 2 1 0 = (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 at h
    rw [h10] at h
    simp at h

end SharpnessWitnesses

/-- Membership characterization of `violatingEvenRoots stages`. -/
@[simp, grind =] lemma mem_violatingEvenRoots_iff {stages : List (ℝ × ℝ × ℝ)} {z : ℝ} :
    z ∈ violatingEvenRoots stages ↔
      z ∈ Set.Ioo 0 (polyStabilityBound (stabilityPoly stages)) ∧
        ((stabilityPoly stages) ^ 2 - 1).IsRoot z ∧
        Even (((stabilityPoly stages) ^ 2 - 1).rootMultiplicity z) ∧
        (stabilityMatrix stages z 0 1 ≠ 0 ∨ stabilityMatrix stages z 1 0 ≠ 0) :=
  Iff.rfl

end NumericalAnalysis
