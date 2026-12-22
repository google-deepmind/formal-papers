module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.Probability.Coupling.MaximalCoupling

/-!
# Oscillation Seminorms, Dobrushin Contraction, and Boltzmann–Gibbs Operators

Supremum and oscillation seminorms on bounded observables, the convex unit-oscillation class,
Bochner measure-observable pairings, `[0, 1]`-normalized total variation duality, oscillation
contraction and pairwise minorization bounds for canonical Dobrushin coefficients
(`ProbabilityTheory.dobrushinCoeff`, reused from
`PaperLib.Probability.Coupling.DoeblinMinorization`), and Del Moral's Boltzmann–Gibbs measure
transformation with its perturbation identity and total-variation stability bounds.

## Main declarations

- `ProbabilityTheory.supNorm`, `ProbabilityTheory.osc`, `ProbabilityTheory.oscNorm`,
  `ProbabilityTheory.MemOscOne`, `ProbabilityTheory.oscOneSet`,
  `ProbabilityTheory.convex_oscOneSet`: supremum, oscillation, and convex unit-oscillation class.
- `ProbabilityTheory.measureEval`, `ProbabilityTheory.probTvDist_le_iff`,
  `ProbabilityTheory.abs_measureEval_sub_le_probTvDist_mul_osc`: Bochner pairing, `[0, 1]` total
  variation distance, and supremum / oscillation duality.
- `ProbabilityTheory.kernelMarkovOp`, `ProbabilityTheory.dobrushinCoeff_eq_sSup_probTvDist`,
  `ProbabilityTheory.probTvDist_apply_le_dobrushinCoeff`,
  `ProbabilityTheory.dobrushinCoeff_le_of_forall_probTvDist_le`,
  `ProbabilityTheory.osc_kernelMarkovOp_le`, `ProbabilityTheory.osc_markovStepOp_le`,
  `ProbabilityTheory.probTvDist_bind_le_dobrushinCoeff_mul`,
  `ProbabilityTheory.dobrushinCoeff_le_one_sub_of_pairwise_minorization`: `[0, 1]`-normalized
  bridges, oscillation contraction, and pairwise Doeblin minorization for canonical
  `ProbabilityTheory.dobrushinCoeff` (with `dobrushinCoeff`, `dobrushinCoeff_comp_le`,
  `tvDist_comp_le_mul_dobrushinCoeff`, and `IsDoeblinMinorized.dobrushinCoeff_le` reused directly
  from `PaperLib.Probability.Coupling.DoeblinMinorization`).
- `ProbabilityTheory.boltzmannGibbs`, `ProbabilityTheory.isProbabilityMeasure_boltzmannGibbs`,
  `ProbabilityTheory.measureEval_boltzmannGibbs_sub`,
  `ProbabilityTheory.abs_measureEval_boltzmannGibbs_sub_le`: Boltzmann–Gibbs transformation,
  perturbation identity, and total-variation stability.

## References

* Ziwen Liu, Yan Liu, Congying Han, Tiande Guo, Yao Yan, et al., *Learn Feasibility Once,
  Optimize All Objectives: Derivative-Free Diffusion Models for Chance-Constrained Programming*,
  arXiv:2610.03071 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section OscillationSeminorm
open Set
open scoped Pointwise
namespace ProbabilityTheory
variable {E : Type*}

/-- The supremum norm $\|h\|_\infty = \sup_{x \in E} |h(x)|$ of $h : E \to \mathbb{R}$. -/
noncomputable def supNorm (h : E → ℝ) : ℝ := sSup (Set.range fun x : E ↦ |h x|)

/-- Definitional unfolding of `supNorm` as the supremum of the range of $|h(x)|$. -/
lemma supNorm_def (h : E → ℝ) : supNorm h = sSup (Set.range fun x : E ↦ |h x|) := rfl

/-- Indexed-supremum form $\|h\|_\infty = \bigsqcup_{x \in E} |h(x)|$ of `supNorm`. -/
lemma supNorm_eq_iSup (h : E → ℝ) : supNorm h = ⨆ x : E, |h x| := sSup_range

/-- Nonnegativity of `supNorm h` for any real-valued function $h : E \to \mathbb{R}$. -/
lemma supNorm_nonneg (h : E → ℝ) : 0 ≤ supNorm h :=
  Real.sSup_nonneg fun _ ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

/-- On an empty domain `E`, `supNorm h` equals $0$. -/
@[simp] lemma supNorm_of_isEmpty [IsEmpty E] (h : E → ℝ) : supNorm h = 0 := by
  rw [supNorm_def, Set.range_eq_empty, Real.sSup_empty]

/-- On a nonempty domain `E`, the supremum norm of the constant function $c$ equals $|c|$. -/
@[simp] lemma supNorm_const [Nonempty E] (c : ℝ) : supNorm (fun _ : E ↦ c) = |c| := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  rw [supNorm_def, show (Set.range fun _ : E ↦ |c|) = {|c|} by
    ext r; exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨x₀, hr.symm⟩⟩, csSup_singleton]

/-- The supremum norm of the zero function equals $0$. -/
@[simp, grind =] lemma supNorm_zero : supNorm (0 : E → ℝ) = 0 := by
  by_cases hE : Nonempty E
  · exact (supNorm_const 0).trans abs_zero
  · have : IsEmpty E := not_nonempty_iff.mp hE; exact supNorm_of_isEmpty 0

/-- Invariance of `supNorm` under pointwise negation. -/
@[simp] lemma supNorm_neg (h : E → ℝ) : supNorm (fun x ↦ -h x) = supNorm h := by
  simp only [supNorm_def, abs_neg]

/-- Homogeneous scaling of `supNorm`: $\|c h\|_\infty = |c|\,\|h\|_\infty$. -/
lemma supNorm_const_mul (c : ℝ) (h : E → ℝ) : supNorm (fun x ↦ c * h x) = |c| * supNorm h := by
  have himg : (Set.range fun x : E ↦ |c * h x|) = |c| • (Set.range fun x : E ↦ |h x|) := by
    ext r; simp only [mem_range, mem_smul_set, smul_eq_mul, exists_exists_eq_and, abs_mul]
  rw [supNorm_def, supNorm_def, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Pointwise upper bound $|h(x)| \le \|h\|_\infty$ whenever the range of $|h|$ is bounded above. -/
lemma abs_le_supNorm {h : E → ℝ} (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) (x : E) :
    |h x| ≤ supNorm h := le_csSup hbdd ⟨x, rfl⟩

/-- On a nonempty domain `E`, a uniform bound $|h(x)| \le C$ implies $\|h\|_\infty \le C$. -/
lemma supNorm_le_of_forall_abs_le [Nonempty E] {h : E → ℝ} {C : ℝ} (hle : ∀ x : E, |h x| ≤ C) :
    supNorm h ≤ C := csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle x)

/-- A nonnegative uniform bound $|h(x)| \le C$ implies $\|h\|_\infty \le C$ on any domain `E`. -/
lemma supNorm_le_of_nonneg {h : E → ℝ} {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x : E, |h x| ≤ C) :
    supNorm h ≤ C := by
  by_cases hE : Nonempty E
  · exact supNorm_le_of_forall_abs_le hle
  · have : IsEmpty E := not_nonempty_iff.mp hE; rw [supNorm_of_isEmpty]; exact hC

/-- The oscillation seminorm $\mathrm{osc}(h) = \sup_{x, y \in E} |h(x) - h(y)|$. -/
noncomputable def osc (h : E → ℝ) : ℝ := sSup (Set.range fun p : E × E ↦ |h p.1 - h p.2|)

/-- Definitional unfolding of `osc` as the supremum of pairwise differences $|h(x) - h(y)|$. -/
lemma osc_def (h : E → ℝ) : osc h = sSup (Set.range fun p : E × E ↦ |h p.1 - h p.2|) := rfl

/-- The combined oscillation norm $\|h\|_{\mathrm{osc}} = \|h\|_\infty + \mathrm{osc}(h)$. -/
noncomputable def oscNorm (h : E → ℝ) : ℝ := supNorm h + osc h

/-- Evaluation of `oscNorm h` as `supNorm h + osc h`. -/
@[simp, grind =] lemma oscNorm_apply (h : E → ℝ) : oscNorm h = supNorm h + osc h := rfl

/-- For any function $h : E \to \mathbb{R}$, $\mathrm{osc}(h) \ge 0$. -/
lemma osc_nonneg (h : E → ℝ) : 0 ≤ osc h := Real.sSup_nonneg fun _ ⟨_, hp⟩ ↦ hp ▸ abs_nonneg _

/-- Nonnegativity of `oscNorm h` for any real-valued function $h : E \to \mathbb{R}$. -/
lemma oscNorm_nonneg (h : E → ℝ) : 0 ≤ oscNorm h :=
  add_nonneg (supNorm_nonneg h) (osc_nonneg h)

/-- The oscillation of a constant function $x \mapsto c$ on $E$ vanishes: $\mathrm{osc}(c) = 0$. -/
@[simp] lemma osc_const (c : ℝ) : osc (fun _ : E ↦ c) = 0 := by
  by_cases hE : Nonempty E
  · obtain ⟨x₀⟩ := hE
    rw [osc_def, show (Set.range fun _ : E × E ↦ |c - c|) = {0} by
      ext r; simp only [mem_range, sub_self, abs_zero, mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨(x₀, x₀), hr.symm⟩⟩, csSup_singleton]
  · have : IsEmpty (E × E) := ⟨fun p ↦ hE ⟨p.1⟩⟩
    rw [osc_def, Set.range_eq_empty, Real.sSup_empty]

/-- The oscillation of the zero function equals $0$. -/
@[simp, grind =] lemma osc_zero : osc (0 : E → ℝ) = 0 := osc_const 0

/-- The combined oscillation norm of the zero function equals $0$. -/
@[grind =] lemma oscNorm_zero : oscNorm (0 : E → ℝ) = 0 := by simp

/-- Translation invariance of `ProbabilityTheory.osc` under right addition by a constant. -/
@[simp] lemma osc_add_const (h : E → ℝ) (c : ℝ) : osc (fun x ↦ h x + c) = osc h := by
  simp only [osc_def, add_sub_add_right_eq_sub]

/-- Translation invariance of `ProbabilityTheory.osc` under right subtraction by a constant. -/
@[simp] lemma osc_sub_const (h : E → ℝ) (c : ℝ) : osc (fun x ↦ h x - c) = osc h := by
  simp only [osc_def, sub_sub_sub_cancel_right]

/-- Invariance of `ProbabilityTheory.osc` under negation. -/
@[simp] lemma osc_neg (h : E → ℝ) : osc (fun x ↦ -h x) = osc h := by
  have hpoint : ∀ p : E × E, |-h p.1 - -h p.2| = |h p.1 - h p.2| := fun p ↦ by
    rw [neg_sub_neg, abs_sub_comm]
  simp_rw [osc_def, hpoint]

/-- Upper boundedness of the absolute-value range of $h$ implies upper boundedness of the pairwise
difference range $|h(x) - h(y)|$. -/
lemma bddAbove_osc_of_bddAbove_abs {h : E → ℝ} (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    BddAbove (Set.range fun p : E × E ↦ |h p.1 - h p.2|) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨2 * M, ?_⟩; rintro _ ⟨p, rfl⟩
  linarith [hM (mem_range_self p.1), hM (mem_range_self p.2), abs_sub (h p.1) (h p.2)]

/-- Pairwise difference bound $|h(x) - h(y)| \le \mathrm{osc}(h)$ when pairwise differences are
bounded above. -/
lemma abs_sub_le_osc {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |h p.1 - h p.2|)) (x y : E) :
    |h x - h y| ≤ osc h := le_csSup hbdd ⟨(x, y), rfl⟩

/-- Pairwise difference bound $|h(x) - h(y)| \le \mathrm{osc}(h)$ when $|h|$ is bounded above. -/
lemma abs_sub_le_osc_of_bddAbove_abs {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) (x y : E) :
    |h x - h y| ≤ osc h := abs_sub_le_osc (bddAbove_osc_of_bddAbove_abs hbdd) x y

/-- On a nonempty domain `E` with upper-bounded pairwise differences, $\mathrm{osc}(h) \le C$ iff
$|h(x) - h(y)| \le C$ for all $x, y \in E$. -/
lemma osc_le_iff [Nonempty E] {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |h p.1 - h p.2|)) {C : ℝ} :
    osc h ≤ C ↔ ∀ x y : E, |h x - h y| ≤ C := by
  obtain ⟨x₀⟩ := ‹Nonempty E›; have : Nonempty (E × E) := ⟨(x₀, x₀)⟩
  rw [osc_def, csSup_le_iff hbdd (Set.range_nonempty _)]
  refine ⟨fun H x y ↦ H _ ⟨(x, y), rfl⟩, ?_⟩; rintro H _ ⟨⟨x, y⟩, rfl⟩; exact H x y

/-- A nonnegative uniform pairwise bound $|h(x) - h(y)| \le C$ implies $\mathrm{osc}(h) \le C$ on
any domain `E`. -/
lemma osc_le_of_forall_abs_sub_le {h : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ x y : E, |h x - h y| ≤ C) : osc h ≤ C := by
  by_cases hE : Nonempty E
  · have : Nonempty (E × E) := ⟨(hE.some, hE.some)⟩
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hle x y)
  · have : IsEmpty (E × E) := ⟨fun p ↦ hE ⟨p.1⟩⟩
    rw [osc_def, Set.range_eq_empty, Real.sSup_empty]; exact hC

/-- Homogeneous scaling of oscillation: $\mathrm{osc}(c h) = |c|\,\mathrm{osc}(h)$. -/
lemma osc_const_mul (c : ℝ) (h : E → ℝ) : osc (fun x ↦ c * h x) = |c| * osc h := by
  have himg : (Set.range fun p : E × E ↦ |c * h p.1 - c * h p.2|) =
      |c| • (Set.range fun p : E × E ↦ |h p.1 - h p.2|) := by
    ext r; simp only [mem_range, mem_smul_set, smul_eq_mul, exists_exists_eq_and]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩, fun ⟨p, hp⟩ ↦ ⟨p, ?_⟩⟩ <;> rw [← hp, ← mul_sub, abs_mul]
  rw [osc_def, osc_def, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

/-- Subadditivity of oscillation: $\mathrm{osc}(f + g) \le \mathrm{osc}(f) + \mathrm{osc}(g)$. -/
lemma osc_add_le {f g : E → ℝ}
    (hf : BddAbove (Set.range fun p : E × E ↦ |f p.1 - f p.2|))
    (hg : BddAbove (Set.range fun p : E × E ↦ |g p.1 - g p.2|)) :
    osc (fun x ↦ f x + g x) ≤ osc f + osc g := by
  refine osc_le_of_forall_abs_sub_le (add_nonneg (osc_nonneg f) (osc_nonneg g)) fun x y ↦ ?_
  have h1 : |(f x + g x) - (f y + g y)| ≤ |f x - f y| + |g x - g y| := by
    simpa only [add_sub_add_comm] using abs_add_le (f x - f y) (g x - g y)
  exact h1.trans (add_le_add (abs_sub_le_osc hf x y) (abs_sub_le_osc hg x y))

/-- For any bounded function $h : E \to \mathbb{R}$, $\mathrm{osc}(h) \le 2\,\|h\|_\infty$. -/
lemma osc_le_two_mul_supNorm {h : E → ℝ} (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    osc h ≤ 2 * supNorm h :=
  osc_le_of_forall_abs_sub_le (mul_nonneg zero_le_two (supNorm_nonneg h))
    fun x y ↦ by linarith [abs_le_supNorm hbdd x, abs_le_supNorm hbdd y, abs_sub (h x) (h y)]

/-- For any bounded function $h : E \to \mathbb{R}$, $\|h\|_{\mathrm{osc}} \le 3\,\|h\|_\infty$. -/
lemma oscNorm_le_three_mul_supNorm {h : E → ℝ} (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    oscNorm h ≤ 3 * supNorm h := by
  have h := osc_le_two_mul_supNorm hbdd; rw [oscNorm_apply]; linarith

/-- On a nonempty type $E$, for any bounded nonnegative $\varphi : E \to \mathbb{R}$,
$\mathrm{osc}(\varphi) \le \|\varphi\|_\infty - \inf_{y \in E} \varphi(y)$. -/
theorem osc_le_supNorm_sub_sInf [Nonempty E] {φ : E → ℝ}
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hbdd : BddAbove (Set.range fun x : E ↦ |φ x|)) :
    osc φ ≤ supNorm φ - sInf (Set.range φ) := by
  have hbelow : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hφ_nonneg x⟩
  have hle_sup : ∀ x, φ x ≤ supNorm φ := fun x ↦ (le_abs_self (φ x)).trans (abs_le_supNorm hbdd x)
  have hge_inf : ∀ x, sInf (Set.range φ) ≤ φ x := fun x ↦ csInf_le hbelow (mem_range_self x)
  obtain ⟨x₀⟩ := ‹Nonempty E›
  refine osc_le_of_forall_abs_sub_le (by linarith [hle_sup x₀, hge_inf x₀]) fun x y ↦ abs_le.mpr ?_
  exact ⟨by linarith [hge_inf x, hle_sup y], by linarith [hle_sup x, hge_inf y]⟩

/-- On a nonempty type $E$, for any bounded nonnegative $\varphi : E \to \mathbb{R}$,
$\|\varphi\|_{\mathrm{osc}} \le \|\varphi\|_\infty (2 - \inf_E \varphi / \|\varphi\|_\infty)$. -/
theorem oscNorm_le_supNorm_mul_two_sub_sInf_div [Nonempty E] {φ : E → ℝ}
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (hbdd : BddAbove (Set.range fun x : E ↦ |φ x|)) :
    oscNorm φ ≤ supNorm φ * (2 - sInf (Set.range φ) / supNorm φ) := by
  by_cases hpos : 0 < supNorm φ
  · have hosc := osc_le_supNorm_sub_sInf hφ_nonneg hbdd
    have hne : supNorm φ ≠ 0 := hpos.ne'
    have hident : supNorm φ + (supNorm φ - sInf (Set.range φ)) =
        supNorm φ * (2 - sInf (Set.range φ) / supNorm φ) := by field_simp [hne]; ring
    rw [oscNorm_apply]; linarith
  · have hsup0 : supNorm φ = 0 := le_antisymm (not_lt.mp hpos) (supNorm_nonneg φ)
    have hφ0 : ∀ x, φ x = 0 := fun x ↦
      abs_eq_zero.mp (le_antisymm ((abs_le_supNorm hbdd x).trans_eq hsup0) (abs_nonneg _))
    rw [oscNorm_apply, hsup0, show φ = fun _ ↦ 0 from funext hφ0, osc_const]; simp

private lemma sSup_range_sub_sInf_range_le_osc [Nonempty E] {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    sSup (Set.range h) - sInf (Set.range h) ≤ osc h := by
  rw [sub_le_iff_le_add]; refine csSup_le (Set.range_nonempty h) ?_; rintro _ ⟨x, rfl⟩
  rw [← sub_le_iff_le_add']; refine le_csInf (Set.range_nonempty h) ?_; rintro _ ⟨y, rfl⟩
  linarith [(le_abs_self (h x - h y)).trans (abs_sub_le_osc_of_bddAbove_abs hbdd x y)]

/-- Midpoint-centering supremum-norm bound:
$\|h - (\sup_E h + \inf_E h)/2\|_\infty \le \mathrm{osc}(h)/2$. -/
lemma supNorm_sub_midpoint_le_half_osc [Nonempty E] {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    supNorm (fun x ↦ h x - (sSup (Set.range h) + sInf (Set.range h)) / 2) ≤ osc h / 2 := by
  rcases hbdd with ⟨M, hM⟩
  have habove : BddAbove (Set.range h) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self (h x)).trans (hM (mem_range_self x))⟩
  have hbelow : BddBelow (Set.range h) :=
    ⟨-M, by rintro _ ⟨x, rfl⟩; linarith [hM (mem_range_self x), neg_abs_le (h x)]⟩
  have hdiff_le := sSup_range_sub_sInf_range_le_osc ⟨M, hM⟩
  refine supNorm_le_of_forall_abs_le fun x ↦ abs_le.mpr ?_
  exact ⟨by linarith [le_csSup habove (mem_range_self x), csInf_le hbelow (mem_range_self x)],
    by linarith [le_csSup habove (mem_range_self x), csInf_le hbelow (mem_range_self x)]⟩

end ProbabilityTheory
end OscillationSeminorm

section UnitOscillationClass
open Set MeasureTheory
namespace MeasureTheory
variable {E : Type*} [MeasurableSpace E]

/-- A bounded measurable observable has an upper-bounded absolute-value range. -/
lemma IsBoundedMeasurable.bddAbove_abs {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    BddAbove (Set.range fun x : E ↦ |h x|) := by
  rcases hh.2 with ⟨C, hC⟩; exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

/-- A bounded measurable observable has an upper-bounded pairwise-difference range. -/
lemma IsBoundedMeasurable.bddAbove_osc {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    BddAbove (Set.range fun p : E × E ↦ |h p.1 - h p.2|) :=
  ProbabilityTheory.bddAbove_osc_of_bddAbove_abs hh.bddAbove_abs

/-- Indicator of a measurable set applied to a bounded measurable observable remains bounded
measurable. -/
lemma isBoundedMeasurable_indicator {s : Set E} (hs : MeasurableSet s) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (s.indicator f) := by
  rcases hf with ⟨hfm, M, hM⟩
  refine ⟨hfm.indicator hs, max M 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; exact (hM x).trans (le_max_left M 0)
  · rw [Set.indicator_of_notMem hx, abs_zero]; exact le_max_right M 0

end MeasureTheory
namespace ProbabilityTheory
variable {E : Type*} [MeasurableSpace E]

/-- Membership in $\mathrm{Osc}_1(E)$: $h$ is bounded measurable and $\mathrm{osc}(h) \le 1$. -/
def MemOscOne (h : E → ℝ) : Prop := IsBoundedMeasurable h ∧ osc h ≤ 1

/-- Characterization of `MemOscOne h`: bounded measurable with $\mathrm{osc}(h) \le 1$. -/
@[simp, grind =]
lemma memOscOne_iff (h : E → ℝ) : MemOscOne h ↔ IsBoundedMeasurable h ∧ osc h ≤ 1 := Iff.rfl

/-- Pointwise characterization of `ProbabilityTheory.MemOscOne`: $h \in \mathrm{Osc}_1(E)$ iff
$h$ is measurable and $|h(x) - h(y)| \le 1$ for all $x, y \in E$. -/
theorem memOscOne_iff_measurable_and_forall_abs_sub_le (h : E → ℝ) :
    MemOscOne h ↔ Measurable h ∧ ∀ x y : E, |h x - h y| ≤ 1 := by
  refine ⟨fun hh ↦ ⟨hh.1.1, fun x y ↦ (abs_sub_le_osc hh.1.bddAbove_osc x y).trans hh.2⟩, ?_⟩
  rintro ⟨hmeas, hle⟩
  refine ⟨⟨hmeas, ?_⟩, osc_le_of_forall_abs_sub_le zero_le_one hle⟩
  by_cases hE : Nonempty E
  · obtain ⟨x₀⟩ := hE
    refine ⟨|h x₀| + 1, fun x ↦ ?_⟩
    have htri : |h x| ≤ |h x - h x₀| + |h x₀| := by
      simpa only [sub_add_cancel] using abs_add_le (h x - h x₀) (h x₀)
    linarith [hle x x₀]
  · exact ⟨0, fun x ↦ False.elim (hE ⟨x⟩)⟩

/-- The unit-oscillation set $\mathrm{Osc}_1(X)$ on a measurable space $X$. -/
def oscOneSet (X : Type*) [MeasurableSpace X] : Set (X → ℝ) := {h : X → ℝ | MemOscOne h}

/-- Definitional unfolding of `oscOneSet X` as `{h : X → ℝ | MemOscOne h}`. -/
lemma oscOneSet_def (X : Type*) [MeasurableSpace X] : oscOneSet X = {h : X → ℝ | MemOscOne h} := rfl

/-- Membership in `oscOneSet E` is equivalent to `MemOscOne`. -/
@[simp, grind =] lemma mem_oscOneSet_iff (h : E → ℝ) : h ∈ oscOneSet E ↔ MemOscOne h := Iff.rfl

/-- Every constant function $x \mapsto c$ satisfies `MemOscOne`. -/
lemma memOscOne_const (c : ℝ) : MemOscOne (fun _ : E ↦ c) :=
  ⟨isBoundedMeasurable_const c, by rw [osc_const]; exact zero_le_one⟩

/-- The indicator function of a measurable set satisfies `MemOscOne`. -/
lemma memOscOne_indicator {s : Set E} (hs : MeasurableSet s) :
    MemOscOne (s.indicator fun _ ↦ (1 : ℝ)) :=
  ⟨isBoundedMeasurable_indicator hs (isBoundedMeasurable_const 1),
    osc_le_of_forall_abs_sub_le zero_le_one fun x y ↦ by
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx, hy]⟩

/-- The unit-oscillation set `ProbabilityTheory.oscOneSet` is convex over $\mathbb{R}$. -/
theorem convex_oscOneSet : Convex ℝ (oscOneSet E) := by
  intro f hf g hg a b ha hb hab
  rw [mem_oscOneSet_iff] at hf hg ⊢
  refine ⟨(hf.1.smul a).add (hg.1.smul b), ?_⟩
  have hosc_add := osc_add_le (f := fun x ↦ a * f x) (g := fun x ↦ b * g x)
    (hf.1.smul a).bddAbove_osc (hg.1.smul b).bddAbove_osc
  change osc (fun x ↦ a * f x + b * g x) ≤ 1
  refine hosc_add.trans ?_
  rw [osc_const_mul, abs_of_nonneg ha, osc_const_mul, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hf.2 ha, mul_le_mul_of_nonneg_left hg.2 hb]

private lemma isBoundedMeasurable_sin : IsBoundedMeasurable (Real.sin : ℝ → ℝ) :=
  ⟨Real.continuous_sin.measurable, 1, Real.abs_sin_le_one⟩

/-- Non-vacuity witness on Borel $\mathbb{R}$: there exists $h : \mathbb{R} \to \mathbb{R}$ taking
distinct values and satisfying `ProbabilityTheory.MemOscOne`. -/
theorem exists_nontrivial_memOscOne :
    ∃ h : ℝ → ℝ, (∃ x y : ℝ, h x ≠ h y) ∧ MemOscOne h := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) * Real.sin x, ⟨Real.pi / 2, 0, by simp⟩,
    isBoundedMeasurable_sin.const_mul (1 / 2), osc_le_of_forall_abs_sub_le zero_le_one fun x y ↦ ?_⟩
  have htri := abs_sub (Real.sin x) (Real.sin y)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y]

/-- Non-tautology witness on Borel $\mathbb{R}$: there exists a bounded measurable function
$h : \mathbb{R} \to \mathbb{R}$ that does not satisfy `ProbabilityTheory.MemOscOne`. -/
theorem exists_not_memOscOne : ∃ h : ℝ → ℝ, IsBoundedMeasurable h ∧ ¬ MemOscOne h := by
  refine ⟨Real.sin, isBoundedMeasurable_sin, ?_⟩
  rw [memOscOne_iff, not_and]; intro hbm
  have h := abs_sub_le_osc hbm.bddAbove_osc (Real.pi / 2) (-(Real.pi / 2))
  have hval : |Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))| = 2 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]; norm_num
  linarith

end ProbabilityTheory
end UnitOscillationClass

section MeasureObservablePairing
open Set MeasureTheory
open scoped ENNReal Pointwise ProbabilityTheory
namespace ProbabilityTheory
variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

/-- The measure-observable pairing $\mu(h) = \int_E h(x)\,\mu(\mathrm{d}x)$. -/
noncomputable def measureEval (μ : Measure E) (h : E → ℝ) : ℝ := ∫ x, h x ∂μ

/-- Evaluation of `measureEval μ h` as the Bochner integral $\int_E h(x)\,\mu(\mathrm{d}x)$. -/
@[simp, grind =]
lemma measureEval_apply (μ : Measure E) (h : E → ℝ) : measureEval μ h = ∫ x, h x ∂μ := rfl

/-- Pairing any measure with the zero observable yields $0$. -/
lemma measureEval_zero_right (μ : Measure E) : measureEval μ (0 : E → ℝ) = 0 := by simp

/-- Pairing the zero measure with any observable yields $0$. -/
lemma measureEval_zero_left (h : E → ℝ) : measureEval (0 : Measure E) h = 0 := by simp

/-- Pairing a probability measure with the constant observable $c$ yields $c$. -/
lemma measureEval_const (μ : Measure E) [IsProbabilityMeasure μ] (c : ℝ) :
    measureEval μ (fun _ ↦ c) = c := by simp

/-- Additivity of `measureEval` on $\mu$-integrable observables. -/
lemma measureEval_add {μ : Measure E} {f g : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    measureEval μ (fun x ↦ f x + g x) = measureEval μ f + measureEval μ g := integral_add hf hg

/-- Linearity of `measureEval` under subtraction of $\mu$-integrable observables. -/
lemma measureEval_sub {μ : Measure E} {f g : E → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    measureEval μ (fun x ↦ f x - g x) = measureEval μ f - measureEval μ g := integral_sub hf hg

/-- Scalar homogeneity of `measureEval` in the observable argument. -/
lemma measureEval_const_mul (μ : Measure E) (c : ℝ) (h : E → ℝ) :
    measureEval μ (fun x ↦ c * h x) = c * measureEval μ h := integral_const_mul c h

/-- Shift property $\mu(h + c) = \mu(h) + c$ for a probability measure $\mu$ and integrable $h$. -/
lemma measureEval_add_const (μ : Measure E) [IsProbabilityMeasure μ] {h : E → ℝ}
    (hh : Integrable h μ) (c : ℝ) : measureEval μ (fun x ↦ h x + c) = measureEval μ h + c := by
  rw [measureEval_add hh (integrable_const c), measureEval_const]

/-- Shift property $\mu(h - c) = \mu(h) - c$ for a probability measure $\mu$ and integrable $h$. -/
lemma measureEval_sub_const (μ : Measure E) [IsProbabilityMeasure μ] {h : E → ℝ}
    (hh : Integrable h μ) (c : ℝ) : measureEval μ (fun x ↦ h x - c) = measureEval μ h - c := by
  rw [measureEval_sub hh (integrable_const c), measureEval_const]

/-- Monotonicity of `measureEval` for pointwise ordered $\mu$-integrable observables. -/
lemma measureEval_mono {μ : Measure E} {f g : E → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hle : ∀ x, f x ≤ g x) :
    measureEval μ f ≤ measureEval μ g := integral_mono hf hg hle

/-- Evaluation of `ProbabilityTheory.measureEval` on a Dirac measure: $(\delta_a)(h) = h(a)$. -/
theorem measureEval_dirac {h : E → ℝ} (hh : Measurable h) (a : E) :
    measureEval (Measure.dirac a) h = h a := integral_dirac' h a hh.stronglyMeasurable

/-- Scalar linearity of `ProbabilityTheory.measureEval` in the measure argument. -/
theorem measureEval_smul (c : ℝ≥0∞) (μ : Measure E) (h : E → ℝ) :
    measureEval (c • μ) h = c.toReal * measureEval μ h := by
  rw [measureEval_apply, integral_smul_measure, smul_eq_mul, measureEval_apply]

/-- Finite-sum linearity of `ProbabilityTheory.measureEval` in the measure argument. -/
theorem measureEval_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure E) {h : E → ℝ}
    (hint : ∀ i ∈ s, Integrable h (μ i)) :
    measureEval (∑ i ∈ s, μ i) h = ∑ i ∈ s, measureEval (μ i) h := integral_finsetSum_measure hint

/-- Supremum-norm bound $|\mu(h)| \le \mu(E)\,\|h\|_\infty$ for a finite measure $\mu$ and
upper-bounded $|h|$. -/
lemma abs_measureEval_le_mul_supNorm (μ : Measure E) [IsFiniteMeasure μ] {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) :
    |measureEval μ h| ≤ μ.real Set.univ * supNorm h := by
  rw [measureEval_apply, ← Real.norm_eq_abs, mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_supNorm hbdd x)

/-- Supremum-norm bound $|\mu(h)| \le \|h\|_\infty$ for a probability measure $\mu$ and
upper-bounded $|h|$. -/
lemma abs_measureEval_le_supNorm (μ : Measure E) [IsProbabilityMeasure μ] {h : E → ℝ}
    (hbdd : BddAbove (Set.range fun x : E ↦ |h x|)) : |measureEval μ h| ≤ supNorm h := by
  simpa only [probReal_univ, one_mul] using abs_measureEval_le_mul_supNorm μ hbdd

/-- Evaluation of `[0, 1]`-normalized `probTvDist μ ν` as
$\frac{1}{2}\,\mathrm{tvDist}(\mu, \nu)$. -/
@[grind =]
lemma probTvDist_apply (μ ν : Measure E) : probTvDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  probTvDist_def μ ν

/-- Relation $\mathrm{tvDist}(\mu, \nu) = 2\,d_{\mathrm{TV}}(\mu, \nu)$ between Mathlib's `tvDist`
and `probTvDist`. -/
lemma tvDist_eq_two_mul_probTvDist (μ ν : Measure E) : tvDist μ ν = 2 * probTvDist μ ν := by
  rw [probTvDist_def]; ring

/-- For finite measures $\mu, \nu$, `probTvDist μ ν = 0` iff $\mu = \nu$. -/
lemma probTvDist_eq_zero_iff {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    probTvDist μ ν = 0 ↔ μ = ν := by simp [probTvDist_def]

/-- Eventwise characterization of `ProbabilityTheory.probTvDist` for finite measures of equal
total mass: $d_{\mathrm{TV}}(\mu, \nu) \le c$ ($c \ge 0$) iff $|\mu(A) - \nu(A)| \le c$. -/
lemma probTvDist_le_iff_of_measure_univ_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {c : ℝ} (hc : 0 ≤ c) :
    probTvDist μ ν ≤ c ↔ ∀ A : Set E, MeasurableSet A → |μ.real A - ν.real A| ≤ c := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have hreal_le (H : ∀ A, MeasurableSet A → μ A ≤ ν A + ENNReal.ofReal c)
      (B : Set E) (hB : MeasurableSet B) : μ.real B ≤ ν.real B + c := by
    have hle := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top ν B, ENNReal.ofReal_ne_top⟩) (H B hB)
    rwa [ENNReal.toReal_add (measure_ne_top ν B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at hle
  rw [probTvDist_def, tvDist,
    show (1 / 2 : ℝ) * (etvDist μ ν).toReal ≤ c ↔ (etvDist μ ν).toReal ≤ 2 * c by
      constructor <;> intro hle <;> linarith,
    ← ENNReal.le_ofReal_iff_toReal_le (etvDist_ne_top μ ν) (mul_nonneg zero_le_two hc),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, etvDist_le_two_mul_iff h]
  refine ⟨fun H A hA ↦ abs_sub_le_iff.2 ⟨by linarith [hreal_le H A hA], ?_⟩, fun H A hA ↦ ?_⟩
  · have huniv : μ.real Set.univ = ν.real Set.univ := by simp [Measure.real, h]
    linarith [hreal_le H Aᶜ hA.compl, measureReal_add_measureReal_compl (μ := μ) hA,
      measureReal_add_measureReal_compl (μ := ν) hA]
  · rw [← ofReal_measureReal (μ := μ), ← ofReal_measureReal (μ := ν),
      ← ENNReal.ofReal_add measureReal_nonneg hc]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_sub_le_iff.1 (H A hA)).1])

/-- Eventwise characterization of `ProbabilityTheory.probTvDist` for probability measures:
$d_{\mathrm{TV}}(\mu, \nu) \le c$ ($c \ge 0$) iff $|\mu(A) - \nu(A)| \le c$ for all measurable
$A$. -/
lemma probTvDist_le_iff (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) :
    probTvDist μ ν ≤ c ↔ ∀ A : Set E, MeasurableSet A → |μ.real A - ν.real A| ≤ c :=
  probTvDist_le_iff_of_measure_univ_eq (by simp) hc

/-- Total variation supremum-norm duality in Mathlib's `MeasureTheory.tvDist`:
$|\mu(h) - \nu(h)| \le \mathrm{tvDist}(\mu, \nu)\,\|h\|_\infty$. -/
theorem abs_measureEval_sub_le_tvDist_mul_supNorm (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval μ h - measureEval ν h| ≤ tvDist μ ν * supNorm h := by
  let j := (μ.toSignedMeasure - ν.toSignedMeasure).toJordanDecomposition
  have hj_eq : ∫ x, h x ∂(μ + j.negPart) = ∫ x, h x ∂(ν + j.posPart) := by
    rw [add_toJordanDecomposition_negPart_eq]
  rw [integral_add_measure hh.integrable_finite hh.integrable_finite,
    integral_add_measure hh.integrable_finite hh.integrable_finite] at hj_eq
  have hdiff : measureEval μ h - measureEval ν h =
      measureEval j.posPart h - measureEval j.negPart h := by
    simp only [measureEval_apply]; linarith
  have htv : j.posPart.real Set.univ + j.negPart.real Set.univ = tvDist μ ν := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_def, measureReal_def]
  rw [hdiff, ← htv, add_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_measureEval_le_mul_supNorm j.posPart hh.bddAbove_abs)
    (abs_measureEval_le_mul_supNorm j.negPart hh.bddAbove_abs))

/-- Total variation supremum-norm duality in `[0, 1]`-normalized `ProbabilityTheory.probTvDist`:
$|\mu(h) - \nu(h)| \le 2\,d_{\mathrm{TV}}(\mu, \nu)\,\|h\|_\infty$. -/
theorem abs_measureEval_sub_le_two_mul_probTvDist_mul_supNorm (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval μ h - measureEval ν h| ≤ 2 * probTvDist μ ν * supNorm h := by
  rw [← tvDist_eq_two_mul_probTvDist]; exact abs_measureEval_sub_le_tvDist_mul_supNorm μ ν hh

/-- Del Moral's total variation and oscillation duality inequality in `probTvDist`:
$|\mu(h) - \nu(h)| \le d_{\mathrm{TV}}(\mu, \nu)\,\mathrm{osc}(h)$. -/
theorem abs_measureEval_sub_le_probTvDist_mul_osc (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval μ h - measureEval ν h| ≤ probTvDist μ ν * osc h := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ
  let m := (sSup (Set.range h) + sInf (Set.range h)) / 2
  let g : E → ℝ := fun x ↦ h x - m
  have hg_bm : IsBoundedMeasurable g := hh.sub (isBoundedMeasurable_const m)
  rw [show measureEval μ h - measureEval ν h = measureEval μ g - measureEval ν g by
    rw [measureEval_sub_const μ hh.integrable_finite m,
      measureEval_sub_const ν hh.integrable_finite m]; ring]
  exact (abs_measureEval_sub_le_two_mul_probTvDist_mul_supNorm μ ν hg_bm).trans
    ((mul_le_mul_of_nonneg_left (supNorm_sub_midpoint_le_half_osc hh.bddAbove_abs)
      (mul_nonneg zero_le_two (probTvDist_nonneg μ ν))).trans_eq (by ring))

/-- Del Moral's total variation and oscillation duality inequality in Mathlib's `tvDist`:
$|\mu(h) - \nu(h)| \le \frac{1}{2}\,\mathrm{tvDist}(\mu, \nu)\,\mathrm{osc}(h)$. -/
theorem abs_measureEval_sub_le_half_tvDist_mul_osc (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    |measureEval μ h - measureEval ν h| ≤ (1 / 2 : ℝ) * tvDist μ ν * osc h := by
  rw [← probTvDist_def]; exact abs_measureEval_sub_le_probTvDist_mul_osc μ ν hh

/-- Heterogeneous kernel transition expectation operator $(\mathcal{P}_P h)(x) =
\int_F h(y)\,P(x, \mathrm{d}y)$ (specializing on $E = F$ to `ProbabilityTheory.markovStepOp`). -/
noncomputable def kernelMarkovOp (P : Kernel E F) (h : F → ℝ) (x : E) : ℝ := ∫ y, h y ∂(P x)

/-- Definitional unfolding of `kernelMarkovOp P h` as $x \mapsto \int_F h(y)\,P(x, \mathrm{d}y)$. -/
lemma kernelMarkovOp_def (P : Kernel E F) (h : F → ℝ) :
    kernelMarkovOp P h = fun x ↦ ∫ y, h y ∂(P x) := rfl

/-- Pointwise evaluation $(\mathcal{P}_P h)(x) = \int_F h(y)\,P(x, \mathrm{d}y)$. -/
@[simp, grind =] lemma kernelMarkovOp_apply (P : Kernel E F) (h : F → ℝ) (x : E) :
    kernelMarkovOp P h x = ∫ y, h y ∂(P x) := rfl

/-- On an endokernel $P : \mathrm{Kernel}\,E\,E$, `kernelMarkovOp P h` coincides with
`markovStepOp P h`. -/
@[simp] lemma kernelMarkovOp_eq_markovStepOp (P : Kernel E E) (h : E → ℝ) :
    kernelMarkovOp P h = markovStepOp P h := rfl

/-- Adjoint identity $(\kappa \circ_m \mu)(h) = \mu(\mathcal{P}_\kappa h)$ for
$(\kappa \circ_m \mu)$-integrable $h$. -/
lemma measureEval_bind {μ : Measure E} {κ : Kernel E F} {h : F → ℝ} (hh : Integrable h (κ ∘ₘ μ)) :
    measureEval (κ ∘ₘ μ) h = measureEval μ (kernelMarkovOp κ h) := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  have hh' : Integrable h ((κ ∘ₖ Kernel.const Unit μ) ()) := hcomp ▸ hh
  simpa only [measureEval_apply, kernelMarkovOp_apply, ← hcomp, Kernel.const_apply] using
    Kernel.integral_comp hh'

/-- Adjoint identity $(\kappa \circ_m \mu)(h) = \mu(\mathrm{markovStepOp}\,\kappa\,h)$ for
endokernel $\kappa$ and $(\kappa \circ_m \mu)$-integrable $h$. -/
lemma measureEval_bind_markovStepOp {μ : Measure E} {κ : Kernel E E} {h : E → ℝ}
    (hh : Integrable h (κ ∘ₘ μ)) :
    measureEval (κ ∘ₘ μ) h = measureEval μ (markovStepOp κ h) := measureEval_bind hh

/-- A Markov kernel `P` preserves `IsBoundedMeasurable` under `kernelMarkovOp`. -/
lemma isBoundedMeasurable_kernelMarkovOp (P : Kernel E F) [IsMarkovKernel P]
    {h : F → ℝ} (hh : IsBoundedMeasurable h) : IsBoundedMeasurable (kernelMarkovOp P h) :=
  ⟨hh.1.stronglyMeasurable.integral_kernel.measurable, supNorm h, fun x ↦ by
    simpa only [measureEval_apply, kernelMarkovOp_apply] using
      abs_measureEval_le_supNorm (P x) hh.bddAbove_abs⟩

/-- Representation of `ProbabilityTheory.dobrushinCoeff` as the supremum of
`[0, 1]`-normalized `ProbabilityTheory.probTvDist` over pairs of input states. -/
lemma dobrushinCoeff_eq_sSup_probTvDist (P : Kernel E F) [IsMarkovKernel P] :
    dobrushinCoeff P = sSup (Set.range fun p : E × E ↦ probTvDist (P p.1) (P p.2)) := by
  have himg : (Set.range fun p : E × E ↦ probTvDist (P p.1) (P p.2)) =
      (1 / 2 : ℝ) • (Set.range fun p : E × E ↦ tvDist (P p.1) (P p.2)) := by
    ext r; simp only [mem_range, mem_smul_set, smul_eq_mul, exists_exists_eq_and, probTvDist_def]
  rw [himg, Real.sSup_smul_of_nonneg (by positivity), smul_eq_mul, sSup_range,
    ← two_mul_dobrushinCoeff]
  ring

/-- Pairwise row total-variation bound in `[0, 1]`-normalized `ProbabilityTheory.probTvDist`. -/
lemma probTvDist_apply_le_dobrushinCoeff (P : Kernel E F) [IsMarkovKernel P] (x y : E) :
    probTvDist (P x) (P y) ≤ dobrushinCoeff P := by
  have h := tvDist_le_two_mul_dobrushinCoeff P x y
  rw [probTvDist_def]; linarith

/-- Sufficient pointwise `probTvDist` bound for `ProbabilityTheory.dobrushinCoeff P ≤ c`. -/
lemma dobrushinCoeff_le_of_forall_probTvDist_le (P : Kernel E F) [IsMarkovKernel P] {c : ℝ}
    (hc : 0 ≤ c) (hle : ∀ x y : E, probTvDist (P x) (P y) ≤ c) : dobrushinCoeff P ≤ c :=
  (dobrushinCoeff_le_iff hc).mpr fun x y ↦ by
    have h := hle x y; rw [probTvDist_def] at h; linarith

/-- Oscillation contraction under a heterogeneous Markov kernel:
$\mathrm{osc}(\mathcal{P}_P h) \le \beta(P)\,\mathrm{osc}(h)$. -/
theorem osc_kernelMarkovOp_le (P : Kernel E F) [IsMarkovKernel P]
    {h : F → ℝ} (hh : IsBoundedMeasurable h) :
    osc (kernelMarkovOp P h) ≤ dobrushinCoeff P * osc h :=
  osc_le_of_forall_abs_sub_le (mul_nonneg (dobrushinCoeff_nonneg P) (osc_nonneg h)) fun x y ↦
    (abs_measureEval_sub_le_probTvDist_mul_osc (P x) (P y) hh).trans
      (mul_le_mul_of_nonneg_right (probTvDist_apply_le_dobrushinCoeff P x y) (osc_nonneg h))

/-- Oscillation contraction under `ProbabilityTheory.markovStepOp`:
$\mathrm{osc}(P h) \le \beta(P)\,\mathrm{osc}(h)$. -/
theorem osc_markovStepOp_le (P : Kernel E E) [IsMarkovKernel P]
    {h : E → ℝ} (hh : IsBoundedMeasurable h) :
    osc (markovStepOp P h) ≤ dobrushinCoeff P * osc h := osc_kernelMarkovOp_le P hh

/-- Total variation contraction of pushforward probability measures in `probTvDist`:
$d_{\mathrm{TV}}(P \circ_m \mu, P \circ_m \nu) \le \beta(P)\,d_{\mathrm{TV}}(\mu, \nu)$. -/
theorem probTvDist_bind_le_dobrushinCoeff_mul (P : Kernel E F) [IsMarkovKernel P]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (P ∘ₘ μ) (P ∘ₘ ν) ≤ dobrushinCoeff P * probTvDist μ ν := by
  have h := tvDist_comp_le_mul_dobrushinCoeff P (μ := μ) (μ' := ν) (by simp)
  rw [probTvDist_def, probTvDist_def]; linarith

private lemma mul_measureReal_le_of_le {ν μ : Measure F} [IsFiniteMeasure μ]
    {ε : ℝ} (hε₀ : 0 ≤ ε) {B : Set F} (hmin : ENNReal.ofReal ε * ν B ≤ μ B) :
    ε * ν.real B ≤ μ.real B := by
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₀] using
    ENNReal.toReal_mono (measure_ne_top μ B) hmin

/-- Pairwise Doeblin minorization bound on `ProbabilityTheory.dobrushinCoeff`: if
$P(x, A) \ge \varepsilon P(y, A)$ for $0 \le \varepsilon \le 1$, then
$\beta(P) \le 1 - \varepsilon$. -/
theorem dobrushinCoeff_le_one_sub_of_pairwise_minorization (P : Kernel E F) [IsMarkovKernel P]
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hmin : ∀ x y : E, ∀ A : Set F, MeasurableSet A → ENNReal.ofReal ε * P y A ≤ P x A) :
    dobrushinCoeff P ≤ 1 - ε := by
  refine dobrushinCoeff_le_of_forall_probTvDist_le P (by linarith) fun x y ↦ ?_
  rw [probTvDist_le_iff (P x) (P y) (by linarith)]; intro A hA
  have hstep : ∀ u v : E, (P u).real A - (P v).real A ≤ 1 - ε := fun u v ↦ by
    have hc := mul_measureReal_le_of_le hε₀ (hmin u v Aᶜ hA.compl)
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hc
    linarith [mul_nonneg (sub_nonneg.mpr hε₁) (measureReal_nonneg (μ := P v) (s := A))]
  exact abs_sub_le_iff.mpr ⟨hstep x y, hstep y x⟩

/-- The Boltzmann–Gibbs transformation
$\Psi_G(\nu)(\mathrm{d}x) = \nu(G)^{-1} G^+(x)\,\nu(\mathrm{d}x)$ tilting a measure $\nu$ on $E$
by $G : E \to \mathbb{R}$, returning $0$ when $\nu(G) \le 0$. -/
noncomputable def boltzmannGibbs (G : E → ℝ) (ν : Measure E) : Measure E :=
  if 0 < measureEval ν G then
    (ENNReal.ofReal (measureEval ν G))⁻¹ • ν.withDensity (fun x ↦ ENNReal.ofReal (G x))
  else 0

/-- Definitional unfolding of `boltzmannGibbs G ν`. -/
lemma boltzmannGibbs_def (G : E → ℝ) (ν : Measure E) :
    boltzmannGibbs G ν =
      if 0 < measureEval ν G then
        (ENNReal.ofReal (measureEval ν G))⁻¹ • ν.withDensity (fun x ↦ ENNReal.ofReal (G x))
      else 0 := rfl

/-- Explicit formula for `boltzmannGibbs G ν` when $\nu(G) > 0$. -/
lemma boltzmannGibbs_of_pos {G : E → ℝ} {ν : Measure E} (hpos : 0 < measureEval ν G) :
    boltzmannGibbs G ν =
      (ENNReal.ofReal (measureEval ν G))⁻¹ • ν.withDensity (fun x ↦ ENNReal.ofReal (G x)) := by
  rw [boltzmannGibbs_def, ite_eq_left hpos]

/-- Totalized guard: `boltzmannGibbs G ν = 0` whenever $\nu(G) \le 0$. -/
lemma boltzmannGibbs_of_nonpos {G : E → ℝ} {ν : Measure E} (h : measureEval ν G ≤ 0) :
    boltzmannGibbs G ν = 0 := by rw [boltzmannGibbs_def, ite_eq_right (not_lt.mpr h)]

/-- Tilting the zero measure yields the zero measure. -/
@[simp] lemma boltzmannGibbs_zero_measure (G : E → ℝ) : boltzmannGibbs G (0 : Measure E) = 0 :=
  boltzmannGibbs_of_nonpos (by simp)

/-- Tilting by the zero potential yields the zero measure. -/
@[simp] lemma boltzmannGibbs_zero_potential (ν : Measure E) : boltzmannGibbs (0 : E → ℝ) ν = 0 :=
  boltzmannGibbs_of_nonpos (by simp)

/-- Tilting a probability measure `ν` by a positive constant potential $c > 0$ preserves `ν`. -/
lemma boltzmannGibbs_const {c : ℝ} (hc : 0 < c) (ν : Measure E) [IsProbabilityMeasure ν] :
    boltzmannGibbs (fun _ ↦ c) ν = ν := by
  have hpos : 0 < measureEval ν (fun _ ↦ c) := by simpa only [measureEval_const] using hc
  rw [boltzmannGibbs_of_pos hpos, measureEval_const]; ext s hs
  rw [smul_apply, withDensity_apply _ hs, setLIntegral_const, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_mul]

/-- If $G : E \to \mathbb{R}$ is nonnegative, $\nu$-integrable, and satisfies $\nu(G) > 0$, then
`ProbabilityTheory.boltzmannGibbs` produces a probability measure on $E$. -/
theorem isProbabilityMeasure_boltzmannGibbs {G : E → ℝ} {ν : Measure E}
    (hG_nonneg : ∀ x, 0 ≤ G x) (hG_int : Integrable G ν) (hpos : 0 < measureEval ν G) :
    IsProbabilityMeasure (boltzmannGibbs G ν) := by
  constructor
  rw [boltzmannGibbs_of_pos hpos, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hG_int (Filter.Eventually.of_forall hG_nonneg),
    ← measureEval_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

/-- Integral representation of `ProbabilityTheory.boltzmannGibbs`: if $G \ge 0$ is measurable and
$\nu(G) > 0$, then $\Psi_G(\nu)(h) = \nu(G \cdot h) / \nu(G)$ for every $h : E \to \mathbb{R}$. -/
theorem measureEval_boltzmannGibbs {G : E → ℝ} {ν : Measure E}
    (hG_meas : Measurable G) (hG_nonneg : ∀ x, 0 ≤ G x) (hpos : 0 < measureEval ν G)
    (h : E → ℝ) :
    measureEval (boltzmannGibbs G ν) h =
      measureEval ν (fun x ↦ G x * h x) / measureEval ν G := by
  have hpos' : 0 ≤ ∫ x, G x ∂ν := hpos.le
  rw [boltzmannGibbs_of_pos hpos, measureEval_apply, measureEval_apply, measureEval_apply,
    integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hG_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos', smul_eq_mul, inv_mul_eq_div]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hG_nonneg x), smul_eq_mul]

/-- Setwise evaluation of `ProbabilityTheory.boltzmannGibbs` on measurable sets $A \subseteq E$:
$(\Psi_G(\nu))(A) = (\int_A G\,\mathrm{d}\nu) / \nu(G)$. -/
theorem boltzmannGibbs_measureReal_apply {G : E → ℝ} {ν : Measure E}
    (hG_nonneg : ∀ x, 0 ≤ G x) (hG_int : Integrable G ν)
    (hpos : 0 < measureEval ν G) {A : Set E} (hA : MeasurableSet A) :
    (boltzmannGibbs G ν).real A = (∫ x in A, G x ∂ν) / measureEval ν G := by
  rw [boltzmannGibbs_of_pos hpos, measureReal_def, smul_apply, withDensity_apply _ hA,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    ← ofReal_integral_eq_lintegral_ofReal hG_int.integrableOn
      (Filter.Eventually.of_forall hG_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hA fun x _ ↦ hG_nonneg x), inv_mul_eq_div]

private lemma measureEval_mul_sub_const_eq {G : E → ℝ} (hG : IsBoundedMeasurable G)
    {ν : Measure E} [IsFiniteMeasure ν] {f : E → ℝ} (hf : IsBoundedMeasurable f) (c : ℝ) :
    measureEval ν (fun x ↦ G x * (f x - c)) =
      measureEval ν (fun x ↦ G x * f x) - c * measureEval ν G := by
  have hGf : IsBoundedMeasurable (fun x ↦ G x * f x) := hG.mul hf
  have hGc : IsBoundedMeasurable (fun x ↦ c * G x) := hG.const_mul c
  rw [show (fun x ↦ G x * (f x - c)) = fun x ↦ G x * f x - c * G x by ext x; ring,
    measureEval_sub hGf.integrable_finite hGc.integrable_finite, measureEval_const_mul]

/-- Centering property of Del Moral's Boltzmann–Gibbs perturbation integrand:
$\mu(G \cdot (f - \Psi_G(\mu)(f))) = 0$. -/
theorem measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero {G : E → ℝ}
    (hG : IsBoundedMeasurable G) (hG_nonneg : ∀ x, 0 ≤ G x) {μ : Measure E}
    [IsFiniteMeasure μ] (hμ : 0 < measureEval μ G) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval μ (fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f)) = 0 := by
  rw [measureEval_mul_sub_const_eq hG hf, measureEval_boltzmannGibbs hG.1 hG_nonneg hμ f,
    div_mul_cancel₀ _ hμ.ne', sub_self]

/-- Del Moral's algebraic perturbation identity for the Boltzmann–Gibbs operator:
$\Psi_G(\eta)(f) - \Psi_G(\mu)(f) = \eta(G)^{-1}(\eta - \mu)(G \cdot (f - \Psi_G(\mu)(f)))$. -/
theorem measureEval_boltzmannGibbs_sub {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {η μ : Measure E} [IsFiniteMeasure η] [IsFiniteMeasure μ]
    (hη : 0 < measureEval η G) (hμ : 0 < measureEval μ G)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    measureEval (boltzmannGibbs G η) f - measureEval (boltzmannGibbs G μ) f =
      (1 / measureEval η G) *
        (measureEval η (fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f)) -
          measureEval μ (fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f))) := by
  rw [measureEval_mul_sub_measureEval_boltzmannGibbs_eq_zero hG hG_nonneg hμ hf, sub_zero,
    measureEval_mul_sub_const_eq hG hf, measureEval_boltzmannGibbs hG.1 hG_nonneg hη f]
  have hη_ne : measureEval η G ≠ 0 := hη.ne'; field_simp [hη_ne]

private lemma abs_sub_measureEval_boltzmannGibbs_le_osc {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : 0 < measureEval μ G) {f : E → ℝ} (hf : IsBoundedMeasurable f) (y : E) :
    |f y - measureEval (boltzmannGibbs G μ) f| ≤ osc f := by
  have : Nonempty E := ⟨y⟩
  let c := measureEval (boltzmannGibbs G μ) f
  have : IsProbabilityMeasure (boltzmannGibbs G μ) :=
    isProbabilityMeasure_boltzmannGibbs hG_nonneg hG.integrable_finite hμ
  rcases hf.2 with ⟨M, hM⟩
  have habove : BddAbove (Set.range f) :=
    ⟨M, by rintro _ ⟨x, rfl⟩; exact (le_abs_self (f x)).trans (hM x)⟩
  have hbelow : BddBelow (Set.range f) :=
    ⟨-M, by rintro _ ⟨x, rfl⟩; linarith [neg_abs_le (f x), hM x]⟩
  have hc_le : c ≤ sSup (Set.range f) := by
    simpa only [measureEval_const] using
      measureEval_mono (μ := boltzmannGibbs G μ) hf.integrable_finite (integrable_const _)
        fun x ↦ le_csSup habove (mem_range_self x)
  have hc_ge : sInf (Set.range f) ≤ c := by
    simpa only [measureEval_const] using
      measureEval_mono (μ := boltzmannGibbs G μ) (integrable_const _) hf.integrable_finite
        fun x ↦ csInf_le hbelow (mem_range_self x)
  have hdiff_le := sSup_range_sub_sInf_range_le_osc hf.bddAbove_abs
  exact abs_le.mpr
    ⟨by linarith [le_csSup habove (mem_range_self y), csInf_le hbelow (mem_range_self y)],
     by linarith [le_csSup habove (mem_range_self y), csInf_le hbelow (mem_range_self y)]⟩

/-- Supremum-norm bound for Del Moral's Boltzmann–Gibbs perturbation integrand:
$\|G \cdot (f - \Psi_G(\mu)(f))\|_\infty \le \|G\|_\infty\,\mathrm{osc}(f)$. -/
theorem supNorm_mul_sub_measureEval_boltzmannGibbs_le {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : 0 < measureEval μ G) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    supNorm (fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f)) ≤ supNorm G * osc f := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure μ
  refine supNorm_le_of_forall_abs_le fun x ↦ ?_
  rw [abs_mul]
  exact mul_le_mul (abs_le_supNorm hG.bddAbove_abs x)
    (abs_sub_measureEval_boltzmannGibbs_le_osc hG hG_nonneg hμ hf x)
    (abs_nonneg _) (supNorm_nonneg G)

/-- Product oscillation bound for Del Moral's Boltzmann–Gibbs perturbation integrand:
$\mathrm{osc}(G \cdot (f - \Psi_G(\mu)(f))) \le \|G\|_{\mathrm{osc}}\,\mathrm{osc}(f)$. -/
theorem osc_mul_sub_measureEval_boltzmannGibbs_le {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : 0 < measureEval μ G) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    osc (fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f)) ≤ oscNorm G * osc f := by
  let c := measureEval (boltzmannGibbs G μ) f
  refine osc_le_of_forall_abs_sub_le (mul_nonneg (oscNorm_nonneg G) (osc_nonneg f)) fun x y ↦ ?_
  rw [show G x * (f x - c) - G y * (f y - c) = G x * (f x - f y) + (G x - G y) * (f y - c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, oscNorm_apply, add_mul]
  exact add_le_add
    (mul_le_mul (abs_le_supNorm hG.bddAbove_abs x) (abs_sub_le_osc hf.bddAbove_osc x y)
      (abs_nonneg _) (supNorm_nonneg G))
    (mul_le_mul (abs_sub_le_osc hG.bddAbove_osc x y)
      (abs_sub_measureEval_boltzmannGibbs_le_osc hG hG_nonneg hμ hf y)
      (abs_nonneg _) (osc_nonneg G))

/-- Total-variation stability of the Boltzmann–Gibbs operator in `probTvDist`:
$|\Psi_G(\eta)(f) - \Psi_G(\mu)(f)| \le \frac{\|G\|_{\mathrm{osc}}}{\eta(G)}\,
d_{\mathrm{TV}}(\eta, \mu)\,\mathrm{osc}(f)$. -/
theorem abs_measureEval_boltzmannGibbs_sub_le {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {η μ : Measure E} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (hη : 0 < measureEval η G) (hμ : 0 < measureEval μ G)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (boltzmannGibbs G η) f - measureEval (boltzmannGibbs G μ) f| ≤
      (oscNorm G / measureEval η G) * probTvDist η μ * osc f := by
  let φ : E → ℝ := fun x ↦ G x * (f x - measureEval (boltzmannGibbs G μ) f)
  have hφ_bm : IsBoundedMeasurable φ :=
    hG.mul (hf.sub (isBoundedMeasurable_const (measureEval (boltzmannGibbs G μ) f)))
  rw [measureEval_boltzmannGibbs_sub hG hG_nonneg hη hμ hf, abs_mul,
    abs_of_pos (one_div_pos.mpr hη)]
  exact (mul_le_mul_of_nonneg_left (abs_measureEval_sub_le_probTvDist_mul_osc η μ hφ_bm)
    (one_div_nonneg.mpr hη.le)).trans
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (osc_mul_sub_measureEval_boltzmannGibbs_le hG hG_nonneg hμ hf) (probTvDist_nonneg η μ))
      (one_div_nonneg.mpr hη.le)).trans_eq (by ring))

/-- Total-variation stability of the Boltzmann–Gibbs operator in Mathlib's `tvDist`:
$|\Psi_G(\eta)(f) - \Psi_G(\mu)(f)| \le \frac{\|G\|_{\mathrm{osc}}}{2\,\eta(G)}\,
\mathrm{tvDist}(\eta, \mu)\,\mathrm{osc}(f)$. -/
theorem abs_measureEval_boltzmannGibbs_sub_le_half_tvDist {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {η μ : Measure E} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (hη : 0 < measureEval η G) (hμ : 0 < measureEval μ G)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    |measureEval (boltzmannGibbs G η) f - measureEval (boltzmannGibbs G μ) f| ≤
      (oscNorm G / measureEval η G) * ((1 / 2 : ℝ) * tvDist η μ) * osc f := by
  rw [← probTvDist_def]; exact abs_measureEval_boltzmannGibbs_sub_le hG hG_nonneg hη hμ hf

/-- Setwise `[0, 1]`-normalized total-variation stability of `ProbabilityTheory.boltzmannGibbs`:
$d_{\mathrm{TV}}(\Psi_G(\eta), \Psi_G(\mu)) \le \frac{\|G\|_{\mathrm{osc}}}{\eta(G)}\,
d_{\mathrm{TV}}(\eta, \mu)$. -/
theorem probTvDist_boltzmannGibbs_le {G : E → ℝ} (hG : IsBoundedMeasurable G)
    (hG_nonneg : ∀ x, 0 ≤ G x) {η μ : Measure E} [IsProbabilityMeasure η] [IsProbabilityMeasure μ]
    (hη : 0 < measureEval η G) (hμ : 0 < measureEval μ G) :
    probTvDist (boltzmannGibbs G η) (boltzmannGibbs G μ) ≤
      (oscNorm G / measureEval η G) * probTvDist η μ := by
  have : IsProbabilityMeasure (boltzmannGibbs G η) :=
    isProbabilityMeasure_boltzmannGibbs hG_nonneg hG.integrable_finite hη
  have : IsProbabilityMeasure (boltzmannGibbs G μ) :=
    isProbabilityMeasure_boltzmannGibbs hG_nonneg hG.integrable_finite hμ
  rw [probTvDist_le_iff _ _
    (mul_nonneg (div_nonneg (oscNorm_nonneg G) hη.le) (probTvDist_nonneg η μ))]
  intro A hA
  let f : E → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hf_one : MemOscOne f := memOscOne_indicator hA
  have heval : ∀ ν : Measure E, [IsFiniteMeasure ν] → measureEval ν f = ν.real A := fun ν _ ↦ by
    rw [measureEval_apply, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← heval (boltzmannGibbs G η), ← heval (boltzmannGibbs G μ)]
  exact (abs_measureEval_boltzmannGibbs_sub_le hG hG_nonneg hη hμ hf_one.1).trans
    ((mul_le_mul_of_nonneg_left hf_one.2
      (mul_nonneg (div_nonneg (oscNorm_nonneg G) hη.le) (probTvDist_nonneg η μ))).trans_eq
      (mul_one _))

end ProbabilityTheory
end MeasureObservablePairing
