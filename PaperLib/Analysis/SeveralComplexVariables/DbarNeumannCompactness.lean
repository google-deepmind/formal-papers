module

public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannOperator
public import PaperLib.Analysis.SeveralComplexVariables.PropertyPq
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.CompactnessProof
import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundBridge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Compactness of the $\overline{\partial}$-Neumann Operator via Property $(P_q)$

This module proves Catlin's and Fu--Straube's compactness criterion for the
$\overline{\partial}$-Neumann operator $N_q$ on bounded pseudoconvex $C^\infty$-smooth domains via
Property $(P_q)$ (Catlin 1984, *Proc. Sympos. Pure Math.* 41, pp. 39--49; Fu--Straube 2001,
*Ohio State Univ. Math. Res. Inst. Publ.* 9, pp. 141--160; Straube 2010, *Lectures on the
$L^2$-Sobolev Theory of the $\overline{\partial}$-Neumann Problem*, Theorem 4.8), together with
base cases, joint non-vacuity on Euclidean balls, and sharpness counterexamples on
$\mathbb{C}$ and on the unit bidisc in $\mathbb{C}^2$.

## Main declarations

* `Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier`: compactness of $N_q$ on
  bounded smooth pseudoconvex domains whose boundary satisfies Property $(P_q)$ ($1 \le q \le n$).
* `Complex.isCompactOperator_dbarNeumannOperator_one_of_hasPropertyPq_frontier`,
  `Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_le_frontier`: consequences for
  $q = 1$ and degree monotonicity $q_1 \le q_2$.
* `Complex.isCompactOperator_dbarNeumannOperator_empty`,
  `Complex.isCompactOperator_dbarNeumannOperator_of_lt`: unconditional base cases for $\Omega =
  \emptyset$ and $n < q$.
* `Complex.exists_ball_joint_dbarNeumannCompactness_hypotheses`: joint satisfiability witness on
  Euclidean balls (with $N_q \neq 0$).
* `Complex.univ_pseudoconvex_smooth_propertyPq_not_isBounded`,
  `Complex.not_isCompactOperator_dbarNeumannOperator_bidisc`: hypothesis-sharpness witnesses
  refuting boundedness on $\mathbb{C}$ and both Property $(P_1)$ and compactness of $N_1$ on the
  unit bidisc in $\mathbb{C}^2$.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open ComplexConjugate Filter Finset InnerProductSpace MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff Topology

namespace Complex

/-! ### Catlin–Fu–Straube Compactness Theorem and Corollaries -/

section CompactnessTheorem

/-- **Catlin--Fu--Straube compactness theorem** (Catlin 1984, *Proc. Sympos. Pure Math.* 41,
pp. 39--49 for $q = 1$; Fu--Straube 2001, *Ohio State Univ. Math. Res. Inst. Publ.* 9,
pp. 141--160; Straube 2010, *Lectures on the $L^2$-Sobolev Theory of the
$\overline{\partial}$-Neumann Problem*, Theorem 4.8): on a bounded pseudoconvex open set
$\Omega \subseteq \mathbb{C}^n$ with $C^\infty$-smooth boundary satisfying Property $(P_q)$
($1 \le q \le n$), the $\overline{\partial}$-Neumann operator $N_q$ is compact on
$L^2_{(0, q)}(\Omega)$. -/
theorem isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : HasPropertyPq q (frontier Ω)) :
    IsCompactOperator ⇑(dbarNeumannOperator Ω q) :=
  PaperLib.Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier_proof
    hq1 hqn hbdd hΩ hsm hPq

/-- Degree-one specialization of Catlin's compactness theorem: if $1 \le n$ and $\partial\Omega$
satisfies Property $(P_1)$, then $N_1$ is compact on $L^2_{(0, 1)}(\Omega)$. -/
theorem isCompactOperator_dbarNeumannOperator_one_of_hasPropertyPq_frontier
    {n : ℕ} (hn : 1 ≤ n) {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hbdd : Bornology.IsBounded Ω) (hΩ : IsPseudoconvex Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : HasPropertyPq 1 (frontier Ω)) :
    IsCompactOperator ⇑(dbarNeumannOperator Ω 1) :=
  isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier le_rfl hn hbdd hΩ hsm hPq

/-- Degree-monotonicity corollary of the Catlin--Fu--Straube compactness theorem: if
$1 \le q_1 \le q_2 \le n$ and $\partial\Omega$ satisfies Property $(P_{q_1})$, then $N_{q_2}$ is
compact on $L^2_{(0, q_2)}(\Omega)$. -/
theorem isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_le_frontier
    {n q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (hq12 : q₁ ≤ q₂) (hq2n : q₂ ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : HasPropertyPq q₁ (frontier Ω)) :
    IsCompactOperator ⇑(dbarNeumannOperator Ω q₂) :=
  isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier (hq1.trans hq12) hq2n hbdd hΩ
    hsm (hPq.of_le hq1 hq12)

end CompactnessTheorem

/-! ### Unconditional Base Cases and Ball Non-Vacuity -/

section BaseCases

/-- On the empty domain, $L^2_{(0, q)}(\emptyset)$ is a subsingleton, so
`dbarNeumannOperator ∅ q = 0` is compact. -/
theorem isCompactOperator_dbarNeumannOperator_empty (n q : ℕ) :
    IsCompactOperator ⇑(dbarNeumannOperator (∅ : Set (EuclideanSpace ℂ (Fin n))) q) := by
  have hzero : dbarNeumannOperator (∅ : Set (EuclideanSpace ℂ (Fin n))) q = 0 := by
    ext1 u
    ext1 I
    apply Lp.ext
    filter_upwards [ae_restrict_mem MeasurableSet.empty] with z hz
    exact False.elim hz
  rw [hzero]
  exact isCompactOperator_zero

/-- For $n < q$, there are no strictly increasing embeddings `Fin q ↪o Fin n`, so
$L^2_{(0, q)}(\Omega)$ is a subsingleton and `dbarNeumannOperator Ω q = 0` is compact. -/
theorem isCompactOperator_dbarNeumannOperator_of_lt {n q : ℕ} (hnq : n < q)
    (Ω : Set (EuclideanSpace ℂ (Fin n))) :
    IsCompactOperator ⇑(dbarNeumannOperator Ω q) := by
  have hzero : dbarNeumannOperator Ω q = 0 := by
    ext1 u
    ext1 I
    exact absurd (Fintype.card_le_of_injective I I.injective) (by simp; omega)
  rw [hzero]
  exact isCompactOperator_zero

/-- **Joint satisfiability witness on Euclidean balls**: for $1 \le q \le n$ and $R > 0$, the
open ball $\Omega = B(c, R) \subseteq \mathbb{C}^n$ satisfies all hypotheses of the
Catlin--Fu--Straube theorem together with $\overline{\partial}$-Neumann coercivity and
$N_q \neq 0$. -/
theorem exists_ball_joint_dbarNeumannCompactness_hypotheses {n q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q ≤ n) (c : EuclideanSpace ℂ (Fin n)) {R : ℝ} (hR : 0 < R) :
    let Ω := Metric.ball c R
    Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧
      EuclideanGeometry.HasSmoothBoundary ∞ Ω ∧ HasPropertyPq q (frontier Ω) ∧
      HasDbarNeumannCoercivity Ω q ∧ dbarNeumannOperator Ω q ≠ 0 := by
  intro Ω
  have hbdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hpc : IsPseudoconvex Ω := isPseudoconvex_ball_euclideanSpace c hR
  have hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω :=
    (EuclideanGeometry.hasSmoothBoundary_ball c hR).of_le le_top
  have hPq : HasPropertyPq q (frontier Ω) := by
    rw [show frontier Ω = Metric.sphere c R from frontier_ball c hR.ne']
    exact hasPropertyPq_sphere hq1 c hR
  have hcoerc : HasDbarNeumannCoercivity Ω q :=
    hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex hbdd hpc hq1
  have hne : dbarNeumannOperator Ω q ≠ 0 :=
    dbarNeumannOperator_ne_zero_of_nonempty hbdd hpc ⟨c, Metric.mem_ball_self hR⟩ hq1 hqn
  exact ⟨hbdd, hpc, hsm, hPq, hcoerc, hne⟩

end BaseCases

/-! ### Hypothesis Sharpness: Unbounded Domain and Bidisc Non-Compactness -/

section Sharpness

/-- **Boundedness necessity**: $\Omega = \mathbb{C}$ (`EuclideanSpace ℂ (Fin 1)`) is
pseudoconvex and has $C^\infty$-smooth empty boundary satisfying Property $(P_1)$, yet is
unbounded. -/
theorem univ_pseudoconvex_smooth_propertyPq_not_isBounded :
    let Ω : Set (EuclideanSpace ℂ (Fin 1)) := Set.univ
    IsPseudoconvex Ω ∧ EuclideanGeometry.HasSmoothBoundary ∞ Ω ∧
      HasPropertyPq 1 (frontier Ω) ∧ ¬ Bornology.IsBounded Ω := by
  intro Ω
  have hpc : IsPseudoconvex Ω := isPseudoconvex_univ
  have hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω :=
    ⟨isOpen_univ, fun x hx ↦ by simp [Ω] at hx⟩
  have hPq : HasPropertyPq 1 (frontier Ω) := by
    simpa [Ω] using hasPropertyPq_empty (V := EuclideanSpace ℂ (Fin 1)) 1
  have hunbdd : ¬ Bornology.IsBounded Ω := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℂ (Fin 1))
    let z : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 ((max R 0 + 1 : ℝ) : ℂ)
    have hz := hR (Set.mem_univ z)
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hnorm : ‖z‖ = max R 0 + 1 := by
      dsimp only [z]
      rw [PiLp.norm_single, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [le_max_left R 0]
  exact ⟨hpc, hsm, hPq, hunbdd⟩

private noncomputable def bidiscBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def bidiscPsi (w : ℂ) : ℂ := (bidiscBump w : ℂ)

private noncomputable def bidiscDPsi (w : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv bidiscPsi w 1

private noncomputable def bidiscDDPsi (w : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv bidiscDPsi w 1

private lemma contDiff_bidiscPsi : ContDiff ℝ ∞ bidiscPsi :=
  Complex.ofRealCLM.contDiff.comp bidiscBump.contDiff

private lemma tsupport_bidiscBump_subset :
    tsupport (bidiscBump : ℂ → ℝ) ⊆ Metric.closedBall (0 : ℂ) (1 / 2) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro w hw
  rw [bidiscBump.support_eq] at hw
  exact Metric.ball_subset_closedBall hw

private lemma tsupport_bidiscPsi_subset :
    tsupport bidiscPsi ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
  (tsupport_comp_subset Complex.ofReal_zero (bidiscBump : ℂ → ℝ)).trans tsupport_bidiscBump_subset

private lemma contDiff_bidiscDPsi : ContDiff ℝ ∞ bidiscDPsi := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ bidiscPsi) :=
    contDiff_bidiscPsi.fderiv_right (m := ∞) (by simp)
  have heq : bidiscDPsi = fun w ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ bidiscPsi w 1 - Complex.I * fderiv ℝ bidiscPsi w Complex.I) := by
    ext w
    simp [bidiscDPsi, TauCeti.wirtingerDeriv_apply]
  rw [heq]
  exact contDiff_const.mul ((hdf.clm_apply contDiff_const).sub
    (contDiff_const.mul (hdf.clm_apply contDiff_const)))

private lemma tsupport_bidiscDPsi_subset :
    tsupport bidiscDPsi ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
  (closure_minimal (fun w hw ↦ by
    by_contra hnot
    exact hw <| by
      have hev : bidiscPsi =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      change TauCeti.wirtingerDeriv bidiscPsi w 1 = 0
      rw [hev.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply]
      simp) (isClosed_tsupport bidiscPsi)).trans
    tsupport_bidiscPsi_subset

private lemma contDiff_bidiscDDPsi : ContDiff ℝ ∞ bidiscDDPsi := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ bidiscDPsi) :=
    contDiff_bidiscDPsi.fderiv_right (m := ∞) (by simp)
  have heq : bidiscDDPsi = fun w ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ bidiscDPsi w 1 + Complex.I * fderiv ℝ bidiscDPsi w Complex.I) := by
    ext w
    simp [bidiscDDPsi, TauCeti.conjWirtingerDeriv_apply]
  rw [heq]
  exact contDiff_const.mul ((hdf.clm_apply contDiff_const).add
    (contDiff_const.mul (hdf.clm_apply contDiff_const)))

private lemma tsupport_bidiscDDPsi_subset :
    tsupport bidiscDDPsi ⊆ Metric.closedBall (0 : ℂ) (1 / 2) :=
  (closure_minimal (fun w hw ↦ by
    by_contra hnot
    exact hw <| by
      have hev : bidiscDPsi =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      change TauCeti.conjWirtingerDeriv bidiscDPsi w 1 = 0
      rw [hev.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_apply]
      simp) (isClosed_tsupport bidiscDPsi)).trans
    tsupport_bidiscDPsi_subset

private lemma bidiscDDPsi_eq_leviForm (w : ℂ) :
    bidiscDDPsi w = TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1 1 :=
  TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm
    (bidiscBump.contDiff.contDiffAt) 1 1

private lemma exists_bidiscDDPsi_ne_zero :
    ∃ w₀ ∈ Metric.ball (0 : ℂ) 1, bidiscDDPsi w₀ ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hall : ∀ w : ℂ, TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1 1 = 0 := fun w ↦ by
    by_cases hw : w ∈ Metric.ball (0 : ℂ) 1
    · rw [← bidiscDDPsi_eq_leviForm w]
      exact hzero w hw
    · have hnot : w ∉ tsupport bidiscDDPsi := fun hm ↦
        hw (Metric.closedBall_subset_ball (by norm_num) (tsupport_bidiscDDPsi_subset hm))
      rw [← bidiscDDPsi_eq_leviForm w]
      exact image_eq_zero_of_notMem_tsupport hnot
  have hpsh : IsPlurisubharmonicOn (fun w : ℂ ↦ (bidiscBump w : EReal)) Set.univ := by
    rw [isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
      bidiscBump.contDiff.contDiffOn]
    intro w _ v
    have hmul : TauCeti.leviForm (bidiscBump : ℂ → ℝ) w v v =
        conj v * (v * TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1 1) := by
      have hleft : TauCeti.leviForm (bidiscBump : ℂ → ℝ) w (v • (1 : ℂ)) =
          (starRingEnd ℂ v) • TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1 :=
        (TauCeti.leviForm (bidiscBump : ℂ → ℝ) w).map_smulₛₗ v 1
      calc TauCeti.leviForm (bidiscBump : ℂ → ℝ) w v v
          = (TauCeti.leviForm (bidiscBump : ℂ → ℝ) w (v • (1 : ℂ))) (v • (1 : ℂ)) := by simp
        _ = ((starRingEnd ℂ v) • TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1) (v • (1 : ℂ)) := by
            rw [hleft]
        _ = conj v * (v * TauCeti.leviForm (bidiscBump : ℂ → ℝ) w 1 1) := by
            rw [LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, starRingEnd_apply]
    rw [hmul, hall w, mul_zero, mul_zero, Complex.zero_re]
  have h01 : (fun w : ℂ ↦ (bidiscBump w : EReal)) 0 ≤ ((0 : ℝ) : EReal) :=
    hpsh.le_of_forall_circle_le (Set.mem_univ 0) (v := (1 : ℂ)) (Set.subset_univ _)
      (M := (0 : ℝ)) fun θ _ ↦ by
        have hdist : 1 / 2 ≤ dist ((0 : ℂ) + circleMap 0 1 θ • (1 : ℂ)) 0 := by
          simp [norm_circleMap_zero]
          norm_num
        rw [bidiscBump.zero_of_le_dist hdist]
  have hrIn : (0 : ℝ) ≤ bidiscBump.rIn := by
    change (0 : ℝ) ≤ 1 / 4
    norm_num
  have h1 : bidiscBump 0 = 1 :=
    bidiscBump.one_of_mem_closedBall (Metric.mem_closedBall_self hrIn)
  dsimp only at h01
  rw [h1, EReal.coe_le_coe_iff] at h01
  linarith

private lemma setIntegral_bidisc_ball_pos {f : ℂ → ℝ} (hf : Continuous f)
    (hnn : ∀ w, 0 ≤ f w) {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) (hpos : 0 < f w₀) :
    0 < ∫ w in Metric.ball (0 : ℂ) 1, f w := by
  have hint : IntegrableOn f (Metric.ball (0 : ℂ) 1) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
      Metric.ball_subset_closedBall
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hnn) hint]
  have hopen : IsOpen (Function.support f ∩ Metric.ball (0 : ℂ) 1) :=
    (hf.isOpen_support).inter Metric.isOpen_ball
  exact hopen.measure_pos volume ⟨w₀, ne_of_gt hpos, hw₀⟩

private def bidiscSet : Set (EuclideanSpace ℂ (Fin 2)) :=
  {z | ‖z.ofLp 0‖ < 1 ∧ ‖z.ofLp 1‖ < 1}

private lemma bidiscSet_isOpen : IsOpen bidiscSet := by
  have hc0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 0‖ :=
    (PiLp.continuous_apply 2 _ 0).norm
  have hc1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ ‖z.ofLp 1‖ :=
    (PiLp.continuous_apply 2 _ 1).norm
  exact (isOpen_lt hc0 continuous_const).inter (isOpen_lt hc1 continuous_const)

private lemma bidiscSet_isBounded : Bornology.IsBounded bidiscSet := by
  refine (Metric.isBounded_ball :
    Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 2)).subset fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖z‖ ^ 2 < 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖z.ofLp 0‖ ^ 2 < 1 := by nlinarith [hz.1, norm_nonneg (z.ofLp 0)]
    have h1 : ‖z.ofLp 1‖ ^ 2 < 1 := by nlinarith [hz.2, norm_nonneg (z.ofLp 1)]
    linarith
  nlinarith [norm_nonneg z]

private lemma bidiscSet_isPseudoconvex : IsPseudoconvex bidiscSet := by
  have heq : bidiscSet =
      (piEquiv 2).symm '' (Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) := by
    ext z
    simp only [bidiscSet, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const,
      Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h0, h1⟩
      refine ⟨piEquiv 2 z, fun i ↦ ?_, (piEquiv 2).symm_apply_apply z⟩
      fin_cases i <;> simp [piEquiv_apply, h0, h1]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by simpa [piEquiv_symm_apply] using hw 0,
        by simpa [piEquiv_symm_apply] using hw 1⟩
  rw [heq]
  have hexh := hasSmoothStrictlyPshExhaustion_ball_pi (fun _ : Fin 2 ↦ (0 : ℂ))
    (fun _ ↦ one_pos)
  exact ((hasSmoothStrictlyPshExhaustion_image_continuousLinearEquiv
    (piEquiv 2).symm).2 hexh).isPseudoconvex

private noncomputable def bidiscMeasEquiv : EuclideanSpace ℂ (Fin 2) ≃ᵐ ℂ × ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℂ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_bidiscMeasEquiv :
    MeasurePreserving bidiscMeasEquiv volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_finTwoArrow ℂ).comp
    (PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin 2 ↦ ℂ))

private lemma preimage_bidiscMeasEquiv :
    bidiscMeasEquiv ⁻¹' (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1) = bidiscSet := by
  ext z
  simp [bidiscMeasEquiv, bidiscSet, Metric.mem_ball, dist_zero_right]

private lemma setIntegral_bidiscSet_mul {L : Type*} [RCLike L] (f g : ℂ → L) :
    ∫ z in bidiscSet, f (z.ofLp 0) * g (z.ofLp 1) =
      (∫ z₀ in Metric.ball (0 : ℂ) 1, f z₀) * (∫ z₁ in Metric.ball (0 : ℂ) 1, g z₁) := by
  have heq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ f (z.ofLp 0) * g (z.ofLp 1)) =
      fun z ↦ (fun p : ℂ × ℂ ↦ f p.1 * g p.2) (bidiscMeasEquiv z) := rfl
  rw [heq, ← preimage_bidiscMeasEquiv,
    volume_preserving_bidiscMeasEquiv.setIntegral_preimage_emb
      bidiscMeasEquiv.measurableEmbedding (fun p : ℂ × ℂ ↦ f p.1 * g p.2)
      (Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1),
    MeasureTheory.setIntegral_prod_mul]

private noncomputable def bidiscUfn (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (z.ofLp 0) ^ k * bidiscPsi (z.ofLp 1)

private noncomputable def bidiscVfn (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  -(z.ofLp 0) ^ k * bidiscDPsi (z.ofLp 1)

private noncomputable def bidiscWfn (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  -(z.ofLp 0) ^ k * bidiscDDPsi (z.ofLp 1)

private lemma coordProj_contDiff (j : Fin 2) :
    ContDiff ℂ ∞ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp j) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j |>.comp
    (piEquiv 2).toContinuousLinearMap).contDiff

private lemma contDiff_bidiscUfn (k : ℕ) : ContDiff ℝ ∞ (bidiscUfn k) :=
  ((coordProj_contDiff 0).restrict_scalars ℝ |>.pow k).mul
    (contDiff_bidiscPsi.comp ((coordProj_contDiff 1).restrict_scalars ℝ))

private lemma contDiff_bidiscVfn (k : ℕ) : ContDiff ℝ ∞ (bidiscVfn k) :=
  (((coordProj_contDiff 0).restrict_scalars ℝ |>.pow k).neg).mul
    (contDiff_bidiscDPsi.comp ((coordProj_contDiff 1).restrict_scalars ℝ))

private lemma contDiff_bidiscWfn (k : ℕ) : ContDiff ℝ ∞ (bidiscWfn k) :=
  (((coordProj_contDiff 0).restrict_scalars ℝ |>.pow k).neg).mul
    (contDiff_bidiscDDPsi.comp ((coordProj_contDiff 1).restrict_scalars ℝ))

private lemma dbarCoord_bidiscUfn_zero (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    dbarCoord (bidiscUfn k) 0 z = 0 := by
  rw [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    ((contDiff_bidiscUfn k).differentiable (by simp) z)]
  have hline : (fun t : ℂ ↦ bidiscUfn k (z + t • EuclideanSpace.single 0 1)) =
      fun t : ℂ ↦ (z.ofLp 0 + t) ^ k * bidiscPsi (z.ofLp 1) := by
    ext t; simp [bidiscUfn]
  rw [hline]
  have hd : DifferentiableAt ℂ
      (fun t : ℂ ↦ (z.ofLp 0 + t) ^ k * bidiscPsi (z.ofLp 1)) 0 :=
    (((differentiableAt_const (z.ofLp 0)).add (differentiableAt_id (𝕜 := ℂ))).pow k).mul_const _
  rw [hd.conjWirtingerDeriv_eq_zero]
  rfl

private lemma dbarCoord_bidiscVfn_zero (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    dbarCoord (bidiscVfn k) 0 z = 0 := by
  rw [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    ((contDiff_bidiscVfn k).differentiable (by simp) z)]
  have hline : (fun t : ℂ ↦ bidiscVfn k (z + t • EuclideanSpace.single 0 1)) =
      fun t : ℂ ↦ -(z.ofLp 0 + t) ^ k * bidiscDPsi (z.ofLp 1) := by
    ext t; simp [bidiscVfn]
  rw [hline]
  have hd : DifferentiableAt ℂ
      (fun t : ℂ ↦ -(z.ofLp 0 + t) ^ k * bidiscDPsi (z.ofLp 1)) 0 :=
    ((((differentiableAt_const (z.ofLp 0)).add
      (differentiableAt_id (𝕜 := ℂ))).pow k).neg).mul_const _
  rw [hd.conjWirtingerDeriv_eq_zero]
  rfl

private lemma dbarCoord_bidiscVfn_one (k : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    dbarCoord (bidiscVfn k) 1 z = bidiscWfn k z := by
  rw [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    ((contDiff_bidiscVfn k).differentiable (by simp) z)]
  have hline : (fun t : ℂ ↦ bidiscVfn k (z + t • EuclideanSpace.single 1 1)) =
      (-(z.ofLp 0) ^ k) • fun t : ℂ ↦ bidiscDPsi (z.ofLp 1 + t) := by
    ext t; simp [bidiscVfn]
  rw [hline, TauCeti.conjWirtingerDeriv_const_smul]
  have htrans : TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ bidiscDPsi (z.ofLp 1 + t)) 0 1 =
      bidiscDDPsi (z.ofLp 1) := by
    have hd := (contDiff_bidiscDPsi.differentiable (by simp)
      (z.ofLp 1 + id (0 : ℂ))).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_id (0 : ℂ)).const_add (z.ofLp 1))
    change HasFDerivAt (fun t : ℂ ↦ bidiscDPsi (z.ofLp 1 + t)) _ 0 at hd
    rw [TauCeti.conjWirtingerDeriv_apply, hd.fderiv]
    simp [bidiscDDPsi, TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_apply, htrans, smul_eq_mul, bidiscWfn]

private lemma isFiniteMeasure_bidiscSet :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℂ (Fin 2))).restrict bidiscSet) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact bidiscSet_isBounded.measure_lt_top⟩

private lemma memLp_bidiscSet_of_continuous_bounded {f : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hf : Continuous f) {C : ℝ} (hC : ∀ z ∈ bidiscSet, ‖f z‖ ≤ C) :
    MemLp f 2 ((volume : Measure (EuclideanSpace ℂ (Fin 2))).restrict bidiscSet) := by
  have := isFiniteMeasure_bidiscSet
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem bidiscSet_isOpen.measurableSet] with z hz
  exact hC z hz

private lemma bidiscUMem (k : ℕ) :
    MemLp (bidiscUfn k) 2 ((volume : Measure (EuclideanSpace ℂ (Fin 2))).restrict bidiscSet) :=
  memLp_bidiscSet_of_continuous_bounded (contDiff_bidiscUfn k).continuous (C := 1) fun z hz ↦ by
    have h0 : ‖z.ofLp 0‖ ≤ 1 := hz.1.le
    have h1 : ‖bidiscPsi (z.ofLp 1)‖ ≤ 1 := by
      simp [bidiscPsi, Real.norm_of_nonneg bidiscBump.nonneg, bidiscBump.le_one]
    calc ‖bidiscUfn k z‖ = ‖z.ofLp 0‖ ^ k * ‖bidiscPsi (z.ofLp 1)‖ := by
          simp [bidiscUfn]
      _ ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 k) h1
          (norm_nonneg _) (by positivity)
      _ = 1 := by simp

private lemma bidiscVMem (k : ℕ) :
    MemLp (bidiscVfn k) 2 ((volume : Measure (EuclideanSpace ℂ (Fin 2))).restrict bidiscSet) := by
  obtain ⟨C, hC⟩ := contDiff_bidiscDPsi.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
      ((subset_tsupport _).trans tsupport_bidiscDPsi_subset))
  refine memLp_bidiscSet_of_continuous_bounded (contDiff_bidiscVfn k).continuous (C := C)
    fun z hz ↦ ?_
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h0 : ‖z.ofLp 0‖ ≤ 1 := hz.1.le
  calc ‖bidiscVfn k z‖ = ‖z.ofLp 0‖ ^ k * ‖bidiscDPsi (z.ofLp 1)‖ := by
        simp [bidiscVfn]
    _ ≤ 1 ^ k * C := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 k) (hC _)
        (norm_nonneg _) (by positivity)
    _ = C := by simp

private lemma bidiscWMem (k : ℕ) :
    MemLp (bidiscWfn k) 2 ((volume : Measure (EuclideanSpace ℂ (Fin 2))).restrict bidiscSet) := by
  obtain ⟨C, hC⟩ := contDiff_bidiscDDPsi.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
      ((subset_tsupport _).trans tsupport_bidiscDDPsi_subset))
  refine memLp_bidiscSet_of_continuous_bounded (contDiff_bidiscWfn k).continuous (C := C)
    fun z hz ↦ ?_
  have h0 : ‖z.ofLp 0‖ ≤ 1 := hz.1.le
  calc ‖bidiscWfn k z‖ = ‖z.ofLp 0‖ ^ k * ‖bidiscDDPsi (z.ofLp 1)‖ := by
        simp [bidiscWfn]
    _ ≤ 1 ^ k * C := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 k) (hC _)
        (norm_nonneg _) (by positivity)
    _ = C := by simp

private noncomputable def bidiscU (k : ℕ) : L2DolbeaultForm 2 1 bidiscSet :=
  WithLp.toLp 2 fun I ↦ if I = singleOrderEmb 1 then (bidiscUMem k).toLp (bidiscUfn k) else 0

private noncomputable def bidiscV (k : ℕ) : L2DolbeaultForm 2 0 bidiscSet :=
  WithLp.toLp 2 fun _ ↦ (bidiscVMem k).toLp (bidiscVfn k)

private noncomputable def bidiscW (k : ℕ) : L2DolbeaultForm 2 1 bidiscSet :=
  WithLp.toLp 2 fun I ↦ if I = singleOrderEmb 1 then (bidiscWMem k).toLp (bidiscWfn k) else 0

private lemma bidiscU_apply_ae (k : ℕ) (I : Fin 1 ↪o Fin 2) :
    ((bidiscU k) I : EuclideanSpace ℂ (Fin 2) → ℂ) =ᵐ[volume.restrict bidiscSet]
      fun z ↦ if I = singleOrderEmb 1 then bidiscUfn k z else 0 := by
  simp only [bidiscU, WithLp.ofLp_toLp]
  split_ifs
  · exact (bidiscUMem k).coeFn_toLp
  · exact Lp.coeFn_zero ℂ 2 (volume.restrict bidiscSet)

private lemma bidiscV_apply_ae (k : ℕ) (I : Fin 0 ↪o Fin 2) :
    ((bidiscV k) I : EuclideanSpace ℂ (Fin 2) → ℂ) =ᵐ[volume.restrict bidiscSet]
      bidiscVfn k := by
  simp only [bidiscV, WithLp.ofLp_toLp]
  exact (bidiscVMem k).coeFn_toLp

private lemma bidiscW_apply_ae (k : ℕ) (I : Fin 1 ↪o Fin 2) :
    ((bidiscW k) I : EuclideanSpace ℂ (Fin 2) → ℂ) =ᵐ[volume.restrict bidiscSet]
      fun z ↦ if I = singleOrderEmb 1 then bidiscWfn k z else 0 := by
  simp only [bidiscW, WithLp.ofLp_toLp]
  split_ifs
  · exact (bidiscWMem k).coeFn_toLp
  · exact Lp.coeFn_zero ℂ 2 (volume.restrict bidiscSet)

private lemma hasL2WeakDbar_of_contDiff_dbar {q : ℕ}
    (u_fn : DolbeaultForm 2 q) (w_fn : DolbeaultForm 2 (q + 1))
    (hu_sm : ∀ J : Fin q ↪o Fin 2, ContDiff ℝ 1 (u_fn J))
    (hd : ∀ I : Fin (q + 1) ↪o Fin 2, ∀ z ∈ bidiscSet, dbar u_fn I z = w_fn I z)
    (u : L2DolbeaultForm 2 q bidiscSet) (w : L2DolbeaultForm 2 (q + 1) bidiscSet)
    (hu_ae : ∀ J : Fin q ↪o Fin 2,
      (u J : EuclideanSpace ℂ (Fin 2) → ℂ) =ᵐ[volume.restrict bidiscSet] u_fn J)
    (hw_ae : ∀ I : Fin (q + 1) ↪o Fin 2,
      (w I : EuclideanSpace ℂ (Fin 2) → ℂ) =ᵐ[volume.restrict bidiscSet] w_fn I) :
    HasL2WeakDbar bidiscSet u w := by
  rw [hasL2WeakDbar_iff]
  intro η hη hηc hηs I
  have hU : IsOpen (piEquiv 2 '' bidiscSet) :=
    (piEquiv 2).toHomeomorph.isOpenMap bidiscSet bidiscSet_isOpen
  have hu_c1 : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin 2)),
      ContDiffOn ℝ 1 (liftDolbeaultForm u_fn K) (piEquiv 2 '' bidiscSet) := fun K hK ↦ by
    have hcard : K.card = q := (Finset.mem_powersetCard.1 hK).2
    have hfn : liftDolbeaultForm u_fn K =
        fun w ↦ u_fn (K.orderEmbOfFin hcard) ((piEquiv 2).symm w) :=
      funext (liftDolbeaultForm_apply_of_card u_fn hcard)
    rw [hfn]
    exact ((hu_sm _).comp ((piEquiv 2).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
      ).contDiffOn
  have hweak := (HasWeakDelBarFormOn.of_contDiffOn (μ := piMeasure 2) hU hu_c1).2.2
    (η ∘ (piEquiv 2).symm)
    (hη.comp ((piEquiv 2).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff)
    (hηc.comp_homeomorph (piEquiv 2).symm.toHomeomorph)
    (by
      change tsupport (η ∘ (piEquiv 2).symm.toHomeomorph) ⊆ _
      rw [tsupport_comp_eq_preimage η (piEquiv 2).symm.toHomeomorph]
      exact fun y hy ↦ ⟨(piEquiv 2).symm y, hηs hy, (piEquiv 2).apply_symm_apply y⟩)
    (orderEmbToFinset I) (orderEmbToFinset_mem_powersetCard I)
  have hpre : (piMeasEquiv 2).symm ⁻¹' bidiscSet = piEquiv 2 '' bidiscSet := by
    ext y
    refine ⟨fun hy ↦ ⟨(piEquiv 2).symm y, hy, (piEquiv 2).apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    change (piEquiv 2).symm (piEquiv 2 x) ∈ bidiscSet
    rwa [(piEquiv 2).symm_apply_apply]
  have hmeas : MeasurePreserving (piMeasEquiv 2).symm
      ((piMeasure 2).restrict (piEquiv 2 '' bidiscSet))
      (volume.restrict bidiscSet) := by
    have h := (measurePreserving_piMeasEquiv_symm 2).restrict_preimage_emb
      (piMeasEquiv 2).symm.measurableEmbedding bidiscSet
    rwa [hpre] at h
  have hLHS : ∫ y, delBarCoeff (liftDolbeaultForm u_fn) (orderEmbToFinset I) y *
        η ((piEquiv 2).symm y) ∂(piMeasure 2) =
      ∫ z in bidiscSet, (w I : EuclideanSpace ℂ (Fin 2) → ℂ) z * η z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv 2 '' bidiscSet)
      fun y hy ↦ by
        have hnot : (piEquiv 2).symm y ∉ tsupport η := fun hm ↦
          hy ⟨(piEquiv 2).symm y, hηs hm, (piEquiv 2).apply_symm_apply y⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]]
    have hpi : ∫ y in piEquiv 2 '' bidiscSet,
          delBarCoeff (liftDolbeaultForm u_fn) (orderEmbToFinset I) y *
            η ((piEquiv 2).symm y) ∂(piMeasure 2) =
        ∫ z in bidiscSet, dbar u_fn I z * η z := by
      rw [← hmeas.integral_comp']
      refine integral_congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun y _ ↦ ?_)
      dsimp only
      have hcoeff : delBarCoeff (liftDolbeaultForm u_fn) (orderEmbToFinset I) y =
          dbar u_fn I ((piEquiv 2).symm y) := by
        simpa [(piEquiv 2).apply_symm_apply y] using
          delBarCoeff_liftDolbeaultForm u_fn I ((piEquiv 2).symm y)
      rw [hcoeff]
      rfl
    rw [hpi]
    refine setIntegral_congr_ae bidiscSet_isOpen.measurableSet ?_
    filter_upwards [(ae_restrict_iff' bidiscSet_isOpen.measurableSet).1 (hw_ae I)] with z h2 hz
    rw [hd I z hz, h2 hz]
  have hRHS : -∑ j ∈ orderEmbToFinset I, (-1 : ℂ) ^ #{i ∈ orderEmbToFinset I | i < j} *
        ∫ y, liftDolbeaultForm u_fn ((orderEmbToFinset I).erase j) y *
          conjWirtingerDeriv (η ∘ (piEquiv 2).symm) y (Pi.single j 1) ∂(piMeasure 2) =
      -∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        ∫ z in bidiscSet, (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin 2) → ℂ) z *
          dbarCoord η (I r) z := by
    rw [neg_inj, orderEmbToFinset_def I, Finset.sum_image fun _ _ _ _ h ↦ I.injective h,
      ← orderEmbToFinset_def I]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [card_filter_lt_orderEmbToFinset I r, ← orderEmbToFinset_removeOrderEmb I r]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := piEquiv 2 '' bidiscSet)
      fun y hy ↦ by
        have hev : (η ∘ (piEquiv 2).symm) =ᶠ[𝓝 y] 0 := by
          have hnot : (piEquiv 2).symm y ∉ tsupport η := fun hm ↦
            hy ⟨(piEquiv 2).symm y, hηs hm, (piEquiv 2).apply_symm_apply y⟩
          filter_upwards [(piEquiv 2).symm.continuous.continuousAt.eventually
            (notMem_tsupport_iff_eventuallyEq.1 hnot)] with w hw
          exact hw
        simp [hev.conjWirtingerDeriv_eq]]
    have hpi : ∫ y in piEquiv 2 '' bidiscSet,
          liftDolbeaultForm u_fn (orderEmbToFinset (removeOrderEmb I r)) y *
          conjWirtingerDeriv (η ∘ (piEquiv 2).symm) y (Pi.single (I r) 1) ∂(piMeasure 2) =
        ∫ z in bidiscSet, u_fn (removeOrderEmb I r) z * dbarCoord η (I r) z := by
      rw [← hmeas.integral_comp']
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hcw : conjWirtingerDeriv (η ∘ (piEquiv 2).symm) y (Pi.single (I r) 1) =
          dbarCoord η (I r) ((piEquiv 2).symm y) := by
        simpa [Function.comp_def, (piEquiv 2).apply_symm_apply y] using
          conjWirtingerDeriv_comp_piEquiv_symm (g := η) (z := (piEquiv 2).symm y) (I r)
      rw [liftDolbeaultForm_orderEmbToFinset, hcw]
      rfl
    rw [hpi]
    exact integral_congr_ae ((hu_ae (removeOrderEmb I r)).symm.mono fun z hz ↦ by
      dsimp only; rw [hz])
  rw [← hLHS, ← hRHS]
  exact hweak

private lemma hasL2WeakDbar_bidiscU (k : ℕ) :
    HasL2WeakDbar bidiscSet (bidiscU k) 0 := by
  let u_fn : DolbeaultForm 2 1 := fun J z ↦ if J = singleOrderEmb 1 then bidiscUfn k z else 0
  refine hasL2WeakDbar_of_contDiff_dbar u_fn 0 (fun J ↦ ?_) (fun I z _ ↦ ?_)
    (bidiscU k) 0 (bidiscU_apply_ae k) fun I ↦ Lp.coeFn_zero ℂ 2 _
  · dsimp only [u_fn]
    split_ifs
    · exact (contDiff_bidiscUfn k).of_le (by simp)
    · exact contDiff_const
  · have h01 : (0 : Fin 2) < 1 := by decide
    have hI : I = pairOrderEmb h01 := by
      ext r
      fin_cases r
      · have hlt : I 0 < I 1 := I.strictMono (by decide)
        have : I 0 = 0 := by omega
        simp [this, pairOrderEmb_zero]
      · have hlt : I 0 < I 1 := I.strictMono (by decide)
        have : I 1 = 1 := by omega
        simp [this, pairOrderEmb_one]
    rw [hI, dbar_pairOrderEmb]
    have hne : singleOrderEmb (0 : Fin 2) ≠ singleOrderEmb (1 : Fin 2) := fun h ↦ by
      have := congrArg (fun f : Fin 1 ↪o Fin 2 ↦ f 0) h
      simp [singleOrderEmb_apply] at this
    have hu1 : u_fn (singleOrderEmb 1) = bidiscUfn k := by ext w; simp [u_fn]
    have hu0 : u_fn (singleOrderEmb 0) = fun _ ↦ (0 : ℂ) := by ext w; simp [u_fn, hne]
    rw [hu1, hu0, dbarCoord_bidiscUfn_zero, dbarCoord_const]
    simp

private lemma hasL2WeakDbar_bidiscV (k : ℕ) :
    HasL2WeakDbar bidiscSet (bidiscV k) (bidiscW k) := by
  let v_fn : DolbeaultForm 2 0 := fun _ z ↦ bidiscVfn k z
  let w_fn : DolbeaultForm 2 1 := fun I z ↦ if I = singleOrderEmb 1 then bidiscWfn k z else 0
  refine hasL2WeakDbar_of_contDiff_dbar v_fn w_fn (fun _ ↦ (contDiff_bidiscVfn k).of_le (by simp))
    (fun I z _ ↦ ?_) (bidiscV k) (bidiscW k) (bidiscV_apply_ae k) (bidiscW_apply_ae k)
  rw [dbar_apply, Fin.sum_univ_one]
  have hrem : removeOrderEmb I 0 = emptyOrderEmb 2 := by
    ext r; exact Fin.elim0 r
  simp only [Fin.val_zero, pow_zero, one_mul, hrem, v_fn]
  have hI : I 0 = 0 ∨ I 0 = 1 := by
    rcases Nat.eq_zero_or_pos (I 0).val with h0 | hpos
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases hI with h0 | h1
  · have hI0 : I = singleOrderEmb 0 := by
      ext r; fin_cases r; simp [singleOrderEmb_apply, h0]
    have hne : singleOrderEmb (0 : Fin 2) ≠ singleOrderEmb (1 : Fin 2) := fun h ↦ by
      have := congrArg (fun f : Fin 1 ↪o Fin 2 ↦ f 0) h
      simp [singleOrderEmb_apply] at this
    simp only [w_fn]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (hI0 ▸ h) hne, h0, dbarCoord_bidiscVfn_zero]
  · have hI1 : I = singleOrderEmb 1 := by
      ext r; fin_cases r; simp [singleOrderEmb_apply, h1]
    simp only [w_fn]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hI1 h, h1, dbarCoord_bidiscVfn_one]

private noncomputable def bidiscCutoff (m : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨1 - ((m : ℝ) + 2)⁻¹, 1 - ((m : ℝ) + 3)⁻¹, by
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hinv : ((m : ℝ) + 2)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by positivity) hm
    linarith, by
    have h1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h2 : (m : ℝ) + 2 < (m : ℝ) + 3 := by linarith
    have hinv : ((m : ℝ) + 3)⁻¹ < ((m : ℝ) + 2)⁻¹ := inv_strictAnti₀ h1 h2
    linarith⟩

private lemma dbarCoord_bidiscTest_one (k m : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    dbarCoord (fun w ↦ (bidiscCutoff m (w.ofLp 0) : ℂ) * conj (bidiscUfn k w)) 1 z =
      (bidiscCutoff m (z.ofLp 0) : ℂ) * starRingEnd ℂ (z.ofLp 0) ^ k *
        TauCeti.conjWirtingerDeriv bidiscPsi (z.ofLp 1) 1 := by
  let η : EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun w ↦ (bidiscCutoff m (w.ofLp 0) : ℂ) * conj (bidiscUfn k w)
  have hη_sm : ContDiff ℝ ∞ η :=
    (Complex.ofRealCLM.contDiff.comp
      ((bidiscCutoff m).contDiff.comp ((coordProj_contDiff 0).restrict_scalars ℝ))).mul
      (conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_bidiscUfn k))
  rw [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line
    (hη_sm.differentiable (by simp) z)]
  have hline : (fun t : ℂ ↦ η (z + t • EuclideanSpace.single 1 1)) =
      ((bidiscCutoff m (z.ofLp 0) : ℂ) * starRingEnd ℂ (z.ofLp 0) ^ k) •
        fun t : ℂ ↦ bidiscPsi (z.ofLp 1 + t) := by
    ext t
    simp only [η, bidiscUfn, map_mul, map_pow, bidiscPsi, Complex.conj_ofReal,
      Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, add_zero, mul_one]
    ring
  rw [hline, TauCeti.conjWirtingerDeriv_const_smul]
  have htrans : TauCeti.conjWirtingerDeriv (fun t : ℂ ↦ bidiscPsi (z.ofLp 1 + t)) 0 1 =
      TauCeti.conjWirtingerDeriv bidiscPsi (z.ofLp 1) 1 := by
    have hd := (contDiff_bidiscPsi.differentiable (by simp)
      (z.ofLp 1 + id (0 : ℂ))).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_id (0 : ℂ)).const_add (z.ofLp 1))
    change HasFDerivAt (fun t : ℂ ↦ bidiscPsi (z.ofLp 1 + t)) _ 0 at hd
    rw [TauCeti.conjWirtingerDeriv_apply, hd.fderiv]
    simp [TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_apply, htrans, smul_eq_mul]

private lemma conj_conjWirtingerDeriv_bidiscPsi (w : ℂ) :
    conj (TauCeti.conjWirtingerDeriv bidiscPsi w 1) = bidiscDPsi w := by
  have hdiff : DifferentiableAt ℝ (bidiscBump : ℂ → ℝ) w :=
    (bidiscBump.contDiff (n := 1)).differentiable one_ne_zero w
  have hc : HasFDerivAt bidiscPsi
      (Complex.ofRealCLM.comp (fderiv ℝ (bidiscBump : ℂ → ℝ) w)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hdiff.hasFDerivAt
  rw [bidiscDPsi, TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, map_mul,
    Complex.conj_inv, Complex.conj_ofNat, map_add, Complex.conj_ofReal, Complex.conj_I,
    neg_mul]
  ring

private lemma tendsto_bidiscCutoff {w : ℂ} (hw : ‖w‖ < 1) :
    Tendsto (fun m : ℕ ↦ (bidiscCutoff m w : ℂ)) atTop (𝓝 1) := by
  have h1 : 0 < 1 - ‖w‖ := sub_pos.2 hw
  obtain ⟨M, hM⟩ := exists_nat_gt (1 - ‖w‖)⁻¹
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩)
  have hm_real : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
  have hlt : (1 - ‖w‖)⁻¹ < (m : ℝ) + 2 := lt_of_lt_of_le hM (by linarith)
  have hinv : ((m : ℝ) + 2)⁻¹ < 1 - ‖w‖ := inv_lt_of_inv_lt₀ h1 hlt
  have hmem : w ∈ Metric.closedBall (0 : ℂ) (bidiscCutoff m).rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖w‖ ≤ 1 - ((m : ℝ) + 2)⁻¹
    linarith
  dsimp only
  rw [(bidiscCutoff m).one_of_mem_closedBall hmem, Complex.ofReal_one]

private lemma hasL2DbarAdjointPrev_bidiscU (k : ℕ) :
    HasL2DbarAdjointPrev bidiscSet (bidiscU k) (bidiscV k) := by
  rw [hasL2DbarAdjointPrev_iff]
  intro g dg hdg
  let I₁ : Fin 1 ↪o Fin 2 := singleOrderEmb 1
  let η (m : ℕ) (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
    (bidiscCutoff m (z.ofLp 0) : ℂ) * conj (bidiscUfn k z)
  have hη_sm (m : ℕ) : ContDiff ℝ ∞ (η m) :=
    (Complex.ofRealCLM.contDiff.comp
      ((bidiscCutoff m).contDiff.comp ((coordProj_contDiff 0).restrict_scalars ℝ))).mul
      (conjCLE.toContinuousLinearMap.contDiff.comp (contDiff_bidiscUfn k))
  have hη_supp (m : ℕ) :
      tsupport (η m) ⊆ {z : EuclideanSpace ℂ (Fin 2) |
        z.ofLp 0 ∈ Metric.closedBall (0 : ℂ) (bidiscCutoff m).rOut ∧
        z.ofLp 1 ∈ Metric.closedBall (0 : ℂ) (1 / 2)} := by
    let K : Set (EuclideanSpace ℂ (Fin 2)) := {z |
      z.ofLp 0 ∈ Metric.closedBall (0 : ℂ) (bidiscCutoff m).rOut ∧
      z.ofLp 1 ∈ Metric.closedBall (0 : ℂ) (1 / 2)}
    have hK_closed : IsClosed K :=
      (Metric.isClosed_closedBall.preimage (coordProj_contDiff 0).continuous).inter
        (Metric.isClosed_closedBall.preimage (coordProj_contDiff 1).continuous)
    refine closure_minimal (fun z hz ↦ ?_) hK_closed
    by_contra hnot
    refine hz ?_
    rcases not_and_or.1 hnot with h0 | h1
    · have hzero : bidiscCutoff m (z.ofLp 0) = 0 :=
        Function.notMem_support.1 fun hm ↦ h0 (by
          rw [(bidiscCutoff m).support_eq] at hm
          exact Metric.ball_subset_closedBall hm)
      simp [η, hzero]
    · have hzero : bidiscPsi (z.ofLp 1) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ h1 (tsupport_bidiscPsi_subset hm)
      simp [η, bidiscUfn, hzero]
  have hη_cpt (m : ℕ) : HasCompactSupport (η m) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (Metric.isCompact_of_isClosed_isBounded
        ((Metric.isClosed_closedBall.preimage (coordProj_contDiff 0).continuous).inter
          (Metric.isClosed_closedBall.preimage (coordProj_contDiff 1).continuous))
        (bidiscSet_isBounded.subset fun z ⟨h0, h1⟩ ↦ ?_))
      (subset_tsupport (η m) |>.trans (hη_supp m))
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at h0 h1
    have hrOut : (bidiscCutoff m).rOut < 1 := by
      change 1 - ((m : ℝ) + 3)⁻¹ < 1
      have : (0 : ℝ) < ((m : ℝ) + 3)⁻¹ := by positivity
      linarith
    exact ⟨lt_of_le_of_lt h0 hrOut, by linarith⟩
  have hη_sub (m : ℕ) : tsupport (η m) ⊆ bidiscSet := (hη_supp m).trans fun z ⟨h0, h1⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at h0 h1
    have hrOut : (bidiscCutoff m).rOut < 1 := by
      change 1 - ((m : ℝ) + 3)⁻¹ < 1
      have : (0 : ℝ) < ((m : ℝ) + 3)⁻¹ := by positivity
      linarith
    exact ⟨lt_of_le_of_lt h0 hrOut, by linarith⟩
  have hid (m : ℕ) :
      ∫ z in bidiscSet, conj ((dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
          ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscUfn k z) =
        ∫ z in bidiscSet, conj ((g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
          ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscVfn k z) := by
    have hraw := congrArg conj
      ((hasL2WeakDbar_iff.1 hdg) (η m) (hη_sm m) (hη_cpt m) (hη_sub m) I₁)
    rw [← integral_conj, Fin.sum_univ_one] at hraw
    have hrem : removeOrderEmb I₁ 0 = emptyOrderEmb 2 := by ext r; exact Fin.elim0 r
    simp only [Fin.val_zero, pow_zero, one_mul, hrem, I₁, map_neg, ← integral_conj] at hraw
    refine Eq.trans (Eq.trans ?_ hraw) ?_
    · refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp [η, I₁, map_mul, mul_comm]
    · rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [η, singleOrderEmb_apply (n := 2)]
      rw [map_mul, dbarCoord_bidiscTest_one, map_mul, map_mul, Complex.conj_ofReal,
        map_pow, Complex.conj_conj, conj_conjWirtingerDeriv_bidiscPsi, bidiscVfn]
      ring
  have := isFiniteMeasure_bidiscSet
  have hcut_norm (m : ℕ) (w : ℂ) : ‖(bidiscCutoff m w : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (bidiscCutoff m).nonneg]
    exact (bidiscCutoff m).le_one
  have hLHS_lim : Tendsto
      (fun m ↦ ∫ z in bidiscSet, conj ((dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
        ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscUfn k z))
      atTop (𝓝 ⟪dg, bidiscU k⟫_ℂ) := by
    have hlim_int : ⟪dg, bidiscU k⟫_ℂ =
        ∫ z in bidiscSet, conj ((dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) * bidiscUfn k z := by
      rw [PiLp.inner_apply, Finset.sum_eq_single I₁
        (fun J _ hne ↦ by
          dsimp only [I₁] at hne
          simp only [bidiscU, WithLp.ofLp_toLp]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, inner_zero_right])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [L2.inner_def]
      refine integral_congr_ae ((bidiscU_apply_ae k I₁).mono fun z hz ↦ ?_)
      dsimp only [I₁] at hz ⊢
      rw [hz, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RCLike.inner_apply]
      ring
    rw [hlim_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖(dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z‖)
      (fun m ↦ ((Complex.continuous_conj.comp_stronglyMeasurable
        (Lp.stronglyMeasurable (dg I₁))).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp ((bidiscCutoff m).continuous.comp
          (coordProj_contDiff 0).continuous)).mul
          (contDiff_bidiscUfn k).continuous).aestronglyMeasurable))
      ((Lp.memLp (dg I₁)).integrable one_le_two).norm ?_ ?_
    · intro m
      filter_upwards [ae_restrict_mem bidiscSet_isOpen.measurableSet] with z hz
      have hu : ‖bidiscUfn k z‖ ≤ 1 := by
        have h0 : ‖z.ofLp 0‖ ≤ 1 := hz.1.le
        have h1 : ‖bidiscPsi (z.ofLp 1)‖ ≤ 1 := by
          simp [bidiscPsi, Real.norm_of_nonneg bidiscBump.nonneg, bidiscBump.le_one]
        calc ‖bidiscUfn k z‖ = ‖z.ofLp 0‖ ^ k * ‖bidiscPsi (z.ofLp 1)‖ := by simp [bidiscUfn]
          _ ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 k) h1
              (norm_nonneg _) (by positivity)
          _ = 1 := by simp
      calc ‖conj ((dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
              ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscUfn k z)‖
          = ‖(dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ *
              (‖(bidiscCutoff m (z.ofLp 0) : ℂ)‖ * ‖bidiscUfn k z‖) := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖(dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ * (1 * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hcut_norm m _) hu (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = ‖(dg I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ := by ring
    · filter_upwards [ae_restrict_mem bidiscSet_isOpen.measurableSet] with z hz
      simpa using (tendsto_const_nhds.mul
        ((tendsto_bidiscCutoff hz.1).mul tendsto_const_nhds))
  obtain ⟨Cv, hCv⟩ := contDiff_bidiscDPsi.continuous.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
      ((subset_tsupport _).trans tsupport_bidiscDPsi_subset))
  have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans (hCv 0)
  have hRHS_lim : Tendsto
      (fun m ↦ ∫ z in bidiscSet,
        conj ((g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
          ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscVfn k z))
      atTop (𝓝 ⟪g, bidiscV k⟫_ℂ) := by
    have hlim_int : ⟪g, bidiscV k⟫_ℂ =
        ∫ z in bidiscSet,
          conj ((g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z) * bidiscVfn k z := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (emptyOrderEmb 2)
        (fun J _ hne ↦ absurd (by ext r; exact Fin.elim0 r) hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [L2.inner_def]
      refine integral_congr_ae ((bidiscV_apply_ae k (emptyOrderEmb 2)).mono fun z hz ↦ ?_)
      dsimp only at hz ⊢
      rw [hz, RCLike.inner_apply]
      ring
    rw [hlim_int]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z ↦ Cv * ‖(g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z‖)
      (fun m ↦ ((Complex.continuous_conj.comp_stronglyMeasurable
        (Lp.stronglyMeasurable (g (emptyOrderEmb 2)))).aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp ((bidiscCutoff m).continuous.comp
          (coordProj_contDiff 0).continuous)).mul
          (contDiff_bidiscVfn k).continuous).aestronglyMeasurable))
      (((Lp.memLp (g (emptyOrderEmb 2))).integrable one_le_two).norm.const_mul Cv) ?_ ?_
    · intro m
      filter_upwards [ae_restrict_mem bidiscSet_isOpen.measurableSet] with z hz
      have hv : ‖bidiscVfn k z‖ ≤ Cv := by
        have h0 : ‖z.ofLp 0‖ ≤ 1 := hz.1.le
        calc ‖bidiscVfn k z‖ = ‖z.ofLp 0‖ ^ k * ‖bidiscDPsi (z.ofLp 1)‖ := by simp [bidiscVfn]
          _ ≤ 1 ^ k * Cv := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 k) (hCv _)
              (norm_nonneg _) (by positivity)
          _ = Cv := by simp
      calc ‖conj ((g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z) *
              ((bidiscCutoff m (z.ofLp 0) : ℂ) * bidiscVfn k z)‖
          = ‖(g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ *
              (‖(bidiscCutoff m (z.ofLp 0) : ℂ)‖ * ‖bidiscVfn k z‖) := by
            rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖(g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ * (1 * Cv) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hcut_norm m _) hv (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = Cv * ‖(g (emptyOrderEmb 2) : EuclideanSpace ℂ (Fin 2) → ℂ) z‖ := by ring
    · filter_upwards [ae_restrict_mem bidiscSet_isOpen.measurableSet] with z hz
      simpa using (tendsto_const_nhds.mul
        ((tendsto_bidiscCutoff hz.1).mul tendsto_const_nhds))
  exact tendsto_nhds_unique (hLHS_lim.congr hid) hRHS_lim

private lemma dbarNeumannOperator_bidiscW (k : ℕ) :
    dbarNeumannOperator bidiscSet 1 (bidiscW k) = bidiscU k := by
  have hc : HasDbarNeumannCoercivity bidiscSet 1 :=
    hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex
      bidiscSet_isBounded bidiscSet_isPseudoconvex le_rfl
  have hu_dom : bidiscU k ∈ dbarNeumannFormDomain bidiscSet 1 :=
    mem_dbarNeumannFormDomain_succ_iff.2
      ⟨⟨0, hasL2WeakDbar_bidiscU k⟩, ⟨bidiscV k, hasL2DbarAdjointPrev_bidiscU k⟩⟩
  have hvar (φ : L2DolbeaultForm 2 1 bidiscSet)
      (hφ : φ ∈ dbarNeumannFormDomain bidiscSet 1) :
      dbarNeumannSesqForm bidiscSet φ (bidiscU k) = ⟪φ, bidiscW k⟫_ℂ := by
    obtain ⟨⟨dφ, hdφ⟩, ⟨δφ, hδφ⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hφ
    rw [dbarNeumannSesqForm_succ_eq bidiscSet_isOpen hdφ (hasL2WeakDbar_bidiscU k) hδφ
      (hasL2DbarAdjointPrev_bidiscU k), inner_zero_right, zero_add]
    have hadj := (hasL2DbarAdjointPrev_iff.1 hδφ) (bidiscV k) (bidiscW k)
      (hasL2WeakDbar_bidiscV k)
    have hconj := congrArg conj hadj
    rw [inner_conj_symm, inner_conj_symm] at hconj
    exact hconj.symm
  let ψ : L2DolbeaultForm 2 1 bidiscSet := dbarNeumannOperator bidiscSet 1 (bidiscW k) - bidiscU k
  have hN_dom : dbarNeumannOperator bidiscSet 1 (bidiscW k) ∈
      dbarNeumannFormDomain bidiscSet 1 :=
    dbarNeumannOperator_mem_formDomain hc (bidiscW k)
  have hψ_dom : ψ ∈ dbarNeumannFormDomain bidiscSet 1 :=
    (dbarNeumannFormDomain bidiscSet 1).sub_mem hN_dom hu_dom
  obtain ⟨⟨dN, hdN⟩, ⟨δN, hδN⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hN_dom
  obtain ⟨⟨dψ, hdψ⟩, ⟨δψ, hδψ⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hψ_dom
  have hQ_zero : dbarNeumannQuadForm bidiscSet ψ = 0 := by
    have hsesq : dbarNeumannSesqForm bidiscSet ψ ψ =
        dbarNeumannSesqForm bidiscSet ψ (dbarNeumannOperator bidiscSet 1 (bidiscW k)) -
          dbarNeumannSesqForm bidiscSet ψ (bidiscU k) := by
      rw [dbarNeumannSesqForm_succ_eq bidiscSet_isOpen hdψ (hdN.sub (hasL2WeakDbar_bidiscU k))
          hδψ (hδN.sub (hasL2DbarAdjointPrev_bidiscU k)),
        dbarNeumannSesqForm_succ_eq bidiscSet_isOpen hdψ hdN hδψ hδN,
        dbarNeumannSesqForm_succ_eq bidiscSet_isOpen hdψ (hasL2WeakDbar_bidiscU k) hδψ
          (hasL2DbarAdjointPrev_bidiscU k),
        inner_sub_right, inner_sub_right]
      ring
    rw [dbarNeumannSesqForm_dbarNeumannOperator hc (bidiscW k) hψ_dom, hvar ψ hψ_dom,
      sub_self] at hsesq
    rw [dbarNeumannQuadForm_apply, hsesq, Complex.zero_re]
  obtain ⟨_, c, hc_pos, hcoerc⟩ := (hasDbarNeumannCoercivity_iff.1 hc)
  have hle := hcoerc ψ hψ_dom
  rw [hQ_zero] at hle
  have hnorm0 : ‖ψ‖ = 0 := by
    have hsq0 : ‖ψ‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖ψ‖]
    exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

private lemma setIntegral_conj_pow_mul_pow_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    ∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ j) * w ^ k = 0 := by
  let θ : ℝ := Real.pi / ((k : ℝ) - (j : ℝ))
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu_norm
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w ↦ u * w
      invFun := fun w ↦ u⁻¹ * w
      left_inv := fun w ↦ by simp [← mul_assoc, inv_mul_cancel₀ hu0]
      right_inv := fun w ↦ by simp [← mul_assoc, mul_inv_cancel₀ hu0]
      map_add' := fun w₁ w₂ ↦ mul_add u w₁ w₂
      map_smul' := fun r w ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring
      norm_map' := fun w ↦ by simp [hu_norm] }
  have he_pre : e ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext w
    simp [Metric.mem_ball, dist_zero_right]
  have hrot : ∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ j) * w ^ k =
      ∫ w in Metric.ball (0 : ℂ) 1, conj ((e w) ^ j) * (e w) ^ k := by
    have h := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun w : ℂ ↦ conj (w ^ j) * w ^ k) (Metric.ball (0 : ℂ) 1)
    rw [he_pre] at h
    exact h.symm
  have hfactor : conj (u ^ j) * u ^ k = -1 := by
    have hcu : conj u = Complex.exp (-(θ : ℂ) * Complex.I) := by
      dsimp only [u]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul]
    rw [map_pow, hcu, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    have hexp : (j : ℂ) * (-(θ : ℂ) * Complex.I) + (k : ℂ) * ((θ : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      have hkj : (k : ℝ) - (j : ℝ) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hjk.symm)
      have hθ : ((k : ℝ) - (j : ℝ)) * θ = Real.pi := mul_div_cancel₀ Real.pi hkj
      calc (j : ℂ) * (-(θ : ℂ) * Complex.I) + (k : ℂ) * ((θ : ℂ) * Complex.I)
          = ((((k : ℝ) - (j : ℝ)) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hθ]
    rw [hexp, Complex.exp_pi_mul_I]
  have hpull : (∫ w in Metric.ball (0 : ℂ) 1, conj ((e w) ^ j) * (e w) ^ k) =
      -∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ j) * w ^ k := by
    have he_apply (w : ℂ) : e w = u * w := rfl
    have hfn : (fun w : ℂ ↦ conj ((e w) ^ j) * (e w) ^ k) =
        fun w : ℂ ↦ (conj (u ^ j) * u ^ k) * (conj (w ^ j) * w ^ k) := by
      ext w
      simp only [he_apply, mul_pow, map_mul]
      ring
    rw [hfn, hfactor, integral_const_mul]
    ring
  have h2 : (2 : ℂ) * ∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ j) * w ^ k = 0 := by
    have hneg := hrot.trans hpull
    linear_combination hneg
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

private lemma inner_bidiscU_eq_mul (j k : ℕ) :
    ⟪bidiscU j, bidiscU k⟫_ℂ =
      (∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ j) * w ^ k) *
        (∫ w in Metric.ball (0 : ℂ) 1, conj (bidiscPsi w) * bidiscPsi w) := by
  let I₁ : Fin 1 ↪o Fin 2 := singleOrderEmb 1
  rw [PiLp.inner_apply, Finset.sum_eq_single I₁
    (fun J _ hne ↦ by
      dsimp only [I₁] at hne
      simp only [bidiscU, WithLp.ofLp_toLp]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, inner_zero_left])
    (fun h ↦ absurd (Finset.mem_univ _) h), L2.inner_def]
  have hint : ∫ z in bidiscSet,
        inner ℂ ((bidiscU j I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z)
          ((bidiscU k I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) =
      ∫ z in bidiscSet,
        (starRingEnd ℂ ((z.ofLp 0) ^ j) * (z.ofLp 0) ^ k) *
          (starRingEnd ℂ (bidiscPsi (z.ofLp 1)) * bidiscPsi (z.ofLp 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [bidiscU_apply_ae j I₁, bidiscU_apply_ae k I₁] with z hj hk
    dsimp only [I₁] at hj hk ⊢
    rw [hj, hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RCLike.inner_apply, bidiscUfn, bidiscUfn,
      map_mul]
    ring
  rw [hint]
  exact setIntegral_bidiscSet_mul (L := ℂ) (fun w ↦ conj (w ^ j) * w ^ k)
    (fun w ↦ conj (bidiscPsi w) * bidiscPsi w)

private lemma norm_sq_bidiscU (k : ℕ) :
    ‖bidiscU k‖ ^ 2 =
      (∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2) *
        (∫ w in Metric.ball (0 : ℂ) 1, ‖bidiscPsi w‖ ^ 2) := by
  have hre : ‖bidiscU k‖ ^ 2 = (⟪bidiscU k, bidiscU k⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (bidiscU k), RCLike.re_to_complex]
  rw [hre, inner_bidiscU_eq_mul k k]
  have hofReal (f : ℂ → ℂ) (hf : Continuous f) :
      ∫ w in Metric.ball (0 : ℂ) 1, conj (f w) * f w =
        ((∫ w in Metric.ball (0 : ℂ) 1, ‖f w‖ ^ 2 : ℝ) : ℂ) := by
    have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume :=
      (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
        Metric.ball_subset_closedBall
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [Complex.ofRealCLM_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hofReal (fun w ↦ w ^ k) (continuous_pow k), hofReal bidiscPsi contDiff_bidiscPsi.continuous]
  simp [Complex.mul_re]

private lemma norm_sq_bidiscW (k : ℕ) :
    ‖bidiscW k‖ ^ 2 =
      (∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2) *
        (∫ w in Metric.ball (0 : ℂ) 1, ‖bidiscDDPsi w‖ ^ 2) := by
  let I₁ : Fin 1 ↪o Fin 2 := singleOrderEmb 1
  have hre : ‖bidiscW k‖ ^ 2 = (⟪bidiscW k, bidiscW k⟫_ℂ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (bidiscW k), RCLike.re_to_complex]
  have hinn : ⟪bidiscW k, bidiscW k⟫_ℂ =
      (∫ w in Metric.ball (0 : ℂ) 1, conj (w ^ k) * w ^ k) *
        (∫ w in Metric.ball (0 : ℂ) 1, conj (bidiscDDPsi w) * bidiscDDPsi w) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single I₁
      (fun J _ hne ↦ by
        dsimp only [I₁] at hne
        simp only [bidiscW, WithLp.ofLp_toLp]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, inner_zero_left])
      (fun h ↦ absurd (Finset.mem_univ _) h), L2.inner_def]
    have hint : ∫ z in bidiscSet,
          inner ℂ ((bidiscW k I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z)
            ((bidiscW k I₁ : EuclideanSpace ℂ (Fin 2) → ℂ) z) =
        ∫ z in bidiscSet,
          (starRingEnd ℂ ((z.ofLp 0) ^ k) * (z.ofLp 0) ^ k) *
            (starRingEnd ℂ (bidiscDDPsi (z.ofLp 1)) * bidiscDDPsi (z.ofLp 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [bidiscW_apply_ae k I₁] with z hk
      dsimp only [I₁] at hk ⊢
      rw [hk, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, RCLike.inner_apply, bidiscWfn,
        map_mul, map_neg]
      ring
    rw [hint]
    exact setIntegral_bidiscSet_mul (L := ℂ) (fun w ↦ conj (w ^ k) * w ^ k)
      (fun w ↦ conj (bidiscDDPsi w) * bidiscDDPsi w)
  have hofReal (f : ℂ → ℂ) (hf : Continuous f) :
      ∫ w in Metric.ball (0 : ℂ) 1, conj (f w) * f w =
        ((∫ w in Metric.ball (0 : ℂ) 1, ‖f w‖ ^ 2 : ℝ) : ℂ) := by
    have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume :=
      (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
        Metric.ball_subset_closedBall
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [Complex.ofRealCLM_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hre, hinn, hofReal (fun w ↦ w ^ k) (continuous_pow k),
    hofReal bidiscDDPsi contDiff_bidiscDDPsi.continuous]
  simp [Complex.mul_re]

/-- **Sharpness of Property $(P_1)$ on the unit bidisc**: the open unit bidisc
$P = \{z \in \mathbb{C}^2 : |z_0| < 1,\, |z_1| < 1\}$ is bounded and pseudoconvex with coercive
nonzero $N_1$, yet its boundary fails Property $(P_1)$ and $N_1$ is not compact on
$L^2_{(0, 1)}(P)$. -/
theorem not_isCompactOperator_dbarNeumannOperator_bidisc :
    let P : Set (EuclideanSpace ℂ (Fin 2)) := {z | ‖z.ofLp 0‖ < 1 ∧ ‖z.ofLp 1‖ < 1}
    Bornology.IsBounded P ∧ IsPseudoconvex P ∧ HasDbarNeumannCoercivity P 1 ∧
      dbarNeumannOperator P 1 ≠ 0 ∧ ¬ HasPropertyPq 1 (frontier P) ∧
      ¬ IsCompactOperator ⇑(dbarNeumannOperator P 1) := by
  change Bornology.IsBounded bidiscSet ∧ IsPseudoconvex bidiscSet ∧
    HasDbarNeumannCoercivity bidiscSet 1 ∧ dbarNeumannOperator bidiscSet 1 ≠ 0 ∧
    ¬ HasPropertyPq 1 (frontier bidiscSet) ∧
    ¬ IsCompactOperator ⇑(dbarNeumannOperator bidiscSet 1)
  have hbdd := bidiscSet_isBounded
  have hpc := bidiscSet_isPseudoconvex
  have hcoerc : HasDbarNeumannCoercivity bidiscSet 1 :=
    hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex hbdd hpc le_rfl
  have hne : dbarNeumannOperator bidiscSet 1 ≠ 0 :=
    dbarNeumannOperator_ne_zero_of_nonempty hbdd hpc ⟨0, by simp [bidiscSet]⟩ le_rfl (by decide)
  have hnotPq : ¬ HasPropertyPq 1 (frontier bidiscSet) := by
    simpa [bidiscSet] using
      not_hasPropertyPq_one_frontier_polydisc_fin_two (0 : EuclideanSpace ℂ (Fin 2)) one_pos
  have hnotComp : ¬ IsCompactOperator ⇑(dbarNeumannOperator bidiscSet 1) := by
    intro hcomp
    obtain ⟨K, hK, hK_img⟩ := hcomp.image_closedBall_subset_compact
      (f := (dbarNeumannOperator bidiscSet 1).toLinearMap) 1
    let I_psi : ℝ := ∫ w in Metric.ball (0 : ℂ) 1, ‖bidiscPsi w‖ ^ 2
    let I_ddpsi : ℝ := ∫ w in Metric.ball (0 : ℂ) 1, ‖bidiscDDPsi w‖ ^ 2
    have hI_psi_pos : 0 < I_psi := by
      refine setIntegral_bidisc_ball_pos (contDiff_bidiscPsi.continuous.norm.pow 2)
        (fun _ ↦ sq_nonneg _) (Metric.mem_ball_self one_pos) ?_
      have hrIn : (0 : ℝ) ≤ bidiscBump.rIn := by
        change (0 : ℝ) ≤ 1 / 4
        norm_num
      have h0 : bidiscPsi 0 = 1 := by
        simp [bidiscPsi, bidiscBump.one_of_mem_closedBall (Metric.mem_closedBall_self hrIn)]
      rw [h0]
      norm_num
    have hI_ddpsi_pos : 0 < I_ddpsi := by
      obtain ⟨w₀, hw₀, hne0⟩ := exists_bidiscDDPsi_ne_zero
      refine setIntegral_bidisc_ball_pos (contDiff_bidiscDDPsi.continuous.norm.pow 2)
        (fun _ ↦ sq_nonneg _) hw₀ (sq_pos_of_pos (norm_pos_iff.2 hne0))
    have hI_pow_pos (k : ℕ) : 0 < ∫ w in Metric.ball (0 : ℂ) 1, ‖w ^ k‖ ^ 2 := by
      refine setIntegral_bidisc_ball_pos ((continuous_pow k).norm.pow 2)
        (fun _ ↦ sq_nonneg _) (w₀ := (2⁻¹ : ℂ))
        (by rw [Metric.mem_ball, dist_zero_right]; norm_num)
        (sq_pos_of_pos (norm_pos_iff.2 (pow_ne_zero k (by norm_num))))
    have hW_pos (k : ℕ) : 0 < ‖bidiscW k‖ := by
      have hsq : 0 < ‖bidiscW k‖ ^ 2 := by
        rw [norm_sq_bidiscW k]
        exact mul_pos (hI_pow_pos k) hI_ddpsi_pos
      exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (bidiscW k)]
    let f (k : ℕ) : L2DolbeaultForm 2 1 bidiscSet :=
      ((‖bidiscW k‖⁻¹ : ℝ) : ℂ) • bidiscW k
    have hf_mem (k : ℕ) : f k ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Complex.norm_of_nonneg (inv_nonneg.2 (hW_pos k).le),
        inv_mul_cancel₀ (hW_pos k).ne']
    have hNf_mem (k : ℕ) : dbarNeumannOperator bidiscSet 1 (f k) ∈ K :=
      hK_img ⟨f k, hf_mem k, rfl⟩
    have hNf_eq (k : ℕ) : dbarNeumannOperator bidiscSet 1 (f k) =
        ((‖bidiscW k‖⁻¹ : ℝ) : ℂ) • bidiscU k := by
      simp [f, map_smul, dbarNeumannOperator_bidiscW]
    let c : ℝ := √(I_psi / I_ddpsi)
    have hc_pos : 0 < c := Real.sqrt_pos.2 (div_pos hI_psi_pos hI_ddpsi_pos)
    have hNf_norm_sq (k : ℕ) :
        ‖dbarNeumannOperator bidiscSet 1 (f k)‖ ^ 2 = c ^ 2 := by
      rw [hNf_eq k, norm_smul, Complex.norm_of_nonneg (inv_nonneg.2 (hW_pos k).le), mul_pow,
        inv_pow, norm_sq_bidiscU k, norm_sq_bidiscW k,
        Real.sq_sqrt (div_nonneg hI_psi_pos.le hI_ddpsi_pos.le)]
      dsimp only [I_psi, I_ddpsi]
      have hpk := (hI_pow_pos k).ne'
      have hdd : (∫ w in Metric.ball (0 : ℂ) 1, ‖bidiscDDPsi w‖ ^ 2) ≠ 0 := hI_ddpsi_pos.ne'
      field_simp [hpk, hdd]
    have hNf_orth {j k : ℕ} (hjk : j ≠ k) :
        ⟪dbarNeumannOperator bidiscSet 1 (f j), dbarNeumannOperator bidiscSet 1 (f k)⟫_ℂ = 0 := by
      rw [hNf_eq j, hNf_eq k, inner_smul_left, inner_smul_right, inner_bidiscU_eq_mul j k,
        setIntegral_conj_pow_mul_pow_eq_zero hjk]
      simp
    have hdist {j k : ℕ} (hjk : j ≠ k) :
        dist (dbarNeumannOperator bidiscSet 1 (f j)) (dbarNeumannOperator bidiscSet 1 (f k)) =
          √2 * c := by
      have hsq : ‖dbarNeumannOperator bidiscSet 1 (f j) -
          dbarNeumannOperator bidiscSet 1 (f k)‖ ^ 2 = (√2 * c) ^ 2 := by
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
          (dbarNeumannOperator bidiscSet 1 (f j)) (-(dbarNeumannOperator bidiscSet 1 (f k)))
          (by rw [inner_neg_right, hNf_orth hjk, neg_zero])
        rw [← sub_eq_add_neg, norm_neg, ← sq, ← sq, ← sq, hNf_norm_sq j, hNf_norm_sq k] at hpy
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith
      rw [dist_eq_norm]
      have hnn : 0 ≤ √2 * c := by positivity
      exact (sq_eq_sq₀ (norm_nonneg _) hnn).1 hsq
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact hNf_mem
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hφ_lim.cauchySeq (√2 * c) (by positivity)
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    dsimp only [Function.comp_apply] at hlt
    rw [hdist (hφ_mono (Nat.lt_succ_self N)).ne] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hbdd, hpc, hcoerc, hne, hnotPq, hnotComp⟩

end Sharpness

end Complex
