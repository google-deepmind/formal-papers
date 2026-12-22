module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Topology.FixedPoint.AcuteAngleZero
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Finite-Dimensional Rabinowitz Linking Minimax Theorem

Establishes the finite-dimensional Rabinowitz linking minimax theorem via negative gradient flow
under both the classical Palais--Smale condition (with globally bounded Hessian) and the weaker
Cerami condition (requiring only a `C¹` gradient via localized compactly supported flows), proved
entirely under standard Lean axioms.

## Main definitions

- `TauCeti.linkingSigma`, `TauCeti.linkingSigmaBoundary`, `TauCeti.linkingGamma`: the linking
  cylinder $\Sigma(e, \tau)$, its boundary $\partial \Sigma(e, \tau)$, and the linking sphere
  $\Gamma(\rho)$ in $Y \oplus_2 Z$.

## Main results

- `TauCeti.exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary`: topological linking intersection
  property for continuous maps fixing $\partial \Sigma(e, \tau)$ pointwise.
- `TauCeti.exists_deformation_of_norm_grad_ge`: global negative-gradient deformation lemma on a
  complete real inner product space under a uniform gradient lower bound and bounded Hessian.
- `TauCeti.exists_critPt_linkingMinimax`: finite-dimensional Rabinowitz linking minimax theorem
  under the Palais--Smale condition and uniformly bounded Hessian.
- `PaperLib.SymplecticFloer.exists_deformation_of_cerami_bound`: localized negative-gradient
  deformation lemma on a finite-dimensional inner product space under a Cerami lower bound.
- `PaperLib.SymplecticFloer.exists_critPt_linkingMinimax_of_cerami`: finite-dimensional Rabinowitz
  linking minimax theorem under the Cerami condition without any global Hessian bound.

## References

- P. H. Rabinowitz, *Periodic solutions of Hamiltonian systems*, Comm. Pure Appl. Math. 31 (1978),
  157--184.
- P. Bartolo, V. Benci, and D. Fortunato, *Abstract critical point theorems and applications to
  some nonlinear problems with "strong" resonance at infinity*, Nonlinear Anal. 7 (1983), 981--1012.
- P. H. Rabinowitz, *Minimax Methods in Critical Point Theory with Applications to Differential
  Equations*, CBMS Reg. Conf. Ser. Math. 65, AMS, 1986.
- J. Mawhin and M. Willem, *Critical Point Theory and Hamiltonian Systems*, Springer, 1989.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

section LinkingGeometry

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The linking cylinder $\Sigma = \{ (y, s e) \in Y \oplus Z \mid \|y\| \le \tau,\;
0 \le s \le \tau \}$. -/
def linkingSigma (e : Z) (τ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | ‖WithLp.fst u‖ ≤ τ ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ ∧ WithLp.snd u = s • e}

/-- The boundary $\partial \Sigma$ of the linking cylinder $\Sigma$. -/
def linkingSigmaBoundary (e : Z) (τ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | u ∈ linkingSigma e τ ∧ (‖WithLp.fst u‖ = τ ∨ WithLp.snd u = 0 ∨ WithLp.snd u = τ • e)}

/-- The linking sphere $\Gamma = \{ (0, z) \in Y \oplus Z \mid \|z\| = \rho \}$. -/
def linkingGamma (ρ : ℝ) : Set (WithLp 2 (Y × Z)) :=
  {u | WithLp.fst u = 0 ∧ ‖WithLp.snd u‖ = ρ}

@[simp]
theorem mem_linkingSigma_iff {e : Z} {τ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingSigma e τ ↔
      ‖WithLp.fst u‖ ≤ τ ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ ∧ WithLp.snd u = s • e :=
  Iff.rfl

@[simp]
theorem mem_linkingSigmaBoundary_iff {e : Z} {τ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingSigmaBoundary e τ ↔
      u ∈ linkingSigma e τ ∧ (‖WithLp.fst u‖ = τ ∨ WithLp.snd u = 0 ∨ WithLp.snd u = τ • e) :=
  Iff.rfl

omit [NormedSpace ℝ Z] in
@[simp]
theorem mem_linkingGamma_iff {ρ : ℝ} {u : WithLp 2 (Y × Z)} :
    u ∈ linkingGamma (Y := Y) (Z := Z) ρ ↔ WithLp.fst u = 0 ∧ ‖WithLp.snd u‖ = ρ :=
  Iff.rfl

theorem linkingSigma_nonempty (e : Z) {τ : ℝ} (hτ : 0 ≤ τ) :
    (linkingSigma (Y := Y) e τ).Nonempty := by
  refine ⟨0, ?_, 0, le_rfl, hτ, by simp⟩
  simpa using hτ

theorem isCompact_linkingSigma [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (e : Z) {τ : ℝ} :
    IsCompact (linkingSigma (Y := Y) e τ) := by
  let Φ : (Y × ℝ) → WithLp 2 (Y × Z) := fun p ↦ WithLp.toLp 2 (p.1, p.2 • e)
  have hΦ : Continuous Φ :=
    (WithLp.prod_continuous_toLp 2 Y Z).comp
      (continuous_fst.prodMk (continuous_snd.smul continuous_const))
  have hcomp : IsCompact (closedBall (0 : Y) τ ×ˢ Icc (0 : ℝ) τ) :=
    (isCompact_closedBall (0 : Y) τ).prod isCompact_Icc
  have heq : Φ '' (closedBall (0 : Y) τ ×ˢ Icc (0 : ℝ) τ) = linkingSigma e τ := by
    ext u
    simp only [mem_image, mem_prod, mem_closedBall, dist_zero_right, mem_Icc,
      mem_linkingSigma_iff, Φ]
    constructor
    · rintro ⟨⟨y, s⟩, ⟨hy, hs0, hsτ⟩, rfl⟩
      exact ⟨hy, s, hs0, hsτ, rfl⟩
    · rintro ⟨hu1, s, hs0, hsτ, hu2⟩
      refine ⟨(WithLp.fst u, s), ⟨hu1, hs0, hsτ⟩, ?_⟩
      exact WithLp.ofLp_injective 2 (Prod.ext rfl hu2.symm)
  rw [← heq]
  exact hcomp.image hΦ

theorem exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {e : Z} (he : ‖e‖ = 1)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ)
    {h : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)} (hh : Continuous h)
    (hbdry : ∀ u ∈ linkingSigmaBoundary e τ, h u = u) :
    ∃ u ∈ linkingSigma e τ, h u ∈ linkingGamma ρ := by
  let K : Set (WithLp 2 (Y × ℝ)) := {w | ‖WithLp.fst w‖ ≤ τ ∧ 0 ≤ WithLp.snd w ∧ WithLp.snd w ≤ τ}
  let p₀ : WithLp 2 (Y × ℝ) := WithLp.toLp 2 (0, ρ)
  let embed : WithLp 2 (Y × ℝ) → WithLp 2 (Y × Z) :=
    fun w ↦ WithLp.toLp 2 (WithLp.fst w, WithLp.snd w • e)
  let G : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) :=
    fun w ↦ WithLp.toLp 2 (WithLp.fst (h (embed w)), ‖WithLp.snd (h (embed w))‖ - ρ)
  have hof1 : Continuous (fun w : WithLp 2 (Y × ℝ) ↦ WithLp.fst w) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 Y ℝ)
  have hof2 : Continuous (fun w : WithLp 2 (Y × ℝ) ↦ WithLp.snd w) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 Y ℝ)
  have hembed_cont : Continuous embed :=
    (WithLp.prod_continuous_toLp 2 Y Z).comp (hof1.prodMk (hof2.smul continuous_const))
  have hG_cont : Continuous G := by
    have h1 : Continuous fun w : WithLp 2 (Y × ℝ) ↦ WithLp.fst (h (embed w)) :=
      continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 Y Z).comp (hh.comp hembed_cont))
    have h2 : Continuous fun w : WithLp 2 (Y × ℝ) ↦ ‖WithLp.snd (h (embed w))‖ - ρ :=
      (continuous_norm.comp
        (continuous_snd.comp
          ((WithLp.prod_continuous_ofLp 2 Y Z).comp (hh.comp hembed_cont)))).sub continuous_const
    exact (WithLp.prod_continuous_toLp 2 Y ℝ).comp (h1.prodMk h2)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {w : WithLp 2 (Y × ℝ) | ‖WithLp.fst w‖ ≤ τ} :=
      isClosed_le (continuous_norm.comp hof1) continuous_const
    have h2 : IsClosed {w : WithLp 2 (Y × ℝ) | 0 ≤ WithLp.snd w} :=
      isClosed_le continuous_const hof2
    have h3 : IsClosed {w : WithLp 2 (Y × ℝ) | WithLp.snd w ≤ τ} :=
      isClosed_le hof2 continuous_const
    exact h1.inter (h2.inter h3)
  have hK_open_sub :
      {w : WithLp 2 (Y × ℝ) | ‖WithLp.fst w‖ < τ ∧ 0 < WithLp.snd w ∧ WithLp.snd w < τ} ⊆
        interior K := by
    refine interior_maximal (fun w ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) ?_
    exact (isOpen_lt (continuous_norm.comp hof1) continuous_const).inter
      ((isOpen_lt continuous_const hof2).inter (isOpen_lt hof2 continuous_const))
  have hG_frontier : ∀ w ∈ K, w ∉ interior K → G w = w - p₀ := by
    intro w hw hnotint
    have hbd_case : ‖WithLp.fst w‖ = τ ∨ WithLp.snd w = 0 ∨ WithLp.snd w = τ := by
      by_contra hnot
      push Not at hnot
      exact hnotint (hK_open_sub ⟨lt_of_le_of_ne hw.1 hnot.1,
        lt_of_le_of_ne hw.2.1 (Ne.symm hnot.2.1), lt_of_le_of_ne hw.2.2 hnot.2.2⟩)
    have hmem_bd : embed w ∈ linkingSigmaBoundary e τ := by
      refine ⟨⟨hw.1, WithLp.snd w, hw.2.1, hw.2.2, rfl⟩, ?_⟩
      rcases hbd_case with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by change WithLp.snd w • e = 0; rw [h2, zero_smul]))
      · exact Or.inr (Or.inr (by change WithLp.snd w • e = τ • e; rw [h3]))
    have hfix := hbdry (embed w) hmem_bd
    have hnorm2 : ‖WithLp.snd w • e‖ = WithLp.snd w := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hw.2.1]
    apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simp [G, hfix, embed, p₀])
      (by simp [G, hfix, embed, p₀, hnorm2])
  classical
  let Gt : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) := fun w ↦ if w ∈ K then G w else w - p₀
  have hGt_cont : Continuous Gt := by
    rw [← continuousOn_univ]
    have hunion : K ∪ (interior K)ᶜ = Set.univ := by
      ext w
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hw : w ∈ interior K
      · exact Or.inl (interior_subset hw)
      · exact Or.inr hw
    rw [← hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK_closed isOpen_interior.isClosed_compl
    · exact hG_cont.continuousOn.congr fun w hw ↦ by simp [Gt, hw]
    · refine ((continuous_id.sub (continuous_const (y := p₀))) :
          Continuous fun w : WithLp 2 (Y × ℝ) ↦ w - p₀).continuousOn.congr fun w hw ↦ ?_
      change (if w ∈ K then G w else w - p₀) = w - p₀
      split_ifs with hmem
      · exact hG_frontier w hmem hw
      · rfl
  let P : WithLp 2 (Y × ℝ) → WithLp 2 (Y × ℝ) := fun u ↦ Gt (p₀ + u)
  have hP_cont : Continuous P := hGt_cont.comp (continuous_const.add continuous_id)
  let Rbig : ℝ := 2 * τ + 1
  have hτ_pos : 0 < τ := hρ.trans hρτ
  have hRbig_pos : 0 < Rbig := by positivity
  have hp₀_mem : p₀ ∈ K := ⟨by simp [p₀, hτ_pos.le], hρ.le, hρτ.le⟩
  have hnotK_of_norm : ∀ u : WithLp 2 (Y × ℝ), ‖u‖ = Rbig → p₀ + u ∉ K := by
    intro u hu hmem
    have h1 : ‖WithLp.fst u‖ ≤ τ := by
      have h1' : ‖WithLp.fst (p₀ + u)‖ ≤ τ := hmem.1
      have hf : WithLp.fst (p₀ + u) = WithLp.fst u := by simp [p₀]
      rwa [hf] at h1'
    have h2 : |WithLp.snd u| ≤ τ := by
      have hlo : 0 ≤ WithLp.snd (p₀ + u) := hmem.2.1
      have hhi : WithLp.snd (p₀ + u) ≤ τ := hmem.2.2
      have hs : WithLp.snd (p₀ + u) = ρ + WithLp.snd u := by simp [p₀]
      rw [hs] at hlo hhi
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ‖u‖ ^ 2 ≤ 2 * τ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsq1 : ‖WithLp.fst u‖ ^ 2 ≤ τ ^ 2 := by nlinarith [norm_nonneg (WithLp.fst u)]
      have hsq2 : ‖WithLp.snd u‖ ^ 2 ≤ τ ^ 2 := by
        rw [Real.norm_eq_abs]
        nlinarith [abs_nonneg (WithLp.snd u)]
      linarith
    rw [hu] at hsq
    nlinarith
  obtain ⟨u, _, hu0⟩ := exists_zero_of_inner_pos_on_sphere hP_cont hRbig_pos fun u hu ↦ by
    have hnot := hnotK_of_norm u hu
    have hPu : P u = u := by simp [P, Gt, hnot]
    rw [hPu, real_inner_self_eq_norm_sq, hu]
    exact sq_pos_of_pos hRbig_pos
  have hw_mem : p₀ + u ∈ K := by
    by_contra hnot
    have hu_eq : u = 0 := by simpa [P, Gt, hnot] using hu0
    rw [hu_eq, add_zero] at hnot
    exact hnot hp₀_mem
  have hGw : G (p₀ + u) = 0 := by simpa [P, Gt, hw_mem] using hu0
  refine ⟨embed (p₀ + u), ⟨hw_mem.1, WithLp.snd (p₀ + u), hw_mem.2.1, hw_mem.2.2, rfl⟩, ?_⟩
  have h1 : WithLp.fst (G (p₀ + u)) = 0 := by rw [hGw]; rfl
  have h2 : WithLp.snd (G (p₀ + u)) = 0 := by rw [hGw]; rfl
  refine ⟨h1, ?_⟩
  change ‖WithLp.snd (h (embed (p₀ + u)))‖ - ρ = 0 at h2
  linarith

end LinkingGeometry

section DeformationFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Shared mean-value energy-drop contradiction along a monotone descent trajectory. -/
private lemma energy_drop_of_antitone_rate {f : ℝ → ℝ} {c ε α T : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hT : T = 2 * ε / α + 1)
    (hf0 : f 0 ≤ c + ε) (hdiff : ∀ t : ℝ, DifferentiableAt ℝ f t) (hanti : Antitone f)
    (hrate : ∀ t ∈ Icc (0 : ℝ) T, c - ε ≤ f t → f t ≤ c + ε → deriv f t ≤ -α) :
    f T ≤ c - ε := by
  have hT_pos : 0 < T := by rw [hT]; positivity
  by_contra hgt
  push Not at hgt
  have hrate' : ∀ t ∈ Icc (0 : ℝ) T, deriv f t ≤ -α := fun t ⟨ht0, htT⟩ ↦
    hrate t ⟨ht0, htT⟩ (hgt.le.trans (hanti htT)) ((hanti ht0).trans hf0)
  have hdiff_le : f T - f 0 ≤ -α * (T - 0) := by
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv
      (f := fun s ↦ -f s) (D := Icc 0 T) (C := α) (convex_Icc 0 T)
      (fun t _ ↦ (hdiff t).neg.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdiff t).neg.differentiableWithinAt)
      (fun t ht ↦ by
        have hneg : HasDerivAt (fun s ↦ -f s) (-(deriv f t)) t := (hdiff t).hasDerivAt.neg
        rw [hneg.deriv]
        linarith [hrate' t (interior_subset ht)])
      0 (left_mem_Icc.mpr hT_pos.le) T (right_mem_Icc.mpr hT_pos.le) hT_pos.le
    linarith
  have hTmul : α * T = 2 * ε + α := by rw [hT]; field_simp [hα.ne']
  linarith

private noncomputable def unitNormalize (v : V) : V :=
  (1 + ‖v‖ ^ 2)⁻¹ • v

private lemma hasFDerivAt_unitNormalize (v : V) :
    HasFDerivAt (unitNormalize (V := V))
      ((1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V -
        ((2 / (1 + ‖v‖ ^ 2) ^ 2) • innerSL ℝ v).smulRight v) v := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hnorm_sq : HasFDerivAt (fun x : V ↦ 1 + ‖x‖ ^ 2) (2 • innerSL ℝ v) v := by
    have h1 : HasFDerivAt (fun x : V ↦ inner ℝ x x) (2 • innerSL ℝ v) v := by
      have hid : HasFDerivAt (fun x : V ↦ x) (ContinuousLinearMap.id ℝ V) v := hasFDerivAt_id v
      have h := hid.inner ℝ hid
      convert h using 1
      ext w
      simp [two_smul, real_inner_comm]
    have h2 : (fun x : V ↦ 1 + ‖x‖ ^ 2) = (fun x : V ↦ (1 : ℝ) + inner ℝ x x) := by
      ext x
      rw [real_inner_self_eq_norm_sq]
    rw [h2]
    exact h1.const_add (1 : ℝ)
  have hinv : HasFDerivAt (fun x : V ↦ (1 + ‖x‖ ^ 2)⁻¹)
      (-((1 + ‖v‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ v)) v :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hnorm_sq
  have hsmul := hinv.smul (hasFDerivAt_id v)
  have hderiv_eq :
      (1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V -
          ((2 / (1 + ‖v‖ ^ 2) ^ 2) • innerSL ℝ v).smulRight v =
        (1 + ‖v‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ V +
          (-((1 + ‖v‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ v)).smulRight v := by
    ext w
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    congr 1
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hderiv_eq]
  exact hsmul

private lemma norm_fderiv_unitNormalize_le (v h : V) :
    ‖fderiv ℝ (unitNormalize (V := V)) v h‖ ≤ 2 * ‖h‖ := by
  rw [(hasFDerivAt_unitNormalize v).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  calc
    ‖(1 + ‖v‖ ^ 2)⁻¹ • h - ((2 / (1 + ‖v‖ ^ 2) ^ 2) * inner ℝ v h) • v‖
      ≤ ‖(1 + ‖v‖ ^ 2)⁻¹ • h‖ + ‖((2 / (1 + ‖v‖ ^ 2) ^ 2) * inner ℝ v h) • v‖ :=
        norm_sub_le _ _
    _ = (1 + ‖v‖ ^ 2)⁻¹ * ‖h‖ + (2 / (1 + ‖v‖ ^ 2) ^ 2) * |inner ℝ v h| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), abs_mul,
          abs_of_pos (div_pos two_pos (sq_pos_of_pos hpos)), mul_assoc]
    _ ≤ (1 + ‖v‖ ^ 2)⁻¹ * ‖h‖ + (2 / (1 + ‖v‖ ^ 2) ^ 2) * (‖v‖ * ‖h‖) * ‖v‖ := by
        gcongr
        exact abs_real_inner_le_norm v h
    _ = ((1 + 3 * ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) ^ 2) * ‖h‖ := by
        field_simp [hpos.ne']
        ring
    _ ≤ 2 * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        nlinarith [sq_nonneg (‖v‖ ^ 2)]

private lemma norm_unitNormalize_le (v : V) : ‖unitNormalize v‖ ≤ ‖v‖ / (1 + ‖v‖ ^ 2) := by
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  rw [unitNormalize, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]

theorem exists_deformation_of_norm_grad_ge [CompleteSpace V] {F : V → ℝ} {gF : V → V}
    {L c ε δ : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hδ : 0 < δ)
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF_diff : Differentiable ℝ gF)
    (hgF_bound : ∀ x, ‖fderiv ℝ gF x‖ ≤ L)
    (hgrad_lb : ∀ x, |F x - c| ≤ 2 * ε → δ ≤ ‖gF x‖) :
    ∃ η : V → V, Continuous η ∧
      (∀ x, F x ≤ c - 2 * ε → η x = x) ∧
      (∀ x, F x ≤ c + ε → F (η x) ≤ c - ε) := by
  let ψ : ContDiffBump c := ⟨ε, 2 * ε, hε, by linarith⟩
  have hψ_smooth : ContDiff ℝ (2 : ℕ∞) (ψ : ℝ → ℝ) := ψ.contDiff
  have hψ_diff : Differentiable ℝ (ψ : ℝ → ℝ) := hψ_smooth.differentiable (by norm_num)
  have hψ_deriv_cont : Continuous (deriv (ψ : ℝ → ℝ)) :=
    hψ_smooth.continuous_deriv (by norm_num)
  obtain ⟨Cψ₀, hCψ₀⟩ :=
    (isCompact_closedBall c (2 * ε)).exists_bound_of_continuousOn hψ_deriv_cont.continuousOn
  let Cψ : ℝ := max Cψ₀ 0
  have hCψ_nonneg : 0 ≤ Cψ := le_max_right _ _
  have hψ_deriv_bound : ∀ t : ℝ, ‖deriv (ψ : ℝ → ℝ) t‖ ≤ Cψ := by
    intro t
    by_cases ht : t ∈ closedBall c (2 * ε)
    · exact (hCψ₀ t ht).trans (le_max_left _ _)
    · have hzero : deriv (ψ : ℝ → ℝ) t = 0 := by
        have hopen : IsOpen (closedBall c (2 * ε))ᶜ := isClosed_closedBall.isOpen_compl
        have hev : (ψ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
          filter_upwards [hopen.mem_nhds ht] with s hs
          simp only [mem_compl_iff, mem_closedBall, not_le] at hs
          exact ψ.zero_of_le_dist hs.le
        simpa using hev.deriv_eq
      rw [hzero, norm_zero]
      exact hCψ_nonneg
  let W : V → V := fun x ↦ -(ψ (F x)) • unitNormalize (gF x)
  have hW_diff : Differentiable ℝ W := by
    intro x
    have h1 : DifferentiableAt ℝ (fun y ↦ -(ψ (F y))) x :=
      ((hψ_diff (F x)).comp x (hF x).differentiableAt).neg
    have h2 : DifferentiableAt ℝ (fun y ↦ unitNormalize (gF y)) x :=
      (hasFDerivAt_unitNormalize (gF x)).differentiableAt.comp x (hgF_diff x)
    exact h1.smul h2
  have hW_fderiv_bound : ∀ x, ‖fderiv ℝ W x‖ ≤ Cψ + 2 * L := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have hF' : HasFDerivAt F (innerSL ℝ (gF x)) x := hF x
    have hψ' : HasDerivAt (fun t ↦ -(ψ t)) (-(deriv (ψ : ℝ → ℝ) (F x))) (F x) :=
      (hψ_diff (F x)).hasDerivAt.neg
    have h1 : HasFDerivAt (fun y ↦ -(ψ (F y)))
        (-(deriv (ψ : ℝ → ℝ) (F x)) • innerSL ℝ (gF x)) x :=
      hψ'.comp_hasFDerivAt x hF'
    have h2 : HasFDerivAt (fun y ↦ unitNormalize (gF y))
        ((fderiv ℝ (unitNormalize (V := V)) (gF x)).comp (fderiv ℝ gF x)) x :=
      (hasFDerivAt_unitNormalize (gF x)).differentiableAt.hasFDerivAt.comp x
        (hgF_diff x).hasFDerivAt
    have hW' : HasFDerivAt W
        (-(ψ (F x)) • (fderiv ℝ (unitNormalize (V := V)) (gF x)).comp (fderiv ℝ gF x) +
          (-(deriv (ψ : ℝ → ℝ) (F x)) • innerSL ℝ (gF x)).smulRight (unitNormalize (gF x))) x :=
      h1.smul h2
    rw [hW'.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hpos : 0 < 1 + ‖gF x‖ ^ 2 := by positivity
    have hterm1 :
        ‖(-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖ ≤
          Cψ * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg]
      calc
        |deriv (ψ : ℝ → ℝ) (F x)| * |inner ℝ (gF x) h| * ‖unitNormalize (gF x)‖
          ≤ Cψ * (‖gF x‖ * ‖h‖) * (‖gF x‖ / (1 + ‖gF x‖ ^ 2)) := by
            have h1' : |deriv (ψ : ℝ → ℝ) (F x)| ≤ Cψ := by
              simpa [Real.norm_eq_abs] using hψ_deriv_bound (F x)
            have h2' : |inner ℝ (gF x) h| ≤ ‖gF x‖ * ‖h‖ := abs_real_inner_le_norm (gF x) h
            have h3' : ‖unitNormalize (gF x)‖ ≤ ‖gF x‖ / (1 + ‖gF x‖ ^ 2) :=
              norm_unitNormalize_le (gF x)
            gcongr
        _ = Cψ * (‖gF x‖ ^ 2 / (1 + ‖gF x‖ ^ 2)) * ‖h‖ := by ring
        _ ≤ Cψ * 1 * ‖h‖ := by
            have hle : ‖gF x‖ ^ 2 / (1 + ‖gF x‖ ^ 2) ≤ 1 := by
              rw [div_le_one hpos]
              linarith
            gcongr
        _ = Cψ * ‖h‖ := by rw [mul_one]
    have hterm2 :
        ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖ ≤
          2 * L * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ψ.nonneg]
      calc
        ψ (F x) * ‖fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖
          ≤ 1 * (2 * ‖fderiv ℝ gF x h‖) :=
            mul_le_mul ψ.le_one (norm_fderiv_unitNormalize_le _ _) (norm_nonneg _) zero_le_one
        _ ≤ 2 * (‖fderiv ℝ gF x‖ * ‖h‖) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left ((fderiv ℝ gF x).le_opNorm h) (by norm_num)
        _ ≤ 2 * (L * ‖h‖) := by
            gcongr
            exact hgF_bound x
        _ = 2 * L * ‖h‖ := by ring
    calc
      ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h) +
          (-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖
        ≤ ‖-(ψ (F x)) • fderiv ℝ (unitNormalize (V := V)) (gF x) (fderiv ℝ gF x h)‖ +
          ‖(-(deriv (ψ : ℝ → ℝ) (F x)) * inner ℝ (gF x) h) • unitNormalize (gF x)‖ :=
            norm_add_le _ _
      _ ≤ 2 * L * ‖h‖ + Cψ * ‖h‖ := add_le_add hterm2 hterm1
      _ = (Cψ + 2 * L) * ‖h‖ := by ring
  let K : NNReal := ⟨Cψ + 2 * L, by positivity⟩
  have hW_lip : LipschitzWith K W :=
    lipschitzWith_of_nnNorm_fderiv_le hW_diff fun x ↦ by exact_mod_cast hW_fderiv_bound x
  let α : ℝ := δ ^ 2 / (1 + δ ^ 2)
  have hα_pos : 0 < α := by positivity
  let T : ℝ := 2 * ε / α + 1
  let η : V → V := fun x ↦ ODE.globalSolution W hW_lip x T
  refine ⟨η, ?_, ?_, ?_⟩
  · exact (ODE.continuous_globalSolution W hW_lip).comp (continuous_const.prodMk continuous_id)
  · intro x hx
    have hψx : ψ (F x) = 0 := by
      refine ψ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hWx : W x = 0 := by simp [W, hψx]
    have hconst : (fun _ : ℝ ↦ x) = ODE.globalSolution W hW_lip x :=
      ODE.eq_globalSolution W hW_lip fun t ↦ by
        simpa [hWx] using hasDerivAt_const t x
    exact (congrFun hconst T).symm
  · intro x hx
    let φ : ℝ → V := ODE.globalSolution W hW_lip x
    have hderiv_comp : ∀ t : ℝ,
        HasDerivAt (fun s ↦ F (φ s))
          (-(ψ (F (φ t))) * (‖gF (φ t)‖ ^ 2 / (1 + ‖gF (φ t)‖ ^ 2))) t := by
      intro t
      have hsol := ODE.hasDerivAt_globalSolution W hW_lip x t
      have hcomp := (hF (φ t)).comp_hasDerivAt t hsol
      have hval :
          innerSL ℝ (gF (φ t)) (W (φ t)) =
            -(ψ (F (φ t))) * (‖gF (φ t)‖ ^ 2 / (1 + ‖gF (φ t)‖ ^ 2)) := by
        simp only [innerSL_apply_apply, W, unitNormalize, inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      rw [← hval]
      exact hcomp
    have hanti : Antitone (fun s ↦ F (φ s)) := by
      refine antitone_of_deriv_nonpos (fun t ↦ (hderiv_comp t).differentiableAt) fun t ↦ ?_
      rw [(hderiv_comp t).deriv]
      have hnonneg : 0 ≤ ψ (F (φ t)) * (‖gF (φ t)‖ ^ 2 / (1 + ‖gF (φ t)‖ ^ 2)) :=
        mul_nonneg ψ.nonneg (div_nonneg (sq_nonneg _) (by positivity))
      linarith
    refine energy_drop_of_antitone_rate hε hα_pos rfl
      (by simpa [φ, ODE.globalSolution_zero] using hx)
      (fun t ↦ (hderiv_comp t).differentiableAt) hanti fun t _ hlo hhi ↦ ?_
    have habs : |F (φ t) - c| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    have hψ1 : ψ (F (φ t)) = 1 :=
      ψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using habs)
    have hg_ge : δ ≤ ‖gF (φ t)‖ := hgrad_lb _ (habs.trans (by linarith))
    rw [(hderiv_comp t).deriv, hψ1, neg_one_mul, neg_le_neg_iff]
    set r := ‖gF (φ t)‖
    have hr2 : δ ^ 2 ≤ r ^ 2 := by nlinarith
    have hdpos : 0 < 1 + δ ^ 2 := by positivity
    have hrpos : 0 < 1 + r ^ 2 := by positivity
    dsimp only [α]
    rw [div_le_div_iff₀ hdpos hrpos]
    nlinarith

end DeformationFlow

section LinkingMinimax

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Shared weighted strip lower bound on a finite-dimensional real inner product space: if `F` has
no critical points at level `c > 0` and satisfies sequential boundedness under a continuous
positive weight `w`, then `w(x) ‖gF(x)‖` is bounded away from `0` on some strip
`|F(x) - c| ≤ 2 ε` with `2 ε < c`. -/
private lemma exists_strip_weighted_grad_lb {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : V → ℝ} {gF : V → V} {w : V → ℝ} {c : ℝ}
    (hc : 0 < c) (hF_cont : Continuous F) (hgF_cont : Continuous gF)
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hnocrit_c : ∀ x : V, F x = c → gF x ≠ 0)
    (hComp : ∀ u : ℕ → V,
      Tendsto (F ∘ u) atTop (𝓝 c) →
      Tendsto (fun k ↦ w (u k) * ‖gF (u k)‖) atTop (𝓝 0) →
      Bornology.IsBounded (Set.range u)) :
    ∃ ε > 0, 2 * ε < c ∧
      ∃ δ > 0, ∀ x : V, |F x - c| ≤ 2 * ε → δ ≤ w x * ‖gF x‖ := by
  by_contra hnone
  push Not at hnone
  have hseq : ∀ k : ℕ, ∃ x : V,
      |F x - c| ≤ min (c / 2) (1 / ((k : ℝ) + 1)) ∧
        w x * ‖gF x‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let εk : ℝ := min (c / 4) (1 / (2 * ((k : ℝ) + 1)))
    have hεk_pos : 0 < εk := lt_min (by positivity) (by positivity)
    have h2εk : 2 * εk < c := by
      have hle : εk ≤ c / 4 := min_le_left _ _
      linarith
    obtain ⟨x, hxF, hxg⟩ := hnone εk hεk_pos h2εk (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨x, ?_, hxg⟩
    have hle1 : 2 * εk ≤ c / 2 := by
      linarith [min_le_left (c / 4) (1 / (2 * ((k : ℝ) + 1)))]
    have hle2 : 2 * εk ≤ 1 / ((k : ℝ) + 1) := by
      have h' : εk ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have heq : 2 * (1 / (2 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
        field_simp [hpos.ne']
      linarith
    exact hxF.trans (le_min hle1 hle2)
  choose u huF hug using hseq
  have hF_lim : Tendsto (F ∘ u) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Function.comp_apply, Real.dist_eq]
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact ((huF k).trans (min_le_right _ _)).trans_lt (hk1.trans_lt hN)
  have hw_lim : Tendsto (fun k ↦ w (u k) * ‖gF (u k)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hw_pos _).le (norm_nonneg _))]
    have hk1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact lt_trans (lt_of_lt_of_le (hug k) hk1) hN
  have hbdd : Bornology.IsBounded (Set.range u) := hComp u hF_lim hw_lim
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : V)
  obtain ⟨x₀, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : V) R).tendsto_subseq fun k ↦ hR ⟨k, rfl⟩
  have hFx₀ : F x₀ = c := tendsto_nhds_unique
    ((hF_cont.tendsto x₀).comp hφ_lim) (hF_lim.comp hφ_mono.tendsto_atTop)
  have hprod_zero : w x₀ * ‖gF x₀‖ = 0 := tendsto_nhds_unique
    (((hw_cont.mul (continuous_norm.comp hgF_cont)).tendsto x₀).comp hφ_lim)
    (hw_lim.comp hφ_mono.tendsto_atTop)
  have hgx₀_norm : ‖gF x₀‖ = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h | h
    · linarith [hw_pos x₀]
    · exact h
  exact hnocrit_c x₀ hFx₀ (norm_eq_zero.mp hgx₀_norm)

omit [FiniteDimensional ℝ Z] in
/-- Abstract finite-dimensional Rabinowitz linking minimax engine from any localized deformation
oracle at non-critical positive levels. -/
private lemma exists_critPt_linkingMinimax_of_deformation
    {e : Z} (he : ‖e‖ = 1) {ρ τ γ : ℝ}
    (hρ : 0 < ρ) (hρτ : ρ < τ)
    {F : WithLp 2 (Y × Z) → ℝ} {gF : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)}
    (hF_cont : Continuous F)
    (hGamma : ∀ u ∈ linkingGamma (Y := Y) (Z := Z) ρ, γ ≤ F u)
    (hBdry : ∀ u ∈ linkingSigmaBoundary (Y := Y) e τ, F u ≤ 0)
    (hdeform : ∀ c : ℝ, γ ≤ c → (∀ x : WithLp 2 (Y × Z), F x = c → gF x ≠ 0) →
      ∃ ε > 0, 2 * ε < c ∧ ∀ R₀ : ℝ, 0 ≤ R₀ →
        ∃ η : WithLp 2 (Y × Z) → WithLp 2 (Y × Z), Continuous η ∧
          (∀ x, F x ≤ c - 2 * ε → η x = x) ∧
          (∀ x, ‖x‖ ≤ R₀ → F x ≤ c + ε → F (η x) ≤ c - ε)) :
    ∃ x : WithLp 2 (Y × Z), gF x = 0 ∧ γ ≤ F x := by
  let cyl : Set (WithLp 2 (Y × Z)) := linkingSigma (Y := Y) e τ
  let bdry : Set (WithLp 2 (Y × Z)) := linkingSigmaBoundary (Y := Y) e τ
  have hcyl_comp : IsCompact cyl := isCompact_linkingSigma e
  have hτ_pos : 0 < τ := hρ.trans hρτ
  have hcyl_ne : cyl.Nonempty := linkingSigma_nonempty e hτ_pos.le
  let ℋ : Set (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) :=
    {h | Continuous h ∧ ∀ u ∈ bdry, h u = u}
  let val : (WithLp 2 (Y × Z) → WithLp 2 (Y × Z)) → ℝ := fun h ↦ sSup (F '' (h '' cyl))
  have hval_bddAbove : ∀ h ∈ ℋ, BddAbove (F '' (h '' cyl)) := fun h hh ↦
    ((hcyl_comp.image hh.1).image hF_cont).bddAbove
  have hval_ge_γ : ∀ h ∈ ℋ, γ ≤ val h := by
    intro h hh
    obtain ⟨u, hucyl, huΓ⟩ :=
      exists_mem_linkingGamma_of_eqOn_linkingSigmaBoundary he hρ hρτ hh.1 hh.2
    exact (hGamma (h u) huΓ).trans
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩)
  let S : Set ℝ := val '' ℋ
  have hS_ne : S.Nonempty := ⟨val id, id, ⟨continuous_id, fun _ _ ↦ rfl⟩, rfl⟩
  have hS_bddBelow : BddBelow S := ⟨γ, by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh⟩
  let c : ℝ := sInf S
  have hc_ge : γ ≤ c := le_csInf hS_ne (by rintro _ ⟨h, hh, rfl⟩; exact hval_ge_γ h hh)
  by_contra hnocrit
  push Not at hnocrit
  have hnocrit_c : ∀ x : WithLp 2 (Y × Z), F x = c → gF x ≠ 0 := fun x hFx hg0 ↦ by
    linarith [hnocrit x hg0]
  obtain ⟨ε, hε, h2εc, hη_of_R₀⟩ := hdeform c hc_ge hnocrit_c
  have hex_h : ∃ h ∈ ℋ, val h < c + ε := by
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne (show c < c + ε by linarith)
    rcases hyS with ⟨h, hh, rfl⟩
    exact ⟨h, hh, hy_lt⟩
  obtain ⟨h, hh, hval_lt⟩ := hex_h
  obtain ⟨R₀₀, hR₀₀⟩ :=
    (hcyl_comp.image hh.1).exists_bound_of_continuousOn continuous_id.continuousOn
  let R₀ : ℝ := max R₀₀ 0
  have hh_norm_le : ∀ u ∈ cyl, ‖h u‖ ≤ R₀ := fun u hu ↦
    (hR₀₀ (h u) ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  obtain ⟨η, hη_cont, hη_fix, hη_push⟩ := hη_of_R₀ R₀ (le_max_right _ _)
  have hηh_mem : η ∘ h ∈ ℋ := by
    refine ⟨hη_cont.comp hh.1, fun u hu ↦ ?_⟩
    rw [Function.comp_apply, hh.2 u hu]
    exact hη_fix u ((hBdry u hu).trans (by linarith))
  have hval_le : val (η ∘ h) ≤ c - ε := by
    refine csSup_le ((hcyl_ne.image _).image F) ?_
    rintro _ ⟨_, ⟨u, hucyl, rfl⟩, rfl⟩
    have hFhu : F (h u) ≤ c + ε :=
      (le_csSup (hval_bddAbove h hh) ⟨h u, ⟨u, hucyl, rfl⟩, rfl⟩).trans hval_lt.le
    exact hη_push (h u) (hh_norm_le u hucyl) hFhu
  have hc_le : c ≤ val (η ∘ h) := csInf_le hS_bddBelow ⟨η ∘ h, hηh_mem, rfl⟩
  linarith

/-- **Finite-dimensional Rabinowitz linking theorem:** let $F \colon Y \oplus Z \to \mathbb{R}$ be
a differentiable functional with differentiable gradient $g_F$ having uniformly bounded derivative
$\|Dg_F(x)\| \le L$. If $F|_{\Gamma(\rho)} \ge \gamma > 0$, $F|_{\partial \Sigma(e, \tau)} \le 0$,
and every Palais--Smale sequence at a positive level is bounded, then $F$ admits a critical point
$x$ with $F(x) \ge \gamma$. -/
theorem exists_critPt_linkingMinimax
    {e : Z} (he : ‖e‖ = 1) {ρ τ γ L : ℝ}
    (hρ : 0 < ρ) (hρτ : ρ < τ) (hγ : 0 < γ) (hL : 0 ≤ L)
    {F : WithLp 2 (Y × Z) → ℝ} {gF : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF_diff : Differentiable ℝ gF)
    (hgF_bound : ∀ x, ‖fderiv ℝ gF x‖ ≤ L)
    (hGamma : ∀ u ∈ linkingGamma (Y := Y) (Z := Z) ρ, γ ≤ F u)
    (hBdry : ∀ u ∈ linkingSigmaBoundary (Y := Y) e τ, F u ≤ 0)
    (hPS : ∀ c : ℝ, 0 < c → ∀ u : ℕ → WithLp 2 (Y × Z),
      Tendsto (F ∘ u) atTop (𝓝 c) →
      Tendsto (fun k ↦ ‖gF (u k)‖) atTop (𝓝 0) →
      Bornology.IsBounded (Set.range u)) :
    ∃ x : WithLp 2 (Y × Z), gF x = 0 ∧ γ ≤ F x := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  refine exists_critPt_linkingMinimax_of_deformation he hρ hρτ hF_cont hGamma hBdry
    fun c hc_ge hnocrit_c ↦ ?_
  have hc_pos : 0 < c := hγ.trans_le hc_ge
  obtain ⟨ε, hε, h2εc, δ, hδ, hgrad_lb⟩ :=
    exists_strip_weighted_grad_lb (w := fun _ ↦ (1 : ℝ)) hc_pos hF_cont hgF_diff.continuous
      continuous_const (fun _ ↦ one_pos) hnocrit_c fun u hFu hgu ↦
      hPS c hc_pos u hFu (by simpa using hgu)
  obtain ⟨η, hη_cont, hη_fix, hη_push⟩ :=
    exists_deformation_of_norm_grad_ge hL hε hδ hF hgF_diff hgF_bound fun x hx ↦ by
      simpa using hgrad_lb x hx
  exact ⟨ε, hε, h2εc, fun _ _ ↦ ⟨η, hη_cont, hη_fix, fun x _ hx ↦ hη_push x hx⟩⟩

end LinkingMinimax

end TauCeti

namespace PaperLib.SymplecticFloer

section CeramiDeformation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma contDiff_one_of_hasFDerivAt_innerSL {F : V → ℝ} {gF : V → V}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x) (hgF : ContDiff ℝ 1 gF) :
    ContDiff ℝ 1 F := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hF x).differentiableAt, ?_⟩
  have heq : fderiv ℝ F = fun x ↦ innerSL ℝ (gF x) := funext fun x ↦ (hF x).fderiv
  rw [heq]
  exact (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).continuous.comp hgF.continuous

private lemma cerami_weight_inner_bound (x v : V) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    2 * inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
      1 + ‖x‖ ^ 2 := by
  have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hden : 0 < 1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2 := by positivity
  have hnorm_smul :
      ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ ≤
        ((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hs0, abs_of_pos (div_pos h1x hden)]
    calc
      s * ((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) * ‖v‖)
        ≤ 1 * ((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) * ‖v‖) := by gcongr
      _ = ((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by ring
  have hinner :
      inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
        ‖x‖ * ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ :=
    real_inner_le_norm _ _
  have hstep :
      2 * inner ℝ x (-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)) ≤
        (2 * ‖x‖ * ((1 + ‖x‖ ^ 2) * ‖v‖)) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) := by
    have hmul :
        ‖x‖ * ‖-s • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) • v)‖ ≤
          ‖x‖ * (((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hnorm_smul (norm_nonneg x)
    linarith [show 2 * (‖x‖ * (((1 + ‖x‖ ^ 2) * ‖v‖) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2))) =
      (2 * ‖x‖ * ((1 + ‖x‖ ^ 2) * ‖v‖)) / (1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2) by ring]
  refine hstep.trans ?_
  rw [div_le_iff₀ hden]
  have hkey : 2 * ‖x‖ * ‖v‖ ≤ 1 + (1 + ‖x‖ ^ 2) * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖x‖ * ‖v‖), sq_nonneg ‖v‖]
  nlinarith

private lemma cerami_exp_norm_sq_bound [CompleteSpace V]
    {W : V → V} {K : NNReal} (hW : LipschitzWith K W)
    (hgrow : ∀ y : V, 2 * inner ℝ y (W y) ≤ 1 + ‖y‖ ^ 2)
    (x : V) {t : ℝ} (ht : 0 ≤ t) :
    1 + ‖ODE.globalSolution W hW x t‖ ^ 2 ≤ Real.exp t * (1 + ‖x‖ ^ 2) := by
  let φ : ℝ → V := ODE.globalSolution W hW x
  let E : ℝ → ℝ := fun s ↦ Real.exp (-s) * (1 + ‖φ s‖ ^ 2)
  have hE_deriv : ∀ s : ℝ,
      HasDerivAt E
        (Real.exp (-s) * (2 * inner ℝ (φ s) (W (φ s)) - (1 + ‖φ s‖ ^ 2))) s := by
    intro s
    have hsol : HasDerivAt φ (W (φ s)) s := ODE.hasDerivAt_globalSolution W hW x s
    have hnorm_sq : HasDerivAt (fun r ↦ 1 + ‖φ r‖ ^ 2) (2 * inner ℝ (φ s) (W (φ s))) s := by
      have h1 : HasDerivAt (fun r ↦ inner ℝ (φ r) (φ r)) (2 * inner ℝ (φ s) (W (φ s))) s := by
        convert hsol.inner ℝ hsol using 1
        rw [real_inner_comm (W (φ s)) (φ s)]
        ring
      have heq : (fun r ↦ 1 + ‖φ r‖ ^ 2) = (fun r ↦ (1 : ℝ) + inner ℝ (φ r) (φ r)) := by
        ext r
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact h1.const_add (1 : ℝ)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      have h := (hasDerivAt_id s).neg.exp
      simpa using h
    convert hexp.mul hnorm_sq using 1
    ring
  have hE_anti : Antitone E := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hE_deriv s).differentiableAt) fun s ↦ ?_
    rw [(hE_deriv s).deriv]
    have hsub : 2 * inner ℝ (φ s) (W (φ s)) - (1 + ‖φ s‖ ^ 2) ≤ 0 := by linarith [hgrow (φ s)]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsub
  have hle : E t ≤ E 0 := hE_anti ht
  dsimp only [E, φ] at hle
  rw [neg_zero, Real.exp_zero, one_mul, ODE.globalSolution_zero] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos t).le
  have hcancel : Real.exp t * (Real.exp (-t) * (1 + ‖ODE.globalSolution W hW x t‖ ^ 2)) =
      1 + ‖ODE.globalSolution W hW x t‖ ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- **Cerami deformation lemma on a finite-dimensional inner product space:** given a
$C^1$ functional $F \colon V \to \mathbb{R}$ with $C^1$ gradient $g_F$ satisfying the
Cerami lower bound $\delta \le (1 + \|x\|)\|g_F(x)\|$ on the strip
$|F(x) - c| \le 2\varepsilon$, for every radius $R_0 \ge 0$ there exists a continuous
deformation $\eta \colon V \to V$ that fixes the sublevel $\{F \le c - 2\varepsilon\}$
and pushes every point in $\overline{B}(0, R_0) \cap \{F \le c + \varepsilon\}$ into
$\{F \le c - \varepsilon\}$. -/
theorem exists_deformation_of_cerami_bound [FiniteDimensional ℝ V]
    {F : V → ℝ} {gF : V → V} {c ε δ R₀ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hR₀ : 0 ≤ R₀)
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF : ContDiff ℝ 1 gF)
    (hcerami_lb : ∀ x, |F x - c| ≤ 2 * ε → δ ≤ (1 + ‖x‖) * ‖gF x‖) :
    ∃ η : V → V, Continuous η ∧
      (∀ x, F x ≤ c - 2 * ε → η x = x) ∧
      (∀ x, ‖x‖ ≤ R₀ → F x ≤ c + ε → F (η x) ≤ c - ε) := by
  let α : ℝ := (δ ^ 2 / 2) / (1 + δ ^ 2 / 2)
  have hα_pos : 0 < α := by positivity
  let T : ℝ := 2 * ε / α + 1
  let R₁ : ℝ := Real.sqrt (Real.exp T * (1 + R₀ ^ 2)) + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let ψ : ContDiffBump c := ⟨ε, 2 * ε, hε, by linarith⟩
  let θ : ContDiffBump (0 : V) := ⟨R₁, R₁ + 1, hR₁_pos, by linarith⟩
  let W : V → V := fun x ↦
    -(θ x * ψ (F x)) • (((1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2)) • gF x)
  have hF_c1 : ContDiff ℝ 1 F := contDiff_one_of_hasFDerivAt_innerSL hF hgF
  have hW_c1 : ContDiff ℝ 1 W := by
    have hnorm_x : ContDiff ℝ 1 (fun x : V ↦ 1 + ‖x‖ ^ 2) := by
      have heq : (fun x : V ↦ 1 + ‖x‖ ^ 2) = (fun x : V ↦ (1 : ℝ) + inner ℝ x x) := by
        ext x
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
    have hnorm_g : ContDiff ℝ 1 (fun x : V ↦ ‖gF x‖ ^ 2) := by
      have heq : (fun x : V ↦ ‖gF x‖ ^ 2) = (fun x : V ↦ inner ℝ (gF x) (gF x)) := by
        ext x
        rw [real_inner_self_eq_norm_sq]
      rw [heq]
      exact hgF.inner ℝ hgF
    have hden : ContDiff ℝ 1 (fun x : V ↦ 1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2) :=
      contDiff_const.add (hnorm_x.mul hnorm_g)
    have hfrac : ContDiff ℝ 1 (fun x : V ↦
        (1 + ‖x‖ ^ 2) / (1 + (1 + ‖x‖ ^ 2) * ‖gF x‖ ^ 2)) :=
      hnorm_x.div hden fun x ↦ by positivity
    have hcut : ContDiff ℝ 1 (fun x : V ↦ -(θ x * ψ (F x))) :=
      (θ.contDiff.mul (ψ.contDiff.comp hF_c1)).neg
    exact hcut.smul (hfrac.smul hgF)
  have hW_diff : Differentiable ℝ W := hW_c1.differentiable (by simp)
  have hW_fderiv_cont : Continuous (fderiv ℝ W) := hW_c1.continuous_fderiv (by simp)
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_closedBall (0 : V) (R₁ + 1)).exists_bound_of_continuousOn hW_fderiv_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hW_fderiv_bound : ∀ x : V, ‖fderiv ℝ W x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ closedBall (0 : V) (R₁ + 1)
    · exact (hC₀ x hx).trans (le_max_left _ _)
    · have hzero : fderiv ℝ W x = 0 := by
        have hopen : IsOpen (closedBall (0 : V) (R₁ + 1))ᶜ := isClosed_closedBall.isOpen_compl
        have hev : W =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          simp only [mem_compl_iff, mem_closedBall, not_le] at hy
          have hθ0 : θ y = 0 := θ.zero_of_le_dist hy.le
          simp [W, hθ0]
        simpa using hev.fderiv_eq
      rw [hzero, norm_zero]
      exact hC_nonneg
  let K : NNReal := ⟨C, hC_nonneg⟩
  have hW_lip : LipschitzWith K W :=
    lipschitzWith_of_nnNorm_fderiv_le hW_diff fun x ↦ by exact_mod_cast hW_fderiv_bound x
  have hW_grow : ∀ y : V, 2 * inner ℝ y (W y) ≤ 1 + ‖y‖ ^ 2 := fun y ↦
    cerami_weight_inner_bound y (gF y) (mul_nonneg θ.nonneg ψ.nonneg)
      ((mul_le_of_le_one_left ψ.nonneg θ.le_one).trans ψ.le_one)
  let η : V → V := fun x ↦ ODE.globalSolution W hW_lip x T
  refine ⟨η, ?_, ?_, ?_⟩
  · exact (ODE.continuous_globalSolution W hW_lip).comp (continuous_const.prodMk continuous_id)
  · intro x hx
    have hψx : ψ (F x) = 0 := by
      refine ψ.zero_of_le_dist ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hWx : W x = 0 := by simp [W, hψx]
    have hconst : (fun _ : ℝ ↦ x) = ODE.globalSolution W hW_lip x :=
      ODE.eq_globalSolution W hW_lip fun t ↦ by
        simpa [hWx] using hasDerivAt_const t x
    exact (congrFun hconst T).symm
  · intro x hxR hxF
    let φ : ℝ → V := ODE.globalSolution W hW_lip x
    have hderiv_comp : ∀ t : ℝ,
        HasDerivAt (fun s ↦ F (φ s))
          (-(θ (φ t) * ψ (F (φ t))) *
            (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
              (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2))) t := by
      intro t
      have hsol := ODE.hasDerivAt_globalSolution W hW_lip x t
      have hcomp := (hF (φ t)).comp_hasDerivAt t hsol
      have hval :
          innerSL ℝ (gF (φ t)) (W (φ t)) =
            -(θ (φ t) * ψ (F (φ t))) *
              (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
                (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2)) := by
        simp only [innerSL_apply_apply, W, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [← hval]
      exact hcomp
    have hanti : Antitone (fun s ↦ F (φ s)) := by
      refine antitone_of_deriv_nonpos (fun t ↦ (hderiv_comp t).differentiableAt) fun t ↦ ?_
      rw [(hderiv_comp t).deriv]
      have hnonneg :
          0 ≤ (θ (φ t) * ψ (F (φ t))) *
            (((1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2) /
              (1 + (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2)) :=
        mul_nonneg (mul_nonneg θ.nonneg ψ.nonneg) (div_nonneg (by positivity) (by positivity))
      linarith
    refine TauCeti.energy_drop_of_antitone_rate hε hα_pos rfl
      (by simpa [φ, ODE.globalSolution_zero] using hxF)
      (fun t ↦ (hderiv_comp t).differentiableAt) hanti fun t ⟨ht0, htT⟩ hlo hhi ↦ ?_
    have habs : |F (φ t) - c| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    have hψ1 : ψ (F (φ t)) = 1 :=
      ψ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using habs)
    have hnorm_le : ‖φ t‖ ≤ R₁ := by
      have hgrow_t := cerami_exp_norm_sq_bound hW_lip hW_grow x ht0
      have hsq_le : ‖φ t‖ ^ 2 ≤ Real.exp T * (1 + R₀ ^ 2) := by
        have hexp_le : Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr htT
        have hx_sq : 1 + ‖x‖ ^ 2 ≤ 1 + R₀ ^ 2 := by nlinarith [norm_nonneg x]
        have hprod : Real.exp t * (1 + ‖x‖ ^ 2) ≤ Real.exp T * (1 + R₀ ^ 2) :=
          mul_le_mul hexp_le hx_sq (by positivity) (Real.exp_pos T).le
        linarith
      have hsqrt_le : ‖φ t‖ ≤ Real.sqrt (Real.exp T * (1 + R₀ ^ 2)) := by
        rw [← Real.sqrt_sq (norm_nonneg (φ t))]
        exact Real.sqrt_le_sqrt hsq_le
      linarith
    have hθ1 : θ (φ t) = 1 :=
      θ.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_le)
    have hcer : δ ≤ (1 + ‖φ t‖) * ‖gF (φ t)‖ := hcerami_lb _ (habs.trans (by linarith))
    rw [(hderiv_comp t).deriv, hθ1, hψ1, mul_one, neg_one_mul, neg_le_neg_iff]
    set u : ℝ := (1 + ‖φ t‖ ^ 2) * ‖gF (φ t)‖ ^ 2
    have hu_ge : δ ^ 2 / 2 ≤ u := by
      have h1 : δ ^ 2 ≤ ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 := by nlinarith
      have h2 : (1 + ‖φ t‖) ^ 2 ≤ 2 * (1 + ‖φ t‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖φ t‖)]
      have h3 : ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 ≤ 2 * u := by
        have : ((1 + ‖φ t‖) * ‖gF (φ t)‖) ^ 2 = (1 + ‖φ t‖) ^ 2 * ‖gF (φ t)‖ ^ 2 := by ring
        rw [this]
        nlinarith [sq_nonneg ‖gF (φ t)‖]
      linarith
    have hdpos : 0 < 1 + δ ^ 2 / 2 := by positivity
    have hupos : 0 < 1 + u := by positivity
    dsimp only [α]
    rw [div_le_div_iff₀ hdpos hupos]
    nlinarith

end CeramiDeformation

section CeramiLinkingMinimax

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **Finite-dimensional Rabinowitz linking minimax theorem under the Cerami condition:**
if a $C^1$ functional $F \colon Y \oplus Z \to \mathbb{R}$ with $C^1$ gradient $g_F$
satisfies the linking inequalities $F|_{\Gamma} \ge \gamma > 0$ and
$F|_{\partial \Sigma} \le 0$ together with the Cerami boundedness condition at positive
energy levels, then $F$ admits a critical point $x$ with $F(x) \ge \gamma$. -/
theorem exists_critPt_linkingMinimax_of_cerami
    {e : Z} (he : ‖e‖ = 1) {ρ τ γ : ℝ}
    (hρ : 0 < ρ) (hρτ : ρ < τ) (hγ : 0 < γ)
    {F : WithLp 2 (Y × Z) → ℝ} {gF : WithLp 2 (Y × Z) → WithLp 2 (Y × Z)}
    (hF : ∀ x, HasFDerivAt F (innerSL ℝ (gF x)) x)
    (hgF : ContDiff ℝ 1 gF)
    (hGamma : ∀ u ∈ TauCeti.linkingGamma (Y := Y) (Z := Z) ρ, γ ≤ F u)
    (hBdry : ∀ u ∈ TauCeti.linkingSigmaBoundary (Y := Y) e τ, F u ≤ 0)
    (hCerami : ∀ c : ℝ, 0 < c → ∀ u : ℕ → WithLp 2 (Y × Z),
      Filter.Tendsto (F ∘ u) Filter.atTop (𝓝 c) →
      Filter.Tendsto (fun k ↦ (1 + ‖u k‖) * ‖gF (u k)‖) Filter.atTop (𝓝 0) →
      Bornology.IsBounded (Set.range u)) :
    ∃ x : WithLp 2 (Y × Z), gF x = 0 ∧ γ ≤ F x := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  refine TauCeti.exists_critPt_linkingMinimax_of_deformation he hρ hρτ hF_cont hGamma hBdry
    fun c hc_ge hnocrit_c ↦ ?_
  have hc_pos : 0 < c := hγ.trans_le hc_ge
  obtain ⟨ε, hε, h2εc, δ, hδ, hcerami_lb⟩ :=
    TauCeti.exists_strip_weighted_grad_lb (w := fun x : WithLp 2 (Y × Z) ↦ 1 + ‖x‖) hc_pos
      hF_cont hgF.continuous (continuous_const.add continuous_norm) (fun x ↦ by positivity)
      hnocrit_c (hCerami c hc_pos)
  exact ⟨ε, hε, h2εc, fun R₀ hR₀ ↦
    exists_deformation_of_cerami_bound hε hδ hR₀ hF hgF hcerami_lb⟩

end CeramiLinkingMinimax

end PaperLib.SymplecticFloer
