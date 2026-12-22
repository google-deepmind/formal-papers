module

public import PaperLib.Analysis.EllipticPDE.DirichletFlattening

import PaperLib.Analysis.EllipticPDE.DirichletEstimate
import PaperLib.Analysis.EllipticPDE.DirichletPoisson
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Method of Continuity and Global `W^{2,p}` Dirichlet Existence and Uniqueness

This module completes the proof of global strong `W^{2,p}` Dirichlet existence, uniqueness, and
coercive a priori stability on bounded `C^{1,1}` domains:

* `TauCeti.PDE.DirichletW2p.calderonZygmund_dirichlet_w2p_existsUnique_volume`: combines the
  uniform coercive homotopy bound (`exists_uniform_coercive_w2p_homotopy`), global `H²` Poisson
  solvability (`exists_poisson_h2_solution`), Calderón–Zygmund bootstrap (`exists_wkp2_bootstrap`),
  and the method of continuity (`ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`).
* `TauCeti.PDE.DirichletW2p.calderonZygmund_dirichlet_w2p_existsUnique_proof`: lifts the Lebesgue
  result to any additive Haar measure `μ` via the `DirichletHaar` transport equivalences.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter
open scoped ENNReal NNReal

namespace TauCeti.PDE.DirichletW2p

section MethodOfContinuity

private lemma isClosed_range_of_norm_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} {C : ℝ} (hC : 0 < C) (hbound : ∀ x : X, ‖x‖ ≤ C * ‖T x‖) :
    IsClosed (range T) := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hy
  choose x hx using hu_mem
  have hCauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu_tend.cauchySeq (ε / C) (div_pos hε hC)
    refine ⟨N, fun j hj k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hT : T (x j - x k) = u j - u k := by rw [map_sub, hx j, hx k]
    have hdist : ‖u j - u k‖ < ε / C := by simpa [dist_eq_norm] using hN j hj k hk
    calc ‖x j - x k‖ ≤ C * ‖T (x j - x k)‖ := hbound (x j - x k)
      _ = C * ‖u j - u k‖ := by rw [hT]
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  obtain ⟨x₀, hx₀_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hTx_tend : Tendsto (fun k ↦ T (x k)) atTop (nhds (T x₀)) :=
    T.continuous.continuousAt.tendsto.comp hx₀_tend
  have hEq : T x₀ = y :=
    tendsto_nhds_unique hTx_tend (hu_tend.congr fun k ↦ (hx k).symm)
  exact ⟨x₀, hEq⟩

private lemma surjective_laplacian_zeroTraceW2p {n : ℕ} (hn : 0 < n)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {C : ℝ} (hC : 0 < C)
    (hcoerc : ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
      ‖u‖ ≤ C * ‖laplacianZeroTraceL (p := p) Omega u‖) :
    Function.Surjective (laplacianZeroTraceL (p := p) Omega) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Omega : Set _)
  let _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.isBounded.measure_lt_top⟩
  have hsub : range ((↑) : Lp.simpleFunc ℝ p μ → Lp ℝ p μ) ⊆
      range (laplacianZeroTraceL (p := p) Omega) := by
    rintro _ ⟨s, rfl⟩
    let g := Lp.simpleFunc.toSimpleFunc s
    let M : ℝ≥0 := g.range.sup fun y ↦ ‖y‖₊
    have hg_bdd : ∀ x, ‖g x‖ ≤ (M : ℝ) := fun x ↦ by
      have hle : ‖g x‖₊ ≤ M := Finset.le_sup (f := fun y ↦ ‖y‖₊) (g.mem_range_self x)
      exact_mod_cast hle
    have hg2 : MemLp g 2 μ :=
      MemLp.of_bound g.aestronglyMeasurable (M : ℝ) (Eventually.of_forall hg_bdd)
    have hgp : MemLp g p μ := Lp.simpleFunc.memLp s
    let f₂ : Lp ℝ 2 μ := hg2.toLp g
    obtain ⟨u₂, hu₂_eq⟩ := exists_poisson_h2_solution hn hΩ f₂
    have hu₂_g : strongNonDivergenceOp (fun _ ↦ 1) 0 0 u₂.val =ᵐ[μ] g :=
      hu₂_eq.trans hg2.coeFn_toLp
    obtain ⟨v, hv0, hv_val⟩ := exists_wkp2_bootstrap hn ENNReal.one_lt_two ENNReal.ofNat_ne_top
      hp hp_top hΩ (a := fun _ ↦ 1) (b := 0) (c := 0) (lam := 1) (Lam := 1) (β := 0) (γ := 0)
      continuousOn_const
      (uniformlyEllipticOn_const_one_one (Omega : Set (EuclideanSpace ℝ (Fin n))))
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      aestronglyMeasurable_const (Eventually.of_forall fun _ ↦ by simp)
      hgp u₂.val (mem_zeroTraceW2pSubmodule.1 u₂.property) hu₂_g
    let u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
      ⟨v, mem_zeroTraceW2pSubmodule.2 hv0⟩
    refine ⟨u, Lp.ext ?_⟩
    obtain ⟨hgr, hhe⟩ := wkp2_ae_eq_of_value_ae_eq hv_val
    filter_upwards [laplacianZeroTraceL_apply_ae Omega u, hv_val, hgr, hhe, hu₂_g,
      Lp.simpleFunc.toSimpleFunc_eq_toFun s] with x hL h1 h2 h3 h4 h5
    rw [hL, ← h5, ← h4, strongNonDivergenceOp_apply, strongNonDivergenceOp_apply, h1, h2, h3]
  have hdense : DenseRange ((↑) : Lp.simpleFunc ℝ p μ → Lp ℝ p μ) :=
    Lp.simpleFunc.denseRange hp_top
  have hclosed : IsClosed (range (laplacianZeroTraceL (p := p) Omega)) :=
    isClosed_range_of_norm_le hC hcoerc
  intro f
  have hmem : f ∈ closure (range (laplacianZeroTraceL (p := p) Omega)) :=
    (closure_mono hsub) (hdense f)
  rwa [hclosed.closure_eq] at hmem

/-- **Global strong `W^{2,p}` Dirichlet existence, uniqueness, and coercive estimate on Lebesgue
measure** on a bounded `C^{1,1}` domain. -/
theorem calderonZygmund_dirichlet_w2p_existsUnique_volume
    {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))), c x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℝ p (volume.restrict Omega),
        (∃! u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p ∧
          strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f) ∧
        ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
          strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
          ‖u‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hcoerc⟩ := exists_uniform_coercive_w2p_homotopy hn hp hp_top hΩ
    ha_cont ha_ell hb hbβ hc hcγ hc_nonpos
  have hcoerc0 : ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
      ‖u‖ ≤ C * ‖laplacianZeroTraceL (p := p) Omega u‖ := fun u ↦ by
    have h := hcoerc 0 (left_mem_Icc.2 zero_le_one) u
    rwa [homotopyOpL_zero] at h
  have hsurj0 : Function.Surjective (laplacianZeroTraceL (p := p) Omega) :=
    surjective_laplacian_zeroTraceW2p hn hp hp_top hΩ hC hcoerc0
  have hcoerc_lm : ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
        ‖u‖ ≤ C * ‖AffineMap.lineMap (laplacianZeroTraceL Omega)
            (strongNonDivergenceOpL ha_cont ha_ell hb hbβ hc hcγ) t u‖ := by
    intro t ht u
    rw [← homotopyOpL_eq_lineMap]
    exact hcoerc t ht u
  have hsurj1 : Function.Surjective
      (strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ) :=
    (ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap hcoerc_lm).1 hsurj0
  have hcoerc1 : ∀ u : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p,
      ‖u‖ ≤ C * ‖strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ u‖ := fun u ↦ by
    have h := hcoerc 1 (right_mem_Icc.2 zero_le_one) u
    rwa [homotopyOpL_one] at h
  refine ⟨C, hC, fun f ↦ ?_⟩
  have hbound_f : ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2,
      Wkp.firstOrder 1 u ∈ w1p0Submodule volume Omega p →
      strongNonDivergenceOp a b c u =ᵐ[volume.restrict Omega] f →
      ‖u‖ ≤ C * ‖f‖ := by
    intro u hu0 hueq
    let uz : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
      ⟨u, mem_zeroTraceW2pSubmodule.2 hu0⟩
    have hLu : strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ uz = f :=
      Lp.ext ((strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ uz).trans hueq)
    exact (show ‖u‖ = ‖uz‖ from rfl).le.trans ((hcoerc1 uz).trans_eq (by rw [hLu]))
  refine ⟨?_, hbound_f⟩
  obtain ⟨u, hu⟩ := hsurj1 f
  refine ⟨u.val, ⟨mem_zeroTraceW2pSubmodule.1 u.property, ?_⟩, fun v ⟨hv0, hveq⟩ ↦ ?_⟩
  · filter_upwards [strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ u] with x hx
    rw [← hx, hu]
  · let vz : ZeroTraceW2p (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p :=
      ⟨v, mem_zeroTraceW2pSubmodule.2 hv0⟩
    have hLv : strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ vz = f :=
      Lp.ext ((strongNonDivergenceOpL_apply_ae ha_cont ha_ell hb hbβ hc hcγ vz).trans hveq)
    have hdiff0 : strongNonDivergenceOpL (p := p) ha_cont ha_ell hb hbβ hc hcγ (vz - u) = 0 := by
      rw [map_sub, hLv, hu, sub_self]
    have hnorm0 : ‖vz - u‖ ≤ 0 := by
      simpa only [hdiff0, norm_zero, mul_zero] using hcoerc1 (vz - u)
    have hvz_eq : vz = u := sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)
    exact congrArg Subtype.val hvz_eq

/-- **Global strong `W^{2,p}` Dirichlet existence, uniqueness, and coercive estimate for any
additive Haar measure `μ`** on a bounded `C^{1,1}` domain. -/
theorem calderonZygmund_dirichlet_w2p_existsUnique_proof
    {n : ℕ} (hn : 0 < n) {mu : Measure (EuclideanSpace ℝ (Fin n))} [mu.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} {lam Lam β γ : ℝ}
    (ha_cont : ContinuousOn a (closure (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (ha_ell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hbβ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))))
    (hcγ : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), |c x| ≤ γ)
    (hc_nonpos : ∀ᵐ x ∂(mu.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))), c x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℝ p (mu.restrict Omega),
        (∃! u : Wkp mu Omega p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p ∧
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f) ∧
        ∀ u : Wkp mu Omega p 2,
          Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega p →
          strongNonDivergenceOp a b c u =ᵐ[mu.restrict Omega] f →
          ‖u‖ ≤ C * ‖f‖ := by
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Omega : Set _) ≪
      mu.restrict (Omega : Set _) :=
    Measure.AbsolutelyContinuous.mk fun s _ hmu ↦ by
      rw [restrict_eq_haarScale_smul mu (Omega : Set _), smul_apply, smul_eq_mul,
        mul_eq_zero] at hmu
      exact hmu.resolve_left (ENNReal.ofReal_pos.2 (haarScale_pos mu)).ne'
  obtain ⟨C, hC, hvol⟩ := calderonZygmund_dirichlet_w2p_existsUnique_volume hn hp hp_top hΩ
    ha_cont ha_ell (hb.mono_ac hac) ((ae_restrict_haar_iff mu Omega).1 hbβ)
    (hc.mono_ac hac) ((ae_restrict_haar_iff mu Omega).1 hcγ)
    ((ae_restrict_haar_iff mu Omega).1 hc_nonpos)
  refine ⟨C, hC, fun f ↦ ?_⟩
  let f₀ : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    lpFromHaar mu Omega f
  obtain ⟨⟨u₀, ⟨hu₀0, hu₀eq⟩, hu₀uniq⟩, hvol_est⟩ := hvol f₀
  have htransfer : ∀ v : Wkp mu Omega p 2,
      Wkp.firstOrder 1 v ∈ w1p0Submodule mu Omega p →
      strongNonDivergenceOp a b c v =ᵐ[mu.restrict Omega] f →
      Wkp.firstOrder 1 (wkp2FromHaar mu v) ∈ w1p0Submodule volume Omega p ∧
      strongNonDivergenceOp a b c (wkp2FromHaar mu v) =ᵐ[volume.restrict Omega] f₀ := by
    intro v hv0 hveq
    refine ⟨?_, ?_⟩
    · refine (wkp2ToHaar_firstOrder_mem_w1p0_iff mu (wkp2FromHaar mu v)).1 ?_
      rwa [wkp2ToHaar_wkp2FromHaar]
    · have h1 : strongNonDivergenceOp a b c v =ᵐ[mu.restrict Omega]
          strongNonDivergenceOp a b c (wkp2FromHaar mu v) := by
        simpa only [wkp2ToHaar_wkp2FromHaar] using
          strongNonDivergenceOp_wkp2ToHaar_ae mu a b c (wkp2FromHaar mu v)
      have h2 : strongNonDivergenceOp a b c (wkp2FromHaar mu v) =ᵐ[mu.restrict Omega] f :=
        h1.symm.trans hveq
      have h2v : strongNonDivergenceOp a b c (wkp2FromHaar mu v) =ᵐ[volume.restrict Omega] f :=
        (ae_restrict_haar_iff mu Omega).1 h2
      exact h2v.trans (lpFromHaar_ae mu Omega f).symm
  refine ⟨⟨wkp2ToHaar mu u₀, ⟨(wkp2ToHaar_firstOrder_mem_w1p0_iff mu u₀).2 hu₀0, ?_⟩, ?_⟩, ?_⟩
  · have hu₀eq_mu : strongNonDivergenceOp a b c u₀ =ᵐ[mu.restrict Omega] f₀ :=
      (ae_restrict_haar_iff mu Omega).2 hu₀eq
    have hf₀_mu : (f₀ : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[mu.restrict Omega] f :=
      (ae_restrict_haar_iff mu Omega).2 (lpFromHaar_ae mu Omega f)
    exact (strongNonDivergenceOp_wkp2ToHaar_ae mu a b c u₀).trans (hu₀eq_mu.trans hf₀_mu)
  · rintro v ⟨hv0, hveq⟩
    have hv₀_eq : wkp2FromHaar mu v = u₀ := hu₀uniq (wkp2FromHaar mu v) (htransfer v hv0 hveq)
    calc v = wkp2ToHaar mu (wkp2FromHaar mu v) := (wkp2ToHaar_wkp2FromHaar mu v).symm
      _ = wkp2ToHaar mu u₀ := by rw [hv₀_eq]
  · intro u hu0 hueq
    obtain ⟨hu₀0', hu₀eq'⟩ := htransfer u hu0 hueq
    have hest0 : ‖wkp2FromHaar mu u‖ ≤ C * ‖f₀‖ := hvol_est (wkp2FromHaar mu u) hu₀0' hu₀eq'
    have hsc_nn : 0 ≤ (haarScale mu) ^ (1 / p).toReal :=
      Real.rpow_nonneg (haarScale_pos mu).le _
    calc ‖u‖ = ‖wkp2ToHaar mu (wkp2FromHaar mu u)‖ := by rw [wkp2ToHaar_wkp2FromHaar]
      _ = (haarScale mu) ^ (1 / p).toReal * ‖wkp2FromHaar mu u‖ := norm_wkp2ToHaar mu _
      _ ≤ (haarScale mu) ^ (1 / p).toReal * (C * ‖f₀‖) :=
          mul_le_mul_of_nonneg_left hest0 hsc_nn
      _ = C * ((haarScale mu) ^ (1 / p).toReal * ‖f₀‖) := by ring
      _ = C * ‖lpToHaar mu Omega f₀‖ := by rw [norm_lpToHaar]
      _ = C * ‖f‖ := by rw [lpToHaar_lpFromHaar]

end MethodOfContinuity

end TauCeti.PDE.DirichletW2p
