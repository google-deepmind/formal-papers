module

public import PaperLib.MeasureTheory.Integral.AumannLyapunov
public import PaperLib.Topology.Hyperspace.CompactLimits

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Aumann Compactness and Kuratowski Dominated Convergence on Finite Measure Spaces

Proves Aumann's Kuratowski sequential dominated convergence theorem (`seqSetLiminf` and
`seqSetLimsup` inclusions) and Aumann's compactness theorem on **arbitrary** finite measure spaces
(with or without atoms) in Lean with standard axioms, combining Castaing representation,
Dunford–Pettis weak compactness in $L^1(\nu)$, Mazur's lemma, Johnson's atomic–atomless
decomposition, and Richter–Aumann convexification
(`PaperLib.MeasureTheory.Integral.AumannLyapunov`), together with sharpness and non-convex
mixed-measure witnesses.

## Main declarations

- Kuratowski sequential dominated convergence:
  `MeasureTheory.isEffrosMeasurable_seqSetLimsup`,
  `MeasureTheory.aeAumannIntegral_seqSetLiminf_subset`,
  `MeasureTheory.aumannIntegral_seqSetLiminf_subset`,
  `MeasureTheory.seqSetLimsup_aeAumannIntegral_subset`,
  `MeasureTheory.seqSetLimsup_aumannIntegral_subset`.
- Aumann compactness and sharpness witnesses:
  `MeasureTheory.isCompact_aeAumannIntegral`,
  `MeasureTheory.isCompact_aumannIntegral`,
  `MeasureTheory.nonempty_and_isCompact_aumannIntegral`,
  `MeasureTheory.exists_not_isClosed_aumannIntegral_unbounded`,
  `MeasureTheory.exists_not_aeAumannIntegral_seqSetLiminf_subset`,
  `MeasureTheory.aumannIntegral_mixed_lebesgue_add_dirac_not_convex`.

## References

* Anuj Bhowmik, Jiling Cao, Nicholas C. Yannelis, *Aggregate Preferred Correspondence and the
  Existence of a MREE*, arXiv:1211.0047 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace MeasureTheory

open Filter Function Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise

/-! ### Part 1: Aumann's Kuratowski Dominated Convergence Theorem on Finite Measure Spaces -/

section DominatedConvergence

private lemma integrable_pi_of_forall' {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : Ω → ι → E}
    (hg : ∀ i, Integrable (fun ω ↦ g ω i) μ) :
    Integrable g μ := by
  classical
  have h_eq : g = fun ω ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i (g ω i) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).integrable_comp (hg i)

/-- On a finite-dimensional real normed space $E$, the pointwise Kuratowski sequential upper limit
$\omega \mapsto \limsup_{n \to \infty} F_n(\omega)$ of Effros measurable set-valued maps is Effros
measurable. -/
theorem isEffrosMeasurable_seqSetLimsup {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → Ω → Set E} (hF : ∀ n, IsEffrosMeasurable (F n)) :
    IsEffrosMeasurable (fun ω ↦ seqSetLimsup (fun n ↦ F n ω)) := by
  rcases isEmpty_or_nonempty E with _ | _
  · intro U _
    have heq : SetValuedMap.preimage (fun ω ↦ seqSetLimsup (fun n ↦ F n ω)) U = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨y, _⟩ ↦ isEmptyElim y
    rw [heq]
    exact MeasurableSet.empty
  · let z : ℕ → E := denseSeq E
    have hz : DenseRange z := denseRange_denseSeq E
    let rad : ℕ → ℝ := fun b ↦ 1 / ((b : ℝ) + 1)
    have hrad_pos : ∀ b : ℕ, 0 < rad b := fun b ↦ by positivity
    let C : ℕ → Ω → Set E := fun m ω ↦ closure (⋃ k ≥ m, F k ω)
    have hC_anti : ∀ ω, Antitone (fun m ↦ C m ω) := fun ω m₁ m₂ hm ↦
      closure_mono fun _ hx ↦ by
        obtain ⟨k, hkm, hxk⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨k, hm.trans hkm, hxk⟩
    have hC_eff : ∀ m, IsEffrosMeasurable (C m) := by
      intro m
      refine IsEffrosMeasurable.closure ?_
      intro V hV
      have heq : SetValuedMap.preimage (fun ω ↦ ⋃ k ≥ m, F k ω) V =
          ⋃ k ≥ m, SetValuedMap.preimage (F k) V := by
        ext ω
        simp only [SetValuedMap.mem_preimage_iff, mem_iUnion, exists_prop]
        constructor
        · rintro ⟨x, hxU, hxV⟩
          obtain ⟨k, hkm, hxk⟩ := mem_iUnion₂.mp hxU
          exact ⟨k, hkm, x, hxk, hxV⟩
        · rintro ⟨k, hkm, x, hxk, hxV⟩
          exact ⟨x, mem_iUnion₂.mpr ⟨k, hkm, hxk⟩, hxV⟩
      rw [heq]
      exact MeasurableSet.biUnion (to_countable _) fun k _ ↦ hF k V hV
    have hlim_eq : ∀ ω, seqSetLimsup (fun n ↦ F n ω) = ⋂ m : ℕ, C m ω := by
      intro ω
      ext y
      rw [mem_seqSetLimsup_iff_isOpen, mem_iInter]
      constructor
      · intro hy m
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨k, hkm, y', hy'B, hy'F⟩ :=
          frequently_atTop.mp (hy (ball y ε) isOpen_ball (mem_ball_self hε)) m
        exact ⟨y', mem_iUnion₂.mpr ⟨k, hkm, hy'F⟩, by rwa [dist_comm]⟩
      · intro hy U hU hyU
        rw [frequently_atTop]
        intro N
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hyU
        obtain ⟨y', hy'_mem, hdist⟩ := Metric.mem_closure_iff.mp (hy N) ε hε
        obtain ⟨k, hkN, hy'F⟩ := mem_iUnion₂.mp hy'_mem
        exact ⟨k, hkN, y', hball (by rwa [mem_ball, dist_comm]), hy'F⟩
    intro U hU
    classical
    have hpre_eq :
        SetValuedMap.preimage (fun ω ↦ seqSetLimsup (fun n ↦ F n ω)) U =
          ⋃ a : ℕ, ⋃ b : ℕ,
            if closedBall (z a) (rad b) ⊆ U then
              ⋂ m : ℕ, SetValuedMap.preimage (C m) (ball (z a) (rad b))
            else ∅ := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, hlim_eq ω, mem_iUnion]
      constructor
      · rintro ⟨y, hy_inter, hyU⟩
        obtain ⟨ε, hε, hball_U⟩ := Metric.isOpen_iff.mp hU y hyU
        obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
        have hrad_lt : 2 * rad b < ε := by
          have hb' : 2 / ε < (b : ℝ) + 1 := by linarith
          have h1 : 2 < ((b : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hb'
          dsimp only [rad]
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          linarith
        obtain ⟨a, ha⟩ := hz.exists_dist_lt y (hrad_pos b)
        have hcb_U : closedBall (z a) (rad b) ⊆ U := by
          intro x hx
          apply hball_U
          rw [mem_ball]
          calc dist x y ≤ dist x (z a) + dist y (z a) := dist_triangle_right x y (z a)
            _ < rad b + rad b := add_lt_add_of_le_of_lt (mem_closedBall.mp hx) ha
            _ = 2 * rad b := by ring
            _ < ε := hrad_lt
        refine ⟨a, b, ?_⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcb_U hc, mem_iInter]
        intro m
        exact ⟨y, mem_iInter.mp hy_inter m, mem_ball.mpr ha⟩
      · rintro ⟨a, b, hmem⟩
        by_cases hcb_U : closedBall (z a) (rad b) ⊆ U
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcb_U hc, mem_iInter] at hmem
          let Vm : ℕ → Set E := fun m ↦ C m ω ∩ closedBall (z a) (rad b)
          have hVm_ne : ∀ m, (Vm m).Nonempty := fun m ↦
            let ⟨x, hxC, hxb⟩ := hmem m
            ⟨x, hxC, ball_subset_closedBall hxb⟩
          have hVm_cpct : ∀ m, IsCompact (Vm m) := fun m ↦
            (isCompact_closedBall (z a) (rad b)).inter_left isClosed_closure
          have hVm_cl : ∀ m, IsClosed (Vm m) := fun _ ↦
            isClosed_closure.inter isClosed_closedBall
          have hVm_dir : Directed (· ⊇ ·) Vm :=
            Antitone.directed_ge fun m₁ m₂ hm ↦ inter_subset_inter_left _ (hC_anti ω hm)
          obtain ⟨y, hy_all⟩ :=
            IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Vm
              hVm_dir hVm_ne hVm_cpct hVm_cl
          rw [mem_iInter] at hy_all
          exact ⟨y, mem_iInter.mpr fun m ↦ (hy_all m).1, hcb_U (hy_all 0).2⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcb_U] at hmem
          exact False.elim hmem
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
    split_ifs
    · exact MeasurableSet.iInter fun m ↦ hC_eff m (ball (z a) (rad b)) isOpen_ball
    · exact MeasurableSet.empty

/-- **Aumann's Kuratowski Dominated Convergence Theorem — lower limit (`seqSetLiminf`) inclusion**:
on any measure space $(\Omega, \Sigma, \mu)$ and finite-dimensional real normed space $E$,
if $(F_n)_{n \in \mathbb{N}}$ is a sequence of Effros measurable set-valued maps uniformly
integrably bounded by $\xi \in \mathcal{L}^1(\mu; \mathbb{R})$ whose fibers $F_n(\omega)$ are
$\mu$-almost-everywhere nonempty and closed for every $n$, then
$\int_\Omega^{\mathrm{ae}} (\liminf_{n \to \infty} F_n)\,d\mu \subseteq
\liminf_{n \to \infty} \int_\Omega^{\mathrm{ae}} F_n\,d\mu$. -/
theorem aeAumannIntegral_seqSetLiminf_subset {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → Ω → Set E} (hmeas : ∀ n, IsEffrosMeasurable (F n))
    (hne : ∀ n, ∀ᵐ ω ∂μ, (F n ω).Nonempty) (hclosed : ∀ n, ∀ᵐ ω ∂μ, IsClosed (F n ω))
    {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    (hbdd : ∀ n, ∀ᵐ ω ∂μ, ∀ y ∈ F n ω, ‖y‖ ≤ ξ ω) :
    aeAumannIntegral μ (fun ω ↦ seqSetLiminf (fun n ↦ F n ω)) ⊆
      seqSetLiminf (fun n ↦ aeAumannIntegral μ (F n)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
  let f₀ : Ω → E := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  let D : ℕ → Set Ω := fun n ↦ SetValuedMap.preimage (F n) univ
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦ hmeas n univ isOpen_univ
  have hD_ae : ∀ n, ∀ᵐ ω ∂μ, ω ∈ D n := fun n ↦
    (hne n).mono fun ω ⟨x, hx⟩ ↦ ⟨x, hx, mem_univ x⟩
  classical
  let Φ : ℕ → Ω → Set E := fun n ω ↦ if ω ∈ D n then closure (F n ω) else {0}
  have hΦ_ne : ∀ n ω, (Φ n ω).Nonempty := by
    intro n ω
    dsimp only [Φ]
    split_ifs with hω
    · obtain ⟨x, hx, -⟩ := hω
      exact ⟨x, subset_closure hx⟩
    · exact singleton_nonempty 0
  have hΦ_closed : ∀ n ω, IsClosed (Φ n ω) := by
    intro n ω
    dsimp only [Φ]
    split_ifs
    · exact isClosed_closure
    · exact isClosed_singleton
  have hΦ_eff : ∀ n, IsEffrosMeasurable (Φ n) := by
    intro n U hU
    have heq : SetValuedMap.preimage (Φ n) U =
        (D n ∩ SetValuedMap.preimage (fun ω ↦ closure (F n ω)) U) ∪
          ((D n)ᶜ ∩ if (0 : E) ∈ U then univ else ∅) := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, Φ, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hω : ω ∈ D n <;> by_cases h0 : (0 : E) ∈ U <;> simp [hω, h0]
    rw [heq]
    refine ((hD_meas n).inter ((hmeas n).closure U hU)).union
      ((hD_meas n).compl.inter ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have hΦ_eq_ae : ∀ n, ∀ᵐ ω ∂μ, Φ n ω = F n ω := by
    intro n
    filter_upwards [hD_ae n, hclosed n] with ω hωD hcl
    dsimp only [Φ]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hωD hc]
    exact hcl.closure_eq
  have hex_g : ∀ n : ℕ, ∃ g : Ω → E,
      Measurable g ∧ (∀ ω, g ω ∈ Φ n ω) ∧
        ∀ ω, ∀ z ∈ Φ n ω, ‖g ω - f₀ ω‖ ≤ ‖z - f₀ ω‖ + 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ :=
      exists_castaing_seq (hΦ_ne n) (hΦ_closed n) (hΦ_eff n)
    let d : ℕ → Ω → ℝ := fun k ω ↦ ‖σ k ω - f₀ ω‖
    have hd_meas : ∀ k, Measurable (d k) := fun k ↦
      ((hσ_meas k).sub hf₀_meas).norm
    let inf_d : Ω → ℝ := fun ω ↦ ⨅ k : ℕ, d k ω
    have hinf_meas : Measurable inf_d := Measurable.iInf hd_meas
    let tol : ℝ := 1 / ((n : ℝ) + 1)
    have htol_pos : 0 < tol := by positivity
    have hex_k : ∀ ω, ∃ k : ℕ, d k ω < inf_d ω + tol := fun ω ↦
      exists_lt_of_ciInf_lt (lt_add_of_pos_right (inf_d ω) htol_pos)
    let idx : Ω → ℕ := fun ω ↦ Nat.find (hex_k ω)
    let A_set : ℕ → Set Ω := fun k ↦
      {ω | d k ω < inf_d ω + tol} ∩ ⋂ j < k, {ω | inf_d ω + tol ≤ d j ω}
    have hA_meas : ∀ k, MeasurableSet (A_set k) := fun k ↦
      (measurableSet_lt (hd_meas k) (hinf_meas.add_const tol)).inter
        (MeasurableSet.biInter (to_countable _) fun j _ ↦
          measurableSet_le (hinf_meas.add_const tol) (hd_meas j))
    have hidx_eq : ∀ k, {ω | idx ω = k} = A_set k := by
      intro k
      ext ω
      simp only [idx, Nat.find_eq_iff, A_set, mem_inter_iff, mem_iInter, mem_ofPred_eq, not_lt]
    let g : Ω → E := fun ω ↦ σ (idx ω) ω
    have hg_meas : Measurable g := by
      intro S hS
      have hpre : g ⁻¹' S = ⋃ k : ℕ, A_set k ∩ (σ k ⁻¹' S) := by
        ext ω
        simp only [mem_preimage, g, mem_iUnion, mem_inter_iff, ← hidx_eq]
        exact ⟨fun h ↦ ⟨idx ω, rfl, h⟩, fun ⟨k, hk, hS'⟩ ↦ hk ▸ hS'⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun k ↦ (hA_meas k).inter (hσ_meas k hS)
    refine ⟨g, hg_meas, fun ω ↦ hσ_mem (idx ω) ω, fun ω z hz ↦ ?_⟩
    have hspec : d (idx ω) ω < inf_d ω + tol := Nat.find_spec (hex_k ω)
    have hinf_le : inf_d ω ≤ ‖z - f₀ ω‖ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcl : z ∈ closure (range fun k ↦ σ k ω) := (hσ_dense ω) ▸ hz
      obtain ⟨_, ⟨k, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
      have hbdd_below : BddBelow (range fun j ↦ d j ω) := ⟨0, by rintro _ ⟨j, rfl⟩; positivity⟩
      calc inf_d ω ≤ d k ω := ciInf_le hbdd_below k
        _ = ‖σ k ω - f₀ ω‖ := rfl
        _ ≤ ‖σ k ω - z‖ + ‖z - f₀ ω‖ := norm_sub_le_norm_sub_add_norm_sub (σ k ω) z (f₀ ω)
        _ ≤ ε + ‖z - f₀ ω‖ := by rw [← dist_eq_norm, dist_comm]; linarith
        _ = ‖z - f₀ ω‖ + ε := add_comm _ _
    dsimp only [d, g, tol] at hspec ⊢
    linarith
  choose g hg_meas hg_mem hg_near using hex_g
  have hg_F : ∀ n, ∀ᵐ ω ∂μ, g n ω ∈ F n ω := by
    intro n
    filter_upwards [hΦ_eq_ae n] with ω heq
    exact heq ▸ hg_mem n ω
  have hg_int : ∀ n, Integrable (g n) μ := by
    intro n
    refine hξ.mono' (hg_meas n).stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hg_F n, hbdd n] with ω hmem hle
    exact hle (g n ω) hmem
  have hg_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [hf_mem, hf₀_ae, eventually_countable_forall.mpr hΦ_eq_ae]
      with ω hlim heq hΦ_all
    rw [heq, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      ((mem_seqSetLiminf_iff_isOpen.mp (heq ▸ hlim))
        (ball (f₀ ω) (ε / 2)) isOpen_ball (mem_ball_self (half_pos hε)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨z, hz_ball, hzF⟩ := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hzΦ : z ∈ Φ n ω := (hΦ_all n).symm ▸ hzF
    have htol_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
      have hn₂ : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
      have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
      have h2 : 2 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    rw [dist_eq_norm]
    calc ‖g n ω - f₀ ω‖ ≤ ‖z - f₀ ω‖ + 1 / ((n : ℝ) + 1) := hg_near n ω z hzΦ
      _ < ε / 2 + ε / 2 := add_lt_add (by simpa [dist_eq_norm] using hz_ball) htol_lt
      _ = ε := add_halves ε
  have hint_tendsto : Tendsto (fun n ↦ ∫ ω, g n ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence ξ
      (fun n ↦ (hg_int n).aestronglyMeasurable) hξ ?_ hg_tendsto
    intro n
    filter_upwards [hg_F n, hbdd n] with ω hmem hle
    exact hle (g n ω) hmem
  exact mem_seqSetLiminf_iff_exists_tendsto.mpr
    ⟨fun n ↦ ∫ ω, g n ω ∂μ, hint_tendsto, .of_forall fun n ↦ ⟨g n, ⟨hg_int n, hg_F n⟩, rfl⟩⟩

/-- **Aumann's Kuratowski Dominated Convergence Theorem — lower limit (`seqSetLiminf`) inclusion**
(`aumannIntegral` form under nonempty fibers). -/
theorem aumannIntegral_seqSetLiminf_subset {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → Ω → Set E} (hmeas : ∀ n, IsEffrosMeasurable (F n))
    (hne : ∀ n ω, (F n ω).Nonempty) (hclosed : ∀ n, ∀ᵐ ω ∂μ, IsClosed (F n ω))
    {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    (hbdd : ∀ n, ∀ᵐ ω ∂μ, ∀ y ∈ F n ω, ‖y‖ ≤ ξ ω) :
    aumannIntegral μ (fun ω ↦ seqSetLiminf (fun n ↦ F n ω)) ⊆
      seqSetLiminf (fun n ↦ aumannIntegral μ (F n)) := by
  have heq : (fun n ↦ aumannIntegral μ (F n)) = fun n ↦ aeAumannIntegral μ (F n) :=
    funext fun n ↦ (aeAumannIntegral_eq_aumannIntegral_of_nonempty (hne n)).symm
  rw [heq]
  exact aumannIntegral_subset_aeAumannIntegral.trans
    (aeAumannIntegral_seqSetLiminf_subset hmeas (fun n ↦ .of_forall (hne n)) hclosed hξ hbdd)

/-- Convexified sequential upper-limit selection lemma via Dunford–Pettis weak compactness in
$L^1(\nu)$ and Mazur's lemma: on **any** finite measure space $(\Omega, \Sigma, \nu)$, if a
sequence $(u_k)$ is uniformly dominated in norm by $\xi \in \mathcal{L}^1(\nu; \mathbb{R})$ and
$\int_\Omega u_k\,d\nu \to z$, then $z = \int_\Omega g\,d\nu$ for an integrable function $g$ taking
values $\nu$-almost everywhere in $\mathrm{conv}\bigl(\limsup_{k \to \infty} \{u_k(\omega)\}\bigr)$.
-/
private lemma exists_ae_mem_convexHull_seqSetLimsup_of_tendsto_integral
    {Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : ℕ → Ω → E} (hu_int : ∀ k, Integrable (u k) ν)
    {ξ : Ω → ℝ} (hξ : Integrable ξ ν) (hu_le : ∀ k, ∀ᵐ ω ∂ν, ‖u k ω‖ ≤ ξ ω)
    {z : E} (hz : Tendsto (fun k ↦ ∫ ω, u k ω ∂ν) atTop (𝓝 z)) :
    ∃ g : Ω → E, Integrable g ν ∧ (∫ ω, g ω ∂ν) = z ∧
      ∀ᵐ ω ∂ν, g ω ∈ convexHull ℝ (seqSetLimsup (fun k ↦ {u k ω})) := by
  let d := Module.finrank ℝ E
  have hfinrank_eq : Module.finrank ℝ E = Module.finrank ℝ (Fin d → ℝ) := by simp [d]
  let e : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfinrank_eq
  have hcoord_int : ∀ (k : ℕ) (j : Fin d), Integrable (fun ω ↦ e (u k ω) j) ν := fun k j ↦
    ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap).integrable_comp (hu_int k)
  let U_Lp : ℕ → Fin d → Lp ℝ 1 ν := fun k j ↦
    (memLp_one_iff_integrable.mpr (hcoord_int k j)).toLp (fun ω ↦ e (u k ω) j)
  have hUI_coord : ∀ j : Fin d,
      UniformIntegrable (fun f : (range fun k ↦ U_Lp k j) ↦ ((f : Lp ℝ 1 ν) : Ω → ℝ)) 1 ν := by
    intro j
    let A_j : Set (Lp ℝ 1 ν) := range fun k ↦ U_Lp k j
    let Cj : ℝ := ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
      e.toContinuousLinearMap‖
    have hdom_int : Integrable (fun ω ↦ (Cj + 1) * |ξ ω|) ν := hξ.abs.const_mul (Cj + 1)
    have hdom_mem : MemLp (fun ω ↦ (Cj + 1) * |ξ ω|) 1 ν := memLp_one_iff_integrable.mpr hdom_int
    have hdom_unif : UnifIntegrable (fun _ : A_j ↦ fun ω ↦ (Cj + 1) * |ξ ω|) 1 ν :=
      unifIntegrable_const le_rfl ENNReal.one_ne_top hdom_mem
    have hae_le : ∀ f : A_j,
        (fun ω ↦ ‖((f : Lp ℝ 1 ν) : Ω → ℝ) ω‖ₑ) ≤ᵐ[ν] fun ω ↦ ‖(Cj + 1) * |ξ ω|‖ₑ := by
      rintro ⟨_, ⟨k, rfl⟩⟩
      filter_upwards [(memLp_one_iff_integrable.mpr (hcoord_int k j)).coeFn_toLp, hu_le k]
        with ω hcoe hle
      have h1 : ‖e (u k ω) j‖ ≤ Cj * ‖u k ω‖ :=
        ((ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap).le_opNorm (u k ω)
      have h2 : ‖(U_Lp k j : Ω → ℝ) ω‖ ≤ (Cj + 1) * |ξ ω| := by
        rw [hcoe]
        have hCj_nn : 0 ≤ Cj := norm_nonneg _
        have hξ_le : ‖u k ω‖ ≤ |ξ ω| := hle.trans (le_abs_self _)
        calc ‖e (u k ω) j‖ ≤ Cj * ‖u k ω‖ := h1
          _ ≤ Cj * |ξ ω| := mul_le_mul_of_nonneg_left hξ_le hCj_nn
          _ ≤ (Cj + 1) * |ξ ω| := by nlinarith [abs_nonneg (ξ ω)]
      have h3 : ‖(U_Lp k j : Ω → ℝ) ω‖ ≤ ‖(Cj + 1) * |ξ ω|‖ :=
        h2.trans (Real.le_norm_self _)
      calc ‖(U_Lp k j : Ω → ℝ) ω‖ₑ
          = ENNReal.ofReal ‖(U_Lp k j : Ω → ℝ) ω‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal ‖(Cj + 1) * |ξ ω|‖ := ENNReal.ofReal_le_ofReal h3
        _ = ‖(Cj + 1) * |ξ ω|‖ₑ := ofReal_norm _
    refine ⟨hdom_unif.ae_mono (fun f ↦ Lp.aestronglyMeasurable f.val) hae_le, ?_⟩
    calc (⨆ f : A_j, eLpNorm ((f : Lp ℝ 1 ν) : Ω → ℝ) 1 ν)
        ≤ eLpNorm (fun ω ↦ (Cj + 1) * |ξ ω|) 1 ν :=
          iSup_le fun f ↦ eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable f.val) (hae_le f)
      _ < ∞ := hdom_mem.eLpNorm_lt_top
  have hex_weak : ∀ m : ℕ, m ≤ d →
      ∃ (φ : ℕ → ℕ) (w : Fin d → Lp ℝ 1 ν), StrictMono φ ∧
        ∀ j : Fin d, j.val < m →
          Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ 1 ν) (U_Lp (φ k) j)) atTop
            (𝓝 (toWeakSpace ℝ (Lp ℝ 1 ν) (w j))) := by
    intro m hm
    induction m with
    | zero => exact ⟨id, fun _ ↦ 0, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
        obtain ⟨φ₀, w₀, hφ₀_mono, hφ₀_conv⟩ := ih (Nat.le_of_succ_le hm)
        let j_m : Fin d := ⟨m, hm⟩
        have hrel_cpct := Lp.isCompact_closure_toWeakSpace_of_uniformIntegrable (hUI_coord j_m)
        obtain ⟨wm, ψ, hψ_mono, hψ_conv⟩ :=
          TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hrel_cpct
            (u := fun k ↦ U_Lp (φ₀ k) j_m) (fun k ↦ mem_range_self (φ₀ k))
        refine ⟨φ₀ ∘ ψ, Function.update w₀ j_m wm, hφ₀_mono.comp hψ_mono, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hj_ne : j ≠ j_m := fun h ↦ hlt.ne (congrArg Fin.val h)
          rw [Function.update_of_ne hj_ne]
          exact (hφ₀_conv j hlt).comp hψ_mono.tendsto_atTop
        · have hj_eq : j = j_m := Fin.ext heq
          rw [hj_eq, Function.update_self]
          exact hψ_conv
  obtain ⟨φ, wLp, hφ_mono, hφ_weak⟩ := hex_weak d le_rfl
  let g : Ω → E := fun ω ↦ e.symm (fun j ↦ (wLp j : Ω → ℝ) ω)
  have hg_int : Integrable g ν :=
    e.symm.toContinuousLinearMap.integrable_comp
      (integrable_pi_of_forall' fun j ↦ L1.integrable_coeFn (wLp j))
  have hg_integral : (∫ ω, g ω ∂ν) = z := by
    apply e.injective
    ext j
    let πj : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) j).comp e.toContinuousLinearMap
    have h_lhs : e (∫ ω, g ω ∂ν) j = ∫ ω, (wLp j : Ω → ℝ) ω ∂ν := by
      change πj (∫ ω, g ω ∂ν) = ∫ ω, (wLp j : Ω → ℝ) ω ∂ν
      rw [← ContinuousLinearMap.integral_comp_comm πj hg_int]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp [πj, g]
    have h_tendsto_j : Tendsto (fun k ↦ ∫ ω, (U_Lp (φ k) j : Ω → ℝ) ω ∂ν) atTop
        (𝓝 (∫ ω, (wLp j : Ω → ℝ) ω ∂ν)) := by
      simpa using Lp.tendsto_setIntegral_of_tendsto_toWeakSpace (hφ_weak j j.isLt) univ
    have h_uk_eq : ∀ k, (∫ ω, (U_Lp (φ k) j : Ω → ℝ) ω ∂ν) = e (∫ ω, u (φ k) ω ∂ν) j := by
      intro k
      have hcongr := integral_congr_ae
        (memLp_one_iff_integrable.mpr (hcoord_int (φ k) j)).coeFn_toLp
      rw [hcongr]
      change (∫ ω, πj (u (φ k) ω) ∂ν) = πj (∫ ω, u (φ k) ω ∂ν)
      exact ContinuousLinearMap.integral_comp_comm πj (hu_int (φ k))
    have h_tendsto_z : Tendsto (fun k ↦ e (∫ ω, u (φ k) ω ∂ν) j) atTop (𝓝 (e z j)) :=
      (πj.continuous.tendsto z).comp (hz.comp hφ_mono.tendsto_atTop)
    rw [h_lhs]
    exact tendsto_nhds_unique (by simpa only [h_uk_eq] using h_tendsto_j) h_tendsto_z
  let V := Fin d → Lp ℝ 1 ν
  let U_V : ℕ → V := fun k j ↦ U_Lp (φ k) j
  let W_V : V := fun j ↦ wLp j
  have h_weak_V : Tendsto (fun k ↦ toWeakSpace ℝ V (U_V k)) atTop (𝓝 (toWeakSpace ℝ V W_V)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Λ
    have hΛ_sum : ∀ v : V, Λ v =
        ∑ j : Fin d, Λ (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ Lp ℝ 1 ν) j (v j)) := by
      intro v
      have hv_eq : v = ∑ j : Fin d,
          ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ Lp ℝ 1 ν) j (v j) := by
        ext i; rw [Finset.sum_apply]; simp [ContinuousLinearMap.single_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
    have hfn_eq : (fun k ↦ Λ (U_V k)) = fun k ↦
        ∑ j : Fin d, Λ (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ Lp ℝ 1 ν) j (U_V k j)) :=
      funext fun k ↦ hΛ_sum (U_V k)
    rw [hfn_eq, hΛ_sum W_V]
    refine Finset.univ.induction_on (by simp) ?_
    intro j s hjs ih
    simp_rw [Finset.sum_insert hjs]
    let Λj : StrongDual ℝ (Lp ℝ 1 ν) :=
      Λ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ Lp ℝ 1 ν) j)
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hφ_weak j j.isLt) Λj).add ih
  obtain ⟨s_fin, wt, hwt_nn, hwt_sum, hseq_tendsto⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak h_weak_V
  let seqV : ℕ → V := fun n ↦ ∑ i ∈ s_fin n, wt n i • U_V (n + i)
  have hex_ae_sub : ∀ r : ℕ, r ≤ d →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ j : Fin d, j.val < r →
          ∀ᵐ ω ∂ν, Tendsto (fun n ↦ (seqV (ψ n) j : Ω → ℝ) ω) atTop (𝓝 ((wLp j : Ω → ℝ) ω)) := by
    intro r hr
    induction r with
    | zero => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
        obtain ⟨ψ₀, hψ₀_mono, hψ₀_ae⟩ := ih (Nat.le_of_succ_le hr)
        let jr : Fin d := ⟨r, hr⟩
        have hj_tendsto : Tendsto (fun n ↦ seqV (ψ₀ n) jr) atTop (𝓝 (wLp jr)) :=
          ((continuous_apply jr).tendsto W_V).comp (hseq_tendsto.comp hψ₀_mono.tendsto_atTop)
        obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ :=
          (tendstoInMeasure_of_tendsto_Lp hj_tendsto).exists_seq_tendsto_ae
        refine ⟨ψ₀ ∘ ψ₁, hψ₀_mono.comp hψ₁_mono, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact (hψ₀_ae j hlt).mono fun ω hω ↦ hω.comp hψ₁_mono.tendsto_atTop
        · have hj_eq : j = jr := Fin.ext heq
          simpa [hj_eq] using hψ₁_ae
  obtain ⟨ψ, hψ_mono_V, hψ_ae⟩ := hex_ae_sub d le_rfl
  have hseq_eval_ae : ∀ n : ℕ, ∀ᵐ ω ∂ν,
      e.symm (fun j ↦ (seqV (ψ n) j : Ω → ℝ) ω) ∈ convexHull ℝ {u (φ k) ω | k ≥ ψ n} := by
    intro n
    have h_coord_ae : ∀ j : Fin d,
        (seqV (ψ n) j : Ω → ℝ) =ᵐ[ν]
          fun ω ↦ ∑ i ∈ s_fin (ψ n), wt (ψ n) i * e (u (φ (ψ n + i)) ω) j := by
      intro j
      have hj_eq : seqV (ψ n) j = ∑ i ∈ s_fin (ψ n), wt (ψ n) i • U_Lp (φ (ψ n + i)) j := by
        dsimp only [seqV, U_V]; rw [Finset.sum_apply]; rfl
      rw [hj_eq]; clear hj_eq
      let sf := s_fin (ψ n)
      change ((∑ i ∈ sf, wt (ψ n) i • U_Lp (φ (ψ n + i)) j : Lp ℝ 1 ν) : Ω → ℝ) =ᵐ[ν]
        fun ω ↦ ∑ i ∈ sf, wt (ψ n) i * e (u (φ (ψ n + i)) ω) j
      induction sf using Finset.induction_on with
      | empty =>
          filter_upwards [Lp.coeFn_zero ℝ 1 ν] with ω hω
          simpa using hω
      | insert a s ha ih =>
          have h1 := Lp.coeFn_add (wt (ψ n) a • U_Lp (φ (ψ n + a)) j)
            (∑ i ∈ s, wt (ψ n) i • U_Lp (φ (ψ n + i)) j)
          have h2 := Lp.coeFn_smul (wt (ψ n) a) (U_Lp (φ (ψ n + a)) j)
          have h3 := (memLp_one_iff_integrable.mpr (hcoord_int (φ (ψ n + a)) j)).coeFn_toLp
          filter_upwards [h1, h2, h3, ih] with ω hω1 hω2 hω3 hωs
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change ((wt (ψ n) a • U_Lp (φ (ψ n + a)) j +
            ∑ i ∈ s, wt (ψ n) i • U_Lp (φ (ψ n + i)) j : Lp ℝ 1 ν) : Ω → ℝ) ω = _
          rw [hω1, Pi.add_apply, hω2, Pi.smul_apply, smul_eq_mul, hω3, hωs]
    filter_upwards [eventually_all.mpr h_coord_ae] with ω hω_sum
    have heval_eq : e.symm (fun j ↦ (seqV (ψ n) j : Ω → ℝ) ω) =
        ∑ i ∈ s_fin (ψ n), wt (ψ n) i • u (φ (ψ n + i)) ω := by
      apply e.injective; ext j
      rw [ContinuousLinearEquiv.apply_symm_apply, hω_sum j, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [heval_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun i hi ↦ hwt_nn (ψ n) i hi) (hwt_sum (ψ n))
      fun i _ ↦ subset_convexHull ℝ _ ⟨ψ n + i, Nat.le_add_right (ψ n) i, rfl⟩
  have h_tail_ae : ∀ m : ℕ, ∀ᵐ ω ∂ν,
      g ω ∈ closure (convexHull ℝ {u (φ k) ω | k ≥ m}) := by
    intro m
    filter_upwards [eventually_all.mpr fun j ↦ hψ_ae j j.isLt,
      eventually_countable_forall.mpr hseq_eval_ae] with ω hω_lim hω_mem
    have h_lim_E : Tendsto (fun n ↦ e.symm (fun j ↦ (seqV (ψ n) j : Ω → ℝ) ω)) atTop (𝓝 (g ω)) :=
      (e.symm.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hω_lim)
    refine isClosed_closure.mem_of_tendsto h_lim_E ?_
    filter_upwards [hψ_mono_V.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
    have hmono : {u (φ k) ω | k ≥ ψ n} ⊆ {u (φ k) ω | k ≥ m} := by
      rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hn.trans hk, rfl⟩
    exact subset_closure (convexHull_mono hmono (hω_mem n))
  refine ⟨g, hg_int, hg_integral, ?_⟩
  filter_upwards [eventually_countable_forall.mpr h_tail_ae,
    eventually_countable_forall.mpr hu_le] with ω hω_tails hω_bdd
  let R : ℝ := max (ξ ω) 0
  let Km : ℕ → Set E := fun m ↦ closure {u (φ k) ω | k ≥ m}
  have hKm_sub_ball : ∀ m, Km m ⊆ closedBall (0 : E) R := fun m ↦
    closure_minimal (by rintro _ ⟨k, _, rfl⟩; rw [mem_closedBall_zero_iff]
                        exact (hω_bdd (φ k)).trans (le_max_left _ _)) isClosed_closedBall
  have hKm_cpct : ∀ m, IsCompact (Km m) := fun m ↦
    (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure (hKm_sub_ball m)
  have hKm_anti : Antitone Km := fun m₁ m₂ hm ↦
    closure_mono fun _ ⟨k, hk, heq⟩ ↦ ⟨k, hm.trans hk, heq⟩
  have h_in_conv_Km : ∀ m, g ω ∈ convexHull ℝ (Km m) := fun m ↦
    closure_minimal (convexHull_mono subset_closure) (hKm_cpct m).convexHull.isClosed (hω_tails m)
  have h_inter_conv : g ω ∈ convexHull ℝ (⋂ m : ℕ, Km m) := by
    let L : Set E := ⋂ m : ℕ, Km m
    have hL_cpct : IsCompact L :=
      (isCompact_closedBall (0 : E) R).of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_closure)
        ((iInter_subset Km 0).trans (hKm_sub_ball 0))
    by_contra hnot
    obtain ⟨ℓ, u_sep, hℓ_L, hℓ_g⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ L) hL_cpct.convexHull.isClosed hnot
    let U : Set E := {x : E | ℓ x < u_sep}
    have hU_nhds : U ∈ 𝓝ˢ L := (isOpen_lt ℓ.continuous continuous_const).mem_nhdsSet.mpr
      fun x hx ↦ hℓ_L x (subset_convexHull ℝ L hx)
    obtain ⟨m₀, hm₀⟩ := exists_subset_nhds_of_isCompact' hKm_anti.directed_ge hKm_cpct
      (fun _ ↦ isClosed_closure) hU_nhds
    have hg_in_U : g ω ∈ U :=
      convexHull_min hm₀ ((convex_Iio u_sep).linear_preimage ℓ.toLinearMap) (h_in_conv_Km m₀)
    exact lt_irrefl u_sep (hℓ_g.trans hg_in_U)
  refine convexHull_mono (fun x hx ↦ ?_) h_inter_conv
  rw [mem_iInter] at hx
  rw [mem_seqSetLimsup_iff_isOpen]
  intro V hV hxV
  rw [frequently_atTop]
  intro N
  obtain ⟨y, hyV, ⟨k, hkN, rfl⟩⟩ := (_root_.mem_closure_iff.mp (hx N)) V hV hxV
  exact ⟨φ k, hkN.trans (hφ_mono.id_le k), u (φ k) ω, hyV, rfl⟩

private lemma exists_countable_atoms_isAtomless_compl {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ A : ℕ → Set Ω,
      (∀ j, MeasurableSet (A j)) ∧ Pairwise (Disjoint on A) ∧
        (∀ j, A j = ∅ ∨ μ.IsAtom (A j)) ∧
        IsAtomless (μ.restrict (⋃ j, A j)ᶜ) := by
  classical
  let Valid (R : Set Ω) (B : Set Ω) : Prop := B ⊆ R ∧ (B = ∅ ∨ μ.IsAtom B)
  let _ : ∀ R, Nonempty {B : Set Ω // Valid R B} :=
    fun R ↦ ⟨⟨∅, empty_subset R, Or.inl rfl⟩⟩
  let s_val : Set Ω → ℝ≥0∞ := fun R ↦ ⨆ b : {B : Set Ω // Valid R B}, μ (Subtype.val b)
  have hs_lt : ∀ R : Set Ω, s_val R < ∞ := fun R ↦
    (iSup_le fun b ↦ measure_mono (subset_univ (Subtype.val b))).trans_lt (measure_lt_top μ univ)
  let step : Set Ω → Set Ω := fun R ↦
    if hs : 0 < s_val R then
      Subtype.val (Classical.choose (exists_lt_of_lt_ciSup
        (ENNReal.half_lt_self hs.ne' (hs_lt R).ne : s_val R / 2 < s_val R)))
    else ∅
  have step_spec : ∀ R : Set Ω,
      MeasurableSet (step R) ∧ step R ⊆ R ∧
        (step R = ∅ ∨ μ.IsAtom (step R)) ∧
        ∀ B, B ⊆ R → μ.IsAtom B → μ B ≤ 2 * μ (step R) := by
    intro R
    dsimp only [step]
    split_ifs with hs
    · let b₀ : {B : Set Ω // Valid R B} :=
        Classical.choose (exists_lt_of_lt_ciSup
          (ENNReal.half_lt_self hs.ne' (hs_lt R).ne : s_val R / 2 < s_val R))
      have hb₀ : s_val R / 2 < μ (Subtype.val b₀) :=
        Classical.choose_spec (exists_lt_of_lt_ciSup
          (ENNReal.half_lt_self hs.ne' (hs_lt R).ne : s_val R / 2 < s_val R))
      have hb₀_meas : MeasurableSet (Subtype.val b₀) := by
        rcases b₀.prop.2 with h0 | hat
        · exact h0 ▸ MeasurableSet.empty
        · exact hat.measurableSet
      refine ⟨hb₀_meas, b₀.prop.1, b₀.prop.2, fun B hBR hB ↦ ?_⟩
      have hle_s : μ B ≤ s_val R :=
        le_iSup (fun b : {B : Set Ω // Valid R B} ↦ μ (Subtype.val b)) ⟨B, hBR, Or.inr hB⟩
      have hs_le : s_val R ≤ 2 * μ (Subtype.val b₀) := by
        have hlt := (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp hb₀
        exact (mul_comm (μ (Subtype.val b₀)) 2 ▸ hlt).le
      exact hle_s.trans hs_le
    · have hs0 : s_val R = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs)
      refine ⟨MeasurableSet.empty, empty_subset R, Or.inl rfl, fun B hBR hB ↦ ?_⟩
      have hle_s : μ B ≤ s_val R :=
        le_iSup (fun b : {B : Set Ω // Valid R B} ↦ μ (Subtype.val b)) ⟨B, hBR, Or.inr hB⟩
      rw [hs0] at hle_s
      simp [nonpos_iff_eq_zero.mp hle_s]
  let R : ℕ → Set Ω := Nat.rec univ fun _ Rn ↦ Rn \ step Rn
  let A : ℕ → Set Ω := fun n ↦ step (R n)
  have hR_sub : ∀ {m n : ℕ}, m ≤ n → R n ⊆ R m := by
    intro m n hmn; induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact sdiff_subset.trans ih
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦ (step_spec (R n)).1
  have hA_sub_R : ∀ n, A n ⊆ R n := fun n ↦ (step_spec (R n)).2.1
  have hA_atom : ∀ n, A n = ∅ ∨ μ.IsAtom (A n) := fun n ↦ (step_spec (R n)).2.2.1
  have hA_disj : Pairwise (Disjoint on A) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := fun hij ↦
      disjoint_sdiff_self_right.mono_right ((hA_sub_R _).trans (hR_sub (Nat.succ_le_of_lt hij)))
    exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim hlt fun hji ↦ (hlt hji).symm
  have hA_tendsto_zero : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
    have htsum_le : (∑' n : ℕ, μ (A n)) ≤ μ univ := by
      rw [← measure_iUnion hA_disj hA_meas]; exact measure_mono (subset_univ _)
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (htsum_le.trans_lt (measure_lt_top μ univ)).ne
  have h_compl_sub_R : ∀ n, (⋃ j, A j)ᶜ ⊆ R n := by
    intro n; induction n with
    | zero => exact subset_univ _
    | succ n ih => exact fun ω hω ↦ ⟨ih hω, fun hAn ↦ hω (mem_iUnion.mpr ⟨n, hAn⟩)⟩
  refine ⟨A, hA_meas, hA_disj, hA_atom, ⟨fun B hB_meas hB_pos ↦ ?_⟩⟩
  by_contra! hB_atom_ν
  let S_compl : Set Ω := (⋃ j, A j)ᶜ
  let B₀ : Set Ω := B ∩ S_compl
  have hB₀_μ : μ B₀ = (μ.restrict S_compl) B := (Measure.restrict_apply hB_meas).symm
  have hB₀_pos : 0 < μ B₀ := hB₀_μ ▸ hB_pos
  have hB₀_atom : μ.IsAtom B₀ := by
    rw [Measure.isAtom_iff]
    refine ⟨hB_meas.inter (MeasurableSet.iUnion hA_meas).compl, hB₀_pos, fun C hCB₀ hC ↦ ?_⟩
    have hC_sub_B : C ⊆ B := hCB₀.trans inter_subset_left
    have hC_eq : (μ.restrict S_compl) C = μ C := by
      rw [Measure.restrict_apply hC, inter_eq_left.mpr (hCB₀.trans inter_subset_right)]
    rcases le_or_gt ((μ.restrict S_compl) C) 0 with h0 | hpos
    · exact Or.inl (hC_eq ▸ nonpos_iff_eq_zero.mp h0)
    · exact Or.inr ((hC_eq.symm.trans (le_antisymm (measure_mono hC_sub_B)
        (hB_atom_ν C hC hC_sub_B hpos))).trans hB₀_μ.symm)
  have h2_tendsto : Tendsto (fun n ↦ 2 * μ (A n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hA_tendsto_zero (Or.inr ENNReal.ofNat_ne_top)
  exact hB₀_pos.not_ge (ge_of_tendsto' h2_tendsto fun n ↦
    (step_spec (R n)).2.2.2 B₀ (inter_subset_right.trans (h_compl_sub_R n)) hB₀_atom)

private lemma exists_ae_mem_seqSetLimsup_on_atoms {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : ℕ → Set Ω} (hA_meas : ∀ j, MeasurableSet (A j))
    (hA_disj : Pairwise (Disjoint on A)) (hA_atom : ∀ j, A j = ∅ ∨ μ.IsAtom (A j))
    {u : ℕ → Ω → E} (hu_int : ∀ k, IntegrableOn (u k) (⋃ j, A j) μ)
    {ξ : Ω → ℝ} (hξ : IntegrableOn ξ (⋃ j, A j) μ)
    (hu_le : ∀ k, ∀ᵐ ω ∂(μ.restrict (⋃ j, A j)), ‖u k ω‖ ≤ ξ ω)
    {z : E} (hz : Tendsto (fun k ↦ ∫ ω in ⋃ j, A j, u k ω ∂μ) atTop (𝓝 z)) :
    ∃ g : Ω → E, IntegrableOn g (⋃ j, A j) μ ∧ (∫ ω in ⋃ j, A j, g ω ∂μ) = z ∧
      ∀ᵐ ω ∂(μ.restrict (⋃ j, A j)),
        g ω ∈ seqSetLimsup (fun k ↦ {u k ω}) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S : Set Ω := ⋃ j, A j
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion hA_meas
  have hex_M : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ξ =ᵐ[μ.restrict (A j)] fun _ ↦ M := by
    intro j
    rcases hA_atom j with h_empty | hatom
    · refine ⟨0, le_rfl, ?_⟩
      rw [Filter.EventuallyEq, h_empty, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    · have hξ_j : AEMeasurable ξ (μ.restrict (A j)) :=
        (hξ.mono_set (subset_iUnion A j)).aestronglyMeasurable.aemeasurable
      obtain ⟨M₀, hM₀⟩ := hξ_j.exists_ae_eq_const_restrict_of_atom (measure_ne_top μ (A j)) hatom
      have hpos := hatom.pos
      have : NeZero (μ.restrict (A j)) := ⟨by
        rw [← Measure.measure_univ_ne_zero, Measure.restrict_apply_univ]; exact hpos.ne'⟩
      have hu0_j : ∀ᵐ ω ∂(μ.restrict (A j)), ‖u 0 ω‖ ≤ ξ ω :=
        ae_mono (Measure.restrict_mono (subset_iUnion A j) le_rfl) (hu_le 0)
      obtain ⟨ω₀, hω₀_eq, hω₀_le⟩ := (hM₀.and hu0_j).exists
      exact ⟨M₀, (norm_nonneg _).trans (hω₀_eq ▸ hω₀_le), hM₀⟩
  choose M hM_nn hM_ae using hex_M
  have hex_c : ∀ (k j : ℕ), ∃ c : E, ‖c‖ ≤ M j ∧ u k =ᵐ[μ.restrict (A j)] fun _ ↦ c := by
    intro k j
    rcases hA_atom j with h_empty | hatom
    · refine ⟨0, by simp [hM_nn j], ?_⟩
      rw [Filter.EventuallyEq, h_empty, Measure.restrict_empty, ae_zero]
      exact Filter.eventually_bot
    · have huk_j : AEMeasurable (u k) (μ.restrict (A j)) :=
        ((hu_int k).mono_set (subset_iUnion A j)).aestronglyMeasurable.aemeasurable
      obtain ⟨c, hc_ae⟩ := huk_j.exists_ae_eq_const_restrict_of_atom (measure_ne_top μ (A j)) hatom
      have hpos := hatom.pos
      have : NeZero (μ.restrict (A j)) := ⟨by
        rw [← Measure.measure_univ_ne_zero, Measure.restrict_apply_univ]; exact hpos.ne'⟩
      have huk_le_j : ∀ᵐ ω ∂(μ.restrict (A j)), ‖u k ω‖ ≤ ξ ω :=
        ae_mono (Measure.restrict_mono (subset_iUnion A j) le_rfl) (hu_le k)
      obtain ⟨ω₀, ⟨hc_eq, hξ_eq⟩, hle_ω₀⟩ := ((hc_ae.and (hM_ae j)).and huk_le_j).exists
      dsimp only at hc_eq hξ_eq
      exact ⟨c, by rwa [← hc_eq, ← hξ_eq], hc_ae⟩
  choose c hc_le hc_ae using hex_c
  let K_prod : Set (ℕ → E) := univ.pi fun j ↦ closedBall (0 : E) (M j)
  have hK_cpct : IsCompact K_prod := isCompact_univ_pi fun j ↦ isCompact_closedBall (0 : E) (M j)
  have hK_seq : IsSeqCompact K_prod := hK_cpct.isSeqCompact
  have hc_in_K : ∀ k, (fun j ↦ c k j) ∈ K_prod := fun k j _ ↦ by
    rw [mem_closedBall_zero_iff]; exact hc_le k j
  obtain ⟨c_lim, _, ψ, hψ_mono, hψ_tendsto⟩ := hK_seq hc_in_K
  have hc_lim_j : ∀ j, Tendsto (fun r ↦ c (ψ r) j) atTop (𝓝 (c_lim j)) :=
    tendsto_pi_nhds.mp hψ_tendsto
  classical
  let g : Ω → E := fun ω ↦ if h : ∃ j, ω ∈ A j then c_lim (Nat.find h) else 0
  have hg_on_Aj : ∀ j, ∀ ω ∈ A j, g ω = c_lim j := by
    intro j ω hω
    have hex : ∃ i, ω ∈ A i := ⟨j, hω⟩
    have hfind_eq : Nat.find hex = j := by
      by_contra hne
      exact disjoint_left.mp (hA_disj hne) (Nat.find_spec hex) hω
    simp [g, hex, hfind_eq]
  have hg_meas : Measurable g := by
    intro U hU
    have hpre : g ⁻¹' U = (⋃ j : ℕ, if c_lim j ∈ U then A j else ∅) ∪
        (Sᶜ ∩ if (0 : E) ∈ U then univ else ∅) := by
      ext ω
      simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
      by_cases hex : ∃ j, ω ∈ A j
      · obtain ⟨j₀, hj₀⟩ := hex
        have hωS : ω ∈ S := mem_iUnion.mpr ⟨j₀, hj₀⟩
        rw [hg_on_Aj j₀ ω hj₀]
        simp only [hωS, not_true_eq_false, false_and, or_false]
        constructor
        · intro hU₀; exact ⟨j₀, by simp [hU₀, hj₀]⟩
        · rintro ⟨j, hj⟩
          by_cases hcj : c_lim j ∈ U
          · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcj hc] at hj
            have hjeq : j = j₀ := by
              by_contra hne
              exact disjoint_left.mp (hA_disj hne) hj hj₀
            rwa [← hjeq]
          · simp [hcj] at hj
      · have hnotS : ω ∉ S := fun hS ↦ hex (mem_iUnion.mp hS)
        have hg0 : g ω = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hex
        rw [hg0]
        simp only [hnotS, not_false_eq_true, true_and]
        constructor
        · intro h0; exact Or.inr (by simp [h0])
        · rintro (⟨j, hj⟩ | h0)
          · by_cases hcj : c_lim j ∈ U
            · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcj hc] at hj
              exact absurd ⟨j, hj⟩ hex
            · simp [hcj] at hj
          · by_cases h0U : (0 : E) ∈ U
            · exact h0U
            · simp [h0U] at h0
    rw [hpre]
    refine (MeasurableSet.iUnion fun j ↦ ?_).union (hS_meas.compl.inter ?_)
    · split_ifs
      · exact hA_meas j
      · exact MeasurableSet.empty
    · split_ifs
      · exact MeasurableSet.univ
      · exact MeasurableSet.empty
  have h_ae_S_iff : ∀ P : Ω → Prop,
      (∀ᵐ ω ∂(μ.restrict S), P ω) ↔ ∀ j, ∀ᵐ ω ∂(μ.restrict (A j)), P ω := by
    intro P
    simp only [ae_iff, Measure.restrict_apply' hS_meas]
    constructor
    · intro h0 j
      rw [Measure.restrict_apply' (hA_meas j)]
      exact measure_mono_null (inter_subset_inter_right _ (subset_iUnion A j)) h0
    · intro hj
      have hunion : {ω | ¬P ω} ∩ S = ⋃ j, {ω | ¬P ω} ∩ A j := by
        ext ω; simp [S, inter_iUnion]
      rw [hunion]
      refine measure_iUnion_null fun j ↦ ?_
      simpa [Measure.restrict_apply' (hA_meas j)] using hj j
  have hg_tendsto : ∀ᵐ ω ∂(μ.restrict S), Tendsto (fun r ↦ u (ψ r) ω) atTop (𝓝 (g ω)) := by
    rw [h_ae_S_iff]
    intro j
    filter_upwards [eventually_countable_forall.mpr fun r ↦ hc_ae (ψ r) j,
      ae_restrict_mem (hA_meas j)] with ω hcr hωA
    rw [hg_on_Aj j ω hωA]
    simpa only [hcr] using hc_lim_j j
  have hg_mem_limsup : ∀ᵐ ω ∂(μ.restrict S),
      g ω ∈ seqSetLimsup (fun k ↦ {u k ω}) := by
    filter_upwards [hg_tendsto] with ω hlim
    exact mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨ψ, fun r ↦ u (ψ r) ω, hψ_mono, hlim, fun _ ↦ rfl⟩
  have hg_int : IntegrableOn g S μ := by
    refine hξ.mono' hg_meas.stronglyMeasurable.aestronglyMeasurable ?_
    rw [h_ae_S_iff]
    intro j
    have hc_lim_le : ‖c_lim j‖ ≤ M j :=
      le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp (hc_lim_j j))
        fun r ↦ hc_le (ψ r) j
    filter_upwards [hM_ae j, ae_restrict_mem (hA_meas j)] with ω hMω hωA
    rw [hg_on_Aj j ω hωA, hMω]
    exact hc_lim_le
  have hg_int_eq : (∫ ω in S, g ω ∂μ) = z := by
    have htend : Tendsto (fun r ↦ ∫ ω in S, u (ψ r) ω ∂μ) atTop (𝓝 (∫ ω in S, g ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence ξ
        (fun r ↦ (hu_int (ψ r)).aestronglyMeasurable) hξ (fun r ↦ hu_le (ψ r)) hg_tendsto
    exact tendsto_nhds_unique htend (hz.comp hψ_mono.tendsto_atTop)
  exact ⟨g, hg_int, hg_int_eq, hg_mem_limsup⟩

/-- **Aumann's Kuratowski Dominated Convergence Theorem — upper limit (`seqSetLimsup`) inclusion**:
on **any** finite measure space $(\Omega, \Sigma, \mu)$ (with or without atoms) and any
finite-dimensional real normed space $E$, if $(F_n)_{n \in \mathbb{N}}$ is a sequence of Effros
measurable set-valued maps uniformly integrably bounded by $\xi \in \mathcal{L}^1(\mu; \mathbb{R})$,
then
$\limsup_{n \to \infty} \int_\Omega^{\mathrm{ae}} F_n\,d\mu \subseteq
\int_\Omega^{\mathrm{ae}} (\limsup_{n \to \infty} F_n)\,d\mu$. -/
theorem seqSetLimsup_aeAumannIntegral_subset {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → Ω → Set E} (hmeas : ∀ n, IsEffrosMeasurable (F n))
    {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    (hbdd : ∀ n, ∀ᵐ ω ∂μ, ∀ y ∈ F n ω, ‖y‖ ≤ ξ ω) :
    seqSetLimsup (fun n ↦ aeAumannIntegral μ (F n)) ⊆
      aeAumannIntegral μ (fun ω ↦ seqSetLimsup (fun n ↦ F n ω)) := by
  intro y hy
  obtain ⟨φ, y_seq, hφ_mono, hy_tendsto, hy_mem⟩ :=
    mem_seqSetLimsup_iff_exists_subseq.mp hy
  choose f hf_sel hf_int_eq using fun k ↦ mem_aeAumannIntegral_iff.mp (hy_mem k)
  have hf_int : ∀ k, Integrable (f k) μ := fun k ↦ (hf_sel k).1
  have hf_le : ∀ k, ∀ᵐ ω ∂μ, ‖f k ω‖ ≤ ξ ω := by
    intro k
    filter_upwards [(hf_sel k).2, hbdd (φ k)] with ω hmem hle
    exact hle (f k ω) hmem
  have hf_tendsto : Tendsto (fun k ↦ ∫ ω, f k ω ∂μ) atTop (𝓝 y) := by
    simpa only [hf_int_eq] using hy_tendsto
  obtain ⟨A, hA_meas, hA_disj, hA_atom, h_atomless⟩ := exists_countable_atoms_isAtomless_compl μ
  let S : Set Ω := ⋃ j, A j
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion hA_meas
  let R_int : ℝ := ∫ ω, |ξ ω| ∂μ
  have h_S_norm : ∀ k, ‖∫ ω in S, f k ω ∂μ‖ ≤ R_int := by
    intro k
    calc ‖∫ ω in S, f k ω ∂μ‖
        ≤ ∫ ω in S, ‖f k ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω in S, |ξ ω| ∂μ := by
          refine integral_mono_ae (hf_int k).norm.integrableOn hξ.abs.integrableOn ?_
          exact ae_restrict_of_ae ((hf_le k).mono fun ω hle ↦ hle.trans (le_abs_self _))
      _ ≤ ∫ ω, |ξ ω| ∂μ :=
          setIntegral_le_integral hξ.abs (.of_forall fun ω ↦ abs_nonneg (ξ ω))
  obtain ⟨z_pa, _, ψ, hψ_mono, hψ_pa⟩ :=
    (isCompact_closedBall (0 : E) R_int).isSeqCompact fun k ↦
      mem_closedBall_zero_iff.mpr (h_S_norm k)
  let z_na : E := y - z_pa
  have hψ_na : Tendsto (fun r ↦ ∫ ω in Sᶜ, f (ψ r) ω ∂μ) atTop (𝓝 z_na) := by
    have hsplit : ∀ r, (∫ ω in Sᶜ, f (ψ r) ω ∂μ) =
        (∫ ω, f (ψ r) ω ∂μ) - ∫ ω in S, f (ψ r) ω ∂μ := fun r ↦
      eq_sub_of_add_eq' (integral_add_compl hS_meas (hf_int (ψ r)))
    simp_rw [hsplit]
    exact (hf_tendsto.comp hψ_mono.tendsto_atTop).sub hψ_pa
  obtain ⟨g_pa, hg_pa_int, hg_pa_eq, hg_pa_mem⟩ :=
    exists_ae_mem_seqSetLimsup_on_atoms hA_meas hA_disj hA_atom
      (fun r ↦ (hf_int (ψ r)).integrableOn) hξ.integrableOn
      (fun r ↦ ae_restrict_of_ae (hf_le (ψ r))) hψ_pa
  have hg_pa_F : ∀ᵐ ω ∂(μ.restrict S),
      g_pa ω ∈ seqSetLimsup (fun n ↦ F n ω) := by
    filter_upwards [hg_pa_mem,
      ae_restrict_of_ae (eventually_countable_forall.mpr fun r ↦ (hf_sel (ψ r)).2)]
      with ω hmem hall
    obtain ⟨θ, u_sub, hθ_mono, hu_lim, hu_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hmem
    refine mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨(φ ∘ ψ) ∘ θ, u_sub, (hφ_mono.comp hψ_mono).comp hθ_mono, hu_lim, fun k ↦ ?_⟩
    rw [mem_singleton_iff.mp (hu_mem k)]
    exact hall (θ k)
  let μ_na : Measure Ω := μ.restrict Sᶜ
  obtain ⟨g_conv, hg_conv_int, hg_conv_eq, hg_conv_mem⟩ :=
    exists_ae_mem_convexHull_seqSetLimsup_of_tendsto_integral (ν := μ_na)
      (fun r ↦ (hf_int (ψ r)).integrableOn) hξ.integrableOn
      (fun r ↦ ae_restrict_of_ae (hf_le (ψ r))) hψ_na
  let L_map : Ω → Set E := fun ω ↦ seqSetLimsup (fun n ↦ F n ω)
  have hL_closed : ∀ ω, IsClosed (L_map ω) := fun ω ↦
    isClosed_seqSetLimsup (fun n ↦ F n ω)
  have hL_eff : IsEffrosMeasurable L_map := isEffrosMeasurable_seqSetLimsup hmeas
  have hL_bdd : ∀ᵐ ω ∂μ_na, ∀ x ∈ L_map ω, ‖x‖ ≤ ξ ω := by
    filter_upwards [ae_restrict_of_ae (eventually_countable_forall.mpr hbdd)] with ω hle x hx
    obtain ⟨θ, u_sub, _, hu_lim, hu_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hx
    exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hu_lim)
      fun k ↦ hle (θ k) (u_sub k) (hu_mem k)
  have hg_conv_in_L : ∀ᵐ ω ∂μ_na, g_conv ω ∈ convexHull ℝ (L_map ω) := by
    filter_upwards [hg_conv_mem,
      ae_restrict_of_ae (eventually_countable_forall.mpr fun r ↦ (hf_sel (ψ r)).2)]
      with ω hmem hall
    refine convexHull_mono (fun x hx ↦ ?_) hmem
    obtain ⟨θ, u_sub, hθ_mono, hu_lim, hu_mem⟩ := mem_seqSetLimsup_iff_exists_subseq.mp hx
    refine mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨(φ ∘ ψ) ∘ θ, u_sub, (hφ_mono.comp hψ_mono).comp hθ_mono, hu_lim, fun k ↦ ?_⟩
    rw [mem_singleton_iff.mp (hu_mem k)]
    exact hall (θ k)
  have hz_na_mem_conv : z_na ∈ aeAumannIntegral μ_na (fun ω ↦ convexHull ℝ (L_map ω)) :=
    ⟨g_conv, ⟨hg_conv_int, hg_conv_in_L⟩, hg_conv_eq⟩
  have hz_na_mem : z_na ∈ aeAumannIntegral μ_na L_map := by
    rwa [IsAtomless.aeAumannIntegral_convexHull_eq (.of_forall hL_closed) hL_eff
      ⟨ξ, hξ.integrableOn, hL_bdd⟩] at hz_na_mem_conv
  obtain ⟨g_na, ⟨hg_na_int, hg_na_F⟩, hg_na_eq⟩ := hz_na_mem
  let g : Ω → E := S.indicator g_pa + Sᶜ.indicator g_na
  have hg_int : Integrable g μ :=
    (integrable_indicator_iff hS_meas).mpr hg_pa_int |>.add
      ((integrable_indicator_iff hS_meas.compl).mpr hg_na_int)
  refine ⟨g, ⟨hg_int, ?_⟩, ?_⟩
  · have h_pa_ae : ∀ᵐ ω ∂μ, ω ∈ S → g_pa ω ∈ L_map ω := (ae_restrict_iff' hS_meas).mp hg_pa_F
    have h_na_ae : ∀ᵐ ω ∂μ, ω ∈ Sᶜ → g_na ω ∈ L_map ω :=
      (ae_restrict_iff' hS_meas.compl).mp hg_na_F
    filter_upwards [h_pa_ae, h_na_ae] with ω h₁ h₂
    change g ω ∈ L_map ω
    dsimp only [g, Pi.add_apply]
    by_cases hω : ω ∈ S
    · have hnotc : ω ∉ Sᶜ := fun hc ↦ hc hω
      rw [indicator_of_mem hω, indicator_of_notMem hnotc, add_zero]
      exact h₁ hω
    · have hωc : ω ∈ Sᶜ := hω
      rw [indicator_of_notMem hω, indicator_of_mem hωc, zero_add]
      exact h₂ hωc
  · calc ∫ ω, g ω ∂μ
        = (∫ ω, S.indicator g_pa ω ∂μ) + ∫ ω, Sᶜ.indicator g_na ω ∂μ :=
          integral_add ((integrable_indicator_iff hS_meas).mpr hg_pa_int)
            ((integrable_indicator_iff hS_meas.compl).mpr hg_na_int)
      _ = (∫ ω in S, g_pa ω ∂μ) + ∫ ω in Sᶜ, g_na ω ∂μ := by
          rw [integral_indicator hS_meas, integral_indicator hS_meas.compl]
      _ = z_pa + z_na := by rw [hg_pa_eq, hg_na_eq]
      _ = y := add_sub_cancel z_pa y

/-- **Aumann's Kuratowski Dominated Convergence Theorem — upper limit (`seqSetLimsup`) inclusion**
(`aumannIntegral` form when $\limsup_{n \to \infty} F_n(\omega) \ne \emptyset$ for all $\omega$). -/
theorem seqSetLimsup_aumannIntegral_subset {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ → Ω → Set E} (hmeas : ∀ n, IsEffrosMeasurable (F n))
    (hne_lim : ∀ ω, (seqSetLimsup (fun n ↦ F n ω)).Nonempty)
    {ξ : Ω → ℝ} (hξ : Integrable ξ μ)
    (hbdd : ∀ n, ∀ᵐ ω ∂μ, ∀ y ∈ F n ω, ‖y‖ ≤ ξ ω) :
    seqSetLimsup (fun n ↦ aumannIntegral μ (F n)) ⊆
      aumannIntegral μ (fun ω ↦ seqSetLimsup (fun n ↦ F n ω)) := by
  rw [← aeAumannIntegral_eq_aumannIntegral_of_nonempty hne_lim]
  exact (seqSetLimsup_mono (.of_forall fun _ ↦ aumannIntegral_subset_aeAumannIntegral)).trans
    (seqSetLimsup_aeAumannIntegral_subset hmeas hξ hbdd)

end DominatedConvergence

/-! ### Part 2: Aumann's Compactness Theorem and Sharpness Witnesses -/

section CompactnessAndWitnesses

/-- **Aumann's Compactness Theorem** (`aeAumannIntegral` form): on any finite measure space
$(\Omega, \Sigma, \mu)$ and finite-dimensional real normed space $E$, if $F : \Omega \to
\mathcal{P}(E)$ is Effros measurable, $\mu$-almost-everywhere closed-valued, and integrably
bounded, then $\int_\Omega^{\mathrm{ae}} F\,d\mu$ is compact in $E$. -/
theorem isCompact_aeAumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω)) (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    IsCompact (aeAumannIntegral μ F) := by
  obtain ⟨ξ, hξ_int, hξ_le⟩ := hbdd
  have hcl_int : IsClosed (aeAumannIntegral μ F) := by
    rw [← closure_subset_iff_isClosed, ← seqSetLimsup_const (aeAumannIntegral μ F)]
    refine (seqSetLimsup_aeAumannIntegral_subset (fun _ ↦ hmeas) hξ_int
      (fun _ ↦ hξ_le)).trans ?_
    have h_const_eq : ∀ᵐ ω ∂μ,
        seqSetLimsup (fun _ : ℕ ↦ F ω) = F ω := by
      filter_upwards [hclosed] with ω hcl
      rw [seqSetLimsup_const, hcl.closure_eq]
    rw [aeAumannIntegral_congr_ae h_const_eq]
  have h_sub_ball : aeAumannIntegral μ F ⊆ closedBall (0 : E) (∫ ω, |ξ ω| ∂μ) := by
    rintro y ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖∫ ω, f ω ∂μ‖
        ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm f
      _ ≤ ∫ ω, |ξ ω| ∂μ := by
          refine integral_mono_ae hf_int.norm hξ_int.abs ?_
          filter_upwards [hf_mem, hξ_le] with ω hmem hle
          exact (hle (f ω) hmem).trans (le_abs_self _)
  exact (isCompact_closedBall (0 : E) (∫ ω, |ξ ω| ∂μ)).of_isClosed_subset hcl_int h_sub_ball

/-- **Aumann's Compactness Theorem** (`aumannIntegral` form): on any finite measure space
$(\Omega, \Sigma, \mu)$ and finite-dimensional real normed space $E$, if $F : \Omega \to
\mathcal{P}(E)$ is Effros measurable, $\mu$-almost-everywhere closed-valued, and integrably
bounded, then $\int_\Omega F\,d\mu$ is compact in $E$. -/
theorem isCompact_aumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω)) (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    IsCompact (aumannIntegral μ F) := by
  by_cases hne : ∀ ω, (F ω).Nonempty
  · rw [← aeAumannIntegral_eq_aumannIntegral_of_nonempty hne]
    exact isCompact_aeAumannIntegral hclosed hmeas hbdd
  · push Not at hne
    obtain ⟨ω₀, hω₀⟩ := hne
    have hempty : aumannIntegral μ F = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      rcases mem_aumannIntegral_iff.mp hy with ⟨f, hf, -⟩
      rcases isIntegrableSelection_iff.mp hf with ⟨-, hmem⟩
      exact notMem_empty (f ω₀) (hω₀ ▸ hmem ω₀)
    rw [hempty]
    exact isCompact_empty

/-- Under the hypotheses of `isCompact_aumannIntegral` together with nonempty fibers, the Aumann
integral $\int_\Omega F\,d\mu = \int_\Omega^{\mathrm{ae}} F\,d\mu$ is nonempty and compact. -/
theorem nonempty_and_isCompact_aumannIntegral {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Set E} (hne : ∀ ω, (F ω).Nonempty) (hclosed : ∀ᵐ ω ∂μ, IsClosed (F ω))
    (hmeas : IsEffrosMeasurable F)
    (hbdd : ∃ ξ : Ω → ℝ, Integrable ξ μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ F ω, ‖y‖ ≤ ξ ω) :
    (aumannIntegral μ F).Nonempty ∧ IsCompact (aumannIntegral μ F) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  refine ⟨?_, isCompact_aumannIntegral hclosed hmeas hbdd⟩
  rw [← aeAumannIntegral_eq_aumannIntegral_of_nonempty hne]
  obtain ⟨ξ, hξ_int, hξ_le⟩ := hbdd
  have hne_cl : ∀ ω, (closure (F ω)).Nonempty := fun ω ↦ (hne ω).closure
  have hcl_cl : ∀ ω, IsClosed (closure (F ω)) := fun _ ↦ isClosed_closure
  let f : Ω → E := measurableSelection hne_cl hcl_cl hmeas.closure
  have hf_meas : Measurable f := measurable_measurableSelection hne_cl hcl_cl hmeas.closure
  have hf_F : ∀ᵐ ω ∂μ, f ω ∈ F ω := by
    filter_upwards [hclosed] with ω hcl
    exact hcl.closure_eq ▸ measurableSelection_mem hne_cl hcl_cl hmeas.closure ω
  have hf_int : Integrable f μ := by
    refine hξ_int.mono' hf_meas.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hf_F, hξ_le] with ω hmem hle
    exact hle (f ω) hmem
  exact ⟨∫ ω, f ω ∂μ, f, ⟨hf_int, hf_F⟩, rfl⟩

/-- **Sharpness of integrable boundedness**: on $([0, 1], \mathcal{L}^1|_{[0, 1]})$, the Effros
measurable compact-valued map $F(t) = \{(0, 0), (t^{-1}, 1)\}$ ($t > 0$), $F(t) = \{(0, 0)\}$
($t \le 0$) satisfies $(\ln 2, 0) \in \overline{\int_{[0, 1]} F\,d\mathcal{L}^1} \setminus
\int_{[0, 1]} F\,d\mathcal{L}^1$, so $\int_{[0, 1]} F\,d\mathcal{L}^1$ is neither closed nor
compact. -/
theorem exists_not_isClosed_aumannIntegral_unbounded :
    ∃ F : ℝ → Set (ℝ × ℝ),
      IsEffrosMeasurable F ∧ (∀ t, (F t).Nonempty ∧ IsCompact (F t)) ∧
        (Real.log 2, (0 : ℝ)) ∈
          closure (aumannIntegral (volume.restrict (Icc (0 : ℝ) 1)) F) \
            aumannIntegral (volume.restrict (Icc (0 : ℝ) 1)) F ∧
        ¬ IsClosed (aumannIntegral (volume.restrict (Icc (0 : ℝ) 1)) F) ∧
        ¬ IsCompact (aumannIntegral (volume.restrict (Icc (0 : ℝ) 1)) F) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let F : ℝ → Set (ℝ × ℝ) := fun t ↦
    if 0 < t then {(0, 0), (t⁻¹, 1)} else {(0, 0)}
  have hF_ne_cpct : ∀ t, (F t).Nonempty ∧ IsCompact (F t) := by
    intro t
    dsimp only [F]
    split_ifs
    · exact ⟨⟨(0, 0), Or.inl rfl⟩, isCompact_singleton.insert _⟩
    · exact ⟨singleton_nonempty _, isCompact_singleton⟩
  have hF_eff : IsEffrosMeasurable F := by
    classical
    intro U hU
    let γ : ℝ → ℝ × ℝ := fun t ↦ (t⁻¹, 1)
    have hγ_meas : Measurable γ := measurable_inv.prodMk measurable_const
    have heq : SetValuedMap.preimage F U =
        (if ((0 : ℝ), (0 : ℝ)) ∈ U then univ else ∅) ∪ (Ioi (0 : ℝ) ∩ (γ ⁻¹' U)) := by
      ext t
      by_cases ht : 0 < t <;> by_cases h0 : ((0 : ℝ), (0 : ℝ)) ∈ U
      · simp only [SetValuedMap.mem_preimage_iff, F, γ, ht, ↓reduceIte, h0, mem_union, mem_univ,
          true_or, iff_true]
        exact ⟨(0, 0), Or.inl rfl, h0⟩
      · simp only [SetValuedMap.mem_preimage_iff, F, γ, ht, ↓reduceIte, h0, mem_union,
          mem_empty_iff_false, false_or, mem_inter_iff, mem_Ioi, true_and, mem_preimage]
        constructor
        · rintro ⟨p, hpF, hpU⟩
          rcases hpF with rfl | hp_eq
          · exact absurd hpU h0
          · rwa [mem_singleton_iff.mp hp_eq] at hpU
        · intro hγU
          exact ⟨(t⁻¹, 1), Or.inr (mem_singleton _), hγU⟩
      · simp only [SetValuedMap.mem_preimage_iff, F, γ, ht, ↓reduceIte, h0, mem_union, mem_univ,
          true_or, iff_true]
        exact ⟨(0, 0), mem_singleton _, h0⟩
      · simp only [SetValuedMap.mem_preimage_iff, F, γ, ht, ↓reduceIte, h0, mem_union,
          mem_empty_iff_false, mem_inter_iff, mem_Ioi, false_and, or_self, iff_false]
        rintro ⟨p, hpF, hpU⟩
        exact h0 (mem_singleton_iff.mp hpF ▸ hpU)
    rw [heq]
    refine (?_ : MeasurableSet (if ((0 : ℝ), (0 : ℝ)) ∈ U then univ else ∅)).union
      (measurableSet_Ioi.inter (hγ_meas hU.measurableSet))
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
  have h_in_closure : (Real.log 2, (0 : ℝ)) ∈ closure (aumannIntegral μ F) := by
    rw [mem_closure_iff_seq_limit]
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ha_pos : ∀ n, 0 < a n := fun n ↦ by positivity
    have h2a_le : ∀ n, 2 * a n ≤ 1 := by
      intro n
      dsimp only [a]
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    let f : ℕ → ℝ → ℝ × ℝ := fun n t ↦
      (Ioc (a n) (2 * a n)).indicator (fun s ↦ (s⁻¹, (1 : ℝ))) t
    have hf_sel : ∀ n, IsIntegrableSelection μ F (f n) := by
      intro n
      rw [isIntegrableSelection_iff]
      refine ⟨?_, fun t ↦ ?_⟩
      · have hcont : ContinuousOn (fun s : ℝ ↦ (s⁻¹, (1 : ℝ))) (Icc (a n) (2 * a n)) :=
          (continuousOn_inv₀.mono fun s (hs : s ∈ Icc (a n) (2 * a n)) ↦
            ((ha_pos n).trans_le hs.1).ne').prodMk continuousOn_const
        have hint_Ioc : IntegrableOn (fun s : ℝ ↦ (s⁻¹, (1 : ℝ))) (Ioc (a n) (2 * a n)) volume :=
          hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc).integrableOn
      · dsimp only [f, F]
        by_cases ht : t ∈ Ioc (a n) (2 * a n)
        · have ht_pos : 0 < t := (ha_pos n).trans ht.1
          simp [ht, ht_pos]
        · rw [indicator_of_notMem ht]
          change ((0 : ℝ), (0 : ℝ)) ∈ if 0 < t then {(0, 0), (t⁻¹, 1)} else {(0, 0)}
          split_ifs
          · exact Or.inl rfl
          · exact mem_singleton _
    have hf_int_val : ∀ n, (∫ t, f n t ∂μ) = (Real.log 2, a n) := by
      intro n
      have hsub : Ioc (a n) (2 * a n) ⊆ Icc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨(ha_pos n).le.trans ht.1.le, ht.2.trans (h2a_le n)⟩
      have h_rest : μ.restrict (Ioc (a n) (2 * a n)) = volume.restrict (Ioc (a n) (2 * a n)) := by
        dsimp only [μ]
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
      have h_eq1 : (∫ t, f n t ∂μ) =
          ∫ t in Ioc (a n) (2 * a n), (t⁻¹, (1 : ℝ)) ∂volume := by
        dsimp only [f]
        rw [integral_indicator measurableSet_Ioc, h_rest]
      rw [h_eq1]
      have hcont : ContinuousOn (fun s : ℝ ↦ (s⁻¹, (1 : ℝ))) (Icc (a n) (2 * a n)) :=
        (continuousOn_inv₀.mono fun s (hs : s ∈ Icc (a n) (2 * a n)) ↦
          ((ha_pos n).trans_le hs.1).ne').prodMk continuousOn_const
      have hint_Ioc : IntegrableOn (fun s : ℝ ↦ (s⁻¹, (1 : ℝ))) (Ioc (a n) (2 * a n)) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hfst : (∫ t in Ioc (a n) (2 * a n), (t⁻¹, (1 : ℝ)) ∂volume).1 =
          ∫ t in Ioc (a n) (2 * a n), t⁻¹ ∂volume :=
        (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ) hint_Ioc).symm
      have hsnd : (∫ t in Ioc (a n) (2 * a n), (t⁻¹, (1 : ℝ)) ∂volume).2 =
          ∫ t in Ioc (a n) (2 * a n), (1 : ℝ) ∂volume :=
        (ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.snd ℝ ℝ ℝ) hint_Ioc).symm
      ext
      · rw [hfst]
        have hab : a n ≤ 2 * a n := by linarith [ha_pos n]
        rw [← intervalIntegral.integral_of_le hab,
          integral_inv_of_pos (ha_pos n) (by positivity),
          mul_div_cancel_right₀ (2 : ℝ) (ha_pos n).ne']
      · rw [hsnd, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [ha_pos n]),
          smul_eq_mul, mul_one]
        ring
    refine ⟨fun n ↦ (Real.log 2, a n), fun n ↦ ?_, ?_⟩
    · dsimp only
      rw [← hf_int_val n, mem_aumannIntegral_iff]
      exact ⟨f n, hf_sel n, rfl⟩
    · refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
      have h_inv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_comp := h_inv.comp (tendsto_add_atTop_nat 1)
      refine h_comp.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, a]
      push_cast
      ring_nf
  have h_not_mem : (Real.log 2, (0 : ℝ)) ∉ aumannIntegral μ F := by
    intro hmem
    rcases mem_aumannIntegral_iff.mp hmem with ⟨f, hf, hint_eq⟩
    rcases isIntegrableSelection_iff.mp hf with ⟨hf_int, hf_mem⟩
    have hf2_int : Integrable (fun t ↦ (f t).2) μ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hf_int
    have hf_props : ∀ t, 0 ≤ (f t).2 ∧ ((f t).2 = 0 → (f t).1 = 0) := by
      intro t
      have ht := hf_mem t
      dsimp only [F] at ht
      split_ifs at ht with hpos
      · rcases ht with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
      · rw [mem_singleton_iff.mp ht]; simp
    have hf2_int_zero : (∫ t, (f t).2 ∂μ) = 0 := by
      calc (∫ t, (f t).2 ∂μ)
          = (ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ t, f t ∂μ) :=
            ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.snd ℝ ℝ ℝ) hf_int
        _ = (Real.log 2, (0 : ℝ)).2 := by rw [hint_eq]; rfl
        _ = 0 := rfl
    have hf2_nn : 0 ≤ᵐ[μ] (fun t ↦ (f t).2) := .of_forall fun t ↦ (hf_props t).1
    have hf2_ae0 : (fun t ↦ (f t).2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf2_nn hf2_int).mp hf2_int_zero
    have hf1_ae0 : (fun t ↦ (f t).1) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      hf2_ae0.mono fun t ht ↦ (hf_props t).2 ht
    have hf1_int_zero : (∫ t, (f t).1 ∂μ) = 0 := by
      rw [integral_congr_ae hf1_ae0, integral_zero]
    have hf1_log2 : (∫ t, (f t).1 ∂μ) = Real.log 2 := by
      calc (∫ t, (f t).1 ∂μ)
          = (ContinuousLinearMap.fst ℝ ℝ ℝ) (∫ t, f t ∂μ) :=
            ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.fst ℝ ℝ ℝ) hf_int
        _ = (Real.log 2, (0 : ℝ)).1 := by rw [hint_eq]; rfl
        _ = Real.log 2 := rfl
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have h_not_closed : ¬ IsClosed (aumannIntegral μ F) := fun hcl ↦
    h_not_mem (hcl.closure_eq ▸ h_in_closure)
  exact ⟨F, hF_eff, hF_ne_cpct, ⟨h_in_closure, h_not_mem⟩, h_not_closed,
    fun hcpct ↦ h_not_closed hcpct.isClosed⟩

/-- **Sharpness of fiber nonemptiness in lower Kuratowski convergence**: on
$([0, 1], \mathcal{L}^1|_{[0, 1]})$, the closed-valued Effros measurable sequence
$F_n(t) = \emptyset$ ($0 < t < (n + 1)^{-1}$), $F_n(t) = \{0\}$ (otherwise) is uniformly bounded by
$0$, yet $\int_{[0, 1]}^{\mathrm{ae}} (\liminf_{n \to \infty} F_n)\,d\mathcal{L}^1 = \{0\}$ while
$\liminf_{n \to \infty} \int_{[0, 1]}^{\mathrm{ae}} F_n\,d\mathcal{L}^1 = \emptyset$. -/
theorem exists_not_aeAumannIntegral_seqSetLiminf_subset :
    ∃ F : ℕ → ℝ → Set ℝ,
      (∀ n, IsEffrosMeasurable (F n)) ∧ (∀ n t, IsClosed (F n t)) ∧
        (∀ n t, ∀ y ∈ F n t, ‖y‖ ≤ (0 : ℝ)) ∧
        aeAumannIntegral (volume.restrict (Icc (0 : ℝ) 1))
          (fun t ↦ seqSetLiminf (fun n ↦ F n t)) = {(0 : ℝ)} ∧
        seqSetLiminf
          (fun n ↦ aeAumannIntegral (volume.restrict (Icc (0 : ℝ) 1)) (F n)) = ∅ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let F : ℕ → ℝ → Set ℝ := fun n t ↦
    if t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) then ∅ else {0}
  have hF_closed : ∀ n t, IsClosed (F n t) := by
    intro n t; dsimp only [F]; split_ifs
    · exact isClosed_empty
    · exact isClosed_singleton
  have hF_eff : ∀ n, IsEffrosMeasurable (F n) := by
    classical
    intro n U _
    have heq : SetValuedMap.preimage (F n) U =
        if (0 : ℝ) ∈ U then (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)))ᶜ else ∅ := by
      ext t
      rw [SetValuedMap.mem_preimage_iff]
      dsimp only [F]
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd ht hc, empty_inter]
        by_cases h0 : (0 : ℝ) ∈ U
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, mem_compl_iff]
          exact ⟨fun ⟨x, hx⟩ ↦ False.elim hx, fun hnot ↦ absurd ht hnot⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
          exact ⟨fun ⟨x, hx⟩ ↦ False.elim hx, False.elim⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
        by_cases h0 : (0 : ℝ) ∈ U
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc, mem_compl_iff]
          exact ⟨fun _ ↦ ht, fun _ ↦ ⟨0, mem_singleton 0, h0⟩⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, mem_empty_iff_false]
          exact ⟨fun ⟨x, hx0, hxU⟩ ↦ h0 (mem_singleton_iff.mp hx0 ▸ hxU), False.elim⟩
    rw [heq]
    split_ifs
    · exact isOpen_Ioo.measurableSet.compl
    · exact MeasurableSet.empty
  have hF_bdd : ∀ n t, ∀ y ∈ F n t, ‖y‖ ≤ (0 : ℝ) := by
    intro n t y hy
    dsimp only [F] at hy
    split_ifs at hy
    · exact False.elim hy
    · rw [mem_singleton_iff.mp hy, norm_zero]
  have h_liminf_pt : ∀ t, seqSetLiminf (fun n ↦ F n t) = {(0 : ℝ)} := by
    intro t
    have hev : ∀ᶠ n in atTop, F n t = {(0 : ℝ)} := by
      by_cases ht : 0 < t
      · obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have h1 : 1 / ((n : ℝ) + 1) < t := by
          have hn' : 1 / t < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            linarith
          exact (div_lt_iff₀ (by positivity)).mpr
            (((div_lt_iff₀ ht).mp hn').trans_eq (mul_comm _ _))
        have hnot : t ∉ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h ↦ h1.not_gt h.2
        dsimp only [F]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      · refine .of_forall fun n ↦ ?_
        have hnot : t ∉ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h ↦ ht h.1
        dsimp only [F]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    have hsub₁ : seqSetLiminf (fun n ↦ F n t) ⊆ seqSetLiminf (fun _ ↦ {(0 : ℝ)}) :=
      seqSetLiminf_mono (hev.mono fun _ h ↦ h.subset)
    have hsub₂ : seqSetLiminf (fun _ ↦ {(0 : ℝ)}) ⊆ seqSetLiminf (fun n ↦ F n t) :=
      seqSetLiminf_mono (hev.mono fun _ h ↦ h.symm.subset)
    have hconst : seqSetLiminf (fun _ : ℕ ↦ {(0 : ℝ)}) = {(0 : ℝ)} := by
      rw [seqSetLiminf_const, isClosed_singleton.closure_eq]
    exact Subset.antisymm (hsub₁.trans_eq hconst) (hconst.symm.trans_subset hsub₂)
  have h_ae_each_empty : ∀ n, aeAumannIntegral μ (F n) = ∅ := by
    intro n
    refine eq_empty_of_forall_notMem fun y ⟨f, ⟨_, hf_mem⟩, _⟩ ↦ ?_
    let J : Set ℝ := Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
    have hlen_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hJ_sub : J ⊆ Icc (0 : ℝ) 1 := fun t ht ↦
      ⟨ht.1.le, ht.2.le.trans
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))⟩
    have hμJ_pos : 0 < μ J := by
      dsimp only [μ]
      rw [Measure.restrict_apply isOpen_Ioo.measurableSet, inter_eq_left.mpr hJ_sub,
        Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.mpr hlen_pos
    have hμJ_zero : μ J = 0 := by
      refine measure_mono_null (fun t (ht : t ∈ J) ↦ ?_) (ae_iff.mp hf_mem)
      intro hmem; dsimp only [F] at hmem
      rwa [ite_eq_left_iff.mpr fun hc ↦ absurd ht hc] at hmem
    exact hμJ_pos.ne' hμJ_zero
  have h_lhs : aeAumannIntegral μ (fun t ↦ seqSetLiminf (fun n ↦ F n t)) = {(0 : ℝ)} := by
    simp_rw [h_liminf_pt]
    rw [aeAumannIntegral_eq_aumannIntegral_of_nonempty fun _ ↦ singleton_nonempty 0]
    ext y
    rw [mem_aumannIntegral_iff, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      rcases isIntegrableSelection_iff.mp hf with ⟨-, hmem⟩
      simp [funext fun t ↦ mem_singleton_iff.mp (hmem t)]
    · rintro rfl
      exact ⟨0, isIntegrableSelection_iff.mpr ⟨integrable_zero _ _ _, fun _ ↦ rfl⟩,
        integral_zero _ _⟩
  have h_rhs : seqSetLiminf (fun n ↦ aeAumannIntegral μ (F n)) = ∅ := by
    simp_rw [h_ae_each_empty, seqSetLiminf_const, closure_empty]
  exact ⟨F, hF_eff, hF_closed, hF_bdd, h_lhs, h_rhs⟩

/-- **Compact non-convex mixed-measure witness**: on $\mathbb{R}$ equipped with the finite measure
$\mu = \mathcal{L}^1|_{[0, 1]} + \delta_2$ (which has both an atomless part and an atom), the
compact-valued Effros measurable map $F(t) = \{0, 1\}$ ($t \le 1$), $F(t) = \{0, 3\}$ ($t > 1$)
satisfies $\int_{\mathbb{R}} F\,d\mu = [0, 1] \cup [3, 4]$, which is compact and **not** convex. -/
theorem aumannIntegral_mixed_lebesgue_add_dirac_not_convex :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) + Measure.dirac (2 : ℝ)
    let F : ℝ → Set ℝ := fun t ↦ if t ≤ 1 then {(0 : ℝ), 1} else {(0 : ℝ), 3}
    aumannIntegral μ F = Icc (0 : ℝ) 1 ∪ Icc (3 : ℝ) 4 ∧
      IsCompact (aumannIntegral μ F) ∧ ¬ Convex ℝ (aumannIntegral μ F) := by
  intro μ F
  let μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let μ₂ : Measure ℝ := Measure.dirac (2 : ℝ)
  have hIcc_fin : volume (Icc (0 : ℝ) 1) ≠ ∞ := by simp
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁]⟩
  have h_eq : aumannIntegral μ F = Icc (0 : ℝ) 1 ∪ Icc (3 : ℝ) 4 := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      rcases mem_aumannIntegral_iff.mp hy with ⟨f, hf, rfl⟩
      rcases isIntegrableSelection_iff.mp hf with ⟨hf_int, hf_mem⟩
      have hf_μ₁ : Integrable f μ₁ := hf_int.left_of_add_measure
      have hf_μ₂ : Integrable f μ₂ := hf_int.right_of_add_measure
      have h_add : (∫ t, f t ∂μ) = (∫ t, f t ∂μ₁) + ∫ t, f t ∂μ₂ :=
        integral_add_measure hf_μ₁ hf_μ₂
      have h_dirac : (∫ t, f t ∂μ₂) = f 2 := integral_dirac f 2
      have hf_Icc : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1 := by
        intro t ht
        have h := hf_mem t
        dsimp only [F] at h
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd ht.2 hc] at h
        rcases h with h0 | h1
        · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
        · rw [mem_singleton_iff.mp h1]; exact ⟨zero_le_one, le_rfl⟩
      have h_int₁_Icc : (∫ t, f t ∂μ₁) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨setIntegral_nonneg measurableSet_Icc fun t ht ↦ (hf_Icc t ht).1, ?_⟩
        have hle := setIntegral_mono_on (μ := volume) hf_μ₁
          (integrableOn_const hIcc_fin) measurableSet_Icc fun t ht ↦ (hf_Icc t ht).2
        simpa [Real.volume_real_Icc_of_le zero_le_one] using hle
      have hf2_mem : f 2 = 0 ∨ f 2 = 3 := by
        have h := hf_mem 2
        dsimp only [F] at h
        norm_num at h
        exact h
      rw [h_add, h_dirac]
      rcases hf2_mem with hf2 | hf2
      · exact Or.inl ⟨by linarith [h_int₁_Icc.1], by linarith [h_int₁_Icc.2]⟩
      · exact Or.inr ⟨by linarith [h_int₁_Icc.1], by linarith [h_int₁_Icc.2]⟩
    · rintro y (hy₁ | hy₂)
      · let f : ℝ → ℝ := (Icc (0 : ℝ) y).indicator (fun _ ↦ (1 : ℝ))
        have hf_μ₁ : Integrable f μ₁ := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
        have hf_μ₂ : Integrable f μ₂ := (integrable_const (1 : ℝ)).indicator measurableSet_Icc
        have hf_sel : IsIntegrableSelection μ F f := by
          rw [isIntegrableSelection_iff]
          refine ⟨hf_μ₁.add_measure hf_μ₂, fun t ↦ ?_⟩
          dsimp only [f, F]
          by_cases ht_Icc : t ∈ Icc (0 : ℝ) y
          · simp [ht_Icc, ht_Icc.2.trans hy₁.2]
          · by_cases ht_le1 : t ≤ 1 <;> simp [ht_Icc, ht_le1]
        have hf2 : f 2 = 0 := indicator_of_notMem (fun h ↦ by linarith [h.2, hy₁.2]) _
        have hint₁ : (∫ t, f t ∂μ₁) = y := by
          have hsub : Icc (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hy₁.2⟩
          dsimp only [f, μ₁]
          rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
            inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Icc_of_le hy₁.1,
            smul_eq_mul, mul_one, sub_zero]
        rw [mem_aumannIntegral_iff]
        refine ⟨f, hf_sel, ?_⟩
        rw [integral_add_measure hf_μ₁ hf_μ₂, integral_dirac, hint₁, hf2, add_zero]
      · let c : ℝ := y - 3
        have hc : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
        let f : ℝ → ℝ := fun t ↦
          (Icc (0 : ℝ) c).indicator (fun _ ↦ (1 : ℝ)) t +
            ({(2 : ℝ)} : Set ℝ).indicator (fun _ ↦ (3 : ℝ)) t
        have hf₁_part : Integrable ((Icc (0 : ℝ) c).indicator (fun _ : ℝ ↦ (1 : ℝ))) μ₁ :=
          (integrable_const (1 : ℝ)).indicator measurableSet_Icc
        have hf₂_part : Integrable (({(2 : ℝ)} : Set ℝ).indicator (fun _ : ℝ ↦ (3 : ℝ))) μ₁ :=
          (integrable_const (3 : ℝ)).indicator (measurableSet_singleton 2)
        have hf_μ₁ : Integrable f μ₁ := hf₁_part.add hf₂_part
        have hf_μ₂ : Integrable f μ₂ :=
          ((integrable_const (1 : ℝ)).indicator measurableSet_Icc).add
            ((integrable_const (3 : ℝ)).indicator (measurableSet_singleton 2))
        have hf_sel : IsIntegrableSelection μ F f := by
          rw [isIntegrableSelection_iff]
          refine ⟨hf_μ₁.add_measure hf_μ₂, fun t ↦ ?_⟩
          dsimp only [f, F]
          by_cases ht2 : t = 2
          · subst ht2
            have hnot_c : (2 : ℝ) ∉ Icc (0 : ℝ) c := fun h ↦ by linarith [h.2, hc.2]
            have h2_mem : (2 : ℝ) ∈ ({(2 : ℝ)} : Set ℝ) := mem_singleton 2
            rw [indicator_of_notMem hnot_c, indicator_of_mem h2_mem]
            norm_num
          · have hnot2 : t ∉ ({(2 : ℝ)} : Set ℝ) := ht2
            rw [indicator_of_notMem hnot2, add_zero]
            by_cases ht_Icc : t ∈ Icc (0 : ℝ) c
            · have ht_le1 : t ≤ 1 := ht_Icc.2.trans hc.2
              rw [indicator_of_mem ht_Icc]
              simp [ht_le1]
            · rw [indicator_of_notMem ht_Icc]
              by_cases ht_le1 : t ≤ 1 <;> simp [ht_le1]
        have hf2 : f 2 = 3 := by
          have hnot_c : (2 : ℝ) ∉ Icc (0 : ℝ) c := fun h ↦ by linarith [h.2, hc.2]
          have h2_mem : (2 : ℝ) ∈ ({(2 : ℝ)} : Set ℝ) := mem_singleton 2
          dsimp only [f]
          rw [indicator_of_notMem hnot_c, indicator_of_mem h2_mem, zero_add]
        have hint₁ : (∫ t, f t ∂μ₁) = c := by
          have hsub : Icc (0 : ℝ) c ⊆ Icc (0 : ℝ) 1 :=
            fun t ht ↦ ⟨ht.1, ht.2.trans hc.2⟩
          have hdisj_2 : ({(2 : ℝ)} : Set ℝ) ∩ Icc (0 : ℝ) 1 = ∅ := by
            ext t; simp only [mem_inter_iff, mem_singleton_iff, mem_Icc, mem_empty_iff_false,
              iff_false]; rintro ⟨rfl, _, h⟩; linarith
          dsimp only [f]
          rw [integral_add hf₁_part hf₂_part]
          have h1 : (∫ t, (Icc (0 : ℝ) c).indicator (fun _ ↦ (1 : ℝ)) t ∂μ₁) = c := by
            dsimp only [μ₁]
            rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
              inter_eq_left.mpr hsub, setIntegral_const, Real.volume_real_Icc_of_le hc.1,
              smul_eq_mul, mul_one, sub_zero]
          have h2 : (∫ t, ({(2 : ℝ)} : Set ℝ).indicator (fun _ ↦ (3 : ℝ)) t ∂μ₁) = 0 := by
            dsimp only [μ₁]
            rw [integral_indicator (measurableSet_singleton 2),
              Measure.restrict_restrict (measurableSet_singleton 2), hdisj_2,
              Measure.restrict_empty, integral_zero_measure]
          rw [h1, h2, add_zero]
        rw [mem_aumannIntegral_iff]
        refine ⟨f, hf_sel, ?_⟩
        rw [integral_add_measure hf_μ₁ hf_μ₂, integral_dirac, hint₁, hf2]
        dsimp only [c]; ring
  refine ⟨h_eq, h_eq ▸ isCompact_Icc.union isCompact_Icc, ?_⟩
  rw [h_eq]
  intro hconv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∪ Icc (3 : ℝ) 4 := Or.inl ⟨le_rfl, zero_le_one⟩
  have h4 : (4 : ℝ) ∈ Icc (0 : ℝ) 1 ∪ Icc (3 : ℝ) 4 := Or.inr ⟨by norm_num, le_rfl⟩
  have h2 := hconv h0 h4 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h2

end CompactnessAndWitnesses

end MeasureTheory
