module

public import PaperLib.Analysis.Variational.MoscoConvergence
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalStability.GraphicalConvergence

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Automatic Minorants, Wijsman Conjugate Duality, and Attouch Subdifferential Stability

For proper, convex, lower-semicontinuous functionals (`VariationalAnalysis.InGamma0`) on real
Hilbert and finite-dimensional spaces, this module establishes Mosco congruence and convex
permanence, automatic uniform radial affine minorants and minorant-free Moreau–Yosida and proximal
stability, Wijsman's Legendre–Fenchel conjugate duality theorem, and Attouch's subdifferential and
normal-cone graphical convergence theorems.

## Main declarations

- `VariationalAnalysis.tendstoMosco_congr`, `VariationalAnalysis.tendstoMosco_congr_iff`,
  `VariationalAnalysis.tendstoMosco_const_of_convex_epigraph`,
  `VariationalAnalysis.InGamma0.tendstoMosco_const`.
- `VariationalAnalysis.exists_uniform_radial_minorant_of_tendstoMosco`,
  `VariationalAnalysis.tendsto_moreauYosida_of_tendstoMosco`,
  `VariationalAnalysis.tendsto_toReal_moreauYosida_of_tendstoMosco`,
  `VariationalAnalysis.tendsto_proximalOp_of_tendstoMosco`,
  `VariationalAnalysis.tendsto_proximalOp_of_tendstoMosco_of_tendsto`,
  `VariationalAnalysis.tendsto_toReal_moreauYosida_of_tendstoMosco_of_tendsto`,
  `VariationalAnalysis.tendsto_moreauYosida_of_tendstoMosco_of_tendsto`.
- `VariationalAnalysis.tendstoMosco_fenchelConjugate`,
  `VariationalAnalysis.tendstoMosco_fenchelConjugate_iff`,
  `TauCeti.TendstoGamma.fenchelConjugate`, `VariationalAnalysis.tendstoGamma_fenchelConjugate_iff`.
- `VariationalAnalysis.innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph`,
  `VariationalAnalysis.InGamma0.innerLimitingSubdiff_eq_subdifferential`,
  `VariationalAnalysis.tendstoGraphical_subdifferential_of_tendstoMosco`,
  `VariationalAnalysis.tendstoGraphical_innerLimitingSubdiff_of_tendstoMosco`,
  `TopologicalSpace.TendstoPK.tendstoGraphical_innerLimitingSubdiff_charIndicator`,
  `TopologicalSpace.TendstoPK.tendstoGraphical_convexNormalCone`,
  `TopologicalSpace.TendstoPK.tendstoGraphical_innerLimitingNormalCone`.

## References

* Johannes O. Royset, *Consistent approximations in composite optimization*, arXiv:2201.05250
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function Metric Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Part 1: Mosco Permanence, Congruence, and Nontrivial Witnesses -/

namespace VariationalAnalysis

section SeminormedPermanence
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Eventual equality of functional sequences preserves `TauCeti.TendstoMosco`. -/
theorem tendstoMosco_congr {F G : ℕ → E → EReal} {f : E → EReal}
    (hFG : ∀ᶠ n in atTop, F n = G n) (h : TendstoMosco F f) : TendstoMosco G f := by
  rw [tendstoMosco_iff]
  refine ⟨fun x u hu ↦ (h.le_liminf hu).trans_eq
    (Filter.liminf_congr (hFG.mono fun n hn ↦ congrFun hn (u n))), fun x ↦ ?_⟩
  obtain ⟨u, hu, hsup⟩ := h.exists_tendsto_limsup_le x
  exact ⟨u, hu, (Filter.limsup_congr (hFG.mono fun n hn ↦ (congrFun hn (u n)).symm)).trans_le hsup⟩

/-- Equivalence of `TauCeti.TendstoMosco` along eventually equal functional sequences. -/
theorem tendstoMosco_congr_iff {F G : ℕ → E → EReal} {f : E → EReal}
    (hFG : ∀ᶠ n in atTop, F n = G n) : TendstoMosco F f ↔ TendstoMosco G f :=
  ⟨tendstoMosco_congr hFG, tendstoMosco_congr (hFG.mono fun _ hn ↦ hn.symm)⟩

/-- Any norm-lower-semicontinuous functional with convex real epigraph on a real seminormed space
Mosco-converges along the constant sequence to itself. -/
theorem tendstoMosco_const_of_convex_epigraph {f : E → EReal}
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    TendstoMosco (fun _ : ℕ ↦ f) f :=
  tendstoMosco_const_iff.2 (hlsc.seqLowerSemicontinuous_toWeakSpace_of_convex_epigraph hconv)
end SeminormedPermanence

/-- Every functional `f` in `VariationalAnalysis.InGamma0` on a real seminormed space
Mosco-converges along the constant sequence to itself. -/
theorem InGamma0.tendstoMosco_const {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} (hf : InGamma0 f) : TauCeti.TendstoMosco (fun _ : ℕ ↦ f) f :=
  tendstoMosco_const_of_convex_epigraph hf.lowerSemicontinuous hf.convex_epigraph

section NormedWitnesses
-- Positive non-constant witness for `TauCeti.TendstoMosco` on any nontrivial real normed space
-- `E`: shifting `VariationalAnalysis.halfNormSq` by `(n + 1)⁻¹` yields distinct functionals in
-- $\Gamma_0(E)$ Mosco-converging to `halfNormSq`.
example (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (F : ℕ → E → EReal) (f : E → EReal) (v₀ : E),
      v₀ ≠ 0 ∧ f 0 ≠ f v₀ ∧ (∀ n, F n ≠ f) ∧ (∀ n, InGamma0 (F n)) ∧ InGamma0 f ∧
        TendstoMosco F f := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let f : E → EReal := VariationalAnalysis.halfNormSq
  let F : ℕ → E → EReal := fun n x ↦ f x + ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal)
  have hf_g : InGamma0 f := VariationalAnalysis.inGamma0_halfNormSq
  have hinv : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop (𝓝 0) := by
    simpa only [one_div, EReal.coe_zero] using
      EReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hM : TendstoMosco F f := by
    rw [tendstoMosco_iff]
    refine ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · calc f x = f x + liminf (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop := by
            rw [hinv.liminf_eq, add_zero]
        _ ≤ liminf (fun n ↦ f (u n)) atTop +
            liminf (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop :=
            add_le_add (hf_g.tendstoMosco_const.le_liminf hu) le_rfl
        _ ≤ liminf (fun n ↦ F n (u n)) atTop := EReal.le_liminf_add
    · calc limsup (fun n ↦ F n x) atTop
          ≤ limsup (fun _ : ℕ ↦ f x) atTop +
            limsup (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal)) atTop :=
            EReal.limsup_add_le (.inr (by rw [hinv.limsup_eq]; exact EReal.zero_ne_top))
              (.inr (by rw [hinv.limsup_eq]; exact EReal.zero_ne_bot))
        _ = f x := by rw [limsup_const, hinv.limsup_eq, add_zero]
  have hfv₀ : f 0 ≠ f v₀ := by
    dsimp only [f]
    rw [VariationalAnalysis.halfNormSq_zero, VariationalAnalysis.halfNormSq_apply,
      ← EReal.coe_zero, ne_eq, EReal.coe_eq_coe_iff]
    exact (show (0 : ℝ) < (2 : ℝ)⁻¹ * ‖v₀‖ ^ 2 by have := norm_pos_iff.2 hv₀; positivity).ne
  have hF_ne (n : ℕ) : F n ≠ f := fun hEq ↦ by
    have h0 := congrFun hEq 0
    dsimp only [F, f] at h0
    rw [VariationalAnalysis.halfNormSq_zero, zero_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h0
    exact (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' h0
  exact ⟨F, f, v₀, hv₀, hfv₀, hF_ne, fun n ↦ hf_g.add_const _, hf_g, hM⟩

-- Negative witness for `TauCeti.TendstoMosco` on any nontrivial real normed space `E`: an
-- alternating sequence of singleton indicators in $\Gamma_0(E)$ fails to Mosco-converge to any
-- functional, and a non-lower-semicontinuous point spike fails constant Mosco convergence.
example (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    (∃ F : ℕ → E → EReal, (∀ n, InGamma0 (F n)) ∧ ∀ g : E → EReal, ¬ TendstoMosco F g) ∧
      ∃ g : E → EReal, ¬ TendstoMosco (fun _ : ℕ ↦ g) g := by
  classical
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let F : ℕ → E → EReal := fun n ↦
    if Even n then charIndicator {(0 : E)} else charIndicator {v₀}
  have hF_gamma (n : ℕ) : InGamma0 (F n) := by
    by_cases hn : Even n <;> simp only [F, hn, ↓reduceIte]
    · exact VariationalAnalysis.inGamma0_charIndicator_iff.2
        ⟨singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩
    · exact VariationalAnalysis.inGamma0_charIndicator_iff.2
        ⟨singleton_nonempty v₀, isClosed_singleton, convex_singleton v₀⟩
  refine ⟨⟨F, hF_gamma, fun g hM ↦ ?_⟩,
    ⟨Set.indicator {(0 : E)} (fun _ ↦ (1 : EReal)), fun hconst ↦ ?_⟩⟩
  · have hG : TendstoGamma F g := hM.tendstoGamma
    have h0_le : g 0 ≤ 0 := by
      have hle := (hG.comp (φ := fun k ↦ 2 * k)
        (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩)).le_liminf
          (tendsto_const_nhds (x := (0 : E)))
      have heq : (fun k ↦ F (2 * k) 0) = fun _ ↦ (0 : EReal) := funext fun k ↦ by
        have he : Even (2 * k) := ⟨k, by omega⟩; simp [F, he]
      rwa [heq, liminf_const] at hle
    obtain ⟨u, hu, hsup⟩ := hG.exists_tendsto_limsup_le 0
    have hev_lt : ∀ᶠ n in atTop, F n (u n) < 1 :=
      eventually_lt_of_limsup_lt ((hsup.trans h0_le).trans_lt zero_lt_one)
    have hev_ball : ∀ᶠ n in atTop, dist (u n) 0 < ‖v₀‖ / 2 :=
      hu.eventually (Metric.ball_mem_nhds 0 (half_pos (norm_pos_iff.2 hv₀)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_lt.and hev_ball)
    have hm_odd : ¬ Even (2 * N + 1) := by simp
    obtain ⟨hFm, hdist⟩ := hN (2 * N + 1) (by omega)
    simp only [F, hm_odd, ↓reduceIte] at hFm
    have hum : u (2 * N + 1) = v₀ := by
      by_contra hne
      rw [VariationalAnalysis.charIndicator_of_notMem (mem_singleton_iff.not.2 hne)] at hFm
      exact not_top_lt hFm
    rw [hum, dist_zero_right] at hdist; linarith [norm_pos_iff.2 hv₀]
  · have hopen := hconst.lowerSemicontinuous.isOpen_preimage ((1 / 2 : ℝ) : EReal)
    have h0_mem : (0 : E) ∈ Set.indicator {(0 : E)} (fun _ ↦ (1 : EReal)) ⁻¹'
        Ioi ((1 / 2 : ℝ) : EReal) := by
      simp only [mem_preimage, mem_Ioi, indicator_of_mem (mem_singleton (0 : E)), ← EReal.coe_one,
        EReal.coe_lt_coe_iff]; norm_num
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0_mem
    have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀
    let y : E := (r / (2 * ‖v₀‖)) • v₀
    have hy_ne : y ≠ 0 := smul_ne_zero (div_pos hr (by positivity)).ne' hv₀
    have hy_ball : y ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hr (by positivity)).le]
      field_simp [hv_pos.ne']; linarith
    have hy_gt := hball hy_ball
    simp only [mem_preimage, mem_Ioi, indicator_of_notMem (mem_singleton_iff.not.2 hy_ne),
      ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hy_gt
    linarith

end NormedWitnesses

/-! ### Part 2: Automatic Uniform Radial Minorant and Minorant-Free Proximal Stability -/
private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {g : E → EReal} (hg : InGamma0 g) : IsProper g :=
  isProper_iff.2 ⟨hg.ne_bot, hg.exists_ne_top⟩

section HilbertAutoMinorant
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma proximalMap_eq_proximalOp_of_inGamma0 {g : H → EReal}
    (hg : InGamma0 g) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) : proximalMap g τ x = proximalOp g τ x :=
  Set.singleton_injective <|
    (moreauYosidaResolvent_eq_singleton_proximalMap (isProper_of_inGamma0 hg)
      hg.convex_epigraph hg.lowerSemicontinuous hτ x).symm.trans
      (VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp
        hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hτ x)

private lemma exists_radial_minorant_of_inGamma0 {g : H → EReal} (hg : InGamma0 g) :
    ∃ a₀ a₁ : ℝ, ∀ y : H, ((-a₀ - a₁ * ‖y‖ : ℝ) : EReal) ≤ g y := by
  have hgStar : InGamma0 (fenchelConjugate (innerₗ H) g) := hg.fenchelConjugate
  obtain ⟨w, hw_top⟩ := hgStar.exists_ne_top
  have hw_bot : fenchelConjugate (innerₗ H) g w ≠ ⊥ := hgStar.ne_bot w
  refine ⟨(fenchelConjugate (innerₗ H) g w).toReal, ‖w‖, fun y ↦ ?_⟩
  rcases eq_or_ne (g y) ⊤ with hy_top | hy_top
  · rw [hy_top]; exact le_top
  · have hfy := sub_le_fenchelConjugate (innerₗ H) g y w
    rw [innerₗ_apply_apply, ← EReal.coe_toReal hy_top (hg.ne_bot y),
      ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hfy
    have habs : |⟪y, w⟫_ℝ| ≤ ‖w‖ * ‖y‖ := (abs_real_inner_le_norm y w).trans_eq (mul_comm ‖y‖ ‖w‖)
    rw [← EReal.coe_toReal hy_top (hg.ne_bot y), EReal.coe_le_coe_iff]
    linarith [neg_abs_le ⟪y, w⟫_ℝ]

private lemma exists_tail_radial_minorant {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f)
    {x₀ : H} {r₀ : ℝ} {xSeq : ℕ → H} {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, ‖xSeq n - x₀‖ ≤ 1 ∧ F n (xSeq n) < ((r₀ + 1 : ℝ) : EReal)) :
    ∃ K : ℕ, N₀ ≤ K ∧ ∀ n ≥ K, ∀ y : H, ((-(K : ℝ) * (1 + ‖y‖) : ℝ) : EReal) ≤ F n y := by
  by_contra hno
  have hstep (k M : ℕ) : ∃ n : ℕ, max N₀ M ≤ n ∧
      ∃ y : H, F n y < ((-(k : ℝ) * (1 + ‖y‖) : ℝ) : EReal) := by
    let K : ℕ := max N₀ (max k M)
    have hK_not : ¬ ∀ n ≥ K, ∀ y : H, ((-(K : ℝ) * (1 + ‖y‖) : ℝ) : EReal) ≤ F n y :=
      fun hK ↦ hno ⟨K, le_max_left _ _, hK⟩
    push Not at hK_not; obtain ⟨n, hnK, y, hy⟩ := hK_not
    have hkK : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 ((le_max_left k M).trans (le_max_right N₀ _))
    have hmn : max N₀ M ≤ n :=
      (max_le (le_max_left N₀ _) ((le_max_right k M).trans (le_max_right N₀ _))).trans hnK
    exact ⟨n, hmn, y, hy.trans_le (EReal.coe_le_coe_iff.2 (by nlinarith [norm_nonneg y]))⟩
  let φ : ℕ → ℕ := fun k ↦
    Nat.rec (hstep 0 0).choose (fun j prev ↦ (hstep (j + 1) (prev + 1)).choose) k
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le ((le_max_right N₀ (φ j + 1)).trans (hstep (j + 1) (φ j + 1)).choose_spec.1)
  have hφ_N₀ (k : ℕ) : N₀ ≤ φ k := by
    cases k with
    | zero => exact (le_max_left N₀ 0).trans (hstep 0 0).choose_spec.1
    | succ j => exact (le_max_left N₀ (φ j + 1)).trans (hstep (j + 1) (φ j + 1)).choose_spec.1
  have hy_ex (k : ℕ) : ∃ y : H, F (φ k) y < ((-(k : ℝ) * (1 + ‖y‖) : ℝ) : EReal) := by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ j => exact (hstep (j + 1) (φ j + 1)).choose_spec.2
  choose y hy_lt using hy_ex
  set C₀ : ℝ := ‖x₀‖ + 2
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let d : ℕ → ℝ := fun k ↦ ‖y k - xSeq (φ k)‖
  let z : ℕ → H := fun k ↦
    if d k ≤ 1 then y k else (1 - (d k)⁻¹) • xSeq (φ k) + (d k)⁻¹ • y k
  have hz_dist (k : ℕ) : ‖z k - xSeq (φ k)‖ ≤ 1 := by
    by_cases hdk : d k ≤ 1
    · simp [z, hdk, d]
    · have hdk_pos : 0 < d k := zero_lt_one.trans (lt_of_not_ge hdk)
      simp only [z, hdk, ↓reduceIte]
      have hsub : (1 - (d k)⁻¹) • xSeq (φ k) + (d k)⁻¹ • y k - xSeq (φ k) =
          (d k)⁻¹ • (y k - xSeq (φ k)) := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hdk_pos).le]
      change (d k)⁻¹ * d k ≤ 1; rw [inv_mul_cancel₀ hdk_pos.ne']
  have hz_norm (k : ℕ) : ‖z k‖ ≤ C₀ := by
    have hx_le : ‖xSeq (φ k) - x₀‖ ≤ 1 := (hN₀ (φ k) (hφ_N₀ k)).1
    calc ‖z k‖ = ‖x₀ + (xSeq (φ k) - x₀) + (z k - xSeq (φ k))‖ := by abel_nf
      _ ≤ ‖x₀‖ + ‖xSeq (φ k) - x₀‖ + ‖z k - xSeq (φ k)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖x₀‖ + 1 + 1 := add_le_add (add_le_add le_rfl hx_le) (hz_dist k)
      _ = C₀ := by dsimp [C₀]; ring
  have hz_val (k : ℕ) : F (φ k) (z k) ≤ ((|r₀ + 1| - (k : ℝ) / C₀ : ℝ) : EReal) := by
    have hy_top : F (φ k) (y k) ≠ ⊤ := ne_top_of_lt (hy_lt k)
    have hy_re : (F (φ k) (y k)).toReal < -(k : ℝ) * (1 + ‖y k‖) := by
      have h := hy_lt k
      rwa [← EReal.coe_toReal hy_top ((hF (φ k)).ne_bot _), EReal.coe_lt_coe_iff] at h
    by_cases hdk : d k ≤ 1
    · simp only [z, hdk, ↓reduceIte]
      refine (hy_lt k).le.trans (EReal.coe_le_coe_iff.2 ?_)
      have hk_div : (k : ℝ) / C₀ ≤ (k : ℝ) :=
        div_le_self (Nat.cast_nonneg k) (by dsimp [C₀]; linarith [norm_nonneg x₀])
      have hk_mul : (k : ℝ) ≤ (k : ℝ) * (1 + ‖y k‖) :=
        le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith [norm_nonneg (y k)])
      linarith [abs_nonneg (r₀ + 1)]
    · simp only [z, hdk, ↓reduceIte]
      have hdk1 : 1 < d k := lt_of_not_ge hdk
      have hdk_pos : 0 < d k := zero_lt_one.trans hdk1
      set t : ℝ := (d k)⁻¹
      have ht_pos : 0 < t := inv_pos.2 hdk_pos
      have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ hdk1
      obtain ⟨hx_le, hx_F⟩ := hN₀ (φ k) (hφ_N₀ k)
      have hx_top : F (φ k) (xSeq (φ k)) ≠ ⊤ := ne_top_of_lt hx_F
      have hx_re : (F (φ k) (xSeq (φ k))).toReal ≤ r₀ + 1 := by
        have h := hx_F.le
        rwa [← EReal.coe_toReal hx_top ((hF (φ k)).ne_bot _), EReal.coe_le_coe_iff] at h
      refine (le_coe_of_convex_epigraph (hF (φ k)).convex_epigraph hx_top hy_top
        (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)).trans (EReal.coe_le_coe_iff.2 ?_)
      have hd_bound : d k ≤ C₀ * (1 + ‖y k‖) := by
        have htri : d k ≤ ‖y k‖ + ‖x₀‖ + ‖xSeq (φ k) - x₀‖ := by
          calc ‖y k - xSeq (φ k)‖ = ‖y k - x₀ - (xSeq (φ k) - x₀)‖ := by abel_nf
            _ ≤ ‖y k‖ + ‖x₀‖ + ‖xSeq (φ k) - x₀‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        dsimp [C₀]; nlinarith [norm_nonneg x₀, norm_nonneg (y k)]
      have ht_lower : C₀⁻¹ ≤ t * (1 + ‖y k‖) := by
        rw [inv_le_iff_one_le_mul₀' hC₀_pos]
        linarith [mul_le_mul_of_nonneg_left hd_bound ht_pos.le, inv_mul_cancel₀ hdk_pos.ne']
      have hterm1 : (1 - t) * (F (φ k) (xSeq (φ k))).toReal ≤ |r₀ + 1| := by
        nlinarith [hx_re.trans (le_abs_self _), abs_nonneg (r₀ + 1)]
      have hterm2 : t * (F (φ k) (y k)).toReal ≤ -((k : ℝ) / C₀) := by
        have h2 := mul_le_mul_of_nonneg_left ht_lower (Nat.cast_nonneg k)
        rw [div_eq_mul_inv]; nlinarith
      linarith
  have hz_bdd : IsBounded (range z) :=
    isBounded_iff_forall_norm_le.2 ⟨C₀, fun _ ⟨k, hk⟩ ↦ hk ▸ hz_norm k⟩
  obtain ⟨zbar, ψ, hψ_strict, hzbar_weak⟩ := tendsto_subseq_toWeakSpace_of_isCompact_closure
    (isCompact_closure_toWeakSpace_of_isBounded
      (surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := ℝ)) hz_bdd)
    (fun k ↦ mem_range_self k)
  have hf_liminf : f zbar ≤ liminf (fun j ↦ F (φ (ψ j)) (z (ψ j))) atTop :=
    (hM.comp (hφ_strict.comp hψ_strict).tendsto_atTop).le_liminf hzbar_weak
  obtain ⟨m, hm_lt⟩ : ∃ m : ℝ, (m : EReal) < f zbar := by
    rcases eq_or_ne (f zbar) ⊤ with htop | htop
    · exact ⟨0, htop ▸ EReal.coe_lt_top 0⟩
    · exact ⟨(f zbar).toReal - 1, (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq
        (EReal.coe_toReal htop (hf.ne_bot zbar))⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt ((|r₀ + 1| - m) * C₀)
  have hev_m : ∀ᶠ j in atTop, F (φ (ψ j)) (z (ψ j)) ≤ (m : EReal) := by
    filter_upwards [eventually_ge_atTop J] with j hj
    refine (hz_val (ψ j)).trans (EReal.coe_le_coe_iff.2 ?_)
    have hj_le : (J : ℝ) ≤ (ψ j : ℝ) := Nat.cast_le.2 (hj.trans (hψ_strict.id_le j))
    linarith [(lt_div_iff₀ hC₀_pos).2 (hJ.trans_le hj_le)]
  exact hm_lt.not_ge
    (hf_liminf.trans ((liminf_le_liminf hev_m).trans_eq (liminf_const (m : EReal))))

/-- **Automatic uniform radial minorant under Mosco convergence.** On a real Hilbert space `H`, if
`F n ∈ Γ₀(H)` for all `n`, `f ∈ Γ₀(H)`, and `F` Mosco-converges to `f`, then there exist real
constants `c₀, c₁` such that `-c₀ - c₁ * ‖y‖ ≤ F n y` for every `n : ℕ` and `y : H`. -/
theorem exists_uniform_radial_minorant_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    ∃ c₀ c₁ : ℝ, ∀ n y, ((-c₀ - c₁ * ‖y‖ : ℝ) : EReal) ≤ F n y := by
  obtain ⟨x₀, hx₀_top⟩ := hf.exists_ne_top
  set r₀ : ℝ := (f x₀).toReal
  have hfx₀ : f x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top (hf.ne_bot x₀)).symm
  obtain ⟨xSeq, hx_lim, hx_sup⟩ := hM.exists_tendsto_limsup_le x₀
  have hev_F : ∀ᶠ n in atTop, F n (xSeq n) < ((r₀ + 1 : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt
      ((hx_sup.trans_eq hfx₀).trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one r₀)))
  have hev_x : ∀ᶠ n in atTop, ‖xSeq n - x₀‖ ≤ 1 := by
    refine (hx_lim.eventually (Metric.ball_mem_nhds x₀ one_pos)).mono fun n hn ↦ ?_
    have hd : dist (xSeq n) x₀ < 1 := hn
    rw [dist_eq_norm] at hd; exact hd.le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev_x.and hev_F)
  obtain ⟨K, -, hK_tail⟩ := exists_tail_radial_minorant hM hF hf hN₀
  choose a₀ a₁ ha using fun n ↦ exists_radial_minorant_of_inGamma0 (hF n)
  let c₀ : ℝ := (∑ n ∈ Finset.range K, |a₀ n|) + (K : ℝ)
  let c₁ : ℝ := (∑ n ∈ Finset.range K, |a₁ n|) + (K : ℝ)
  refine ⟨c₀, c₁, fun n y ↦ ?_⟩
  rcases lt_or_ge n K with hnK | hnK
  · refine (EReal.coe_le_coe_iff.2 ?_).trans (ha n y)
    have h0 : a₀ n ≤ c₀ := (le_abs_self (a₀ n)).trans <|
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (a₀ i)) (Finset.mem_range.2 hnK)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg K))
    have h1 : a₁ n ≤ c₁ := (le_abs_self (a₁ n)).trans <|
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (a₁ i)) (Finset.mem_range.2 hnK)).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg K))
    nlinarith [norm_nonneg y]
  · refine (EReal.coe_le_coe_iff.2 ?_).trans (hK_tail n hnK y)
    have h0 : (K : ℝ) ≤ c₀ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg (a₀ i))
    have h1 : (K : ℝ) ≤ c₁ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ abs_nonneg (a₁ i))
    nlinarith [norm_nonneg y]

/-- **Minorant-free Moreau–Yosida envelope stability (`EReal` form).** On a real Hilbert space `H`,
if `F n, f ∈ Γ₀(H)` and `F` Mosco-converges to `f`, then `moreauYosida (F n) τ x →
moreauYosida f τ x` for every `τ > 0` and `x : H`. -/
theorem tendsto_moreauYosida_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) : Tendsto (fun n ↦ moreauYosida (F n) τ x) atTop (𝓝 (moreauYosida f τ x)) :=
  hM.tendsto_moreauYosida (fun n ↦ isProper_of_inGamma0 (hF n)) (isProper_of_inGamma0 hf)
    (fun n ↦ (hF n).convex_epigraph) hf.convex_epigraph
    (fun n ↦ (hF n).lowerSemicontinuous) hf.lowerSemicontinuous
    (exists_uniform_radial_minorant_of_tendstoMosco hM hF hf) hτ x

/-- **Minorant-free real Moreau–Yosida envelope stability.** On a real Hilbert space `H`, if
`F n, f ∈ Γ₀(H)` and `F` Mosco-converges to `f`, then `(moreauYosida (F n) τ x).toReal →
(moreauYosida f τ x).toReal` in `ℝ` for every `τ > 0` and `x : H`. -/
theorem tendsto_toReal_moreauYosida_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) :
    Tendsto (fun n ↦ (moreauYosida (F n) τ x).toReal) atTop (𝓝 ((moreauYosida f τ x).toReal)) := by
  simp_rw [← moreauEnvelope_def]
  exact hM.tendsto_moreauEnvelope (fun n ↦ isProper_of_inGamma0 (hF n)) (isProper_of_inGamma0 hf)
    (fun n ↦ (hF n).convex_epigraph) hf.convex_epigraph
    (fun n ↦ (hF n).lowerSemicontinuous) hf.lowerSemicontinuous
    (exists_uniform_radial_minorant_of_tendstoMosco hM hF hf) hτ x

/-- **Minorant-free strong norm proximal stability.** On a real Hilbert space `H`, if
`F n, f ∈ Γ₀(H)` and `F` Mosco-converges to `f`, then `proximalOp (F n) τ x → proximalOp f τ x`
strongly in norm for every `τ > 0` and `x : H`. -/
theorem tendsto_proximalOp_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) : Tendsto (fun n ↦ proximalOp (F n) τ x) atTop (𝓝 (proximalOp f τ x)) := by
  have h := hM.tendsto_proximalMap (fun n ↦ isProper_of_inGamma0 (hF n)) (isProper_of_inGamma0 hf)
    (fun n ↦ (hF n).convex_epigraph) hf.convex_epigraph
    (fun n ↦ (hF n).lowerSemicontinuous) hf.lowerSemicontinuous
    (exists_uniform_radial_minorant_of_tendstoMosco hM hF hf) hτ x
  rw [proximalMap_eq_proximalOp_of_inGamma0 hf hτ x] at h
  exact h.congr fun n ↦ proximalMap_eq_proximalOp_of_inGamma0 (hF n) hτ x

/-- **Strong norm proximal stability along norm-convergent base points.** On a real Hilbert space
`H`, if `F n, f ∈ Γ₀(H)`, `F` Mosco-converges to `f`, and `xSeq n → x` in norm, then
`proximalOp (F n) τ (xSeq n) → proximalOp f τ x` strongly in norm for every `τ > 0`. -/
theorem tendsto_proximalOp_of_tendstoMosco_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ proximalOp (F n) τ (xSeq n)) atTop (𝓝 (proximalOp f τ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hx0 : Tendsto (fun n ↦ ‖xSeq n - x‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hx
  have hp0 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_proximalOp_of_tendstoMosco hM hF hf hτ x)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hx0.add hp0)
  have hlip := (VariationalAnalysis.lipschitzWith_one_proximalOp
    (hF n).isProperPotential (hF n).convex_epigraph (hF n).lowerSemicontinuous hτ).norm_sub_le
      (xSeq n) x
  rw [NNReal.coe_one, one_mul] at hlip
  exact (norm_sub_le_norm_sub_add_norm_sub _ (proximalOp (F n) τ x) _).trans
    (add_le_add hlip le_rfl)

/-- **Real Moreau–Yosida envelope stability along norm-convergent base points.** On a real Hilbert
space `H`, if `F n, f ∈ Γ₀(H)`, `F` Mosco-converges to `f`, and `xSeq n → x` in norm, then
`(moreauYosida (F n) τ (xSeq n)).toReal → (moreauYosida f τ x).toReal` in `ℝ` for every `τ > 0`. -/
theorem tendsto_toReal_moreauYosida_of_tendstoMosco_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ (moreauYosida (F n) τ (xSeq n)).toReal) atTop
      (𝓝 ((moreauYosida f τ x).toReal)) := by
  have base := tendsto_toReal_moreauYosida_of_tendstoMosco hM hF hf hτ x
  let g : ℕ → H := fun n ↦ (τ : ℝ)⁻¹ • (x - proximalMap (F n) τ x)
  have hg_lim : Tendsto g atTop (𝓝 ((τ : ℝ)⁻¹ • (x - proximalMap f τ x))) := by
    have hp := hM.tendsto_proximalMap (fun n ↦ isProper_of_inGamma0 (hF n))
      (isProper_of_inGamma0 hf) (fun n ↦ (hF n).convex_epigraph) hf.convex_epigraph
      (fun n ↦ (hF n).lowerSemicontinuous) hf.lowerSemicontinuous
      (exists_uniform_radial_minorant_of_tendstoMosco hM hF hf) hτ x
    exact (tendsto_const_nhds.sub hp).const_smul (τ : ℝ)⁻¹
  have hinner0 : Tendsto (fun n ↦ |⟪g n, xSeq n - x⟫_ℝ|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ⟪g n, xSeq n - x⟫_ℝ) atTop (𝓝 0) := by
      simpa only [sub_self, inner_zero_right] using
        Filter.Tendsto.inner (𝕜 := ℝ) hg_lim (hx.sub (tendsto_const_nhds (x := x)))
    simpa only [abs_zero] using h0.abs
  have hquad0 : Tendsto (fun n ↦ ‖xSeq n - x‖ ^ 2 / (2 * (τ : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hx).pow 2).div_const (2 * (τ : ℝ))
  have hdiff0 : Tendsto
      (fun n ↦ (moreauYosida (F n) τ (xSeq n)).toReal - (moreauYosida (F n) τ x).toReal)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hinner0.add hquad0)
    have hsand := moreauEnvelope_sub_sandwich (isProper_of_inGamma0 (hF n))
      (hF n).convex_epigraph (hF n).lowerSemicontinuous hτ x (xSeq n - x)
    rw [add_sub_cancel] at hsand; simp only [moreauEnvelope_def] at hsand
    set d : ℝ := (moreauYosida (F n) τ (xSeq n)).toReal - (moreauYosida (F n) τ x).toReal
    have hd_abs : |d - ⟪g n, xSeq n - x⟫_ℝ| ≤ ‖xSeq n - x‖ ^ 2 / (2 * (τ : ℝ)) :=
      abs_le.2 ⟨by linarith [hsand.1, hsand.2.1], hsand.2.2⟩
    rw [sub_zero, Real.norm_eq_abs]
    calc |d| = |(d - ⟪g n, xSeq n - x⟫_ℝ) + ⟪g n, xSeq n - x⟫_ℝ| := by ring_nf
      _ ≤ |d - ⟪g n, xSeq n - x⟫_ℝ| + |⟪g n, xSeq n - x⟫_ℝ| := abs_add_le _ _
      _ ≤ |⟪g n, xSeq n - x⟫_ℝ| + ‖xSeq n - x‖ ^ 2 / (2 * (τ : ℝ)) := by linarith
  have hsum := base.add hdiff0
  rw [add_zero] at hsum; exact hsum.congr fun n ↦ add_sub_cancel _ _

/-- **Extended-real Moreau–Yosida envelope stability along norm-convergent base points.** On a real
Hilbert space `H`, if `F n, f ∈ Γ₀(H)`, `F` Mosco-converges to `f`, and `xSeq n → x` in norm, then
`moreauYosida (F n) τ (xSeq n) → moreauYosida f τ x` for every `τ > 0`. -/
theorem tendsto_moreauYosida_of_tendstoMosco_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ moreauYosida (F n) τ (xSeq n)) atTop (𝓝 (moreauYosida f τ x)) := by
  have henv := EReal.tendsto_coe.2
    (tendsto_toReal_moreauYosida_of_tendstoMosco_of_tendsto hM hF hf hτ hx)
  rw [← moreauEnvelope_def, coe_moreauEnvelope_eq_moreauYosida (isProper_of_inGamma0 hf)
    hf.convex_epigraph hf.lowerSemicontinuous hτ x] at henv
  exact henv.congr fun n ↦ by
    rw [← moreauEnvelope_def, coe_moreauEnvelope_eq_moreauYosida (isProper_of_inGamma0 (hF n))
      (hF n).convex_epigraph (hF n).lowerSemicontinuous hτ (xSeq n)]
end HilbertAutoMinorant

end VariationalAnalysis

namespace TauCeti.TendstoGamma

open VariationalAnalysis

section FiniteDimensionalProximal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **Finite-dimensional minorant-free Moreau–Yosida stability (`EReal` form).** -/
theorem tendsto_moreauYosida_of_inGamma0 {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) : Tendsto (fun n ↦ moreauYosida (F n) τ x) atTop (𝓝 (moreauYosida f τ x)) :=
  tendsto_moreauYosida_of_tendstoMosco (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ x

/-- **Finite-dimensional minorant-free real Moreau–Yosida stability.** -/
theorem tendsto_toReal_moreauYosida {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) :
    Tendsto (fun n ↦ (moreauYosida (F n) τ x).toReal) atTop (𝓝 ((moreauYosida f τ x).toReal)) :=
  tendsto_toReal_moreauYosida_of_tendstoMosco (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ x

/-- **Finite-dimensional minorant-free proximal operator stability.** -/
theorem tendsto_proximalOp {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    (x : H) : Tendsto (fun n ↦ proximalOp (F n) τ x) atTop (𝓝 (proximalOp f τ x)) :=
  tendsto_proximalOp_of_tendstoMosco (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ x

/-- **Finite-dimensional proximal operator stability along convergent base points.** -/
theorem tendsto_proximalOp_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ proximalOp (F n) τ (xSeq n)) atTop (𝓝 (proximalOp f τ x)) :=
  tendsto_proximalOp_of_tendstoMosco_of_tendsto (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ hx

/-- **Finite-dimensional real Moreau–Yosida stability along convergent base points.** -/
theorem tendsto_toReal_moreauYosida_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ (moreauYosida (F n) τ (xSeq n)).toReal) atTop
      (𝓝 ((moreauYosida f τ x).toReal)) :=
  tendsto_toReal_moreauYosida_of_tendstoMosco_of_tendsto
    (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ hx

/-- **Finite-dimensional extended-real Moreau–Yosida stability along convergent base points.** -/
theorem tendsto_moreauYosida_of_tendsto {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) {τ : ℝ≥0} (hτ : 0 < τ)
    {xSeq : ℕ → H} {x : H} (hx : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun n ↦ moreauYosida (F n) τ (xSeq n)) atTop (𝓝 (moreauYosida f τ x)) :=
  tendsto_moreauYosida_of_tendstoMosco_of_tendsto (tendstoMosco_iff_tendstoGamma.2 hG) hF hf hτ hx
end FiniteDimensionalProximal

end TauCeti.TendstoGamma

namespace VariationalAnalysis

/-! ### Part 3: Wijsman's Conjugate Duality Theorem -/

section HilbertWijsman
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma proximalOp_fenchelConjugate_eq {g : H → EReal} (hg : InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (v₀ : H) :
    proximalOp (TauCeti.fenchelConjugate (innerₗ H) g) τ v₀ =
      v₀ - (τ : ℝ) • proximalOp g τ⁻¹ ((τ : ℝ)⁻¹ • v₀) := by
  have hgStar := hg.fenchelConjugate
  have hdec := VariationalAnalysis.moreau_decomposition_proximalOp
    hgStar.isProperPotential hgStar.convex_epigraph hgStar.lowerSemicontinuous hτ v₀
  rw [hg.biconjugate_eq] at hdec; exact eq_sub_of_add_eq hdec.symm

private lemma toReal_moreauYosida_fenchelConjugate_eq {g : H → EReal} (hg : InGamma0 g) {τ : ℝ≥0}
    (hτ : 0 < τ) (v₀ : H) :
    (moreauYosida (TauCeti.fenchelConjugate (innerₗ H) g) τ v₀).toReal =
      ‖v₀‖ ^ 2 / (2 * (τ : ℝ)) - (moreauYosida g τ⁻¹ ((τ : ℝ)⁻¹ • v₀)).toReal := by
  have hgStar := hg.fenchelConjugate
  have hdec := VariationalAnalysis.toReal_moreauYosida_add_fenchelConjugate
    hgStar.isProperPotential hgStar.convex_epigraph hgStar.lowerSemicontinuous hτ v₀
  rw [hg.biconjugate_eq] at hdec; linarith

private lemma tendsto_proximalOp_inv_nat {g : H → EReal} (hg : InGamma0 g) {v₀ : H}
    (hv₀ : g v₀ ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ proximalOp g (((k : ℝ≥0) + 1)⁻¹) v₀) atTop (𝓝 v₀) := by
  obtain ⟨a₀, a₁, hminor⟩ := exists_radial_minorant_of_inGamma0 hg
  set r₀ : ℝ := (g v₀).toReal
  set A₁ : ℝ := max a₁ 0
  have hA₁ : 0 ≤ A₁ := le_max_right a₁ 0
  let lam : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) + 1)⁻¹
  let p : ℕ → H := fun k ↦ proximalOp g (lam k) v₀
  set C : ℝ := max 0 (4 * (r₀ + a₀ + A₁ * ‖v₀‖ + A₁ ^ 2))
  have hsq_bound (k : ℕ) : ‖p k - v₀‖ ^ 2 ≤ C * (lam k : ℝ) := by
    have hlam_pos : 0 < lam k := inv_pos.2 (by positivity)
    have hlam_real : (0 : ℝ) < (lam k : ℝ) := NNReal.coe_pos.2 hlam_pos
    have hlam_le1 : (lam k : ℝ) ≤ 1 := by
      change (((k : ℝ) + 1)⁻¹) ≤ 1
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have heq := VariationalAnalysis.toReal_moreauYosida_eq
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hlam_pos v₀
    have hle_self := EReal.toReal_le_toReal (moreauYosida_le_self g (lam k) v₀)
      (VariationalAnalysis.moreauYosida_ne_bot hg.isProperPotential hg.convex_epigraph
        hg.lowerSemicontinuous hlam_pos v₀) hv₀
    have hp_top := VariationalAnalysis.apply_proximalOp_ne_top
      hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous hlam_pos v₀
    have hmin_pk : -a₀ - a₁ * ‖p k‖ ≤ (g (p k)).toReal := by
      have hm := hminor (p k)
      rwa [← EReal.coe_toReal hp_top (hg.ne_bot (p k)), EReal.coe_le_coe_iff] at hm
    have hA₁_mul : a₁ * ‖p k‖ ≤ A₁ * (‖v₀‖ + ‖v₀ - p k‖) :=
      (mul_le_mul_of_nonneg_right (le_max_left a₁ 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (by calc ‖p k‖ = ‖v₀ - (v₀ - p k)‖ := by abel_nf
                _ ≤ ‖v₀‖ + ‖v₀ - p k‖ := norm_sub_le _ _) hA₁)
    have hyoung : A₁ * ‖v₀ - p k‖ ≤ ‖v₀ - p k‖ ^ 2 / (4 * (lam k : ℝ)) + A₁ ^ 2 := by
      have hy1 : A₁ * ‖v₀ - p k‖ ≤
          ‖v₀ - p k‖ ^ 2 / (4 * (lam k : ℝ)) + (lam k : ℝ) * A₁ ^ 2 := by
        rw [div_add' _ _ _ (by positivity : (4 * (lam k : ℝ)) ≠ 0),
          le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (lam k : ℝ))]
        nlinarith [sq_nonneg (‖v₀ - p k‖ - 2 * (lam k : ℝ) * A₁)]
      nlinarith [sq_nonneg A₁]
    have hquarter : ‖v₀ - p k‖ ^ 2 / (4 * (lam k : ℝ)) ≤ r₀ + a₀ + A₁ * ‖v₀‖ + A₁ ^ 2 := by
      have hhalf : ‖v₀ - p k‖ ^ 2 / (2 * (lam k : ℝ)) - ‖v₀ - p k‖ ^ 2 / (4 * (lam k : ℝ)) =
          ‖v₀ - p k‖ ^ 2 / (4 * (lam k : ℝ)) := by ring
      dsimp only [p, r₀] at *; linarith
    have hmul4 : ‖v₀ - p k‖ ^ 2 ≤ 4 * (r₀ + a₀ + A₁ * ‖v₀‖ + A₁ ^ 2) * (lam k : ℝ) := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (lam k : ℝ))).1 hquarter; linarith
    rw [norm_sub_rev]
    exact hmul4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlam_real.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq0 : Tendsto (fun k : ℕ ↦ ‖p k - v₀‖ ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ (lam k : ℝ)) atTop (𝓝 0) := by
      simpa only [lam, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one,
        one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact squeeze_zero (fun _ ↦ sq_nonneg _) hsq_bound (by simpa [mul_zero] using hinv.const_mul C)
  simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq0

/-- **Forward Wijsman conjugate stability.** On a real Hilbert space `H`, if `F n ∈ Γ₀(H)` for all
`n`, `f ∈ Γ₀(H)`, and `F` Mosco-converges to `f`, then the Legendre–Fenchel conjugates
`fenchelConjugate (innerₗ H) (F n)` Mosco-converge to `fenchelConjugate (innerₗ H) f`. -/
theorem tendstoMosco_fenchelConjugate {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoMosco (fun n ↦ TauCeti.fenchelConjugate (innerₗ H) (F n))
      (TauCeti.fenchelConjugate (innerₗ H) f) := by
  let FnStar : ℕ → H → EReal := fun n ↦ TauCeti.fenchelConjugate (innerₗ H) (F n)
  let fStar : H → EReal := TauCeti.fenchelConjugate (innerₗ H) f
  rw [tendstoMosco_iff]
  refine ⟨fun v₀ v hv ↦ ?_, fun v₀ ↦ ?_⟩
  · rw [show TauCeti.fenchelConjugate (innerₗ H) f v₀ =
        ⨆ x : H, ((innerₗ H x v₀ : ℝ) : EReal) - f x from TauCeti.fenchelConjugate_apply _ _ _]
    refine iSup_le fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · rw [hx_top, EReal.sub_top]; exact bot_le
    · set rx : ℝ := (f x).toReal
      have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx_top (hf.ne_bot x)).symm
      obtain ⟨xSeq, hx_lim, hx_sup⟩ := hM.exists_tendsto_limsup_le x
      have hF_lim : Tendsto (fun n ↦ F n (xSeq n)) atTop (𝓝 (rx : EReal)) :=
        hfx ▸ tendsto_of_le_liminf_of_limsup_le (hM.tendstoGamma.le_liminf hx_lim) hx_sup
      have hF_re : Tendsto (fun n ↦ (F n (xSeq n)).toReal) atTop (𝓝 rx) := by
        refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
        have hIoo : Ioo ((rx - ε : ℝ) : EReal) ((rx + ε : ℝ) : EReal) ∈ 𝓝 (rx : EReal) :=
          Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith))
            (EReal.coe_lt_coe_iff.2 (by linarith))
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hF_lim.eventually hIoo)
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨hl, hu⟩ := hN n hn
        rw [← EReal.coe_toReal (ne_top_of_lt hu) ((hF n).ne_bot _), EReal.coe_lt_coe_iff] at hl hu
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      obtain ⟨M, hM_norm⟩ := isBounded_iff_forall_norm_le.1 hv.isBounded_range_of_toWeakSpace
      set B : ℝ := max M 0
      have hv_eval : Tendsto (fun n ↦ ⟪x, v n⟫_ℝ) atTop (𝓝 ⟪x, v₀⟫_ℝ) := by
        simpa only [innerSL_apply_apply] using
          tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hv (innerSL ℝ x)
      have hdiff0 : Tendsto (fun n ↦ ⟪xSeq n - x, v n⟫_ℝ) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx_lim).mul_const B)
        rw [sub_zero, Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((hM_norm (v n) (mem_range_self n)).trans (le_max_left M 0)) (norm_nonneg _))
      have hinner_lim : Tendsto (fun n ↦ ⟪xSeq n, v n⟫_ℝ) atTop (𝓝 ⟪x, v₀⟫_ℝ) := by
        have hsum := hdiff0.add hv_eval
        rw [zero_add] at hsum; exact hsum.congr fun n ↦ by rw [inner_sub_left]; ring
      have hev_fin : ∀ᶠ n in atTop, F n (xSeq n) < ((rx + 1 : ℝ) : EReal) :=
        hF_lim.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (lt_add_one rx)))
      have hpair_lim : Tendsto (fun n ↦ ((innerₗ H (xSeq n) (v n) : ℝ) : EReal) - F n (xSeq n))
          atTop (𝓝 (((innerₗ H x v₀ : ℝ) : EReal) - f x)) := by
        have hcoe_lim : Tendsto
            (fun n ↦ ((⟪xSeq n, v n⟫_ℝ - (F n (xSeq n)).toReal : ℝ) : EReal))
            atTop (𝓝 ((⟪x, v₀⟫_ℝ - rx : ℝ) : EReal)) := EReal.tendsto_coe.2 (hinner_lim.sub hF_re)
        rw [innerₗ_apply_apply, hfx, ← EReal.coe_sub]
        refine hcoe_lim.congr' (hev_fin.mono fun n hn ↦ ?_)
        dsimp only; rw [innerₗ_apply_apply, ← EReal.coe_toReal (ne_top_of_lt hn) ((hF n).ne_bot _),
          EReal.toReal_coe, ← EReal.coe_sub]
      exact hpair_lim.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun n ↦
        sub_le_fenchelConjugate (innerₗ H) (F n) (xSeq n) (v n)))
  · rcases eq_or_ne (fStar v₀) ⊤ with hv₀_top | hv₀_top
    · refine ⟨fun _ ↦ v₀, tendsto_const_nhds, ?_⟩
      change limsup (fun n ↦ FnStar n v₀) atTop ≤ fStar v₀; rw [hv₀_top]; exact le_top
    · obtain ⟨u, hu_lim, hu_sup⟩ := exists_tendsto_limsup_le_gammaLimsup FnStar v₀
      refine ⟨u, hu_lim, hu_sup.trans ?_⟩
      rw [gammaLimsup_def]; refine iSup₂_le fun s hs ↦ ?_
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
      let lam : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) + 1)⁻¹
      have hlam (k : ℕ) : 0 < lam k := inv_pos.2 (by positivity)
      have hp_lim : Tendsto (fun k ↦ proximalOp fStar (lam k) v₀) atTop (𝓝 v₀) :=
        tendsto_proximalOp_inv_nat hf.fenchelConjugate hv₀_top
      obtain ⟨k, hk_ball⟩ := (hp_lim.eventually (Metric.ball_mem_nhds v₀ (half_pos hε))).exists
      let wk : ℕ → H := fun n ↦ proximalOp (FnStar n) (lam k) v₀
      have hwk_lim : Tendsto wk atTop (𝓝 (proximalOp fStar (lam k) v₀)) := by
        have hpr := tendsto_proximalOp_of_tendstoMosco hM hF hf (inv_pos.2 (hlam k))
          ((lam k : ℝ)⁻¹ • v₀)
        have hsub := (tendsto_const_nhds (x := v₀)).sub (hpr.const_smul (lam k : ℝ))
        rw [← proximalOp_fenchelConjugate_eq hf (hlam k) v₀] at hsub
        exact hsub.congr fun n ↦ (proximalOp_fenchelConjugate_eq (hF n) (hlam k) v₀).symm
      have henv_lim : Tendsto (fun n ↦ moreauYosida (FnStar n) (lam k) v₀) atTop
          (𝓝 (moreauYosida fStar (lam k) v₀)) := by
        have hre := tendsto_toReal_moreauYosida_of_tendstoMosco hM hF hf (inv_pos.2 (hlam k))
          ((lam k : ℝ)⁻¹ • v₀)
        have hsub := (tendsto_const_nhds (x := ‖v₀‖ ^ 2 / (2 * (lam k : ℝ)))).sub hre
        rw [← toReal_moreauYosida_fenchelConjugate_eq hf (hlam k) v₀] at hsub
        have hcoe := EReal.tendsto_coe.2
          (hsub.congr fun n ↦ (toReal_moreauYosida_fenchelConjugate_eq (hF n) (hlam k) v₀).symm)
        have hfStar := hf.fenchelConjugate
        rw [EReal.coe_toReal
          (VariationalAnalysis.moreauYosida_ne_top hfStar.isProperPotential (hlam k) v₀)
          (VariationalAnalysis.moreauYosida_ne_bot hfStar.isProperPotential hfStar.convex_epigraph
            hfStar.lowerSemicontinuous (hlam k) v₀)] at hcoe
        exact hcoe.congr fun n ↦ by
          have hFnS := (hF n).fenchelConjugate
          exact EReal.coe_toReal
            (VariationalAnalysis.moreauYosida_ne_top hFnS.isProperPotential (hlam k) v₀)
            (VariationalAnalysis.moreauYosida_ne_bot hFnS.isProperPotential hFnS.convex_epigraph
              hFnS.lowerSemicontinuous (hlam k) v₀)
      have hev_s : ∀ᶠ n in atTop, wk n ∈ s := by
        refine (hwk_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))).mono fun n hn ↦ hball ?_
        have hk_d : dist (proximalOp fStar (lam k) v₀) v₀ < ε / 2 := hk_ball
        have hn_d : dist (wk n) (proximalOp fStar (lam k) v₀) < ε / 2 := hn
        rw [Metric.mem_ball]
        exact (dist_triangle (wk n) _ v₀).trans_lt ((add_lt_add hn_d hk_d).trans_eq (add_halves ε))
      have hev_le : ∀ᶠ n in atTop, (⨅ y ∈ s, FnStar n y) ≤ moreauYosida (FnStar n) (lam k) v₀ := by
        refine hev_s.mono fun n hn ↦ (iInf₂_le (wk n) hn).trans ?_
        have hFnS := (hF n).fenchelConjugate
        rw [VariationalAnalysis.moreauYosida_eq_apply_proximalOp_add hFnS.isProperPotential
          hFnS.convex_epigraph hFnS.lowerSemicontinuous (hlam k) v₀]
        exact le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))
      exact ((limsup_le_limsup hev_le).trans_eq henv_lim.limsup_eq).trans
        (moreauYosida_le_self fStar (lam k) v₀)

/-- **Wijsman's conjugate duality theorem.** On a real Hilbert space `H`, for `F n ∈ Γ₀(H)` and
`f ∈ Γ₀(H)`, `F` Mosco-converges to `f` if and only if the Legendre–Fenchel conjugates
`fenchelConjugate (innerₗ H) (F n)` Mosco-converge to `fenchelConjugate (innerₗ H) f`. -/
theorem tendstoMosco_fenchelConjugate_iff {F : ℕ → H → EReal} {f : H → EReal}
    (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoMosco F f ↔ TendstoMosco (fun n ↦ TauCeti.fenchelConjugate (innerₗ H) (F n))
      (TauCeti.fenchelConjugate (innerₗ H) f) :=
  ⟨fun hM ↦ tendstoMosco_fenchelConjugate hM hF hf, fun hM ↦ by
    have hbi := tendstoMosco_fenchelConjugate hM (fun n ↦ (hF n).fenchelConjugate)
      hf.fenchelConjugate
    simpa only [(hF _).biconjugate_eq, hf.biconjugate_eq] using hbi⟩
end HilbertWijsman

end VariationalAnalysis

namespace TauCeti.TendstoGamma

open VariationalAnalysis

/-- **Forward finite-dimensional Wijsman theorem.** -/
theorem fenchelConjugate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGamma (fun n ↦ TauCeti.fenchelConjugate (innerₗ H) (F n))
      (TauCeti.fenchelConjugate (innerₗ H) f) :=
  tendstoMosco_iff_tendstoGamma.1
    (tendstoMosco_fenchelConjugate (tendstoMosco_iff_tendstoGamma.2 hG) hF hf)

end TauCeti.TendstoGamma

namespace VariationalAnalysis

section FiniteDimensionalWijsman
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **Finite-dimensional Wijsman conjugate duality theorem.** When `H` is finite-dimensional and
`F n, f ∈ Γ₀(H)`, `F` Γ-converges to `f` iff `F n^*` Γ-converges to `f^*`. -/
theorem tendstoGamma_fenchelConjugate_iff {F : ℕ → H → EReal} {f : H → EReal}
    (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGamma F f ↔ TendstoGamma (fun n ↦ TauCeti.fenchelConjugate (innerₗ H) (F n))
      (TauCeti.fenchelConjugate (innerₗ H) f) := by
  rw [← tendstoMosco_iff_tendstoGamma, ← tendstoMosco_iff_tendstoGamma,
    tendstoMosco_fenchelConjugate_iff hF hf]
end FiniteDimensionalWijsman

/-! ### Part 4: Convex Subdifferential Bridges and Attouch's Graphical Convergence Theorem -/

section InnerProductBridges
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- On any real inner product space `H`, if `g : H → EReal` has convex real epigraph, then
`innerLimitingSubdiff g x` coincides with `TauCeti.subdifferential (innerₗ H) g x`. -/
theorem innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph {g : H → EReal}
    (hg : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) (x : H) :
    innerLimitingSubdiff g x = TauCeti.subdifferential (innerₗ H) g x := by
  ext v
  rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_eq_subdifferential_of_convex_epigraph hg,
    TauCeti.mem_subdifferential_iff, TauCeti.mem_subdifferential_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun z ↦ ?_))
  rw [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply, innerₗ_apply_apply,
    real_inner_comm]

/-- For any `g ∈ Γ₀(H)` on a real inner product space `H`, `innerLimitingSubdiff g x` equals
`TauCeti.subdifferential (innerₗ H) g x`. -/
theorem InGamma0.innerLimitingSubdiff_eq_subdifferential {g : H → EReal} (hg : InGamma0 g) (x : H) :
    innerLimitingSubdiff g x = TauCeti.subdifferential (innerₗ H) g x :=
  innerLimitingSubdiff_eq_subdifferential_of_convex_epigraph hg.convex_epigraph x

/-- For any closed subset `S` of a real inner product space `H`, the primal limiting
subdifferential of `charIndicator S` equals `innerLimitingNormalCone S`. -/
theorem innerLimitingSubdiff_charIndicator_eq_innerLimitingNormalCone {S : Set H}
    (hS : IsClosed S) (x : H) :
    innerLimitingSubdiff (charIndicator S) x = innerLimitingNormalCone S x := by
  ext v
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingNormalCone_iff,
    mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed hS]

/-- For any closed convex subset `S` of a real inner product space `H`, `innerLimitingNormalCone S`
coincides with `convexNormalCone S`. -/
theorem innerLimitingNormalCone_eq_convexNormalCone {S : Set H}
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (x : H) :
    innerLimitingNormalCone S x = convexNormalCone S x := by
  by_cases hx : x ∈ S
  · ext v
    rw [mem_innerLimitingNormalCone_iff,
      limitingNormalCone_eq_frechetNormalCone_of_convex hS_conv hx,
      mem_frechetNormalCone_iff_of_convex hS_conv hx, mem_convexNormalCone_iff]
    simp [hx]
  · rw [convexNormalCone_of_notMem hx]
    exact eq_empty_of_forall_notMem fun v hv ↦
      hx (mem_of_isClosed_of_nonempty_limitingNormalCone hS_cl ⟨innerSL ℝ v, hv⟩)

/-- For any convex subset `S` of a real inner product space `H`, the primal limiting
subdifferential of `charIndicator S` coincides with `convexNormalCone S`. -/
theorem innerLimitingSubdiff_charIndicator_eq_convexNormalCone {S : Set H}
    (hS_conv : Convex ℝ S) (x : H) :
    innerLimitingSubdiff (charIndicator S) x = convexNormalCone S x := by
  by_cases hx : x ∈ S
  · ext v
    rw [mem_innerLimitingSubdiff_iff,
      mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hx,
      limitingNormalCone_eq_frechetNormalCone_of_convex hS_conv hx,
      mem_frechetNormalCone_iff_of_convex hS_conv hx, mem_convexNormalCone_iff, and_iff_right hx]
    rfl
  · rw [convexNormalCone_of_notMem hx]
    ext v; simp [limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hx)]

/-- On any real inner product space `H` and for any subset `S : Set H`, the convex subdifferential
`TauCeti.subdifferential (innerₗ H) (charIndicator S)` coincides with `convexNormalCone S`. -/
theorem subdifferential_charIndicator_eq_convexNormalCone (S : Set H) (x : H) :
    TauCeti.subdifferential (innerₗ H) (charIndicator S) x = convexNormalCone S x := by
  by_cases hx : x ∈ S
  · ext v
    rw [TauCeti.mem_subdifferential_iff, mem_convexNormalCone_iff]
    simp only [charIndicator_of_mem hx, hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
      EReal.zero_ne_top, zero_add, innerₗ_apply_apply, true_and]
    refine ⟨fun h y hy ↦ ?_, fun h y ↦ ?_⟩
    · have hy0 := h y
      rwa [charIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm] at hy0
    · by_cases hy : y ∈ S
      · rw [charIndicator_of_mem hy, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm]
        exact h y hy
      · rw [charIndicator_of_notMem hy]; exact le_top
  · rw [TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) (charIndicator_of_notMem hx),
      convexNormalCone_of_notMem hx]
end InnerProductBridges

section HilbertAttouch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma mem_subdifferential_iff_eq_proximalOp_one {g : H → EReal} (hg : InGamma0 g)
    {z v : H} : v ∈ subdifferential (innerₗ H) g z ↔ z = proximalOp g 1 (z + v) := by
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous zero_lt_one]
  simp

/-- **Attouch's subdifferential graphical convergence theorem (`TauCeti.subdifferential` form).**
On a real Hilbert space `H`, if `F n ∈ Γ₀(H)` for all `n`, `f ∈ Γ₀(H)`, and `F` Mosco-converges to
`f`, then `subdifferential (innerₗ H) (F n)` converges graphically to
`subdifferential (innerₗ H) f`. -/
theorem tendstoGraphical_subdifferential_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGraphical (fun n ↦ subdifferential (innerₗ H) (F n)) (subdifferential (innerₗ H) f) := by
  rw [VariationalAnalysis.tendstoGraphical_iff,
    TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto]
  refine ⟨fun ⟨z, v⟩ φ q hφ hq hq_mem ↦ ?_, fun ⟨z, v⟩ hzv ↦ ?_⟩
  · have hq1 : Tendsto (fun k ↦ (q k).1) atTop (𝓝 z) := (continuous_fst.tendsto (z, v)).comp hq
    have hq2 : Tendsto (fun k ↦ (q k).2) atTop (𝓝 v) := (continuous_snd.tendsto (z, v)).comp hq
    have hprox_lim := tendsto_proximalOp_of_tendstoMosco_of_tendsto (hM.comp hφ.tendsto_atTop)
      (fun k ↦ hF (φ k)) hf zero_lt_one (hq1.add hq2)
    have hq1_eq : (fun k ↦ (q k).1) = fun k ↦ proximalOp (F (φ k)) 1 ((q k).1 + (q k).2) :=
      funext fun k ↦ (mem_subdifferential_iff_eq_proximalOp_one (hF (φ k))).1 (hq_mem k)
    rw [VariationalAnalysis.mem_setValuedGraph_iff, mem_subdifferential_iff_eq_proximalOp_one hf]
    exact tendsto_nhds_unique hq1 (hq1_eq ▸ hprox_lim)
  · rw [VariationalAnalysis.mem_setValuedGraph_iff,
      mem_subdifferential_iff_eq_proximalOp_one hf] at hzv
    let zSeq : ℕ → H := fun n ↦ proximalOp (F n) 1 (z + v)
    let vSeq : ℕ → H := fun n ↦ (z + v) - zSeq n
    have hz_lim : Tendsto zSeq atTop (𝓝 z) := by
      have hp := tendsto_proximalOp_of_tendstoMosco hM hF hf zero_lt_one (z + v)
      dsimp only at hzv; rwa [← hzv] at hp
    have hv_lim : Tendsto vSeq atTop (𝓝 v) := by
      simpa only [vSeq, add_sub_cancel_left] using (tendsto_const_nhds (x := z + v)).sub hz_lim
    refine ⟨fun n ↦ (zSeq n, vSeq n), hz_lim.prodMk_nhds hv_lim, Eventually.of_forall fun n ↦ ?_⟩
    rw [VariationalAnalysis.mem_setValuedGraph_iff,
      mem_subdifferential_iff_eq_proximalOp_one (hF n)]
    dsimp only [zSeq, vSeq]; rw [add_sub_cancel]

/-- **Attouch's subdifferential graphical convergence theorem (`innerLimitingSubdiff` form).**
On a real Hilbert space `H`, if `F n ∈ Γ₀(H)` for all `n`, `f ∈ Γ₀(H)`, and `F` Mosco-converges to
`f`, then `innerLimitingSubdiff (F n)` converges graphically to `innerLimitingSubdiff f`. -/
theorem tendstoGraphical_innerLimitingSubdiff_of_tendstoMosco {F : ℕ → H → EReal} {f : H → EReal}
    (hM : TendstoMosco F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGraphical (fun n ↦ innerLimitingSubdiff (F n)) (innerLimitingSubdiff f) := by
  have h := tendstoGraphical_subdifferential_of_tendstoMosco hM hF hf
  have hf_eq : innerLimitingSubdiff f = subdifferential (innerₗ H) f :=
    funext hf.innerLimitingSubdiff_eq_subdifferential
  have hF_eq : (fun n ↦ innerLimitingSubdiff (F n)) = fun n ↦ subdifferential (innerₗ H) (F n) :=
    funext fun n ↦ funext (hF n).innerLimitingSubdiff_eq_subdifferential
  rwa [hf_eq, hF_eq]
end HilbertAttouch

end VariationalAnalysis

namespace TauCeti.TendstoGamma

open VariationalAnalysis

section FiniteDimensionalAttouch
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **Finite-dimensional Attouch theorem (`TauCeti.subdifferential` form).** -/
theorem tendstoGraphical_subdifferential {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGraphical (fun n ↦ subdifferential (innerₗ H) (F n)) (subdifferential (innerₗ H) f) :=
  tendstoGraphical_subdifferential_of_tendstoMosco (tendstoMosco_iff_tendstoGamma.2 hG) hF hf

/-- **Finite-dimensional Attouch theorem (`innerLimitingSubdiff` form).** -/
theorem tendstoGraphical_innerLimitingSubdiff {F : ℕ → H → EReal} {f : H → EReal}
    (hG : TendstoGamma F f) (hF : ∀ n, InGamma0 (F n)) (hf : InGamma0 f) :
    TendstoGraphical (fun n ↦ innerLimitingSubdiff (F n)) (innerLimitingSubdiff f) :=
  tendstoGraphical_innerLimitingSubdiff_of_tendstoMosco (tendstoMosco_iff_tendstoGamma.2 hG) hF hf
end FiniteDimensionalAttouch

end TauCeti.TendstoGamma

namespace TopologicalSpace

open VariationalAnalysis

private lemma convex_of_tendstoPK {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ℕ → Set E} {C : Set E} (hPK : TendstoPK S C) (hS_conv : ∀ n, Convex ℝ (S n)) :
    Convex ℝ C :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.1 <|
    (VariationalAnalysis.tendstoGamma_charIndicator_iff.2 hPK).convex_epigraph fun n ↦
      VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (hS_conv n)

section FiniteDimensionalNormalCones
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
/-- **Normal-cone graphical convergence for `innerLimitingSubdiff (charIndicator _)`.** On a
finite-dimensional real Hilbert space `H`, if nonempty closed convex sets `S n` converge in the
Painlevé–Kuratowski sense to a nonempty set `C`, then `innerLimitingSubdiff (charIndicator (S n))`
converges graphically to `innerLimitingSubdiff (charIndicator C)`. -/
theorem TendstoPK.tendstoGraphical_innerLimitingSubdiff_charIndicator {S : ℕ → Set H} {C : Set H}
    (hPK : TendstoPK S C) (hS_ne : ∀ n, (S n).Nonempty) (hS_cl : ∀ n, IsClosed (S n))
    (hS_conv : ∀ n, Convex ℝ (S n)) (hC_ne : C.Nonempty) :
    TendstoGraphical (fun n x ↦ innerLimitingSubdiff (charIndicator (S n)) x)
      (fun x ↦ innerLimitingSubdiff (charIndicator C) x) :=
  (VariationalAnalysis.tendstoGamma_charIndicator_iff.2 hPK).tendstoGraphical_innerLimitingSubdiff
    (fun n ↦ VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨hS_ne n, hS_cl n, hS_conv n⟩)
    (VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨hC_ne, hPK.isClosed, convex_of_tendstoPK hPK hS_conv⟩)

/-- **Normal-cone graphical convergence for `convexNormalCone`.** On a finite-dimensional real
Hilbert space `H`, if nonempty closed convex sets `S n` converge in the Painlevé–Kuratowski sense
to a nonempty set `C`, then `convexNormalCone (S n)` converges graphically to `convexNormalCone C`.
-/
theorem TendstoPK.tendstoGraphical_convexNormalCone {S : ℕ → Set H} {C : Set H}
    (hPK : TendstoPK S C) (hS_ne : ∀ n, (S n).Nonempty) (hS_cl : ∀ n, IsClosed (S n))
    (hS_conv : ∀ n, Convex ℝ (S n)) (hC_ne : C.Nonempty) :
    TendstoGraphical (fun n x ↦ convexNormalCone (S n) x) (fun x ↦ convexNormalCone C x) := by
  have h := hPK.tendstoGraphical_innerLimitingSubdiff_charIndicator hS_ne hS_cl hS_conv hC_ne
  have hS_eq : (fun n x ↦ convexNormalCone (S n) x) =
      fun n x ↦ innerLimitingSubdiff (charIndicator (S n)) x :=
    funext fun n ↦ funext fun x ↦
      (VariationalAnalysis.innerLimitingSubdiff_charIndicator_eq_convexNormalCone
        (hS_conv n) x).symm
  have hC_eq : (fun x ↦ convexNormalCone C x) =
      fun x ↦ innerLimitingSubdiff (charIndicator C) x :=
    funext fun x ↦ (VariationalAnalysis.innerLimitingSubdiff_charIndicator_eq_convexNormalCone
      (convex_of_tendstoPK hPK hS_conv) x).symm
  rwa [hS_eq, hC_eq]

/-- **Normal-cone graphical convergence for `innerLimitingNormalCone`.** On a finite-dimensional
real Hilbert space `H`, if nonempty closed convex sets `S n` converge in the Painlevé–Kuratowski
sense to a nonempty set `C`, then `innerLimitingNormalCone (S n)` converges graphically to
`innerLimitingNormalCone C`. -/
theorem TendstoPK.tendstoGraphical_innerLimitingNormalCone {S : ℕ → Set H} {C : Set H}
    (hPK : TendstoPK S C) (hS_ne : ∀ n, (S n).Nonempty) (hS_cl : ∀ n, IsClosed (S n))
    (hS_conv : ∀ n, Convex ℝ (S n)) (hC_ne : C.Nonempty) :
    TendstoGraphical (fun n x ↦ innerLimitingNormalCone (S n) x)
      (fun x ↦ innerLimitingNormalCone C x) := by
  have h := hPK.tendstoGraphical_innerLimitingSubdiff_charIndicator hS_ne hS_cl hS_conv hC_ne
  have hS_eq : (fun n x ↦ innerLimitingNormalCone (S n) x) =
      fun n x ↦ innerLimitingSubdiff (charIndicator (S n)) x :=
    funext fun n ↦ funext fun x ↦
      (VariationalAnalysis.innerLimitingSubdiff_charIndicator_eq_innerLimitingNormalCone
        (hS_cl n) x).symm
  have hC_eq : (fun x ↦ innerLimitingNormalCone C x) =
      fun x ↦ innerLimitingSubdiff (charIndicator C) x :=
    funext fun x ↦
      (VariationalAnalysis.innerLimitingSubdiff_charIndicator_eq_innerLimitingNormalCone
        hPK.isClosed x).symm
  rwa [hS_eq, hC_eq]
end FiniteDimensionalNormalCones

end TopologicalSpace
