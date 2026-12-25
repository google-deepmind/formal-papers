module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Rockafellar's Full-Domain Sum Rule and Domain-Closure Resolvent Limit

This module establishes two foundational theorems of Hilbert-space maximal monotone operator theory
under standard Lean axioms together with nontrivial positive and hypothesis-sharpness witnesses:

1. **Rockafellar's full-domain sum rule (Bauschke–Combettes Cor. 25.5(i))**: if $A, B : H \to
   \mathcal{P}(H)$ are maximally monotone on a real Hilbert space $H$ and $\mathrm{dom}(A) = H$
   or $\mathrm{dom}(B) = H$, then $A + B$ is maximally monotone
   (`IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`,
   `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right`,
   `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_or`).
2. **Convexity of the domain closure and small-step resolvent projection limit (Bauschke–Combettes
   Thm. 23.48)**: for every maximally monotone operator $A : H \to \mathcal{P}(H)$ on a real Hilbert
   space $H$, $\overline{\mathrm{dom}(A)}$ is convex
   (`IsMaximalMonotone.convex_closure_effectiveDomain`), and for every $x \in H$,
   $J_{\gamma A}(x) \to P_{\overline{\mathrm{dom}(A)}}(x)$ strongly as $\gamma \to 0^+$
   (`IsMaximalMonotone.tendsto_resolvent_nhdsGT_zero_closure`).
3. **Non-vacuity and sharpness witnesses**: strict-domain full-sum witness
   (`exists_nontrivial_opAdd_isMaximalMonotone_strict_domain`), two-tangent-disks sharpness witness
   in $\mathbb{R}^2$ (`exists_isMaximalMonotone_opAdd_not_isMaximalMonotone`), non-closed
   effective-domain resolvent-projection witness
   (`exists_isMaximalMonotone_not_isClosed_effectiveDomain_tendsto_resolvent`), and non-maximal
   monotone domain-closure nonconvexity witness
   (`exists_isSetMonotone_not_convex_closure_effectiveDomain`).

## Main declarations

- `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`,
  `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right`,
  `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_or`.
- `MonotoneOperator.IsMaximalMonotone.convex_closure_effectiveDomain`,
  `MonotoneOperator.IsMaximalMonotone.tendsto_resolvent_nhdsGT_zero_closure`.
- `MonotoneOperator.exists_nontrivial_opAdd_isMaximalMonotone_strict_domain`,
  `MonotoneOperator.exists_isMaximalMonotone_opAdd_not_isMaximalMonotone`,
  `MonotoneOperator.exists_isMaximalMonotone_not_isClosed_effectiveDomain_tendsto_resolvent`,
  `MonotoneOperator.exists_isSetMonotone_not_convex_closure_effectiveDomain`.

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017 (Thm. 23.48, Cor. 25.5(i)), DOI `10.1007/978-3-319-48311-5`.
- H. Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de
  Hilbert*, North-Holland, 1973, DOI `10.1016/s0304-0208(08)x7125-7`.
- F. E. Browder, *Nonlinear maximal monotone operators in Banach space*, Math. Ann. 175 (1968),
  89–113, DOI `10.1007/bf01418765`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer, 1998,
  DOI `10.1007/978-3-642-02431-3`.
* Felipe Atenas, Heinz H. Bauschke, Minh N. Dao, Matthew K. Tam, *Relocated Fixed-Point
  Iterations with Applications to Variable Stepsize Resolvent Splitting*, arXiv:2507.07428
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Rockafellar's Full-Domain Sum Rule -/

section RockafellarSumRule

private lemma quad_self_bound {r α β : ℝ} (hβ : 0 ≤ β)
    (hle : r ^ 2 ≤ α * r + β) : r ≤ max 1 (α + β) := by
  by_cases hr1 : r ≤ 1
  · exact hr1.trans (le_max_left _ _)
  · push Not at hr1
    have hmul : r * r ≤ (α + β) * r := by
      have h1 : β ≤ β * r := le_mul_of_one_le_right hβ hr1.le
      nlinarith
    exact (le_of_mul_le_mul_right hmul (by linarith)).trans (le_max_right _ _)

private lemma inner_sub_self_le_quarter {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a u : H) :
    ⟪a, u - a⟫_ℝ ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
  have hsq : 0 ≤ ‖a - (1 / 2 : ℝ) • u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num),
    real_inner_smul_right] at hsq
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

private lemma sumRule_yosida_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain A = Set.univ) :
    ∃ x : ℝ → H, (∀ lam : ℝ, 0 < lam → -(x lam + yosidaApprox A lam (x lam)) ∈ B (x lam)) ∧
      ∃ M ≥ 0, ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ‖yosidaApprox A lam (x lam)‖ ≤ M := by
  classical
  have hex : ∀ lam : ℝ, 0 < lam → ∃ z : H, -(z + yosidaApprox A lam z) ∈ B z := by
    intro lam hlam
    have hmax : IsMaximalMonotone (opAdd B (ofFun (yosidaApprox A lam))) :=
      hB.add_ofFun_of_lipschitzWith ((hA.isCocoercive_yosidaApprox hlam).isMonotoneOperator hlam.le)
        (hA.lipschitzWith_yosidaApprox hlam)
    obtain ⟨z, hz⟩ := hmax.surjective_id_add 0
    rw [mem_opAdd_iff] at hz
    obtain ⟨b, hb, _, ha, heq⟩ := hz
    rw [mem_ofFun_iff] at ha
    have hbeq : b = -(z + yosidaApprox A lam z) := by
      rw [ha] at heq
      have hsub : b + yosidaApprox A lam z = -z := by simpa only [zero_sub] using heq
      calc b = (b + yosidaApprox A lam z) - yosidaApprox A lam z := (add_sub_cancel_right _ _).symm
        _ = -z - yosidaApprox A lam z := by rw [hsub]
        _ = -(z + yosidaApprox A lam z) := by abel
    exact ⟨z, hbeq ▸ hb⟩
  let x : ℝ → H := fun lam ↦ if h : 0 < lam then Classical.choose (hex lam h) else 0
  have hx_mem : ∀ lam : ℝ, 0 < lam → -(x lam + yosidaApprox A lam (x lam)) ∈ B (x lam) := by
    intro lam hlam
    have hdef : x lam = Classical.choose (hex lam hlam) := by
      simp only [x, hlam, ↓reduceDIte]
    rw [hdef]
    exact Classical.choose_spec (hex lam hlam)
  let a : ℝ → H := fun lam ↦ yosidaApprox A lam (x lam)
  let p : ℝ → H := fun lam ↦ resolvent A lam (x lam)
  have hxp : ∀ lam : ℝ, 0 < lam → p lam = x lam - lam • a lam := fun lam hlam ↦ by
    dsimp only [a, p]
    rw [yosidaApprox_apply, smul_inv_smul₀ hlam.ne']
    abel
  obtain ⟨⟨z₀, v₀⟩, hv₀⟩ := hB.graph_nonempty
  rw [mem_graph_iff] at hv₀
  have hz₀_dom : z₀ ∈ effectiveDomain A := hdom.symm ▸ Set.mem_univ z₀
  obtain ⟨u₀, hu₀⟩ := mem_effectiveDomain_iff.mp hz₀_dom
  let c : H := z₀ + v₀
  let Rx : ℝ := max 1 ((‖c‖ + ‖u₀‖) + (1 / 4 : ℝ) * ‖u₀‖ ^ 2)
  have hRx_nn : 0 ≤ Rx := le_trans zero_le_one (le_max_left _ _)
  have hRx_bd : ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ‖x lam - z₀‖ ≤ Rx := by
    rintro lam ⟨hlam_pos, hlam_le⟩
    have hB_mono := hB.isSetMonotone (hx_mem lam hlam_pos) hv₀
    have hB_rew : ⟪x lam - z₀, -(x lam + a lam) - v₀⟫_ℝ =
        -‖x lam - z₀‖ ^ 2 - ⟪x lam - z₀, c⟫_ℝ - ⟪x lam - z₀, a lam⟫_ℝ := by
      have hvec : -(x lam + a lam) - v₀ = -(x lam - z₀) - c - a lam := by
        dsimp only [c]; abel
      rw [hvec, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hB_le : ‖x lam - z₀‖ ^ 2 + ⟪x lam - z₀, a lam⟫_ℝ ≤ ‖x lam - z₀‖ * ‖c‖ := by
      rw [hB_rew] at hB_mono
      have hcs : -⟪x lam - z₀, c⟫_ℝ ≤ ‖x lam - z₀‖ * ‖c‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      linarith
    have hA_mono := hA.isSetMonotone (yosidaApprox_mem_resolvent hA hlam_pos (x lam)) hu₀
    change 0 ≤ ⟪p lam - z₀, a lam - u₀⟫_ℝ at hA_mono
    rw [hxp lam hlam_pos,
      show x lam - lam • a lam - z₀ = (x lam - z₀) - lam • a lam by abel,
      inner_sub_left, inner_sub_right] at hA_mono
    simp only [inner_sub_right, real_inner_smul_left] at hA_mono
    have hq_le : lam * ⟪a lam, u₀ - a lam⟫_ℝ ≤ (1 / 4 : ℝ) * ‖u₀‖ ^ 2 := by
      have h1 := inner_sub_self_le_quarter (a lam) u₀
      have h2 : lam * ⟪a lam, u₀ - a lam⟫_ℝ ≤ lam * ((1 / 4 : ℝ) * ‖u₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 hlam_pos.le
      have h3 : lam * ((1 / 4 : ℝ) * ‖u₀‖ ^ 2) ≤ 1 * ((1 / 4 : ℝ) * ‖u₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_le (by positivity)
      linarith
    have hcs_u₀ : -⟪x lam - z₀, u₀⟫_ℝ ≤ ‖x lam - z₀‖ * ‖u₀‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsub_u : lam * ⟪a lam, a lam⟫_ℝ - lam * ⟪a lam, u₀⟫_ℝ =
        -(lam * ⟪a lam, u₀ - a lam⟫_ℝ) := by
      rw [inner_sub_right]; ring
    have hinner_a_lower : -⟪x lam - z₀, a lam⟫_ℝ ≤
        ‖x lam - z₀‖ * ‖u₀‖ + (1 / 4 : ℝ) * ‖u₀‖ ^ 2 := by linarith
    have hquad : ‖x lam - z₀‖ ^ 2 ≤
        (‖c‖ + ‖u₀‖) * ‖x lam - z₀‖ + (1 / 4 : ℝ) * ‖u₀‖ ^ 2 := by linarith
    exact quad_self_bound (by positivity) hquad
  have hKB : ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ⟪x lam - z₀, a lam⟫_ℝ ≤ Rx * ‖c‖ := by
    rintro lam hlam
    have hB_mono := hB.isSetMonotone (hx_mem lam hlam.1) hv₀
    have hB_rew : ⟪x lam - z₀, -(x lam + a lam) - v₀⟫_ℝ =
        -‖x lam - z₀‖ ^ 2 - ⟪x lam - z₀, c⟫_ℝ - ⟪x lam - z₀, a lam⟫_ℝ := by
      have hvec : -(x lam + a lam) - v₀ = -(x lam - z₀) - c - a lam := by
        dsimp only [c]; abel
      rw [hvec, inner_sub_right, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
    rw [hB_rew] at hB_mono
    have hcs : -⟪x lam - z₀, c⟫_ℝ ≤ ‖x lam - z₀‖ * ‖c‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hmul : ‖x lam - z₀‖ * ‖c‖ ≤ Rx * ‖c‖ :=
      mul_le_mul_of_nonneg_right (hRx_bd lam hlam) (norm_nonneg c)
    linarith [sq_nonneg ‖x lam - z₀‖]
  have hupper_dir : ∀ h : H, ∃ C : ℝ, ∀ lam ∈ Set.Ioc (0 : ℝ) 1, ⟪h, a lam⟫_ℝ ≤ C := by
    intro h
    have hzh_dom : z₀ + h ∈ effectiveDomain A := hdom.symm ▸ Set.mem_univ (z₀ + h)
    obtain ⟨w, hw⟩ := mem_effectiveDomain_iff.mp hzh_dom
    refine ⟨Rx * ‖c‖ + Rx * ‖w‖ + ⟪h, w⟫_ℝ + (1 / 4 : ℝ) * ‖w‖ ^ 2, fun lam hlam ↦ ?_⟩
    have hA_mono := hA.isSetMonotone (yosidaApprox_mem_resolvent hA hlam.1 (x lam)) hw
    change 0 ≤ ⟪p lam - (z₀ + h), a lam - w⟫_ℝ at hA_mono
    rw [hxp lam hlam.1,
      show x lam - lam • a lam - (z₀ + h) = (x lam - z₀) - h - lam • a lam by abel,
      inner_sub_left, inner_sub_left] at hA_mono
    simp only [inner_sub_right, real_inner_smul_left] at hA_mono
    have hw_a : lam * ⟪a lam, a lam⟫_ℝ - lam * ⟪a lam, w⟫_ℝ =
        -(lam * ⟪a lam, w - a lam⟫_ℝ) := by
      rw [inner_sub_right]; ring
    have hq_le : lam * ⟪a lam, w - a lam⟫_ℝ ≤ (1 / 4 : ℝ) * ‖w‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (inner_sub_self_le_quarter (a lam) w) hlam.1.le
      have h2 : lam * ((1 / 4 : ℝ) * ‖w‖ ^ 2) ≤ 1 * ((1 / 4 : ℝ) * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hlam.2 (by positivity)
      linarith
    have hcs_w : -⟪x lam - z₀, w⟫_ℝ ≤ Rx * ‖w‖ :=
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
        (mul_le_mul_of_nonneg_right (hRx_bd lam hlam) (norm_nonneg w))
    linarith [hKB lam hlam]
  let g : {lam : ℝ // lam ∈ Set.Ioc (0 : ℝ) 1} → H →L[ℝ] ℝ :=
    fun t ↦ (InnerProductSpace.toDual ℝ H (a t.val) : H →L[ℝ] ℝ)
  have hpt : ∀ h : H, ∃ C : ℝ, ∀ t, ‖g t h‖ ≤ C := by
    intro h
    obtain ⟨C₁, hC₁⟩ := hupper_dir h
    obtain ⟨C₂, hC₂⟩ := hupper_dir (-h)
    refine ⟨max C₁ C₂, fun t ↦ ?_⟩
    change |⟪a t.val, h⟫_ℝ| ≤ max C₁ C₂
    rw [real_inner_comm]
    refine abs_le.mpr ⟨?_, (hC₁ t.val t.property).trans (le_max_left _ _)⟩
    have hneg := hC₂ t.val t.property
    rw [inner_neg_left] at hneg
    linarith [le_max_right C₁ C₂]
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt
  refine ⟨x, hx_mem, max 0 C', le_max_left _ _, fun lam hlam ↦ ?_⟩
  have hnorm : ‖a lam‖ = ‖g ⟨lam, hlam⟩‖ :=
    ((InnerProductSpace.toDual ℝ H).norm_map (a lam)).symm
  rw [hnorm]
  exact (hC' ⟨lam, hlam⟩).trans (le_max_right _ _)

private lemma sumRule_zero_surj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain A = Set.univ) :
    ∃ x : H, -x ∈ opAdd A B x := by
  obtain ⟨x, hx_mem, M, hM_nn, hM_bd⟩ := sumRule_yosida_bounds hA hB hdom
  let a : ℝ → H := fun lam ↦ yosidaApprox A lam (x lam)
  let p : ℝ → H := fun lam ↦ resolvent A lam (x lam)
  have hcauchy_bound : ∀ {lam mu : ℝ}, lam ∈ Set.Ioc (0 : ℝ) 1 → mu ∈ Set.Ioc (0 : ℝ) 1 →
      ‖x lam - x mu‖ ^ 2 ≤ (lam + mu) * M ^ 2 := by
    intro lam mu hlam hmu
    have hB_mono := hB.isSetMonotone (hx_mem lam hlam.1) (hx_mem mu hmu.1)
    rw [show -(x lam + a lam) - -(x mu + a mu) = -(x lam - x mu) - (a lam - a mu) by abel,
      inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq] at hB_mono
    have hA_mono := hA.isSetMonotone
      (yosidaApprox_mem_resolvent hA hlam.1 (x lam))
      (yosidaApprox_mem_resolvent hA hmu.1 (x mu))
    change 0 ≤ ⟪p lam - p mu, a lam - a mu⟫_ℝ at hA_mono
    have hp_lam : p lam = x lam - lam • a lam := by
      dsimp only [a, p]
      rw [yosidaApprox_apply, smul_inv_smul₀ hlam.1.ne']
      abel
    have hp_mu : p mu = x mu - mu • a mu := by
      dsimp only [a, p]
      rw [yosidaApprox_apply, smul_inv_smul₀ hmu.1.ne']
      abel
    rw [hp_lam, hp_mu,
      show (x lam - lam • a lam) - (x mu - mu • a mu) =
        (x lam - x mu) - (lam • a lam - mu • a mu) by abel,
      inner_sub_left] at hA_mono
    have hcross : ⟪lam • a lam - mu • a mu, a lam - a mu⟫_ℝ =
        lam * ‖a lam‖ ^ 2 + mu * ‖a mu‖ ^ 2 - (lam + mu) * ⟪a lam, a mu⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (a mu) (a lam)]
      ring
    rw [hcross] at hA_mono
    have hcs : ⟪a lam, a mu⟫_ℝ ≤ M ^ 2 :=
      (real_inner_le_norm (a lam) (a mu)).trans <| by
        rw [sq]
        exact mul_le_mul (hM_bd lam hlam) (hM_bd mu hmu) (norm_nonneg _) hM_nn
    have hlam_sq : 0 ≤ lam * ‖a lam‖ ^ 2 := mul_nonneg hlam.1.le (sq_nonneg _)
    have hmu_sq : 0 ≤ mu * ‖a mu‖ ^ 2 := mul_nonneg hmu.1.le (sq_nonneg _)
    have hmul : (lam + mu) * ⟪a lam, a mu⟫_ℝ ≤ (lam + mu) * M ^ 2 :=
      mul_le_mul_of_nonneg_left hcs (by linarith [hlam.1, hmu.1])
    linarith
  let lamSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hlamSeq_mem : ∀ n : ℕ, lamSeq n ∈ Set.Ioc (0 : ℝ) 1 := fun n ↦ by
    refine ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlamSeq_zero : Tendsto lamSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hx_cauchy : CauchySeq (fun n ↦ x (lamSeq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ 2 / (2 * (M ^ 2 + 1)) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlamSeq_zero).2 _ hδ)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbd := hcauchy_bound (hlamSeq_mem m) (hlamSeq_mem n)
    have hlt_m : lamSeq m < ε ^ 2 / (2 * (M ^ 2 + 1)) := hN m hm
    have hlt_n : lamSeq n < ε ^ 2 / (2 * (M ^ 2 + 1)) := hN n hn
    have hsq_lt : ‖x (lamSeq m) - x (lamSeq n)‖ ^ 2 < ε ^ 2 := by
      calc ‖x (lamSeq m) - x (lamSeq n)‖ ^ 2
          ≤ (lamSeq m + lamSeq n) * M ^ 2 := hbd
        _ ≤ (lamSeq m + lamSeq n) * (M ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (by linarith [(hlamSeq_mem m).1, (hlamSeq_mem n).1])
        _ < (2 * (ε ^ 2 / (2 * (M ^ 2 + 1)))) * (M ^ 2 + 1) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε ^ 2 := by
            have hne : M ^ 2 + 1 ≠ 0 := by positivity
            field_simp [hne]
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hp_lim : Tendsto (fun n ↦ p (lamSeq n)) atTop (𝓝 xStar) := by
    have hdiff : Tendsto (fun n ↦ p (lamSeq n) - x (lamSeq n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hlamSeq_zero.mul_const M)
      have hp_sub : p (lamSeq n) - x (lamSeq n) = -(lamSeq n • a (lamSeq n)) := by
        dsimp only [a, p]
        rw [yosidaApprox_apply, smul_inv_smul₀ (hlamSeq_mem n).1.ne']
        abel
      rw [hp_sub, norm_neg, norm_smul, Real.norm_of_nonneg (hlamSeq_mem n).1.le]
      exact mul_le_mul_of_nonneg_left (hM_bd _ (hlamSeq_mem n)) (hlamSeq_mem n).1.le
    simpa only [sub_add_cancel, zero_add] using hdiff.add hx_lim
  have ha_bdd : Bornology.IsBounded (Set.range (fun n ↦ a (lamSeq n))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM_bd _ (hlamSeq_mem n)
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range (fun n ↦ a (lamSeq n)))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace ha_bdd
  obtain ⟨aStar, φ, hφ, ha_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have ha_mem : aStar ∈ A xStar :=
    hA.mem_of_tendsto_of_tendsto_toWeakSpace (hp_lim.comp hφ.tendsto_atTop) ha_weak
      fun k ↦ yosidaApprox_mem_resolvent hA (hlamSeq_mem (φ k)).1 (x (lamSeq (φ k)))
  have hb_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (-(x (lamSeq (φ k)) + a (lamSeq (φ k)))))
      atTop (𝓝 (toWeakSpace ℝ H (-(xStar + aStar)))) := by
    refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
    have hfx : Tendsto (fun k ↦ f (x (lamSeq (φ k)))) atTop (𝓝 (f xStar)) :=
      f.continuous.continuousAt.tendsto.comp (hx_lim.comp hφ.tendsto_atTop)
    have hfa : Tendsto (fun k ↦ f (a (lamSeq (φ k)))) atTop (𝓝 (f aStar)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha_weak) f
    simpa only [map_neg, map_add] using (hfx.add hfa).neg
  have hb_mem : -(xStar + aStar) ∈ B xStar :=
    hB.mem_of_tendsto_of_tendsto_toWeakSpace (hx_lim.comp hφ.tendsto_atTop) hb_weak
      fun k ↦ hx_mem (lamSeq (φ k)) (hlamSeq_mem (φ k)).1
  exact ⟨xStar, mem_opAdd_iff.mpr ⟨aStar, ha_mem, -(xStar + aStar), hb_mem, by abel⟩⟩

/-- **Rockafellar's sum theorem for full-domain operators**: if $A, B : H \to \mathcal{P}(H)$ are
maximally monotone operators on a real Hilbert space $H$ and $\mathrm{dom}(A) = H$, then
$A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} (hA : IsMaximalMonotone A)
    (hB : IsMaximalMonotone B) (hdom : effectiveDomain A = Set.univ) :
    IsMaximalMonotone (opAdd A B) := by
  have hmono : IsSetMonotone (opAdd A B) := isSetMonotone_opAdd hA.isSetMonotone hB.isSetMonotone
  refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
  let A' : H → Set H := MonotoneOperator.shiftValOp A (-y)
  have hA' : IsMaximalMonotone A' := hA.shiftValOp (-y)
  have hdom' : effectiveDomain A' = Set.univ := by
    ext x
    simp only [mem_effectiveDomain_iff, Set.mem_univ, iff_true]
    obtain ⟨u, hu⟩ := mem_effectiveDomain_iff.mp (hdom.symm ▸ Set.mem_univ x)
    exact ⟨u + -y, mem_shiftValOp_iff.mpr ⟨u, hu, rfl⟩⟩
  obtain ⟨x, hx⟩ := sumRule_zero_surj hA' hB hdom'
  rw [mem_opAdd_iff] at hx
  obtain ⟨u', hu', v, hv, heq⟩ := hx
  rw [mem_shiftValOp_iff_sub, sub_neg_eq_add] at hu'
  refine ⟨x, mem_opAdd_iff.mpr ⟨u' + y, hu', v, hv, ?_⟩⟩
  calc (u' + y) + v = (u' + v) + y := by abel
    _ = -x + y := by rw [heq]
    _ = y - x := by abel

/-- Symmetric form of Rockafellar's sum theorem: if $A, B : H \to \mathcal{P}(H)$ are maximally
monotone on a real Hilbert space $H$ and $\mathrm{dom}(B) = H$, then $A + B$ is maximally monotone.
-/
theorem IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain B = Set.univ) :
    IsMaximalMonotone (opAdd A B) := by
  rw [opAdd_comm]
  exact hB.opAdd_of_effectiveDomain_eq_univ hA hdom

/-- **Rockafellar's full-domain sum rule** (disjunctive form): if $A, B : H \to \mathcal{P}(H)$
are maximally monotone on a real Hilbert space and $\mathrm{dom}(A) = H$ or
$\mathrm{dom}(B) = H$, then $A + B$ is maximally monotone. -/
theorem IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_or {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdom : effectiveDomain A = Set.univ ∨ effectiveDomain B = Set.univ) :
    IsMaximalMonotone (opAdd A B) :=
  hdom.elim (hA.opAdd_of_effectiveDomain_eq_univ hB)
    (hA.opAdd_of_effectiveDomain_eq_univ_right hB)

end RockafellarSumRule

/-! ### Domain Closure Convexity and Small-Step Resolvent Projection Limit -/

section DomainClosureAndResolventLimit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_resolvent_sub_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) {y v : H} (hv : v ∈ A y) :
    ‖resolvent A γ y - y‖ ≤ γ * ‖v‖ := by
  set r : H := resolvent A γ y
  have hmono := hA.isSetMonotone (hA.sub_resolvent_mem hγ y) hv
  have hmul : 0 ≤ γ * ⟪r - y, γ⁻¹ • (y - r) - v⟫_ℝ := mul_nonneg hγ.le hmono
  rw [inner_sub_right, real_inner_smul_right, mul_sub, ← mul_assoc, mul_inv_cancel₀ hγ.ne',
    one_mul, show y - r = -(r - y) by abel, inner_neg_right, real_inner_self_eq_norm_sq] at hmul
  have hsq : ‖r - y‖ ^ 2 ≤ γ * ‖r - y‖ * ‖v‖ := by
    have hcs : -(γ * ⟪r - y, v⟫_ℝ) ≤ γ * (‖r - y‖ * ‖v‖) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) hγ.le
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (r - y)) with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

private lemma tendsto_resolvent_nhdsGT_zero_of_mem_convexHull {A : H → Set H}
    (hA : IsMaximalMonotone A) {x : H} (hx : x ∈ convexHull ℝ (effectiveDomain A)) :
    Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, w, y, hw₀, hw₁, hy, hx_eq⟩ := hx
  have hv_ex : ∀ i : ι, ∃ u : H, u ∈ A (y i) := fun i ↦ mem_effectiveDomain_iff.mp (hy i)
  choose v hv using hv_ex
  let K : ℝ := ∑ i : ι, w i * ((‖x - y i‖ + ‖v i‖) * ‖v i‖)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw₀ i) (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  have hsq_bound : ∀ γ ∈ Set.Ioc (0 : ℝ) 1, ‖resolvent A γ x - x‖ ^ 2 ≤ γ * K := by
    rintro γ ⟨hγ_pos, hγ_le⟩
    set p : H := resolvent A γ x
    have hterm : ∀ i : ι, ‖p - x‖ ^ 2 ≤ ⟪p - x, y i - x⟫_ℝ + γ * ((‖x - y i‖ + ‖v i‖) * ‖v i‖) :=
        fun i ↦ by
      have hmono := hA.isSetMonotone (hA.sub_resolvent_mem hγ_pos x) (hv i)
      have hmul : 0 ≤ γ * ⟪p - y i, γ⁻¹ • (x - p) - v i⟫_ℝ := mul_nonneg hγ_pos.le hmono
      rw [inner_sub_right, real_inner_smul_right, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
      have hid : ⟪p - y i, x - p⟫_ℝ = -‖p - x‖ ^ 2 + ⟪p - x, y i - x⟫_ℝ := by
        rw [show p - y i = (p - x) - (y i - x) by abel, show x - p = -(p - x) by abel,
          inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq,
          real_inner_comm (y i - x) (p - x)]
        ring
      have hdist : ‖p - y i‖ ≤ ‖x - y i‖ + ‖v i‖ := by
        have h1 : ‖p - resolvent A γ (y i)‖ ≤ ‖x - y i‖ := by
          simpa [dist_eq_norm] using
            (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul x (y i)
        have h2 : ‖resolvent A γ (y i) - y i‖ ≤ ‖v i‖ :=
          (norm_resolvent_sub_le hA hγ_pos (hv i)).trans
            (mul_le_of_le_one_left (norm_nonneg _) hγ_le)
        calc ‖p - y i‖ = ‖(p - resolvent A γ (y i)) + (resolvent A γ (y i) - y i)‖ := by
              congr 1; abel
          _ ≤ ‖p - resolvent A γ (y i)‖ + ‖resolvent A γ (y i) - y i‖ := norm_add_le _ _
          _ ≤ ‖x - y i‖ + ‖v i‖ := add_le_add h1 h2
      have hcs : -(γ * ⟪p - y i, v i⟫_ℝ) ≤ γ * ((‖x - y i‖ + ‖v i‖) * ‖v i‖) := by
        rw [← mul_neg]
        refine mul_le_mul_of_nonneg_left ?_ hγ_pos.le
        exact ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
      linarith
    have hsum : ∑ i : ι, w i * ‖p - x‖ ^ 2 ≤
        ∑ i : ι, w i * (⟪p - x, y i - x⟫_ℝ + γ * ((‖x - y i‖ + ‖v i‖) * ‖v i‖)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (hw₀ i)
    have hlhs : ∑ i : ι, w i * ‖p - x‖ ^ 2 = ‖p - x‖ ^ 2 := by
      rw [← Finset.sum_mul, hw₁, one_mul]
    have hzero_vec : ∑ i : ι, w i • (y i - x) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hx_eq, hw₁, one_smul,
        sub_self]
    have hcancel : ∑ i : ι, w i * ⟪p - x, y i - x⟫_ℝ = 0 := by
      have heq : ∑ i : ι, w i * ⟪p - x, y i - x⟫_ℝ = ⟪p - x, ∑ i : ι, w i • (y i - x)⟫_ℝ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm
      rw [heq, hzero_vec, inner_zero_right]
    have hrhs : ∑ i : ι, w i * (⟪p - x, y i - x⟫_ℝ + γ * ((‖x - y i‖ + ‖v i‖) * ‖v i‖)) =
        γ * K := by
      simp only [mul_add, Finset.sum_add_distrib, hcancel, zero_add]
      dsimp only [K]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlhs, hrhs] at hsum
    exact hsum
  have hsq_tendsto : Tendsto (fun γ ↦ ‖resolvent A γ x - x‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) hsq_bound)
      (by simpa using (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).mul_const K)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto

private lemma tendsto_resolvent_nhdsGT_zero_of_mem_closure_convexHull {A : H → Set H}
    (hA : IsMaximalMonotone A) {x : H}
    (hx : x ∈ closure (convexHull ℝ (effectiveDomain A))) :
    Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  have hlim_z := (Metric.tendsto_nhds.mp
    (tendsto_resolvent_nhdsGT_zero_of_mem_convexHull hA hz)) (ε / 3) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hlim_z] with γ hγ hγz
  have hlip : dist (resolvent A γ x) (resolvent A γ z) ≤ dist x z := by
    simpa using (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul x z
  have htri : dist (resolvent A γ x) x ≤
      dist (resolvent A γ x) (resolvent A γ z) + dist (resolvent A γ z) z + dist z x := by
    calc dist (resolvent A γ x) x
        ≤ dist (resolvent A γ x) z + dist z x := dist_triangle _ _ _
      _ ≤ (dist (resolvent A γ x) (resolvent A γ z) + dist (resolvent A γ z) z) + dist z x :=
          add_le_add (dist_triangle _ _ _) le_rfl
  rw [dist_comm z x] at htri
  linarith

private lemma closure_effectiveDomain_eq_closure_convexHull {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    closure (effectiveDomain A) = closure (convexHull ℝ (effectiveDomain A)) := by
  refine Set.Subset.antisymm (closure_mono (subset_convexHull ℝ (effectiveDomain A))) fun x hx ↦ ?_
  have hmem : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), resolvent A γ x ∈ closure (effectiveDomain A) :=
    Filter.Eventually.mono self_mem_nhdsWithin fun γ hγ ↦ subset_closure <|
      mem_effectiveDomain_iff.mpr ⟨γ⁻¹ • (x - resolvent A γ x), hA.sub_resolvent_mem hγ x⟩
  exact isClosed_closure.mem_of_tendsto
    (tendsto_resolvent_nhdsGT_zero_of_mem_closure_convexHull hA hx) hmem

/-- For every maximally monotone operator $A : H \to \mathcal{P}(H)$ on a real Hilbert space, the
closure $\overline{\mathrm{dom}(A)}$ of its effective domain is convex. -/
theorem IsMaximalMonotone.convex_closure_effectiveDomain {A : H → Set H}
    (hA : IsMaximalMonotone A) :
    Convex ℝ (closure (effectiveDomain A)) := by
  rw [closure_effectiveDomain_eq_closure_convexHull hA]
  exact (convex_convexHull ℝ (effectiveDomain A)).closure

/-- For every maximally monotone operator $A : H \to \mathcal{P}(H)$ on a real Hilbert space and
every $x \in H$, the resolvent $J_{\gamma A}(x)$ converges strongly as $\gamma \to 0^+$ to the
nearest-point projection $P_{\overline{\mathrm{dom}(A)}}(x)$. -/
theorem IsMaximalMonotone.tendsto_resolvent_nhdsGT_zero_closure {A : H → Set H}
    (hA : IsMaximalMonotone A) (x : H) :
    Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ))
      (𝓝 (Metric.nearestPointProj (closure (effectiveDomain A)) x)) := by
  set S : Set H := closure (effectiveDomain A)
  have hS_ne : S.Nonempty := by
    obtain ⟨⟨z₀, v₀⟩, hz₀⟩ := hA.graph_nonempty
    exact ⟨z₀, subset_closure (mem_effectiveDomain_iff.mpr ⟨v₀, mem_graph_iff.mp hz₀⟩)⟩
  have hS_closed : IsClosed S := isClosed_closure
  have hS_conv : Convex ℝ S := hA.convex_closure_effectiveDomain
  set p : H := Metric.nearestPointProj S x
  have hp_mem : p ∈ S := Metric.nearestPointProj_mem_of_mem_unpSet <| by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS_ne hS_closed hS_conv]
    trivial
  have hp_norm : ∀ q ∈ S, ⟪x - p, q - p⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hS_ne hS_closed hS_conv x).2
  have hp_lim : Tendsto (fun γ ↦ resolvent A γ p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hp_hull : p ∈ closure (convexHull ℝ (effectiveDomain A)) := by
      rwa [← closure_effectiveDomain_eq_closure_convexHull hA]
    exact tendsto_resolvent_nhdsGT_zero_of_mem_closure_convexHull hA hp_hull
  have hdiff_sq : ∀ γ : ℝ, 0 < γ →
      ‖resolvent A γ x - resolvent A γ p‖ ^ 2 ≤ ‖resolvent A γ p - p‖ * ‖x - p‖ := by
    intro γ hγ
    set p_γ : H := resolvent A γ x
    set q_γ : H := resolvent A γ p
    have hfirm : ‖p_γ - q_γ‖ ^ 2 ≤ ⟪p_γ - q_γ, x - p⟫_ℝ := by
      have hcoc := isFirmlyNonexpansive_iff_isCocoercive_one.mp
        (hA.isFirmlyNonexpansive_resolvent hγ) x p
      simpa only [one_mul] using hcoc
    have hp_γ_mem : p_γ ∈ S := subset_closure <|
      mem_effectiveDomain_iff.mpr ⟨γ⁻¹ • (x - p_γ), hA.sub_resolvent_mem hγ x⟩
    have hvi : ⟪p_γ - p, x - p⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact hp_norm p_γ hp_γ_mem
    have hsplit : ⟪p_γ - q_γ, x - p⟫_ℝ = ⟪p_γ - p, x - p⟫_ℝ + ⟪p - q_γ, x - p⟫_ℝ := by
      rw [← inner_add_left, sub_add_sub_cancel]
    have hcs : ⟪p - q_γ, x - p⟫_ℝ ≤ ‖q_γ - p‖ * ‖x - p‖ := by
      have h := real_inner_le_norm (p - q_γ) (x - p)
      rwa [norm_sub_rev p q_γ] at h
    linarith
  have hdiff_sq_lim : Tendsto (fun γ ↦ ‖resolvent A γ x - resolvent A γ p‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrhs : Tendsto (fun γ ↦ ‖resolvent A γ p - p‖ * ‖x - p‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hnp : Tendsto (fun γ ↦ ‖resolvent A γ p - p‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hp_lim
      simpa only [zero_mul] using hnp.mul_const ‖x - p‖
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.mono self_mem_nhdsWithin hdiff_sq) hrhs
  have hdiff_lim : Tendsto (fun γ ↦ resolvent A γ x - resolvent A γ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdiff_sq_lim
  simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hp_lim

end DomainClosureAndResolventLimit

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial positive witness for Rockafellar's sum rule on any nontrivial real Hilbert space $H$:
$N_{\{0\}} + \mathrm{Id}$ is maximally monotone with nonempty strict domain $\{0\} \neq H$,
witnessing `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_or`. -/
theorem exists_nontrivial_opAdd_isMaximalMonotone_strict_domain (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A B : H → Set H,
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        effectiveDomain A ≠ Set.univ ∧ effectiveDomain B = Set.univ ∧
        IsMaximalMonotone (opAdd A B) ∧ (effectiveDomain (opAdd A B)).Nonempty ∧
        effectiveDomain (opAdd A B) ≠ Set.univ := by
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  let B : H → Set H := ofFun (id : H → H)
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty 0) isClosed_singleton
      (convex_singleton 0)
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_id
  have hdomA_eq : effectiveDomain A = ({0} : Set H) := by
    ext x
    rw [mem_effectiveDomain_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hx).1,
      fun hx ↦ ⟨0, VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hx, fun _ _ ↦ by simp⟩⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hdomA_ne : effectiveDomain A ≠ Set.univ := by
    intro h
    have hv_mem : v ∈ ({0} : Set H) := by rw [← hdomA_eq, h]; exact Set.mem_univ v
    exact hv (Set.mem_singleton_iff.mp hv_mem)
  have hdomB_eq : effectiveDomain B = Set.univ := effectiveDomain_ofFun id
  have hAB : IsMaximalMonotone (opAdd A B) :=
    hA.opAdd_of_effectiveDomain_eq_univ_or hB (Or.inr hdomB_eq)
  have hdomAB_eq : effectiveDomain (opAdd A B) = ({0} : Set H) := by
    rw [effectiveDomain_opAdd, hdomA_eq, hdomB_eq, Set.inter_univ]
  refine ⟨A, B, hA, hB, hdomA_ne, hdomB_eq, hAB, ?_, ?_⟩
  · rw [hdomAB_eq]; exact Set.singleton_nonempty 0
  · rw [hdomAB_eq]; rwa [← hdomA_eq]

private lemma finTwo_inner_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma finTwo_norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
  have h := finTwo_inner_eq x x
  rw [real_inner_self_eq_norm_sq] at h
  linarith

private lemma mem_tangentDisk_iff (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.closedBall (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then c else 0)) 1 ↔
      (x.ofLp 0 - c) ^ 2 + (x.ofLp 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    finTwo_norm_sq_eq]
  simp

private lemma tangentDisk_normal_snd_eq_zero {c : ℝ} (hc : c ^ 2 = 1)
    {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ VariationalAnalysis.convexNormalCone
      (Metric.closedBall (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then c else 0)) 1) 0) :
    u.ofLp 1 = 0 := by
  by_contra hu₁
  let t : ℝ := min 1 (|u.ofLp 1| / (2 * (|u.ofLp 0| + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (abs_pos.mpr hu₁) (by positivity))
  have ht_le : t ≤ 1 := min_le_left _ _
  let sgn : ℝ := if 0 ≤ u.ofLp 1 then t else -t
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then c * t ^ 2 else sgn)
  have hy_D :
      y ∈ Metric.closedBall (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then c else 0)) 1 := by
    rw [mem_tangentDisk_iff]
    have hsgn_sq : sgn ^ 2 = t ^ 2 := by
      dsimp only [sgn]; split_ifs <;> ring
    have hy0 : y.ofLp 0 = c * t ^ 2 := by simp [y]
    have hy1 : y.ofLp 1 = sgn := by simp [y]
    rw [hy0, hy1, hsgn_sq]
    have hexp : (c * t ^ 2 - c) ^ 2 + t ^ 2 = c ^ 2 * (t ^ 2 - 1) ^ 2 + t ^ 2 := by ring
    rw [hexp, hc, one_mul]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hrem : 0 ≤ t ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
    nlinarith
  have hineq := hu.2 y hy_D
  rw [sub_zero, finTwo_inner_eq] at hineq
  have hy0 : y.ofLp 0 = c * t ^ 2 := by simp [y]
  have hy1 : y.ofLp 1 = sgn := by simp [y]
  rw [hy0, hy1] at hineq
  have husgn : u.ofLp 1 * sgn = t * |u.ofLp 1| := by
    dsimp only [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have ht_bd : t ≤ |u.ofLp 1| / (2 * (|u.ofLp 0| + 1)) := min_le_right _ _
  have hmul_bd : t * |u.ofLp 0| ≤ |u.ofLp 1| / 2 := by
    calc t * |u.ofLp 0|
        ≤ (|u.ofLp 1| / (2 * (|u.ofLp 0| + 1))) * |u.ofLp 0| :=
          mul_le_mul_of_nonneg_right ht_bd (abs_nonneg _)
      _ ≤ (|u.ofLp 1| / (2 * (|u.ofLp 0| + 1))) * (|u.ofLp 0| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |u.ofLp 1| / 2 := by
          have hne : |u.ofLp 0| + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hneg_bd : -(t * (|u.ofLp 1| / 2)) ≤ u.ofLp 0 * (c * t ^ 2) := by
    have h1 : t ^ 2 * |u.ofLp 0| ≤ t * (|u.ofLp 1| / 2) := by
      calc t ^ 2 * |u.ofLp 0| = t * (t * |u.ofLp 0|) := by ring
        _ ≤ t * (|u.ofLp 1| / 2) := mul_le_mul_of_nonneg_left hmul_bd ht_pos.le
    have h2 : |u.ofLp 0 * (c * t ^ 2)| ≤ t * (|u.ofLp 1| / 2) := by
      rw [abs_mul, abs_mul]
      have h_abs_c : |c| = 1 := by
        have hsq : |c| ^ 2 = 1 ^ 2 := by rw [sq_abs, hc, one_pow]
        exact (sq_eq_sq₀ (abs_nonneg c) zero_le_one).mp hsq
      rw [h_abs_c, one_mul, abs_of_nonneg (sq_nonneg t), mul_comm]
      exact h1
    exact (abs_le.mp h2).1
  have hpos_inner : 0 < u.ofLp 0 * (c * t ^ 2) + u.ofLp 1 * sgn := by
    rw [husgn]
    nlinarith [abs_pos.mpr hu₁]
  linarith

/-- Sharpness witness for Rockafellar's full-domain hypothesis: on `EuclideanSpace ℝ (Fin 2)`, the
normal cones $N_{D_1}$ and $N_{D_2}$ of the two externally tangent unit disks
$D_1 = \overline{B}((-1, 0), 1)$ and $D_2 = \overline{B}((1, 0), 1)$ are both maximally monotone
with $D_1 \cap D_2 = \{0\}$, neither has full domain, and $N_{D_1} + N_{D_2}$ is monotone with
nonempty domain $\{0\}$ yet fails maximal monotonicity at $(0, (0, 1))$. -/
theorem exists_isMaximalMonotone_opAdd_not_isMaximalMonotone :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        effectiveDomain A ≠ Set.univ ∧ effectiveDomain B ≠ Set.univ ∧
        (effectiveDomain (opAdd A B)).Nonempty ∧
        IsSetMonotone (opAdd A B) ∧ ¬ IsMaximalMonotone (opAdd A B) := by
  let H₂ := EuclideanSpace ℝ (Fin 2)
  let c₁ : H₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 0)
  let c₂ : H₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  let D₁ : Set H₂ := Metric.closedBall c₁ 1
  let D₂ : Set H₂ := Metric.closedBall c₂ 1
  let A : H₂ → Set H₂ := VariationalAnalysis.convexNormalCone D₁
  let B : H₂ → Set H₂ := VariationalAnalysis.convexNormalCone D₂
  have hA : IsMaximalMonotone A := isMaximalMonotone_convexNormalCone
    ⟨c₁, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall c₁ 1)
  have hB : IsMaximalMonotone B := isMaximalMonotone_convexNormalCone
    ⟨c₂, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall c₂ 1)
  have hc₁_not_D₂ : c₁ ∉ D₂ := by
    rw [mem_tangentDisk_iff]; norm_num [c₁]
  have hc₂_not_D₁ : c₂ ∉ D₁ := by
    rw [mem_tangentDisk_iff]; norm_num [c₂]
  have hdomA : effectiveDomain A = D₁ := by
    ext x
    rw [mem_effectiveDomain_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hx).1,
      fun hx ↦ ⟨0, VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hx, fun _ _ ↦ by simp⟩⟩⟩
  have hdomB : effectiveDomain B = D₂ := by
    ext x
    rw [mem_effectiveDomain_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ (VariationalAnalysis.mem_convexNormalCone_iff.mp hx).1,
      fun hx ↦ ⟨0, VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hx, fun _ _ ↦ by simp⟩⟩⟩
  have hdomA_ne : effectiveDomain A ≠ Set.univ := fun h ↦
    hc₂_not_D₁ (by rw [← hdomA, h]; exact Set.mem_univ c₂)
  have hdomB_ne : effectiveDomain B ≠ Set.univ := fun h ↦
    hc₁_not_D₂ (by rw [← hdomB, h]; exact Set.mem_univ c₁)
  have hD_inter : D₁ ∩ D₂ = ({0} : Set H₂) := by
    ext x
    dsimp only [D₁, D₂, c₁, c₂]
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_tangentDisk_iff] at h1 h2
      have hx₀ : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 1)]
      have hx₁ : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0)]
      ext i
      fin_cases i <;> simp [hx₀, hx₁]
    · rintro rfl
      rw [mem_tangentDisk_iff, mem_tangentDisk_iff]
      norm_num
  have hdomAB : effectiveDomain (opAdd A B) = ({0} : Set H₂) := by
    rw [effectiveDomain_opAdd, hdomA, hdomB, hD_inter]
  have hA_zero_snd : ∀ u ∈ A 0, u.ofLp 1 = 0 := fun _ hu ↦
    tangentDisk_normal_snd_eq_zero (c := -1) (by norm_num) hu
  have hB_zero_snd : ∀ v ∈ B 0, v.ofLp 1 = 0 := fun _ hv ↦
    tangentDisk_normal_snd_eq_zero (c := 1) (by norm_num) hv
  refine ⟨A, B, hA, hB, hdomA_ne, hdomB_ne, ?_, isSetMonotone_opAdd hA.1 hB.1, ?_⟩
  · rw [hdomAB]; exact Set.singleton_nonempty 0
  · intro hmax
    let e₁ : H₂ := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    have he₁_mem : e₁ ∈ opAdd A B 0 := by
      refine hmax.mem_of_monotone fun y v hv ↦ ?_
      have hy_dom : y ∈ effectiveDomain (opAdd A B) := mem_effectiveDomain_iff.mpr ⟨v, hv⟩
      rw [hdomAB, Set.mem_singleton_iff] at hy_dom
      subst hy_dom
      simp
    rw [mem_opAdd_iff] at he₁_mem
    obtain ⟨u, hu, v, hv, heq⟩ := he₁_mem
    have h1 : (u + v).ofLp 1 = u.ofLp 1 + v.ofLp 1 := rfl
    have hzero : (u + v).ofLp 1 = 0 := by rw [h1, hA_zero_snd u hu, hB_zero_snd v hv, add_zero]
    rw [heq] at hzero
    simp [e₁] at hzero

/-- Positive non-closed effective-domain witness for `convex_closure_effectiveDomain` and
`tendsto_resolvent_nhdsGT_zero_closure`: on $\mathbb{R}$, the operator
$A(x) = \{-x^{-1}\}$ for $x > 0$ and $\varnothing$ for $x \le 0$ is maximally monotone with
non-closed domain $(0, \infty)$ and convex domain closure $[0, \infty)$, and at $x = -1 \notin
[0, \infty)$, $J_{\gamma A}(-1) \to P_{[0, \infty)}(-1) = 0 \notin \mathrm{dom}(A)$ as
$\gamma \to 0^+$. -/
theorem exists_isMaximalMonotone_not_isClosed_effectiveDomain_tendsto_resolvent :
    ∃ A : ℝ → Set ℝ,
      IsMaximalMonotone A ∧ ¬ IsClosed (effectiveDomain A) ∧
        Convex ℝ (closure (effectiveDomain A)) ∧
        ∃ x : ℝ, x ∉ closure (effectiveDomain A) ∧
          Metric.nearestPointProj (closure (effectiveDomain A)) x ∉ effectiveDomain A ∧
          Tendsto (fun γ ↦ resolvent A γ x) (𝓝[>] (0 : ℝ))
            (𝓝 (Metric.nearestPointProj (closure (effectiveDomain A)) x)) := by
  classical
  let A : ℝ → Set ℝ := fun x ↦ if 0 < x then {-x⁻¹} else ∅
  have hmono : IsSetMonotone A := by
    intro x y u v hu hv
    by_cases hx : 0 < x <;> by_cases hy : 0 < y <;> simp only [A, hx, hy, ↓reduceIte,
      Set.mem_singleton_iff, Set.mem_empty_iff_false] at hu hv
    subst hu; subst hv
    rw [RCLike.inner_apply, conj_trivial, mul_comm,
      show (-x⁻¹ - -y⁻¹) = (x - y) * (x * y)⁻¹ by field_simp; ring, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (mul_pos hx hy).le)
  have hmax : IsMaximalMonotone A := by
    refine hmono.isMaximalMonotone_of_surjective_id_add fun y ↦ ?_
    let s : ℝ := Real.sqrt (y ^ 2 + 4)
    have hy_lt_s : |y| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
    let x : ℝ := (y + s) / 2
    have hx_pos : 0 < x := by
      have h1 : -y ≤ |y| := neg_le_abs y
      dsimp only [x]; linarith
    refine ⟨x, ?_⟩
    simp only [A, hx_pos, ↓reduceIte, Set.mem_singleton_iff]
    have hs_sq : s ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
    have hprod : x * (y - x) = -1 := by
      dsimp only [x]
      linarith
    have hx_ne : x ≠ 0 := hx_pos.ne'
    calc y - x = (x * (y - x)) / x := by field_simp [hx_ne]
      _ = -1 / x := by rw [hprod]
      _ = -x⁻¹ := by ring
  have hdom : effectiveDomain A = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [mem_effectiveDomain_iff, A, Set.mem_Ioi]
    by_cases hx : 0 < x <;> simp [hx]
  have hnot_closed : ¬ IsClosed (effectiveDomain A) := by
    rw [hdom]
    intro hc
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
    rw [hc.closure_eq, Set.mem_Ioi] at h0
    exact lt_irrefl 0 h0
  have hconv : Convex ℝ (closure (effectiveDomain A)) := hmax.convex_closure_effectiveDomain
  have hcl : closure (effectiveDomain A) = Set.Ici (0 : ℝ) := by
    rw [hdom, closure_Ioi]
  have hproj : Metric.nearestPointProj (closure (effectiveDomain A)) (-1) = 0 := by
    rw [hcl]
    have hmem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hnorm : (-1 : ℝ) - 0 ∈ VariationalAnalysis.convexNormalCone (Set.Ici (0 : ℝ)) 0 := by
      refine ⟨hmem, fun z hz ↦ ?_⟩
      rw [Set.mem_Ici] at hz
      rw [sub_zero, RCLike.inner_apply, conj_trivial]
      linarith
    simpa using (VariationalAnalysis.mem_convexNormalCone_iff_proj_eq
      ⟨0, hmem⟩ isClosed_Ici (convex_Ici 0) hmem).mp hnorm
  refine ⟨A, hmax, hnot_closed, hconv, -1, ?_, ?_, hmax.tendsto_resolvent_nhdsGT_zero_closure (-1)⟩
  · rw [hcl, Set.mem_Ici]; norm_num
  · rw [hproj, hdom, Set.mem_Ioi]; norm_num

/-- Sharpness witness showing maximal monotonicity is essential for domain-closure convexity: on
any nontrivial real inner product space $H$, the two-point operator $A(x) = \{0\}$ on $\{0, v\}$
($v \neq 0$) and $\varnothing$ elsewhere has nonempty graph and is monotone, yet fails maximal
monotonicity and has nonconvex domain closure $\{0, v\}$. -/
theorem exists_isSetMonotone_not_convex_closure_effectiveDomain (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H,
      (graph A).Nonempty ∧ IsSetMonotone A ∧ ¬ IsMaximalMonotone A ∧
        ¬ Convex ℝ (closure (effectiveDomain A)) := by
  classical
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let A : H → Set H := fun x ↦ if x = 0 ∨ x = v then {0} else ∅
  have hne : (graph A).Nonempty := ⟨(0, 0), mem_graph_iff.mpr (by simp [A])⟩
  have hmono : IsSetMonotone A := by
    intro x y u w hu hw
    by_cases hx : x = 0 ∨ x = v <;> by_cases hy : y = 0 ∨ y = v <;>
      simp only [A, hx, hy, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hu hw
    subst hu; subst hw; simp
  have hdom : effectiveDomain A = ({0, v} : Set H) := by
    ext x
    simp only [mem_effectiveDomain_iff, A, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hx : x = 0 ∨ x = v <;> simp [hx]
  have hcl : closure (effectiveDomain A) = ({0, v} : Set H) := by
    rw [hdom]
    exact (isClosed_singleton.union isClosed_singleton).closure_eq
  have hnot_conv : ¬ Convex ℝ (closure (effectiveDomain A)) := by
    intro hc
    rw [hcl] at hc
    have hmid : (1 / 2 : ℝ) • (0 : H) + (1 / 2 : ℝ) • v ∈ ({0, v} : Set H) :=
      hc (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    rw [smul_zero, zero_add, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
    rcases hmid with h0 | hv_eq
    · have hmul := congrArg (fun z : H ↦ (2 : ℝ) • z) h0
      rw [smul_smul, smul_zero] at hmul
      norm_num at hmul
      exact hv hmul
    · have hsub : ((1 / 2 : ℝ) - 1) • v = 0 := by
        rw [sub_smul, one_smul, hv_eq, sub_self]
      have h0 : v = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact hv h0
  have hnot_max : ¬ IsMaximalMonotone A := by
    intro hmax
    have hmem : (0 : H) ∈ A ((1 / 2 : ℝ) • v) := by
      refine hmax.mem_of_monotone fun y w hw ↦ ?_
      by_cases hy : y = 0 ∨ y = v <;>
        simp only [A, hy, ↓reduceIte, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hw
      subst hw; simp
    have hin : (1 / 2 : ℝ) • v ∈ effectiveDomain A := mem_effectiveDomain_iff.mpr ⟨0, hmem⟩
    rw [hdom, Set.mem_insert_iff, Set.mem_singleton_iff] at hin
    rcases hin with h0 | hv_eq
    · have h0' : v = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
      exact hv h0'
    · have hsub : ((1 / 2 : ℝ) - 1) • v = 0 := by
        rw [sub_smul, one_smul, hv_eq, sub_self]
      have h0' : v = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact hv h0'
  exact ⟨A, hne, hmono, hnot_max, hnot_conv⟩

end Witnesses

end MonotoneOperator
