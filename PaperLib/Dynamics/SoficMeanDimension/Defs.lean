module

public import PaperLib.Dynamics.Amenable.Widim
public import PaperLib.GroupTheory.Sofic.Permanence
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin

/-!
# Sequential Sofic Approximations, Product Metrics, and Sofic Mean Dimension

This module formalizes sequential sofic approximations $\Sigma = \{\sigma_i : G \to
\mathrm{Sym}(d_i)\}_{i \in \mathbb{N}}$ of discrete groups, proves automatic degree divergence
$d_i \to \infty$ for infinite groups, establishes existence of sequential sofic approximations for
countable sofic (hence countable amenable) groups alongside an explicit cyclic-shift witness on
`Multiplicative ℤ`, develops the normalized $\ell^2$ and $\ell^\infty$ product metrics $\rho_2$ and
$\rho_\infty$ on `Fin d → K` with topological compatibility and comparison bounds, defines extended
Gromov width dimension `Dynamics.widimWithBot` in `WithBot ℕ∞` and approximate orbit spaces
`Dynamics.soficMapSet`, and defines Hanfeng Li's sofic mean dimension `Dynamics.soficMeanDim` in
`WithBot ℝ≥0∞` together with its independence from the choice of compatible metric on compact
spaces.

## Main declarations

- `Group.IsSoficApproxSeq`, `Group.isSoficApproxSeq_iff_normHammingDist`,
  `Group.tendsto_atTop_of_sofic_hom_sep`, `Group.isSoficApproxSeq_of_infinite`,
  `Group.IsSoficApproxSeq.isSofic`, `Group.IsSofic.exists_isSoficApproxSeq`,
  `Group.isSofic_iff_exists_isSoficApproxSeq`, `Group.exists_isSoficApproxSeq_of_hasFoelnerSets`,
  `Group.exists_isSoficApproxSeq_of_amenable`, `Group.multiplicativeIntSoficApprox`,
  `Group.isSoficApproxSeq_multiplicativeInt`: sequential sofic approximations, normalized Hamming
  characterization, automatic degree divergence for infinite groups, equivalence with
  `Group.IsSofic` on countable groups, amenable existence, and explicit cyclic witness on
  `Multiplicative ℤ`.
- `Dynamics.prodDistL2`, `Dynamics.prodDistInfty`,
  `Dynamics.div_sqrt_mul_prodDistInfty_le_prodDistL2`, `Dynamics.prodDistL2_le_prodDistInfty`,
  `TopologicalSpace.IsCompatibleMetric.prodDistInfty`,
  `TopologicalSpace.IsCompatibleMetric.prodDistL2`: normalized $\ell^2$ and $\ell^\infty$ product
  metrics on `Fin d → K`, permutation invariance, Minkowski triangle inequality, comparison bounds,
  and topological compatibility.
- `Dynamics.widimWithBot`, `Dynamics.widimWithBot_of_isEmpty`, `Dynamics.widimWithBot_eq_coe`,
  `Dynamics.widimWithBot_anti`, `Dynamics.widimWithBot_le_of_distanceIncreasing`,
  `Dynamics.widimWithBot_le_of_lt_imp_lt`, `Dynamics.iSup_widimWithBot_eq_coveringDim`,
  `Dynamics.tendsto_widimWithBot_nhdsGT_zero`: extended Gromov width dimension in `WithBot ℕ∞` and
  small-scale recovery of covering dimension without nonemptiness assumptions.
- `Dynamics.soficMapSet`, `Dynamics.isClosed_soficMapSet`, `Dynamics.isCompact_soficMapSet`,
  `Dynamics.divNatWithBot`, `Dynamics.soficMeanDimWith`, `Dynamics.soficMeanDimWith_congr`,
  `Dynamics.soficMeanDim`, `Dynamics.soficMeanDim_eq_soficMeanDimWith`,
  `Dynamics.soficMeanDim_of_isEmpty`, `Dynamics.soficMeanDim_of_unique`: approximate orbit spaces,
  compactness, metric-dependent and intrinsic sofic mean dimension, metric independence, and empty
  and singleton evaluations.

## References

* Lei Jin, Yixiao Qiao, *Mean dimension of product spaces: a fundamental formula*,
  arXiv:2102.10358 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal Topology

universe u v

/-! ### 1. Sequential sofic approximations -/

namespace Group

section SoficApproxSeq

/-- A degree sequence `d : ℕ → ℕ` and family of maps `σ : ∀ i, G → Equiv.Perm (Fin (d i))` form a
*sequential sofic approximation* for `G` if every `d i` is positive, the fraction of coordinates on
which `σ i (s * t)` agrees with `σ i s * σ i t` tends to `1` for all `s, t : G`, the fraction of
coordinates on which `σ i s` disagrees with `σ i t` tends to `1` for all `s ≠ t`, and `d i → ∞`. -/
def IsSoficApproxSeq {G : Type*} [Group G] (d : ℕ → ℕ)
    (σ : ∀ i, G → Equiv.Perm (Fin (d i))) : Prop :=
  (∀ i, 0 < d i) ∧
    (∀ s t : G, Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
    (∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i s k ≠ σ i t k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
    Tendsto d atTop atTop

/-- Definitional unfolding of `Group.IsSoficApproxSeq`. -/
theorem isSoficApproxSeq_def {G : Type*} [Group G] (d : ℕ → ℕ)
    (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    IsSoficApproxSeq d σ = ((∀ i, 0 < d i) ∧
      (∀ s t : G, Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
      (∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i s k ≠ σ i t k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
      Tendsto d atTop atTop) := rfl

@[simp, grind =]
theorem isSoficApproxSeq_iff {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} :
    IsSoficApproxSeq d σ ↔ (∀ i, 0 < d i) ∧
      (∀ s t : G, Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
      (∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i s k ≠ σ i t k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) ∧
      Tendsto d atTop atTop := Iff.rfl

theorem IsSoficApproxSeq.pos {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) (i : ℕ) : 0 < d i := h.1 i

theorem IsSoficApproxSeq.tendsto_deg {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) :
    Tendsto d atTop atTop := h.2.2.2

private lemma card_filter_eq_div_eq_one_sub_normHammingDist {n : ℕ} (hn : 0 < n)
    (α β : Equiv.Perm (Fin n)) :
    (((Finset.univ.filter fun k : Fin n ↦ α k = β k).card : ℕ) : ℝ) / (n : ℝ) =
      1 - α.normHammingDist β := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpart : ((Finset.univ.filter fun k : Fin n ↦ α k = β k).card : ℝ) +
      ((Finset.univ.filter fun k : Fin n ↦ α k ≠ β k).card : ℝ) = (n : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (fun k : Fin n ↦ α k = β k) (s := Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h; exact_mod_cast h
  rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]; field_simp [hn0]; linarith

private lemma tendsto_sum_zero_atTop {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ x ∈ S, Tendsto (f x) atTop (𝓝 0)) :
    Tendsto (fun i ↦ ∑ x ∈ S, f x i) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Characterization of `Group.IsSoficApproxSeq` in terms of `Equiv.Perm.normHammingDist`. -/
theorem isSoficApproxSeq_iff_normHammingDist {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} :
    IsSoficApproxSeq d σ ↔ (∀ i, 0 < d i) ∧
      (∀ s t : G, Tendsto (fun i ↦ (σ i (s * t)).normHammingDist (σ i s * σ i t)) atTop (𝓝 0)) ∧
      (∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (σ i s).normHammingDist (σ i t)) atTop (𝓝 1)) ∧
      Tendsto d atTop atTop := by
  refine ⟨fun ⟨hd, hmul, hsep, hdeg⟩ ↦ ⟨hd, fun s t ↦ ?_, fun s t hst ↦ ?_, hdeg⟩,
    fun ⟨hd, hmul, hsep, hdeg⟩ ↦ ⟨hd, fun s t ↦ ?_, fun s t hst ↦ ?_, hdeg⟩⟩
  · rw [show (fun i ↦ (σ i (s * t)).normHammingDist (σ i s * σ i t)) =
      fun i ↦ 1 - (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ) from
      funext fun i ↦ by rw [card_filter_eq_div_eq_one_sub_normHammingDist (hd i)]; ring]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hmul s t)
  · rw [show (fun i ↦ (σ i s).normHammingDist (σ i t)) = _ from funext fun i ↦ by
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]]; exact hsep hst
  · rw [show (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ)) =
      fun i ↦ 1 - (σ i (s * t)).normHammingDist (σ i s * σ i t) from
      funext fun i ↦ card_filter_eq_div_eq_one_sub_normHammingDist (hd i) _ _]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hmul s t)
  · exact (hsep hst).congr fun i ↦ by
      rw [Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]

/-- Along a sequential sofic approximation, $d_H(\sigma_i(s t), \sigma_i(s)\sigma_i(t)) \to 0$. -/
theorem IsSoficApproxSeq.tendsto_normHammingDist_mul {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) (s t : G) :
    Tendsto (fun i ↦ (σ i (s * t)).normHammingDist (σ i s * σ i t)) atTop (𝓝 0) :=
  (isSoficApproxSeq_iff_normHammingDist.mp h).2.1 s t

/-- Along a sequential sofic approximation, $d_H(\sigma_i(s), \sigma_i(t)) \to 1$ for $s \ne t$. -/
theorem IsSoficApproxSeq.tendsto_normHammingDist_ne {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) {s t : G} (hst : s ≠ t) :
    Tendsto (fun i ↦ (σ i s).normHammingDist (σ i t)) atTop (𝓝 1) :=
  (isSoficApproxSeq_iff_normHammingDist.mp h).2.2.1 hst

/-- Along a sequential sofic approximation, $d_H(\sigma_i(1), 1) \to 0$ holds automatically. -/
theorem IsSoficApproxSeq.tendsto_normHammingDist_one {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) :
    Tendsto (fun i ↦ (σ i 1).normHammingDist 1) atTop (𝓝 0) := by
  have h11 := h.tendsto_normHammingDist_mul 1 1
  rwa [show (fun i ↦ (σ i (1 * 1)).normHammingDist (σ i 1 * σ i 1)) =
    fun i ↦ (σ i 1).normHammingDist 1 from funext fun i ↦ by
      rw [mul_one]
      have hm := Equiv.Perm.normHammingDist_mul_left (σ i 1) 1 (σ i 1)
      rwa [mul_one, Equiv.Perm.normHammingDist_comm (1 : Equiv.Perm (Fin (d i))) (σ i 1)] at hm]
    at h11

/-- Along a sequential sofic approximation, $\mathrm{Tr}(\sigma_i(g)) \to 0$ for every $g \ne 1$. -/
theorem IsSoficApproxSeq.tendsto_permTrace_ne_one {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) {g : G} (hg : g ≠ 1) :
    Tendsto (fun i ↦ (σ i g).permTrace) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ Equiv.Perm.permTrace_nonneg _) (fun i ↦ ?_)
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (h.tendsto_normHammingDist_ne hg)).add h.tendsto_normHammingDist_one)
  rw [Equiv.Perm.permTrace_def]
  have htri := Equiv.Perm.normHammingDist_triangle (σ i g) 1 (σ i 1)
  have hcomm := Equiv.Perm.normHammingDist_comm (1 : Equiv.Perm (Fin (d i))) (σ i 1)
  linarith

/-- Any group admitting a sequential sofic approximation is sofic (`Group.IsSofic`). -/
theorem IsSoficApproxSeq.isSofic {G : Type*} [Group G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (h : IsSoficApproxSeq d σ) : Group.IsSofic G := by
  classical
  rw [Group.isSofic_iff]
  intro F ε hε
  let τ : ∀ i, G → Equiv.Perm (Fin (d i)) := fun i g ↦ if g = 1 then 1 else σ i g
  have hτ_dist : ∀ i g, (τ i g).normHammingDist (σ i g) ≤ (σ i 1).normHammingDist 1 := fun i g ↦ by
    dsimp [τ]; split_ifs with hg
    · subst hg; rw [Equiv.Perm.normHammingDist_comm]
    · rw [Equiv.Perm.normHammingDist_self]; exact Equiv.Perm.normHammingDist_nonneg _ _
  have h1 : ∀ᶠ i in atTop, (σ i 1).normHammingDist 1 < ε / 4 :=
    h.tendsto_normHammingDist_one.eventually (gt_mem_nhds (by positivity))
  have hmul_ev : ∀ p ∈ F ×ˢ F, ∀ᶠ i in atTop,
      (σ i (p.1 * p.2)).normHammingDist (σ i p.1 * σ i p.2) < ε / 4 := fun p _ ↦
    (h.tendsto_normHammingDist_mul p.1 p.2).eventually (gt_mem_nhds (by positivity))
  have hfree_ev : ∀ g ∈ F.filter (· ≠ (1 : G)), ∀ᶠ i in atTop, (σ i g).permTrace < ε :=
    fun g hg ↦ (h.tendsto_permTrace_ne_one (Finset.mem_filter.mp hg).2).eventually (gt_mem_nhds hε)
  obtain ⟨i, hi1, himul, hifree⟩ :=
    (h1.and ((Filter.eventually_all_finset (F ×ˢ F)).mpr hmul_ev |>.and
      ((Filter.eventually_all_finset (F.filter (· ≠ (1 : G)))).mpr hfree_ev))).exists
  refine ⟨d i, τ i, (Group.isSoficApprox_iff_normHammingDist F ε (τ i)).mpr
    ⟨h.pos i, by simp [τ], fun g hg f hf ↦ ?_, fun g hg hne ↦ ?_⟩⟩
  · have hm := Equiv.Perm.normHammingDist_mul_le_add (τ i g) (τ i f) (σ i g) (σ i f)
    have hB : (σ i g * σ i f).normHammingDist (σ i (g * f)) < ε / 4 := by
      rw [Equiv.Perm.normHammingDist_comm]; exact himul (g, f) (Finset.mem_product.mpr ⟨hg, hf⟩)
    have htri1 := Equiv.Perm.normHammingDist_triangle (τ i g * τ i f) (σ i g * σ i f) (τ i (g * f))
    have htri2 := Equiv.Perm.normHammingDist_triangle (σ i g * σ i f) (σ i (g * f)) (τ i (g * f))
    have hcomm := Equiv.Perm.normHammingDist_comm (τ i (g * f)) (σ i (g * f))
    linarith [hτ_dist i g, hτ_dist i f, hτ_dist i (g * f)]
  · rw [show τ i g = σ i g from ite_eq_right_iff.mpr fun h0 ↦ (hne h0).elim]
    exact hifree g (Finset.mem_filter.mpr ⟨hg, hne⟩)

/-- **Automatic degree divergence for infinite groups**: if `G` is infinite, `0 < d i` for all `i`,
and `σ` satisfies asymptotic pairwise separation on `G`, then `d i → ∞` automatically. -/
theorem tendsto_atTop_of_sofic_hom_sep {G : Type*} [Infinite G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hd : ∀ i, 0 < d i)
    (hsep : ∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i s k ≠ σ i t k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) :
    Tendsto d atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq G (N + 1)
  have hpair : ∀ p ∈ S.offDiag, Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i p.1 k = σ i p.2 k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 0) := fun p hp ↦ by
    rw [show (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i p.1 k = σ i p.2 k).card : ℕ) : ℝ) / (d i : ℝ)) =
      fun i ↦ 1 - (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i p.1 k ≠ σ i p.2 k).card : ℕ) : ℝ) / (d i : ℝ) from funext fun i ↦ by
      rw [card_filter_eq_div_eq_one_sub_normHammingDist (hd i),
        Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hsep (Finset.mem_offDiag.mp hp).2.2)
  obtain ⟨i₀, hi₀⟩ := (tendsto_order.mp (tendsto_sum_zero_atTop S.offDiag hpair)).2 1 zero_lt_one
    |> eventually_atTop.mp
  refine ⟨i₀, fun i hi ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hcard_lt : Fintype.card (Fin (d i)) < Fintype.card ↥S := by
    rw [Fintype.card_fin, Fintype.card_coe, hS_card]; omega
  have hcov : (Finset.univ : Finset (Fin (d i))) ⊆
      S.offDiag.biUnion (fun p ↦ Finset.univ.filter fun k : Fin (d i) ↦ σ i p.1 k = σ i p.2 k) :=
    fun k _ ↦ by
      obtain ⟨s, t, hst, heq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun s : ↥S ↦ σ i s.val k) hcard_lt
      exact Finset.mem_biUnion.mpr ⟨(s.val, t.val),
        Finset.mem_offDiag.mpr ⟨s.property, t.property, fun h0 ↦ hst (Subtype.ext h0)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq⟩⟩
  have hd_le_nat : d i ≤ ∑ p ∈ S.offDiag,
      (Finset.univ.filter fun k : Fin (d i) ↦ σ i p.1 k = σ i p.2 k).card :=
    (by simp : d i = (Finset.univ : Finset (Fin (d i))).card).trans_le
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
  have hge_one : (1 : ℝ) ≤ ∑ p ∈ S.offDiag,
      (((Finset.univ.filter fun k : Fin (d i) ↦
        σ i p.1 k = σ i p.2 k).card : ℕ) : ℝ) / (d i : ℝ) := by
    rw [← Finset.sum_div, one_le_div (Nat.cast_pos.mpr (hd i))]; exact_mod_cast hd_le_nat
  exact (hi₀ i hi).not_ge hge_one

/-- On an infinite group `G`, positivity `0 < d i`, asymptotic multiplicativity, and asymptotic
separation suffice for `Group.IsSoficApproxSeq d σ` without separately assuming `d i → ∞`. -/
theorem isSoficApproxSeq_of_infinite {G : Type*} [Group G] [Infinite G] {d : ℕ → ℕ}
    {σ : ∀ i, G → Equiv.Perm (Fin (d i))} (hd : ∀ i, 0 < d i)
    (hmul : ∀ s t : G, Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i (s * t) k = (σ i s * σ i t) k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1))
    (hsep : ∀ ⦃s t : G⦄, s ≠ t → Tendsto (fun i ↦ (((Finset.univ.filter fun k : Fin (d i) ↦
      σ i s k ≠ σ i t k).card : ℕ) : ℝ) / (d i : ℝ)) atTop (𝓝 1)) :
    IsSoficApproxSeq d σ :=
  ⟨hd, hmul, hsep, tendsto_atTop_of_sofic_hom_sep hd hsep⟩

/-- **Sequential realization for countable sofic groups**: every countable sofic group admits a
sequential sofic approximation `(d, σ)` (including finite groups via degree amplification). -/
theorem IsSofic.exists_isSoficApproxSeq (G : Type*) [Group G] [Countable G] [hG : Group.IsSofic G] :
    ∃ (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))), IsSoficApproxSeq d σ := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let B : ℕ → Finset G := fun i ↦ (Finset.range (i + 1)).image e
  let F : ℕ → Finset G := fun i ↦ insert 1 (B i ∪ (B i).biUnion fun s ↦ (B i).image (s⁻¹ * ·))
  choose n₀ σ₀ hσ₀ using fun i : ℕ ↦
    hG.exists_isSoficApprox (F i) (by positivity : (0 : ℝ) < 1 / ((i : ℝ) + 1))
  let d : ℕ → ℕ := fun i ↦ n₀ i * (i + 1)
  let σ : ∀ i, G → Equiv.Perm (Fin (d i)) := fun i g ↦ Equiv.Perm.finAmplify (i + 1) (σ₀ i g)
  have hd : ∀ i, 0 < d i := fun i ↦ Nat.mul_pos (hσ₀ i).1 (Nat.succ_pos i)
  have hdeg : Tendsto d atTop atTop :=
    tendsto_atTop_mono (fun i ↦ by have hn : 1 ≤ n₀ i := (hσ₀ i).1; dsimp [d]; nlinarith)
      (tendsto_add_atTop_nat 1)
  refine ⟨d, σ, isSoficApproxSeq_iff_normHammingDist.mpr ⟨hd, fun s t ↦ ?_, fun s t hst ↦ ?_, hdeg⟩⟩
  · obtain ⟨is, rfl⟩ := he s; obtain ⟨it, rfl⟩ := he t
    refine squeeze_zero' (Eventually.of_forall fun i ↦ Equiv.Perm.normHammingDist_nonneg _ _)
      (eventually_atTop.mpr ⟨max is it, fun i hi ↦ ?_⟩) tendsto_one_div_add_atTop_nhds_zero_nat
    have hsF : e is ∈ F i := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))))
    have htF : e it ∈ F i := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))))
    dsimp [σ]
    rw [← Equiv.Perm.finAmplify_mul, Equiv.Perm.normHammingDist_finAmplify (Nat.succ_pos i),
      Equiv.Perm.normHammingDist_comm]
    exact ((hσ₀ i).normHammingDist_lt hsF htF).le
  · obtain ⟨is, rfl⟩ := he s; obtain ⟨it, rfl⟩ := he t
    have hlow : Tendsto (fun i : ℕ ↦ 1 - 2 * ((1 : ℝ) / ((i : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (eventually_atTop.mpr ⟨max is it, fun i hi ↦ ?_⟩)
      (Eventually.of_forall fun i ↦ Equiv.Perm.normHammingDist_le_one _ _)
    have hsB : e is ∈ B i := Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))
    have htB : e it ∈ B i := Finset.mem_image_of_mem e (Finset.mem_range.mpr (by omega))
    have hsF : e is ∈ F i := Finset.mem_insert_of_mem (Finset.mem_union_left _ hsB)
    let g : G := (e is)⁻¹ * e it
    have hgF : g ∈ F i := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e is, hsB, Finset.mem_image_of_mem _ htB⟩))
    have hmul_lt : (σ₀ i (e is) * σ₀ i g).normHammingDist (σ₀ i (e it)) < 1 / ((i : ℝ) + 1) := by
      simpa [g] using (hσ₀ i).normHammingDist_lt hsF hgF
    have htr_lt : (σ₀ i g).permTrace < 1 / ((i : ℝ) + 1) :=
      (hσ₀ i).2.2.2 g hgF fun h0 ↦ hst (inv_mul_eq_one.mp h0)
    have h1 : (σ₀ i (e is)).normHammingDist (σ₀ i (e is) * σ₀ i g) = 1 - (σ₀ i g).permTrace := by
      rw [Equiv.Perm.permTrace_def, sub_sub_cancel,
        ← Equiv.Perm.normHammingDist_mul_left (σ₀ i (e is)) (σ₀ i g) 1, mul_one,
        Equiv.Perm.normHammingDist_comm]
    have htri := Equiv.Perm.normHammingDist_triangle
      (σ₀ i (e is)) (σ₀ i (e it)) (σ₀ i (e is) * σ₀ i g)
    have hcomm := Equiv.Perm.normHammingDist_comm (σ₀ i (e it)) (σ₀ i (e is) * σ₀ i g)
    dsimp [σ]; rw [Equiv.Perm.normHammingDist_finAmplify (Nat.succ_pos i)]; linarith

/-- A countable group is sofic if and only if it admits a sequential sofic approximation. -/
theorem isSofic_iff_exists_isSoficApproxSeq (G : Type*) [Group G] [Countable G] :
    Group.IsSofic G ↔ ∃ (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))), IsSoficApproxSeq d σ :=
  ⟨fun h ↦ @IsSofic.exists_isSoficApproxSeq G _ _ h, fun ⟨_, _, h⟩ ↦ h.isSofic⟩

/-- Every countable group admitting Følner sets has a sequential sofic approximation. -/
theorem exists_isSoficApproxSeq_of_hasFoelnerSets {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) :
    ∃ (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))), IsSoficApproxSeq d σ :=
  have : Group.IsSofic G := Group.isSofic_of_hasFoelnerSets hG
  IsSofic.exists_isSoficApproxSeq G

/-- Every countable discrete amenable group has a sequential sofic approximation. -/
theorem exists_isSoficApproxSeq_of_amenable (G : Type*) [Group G] [Countable G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] [TauCeti.Amenable G] :
    ∃ (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))), IsSoficApproxSeq d σ :=
  have : Group.IsSofic G := Group.isSofic_of_amenable G
  IsSofic.exists_isSoficApproxSeq G

/-- Explicit cyclic shift model `Multiplicative ℤ → Equiv.Perm (Fin (i + 2))` given by integer
powers `(finRotate (i + 2)) ^ (Multiplicative.toAdd g)`. -/
def multiplicativeIntSoficApprox (i : ℕ) (g : Multiplicative ℤ) : Equiv.Perm (Fin (i + 2)) :=
  finRotate (i + 2) ^ Multiplicative.toAdd g

theorem multiplicativeIntSoficApprox_def (i : ℕ) (g : Multiplicative ℤ) :
    multiplicativeIntSoficApprox i g = finRotate (i + 2) ^ Multiplicative.toAdd g := rfl

private lemma finRotate_pow_val {m : ℕ} (r : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1) ^ r) x).val = (x.val + r) % (m + 1) := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    split_ifs with hlast
    · have hmod : (x.val + r) % (m + 1) = m := ih.symm.trans (congr_arg Fin.val hlast)
      have hdm := Nat.div_add_mod (x.val + r) (m + 1)
      rw [show x.val + (r + 1) = (m + 1) * ((x.val + r) / (m + 1) + 1) by
        rw [mul_add, mul_one]; omega, Nat.mul_mod_right]
    · have hmod : (x.val + r) % (m + 1) + 1 < m + 1 :=
        ih ▸ Nat.succ_lt_succ (Fin.val_lt_last hlast)
      rw [ih, ← Nat.add_assoc]
      rcases m with _ | m'
      · omega
      · calc (x.val + r) % (m' + 2) + 1
            = ((x.val + r) % (m' + 2) + 1 % (m' + 2)) % (m' + 2) := by
              rw [Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt hmod]
          _ = (x.val + r + 1) % (m' + 2) := (Nat.add_mod _ _ _).symm

/-- Explicit witness: `((i + 2), multiplicativeIntSoficApprox)` is a sequential sofic approximation
of `Multiplicative ℤ`. -/
theorem isSoficApproxSeq_multiplicativeInt :
    IsSoficApproxSeq (fun i ↦ i + 2) multiplicativeIntSoficApprox := by
  refine isSoficApproxSeq_iff_normHammingDist.mpr
    ⟨fun i ↦ by omega, fun s t ↦ ?_, fun s t hst ↦ ?_, tendsto_add_atTop_nat 2⟩
  · have hhom : ∀ i, multiplicativeIntSoficApprox i (s * t) =
        multiplicativeIntSoficApprox i s * multiplicativeIntSoficApprox i t := fun i ↦ by
      simp [multiplicativeIntSoficApprox_def, zpow_add]
    simp [hhom]
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨(Multiplicative.toAdd s - Multiplicative.toAdd t).natAbs, fun i hi ↦ ?_⟩)
    symm
    change (multiplicativeIntSoficApprox i s).normHammingDist (multiplicativeIntSoficApprox i t) = 1
    let z : ℤ := Multiplicative.toAdd s - Multiplicative.toAdd t
    let r : ℕ := z.natAbs
    have hr_pos : 0 < r :=
      Int.natAbs_pos.mpr (sub_ne_zero.mpr (Multiplicative.toAdd.injective.ne hst))
    have hr_lt : r < i + 2 := by dsimp [r]; omega
    have hdist_eq :
        (multiplicativeIntSoficApprox i s).normHammingDist (multiplicativeIntSoficApprox i t) =
          (finRotate (i + 2) ^ r).normHammingDist 1 := by
      dsimp [multiplicativeIntSoficApprox]
      rw [← Equiv.Perm.normHammingDist_mul_left (finRotate (i + 2) ^ (-Multiplicative.toAdd t)),
        ← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero,
        show -Multiplicative.toAdd t + Multiplicative.toAdd s = z by dsimp [z]; ring]
      rcases (Int.natAbs_eq z : z = (r : ℤ) ∨ z = -(r : ℤ)) with hz_pos | hz_neg
      · rw [hz_pos, zpow_natCast]
      · rw [hz_neg, zpow_neg, zpow_natCast, ← Equiv.Perm.normHammingDist_inv, inv_inv, inv_one]
    rw [hdist_eq, Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
    have hall : (Finset.univ.filter fun x : Fin (i + 2) ↦
        (finRotate (i + 2) ^ r) x ≠ (1 : Equiv.Perm (Fin (i + 2))) x) = Finset.univ :=
      Finset.filter_eq_self.mpr fun x _ heq ↦ by
        have hval : (x.val + r) % (i + 2) = x.val :=
          (finRotate_pow_val r x).symm.trans (congr_arg Fin.val heq)
        by_cases hsum : x.val + r < i + 2
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · conv_lhs at hval =>
            rw [show x.val + r = (x.val + r - (i + 2)) + (i + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    rw [hall, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr (by omega))]

/-- Non-tautology witness: the constant identity family `σ i g = 1` on `Multiplicative ℤ` fails
`Group.IsSoficApproxSeq`. -/
theorem not_isSoficApproxSeq_const_one :
    ¬ IsSoficApproxSeq (fun i ↦ i + 2)
      (fun i (_ : Multiplicative ℤ) ↦ (1 : Equiv.Perm (Fin (i + 2)))) := by
  intro h
  have hlim := h.tendsto_normHammingDist_ne
    (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ Multiplicative.ofAdd 0)
  simp only [Equiv.Perm.normHammingDist_self] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

end SoficApproxSeq

end Group

/-! ### 2. Normalized product metrics $\rho_2$ and $\rho_\infty$ on `Fin d → K` -/

namespace Dynamics

section ProductMetrics

variable {K : Type u}

/-- The normalized $\ell^2$ product distance
$\rho_2(x, y) = \sqrt{\frac{1}{d} \sum_{i \in \mathrm{Fin}\,d} \rho(x_i, y_i)^2}$ on `Fin d → K`
(equal to `0` when `d = 0`). -/
noncomputable def prodDistL2 (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) : ℝ :=
  √((1 / (d : ℝ)) * ∑ i : Fin d, (ρ (x i) (y i)) ^ 2)

theorem prodDistL2_def (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) :
    prodDistL2 ρ x y = √((1 / (d : ℝ)) * ∑ i : Fin d, (ρ (x i) (y i)) ^ 2) := rfl

/-- The $\ell^\infty$ product distance $\rho_\infty(x, y) = \max_{i \in \mathrm{Fin}\,d}
\rho(x_i, y_i)$ for `0 < d`, and `0` when `d = 0`. -/
noncomputable def prodDistInfty (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) : ℝ :=
  if hd : 0 < d then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ ρ (x i) (y i)
  else 0

theorem prodDistInfty_def (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) :
    prodDistInfty ρ x y = if hd : 0 < d then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ ρ (x i) (y i) else 0 := rfl

@[simp, grind =]
theorem prodDistL2_zero (ρ : K → K → ℝ) (x y : Fin 0 → K) : prodDistL2 ρ x y = 0 := by
  simp [prodDistL2_def]

@[simp, grind =]
theorem prodDistInfty_zero (ρ : K → K → ℝ) (x y : Fin 0 → K) : prodDistInfty ρ x y = 0 := by
  simp [prodDistInfty_def]

theorem prodDistInfty_eq_sup' (ρ : K → K → ℝ) {d : ℕ} (hd : 0 < d) (x y : Fin d → K) :
    prodDistInfty ρ x y =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun i ↦ ρ (x i) (y i) :=
  dite_eq_left_of_eq_true (eq_true hd)

theorem le_prodDistInfty (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) (i : Fin d) :
    ρ (x i) (y i) ≤ prodDistInfty ρ x y := by
  rw [prodDistInfty_eq_sup' ρ i.pos]
  exact Finset.le_sup' (fun j ↦ ρ (x j) (y j)) (Finset.mem_univ i)

theorem prodDistInfty_le_iff {ρ : K → K → ℝ} {d : ℕ} (hd : 0 < d) {x y : Fin d → K} {c : ℝ} :
    prodDistInfty ρ x y ≤ c ↔ ∀ i : Fin d, ρ (x i) (y i) ≤ c := by
  rw [prodDistInfty_eq_sup' ρ hd, Finset.sup'_le_iff]; simp

theorem prodDistInfty_lt_iff {ρ : K → K → ℝ} {d : ℕ} (hd : 0 < d) {x y : Fin d → K} {c : ℝ} :
    prodDistInfty ρ x y < c ↔ ∀ i : Fin d, ρ (x i) (y i) < c := by
  rw [prodDistInfty_eq_sup' ρ hd, Finset.sup'_lt_iff]; simp

theorem prodDistL2_nonneg (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) : 0 ≤ prodDistL2 ρ x y :=
  Real.sqrt_nonneg _

theorem sq_prodDistL2 (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) :
    (prodDistL2 ρ x y) ^ 2 = (1 / (d : ℝ)) * ∑ i : Fin d, (ρ (x i) (y i)) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem prodDistInfty_nonneg {ρ : K → K → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b) {d : ℕ}
    (x y : Fin d → K) : 0 ≤ prodDistInfty ρ x y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (h0 _ _).trans (le_prodDistInfty ρ x y ⟨0, hd⟩)

theorem prodDistL2_self {ρ : K → K → ℝ} (hself : ∀ a, ρ a a = 0) {d : ℕ} (x : Fin d → K) :
    prodDistL2 ρ x x = 0 := by simp [prodDistL2_def, hself]

theorem prodDistInfty_self {ρ : K → K → ℝ} (hself : ∀ a, ρ a a = 0) {d : ℕ} (x : Fin d → K) :
    prodDistInfty ρ x x = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact le_antisymm ((prodDistInfty_le_iff hd).mpr fun i ↦ (hself (x i)).le)
      ((hself (x ⟨0, hd⟩)).symm.le.trans (le_prodDistInfty ρ x x ⟨0, hd⟩))

theorem prodDistL2_comm {ρ : K → K → ℝ} (hcomm : ∀ a b, ρ a b = ρ b a) {d : ℕ}
    (x y : Fin d → K) : prodDistL2 ρ x y = prodDistL2 ρ y x := by simp only [prodDistL2_def, hcomm]

theorem prodDistInfty_comm {ρ : K → K → ℝ} (hcomm : ∀ a b, ρ a b = ρ b a) {d : ℕ}
    (x y : Fin d → K) : prodDistInfty ρ x y = prodDistInfty ρ y x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · simp only [prodDistInfty_eq_sup' ρ hd, hcomm]

/-- Permutation invariance of `Dynamics.prodDistL2` under `τ : Equiv.Perm (Fin d)`. -/
@[simp, grind =]
theorem prodDistL2_comp_perm (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K) (τ : Equiv.Perm (Fin d)) :
    prodDistL2 ρ (x ∘ τ) (y ∘ τ) = prodDistL2 ρ x y := by
  rw [prodDistL2_def, prodDistL2_def]; congr 2
  exact Equiv.sum_comp τ fun i ↦ (ρ (x i) (y i)) ^ 2

/-- Permutation invariance of `Dynamics.prodDistInfty` under `τ : Equiv.Perm (Fin d)`. -/
@[simp, grind =]
theorem prodDistInfty_comp_perm (ρ : K → K → ℝ) {d : ℕ} (x y : Fin d → K)
    (τ : Equiv.Perm (Fin d)) :
    prodDistInfty ρ (x ∘ τ) (y ∘ τ) = prodDistInfty ρ x y := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · refine le_antisymm ((prodDistInfty_le_iff hd).mpr fun i ↦ le_prodDistInfty ρ x y (τ i))
      ((prodDistInfty_le_iff hd).mpr fun i ↦ ?_)
    simpa using le_prodDistInfty ρ (x ∘ τ) (y ∘ τ) (τ⁻¹ i)

/-- Lower comparison bound $\frac{1}{\sqrt{d}}\,\rho_\infty(x, y) \le \rho_2(x, y)$ for `0 < d`
and nonnegative `ρ`. -/
theorem div_sqrt_mul_prodDistInfty_le_prodDistL2 {ρ : K → K → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b)
    {d : ℕ} (hd : 0 < d) (x y : Fin d → K) :
    (1 / √(d : ℝ)) * prodDistInfty ρ x y ≤ prodDistL2 ρ x y := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun i : Fin d ↦ ρ (x i) (y i))
  have hmax : prodDistInfty ρ x y = ρ (x i₀) (y i₀) := (prodDistInfty_eq_sup' ρ hd x y).trans hi₀
  have hle_sum : (ρ (x i₀) (y i₀)) ^ 2 ≤ ∑ i : Fin d, (ρ (x i) (y i)) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (ρ (x i) (y i))) (Finset.mem_univ i₀)
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) (prodDistInfty_nonneg h0 x y)), prodDistL2_def]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← one_div, hmax]
  exact mul_le_mul_of_nonneg_left hle_sum (by positivity)

/-- Upper comparison bound $\rho_2(x, y) \le \rho_\infty(x, y)$ for `0 < d` and nonnegative `ρ`. -/
theorem prodDistL2_le_prodDistInfty {ρ : K → K → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b)
    {d : ℕ} (hd : 0 < d) (x y : Fin d → K) :
    prodDistL2 ρ x y ≤ prodDistInfty ρ x y := by
  rw [prodDistL2_def, ← Real.sqrt_sq (prodDistInfty_nonneg h0 x y)]
  refine Real.sqrt_le_sqrt ?_
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsum : ∑ i : Fin d, (ρ (x i) (y i)) ^ 2 ≤ (d : ℝ) * (prodDistInfty ρ x y) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (h0 _ _) (le_prodDistInfty ρ x y i) 2).trans_eq
      (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hd0])

/-- Minkowski triangle inequality for `Dynamics.prodDistL2` whenever `ρ` is nonnegative and
satisfies the triangle inequality. -/
theorem prodDistL2_triangle {ρ : K → K → ℝ} (h0 : ∀ a b, 0 ≤ ρ a b)
    (htri : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {d : ℕ} (x y z : Fin d → K) :
    prodDistL2 ρ x z ≤ prodDistL2 ρ x y + prodDistL2 ρ y z := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ρ (x i) (y i)
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ρ (y i) (z i)
  have hu : ‖u‖ = √(∑ i : Fin d, (ρ (x i) (y i)) ^ 2) := by
    simp [u, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ = √(∑ i : Fin d, (ρ (y i) (z i)) ^ 2) := by
    simp [v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have huv : ‖u + v‖ = √(∑ i : Fin d, (ρ (x i) (y i) + ρ (y i) (z i)) ^ 2) := by
    simp [u, v, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  have hmink : √(∑ i : Fin d, (ρ (x i) (z i)) ^ 2) ≤
      √(∑ i : Fin d, (ρ (x i) (y i)) ^ 2) + √(∑ i : Fin d, (ρ (y i) (z i)) ^ 2) := by
    calc √(∑ i : Fin d, (ρ (x i) (z i)) ^ 2)
        ≤ ‖u + v‖ := by
          rw [huv]; exact Real.sqrt_le_sqrt <| Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (h0 _ _) (htri (x i) (y i) (z i)) 2
      _ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
      _ = _ := by rw [hu, hv]
  have hsplit (a b : Fin d → K) :
      prodDistL2 ρ a b = √(1 / (d : ℝ)) * √(∑ i : Fin d, (ρ (a i) (b i)) ^ 2) :=
    Real.sqrt_mul (by positivity) _
  rw [hsplit x z, hsplit x y, hsplit y z, ← mul_add]
  exact mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)

/-- Triangle inequality for `Dynamics.prodDistInfty`. -/
theorem prodDistInfty_triangle {ρ : K → K → ℝ} (htri : ∀ a b c, ρ a c ≤ ρ a b + ρ b c)
    {d : ℕ} (x y z : Fin d → K) :
    prodDistInfty ρ x z ≤ prodDistInfty ρ x y + prodDistInfty ρ y z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (prodDistInfty_le_iff hd).mpr fun i ↦
      (htri (x i) (y i) (z i)).trans
        (add_le_add (le_prodDistInfty ρ x y i) (le_prodDistInfty ρ y z i))

end ProductMetrics

end Dynamics

namespace TopologicalSpace

section ProductMetricCompatibility

variable {K : Type u} [TopologicalSpace K]

/-- For `0 < d` and a compatible metric `ρ` on `K`, `Dynamics.prodDistInfty ρ` is a compatible
metric on `Fin d → K`. -/
theorem IsCompatibleMetric.prodDistInfty {ρ : K → K → ℝ} (hρ : IsCompatibleMetric ρ)
    {d : ℕ} (hd : 0 < d) : IsCompatibleMetric (Dynamics.prodDistInfty ρ (d := d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [show Dynamics.prodDistInfty ρ (d := d) =
    fun x y : Fin d → K ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ (x i) (y i) from
      funext fun x ↦ funext fun y ↦ Dynamics.prodDistInfty_eq_sup' ρ hd x y]
  exact IsCompatibleMetric.pi fun _ ↦ hρ

/-- For `0 < d` and a compatible metric `ρ` on `K`, `Dynamics.prodDistL2 ρ` is a compatible metric
on `Fin d → K`. -/
theorem IsCompatibleMetric.prodDistL2 {ρ : K → K → ℝ} (hρ : IsCompatibleMetric ρ)
    {d : ℕ} (hd : 0 < d) : IsCompatibleMetric (Dynamics.prodDistL2 ρ (d := d)) := by
  have hInf : IsCompatibleMetric (Dynamics.prodDistInfty ρ (d := d)) := hρ.prodDistInfty hd
  have hsd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine
    { nonneg := Dynamics.prodDistL2_nonneg ρ
      dist_self := Dynamics.prodDistL2_self hρ.dist_self
      dist_comm := Dynamics.prodDistL2_comm hρ.dist_comm
      dist_triangle := Dynamics.prodDistL2_triangle hρ.nonneg hρ.dist_triangle
      eq_of_dist_eq_zero := fun {x y} h0 ↦ by
        have hle := (Dynamics.div_sqrt_mul_prodDistInfty_le_prodDistL2 hρ.nonneg hd x y).trans_eq h0
        have hpos : (0 : ℝ) < 1 / √(d : ℝ) := by positivity
        exact hInf.eq_of_dist_eq_zero (le_antisymm (by nlinarith) (hInf.nonneg x y))
      isOpen_iff := fun s ↦ by
        rw [hInf.isOpen_iff s]
        refine ⟨fun hs x hx ↦ ?_, fun hs x hx ↦ ?_⟩
        · obtain ⟨r, hr, hsub⟩ := hs x hx
          refine ⟨r / √(d : ℝ), div_pos hr hsd_pos, fun y hy ↦ hsub y ?_⟩
          have hcmp := Dynamics.div_sqrt_mul_prodDistInfty_le_prodDistL2 hρ.nonneg hd y x
          rw [lt_div_iff₀ hsd_pos] at hy
          have := mul_le_mul_of_nonneg_right hcmp hsd_pos.le
          rw [mul_assoc, mul_comm (Dynamics.prodDistInfty ρ y x), ← mul_assoc,
            one_div_mul_cancel hsd_pos.ne', one_mul] at this
          exact this.trans_lt hy
        · obtain ⟨r, hr, hsub⟩ := hs x hx
          exact ⟨r, hr, fun y hy ↦
            hsub y ((Dynamics.prodDistL2_le_prodDistInfty hρ.nonneg hd y x).trans_lt hy)⟩ }

end ProductMetricCompatibility

end TopologicalSpace

/-! ### 3. Extended width dimension, approximate orbit spaces, and sofic mean dimension -/

namespace Dynamics

section WidimWithBot

/-- Extended Gromov width dimension $\mathrm{Widim}_\varepsilon(X, \rho) \in
\mathrm{WithBot}\,\mathbb{N}_\infty$, allowing empty compact metrizable targets $P$ so that
$\mathrm{Widim}_\varepsilon(\emptyset, \rho) = \bot$. -/
noncomputable def widimWithBot {X : Type u} [TopologicalSpace X]
    (ρ : X → X → ℝ) (ε : ℝ) : WithBot ℕ∞ :=
  sInf {dimP : WithBot ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (f : X → P),
    IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = dimP}

theorem widimWithBot_def {X : Type u} [TopologicalSpace X] (ρ : X → X → ℝ) (ε : ℝ) :
    widimWithBot ρ ε = sInf {dimP : WithBot ℕ∞ |
      ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
        (_ : TopologicalSpace.MetrizableSpace P) (f : X → P),
        IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = dimP} := rfl

/-- On an empty topological space, `Dynamics.widimWithBot ρ ε = ⊥`. -/
@[simp, grind =]
theorem widimWithBot_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (ρ : X → X → ℝ) (ε : ℝ) : widimWithBot ρ ε = ⊥ :=
  eq_bot_iff.mpr (sInf_le ⟨PEmpty, inferInstance, inferInstance, inferInstance,
    isEmptyElim, ⟨continuous_of_discreteTopology, fun x ↦ isEmptyElim x⟩,
    coveringDim_eq_bot_iff.mpr inferInstance⟩)

/-- On any nonempty topological space `X`, `Dynamics.widimWithBot ρ ε` equals the coercion of
`Dynamics.widimWith ρ ε` into `WithBot ℕ∞`. -/
@[simp, grind =]
theorem widimWithBot_eq_coe {X : Type u} [TopologicalSpace X] [Nonempty X]
    (ρ : X → X → ℝ) (ε : ℝ) : widimWithBot ρ ε = (widimWith ρ ε : WithBot ℕ∞) := by
  let S_eq : Set ℕ∞ := {d : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
    IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = (d : WithBot ℕ∞)}
  have hS_bot :
      {dimP : WithBot ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
        (_ : TopologicalSpace.MetrizableSpace P) (f : X → P),
        IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = dimP} = WithBot.some '' S_eq := by
    ext dimP
    refine ⟨fun ⟨P, tP, cP, mP, f, hf, hdim⟩ ↦ ?_,
      fun ⟨d, ⟨P, tP, cP, mP, _, f, hf, hd⟩, heq⟩ ↦ heq ▸ ⟨P, tP, cP, mP, f, hf, hd⟩⟩
    have hneP : Nonempty P := Nonempty.map f ‹Nonempty X›
    rcases hcov : @coveringDim P tP with _ | d
    · exact False.elim (((@coveringDim_eq_bot_iff P tP).mp hcov).false hneP.some)
    · exact ⟨d, ⟨P, tP, cP, mP, hneP, f, hf, hcov⟩, hcov.symm.trans hdim⟩
  rw [widimWithBot_def, hS_bot, widimWith_eq_sInf_eq]
  have hge : ((sInf S_eq : ℕ∞) : WithBot ℕ∞) ≤ sInf (WithBot.some '' S_eq) :=
    le_sInf fun _ ⟨d, hd, heq⟩ ↦ heq ▸ WithBot.coe_le_coe.mpr (sInf_le hd)
  refine le_antisymm ?_ hge
  have h0 : ((0 : ℕ∞) : WithBot ℕ∞) ≤ sInf (WithBot.some '' S_eq) :=
    (WithBot.coe_le_coe.mpr (zero_le : 0 ≤ sInf S_eq)).trans hge
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp
    fun hb ↦ (WithBot.bot_lt_coe (0 : ℕ∞)).not_ge (hb ▸ h0)
  rw [← hm]
  exact WithBot.coe_le_coe.mpr (le_sInf fun d hd ↦
    WithBot.coe_le_coe.mp (hm.le.trans (sInf_le ⟨d, hd, rfl⟩)))

/-- Scale antitonicity of `Dynamics.widimWithBot`. -/
theorem widimWithBot_anti {X : Type u} [TopologicalSpace X] {ρ : X → X → ℝ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : widimWithBot ρ ε₂ ≤ widimWithBot ρ ε₁ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, f, hf, hdim⟩ ↦ ⟨P, tP, cP, mP, f, hf.mono hε, hdim⟩

/-- Pullback monotonicity of `Dynamics.widimWithBot` along continuous maps satisfying
`ρY (g x) (g x') < ε₁ → ρX x x' < ε₂`. -/
theorem widimWithBot_le_of_lt_imp_lt {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {g : X → Y}
    (hg_cont : Continuous g) {ε₁ ε₂ : ℝ}
    (hlt : ∀ x x' : X, ρY (g x) (g x') < ε₁ → ρX x x' < ε₂) :
    widimWithBot ρX ε₂ ≤ widimWithBot ρY ε₁ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, f ∘ g, ⟨hf.1.comp hg_cont, fun x x' heq ↦ hlt x x' (hf.2 (g x) (g x') heq)⟩,
      hdim⟩

/-- Distance-nondecreasing pullback inequality for `Dynamics.widimWithBot` (valid for empty or
nonempty spaces `X, Y`). -/
theorem widimWithBot_le_of_distanceIncreasing {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {g : X → Y}
    (hg_cont : Continuous g) (hg_dist : ∀ x x' : X, ρX x x' ≤ ρY (g x) (g x')) {ε : ℝ} :
    widimWithBot ρX ε ≤ widimWithBot ρY ε :=
  widimWithBot_le_of_lt_imp_lt hg_cont fun x x' hlt ↦ (hg_dist x x').trans_lt hlt

/-- Supremum recovery $\sup_{\varepsilon > 0} \mathrm{Widim}_\varepsilon(X, \rho) = \dim(X)$ on any
compact topological space `X` (possibly empty) equipped with a compatible metric `ρ`. -/
theorem iSup_widimWithBot_eq_coveringDim {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    (⨆ (ε : ℝ) (_ : 0 < ε), widimWithBot ρ ε) = coveringDim X := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · rw [coveringDim_eq_bot_iff.mpr hempty]
    exact eq_bot_iff.mpr (iSup₂_le fun ε _ ↦ (widimWithBot_of_isEmpty ρ ε).le)
  · simp_rw [widimWithBot_eq_coe]; exact iSup_widimWith_eq_coveringDim hρ

/-- Small-scale convergence $\lim_{\varepsilon \to 0^+} \mathrm{Widim}_\varepsilon(X, \rho) =
\dim(X)$ on any compact topological space `X` (possibly empty) with compatible metric `ρ`. -/
theorem tendsto_widimWithBot_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    Tendsto (widimWithBot ρ) (𝓝[>] 0) (𝓝 (coveringDim X)) := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · rw [show widimWithBot ρ = fun _ ↦ ⊥ from funext fun ε ↦ widimWithBot_of_isEmpty ρ ε,
      coveringDim_eq_bot_iff.mpr hempty]
    exact tendsto_const_nhds
  · rw [show widimWithBot ρ = fun ε ↦ (widimWith ρ ε : WithBot ℕ∞) from
      funext fun ε ↦ widimWithBot_eq_coe ρ ε]
    exact tendsto_widimWith_nhdsGT_zero hρ

end WidimWithBot

section SoficMapSet

/-- The approximate orbit space $\mathrm{Map}(\rho, F, \delta, \sigma) =
\{\varphi : \mathrm{Fin}\,d \to X \mid \forall s \in F,\; \rho_2(\varphi \circ \sigma(s),
s \cdot \varphi) \le \delta\}$. -/
def soficMapSet (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ) (F : Finset G) (δ : ℝ)
    {d : ℕ} (σ : G → Equiv.Perm (Fin d)) : Set (Fin d → X) :=
  {φ : Fin d → X | ∀ s ∈ F, prodDistL2 ρ (φ ∘ σ s) (fun k ↦ s • φ k) ≤ δ}

theorem soficMapSet_def (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ) (F : Finset G)
    (δ : ℝ) {d : ℕ} (σ : G → Equiv.Perm (Fin d)) :
    soficMapSet G ρ F δ σ =
      {φ : Fin d → X | ∀ s ∈ F, prodDistL2 ρ (φ ∘ σ s) (fun k ↦ s • φ k) ≤ δ} := rfl

@[simp, grind =]
theorem mem_soficMapSet_iff {G X : Type*} [SMul G X] {ρ : X → X → ℝ} {F : Finset G} {δ : ℝ}
    {d : ℕ} {σ : G → Equiv.Perm (Fin d)} {φ : Fin d → X} :
    φ ∈ soficMapSet G ρ F δ σ ↔ ∀ s ∈ F, prodDistL2 ρ (φ ∘ σ s) (fun k ↦ s • φ k) ≤ δ :=
  Iff.rfl

@[simp, grind =]
theorem soficMapSet_empty (G : Type*) {X : Type*} [SMul G X] (ρ : X → X → ℝ) (δ : ℝ)
    {d : ℕ} (σ : G → Equiv.Perm (Fin d)) :
    soficMapSet G ρ ∅ δ σ = Set.univ := by ext φ; simp

/-- Antitonicity of `Dynamics.soficMapSet` in the finite subset `F : Finset G`. -/
theorem soficMapSet_antitone_finset {G X : Type*} [SMul G X] {ρ : X → X → ℝ}
    {F₁ F₂ : Finset G} (hF : F₁ ⊆ F₂) {δ : ℝ} {d : ℕ} {σ : G → Equiv.Perm (Fin d)} :
    soficMapSet G ρ F₂ δ σ ⊆ soficMapSet G ρ F₁ δ σ := fun _ hφ s hs ↦ hφ s (hF hs)

/-- Monotonicity of `Dynamics.soficMapSet` in the tolerance parameter `δ : ℝ`. -/
theorem soficMapSet_mono_delta {G X : Type*} [SMul G X] {ρ : X → X → ℝ} {F : Finset G}
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {d : ℕ} {σ : G → Equiv.Perm (Fin d)} :
    soficMapSet G ρ F δ₁ σ ⊆ soficMapSet G ρ F δ₂ σ := fun _ hφ s hs ↦ (hφ s hs).trans hδ

/-- Closedness of `Dynamics.soficMapSet` in `Fin d → X` whenever `G` acts by continuous maps and
`ρ` is jointly continuous on `X × X`. -/
theorem isClosed_soficMapSet (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {ρ : X → X → ℝ}
    (hρ : Continuous fun p : X × X ↦ ρ p.1 p.2) (F : Finset G) (δ : ℝ) {d : ℕ}
    (σ : G → Equiv.Perm (Fin d)) :
    IsClosed (soficMapSet G ρ F δ σ) := by
  rw [show soficMapSet G ρ F δ σ =
      ⋂ s ∈ F, {φ : Fin d → X | prodDistL2 ρ (φ ∘ σ s) (fun k ↦ s • φ k) ≤ δ} by ext φ; simp]
  refine isClosed_biInter fun s _ ↦ isClosed_le ?_ continuous_const
  refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_))
  have hk : Continuous fun φ : Fin d → X ↦ (φ (σ s k), s • φ k) :=
    (continuous_apply (σ s k)).prodMk ((continuous_const_smul s).comp (continuous_apply k))
  exact (hρ.comp hk).pow 2

/-- Compactness of `Dynamics.soficMapSet` on a compact space `X` with continuous `G`-action and
compatible metric `ρ`. -/
theorem isCompact_soficMapSet (G : Type*) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SMul G X] [ContinuousConstSMul G X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (F : Finset G) (δ : ℝ) {d : ℕ}
    (σ : G → Equiv.Perm (Fin d)) :
    IsCompact (soficMapSet G ρ F δ σ) :=
  (isClosed_soficMapSet G hρ.continuous F δ σ).isCompact

end SoficMapSet

end Dynamics

namespace TopologicalSpace

/-- For `0 < d` and a compatible metric `ρ` on `X`, the restriction of `Dynamics.prodDistInfty ρ`
to `Dynamics.soficMapSet G ρ F δ σ` is a compatible metric. -/
theorem IsCompatibleMetric.prodDistInfty_soficMapSet {G X : Type*} [SMul G X]
    [TopologicalSpace X] {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) (F : Finset G) (δ : ℝ)
    {d : ℕ} (hd : 0 < d) (σ : G → Equiv.Perm (Fin d)) :
    IsCompatibleMetric
      (fun a b : ↥(Dynamics.soficMapSet G ρ F δ σ) ↦ Dynamics.prodDistInfty ρ a.val b.val) :=
  (hρ.prodDistInfty hd).comap (ι := Subtype.val) Topology.IsEmbedding.subtypeVal

end TopologicalSpace

namespace Dynamics

section SoficMeanDim

/-- Divides an extended width dimension $w \in \mathrm{WithBot}\,\mathbb{N}_\infty$ by $d \in
\mathbb{N}$, mapping $\bot \mapsto \bot$ and $\uparrow m \mapsto \uparrow(m.\mathrm{toENNReal} /
d)$ in `WithBot ℝ≥0∞`. -/
noncomputable def divNatWithBot (w : WithBot ℕ∞) (d : ℕ) : WithBot ℝ≥0∞ :=
  w.map fun m ↦ m.toENNReal / (d : ℝ≥0∞)

theorem divNatWithBot_def (w : WithBot ℕ∞) (d : ℕ) :
    divNatWithBot w d = w.map fun m ↦ m.toENNReal / (d : ℝ≥0∞) := rfl

@[simp, grind =]
theorem divNatWithBot_bot (d : ℕ) : divNatWithBot ⊥ d = ⊥ := rfl

@[simp, grind =]
theorem divNatWithBot_coe (m : ℕ∞) (d : ℕ) :
    divNatWithBot (m : WithBot ℕ∞) d = ((m.toENNReal / (d : ℝ≥0∞)) : WithBot ℝ≥0∞) := rfl

theorem divNatWithBot_mono_left {w₁ w₂ : WithBot ℕ∞} (hw : w₁ ≤ w₂) (d : ℕ) :
    divNatWithBot w₁ d ≤ divNatWithBot w₂ d := by
  rcases w₁ with _ | m₁
  · exact bot_le
  · rcases w₂ with _ | m₂
    · exact absurd hw (not_le_of_gt (WithBot.bot_lt_coe m₁))
    · exact WithBot.coe_le_coe.mpr
        (ENNReal.div_le_div_right (ENat.toENNReal_mono (WithBot.coe_le_coe.mp hw)) _)

/-- Metric-dependent sofic mean dimension $\mathrm{mdim}_\Sigma(X, G; \rho) \in
\mathrm{WithBot}\,\mathbb{R}_{\ge 0\infty}$. -/
noncomputable def soficMeanDimWith (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) : WithBot ℝ≥0∞ :=
  ⨆ (ε : {e : ℝ // 0 < e}), ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
    Filter.limsup (fun i ↦ divNatWithBot
      (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.val
          (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val)
      (d i)) atTop

theorem soficMeanDimWith_def (G : Type*) {X : Type*} [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) (ρ : X → X → ℝ) :
    soficMeanDimWith G d σ ρ =
      ⨆ (ε : {e : ℝ // 0 < e}), ⨅ (F : Finset G) (δ : {r : ℝ // 0 < r}),
        Filter.limsup (fun i ↦ divNatWithBot
          (widimWithBot (fun a b : ↥(soficMapSet G ρ F δ.val
              (σ i)) ↦ prodDistInfty ρ a.val b.val) ε.val)
          (d i)) atTop := rfl

private lemma prodDistL2_le_of_compact_metric_bound {X : Type*} {ρ₁ ρ₂ : X → X → ℝ}
    (hρ₁_nn : ∀ x y, 0 ≤ ρ₁ x y) {M₁ : ℝ} (hM₁_one : 1 ≤ M₁)
    (hM₁_le : ∀ x y, ρ₁ x y ≤ M₁) {δ₁ η : ℝ} (hδ₁ : 0 < δ₁) (hη : 0 < η)
    (hη_imp : ∀ x y, ρ₂ x y < η → ρ₁ x y < δ₁ / √2) {m : ℕ} {u v : Fin m → X}
    (huv : prodDistL2 ρ₂ u v ≤ min η (η * δ₁ / (√2 * M₁))) :
    prodDistL2 ρ₁ u v ≤ δ₁ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hδ₁.le]
  · let A : Finset (Fin m) := Finset.univ.filter fun k ↦ ρ₂ (u k) (v k) < η
    let B : Finset (Fin m) := Finset.univ.filter fun k ↦ ¬ ρ₂ (u k) (v k) < η
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hM₁_pos : (0 : ℝ) < M₁ := zero_lt_one.trans_le hM₁_one
    have hsumA : ∑ k ∈ A, (ρ₁ (u k) (v k)) ^ 2 ≤ (m : ℝ) * (δ₁ ^ 2 / 2) := by
      calc ∑ k ∈ A, (ρ₁ (u k) (v k)) ^ 2
          ≤ ∑ _k ∈ A, (δ₁ / √2) ^ 2 := Finset.sum_le_sum fun k hk ↦
            pow_le_pow_left₀ (hρ₁_nn _ _) (hη_imp _ _ (Finset.mem_filter.mp hk).2).le 2
        _ = (A.card : ℝ) * (δ₁ ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (by norm_num)]
        _ ≤ (m : ℝ) * (δ₁ ^ 2 / 2) := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))) (by positivity)
    have hB_η : (B.card : ℝ) * η ^ 2 ≤ (m : ℝ) * (prodDistL2 ρ₂ u v) ^ 2 := by
      have h1 : (B.card : ℝ) * η ^ 2 ≤ ∑ k ∈ B, (ρ₂ (u k) (v k)) ^ 2 :=
        (by rw [Finset.sum_const, nsmul_eq_mul] : (B.card : ℝ) * η ^ 2 = ∑ _k ∈ B, η ^ 2).trans_le
          (Finset.sum_le_sum fun k hk ↦
            pow_le_pow_left₀ hη.le (not_lt.mp (Finset.mem_filter.mp hk).2) 2)
      have h2 : ∑ k ∈ B, (ρ₂ (u k) (v k)) ^ 2 ≤ ∑ k : Fin m, (ρ₂ (u k) (v k)) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg _
      have h3 : (m : ℝ) * (prodDistL2 ρ₂ u v) ^ 2 = ∑ k : Fin m, (ρ₂ (u k) (v k)) ^ 2 := by
        rw [sq_prodDistL2]; field_simp [hm_pos.ne']
      linarith
    have hsq : (prodDistL2 ρ₂ u v) ^ 2 ≤ η ^ 2 * δ₁ ^ 2 / (2 * M₁ ^ 2) :=
      (pow_le_pow_left₀ (prodDistL2_nonneg ρ₂ u v) (huv.trans (min_le_right _ _)) 2).trans_eq
        (by rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)])
    have hB_card : (B.card : ℝ) ≤ (m : ℝ) * δ₁ ^ 2 / (2 * M₁ ^ 2) :=
      le_of_mul_le_mul_right (hB_η.trans ((mul_le_mul_of_nonneg_left hsq hm_pos.le).trans_eq
        (by ring))) (sq_pos_of_pos hη)
    have hsumB : ∑ k ∈ B, (ρ₁ (u k) (v k)) ^ 2 ≤ (m : ℝ) * (δ₁ ^ 2 / 2) :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (hρ₁_nn _ _) (hM₁_le _ _) 2).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right hB_card (sq_nonneg M₁)).trans_eq
              (by field_simp [hM₁_pos.ne']))
    have htot : ∑ k : Fin m, (ρ₁ (u k) (v k)) ^ 2 ≤ (m : ℝ) * δ₁ ^ 2 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
        (fun k ↦ ρ₂ (u k) (v k) < η) (fun k ↦ (ρ₁ (u k) (v k)) ^ 2)
      dsimp [A, B] at hsumA hsumB; linarith
    rw [prodDistL2_def, ← Real.sqrt_sq hδ₁.le]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq
      (by field_simp [hm_pos.ne']))

/-- **Metric independence of sofic mean dimension**: on a compact space `X`, any two compatible
metrics `ρ₁` and `ρ₂` yield the same `Dynamics.soficMeanDimWith`. -/
theorem soficMeanDimWith_congr {G X : Type*} [SMul G X] [TopologicalSpace X] [CompactSpace X]
    {d : ℕ → ℕ} {σ : ∀ i, G → Equiv.Perm (Fin (d i))} {ρ₁ ρ₂ : X → X → ℝ}
    (hρ₁ : TopologicalSpace.IsCompatibleMetric ρ₁)
    (hρ₂ : TopologicalSpace.IsCompatibleMetric ρ₂) :
    soficMeanDimWith G d σ ρ₁ = soficMeanDimWith G d σ ρ₂ := by
  suffices hle : ∀ {r₁ r₂ : X → X → ℝ}, TopologicalSpace.IsCompatibleMetric r₁ →
      TopologicalSpace.IsCompatibleMetric r₂ →
      soficMeanDimWith G d σ r₂ ≤ soficMeanDimWith G d σ r₁ from
    le_antisymm (hle hρ₂ hρ₁) (hle hρ₁ hρ₂)
  intro r₁ r₂ hr₁ hr₂
  obtain ⟨M₁, hM₁_one, hM₁_le⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ x y : X, r₁ x y ≤ M₁ := by
    rcases isEmpty_or_nonempty X with hempty | hne
    · exact ⟨1, le_rfl, fun x ↦ isEmptyElim x⟩
    · obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × X))).bddAbove_image
        hr₁.continuous.continuousOn
      exact ⟨max B 1, le_max_right B 1, fun x y ↦
        (hB ⟨(x, y), mem_univ _, rfl⟩).trans (le_max_left B 1)⟩
  have hM₁_pos : (0 : ℝ) < M₁ := zero_lt_one.trans_le hM₁_one
  refine iSup_le fun ε₂ ↦ ?_
  obtain ⟨ε₁, hε₁, hε_imp⟩ := hr₂.exists_pos_forall_lt_of_compact hr₁ ε₂.property
  refine le_trans ?_ (le_iSup _ ⟨ε₁, hε₁⟩)
  refine le_iInf₂ fun F δ₁ ↦ ?_
  have hδ₁_pos : 0 < δ₁.val := δ₁.property
  obtain ⟨η, hη, hη_imp⟩ :=
    hr₁.exists_pos_forall_lt_of_compact hr₂ (by positivity : 0 < δ₁.val / √2)
  let δ₂ : ℝ := min η (η * δ₁.val / (√2 * M₁))
  have hδ₂_pos : 0 < δ₂ := lt_min hη (by positivity)
  have hsub : ∀ i, soficMapSet G r₂ F δ₂ (σ i) ⊆ soficMapSet G r₁ F δ₁.val (σ i) :=
    fun i φ hφ s hs ↦ prodDistL2_le_of_compact_metric_bound hr₁.nonneg hM₁_one hM₁_le hδ₁_pos hη
      hη_imp (hφ s hs)
  refine (iInf₂_le F ⟨δ₂, hδ₂_pos⟩).trans
    (Filter.limsup_le_limsup (Eventually.of_forall fun i ↦ divNatWithBot_mono_left ?_ (d i)))
  refine widimWithBot_le_of_lt_imp_lt (continuous_inclusion (hsub i)) fun a b hlt ↦ ?_
  by_cases hpos : 0 < d i
  · rw [prodDistInfty_lt_iff hpos] at hlt ⊢; exact fun k ↦ hε_imp _ _ (hlt k)
  · rw [prodDistInfty_def, dite_eq_right_iff.mpr fun h ↦ (hpos h).elim]; exact ε₂.property

/-- The intrinsic *sofic mean dimension* $\mathrm{mdim}_\Sigma(X, G) \in
\mathrm{WithBot}\,\mathbb{R}_{\ge 0\infty}$ of an action $G \curvearrowright X$ along `(d, σ)`,
defined via a compatible metric on `X` when one exists and equal to `⊥` otherwise. -/
noncomputable def soficMeanDim (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) : WithBot ℝ≥0∞ :=
  let := Classical.propDecidable
  if h : ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ then
    soficMeanDimWith G d σ h.choose
  else ⊥

theorem soficMeanDim_def (G X : Type*) [SMul G X] [TopologicalSpace X]
    (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficMeanDim G X d σ =
      let := Classical.propDecidable
      if h : ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ then
        soficMeanDimWith G d σ h.choose
      else ⊥ := rfl

/-- On a compact space `X`, `Dynamics.soficMeanDim` agrees with `Dynamics.soficMeanDimWith` for
every compatible metric `ρ` on `X`. -/
theorem soficMeanDim_eq_soficMeanDimWith (G : Type*) {X : Type*} [SMul G X]
    [TopologicalSpace X] [CompactSpace X] (d : ℕ → ℕ) (σ : ∀ i, G → Equiv.Perm (Fin (d i)))
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    soficMeanDim G X d σ = soficMeanDimWith G d σ ρ := by
  classical
  rw [soficMeanDim_def]; split_ifs with hex
  · exact soficMeanDimWith_congr hex.choose_spec hρ
  · exact (hex ⟨ρ, hρ⟩).elim

/-- On an empty topological space `X` with `0 < d i` for all `i`, `Dynamics.soficMeanDim` equals
`⊥` (`-∞`). -/
theorem soficMeanDim_of_isEmpty (G X : Type*) [SMul G X] [TopologicalSpace X] [IsEmpty X]
    {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficMeanDim G X d σ = ⊥ := by
  classical
  rw [soficMeanDim_def]; split_ifs with hex
  · refine eq_bot_iff.mpr (iSup_le fun ε ↦ (iInf₂_le ∅ ⟨1, zero_lt_one⟩).trans ?_)
    have hemp : ∀ i, IsEmpty ↥(soficMapSet G hex.choose ∅ 1 (σ i)) := fun i ↦
      ⟨fun a ↦ isEmptyElim (a.val ⟨0, hd i⟩)⟩
    have hbot : (fun i ↦ divNatWithBot
        (widimWithBot (fun a b : ↥(soficMapSet G hex.choose ∅ 1 (σ i)) ↦
          prodDistInfty hex.choose a.val b.val) ε.val) (d i)) = fun _ ↦ ⊥ := by ext i; simp
    rw [hbot, Filter.limsup_const]
  · rfl

/-- On a one-point topological space `X` (`Unique X`), `Dynamics.soficMeanDim` equals `0` whenever
`0 < d i` for all `i`. -/
theorem soficMeanDim_of_unique (G X : Type*) [SMul G X] [TopologicalSpace X] [Unique X]
    {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (σ : ∀ i, G → Equiv.Perm (Fin (d i))) :
    soficMeanDim G X d σ = 0 := by
  have hρ : TopologicalSpace.IsCompatibleMetric (fun _ _ : X ↦ (0 : ℝ)) :=
    { nonneg := fun _ _ ↦ le_rfl
      dist_self := fun _ ↦ rfl
      dist_comm := fun _ _ ↦ rfl
      dist_triangle := fun _ _ _ ↦ by simp
      eq_of_dist_eq_zero := fun _ ↦ Subsingleton.elim _ _
      isOpen_iff := fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y _ ↦ Subsingleton.elim x y ▸ hx⟩,
        fun _ ↦ Subsingleton.set_cases isOpen_empty isOpen_univ s⟩ }
  rw [soficMeanDim_eq_soficMeanDimWith G d σ hρ]
  have hterm : ∀ (ε : {e : ℝ // 0 < e}) (F : Finset G) (δ : {r : ℝ // 0 < r}) (i : ℕ),
      divNatWithBot (widimWithBot (fun a b : ↥(soficMapSet G (fun _ _ : X ↦ (0 : ℝ)) F δ.val
          (σ i)) ↦
        prodDistInfty (fun _ _ : X ↦ (0 : ℝ)) a.val b.val) ε.val) (d i) = 0 := fun ε F δ i ↦ by
    have hne : Nonempty ↥(soficMapSet G (fun _ _ : X ↦ (0 : ℝ)) F δ.val (σ i)) :=
      ⟨⟨fun _ ↦ default, fun _ _ ↦ by simp [prodDistL2_def, δ.property.le]⟩⟩
    have hsub : Subsingleton ↥(soficMapSet G (fun _ _ : X ↦ (0 : ℝ)) F δ.val (σ i)) :=
      ⟨fun a b ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
    have hle : (widimWith (fun a b : ↥(soficMapSet G (fun _ _ : X ↦ (0 : ℝ)) F δ.val (σ i)) ↦
        prodDistInfty (fun _ _ : X ↦ (0 : ℝ)) a.val b.val) ε.val : WithBot ℕ∞) ≤ 0 :=
      (widimWith_le_coveringDim (hρ.prodDistInfty_soficMapSet F δ.val (hd i)
          (σ i)) ε.property).trans
        (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton _))
    have hw0 : widimWith (fun a b : ↥(soficMapSet G (fun _ _ : X ↦ (0 : ℝ)) F δ.val (σ i)) ↦
        prodDistInfty (fun _ _ : X ↦ (0 : ℝ)) a.val b.val) ε.val = 0 :=
      nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp hle)
    rw [widimWithBot_eq_coe, hw0, divNatWithBot_coe, ENat.toENNReal_zero, ENNReal.zero_div]; rfl
  have : Nonempty {e : ℝ // 0 < e} := ⟨⟨1, zero_lt_one⟩⟩
  simp [soficMeanDimWith_def, hterm, Filter.limsup_const]

end SoficMeanDim

end Dynamics
