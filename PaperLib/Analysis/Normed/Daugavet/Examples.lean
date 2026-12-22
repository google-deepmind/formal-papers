/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.Daugavet.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Perfect

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Classical Banach Spaces with the Daugavet Property: $C(K)$ and $L^1(\mu)$

This module establishes the two foundational examples in the theory of the Daugavet property—
Daugavet's theorem (1963) for spaces of continuous scalar-valued functions on compact Hausdorff
perfect spaces and Lozanovskii's theorem (1966) for $L^1(\mu)$ spaces over atomless finite standard
Borel measure spaces—together with concrete specializations on the unit interval $[0, 1]$ and
sharpness converses showing necessity of perfection and atomlessness.

We prove:
- **Daugavet's theorem on $C(K, \mathbb{K})$** (`PaperLib.ContinuousMap.instHasDaugavetProperty`,
  `PaperLib.ContinuousMap.hasDaugavetProperty`): if $K$ is a nonempty compact Hausdorff space
  without isolated points (`PerfectSpace K`) and $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, then
  $C(K, \mathbb{K})$ has the Daugavet property. The proof constructs $N$ pairwise disjoint open
  neighborhoods inside a joint continuity neighborhood of a norm-attaining point of
  $g \in S_{C(K)}$, applies Urysohn's lemma to build peaking functions $\varphi_k$, selects an
  index with $|\mu(\varphi_k)| \le 1 / N$ via $\sum_k |\mu(\varphi_k)| \le \|\mu\|$, and grafts
  $g(t_0)$ onto an approximate norm-attaining function of $\mu$.
- **Sharpness and equivalence for $C(K, \mathbb{K})$**
  (`PaperLib.ContinuousMap.not_hasDaugavetProperty_of_exists_isOpen_singleton`,
  `PaperLib.ContinuousMap.hasDaugavetProperty_iff`): for any compact Hausdorff space $K$,
  $C(K, \mathbb{K})$ has the Daugavet property if and only if $K$ is nonempty and perfect.
- **Lozanovskii's theorem on $L^1(\mu, \mathbb{K})$**
  (`PaperLib.MeasureTheory.Lp.instHasDaugavetPropertyOne`,
  `PaperLib.MeasureTheory.Lp.hasDaugavetProperty_one`): if $(\alpha, \mu)$ is a nonzero finite
  atomless measure (`NullSingletonClass μ`) on a standard Borel space and
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, then `Lp 𝕜 1 μ` has the Daugavet property.
  Using Sierpiński's theorem
  (`MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton`), we partition $\alpha$ into
  $N$ pairwise disjoint measurable cells on each of which $g$ has $L^1$ norm $1 / N$, select a cell
  on which an approximate norming vector $u$ of $\varphi \in S_{(L^1)^*}$ satisfies
  $\mathrm{Re}\,\varphi(u|_{A_k}) > (1 - \varepsilon/2)\|u|_{A_k}\|_1$, and split the $L^1$ norm of
  $x + g$ across $A_k$ and $A_k^c$.
- **Unit-interval specializations** (`PaperLib.ContinuousMap.hasDaugavetProperty_unitInterval` and
  `PaperLib.MeasureTheory.Lp.hasDaugavetProperty_one_unitInterval`): both $C([0, 1], \mathbb{K})$
  and $L^1([0, 1], \mathbb{K})$ have the Daugavet property.

## Main results

- `PaperLib.ContinuousMap.instHasDaugavetProperty`, `PaperLib.ContinuousMap.hasDaugavetProperty`,
  `PaperLib.ContinuousMap.not_hasDaugavetProperty_of_exists_isOpen_singleton`,
  `PaperLib.ContinuousMap.hasDaugavetProperty_iff`,
  `PaperLib.ContinuousMap.hasDaugavetProperty_unitInterval`.
- `PaperLib.MeasureTheory.Lp.instHasDaugavetPropertyOne`,
  `PaperLib.MeasureTheory.Lp.hasDaugavetProperty_one`,
  `PaperLib.MeasureTheory.Lp.hasDaugavetProperty_one_unitInterval`.

## References

- I. K. Daugavet, *On a property of completely continuous operators in the space $C$*,
  Uspekhi Mat. Nauk 18 (1963), no. 5 (113), 157–158.
- G. Ya. Lozanovskii, *On almost integral operators in KB-spaces*,
  Vestnik Leningrad. Univ. 21 (1966), no. 7, 35–44.
- V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. 352 (2000), 855–873.
  DOI: `10.1090/S0002-9947-99-02377-6`.
- D. Werner, *Recent progress on the Daugavet property*, Irish Math. Soc. Bull. 46 (2001), 77–97.
  DOI: `10.33232/BIMS.0046.77.97`.
* Tomasz Kania, Grzegorz Lewicki, *Finite-codimensional subspaces of Daugavet spaces: projection
  constants and minimal projections*, arXiv:2604.10771 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology unitInterval

namespace PaperLib

section DualHelper

/-- Every unit continuous linear functional on a normed `RCLike` space nearly attains its real part
`1` on the unit sphere. -/
private lemma exists_norm_eq_one_re_gt {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (φ : StrongDual 𝕜 X) (hφ : ‖φ‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ u : X, ‖u‖ = 1 ∧ 1 - η < RCLike.re (φ u) := by
  let δ : ℝ := min (1 / 2) η
  have hδ_pos : 0 < δ := lt_min (by norm_num) hη
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_η : δ ≤ η := min_le_right _ _
  have hex : ∃ v : X, ‖v‖ = 1 ∧ 1 - δ < ‖φ v‖ := by
    by_contra hall
    push Not at hall
    have hle : ‖φ‖ ≤ 1 - δ := by
      refine φ.opNorm_le_bound (by linarith) fun x ↦ ?_
      by_cases hx : x = 0
      · simp [hx]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_cast : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx_pos.ne'
      let v : X := ((‖x‖ : 𝕜)⁻¹) • x
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hφv : ‖φ v‖ ≤ 1 - δ := hall v hv_norm
      have hx_eq : x = (‖x‖ : 𝕜) • v := by simp [v, smul_smul, mul_inv_cancel₀ hx_cast]
      calc
        ‖φ x‖ = ‖x‖ * ‖φ v‖ := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos]
        _ ≤ (1 - δ) * ‖x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hφv hx_pos.le
    linarith [hφ]
  obtain ⟨v, hv_norm, hv_gt⟩ := hex
  have hφv_pos : 0 < ‖φ v‖ := by linarith
  have hφv_ne : φ v ≠ 0 := norm_ne_zero_iff.mp hφv_pos.ne'
  let ω : 𝕜 := (‖φ v‖ : 𝕜) / φ v
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hφv_pos, div_self hφv_pos.ne']
  refine ⟨ω • v, by simp [norm_smul, hω_norm, hv_norm], ?_⟩
  have hval : φ (ω • v) = (‖φ v‖ : 𝕜) := by
    simp [ω, div_mul_cancel₀ _ hφv_ne]
  rw [hval, RCLike.ofReal_re]
  linarith

end DualHelper

namespace ContinuousMap

open _root_.ContinuousMap

section DisjointOpen

/-- Inside any nonempty open subset `U` of a Hausdorff perfect topological space, one can find `N`
points with pairwise disjoint open neighborhoods contained in `U`, leaving a nonempty open
remainder `W ⊆ U`. -/
private lemma exists_disjoint_open_nhds_with_rem {K : Type*} [TopologicalSpace K] [T2Space K]
    [PerfectSpace K] {U : Set K} (hU : IsOpen U) (hne : U.Nonempty) :
    ∀ N : ℕ,
      ∃ (t : Fin N → K) (V : Fin N → Set K) (W : Set K),
        (∀ k, IsOpen (V k)) ∧ (∀ k, t k ∈ V k) ∧ (∀ k, V k ⊆ U) ∧
        Pairwise (Disjoint on V) ∧
        IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ k, Disjoint (V k) W
  | 0 =>
    ⟨Fin.elim0, Fin.elim0, U, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      fun k ↦ k.elim0, hU, hne, Subset.rfl, fun k ↦ k.elim0⟩
  | N + 1 => by
    obtain ⟨t, V, W, hVo, htV, hVU, hVd, hWo, ⟨x, hxW⟩, hWU, hVW⟩ :=
      exists_disjoint_open_nhds_with_rem hU hne N
    obtain ⟨y, ⟨hyW, _⟩, hyx⟩ :=
      (preperfect_iff_nhds.mp hWo.preperfect) x hxW W (hWo.mem_nhds hxW)
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hdisjO⟩ := t2_separation hyx.symm
    let V₀ : Set K := W ∩ O₁
    let W' : Set K := W ∩ O₂
    refine ⟨Fin.cons x t, Fin.cons V₀ V, W', ?_, ?_, ?_, ?_, hWo.inter hO₂, ⟨y, hyW, hyO₂⟩,
      inter_subset_left.trans hWU, ?_⟩
    · intro k
      exact Fin.cases (hWo.inter hO₁) hVo k
    · intro k
      exact Fin.cases ⟨hxW, hxO₁⟩ htV k
    · intro k
      exact Fin.cases (inter_subset_left.trans hWU) hVU k
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · exact (hVW j').symm.mono inter_subset_left Subset.rfl
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (hVW i').mono Subset.rfl inter_subset_left
        · exact hVd fun h ↦ hij (congrArg Fin.succ h)
    · intro k
      exact Fin.cases (hdisjO.mono inter_subset_right inter_subset_right)
        (fun k' ↦ (hVW k').mono Subset.rfl inter_subset_left) k

/-- Inside any nonempty open subset `U` of a compact Hausdorff perfect space `K`, given a unit
functional `μ : StrongDual 𝕜 C(K, 𝕜)` and `N₀ : ℕ`, there exist a point `t_k ∈ V_k ⊆ U` and a
continuous peaking function `φ : C(K, ℝ)` (`0 ≤ φ ≤ 1`, `φ t_k = 1`, `φ = 0` off `V_k`) whose
scalar lift has `‖μ φ_𝕜‖ ≤ 1 / (N₀ + 1)`. -/
private lemma exists_urysohn_peak_small_dual {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [PerfectSpace K] [RCLike 𝕜] {U : Set K} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {μ : StrongDual 𝕜 C(K, 𝕜)} (hμ : ‖μ‖ = 1) (N₀ : ℕ) :
    ∃ (tk : K) (Vk : Set K) (φ : C(K, ℝ)),
      Vk ⊆ U ∧ tk ∈ Vk ∧ EqOn φ 0 Vkᶜ ∧ φ tk = 1 ∧ (∀ s, φ s ∈ Icc (0 : ℝ) 1) ∧
        ‖μ ⟨fun s ↦ (φ s : 𝕜), RCLike.continuous_ofReal.comp φ.continuous⟩‖ ≤
          1 / ((N₀ + 1 : ℕ) : ℝ) := by
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  obtain ⟨t, V, -, hVo, htV, hVU, hVd, -⟩ :=
    exists_disjoint_open_nhds_with_rem hU_open hU_ne N
  have hury : ∀ k : Fin N,
      ∃ φ : C(K, ℝ), EqOn φ 0 (V k)ᶜ ∧ EqOn φ 1 {t k} ∧ ∀ s, φ s ∈ Icc (0 : ℝ) 1 := by
    intro k
    refine exists_continuous_zero_one_of_isClosed (hVo k).isClosed_compl isClosed_singleton ?_
    rw [disjoint_singleton_right, mem_compl_iff, not_not]
    exact htV k
  choose φ hφ_zero hφ_one hφ_Icc using hury
  let φK : Fin N → C(K, 𝕜) := fun k ↦
    ⟨fun s ↦ (φ k s : 𝕜), RCLike.continuous_ofReal.comp (φ k).continuous⟩
  have hsum_μ : ∑ k : Fin N, ‖μ (φK k)‖ ≤ 1 := by
    classical
    let ω : Fin N → 𝕜 := fun k ↦
      if μ (φK k) = 0 then 0 else (‖μ (φK k)‖ : 𝕜) / μ (φK k)
    have hω_le : ∀ k : Fin N, ‖ω k‖ ≤ 1 := by
      intro k
      by_cases h0 : μ (φK k) = 0
      · simp [ω, h0]
      · have hpos : 0 < ‖μ (φK k)‖ := norm_pos_iff.mpr h0
        simp only [ω, h0, ↓reduceIte, norm_div, RCLike.norm_ofReal, abs_of_pos hpos,
          div_self hpos.ne', le_refl]
    have hω_mul : ∀ k : Fin N, ω k * μ (φK k) = (‖μ (φK k)‖ : 𝕜) := by
      intro k
      by_cases h0 : μ (φK k) = 0
      · simp [ω, h0]
      · simp [ω, h0, div_mul_cancel₀ _ h0]
    have hcomb_norm : ‖∑ k : Fin N, ω k • φK k‖ ≤ 1 := by
      refine (norm_le _ zero_le_one).mpr fun s ↦ ?_
      rw [FunLike.coe_sum, Finset.sum_apply]
      by_cases hex : ∃ k₀ : Fin N, s ∈ V k₀
      · obtain ⟨k₀, hsk₀⟩ := hex
        have hsingle : (∑ k : Fin N, (ω k • φK k) s) = (ω k₀ • φK k₀) s := by
          refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
            (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)
          have hs_not : s ∈ (V k)ᶜ := fun hsk ↦ Set.disjoint_left.mp (hVd hk) hsk hsk₀
          simp [φK, hφ_zero k hs_not]
        rw [hsingle, smul_apply, smul_eq_mul, norm_mul]
        have hφ_le1 : ‖(φK k₀) s‖ ≤ 1 := by
          have hIcc := hφ_Icc k₀ s
          simp [φK, abs_of_nonneg hIcc.1, hIcc.2]
        nlinarith [hω_le k₀, norm_nonneg (ω k₀), norm_nonneg ((φK k₀) s)]
      · push Not at hex
        have hzero_sum : (∑ k : Fin N, (ω k • φK k) s) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [φK, hφ_zero k (hex k)]
        rw [hzero_sum, norm_zero]
        exact zero_le_one
    have hsum_eq :
        ∑ k : Fin N, ‖μ (φK k)‖ = RCLike.re (μ (∑ k : Fin N, ω k • φK k)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, hω_mul k, RCLike.ofReal_re]
    rw [hsum_eq]
    calc
      RCLike.re (μ (∑ k : Fin N, ω k • φK k))
          ≤ ‖μ (∑ k : Fin N, ω k • φK k)‖ := RCLike.re_le_norm _
      _ ≤ ‖μ‖ * ‖∑ k : Fin N, ω k • φK k‖ := μ.le_opNorm _
      _ ≤ 1 * 1 := by nlinarith [hμ, norm_nonneg (∑ k : Fin N, ω k • φK k)]
      _ = 1 := one_mul 1
  have hex_k : ∃ k : Fin N, ‖μ (φK k)‖ ≤ 1 / (N : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : (1 : ℝ) < ∑ k : Fin N, ‖μ (φK k)‖ := by
      calc
        (1 : ℝ) = ∑ _k : Fin N, (1 / (N : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact (mul_one_div_cancel hN_pos.ne').symm
        _ < ∑ k : Fin N, ‖μ (φK k)‖ :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, Nat.succ_pos N₀⟩, Finset.mem_univ _⟩
            fun k _ ↦ hall k
    linarith
  obtain ⟨k, hk_small⟩ := hex_k
  exact ⟨t k, V k, φ k, hVU k, htV k, hφ_zero k, hφ_one k rfl, hφ_Icc k, hk_small⟩

end DisjointOpen

/-- **Daugavet's theorem (1963) for $C(K, \mathbb{K})$.** If $K$ is a nonempty compact Hausdorff
perfect topological space and $\mathbb{K}$ satisfies `RCLike 𝕜`, then the Banach space $C(K, 𝕜)$
has the Daugavet property. -/
instance instHasDaugavetProperty {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nonempty K] [PerfectSpace K] [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 C(K, 𝕜) := by
  have hnt : Nontrivial C(K, 𝕜) := by
    refine ⟨ContinuousMap.const K (0 : 𝕜), ContinuousMap.const K (1 : 𝕜), fun h ↦ ?_⟩
    have h01 := congrArg (fun f : C(K, 𝕜) ↦ f (Classical.arbitrary K)) h
    exact zero_ne_one h01
  rw [Daugavet.hasDaugavetProperty_iff_forall_sphere]
  refine ⟨hnt, fun g hg μ hμ ε hε ↦ ?_⟩
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨x₀, hx₀_norm, hx₀_re⟩ := exists_norm_eq_one_re_gt μ hμ hε4
  obtain ⟨t₀, -, ht₀_max⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (continuous_norm.comp g.continuous).continuousOn
  have hgt₀_norm : ‖g t₀‖ = 1 := by
    apply le_antisymm
    · exact (norm_coe_le_norm g t₀).trans_eq hg
    · rw [← hg]
      exact (norm_le _ (norm_nonneg (g t₀))).mpr fun s ↦ isMaxOn_iff.mp ht₀_max s (mem_univ s)
  have hnhds_g : {s : K | ‖g s - g t₀‖ < ε / 2} ∈ 𝓝 t₀ := by
    have hcont : Continuous fun s : K ↦ ‖g s - g t₀‖ := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [half_pos hε]))
  have hnhds_x₀ : {s : K | ‖x₀ s - x₀ t₀‖ < ε / 4} ∈ 𝓝 t₀ := by
    have hcont : Continuous fun s : K ↦ ‖x₀ s - x₀ t₀‖ := by fun_prop
    exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp [hε4]))
  obtain ⟨U, hU_sub, hU_open, ht₀U⟩ := mem_nhds_iff.mp (inter_mem hnhds_g hnhds_x₀)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (8 / ε)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h2_div_N : 2 / (N : ℝ) < ε / 4 := by
    have hN_gt : 8 / ε < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
      linarith
    rw [div_lt_iff₀ hN_pos]
    have h1 : 8 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  obtain ⟨tk, Vk, φk, hVkU, htkVk, hφ_zero, hφ_one, hφ_Icc, hk_small⟩ :=
    exists_urysohn_peak_small_dual hU_open ⟨t₀, ht₀U⟩ hμ N₀
  let φK : C(K, 𝕜) := ⟨fun s ↦ (φk s : 𝕜), RCLike.continuous_ofReal.comp φk.continuous⟩
  -- Graft `g t₀` onto `x₀` along `φk`.
  let x : C(K, 𝕜) :=
    ⟨fun s ↦ ((1 - φk s : ℝ) : 𝕜) * x₀ s + (φk s : 𝕜) * g t₀, by fun_prop⟩
  have hx_le1 : ‖x‖ ≤ 1 := by
    refine (norm_le _ zero_le_one).mpr fun s ↦ ?_
    have hIcc := hφ_Icc s
    have h1m : 0 ≤ 1 - φk s := sub_nonneg.mpr hIcc.2
    have hx₀s : ‖x₀ s‖ ≤ 1 := (norm_coe_le_norm x₀ s).trans_eq hx₀_norm
    calc
      ‖((1 - φk s : ℝ) : 𝕜) * x₀ s + (φk s : 𝕜) * g t₀‖
          ≤ ‖((1 - φk s : ℝ) : 𝕜) * x₀ s‖ + ‖(φk s : 𝕜) * g t₀‖ := norm_add_le _ _
      _ = (1 - φk s) * ‖x₀ s‖ + φk s * 1 := by
          rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg h1m, abs_of_nonneg hIcc.1, hgt₀_norm]
      _ ≤ (1 - φk s) * 1 + φk s * 1 := by nlinarith
      _ = 1 := by ring
  have hxtk : x tk = g t₀ := by simp [x, hφ_one]
  have hx_ge1 : 1 ≤ ‖x‖ := by
    calc
      (1 : ℝ) = ‖x tk‖ := by rw [hxtk, hgt₀_norm]
      _ ≤ ‖x‖ := norm_coe_le_norm x tk
  have hx_norm : ‖x‖ = 1 := le_antisymm hx_le1 hx_ge1
  have htk_U : tk ∈ U := hVkU htkVk
  have hgtk_close : ‖g tk - g t₀‖ < ε / 2 := (hU_sub htk_U).1
  have hx_add_g : 2 - ε < ‖x + g‖ := by
    have hval : (x + g) tk = g t₀ + g tk := by simp [hxtk]
    have hsplit : (2 : 𝕜) * g t₀ = (g t₀ + g tk) - (g tk - g t₀) := by ring
    have h2 : (2 : ℝ) ≤ ‖g t₀ + g tk‖ + ‖g tk - g t₀‖ := by
      calc
        (2 : ℝ) = ‖(2 : 𝕜) * g t₀‖ := by simp [norm_mul, hgt₀_norm]
        _ ≤ ‖g t₀ + g tk‖ + ‖g tk - g t₀‖ := by
            conv_lhs => rw [hsplit]
            exact norm_sub_le _ _
    have hle_op : ‖(x + g) tk‖ ≤ ‖x + g‖ := norm_coe_le_norm (x + g) tk
    rw [hval] at hle_op
    linarith
  let rem : C(K, 𝕜) := ⟨fun s ↦ (φk s : 𝕜) * (x₀ t₀ - x₀ s), by fun_prop⟩
  have hx_decomp : x - x₀ = (g t₀ - x₀ t₀) • φK + rem := by
    ext s
    simp only [x, φK, rem, sub_apply, add_apply,
      smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    push_cast
    ring
  have hrem_norm : ‖rem‖ ≤ ε / 4 := by
    refine (norm_le _ hε4.le).mpr fun s ↦ ?_
    by_cases hsV : s ∈ Vk
    · have hsU : s ∈ U := hVkU hsV
      have hx₀_close : ‖x₀ s - x₀ t₀‖ < ε / 4 := (hU_sub hsU).2
      have hIcc := hφ_Icc s
      calc
        ‖(φk s : 𝕜) * (x₀ t₀ - x₀ s)‖
            = φk s * ‖x₀ s - x₀ t₀‖ := by
              rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hIcc.1, norm_sub_rev]
        _ ≤ 1 * (ε / 4) := mul_le_mul hIcc.2 hx₀_close.le (norm_nonneg _) zero_le_one
        _ = ε / 4 := one_mul _
    · have hφ0 : φk s = 0 := hφ_zero hsV
      simp [rem, hφ0, hε4.le]
  have hμ_diff : ‖μ x - μ x₀‖ < ε / 2 := by
    have hcoef_le : ‖g t₀ - x₀ t₀‖ ≤ 2 := by
      calc
        ‖g t₀ - x₀ t₀‖ ≤ ‖g t₀‖ + ‖x₀ t₀‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add hgt₀_norm.le ((norm_coe_le_norm x₀ t₀).trans_eq hx₀_norm)
        _ = 2 := by norm_num
    have hterm1 : ‖μ ((g t₀ - x₀ t₀) • φK)‖ < ε / 4 := by
      calc
        ‖μ ((g t₀ - x₀ t₀) • φK)‖
            = ‖g t₀ - x₀ t₀‖ * ‖μ φK‖ := by rw [map_smul, norm_smul]
        _ ≤ 2 * (1 / (N : ℝ)) :=
            mul_le_mul hcoef_le hk_small (norm_nonneg _) (by norm_num)
        _ = 2 / (N : ℝ) := by ring
        _ < ε / 4 := h2_div_N
    have hterm2 : ‖μ rem‖ ≤ ε / 4 := by
      calc
        ‖μ rem‖ ≤ ‖μ‖ * ‖rem‖ := μ.le_opNorm rem
        _ ≤ 1 * (ε / 4) := by nlinarith [hμ, hrem_norm, norm_nonneg rem]
        _ = ε / 4 := one_mul _
    calc
      ‖μ x - μ x₀‖ = ‖μ (x - x₀)‖ := by rw [← map_sub]
      _ = ‖μ ((g t₀ - x₀ t₀) • φK) + μ rem‖ := by rw [hx_decomp, map_add]
      _ ≤ ‖μ ((g t₀ - x₀ t₀) • φK)‖ + ‖μ rem‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add_of_lt_of_le hterm1 hterm2
      _ = ε / 2 := by ring
  have hre_x : 1 - ε < RCLike.re (μ x) := by
    have hre_sub : RCLike.re (μ x₀) - RCLike.re (μ x) ≤ ‖μ x - μ x₀‖ := by
      calc
        RCLike.re (μ x₀) - RCLike.re (μ x)
            = RCLike.re (μ x₀ - μ x) := by rw [map_sub]
        _ ≤ ‖μ x₀ - μ x‖ := RCLike.re_le_norm _
        _ = ‖μ x - μ x₀‖ := norm_sub_rev _ _
    linarith
  exact ⟨x, hx_norm, hre_x, hx_add_g⟩

/-- Named form of Daugavet's theorem on `C(K, 𝕜)` for nonempty compact Hausdorff perfect `K`. -/
theorem hasDaugavetProperty (K 𝕜 : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nonempty K] [PerfectSpace K] [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 C(K, 𝕜) :=
  inferInstance

/-- If a compact Hausdorff space `K` contains an isolated point (`IsOpen {t₀}`), then `C(K, 𝕜)`
does not have the Daugavet property. -/
theorem not_hasDaugavetProperty_of_exists_isOpen_singleton {K 𝕜 : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [RCLike 𝕜] (hiso : ∃ t₀ : K, IsOpen ({t₀} : Set K)) :
    ¬ Daugavet.HasDaugavetProperty 𝕜 C(K, 𝕜) := by
  classical
  obtain ⟨t₀, ht₀_open⟩ := hiso
  intro hD
  have he_cont : Continuous (fun t : K ↦ if t = t₀ then (1 : 𝕜) else 0) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = t₀
    · subst ht
      exact (continuousAt_const : ContinuousAt (fun _ : K ↦ (1 : 𝕜)) t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (ht₀_open.mem_nhds rfl) fun s hs ↦ by
          simp [mem_singleton_iff.mp hs])
    · have hcompl : IsOpen ({t₀} : Set K)ᶜ := isClosed_singleton.isOpen_compl
      exact (continuousAt_const : ContinuousAt (fun _ : K ↦ (0 : 𝕜)) t).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hcompl.mem_nhds ht) fun s hs ↦ by
          simp [mem_compl_singleton_iff.mp hs])
  let e : C(K, 𝕜) := ⟨fun t ↦ if t = t₀ then 1 else 0, he_cont⟩
  have he_norm : ‖e‖ = 1 := by
    apply le_antisymm
    · refine (norm_le _ zero_le_one).mpr fun t ↦ ?_
      by_cases ht : t = t₀ <;> simp [e, ht]
    · calc
        (1 : ℝ) = ‖e t₀‖ := by simp [e]
        _ ≤ ‖e‖ := norm_coe_le_norm e t₀
  let f : StrongDual 𝕜 C(K, 𝕜) := ContinuousMap.evalCLM 𝕜 t₀
  let P : C(K, 𝕜) →L[𝕜] C(K, 𝕜) := ((2 : 𝕜) • f).smulRight e
  have hId_sub_le : ‖ContinuousLinearMap.id 𝕜 C(K, 𝕜) - P‖ ≤ 1 := by
    refine (ContinuousLinearMap.id 𝕜 C(K, 𝕜) - P).opNorm_le_bound zero_le_one fun h ↦ ?_
    rw [one_mul]
    refine (norm_le _ (norm_nonneg h)).mpr fun t ↦ ?_
    by_cases ht : t = t₀
    · subst ht
      have hval : ((ContinuousLinearMap.id 𝕜 C(K, 𝕜) - P) h) t = -h t := by
        simp [P, f, e]
        ring
      rw [hval, norm_neg]
      exact norm_coe_le_norm h t
    · have hval : ((ContinuousLinearMap.id 𝕜 C(K, 𝕜) - P) h) t = h t := by
        simp [P, f, e, ht]
      rw [hval]
      exact norm_coe_le_norm h t
  have hP_ge : 2 ≤ ‖P‖ := by
    have hPe : P e = (2 : 𝕜) • e := by
      ext t
      simp [P, f, e]
    have hle := P.le_opNorm e
    rw [hPe, norm_smul, he_norm, mul_one] at hle
    simpa using hle
  have hdaug := hD.norm_id_sub_smulRight ((2 : 𝕜) • f) e
  change ‖ContinuousLinearMap.id 𝕜 C(K, 𝕜) - P‖ = 1 + ‖P‖ at hdaug
  linarith

/-- Complete characterization of the Daugavet property for `C(K, 𝕜)` on a compact Hausdorff space
`K`: `C(K, 𝕜)` has the Daugavet property if and only if `K` is nonempty and perfect. -/
theorem hasDaugavetProperty_iff {K 𝕜 : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 C(K, 𝕜) ↔ Nonempty K ∧ PerfectSpace K := by
  constructor
  · intro hD
    have hne : Nonempty K := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have hsub : Subsingleton C(K, 𝕜) :=
        ⟨fun f g ↦ ContinuousMap.ext fun x ↦ isEmptyElim x⟩
      exact Daugavet.not_hasDaugavetProperty_of_subsingleton hD
    have hperf : PerfectSpace K := by
      rw [perfectSpace_iff_forall_not_isolated]
      intro t₀
      by_contra hbot
      rw [Filter.not_neBot] at hbot
      have hnhds : ({t₀} : Set K) ∈ 𝓝 t₀ := by
        have hmem : ({t₀} : Set K)ᶜᶜ ∈ 𝓝 t₀ := Filter.inf_principal_eq_bot.mp hbot
        simpa using hmem
      obtain ⟨U, hU_sub, hU_open, ht₀U⟩ := mem_nhds_iff.mp hnhds
      have hU_eq : U = {t₀} := Subset.antisymm hU_sub (singleton_subset_iff.mpr ht₀U)
      rw [hU_eq] at hU_open
      exact not_hasDaugavetProperty_of_exists_isOpen_singleton ⟨t₀, hU_open⟩ hD
    exact ⟨hne, hperf⟩
  · rintro ⟨hne, hperf⟩
    exact instHasDaugavetProperty

/-- Concrete specialization of Daugavet's theorem to the unit interval `C([0, 1], 𝕜)`. -/
theorem hasDaugavetProperty_unitInterval (𝕜 : Type*) [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 C(unitInterval, 𝕜) :=
  inferInstance

end ContinuousMap

namespace MeasureTheory.Lp

open _root_.MeasureTheory.Lp

section PartitionAndIndicator

/-- Sierpiński partition of a measurable set of finite measure into `m + 1` pairwise disjoint
measurable subsets of equal prescribed measure `a` under an atomless standard Borel measure. -/
private lemma exists_partition_set_measure_eq {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] (ν : Measure α) [NullSingletonClass ν] :
    ∀ (m : ℕ) {S : Set α}, MeasurableSet S → ν S ≠ ∞ → ∀ {a : ℝ≥0∞},
      ν S = ((m + 1 : ℕ) : ℝ≥0∞) * a →
      ∃ A : Fin (m + 1) → Set α,
        (∀ k, MeasurableSet (A k)) ∧ Pairwise (Disjoint on A) ∧
          (⋃ k, A k) = S ∧ ∀ k, ν (A k) = a
  | 0, S, hS, _, a, hmass => by
    refine ⟨fun _ ↦ S, fun _ ↦ hS, fun i j hij ↦ absurd (Fin.ext (by omega)) hij,
      iUnion_const S, fun _ ↦ ?_⟩
    simpa using hmass
  | m + 1, S, hS, hS_fin, a, hmass => by
    have ha_le : a ≤ ν S := by
      rw [hmass]
      exact le_mul_of_one_le_left' (by norm_cast; omega)
    have ha_fin : a ≠ ∞ := ne_top_of_le_ne_top hS_fin ha_le
    obtain ⟨B, hBS, hBm, hB_mass⟩ :=
      _root_.MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton ν hS hS_fin ha_le
    let S' : Set α := S \ B
    have hS'm : MeasurableSet S' := hS.diff hBm
    have hS'_fin : ν S' ≠ ∞ := ne_top_of_le_ne_top hS_fin (measure_mono Set.sdiff_subset)
    have hS'_mass : ν S' = ((m + 1 : ℕ) : ℝ≥0∞) * a := by
      have hadd : ν S' + a = ((m + 1 : ℕ) : ℝ≥0∞) * a + a := by
        calc
          ν S' + a = ν (S \ B) + ν (S ∩ B) := by
            rw [← hB_mass, inter_eq_self_of_subset_right hBS]
          _ = ν S := measure_sdiff_add_inter S hBm
          _ = ((m + 1 + 1 : ℕ) : ℝ≥0∞) * a := hmass
          _ = ((m + 1 : ℕ) : ℝ≥0∞) * a + a := by push_cast; ring
      exact (ENNReal.add_left_inj ha_fin).mp hadd
    obtain ⟨A', hA'm, hA'd, hA'u, hA'mass⟩ :=
      exists_partition_set_measure_eq ν m hS'm hS'_fin hS'_mass
    refine ⟨Fin.cons B A', ?_, ?_, ?_, ?_⟩
    · intro k
      exact Fin.cases hBm hA'm k
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · have hA'S' : A' j' ⊆ S' := (subset_iUnion A' j').trans_eq hA'u
          exact disjoint_sdiff_self_right.mono_right hA'S'
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · have hA'S' : A' i' ⊆ S' := (subset_iUnion A' i').trans_eq hA'u
          exact disjoint_sdiff_self_right.symm.mono_left hA'S'
        · exact hA'd fun h ↦ hij (congrArg Fin.succ h)
    · have hA'u_eq : B ∪ S \ B = B ∪ ⋃ k, A' k := by rw [hA'u]
      rw [← Set.union_sdiff_cancel hBS, hA'u_eq]
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨k, hk⟩
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · exact Or.inl hk
        · exact Or.inr ⟨j, hk⟩
      · rintro (hxB | ⟨j, hxj⟩)
        · exact ⟨0, hxB⟩
        · exact ⟨j.succ, hxj⟩
    · intro k
      exact Fin.cases hB_mass hA'mass k

/-- Restriction of an element of `Lp 𝕜 1 μ` to a measurable set `s` via `Set.indicator`. -/
private noncomputable def restrictSet {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] (s : Set α) (hs : MeasurableSet s) (h : Lp 𝕜 1 μ) : Lp 𝕜 1 μ :=
  (MemLp.indicator hs.nullMeasurableSet (Lp.memLp h)).toLp (s.indicator (h : α → 𝕜))

private lemma restrictSet_coeFn {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (h : Lp 𝕜 1 μ) :
    (restrictSet s hs h : α → 𝕜) =ᵐ[μ] s.indicator (h : α → 𝕜) :=
  MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp h))

private lemma eLpNorm_restrictSet {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (h : Lp 𝕜 1 μ) :
    eLpNorm (restrictSet s hs h : α → 𝕜) 1 μ = ∫⁻ t in s, ‖(h : α → 𝕜) t‖ₑ ∂μ := by
  rw [eLpNorm_congr_ae (restrictSet_coeFn hs h),
    eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable h).indicator hs),
    ← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ s <;> simp [ht]

private lemma norm_restrictSet {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (h : Lp 𝕜 1 μ) :
    ‖restrictSet s hs h‖ = (∫⁻ t in s, ‖(h : α → 𝕜) t‖ₑ ∂μ).toReal := by
  rw [Lp.norm_def, eLpNorm_restrictSet hs h]

private lemma norm_eq_norm_restrictSet_add_compl {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (h : Lp 𝕜 1 μ) :
    ‖h‖ = ‖restrictSet s hs h‖ + ‖restrictSet sᶜ hs.compl h‖ := by
  have hfin : (∫⁻ t, ‖(h : α → 𝕜) t‖ₑ ∂μ) ≠ ∞ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h)]
    exact Lp.eLpNorm_ne_top h
  have hs_fin : (∫⁻ t in s, ‖(h : α → 𝕜) t‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral s _)
  have hsc_fin : (∫⁻ t in sᶜ, ‖(h : α → 𝕜) t‖ₑ ∂μ) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral sᶜ _)
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable h),
    norm_restrictSet hs h, norm_restrictSet hs.compl h,
    ← ENNReal.toReal_add hs_fin hsc_fin, lintegral_add_compl _ hs]

private lemma restrictSet_add {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (f g : Lp 𝕜 1 μ) :
    restrictSet s hs (f + g) = restrictSet s hs f + restrictSet s hs g := by
  rw [Lp.ext_iff]
  filter_upwards [restrictSet_coeFn hs (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (restrictSet s hs f) (restrictSet s hs g),
    restrictSet_coeFn hs f, restrictSet_coeFn hs g] with t hfg hadd hadd_r hf hg
  rw [hfg, hadd_r, Pi.add_apply, hf, hg]
  by_cases ht : t ∈ s
  · simp only [indicator_of_mem ht]
    exact hadd
  · simp [ht]

private lemma restrictSet_smul_idem {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (c : 𝕜) (u : Lp 𝕜 1 μ) :
    restrictSet s hs (c • restrictSet s hs u) = c • restrictSet s hs u := by
  rw [Lp.ext_iff]
  filter_upwards [restrictSet_coeFn hs (c • restrictSet s hs u),
    Lp.coeFn_smul c (restrictSet s hs u), restrictSet_coeFn hs u] with t hr hsm hu
  rw [hr, hsm, Pi.smul_apply, hu]
  by_cases ht : t ∈ s <;> simp [ht, hsm, hu]

private lemma restrictSet_compl_smul_eq_zero {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] {s : Set α} (hs : MeasurableSet s) (c : 𝕜) (u : Lp 𝕜 1 μ) :
    restrictSet sᶜ hs.compl (c • restrictSet s hs u) = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [restrictSet_coeFn hs.compl (c • restrictSet s hs u),
    Lp.coeFn_smul c (restrictSet s hs u), restrictSet_coeFn hs u,
    Lp.coeFn_zero 𝕜 1 μ] with t hr hsm hu hz
  rw [hr, hz]
  by_cases ht : t ∈ s <;> simp [ht, hsm, hu]

end PartitionAndIndicator

/-- **Lozanovskii's theorem (1966) for $L^1(\mu, \mathbb{K})$.** If $(\alpha, \mu)$ is a nonzero
finite atomless measure on a standard Borel space and $\mathbb{K}$ satisfies `RCLike 𝕜`, then
`Lp 𝕜 1 μ` has the Daugavet property. -/
instance instHasDaugavetPropertyOne {α 𝕜 : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] [NeZero μ] [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 (Lp 𝕜 1 μ) := by
  -- Step 0: Nontriviality of `Lp 𝕜 1 μ` from `μ Set.univ ≠ 0` and `μ Set.univ ≠ ∞`.
  have hnt : Nontrivial (Lp 𝕜 1 μ) := by
    have huniv_ne0 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)
    have huniv_fin : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
    let e : Lp 𝕜 1 μ := indicatorConstLp 1 MeasurableSet.univ huniv_fin (1 : 𝕜)
    refine ⟨e, 0, fun he0 ↦ ?_⟩
    have hnorm : ‖e‖ = μ.real Set.univ := by
      simpa [e] using norm_indicatorConstLp (p := 1) one_ne_zero ENNReal.one_ne_top
        (hs := MeasurableSet.univ) (hμs := huniv_fin) (c := (1 : 𝕜))
    rw [he0, _root_.norm_zero] at hnorm
    have hpos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos huniv_ne0 huniv_fin
    linarith
  rw [Daugavet.hasDaugavetProperty_iff_forall_sphere]
  refine ⟨hnt, fun g hg φ hφ ε hε ↦ ?_⟩
  -- Step 1: Choose `u` on the unit sphere with `1 - ε / 2 < Re(φ u)` and `N` with `2 / N < ε`.
  obtain ⟨u, hu_norm, hu_re⟩ := exists_norm_eq_one_re_gt φ hφ (half_pos hε)
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (2 / ε)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h2_div_N : 2 / (N : ℝ) < ε := by
    have hN_gt : 2 / ε < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
      linarith
    rw [div_lt_iff₀ hN_pos]
    have h1 : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN_gt
    linarith
  -- Step 2: Partition `univ` into `N = N₀ + 1` measurable cells of equal `g`-mass `1 / N`.
  let ν : Measure α := μ.withDensity (fun t ↦ ‖(g : α → 𝕜) t‖ₑ)
  have hν_null : NullSingletonClass ν :=
    ⟨fun x ↦ withDensity_absolutelyContinuous μ _ (measure_singleton x)⟩
  have hν_univ : ν Set.univ = 1 := by
    have hg_fin : eLpNorm (g : α → 𝕜) 1 μ ≠ ∞ := Lp.eLpNorm_ne_top g
    have hg_toReal : (eLpNorm (g : α → 𝕜) 1 μ).toReal = 1 := by
      simpa [Lp.norm_def] using hg
    calc
      ν Set.univ = ∫⁻ t in Set.univ, ‖(g : α → 𝕜) t‖ₑ ∂μ :=
        withDensity_apply _ MeasurableSet.univ
      _ = eLpNorm (g : α → 𝕜) 1 μ := by
        rw [Measure.restrict_univ, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
      _ = ENNReal.ofReal 1 := by
        rw [← hg_toReal, ENNReal.ofReal_toReal hg_fin]
      _ = 1 := ENNReal.ofReal_one
  have hν_fin : ν Set.univ ≠ ∞ := by simp [hν_univ]
  have hmass_eq : ν Set.univ = ((N₀ + 1 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / (N : ℝ≥0∞)) := by
    rw [hν_univ]
    have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := by positivity
    have hN_fin : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    change (1 : ℝ≥0∞) = (N : ℝ≥0∞) * (1 / (N : ℝ≥0∞))
    rw [ENNReal.mul_div_cancel hN_ne0 hN_fin]
  obtain ⟨A, hAm, hAd, hAu, hAmass⟩ :=
    exists_partition_set_measure_eq ν N₀ MeasurableSet.univ hν_fin hmass_eq
  have hg_cell_norm : ∀ k : Fin N, ‖restrictSet (A k) (hAm k) g‖ = 1 / (N : ℝ) := by
    intro k
    rw [norm_restrictSet (hAm k) g]
    have hlint : (∫⁻ t in A k, ‖(g : α → 𝕜) t‖ₑ ∂μ) = 1 / (N : ℝ≥0∞) := by
      rw [← withDensity_apply _ (hAm k)]
      exact hAmass k
    rw [hlint, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
  -- Step 3: Decompose `u = ∑ k, u_k` and `1 = ‖u‖ = ∑ k, ‖u_k‖` across `A`.
  let uk : Fin N → Lp 𝕜 1 μ := fun k ↦ restrictSet (A k) (hAm k) u
  have hu_sum : ∑ k : Fin N, uk k = u := by
    rw [Lp.ext_iff]
    have hsum_ae := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin N)) uk
    have huk_ae : ∀ k : Fin N, ∀ᵐ t ∂μ, (uk k : α → 𝕜) t = (A k).indicator (u : α → 𝕜) t :=
      fun k ↦ restrictSet_coeFn (hAm k) u
    rw [← eventually_all] at huk_ae
    filter_upwards [hsum_ae, huk_ae] with t hst hkt
    rw [hst, Finset.sum_apply]
    have ht_univ : t ∈ ⋃ k : Fin N, A k := by rw [hAu]; exact mem_univ t
    obtain ⟨k₀, htk₀⟩ := mem_iUnion.mp ht_univ
    calc
      ∑ k : Fin N, (uk k : α → 𝕜) t
          = ∑ k : Fin N, (A k).indicator (u : α → 𝕜) t :=
            Finset.sum_congr rfl fun k _ ↦ hkt k
      _ = (A k₀).indicator (u : α → 𝕜) t := by
            refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_)
              (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)
            have ht_not : t ∉ A k := fun htk ↦ Set.disjoint_left.mp (hAd hk) htk htk₀
            simp [ht_not]
      _ = (u : α → 𝕜) t := indicator_of_mem htk₀ _
  have hu_norm_sum : ∑ k : Fin N, ‖uk k‖ = 1 := by
    have hu_fin : eLpNorm (u : α → 𝕜) 1 μ ≠ ∞ := Lp.eLpNorm_ne_top u
    have hcell_fin : ∀ k : Fin N, (∫⁻ t in A k, ‖(u : α → 𝕜) t‖ₑ ∂μ) ≠ ∞ := by
      intro k
      refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral (A k) _)
      rwa [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    have hlint_sum :
        (∑ k : Fin N, ∫⁻ t in A k, ‖(u : α → 𝕜) t‖ₑ ∂μ) = eLpNorm (u : α → 𝕜) 1 μ := by
      have hbiUnion :
          (∫⁻ t in ⋃ k ∈ (Finset.univ : Finset (Fin N)), A k, ‖(u : α → 𝕜) t‖ₑ ∂μ) =
            ∑ k ∈ (Finset.univ : Finset (Fin N)), ∫⁻ t in A k, ‖(u : α → 𝕜) t‖ₑ ∂μ :=
        lintegral_biUnion_finset (fun i _ j _ hij ↦ hAd hij) (fun k _ ↦ hAm k) _
      have huniv_eq : (⋃ k ∈ (Finset.univ : Finset (Fin N)), A k) = Set.univ := by
        simpa using hAu
      rw [← hbiUnion, huniv_eq, Measure.restrict_univ,
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u)]
    calc
      ∑ k : Fin N, ‖uk k‖
          = ∑ k : Fin N, (∫⁻ t in A k, ‖(u : α → 𝕜) t‖ₑ ∂μ).toReal :=
            Finset.sum_congr rfl fun k _ ↦ norm_restrictSet (hAm k) u
      _ = (∑ k : Fin N, ∫⁻ t in A k, ‖(u : α → 𝕜) t‖ₑ ∂μ).toReal :=
            (ENNReal.toReal_sum fun k _ ↦ hcell_fin k).symm
      _ = ‖u‖ := by rw [hlint_sum, Lp.norm_def]
      _ = 1 := hu_norm
  -- Step 4: Averaging gives `k : Fin N` with `(1 - ε / 2) * ‖uk k‖ < Re(φ (uk k))` and `uk k ≠ 0`.
  have hex_k : ∃ k : Fin N, (1 - ε / 2) * ‖uk k‖ < RCLike.re (φ (uk k)) := by
    by_contra hall
    push Not at hall
    have hsum_le : RCLike.re (φ u) ≤ 1 - ε / 2 := by
      calc
        RCLike.re (φ u) = ∑ k : Fin N, RCLike.re (φ (uk k)) := by
          rw [← hu_sum, map_sum, map_sum]
        _ ≤ ∑ k : Fin N, (1 - ε / 2) * ‖uk k‖ := Finset.sum_le_sum fun k _ ↦ hall k
        _ = (1 - ε / 2) * ∑ k : Fin N, ‖uk k‖ := by rw [← Finset.mul_sum]
        _ = 1 - ε / 2 := by rw [hu_norm_sum, mul_one]
    linarith
  obtain ⟨k, hk_re⟩ := hex_k
  have huk_pos : 0 < ‖uk k‖ := by
    by_contra hle0
    have hz : ‖uk k‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
    have h0 : uk k = 0 := norm_eq_zero.mp hz
    simp [h0] at hk_re
  -- Step 5: Normalize `x = ‖uk k‖⁻¹ • uk k` and split `‖x + g‖` across `A k` and `(A k)ᶜ`.
  let c : 𝕜 := (‖uk k‖ : 𝕜)⁻¹
  let x : Lp 𝕜 1 μ := c • uk k
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos huk_pos, inv_mul_cancel₀ huk_pos.ne']
  have hx_re : 1 - ε < RCLike.re (φ x) := by
    have hre_x : RCLike.re (φ x) = ‖uk k‖⁻¹ * RCLike.re (φ (uk k)) := by
      simp only [x, c, map_smul, smul_eq_mul]
      rw [← RCLike.ofReal_inv, RCLike.re_ofReal_mul]
    have hgt : 1 - ε / 2 < RCLike.re (φ x) := by
      rw [hre_x]
      calc
        1 - ε / 2 = ‖uk k‖⁻¹ * ((1 - ε / 2) * ‖uk k‖) := by
          field_simp [huk_pos.ne']
        _ < ‖uk k‖⁻¹ * RCLike.re (φ (uk k)) :=
          mul_lt_mul_of_pos_left hk_re (inv_pos.mpr huk_pos)
    linarith
  have hx_sum : 2 - ε < ‖x + g‖ := by
    have hsplit_xg := norm_eq_norm_restrictSet_add_compl (hAm k) (x + g)
    have hsplit_g := norm_eq_norm_restrictSet_add_compl (hAm k) g
    have hr_on :
        restrictSet (A k) (hAm k) (x + g) = x + restrictSet (A k) (hAm k) g := by
      rw [restrictSet_add, restrictSet_smul_idem]
    have hr_off :
        restrictSet (A k)ᶜ (hAm k).compl (x + g) = restrictSet (A k)ᶜ (hAm k).compl g := by
      rw [restrictSet_add, restrictSet_compl_smul_eq_zero, zero_add]
    have hon_ge : 1 - 1 / (N : ℝ) ≤ ‖x + restrictSet (A k) (hAm k) g‖ := by
      have htri := norm_sub_le (x + restrictSet (A k) (hAm k) g) (restrictSet (A k) (hAm k) g)
      rw [add_sub_cancel_right, hx_norm, hg_cell_norm k] at htri
      linarith
    have hoff_eq : ‖restrictSet (A k)ᶜ (hAm k).compl g‖ = 1 - 1 / (N : ℝ) := by
      linarith [hsplit_g, hg, hg_cell_norm k]
    have htwo : 2 * (1 / (N : ℝ)) = 2 / (N : ℝ) := by ring
    rw [hr_on, hr_off] at hsplit_xg
    linarith
  exact ⟨x, hx_norm, hx_re, hx_sum⟩

/-- Named form of Lozanovskii's theorem for `Lp 𝕜 1 μ` on a nonzero finite atomless standard Borel
measure space. -/
theorem hasDaugavetProperty_one {α 𝕜 : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ] [NeZero μ] [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 (Lp 𝕜 1 μ) :=
  inferInstance

/-- Concrete specialization of Lozanovskii's theorem to `L¹([0, 1], 𝕜)` with Lebesgue measure on the
unit interval. -/
theorem hasDaugavetProperty_one_unitInterval (𝕜 : Type*) [RCLike 𝕜] :
    Daugavet.HasDaugavetProperty 𝕜 (Lp 𝕜 1 (volume : Measure unitInterval)) :=
  inferInstance

end MeasureTheory.Lp

end PaperLib
