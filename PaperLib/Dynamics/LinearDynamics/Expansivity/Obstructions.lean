module

public import PaperLib.Dynamics.LinearDynamics.Expansivity.Basic

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.PerfectSpace

/-!
# Linear Dynamics: Dynamical Obstructions and Exponential Growth for Uniformly Expansive Operators

This module proves dynamical obstructions and exponential orbit growth for uniformly expansive
continuous linear automorphisms on Hausdorff locally convex spaces and normed spaces, following
Bernardes, Caraballo, Darji, Fávaro, and Peris and Bernardes, Cirilo, Darji, Messaoudi, and Pujals.

## Main declarations

- `Dynamics.IsUniformlyExpansiveCLM.isExpansiveCLM`: every uniformly expansive automorphism on a
  Hausdorff locally convex space is expansive.
- `Dynamics.IsUniformlyExpansiveCLM.not_isLiYorkePair`,
  `Dynamics.IsUniformlyExpansiveCLM.not_isLiYorkeChaotic`,
  `Dynamics.IsUniformlyExpansiveCLM.not_isTopologicallyTransitive`,
  `Dynamics.IsUniformlyExpansiveCLM.not_isHypercyclic`: dynamical obstructions for uniformly
  expansive automorphisms on Hausdorff locally convex spaces.
- `Dynamics.IsUniformlyExpansiveCLM.exists_norm_sphere_exp_growth`,
  `Dynamics.IsUniformlyExpansiveCLM.exists_exp_orbit_growth`: uniform exponential orbit growth on
  normed spaces.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section UniformExpansivityHausdorff

namespace Dynamics

section Helpers

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

private lemma mul_le_seminorm_of_le_inv_cast_smul (r : Seminorm 𝕜 X) {w : X} {c M : ℝ}
    (hc : 0 < c) (h : M ≤ r (((c : 𝕜))⁻¹ • w)) :
    M * c ≤ r w := by
  rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc] at h
  calc M * c ≤ (c⁻¹ * r w) * c := mul_le_mul_of_nonneg_right h hc.le
    _ = r w := by field_simp [hc.ne']

variable {ι : Type*} [TopologicalSpace X]

private lemma cle_zpow_neg_natCast_apply (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ (- (n : ℤ))) x = (T.symm ^ n) x := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  rfl

private lemma cle_mul_apply (T S : X ≃L[𝕜] X) (x : X) : (T * S) x = T (S x) :=
  rfl

private lemma cle_one_apply (x : X) : (1 : X ≃L[𝕜] X) x = x :=
  rfl

private lemma cle_pow_apply_symm_pow (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T ^ n) ((T.symm ^ n) x) = x := by
  have hinv : T.symm = T⁻¹ := rfl
  rw [hinv, inv_pow, ← cle_mul_apply, mul_inv_cancel, cle_one_apply]

private lemma cle_symm_pow_apply_pow (T : X ≃L[𝕜] X) (n : ℕ) (x : X) :
    (T.symm ^ n) ((T ^ n) x) = x :=
  cle_pow_apply_symm_pow T.symm n x

private lemma continuous_finset_sup_of_continuous (q : SeminormFamily 𝕜 X ι)
    (hq : ∀ i : ι, Continuous (q i)) (s : Finset ι) : Continuous ⇑(s.sup q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Seminorm.bot_eq_zero, FunLike.coe_zero]
    exact continuous_zero
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact (hq a).max ih

private lemma not_bddAbove_pow_of_inv_cast_smul_mem {r : Seminorm 𝕜 X} (U : X ≃L[𝕜] X)
    {S : Set X} {x : X} {c : ℝ} (hc : 0 < c) (hmem : ((c : 𝕜))⁻¹ • x ∈ S)
    (hU : ∀ M : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∀ y ∈ S, M ≤ r ((U ^ n) y)) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ r ((U ^ n) x)) := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (hU ((M + 1) / c)).exists
  have h1 := hn _ hmem
  rw [map_smul] at h1
  have hmul := mul_le_seminorm_of_le_inv_cast_smul r hc h1
  have hleft : ((M + 1) / c) * c = M + 1 := div_mul_cancel₀ _ hc.ne'
  have hle : r ((U ^ n) x) ≤ M := hM ⟨n, rfl⟩
  linarith

end Helpers

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T2Space X]

/-- On a Hausdorff topological module `X` over an `RCLike` field `𝕜` whose topology is induced by
a seminorm family `p`, every uniformly expansive continuous linear automorphism `T : X ≃L[𝕜] X` is
expansive. -/
theorem IsUniformlyExpansiveCLM.isExpansiveCLM {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    IsExpansiveCLM T :=
  isExpansiveCLM_iff.mpr fun x hx ↦ by
    obtain ⟨α, hα_ne⟩ := hp.separating_of_T1 x hx
    have hp_pos : 0 < p α x := lt_of_le_of_ne (apply_nonneg (p α) x) (Ne.symm hα_ne)
    obtain ⟨r, hr_cont, Spos, Sneg, hcov, hpos, hneg⟩ :=
      isUniformlyExpansiveCLM_iff.mp hue (p α) (hp.continuous_seminorm α)
    refine ⟨r, hr_cont, ?_⟩
    have hmem : ((p α x : 𝕜))⁻¹ • x ∈ (p α).unitSphere :=
      Seminorm.inv_cast_smul_mem_unitSphere hα_ne
    rw [hcov] at hmem
    rcases hmem with hy_pos | hy_neg
    · refine fun ⟨M, hM⟩ ↦ not_bddAbove_pow_of_inv_cast_smul_mem T hp_pos hy_pos hpos ⟨M, ?_⟩
      rintro _ ⟨n, rfl⟩
      simpa only [zpow_natCast] using hM ⟨(n : ℤ), rfl⟩
    · refine fun ⟨M, hM⟩ ↦ not_bddAbove_pow_of_inv_cast_smul_mem T.symm hp_pos hy_neg hneg ⟨M, ?_⟩
      rintro _ ⟨n, rfl⟩
      simpa only [cle_zpow_neg_natCast_apply] using hM ⟨- (n : ℤ), rfl⟩

/-- On a Hausdorff topological module `X` over an `RCLike` field `𝕜` whose topology is induced by
a seminorm family `p`, a uniformly expansive continuous linear automorphism `T : X ≃L[𝕜] X` admits
no Li-Yorke pair. -/
theorem IsUniformlyExpansiveCLM.not_isLiYorkePair {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p)
    (x y : X) :
    ¬ IsLiYorkePair (T : X →L[𝕜] X) x y := by
  classical
  intro hxy_ly
  have hz_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy_ly.ne
  obtain ⟨h1, U, hU, hfreq⟩ :=
    isLiYorkePair_iff.mp ((isLiYorkePair_iff_sub_zero _ x y).mp hxy_ly)
  let z : X := x - y
  obtain ⟨⟨sU, εU⟩, hεU, hU_sub⟩ := hp.hasBasis_zero_ball.mem_iff.mp hU
  let q : Seminorm 𝕜 X := sU.sup p
  obtain ⟨r, hr_cont, Spos, Sneg, hcov, hpos, hneg⟩ :=
    isUniformlyExpansiveCLM_iff.mp hue q (continuous_finset_sup_of_continuous p
      hp.continuous_seminorm sU)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (hpos 1)
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hneg (r z / εU + 1))
  have hfreq' : ∃ᶠ n : ℕ in Filter.atTop, K2 ≤ n ∧ ((T : X →L[𝕜] X) ^ n) z ∉ U :=
    (hfreq.and_eventually (Filter.eventually_ge_atTop K2)).mono fun n ⟨hnU, hnK⟩ ↦
      ⟨hnK, by simpa only [z, map_zero, sub_zero] using hnU⟩
  obtain ⟨m, hmK2, hmU⟩ := hfreq'.exists
  rw [← cle_pow_apply_eq_clm_pow_apply] at hmU
  have hq_ge : εU ≤ q ((T ^ m) z) := by
    by_contra! hlt
    exact hmU (hU_sub (by simpa [q, Seminorm.mem_ball_zero] using hlt))
  have hq_pos : 0 < q ((T ^ m) z) := lt_of_lt_of_le hεU hq_ge
  let F : Finset X := (Finset.range (m + K1)).image fun j : ℕ ↦ (T ^ j) z
  have h0_notMem : (0 : X) ∉ (F : Set X) := by
    simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range, not_exists,
      not_and]
    exact fun j _ hj ↦ hz_ne ((T ^ j).map_eq_zero_iff.mp hj)
  let W : Set X := r.ball 0 (εU / 2) ∩ (F : Set X)ᶜ
  have hW_nhds : W ∈ nhds (0 : X) :=
    Filter.inter_mem (Seminorm.ball_mem_nhds hr_cont (by positivity))
      (F.finite_toSet.isClosed.isOpen_compl.mem_nhds h0_notMem)
  obtain ⟨n, _, hnW⟩ := h1 W hW_nhds
  rw [map_zero, sub_zero, ← cle_pow_apply_eq_clm_pow_apply] at hnW
  have hn_ge : m + K1 ≤ n := by
    by_contra! hlt
    exact hnW.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hlt, rfl⟩))
  have hr_lt : r ((T ^ n) z) < εU / 2 := by simpa only [z, Seminorm.mem_ball_zero] using hnW.1
  let w : X := (T ^ m) z
  have hu_mem : ((q w : 𝕜))⁻¹ • w ∈ q.unitSphere :=
    Seminorm.inv_cast_smul_mem_unitSphere hq_pos.ne'
  rw [hcov] at hu_mem
  rcases hu_mem with hu_pos | hu_neg
  · have hstep := hK1 (n - m) (by omega) _ hu_pos
    have hpow_eq : (T ^ (n - m)) w = (T ^ n) z := by
      dsimp [w]
      rw [← cle_mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [map_smul, hpow_eq] at hstep
    have hge : 1 * q w ≤ r ((T ^ n) z) := mul_le_seminorm_of_le_inv_cast_smul r hq_pos hstep
    dsimp only [w] at hge
    linarith
  · have hstep := hK2 m hmK2 _ hu_neg
    rw [map_smul, cle_symm_pow_apply_pow] at hstep
    have hmul : (r z / εU + 1) * q w ≤ r z := mul_le_seminorm_of_le_inv_cast_smul r hq_pos hstep
    have hnonneg : 0 ≤ r z / εU + 1 := by
      have : 0 ≤ r z := apply_nonneg r z
      positivity
    have hge : (r z / εU + 1) * εU ≤ r z :=
      le_trans (mul_le_mul_of_nonneg_left hq_ge hnonneg) hmul
    have hleft : (r z / εU + 1) * εU = r z + εU := by field_simp [hεU.ne']
    linarith

/-- On a Hausdorff topological module `X` over an `RCLike` field `𝕜` whose topology is induced by
a seminorm family `p`, no uniformly expansive continuous linear automorphism `T : X ≃L[𝕜] X` is
Li-Yorke chaotic. -/
theorem IsUniformlyExpansiveCLM.not_isLiYorkeChaotic {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    ¬ IsLiYorkeChaotic (T : X →L[𝕜] X) := by
  rw [isLiYorkeChaotic_iff]
  rintro ⟨S, hunc, hpair⟩
  have hnt : S.Nontrivial := by
    by_contra hnot
    exact hunc (Set.not_nontrivial_iff.mp hnot).countable
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact hue.not_isLiYorkePair hp x y (hpair hx hy hxy)

end Dynamics

end UniformExpansivityHausdorff

section UniformExpansivityNotTransitive

namespace Dynamics

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [T2Space X]
  [Nontrivial X]

/-- On a nontrivial Hausdorff topological module `X` over an `RCLike` field `𝕜` whose topology is
induced by a seminorm family `p`, no uniformly expansive continuous linear automorphism
`T : X ≃L[𝕜] X` is topologically transitive. -/
theorem IsUniformlyExpansiveCLM.not_isTopologicallyTransitive {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    ¬ IsTopologicallyTransitive (⇑(T : X →L[𝕜] X)) := by
  intro htrans
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  obtain ⟨α, hα_ne⟩ := hp.separating_of_T1 x₀ hx₀
  have hp_pos : 0 < p α x₀ := lt_of_le_of_ne (apply_nonneg (p α) x₀) (Ne.symm hα_ne)
  let y₀ : X := ((2 / p α x₀ : ℝ) : 𝕜) • x₀
  have hy₀_norm : p α y₀ = 2 := by
    dsimp [y₀]
    rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    field_simp [hp_pos.ne']
  obtain ⟨r, hr_cont, Spos, Sneg, hcov, hpos, hneg⟩ :=
    isUniformlyExpansiveCLM_iff.mp hue (p α) (hp.continuous_seminorm α)
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp (hpos 1)
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hneg (r y₀ + 2))
  let U : Set X := {x : X | r x < r y₀ + 1}
  have hU_open : IsOpen U := isOpen_lt hr_cont continuous_const
  let V₁ : Set X := (⇑(T ^ K2)) ⁻¹' {x : X | 1 < p α x}
  have hV₁_open : IsOpen V₁ :=
    (isOpen_lt continuous_const (hp.continuous_seminorm α)).preimage (T ^ K2).continuous
  have hV₁_ne : V₁.Nonempty := ⟨(T.symm ^ K2) y₀, by
    change 1 < p α ((T ^ K2) ((T.symm ^ K2) y₀))
    rw [cle_pow_apply_symm_pow, hy₀_norm]
    norm_num⟩
  obtain ⟨n₁, _, ⟨x₁, hx₁_U, rfl⟩, hz₁_V₁⟩ :=
    (isTopologicallyTransitive_clm_iff _).mp htrans U V₁ hU_open ⟨y₀, by dsimp [U]; linarith⟩
      hV₁_open hV₁_ne
  rw [← cle_pow_apply_eq_clm_pow_apply] at hz₁_V₁
  let m : ℕ := n₁ + K2
  have hp_w₁ : 1 < p α ((T ^ m) x₁) := by
    dsimp [m]
    rw [add_comm, pow_add, cle_mul_apply]
    exact hz₁_V₁
  let B₁ : Set X := (⇑(T ^ (m + K1))) ⁻¹' {x : X | r x < 1}
  have hB₁_open : IsOpen B₁ :=
    (isOpen_lt hr_cont continuous_const).preimage (T ^ (m + K1)).continuous
  let U₂ : Set X := {x : X | 1 < p α ((T ^ m) x) ∧ r x < r y₀ + 1}
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const ((hp.continuous_seminorm α).comp (T ^ m).continuous)).inter hU_open
  obtain ⟨n₂, _, ⟨x₂, ⟨hp_w₂, hrx₂⟩, rfl⟩, hz₂_B₁⟩ :=
    (isTopologicallyTransitive_clm_iff _).mp htrans U₂ B₁ hU₂_open ⟨x₁, hp_w₁, hx₁_U⟩ hB₁_open
      ⟨0, by simp [B₁]⟩
  rw [← cle_pow_apply_eq_clm_pow_apply] at hz₂_B₁
  let N : ℕ := n₂ + (m + K1)
  have hr_final : r ((T ^ N) x₂) < 1 := by
    dsimp [N]
    rw [add_comm n₂ (m + K1), pow_add, cle_mul_apply]
    exact hz₂_B₁
  let w₂ : X := (T ^ m) x₂
  have hp_w₂_pos : 0 < p α w₂ := lt_trans zero_lt_one hp_w₂
  have hu_mem : ((p α w₂ : 𝕜))⁻¹ • w₂ ∈ (p α).unitSphere :=
    Seminorm.inv_cast_smul_mem_unitSphere hp_w₂_pos.ne'
  rw [hcov] at hu_mem
  rcases hu_mem with hu_pos | hu_neg
  · have hstep := hK1 (n₂ + K1) (by omega) _ hu_pos
    have hpow_eq : (T ^ (n₂ + K1)) w₂ = (T ^ N) x₂ := by
      dsimp [w₂, N]
      rw [← cle_mul_apply, ← pow_add]
      congr 2
      omega
    rw [map_smul, hpow_eq] at hstep
    have hge : 1 * p α w₂ ≤ r ((T ^ N) x₂) :=
      mul_le_seminorm_of_le_inv_cast_smul r hp_w₂_pos hstep
    linarith
  · have hstep := hK2 m (by omega) _ hu_neg
    have hpow_eq : (T.symm ^ m) (((p α w₂ : 𝕜))⁻¹ • w₂) = ((p α w₂ : 𝕜))⁻¹ • x₂ := by
      rw [map_smul, cle_symm_pow_apply_pow]
    rw [hpow_eq] at hstep
    have hmul : (r y₀ + 2) * p α w₂ ≤ r x₂ :=
      mul_le_seminorm_of_le_inv_cast_smul r hp_w₂_pos hstep
    have hnonneg : 0 ≤ r y₀ + 2 := by
      have : 0 ≤ r y₀ := apply_nonneg r y₀
      linarith
    have hge : (r y₀ + 2) * 1 ≤ r x₂ :=
      le_trans (mul_le_mul_of_nonneg_left hp_w₂.le hnonneg) hmul
    linarith

private lemma isTopologicallyTransitive_of_isHypercyclic {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) {S : X →L[𝕜] X} (hhc : IsHypercyclic S) :
    IsTopologicallyTransitive (⇑S) := by
  have : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have : ContinuousSMul 𝕜 X := hp.continuousSMul
  have : PerfectSpace X := perfectSpace_of_module 𝕜 X
  obtain ⟨x, hx⟩ := isHypercyclic_iff.mp hhc
  have hxd : Dense (Set.range fun n : ℕ ↦ (S ^ n) x) := isHypercyclicVector_iff.mp hx
  rw [isTopologicallyTransitive_clm_iff]
  intro U V hU hUne hV ⟨v, hv⟩
  obtain ⟨_, huU, ⟨n₁, rfl⟩⟩ := hxd.inter_open_nonempty U hU hUne
  let F : Set X := (fun j : ℕ ↦ (S ^ j) x) '' (Finset.range (n₁ + 1) : Set ℕ)
  have hF_fin : F.Finite := (Finset.finite_toSet _).image _
  have hW_nhds : V \ (F \ {v}) ∈ nhds v :=
    (hV.sdiff hF_fin.sdiff.isClosed).mem_nhds ⟨hv, fun h ↦ h.2 rfl⟩
  obtain ⟨w, hw_ne, hwV, hwFv⟩ :=
    (PerfectSpace.not_isolated v).nonempty_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hW_nhds))
  have hVF_ne : (V \ F).Nonempty := ⟨w, hwV, fun hwF ↦ hwFv ⟨hwF, hw_ne⟩⟩
  obtain ⟨_, ⟨hvV, hvF⟩, ⟨n₂, rfl⟩⟩ :=
    hxd.inter_open_nonempty (V \ F) (hV.sdiff hF_fin.isClosed) hVF_ne
  have hlt : n₁ < n₂ := by
    by_contra hge
    exact hvF ⟨n₂, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  refine ⟨n₂ - n₁, (S ^ n₂) x, ⟨(S ^ n₁) x, huU, ?_⟩, hvV⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel hlt.le]

/-- On a nontrivial Hausdorff topological module `X` over an `RCLike` field `𝕜` whose topology is
induced by a seminorm family `p`, no uniformly expansive continuous linear automorphism
`T : X ≃L[𝕜] X` is hypercyclic. -/
theorem IsUniformlyExpansiveCLM.not_isHypercyclic {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    ¬ IsHypercyclic (T : X →L[𝕜] X) :=
  fun hhc ↦ hue.not_isTopologicallyTransitive hp
    (isTopologicallyTransitive_of_isHypercyclic hp hhc)

end Dynamics

end UniformExpansivityNotTransitive

section NormedExponentialGrowth

namespace Dynamics

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma inv_norm_smul_mem_sphere {w : X} (hw : ‖w‖ ≠ 0) :
    ((‖w‖ : 𝕜))⁻¹ • w ∈ Metric.sphere (0 : X) 1 := by
  rw [← Seminorm.unitSphere_normSeminorm_eq_sphere (𝕜 := 𝕜)]
  exact Seminorm.inv_cast_smul_mem_unitSphere (p := normSeminorm 𝕜 X) hw

private lemma iter_block_growth_of_sphere_split {T : X ≃L[𝕜] X} {Spos Sneg : Set X} {N : ℕ}
    (hcov : Metric.sphere (0 : X) 1 = Spos ∪ Sneg)
    (hT_pos : ∀ x ∈ Spos, 2 ≤ ‖(T ^ N) x‖)
    (hT_neg : ∀ x ∈ Sneg, 2 ≤ ‖(T.symm ^ N) x‖)
    {x : X} (hx : x ∈ Spos) (k : ℕ) :
    (2 : ℝ) ^ k ≤ ‖(T ^ (k * N)) x‖ := by
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hcov.symm ▸ Or.inl hx)
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hstep_all : ∀ j : ℕ, 2 * ‖(T ^ (j * N)) x‖ ≤ ‖(T ^ ((j + 1) * N)) x‖ := by
    intro j
    induction j with
    | zero =>
      simpa only [Nat.zero_mul, pow_zero, cle_one_apply, hx1, mul_one, Nat.zero_add, one_mul] using
        hT_pos x hx
    | succ m ih =>
      let w : X := (T ^ ((m + 1) * N)) x
      have hm_pos : 0 < ‖w‖ :=
        norm_pos_iff.mpr ((T ^ ((m + 1) * N)).map_eq_zero_iff.not.mpr hx_ne)
      let u : X := ((‖w‖ : 𝕜))⁻¹ • w
      have hu_sph : u ∈ Metric.sphere (0 : X) 1 := inv_norm_smul_mem_sphere hm_pos.ne'
      rw [hcov] at hu_sph
      rcases hu_sph with hu_pos | hu_neg
      · have hstep := hT_pos u hu_pos
        have hpow_eq : (T ^ N) u = ((‖w‖ : 𝕜))⁻¹ • (T ^ ((m + 2) * N)) x := by
          dsimp [u, w]
          rw [map_smul, ← cle_mul_apply, ← pow_add]
          congr 3
          ring
        rw [hpow_eq, ← coe_normSeminorm 𝕜 X] at hstep
        simpa only [coe_normSeminorm] using
          mul_le_seminorm_of_le_inv_cast_smul (normSeminorm 𝕜 X) hm_pos hstep
      · exfalso
        have hstep := hT_neg u hu_neg
        have hpow_eq : (T.symm ^ N) u = ((‖w‖ : 𝕜))⁻¹ • (T ^ (m * N)) x := by
          dsimp [u, w]
          have hadd : (m + 1) * N = N + m * N := by ring
          rw [map_smul, hadd, pow_add, cle_mul_apply, cle_symm_pow_apply_pow]
        rw [hpow_eq, ← coe_normSeminorm 𝕜 X] at hstep
        have hback : 2 * ‖w‖ ≤ ‖(T ^ (m * N)) x‖ := by
          simpa only [coe_normSeminorm] using
            mul_le_seminorm_of_le_inv_cast_smul (normSeminorm 𝕜 X) hm_pos hstep
        dsimp [w] at hback
        linarith
  induction k with
  | zero => rw [pow_zero, Nat.zero_mul, pow_zero, cle_one_apply, hx1]
  | succ k ih =>
    calc (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * ‖(T ^ (k * N)) x‖ := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ‖(T ^ ((k + 1) * N)) x‖ := hstep_all k

private lemma clm_pow_norm_bound {S : X →L[𝕜] X} {C : ℝ} (hC : 1 ≤ C)
    (hS : ∀ y : X, ‖S y‖ ≤ C * ‖y‖) (j : ℕ) (y : X) :
    ‖(S ^ j) y‖ ≤ C ^ j * ‖y‖ := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate]
    calc ‖S ((S ^ j) y)‖ ≤ C * ‖(S ^ j) y‖ := hS _
      _ ≤ C * (C ^ j * ‖y‖) := mul_le_mul_of_nonneg_left (ih y) (le_trans zero_le_one hC)
      _ = C ^ (j + 1) * ‖y‖ := by ring

private lemma exp_growth_of_sphere_split (U : X ≃L[𝕜] X) {S₁ S₂ : Set X} {N : ℕ} (hN1 : 1 ≤ N)
    (hcov : Metric.sphere (0 : X) 1 = S₁ ∪ S₂)
    (hU_pos : ∀ y ∈ S₁, 2 ≤ ‖(U ^ N) y‖) (hU_neg : ∀ y ∈ S₂, 2 ≤ ‖(U.symm ^ N) y‖)
    {M : ℝ} (hM1 : 1 ≤ M) (hU_le : ∀ y : X, ‖(U : X →L[𝕜] X) y‖ ≤ M * ‖y‖)
    {r : ℝ} (hr_gt1 : 1 < r) (hr_pow_N : r ^ N = 2)
    {x : X} (hx : x ∈ S₁) (n : ℕ) :
    (1 / (2 * M ^ N)) * r ^ n ≤ ‖(U ^ n) x‖ := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let q : ℕ := n / N
  let rem : ℕ := n % N
  have hdiv : q * N + rem = n := by dsimp [q, rem]; rw [mul_comm, Nat.div_add_mod]
  have hrem_lt : rem < N := Nat.mod_lt n (by omega)
  have hblock : (2 : ℝ) ^ (q + 1) ≤ ‖(U ^ ((q + 1) * N)) x‖ :=
    iter_block_growth_of_sphere_split hcov hU_pos hU_neg hx (q + 1)
  have hq1N : (q + 1) * N = q * N + N := Nat.succ_mul q N
  have hsplit : (q + 1) * N = (N - rem) + n := by omega
  have hub : ‖(U ^ ((q + 1) * N)) x‖ ≤ M ^ N * ‖(U ^ n) x‖ := by
    rw [hsplit, pow_add, cle_mul_apply, cle_pow_apply_eq_clm_pow_apply]
    exact le_trans (clm_pow_norm_bound hM1 hU_le (N - rem) ((U ^ n) x))
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (by omega)) (norm_nonneg _))
  have hr_mono : r ^ n ≤ (2 : ℝ) ^ (q + 1) := by
    have hn_le : n ≤ (q + 1) * N := by omega
    calc r ^ n ≤ r ^ ((q + 1) * N) := pow_le_pow_right₀ hr_gt1.le hn_le
      _ = (r ^ N) ^ (q + 1) := by rw [mul_comm, pow_mul]
      _ = (2 : ℝ) ^ (q + 1) := by rw [hr_pow_N]
  have h2q : r ^ n ≤ 2 * (M ^ N * ‖(U ^ n) x‖) := by
    have h1 : (2 : ℝ) ^ (q + 1) ≤ M ^ N * ‖(U ^ n) x‖ := le_trans hblock hub
    have hnonneg : 0 ≤ M ^ N * ‖(U ^ n) x‖ := by positivity
    linarith
  calc (1 / (2 * M ^ N)) * r ^ n
      ≤ (1 / (2 * M ^ N)) * (2 * (M ^ N * ‖(U ^ n) x‖)) :=
        mul_le_mul_of_nonneg_left h2q (by positivity)
    _ = ‖(U ^ n) x‖ := by
        have hMN_ne : M ^ N ≠ 0 := pow_ne_zero N hM_pos.ne'
        field_simp [hMN_ne]

/-- Uniform exponential growth on the unit sphere for uniformly expansive automorphisms on normed
spaces: if `T : X ≃L[𝕜] X` is uniformly expansive on a normed space `X` over an `RCLike` field `𝕜`,
then `Metric.sphere (0 : X) 1` splits as `Spos ∪ Sneg` with constants `c > 0` and `r > 1` such that
`c * r ^ n ≤ ‖(T ^ n) x‖` on `Spos` and `c * r ^ n ≤ ‖(T.symm ^ n) x‖` on `Sneg` for all `n : ℕ`.
-/
theorem IsUniformlyExpansiveCLM.exists_norm_sphere_exp_growth {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) :
    ∃ (Spos Sneg : Set X) (c r : ℝ),
      0 < c ∧ 1 < r ∧ Metric.sphere (0 : X) 1 = Spos ∪ Sneg ∧
        (∀ x ∈ Spos, ∀ n : ℕ, c * r ^ n ≤ ‖(T ^ n) x‖) ∧
          (∀ x ∈ Sneg, ∀ n : ℕ, c * r ^ n ≤ ‖(T.symm ^ n) x‖) := by
  obtain ⟨Spos, Sneg, hcov, hpos, hneg⟩ := (isUniformlyExpansiveCLM_normed_iff T).mp hue
  obtain ⟨Npos, hNpos⟩ := Filter.eventually_atTop.mp (hpos 2)
  obtain ⟨Nneg, hNneg⟩ := Filter.eventually_atTop.mp (hneg 2)
  let N : ℕ := max (max Npos Nneg) 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN1)
  have hT_pos : ∀ x ∈ Spos, 2 ≤ ‖(T ^ N) x‖ :=
    fun x hx ↦ hNpos N (le_trans (le_max_left _ _) (le_max_left _ _)) x hx
  have hT_neg : ∀ x ∈ Sneg, 2 ≤ ‖(T.symm ^ N) x‖ :=
    fun x hx ↦ hNneg N (le_trans (le_max_right _ _) (le_max_left _ _)) x hx
  obtain ⟨C₁, _, hC₁_bound⟩ := (T : X →L[𝕜] X).bound
  obtain ⟨C₂, _, hC₂_bound⟩ := (T.symm : X →L[𝕜] X).bound
  let M : ℝ := max (max C₁ C₂) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hT_le : ∀ y : X, ‖(T : X →L[𝕜] X) y‖ ≤ M * ‖y‖ := fun y ↦
    le_trans (hC₁_bound y)
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (norm_nonneg y))
  have hTsymm_le : ∀ y : X, ‖(T.symm : X →L[𝕜] X) y‖ ≤ M * ‖y‖ := fun y ↦
    le_trans (hC₂_bound y)
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (norm_nonneg y))
  let r : ℝ := (2 : ℝ) ^ (1 / (N : ℝ))
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  have hr_pow_N : r ^ N = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hN_pos.ne',
      Real.rpow_one]
  have hcov' : Metric.sphere (0 : X) 1 = Sneg ∪ Spos := by rw [hcov, Set.union_comm]
  refine ⟨Spos, Sneg, 1 / (2 * M ^ N), r, by positivity, hr_gt1, hcov,
    fun x hx n ↦ exp_growth_of_sphere_split T hN1 hcov hT_pos hT_neg hM1 hT_le hr_gt1 hr_pow_N
      hx n,
    fun x hx n ↦ exp_growth_of_sphere_split T.symm hN1 hcov' hT_neg hT_pos hM1 hTsymm_le hr_gt1
      hr_pow_N hx n⟩

private lemma exp_orbit_bound_of_inv_norm_smul (U : X ≃L[𝕜] X) {x : X} (hx : 0 < ‖x‖)
    {c r : ℝ} (h : ∀ n : ℕ, c * r ^ n ≤ ‖(U ^ n) (((‖x‖ : 𝕜))⁻¹ • x)‖) (n : ℕ) :
    c * r ^ n * ‖x‖ ≤ ‖(U ^ n) x‖ := by
  have h1 := h n
  rw [map_smul, ← coe_normSeminorm 𝕜 X] at h1
  simpa only [coe_normSeminorm] using
    mul_le_seminorm_of_le_inv_cast_smul (normSeminorm 𝕜 X) hx h1

/-- Homogeneous scaling corollary of
`Dynamics.IsUniformlyExpansiveCLM.exists_norm_sphere_exp_growth`: on a normed space `X` over an
`RCLike` field `𝕜`, uniform expansivity of `T : X ≃L[𝕜] X` yields constants `c > 0` and `r > 1`
such that for every `x : X`, either `c * r ^ n * ‖x‖ ≤ ‖(T ^ n) x‖` for all `n : ℕ` or
`c * r ^ n * ‖x‖ ≤ ‖(T.symm ^ n) x‖` for all `n : ℕ`. -/
theorem IsUniformlyExpansiveCLM.exists_exp_orbit_growth {T : X ≃L[𝕜] X}
    (hue : IsUniformlyExpansiveCLM T) :
    ∃ c r : ℝ, 0 < c ∧ 1 < r ∧ ∀ x : X,
      (∀ n : ℕ, c * r ^ n * ‖x‖ ≤ ‖(T ^ n) x‖) ∨
        (∀ n : ℕ, c * r ^ n * ‖x‖ ≤ ‖(T.symm ^ n) x‖) := by
  obtain ⟨Spos, Sneg, c, r, hc, hr, hcov, hpos, hneg⟩ := hue.exists_norm_sphere_exp_growth
  refine ⟨c, r, hc, hr, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · exact Or.inl fun n ↦ by simp [hx]
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ((‖x‖ : 𝕜))⁻¹ • x ∈ Metric.sphere (0 : X) 1 := inv_norm_smul_mem_sphere hnorm_pos.ne'
    rw [hcov] at hu
    exact hu.elim
      (fun hu_pos ↦ Or.inl (exp_orbit_bound_of_inv_norm_smul T hnorm_pos (hpos _ hu_pos)))
      (fun hu_neg ↦ Or.inr (exp_orbit_bound_of_inv_norm_smul T.symm hnorm_pos (hneg _ hu_neg)))

end Dynamics

end NormedExponentialGrowth
