/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Compactification.StoneCech
public import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Basic

import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import PaperLib.Analysis.Normed.BanachLattice.AutomaticContinuity
import PaperLib.Topology.Connected.Lindenstrauss
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Multiplier

/-!
# Stone–Čech Metric Characterization, $C_b(X, \mathbb{R})$ Lattice Isomorphisms, and Witnesses

This module proves the Groenewegen–van Rooij zero-singleton characterization of metric-space points
inside `StoneCech X`, classifies `ℝ`-linear lattice isomorphisms on $C_b(X, \mathbb{R}) = (X \to_b
\mathbb{R})$ between metric spaces, establishes invariance of and unique determination on
$C_0(X, \mathbb{R})$ in the locally compact case, and provides explicit positive and sharpness
witnesses, all under standard Lean axioms.

## Main definitions

- `BoundedContinuousFunction.toContinuousLinearEquiv`: automatic topological upgrade for
  `⊔`-preserving `ℝ`-linear equivalences `(X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)`.
- `BoundedContinuousFunction.latticeHomeomorph`, `BoundedContinuousFunction.latticeWeight`:
  the canonical homeomorphism `Y ≃ₜ X` and strictly positive bounded weight `Y →ᵇ ℝ`
  representing a linear lattice isomorphism `(X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)`.
- `ZeroAtInftyContinuousMap.shiftScaleRealEquiv`, `BoundedContinuousFunction.shiftSinWeight`,
  `BoundedContinuousFunction.shiftSinScaleRealEquiv`: nontrivial weighted-shift witnesses on
  `C₀(ℝ, ℝ)` and `ℝ →ᵇ ℝ`.

## Main results

- `StoneCech.mem_range_stoneCechUnit_iff_exists_zero_singleton`: a point `α : StoneCech X` lies
  in `Set.range stoneCechUnit` iff `{α}` is the zero set of some `f : C(StoneCech X, ℝ)`.
- `BoundedContinuousFunction.continuous_of_map_sup`: automatic continuity for `⊔`-preserving
  `ℝ`-linear maps `(X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ)`.
- `BoundedContinuousFunction.apply_eq_latticeWeight_mul`,
  `BoundedContinuousFunction.latticeWeight_pos`,
  `BoundedContinuousFunction.exists_lower_bound_latticeWeight`,
  `BoundedContinuousFunction.norm_latticeWeight`,
  `BoundedContinuousFunction.existsUnique_latticeEquiv`: representation theorem, operator norm
  identity $\|a\| = \|T\|$, and uniqueness on $C_b(X, \mathbb{R})$.
- `BoundedContinuousFunction.latticeHomeomorph_refl`,
  `BoundedContinuousFunction.latticeWeight_refl`,
  `BoundedContinuousFunction.latticeHomeomorph_symm`,
  `BoundedContinuousFunction.latticeWeight_symm_apply`,
  `BoundedContinuousFunction.latticeHomeomorph_trans`,
  `BoundedContinuousFunction.latticeWeight_trans_apply`,
  `BoundedContinuousFunction.latticeWeight_eq_one_of_isometry`: functoriality and isometricity.
- `BoundedContinuousFunction.range_comp_toBCF`, `BoundedContinuousFunction.eq_of_eqOn_range_toBCF`:
  $C_0$-invariance and locally compact uniqueness.
- `ZeroAtInftyContinuousMap.not_map_sup_negLinearIsometryEquiv`,
  `ZeroAtInftyContinuousMap.not_map_sup_negLinearEquiv`,
  `BoundedContinuousFunction.opNorm_toContinuousLinearEquiv_shiftSinScaleRealEquiv`: sharpness and
  operator-norm witnesses.

## References

- I. Kaplansky, *Lattices of continuous functions*, Bull. Amer. Math. Soc. **53** (1947),
  617–623, `doi:10.1090/s0002-9904-1947-08856-x`.
- R. C. Walker, *The Stone–Čech Compactification*, Springer (1974),
  `doi:10.1007/978-3-642-61935-9`.
- K. Jarosz, *Automatic Continuity of Separating Linear Isomorphisms*, Canad. Math. Bull. **33**
  (1990), 139–144, `doi:10.4153/cmb-1990-024-2`.
- P. Meyer-Nieberg, *Banach Lattices*, Springer (1991), `doi:10.1007/978-3-642-76724-1`.
* Timur Oikhberg, Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces*, arXiv:2405.11148
  (2024) (source licensed under CC BY 4.0).

## Tags

Stone-Cech compactification, bounded continuous functions, Banach lattice, lattice isomorphism
-/

public section

open Filter Metric Set TopologicalSpace
open scoped Topology ZeroAtInfty BoundedContinuousFunction

/-! ### Stone–Čech metric zero-singleton characterization -/

namespace StoneCech

private lemma exists_zero_singleton_of_mem_range {X : Type*} [MetricSpace X] (x₀ : X) :
    ∃ f : C(StoneCech X, ℝ), f (stoneCechUnit x₀) = 0 ∧
      ∀ β : StoneCech X, f β = 0 → β = stoneCechUnit x₀ := by
  let g : X → unitInterval := fun x ↦
    ⟨min (dist x x₀) 1, le_min dist_nonneg zero_le_one, min_le_right _ _⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk ((continuous_id.dist continuous_const).min continuous_const) _
  let f : C(StoneCech X, ℝ) :=
    ⟨fun β ↦ ((stoneCechExtend (β := unitInterval) hg_cont β : unitInterval) : ℝ),
      continuous_subtypeVal.comp (continuous_stoneCechExtend hg_cont)⟩
  refine ⟨f, ?_, fun β hβ ↦ ?_⟩
  · change ((stoneCechExtend (β := unitInterval) hg_cont (stoneCechUnit x₀) : unitInterval) : ℝ) = 0
    rw [stoneCechExtend_stoneCechUnit]
    simp [g]
  · by_contra hne
    obtain ⟨U, V, hU_open, hV_open, hβU, hx₀V, hUV⟩ := t2_separation hne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      ((continuous_stoneCechUnit.isOpen_preimage V hV_open).mem_nhds hx₀V)
    let r₀ : ℝ := min r 1
    have hr₀_pos : 0 < r₀ := lt_min hr_pos zero_lt_one
    have hge_r₀ : U ∩ Set.range (stoneCechUnit : X → StoneCech X) ⊆
        {γ : StoneCech X | r₀ ≤ f γ} := by
      rintro _ ⟨hγU, x, rfl⟩
      have hdist : r ≤ dist x x₀ := not_lt.mp fun hlt ↦
        Set.disjoint_left.mp hUV hγU (hr_sub (mem_ball.mpr hlt))
      change r₀ ≤ ((stoneCechExtend (β := unitInterval) hg_cont (stoneCechUnit x) :
        unitInterval) : ℝ)
      rw [stoneCechExtend_stoneCechUnit]
      exact le_min ((min_le_left r 1).trans hdist) (min_le_right r 1)
    have hβ_cl : β ∈ closure (U ∩ Set.range (stoneCechUnit : X → StoneCech X)) := by
      rw [_root_.mem_closure_iff]
      intro W hW_open hβW
      obtain ⟨_, ⟨hγU, hγW⟩, x, rfl⟩ :=
        denseRange_stoneCechUnit.inter_open_nonempty (U ∩ W) (hU_open.inter hW_open)
          ⟨β, hβU, hβW⟩
      exact ⟨stoneCechUnit x, hγW, hγU, x, rfl⟩
    have hle : r₀ ≤ f β :=
      closure_minimal hge_r₀ (isClosed_le continuous_const f.continuous) hβ_cl
    linarith

private lemma tendsto_stoneCechUnit_of_tendsto_zero {X : Type*} [TopologicalSpace X]
    {α : StoneCech X} {h : StoneCech X → ℝ} (hh_cont : Continuous h)
    (hh_zero_iff : ∀ β : StoneCech X, h β = 0 ↔ β = α) {x : ℕ → X}
    (hx_lim_h : Tendsto (fun n : ℕ ↦ h (stoneCechUnit (x n))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ stoneCechUnit (x n)) atTop (𝓝 α) := by
  by_contra hnot_lim
  rw [_root_.tendsto_nhds] at hnot_lim
  push Not at hnot_lim
  obtain ⟨U, hU_open, hαU, hfreq⟩ := hnot_lim
  let S : Set ℕ := {n : ℕ | stoneCechUnit (x n) ∉ U}
  have hneBot : (atTop ⊓ 𝓟 S).NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    obtain ⟨n, hnN, hnS⟩ := Filter.frequently_atTop.mp (Filter.not_eventually.mp hfreq) N
    exact ⟨n, hN n hnN, hnS⟩
  obtain ⟨β, -, hβ_cl⟩ := isCompact_univ.exists_clusterPt
    (f := Filter.map (fun n ↦ stoneCechUnit (x n)) (atTop ⊓ 𝓟 S)) (by simp)
  have hβ_ne : β ≠ α := fun hba ↦ (hU_open.isClosed_compl.mem_of_mapClusterPt hβ_cl
    (Filter.mem_inf_of_right (Filter.mem_principal_self S))) (hba ▸ hαU)
  have hne_cl :
      (𝓝 (h β) ⊓ Filter.map (h ∘ fun n ↦ stoneCechUnit (x n)) (atTop ⊓ 𝓟 S)).NeBot :=
    MapClusterPt.continuousAt_comp hh_cont.continuousAt hβ_cl
  have hβ_zero : h β = 0 :=
    @tendsto_nhds_unique _ _ _ _ id _ (h β) 0 hne_cl inf_le_left
      (inf_le_right.trans (hx_lim_h.mono_left inf_le_left))
  exact hβ_ne ((hh_zero_iff β).mp hβ_zero)

private lemma exists_subseq_isClosed_image {X : Type*} [TopologicalSpace X] [T1Space X]
    {α : StoneCech X} (hnot : α ∉ Set.range (stoneCechUnit : X → StoneCech X)) {x : ℕ → X}
    (hx_lim : Tendsto (fun n ↦ stoneCechUnit (x n)) atTop (𝓝 α)) :
    ∃ y : ℕ → X, Function.Injective y ∧
      Tendsto (fun k ↦ stoneCechUnit (y k)) atTop (𝓝 α) ∧
      ∀ S : Set ℕ, IsClosed (y '' S) := by
  have hfinite_fiber : ∀ z : X, {n : ℕ | x n = z}.Finite := fun z ↦ by
    by_contra hinf
    have hfreq : ∃ᶠ n in atTop, x n = z := by
      rw [Filter.frequently_atTop]
      intro N
      by_contra! hall
      exact hinf ((Finset.range N).finite_toSet.subset fun n hn ↦
        Finset.mem_range.mpr (lt_of_not_ge fun hge ↦ hall n hge hn))
    have hne_cl : (𝓝 (stoneCechUnit z) ⊓ Filter.map (fun n ↦ stoneCechUnit (x n)) atTop).NeBot :=
      mapClusterPt_iff_frequently.mpr fun s hs ↦
        hfreq.mono fun n hn ↦ by simpa only [hn] using mem_of_mem_nhds hs
    exact hnot ⟨z, tendsto_nhds_unique (f := id) inf_le_left (inf_le_right.trans hx_lim)⟩
  have hex : ∀ t : Set ℕ, t.Finite → ∃ m : ℕ, ∀ k ∈ t, k < m ∧ x m ≠ x k := fun t ht ↦ by
    obtain ⟨M, hM⟩ := (ht.union (ht.biUnion fun k _ ↦ hfinite_fiber (x k))).bddAbove
    refine ⟨M + 1, fun k hk ↦ ⟨Nat.lt_succ_of_le (hM (Or.inl hk)), fun hEq ↦ ?_⟩⟩
    have hle := hM (Or.inr (Set.mem_biUnion hk hEq))
    omega
  obtain ⟨τ, hτ⟩ := Set.seq_of_forall_finite_exists hex
  have hτ_mono : StrictMono τ :=
    strictMono_nat_of_lt_succ fun n ↦ (hτ (n + 1) (τ n) ⟨n, Nat.lt_succ_self n, rfl⟩).1
  let y : ℕ → X := x ∘ τ
  have hy_inj : Function.Injective y := fun a b hab ↦ by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab.symm (hτ b (τ a) ⟨a, hlt, rfl⟩).2
    · rfl
    · exact absurd hab (hτ a (τ b) ⟨b, hgt, rfl⟩).2
  have hy_lim : Tendsto (fun k ↦ stoneCechUnit (y k)) atTop (𝓝 α) :=
    hx_lim.comp hτ_mono.tendsto_atTop
  refine ⟨y, hy_inj, hy_lim, fun S ↦ ?_⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨W, V, hW_open, hV_open, hzW, hαV, hWV⟩ := t2_separation (fun hEq ↦ hnot ⟨z, hEq⟩)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hy_lim (hV_open.mem_nhds hαV))
  let O : Set X := stoneCechUnit ⁻¹' W
  let F : Set X := O ∩ (y '' S)
  have hF_sub : F ⊆ y '' (Finset.range K : Set ℕ) := by
    rintro _ ⟨hwO, k, -, rfl⟩
    refine ⟨k, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hkK
    exact Set.disjoint_left.mp hWV hwO (hK k (not_lt.mp hkK))
  exact ⟨O \ F, fun w hw hkS ↦ hw.2 ⟨hw.1, hkS⟩,
    (hW_open.preimage continuous_stoneCechUnit).sdiff
      ((Finset.range K).finite_toSet.image y |>.subset hF_sub).isClosed,
    ⟨hzW, fun hzF ↦ hz hzF.2⟩⟩

/-- **Groenewegen–van Rooij zero-singleton characterization**: In the Stone–Čech compactification
of a metric space `X`, a point `α : StoneCech X` lies in `Set.range stoneCechUnit` if and only if
`{α}` is the zero set of some continuous real-valued function on `StoneCech X`. -/
theorem mem_range_stoneCechUnit_iff_exists_zero_singleton {X : Type*} [MetricSpace X]
    {α : StoneCech X} :
    α ∈ Set.range (stoneCechUnit : X → StoneCech X) ↔
      ∃ f : C(StoneCech X, ℝ), f α = 0 ∧ ∀ β : StoneCech X, f β = 0 → β = α := by
  constructor
  · rintro ⟨x₀, rfl⟩
    exact exists_zero_singleton_of_mem_range x₀
  · rintro ⟨f, hfα, huniq⟩
    by_contra hnot
    -- Step 1: approximate `α` by a sequence `stoneCechUnit (x n)` using `h = |f|`
    let h : StoneCech X → ℝ := fun β ↦ |f β|
    have hh_cont : Continuous h := f.continuous.abs
    have hh_zero_iff : ∀ β : StoneCech X, h β = 0 ↔ β = α := fun β ↦ by
      simp only [h, abs_eq_zero]
      exact ⟨huniq β, fun hba ↦ hba ▸ hfα⟩
    have hex_seq : ∀ n : ℕ, ∃ x : X, h (stoneCechUnit x) < (n + 1 : ℝ)⁻¹ := fun n ↦ by
      have hmem : α ∈ {β : StoneCech X | h β < (n + 1 : ℝ)⁻¹} := by
        change h α < (n + 1 : ℝ)⁻¹
        rw [(hh_zero_iff α).mpr rfl]
        positivity
      obtain ⟨_, hmem', x, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty _
        (isOpen_lt hh_cont continuous_const) ⟨α, hmem⟩
      exact ⟨x, hmem'⟩
    choose x hx using hex_seq
    have hx_lim_h : Tendsto (fun n : ℕ ↦ h (stoneCechUnit (x n))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (hx n).le)
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hx_lim := tendsto_stoneCechUnit_of_tendsto_zero hh_cont hh_zero_iff hx_lim_h
    -- Step 2: extract an injective subsequence `y` all of whose images are closed in `X`
    obtain ⟨y, hy_inj, hy_lim, hclosed_img⟩ := exists_subseq_isClosed_image hnot hx_lim
    -- Step 3: separate even and odd images via Urysohn's lemma and extend to `StoneCech X`
    have hdisj : Disjoint (y '' {k : ℕ | Even k}) (y '' {k : ℕ | Odd k}) := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, hEq⟩⟩
      obtain rfl := hy_inj hEq
      exact (Nat.not_odd_iff_even.mpr hk₁) hk₂
    obtain ⟨g, hg0, hg1, hg01⟩ :=
      exists_continuous_zero_one_of_isClosed (hclosed_img _) (hclosed_img _) hdisj
    let g₀ : X → unitInterval := fun z ↦ ⟨g z, hg01 z⟩
    have hg₀_cont : Continuous g₀ := g.continuous.subtype_mk hg01
    let G : StoneCech X → ℝ := fun β ↦
      ((stoneCechExtend (β := unitInterval) hg₀_cont β : unitInterval) : ℝ)
    have hG_lim : Tendsto (fun k ↦ G (stoneCechUnit (y k))) atTop (𝓝 (G α)) :=
      (continuous_subtypeVal.comp (continuous_stoneCechExtend hg₀_cont)).continuousAt.tendsto.comp
        hy_lim
    have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun k hk ↦ by omega⟩
    have h21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n ↦ ⟨n, fun k hk ↦ by omega⟩
    have hG0 : G α = 0 := tendsto_nhds_unique (hG_lim.comp h2) (tendsto_const_nhds.congr fun k ↦ by
      change (0 : ℝ) = ((stoneCechExtend (β := unitInterval) hg₀_cont
        (stoneCechUnit (y (2 * k))) : unitInterval) : ℝ)
      rw [stoneCechExtend_stoneCechUnit]
      exact (hg0 ⟨2 * k, even_two_mul k, rfl⟩).symm)
    have hG1 : G α = 1 := tendsto_nhds_unique (hG_lim.comp h21) (tendsto_const_nhds.congr fun k ↦ by
      change (1 : ℝ) = ((stoneCechExtend (β := unitInterval) hg₀_cont
        (stoneCechUnit (y (2 * k + 1))) : unitInterval) : ℝ)
      rw [stoneCechExtend_stoneCechUnit]
      exact (hg1 ⟨2 * k + 1, odd_two_mul_add_one k, rfl⟩).symm)
    exact zero_ne_one (hG0.symm.trans hG1)

end StoneCech

/-! ### Linear lattice isomorphisms on `C_b(X, ℝ)` -/

namespace BoundedContinuousFunction

section AutomaticContinuity

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Every `ℝ`-linear lattice homomorphism `(X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ)` is automatically continuous. -/
theorem continuous_of_map_sup (L : (X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, L (f ⊔ g) = L f ⊔ L g) : Continuous L :=
  LinearMap.continuous_of_nonneg L fun _ hf ↦
    sup_eq_right.mp (by rw [← map_zero L, ← hsup, sup_of_le_right hf])

/-- Upgrade a `⊔`-preserving `ℝ`-linear equivalence `T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` to a
`ContinuousLinearEquiv` via automatic continuity on Banach lattices. -/
@[expose]
noncomputable def toContinuousLinearEquiv (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : (X →ᵇ ℝ) ≃L[ℝ] (Y →ᵇ ℝ) where
  __ := T
  continuous_toFun := continuous_of_map_sup T.toLinearMap hsup
  continuous_invFun := continuous_of_map_sup T.symm.toLinearMap (T.map_sup_symm hsup)

/-- Definitional unfolding of `BoundedContinuousFunction.toContinuousLinearEquiv`. -/
lemma toContinuousLinearEquiv_def (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    (toContinuousLinearEquiv T hsup).toLinearEquiv = T := rfl

/-- Pointwise evaluation of `BoundedContinuousFunction.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_apply (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : X →ᵇ ℝ) :
    toContinuousLinearEquiv T hsup f = T f := rfl

/-- Inverse evaluation of `BoundedContinuousFunction.toContinuousLinearEquiv`. -/
@[simp, grind =]
theorem toContinuousLinearEquiv_symm_apply (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (g : Y →ᵇ ℝ) :
    (toContinuousLinearEquiv T hsup).symm g = T.symm g := rfl

end AutomaticContinuity

section LatticeRepresentation

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

private lemma stoneCechLIE_map_sup {W : Type*} [TopologicalSpace W] (f g : W →ᵇ ℝ) :
    stoneCechLinearIsometryEquiv W ℝ ℝ (f ⊔ g) =
      stoneCechLinearIsometryEquiv W ℝ ℝ f ⊔ stoneCechLinearIsometryEquiv W ℝ ℝ g := by
  ext β
  have hfn : (stoneCechLinearIsometryEquiv W ℝ ℝ (f ⊔ g) : StoneCech W → ℝ) =
      (stoneCechLinearIsometryEquiv W ℝ ℝ f ⊔ stoneCechLinearIsometryEquiv W ℝ ℝ g :
        StoneCech W → ℝ) := by
    refine stoneCech_hom_ext (map_continuous _)
      ((map_continuous _).sup (map_continuous _)) (funext fun x ↦ ?_)
    change stoneCechLinearIsometryEquiv W ℝ ℝ (f ⊔ g) (stoneCechUnit x) =
      stoneCechLinearIsometryEquiv W ℝ ℝ f (stoneCechUnit x) ⊔
        stoneCechLinearIsometryEquiv W ℝ ℝ g (stoneCechUnit x)
    simp only [stoneCechLinearIsometryEquiv_apply_stoneCechUnit]; rfl
  exact congrFun hfn β

private lemma stoneCechLIE_symm_map_sup {W : Type*} [TopologicalSpace W] (F G : C(StoneCech W, ℝ)) :
    (stoneCechLinearIsometryEquiv W ℝ ℝ).symm (F ⊔ G) =
      (stoneCechLinearIsometryEquiv W ℝ ℝ).symm F ⊔
        (stoneCechLinearIsometryEquiv W ℝ ℝ).symm G := by
  ext x
  change (stoneCechLinearIsometryEquiv W ℝ ℝ).symm (F ⊔ G) x =
    (stoneCechLinearIsometryEquiv W ℝ ℝ).symm F x ⊔ (stoneCechLinearIsometryEquiv W ℝ ℝ).symm G x
  simp only [stoneCechLinearIsometryEquiv_symm_apply, ContinuousMap.sup_apply]

private noncomputable def conjStoneCechLE (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)) :
    C(StoneCech X, ℝ) ≃ₗ[ℝ] C(StoneCech Y, ℝ) :=
  (stoneCechLinearIsometryEquiv X ℝ ℝ).toLinearEquiv.symm.trans
    (T.trans (stoneCechLinearIsometryEquiv Y ℝ ℝ).toLinearEquiv)

private lemma map_sup_conjStoneCechLE (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (F G : C(StoneCech X, ℝ)) :
    conjStoneCechLE T (F ⊔ G) = conjStoneCechLE T F ⊔ conjStoneCechLE T G := by
  change stoneCechLinearIsometryEquiv Y ℝ ℝ
      (T ((stoneCechLinearIsometryEquiv X ℝ ℝ).symm (F ⊔ G))) =
    stoneCechLinearIsometryEquiv Y ℝ ℝ (T ((stoneCechLinearIsometryEquiv X ℝ ℝ).symm F)) ⊔
      stoneCechLinearIsometryEquiv Y ℝ ℝ (T ((stoneCechLinearIsometryEquiv X ℝ ℝ).symm G))
  rw [stoneCechLIE_symm_map_sup, hsup, stoneCechLIE_map_sup]

private lemma homeomorph_maps_stoneCechUnit_to_range {A B : Type*} [MetricSpace A] [MetricSpace B]
    (Φ : StoneCech B ≃ₜ StoneCech A) (b : B) :
    Φ (stoneCechUnit b) ∈ Set.range (stoneCechUnit : A → StoneCech A) := by
  rw [StoneCech.mem_range_stoneCechUnit_iff_exists_zero_singleton]
  obtain ⟨g, hgb, hguniq⟩ := StoneCech.mem_range_stoneCechUnit_iff_exists_zero_singleton.mp ⟨b, rfl⟩
  refine ⟨g.comp ⟨Φ.symm, Φ.symm.continuous⟩, ?_, fun α hα ↦ ?_⟩
  · simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply]
      using hgb
  · exact (Φ.apply_symm_apply α).symm.trans (congrArg Φ (hguniq (Φ.symm α) hα))

private noncomputable def rawBCFPoint (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : X :=
  (homeomorph_maps_stoneCechUnit_to_range
    (ContinuousMap.latticeHomeomorph (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup)) y).choose

private lemma stoneCechUnit_rawBCFPoint (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) :
    stoneCechUnit (rawBCFPoint T hsup y) =
      ContinuousMap.latticeHomeomorph (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup)
        (stoneCechUnit y) :=
  (homeomorph_maps_stoneCechUnit_to_range
    (ContinuousMap.latticeHomeomorph (conjStoneCechLE T)
      (map_sup_conjStoneCechLE T hsup)) y).choose_spec

private lemma continuous_rawBCFPoint (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Continuous (rawBCFPoint T hsup) := by
  rw [(isEmbedding_stoneCechUnit (X := X)).continuous_iff]
  have hcomp : stoneCechUnit ∘ rawBCFPoint T hsup =
      ContinuousMap.latticeHomeomorph (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup) ∘
        stoneCechUnit := funext (stoneCechUnit_rawBCFPoint T hsup)
  rw [hcomp]; exact (ContinuousMap.latticeHomeomorph _ _).continuous.comp continuous_stoneCechUnit

private lemma stoneCech_latticeWeight_eq (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ContinuousMap.latticeWeight (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup) =
      stoneCechLinearIsometryEquiv Y ℝ ℝ (T 1) := by
  have h1 : (stoneCechLinearIsometryEquiv X ℝ ℝ).symm (1 : C(StoneCech X, ℝ)) = (1 : X →ᵇ ℝ) := by
    ext x; simp
  rw [ContinuousMap.latticeWeight_eq_apply_one]
  change stoneCechLinearIsometryEquiv Y ℝ ℝ (T ((stoneCechLinearIsometryEquiv X ℝ ℝ).symm 1)) = _
  rw [h1]

private lemma apply_eq_rawBCF (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : X →ᵇ ℝ) (y : Y) :
    T f y = T 1 y * f (rawBCFPoint T hsup y) := by
  have hmain := ContinuousMap.apply_eq_latticeWeight_mul (conjStoneCechLE T)
    (map_sup_conjStoneCechLE T hsup) (stoneCechLinearIsometryEquiv X ℝ ℝ f) (stoneCechUnit y)
  have hLHS :
      conjStoneCechLE T (stoneCechLinearIsometryEquiv X ℝ ℝ f) (stoneCechUnit y) = T f y := by
    change stoneCechLinearIsometryEquiv Y ℝ ℝ
        (T ((stoneCechLinearIsometryEquiv X ℝ ℝ).symm (stoneCechLinearIsometryEquiv X ℝ ℝ f)))
        (stoneCechUnit y) = T f y
    rw [LinearIsometryEquiv.symm_apply_apply, stoneCechLinearIsometryEquiv_apply_stoneCechUnit]
  have hpt : (stoneCechLinearIsometryEquiv X ℝ ℝ f)
      (ContinuousMap.latticeHomeomorph (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup)
        (stoneCechUnit y)) = f (rawBCFPoint T hsup y) := by
    rw [← stoneCechUnit_rawBCFPoint T hsup y, stoneCechLinearIsometryEquiv_apply_stoneCechUnit]
  rw [hLHS, stoneCech_latticeWeight_eq T hsup, stoneCechLinearIsometryEquiv_apply_stoneCechUnit,
    hpt] at hmain
  exact hmain

private lemma rawBCFWeight_pos (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : 0 < T 1 y := by
  have hpos := ContinuousMap.latticeWeight_pos (conjStoneCechLE T)
    (map_sup_conjStoneCechLE T hsup) (stoneCechUnit y)
  rwa [stoneCech_latticeWeight_eq T hsup, stoneCechLinearIsometryEquiv_apply_stoneCechUnit] at hpos

private lemma eq_and_eq_of_forall_mul_apply_eq_of_pos {W : Type*} [MetricSpace W]
    {x₁ x₂ : W} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (h : ∀ f : W →ᵇ ℝ, c₁ * f x₁ = c₂ * f x₂) :
    x₁ = x₂ ∧ c₁ = c₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    let f : W →ᵇ ℝ := ofNormedAddCommGroup (fun x ↦ min (dist x x₂) 1)
      ((continuous_id.dist continuous_const).min continuous_const) 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
        exact min_le_right _ _
    have hval := h f; have hf2 : f x₂ = 0 := by simp [f]
    have hf1 : 0 < f x₁ := lt_min (dist_pos.mpr hne) zero_lt_one
    rw [hf2, mul_zero] at hval; have hmul := mul_pos hc₁ hf1; linarith
  subst hx; have hval := h 1; simp only [one_apply, mul_one] at hval; exact ⟨rfl, hval⟩

private lemma leftInv_rawBCFPoint (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    Function.LeftInverse (rawBCFPoint T.symm (T.map_sup_symm hsup)) (rawBCFPoint T hsup) :=
  fun y ↦ by
    have hid : ∀ g : Y →ᵇ ℝ, (1 : ℝ) * g y =
        (T 1 y * T.symm 1 (rawBCFPoint T hsup y)) *
          g (rawBCFPoint T.symm (T.map_sup_symm hsup) (rawBCFPoint T hsup y)) := fun g ↦ by
      calc (1 : ℝ) * g y = T (T.symm g) y := by rw [one_mul, T.apply_symm_apply]
        _ = T 1 y * T.symm g (rawBCFPoint T hsup y) := apply_eq_rawBCF T hsup (T.symm g) y
        _ = _ := by rw [apply_eq_rawBCF T.symm (T.map_sup_symm hsup) g _, mul_assoc]
    exact (eq_and_eq_of_forall_mul_apply_eq_of_pos zero_lt_one hid).1.symm

/-- The canonical homeomorphism `Y ≃ₜ X` associated to a linear lattice isomorphism
`T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` between metric spaces. -/
noncomputable def latticeHomeomorph (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Y ≃ₜ X where
  toFun := rawBCFPoint T hsup
  invFun := rawBCFPoint T.symm (T.map_sup_symm hsup)
  left_inv := leftInv_rawBCFPoint T hsup
  right_inv := leftInv_rawBCFPoint T.symm (T.map_sup_symm hsup)
  continuous_toFun := continuous_rawBCFPoint T hsup
  continuous_invFun := continuous_rawBCFPoint T.symm (T.map_sup_symm hsup)

/-- The canonical bounded continuous positive weight `a : Y →ᵇ ℝ` associated to a linear lattice
isomorphism `T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` between metric spaces. -/
@[expose]
noncomputable def latticeWeight (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (_hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : Y →ᵇ ℝ :=
  T 1

/-- On metric spaces, `BoundedContinuousFunction.latticeWeight T hsup` equals `T 1`. -/
@[grind =]
theorem latticeWeight_eq_apply_one (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) : latticeWeight T hsup = T 1 := rfl

/-- Every linear lattice isomorphism `T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` between metric spaces acts by
`(T f) y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y)`. -/
theorem apply_eq_latticeWeight_mul (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : X →ᵇ ℝ) (y : Y) :
    T f y = latticeWeight T hsup y * f (latticeHomeomorph T hsup y) :=
  apply_eq_rawBCF T hsup f y

/-- The lattice weight `BoundedContinuousFunction.latticeWeight T hsup` is strictly positive
everywhere on `Y`. -/
theorem latticeWeight_pos (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (y : Y) : 0 < latticeWeight T hsup y :=
  rawBCFWeight_pos T hsup y

/-- The lattice weight `BoundedContinuousFunction.latticeWeight T hsup` is uniformly bounded away
from `0` on `Y`. -/
theorem exists_lower_bound_latticeWeight (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃ m : ℝ, 0 < m ∧ ∀ y : Y, m ≤ latticeWeight T hsup y := by
  obtain ⟨m, _, hm, hbounds⟩ :=
    ContinuousMap.exists_bounds_latticeWeight (conjStoneCechLE T) (map_sup_conjStoneCechLE T hsup)
  refine ⟨m, hm, fun y ↦ ?_⟩
  have h := (hbounds (stoneCechUnit y)).1
  rwa [stoneCech_latticeWeight_eq T hsup, stoneCechLinearIsometryEquiv_apply_stoneCechUnit] at h

/-- The supremum norm of `latticeWeight T hsup` equals the operator norm of
`(toContinuousLinearEquiv T hsup : (X →ᵇ ℝ) →L[ℝ] (Y →ᵇ ℝ))`. -/
theorem norm_latticeWeight (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ‖latticeWeight T hsup‖ =
      ‖(toContinuousLinearEquiv T hsup : (X →ᵇ ℝ) →L[ℝ] (Y →ᵇ ℝ))‖ := by
  let L : (X →ᵇ ℝ) →L[ℝ] (Y →ᵇ ℝ) := toContinuousLinearEquiv T hsup
  change ‖latticeWeight T hsup‖ = ‖L‖
  rcases isEmpty_or_nonempty Y with hY | hY
  · have h0 : L = 0 := by ext f y; exact IsEmpty.elim hY y
    rw [norm_eq_zero_of_empty, h0, ContinuousLinearMap.opNorm_zero]
  · have hX : Nonempty X := ⟨latticeHomeomorph T hsup (Classical.arbitrary Y)⟩
    refine le_antisymm ?_ ?_
    · have h1 : L 1 = latticeWeight T hsup := rfl
      calc ‖latticeWeight T hsup‖ = ‖L 1‖ := by rw [h1]
      _ ≤ ‖L‖ * ‖(1 : X →ᵇ ℝ)‖ := L.le_opNorm 1
      _ = ‖L‖ := by rw [norm_one, mul_one]
    · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (latticeWeight T hsup)) fun f ↦ ?_
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg (latticeWeight T hsup)) (norm_nonneg f))).mpr fun y ↦ ?_
      change |L f y| ≤ ‖latticeWeight T hsup‖ * ‖f‖
      rw [show L f y = T f y from rfl, apply_eq_latticeWeight_mul T hsup f y, abs_mul]
      exact mul_le_mul ((latticeWeight T hsup).norm_coe_le_norm y)
        (f.norm_coe_le_norm (latticeHomeomorph T hsup y))
        (norm_nonneg (f (latticeHomeomorph T hsup y))) (norm_nonneg _)

private lemma eq_lattice_of_forall_apply_eq (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) {φ : Y ≃ₜ X} {a : Y →ᵇ ℝ}
    (ha_pos : ∀ y, 0 < a y) (hp : ∀ (f : X →ᵇ ℝ) (y : Y), T f y = a y * f (φ y)) :
    latticeHomeomorph T hsup = φ ∧ latticeWeight T hsup = a := by
  have hpt : ∀ y : Y, (φ y = latticeHomeomorph T hsup y) ∧ (a y = latticeWeight T hsup y) :=
    fun y ↦ eq_and_eq_of_forall_mul_apply_eq_of_pos (ha_pos y) fun f ↦
      (hp f y).symm.trans (apply_eq_latticeWeight_mul T hsup f y)
  exact ⟨Homeomorph.ext fun y ↦ (hpt y).1.symm,
    BoundedContinuousFunction.ext fun y ↦ (hpt y).2.symm⟩

/-- **Representation theorem for linear lattice isomorphisms on `C_b(X, ℝ)`.** Every `ℝ`-linear
lattice isomorphism `T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` between metric spaces is uniquely represented as
`(T f) y = a y * f (φ y)` for a homeomorphism `φ : Y ≃ₜ X` and a bounded continuous weight
`a : Y →ᵇ ℝ` bounded away from `0` with `‖a‖ = ‖(toContinuousLinearEquiv T hsup : ...)‖`. -/
theorem existsUnique_latticeEquiv (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    ∃! p : (Y ≃ₜ X) × (Y →ᵇ ℝ),
      (∃ m : ℝ, 0 < m ∧ ∀ y, m ≤ p.2 y) ∧
      ‖p.2‖ = ‖(toContinuousLinearEquiv T hsup : (X →ᵇ ℝ) →L[ℝ] (Y →ᵇ ℝ))‖ ∧
      ∀ (f : X →ᵇ ℝ) (y : Y), T f y = p.2 y * f (p.1 y) := by
  refine ⟨(latticeHomeomorph T hsup, latticeWeight T hsup),
    ⟨exists_lower_bound_latticeWeight T hsup, norm_latticeWeight T hsup,
      apply_eq_latticeWeight_mul T hsup⟩, ?_⟩
  rintro ⟨φ, a⟩ ⟨⟨m, hm, hma⟩, -, hp⟩
  obtain ⟨hφ, ha_eq⟩ := eq_lattice_of_forall_apply_eq T hsup (fun y ↦ hm.trans_le (hma y)) hp
  exact Prod.ext hφ.symm ha_eq.symm

/-- The lattice homeomorphism of `LinearEquiv.refl ℝ (X →ᵇ ℝ)` is `Homeomorph.refl X`. -/
@[simp, grind =]
theorem latticeHomeomorph_refl :
    latticeHomeomorph (LinearEquiv.refl ℝ (X →ᵇ ℝ)) (fun _ _ ↦ rfl) = Homeomorph.refl X :=
  (eq_lattice_of_forall_apply_eq _ _ (a := 1) (fun _ ↦ zero_lt_one)
    fun f x ↦ (one_mul (f x)).symm).1

/-- The lattice weight of `LinearEquiv.refl ℝ (X →ᵇ ℝ)` is `1`. -/
@[simp, grind =]
theorem latticeWeight_refl :
    latticeWeight (LinearEquiv.refl ℝ (X →ᵇ ℝ)) (fun _ _ ↦ rfl) = 1 := rfl

/-- The lattice homeomorphism of `T.symm` on `C_b` is `(latticeHomeomorph T hT).symm`. -/
@[simp, grind =]
theorem latticeHomeomorph_symm (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) :
    latticeHomeomorph T.symm hT_symm = (latticeHomeomorph T hT).symm :=
  Homeomorph.ext fun _ ↦ rfl

/-- Pointwise formula for the lattice weight of `T.symm` on `C_b`. -/
@[simp, grind =]
theorem latticeWeight_symm_apply (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g)
    (hT_symm : ∀ f g, T.symm (f ⊔ g) = T.symm f ⊔ T.symm g) (x : X) :
    latticeWeight T.symm hT_symm x = (latticeWeight T hT ((latticeHomeomorph T hT).symm x))⁻¹ := by
  let y := (latticeHomeomorph T hT).symm x
  have h1 : (1 : Y →ᵇ ℝ) y = T (T.symm 1) y := by rw [T.apply_symm_apply]
  have h2 := apply_eq_latticeWeight_mul T hT (T.symm 1) y
  have hφ : latticeHomeomorph T hT y = x := (latticeHomeomorph T hT).apply_symm_apply x
  rw [hφ] at h2
  have h3 : T.symm 1 x = latticeWeight T.symm hT_symm x := rfl
  rw [h3] at h2
  exact eq_inv_of_mul_eq_one_left (by simp only [one_apply] at h1; linarith [h1, h2])

private lemma lattice_trans_pt (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : (Y →ᵇ ℝ) ≃ₗ[ℝ] (Z →ᵇ ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) (z : Z) :
    latticeHomeomorph (T.trans S) hST z =
        latticeHomeomorph T hT (latticeHomeomorph S hS z) ∧
      latticeWeight (T.trans S) hST z =
        latticeWeight S hS z * latticeWeight T hT (latticeHomeomorph S hS z) := by
  refine eq_and_eq_of_forall_mul_apply_eq_of_pos (latticeWeight_pos (T.trans S) hST z) fun f ↦ ?_
  rw [← apply_eq_latticeWeight_mul (T.trans S) hST f z, LinearEquiv.trans_apply,
    apply_eq_latticeWeight_mul S hS, apply_eq_latticeWeight_mul T hT, mul_assoc]

/-- Composition formula for lattice homeomorphisms on `C_b`: `φ_{S ∘ T} = φ_T ∘ φ_S`. -/
@[simp, grind =]
theorem latticeHomeomorph_trans (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : (Y →ᵇ ℝ) ≃ₗ[ℝ] (Z →ᵇ ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) :
    latticeHomeomorph (T.trans S) hST = (latticeHomeomorph S hS).trans (latticeHomeomorph T hT) :=
  Homeomorph.ext fun z ↦ (lattice_trans_pt T hT S hS hST z).1

/-- Pointwise cocycle formula for lattice weights on `C_b`. -/
@[simp, grind =]
theorem latticeWeight_trans_apply (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ))
    (hT : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (S : (Y →ᵇ ℝ) ≃ₗ[ℝ] (Z →ᵇ ℝ))
    (hS : ∀ f g, S (f ⊔ g) = S f ⊔ S g)
    (hST : ∀ f g, (T.trans S) (f ⊔ g) = (T.trans S) f ⊔ (T.trans S) g) (z : Z) :
    latticeWeight (T.trans S) hST z =
      latticeWeight S hS z * latticeWeight T hT (latticeHomeomorph S hS z) :=
  (lattice_trans_pt T hT S hS hST z).2

private lemma latticeWeight_le_one_of_isometry {A B : Type*} [MetricSpace A] [MetricSpace B]
    (S : (A →ᵇ ℝ) ≃ₗᵢ[ℝ] (B →ᵇ ℝ)) (hsup : ∀ f g, S (f ⊔ g) = S f ⊔ S g) (b : B) :
    latticeWeight S.toLinearEquiv hsup b ≤ 1 := by
  have hnorm : ‖latticeWeight S.toLinearEquiv hsup‖ ≤ 1 := by
    rw [latticeWeight_eq_apply_one]
    change ‖S 1‖ ≤ 1
    rw [S.norm_map]
    exact (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp
  exact (le_abs_self _).trans ((norm_coe_le_norm _ b).trans hnorm)

/-- Every isometric linear lattice isomorphism `T : (X →ᵇ ℝ) ≃ₗᵢ[ℝ] (Y →ᵇ ℝ)` between metric
spaces has weight `1`. -/
theorem latticeWeight_eq_one_of_isometry (T : (X →ᵇ ℝ) ≃ₗᵢ[ℝ] (Y →ᵇ ℝ))
    (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    latticeWeight T.toLinearEquiv hsup = 1 := by
  ext y
  have hT_le : latticeWeight T.toLinearEquiv hsup y ≤ 1 :=
    latticeWeight_le_one_of_isometry T hsup y
  have hsup_symm := T.toLinearEquiv.map_sup_symm hsup
  have hS_le : latticeWeight T.toLinearEquiv.symm hsup_symm
      (latticeHomeomorph T.toLinearEquiv hsup y) ≤ 1 :=
    latticeWeight_le_one_of_isometry T.symm hsup_symm (latticeHomeomorph T.toLinearEquiv hsup y)
  rw [latticeWeight_symm_apply T.toLinearEquiv hsup hsup_symm,
    Homeomorph.symm_apply_apply] at hS_le
  have hge : 1 ≤ latticeWeight T.toLinearEquiv hsup y :=
    (inv_le_one_iff₀.mp hS_le).resolve_left
      (not_le_of_gt (latticeWeight_pos T.toLinearEquiv hsup y))
  exact le_antisymm hT_le hge

section LocallyCompact

private lemma apply_toBCF_mem_range_toBCF
    (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)) (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) (f : C₀(X, ℝ)) :
    T f.toBCF ∈ Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(Y, ℝ) → Y →ᵇ ℝ) := by
  let g₀ : C₀(Y, ℝ) :=
    mulZeroAtInftyCLM (latticeWeight T hsup) (f.comp (latticeHomeomorph T hsup).toCocompactMap)
  refine ⟨g₀, ?_⟩
  ext y
  change g₀ y = T f.toBCF y
  rw [mulZeroAtInftyCLM_apply, ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun,
    Function.comp_apply, apply_eq_latticeWeight_mul T hsup f.toBCF y]
  rfl

/-- For metric spaces `X` and `Y`, any linear lattice isomorphism
`T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` maps the image of `C₀(X, ℝ)` in `X →ᵇ ℝ` onto the image of
`C₀(Y, ℝ)` in `Y →ᵇ ℝ`. -/
theorem range_comp_toBCF
    (T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)) (hsup : ∀ f g, T (f ⊔ g) = T f ⊔ T g) :
    Set.range (fun f : C₀(X, ℝ) ↦ T f.toBCF) =
      Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(Y, ℝ) → Y →ᵇ ℝ) := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩
    exact apply_toBCF_mem_range_toBCF T hsup f
  · rintro ⟨g₀, rfl⟩
    obtain ⟨f₀, hf₀⟩ := apply_toBCF_mem_range_toBCF T.symm (T.map_sup_symm hsup) g₀
    refine ⟨f₀, ?_⟩
    change T f₀.toBCF = g₀.toBCF
    rw [hf₀, T.apply_symm_apply]

/-- When `X` is a locally compact metric space, a linear lattice isomorphism
`T : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)` is uniquely determined by its restriction to `C₀(X, ℝ)`. -/
theorem eq_of_eqOn_range_toBCF [LocallyCompactSpace X]
    {T₁ T₂ : (X →ᵇ ℝ) ≃ₗ[ℝ] (Y →ᵇ ℝ)}
    (h₁ : ∀ f g, T₁ (f ⊔ g) = T₁ f ⊔ T₁ g) (h₂ : ∀ f g, T₂ (f ⊔ g) = T₂ f ⊔ T₂ g)
    (heq : ∀ f : C₀(X, ℝ), T₁ f.toBCF = T₂ f.toBCF) : T₁ = T₂ := by
  have hpt : ∀ y : Y, latticeHomeomorph T₁ h₁ y = latticeHomeomorph T₂ h₂ y ∧
      latticeWeight T₁ h₁ y = latticeWeight T₂ h₂ y := fun y ↦ by
    have hmul : ∀ f : C₀(X, ℝ), latticeWeight T₁ h₁ y * f (latticeHomeomorph T₁ h₁ y) =
        latticeWeight T₂ h₂ y * f (latticeHomeomorph T₂ h₂ y) := fun f ↦ by
      have hf := DFunLike.congr_fun (heq f) y
      rwa [apply_eq_latticeWeight_mul T₁ h₁ f.toBCF y,
        apply_eq_latticeWeight_mul T₂ h₂ f.toBCF y] at hf
    have hx : latticeHomeomorph T₁ h₁ y = latticeHomeomorph T₂ h₂ y := by
      by_contra hne
      obtain ⟨v, hv₁, hv₂⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ)
        hne
      have hv := hmul v
      rw [hv₁, mul_one, hv₂, mul_zero] at hv
      exact (latticeWeight_pos T₁ h₁ y).ne' hv
    obtain ⟨u, hux, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ)
      (latticeHomeomorph T₁ h₁ y)
    have hu := hmul u
    rw [hux, mul_one, ← hx, hux, mul_one] at hu
    exact ⟨hx, hu⟩
  ext f y
  rw [apply_eq_latticeWeight_mul T₁ h₁ f y, apply_eq_latticeWeight_mul T₂ h₂ f y,
    (hpt y).1, (hpt y).2]

end LocallyCompact

end LatticeRepresentation

end BoundedContinuousFunction

/-! ### Positive and sharpness witnesses -/

namespace ZeroAtInftyContinuousMap

section Witnesses

/-- Nontrivial positive witness on `C₀(ℝ, ℝ)`: the weighted shift `f ↦ (x ↦ 2 * f (x + 1))`. -/
@[expose]
noncomputable def shiftScaleRealEquiv : C₀(ℝ, ℝ) ≃ₗ[ℝ] C₀(ℝ, ℝ) :=
  weightedLatticeEquiv (Homeomorph.addRight (1 : ℝ)) (ContinuousMap.const ℝ 2)
    ⟨2, 2, zero_lt_two, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Pointwise evaluation of `ZeroAtInftyContinuousMap.shiftScaleRealEquiv`. -/
@[simp, grind =]
theorem shiftScaleRealEquiv_apply (f : C₀(ℝ, ℝ)) (x : ℝ) :
    shiftScaleRealEquiv f x = 2 * f (x + 1) :=
  weightedLatticeEquiv_apply _ _ _ f x

/-- `shiftScaleRealEquiv` preserves `⊔`. -/
theorem map_sup_shiftScaleRealEquiv (f g : C₀(ℝ, ℝ)) :
    shiftScaleRealEquiv (f ⊔ g) = shiftScaleRealEquiv f ⊔ shiftScaleRealEquiv g :=
  map_sup_weightedLatticeEquiv _ _ _ f g

/-- The lattice homeomorphism of `shiftScaleRealEquiv` is `Homeomorph.addRight 1`. -/
@[simp, grind =]
theorem latticeHomeomorph_shiftScaleRealEquiv :
    latticeHomeomorph shiftScaleRealEquiv map_sup_shiftScaleRealEquiv =
      Homeomorph.addRight (1 : ℝ) :=
  latticeHomeomorph_weightedLatticeEquiv _ _ _

/-- The lattice weight of `shiftScaleRealEquiv` is `ContinuousMap.const ℝ 2`. -/
@[simp, grind =]
theorem latticeWeight_shiftScaleRealEquiv :
    latticeWeight shiftScaleRealEquiv map_sup_shiftScaleRealEquiv =
      ContinuousMap.const ℝ 2 :=
  latticeWeight_weightedLatticeEquiv _ _ _

/-- Sharpness witness: negation `LinearIsometryEquiv.neg ℝ` on `C₀(ℝ, ℝ)` is a surjective linear
isometry that fails to preserve `⊔`. -/
theorem not_map_sup_negLinearIsometryEquiv :
    ¬ ∀ f g : C₀(ℝ, ℝ), LinearIsometryEquiv.neg ℝ (f ⊔ g) =
        LinearIsometryEquiv.neg ℝ f ⊔ LinearIsometryEquiv.neg ℝ g := by
  intro hsup
  have h0 := DFunLike.congr_fun (hsup invOneAddSq 0) 0
  have hLHS : LinearIsometryEquiv.neg ℝ (invOneAddSq ⊔ 0) 0 = -1 := by
    change -(invOneAddSq 0 ⊔ (0 : C₀(ℝ, ℝ)) 0) = -1
    simp [invOneAddSq_apply]
  have hRHS : (LinearIsometryEquiv.neg ℝ invOneAddSq ⊔ LinearIsometryEquiv.neg ℝ 0) 0 = 0 := by
    change (-invOneAddSq 0) ⊔ (-(0 : C₀(ℝ, ℝ)) 0) = 0
    simp [invOneAddSq_apply]
  rw [hLHS, hRHS] at h0
  norm_num at h0

/-- Sharpness witness in unbundled `LinearEquiv` form: `LinearEquiv.neg ℝ` on `C₀(ℝ, ℝ)` fails
to preserve `⊔`. -/
theorem not_map_sup_negLinearEquiv :
    ¬ ∀ f g : C₀(ℝ, ℝ), LinearEquiv.neg ℝ (f ⊔ g) = LinearEquiv.neg ℝ f ⊔ LinearEquiv.neg ℝ g :=
  not_map_sup_negLinearIsometryEquiv

end Witnesses

end ZeroAtInftyContinuousMap

namespace BoundedContinuousFunction

section Witnesses

private lemma one_le_two_add_sin (x : ℝ) : 1 ≤ 2 + Real.sin x := by
  linarith [Real.neg_one_le_sin x]

private lemma two_add_sin_le_three (x : ℝ) : 2 + Real.sin x ≤ 3 := by
  linarith [Real.sin_le_one x]

/-- Continuous bounded weight `x ↦ 2 + Real.sin x` in `ℝ →ᵇ ℝ`. -/
@[expose]
noncomputable def shiftSinWeight : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x ↦ 2 + Real.sin x) (continuous_const.add Real.continuous_sin) 3
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_two_add_sin x])]
      exact two_add_sin_le_three x

/-- Pointwise evaluation of `BoundedContinuousFunction.shiftSinWeight`. -/
@[simp, grind =]
theorem shiftSinWeight_apply (x : ℝ) : shiftSinWeight x = 2 + Real.sin x := rfl

/-- Nontrivial positive witness on `ℝ →ᵇ ℝ`: `f ↦ (x ↦ (2 + Real.sin x) * f (x + 1))`. -/
@[expose]
noncomputable def shiftSinScaleRealEquiv : (ℝ →ᵇ ℝ) ≃ₗ[ℝ] (ℝ →ᵇ ℝ) where
  toFun f := shiftSinWeight *
    f.compContinuous ⟨Homeomorph.addRight (1 : ℝ), (Homeomorph.addRight (1 : ℝ)).continuous⟩
  invFun g :=
    let w_inv : ℝ →ᵇ ℝ := ofNormedAddCommGroup (fun x ↦ (2 + Real.sin (x - 1))⁻¹)
      ((continuous_const.add (Real.continuous_sin.comp (continuous_id.sub continuous_const))).inv₀
        fun x ↦ by
          have h1 := one_le_two_add_sin (x - 1)
          change 2 + Real.sin (x - 1) ≠ 0
          linarith) 1 fun x ↦ by
        have h1 := one_le_two_add_sin (x - 1)
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ h1
    w_inv * g.compContinuous
      ⟨(Homeomorph.addRight (1 : ℝ)).symm, (Homeomorph.addRight (1 : ℝ)).symm.continuous⟩
  left_inv f := by
    ext x
    have hne : 2 + Real.sin (x - 1) ≠ 0 := by linarith [one_le_two_add_sin (x - 1)]
    change (2 + Real.sin (x - 1))⁻¹ * ((2 + Real.sin (x - 1)) * f (x - 1 + 1)) = f x
    rw [inv_mul_cancel_left₀ hne, sub_add_cancel]
  right_inv g := by
    ext x
    have hne : 2 + Real.sin x ≠ 0 := by linarith [one_le_two_add_sin x]
    change (2 + Real.sin x) * ((2 + Real.sin ((x + 1) - 1))⁻¹ * g ((x + 1) - 1)) = g x
    rw [add_sub_cancel_right, mul_inv_cancel_left₀ hne]
  map_add' f₁ f₂ := by
    ext x
    change (2 + Real.sin x) * (f₁ (x + 1) + f₂ (x + 1)) = _
    exact mul_add _ _ _
  map_smul' r f := by
    ext x
    change (2 + Real.sin x) * (r * f (x + 1)) = _
    exact mul_left_comm _ _ _

/-- Pointwise evaluation of `BoundedContinuousFunction.shiftSinScaleRealEquiv`. -/
@[simp, grind =]
theorem shiftSinScaleRealEquiv_apply (f : ℝ →ᵇ ℝ) (x : ℝ) :
    shiftSinScaleRealEquiv f x = (2 + Real.sin x) * f (x + 1) := rfl

/-- `shiftSinScaleRealEquiv` preserves `⊔`. -/
theorem map_sup_shiftSinScaleRealEquiv (f g : ℝ →ᵇ ℝ) :
    shiftSinScaleRealEquiv (f ⊔ g) = shiftSinScaleRealEquiv f ⊔ shiftSinScaleRealEquiv g := by
  ext x
  have h1 : (shiftSinScaleRealEquiv (f ⊔ g)) x = (2 + Real.sin x) * (f (x + 1) ⊔ g (x + 1)) := rfl
  have h2 : (shiftSinScaleRealEquiv f ⊔ shiftSinScaleRealEquiv g) x =
      (2 + Real.sin x) * f (x + 1) ⊔ (2 + Real.sin x) * g (x + 1) := rfl
  rw [h1, h2]
  exact mul_max_of_nonneg (f (x + 1)) (g (x + 1)) (by linarith [one_le_two_add_sin x])

/-- The lattice homeomorphism of `shiftSinScaleRealEquiv` is `Homeomorph.addRight 1`. -/
@[simp, grind =]
theorem latticeHomeomorph_shiftSinScaleRealEquiv :
    latticeHomeomorph shiftSinScaleRealEquiv map_sup_shiftSinScaleRealEquiv =
      Homeomorph.addRight (1 : ℝ) :=
  (eq_lattice_of_forall_apply_eq shiftSinScaleRealEquiv map_sup_shiftSinScaleRealEquiv
    (a := shiftSinWeight)
    (fun x ↦ by rw [shiftSinWeight_apply]; linarith [one_le_two_add_sin x])
    fun f x ↦ by rw [shiftSinScaleRealEquiv_apply, shiftSinWeight_apply]; rfl).1

/-- The lattice weight of `shiftSinScaleRealEquiv` is `shiftSinWeight`. -/
@[simp, grind =]
theorem latticeWeight_shiftSinScaleRealEquiv :
    latticeWeight shiftSinScaleRealEquiv map_sup_shiftSinScaleRealEquiv = shiftSinWeight := by
  ext x
  rw [latticeWeight_eq_apply_one, shiftSinScaleRealEquiv_apply, shiftSinWeight_apply, one_apply,
    mul_one]

/-- The operator norm of `shiftSinScaleRealEquiv` is `3`, matching `‖shiftSinWeight‖ = 3`. -/
theorem opNorm_toContinuousLinearEquiv_shiftSinScaleRealEquiv :
    ‖(toContinuousLinearEquiv shiftSinScaleRealEquiv map_sup_shiftSinScaleRealEquiv :
        (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ))‖ = 3 := by
  rw [← norm_latticeWeight shiftSinScaleRealEquiv map_sup_shiftSinScaleRealEquiv,
    latticeWeight_shiftSinScaleRealEquiv]
  refine le_antisymm ?_ ?_
  · refine norm_ofNormedAddCommGroup_le _ (by norm_num) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_two_add_sin x])]
    exact two_add_sin_le_three x
  · have hpi := shiftSinWeight.norm_coe_le_norm (Real.pi / 2)
    have hval : shiftSinWeight (Real.pi / 2) = 3 := by
      rw [shiftSinWeight_apply, Real.sin_pi_div_two]
      norm_num
    rw [hval, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hpi
    exact hpi

end Witnesses

end BoundedContinuousFunction

end
