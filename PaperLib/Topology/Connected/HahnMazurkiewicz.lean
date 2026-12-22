module

public import PaperLib.Topology.Connected.Continuum
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Hahn–Mazurkiewicz Theorem and Local Path-Connectedness of Metric Continua

This module establishes the classical Hahn–Mazurkiewicz characterization of Peano continua
(continuous images of the closed unit interval `[0, 1]`) and its consequences for
path-connectedness, local path-connectedness, and connected components of compact locally
connected metric spaces under standard Lean axioms.

Specifically, we prove:
1. **Local connectivity and quotient descent from `unitInterval`**: local path-connectedness and
   local connectedness of `unitInterval`, together with descent of `LocallyConnectedSpace` and
   `IsContinuum Set.univ` along continuous surjections from `unitInterval` onto Hausdorff spaces.
2. **Hahn–Mazurkiewicz theorem (with prescribed endpoints and full characterization)**: every
   compact subset `K` of an open connected subset `U` in a compact locally connected metric space
   `X`, together with any prescribed endpoints `x₀, x₁ ∈ U`, is covered by a continuous curve
   `f : unitInterval → X` inside `U` satisfying `f 0 = x₀` and `f 1 = x₁`
   (`exists_continuous_unitInterval_subset_of_isOpen_isConnected`). Specializing to `U = Set.univ`
   and `K = Set.univ` yields the endpoint-pinned and unpinned Hahn–Mazurkiewicz surjections
   (`exists_continuous_surjective_unitInterval_with_endpoints`,
   `exists_continuous_surjective_unitInterval`) and the bidirectional characterization
   `hahn_mazurkiewicz_iff`.
3. **Path-connectedness, local path-connectedness, and component surjections**: in any compact
   locally connected metric space `X` (without assuming global connectedness), every open connected
   subset is path-connected (`isPathConnected_of_isOpen_isConnected`), `X` is locally
   path-connected (`locPathConnectedSpace_of_compact_locallyConnected`), connected spaces in this
   class are path-connected (`pathConnectedSpace_of_compact_locallyConnected`), and every connected
   component `connectedComponent x` is a compact locally connected path-connected continuum covered
   exact-range by a continuous map from `unitInterval`
   (`exists_continuous_surjective_unitInterval_connectedComponent`).
4. **Domain-authentic witnesses and hypothesis sharpness**: a Peano space-filling curve witness onto
   `unitInterval × unitInterval` (`exists_continuous_surjective_unitInterval_prod`) and nontrivial
   metric counterexamples showing that none of `LocallyConnectedSpace` (harmonic comb continuum),
   `ConnectedSpace` (`Bool`), or `CompactSpace` (`ℝ`) can be omitted.

## Main declarations

- `TopologicalSpace.locallyPathConnectedSpace_unitInterval`,
  `TopologicalSpace.locallyConnectedSpace_unitInterval`,
  `TopologicalSpace.locallyConnectedSpace_of_continuous_surjective_unitInterval`,
  `TopologicalSpace.isContinuum_univ_of_continuous_surjective_unitInterval`.
- `TopologicalSpace.exists_continuous_unitInterval_subset_of_isOpen_isConnected`,
  `TopologicalSpace.exists_continuous_surjective_unitInterval_with_endpoints`,
  `TopologicalSpace.exists_continuous_surjective_unitInterval`,
  `TopologicalSpace.hahn_mazurkiewicz_iff`,
  `TopologicalSpace.isContinuum_univ_and_locallyConnectedSpace_iff_surjective_unitInterval`.
- `TopologicalSpace.isPathConnected_of_isOpen_isConnected`,
  `TopologicalSpace.locPathConnectedSpace_of_compact_locallyConnected`,
  `TopologicalSpace.pathConnectedSpace_of_compact_locallyConnected`,
  `TopologicalSpace.isCompact_connectedComponent`,
  `TopologicalSpace.isContinuum_connectedComponent`,
  `TopologicalSpace.locallyConnectedSpace_connectedComponent`,
  `TopologicalSpace.isPathConnected_connectedComponent_of_compact_locallyConnected`,
  `TopologicalSpace.pathConnectedSpace_connectedComponent_of_compact_locallyConnected`,
  `TopologicalSpace.exists_continuous_surjective_unitInterval_connectedComponent`.
- `TopologicalSpace.exists_continuous_surjective_unitInterval_prod`,
  `TopologicalSpace.exists_compact_connected_not_locallyConnected_not_surjective_unitInterval`,
  `TopologicalSpace.not_exists_continuous_surjective_unitInterval_bool`,
  `TopologicalSpace.not_exists_continuous_surjective_unitInterval_real`.

## References

* Yuto Nakajima, Takayuki Watanabe, *On the topology of the limit sets of non-autonomous
  iterated function systems*, arXiv:2510.23255 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace TopologicalSpace

open Filter Metric Set Topology

/-! ### Local connectivity of the unit interval and quotient descent -/

section UnitIntervalQuotient

/-- The closed unit interval `[0, 1] ⊆ ℝ` (`unitInterval`) is locally path-connected. -/
theorem locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace unitInterval := by
  refine ⟨fun x ↦ ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨t, ht⟩ ↦ mem_of_superset ht.1.1 ht.2⟩⟩⟩
  obtain ⟨u, hu_nhds, hus⟩ := (mem_nhds_subtype unitInterval x s).mp hs
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu_nhds
  refine ⟨(↑) ⁻¹' Metric.ball (x : ℝ) r, ⟨?_, ?_⟩, (preimage_mono hru).trans hus⟩
  · exact continuousAt_subtypeVal.preimage_mem_nhds (Metric.ball_mem_nhds (x : ℝ) hr)
  · rw [← Subtype.preimage_coe_self_inter]
    refine IsPathConnected.preimage_coe ?_ inter_subset_left
    have hconv_ball : Convex ℝ (Metric.ball (x : ℝ) r) :=
      Real.ball_eq_Ioo (x : ℝ) r ▸ convex_Ioo ((x : ℝ) - r) ((x : ℝ) + r)
    exact ((convex_Icc (0 : ℝ) 1).inter hconv_ball).isPathConnected
      ⟨(x : ℝ), x.property, Metric.mem_ball_self hr⟩

/-- The closed unit interval `[0, 1] ⊆ ℝ` (`unitInterval`) is locally connected. -/
theorem locallyConnectedSpace_unitInterval : LocallyConnectedSpace unitInterval := by
  have := locallyPathConnectedSpace_unitInterval
  infer_instance

/-- Any Hausdorff space admitting a continuous surjection from `unitInterval` is locally
connected. -/
theorem locallyConnectedSpace_of_continuous_surjective_unitInterval {X : Type*}
    [TopologicalSpace X] [T2Space X] {f : unitInterval → X} (hf : Continuous f)
    (hsurj : Function.Surjective f) : LocallyConnectedSpace X := by
  have := locallyConnectedSpace_unitInterval
  exact (hf.isClosedMap.isQuotientMap hf hsurj).isCoinducing.locallyConnectedSpace

/-- Any topological space admitting a continuous surjection from `unitInterval` has `Set.univ` as a
continuum. -/
theorem isContinuum_univ_of_continuous_surjective_unitInterval {X : Type*} [TopologicalSpace X]
    {f : unitInterval → X} (hf : Continuous f) (hsurj : Function.Surjective f) :
    IsContinuum (univ : Set X) := by
  have : CompactSpace X := hsurj.compactSpace hf
  have : ConnectedSpace X := hsurj.connectedSpace hf
  exact isContinuum_univ

end UnitIntervalQuotient

/-! ### Subdivision chains and the Hahn–Mazurkiewicz theorem -/

section HahnMazurkiewicz

private lemma isBounded_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X] (s : Set X) :
    Bornology.IsBounded s :=
  isCompact_univ.isBounded.subset (subset_univ s)

private lemma exists_open_connected_closure_diam_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {y : X} (hy : y ∈ U) {η : ℝ}
    (hη : 0 < η) :
    ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ IsConnected W ∧ closure W ⊆ U ∧
      Metric.diam (closure W) < η := by
  obtain ⟨δ, hδ, hballU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hy)
  let ρ : ℝ := min (δ / 2) (η / 3)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (by positivity)
  obtain ⟨W, hW_sub, hW_open, hyW, hW_conn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹_› y (Metric.ball y ρ)
      (Metric.ball_mem_nhds y hρ)
  have hcl_cb : closure W ⊆ Metric.closedBall y ρ :=
    (closure_mono hW_sub).trans closure_ball_subset_closedBall
  have hcb_U : Metric.closedBall y ρ ⊆ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ))).trans hballU
  have hdiam_cb : Metric.diam (Metric.closedBall y ρ) ≤ 2 * ρ := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun a ha b hb ↦ ?_
    calc
      dist a b ≤ dist a y + dist y b := dist_triangle a y b
      _ = dist a y + dist b y := by rw [dist_comm y b]
      _ ≤ ρ + ρ := add_le_add (Metric.mem_closedBall.mp ha) (Metric.mem_closedBall.mp hb)
      _ = 2 * ρ := by ring
  refine ⟨W, hW_open, hyW, hW_conn, hcl_cb.trans hcb_U, ?_⟩
  calc
    Metric.diam (closure W) ≤ Metric.diam (Metric.closedBall y ρ) :=
      Metric.diam_mono hcl_cb (isBounded_of_compactSpace _)
    _ ≤ 2 * ρ := hdiam_cb
    _ ≤ 2 * (η / 3) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
    _ < η := by linarith

private structure ChainTuple (X : Type*) (M : ℕ) where
  U : Fin M → Set X
  K : Fin M → Set X
  pts : Fin (M + 1) → X

private structure IsChainCover {X : Type*} [MetricSpace X] (U₀ : Set X) (η : ℝ) (p q : X)
    (S : Set X) {M : ℕ} (C : ChainTuple X M) : Prop where
  hM : 1 ≤ M
  pts_zero : C.pts 0 = p
  pts_last : C.pts (Fin.last M) = q
  isOpen_U : ∀ j, IsOpen (C.U j)
  isConnected_U : ∀ j, IsConnected (C.U j)
  closure_sub : ∀ j, closure (C.U j) ⊆ U₀
  diam_lt : ∀ j, Metric.diam (closure (C.U j)) < η
  isCompact_K : ∀ j, IsCompact (C.K j)
  K_sub_U : ∀ j, C.K j ⊆ C.U j
  fst_mem : ∀ j : Fin M, C.pts j.castSucc ∈ C.K j
  snd_mem : ∀ j : Fin M, C.pts j.succ ∈ C.K j
  cover : S ⊆ ⋃ j : Fin M, C.K j

private def HasChainCover {X : Type*} [MetricSpace X] (U₀ : Set X) (η : ℝ) (p q : X)
    (S : Set X) : Prop :=
  ∃ (M : ℕ) (C : ChainTuple X M), IsChainCover U₀ η p q S C

private lemma HasChainCover.mono {X : Type*} [MetricSpace X] {U₀ : Set X} {η : ℝ} {p q : X}
    {S S' : Set X} (hsub : S' ⊆ S) : HasChainCover U₀ η p q S → HasChainCover U₀ η p q S'
  | ⟨M, C, hC⟩ => ⟨M, C, { hC with cover := hsub.trans hC.cover }⟩

private lemma hasChainCover_empty_of_mem_set {X : Type*} [MetricSpace X] {U₀ W : Set X} {η : ℝ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_cl : closure W ⊆ U₀)
    (hW_diam : Metric.diam (closure W) < η) {a b : X} (ha : a ∈ W) (hb : b ∈ W) :
    HasChainCover U₀ η a b ∅ :=
  ⟨1, ⟨fun _ ↦ W, fun _ ↦ {a, b}, Fin.cases a (fun _ ↦ b)⟩,
    { hM := le_rfl
      pts_zero := rfl
      pts_last := rfl
      isOpen_U := fun _ ↦ hW_open
      isConnected_U := fun _ ↦ hW_conn
      closure_sub := fun _ ↦ hW_cl
      diam_lt := fun _ ↦ hW_diam
      isCompact_K := fun _ ↦ ((finite_singleton _).insert _).isCompact
      K_sub_U := fun _ _ hx ↦ hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)
      fst_mem := fun j ↦ by fin_cases j; exact Or.inl rfl
      snd_mem := fun j ↦ by fin_cases j; exact Or.inr rfl
      cover := empty_subset _ }⟩

private lemma HasChainCover.trans {X : Type*} [MetricSpace X] {U₀ : Set X} {η : ℝ} {p q w : X}
    {S₁ S₂ : Set X} :
    HasChainCover U₀ η p q S₁ → HasChainCover U₀ η q w S₂ → HasChainCover U₀ η p w (S₁ ∪ S₂)
  | ⟨r₁, C₁, h₁⟩, ⟨r₂, C₂, h₂⟩ => by
    have hr₁ := h₁.hM; have hr₂ := h₂.hM
    let C : ChainTuple X (r₁ + r₂) :=
      { U := fun j ↦ if h : (j : ℕ) < r₁ then C₁.U ⟨j, h⟩ else C₂.U ⟨j - r₁, by omega⟩
        K := fun j ↦ if h : (j : ℕ) < r₁ then C₁.K ⟨j, h⟩ else C₂.K ⟨j - r₁, by omega⟩
        pts := fun i ↦
          if h : (i : ℕ) ≤ r₁ then C₁.pts ⟨i, by omega⟩ else C₂.pts ⟨i - r₁, by omega⟩ }
    refine ⟨r₁ + r₂, C,
      { hM := by omega
        pts_zero := by simp [C, h₁.pts_zero]
        pts_last := by
          have hnle : ¬ (r₁ + r₂ ≤ r₁) := by omega
          simp only [C, Fin.val_last, hnle, ↓reduceDIte]
          rw [← h₂.pts_last]
          congr 1; apply Fin.ext; dsimp; omega
        isOpen_U := fun j ↦ by
          by_cases h : (j : ℕ) < r₁ <;> simp [C, h, h₁.isOpen_U, h₂.isOpen_U]
        isConnected_U := fun j ↦ by
          by_cases h : (j : ℕ) < r₁ <;> simp [C, h, h₁.isConnected_U, h₂.isConnected_U]
        closure_sub := fun j ↦ by
          by_cases h : (j : ℕ) < r₁ <;> simp [C, h, h₁.closure_sub, h₂.closure_sub]
        diam_lt := fun j ↦ by
          by_cases h : (j : ℕ) < r₁
          · simp only [C, h, ↓reduceDIte]; exact h₁.diam_lt ⟨j, h⟩
          · simp only [C, h, ↓reduceDIte]; exact h₂.diam_lt ⟨j - r₁, by omega⟩
        isCompact_K := fun j ↦ by
          by_cases h : (j : ℕ) < r₁ <;> simp [C, h, h₁.isCompact_K, h₂.isCompact_K]
        K_sub_U := fun j ↦ by
          by_cases h : (j : ℕ) < r₁ <;> simp [C, h, h₁.K_sub_U, h₂.K_sub_U]
        fst_mem := fun j ↦ by
          by_cases h : (j : ℕ) < r₁
          · have hle : (j : ℕ) ≤ r₁ := h.le
            simpa [C, h, hle] using h₁.fst_mem ⟨j, h⟩
          · by_cases heq : (j : ℕ) = r₁
            · have hle : (j : ℕ) ≤ r₁ := heq.le
              simp only [C, h, Fin.val_castSucc, hle, ↓reduceDIte]
              have hlast : (⟨(j : ℕ), by omega⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by ext; simp [heq]
              rw [hlast, h₁.pts_last, ← h₂.pts_zero]
              have hzero : (⟨(j : ℕ) - r₁, by omega⟩ : Fin r₂) = ⟨0, hr₂⟩ := by
                apply Fin.ext; simp [heq]
              rw [hzero]
              exact h₂.fst_mem ⟨0, hr₂⟩
            · have hnle : ¬ ((j : ℕ) ≤ r₁) := by omega
              simp only [C, h, Fin.val_castSucc, hnle, ↓reduceDIte]
              exact h₂.fst_mem ⟨(j : ℕ) - r₁, by omega⟩
        snd_mem := fun j ↦ by
          by_cases h : (j : ℕ) < r₁
          · have hle : (j : ℕ) + 1 ≤ r₁ := h
            simpa [C, h, hle] using h₁.snd_mem ⟨j, h⟩
          · have hnle : ¬ ((j : ℕ) + 1 ≤ r₁) := by omega
            simp only [C, h, Fin.val_succ, hnle, ↓reduceDIte]
            convert h₂.snd_mem ⟨j - r₁, by omega⟩ using 2
            apply Fin.ext; simp; omega
        cover := fun x hx ↦ by
          rcases hx with hx₁ | hx₂
          · obtain ⟨j, hj⟩ := mem_iUnion.mp (h₁.cover hx₁)
            exact mem_iUnion.mpr ⟨⟨j, by omega⟩, by simp [C, j.isLt, hj]⟩
          · obtain ⟨j, hj⟩ := mem_iUnion.mp (h₂.cover hx₂)
            refine mem_iUnion.mpr ⟨⟨r₁ + j, by omega⟩, ?_⟩
            have hnlt : ¬ (r₁ + (j : ℕ) < r₁) := by omega
            simp only [C, hnlt, ↓reduceDIte]
            have hidx : (⟨r₁ + (j : ℕ) - r₁, by omega⟩ : Fin r₂) = j := by
              apply Fin.ext; dsimp; omega
            rwa [hidx] }⟩

private lemma exists_hasChainCover_empty {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U₀ : Set X} (hU_open : IsOpen U₀) (hU_conn : IsConnected U₀)
    {η : ℝ} (hη : 0 < η) {a b : X} (ha : a ∈ U₀) (hb : b ∈ U₀) :
    HasChainCover U₀ η a b ∅ := by
  classical
  let R : Set X := {x : X | x ∈ U₀ ∧ HasChainCover U₀ η a x ∅}
  have hR_open : IsOpen R := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hax⟩
    obtain ⟨W, hW_open, hxW, hW_conn, hW_cl, hW_diam⟩ :=
      exists_open_connected_closure_diam_lt hU_open hxU hη
    refine ⟨W, fun y hyW ↦ ⟨(subset_closure.trans hW_cl) hyW, ?_⟩, hW_open, hxW⟩
    simpa using hax.trans (hasChainCover_empty_of_mem_set hW_open hW_conn hW_cl hW_diam hxW hyW)
  have hUR_open : IsOpen (U₀ \ R) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hxR⟩
    obtain ⟨W, hW_open, hxW, hW_conn, hW_cl, hW_diam⟩ :=
      exists_open_connected_closure_diam_lt hU_open hxU hη
    refine ⟨W, fun y hyW ↦ ⟨(subset_closure.trans hW_cl) hyW, fun hay ↦ hxR ⟨hxU, ?_⟩⟩,
      hW_open, hxW⟩
    simpa using hay.2.trans (hasChainCover_empty_of_mem_set hW_open hW_conn hW_cl hW_diam hyW hxW)
  have haR : a ∈ R := by
    obtain ⟨W, hW_open, haW, hW_conn, hW_cl, hW_diam⟩ :=
      exists_open_connected_closure_diam_lt hU_open ha hη
    exact ⟨ha, hasChainCover_empty_of_mem_set hW_open hW_conn hW_cl hW_diam haW haW⟩
  have hcov : U₀ ⊆ R ∪ (U₀ \ R) := fun x hx ↦
    if hxR : x ∈ R then Or.inl hxR else Or.inr ⟨hx, hxR⟩
  by_contra hnb
  obtain ⟨z, -, hzR, hzUR⟩ := hU_conn.isPreconnected R (U₀ \ R) hR_open hUR_open hcov
    ⟨a, ha, haR⟩ ⟨b, hb, hb, fun hbR ↦ hnb hbR.2⟩
  exact hzUR.2 hzR

private lemma exists_local_compact_blob {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U₀ : Set X} (hU_open : IsOpen U₀) {η : ℝ} (hη : 0 < η)
    {y : X} (hy : y ∈ U₀) :
    ∃ (G D : Set X), IsOpen G ∧ y ∈ G ∧ G ⊆ D ∧ HasChainCover U₀ η y y D := by
  obtain ⟨W, hW_open, hyW, hW_conn, hW_cl, hW_diam⟩ :=
    exists_open_connected_closure_diam_lt hU_open hy hη
  obtain ⟨δ, hδ, hballW⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hyW)
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  let D : Set X := Metric.closedBall y r
  have hyD : y ∈ D := Metric.mem_closedBall_self hr.le
  refine ⟨Metric.ball y r, D, Metric.isOpen_ball, Metric.mem_ball_self hr,
    Metric.ball_subset_closedBall, 1, ⟨fun _ ↦ W, fun _ ↦ D, fun _ ↦ y⟩,
    { hM := le_rfl
      pts_zero := rfl
      pts_last := rfl
      isOpen_U := fun _ ↦ hW_open
      isConnected_U := fun _ ↦ hW_conn
      closure_sub := fun _ ↦ hW_cl
      diam_lt := fun _ ↦ hW_diam
      isCompact_K := fun _ ↦ Metric.isClosed_closedBall.isCompact
      K_sub_U := fun _ ↦ (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hballW
      fst_mem := fun _ ↦ hyD
      snd_mem := fun _ ↦ hyD
      cover := fun _ hz ↦ mem_iUnion.mpr ⟨0, hz⟩ }⟩

private lemma exists_hasChainCover_list {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U₀ : Set X} (hU_open : IsOpen U₀) (hU_conn : IsConnected U₀)
    {η : ℝ} (hη : 0 < η) (D : X → Set X) (hD : ∀ y ∈ U₀, HasChainCover U₀ η y y (D y)) :
    ∀ (l : List X), (∀ y ∈ l, y ∈ U₀) → ∀ {p q : X}, p ∈ U₀ → q ∈ U₀ →
      HasChainCover U₀ η p q (⋃ y ∈ l, D y)
  | [], _, _, _, hp, hq => by simpa using exists_hasChainCover_empty hU_open hU_conn hη hp hq
  | y :: l, hl, _, _, hp, hq => by
    have hyU : y ∈ U₀ := hl y List.mem_cons_self
    have hlU : ∀ z ∈ l, z ∈ U₀ := fun z hz ↦ hl z (List.mem_cons_of_mem y hz)
    have h₁ := exists_hasChainCover_empty hU_open hU_conn hη hp hyU
    have h₃ := exists_hasChainCover_list hU_open hU_conn hη D hD l hlU hyU hq
    refine (h₁.trans ((hD y hyU).trans h₃)).mono fun x hx ↦ ?_
    simp only [mem_iUnion, List.mem_cons, exists_prop] at hx
    rcases hx with ⟨z, rfl | hzl, hxz⟩
    · exact Or.inr (Or.inl hxz)
    · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨z, hzl, hxz⟩))

private lemma exists_hasChainCover {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U₀ K₀ : Set X} (hU_open : IsOpen U₀) (hU_conn : IsConnected U₀)
    (hK_comp : IsCompact K₀) (hKU : K₀ ⊆ U₀) {p q : X} (hp : p ∈ U₀) (hq : q ∈ U₀) {η : ℝ}
    (hη : 0 < η) :
    HasChainCover U₀ η p q K₀ := by
  classical
  have hblob : ∀ y : U₀, ∃ G D : Set X,
      IsOpen G ∧ (y : X) ∈ G ∧ G ⊆ D ∧ HasChainCover U₀ η y y D :=
    fun y ↦ exists_local_compact_blob hU_open hη y.property
  choose G_sub D_sub hG_open hyG hGD hD_chain using hblob
  let G : X → Set X := fun y ↦ if hy : y ∈ U₀ then G_sub ⟨y, hy⟩ else ∅
  let D : X → Set X := fun y ↦ if hy : y ∈ U₀ then D_sub ⟨y, hy⟩ else ∅
  have hK_cov : K₀ ⊆ ⋃ y ∈ K₀, G y := fun y hyK ↦
    mem_iUnion₂.mpr ⟨y, hyK, by simp [G, hKU hyK, hyG ⟨y, hKU hyK⟩]⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun y hyK ↦ by simp only [G, hKU hyK, ↓reduceDIte]; exact hG_open ⟨y, hKU hyK⟩) hK_cov
  let F : Finset X := ht_fin.toFinset
  have hF_U : ∀ y ∈ F.toList, y ∈ U₀ := fun y hy ↦
    hKU (ht_sub (ht_fin.mem_toFinset.mp (Finset.mem_toList.mp hy)))
  have hchain : HasChainCover U₀ η p q (⋃ y ∈ F.toList, D y) :=
    exists_hasChainCover_list hU_open hU_conn hη D
      (fun y hyU ↦ by simpa [D, hyU] using hD_chain ⟨y, hyU⟩) F.toList hF_U hp hq
  refine hchain.mono (ht_cov.trans fun x hx ↦ ?_)
  obtain ⟨y, hy_t, hxy⟩ := mem_iUnion₂.mp hx
  have hyU : y ∈ U₀ := hKU (ht_sub hy_t)
  refine mem_iUnion₂.mpr ⟨y, Finset.mem_toList.mpr (ht_fin.mem_toFinset.mpr hy_t), ?_⟩
  simp only [D, hyU, ↓reduceDIte]
  simp only [G, hyU, ↓reduceDIte] at hxy
  exact hGD ⟨y, hyU⟩ hxy

private def ChainTuple.pad {X : Type*} {r : ℕ} (hr : 1 ≤ r) (C : ChainTuple X r) (q : X)
    (R : ℕ) : ChainTuple X R where
  U j := if h : (j : ℕ) < r then C.U ⟨j, h⟩ else C.U ⟨r - 1, by omega⟩
  K j := if h : (j : ℕ) < r then C.K ⟨j, h⟩ else {q}
  pts i := if h : (i : ℕ) ≤ r then C.pts ⟨i, by omega⟩ else q

private lemma IsChainCover.pad {X : Type*} [MetricSpace X] {U₀ : Set X} {η : ℝ} {p q : X}
    {S : Set X} {r R : ℕ} {C : ChainTuple X r} (hC : IsChainCover U₀ η p q S C) (hrR : r ≤ R) :
    IsChainCover U₀ η p q S (C.pad hC.hM q R) := by
  have hr := hC.hM
  refine
    { hM := hr.trans hrR
      pts_zero := by simp [ChainTuple.pad, hC.pts_zero]
      pts_last := by
        simp only [ChainTuple.pad, Fin.val_last]
        by_cases h : R ≤ r
        · have heq : R = r := le_antisymm h hrR
          subst heq
          simp only [le_rfl, ↓reduceDIte]
          exact hC.pts_last
        · simp [h]
      isOpen_U := fun j ↦ by
        by_cases h : (j : ℕ) < r <;> simp [ChainTuple.pad, h, hC.isOpen_U]
      isConnected_U := fun j ↦ by
        by_cases h : (j : ℕ) < r <;> simp [ChainTuple.pad, h, hC.isConnected_U]
      closure_sub := fun j ↦ by
        by_cases h : (j : ℕ) < r <;> simp [ChainTuple.pad, h, hC.closure_sub]
      diam_lt := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · simp only [ChainTuple.pad, h, ↓reduceDIte]; exact hC.diam_lt ⟨j, h⟩
        · simp only [ChainTuple.pad, h, ↓reduceDIte]; exact hC.diam_lt ⟨r - 1, by omega⟩
      isCompact_K := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · simp only [ChainTuple.pad, h, ↓reduceDIte]; exact hC.isCompact_K ⟨j, h⟩
        · simp only [ChainTuple.pad, h, ↓reduceDIte]; exact isCompact_singleton
      K_sub_U := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · simp [ChainTuple.pad, h, hC.K_sub_U]
        · simp only [ChainTuple.pad, h, ↓reduceDIte, singleton_subset_iff]
          have hmem := hC.K_sub_U ⟨r - 1, by omega⟩ (hC.snd_mem ⟨r - 1, by omega⟩)
          have hsucc : (⟨r - 1, by omega⟩ : Fin r).succ = Fin.last r := by ext; simp; omega
          rwa [hsucc, hC.pts_last] at hmem
      fst_mem := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · have hle : (j : ℕ) ≤ r := h.le
          simpa [ChainTuple.pad, h, hle] using hC.fst_mem ⟨j, h⟩
        · by_cases heq : (j : ℕ) = r
          · have hle : (j : ℕ) ≤ r := heq.le
            simp only [ChainTuple.pad, h, Fin.val_castSucc, hle, ↓reduceDIte, mem_singleton_iff]
            rw [← hC.pts_last]
            congr 1; apply Fin.ext; simp [heq]
          · have hnle : ¬ ((j : ℕ) ≤ r) := by omega
            simp [ChainTuple.pad, h, hnle]
      snd_mem := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · have hle : (j : ℕ) + 1 ≤ r := h
          simpa [ChainTuple.pad, h, hle] using hC.snd_mem ⟨j, h⟩
        · have hnle : ¬ ((j : ℕ) + 1 ≤ r) := by omega
          simp [ChainTuple.pad, h, hnle]
      cover := fun x hx ↦ by
        obtain ⟨j, hj⟩ := mem_iUnion.mp (hC.cover hx)
        exact mem_iUnion.mpr ⟨⟨j, lt_of_lt_of_le j.isLt hrR⟩, by simp [ChainTuple.pad, j.isLt,
            hj]⟩ }

private structure IsLevelTuple {X : Type*} [MetricSpace X] (K₀ : Set X) (x₀ x₁ : X)
    {M : ℕ} (C : ChainTuple X M) : Prop where
  hM : 1 ≤ M
  pts_zero : C.pts 0 = x₀
  pts_last : C.pts (Fin.last M) = x₁
  isOpen_U : ∀ k, IsOpen (C.U k)
  isConnected_U : ∀ k, IsConnected (C.U k)
  isCompact_K : ∀ k, IsCompact (C.K k)
  K_sub_U : ∀ k, C.K k ⊆ C.U k
  fst_mem : ∀ k : Fin M, C.pts k.castSucc ∈ C.K k
  snd_mem : ∀ k : Fin M, C.pts k.succ ∈ C.K k
  cover : K₀ ⊆ ⋃ k : Fin M, C.K k

private structure LevelBundle (X : Type*) [MetricSpace X] (K₀ : Set X) (x₀ x₁ : X) where
  M : ℕ
  tuple : ChainTuple X M
  valid : IsLevelTuple K₀ x₀ x₁ tuple

private def levelBundleZero {X : Type*} [MetricSpace X] {U₀ K₀ : Set X}
    (hU₀_open : IsOpen U₀) (hU₀_conn : IsConnected U₀) (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ U₀) {x₀ x₁ : X} (hx₀ : x₀ ∈ U₀) (hx₁ : x₁ ∈ U₀) :
    LevelBundle X K₀ x₀ x₁ where
  M := 1
  tuple := ⟨fun _ ↦ U₀, fun _ ↦ K₀ ∪ {x₀, x₁}, Fin.cases x₀ (fun _ ↦ x₁)⟩
  valid :=
    { hM := le_rfl
      pts_zero := rfl
      pts_last := rfl
      isOpen_U := fun _ ↦ hU₀_open
      isConnected_U := fun _ ↦ hU₀_conn
      isCompact_K := fun _ ↦ hK₀_comp.union ((finite_singleton _).insert _).isCompact
      K_sub_U := fun _ ↦ union_subset hK₀_sub (by rintro z (rfl | rfl) <;> assumption)
      fst_mem := fun k ↦ by fin_cases k; exact Or.inr (Or.inl rfl)
      snd_mem := fun k ↦ by fin_cases k; exact Or.inr (Or.inr rfl)
      cover := fun _ hz ↦ mem_iUnion.mpr ⟨0, Or.inl hz⟩ }

private structure RefinedBundle {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (prev : LevelBundle X K₀ x₀ x₁) (η : ℝ) where
  R : ℕ
  hR : 1 ≤ R
  next : LevelBundle X K₀ x₀ x₁
  M_eq : next.M = prev.M * R
  closure_sub_prev : ∀ m : Fin next.M,
    closure (next.tuple.U m) ⊆
      prev.tuple.U ⟨(m : ℕ) / R, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← M_eq]; exact m.isLt)⟩
  diam_lt : ∀ m : Fin next.M, Metric.diam (closure (next.tuple.U m)) < η

private lemma flattenPts_snd_mem {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    {prev : LevelBundle X K₀ x₀ x₁} {η : ℝ} {R : ℕ} (hR : 1 ≤ R)
    (P : Fin prev.M → ChainTuple X R)
    (hP : ∀ k : Fin prev.M, IsChainCover (prev.tuple.U k) η
      (prev.tuple.pts k.castSucc) (prev.tuple.pts k.succ) (prev.tuple.K k) (P k))
    (m : Fin (prev.M * R)) :
    let hdiv_lt : ∀ i : ℕ, i < prev.M * R → i / R < prev.M := fun i hi ↦
      Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hi)
    let hmod_lt : ∀ i : ℕ, i % R < R := fun i ↦ Nat.mod_lt i hR
    (if hi : (m.succ : ℕ) < prev.M * R then
      (P ⟨(m.succ : ℕ) / R, hdiv_lt m.succ hi⟩).pts
        ⟨(m.succ : ℕ) % R, lt_trans (hmod_lt m.succ) (Nat.lt_succ_self R)⟩
    else x₁) ∈ (P ⟨(m : ℕ) / R, hdiv_lt m m.isLt⟩).K ⟨(m : ℕ) % R, hmod_lt m⟩ := by
  intro hdiv_lt hmod_lt
  have hv := prev.valid
  let k : Fin prev.M := ⟨(m : ℕ) / R, hdiv_lt m m.isLt⟩
  let j : Fin R := ⟨(m : ℕ) % R, hmod_lt m⟩
  have hm_decomp : (m : ℕ) = (k : ℕ) * R + (j : ℕ) := by
    dsimp [k, j]; rw [mul_comm ((m : ℕ) / R) R, Nat.div_add_mod]
  by_cases hj : (j : ℕ) + 1 < R
  · have hsucc_lt : (m : ℕ) + 1 < prev.M * R := by
      calc
        (m : ℕ) + 1 = (k : ℕ) * R + ((j : ℕ) + 1) := by omega
        _ < (k : ℕ) * R + R := Nat.add_lt_add_left hj _
        _ = ((k : ℕ) + 1) * R := by ring
        _ ≤ prev.M * R := Nat.mul_le_mul_right R k.isLt
    have hdiv_eq : ((m : ℕ) + 1) / R = (k : ℕ) := by
      rw [hm_decomp, add_assoc, mul_comm (k : ℕ) R,
        Nat.mul_add_div hR, Nat.div_eq_of_lt hj, add_zero]
    have hmod_eq : ((m : ℕ) + 1) % R = (j : ℕ) + 1 := by
      rw [hm_decomp, add_assoc, mul_comm (k : ℕ) R, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    have hk_eq : (⟨((m : ℕ) + 1) / R, hdiv_lt _ hsucc_lt⟩ : Fin prev.M) = k := by
      ext; exact hdiv_eq
    have hj_eq :
        (⟨((m : ℕ) + 1) % R, lt_trans (hmod_lt _) (Nat.lt_succ_self R)⟩ : Fin (R + 1)) =
          j.succ := by ext; simp [j, hmod_eq]
    simp only [Fin.val_succ, hsucc_lt, ↓reduceDIte, hk_eq, hj_eq]
    exact (hP k).snd_mem j
  · have hj_eq_R : (j : ℕ) + 1 = R := by have := j.isLt; omega
    have hm_succ : (m : ℕ) + 1 = ((k : ℕ) + 1) * R := by
      calc
        (m : ℕ) + 1 = (k : ℕ) * R + ((j : ℕ) + 1) := by omega
        _ = (k : ℕ) * R + R := by rw [hj_eq_R]
        _ = ((k : ℕ) + 1) * R := by ring
    have hj_succ_last : j.succ = Fin.last R := by ext; simp [hj_eq_R]
    suffices hgoal_pt :
        (if hi : (m.succ : ℕ) < prev.M * R then
          (P ⟨(m.succ : ℕ) / R, hdiv_lt m.succ hi⟩).pts
            ⟨(m.succ : ℕ) % R, lt_trans (hmod_lt m.succ) (Nat.lt_succ_self R)⟩
        else x₁) = (P k).pts j.succ by
      rw [hgoal_pt]; exact (hP k).snd_mem j
    rw [hj_succ_last, (hP k).pts_last]
    by_cases hk_lt : (k : ℕ) + 1 < prev.M
    · have hsucc_lt : (m : ℕ) + 1 < prev.M * R := by
        rw [hm_succ]; exact Nat.mul_lt_mul_of_pos_right hk_lt hR
      have hdiv_eq : ((m : ℕ) + 1) / R = (k : ℕ) + 1 := by rw [hm_succ, Nat.mul_div_cancel _ hR]
      have hmod_eq : ((m : ℕ) + 1) % R = 0 := by rw [hm_succ, Nat.mul_mod_left]
      have hk_next :
          (⟨((m : ℕ) + 1) / R, hdiv_lt _ hsucc_lt⟩ : Fin prev.M) = ⟨(k : ℕ) + 1, hk_lt⟩ := by
        ext; exact hdiv_eq
      have hj_zero :
          (⟨((m : ℕ) + 1) % R, lt_trans (hmod_lt _) (Nat.lt_succ_self R)⟩ : Fin (R + 1)) =
            0 := by ext; simp [hmod_eq]
      simp only [Fin.val_succ, hsucc_lt, ↓reduceDIte, hk_next, hj_zero]
      rw [(hP ⟨(k : ℕ) + 1, hk_lt⟩).pts_zero]
      rfl
    · have hk_eq : (k : ℕ) + 1 = prev.M := by have := k.isLt; omega
      have hnlt : ¬ ((m : ℕ) + 1 < prev.M * R) := by simp [hm_succ, hk_eq]
      simp only [Fin.val_succ, hnlt, ↓reduceDIte]
      have hk_succ_last : k.succ = Fin.last prev.M := by ext; simp [hk_eq]
      rw [hk_succ_last, hv.pts_last]

private noncomputable def refineLevelBundle {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (prev : LevelBundle X K₀ x₀ x₁) {η : ℝ} (hη : 0 < η) :
    RefinedBundle prev η := by
  classical
  have hv := prev.valid
  have hex : ∀ k : Fin prev.M, HasChainCover (prev.tuple.U k) η
      (prev.tuple.pts k.castSucc) (prev.tuple.pts k.succ) (prev.tuple.K k) :=
    fun k ↦ exists_hasChainCover (hv.isOpen_U k) (hv.isConnected_U k) (hv.isCompact_K k)
      (hv.K_sub_U k) (hv.K_sub_U k (hv.fst_mem k)) (hv.K_sub_U k (hv.snd_mem k)) hη
  choose r Craw hCraw using hex
  let R : ℕ := 1 + Finset.univ.sup r
  have hR : 1 ≤ R := by omega
  have hrR : ∀ k : Fin prev.M, r k ≤ R := fun k ↦
    (Finset.le_sup (f := r) (Finset.mem_univ k)).trans (Nat.le_add_left _ 1)
  let P : Fin prev.M → ChainTuple X R := fun k ↦
    (Craw k).pad (hCraw k).hM (prev.tuple.pts k.succ) R
  have hP : ∀ k : Fin prev.M, IsChainCover (prev.tuple.U k) η
      (prev.tuple.pts k.castSucc) (prev.tuple.pts k.succ) (prev.tuple.K k) (P k) :=
    fun k ↦ (hCraw k).pad (hrR k)
  let M' : ℕ := prev.M * R
  have hM' : 1 ≤ M' := Nat.mul_pos hv.hM hR
  have hdiv_lt : ∀ m : ℕ, m < M' → m / R < prev.M := fun m hm ↦
    Nat.div_lt_of_lt_mul (by simpa [M', mul_comm] using hm)
  have hmod_lt : ∀ m : ℕ, m % R < R := fun m ↦ Nat.mod_lt m hR
  let T : ChainTuple X M' :=
    { U := fun m ↦ (P ⟨m / R, hdiv_lt m m.isLt⟩).U ⟨m % R, hmod_lt m⟩
      K := fun m ↦ (P ⟨m / R, hdiv_lt m m.isLt⟩).K ⟨m % R, hmod_lt m⟩
      pts := fun i ↦ if hi : (i : ℕ) < M' then
          (P ⟨i / R, hdiv_lt i hi⟩).pts ⟨i % R, lt_trans (hmod_lt i) (Nat.lt_succ_self R)⟩
        else x₁ }
  refine
    { R := R
      hR := hR
      M_eq := rfl
      next :=
        { M := M'
          tuple := T
          valid :=
            { hM := hM'
              pts_zero := by
                have h0 : (0 : ℕ) < M' := hM'
                simp only [T, Fin.val_zero, h0, ↓reduceDIte, Nat.zero_mod]
                have hj0 : (⟨0, lt_trans (hmod_lt 0) (Nat.lt_succ_self R)⟩ : Fin (R + 1)) = 0 :=
                  rfl
                rw [hj0, (hP ⟨0 / R, hdiv_lt 0 h0⟩).pts_zero]
                have hk0 : (⟨0 / R, hdiv_lt 0 h0⟩ : Fin prev.M).castSucc = 0 := by ext; simp
                rw [hk0, hv.pts_zero]
              pts_last := by simp [T]
              isOpen_U := fun m ↦ (hP _).isOpen_U _
              isConnected_U := fun m ↦ (hP _).isConnected_U _
              isCompact_K := fun m ↦ (hP _).isCompact_K _
              K_sub_U := fun m ↦ (hP _).K_sub_U _
              fst_mem := fun m ↦ by
                have hm : (m : ℕ) < M' := m.isLt
                simpa [T, hm] using (hP ⟨m / R, hdiv_lt m m.isLt⟩).fst_mem ⟨m % R, hmod_lt m⟩
              snd_mem := fun m ↦ flattenPts_snd_mem hR P hP m
              cover := fun x hx ↦ by
                obtain ⟨k, hxk⟩ := mem_iUnion.mp (hv.cover hx)
                obtain ⟨j, hxj⟩ := mem_iUnion.mp ((hP k).cover hxk)
                have hm_lt : (k : ℕ) * R + (j : ℕ) < M' := by
                  calc
                    (k : ℕ) * R + (j : ℕ) < (k : ℕ) * R + R := Nat.add_lt_add_left j.isLt _
                    _ = ((k : ℕ) + 1) * R := by ring
                    _ ≤ prev.M * R := Nat.mul_le_mul_right R (Nat.succ_le_of_lt k.isLt)
                refine mem_iUnion.mpr ⟨⟨(k : ℕ) * R + (j : ℕ), hm_lt⟩, ?_⟩
                have hdiv_eq : ((k : ℕ) * R + (j : ℕ)) / R = (k : ℕ) := by
                  rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt j.isLt, add_zero]
                have hmod_eq : ((k : ℕ) * R + (j : ℕ)) % R = (j : ℕ) := by
                  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
                have hk_eq : (⟨((k : ℕ) * R + (j : ℕ)) / R, hdiv_lt _ hm_lt⟩ : Fin prev.M) = k := by
                  ext; exact hdiv_eq
                have hj_eq : (⟨((k : ℕ) * R + (j : ℕ)) % R, hmod_lt _⟩ : Fin R) = j := by
                  ext; exact hmod_eq
                dsimp only [T]
                rw [hk_eq, hj_eq]
                exact hxj } }
      closure_sub_prev := fun m ↦ (hP ⟨m / R, hdiv_lt m m.isLt⟩).closure_sub ⟨m % R, hmod_lt m⟩
      diam_lt := fun m ↦ (hP ⟨m / R, hdiv_lt m m.isLt⟩).diam_lt ⟨m % R, hmod_lt m⟩ }

/-! #### Equal-mesh index arithmetic on `unitInterval` -/

private noncomputable def rawIdx (M : ℕ) (t : unitInterval) : ℕ :=
  min (M - 1) ⌊(t : ℝ) * (M : ℝ)⌋₊

private lemma rawIdx_lt {M : ℕ} (hM : 1 ≤ M) (t : unitInterval) : rawIdx M t < M :=
  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM zero_lt_one)

private noncomputable def meshIdx {M : ℕ} (hM : 1 ≤ M) (t : unitInterval) : Fin M :=
  ⟨rawIdx M t, rawIdx_lt hM t⟩

private lemma rawIdx_zero (M : ℕ) : rawIdx M 0 = 0 := by simp [rawIdx]

private lemma rawIdx_one {M : ℕ} (hM : 1 ≤ M) : rawIdx M 1 = M - 1 := by
  have _ := hM
  change min (M - 1) ⌊(1 : ℝ) * (M : ℝ)⌋₊ = M - 1
  rw [one_mul, Nat.floor_natCast]
  exact min_eq_left (Nat.sub_le M 1)

private lemma rawIdx_of_lt_one {M : ℕ} (hM : 1 ≤ M) {t : unitInterval} (ht : (t : ℝ) < 1) :
    rawIdx M t = ⌊(t : ℝ) * (M : ℝ)⌋₊ := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmul_lt : (t : ℝ) * (M : ℝ) < (M : ℝ) := by
    simpa using mul_lt_mul_of_pos_right ht hM_pos
  have hfloor_lt : ⌊(t : ℝ) * (M : ℝ)⌋₊ < M :=
    (Nat.floor_lt (mul_nonneg t.property.1 hM_pos.le)).mpr hmul_lt
  exact min_eq_right (Nat.le_sub_one_of_lt hfloor_lt)

private lemma rawIdx_mul_div {M R : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R) (t : unitInterval) :
    rawIdx (M * R) t / R = rawIdx M t := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · rw [rawIdx_of_lt_one (Nat.mul_pos hM hR) ht, rawIdx_of_lt_one hM ht, Nat.cast_mul]
    let m : ℕ := ⌊(t : ℝ) * ((M : ℝ) * (R : ℝ))⌋₊
    let k : ℕ := m / R
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hnonneg : 0 ≤ (t : ℝ) * ((M : ℝ) * (R : ℝ)) :=
      mul_nonneg t.property.1 (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg R))
    have hm_le : (m : ℝ) ≤ (t : ℝ) * (M : ℝ) * (R : ℝ) := by
      rw [mul_assoc]; exact Nat.floor_le hnonneg
    have hlt_m1 : (t : ℝ) * (M : ℝ) * (R : ℝ) < (m : ℝ) + 1 := by
      rw [mul_assoc]; exact Nat.lt_floor_add_one _
    have hkr_le_m : k * R ≤ m := Nat.div_mul_le_self m R
    have hm1_le : m + 1 ≤ (k + 1) * R := by
      have hmod := Nat.mod_lt m hR
      have hdiv := Nat.div_add_mod m R
      dsimp [k]; nlinarith
    have hk_le : (k : ℝ) ≤ (t : ℝ) * (M : ℝ) := by
      have h₁ : (k : ℝ) * (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkr_le_m
      exact le_of_mul_le_mul_right (h₁.trans hm_le) hR_pos
    have hlt_k1 : (t : ℝ) * (M : ℝ) < (k : ℝ) + 1 := by
      have h₂ : (m : ℝ) + 1 ≤ ((k : ℕ) + 1 : ℝ) * (R : ℝ) := by exact_mod_cast hm1_le
      exact lt_of_mul_lt_mul_right (hlt_m1.trans_le h₂) hR_pos.le
    exact ((Nat.floor_eq_iff (mul_nonneg t.property.1
        (Nat.cast_nonneg M))).mpr ⟨hk_le, hlt_k1⟩).symm
  · have ht1 : t = 1 := Subtype.ext ht
    subst ht1
    rw [rawIdx_one (Nat.mul_pos hM hR), rawIdx_one hM]
    have hdecomp : M * R - 1 = R * (M - 1) + (R - 1) := by
      cases M with
      | zero => omega
      | succ M₀ =>
        simp only [Nat.add_sub_cancel]
        have : (M₀ + 1) * R = R * M₀ + R := by ring
        omega
    rw [hdecomp, Nat.mul_add_div hR, Nat.div_eq_of_lt (Nat.sub_lt hR zero_lt_one), add_zero]

private lemma cast_rawIdx_le_mul {M : ℕ} (t : unitInterval) :
    (rawIdx M t : ℝ) ≤ (t : ℝ) * (M : ℝ) :=
  (Nat.cast_le.mpr (min_le_right _ _)).trans
    (Nat.floor_le (mul_nonneg t.property.1 (Nat.cast_nonneg M)))

private lemma mul_le_cast_rawIdx_add_one {M : ℕ} (hM : 1 ≤ M) (t : unitInterval) :
    (t : ℝ) * (M : ℝ) ≤ (rawIdx M t : ℝ) + 1 := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · rw [rawIdx_of_lt_one hM ht]
    exact (Nat.lt_floor_add_one _).le
  · have ht1 : t = 1 := Subtype.ext ht
    subst ht1
    rw [rawIdx_one hM]
    change (1 : ℝ) * (M : ℝ) ≤ ((M - 1 : ℕ) : ℝ) + 1
    rw [one_mul]
    have hsub : (M - 1 : ℕ) + 1 = M := Nat.sub_add_cancel hM
    exact_mod_cast hsub.ge

private lemma rawIdx_close_of_dist_lt {M : ℕ} (hM : 1 ≤ M) {s t : unitInterval}
    (hdist : dist s t < 1 / (M : ℝ)) :
    rawIdx M s ≤ rawIdx M t + 1 ∧ rawIdx M t ≤ rawIdx M s + 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have habs : |(s : ℝ) - (t : ℝ)| * (M : ℝ) < 1 := by
    have hd : |(s : ℝ) - (t : ℝ)| < 1 / (M : ℝ) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact (lt_div_iff₀ hM_pos).mp hd
  have hdiff₁ : (s : ℝ) * (M : ℝ) - (t : ℝ) * (M : ℝ) < 1 := by
    calc
      (s : ℝ) * (M : ℝ) - (t : ℝ) * (M : ℝ) = ((s : ℝ) - (t : ℝ)) * (M : ℝ) := by ring
      _ ≤ |(s : ℝ) - (t : ℝ)| * (M : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hM_pos.le
      _ < 1 := habs
  have hdiff₂ : (t : ℝ) * (M : ℝ) - (s : ℝ) * (M : ℝ) < 1 := by
    calc
      (t : ℝ) * (M : ℝ) - (s : ℝ) * (M : ℝ) = ((t : ℝ) - (s : ℝ)) * (M : ℝ) := by ring
      _ ≤ |(t : ℝ) - (s : ℝ)| * (M : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) hM_pos.le
      _ = |(s : ℝ) - (t : ℝ)| * (M : ℝ) := by rw [abs_sub_comm]
      _ < 1 := habs
  refine ⟨?_, ?_⟩ <;> by_contra hgt
  · have hge2 : (rawIdx M t : ℝ) + 2 ≤ (rawIdx M s : ℝ) := by
      exact_mod_cast (by omega : rawIdx M t + 2 ≤ rawIdx M s)
    linarith [cast_rawIdx_le_mul (M := M) s, mul_le_cast_rawIdx_add_one hM t]
  · have hge2 : (rawIdx M s : ℝ) + 2 ≤ (rawIdx M t : ℝ) := by
      exact_mod_cast (by omega : rawIdx M s + 2 ≤ rawIdx M t)
    linarith [cast_rawIdx_le_mul (M := M) t, mul_le_cast_rawIdx_add_one hM s]

private noncomputable def stepEval {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (L : LevelBundle X K₀ x₀ x₁) (t : unitInterval) : X := by
  classical
  exact if t = 1 then x₁ else L.tuple.pts (meshIdx L.valid.hM t).castSucc

private lemma stepEval_zero {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (L : LevelBundle X K₀ x₀ x₁) : stepEval L 0 = x₀ := by
  have hne : (0 : unitInterval) ≠ 1 := zero_ne_one
  simp only [stepEval, hne, ↓reduceIte]
  have hidx : (meshIdx L.valid.hM 0).castSucc = 0 := by ext; simp [meshIdx, rawIdx_zero]
  rw [hidx, L.valid.pts_zero]

private lemma stepEval_one {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (L : LevelBundle X K₀ x₀ x₁) : stepEval L 1 = x₁ := by
  simp [stepEval]

private lemma stepEval_mem_K {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (L : LevelBundle X K₀ x₀ x₁) (t : unitInterval) :
    stepEval L t ∈ L.tuple.K (meshIdx L.valid.hM t) := by
  by_cases ht : t = 1
  · subst ht
    simp only [stepEval, ↓reduceIte]
    have hsucc : (meshIdx L.valid.hM 1).succ = Fin.last L.M := by
      ext; simp [meshIdx, rawIdx_one L.valid.hM]; have := L.valid.hM; omega
    have hmem := L.valid.snd_mem (meshIdx L.valid.hM 1)
    rwa [hsucc, L.valid.pts_last] at hmem
  · simp only [stepEval, ht, ↓reduceIte]
    exact L.valid.fst_mem (meshIdx L.valid.hM t)

private lemma stepEval_mem_U {X : Type*} [MetricSpace X] {K₀ : Set X} {x₀ x₁ : X}
    (L : LevelBundle X K₀ x₀ x₁) (t : unitInterval) :
    stepEval L t ∈ L.tuple.U (meshIdx L.valid.hM t) :=
  L.valid.K_sub_U _ (stepEval_mem_K L t)

private lemma dist_stepEval_lt_of_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {K₀ : Set X} {x₀ x₁ : X} (Ln : LevelBundle X K₀ x₀ x₁) {η : ℝ} (hη : 0 < η)
    (hdiam : ∀ k : Fin Ln.M, Metric.diam (closure (Ln.tuple.U k)) < η)
    {s t : unitInterval} (hle : rawIdx Ln.M s ≤ rawIdx Ln.M t)
    (hclose : rawIdx Ln.M t ≤ rawIdx Ln.M s + 1) :
    dist (stepEval Ln s) (stepEval Ln t) < 2 * η := by
  let is : Fin Ln.M := meshIdx Ln.valid.hM s
  let it : Fin Ln.M := meshIdx Ln.valid.hM t
  have hs_mem : stepEval Ln s ∈ closure (Ln.tuple.U is) := subset_closure (stepEval_mem_U Ln s)
  have ht_mem : stepEval Ln t ∈ closure (Ln.tuple.U it) := subset_closure (stepEval_mem_U Ln t)
  by_cases heq : (is : ℕ) = (it : ℕ)
  · rw [Fin.ext heq] at hs_mem
    calc
      dist (stepEval Ln s) (stepEval Ln t) ≤ Metric.diam (closure (Ln.tuple.U it)) :=
        Metric.dist_le_diam_of_mem (isBounded_of_compactSpace _) hs_mem ht_mem
      _ < η := hdiam it
      _ < 2 * η := by linarith
  · have hit_eq : (it : ℕ) = (is : ℕ) + 1 := by
      dsimp [is, it, meshIdx] at heq hle hclose ⊢; omega
    let mid : X := Ln.tuple.pts is.succ
    have hmid_s : mid ∈ closure (Ln.tuple.U is) :=
      subset_closure (Ln.valid.K_sub_U is (Ln.valid.snd_mem is))
    have hmid_t : mid ∈ closure (Ln.tuple.U it) := by
      have hcast : it.castSucc = is.succ := by ext; simp [hit_eq]
      dsimp [mid]; rw [← hcast]
      exact subset_closure (Ln.valid.K_sub_U it (Ln.valid.fst_mem it))
    calc
      dist (stepEval Ln s) (stepEval Ln t) ≤ dist (stepEval Ln s) mid + dist mid (stepEval Ln t) :=
        dist_triangle _ _ _
      _ ≤ Metric.diam (closure (Ln.tuple.U is)) + Metric.diam (closure (Ln.tuple.U it)) :=
        add_le_add (Metric.dist_le_diam_of_mem (isBounded_of_compactSpace _) hs_mem hmid_s)
          (Metric.dist_le_diam_of_mem (isBounded_of_compactSpace _) hmid_t ht_mem)
      _ < η + η := add_lt_add (hdiam is) (hdiam it)
      _ = 2 * η := by ring

private lemma dist_stepEval_lt_of_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    {K₀ : Set X} {x₀ x₁ : X} (Ln : LevelBundle X K₀ x₀ x₁) {η : ℝ} (hη : 0 < η)
    (hdiam : ∀ k : Fin Ln.M, Metric.diam (closure (Ln.tuple.U k)) < η)
    {s t : unitInterval} (hst : dist s t < 1 / (Ln.M : ℝ)) :
    dist (stepEval Ln s) (stepEval Ln t) < 2 * η := by
  obtain ⟨hst₁, hst₂⟩ := rawIdx_close_of_dist_lt Ln.valid.hM hst
  rcases le_total (rawIdx Ln.M s) (rawIdx Ln.M t) with hle | hge
  · exact dist_stepEval_lt_of_le Ln hη hdiam hle hst₂
  · rw [dist_comm]
    exact dist_stepEval_lt_of_le Ln hη hdiam hge hst₁

/-! #### Master theorem and Hahn–Mazurkiewicz characterizations -/

/-- In a compact locally connected metric space `X`, for any open connected subset `U ⊆ X`, any
compact subset `K ⊆ U`, and any endpoints `x₀, x₁ ∈ U`, there exists a continuous curve
`f : unitInterval → X` whose range lies in `U`, covers `K`, and satisfies `f 0 = x₀` and
`f 1 = x₁`. -/
theorem exists_continuous_unitInterval_subset_of_isOpen_isConnected {X : Type*} [MetricSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] {U K : Set X} (hU_open : IsOpen U)
    (hU_conn : IsConnected U) (hK_comp : IsCompact K) (hKU : K ⊆ U) {x₀ x₁ : X}
    (hx₀ : x₀ ∈ U) (hx₁ : x₁ ∈ U) :
    ∃ f : unitInterval → X,
      Continuous f ∧ range f ⊆ U ∧ K ⊆ range f ∧ f 0 = x₀ ∧ f 1 = x₁ := by
  let η : ℕ → ℝ := fun n ↦ (1 : ℝ) / 2 / 2 ^ n
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by dsimp [η]; positivity
  let L₀ : LevelBundle X K x₀ x₁ := levelBundleZero hU_open hU_conn hK_comp hKU hx₀ hx₁
  let stepRec : ∀ n : ℕ, Σ L : LevelBundle X K x₀ x₁, RefinedBundle L (η n) :=
    Nat.rec ⟨L₀, refineLevelBundle L₀ (hη_pos 0)⟩
      fun n prev ↦ ⟨prev.2.next, refineLevelBundle prev.2.next (hη_pos (n + 1))⟩
  let L : ℕ → LevelBundle X K x₀ x₁ := fun n ↦ (stepRec n).1
  let ref : ∀ n, RefinedBundle (L n) (η n) := fun n ↦ (stepRec n).2
  have hU_nest : ∀ n (t : unitInterval),
      (L (n + 1)).tuple.U (meshIdx (L (n + 1)).valid.hM t) ⊆
        (L n).tuple.U (meshIdx (L n).valid.hM t) := by
    intro n t
    have hsub := subset_closure.trans ((ref n).closure_sub_prev (meshIdx (L (n + 1)).valid.hM t))
    convert hsub using 2
    ext; dsimp [meshIdx]
    have hM_eq : (L (n + 1)).M = (L n).M * (ref n).R := (ref n).M_eq
    rw [hM_eq, rawIdx_mul_div (L n).valid.hM (ref n).hR t]
  have hdiam_L_succ : ∀ n (k : Fin (L (n + 1)).M),
      Metric.diam (closure ((L (n + 1)).tuple.U k)) < η n :=
    fun n k ↦ (ref n).diam_lt k
  let g : ℕ → unitInterval → X := fun n t ↦ stepEval (L (n + 1)) t
  have hg_step : ∀ n (t : unitInterval), dist (g n t) (g (n + 1) t) ≤ (1 : ℝ) / 2 / 2 ^ n := by
    intro n t
    have h₁ : g n t ∈ closure ((L (n + 1)).tuple.U (meshIdx (L (n + 1)).valid.hM t)) :=
      subset_closure (stepEval_mem_U (L (n + 1)) t)
    have h₂ : g (n + 1) t ∈ closure ((L (n + 1)).tuple.U (meshIdx (L (n + 1)).valid.hM t)) :=
      subset_closure (hU_nest (n + 1) t (stepEval_mem_U (L (n + 2)) t))
    exact (Metric.dist_le_diam_of_mem (isBounded_of_compactSpace _) h₁ h₂).trans
      (hdiam_L_succ n _).le
  have hex_lim : ∀ t : unitInterval, ∃ y : X, Tendsto (fun n ↦ g n t) atTop (𝓝 y) :=
    fun t ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (fun n ↦ hg_step n t))
  choose f hf_tendsto using hex_lim
  have hdist_g_f : ∀ n (t : unitInterval), dist (g n t) (f t) ≤ 1 / 2 ^ n :=
    fun n t ↦ dist_le_of_le_geometric_two_of_tendsto (fun m ↦ hg_step m t) (hf_tendsto t) n
  have hg_osc : ∀ n {s t : unitInterval},
      dist s t < 1 / ((L (n + 1)).M : ℝ) → dist (g n s) (g n t) < 2 * η n :=
    fun n {_ _} hst ↦ dist_stepEval_lt_of_dist_lt (L (n + 1)) (hη_pos n) (hdiam_L_succ n) hst
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro t ε hε
    have htend : Tendsto (fun n : ℕ ↦ (3 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    have hM_pos : (0 : ℝ) < (L (n + 1)).M := Nat.cast_pos.mpr (L (n + 1)).valid.hM
    refine ⟨1 / ((L (n + 1)).M : ℝ), div_pos one_pos hM_pos, fun s hst ↦ ?_⟩
    have hosc : dist (g n s) (g n t) < 1 / 2 ^ n := by
      have h2η : 2 * η n = 1 / 2 ^ n := by dsimp [η]; ring
      rw [← h2η]; exact hg_osc n hst
    calc
      dist (f s) (f t) ≤ dist (f s) (g n s) + dist (g n s) (g n t) + dist (g n t) (f t) :=
        dist_triangle4 (f s) (g n s) (g n t) (f t)
      _ = dist (g n s) (f s) + dist (g n s) (g n t) + dist (g n t) (f t) := by
        rw [dist_comm (f s) (g n s)]
      _ < 1 / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n := by linarith [hdist_g_f n s, hdist_g_f n t, hosc]
      _ = (3 : ℝ) / 2 ^ n := by ring
      _ < ε := hn
  have hrange_U : range f ⊆ U := by
    rintro _ ⟨t, rfl⟩
    have hsub_n : ∀ m : ℕ, (L (m + 1)).tuple.U (meshIdx (L (m + 1)).valid.hM t) ⊆
        (L 1).tuple.U (meshIdx (L 1).valid.hM t) := fun m ↦ by
      induction m with
      | zero => exact Subset.rfl
      | succ m ih => exact (hU_nest (m + 1) t).trans ih
    have hmem_cl : f t ∈ closure ((L 1).tuple.U (meshIdx (L 1).valid.hM t)) :=
      isClosed_closure.mem_of_tendsto (hf_tendsto t)
        (Filter.Eventually.of_forall fun m ↦
          subset_closure (hsub_n m (stepEval_mem_U (L (m + 1)) t)))
    exact (ref 0).closure_sub_prev (meshIdx (L 1).valid.hM t) hmem_cl
  have hK_range : K ⊆ range f := by
    have hclosed : IsClosed (range f) := (isCompact_range hf_cont).isClosed
    intro x hxK
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨k, hxk⟩ := mem_iUnion.mp ((L (n + 1)).valid.cover hxK)
    let M₁ : ℕ := (L (n + 1)).M
    have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (L (n + 1)).valid.hM
    have hk_lt : ((k : ℕ) : ℝ) < (M₁ : ℝ) := Nat.cast_lt.mpr k.isLt
    let s : unitInterval := ⟨(k : ℝ) / (M₁ : ℝ),
      div_nonneg (Nat.cast_nonneg k) hM₁_pos.le, (div_le_one hM₁_pos).mpr hk_lt.le⟩
    have hs_idx : meshIdx (L (n + 1)).valid.hM s = k := by
      ext; dsimp [meshIdx]
      rw [rawIdx_of_lt_one (L (n + 1)).valid.hM ((div_lt_one hM₁_pos).mpr hk_lt)]
      have hmul : (s : ℝ) * (M₁ : ℝ) = (k : ℝ) := div_mul_cancel₀ (k : ℝ) hM₁_pos.ne'
      change ⌊(s : ℝ) * (M₁ : ℝ)⌋₊ = (k : ℕ)
      rw [hmul, Nat.floor_natCast]
    have hg_mem : g n s ∈ closure ((L (n + 1)).tuple.U k) := by
      have := stepEval_mem_U (L (n + 1)) s; rw [hs_idx] at this; exact subset_closure this
    have hx_mem : x ∈ closure ((L (n + 1)).tuple.U k) :=
      subset_closure ((L (n + 1)).valid.K_sub_U k hxk)
    have hgx : dist (g n s) x < η n :=
      (Metric.dist_le_diam_of_mem (isBounded_of_compactSpace _) hg_mem hx_mem).trans_lt
        (hdiam_L_succ n k)
    refine ⟨f s, mem_range_self s, ?_⟩
    calc
      dist x (f s) ≤ dist x (g n s) + dist (g n s) (f s) := dist_triangle _ _ _
      _ = dist (g n s) x + dist (g n s) (f s) := by rw [dist_comm x (g n s)]
      _ < η n + 1 / 2 ^ n := add_lt_add_of_lt_of_le hgx (hdist_g_f n s)
      _ = ((3 : ℝ) / 2) / 2 ^ n := by dsimp [η]; ring
      _ ≤ (2 : ℝ) / 2 ^ n := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ < ε := hn
  have hf0 : f 0 = x₀ := by
    have hconst : (fun n ↦ g n 0) = fun _ ↦ x₀ := funext fun n ↦ stepEval_zero (L (n + 1))
    exact tendsto_nhds_unique (hf_tendsto 0) (hconst ▸ tendsto_const_nhds)
  have hf1 : f 1 = x₁ := by
    have hconst : (fun n ↦ g n 1) = fun _ ↦ x₁ := funext fun n ↦ stepEval_one (L (n + 1))
    exact tendsto_nhds_unique (hf_tendsto 1) (hconst ▸ tendsto_const_nhds)
  exact ⟨f, hf_cont, hrange_U, hK_range, hf0, hf1⟩

/-- **Hahn–Mazurkiewicz Theorem (with prescribed endpoints)**: every compact, connected, locally
connected metric space `X` admits a continuous surjection `f : unitInterval → X` sending `0` to
`x₀` and `1` to `x₁` for any prescribed points `x₀, x₁ : X`. -/
theorem exists_continuous_surjective_unitInterval_with_endpoints {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] (x₀ x₁ : X) :
    ∃ f : unitInterval → X,
      Continuous f ∧ Function.Surjective f ∧ f 0 = x₀ ∧ f 1 = x₁ := by
  obtain ⟨f, hf_cont, -, hcov, hf0, hf1⟩ :=
    exists_continuous_unitInterval_subset_of_isOpen_isConnected isOpen_univ isConnected_univ
      isCompact_univ Subset.rfl (mem_univ x₀) (mem_univ x₁)
  exact ⟨f, hf_cont, fun x ↦ hcov (mem_univ x), hf0, hf1⟩

/-- **Hahn–Mazurkiewicz Theorem**: every compact, connected, locally connected metric space `X`
is a continuous image of `unitInterval`. -/
theorem exists_continuous_surjective_unitInterval (X : Type*) [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyConnectedSpace X] :
    ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨f, hf_cont, hf_surj, -, -⟩ :=
    exists_continuous_surjective_unitInterval_with_endpoints x₀ x₀
  exact ⟨f, hf_cont, hf_surj⟩

/-- **Hahn–Mazurkiewicz Characterization**: a metric space `X` is nonempty, compact, connected,
and locally connected if and only if it admits a continuous surjection from `unitInterval`. -/
theorem hahn_mazurkiewicz_iff {X : Type*} [MetricSpace X] :
    (Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X) ↔
      ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f := by
  refine ⟨fun ⟨_, hcomp, hconn, hloc⟩ ↦ exists_continuous_surjective_unitInterval X, ?_⟩
  rintro ⟨f, hf_cont, hf_surj⟩
  exact ⟨⟨f 0⟩, hf_surj.compactSpace hf_cont, hf_surj.connectedSpace hf_cont,
    locallyConnectedSpace_of_continuous_surjective_unitInterval hf_cont hf_surj⟩

/-- Continuum formulation of the Hahn–Mazurkiewicz characterization: for a metric space `X`,
`Set.univ` is a continuum and `X` is locally connected if and only if `X` is a continuous image of
`unitInterval`. -/
theorem isContinuum_univ_and_locallyConnectedSpace_iff_surjective_unitInterval {X : Type*}
    [MetricSpace X] :
    (IsContinuum (univ : Set X) ∧ LocallyConnectedSpace X) ↔
      ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f := by
  rw [← hahn_mazurkiewicz_iff, isContinuum_iff]
  refine ⟨fun ⟨⟨hne, hcomp, hconn⟩, hloc⟩ ↦
    ⟨nonempty_iff_univ_nonempty.mpr hne, isCompact_univ_iff.mp hcomp,
      connectedSpace_iff_univ.mpr hconn, hloc⟩,
    fun ⟨_, hcomp, hconn, hloc⟩ ↦ ⟨isContinuum_univ, hloc⟩⟩

end HahnMazurkiewicz

/-! ### Path-connectedness, local path-connectedness, and connected components -/

section PathConnectednessAndComponents

/-- In a compact locally connected metric space `X`, every open connected subset `U ⊆ X` is
path-connected. -/
theorem isPathConnected_of_isOpen_isConnected {X : Type*} [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU_open : IsOpen U) (hU_conn : IsConnected U) :
    IsPathConnected U := by
  rcases hU_conn.nonempty with ⟨x₀, hx₀⟩
  refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
  obtain ⟨f, hf_cont, hrange_U, -, hf0, hf1⟩ :=
    exists_continuous_unitInterval_subset_of_isOpen_isConnected hU_open hU_conn
      isCompact_empty (empty_subset U) hx₀ hy
  exact ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t ↦ hrange_U (mem_range_self t)⟩

/-- Every compact locally connected metric space is locally path-connected. -/
theorem locPathConnectedSpace_of_compact_locallyConnected (X : Type*) [MetricSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] : LocallyPathConnectedSpace X :=
  LocallyPathConnectedSpace.of_bases LocallyConnectedSpace.open_connected_basis
    fun _ _ ⟨hopen, _, hconn⟩ ↦ isPathConnected_of_isOpen_isConnected hopen hconn

/-- Every compact, connected, locally connected metric space is path-connected. -/
theorem pathConnectedSpace_of_compact_locallyConnected (X : Type*) [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] : PathConnectedSpace X := by
  have := locPathConnectedSpace_of_compact_locallyConnected X
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- In any compact topological space `X`, every connected component `connectedComponent x` is
compact. -/
theorem isCompact_connectedComponent {X : Type*} [TopologicalSpace X] [CompactSpace X] (x : X) :
    IsCompact (connectedComponent x) :=
  isClosed_connectedComponent.isCompact

/-- In any compact topological space `X`, every connected component `connectedComponent x` is a
continuum. -/
theorem isContinuum_connectedComponent {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (x : X) : IsContinuum (connectedComponent x) :=
  ⟨⟨x, mem_connectedComponent⟩, isCompact_connectedComponent x, isConnected_connectedComponent⟩

/-- In any locally connected topological space `X`, every connected component
`connectedComponent x` is locally connected in the subspace topology. -/
theorem locallyConnectedSpace_connectedComponent {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (x : X) : LocallyConnectedSpace (connectedComponent x) :=
  isOpen_connectedComponent.locallyConnectedSpace

/-- In a compact locally connected metric space `X`, every connected component
`connectedComponent x` is path-connected as a subset of `X`. -/
theorem isPathConnected_connectedComponent_of_compact_locallyConnected {X : Type*}
    [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] (x : X) :
    IsPathConnected (connectedComponent x) := by
  have := locPathConnectedSpace_of_compact_locallyConnected X
  exact isOpen_connectedComponent.isConnected_iff_isPathConnected.mp isConnected_connectedComponent

/-- In a compact locally connected metric space `X`, every connected component
`connectedComponent x` is a path-connected subspace. -/
theorem pathConnectedSpace_connectedComponent_of_compact_locallyConnected {X : Type*}
    [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] (x : X) :
    PathConnectedSpace (connectedComponent x) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_connectedComponent_of_compact_locallyConnected x)

/-- In a compact locally connected metric space `X`, every connected component
`connectedComponent x` is the exact range of a continuous map from `unitInterval`. -/
theorem exists_continuous_surjective_unitInterval_connectedComponent {X : Type*} [MetricSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] (x : X) :
    ∃ f : unitInterval → X, Continuous f ∧ range f = connectedComponent x := by
  let C : Set X := connectedComponent x
  have : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_connectedComponent x)
  have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
  have : LocallyConnectedSpace C := locallyConnectedSpace_connectedComponent x
  obtain ⟨g, hg_cont, hg_surj⟩ := exists_continuous_surjective_unitInterval C
  refine ⟨Subtype.val ∘ g, continuous_subtypeVal.comp hg_cont, ?_⟩
  rw [range_comp, hg_surj.range_eq, image_univ, Subtype.range_coe_subtype, ofPred_mem_eq]

end PathConnectednessAndComponents

/-! ### Peano space-filling curve witness and hypothesis-sharpness counterexamples -/

section Witnesses

/-- **Peano Space-Filling Curve Witness**: the unit square `unitInterval × unitInterval` admits a
continuous surjection from `unitInterval` mapping `0` to `(0, 0)` and `1` to `(1, 1)`. -/
theorem exists_continuous_surjective_unitInterval_prod :
    ∃ f : unitInterval → unitInterval × unitInterval,
      Continuous f ∧ Function.Surjective f ∧ f 0 = (0, 0) ∧ f 1 = (1, 1) := by
  have := locallyConnectedSpace_unitInterval
  exact exists_continuous_surjective_unitInterval_with_endpoints (0, 0) (1, 1)

private noncomputable def combSkeleton : Set (ℝ × ℝ) :=
  (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) ∪ ⋃ n : ℕ, ({(1 : ℝ) / ((n : ℝ) + 1)} ×ˢ Icc (0 : ℝ) 1)

private noncomputable def harmonicCombSet : Set (ℝ × ℝ) :=
  closure combSkeleton

private lemma isCompact_harmonicCombSet : IsCompact harmonicCombSet := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  rintro ⟨x, y⟩ (⟨hx, hy⟩ | hx_union)
  · simp only [mem_singleton_iff] at hy
    subst hy
    exact ⟨hx, ⟨le_rfl, zero_le_one⟩⟩
  · obtain ⟨n, hx, hy⟩ := mem_iUnion.mp hx_union
    simp only [mem_singleton_iff] at hx
    subst hx
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨⟨by positivity, div_le_one_of_le₀ hn1 (by positivity)⟩, hy⟩

private lemma isConnected_harmonicCombSet : IsConnected harmonicCombSet := by
  refine IsConnected.closure ?_
  let B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  let T : ℕ → Set (ℝ × ℝ) := fun n ↦ {(1 : ℝ) / ((n : ℝ) + 1)} ×ˢ Icc (0 : ℝ) 1
  have hB : IsConnected B := (isConnected_Icc zero_le_one).prod isConnected_singleton
  have hBT : ∀ n : ℕ, IsPreconnected (B ∪ T n) := fun n ↦ by
    have hTn : IsConnected (T n) := isConnected_singleton.prod (isConnected_Icc zero_le_one)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hB.isPreconnected.union ((1 : ℝ) / ((n : ℝ) + 1), (0 : ℝ))
      ⟨⟨by positivity, div_le_one_of_le₀ hn1 (by positivity)⟩, rfl⟩
      ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩ hTn.isPreconnected
  have heq : combSkeleton = ⋃ n : ℕ, (B ∪ T n) := by
    ext p; constructor
    · rintro (hpB | hpT)
      · exact mem_iUnion.mpr ⟨0, Or.inl hpB⟩
      · obtain ⟨n, hpn⟩ := mem_iUnion.mp hpT
        exact mem_iUnion.mpr ⟨n, Or.inr hpn⟩
    · intro hp
      obtain ⟨n, hpB | hpn⟩ := mem_iUnion.mp hp
      · exact Or.inl hpB
      · exact Or.inr (mem_iUnion.mpr ⟨n, hpn⟩)
  rw [heq]
  have h00 : ∀ n : ℕ, ((0 : ℝ), (0 : ℝ)) ∈ B ∪ T n :=
    fun _ ↦ Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  exact ⟨⟨((0 : ℝ), (0 : ℝ)), mem_iUnion.mpr ⟨0, h00 0⟩⟩,
    isPreconnected_iUnion ⟨((0 : ℝ), (0 : ℝ)), mem_iInter.mpr h00⟩ hBT⟩

private lemma toothTop_mem_harmonicCombSet (n : ℕ) :
    ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ)) ∈ harmonicCombSet :=
  subset_closure (Or.inr (mem_iUnion.mpr ⟨n, rfl, zero_le_one, le_rfl⟩))

private lemma zero_one_mem_harmonicCombSet : ((0 : ℝ), (1 : ℝ)) ∈ harmonicCombSet := by
  have htend : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ))) atTop
      (𝓝 ((0 : ℝ), (1 : ℝ))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds tendsto_const_nhds
  exact isClosed_closure.mem_of_tendsto htend
    (Filter.Eventually.of_forall toothTop_mem_harmonicCombSet)

private lemma harmonicCombSet_disjoint_gap (n : ℕ) {x y : ℝ}
    (hxy : (x, y) ∈ harmonicCombSet) (hy : 0 < y)
    (hx₁ : (1 : ℝ) / ((n : ℝ) + 2) < x) (hx₂ : x < (1 : ℝ) / ((n : ℝ) + 1)) : False := by
  let G : Set (ℝ × ℝ) := Ioo ((1 : ℝ) / ((n : ℝ) + 2)) ((1 : ℝ) / ((n : ℝ) + 1)) ×ˢ Ioi (0 : ℝ)
  have hdisj_skel : Disjoint combSkeleton G := by
    rw [disjoint_left]
    rintro ⟨u, v⟩ (⟨-, hv0⟩ | htooth) ⟨⟨hu₁, hu₂⟩, hv⟩
    · simp only [mem_singleton_iff] at hv0
      exact lt_irrefl (0 : ℝ) (hv0 ▸ hv)
    · obtain ⟨k, hu_eq, -⟩ := mem_iUnion.mp htooth
      simp only [mem_singleton_iff] at hu_eq
      subst hu_eq
      rcases le_or_gt k n with hkn | hnk
      · have hle : ((k : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hkn 1
        exact not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hle) hu₂
      · have hle : ((n : ℝ) + 2) ≤ ((k : ℝ) + 1) := by exact_mod_cast (by omega : n + 2 ≤ k + 1)
        exact not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hle) hu₁
  exact disjoint_left.mp (hdisj_skel.closure_left (isOpen_Ioo.prod isOpen_Ioi))
    hxy ⟨⟨hx₁, hx₂⟩, hy⟩

private lemma not_locallyConnectedSpace_harmonicCombSet :
    ¬ LocallyConnectedSpace harmonicCombSet := by
  intro hloc
  let p₀ : harmonicCombSet := ⟨((0 : ℝ), (1 : ℝ)), zero_one_mem_harmonicCombSet⟩
  let U : Set harmonicCombSet := {p | (1 / 2 : ℝ) < p.val.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_snd.comp continuous_subtypeVal)
  have hp₀U : p₀ ∈ U := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨V, hVU, hV_open, hp₀V, hV_conn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hloc p₀ U (hU_open.mem_nhds hp₀U)
  let seq : ℕ → harmonicCombSet := fun n ↦
    ⟨((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ)), toothTop_mem_harmonicCombSet n⟩
  have hseq_tendsto : Tendsto seq atTop (𝓝 p₀) :=
    Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds tendsto_const_nhds)
  obtain ⟨n, hnV⟩ := (hseq_tendsto.eventually (hV_open.mem_nhds hp₀V)).exists
  let c : ℝ := ((1 : ℝ) / ((n : ℝ) + 2) + (1 : ℝ) / ((n : ℝ) + 1)) / 2
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt_frac : (1 : ℝ) / ((n : ℝ) + 2) < (1 : ℝ) / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hn1_pos (by linarith)
  have hc₁ : (1 : ℝ) / ((n : ℝ) + 2) < c := by dsimp [c]; linarith
  have hc₂ : c < (1 : ℝ) / ((n : ℝ) + 1) := by dsimp [c]; linarith
  have hc_pos : 0 < c := lt_trans (by positivity) hc₁
  let A : Set harmonicCombSet := {p | p.val.1 < c}
  let B : Set harmonicCombSet := {p | c < p.val.1}
  have hA_open : IsOpen A := isOpen_lt (continuous_fst.comp continuous_subtypeVal) continuous_const
  have hB_open : IsOpen B := isOpen_lt continuous_const (continuous_fst.comp continuous_subtypeVal)
  have hV_cov : V ⊆ A ∪ B := fun p hpV ↦ by
    rcases lt_trichotomy p.val.1 c with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      have hy_pos : 0 < p.val.2 := lt_trans (by norm_num) (hVU hpV)
      exact harmonicCombSet_disjoint_gap n p.property hy_pos (heq ▸ hc₁) (heq ▸ hc₂)
    · exact Or.inr hgt
  obtain ⟨z, -, hzA, hzB⟩ := hV_conn.isPreconnected A B hA_open hB_open hV_cov
    ⟨p₀, hp₀V, hc_pos⟩ ⟨seq n, hnV, hc₂⟩
  have hzA' : z.val.1 < c := hzA
  have hzB' : c < z.val.1 := hzB
  exact lt_asymm hzA' hzB'

/-- **Sharpness of `LocallyConnectedSpace`**: there exists a nontrivial compact connected metric
space (namely, the planar harmonic comb continuum) that fails `LocallyConnectedSpace` and admits
no continuous surjection from `unitInterval`. -/
theorem exists_compact_connected_not_locallyConnected_not_surjective_unitInterval :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      CompactSpace X ∧ ConnectedSpace X ∧ ¬ LocallyConnectedSpace X ∧
        ¬ ∃ f : unitInterval → X, Continuous f ∧ Function.Surjective f := by
  let X := harmonicCombSet
  have hcomp : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_harmonicCombSet
  have hconn : ConnectedSpace X := Subtype.connectedSpace isConnected_harmonicCombSet
  have hnt : Nontrivial X :=
    ⟨⟨((0 : ℝ), (1 : ℝ)), zero_one_mem_harmonicCombSet⟩,
      ⟨((1 : ℝ), (0 : ℝ)), subset_closure (Or.inl ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)⟩,
      fun h ↦ zero_ne_one (congr_arg (Prod.fst ∘ Subtype.val) h)⟩
  refine ⟨X, inferInstance, hnt, hcomp, hconn, not_locallyConnectedSpace_harmonicCombSet,
    fun hsurj ↦ not_locallyConnectedSpace_harmonicCombSet
      (hahn_mazurkiewicz_iff.mpr hsurj).2.2.2⟩

/-- **Sharpness of `ConnectedSpace`**: the compact locally connected two-point metric space `Bool`
admits no continuous surjection from `unitInterval`. -/
theorem not_exists_continuous_surjective_unitInterval_bool :
    ¬ ∃ f : unitInterval → Bool, Continuous f ∧ Function.Surjective f := by
  intro ⟨f, hf_cont, hf_surj⟩
  have hconn : ConnectedSpace Bool := hf_surj.connectedSpace hf_cont
  obtain ⟨b, -, hb_true, hb_false⟩ := isPreconnected_univ ({true} : Set Bool) ({false} : Set Bool)
    (isOpen_discrete _) (isOpen_discrete _) (fun x _ ↦ by cases x <;> simp)
    ⟨true, mem_univ _, rfl⟩ ⟨false, mem_univ _, rfl⟩
  cases hb_true
  cases hb_false

/-- **Sharpness of `CompactSpace`**: the connected locally connected metric line `ℝ` admits no
continuous surjection from `unitInterval`. -/
theorem not_exists_continuous_surjective_unitInterval_real :
    ¬ ∃ f : unitInterval → ℝ, Continuous f ∧ Function.Surjective f := by
  intro ⟨f, hf_cont, hf_surj⟩
  have hcomp : IsCompact (univ : Set ℝ) := hf_surj.range_eq ▸ isCompact_range hf_cont
  obtain ⟨r, hr⟩ := hcomp.isBounded.subset_ball (0 : ℝ)
  have hmem : |r| + 1 ∈ Metric.ball (0 : ℝ) r := hr (mem_univ _)
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  have habs : |(|r| + 1)| = |r| + 1 := abs_of_pos (by positivity)
  linarith [abs_nonneg r, le_abs_self r]

end Witnesses

end TopologicalSpace
