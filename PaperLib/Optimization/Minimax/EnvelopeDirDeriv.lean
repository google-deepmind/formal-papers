/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.DirectionalDerivative
public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff

/-!
# Directional Derivatives of Compact Convex Supremum Envelopes

Coordinate-free continuity and directional-derivative calculus for parametric supremum envelopes
`Optimization.supEnvelope P Φ x = sSup ((fun p ↦ Φ p x) '' P)` over a nonempty compact parameter
set `P` in an arbitrary topological space `α`:

1. **Joint continuity via the tube lemma**: when `(p, x) ↦ Φ p x` is continuous on `P ×ˢ s` for an
   arbitrary topological space `X` and `s : Set X`, `supEnvelope P Φ` is continuous on `s` (and
   globally continuous on `X` when `s = Set.univ`, without requiring convexity, metrizability, or
   finite dimensionality).
2. **Ioffe–Tikhomirov / Danskin directional derivative theorem**: on any real topological vector
   space `E` (`[ContinuousAdd E] [ContinuousSMul ℝ E]`), if each slice `x ↦ Φ p x` (`p ∈ P`) is
   convex on `Set.univ` and `(p, x) ↦ Φ p x` is continuous on `P ×ˢ Set.univ`, then the right
   directional derivative `TauCeti.rightDirDeriv (supEnvelope P Φ) x h` attains its maximum over
   the nonempty compact active parameter set `Optimization.activeSupSet P Φ x`, and dually
   `TauCeti.leftDirDeriv (supEnvelope P Φ) x h` attains its minimum over `activeSupSet P Φ x`.
   When every active parameter shares a common two-sided Gâteaux derivative `a` along `h` (in
   particular when `activeSupSet P Φ x = {p₀}` is a singleton), `supEnvelope P Φ` has two-sided
   Gâteaux line derivative `a` at `x` along `h`.
3. **Witnesses and compactness sharpness**: the absolute-value kink on `P = [-1, 1]` with
   `Φ p x = p * x` realizing `rightDirDeriv (supEnvelope P Φ) 0 h = |h|`, and a noncompact
   counterexample on `P = (0, 1)` with `Φ p x = p * x - (1 - p)` at `x = 0, h = 1` where
   `activeSupSet P Φ 0 = ∅` while `rightDirDeriv (supEnvelope P Φ) 0 1 = 1`.

## Main declarations

* `Optimization.continuousOn_supEnvelope`, `Optimization.continuous_supEnvelope_of_continuousOn`,
  and `Optimization.continuous_supEnvelope_univ`.
* `Optimization.rightDirDeriv_le_rightDirDeriv_supEnvelope` and
  `Optimization.bddAbove_rightDirDeriv_image_activeSupSet`.
* `Optimization.isGreatest_rightDirDeriv_activeSupSet`,
  `Optimization.rightDirDeriv_supEnvelope_eq_sSup`,
  `Optimization.isGreatest_rightDirDeriv_activeSupSet_univ`, and
  `Optimization.rightDirDeriv_supEnvelope_univ_eq_sSup`.
* `Optimization.isLeast_leftDirDeriv_activeSupSet`,
  `Optimization.leftDirDeriv_supEnvelope_eq_sInf`,
  `Optimization.isLeast_leftDirDeriv_activeSupSet_univ`, and
  `Optimization.leftDirDeriv_supEnvelope_univ_eq_sInf`.
* `Optimization.hasLineDerivAt_supEnvelope_of_activeSupSet` and
  `Optimization.hasLineDerivAt_supEnvelope_of_activeSupSet_eq_singleton`.
* `Optimization.supEnvelope_Icc_mul_dirDeriv_witness` and
  `Optimization.supEnvelope_Ioo_dirDeriv_sharpness_witness`.

## References

* Zhou Wei, Michel Théra, Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds
  for Semi-infinite Convex Constraint Systems in Banach Spaces*, arXiv:2302.02279 (2023) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

namespace Optimization

/-! ### Private filter and slice-continuity helpers -/

section PrivateHelpers

private lemma neBot_inf_comap_of_clusterPt {ι α : Type*} [TopologicalSpace α] {l : Filter ι}
    {f : ι → α} {a : α} (h : ClusterPt a (Filter.map f l)) :
    (l ⊓ Filter.comap f (𝓝 a)).NeBot := by
  have : (𝓝 a ⊓ Filter.map f l).NeBot := h
  refine Filter.inf_neBot_iff.2 fun {U} hU {V} hV ↦ ?_
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hdisj : U ⊆ f ⁻¹' Wᶜ := fun x hx hfx ↦ by
    have hmem : x ∈ U ∩ V := ⟨hx, hWV hfx⟩
    rwa [hemp] at hmem
  have hWc : Wᶜ ∈ Filter.map f l := Filter.mem_map.2 (Filter.mem_of_superset hU hdisj)
  exact Filter.empty_notMem (𝓝 a ⊓ Filter.map f l)
    (by simpa [Set.inter_compl_self] using Filter.inter_mem_inf hW hWc)

private lemma continuousOn_fst_slice {α X : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {P : Set α} {s : Set X} {Φ : α → X → ℝ}
    (hcont : ContinuousOn (fun q : α × X ↦ Φ q.1 q.2) (P ×ˢ s)) {x : X} (hx : x ∈ s) :
    ContinuousOn (fun p ↦ Φ p x) P :=
  hcont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hp ↦ ⟨hp, hx⟩

private lemma continuousOn_snd_slice {α X : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {P : Set α} {s : Set X} {Φ : α → X → ℝ}
    (hcont : ContinuousOn (fun q : α × X ↦ Φ q.1 q.2) (P ×ˢ s)) {p : α} (hp : p ∈ P) :
    ContinuousOn (fun x ↦ Φ p x) s :=
  hcont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx ↦ ⟨hp, hx⟩

end PrivateHelpers

/-! ### Continuity of compact parametric supremum envelopes -/

section Continuity

/-- **Continuity of a compact parametric supremum envelope on `s ⊆ X`.**
If `P ⊆ α` is nonempty and compact and `(p, x) ↦ Φ p x` is continuous on `P ×ˢ s`, then
`supEnvelope P Φ` is continuous on `s`. -/
theorem continuousOn_supEnvelope {α X : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P) {s : Set X} {Φ : α → X → ℝ}
    (hcont : ContinuousOn (fun q : α × X ↦ Φ q.1 q.2) (P ×ˢ s)) :
    ContinuousOn (supEnvelope P Φ) s := by
  intro x₀ hx₀
  obtain ⟨p₀, hp₀P, hp₀_eq⟩ :=
    exists_mem_supEnvelope_eq hP_ne hP_comp (continuousOn_fst_slice hcont hx₀)
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun m hm ↦ ?_⟩
  · have hlt : l < Φ p₀ x₀ := hp₀_eq ▸ hl
    have hev := (continuousOn_snd_slice hcont hp₀P x₀ hx₀).eventually (isOpen_Ioi.mem_nhds hlt)
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hxs
    exact hx.trans_le (le_supEnvelope hP_comp (continuousOn_fst_slice hcont hxs) hp₀P)
  · set c : ℝ := (supEnvelope P Φ x₀ + m) / 2
    have hc_gt : supEnvelope P Φ x₀ < c := by dsimp only [c]; linarith
    have hc_lt : c < m := by dsimp only [c]; linarith
    have hn : {q : α × X | Φ q.1 q.2 < c} ∈ 𝓝ˢ[P ×ˢ s] (P ×ˢ {x₀}) := by
      refine mem_nhdsSetWithin_iff_forall.2 ?_
      rintro ⟨p, x⟩ ⟨hp, hx_eq⟩
      dsimp only at hp hx_eq
      rw [Set.mem_singleton_iff.1 hx_eq]
      have hpc : Φ p x₀ < c :=
        (le_supEnvelope hP_comp (continuousOn_fst_slice hcont hx₀) hp).trans_lt hc_gt
      exact (hcont (p, x₀) ⟨hp, hx₀⟩).eventually (isOpen_Iio.mem_nhds hpc)
    obtain ⟨u, hu, hsub⟩ := generalized_tube_lemma_right hP_comp isCompact_singleton hn
    rw [nhdsSetWithin_singleton] at hu
    filter_upwards [hu, self_mem_nhdsWithin] with x hxu hxs
    have hle : supEnvelope P Φ x ≤ c :=
      (supEnvelope_le_iff hP_ne hP_comp (continuousOn_fst_slice hcont hxs)).2 fun p hp ↦ by
        have hpx : (p, x) ∈ {q : α × X | Φ q.1 q.2 < c} := hsub ⟨hp, hxu⟩
        exact hpx.le
    exact hle.trans_lt hc_lt

/-- **Global continuity of a compact parametric supremum envelope.**
If `P ⊆ α` is nonempty and compact and `(p, x) ↦ Φ p x` is continuous on `P ×ˢ Set.univ`, then
`supEnvelope P Φ` is continuous on `X`. -/
theorem continuous_supEnvelope_of_continuousOn {α X : Type*} [TopologicalSpace α]
    [TopologicalSpace X] {P : Set α} (hP_ne : P.Nonempty) (hP_comp : IsCompact P) {Φ : α → X → ℝ}
    (hcont : ContinuousOn (fun q : α × X ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) :
    Continuous (supEnvelope P Φ) :=
  continuousOn_univ.1 (continuousOn_supEnvelope hP_ne hP_comp hcont)

/-- **Global continuity of `supEnvelope Set.univ Φ` over a nonempty compact space `α`.** -/
theorem continuous_supEnvelope_univ {α X : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] [TopologicalSpace X] {Φ : α → X → ℝ}
    (hcont : Continuous (fun q : α × X ↦ Φ q.1 q.2)) :
    Continuous (supEnvelope Set.univ Φ) :=
  continuous_supEnvelope_of_continuousOn Set.univ_nonempty isCompact_univ hcont.continuousOn

end Continuity

/-! ### Algebraic active-parameter lower bound and upper boundedness -/

section AlgebraicBounds

variable {α E : Type*} [TopologicalSpace α] [AddCommGroup E] [Module ℝ E]

/-- **Active-parameter directional derivative lower bound.**
For any `p ∈ activeSupSet P Φ x` such that `Φ p` is globally convex on `E` (guaranteeing lower
boundedness of its forward difference quotients), `rightDirDeriv (Φ p) x h` bounds
`rightDirDeriv (supEnvelope P Φ) x h` from below whenever each slice `Φ · y` is continuous on the
compact set `P`. -/
theorem rightDirDeriv_le_rightDirDeriv_supEnvelope {P : Set α} (hP_comp : IsCompact P)
    {Φ : α → E → ℝ} {x : E} (h : E) {p : α} (hp : p ∈ activeSupSet P Φ x)
    (hconv : ConvexOn ℝ Set.univ (Φ p)) (hcont : ∀ y : E, ContinuousOn (fun q ↦ Φ q y) P) :
    TauCeti.rightDirDeriv (Φ p) x h ≤ TauCeti.rightDirDeriv (supEnvelope P Φ) x h := by
  obtain ⟨hpP, hp_eq⟩ := mem_activeSupSet_iff.1 hp
  rw [TauCeti.rightDirDeriv_def (supEnvelope P Φ) x h]
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  have hsec : TauCeti.rightDirDeriv (Φ p) x h ≤ (Φ p (x + t • h) - Φ p x) / t := by
    rw [TauCeti.rightDirDeriv_eq_rightDirDerivOn_univ]
    exact TauCeti.rightDirDerivOn_le_secant hconv ⟨1, zero_lt_one, Set.mem_univ _⟩ ht
      (Set.mem_univ _)
  have hle_env : Φ p (x + t • h) ≤ supEnvelope P Φ (x + t • h) :=
    le_supEnvelope hP_comp (hcont (x + t • h)) hpP
  exact hsec.trans (div_le_div_of_nonneg_right (by linarith) ht.le)

/-- **Upper boundedness of active directional derivatives.**
If `P ⊆ α` is compact, each `Φ p` (`p ∈ P`) is globally convex on `E`, and each slice `Φ · y` is
continuous on `P`, then `{rightDirDeriv (Φ p) x h | p ∈ activeSupSet P Φ x}` is bounded above in
`ℝ`. -/
theorem bddAbove_rightDirDeriv_image_activeSupSet {P : Set α} (hP_comp : IsCompact P)
    {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ∀ y : E, ContinuousOn (fun p ↦ Φ p y) P) (x h : E) :
    BddAbove ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet P Φ x) := by
  refine ⟨TauCeti.rightDirDeriv (supEnvelope P Φ) x h, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact rightDirDeriv_le_rightDirDeriv_supEnvelope hP_comp h hp
    (hconv p (mem_activeSupSet_iff.1 hp).1) hcont

end AlgebraicBounds

/-! ### Ioffe–Tikhomirov / Danskin directional derivative theorem -/

section TopologicalVectorSpace

variable {α E : Type*} [TopologicalSpace α] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Ioffe–Tikhomirov / Danskin directional derivative theorem (`IsGreatest` form).**
On any real topological vector space `E`, if `P ⊆ α` is nonempty and compact, `Φ p` is globally
convex on `E` for every `p ∈ P`, and `(p, y) ↦ Φ p y` is continuous on `P ×ˢ Set.univ`, then
`rightDirDeriv (supEnvelope P Φ) x h` is the greatest value of `rightDirDeriv (Φ p) x h` over
`p ∈ activeSupSet P Φ x`. -/
theorem isGreatest_rightDirDeriv_activeSupSet {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) (x h : E) :
    IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet P Φ x)
      (TauCeti.rightDirDeriv (supEnvelope P Φ) x h) := by
  classical
  set f := supEnvelope P Φ
  have hslice : ∀ y : E, ContinuousOn (fun p ↦ Φ p y) P :=
    fun y ↦ continuousOn_fst_slice hcont (Set.mem_univ y)
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_supEnvelope convex_univ hP_ne hP_comp hconv fun y _ ↦ hslice y
  have hf_cont : Continuous f := continuous_supEnvelope_of_continuousOn hP_ne hP_comp hcont
  have hub : ∀ d ∈ ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet P Φ x),
      d ≤ TauCeti.rightDirDeriv f x h := by
    rintro _ ⟨p, hp, rfl⟩
    exact rightDirDeriv_le_rightDirDeriv_supEnvelope hP_comp h hp
      (hconv p (mem_activeSupSet_iff.1 hp).1) hslice
  refine ⟨?_, hub⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have ht_atTop : Tendsto t Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ht_nhdsGT : Tendsto t Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t ht_atTop
      (Filter.Eventually.of_forall ht_pos)
  have hf_dir_lim : Tendsto (fun n : ℕ ↦ (f (x + t n • h) - f x) / t n) Filter.atTop
      (𝓝 (TauCeti.rightDirDeriv f x h)) := by
    have htr := TauCeti.tendsto_rightDirDerivOn hf_conv (Set.mem_univ x) (u := h)
      ⟨1, zero_lt_one, Set.mem_univ _, Set.mem_univ _⟩
    rw [TauCeti.rightDirDerivOn_univ] at htr
    exact htr.comp ht_nhdsGT
  choose p hpA using fun n : ℕ ↦ nonempty_activeSupSet hP_ne hP_comp (hslice (x + t n • h))
  have hpP (n : ℕ) : p n ∈ P := (mem_activeSupSet_iff.1 (hpA n)).1
  have hp_eq (n : ℕ) : Φ (p n) (x + t n • h) = f (x + t n • h) :=
    (mem_activeSupSet_iff.1 (hpA n)).2
  obtain ⟨pstar, hpstarP, hcl⟩ := hP_comp (f := Filter.map p Filter.atTop)
    (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hpP))
  let 𝓖 : Filter ℕ := Filter.atTop ⊓ Filter.comap p (𝓝 pstar)
  have hG_ne : 𝓖.NeBot := neBot_inf_comap_of_clusterPt hcl
  have ht_lim : Tendsto t 𝓖 (𝓝 0) := ht_atTop.mono_left inf_le_left
  have hx_lim : Tendsto (fun n : ℕ ↦ x + t n • h) 𝓖 (𝓝 x) := by
    simpa using tendsto_const_nhds.add (ht_lim.smul_const h)
  have hp_limP : Tendsto p 𝓖 (𝓝[P] pstar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p
      (Filter.tendsto_comap.mono_left inf_le_right) (Filter.Eventually.of_forall hpP)
  have hpair_lim : Tendsto (fun n : ℕ ↦ (p n, x + t n • h)) 𝓖 (𝓝[P ×ˢ Set.univ] (pstar, x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hp_limP.mono_right nhdsWithin_le_nhds).prodMk_nhds hx_lim)
      (Filter.Eventually.of_forall fun n ↦ ⟨hpP n, Set.mem_univ _⟩)
  have hΦ_diag_lim : Tendsto (fun n : ℕ ↦ Φ (p n) (x + t n • h)) 𝓖 (𝓝 (Φ pstar x)) :=
    (hcont (pstar, x) ⟨hpstarP, Set.mem_univ x⟩).tendsto.comp hpair_lim
  have hf_val_lim : Tendsto (fun n : ℕ ↦ f (x + t n • h)) 𝓖 (𝓝 (f x)) :=
    hf_cont.continuousAt.tendsto.comp hx_lim
  have hpstar_act : pstar ∈ activeSupSet P Φ x :=
    mem_activeSupSet_iff.2 ⟨hpstarP, tendsto_nhds_unique hΦ_diag_lim
      (hf_val_lim.congr fun n ↦ (hp_eq n).symm)⟩
  have hge : TauCeti.rightDirDeriv f x h ≤ TauCeti.rightDirDeriv (Φ pstar) x h := by
    rw [TauCeti.rightDirDeriv_def (Φ pstar) x h]
    refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
    rintro _ ⟨s, hs : 0 < s, rfl⟩
    have hΦ_xs : Tendsto (fun n : ℕ ↦ Φ (p n) (x + s • h)) 𝓖 (𝓝 (Φ pstar (x + s • h))) :=
      (hslice (x + s • h) pstar hpstarP).tendsto.comp hp_limP
    have hΦ_x : Tendsto (fun n : ℕ ↦ Φ (p n) x) 𝓖 (𝓝 (Φ pstar x)) :=
      (hslice x pstar hpstarP).tendsto.comp hp_limP
    have hrhs_lim : Tendsto (fun n : ℕ ↦ (Φ (p n) (x + s • h) - Φ (p n) x) / s) 𝓖
        (𝓝 ((Φ pstar (x + s • h) - Φ pstar x) / s)) :=
      (hΦ_xs.sub hΦ_x).div_const s
    refine le_of_tendsto_of_tendsto (hf_dir_lim.mono_left inf_le_left) hrhs_lim ?_
    filter_upwards [ht_lim.eventually (isOpen_Iio.mem_nhds hs)] with n (htn_lt : t n < s)
    have hmono := TauCeti.secant_mono_forward (hconv (p n) (hpP n)) (Set.mem_univ x) (v := h)
      (ht_pos n) htn_lt.le (Set.mem_univ _)
    have hle_x : Φ (p n) x ≤ f x := le_supEnvelope hP_comp (hslice x) (hpP n)
    have hstep : (f (x + t n • h) - f x) / t n ≤ (Φ (p n) (x + t n • h) - Φ (p n) x) / t n := by
      rw [← hp_eq n]
      exact div_le_div_of_nonneg_right (by linarith) (ht_pos n).le
    exact hstep.trans hmono
  exact ⟨pstar, hpstar_act, le_antisymm (hub _ ⟨pstar, hpstar_act, rfl⟩) hge⟩

/-- **Ioffe–Tikhomirov / Danskin directional derivative identity (`sSup` form).**
Under the hypotheses of `isGreatest_rightDirDeriv_activeSupSet`, `rightDirDeriv (supEnvelope P Φ)`
equals `sSup ((fun p ↦ rightDirDeriv (Φ p) x h) '' activeSupSet P Φ x)`. -/
theorem rightDirDeriv_supEnvelope_eq_sSup {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) (x h : E) :
    TauCeti.rightDirDeriv (supEnvelope P Φ) x h =
      sSup ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet P Φ x) :=
  (isGreatest_rightDirDeriv_activeSupSet hP_ne hP_comp hconv hcont x h).csSup_eq.symm

/-- Global-parameter (`P = Set.univ`) `IsGreatest` form of the Ioffe–Tikhomirov / Danskin
directional derivative theorem over a nonempty compact space `α`. -/
theorem isGreatest_rightDirDeriv_activeSupSet_univ [CompactSpace α] [Nonempty α] {Φ : α → E → ℝ}
    (hconv : ∀ p : α, ConvexOn ℝ Set.univ (Φ p))
    (hcont : Continuous (fun q : α × E ↦ Φ q.1 q.2)) (x h : E) :
    IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet Set.univ Φ x)
      (TauCeti.rightDirDeriv (supEnvelope Set.univ Φ) x h) :=
  isGreatest_rightDirDeriv_activeSupSet Set.univ_nonempty isCompact_univ
    (fun p _ ↦ hconv p) hcont.continuousOn x h

/-- Global-parameter (`P = Set.univ`) `sSup` form of the Ioffe–Tikhomirov / Danskin directional
derivative theorem over a nonempty compact space `α`. -/
theorem rightDirDeriv_supEnvelope_univ_eq_sSup [CompactSpace α] [Nonempty α] {Φ : α → E → ℝ}
    (hconv : ∀ p : α, ConvexOn ℝ Set.univ (Φ p))
    (hcont : Continuous (fun q : α × E ↦ Φ q.1 q.2)) (x h : E) :
    TauCeti.rightDirDeriv (supEnvelope Set.univ Φ) x h =
      sSup ((fun p ↦ TauCeti.rightDirDeriv (Φ p) x h) '' activeSupSet Set.univ Φ x) :=
  (isGreatest_rightDirDeriv_activeSupSet_univ hconv hcont x h).csSup_eq.symm

/-- **Dual left directional derivative minimum formula (`IsLeast` form).**
Under the hypotheses of `isGreatest_rightDirDeriv_activeSupSet`,
`leftDirDeriv (supEnvelope P Φ) x h` is the least value of `leftDirDeriv (Φ p) x h` over
`p ∈ activeSupSet P Φ x`. -/
theorem isLeast_leftDirDeriv_activeSupSet {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) (x h : E) :
    IsLeast ((fun p ↦ TauCeti.leftDirDeriv (Φ p) x h) '' activeSupSet P Φ x)
      (TauCeti.leftDirDeriv (supEnvelope P Φ) x h) := by
  obtain ⟨⟨pstar, hpstar_act, hpstar_eq⟩, hub⟩ :=
    isGreatest_rightDirDeriv_activeSupSet hP_ne hP_comp hconv hcont x (-h)
  rw [TauCeti.leftDirDeriv_eq_neg_rightDirDeriv_neg]
  refine ⟨⟨pstar, hpstar_act, ?_⟩, ?_⟩
  · dsimp only at hpstar_eq ⊢
    rw [TauCeti.leftDirDeriv_eq_neg_rightDirDeriv_neg, hpstar_eq]
  · rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [TauCeti.leftDirDeriv_eq_neg_rightDirDeriv_neg, neg_le_neg_iff]
    exact hub ⟨p, hp, rfl⟩

/-- **Dual left directional derivative minimum identity (`sInf` form).** -/
theorem leftDirDeriv_supEnvelope_eq_sInf {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) (x h : E) :
    TauCeti.leftDirDeriv (supEnvelope P Φ) x h =
      sInf ((fun p ↦ TauCeti.leftDirDeriv (Φ p) x h) '' activeSupSet P Φ x) :=
  (isLeast_leftDirDeriv_activeSupSet hP_ne hP_comp hconv hcont x h).csInf_eq.symm

/-- Global-parameter (`P = Set.univ`) `IsLeast` form for `leftDirDeriv (supEnvelope Set.univ Φ)`. -/
theorem isLeast_leftDirDeriv_activeSupSet_univ [CompactSpace α] [Nonempty α] {Φ : α → E → ℝ}
    (hconv : ∀ p : α, ConvexOn ℝ Set.univ (Φ p))
    (hcont : Continuous (fun q : α × E ↦ Φ q.1 q.2)) (x h : E) :
    IsLeast ((fun p ↦ TauCeti.leftDirDeriv (Φ p) x h) '' activeSupSet Set.univ Φ x)
      (TauCeti.leftDirDeriv (supEnvelope Set.univ Φ) x h) :=
  isLeast_leftDirDeriv_activeSupSet Set.univ_nonempty isCompact_univ
    (fun p _ ↦ hconv p) hcont.continuousOn x h

/-- Global-parameter (`P = Set.univ`) `sInf` form for `leftDirDeriv (supEnvelope Set.univ Φ)`. -/
theorem leftDirDeriv_supEnvelope_univ_eq_sInf [CompactSpace α] [Nonempty α] {Φ : α → E → ℝ}
    (hconv : ∀ p : α, ConvexOn ℝ Set.univ (Φ p))
    (hcont : Continuous (fun q : α × E ↦ Φ q.1 q.2)) (x h : E) :
    TauCeti.leftDirDeriv (supEnvelope Set.univ Φ) x h =
      sInf ((fun p ↦ TauCeti.leftDirDeriv (Φ p) x h) '' activeSupSet Set.univ Φ x) :=
  (isLeast_leftDirDeriv_activeSupSet_univ hconv hcont x h).csInf_eq.symm

end TopologicalVectorSpace

section GateauxDifferentiability

variable {α E : Type*} [TopologicalSpace α] [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Two-sided Gâteaux line differentiability of `supEnvelope P Φ`.**
If every `p ∈ activeSupSet P Φ x` has two-sided line derivative `a` at `x` along `h`, then
`supEnvelope P Φ` has two-sided line derivative `a` at `x` along `h`. -/
theorem hasLineDerivAt_supEnvelope_of_activeSupSet {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) {x h : E} {a : ℝ}
    (hderiv : ∀ p ∈ activeSupSet P Φ x, HasLineDerivAt ℝ (Φ p) a x h) :
    HasLineDerivAt ℝ (supEnvelope P Φ) a x h := by
  have hslice : ∀ y : E, ContinuousOn (fun p ↦ Φ p y) P :=
    fun y ↦ continuousOn_fst_slice hcont (Set.mem_univ y)
  have hf_conv : ConvexOn ℝ Set.univ (supEnvelope P Φ) :=
    convexOn_supEnvelope convex_univ hP_ne hP_comp hconv fun y _ ↦ hslice y
  obtain ⟨⟨pr, hpr_act, hpr_eq⟩, hub_r⟩ :=
    isGreatest_rightDirDeriv_activeSupSet hP_ne hP_comp hconv hcont x h
  obtain ⟨⟨pl, hpl_act, hpl_eq⟩, hlb_l⟩ :=
    isLeast_leftDirDeriv_activeSupSet hP_ne hP_comp hconv hcont x h
  have hpr_dir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
    (hconv pr (mem_activeSupSet_iff.1 hpr_act).1) (by simp : x ∈ interior (Set.univ : Set E))
    (hderiv pr hpr_act)
  have hpl_dir := TauCeti.leftDirDerivOn_and_rightDirDerivOn_eq_of_hasLineDerivAt
    (hconv pl (mem_activeSupSet_iff.1 hpl_act).1) (by simp : x ∈ interior (Set.univ : Set E))
    (hderiv pl hpl_act)
  simp only [TauCeti.leftDirDerivOn_univ, TauCeti.rightDirDerivOn_univ] at hpr_dir hpl_dir
  dsimp only at hpr_eq hpl_eq
  exact TauCeti.hasLineDerivAt_of_leftDirDerivOn_eq_rightDirDerivOn hf_conv
    (by simp : x ∈ interior (Set.univ : Set E))
    (by rw [TauCeti.leftDirDerivOn_univ, ← hpl_eq, hpl_dir.1])
    (by rw [TauCeti.rightDirDerivOn_univ, ← hpr_eq, hpr_dir.2])

/-- **Singleton-active-set Danskin line differentiability.**
When `activeSupSet P Φ x = {p₀}` and `HasLineDerivAt ℝ (Φ p₀) a x h`, `supEnvelope P Φ` satisfies
`HasLineDerivAt ℝ (supEnvelope P Φ) a x h`. -/
theorem hasLineDerivAt_supEnvelope_of_activeSupSet_eq_singleton {P : Set α} (hP_ne : P.Nonempty)
    (hP_comp : IsCompact P) {Φ : α → E → ℝ} (hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p))
    (hcont : ContinuousOn (fun q : α × E ↦ Φ q.1 q.2) (P ×ˢ Set.univ)) {x h : E} {p₀ : α}
    (hact : activeSupSet P Φ x = {p₀}) {a : ℝ} (hderiv : HasLineDerivAt ℝ (Φ p₀) a x h) :
    HasLineDerivAt ℝ (supEnvelope P Φ) a x h :=
  hasLineDerivAt_supEnvelope_of_activeSupSet hP_ne hP_comp hconv hcont fun p hp ↦ by
    rw [hact, Set.mem_singleton_iff] at hp
    exact hp ▸ hderiv

end GateauxDifferentiability

/-! ### Domain-authentic positive kink witness and noncompact sharpness counterexample -/

section Witnesses

/-- **Positive kink witness (`P = [-1, 1]`, `Φ p x = p * x`).**
The supremum envelope is `supEnvelope [-1, 1] (fun p x ↦ p * x) x = |x|`, the active set at `0`
is `[-1, 1]`, and for every `h : ℝ` the right directional derivative at `0` attains `|h|` over
`activeSupSet [-1, 1] Φ 0`. -/
theorem supEnvelope_Icc_mul_dirDeriv_witness :
    let P : Set ℝ := Set.Icc (-1) 1
    let Φ : ℝ → ℝ → ℝ := fun p x ↦ p * x
    (∀ x : ℝ, supEnvelope P Φ x = |x|) ∧
      activeSupSet P Φ 0 = P ∧
      ∀ h : ℝ, TauCeti.rightDirDeriv (supEnvelope P Φ) 0 h = |h| ∧
        IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 h) '' activeSupSet P Φ 0) |h| := by
  intro P Φ
  have hP_ne : P.Nonempty := ⟨0, by norm_num [P]⟩
  have hP_comp : IsCompact P := isCompact_Icc
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φ q.1 q.2) (P ×ˢ Set.univ) :=
    continuous_mul.continuousOn
  have hslice (x : ℝ) : ContinuousOn (fun p ↦ Φ p x) P :=
    continuousOn_fst_slice hcont (Set.mem_univ x)
  have hsup (x : ℝ) : supEnvelope P Φ x = |x| := by
    refine le_antisymm ((supEnvelope_le_iff hP_ne hP_comp (hslice x)).2 fun p hp ↦ ?_) ?_
    · have hp_abs : |p| ≤ 1 := abs_le.2 hp
      exact (le_abs_self (p * x)).trans (by rw [abs_mul]; nlinarith [abs_nonneg x])
    · by_cases hx : 0 ≤ x
      · simpa [Φ, abs_of_nonneg hx] using
          le_supEnvelope hP_comp (hslice x) (p := (1 : ℝ)) (by norm_num [P])
      · simpa [Φ, abs_of_neg (not_le.1 hx)] using
          le_supEnvelope hP_comp (hslice x) (p := (-1 : ℝ)) (by norm_num [P])
  have hact : activeSupSet P Φ 0 = P := by
    ext p
    simp [mem_activeSupSet_iff, hsup, Φ]
  have hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p) := fun p _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      dsimp only [Φ]; simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩
  have hdir_p (p h : ℝ) : TauCeti.rightDirDeriv (Φ p) 0 h = p * h := by
    have hset : ((fun t : ℝ ↦ (Φ p (0 + t • h) - Φ p 0) / t) '' Set.Ioi (0 : ℝ)) = {p * h} := by
      ext y
      simp only [Φ, zero_add, smul_eq_mul, mul_zero, sub_zero, Set.mem_image, Set.mem_Ioi,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun hy ↦ ⟨1, zero_lt_one, by rw [hy]; ring⟩⟩
      have hdiv : p * (t * h) / t = p * h := by field_simp [ht.ne']
      exact hy.symm.trans hdiv
    rw [TauCeti.rightDirDeriv_def, hset, csInf_singleton]
  refine ⟨hsup, hact, fun h ↦ ?_⟩
  have hg₁ := isGreatest_rightDirDeriv_activeSupSet hP_ne hP_comp hconv hcont 0 h
  have hg₂ : IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 h) '' activeSupSet P Φ 0) |h| := by
    rw [hact]
    refine ⟨?_, ?_⟩
    · by_cases hh : 0 ≤ h
      · exact ⟨1, by norm_num [P], by dsimp only; rw [hdir_p, one_mul, abs_of_nonneg hh]⟩
      · exact ⟨-1, by norm_num [P],
          by dsimp only; rw [hdir_p, neg_one_mul, abs_of_neg (not_le.1 hh)]⟩
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only
      rw [hdir_p]
      have hp_abs : |p| ≤ 1 := abs_le.2 hp
      exact (le_abs_self (p * h)).trans (by rw [abs_mul]; nlinarith [abs_nonneg h])
  exact ⟨hg₁.unique hg₂, hg₂⟩

/-- **Noncompact sharpness counterexample (`P = (0, 1)`, `Φ p x = p * x - (1 - p)`).**
Every hypothesis of `isGreatest_rightDirDeriv_activeSupSet` holds except `IsCompact P`: `P` is
nonempty and bounded, `Φ` is jointly continuous, and each `Φ p` is globally convex, yet
`supEnvelope P Φ t = t` for all `t ≥ 0` (so `supEnvelope P Φ 0 = 0` and
`rightDirDeriv (supEnvelope P Φ) 0 1 = 1`), while `activeSupSet P Φ 0 = ∅`, refuting both
`IsGreatest` attainment and the `sSup` formula over `activeSupSet P Φ 0`. -/
theorem supEnvelope_Ioo_dirDeriv_sharpness_witness :
    let P : Set ℝ := Set.Ioo 0 1
    let Φ : ℝ → ℝ → ℝ := fun p x ↦ p * x - (1 - p)
    P.Nonempty ∧ ¬ IsCompact P ∧
      (∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p)) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ Φ q.1 q.2) (P ×ˢ Set.univ) ∧
      (∀ t : ℝ, 0 ≤ t → supEnvelope P Φ t = t) ∧
      activeSupSet P Φ 0 = ∅ ∧
      TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1 = 1 ∧
      ¬ IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 1) '' activeSupSet P Φ 0)
        (TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1) ∧
      TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1 ≠
        sSup ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 1) '' activeSupSet P Φ 0) := by
  intro P Φ
  have hP_ne : P.Nonempty := ⟨1 / 2, by norm_num [P]⟩
  have hconv : ∀ p ∈ P, ConvexOn ℝ Set.univ (Φ p) := fun p _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      dsimp only [Φ]; simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination (1 - p) * hab)⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ Φ q.1 q.2) (P ×ˢ Set.univ) :=
    (continuous_mul.sub (continuous_const.sub continuous_fst)).continuousOn
  have hsup (t : ℝ) (ht : 0 ≤ t) : supEnvelope P Φ t = t := by
    have ht1 : 0 < t + 1 := by linarith
    rw [supEnvelope_def]
    have hbdd : BddAbove ((fun p ↦ Φ p t) '' P) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      dsimp only [Φ]
      nlinarith [hp.2]
    refine le_antisymm (csSup_le (hP_ne.image _) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only [Φ]
      nlinarith [hp.2]
    · refine le_of_forall_lt fun y hy ↦ ?_
      set p : ℝ := max (1 / 2) (((y + t) / 2 + 1) / (t + 1))
      have hpP : p ∈ P := by
        refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
        rw [div_lt_one ht1]
        linarith
      have hpy : y < Φ p t := by
        have hle : ((y + t) / 2 + 1) / (t + 1) ≤ p := le_max_right _ _
        have hmul : (y + t) / 2 + 1 ≤ p * (t + 1) := ( div_le_iff₀ ht1 ).1 hle
        dsimp only [Φ]
        linarith
      exact hpy.trans_le (le_csSup hbdd ⟨p, hpP, rfl⟩)
  have hact : activeSupSet P Φ 0 = ∅ := by
    ext p
    simp only [mem_activeSupSet_iff, hsup 0 le_rfl, Set.mem_empty_iff_false, iff_false, not_and, Φ]
    intro hp
    linarith [hp.2]
  have hnot_comp : ¬ IsCompact P := fun hcomp ↦ by
    have hne := nonempty_activeSupSet hP_ne hcomp
      (continuousOn_fst_slice hcont (Set.mem_univ (0 : ℝ)))
    rw [hact] at hne
    exact Set.not_nonempty_empty hne
  have hdir : TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1 = 1 := by
    have hset : ((fun t : ℝ ↦ (supEnvelope P Φ (0 + t • (1 : ℝ)) - supEnvelope P Φ 0) / t) ''
        Set.Ioi (0 : ℝ)) = {1} := by
      ext y
      simp only [zero_add, smul_eq_mul, mul_one, hsup 0 le_rfl, sub_zero, Set.mem_image,
        Set.mem_Ioi, Set.mem_singleton_iff]
      refine ⟨fun ⟨t, ht, hy⟩ ↦ ?_, fun hy ↦
        ⟨1, zero_lt_one, by rw [hy, hsup 1 zero_le_one, div_self one_ne_zero]⟩⟩
      rw [hsup t ht.le, div_self ht.ne'] at hy
      exact hy.symm
    rw [TauCeti.rightDirDeriv_def, hset, csInf_singleton]
  have hnot_gr : ¬ IsGreatest ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 1) '' activeSupSet P Φ 0)
      (TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1) := by
    rw [hact, Set.image_empty]
    exact fun h ↦ h.1
  have hne_sSup : TauCeti.rightDirDeriv (supEnvelope P Φ) 0 1 ≠
      sSup ((fun p ↦ TauCeti.rightDirDeriv (Φ p) 0 1) '' activeSupSet P Φ 0) := by
    rw [hdir, hact, Set.image_empty, Real.sSup_empty]
    exact one_ne_zero
  exact ⟨hP_ne, hnot_comp, hconv, hcont, hsup, hact, hdir, hnot_gr, hne_sSup⟩

end Witnesses

end Optimization
