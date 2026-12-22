/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.OmegaChaos.Basic
public import PaperLib.Dynamics.Topological.Sensitivity

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Discrete Omega-Limit Invariance, Positive Transitivity, Generic Points, and Finite Omega-Limits

This module develops foundational results, proved under standard Lean axioms, on discrete
$\omega$-limit sets (`Dynamics.discreteOmegaLimit`), positive-time topological transitivity, generic
transitive points, and finite $\omega$-limit sets in topological dynamical systems:

1. **Index shift and strong invariance of discrete $\omega$-limit sets**: equivalence of the
   tail-closure intersection with $N \ge 1$
   (`PaperLib.Dynamics.discreteOmegaLimit_eq_iInter_ge_one`),
   compactness (`PaperLib.Dynamics.isCompact_discreteOmegaLimit`), and strong invariance
   $f(\omega(x, f)) = \omega(x, f)$ on compact Hausdorff spaces
   (`PaperLib.Dynamics.image_discreteOmegaLimit_eq`,
   `PaperLib.Dynamics.iterate_image_discreteOmegaLimit_eq`, and
   `PaperLib.Dynamics.isClosed_and_image_eq_discreteOmegaLimit`).
2. **Positive topological transitivity without isolated points**: nonexistence of isolated points on
   nontrivial connected $T_1$ spaces
   (`PaperLib.Dynamics.no_isolatedPoints_of_connected_t1_nontrivial`),
   equivalence between `Dynamics.IsPosTopologicallyTransitive` and
   `Dynamics.IsTopologicallyTransitive` on Hausdorff spaces without isolated points
   (`PaperLib.Dynamics.isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_no_isolated`),
   and forward transport under topological conjugacy.
3. **Transitive points and residuality**: `PaperLib.Dynamics.transitivePoints`, the equality
   $\omega(x, f) = X$ for every transitive point of a positively topologically transitive map on a
   $T_1$ space
   (see `IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints`),
   $G_\delta$ and residuality of `PaperLib.Dynamics.transitivePoints` in second-countable spaces
   (`PaperLib.Dynamics.isGδ_transitivePoints`,
   `PaperLib.Dynamics.IsPosTopologicallyTransitive.transitivePoints_mem_residual`), and density of
   both `transitivePoints f` and $\{x \mid \omega(x, f) = X\}$ in second-countable Baire spaces
   (`PaperLib.Dynamics.IsPosTopologicallyTransitive.dense_transitivePoints`,
   `PaperLib.Dynamics.IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ`).
4. **Finite $\omega$-limit sets**: characterization of finite $\omega$-limit sets on compact
   Hausdorff spaces as single periodic orbits (`PaperLib.Dynamics.finite_discreteOmegaLimit_iff`),
   together with the exact cardinality formula $\mathrm{card}(O^+(z)) = \mathrm{minimalPeriod}_f(z)$
   for periodic points (`PaperLib.Dynamics.card_forwardOrbit_eq_minimalPeriod`,
   `PaperLib.Dynamics.minimalPeriod_pos_of_discreteOmegaLimit_eq_forwardOrbit`).
5. **Positive and negative witnesses**: the two-point swap on `Bool`, the cyclic shift on
   `ZMod 2`, the full tent map on the unit interval (nontrivial connected compact Hausdorff
   witness), constant and identity maps, and a strictly preperiodic seed with finite
   $\omega$-limit set.

## Main definitions

- `PaperLib.Dynamics.transitivePoints`: the set of points whose forward orbit is dense in $X$.

## Main results

- `PaperLib.Dynamics.discreteOmegaLimit_eq_iInter_ge_one`,
  `PaperLib.Dynamics.mem_discreteOmegaLimit_iff_frequently_one_le`,
  `PaperLib.Dynamics.isCompact_discreteOmegaLimit`,
  `PaperLib.Dynamics.image_discreteOmegaLimit_eq`,
  `PaperLib.Dynamics.iterate_image_discreteOmegaLimit_eq`,
  `PaperLib.Dynamics.isClosed_and_image_eq_discreteOmegaLimit`: positive-index tail intersection and
  strong invariance of `discreteOmegaLimit`.
- `PaperLib.Dynamics.no_isolatedPoints_of_connected_t1_nontrivial`,
  `PaperLib.Dynamics.isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_no_isolated`,
  `PaperLib.Dynamics.isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_connected`,
  `PaperLib.Homeomorph.IsTopologicalConjugacy.isPosTopologicallyTransitive`:
  equivalence between positive-time topological transitivity and topological transitivity in the
  absence of isolated points, and conjugacy transport.
- `PaperLib.Dynamics.isGδ_transitivePoints`,
  `IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints`,
  `PaperLib.Dynamics.IsTopologicallyTransitive.transitivePoints_mem_residual`,
  `PaperLib.Dynamics.IsPosTopologicallyTransitive.transitivePoints_mem_residual`,
  `PaperLib.Dynamics.IsPosTopologicallyTransitive.dense_transitivePoints`,
  `PaperLib.Dynamics.IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_mem_residual`,
  `PaperLib.Dynamics.IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ`:
  transitive points, residuality, and density of points with full $\omega$-limit set.
- `PaperLib.Dynamics.card_forwardOrbit_eq_minimalPeriod`,
  `PaperLib.Dynamics.minimalPeriod_pos_of_discreteOmegaLimit_eq_forwardOrbit`,
  `PaperLib.Dynamics.finite_discreteOmegaLimit_iff`:
  finite $\omega$-limit sets as single periodic orbits and period-cardinality equality.
- `PaperLib.Dynamics.isPosTopologicallyTransitive_not_bool`,
  `PaperLib.Dynamics.discreteOmegaLimit_not_bool`,
  `PaperLib.Dynamics.isPosTopologicallyTransitive_add_one_zmod_two`,
  `PaperLib.Dynamics.discreteOmegaLimit_add_one_zmod_two`,
  `PaperLib.Dynamics.not_isPosTopologicallyTransitive_const`,
  `PaperLib.Dynamics.not_isPosTopologicallyTransitive_id`,
  `PaperLib.Dynamics.exists_connected_compact_isPosTopologicallyTransitive`,
  `PaperLib.Dynamics.exists_nontrivial_isPosTopologicallyTransitive`,
  `PaperLib.Dynamics.exists_nontrivial_not_isPosTopologicallyTransitive`,
  `PaperLib.Dynamics.exists_not_isPeriodicPt_finite_discreteOmegaLimit`:
  concrete positive and negative witnesses.

## References

- L. S. Block and W. A. Coppel, *Dynamics in One Dimension*, Lecture Notes in Mathematics 1513,
  Springer-Verlag, Berlin, 1992.
- P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79,
  Springer-Verlag, New York, 1982.
* Jorge M. Martínez-Montejano, Héctor Méndez, Yajaida N. Velázquez-Inzunza, *The hyperspace ω(f)
  when f is a transitive dendrite mapping*, arXiv:2502.02778 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 1. Discrete ω-limit index shift and strong invariance -/

section DiscreteOmegaLimitInvariance

variable {X : Type*} [TopologicalSpace X]

/-- Restricting the tail-closure intersection in `Dynamics.discreteOmegaLimit_eq_iInter_closure`
to indices $N \ge 1$ yields the same $\omega$-limit set. -/
theorem discreteOmegaLimit_eq_iInter_ge_one (f : X → X) (x : X) :
    discreteOmegaLimit f x =
      ⋂ N : ℕ, ⋂ (_ : 1 ≤ N), closure ((fun n : ℕ ↦ f^[n] x) '' Set.Ici N) := by
  rw [discreteOmegaLimit_eq_iInter_closure]
  refine Subset.antisymm (Set.iInter_mono fun N ↦ Set.subset_iInter fun _ ↦ Subset.rfl) ?_
  refine Set.subset_iInter fun N ↦ ?_
  by_cases hN : 1 ≤ N
  · exact (Set.iInter_subset _ N).trans (Set.iInter_subset _ hN)
  · have hN0 : N = 0 := by omega
    subst hN0
    refine (Set.iInter_subset _ 1).trans ((Set.iInter_subset _ le_rfl).trans ?_)
    exact closure_mono (Set.image_mono fun n hn ↦ le_trans (Nat.zero_le 1) hn)

/-- A point $y$ belongs to `Dynamics.discreteOmegaLimit f x` if and only if every neighborhood
$U \in \mathcal{N}(y)$ is visited by $f^{[n]}(x)$ at arbitrarily large indices $n \ge N \ge 1$. -/
theorem mem_discreteOmegaLimit_iff_frequently_one_le {f : X → X} {x y : X} :
    y ∈ discreteOmegaLimit f x ↔ ∀ U ∈ 𝓝 y, ∀ N : ℕ, 1 ≤ N → ∃ n ≥ N, f^[n] x ∈ U := by
  rw [mem_discreteOmegaLimit_iff_frequently]
  refine ⟨fun h U hU N _ ↦ h U hU N, fun h U hU N ↦ ?_⟩
  obtain ⟨n, hn, hmem⟩ := h U hU (max N 1) (le_max_right N 1)
  exact ⟨n, (le_max_left N 1).trans hn, hmem⟩

/-- On a compact topological space, every discrete $\omega$-limit set `discreteOmegaLimit f x`
is compact. -/
theorem isCompact_discreteOmegaLimit [CompactSpace X] (f : X → X) (x : X) :
    IsCompact (discreteOmegaLimit f x) :=
  (isClosed_discreteOmegaLimit f x).isCompact

/-- **Strong invariance of $\omega$-limit sets**: for a continuous self-map $f : X \to X$ on a
compact Hausdorff space, $f(\omega_f(x)) = \omega_f(x)$. -/
theorem image_discreteOmegaLimit_eq [CompactSpace X] [T2Space X]
    {f : X → X} (hf : Continuous f) (x : X) :
    f '' discreteOmegaLimit f x = discreteOmegaLimit f x := by
  refine Subset.antisymm (Set.image_subset_iff.mpr (mapsTo_discreteOmegaLimit hf x)) ?_
  intro y hy
  let K : ℕ → Set X := fun N ↦ closure ((fun n : ℕ ↦ f^[n] x) '' Set.Ici N)
  have hK_eq : discreteOmegaLimit f x = ⋂ N : ℕ, K N := discreteOmegaLimit_eq_iInter_closure f x
  have hK_anti : Antitone K := fun M N hMN ↦
    closure_mono (Set.image_mono fun n hn ↦ le_trans hMN hn)
  have hK_closed : ∀ N : ℕ, IsClosed (K N) := fun _ ↦ isClosed_closure
  have hK_cpt : ∀ N : ℕ, IsCompact (K N) := fun N ↦ (hK_closed N).isCompact
  have hK_succ : ∀ N : ℕ, K (N + 1) ⊆ f '' K N := fun N ↦ by
    have himg_cpt : IsCompact (f '' K N) := (hK_cpt N).image hf
    have himg_closed : IsClosed (f '' K N) := himg_cpt.isClosed
    refine closure_minimal ?_ himg_closed
    rintro _ ⟨m, hm, rfl⟩
    have hm1 : N ≤ m - 1 := by
      have : N + 1 ≤ m := hm
      omega
    have hm_pos : 1 ≤ m := le_trans (Nat.le_add_left 1 N) hm
    refine ⟨f^[m - 1] x, subset_closure ⟨m - 1, hm1, rfl⟩, ?_⟩
    rw [← Function.iterate_succ_apply' f (m - 1) x, show (m - 1).succ = m by omega]
  let F : ℕ → Set X := fun N ↦ K N ∩ f ⁻¹' {y}
  have hF_anti : Antitone F := fun M N hMN ↦
    Set.inter_subset_inter_left _ (hK_anti hMN)
  have hF_closed : ∀ N : ℕ, IsClosed (F N) := fun N ↦
    (hK_closed N).inter (isClosed_singleton.preimage hf)
  have hF_cpt0 : IsCompact (F 0) := (hF_closed 0).isCompact
  have hF_ne : ∀ N : ℕ, (F N).Nonempty := fun N ↦ by
    have hyN : y ∈ K (N + 1) := by
      rw [hK_eq, Set.mem_iInter] at hy
      exact hy (N + 1)
    obtain ⟨z, hzK, hfz⟩ := hK_succ N hyN
    exact ⟨z, hzK, hfz⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun N ↦ hF_anti (Nat.le_succ N)) hF_ne hF_cpt0 hF_closed
  simp only [Set.mem_iInter, F, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, (hz 0).2⟩
  rw [hK_eq, Set.mem_iInter]
  exact fun N ↦ (hz N).1

/-- Every forward iterate $f^{[k]}$ maps `discreteOmegaLimit f x` surjectively onto itself on a
compact Hausdorff space. -/
theorem iterate_image_discreteOmegaLimit_eq [CompactSpace X] [T2Space X]
    {f : X → X} (hf : Continuous f) (x : X) (k : ℕ) :
    f^[k] '' discreteOmegaLimit f x = discreteOmegaLimit f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ', Set.image_comp, ih, image_discreteOmegaLimit_eq hf x]

/-- Combined nonemptiness, closedness, and strong invariance of `discreteOmegaLimit f x` on a
compact Hausdorff space. -/
theorem isClosed_and_image_eq_discreteOmegaLimit [CompactSpace X] [T2Space X]
    {f : X → X} (hf : Continuous f) (x : X) :
    (discreteOmegaLimit f x).Nonempty ∧ IsClosed (discreteOmegaLimit f x) ∧
      f '' discreteOmegaLimit f x = discreteOmegaLimit f x :=
  ⟨nonempty_discreteOmegaLimit_of_compact f x, isClosed_discreteOmegaLimit f x,
    image_discreteOmegaLimit_eq hf x⟩

end DiscreteOmegaLimitInvariance

/-! ### 2. Positive topological transitivity and equivalence without isolated points -/

section PosTopologicalTransitivity

variable {X : Type*} [TopologicalSpace X]

/-- No nontrivial connected $T_1$ topological space has an isolated point. -/
theorem no_isolatedPoints_of_connected_t1_nontrivial
    [T1Space X] [ConnectedSpace X] [Nontrivial X] :
    ∀ x : X, ¬ IsOpen ({x} : Set X) := by
  intro x hopen
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hopen⟩
  rcases isClopen_iff.mp hclopen with hbot | huniv
  · exact (Set.singleton_nonempty x).ne_empty hbot
  · obtain ⟨y, hy⟩ := exists_ne x
    have hy_mem : y ∈ ({x} : Set X) := by
      rw [huniv]
      exact Set.mem_univ y
    exact hy hy_mem

/-- On a Hausdorff space without isolated points, positive topological transitivity ($n > 0$) is
equivalent to topological transitivity ($n \ge 0$). -/
theorem isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_no_isolated
    [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {f : X → X} :
    IsPosTopologicallyTransitive f ↔ IsTopologicallyTransitive f := by
  refine ⟨IsPosTopologicallyTransitive.isTopologicallyTransitive, fun hf ↦ ?_⟩
  rw [isPosTopologicallyTransitive_iff]
  intro U V hU hUne hV hVne
  by_cases hdisj : Disjoint U V
  · obtain ⟨n, hn⟩ := isTopologicallyTransitive_iff.mp hf U V hU hUne hV hVne
    refine ⟨n, ?_, hn⟩
    by_contra! hn0
    have hzero : n = 0 := by omega
    subst hzero
    simp only [Function.iterate_zero, Set.image_id] at hn
    exact hdisj.notMem_of_mem_left hn.choose_spec.1 hn.choose_spec.2
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hxU, hxV⟩ := hdisj
    have hne_sing : (U ∩ V) ≠ {x} := fun heq ↦ hno x (heq ▸ hU.inter hV)
    have hdiff_ne : ((U ∩ V) \ {x}).Nonempty := by
      by_contra hbot
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hbot
      exact hne_sing (Subset.antisymm hbot (Set.singleton_subset_iff.mpr ⟨hxU, hxV⟩))
    obtain ⟨y, ⟨hyU, hyV⟩, hyx⟩ := hdiff_ne
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation (Ne.symm hyx)
    let U' : Set X := U ∩ V ∩ A
    let V' : Set X := U ∩ V ∩ B
    have hU'_open : IsOpen U' := (hU.inter hV).inter hA
    have hV'_open : IsOpen V' := (hU.inter hV).inter hB
    have hU'_ne : U'.Nonempty := ⟨x, ⟨hxU, hxV⟩, hxA⟩
    have hV'_ne : V'.Nonempty := ⟨y, ⟨hyU, hyV⟩, hyB⟩
    have hU'_sub : U' ⊆ U := Set.inter_subset_left.trans Set.inter_subset_left
    have hV'_sub : V' ⊆ V := Set.inter_subset_left.trans Set.inter_subset_right
    have hU'V'_disj : Disjoint U' V' :=
      hAB.mono Set.inter_subset_right Set.inter_subset_right
    obtain ⟨n, z, ⟨w, hwU', rfl⟩, hwV'⟩ :=
      isTopologicallyTransitive_iff.mp hf U' V' hU'_open hU'_ne hV'_open hV'_ne
    have hn_pos : 0 < n := by
      by_contra! hn0
      have hzero : n = 0 := by omega
      subst hzero
      rw [Function.iterate_zero_apply] at hwV'
      exact hU'V'_disj.notMem_of_mem_left hwU' hwV'
    exact ⟨n, hn_pos, f^[n] w, Set.mem_image_of_mem _ (hU'_sub hwU'), hV'_sub hwV'⟩

/-- On any nontrivial connected Hausdorff space, positive topological transitivity ($n > 0$)
is equivalent to topological transitivity ($n \ge 0$). -/
theorem isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_connected
    [T2Space X] [ConnectedSpace X] [Nontrivial X] {f : X → X} :
    IsPosTopologicallyTransitive f ↔ IsTopologicallyTransitive f :=
  isPosTopologicallyTransitive_iff_isTopologicallyTransitive_of_no_isolated
    no_isolatedPoints_of_connected_t1_nontrivial

end PosTopologicalTransitivity

end PaperLib.Dynamics

namespace PaperLib.Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Forward transport of `Dynamics.IsPosTopologicallyTransitive` under a topological conjugacy. -/
theorem IsTopologicalConjugacy.isPosTopologicallyTransitive {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : _root_.Homeomorph.IsTopologicalConjugacy h f g)
    (hf : _root_.Dynamics.IsPosTopologicallyTransitive f) :
    _root_.Dynamics.IsPosTopologicallyTransitive g :=
  hh.isTopologicalSemiconj.isPosTopologicallyTransitive hf

end PaperLib.Homeomorph

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### 3. Transitive points, residuality, and full ω-limit sets -/

section TransitivePointsAndResiduality

variable {X : Type*} [TopologicalSpace X]

/-- The set of transitive points of $f : X \to X$, i.e.\ points whose forward orbit is dense in
$X$. -/
@[expose] def transitivePoints (f : X → X) : Set X :=
  {x : X | IsTransitivePoint f x}

/-- Definitional unfolding of `PaperLib.Dynamics.transitivePoints`. -/
lemma transitivePoints_def (f : X → X) :
    transitivePoints f = {x : X | IsTransitivePoint f x} :=
  (rfl)

/-- Membership characterization of `PaperLib.Dynamics.transitivePoints`. -/
@[simp, grind =]
lemma mem_transitivePoints_iff {f : X → X} {x : X} :
    x ∈ transitivePoints f ↔ IsTransitivePoint f x :=
  Iff.rfl

/-- A point $x$ is a transitive point for $f$ if and only if its forward orbit `forwardOrbit f x`
is dense in $X$. -/
lemma isTransitivePoint_iff_dense_forwardOrbit {f : X → X} {x : X} :
    IsTransitivePoint f x ↔ Dense (forwardOrbit f x) :=
  Iff.rfl

/-- A point $x$ belongs to `PaperLib.Dynamics.transitivePoints f` if and only if
`forwardOrbitClosure f x = univ`. -/
lemma mem_transitivePoints_iff_forwardOrbitClosure_eq_univ {f : X → X} {x : X} :
    x ∈ transitivePoints f ↔ forwardOrbitClosure f x = Set.univ := by
  rw [mem_transitivePoints_iff, isTransitivePoint_iff_dense_forwardOrbit,
    dense_iff_closure_eq, forwardOrbitClosure_def]

/-- For a positively topologically transitive map $f : X \to X$ on a $T_1$ space, every
transitive point $x \in \mathrm{Trans}(f)$ satisfies $\omega_f(x) = X$. -/
theorem IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints
    [T1Space X] {f : X → X} (hf : IsPosTopologicallyTransitive f) {x : X}
    (hx : x ∈ transitivePoints f) :
    discreteOmegaLimit f x = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [mem_discreteOmegaLimit_iff_frequently]
  intro U hU N
  obtain ⟨W, hW_sub, hW_open, hyW⟩ := mem_nhds_iff.mp hU
  let F : Set X := Set.range fun j : Fin N ↦ f^[j.val] x
  have hF_fin : F.Finite := Set.finite_range _
  have hF_closed : IsClosed F := hF_fin.isClosed
  by_cases hnonempty : (W \ F).Nonempty
  · have hWF_open : IsOpen (W \ F) := hW_open.sdiff hF_closed
    have hdense : Dense (Set.range fun n : ℕ ↦ f^[n] x) := isTransitivePoint_iff.mp hx
    obtain ⟨_, ⟨hnW, hnF⟩, n, rfl⟩ := hdense.inter_open_nonempty (W \ F) hWF_open hnonempty
    refine ⟨n, ?_, hW_sub hnW⟩
    by_contra! hnN
    exact hnF ⟨⟨n, hnN⟩, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hnonempty
    have hyF : y ∈ F := hnonempty hyW
    obtain ⟨m, hmy⟩ := hyF
    change f^[m.val] x = y at hmy
    have hFy_closed : IsClosed (F \ {y}) := (hF_fin.sdiff (t := {y})).isClosed
    have hsing_eq : ({y} : Set X) = W \ (F \ {y}) := by
      ext z
      refine ⟨fun hz ↦ ?_, fun ⟨hzW, hzn⟩ ↦ ?_⟩
      · rw [Set.mem_singleton_iff.mp hz]
        exact ⟨hyW, fun h ↦ h.2 rfl⟩
      · have hzF : z ∈ F := hnonempty hzW
        by_contra hzy
        exact hzn ⟨hzF, hzy⟩
    have hsing_open : IsOpen ({y} : Set X) := hsing_eq ▸ hW_open.sdiff hFy_closed
    obtain ⟨p, hp, _, ⟨_, hwy, rfl⟩, hpy⟩ :=
      isPosTopologicallyTransitive_iff.mp hf {y} {y}
        hsing_open (Set.singleton_nonempty y) hsing_open (Set.singleton_nonempty y)
    rw [Set.mem_singleton_iff] at hwy hpy
    rw [hwy] at hpy
    have hper : Function.IsPeriodicPt f p y := hpy
    refine ⟨N * p + m.val, ?_, ?_⟩
    · have hNp : N ≤ N * p := Nat.le_mul_of_pos_right N hp
      omega
    · rw [Function.iterate_add_apply, hmy, (hper.const_mul N).eq]
      exact hW_sub hyW

/-- For any continuous map $f : X \to X$ on a second-countable space,
`PaperLib.Dynamics.transitivePoints f` is a $G_\delta$ set. -/
theorem isGδ_transitivePoints [SecondCountableTopology X] {f : X → X} (hf : Continuous f) :
    IsGδ (transitivePoints f) := by
  let B : Set (Set X) := countableBasis X
  have hB_count : B.Countable := countable_countableBasis X
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis X
  have heq : transitivePoints f = ⋂ U ∈ B, ⋃ n : ℕ, f^[n] ⁻¹' U := by
    ext x
    simp only [mem_transitivePoints_iff, isTransitivePoint_iff, dense_iff_inter_open,
      Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun h U hU ↦ ?_, fun h V hV ⟨v, hvV⟩ ↦ ?_⟩
    · obtain ⟨y, hyU, n, rfl⟩ :=
        h U (isOpen_of_mem_countableBasis hU) (nonempty_of_mem_countableBasis hU)
      exact ⟨n, hyU⟩
    · obtain ⟨U, hUB, _, hUV⟩ := hB_basis.exists_subset_of_mem_open hvV hV
      obtain ⟨n, hfnU⟩ := h U hUB
      exact ⟨f^[n] x, hUV hfnU, n, rfl⟩
  rw [heq]
  refine IsGδ.biInter_of_isOpen hB_count fun U hU ↦ ?_
  exact isOpen_iUnion fun n ↦ (isOpen_of_mem_countableBasis hU).preimage (hf.iterate n)

/-- On a second-countable space, for any continuous topologically transitive map $f : X \to X$,
`PaperLib.Dynamics.transitivePoints f` belongs to the residual filter `residual X`. -/
theorem IsTopologicallyTransitive.transitivePoints_mem_residual [SecondCountableTopology X]
    {f : X → X} (ht : IsTopologicallyTransitive f) (hf : Continuous f) :
    transitivePoints f ∈ residual X := by
  let B : Set (Set X) := countableBasis X
  have hB_count : B.Countable := countable_countableBasis X
  have hB_basis : IsTopologicalBasis B := isBasis_countableBasis X
  let G : Set X → Set X := fun U ↦ ⋃ n : ℕ, f^[n] ⁻¹' U
  have hsub : (⋂ U ∈ B, G U) ⊆ transitivePoints f := by
    intro x hx
    rw [mem_transitivePoints_iff, isTransitivePoint_iff, dense_iff_inter_open]
    intro V hV ⟨v, hvV⟩
    obtain ⟨U, hUB, _, hUV⟩ := hB_basis.exists_subset_of_mem_open hvV hV
    have hxG : x ∈ G U := (Set.mem_iInter₂.mp hx) U hUB
    obtain ⟨n, hfnU⟩ := Set.mem_iUnion.mp hxG
    exact ⟨f^[n] x, hUV hfnU, n, rfl⟩
  refine Filter.mem_of_superset ?_ hsub
  refine (countable_bInter_mem hB_count).mpr fun U hUB ↦ ?_
  have hG_open : IsOpen (G U) :=
    isOpen_iUnion fun n ↦ (isOpen_of_mem_countableBasis hUB).preimage (hf.iterate n)
  have hG_dense : Dense (G U) := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨n, _, ⟨z, hzV, rfl⟩, hfzU⟩ :=
      isTopologicallyTransitive_iff.mp ht V U hV hVne
        (isOpen_of_mem_countableBasis hUB) (nonempty_of_mem_countableBasis hUB)
    exact ⟨z, hzV, Set.mem_iUnion.mpr ⟨n, hfzU⟩⟩
  exact residual_of_dense_open hG_open hG_dense

/-- On a second-countable space, for any continuous positively topologically transitive map
$f : X \to X$, `PaperLib.Dynamics.transitivePoints f` belongs to `residual X`. -/
theorem IsPosTopologicallyTransitive.transitivePoints_mem_residual [SecondCountableTopology X]
    {f : X → X} (ht : IsPosTopologicallyTransitive f) (hf : Continuous f) :
    transitivePoints f ∈ residual X :=
  IsTopologicallyTransitive.transitivePoints_mem_residual ht.isTopologicallyTransitive hf

/-- On a second-countable Baire space, every continuous positively topologically transitive map
has a dense set of transitive points. -/
theorem IsPosTopologicallyTransitive.dense_transitivePoints
    [BaireSpace X] [SecondCountableTopology X] {f : X → X}
    (ht : IsPosTopologicallyTransitive f) (hf : Continuous f) :
    Dense (transitivePoints f) :=
  dense_of_mem_residual (IsPosTopologicallyTransitive.transitivePoints_mem_residual ht hf)

/-- On a $T_1$ second-countable space, for any continuous positively topologically transitive map
$f : X \to X$, the set of points $x \in X$ with $\omega_f(x) = X$ belongs to `residual X`. -/
theorem IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_mem_residual
    [T1Space X] [SecondCountableTopology X] {f : X → X}
    (ht : IsPosTopologicallyTransitive f) (hf : Continuous f) :
    {x : X | discreteOmegaLimit f x = Set.univ} ∈ residual X :=
  Filter.mem_of_superset
    (IsPosTopologicallyTransitive.transitivePoints_mem_residual ht hf) fun _ hx ↦
    IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints ht hx

/-- On a $T_1$ second-countable Baire space, for any continuous positively topologically transitive
map $f : X \to X$, the set $\{x \in X \mid \omega_f(x) = X\}$ is dense in $X$. -/
theorem IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ
    [BaireSpace X] [T1Space X] [SecondCountableTopology X] {f : X → X}
    (ht : IsPosTopologicallyTransitive f) (hf : Continuous f) :
    Dense {x : X | discreteOmegaLimit f x = Set.univ} :=
  dense_of_mem_residual
    (IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_mem_residual ht hf)

end TransitivePointsAndResiduality

/-! ### 4. Finite ω-limit sets and single periodic orbits -/

section FiniteOmegaLimit

private lemma coe_restrict_iterate {X : Type*} {f : X → X} {A : Set X} (hA : Set.MapsTo f A A)
    (n : ℕ) (x : A) : ((hA.restrict f A A)^[n] x : X) = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg f (ih x)

/-- The forward orbit of a periodic point $z$ coincides with the finite image of
`Fin (minimalPeriod f z)`. -/
theorem forwardOrbit_eq_image_fin {X : Type*} {f : X → X} {z : X}
    (hz : z ∈ Function.periodicPts f) :
    forwardOrbit f z =
      (fun i : Fin (Function.minimalPeriod f z) ↦ f^[i.val] z) '' Set.univ := by
  have hk : 0 < Function.minimalPeriod f z := Function.minimalPeriod_pos_of_mem_periodicPts hz
  ext y
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨i.val, hi⟩⟩
  change f^[j] z = y at hj
  refine ⟨⟨j % Function.minimalPeriod f z, Nat.mod_lt j hk⟩, Set.mem_univ _, ?_⟩
  dsimp only
  rw [Function.iterate_mod_minimalPeriod_eq, hj]

/-- The forward orbit of any periodic point of period $p \ge 1$ is finite. -/
theorem forwardOrbit_finite_of_isPeriodicPt {X : Type*} {f : X → X} {p : ℕ} {z : X}
    (hp : 1 ≤ p) (hz : Function.IsPeriodicPt f p z) :
    (forwardOrbit f z).Finite := by
  rw [forwardOrbit_eq_image_fin ⟨p, hp, hz⟩]
  exact Set.finite_univ.image _

/-- The cardinality of the forward orbit of a periodic point equals its minimal period. -/
theorem card_forwardOrbit_eq_minimalPeriod {X : Type*} {f : X → X} {z : X}
    (hz : z ∈ Function.periodicPts f) :
    Nat.card (forwardOrbit f z) = Function.minimalPeriod f z := by
  have hk : 0 < Function.minimalPeriod f z := Function.minimalPeriod_pos_of_mem_periodicPts hz
  let e : Fin (Function.minimalPeriod f z) ≃ forwardOrbit f z :=
    { toFun := fun i ↦ ⟨f^[i.val] z, iterate_mem_forwardOrbit f z i.val⟩
      invFun := fun y ↦ ⟨(Classical.choose (mem_forwardOrbit_iff.mp y.property)) %
        Function.minimalPeriod f z, Nat.mod_lt _ hk⟩
      left_inv := fun i ↦ by
        ext
        have hspec :
            f^[Classical.choose (mem_forwardOrbit_iff.mp (iterate_mem_forwardOrbit f z i.val))] z =
              f^[i.val] z :=
          Classical.choose_spec (mem_forwardOrbit_iff.mp (iterate_mem_forwardOrbit f z i.val))
        have hmod :
            f^[Classical.choose (mem_forwardOrbit_iff.mp (iterate_mem_forwardOrbit f z i.val)) %
              Function.minimalPeriod f z] z =
              f^[Classical.choose (mem_forwardOrbit_iff.mp (iterate_mem_forwardOrbit f z i.val))]
                z :=
          Function.iterate_mod_minimalPeriod_eq
        rw [← hmod] at hspec
        exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
          (Nat.mod_lt _ hk) i.isLt).mp hspec
      right_inv := fun y ↦ by
        ext
        dsimp only
        rw [Function.iterate_mod_minimalPeriod_eq]
        exact Classical.choose_spec (mem_forwardOrbit_iff.mp y.property) }
  rw [← Nat.card_fin (Function.minimalPeriod f z)]
  exact Nat.card_congr e.symm

/-- Variant of `PaperLib.Dynamics.card_forwardOrbit_eq_minimalPeriod` from an explicit period
$p \ge 1$. -/
theorem card_forwardOrbit_eq_minimalPeriod_of_isPeriodicPt {X : Type*} {f : X → X} {p : ℕ} {z : X}
    (hp : 1 ≤ p) (hz : Function.IsPeriodicPt f p z) :
    Nat.card (forwardOrbit f z) = Function.minimalPeriod f z :=
  card_forwardOrbit_eq_minimalPeriod ⟨p, hp, hz⟩

/-- When `discreteOmegaLimit f x` coincides with the forward orbit of a periodic point $z$ of
period $p \ge 1$, the minimal period of $z$ is positive and equals
`Nat.card (discreteOmegaLimit f x)`. -/
theorem minimalPeriod_pos_of_discreteOmegaLimit_eq_forwardOrbit {X : Type*} [TopologicalSpace X]
    {f : X → X} {x z : X} {p : ℕ}
    (hp : 1 ≤ p) (hz : Function.IsPeriodicPt f p z)
    (hω : discreteOmegaLimit f x = forwardOrbit f z) :
    0 < Function.minimalPeriod f z ∧
      Nat.card (discreteOmegaLimit f x) = Function.minimalPeriod f z :=
  ⟨hz.minimalPeriod_pos hp, hω ▸ card_forwardOrbit_eq_minimalPeriod_of_isPeriodicPt hp hz⟩

/-- **Finite $\omega$-limit set characterization**: for a continuous self-map $f : X \to X$ on a
compact Hausdorff space, `discreteOmegaLimit f x` is finite if and only if it is the forward orbit
of a single periodic point of period $p \ge 1$. -/
theorem finite_discreteOmegaLimit_iff {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {f : X → X} (hf : Continuous f) {x : X} :
    (discreteOmegaLimit f x).Finite ↔
      ∃ z : X, ∃ p : ℕ, 1 ≤ p ∧ Function.IsPeriodicPt f p z ∧
        discreteOmegaLimit f x = forwardOrbit f z := by
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · -- Step 1: Extract a periodic point y ∈ ω_f(x) via surjectivity on the finite ω-limit set.
    have hne : (discreteOmegaLimit f x).Nonempty := nonempty_discreteOmegaLimit_of_compact f x
    have hmaps : Set.MapsTo f (discreteOmegaLimit f x) (discreteOmegaLimit f x) :=
      mapsTo_discreteOmegaLimit hf x
    have himg : f '' discreteOmegaLimit f x = discreteOmegaLimit f x :=
      image_discreteOmegaLimit_eq hf x
    let g : discreteOmegaLimit f x → discreteOmegaLimit f x :=
      hmaps.restrict f (discreteOmegaLimit f x) (discreteOmegaLimit f x)
    have hg_surj : Function.Surjective g := fun ⟨b, hb⟩ ↦ by
      have hb_img : b ∈ f '' discreteOmegaLimit f x := himg.symm ▸ hb
      obtain ⟨a, ha, rfl⟩ := hb_img
      exact ⟨⟨a, ha⟩, rfl⟩
    have hfin_sub : Finite (discreteOmegaLimit f x) := hfin.to_subtype
    have hg_inj : Function.Injective g := Finite.injective_iff_surjective.mpr hg_surj
    obtain ⟨y, hy⟩ := hne
    obtain ⟨p, hp_pos, hp_per⟩ := hg_inj.mem_periodicPts ⟨y, hy⟩
    have hy_per : Function.IsPeriodicPt f p y := by
      have hval := congrArg Subtype.val hp_per.eq
      rwa [coe_restrict_iterate] at hval
    have hO_sub : forwardOrbit f y ⊆ discreteOmegaLimit f x := by
      rintro _ ⟨j, rfl⟩
      exact iterate_mem_discreteOmegaLimit hf hy j
    have hO_fin : (forwardOrbit f y).Finite := forwardOrbit_finite_of_isPeriodicPt hp_pos hy_per
    refine ⟨y, p, hp_pos, hy_per, Subset.antisymm ?_ hO_sub⟩
    -- Step 2: Rule out ω_f(x) \ O^+(y) ≠ ∅ by normal separation and trapping in U ∩ f⁻¹(U).
    by_contra hnot_sub
    have hB_ne : (discreteOmegaLimit f x \ forwardOrbit f y).Nonempty :=
      Set.sdiff_nonempty.mpr hnot_sub
    have hO_closed : IsClosed (forwardOrbit f y) := hO_fin.isClosed
    have hB_closed : IsClosed (discreteOmegaLimit f x \ forwardOrbit f y) :=
      (hfin.sdiff (t := forwardOrbit f y)).isClosed
    obtain ⟨U, V, hU, hV, hOU, hBV, hUV⟩ :=
      normal_separation hO_closed hB_closed disjoint_sdiff_self_right
    let U' : Set X := U ∩ f ⁻¹' U
    have hU'_open : IsOpen U' := hU.inter (hU.preimage hf)
    have hOU' : forwardOrbit f y ⊆ U' := fun a ha ↦
      ⟨hOU ha, hOU (mapsTo_forwardOrbit f y ha)⟩
    have hUV' : Disjoint U' V := hUV.mono_left Set.inter_subset_left
    have hΩ_sub : discreteOmegaLimit f x ⊆ U' ∪ V := fun a ha ↦ by
      by_cases haO : a ∈ forwardOrbit f y
      · exact Or.inl (hOU' haO)
      · exact Or.inr (hBV ⟨ha, haO⟩)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        Set.MapsTo (fun z : X ↦ f^[n] z) {x} (U' ∪ V) := by
      rw [discreteOmegaLimit_def] at hΩ_sub
      exact eventually_mapsTo_of_isOpen_of_omegaLimit_subset
        Filter.atTop (fun n z ↦ f^[n] z) {x} (hU'_open.union hV) hΩ_sub
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    have hy_mem : y ∈ U' := hOU' (mem_forwardOrbit_self f y)
    obtain ⟨n, hnN₀, hfnU'⟩ :=
      mem_discreteOmegaLimit_iff_frequently.mp hy U' (hU'_open.mem_nhds hy_mem) N₀
    have hstay : ∀ k : ℕ, f^[n + k] x ∈ U' := fun k ↦ by
      induction k with
      | zero => exact hfnU'
      | succ k ih =>
        have hstep : f^[n + (k + 1)] x = f (f^[n + k] x) := by
          rw [← Nat.add_assoc, Function.iterate_succ_apply']
        have hf_in_U : f^[n + (k + 1)] x ∈ U := by
          rw [hstep]
          exact ih.2
        have h_in_UV : f^[n + (k + 1)] x ∈ U' ∪ V := by
          have hkN : n + (k + 1) ≥ N₀ := by omega
          exact hN₀ (n + (k + 1)) hkN rfl
        exact h_in_UV.elim id fun hV_mem ↦
          False.elim (hUV.notMem_of_mem_left hf_in_U hV_mem)
    obtain ⟨w, hwΩ, hwO⟩ := hB_ne
    have hwV : w ∈ V := hBV ⟨hwΩ, hwO⟩
    obtain ⟨m, hmn, hfmV⟩ :=
      mem_discreteOmegaLimit_iff_frequently.mp hwΩ V (hV.mem_nhds hwV) n
    have hm_eq : n + (m - n) = m := Nat.add_sub_cancel' hmn
    have hfmU' : f^[m] x ∈ U' := hm_eq ▸ hstay (m - n)
    exact hUV'.notMem_of_mem_left hfmU' hfmV
  · rintro ⟨z, p, hp, hz, hω⟩
    rw [hω]
    exact forwardOrbit_finite_of_isPeriodicPt hp hz

end FiniteOmegaLimit

/-! ### 5. Positive and negative witnesses -/

section Witnesses

private lemma bool_not_iterate_two (b : Bool) : Bool.not^[2] b = b := by
  cases b <;> rfl

/-- The Boolean negation map `Bool.not` is positively topologically transitive on `Bool`. -/
theorem isPosTopologicallyTransitive_not_bool : IsPosTopologicallyTransitive Bool.not := by
  rw [isPosTopologicallyTransitive_iff]
  intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
  by_cases huv : u = v
  · subst huv
    exact ⟨2, Nat.zero_lt_two, u, ⟨u, hu, bool_not_iterate_two u⟩, hv⟩
  · refine ⟨1, Nat.one_pos, Bool.not u, ⟨u, hu, rfl⟩, ?_⟩
    cases u <;> cases v <;> simp_all

/-- Every point of `Bool` is a transitive point for `Bool.not`. -/
theorem transitivePoints_not_bool : transitivePoints Bool.not = Set.univ := by
  refine Set.eq_univ_of_forall fun b ↦ ?_
  rw [mem_transitivePoints_iff, isTransitivePoint_iff, dense_iff_inter_open]
  intro U _ ⟨u, hu⟩
  by_cases hbu : b = u
  · subst hbu
    exact ⟨b, hu, 0, rfl⟩
  · refine ⟨u, hu, 1, ?_⟩
    cases b <;> cases u <;> simp_all

/-- For every `b : Bool`, `discreteOmegaLimit Bool.not b = Set.univ`. -/
theorem discreteOmegaLimit_not_bool (b : Bool) :
    discreteOmegaLimit Bool.not b = Set.univ :=
  IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints
    isPosTopologicallyTransitive_not_bool
    (transitivePoints_not_bool ▸ Set.mem_univ b)

/-- The cyclic shift `fun x : ZMod 2 ↦ x + 1` is positively topologically transitive on `ZMod 2`. -/
theorem isPosTopologicallyTransitive_add_one_zmod_two :
    IsPosTopologicallyTransitive (fun x : ZMod 2 ↦ x + 1) := by
  rw [isPosTopologicallyTransitive_iff]
  intro U V _ ⟨u, hu⟩ _ ⟨v, hv⟩
  have hcases : ∀ a b : ZMod 2, a = b ∨ b = a + 1 := by decide
  rcases hcases u v with rfl | rfl
  · refine ⟨2, Nat.zero_lt_two, u, ⟨u, hu, ?_⟩, hv⟩
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    exact h2 u
  · exact ⟨1, Nat.one_pos, u + 1, ⟨u, hu, rfl⟩, hv⟩

/-- For every `x : ZMod 2`, `discreteOmegaLimit (fun y : ZMod 2 ↦ y + 1) x = Set.univ`. -/
theorem discreteOmegaLimit_add_one_zmod_two (x : ZMod 2) :
    discreteOmegaLimit (fun y : ZMod 2 ↦ y + 1) x = Set.univ := by
  refine
    IsPosTopologicallyTransitive.discreteOmegaLimit_eq_univ_of_mem_transitivePoints
      isPosTopologicallyTransitive_add_one_zmod_two ?_
  rw [mem_transitivePoints_iff, isTransitivePoint_iff, dense_iff_inter_open]
  intro U _ ⟨u, hu⟩
  have hcases : ∀ a b : ZMod 2, a = b ∨ b = a + 1 := by decide
  rcases hcases x u with rfl | rfl
  · exact ⟨x, hu, 0, rfl⟩
  · exact ⟨x + 1, hu, 1, rfl⟩

/-- No constant self-map on a nontrivial $T_1$ space is positively topologically transitive. -/
theorem not_isPosTopologicallyTransitive_const {X : Type*} [TopologicalSpace X]
    [Nontrivial X] [T1Space X] (c : X) :
    ¬ IsPosTopologicallyTransitive (fun _ : X ↦ c) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne c
  obtain ⟨n, hn, z, ⟨_, _, hfz⟩, hzc⟩ :=
    isPosTopologicallyTransitive_iff.mp h Set.univ ({c}ᶜ)
      isOpen_univ Set.univ_nonempty isClosed_singleton.isOpen_compl ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Function.iterate_succ_apply'] at hfz
  exact hzc hfz.symm

/-- The identity map on any nontrivial Hausdorff space is not positively topologically
transitive. -/
theorem not_isPosTopologicallyTransitive_id {X : Type*} [TopologicalSpace X]
    [Nontrivial X] [T2Space X] :
    ¬ IsPosTopologicallyTransitive (id : X → X) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨n, _, z, ⟨u, huU, hzu⟩, hzV⟩ :=
    isPosTopologicallyTransitive_iff.mp h U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  rw [Function.iterate_id, id_eq] at hzu
  exact hUV.notMem_of_mem_left (hzu ▸ huU) hzV

private def rawTent (r : ℝ) : ℝ := 1 - |2 * r - 1|

private lemma rawTent_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    rawTent r ∈ Set.Icc (0 : ℝ) 1 := by
  have habs : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact ⟨by dsimp [rawTent]; linarith, by dsimp [rawTent]; linarith [abs_nonneg (2 * r - 1)]⟩

private lemma rawTent_iterate_dyadic :
    ∀ (d k : ℕ) (t : ℝ), k < 2 ^ (d + 1) → t ∈ Set.Icc (0 : ℝ) 1 →
      rawTent^[d + 1] (((k : ℝ) + t) / (2 : ℝ) ^ (d + 1)) = if Even k then t else 1 - t
  | 0, k, t, hk, ht => by
    simp only [Nat.zero_add, pow_one, Function.iterate_one] at hk ⊢
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Nat.cast_zero, zero_add, Even.zero, ↓reduceIte, rawTent]
      have hle : t - 1 ≤ 0 := by linarith [ht.2]
      rw [show 2 * (t / 2) - 1 = t - 1 by ring, abs_of_nonpos hle]
      ring
    · simp only [Nat.cast_one, Nat.not_even_one, ↓reduceIte, rawTent]
      rw [show 2 * ((1 + t) / 2) - 1 = t by ring, abs_of_nonneg ht.1]
  | d + 1, k, t, hk, ht => by
    let q := k / 2
    let r := k % 2
    have hq_lt : q < 2 ^ (d + 1) := by
      have : k < 2 * 2 ^ (d + 1) := by simpa [pow_succ'] using hk
      omega
    let s : ℝ := ((r : ℝ) + t) / 2
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      have ht_nonneg : 0 ≤ t := ht.1
      constructor
      · dsimp [s]
        exact div_nonneg (by positivity) (by norm_num)
      · have hr_le : (r : ℝ) ≤ 1 := by
          have : r ≤ 1 := by omega
          exact_mod_cast this
        dsimp [s]; linarith [ht.2]
    have harg : ((k : ℝ) + t) / (2 : ℝ) ^ (d + 1 + 1) =
        ((q : ℝ) + s) / (2 : ℝ) ^ (d + 1) := by
      have hk_eq : (k : ℝ) = 2 * (q : ℝ) + (r : ℝ) := by exact_mod_cast (Nat.div_add_mod k 2).symm
      rw [hk_eq, pow_succ']
      dsimp [s]
      ring
    rw [Function.iterate_succ_apply', harg, rawTent_iterate_dyadic d q s hq_lt hs_mem]
    have hparity : Even k ↔ r = 0 := by
      simp only [r, Nat.even_iff]
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have hk_even : Even k := hparity.mpr hr0
      simp only [hk_even, ↓reduceIte]
      have hs0 : s = t / 2 := by dsimp [s]; rw [hr0]; norm_num
      rw [hs0]
      by_cases hq : Even q
      · simp only [hq, ↓reduceIte, rawTent]
        have hle : t - 1 ≤ 0 := by linarith [ht.2]
        rw [show 2 * (t / 2) - 1 = t - 1 by ring, abs_of_nonpos hle]
        ring
      · simp only [hq, ↓reduceIte, rawTent]
        have hge : 0 ≤ 1 - t := by linarith [ht.2]
        rw [show 2 * (1 - t / 2) - 1 = 1 - t by ring, abs_of_nonneg hge]
        ring
    · have hk_odd : ¬ Even k := by rw [hparity, hr1]; decide
      simp only [hk_odd, ↓reduceIte]
      have hs1 : s = (1 + t) / 2 := by dsimp [s]; rw [hr1]; norm_num
      rw [hs1]
      by_cases hq : Even q
      · simp only [hq, ↓reduceIte, rawTent]
        rw [show 2 * ((1 + t) / 2) - 1 = t by ring, abs_of_nonneg ht.1]
      · simp only [hq, ↓reduceIte, rawTent]
        have hle : -t ≤ 0 := by linarith [ht.1]
        rw [show 2 * (1 - (1 + t) / 2) - 1 = -t by ring, abs_of_nonpos hle]
        ring

private def unitTent (x : unitInterval) : unitInterval :=
  ⟨rawTent x, rawTent_mem_Icc x.property⟩

private lemma coe_unitTent_iterate (n : ℕ) (x : unitInterval) :
    ((unitTent^[n] x : unitInterval) : ℝ) = rawTent^[n] (x : ℝ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change rawTent ((unitTent^[n] x : unitInterval) : ℝ) = rawTent (rawTent^[n] (x : ℝ))
    rw [ih]

private lemma continuous_unitTent : Continuous unitTent := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun x : unitInterval ↦ 1 - |2 * (x : ℝ) - 1|
  fun_prop

private lemma dyadic_interval_bounds (n : ℕ) (u : unitInterval) :
    let k : ℕ := min (Nat.floor ((2 : ℝ) ^ n * (u : ℝ))) (2 ^ n - 1)
    k < 2 ^ n ∧
      ((k : ℝ) / (2 : ℝ) ^ n ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
  intro k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  refine ⟨by omega, ?_⟩
  by_cases hfl : Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) ≤ 2 ^ n - 1
  · have hk_eq : k = Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) := min_eq_left hfl
    rw [hk_eq]
    have h1 : ((Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * (u : ℝ) :=
      Nat.floor_le (mul_nonneg hpow_pos.le u.property.1)
    have h2 :
        (2 : ℝ) ^ n * (u : ℝ) < ((Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    exact ⟨(div_le_iff₀ hpow_pos).mpr (by linarith),
      (le_div_iff₀ hpow_pos).mpr (by linarith)⟩
  · have hk_eq : k = 2 ^ n - 1 := min_eq_right (by omega)
    have hk1 : (k : ℝ) + 1 = (2 : ℝ) ^ n := by
      rw [hk_eq]
      exact_mod_cast Nat.sub_add_cancel hpow_ge
    have hle_fl : 2 ^ n ≤ Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) := by omega
    have hge1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (u : ℝ) := by
      have hfl_le : ((2 ^ n : ℕ) : ℝ) ≤ ((Nat.floor ((2 : ℝ) ^ n * (u : ℝ)) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle_fl
      have hfl2 := Nat.floor_le (mul_nonneg hpow_pos.le u.property.1)
      have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
      linarith
    rw [hk1, div_self hpow_pos.ne']
    exact ⟨(div_le_iff₀ hpow_pos).mpr (by linarith [hge1]), u.property.2⟩

private lemma isPosTopologicallyTransitive_unitTent : IsPosTopologicallyTransitive unitTent := by
  rw [isPosTopologicallyTransitive_iff]
  intro U V hU ⟨u, huU⟩ _ ⟨v, hvV⟩
  -- Step 1: Locate a dyadic interval [k / 2^n, (k + 1) / 2^n] inside U containing u.
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU u huU
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let n : ℕ := m + 1
  have hn_pos : 0 < n := Nat.succ_pos m
  have hpow_lt : (1 : ℝ) / (2 : ℝ) ^ n < r := by
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [one_div, inv_pow] using hle.trans_lt hm
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let k : ℕ := min (Nat.floor ((2 : ℝ) ^ n * (u : ℝ))) (2 ^ n - 1)
  have hk_lt : k < 2 ^ n := (dyadic_interval_bounds n u).1
  have hk_bounds : (k : ℝ) / (2 : ℝ) ^ n ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
    (dyadic_interval_bounds n u).2
  -- Step 2: Choose w in that dyadic interval mapping under unitTent^[n] to v ∈ V.
  let t : ℝ := if Even k then (v : ℝ) else 1 - (v : ℝ)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hk_even : Even k
    · simp only [t, hk_even, ↓reduceIte]
      exact v.property
    · simp only [t, hk_even, ↓reduceIte]
      exact ⟨by linarith [v.property.2], by linarith [v.property.1]⟩
  let xval : ℝ := ((k : ℝ) + t) / (2 : ℝ) ^ n
  have hx_mem : xval ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [xval]
      exact div_nonneg (add_nonneg (Nat.cast_nonneg k) ht_mem.1) hpow_pos.le
    · have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hk_lt
      dsimp [xval]
      exact (div_le_one hpow_pos).mpr (by linarith [ht_mem.2])
  let w : unitInterval := ⟨xval, hx_mem⟩
  have hwU : w ∈ U := by
    refine hr_ball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hx_ge : (k : ℝ) / (2 : ℝ) ^ n ≤ xval := by
      dsimp [xval]
      exact div_le_div_of_nonneg_right (by linarith [ht_mem.1]) hpow_pos.le
    have hx_le : xval ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      dsimp [xval]
      exact div_le_div_of_nonneg_right (by linarith [ht_mem.2]) hpow_pos.le
    have habs : |xval - (u : ℝ)| ≤ 1 / (2 : ℝ) ^ n := by
      rw [abs_le]
      have hdiff : ((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by ring
      constructor <;> linarith [hk_bounds.1, hk_bounds.2]
    exact habs.trans_lt hpow_lt
  have hw_eq : unitTent^[n] w = v := by
    apply Subtype.ext
    rw [coe_unitTent_iterate]
    change rawTent^[m + 1] (((k : ℝ) + t) / (2 : ℝ) ^ (m + 1)) = (v : ℝ)
    rw [rawTent_iterate_dyadic m k t hk_lt ht_mem]
    by_cases hk_even : Even k
    · simp [t, hk_even]
    · simp [t, hk_even]
  exact ⟨n, hn_pos, v, ⟨w, hwU, hw_eq⟩, hvV⟩

/-- **Nontrivial connected compact Hausdorff witness**: there exists a nontrivial connected
compact Hausdorff second-countable space `X` and a continuous positively topologically transitive
map `f : X → X` (witnessed by the full tent map on `[0, 1]`) for which `{x | ω_f(x) = X}` is
dense. -/
theorem exists_connected_compact_isPosTopologicallyTransitive :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : ConnectedSpace X) (_ : Nontrivial X) (_ : SecondCountableTopology X)
      (f : X → X),
      Continuous f ∧ IsPosTopologicallyTransitive f ∧
        Dense {x : X | discreteOmegaLimit f x = Set.univ} := by
  refine ⟨unitInterval, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩, fun h ↦
      zero_ne_one (congrArg Subtype.val h)⟩,
    inferInstance, unitTent, continuous_unitTent, isPosTopologicallyTransitive_unitTent, ?_⟩
  exact IsPosTopologicallyTransitive.dense_discreteOmegaLimit_eq_univ
    isPosTopologicallyTransitive_unitTent continuous_unitTent

/-- Positive `[Nontrivial]` non-vacuity witness for `Dynamics.IsPosTopologicallyTransitive` and
`PaperLib.Dynamics.transitivePoints`. -/
theorem exists_nontrivial_isPosTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ IsPosTopologicallyTransitive f ∧ (transitivePoints f).Nonempty :=
  ⟨Bool, inferInstance, inferInstance, Bool.not, continuous_of_discreteTopology,
    isPosTopologicallyTransitive_not_bool, ⟨true, transitivePoints_not_bool ▸ Set.mem_univ _⟩⟩

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.IsPosTopologicallyTransitive`. -/
theorem exists_nontrivial_not_isPosTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X),
      Continuous f ∧ ¬ IsPosTopologicallyTransitive f :=
  ⟨Bool, inferInstance, inferInstance, fun _ ↦ false, continuous_const,
    not_isPosTopologicallyTransitive_const false⟩

/-- Witness for `PaperLib.Dynamics.finite_discreteOmegaLimit_iff` in which the initial seed $x$ is
strictly preperiodic (not periodic), while $\omega_f(x) = O^+(z)$ is finite and generated by a
periodic point $z \neq x$. -/
theorem exists_not_isPeriodicPt_finite_discreteOmegaLimit :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (f : X → X) (x z : X),
      Continuous f ∧ x ∉ Function.periodicPts f ∧ z ∈ Function.periodicPts f ∧
        (discreteOmegaLimit f x).Finite ∧ discreteOmegaLimit f x = forwardOrbit f z ∧
          Nat.card (discreteOmegaLimit f x) = 1 := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, fun _ ↦ false, true, false,
    continuous_const, ?_, ⟨1, zero_lt_one, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hfix⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply'] at hfix
    exact Bool.false_ne_true hfix
  · rw [discreteOmegaLimit_const, closure_singleton]
    exact Set.finite_singleton false
  · rw [discreteOmegaLimit_const, closure_singleton]
    ext b
    simp only [Set.mem_singleton_iff, mem_forwardOrbit_iff]
    refine ⟨fun hb ↦ ⟨0, hb.symm⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    cases j with
    | zero => exact hj.symm
    | succ k => rw [Function.iterate_succ_apply'] at hj; exact hj.symm
  · rw [discreteOmegaLimit_const, closure_singleton]
    simp

end Witnesses

end PaperLib.Dynamics
