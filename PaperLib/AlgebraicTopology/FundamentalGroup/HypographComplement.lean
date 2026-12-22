module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Topology.Homotopy.Path

/-!
# Simple Connectedness of Complements of Pairwise Disjoint Hypographs

This module proves that in a finite-dimensional coordinate space `ι → ℝ`, removing any finite
family of pairwise disjoint closed coordinate hypographs `{u | u q ≤ φ q u}` indexed by
`Λ : Finset ι` leaves a nonempty, open, path-connected, and simply connected domain, provided
each threshold function `φ q` (`q ∈ Λ`) is continuous and independent of the `q`-th coordinate
`u q`.

The key mechanism is a compact-domain coordinate pushout lemma: given any compact parameter space
`K`, a closed boundary `B ⊆ K` on which a continuous family `H : K → (ι → ℝ)` already clears
`hypograph φ q`, and avoidance of any previously cleared subfamily `S ⊆ Λ` (`q ∉ S`), projecting
`H` onto the threshold graph `u q = φ q u` produces a compact subset of `hypograph φ q` disjoint
from the closed union `⋃ p ∈ S, hypograph φ p`. By compactness, a uniform collar of height `δ > 0`
above the graph still avoids `⋃ p ∈ S, hypograph φ p`, so clamping the `q`-th coordinate from
below by `φ q (H k) + δ` simultaneously clears `hypograph φ q`, preserves avoidance of `S`, and
fixes `H` on `B`. Applying this inductively over `Λ` to points (`K = Unit`), paths (`K = I`,
`B = {0, 1}`), and loop homotopies (`K = I × I`, `B = ∂(I × I)`) establishes simple connectedness.

## Main declarations

- `TauCeti.coordHypograph`, `TauCeti.hypographUnion`, `TauCeti.hypographComplement`
- `TauCeti.isClosed_coordHypograph`, `TauCeti.isClosed_hypographUnion`,
  `TauCeti.isOpen_hypographComplement`
- `TauCeti.nonempty_hypographComplement`, `TauCeti.isPathConnected_hypographComplement`,
  `TauCeti.isSimplyConnected_hypographComplement`,
  `TauCeti.simplyConnectedSpace_hypographComplement`
- `TauCeti.isSimplyConnected_parabolicEpigraph`,
  `TauCeti.hypographComplement_diagonalPair_eq_empty`,
  `TauCeti.not_isSimplyConnected_diagonalPair`,
  `TauCeti.not_isSimplyConnected_slabComplement`

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Set Topology unitInterval

section GeneralTheory

variable {ι : Type*}

/-- The `q`-th coordinate hypograph `{u : ι → ℝ | u q ≤ φ q u}` associated to a threshold family
`φ : ι → (ι → ℝ) → ℝ`. -/
def coordHypograph (φ : ι → (ι → ℝ) → ℝ) (q : ι) : Set (ι → ℝ) :=
  {u | u q ≤ φ q u}

lemma coordHypograph_def (φ : ι → (ι → ℝ) → ℝ) (q : ι) :
    coordHypograph φ q = {u | u q ≤ φ q u} := rfl

@[simp, grind =]
lemma mem_coordHypograph {φ : ι → (ι → ℝ) → ℝ} {q : ι} {u : ι → ℝ} :
    u ∈ coordHypograph φ q ↔ u q ≤ φ q u := Iff.rfl

/-- The union `⋃ q ∈ Λ, coordHypograph φ q` of the coordinate hypographs indexed by `Λ`. -/
def hypographUnion (Λ : Finset ι) (φ : ι → (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  ⋃ q ∈ Λ, coordHypograph φ q

lemma hypographUnion_def (Λ : Finset ι) (φ : ι → (ι → ℝ) → ℝ) :
    hypographUnion Λ φ = ⋃ q ∈ Λ, coordHypograph φ q := rfl

@[simp, grind =]
lemma mem_hypographUnion {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ} {u : ι → ℝ} :
    u ∈ hypographUnion Λ φ ↔ ∃ q ∈ Λ, u q ≤ φ q u := by
  simp [hypographUnion]

/-- The strict complement `{u : ι → ℝ | ∀ q ∈ Λ, φ q u < u q}` of the hypograph union
`hypographUnion Λ φ`. -/
def hypographComplement (Λ : Finset ι) (φ : ι → (ι → ℝ) → ℝ) : Set (ι → ℝ) :=
  (hypographUnion Λ φ)ᶜ

lemma hypographComplement_def (Λ : Finset ι) (φ : ι → (ι → ℝ) → ℝ) :
    hypographComplement Λ φ = (hypographUnion Λ φ)ᶜ := rfl

lemma compl_hypographUnion (Λ : Finset ι) (φ : ι → (ι → ℝ) → ℝ) :
    (hypographUnion Λ φ)ᶜ = hypographComplement Λ φ := rfl

@[simp, grind =]
lemma mem_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ} {u : ι → ℝ} :
    u ∈ hypographComplement Λ φ ↔ ∀ q ∈ Λ, φ q u < u q := by
  simp [hypographComplement_def, not_le]

/-- If `φ q` is continuous, then `coordHypograph φ q` is closed in `ι → ℝ`. -/
lemma isClosed_coordHypograph {φ : ι → (ι → ℝ) → ℝ} {q : ι} (hcont : Continuous (φ q)) :
    IsClosed (coordHypograph φ q) :=
  isClosed_le (continuous_apply q) hcont

/-- If `φ q` is continuous for every `q ∈ Λ`, then `hypographUnion Λ φ` is closed. -/
lemma isClosed_hypographUnion {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q)) :
    IsClosed (hypographUnion Λ φ) :=
  Λ.finite_toSet.isClosed_biUnion fun q hq ↦ isClosed_coordHypograph (hcont q hq)

/-- If `φ q` is continuous for every `q ∈ Λ`, then `hypographComplement Λ φ` is open. -/
theorem isOpen_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q)) :
    IsOpen (hypographComplement Λ φ) :=
  (isClosed_hypographUnion hcont).isOpen_compl

section FiniteCoords

variable [Finite ι] [DecidableEq ι]

/-- Single-step compact-domain coordinate pushout: given a continuous map `H : K → (ι → ℝ)` on a
compact space `K` avoiding `hypographUnion S φ` (`q ∉ S`) and strictly clearing `coordHypograph φ q`
on a compact subset `B ⊆ K`, clamping the `q`-th coordinate above `φ q (H k) + δ` yields a
continuous map `H'` avoiding `hypographUnion (insert q S) φ` and agreeing with `H` on `B`. -/
private lemma pushout_insert_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {Λ S : Finset ι} {q : ι} {φ : ι → (ι → ℝ) → ℝ}
    (hS : S ⊆ Λ) (hqΛ : q ∈ Λ) (hqS : q ∉ S)
    (hcont : ∀ p ∈ Λ, Continuous (φ p))
    (hinv : ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ S, Disjoint (coordHypograph φ p) (coordHypograph φ q))
    {B : Set K} (hB_comp : IsCompact B)
    {H : K → ι → ℝ} (hH_cont : Continuous H)
    (hH_avoid : ∀ k, H k ∉ hypographUnion S φ)
    (hH_bdry : ∀ k ∈ B, φ q (H k) < H k q) :
    ∃ H' : K → ι → ℝ, Continuous H' ∧
      (∀ k, H' k ∉ hypographUnion (insert q S) φ) ∧
      (∀ k ∈ B, H' k = H k) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let U : Set (ι → ℝ) := hypographUnion S φ
  have hU_closed : IsClosed U := isClosed_hypographUnion fun p hp ↦ hcont p (hS hp)
  have hφq_cont : Continuous (fun k : K ↦ φ q (H k)) := (hcont q hqΛ).comp hH_cont
  let G : K → ι → ℝ := fun k ↦ Function.update (H k) q (φ q (H k))
  have hG_cont : Continuous G := continuous_pi fun i ↦ by
    by_cases hi : i = q
    · subst hi; simpa only [G, Function.update_self] using hφq_cont
    · simp only [G, Function.update_of_ne hi]; exact (continuous_apply i).comp hH_cont
  have hG_mem : ∀ k, G k ∈ coordHypograph φ q := fun k ↦ by
    simp [G, coordHypograph, hinv (H k) (φ q (H k))]
  obtain ⟨δU, hδU_pos, hδU⟩ :=
    (isCompact_range hG_cont).exists_thickening_subset_open hU_closed.isOpen_compl (by
      rintro _ ⟨k, rfl⟩ hmem
      obtain ⟨p, hpS, hp⟩ := mem_hypographUnion.mp hmem
      exact Set.disjoint_left.mp (hdisj p hpS) hp (hG_mem k))
  obtain ⟨b, hb_pos, hb_le⟩ : ∃ b > 0, ∀ k ∈ B, b ≤ H k q - φ q (H k) := by
    rcases B.eq_empty_or_nonempty with rfl | hB_ne
    · exact ⟨1, zero_lt_one, by simp⟩
    · have hgap_cont : ContinuousOn (fun k : K ↦ H k q - φ q (H k)) B :=
        (((continuous_apply q).comp hH_cont).sub hφq_cont).continuousOn
      obtain ⟨k₀, hk₀, hk₀_min⟩ := hB_comp.exists_isMinOn hB_ne hgap_cont
      exact ⟨H k₀ q - φ q (H k₀), sub_pos.mpr (hH_bdry k₀ hk₀), fun k hk ↦ hk₀_min hk⟩
  set δ := min (δU / 2) b
  have hδ_pos : 0 < δ := lt_min (half_pos hδU_pos) hb_pos
  let H' : K → ι → ℝ := fun k ↦ Function.update (H k) q (max (H k q) (φ q (H k) + δ))
  have hH'_cont : Continuous H' := continuous_pi fun i ↦ by
    by_cases hi : i = q
    · subst hi; simp only [H', Function.update_self]
      exact ((continuous_apply i).comp hH_cont).max (hφq_cont.add continuous_const)
    · simp only [H', Function.update_of_ne hi]; exact (continuous_apply i).comp hH_cont
  have hfix : ∀ k ∈ B, H' k = H k := fun k hk ↦ by
    ext i
    by_cases hi : i = q
    · subst hi; simp only [H', Function.update_self]
      exact max_eq_left (by linarith [hb_le k hk, min_le_right (δU / 2) b])
    · simp [H', Function.update_of_ne hi]
  refine ⟨H', hH'_cont, fun k hmem ↦ ?_, hfix⟩
  obtain ⟨r, hr, hr_le⟩ := mem_hypographUnion.mp hmem
  rcases Finset.mem_insert.mp hr with rfl | hrS
  · simp only [H', Function.update_self, hinv (H k)] at hr_le
    linarith [le_max_right (H k r) (φ r (H k) + δ)]
  · by_cases hcmp : H k q ≤ φ q (H k) + δ
    · have hdist : dist (H' k) (G k) < δU := by
        rw [dist_pi_lt_iff hδU_pos]
        intro i
        by_cases hi : i = q
        · subst hi
          simp only [H', G, Function.update_self, max_eq_right hcmp]
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδU_pos)
        · simp [H', G, Function.update_of_ne hi, hδU_pos]
      have hnotin := hδU (Metric.mem_thickening_iff.mpr ⟨G k, ⟨k, rfl⟩, hdist⟩)
      exact hnotin (mem_hypographUnion.mpr ⟨r, hrS, hr_le⟩)
    · push Not at hcmp
      have heq : H' k = H k := by
        ext i
        by_cases hi : i = q
        · subst hi; simp [H', max_eq_left hcmp.le]
        · simp [H', Function.update_of_ne hi]
      rw [heq] at hr_le
      exact hH_avoid k (mem_hypographUnion.mpr ⟨r, hrS, hr_le⟩)

/-- Inductive compact-domain coordinate pushout across the entire index set `Λ`: any continuous
map `H₀ : K → (ι → ℝ)` on a compact space `K` that already lies in `hypographComplement Λ φ` on a
compact subset `B ⊆ K` can be deformed to a continuous map `H : K → (ι → ℝ)` landing globally in
`hypographComplement Λ φ` while agreeing with `H₀` on `B`. -/
private lemma pushout_finset_of_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q))
    (hinv : ∀ q ∈ Λ, ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → Disjoint (coordHypograph φ p) (coordHypograph φ q))
    {B : Set K} (hB_comp : IsCompact B)
    {H₀ : K → ι → ℝ} (hH₀_cont : Continuous H₀)
    (hH₀_bdry : ∀ k ∈ B, H₀ k ∈ hypographComplement Λ φ) :
    ∃ H : K → ι → ℝ, Continuous H ∧
      (∀ k, H k ∈ hypographComplement Λ φ) ∧
      (∀ k ∈ B, H k = H₀ k) := by
  suffices hrec : ∀ S : Finset ι, S ⊆ Λ →
      ∃ H : K → ι → ℝ, Continuous H ∧
        (∀ k, H k ∉ hypographUnion S φ) ∧
        (∀ k ∈ B, H k = H₀ k) by
    obtain ⟨H, hH_cont, hH_av, hH_fix⟩ := hrec Λ Subset.rfl
    exact ⟨H, hH_cont, hH_av, hH_fix⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨H₀, hH₀_cont, fun k ↦ by simp [hypographUnion], fun _ _ ↦ rfl⟩
  | @insert q S hqS ih =>
    intro hins
    have hqΛ : q ∈ Λ := hins (Finset.mem_insert_self q S)
    have hSΛ : S ⊆ Λ := fun p hp ↦ hins (Finset.mem_insert_of_mem hp)
    obtain ⟨H₁, hH₁_cont, hH₁_av, hH₁_fix⟩ := ih hSΛ
    obtain ⟨H₂, hH₂_cont, hH₂_av, hH₂_fix⟩ :=
      pushout_insert_of_compact hSΛ hqΛ hqS hcont (hinv q hqΛ)
        (fun p hp ↦ hdisj p (hSΛ hp) q hqΛ fun hEq ↦ hqS (hEq ▸ hp))
        hB_comp hH₁_cont hH₁_av
        (fun k hk ↦ by
          rw [hH₁_fix k hk]
          exact mem_hypographComplement.mp (hH₀_bdry k hk) q hqΛ)
    exact ⟨H₂, hH₂_cont, hH₂_av, fun k hk ↦ (hH₂_fix k hk).trans (hH₁_fix k hk)⟩

/-- If `Λ` is a finite set of coordinates whose threshold functions `φ q` (`q ∈ Λ`) are continuous,
independent of `u q`, and define pairwise disjoint hypographs, then `hypographComplement Λ φ` is
nonempty. -/
theorem nonempty_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q))
    (hinv : ∀ q ∈ Λ, ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → Disjoint (coordHypograph φ p) (coordHypograph φ q)) :
    (hypographComplement Λ φ).Nonempty := by
  obtain ⟨H, _, hH_mem, _⟩ := pushout_finset_of_compact (K := Unit) hcont hinv hdisj
    isCompact_empty (H₀ := fun _ ↦ 0) continuous_const (by simp)
  exact ⟨H (), hH_mem ()⟩

/-- Under continuity, own-coordinate invariance, and pairwise disjointness of the coordinate
hypographs, `hypographComplement Λ φ` is path-connected. -/
theorem isPathConnected_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q))
    (hinv : ∀ q ∈ Λ, ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → Disjoint (coordHypograph φ p) (coordHypograph φ q)) :
    IsPathConnected (hypographComplement Λ φ) := by
  obtain ⟨u₀, hu₀⟩ := nonempty_hypographComplement hcont hinv hdisj
  refine ⟨u₀, hu₀, fun {u₁} hu₁ ↦ ?_⟩
  let H₀ : I → ι → ℝ := fun t ↦ (1 - (t : ℝ)) • u₀ + (t : ℝ) • u₁
  have hH₀_cont : Continuous H₀ := by fun_prop
  have hB_comp : IsCompact ({(0 : I), (1 : I)} : Set I) :=
    (isClosed_singleton.union isClosed_singleton).isCompact
  have hH₀_bdry : ∀ t ∈ ({(0 : I), (1 : I)} : Set I), H₀ t ∈ hypographComplement Λ φ := by
    rintro t (rfl | rfl)
    · simpa [H₀] using hu₀
    · simpa [H₀] using hu₁
  obtain ⟨H, hH_cont, hH_mem, hH_fix⟩ :=
    pushout_finset_of_compact hcont hinv hdisj hB_comp hH₀_cont hH₀_bdry
  refine ⟨⟨⟨H, hH_cont⟩, ?_, ?_⟩, hH_mem⟩
  · simpa [H₀] using hH_fix 0 (Or.inl rfl)
  · simpa [H₀] using hH_fix 1 (Or.inr rfl)

/-- Main theorem: in `ι → ℝ` (`[Finite ι]`), removing finitely many pairwise disjoint closed
coordinate hypographs `{u | u q ≤ φ q u}` whose threshold functions `φ q` are continuous and
independent of `u q` yields a simply connected set. -/
theorem isSimplyConnected_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q))
    (hinv : ∀ q ∈ Λ, ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → Disjoint (coordHypograph φ p) (coordHypograph φ q)) :
    IsSimplyConnected (hypographComplement Λ φ) := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨isPathConnected_hypographComplement hcont hinv hdisj, fun x γ hγ ↦ ?_⟩
  let F₀ : I × I → ι → ℝ := fun z ↦ (1 - (z.1 : ℝ)) • γ z.2 + (z.1 : ℝ) • x
  have hF₀_cont : Continuous F₀ := by fun_prop
  let B : Set (I × I) :=
    ({(0 : I), (1 : I)} ×ˢ (Set.univ : Set I)) ∪ ((Set.univ : Set I) ×ˢ {(0 : I), (1 : I)})
  have h01_closed : IsClosed ({(0 : I), (1 : I)} : Set I) :=
    isClosed_singleton.union isClosed_singleton
  have hB_comp : IsCompact B :=
    ((h01_closed.prod isClosed_univ).union (isClosed_univ.prod h01_closed)).isCompact
  have hF₀_bdry : ∀ z ∈ B, F₀ z ∈ hypographComplement Λ φ := by
    rintro ⟨t, s⟩ (⟨ht, _⟩ | ⟨_, hs⟩)
    · rcases ht with rfl | rfl
      · simpa [F₀] using hγ s
      · simpa [F₀] using hγ 0
    · rcases hs with rfl | rfl
      · have h0 : F₀ (t, 0) = x := by ext i; simp [F₀]; ring
        simpa [h0] using hγ 0
      · have h1 : F₀ (t, 1) = x := by ext i; simp [F₀]; ring
        simpa [h1] using hγ 0
  obtain ⟨H, hH_cont, hH_mem, hH_fix⟩ :=
    pushout_finset_of_compact hcont hinv hdisj hB_comp hF₀_cont hF₀_bdry
  refine ⟨{
    toFun := H
    continuous_toFun := hH_cont
    map_zero_left := fun s ↦ by
      rw [hH_fix (0, s) (Or.inl ⟨Or.inl rfl, mem_univ s⟩)]
      simp [F₀]
    map_one_left := fun s ↦ by
      rw [hH_fix (1, s) (Or.inl ⟨Or.inr rfl, mem_univ s⟩)]
      simp [F₀]
    prop' := fun t s hs ↦ by
      change H (t, s) = γ s
      rw [hH_fix (t, s) (Or.inr ⟨mem_univ t, hs⟩)]
      rcases hs with rfl | rfl
      · ext i; simp [F₀]; ring
      · ext i; simp [F₀]; ring
  }, hH_mem⟩

/-- Subtype `SimplyConnectedSpace` form of `isSimplyConnected_hypographComplement`. -/
theorem simplyConnectedSpace_hypographComplement {Λ : Finset ι} {φ : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ q ∈ Λ, Continuous (φ q))
    (hinv : ∀ q ∈ Λ, ∀ u s, φ q (Function.update u q s) = φ q u)
    (hdisj : ∀ p ∈ Λ, ∀ q ∈ Λ, p ≠ q → Disjoint (coordHypograph φ p) (coordHypograph φ q)) :
    SimplyConnectedSpace (hypographComplement Λ φ) :=
  (isSimplyConnected_hypographComplement hcont hinv hdisj).simplyConnectedSpace

end FiniteCoords

end GeneralTheory

/-! ### Concrete Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete non-linear positive witness on `Fin 2 → ℝ`: the strict parabolic epigraph
`{u : Fin 2 → ℝ | u 1 ^ 2 < u 0}` is simply connected. -/
theorem isSimplyConnected_parabolicEpigraph :
    IsSimplyConnected {u : Fin 2 → ℝ | u 1 ^ 2 < u 0} := by
  have heq : {u : Fin 2 → ℝ | u 1 ^ 2 < u 0} =
      hypographComplement {(0 : Fin 2)} (fun _ u ↦ u 1 ^ 2) := by
    ext u; simp
  rw [heq]
  refine isSimplyConnected_hypographComplement
    (fun _ _ ↦ (continuous_apply 1).pow 2)
    (fun q hq u s ↦ ?_)
    (fun p hp q hq hpq ↦ ?_)
  · rw [Finset.mem_singleton.mp hq]
    simp [show (1 : Fin 2) ≠ 0 by decide]
  · exact absurd ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm) hpq

/-- Sharpness witness for the pairwise-disjointness hypothesis: on `Fin 2 → ℝ` with `Λ = {0, 1}`,
`φ 0 u = u 1`, and `φ 1 u = u 0`, each `φ q` is continuous and independent of `u q`, yet the two
closed half-spaces `{u | u 0 ≤ u 1}` and `{u | u 1 ≤ u 0}` meet along the diagonal and cover all
of `Fin 2 → ℝ`, leaving an empty complement. -/
theorem hypographComplement_diagonalPair_eq_empty :
    hypographComplement ({0, 1} : Finset (Fin 2))
      (fun q u ↦ if q = 0 then u 1 else u 0) = ∅ := by
  ext u
  simp only [mem_hypographComplement, mem_empty_iff_false, iff_false, not_forall]
  by_cases h : u 0 ≤ u 1
  · exact ⟨0, by decide, by simp [h]⟩
  · exact ⟨1, by decide, by simp [le_of_not_ge h]⟩

/-- Consequently, dropping pairwise disjointness destroys simple connectedness: the empty
complement `hypographComplement {0, 1} (fun q u ↦ if q = 0 then u 1 else u 0)` is not simply
connected. -/
theorem not_isSimplyConnected_diagonalPair :
    ¬ IsSimplyConnected (hypographComplement ({0, 1} : Finset (Fin 2))
      (fun q u ↦ if q = 0 then u 1 else u 0)) := by
  intro hsc
  have hne := hsc.nonempty
  rw [hypographComplement_diagonalPair_eq_empty] at hne
  exact Set.not_nonempty_empty hne

/-- Sharpness witness for the own-coordinate invariance hypothesis (`φ q (update u q s) = φ q u`):
on `Fin 1 → ℝ` with `Λ = {0}` and `φ 0 u = u 0 + (1 - u 0 ^ 2)`, the inequality `φ 0 u < u 0`
cuts out the disconnected two-ray set `{u | 1 < u 0 ^ 2}`, which is neither path-connected nor
simply connected even though `Λ` is a singleton (so pairwise disjointness is vacuous) and `φ 0` is
continuous. -/
theorem not_isSimplyConnected_slabComplement :
    ¬ IsSimplyConnected (hypographComplement {(0 : Fin 1)}
      (fun _ u ↦ u 0 + (1 - u 0 ^ 2))) := by
  intro hsc
  have hpc := hsc.isPathConnected
  have hm : (fun _ : Fin 1 ↦ (-2 : ℝ)) ∈
      hypographComplement {(0 : Fin 1)} (fun _ u ↦ u 0 + (1 - u 0 ^ 2)) := by
    rw [mem_hypographComplement]
    rintro q hq
    rcases Finset.mem_singleton.mp hq with rfl
    norm_num
  have hp : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈
      hypographComplement {(0 : Fin 1)} (fun _ u ↦ u 0 + (1 - u 0 ^ 2)) := by
    rw [mem_hypographComplement]
    rintro q hq
    rcases Finset.mem_singleton.mp hq with rfl
    norm_num
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hm _ hp
  have hcont : Continuous (fun t : I ↦ γ t 0) := (continuous_apply 0).comp γ.continuous
  have h0_mem : (0 : ℝ) ∈ Icc (γ 0 0) (γ 1 0) := by
    rw [γ.source, γ.target]; norm_num
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn h0_mem
  have ht₀_mem := mem_hypographComplement.mp (hγ t₀) 0 (Finset.mem_singleton_self 0)
  dsimp only at ht₀
  rw [ht₀] at ht₀_mem
  norm_num at ht₀_mem

end ConcreteWitnesses

end TauCeti

end
