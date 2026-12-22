module

public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Sliding-Puzzle Configurations, Legal Steps, and Duality

This module develops the foundational configuration-space, single-step duality, pointed relabeling,
and position-of-label inversion theory of sliding-tile puzzles on arbitrary simple graphs
`G : SimpleGraph V`. A board configuration is modeled canonically as a bijection `C : V ≃ T`
assigning to each vertex `u : V` the tile `C u : T` currently occupying `u`, with a distinguished
blank tile `blank : T`.

## Main declarations

- `SimpleGraph.IsSlidingStep`: single legal sliding move between configurations `C₁, C₂ : V ≃ T` on
  `G` with blank tile `blank : T`, defined without decidable-equality assumptions on `V` or `T`.
- `SimpleGraph.swap_symm_blank_trans_eq_trans_swap_blank`,
  `SimpleGraph.isSlidingStep_iff_adj_symm_blank`, `SimpleGraph.isSlidingStep_iff_swap_trans`,
  `SimpleGraph.isSlidingStep_iff_trans_swap`, `SimpleGraph.IsSlidingStep.eq_trans_swap_blank`,
  `SimpleGraph.isSlidingStep_perm_iff_mul_swap`,
  `SimpleGraph.isSlidingStep_perm_iff_swap_blank_mul`,
  `SimpleGraph.IsSlidingStep.eq_swap_blank_mul`: step-duality identities comparing vertex-space
  precomposition `Equiv.swap u v` with tile-space postcomposition `Equiv.swap blank (C₁ v)` across
  heterogeneous (`V ≃ T`) and homogeneous (`Equiv.Perm V`) models.
- `SimpleGraph.SlidingReachable`, `SimpleGraph.slidingSetoid`, `SimpleGraph.IsSlidingStepChain`,
  `SimpleGraph.slidingReachable_iff_exists_isSlidingStepChain`: reflexive-transitive legal sliding
  reachability, the induced configuration setoid, and finite step chains.
- `SimpleGraph.IsSlidingStep.map_equiv`, `SimpleGraph.Hom.isSlidingStep_of_bijective`,
  `SimpleGraph.SlidingReachable.map_equiv`, `SimpleGraph.Hom.slidingReachable_of_bijective`,
  `SimpleGraph.isSlidingStep_trans_equiv_iff`, `SimpleGraph.slidingReachable_trans_equiv_iff`,
  `SimpleGraph.Iso.isSlidingStep_trans_equiv_iff`,
  `SimpleGraph.Iso.slidingReachable_trans_equiv_iff`, `SimpleGraph.slidingReachable_mul_left_iff`,
  `SimpleGraph.slidingReachable_permCongr_iso_iff`: monotonicity along bijective graph
  homomorphisms and invariance under graph isomorphisms and pointed tile relabelings.
- `SimpleGraph.homogeneousNormEquiv`, `SimpleGraph.isSlidingStep_homogeneousNormEquiv_iff`,
  `SimpleGraph.slidingReachable_homogeneousNormEquiv_iff`: homogeneous normalization equivalence
  `(V ≃ T) ≃ Equiv.Perm V` relative to a reference configuration `C₀ : V ≃ T`.
- `SimpleGraph.IsPosOfLabelStep`, `SimpleGraph.PosOfLabelReachable`,
  `SimpleGraph.isPosOfLabelStep_iff_isSlidingStep_symm`,
  `SimpleGraph.posOfLabelReachable_iff_slidingReachable_symm`,
  `SimpleGraph.isPosOfLabelStep_iff_isSlidingStep_inv`,
  `SimpleGraph.posOfLabelReachable_iff_slidingReachable_inv`: position-of-label representation and
  inversion duality with label-at-position sliding steps.

## References

* Viren Khandal, *Modeling the 15 Tile Puzzle Through the Lens of Group Theory*,
  arXiv:2112.11634 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section SlidingStep

variable {V W T T' : Type*}

/-- A single legal sliding move on a simple graph `G` with distinguished blank tile `blank : T`
from configuration `C₁ : V ≃ T` to `C₂ : V ≃ T`: there exist adjacent vertices `u` and `v` in `G`
such that `u` holds `blank` in `C₁`, the tiles at `u` and `v` are interchanged in `C₂`, and every
other vertex retains its tile from `C₁`. -/
def IsSlidingStep (G : SimpleGraph V) (blank : T) (C₁ C₂ : V ≃ T) : Prop :=
  ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ u = C₁ v ∧ C₂ v = C₁ u ∧
    ∀ x : V, x ≠ u → x ≠ v → C₂ x = C₁ x

lemma isSlidingStep_def (G : SimpleGraph V) (blank : T) (C₁ C₂ : V ≃ T) :
    G.IsSlidingStep blank C₁ C₂ =
      (∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ u = C₁ v ∧ C₂ v = C₁ u ∧
        ∀ x : V, x ≠ u → x ≠ v → C₂ x = C₁ x) :=
  rfl

@[simp, grind =]
lemma isSlidingStep_iff {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank C₁ C₂ ↔
      ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ u = C₁ v ∧ C₂ v = C₁ u ∧
        ∀ x : V, x ≠ u → x ≠ v → C₂ x = C₁ x :=
  Iff.rfl

/-- Unpacks a legal sliding step `G.IsSlidingStep blank C₁ C₂` together with the explicit preimage
identities `C₁.symm blank = u`, `C₂.symm blank = v`, and `C₂ v = blank`. -/
theorem IsSlidingStep.exists_adj_blank_eq {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ v = blank ∧
      C₁.symm blank = u ∧ C₂.symm blank = v ∧ C₂ u = C₁ v ∧
      ∀ x : V, x ≠ u → x ≠ v → C₂ x = C₁ x := by
  obtain ⟨u, v, hadj, hu, huv, hvu, hrest⟩ := h
  have hv : C₂ v = blank := hvu.trans hu
  exact ⟨u, v, hadj, hu, hv, C₁.symm_apply_eq.mpr hu.symm, C₂.symm_apply_eq.mpr hv.symm,
    huv, hrest⟩

/-- Any legal sliding step moves the blank tile along an edge of `G`, so `C₁.symm blank` and
`C₂.symm blank` are adjacent in `G`. -/
theorem IsSlidingStep.adj_symm_blank {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    G.Adj (C₁.symm blank) (C₂.symm blank) := by
  obtain ⟨u, v, hadj, _, _, hu_symm, hv_symm, _, _⟩ := h.exists_adj_blank_eq
  rwa [hu_symm, hv_symm]

/-- Legal sliding steps are reversible: sliding the displaced tile back into the blank position
inverts the move. -/
@[symm]
theorem IsSlidingStep.symm {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    G.IsSlidingStep blank C₂ C₁ := by
  obtain ⟨u, v, hadj, hu, huv, hvu, hrest⟩ := h
  exact ⟨v, u, hadj.symm, hvu.trans hu, huv.symm, hvu.symm,
    fun x hxv hxu ↦ (hrest x hxu hxv).symm⟩

/-- Symmetry equivalence for `SimpleGraph.IsSlidingStep`. -/
theorem isSlidingStep_comm {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank C₁ C₂ ↔ G.IsSlidingStep blank C₂ C₁ :=
  ⟨IsSlidingStep.symm, IsSlidingStep.symm⟩

/-- `SimpleGraph.IsSlidingStep` is irreflexive because `G` has no self-loops and configurations are
injective. -/
theorem not_isSlidingStep_self {G : SimpleGraph V} {blank : T} {C : V ≃ T} :
    ¬ G.IsSlidingStep blank C C := by
  rintro ⟨u, v, hadj, _, huv, _, _⟩
  exact hadj.ne (C.injective huv)

/-- Distinctness of endpoints of any legal sliding step `G.IsSlidingStep blank C₁ C₂`. -/
theorem IsSlidingStep.ne {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    C₁ ≠ C₂ :=
  fun hEq ↦ not_isSlidingStep_self (hEq ▸ h)

/-- The edgeless graph `⊥` admits no legal sliding steps. -/
@[simp high, grind .]
theorem not_bot_isSlidingStep {blank : T} {C₁ C₂ : V ≃ T} :
    ¬ (⊥ : SimpleGraph V).IsSlidingStep blank C₁ C₂ := by
  simp only [isSlidingStep_iff, bot_adj, false_and, exists_false, not_false_eq_true]

/-- Monotonicity of legal sliding steps along a vertex equivalence `φ : V ≃ W` mapping edges of `G`
to edges of `H` (bijective graph homomorphism transport). -/
theorem IsSlidingStep.map_equiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : V ≃ W)
    (hφ : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (φ x) (φ y)) {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    H.IsSlidingStep blank (φ.symm.trans C₁) (φ.symm.trans C₂) := by
  obtain ⟨u, v, hadj, hu, huv, hvu, hrest⟩ := h
  refine ⟨φ u, φ v, hφ hadj, by simpa using hu, by simpa using huv, by simpa using hvu, ?_⟩
  intro x hxu hxv
  have hφu : φ.symm x ≠ u := fun hEq ↦ hxu (by rw [← hEq, φ.apply_symm_apply])
  have hφv : φ.symm x ≠ v := fun hEq ↦ hxv (by rw [← hEq, φ.apply_symm_apply])
  exact hrest (φ.symm x) hφu hφv

/-- Bijective graph homomorphisms `f : G →g H` transport legal sliding steps via
`(Equiv.ofBijective f hf).symm`. -/
theorem Hom.isSlidingStep_of_bijective {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Bijective f) {blank : T} {C₁ C₂ : V ≃ T} (h : G.IsSlidingStep blank C₁ C₂) :
    H.IsSlidingStep blank ((Equiv.ofBijective f hf).symm.trans C₁)
      ((Equiv.ofBijective f hf).symm.trans C₂) :=
  h.map_equiv (Equiv.ofBijective f hf) fun _ _ hadj ↦ f.map_adj hadj

/-- Monotonicity of legal sliding steps with respect to subgraph inclusion `G ≤ H`. -/
theorem IsSlidingStep.mono {G H : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (hGH : G ≤ H) (h : G.IsSlidingStep blank C₁ C₂) :
    H.IsSlidingStep blank C₁ C₂ :=
  h.map_equiv (Equiv.refl V) fun _ _ hadj ↦ hGH hadj

private lemma isSlidingStep_trans_equiv {G : SimpleGraph V} {blank : T} {blank' : T'}
    (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} (h : G.IsSlidingStep blank C₁ C₂) :
    G.IsSlidingStep blank' (C₁.trans ψ) (C₂.trans ψ) := by
  obtain ⟨u, v, hadj, hu, huv, hvu, hrest⟩ := h
  exact ⟨u, v, hadj, (congrArg ψ hu).trans hψ, congrArg ψ huv, congrArg ψ hvu,
    fun x hxu hxv ↦ congrArg ψ (hrest x hxu hxv)⟩

/-- Pointed tile-bijection invariance of `SimpleGraph.IsSlidingStep` along `ψ : T ≃ T'` satisfying
`ψ blank = blank'`. -/
theorem isSlidingStep_trans_equiv_iff {G : SimpleGraph V} {blank : T} {blank' : T'}
    (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank' (C₁.trans ψ) (C₂.trans ψ) ↔ G.IsSlidingStep blank C₁ C₂ := by
  refine ⟨fun h ↦ ?_, isSlidingStep_trans_equiv ψ hψ⟩
  have h' := isSlidingStep_trans_equiv ψ.symm (ψ.symm_apply_eq.mpr hψ.symm) h
  have hc₁ : (C₁.trans ψ).trans ψ.symm = C₁ := Equiv.ext fun x ↦ ψ.symm_apply_apply (C₁ x)
  have hc₂ : (C₂.trans ψ).trans ψ.symm = C₂ := Equiv.ext fun x ↦ ψ.symm_apply_apply (C₂ x)
  rwa [hc₁, hc₂] at h'

/-- Left multiplication on `Equiv.Perm V` by any permutation `π` transports legal sliding steps
while shifting the blank tile from `blank` to `π blank`. -/
theorem isSlidingStep_mul_left_map_iff {G : SimpleGraph V} {blank : V} (π : Equiv.Perm V)
    {C₁ C₂ : Equiv.Perm V} :
    G.IsSlidingStep (π blank) (π * C₁) (π * C₂) ↔ G.IsSlidingStep blank C₁ C₂ :=
  isSlidingStep_trans_equiv_iff π rfl

/-- Left multiplication on `Equiv.Perm V` by a blank-fixing permutation preserves and reflects
legal sliding steps. -/
theorem isSlidingStep_mul_left_iff {G : SimpleGraph V} {blank : V} {π C₁ C₂ : Equiv.Perm V}
    (hπ : π blank = blank) :
    G.IsSlidingStep blank (π * C₁) (π * C₂) ↔ G.IsSlidingStep blank C₁ C₂ :=
  isSlidingStep_trans_equiv_iff π hπ

private lemma iso_symm_trans_cancel {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (C : V ≃ T) :
    φ.symm.toEquiv.symm.trans (φ.toEquiv.symm.trans C) = C :=
  Equiv.ext fun x ↦ congrArg C (RelIso.symm_apply_apply φ x)

/-- Graph isomorphisms `φ : G ≃g H` preserve and reflect legal sliding steps via precomposition
with `φ.toEquiv.symm`. -/
theorem Iso.isSlidingStep_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {blank : T} {C₁ C₂ : V ≃ T} :
    H.IsSlidingStep blank (φ.toEquiv.symm.trans C₁) (φ.toEquiv.symm.trans C₂) ↔
      G.IsSlidingStep blank C₁ C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv φ.toEquiv fun _ _ hadj ↦ φ.map_adj_iff.mpr hadj⟩
  have h' := h.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj
  rwa [iso_symm_trans_cancel, iso_symm_trans_cancel] at h'

/-- Joint graph-isomorphism and pointed tile-bijection invariance of `SimpleGraph.IsSlidingStep`
along `φ : G ≃g H` and `ψ : T ≃ T'` (`ψ blank = blank'`). -/
theorem Iso.isSlidingStep_trans_equiv_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {blank : T} {blank' : T'} (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} :
    H.IsSlidingStep blank' ((φ.toEquiv.symm.trans C₁).trans ψ)
        ((φ.toEquiv.symm.trans C₂).trans ψ) ↔
      G.IsSlidingStep blank C₁ C₂ :=
  (SimpleGraph.isSlidingStep_trans_equiv_iff ψ hψ).trans (Iso.isSlidingStep_iff φ)

end SlidingStep

section StepTransSwap

variable {V T : Type*} [DecidableEq T]

/-- Postcomposition (tile-space) characterization of a legal sliding step: `C₂` arises from `C₁`
by postcomposing with the tile transposition `Equiv.swap blank (C₁ v)` across an edge `u ~ v` where
`C₁ u = blank`. -/
theorem isSlidingStep_iff_trans_swap {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank C₁ C₂ ↔
      ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ = C₁.trans (Equiv.swap blank (C₁ v)) := by
  rw [isSlidingStep_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun hu ↦ ⟨fun ⟨huv, hvu, hrest⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext x
    simp only [Equiv.trans_apply]
    by_cases hxu : x = u
    · rw [hxu, huv, hu, Equiv.swap_apply_left]
    · by_cases hxv : x = v
      · rw [hxv, hvu, hu, Equiv.swap_apply_right]
      · have hx_blank : C₁ x ≠ blank := fun h ↦ hxu (C₁.injective (h.trans hu.symm))
        have hx_Cv : C₁ x ≠ C₁ v := fun h ↦ hxv (C₁.injective h)
        rw [hrest x hxu hxv, Equiv.swap_apply_of_ne_of_ne hx_blank hx_Cv]
  · subst hEq
    refine ⟨by simp [hu], by simp [← hu], fun x hxu hxv ↦ ?_⟩
    have hx_blank : C₁ x ≠ blank := fun h ↦ hxu (C₁.injective (h.trans hu.symm))
    have hx_Cv : C₁ x ≠ C₁ v := fun h ↦ hxv (C₁.injective h)
    simp [Equiv.swap_apply_of_ne_of_ne hx_blank hx_Cv]

/-- Canonical tile-space postcomposition formula for a legal sliding step on `V ≃ T`:
`C₂ = C₁.trans (Equiv.swap blank (C₁ (C₂.symm blank)))`. -/
theorem IsSlidingStep.eq_trans_swap_blank {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    C₂ = C₁.trans (Equiv.swap blank (C₁ (C₂.symm blank))) := by
  obtain ⟨u, v, _, _, rfl⟩ := isSlidingStep_iff_trans_swap.mp h
  have hv_symm : (C₁.trans (Equiv.swap blank (C₁ v))).symm blank = v := by
    apply (C₁.trans (Equiv.swap blank (C₁ v))).symm_apply_eq.mpr
    simp
  rw [hv_symm]

end StepTransSwap

section StepSwapTrans

variable {V T : Type*} [DecidableEq V]

/-- Position-swap vs. tile-swap duality on `V ≃ T`: for any configuration `C₁ : V ≃ T`, blank tile
`blank : T`, and vertex `v : V`, precomposing `C₁` with `Equiv.swap (C₁.symm blank) v` equals
postcomposing `C₁` with `Equiv.swap blank (C₁ v)`. -/
theorem swap_symm_blank_trans_eq_trans_swap_blank [DecidableEq T] (C₁ : V ≃ T) (blank : T)
    (v : V) :
    (Equiv.swap (C₁.symm blank) v).trans C₁ = C₁.trans (Equiv.swap blank (C₁ v)) := by
  ext z
  simp only [Equiv.trans_apply]
  by_cases hzu : z = C₁.symm blank
  · rw [hzu, Equiv.swap_apply_left, C₁.apply_symm_apply, Equiv.swap_apply_left]
  · by_cases hzv : z = v
    · rw [hzv, Equiv.swap_apply_right, C₁.apply_symm_apply, Equiv.swap_apply_right]
    · have hCz_blank : C₁ z ≠ blank := fun h ↦ hzu (C₁.eq_symm_apply.mpr h)
      have hCz_Cv : C₁ z ≠ C₁ v := fun h ↦ hzv (C₁.injective h)
      rw [Equiv.swap_apply_of_ne_of_ne hzu hzv, Equiv.swap_apply_of_ne_of_ne hCz_blank hCz_Cv]

/-- Precomposition (vertex-space) characterization of a legal sliding step: `C₂` arises from `C₁`
by precomposing with `Equiv.swap u v` across an edge `u ~ v` where `C₁ u = blank`. -/
theorem isSlidingStep_iff_swap_trans {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank C₁ C₂ ↔
      ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ = (Equiv.swap u v).trans C₁ := by
  rw [isSlidingStep_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨huv, hvu, hrest⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext x
    simp only [Equiv.trans_apply]
    by_cases hxu : x = u
    · rw [hxu, huv, Equiv.swap_apply_left]
    · by_cases hxv : x = v
      · rw [hxv, hvu, Equiv.swap_apply_right]
      · rw [hrest x hxu hxv, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · subst hEq
    refine ⟨by simp, by simp, fun x hxu hxv ↦ ?_⟩
    simp [Equiv.swap_apply_of_ne_of_ne hxu hxv]

/-- Quantifier-free blank-position characterization of a legal sliding step on `V ≃ T`:
`G.IsSlidingStep blank C₁ C₂` holds if and only if `C₁.symm blank` and `C₂.symm blank` are adjacent
in `G` and `C₂ = (Equiv.swap (C₁.symm blank) (C₂.symm blank)).trans C₁`. -/
theorem isSlidingStep_iff_adj_symm_blank {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep blank C₁ C₂ ↔
      G.Adj (C₁.symm blank) (C₂.symm blank) ∧
        C₂ = (Equiv.swap (C₁.symm blank) (C₂.symm blank)).trans C₁ := by
  constructor
  · intro h
    obtain ⟨u, v, hadj, hu, hEq⟩ := isSlidingStep_iff_swap_trans.mp h
    have hu_eq : C₁.symm blank = u := C₁.symm_apply_eq.mpr hu.symm
    have hv_eq : C₂.symm blank = v :=
      C₂.symm_apply_eq.mpr (by rw [hEq, Equiv.trans_apply, Equiv.swap_apply_right, hu])
    rw [hu_eq, hv_eq]
    exact ⟨hadj, hEq⟩
  · rintro ⟨hadj, hEq⟩
    exact isSlidingStep_iff_swap_trans.mpr
      ⟨C₁.symm blank, C₂.symm blank, hadj, C₁.apply_symm_apply blank, hEq⟩

/-- Right-multiplication characterization of a legal sliding step on permutations `Equiv.Perm V`:
`C₂ = C₁ * Equiv.swap u v` for an edge `u ~ v` with `C₁ u = blank`. -/
theorem isSlidingStep_perm_iff_mul_swap {G : SimpleGraph V} {blank : V}
    {C₁ C₂ : Equiv.Perm V} :
    G.IsSlidingStep blank C₁ C₂ ↔
      ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ = C₁ * Equiv.swap u v := by
  rw [isSlidingStep_iff_swap_trans]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hmul : (Equiv.swap u v).trans C₁ = C₁ * Equiv.swap u v := Equiv.ext fun _ ↦ rfl
  rw [hmul]

/-- Left-multiplication characterization of a legal sliding step on permutations `Equiv.Perm V`:
`C₂ = Equiv.swap blank (C₁ v) * C₁` for an edge `u ~ v` with `C₁ u = blank`. -/
theorem isSlidingStep_perm_iff_swap_blank_mul {G : SimpleGraph V} {blank : V}
    {C₁ C₂ : Equiv.Perm V} :
    G.IsSlidingStep blank C₁ C₂ ↔
      ∃ u v : V, G.Adj u v ∧ C₁ u = blank ∧ C₂ = Equiv.swap blank (C₁ v) * C₁ := by
  rw [isSlidingStep_iff_trans_swap]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hmul : C₁.trans (Equiv.swap blank (C₁ v)) = Equiv.swap blank (C₁ v) * C₁ :=
    Equiv.ext fun _ ↦ rfl
  rw [hmul]

/-- Canonical left blank-transposition formula for a legal sliding step on `Equiv.Perm V`:
`C₂ = Equiv.swap blank (C₁ (C₂.symm blank)) * C₁`. -/
theorem IsSlidingStep.eq_swap_blank_mul {G : SimpleGraph V} {blank : V} {C₁ C₂ : Equiv.Perm V}
    (h : G.IsSlidingStep blank C₁ C₂) :
    C₂ = Equiv.swap blank (C₁ (C₂.symm blank)) * C₁ :=
  h.eq_trans_swap_blank

end StepSwapTrans

section SlidingReachable

variable {V W T T' : Type*}

/-- Multi-step sliding reachability on a simple graph `G` with blank tile `blank : T`: the
reflexive-transitive closure of `G.IsSlidingStep blank` on configurations `V ≃ T`. -/
def SlidingReachable (G : SimpleGraph V) (blank : T) (C₁ C₂ : V ≃ T) : Prop :=
  Relation.ReflTransGen (G.IsSlidingStep blank) C₁ C₂

lemma slidingReachable_def (G : SimpleGraph V) (blank : T) (C₁ C₂ : V ≃ T) :
    G.SlidingReachable blank C₁ C₂ = Relation.ReflTransGen (G.IsSlidingStep blank) C₁ C₂ :=
  rfl

@[simp, grind =]
lemma slidingReachable_iff_reflTransGen {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank C₁ C₂ ↔ Relation.ReflTransGen (G.IsSlidingStep blank) C₁ C₂ :=
  Iff.rfl

/-- Every configuration is reachable from itself in zero sliding steps. -/
@[refl]
theorem SlidingReachable.refl {G : SimpleGraph V} {blank : T} (C : V ≃ T) :
    G.SlidingReachable blank C C :=
  Relation.ReflTransGen.refl

/-- A single legal sliding step implies multi-step sliding reachability. -/
theorem IsSlidingStep.slidingReachable {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.IsSlidingStep blank C₁ C₂) :
    G.SlidingReachable blank C₁ C₂ :=
  Relation.ReflTransGen.single h

/-- Appending a single legal sliding step to the end of a reachable trajectory. -/
theorem SlidingReachable.tail {G : SimpleGraph V} {blank : T} {C₁ C₂ C₃ : V ≃ T}
    (h₁₂ : G.SlidingReachable blank C₁ C₂) (h₂₃ : G.IsSlidingStep blank C₂ C₃) :
    G.SlidingReachable blank C₁ C₃ :=
  Relation.ReflTransGen.tail h₁₂ h₂₃

/-- Prepending a single legal sliding step to the start of a reachable trajectory. -/
theorem SlidingReachable.head {G : SimpleGraph V} {blank : T} {C₁ C₂ C₃ : V ≃ T}
    (h₁₂ : G.IsSlidingStep blank C₁ C₂) (h₂₃ : G.SlidingReachable blank C₂ C₃) :
    G.SlidingReachable blank C₁ C₃ :=
  Relation.ReflTransGen.head h₁₂ h₂₃

/-- Transitivity of multi-step sliding reachability by concatenating trajectories. -/
@[trans]
theorem SlidingReachable.trans {G : SimpleGraph V} {blank : T} {C₁ C₂ C₃ : V ≃ T}
    (h₁₂ : G.SlidingReachable blank C₁ C₂) (h₂₃ : G.SlidingReachable blank C₂ C₃) :
    G.SlidingReachable blank C₁ C₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Symmetry of multi-step sliding reachability by reversing each elementary sliding step. -/
@[symm]
theorem SlidingReachable.symm {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.SlidingReachable blank C₁ C₂) :
    G.SlidingReachable blank C₂ C₁ := by
  rw [slidingReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

/-- Symmetry equivalence for `SimpleGraph.SlidingReachable`. -/
theorem slidingReachable_comm {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank C₁ C₂ ↔ G.SlidingReachable blank C₂ C₁ :=
  ⟨SlidingReachable.symm, SlidingReachable.symm⟩

/-- `G.SlidingReachable blank` is an equivalence relation on `V ≃ T`. -/
theorem equivalence_slidingReachable (G : SimpleGraph V) (blank : T) :
    Equivalence (G.SlidingReachable blank (T := T)) :=
  ⟨SlidingReachable.refl, SlidingReachable.symm, SlidingReachable.trans⟩

/-- The configuration setoid on `V ≃ T` whose equivalence classes are the connected components
(solvability classes) under legal sliding moves on `G` with blank tile `blank`. -/
@[instance_reducible]
def slidingSetoid (G : SimpleGraph V) (blank : T) : Setoid (V ≃ T) where
  r := G.SlidingReachable blank
  iseqv := G.equivalence_slidingReachable blank

lemma slidingSetoid_def (G : SimpleGraph V) (blank : T) :
    G.slidingSetoid blank = ⟨G.SlidingReachable blank, G.equivalence_slidingReachable blank⟩ :=
  rfl

@[simp]
lemma slidingSetoid_r (G : SimpleGraph V) (blank : T) :
    (G.slidingSetoid blank).r = G.SlidingReachable blank :=
  rfl

/-- On the edgeless graph `⊥`, sliding reachability reduces to configuration equality. -/
@[simp high, grind =]
theorem bot_slidingReachable_iff {blank : T} {C₁ C₂ : V ≃ T} :
    (⊥ : SimpleGraph V).SlidingReachable blank C₁ C₂ ↔ C₁ = C₂ := by
  rw [slidingReachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ => exact (not_bot_isSlidingStep hstep).elim
  · rintro rfl
    exact .refl

/-- Monotonicity of multi-step sliding reachability along a vertex equivalence `φ : V ≃ W` mapping
edges of `G` to edges of `H`. -/
theorem SlidingReachable.map_equiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : V ≃ W)
    (hφ : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (φ x) (φ y)) {blank : T} {C₁ C₂ : V ≃ T}
    (h : G.SlidingReachable blank C₁ C₂) :
    H.SlidingReachable blank (φ.symm.trans C₁) (φ.symm.trans C₂) := by
  rw [slidingReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.map_equiv φ hφ)

/-- Bijective graph homomorphisms `f : G →g H` transport multi-step sliding reachability via
`(Equiv.ofBijective f hf).symm`. -/
theorem Hom.slidingReachable_of_bijective {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Bijective f) {blank : T} {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂) :
    H.SlidingReachable blank ((Equiv.ofBijective f hf).symm.trans C₁)
      ((Equiv.ofBijective f hf).symm.trans C₂) :=
  h.map_equiv (Equiv.ofBijective f hf) fun _ _ hadj ↦ f.map_adj hadj

/-- Monotonicity of multi-step sliding reachability with respect to subgraph inclusion `G ≤ H`. -/
theorem SlidingReachable.mono {G H : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T}
    (hGH : G ≤ H) (h : G.SlidingReachable blank C₁ C₂) :
    H.SlidingReachable blank C₁ C₂ :=
  h.map_equiv (Equiv.refl V) fun _ _ hadj ↦ hGH hadj

private lemma slidingReachable_trans_equiv {G : SimpleGraph V} {blank : T} {blank' : T'}
    (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂) :
    G.SlidingReachable blank' (C₁.trans ψ) (C₂.trans ψ) := by
  rw [slidingReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ((isSlidingStep_trans_equiv_iff ψ hψ).mpr hstep)

/-- Pointed tile-bijection invariance of `SimpleGraph.SlidingReachable` along `ψ : T ≃ T'`
satisfying `ψ blank = blank'`. -/
theorem slidingReachable_trans_equiv_iff {G : SimpleGraph V} {blank : T} {blank' : T'}
    (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank' (C₁.trans ψ) (C₂.trans ψ) ↔ G.SlidingReachable blank C₁ C₂ := by
  refine ⟨fun h ↦ ?_, slidingReachable_trans_equiv ψ hψ⟩
  have h' := slidingReachable_trans_equiv ψ.symm (ψ.symm_apply_eq.mpr hψ.symm) h
  have hc₁ : (C₁.trans ψ).trans ψ.symm = C₁ := Equiv.ext fun x ↦ ψ.symm_apply_apply (C₁ x)
  have hc₂ : (C₂.trans ψ).trans ψ.symm = C₂ := Equiv.ext fun x ↦ ψ.symm_apply_apply (C₂ x)
  rwa [hc₁, hc₂] at h'

/-- Left multiplication on `Equiv.Perm V` by any permutation `π` transports sliding reachability
while shifting the blank tile from `blank` to `π blank`. -/
theorem slidingReachable_mul_left_map_iff {G : SimpleGraph V} {blank : V} (π : Equiv.Perm V)
    {C₁ C₂ : Equiv.Perm V} :
    G.SlidingReachable (π blank) (π * C₁) (π * C₂) ↔ G.SlidingReachable blank C₁ C₂ :=
  slidingReachable_trans_equiv_iff π rfl

/-- Left multiplication on `Equiv.Perm V` by a blank-fixing permutation preserves and reflects
sliding reachability. -/
theorem slidingReachable_mul_left_iff {G : SimpleGraph V} {blank : V} {π C₁ C₂ : Equiv.Perm V}
    (hπ : π blank = blank) :
    G.SlidingReachable blank (π * C₁) (π * C₂) ↔ G.SlidingReachable blank C₁ C₂ :=
  slidingReachable_trans_equiv_iff π hπ

/-- Left multiplication by `τ` identifies the reachability class of `1` under blank `τ⁻¹ blank`
with the reachability class of `τ` under blank `blank`. -/
theorem slidingReachable_mul_iff_one {G : SimpleGraph V} {blank : V} (τ γ : Equiv.Perm V) :
    G.SlidingReachable blank τ (τ * γ) ↔ G.SlidingReachable (τ⁻¹ blank) 1 γ := by
  have h := slidingReachable_mul_left_map_iff (G := G) (blank := τ⁻¹ blank) τ (C₁ := 1) (C₂ := γ)
  simpa using h

/-- Graph isomorphisms `φ : G ≃g H` preserve and reflect multi-step sliding reachability via
precomposition with `φ.toEquiv.symm`. -/
theorem Iso.slidingReachable_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {blank : T} {C₁ C₂ : V ≃ T} :
    H.SlidingReachable blank (φ.toEquiv.symm.trans C₁) (φ.toEquiv.symm.trans C₂) ↔
      G.SlidingReachable blank C₁ C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv φ.toEquiv fun _ _ hadj ↦ φ.map_adj_iff.mpr hadj⟩
  have h' := h.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj
  rwa [iso_symm_trans_cancel, iso_symm_trans_cancel] at h'

/-- Joint graph-isomorphism and pointed tile-bijection invariance of `SimpleGraph.SlidingReachable`
along `φ : G ≃g H` and `ψ : T ≃ T'` (`ψ blank = blank'`). -/
theorem Iso.slidingReachable_trans_equiv_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {blank : T} {blank' : T'} (ψ : T ≃ T') (hψ : ψ blank = blank') {C₁ C₂ : V ≃ T} :
    H.SlidingReachable blank' ((φ.toEquiv.symm.trans C₁).trans ψ)
        ((φ.toEquiv.symm.trans C₂).trans ψ) ↔
      G.SlidingReachable blank C₁ C₂ :=
  (SimpleGraph.slidingReachable_trans_equiv_iff ψ hψ).trans (Iso.slidingReachable_iff φ)

/-- Conjugation by a graph isomorphism preserves and reflects sliding reachability on `Equiv.Perm`,
transporting blank label `blank` to `φ blank`. -/
theorem slidingReachable_permCongr_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {blank : V} {C₁ C₂ : Equiv.Perm V} :
    H.SlidingReachable (φ blank) (φ.toEquiv.permCongr C₁) (φ.toEquiv.permCongr C₂) ↔
      G.SlidingReachable blank C₁ C₂ := by
  have h1 : φ.toEquiv.permCongr C₁ = (φ.toEquiv.symm.trans C₁).trans φ.toEquiv := Equiv.ext fun _ ↦
    rfl
  have h2 : φ.toEquiv.permCongr C₂ = (φ.toEquiv.symm.trans C₂).trans φ.toEquiv := Equiv.ext fun _ ↦
    rfl
  rw [h1, h2]
  exact Iso.slidingReachable_trans_equiv_iff φ φ.toEquiv rfl

/-- `G.IsSlidingStepChain blank C₁ C₂ Ds` asserts that `Ds : List (V ≃ T)` records the successive
configurations `[D₁, …, Dₘ]` of a legal `m`-step sliding trajectory `C₁ = D₀ → D₁ → ⋯ → Dₘ = C₂`
on `G` with blank tile `blank`. -/
def IsSlidingStepChain (G : SimpleGraph V) (blank : T) :
    (V ≃ T) → (V ≃ T) → List (V ≃ T) → Prop
  | C₁, C₂, [] => C₁ = C₂
  | C₁, C₂, D :: Ds => G.IsSlidingStep blank C₁ D ∧ G.IsSlidingStepChain blank D C₂ Ds

@[simp, grind =]
lemma isSlidingStepChain_nil {G : SimpleGraph V} {blank : T} {C₁ C₂ : V ≃ T} :
    G.IsSlidingStepChain blank C₁ C₂ [] ↔ C₁ = C₂ :=
  Iff.rfl

@[simp, grind =]
lemma isSlidingStepChain_cons {G : SimpleGraph V} {blank : T} {C₁ C₂ D : V ≃ T}
    {Ds : List (V ≃ T)} :
    G.IsSlidingStepChain blank C₁ C₂ (D :: Ds) ↔
      G.IsSlidingStep blank C₁ D ∧ G.IsSlidingStepChain blank D C₂ Ds :=
  Iff.rfl

private lemma IsSlidingStepChain.snoc {G : SimpleGraph V} {blank : T} {C₁ C₂ C₃ : V ≃ T}
    {Ds : List (V ≃ T)} (h₁₂ : G.IsSlidingStepChain blank C₁ C₂ Ds)
    (h₂₃ : G.IsSlidingStep blank C₂ C₃) :
    G.IsSlidingStepChain blank C₁ C₃ (Ds ++ [C₃]) := by
  induction Ds generalizing C₁ with
  | nil =>
    subst h₁₂
    exact ⟨h₂₃, rfl⟩
  | cons D Ds ih =>
    exact ⟨h₁₂.1, ih h₁₂.2⟩

/-- Multi-step sliding reachability holds if and only if there exists a finite chain of elementary
legal sliding steps `G.IsSlidingStepChain blank C₁ C₂ Ds`. -/
theorem slidingReachable_iff_exists_isSlidingStepChain {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} :
    G.SlidingReachable blank C₁ C₂ ↔
      ∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C₁ C₂ Ds := by
  rw [slidingReachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨Ds, hDs⟩ := ih
      exact ⟨Ds ++ [_], hDs.snoc hstep⟩
  · rintro ⟨Ds, hDs⟩
    induction Ds generalizing C₁ with
    | nil =>
      subst hDs
      exact .refl
    | cons _ _ ih =>
      exact .head hDs.1 (ih hDs.2)

/-- Non-emptiness guard for legal step-chain lengths when `G.SlidingReachable blank C₁ C₂`. -/
theorem SlidingReachable.stepChainLengths_nonempty {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂) :
    {m : ℕ | ∃ Ds : List (V ≃ T), G.IsSlidingStepChain blank C₁ C₂ Ds ∧ Ds.length = m}.Nonempty :=
  let ⟨Ds, hDs⟩ := slidingReachable_iff_exists_isSlidingStepChain.mp h
  ⟨Ds.length, Ds, hDs, rfl⟩

end SlidingReachable

section HomogeneousNormalization

variable {V T : Type*}

/-- Homogeneous normalization equivalence `(V ≃ T) ≃ Equiv.Perm V` relative to a reference
configuration `C₀ : V ≃ T`, sending `C ↦ C.trans C₀.symm` ($C_0^{-1} \circ C$). -/
def homogeneousNormEquiv (C₀ : V ≃ T) : (V ≃ T) ≃ Equiv.Perm V where
  toFun C := C.trans C₀.symm
  invFun σ := σ.trans C₀
  left_inv C := Equiv.ext fun x ↦ C₀.apply_symm_apply (C x)
  right_inv σ := Equiv.ext fun x ↦ C₀.symm_apply_apply (σ x)

lemma homogeneousNormEquiv_def (C₀ : V ≃ T) :
    (homogeneousNormEquiv C₀ : (V ≃ T) → Equiv.Perm V) = fun C ↦ C.trans C₀.symm :=
  rfl

@[simp, grind =]
lemma homogeneousNormEquiv_apply (C₀ C : V ≃ T) :
    homogeneousNormEquiv C₀ C = C.trans C₀.symm :=
  rfl

@[simp, grind =]
lemma homogeneousNormEquiv_symm_apply (C₀ : V ≃ T) (σ : Equiv.Perm V) :
    (homogeneousNormEquiv C₀).symm σ = σ.trans C₀ :=
  rfl

/-- `SimpleGraph.homogeneousNormEquiv C₀` maps the reference configuration `C₀` to `1`. -/
@[grind =]
theorem homogeneousNormEquiv_self (C₀ : V ≃ T) :
    homogeneousNormEquiv C₀ C₀ = 1 :=
  Equiv.ext fun x ↦ C₀.symm_apply_apply x

/-- `SimpleGraph.homogeneousNormEquiv C₀` preserves and reflects single legal sliding steps, sending
blank tile `blank : T` to `C₀.symm blank : V`. -/
theorem isSlidingStep_homogeneousNormEquiv_iff {G : SimpleGraph V} (C₀ : V ≃ T) {blank : T}
    {C₁ C₂ : V ≃ T} :
    G.IsSlidingStep (C₀.symm blank) (homogeneousNormEquiv C₀ C₁) (homogeneousNormEquiv C₀ C₂) ↔
      G.IsSlidingStep blank C₁ C₂ :=
  isSlidingStep_trans_equiv_iff C₀.symm rfl

/-- `SimpleGraph.homogeneousNormEquiv C₀` preserves and reflects multi-step sliding reachability,
sending blank tile `blank : T` to `C₀.symm blank : V`. -/
theorem slidingReachable_homogeneousNormEquiv_iff {G : SimpleGraph V} (C₀ : V ≃ T) {blank : T}
    {C₁ C₂ : V ≃ T} :
    G.SlidingReachable (C₀.symm blank) (homogeneousNormEquiv C₀ C₁)
        (homogeneousNormEquiv C₀ C₂) ↔
      G.SlidingReachable blank C₁ C₂ :=
  slidingReachable_trans_equiv_iff C₀.symm rfl

end HomogeneousNormalization

section PosOfLabelDuality

variable {V T : Type*}

/-- Single legal sliding step in the position-of-label representation `D : T ≃ V` (mapping each
tile label to its current vertex): there exist adjacent vertices `u ~ v` such that `D₁ blank = u`,
the blank moves to `v`, the tile formerly at `v` moves to `u`, and all other tiles stay fixed. -/
def IsPosOfLabelStep (G : SimpleGraph V) (blank : T) (D₁ D₂ : T ≃ V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ D₁ blank = u ∧ D₂ blank = v ∧ D₂ (D₁.symm v) = u ∧
    ∀ t : T, t ≠ blank → t ≠ D₁.symm v → D₂ t = D₁ t

lemma isPosOfLabelStep_def (G : SimpleGraph V) (blank : T) (D₁ D₂ : T ≃ V) :
    G.IsPosOfLabelStep blank D₁ D₂ =
      (∃ u v : V, G.Adj u v ∧ D₁ blank = u ∧ D₂ blank = v ∧ D₂ (D₁.symm v) = u ∧
        ∀ t : T, t ≠ blank → t ≠ D₁.symm v → D₂ t = D₁ t) :=
  rfl

@[simp, grind =]
lemma isPosOfLabelStep_iff {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V} :
    G.IsPosOfLabelStep blank D₁ D₂ ↔
      ∃ u v : V, G.Adj u v ∧ D₁ blank = u ∧ D₂ blank = v ∧ D₂ (D₁.symm v) = u ∧
        ∀ t : T, t ≠ blank → t ≠ D₁.symm v → D₂ t = D₁ t :=
  Iff.rfl

/-- Inversion duality for elementary sliding steps on general `T ≃ V`: `D ↦ D.symm` exchanges
position-of-label steps with label-at-position steps. -/
theorem isPosOfLabelStep_iff_isSlidingStep_symm {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V} :
    G.IsPosOfLabelStep blank D₁ D₂ ↔ G.IsSlidingStep blank D₁.symm D₂.symm := by
  rw [isPosOfLabelStep_iff, isSlidingStep_iff]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hu, hv, hswap, hrest⟩
    have hu' : D₁.symm u = blank := D₁.symm_apply_eq.mpr hu.symm
    refine ⟨hu', D₂.symm_apply_eq.mpr hswap.symm, (D₂.symm_apply_eq.mpr hv.symm).trans hu'.symm,
      fun x hxu hxv ↦ ?_⟩
    have ht1 : D₁.symm x ≠ blank := fun h ↦ hxu (by rw [← hu, ← h, D₁.apply_symm_apply])
    have ht2 : D₁.symm x ≠ D₁.symm v := fun h ↦ hxv (D₁.symm.injective h)
    exact D₂.symm_apply_eq.mpr ((hrest (D₁.symm x) ht1 ht2).trans (D₁.apply_symm_apply x)).symm
  · rintro ⟨hu, huv, hvu, hrest⟩
    have hu' : D₁ blank = u := (D₁.symm_apply_eq.mp hu).symm
    have hv' : D₂ blank = v := (D₂.symm_apply_eq.mp (hvu.trans hu)).symm
    have hswap : D₂ (D₁.symm v) = u := (D₂.symm_apply_eq.mp huv).symm
    refine ⟨hu', hv', hswap, fun t htb htv ↦ ?_⟩
    have hxu : D₁ t ≠ u := fun h ↦ htb (by rw [← hu, ← h, D₁.symm_apply_apply])
    have hxv : D₁ t ≠ v := fun h ↦ htv (by rw [← h, D₁.symm_apply_apply])
    exact (D₂.symm_apply_eq.mp ((hrest (D₁ t) hxu hxv).trans (D₁.symm_apply_apply t))).symm

/-- Inversion duality for elementary sliding steps on `Equiv.Perm V`: `τ ↦ τ⁻¹` exchanges
`IsPosOfLabelStep` and `IsSlidingStep`. -/
theorem isPosOfLabelStep_iff_isSlidingStep_inv {G : SimpleGraph V} {blank : V}
    {τ₁ τ₂ : Equiv.Perm V} :
    G.IsPosOfLabelStep blank τ₁ τ₂ ↔ G.IsSlidingStep blank τ₁⁻¹ τ₂⁻¹ :=
  isPosOfLabelStep_iff_isSlidingStep_symm

/-- Symmetry of position-of-label sliding steps. -/
@[symm]
theorem IsPosOfLabelStep.symm {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V}
    (h : G.IsPosOfLabelStep blank D₁ D₂) :
    G.IsPosOfLabelStep blank D₂ D₁ :=
  isPosOfLabelStep_iff_isSlidingStep_symm.mpr (isPosOfLabelStep_iff_isSlidingStep_symm.mp h).symm

/-- Vertex-swap postcomposition characterization of `IsPosOfLabelStep` on `T ≃ V`. -/
theorem isPosOfLabelStep_iff_trans_swap [DecidableEq V] {G : SimpleGraph V} {blank : T}
    {D₁ D₂ : T ≃ V} :
    G.IsPosOfLabelStep blank D₁ D₂ ↔
      ∃ u v : V, G.Adj u v ∧ D₁ blank = u ∧ D₂ = D₁.trans (Equiv.swap u v) := by
  rw [isPosOfLabelStep_iff_isSlidingStep_symm, isSlidingStep_iff_swap_trans]
  refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hu, hsymm⟩
    refine ⟨(D₁.symm_apply_eq.mp hu).symm, ?_⟩
    ext t
    simpa [Equiv.symm_trans_apply, Equiv.symm_swap] using congrArg (fun e : V ≃ T ↦ e.symm t) hsymm
  · rintro ⟨hu, rfl⟩
    refine ⟨D₁.symm_apply_eq.mpr hu.symm, ?_⟩
    ext x
    simp [Equiv.symm_swap]

/-- Left-multiplication characterization of `IsPosOfLabelStep` on `Equiv.Perm V`:
`τ₂ = Equiv.swap u v * τ₁` for an edge `u ~ v` with `τ₁ blank = u`. -/
theorem isPosOfLabelStep_perm_iff_swap_mul [DecidableEq V] {G : SimpleGraph V} {blank : V}
    {τ₁ τ₂ : Equiv.Perm V} :
    G.IsPosOfLabelStep blank τ₁ τ₂ ↔
      ∃ u v : V, G.Adj u v ∧ τ₁ blank = u ∧ τ₂ = Equiv.swap u v * τ₁ :=
  isPosOfLabelStep_iff_trans_swap

/-- Multi-step sliding reachability in the position-of-label representation on `T ≃ V`. -/
def PosOfLabelReachable (G : SimpleGraph V) (blank : T) (D₁ D₂ : T ≃ V) : Prop :=
  Relation.ReflTransGen (G.IsPosOfLabelStep blank) D₁ D₂

lemma posOfLabelReachable_def (G : SimpleGraph V) (blank : T) (D₁ D₂ : T ≃ V) :
    G.PosOfLabelReachable blank D₁ D₂ = Relation.ReflTransGen (G.IsPosOfLabelStep blank) D₁ D₂ :=
  rfl

@[simp, grind =]
lemma posOfLabelReachable_iff_reflTransGen {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V} :
    G.PosOfLabelReachable blank D₁ D₂ ↔ Relation.ReflTransGen (G.IsPosOfLabelStep blank) D₁ D₂ :=
  Iff.rfl

/-- Every position-of-label configuration is reachable from itself. -/
@[refl]
theorem PosOfLabelReachable.refl {G : SimpleGraph V} {blank : T} (D : T ≃ V) :
    G.PosOfLabelReachable blank D D :=
  Relation.ReflTransGen.refl

/-- A single position-of-label step witnesses reachability. -/
theorem IsPosOfLabelStep.posOfLabelReachable {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V}
    (h : G.IsPosOfLabelStep blank D₁ D₂) :
    G.PosOfLabelReachable blank D₁ D₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of position-of-label reachability. -/
@[trans]
theorem PosOfLabelReachable.trans {G : SimpleGraph V} {blank : T} {D₁ D₂ D₃ : T ≃ V}
    (h₁₂ : G.PosOfLabelReachable blank D₁ D₂) (h₂₃ : G.PosOfLabelReachable blank D₂ D₃) :
    G.PosOfLabelReachable blank D₁ D₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- Symmetry of position-of-label reachability. -/
@[symm]
theorem PosOfLabelReachable.symm {G : SimpleGraph V} {blank : T} {D₁ D₂ : T ≃ V}
    (h : G.PosOfLabelReachable blank D₁ D₂) :
    G.PosOfLabelReachable blank D₂ D₁ := by
  rw [posOfLabelReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head hstep.symm ih

private lemma posOfLabelReachable_symm_of_slidingReachable {G : SimpleGraph V} {blank : T}
    {C₁ C₂ : V ≃ T} (h : G.SlidingReachable blank C₁ C₂) :
    G.PosOfLabelReachable blank C₁.symm C₂.symm := by
  rw [slidingReachable_iff_reflTransGen] at h
  rw [posOfLabelReachable_iff_reflTransGen]
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    refine ih.tail ?_
    rwa [isPosOfLabelStep_iff_isSlidingStep_symm, Equiv.symm_symm, Equiv.symm_symm]

/-- Inversion duality for multi-step reachability on general `T ≃ V`: `D ↦ D.symm` exchanges
`PosOfLabelReachable` and `SlidingReachable`. -/
theorem posOfLabelReachable_iff_slidingReachable_symm {G : SimpleGraph V} {blank : T}
    {D₁ D₂ : T ≃ V} :
    G.PosOfLabelReachable blank D₁ D₂ ↔ G.SlidingReachable blank D₁.symm D₂.symm := by
  constructor
  · intro h
    rw [posOfLabelReachable_iff_reflTransGen] at h
    rw [slidingReachable_iff_reflTransGen]
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (isPosOfLabelStep_iff_isSlidingStep_symm.mp hstep)
  · intro h
    simpa only [Equiv.symm_symm] using posOfLabelReachable_symm_of_slidingReachable h

/-- Inversion duality for multi-step reachability on `Equiv.Perm V`: `τ ↦ τ⁻¹` exchanges
`PosOfLabelReachable` and `SlidingReachable`. -/
theorem posOfLabelReachable_iff_slidingReachable_inv {G : SimpleGraph V} {blank : V}
    {τ₁ τ₂ : Equiv.Perm V} :
    G.PosOfLabelReachable blank τ₁ τ₂ ↔ G.SlidingReachable blank τ₁⁻¹ τ₂⁻¹ :=
  posOfLabelReachable_iff_slidingReachable_symm

end PosOfLabelDuality

end SimpleGraph
