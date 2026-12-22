module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Intervals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perfect Edge-Magic Graphs, Symmetry, and Isomorphism Invariance

Perfect edge-magic and perfect super edge-magic graphs, nesting inclusions among valence candidate
sets, intervals, and realized valence sets, reflection symmetries induced by complementary
labelings, and graph isomorphism invariance of López, Muntaner-Batle, and Rius-Font (2012, 2014),
proved under standard Lean axioms.

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` carriers with `[Fintype V]` and no extra decidability typeclasses on public
signatures.

## Main declarations

- **Perfect edge-magic and perfect super edge-magic graphs**:
  `SimpleGraph.IsPerfectSuperEdgeMagic`, `SimpleGraph.IsPerfectEdgeMagic`,
  `SimpleGraph.isPerfectSuperEdgeMagic_iff_forall_mem_interval`,
  `SimpleGraph.isPerfectEdgeMagic_iff_forall_mem_interval`.
- **Nesting inclusions**:
  `SimpleGraph.superEdgeMagicValenceCandidates_subset_edgeMagicValenceCandidates`
  ($S_G \subseteq T_G$),
  `SimpleGraph.superEdgeMagicInterval_subset_edgeMagicInterval` ($I_G \subseteq \lambda_G$),
  `SimpleGraph.superEdgeMagicValences_subset_edgeMagicValences` ($\sigma_G \subseteq \tau_G$).
- **Reflection symmetries**:
  `SimpleGraph.sub_mem_superEdgeMagicValenceCandidates`,
  `SimpleGraph.sub_mem_superEdgeMagicValenceCandidates_iff`,
  `SimpleGraph.sub_mem_edgeMagicValenceCandidates`,
  `SimpleGraph.sub_mem_edgeMagicValenceCandidates_iff`,
  `SimpleGraph.sub_mem_superEdgeMagicInterval_iff`,
  `SimpleGraph.sub_mem_edgeMagicInterval_iff`,
  `SimpleGraph.sub_mem_superEdgeMagicValences`,
  `SimpleGraph.sub_mem_superEdgeMagicValences_iff`,
  `SimpleGraph.sub_mem_edgeMagicValences`,
  `SimpleGraph.sub_mem_edgeMagicValences_iff`.
- **Isomorphism invariance**:
  `SimpleGraph.Iso.superEdgeMagicValenceCandidates_eq`,
  `SimpleGraph.Iso.edgeMagicValenceCandidates_eq`,
  `SimpleGraph.Iso.superEdgeMagicInterval_eq`,
  `SimpleGraph.Iso.edgeMagicInterval_eq`,
  `SimpleGraph.Iso.superEdgeMagicValences_eq`,
  `SimpleGraph.Iso.edgeMagicValences_eq`,
  `SimpleGraph.Iso.isPerfectSuperEdgeMagic_iff`,
  `SimpleGraph.Iso.isPerfectEdgeMagic_iff`.

## References

* Yukio Takahashi, Francesc A. Muntaner-Batle, Rikio Ichishima, *Some results concerning the
  valences of (super) edge-magic graphs*, arXiv:2306.15986 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Perfect Super Edge-Magic and Perfect Edge-Magic Graphs -/

section PerfectDefs

variable {V : Type*} {G : SimpleGraph V}

/-- A finite simple graph $G$ is **perfect super edge-magic** if $E(G) \neq \emptyset$, $G$ is
super edge-magic, and its realized super edge-magic valence set $\sigma_G$ fills the entire super
edge-magic interval $I_G$. -/
def IsPerfectSuperEdgeMagic (G : SimpleGraph V) [Fintype V] : Prop :=
  G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagic ∧ G.superEdgeMagicValences = G.superEdgeMagicInterval

/-- A finite simple graph $G$ is **perfect edge-magic** if $E(G) \neq \emptyset$, $G$ is
edge-magic, and its realized edge-magic valence set $\tau_G$ fills the entire edge-magic interval
$\lambda_G$. -/
def IsPerfectEdgeMagic (G : SimpleGraph V) [Fintype V] : Prop :=
  G.edgeSet.Nonempty ∧ G.IsEdgeMagic ∧ G.edgeMagicValences = G.edgeMagicInterval

lemma isPerfectSuperEdgeMagic_def (G : SimpleGraph V) [Fintype V] :
    G.IsPerfectSuperEdgeMagic =
      (G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagic ∧
        G.superEdgeMagicValences = G.superEdgeMagicInterval) := by
  rfl

lemma isPerfectEdgeMagic_def (G : SimpleGraph V) [Fintype V] :
    G.IsPerfectEdgeMagic =
      (G.edgeSet.Nonempty ∧ G.IsEdgeMagic ∧ G.edgeMagicValences = G.edgeMagicInterval) := by
  rfl

@[simp, grind =]
lemma isPerfectSuperEdgeMagic_iff [Fintype V] :
    G.IsPerfectSuperEdgeMagic ↔
      G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagic ∧
        G.superEdgeMagicValences = G.superEdgeMagicInterval := by
  rfl

@[simp, grind =]
lemma isPerfectEdgeMagic_iff [Fintype V] :
    G.IsPerfectEdgeMagic ↔
      G.edgeSet.Nonempty ∧ G.IsEdgeMagic ∧ G.edgeMagicValences = G.edgeMagicInterval := by
  rfl

lemma IsPerfectSuperEdgeMagic.nonempty_edgeSet [Fintype V]
    (hG : G.IsPerfectSuperEdgeMagic) : G.edgeSet.Nonempty := by
  exact hG.1

lemma IsPerfectSuperEdgeMagic.isSuperEdgeMagic [Fintype V]
    (hG : G.IsPerfectSuperEdgeMagic) : G.IsSuperEdgeMagic := by
  exact hG.2.1

lemma IsPerfectSuperEdgeMagic.valences_eq_interval [Fintype V]
    (hG : G.IsPerfectSuperEdgeMagic) :
    G.superEdgeMagicValences = G.superEdgeMagicInterval := by
  exact hG.2.2

lemma IsPerfectEdgeMagic.nonempty_edgeSet [Fintype V]
    (hG : G.IsPerfectEdgeMagic) : G.edgeSet.Nonempty := by
  exact hG.1

lemma IsPerfectEdgeMagic.isEdgeMagic [Fintype V]
    (hG : G.IsPerfectEdgeMagic) : G.IsEdgeMagic := by
  exact hG.2.1

lemma IsPerfectEdgeMagic.valences_eq_interval [Fintype V]
    (hG : G.IsPerfectEdgeMagic) : G.edgeMagicValences = G.edgeMagicInterval := by
  exact hG.2.2

/-- A finite simple graph `G` is perfect super edge-magic if and only if `G` has at least one
edge, `G` is super edge-magic, and every integer in `G.superEdgeMagicInterval` is realized as the
valence of a super edge-magic labeling of `G`. -/
theorem isPerfectSuperEdgeMagic_iff_forall_mem_interval [Fintype V] :
    G.IsPerfectSuperEdgeMagic ↔
      G.edgeSet.Nonempty ∧ G.IsSuperEdgeMagic ∧
        ∀ k ∈ G.superEdgeMagicInterval, ∃ f, G.IsSuperEdgeMagicLabeling f k := by
  rw [isPerfectSuperEdgeMagic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun heq k hk ↦ ?_, fun hall ↦ ?_⟩
  · exact ((G.mem_superEdgeMagicValences_iff k).mp (heq.symm ▸ hk)).2
  · exact Set.Subset.antisymm G.superEdgeMagicValences_subset_superEdgeMagicInterval
      fun k hk ↦ (G.mem_superEdgeMagicValences_iff k).mpr ⟨hk, hall k hk⟩

/-- A finite simple graph `G` is perfect edge-magic if and only if `G` has at least one edge, `G`
is edge-magic, and every integer in `G.edgeMagicInterval` is realized as the valence of an
edge-magic labeling of `G`. -/
theorem isPerfectEdgeMagic_iff_forall_mem_interval [Fintype V] :
    G.IsPerfectEdgeMagic ↔
      G.edgeSet.Nonempty ∧ G.IsEdgeMagic ∧
        ∀ k ∈ G.edgeMagicInterval, ∃ f, G.IsEdgeMagicLabeling f k := by
  rw [isPerfectEdgeMagic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun heq k hk ↦ ?_, fun hall ↦ ?_⟩
  · exact ((G.mem_edgeMagicValences_iff k).mp (heq.symm ▸ hk)).2
  · exact Set.Subset.antisymm G.edgeMagicValences_subset_edgeMagicInterval
      fun k hk ↦ (G.mem_edgeMagicValences_iff k).mpr ⟨hk, hall k hk⟩

end PerfectDefs

/-! ### 2. Nesting and Reflection Symmetry -/

section NestingAndSymmetry

variable {V : Type*} {G : SimpleGraph V}

/-- Every super edge-magic rational valence candidate is also an edge-magic rational valence
candidate: $S_G \subseteq T_G$. -/
theorem superEdgeMagicValenceCandidates_subset_edgeMagicValenceCandidates [Fintype V] :
    G.superEdgeMagicValenceCandidates ⊆ G.edgeMagicValenceCandidates := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  intro r hr
  rw [mem_superEdgeMagicValenceCandidates_iff] at hr
  rw [mem_edgeMagicValenceCandidates_iff]
  rcases hr with ⟨hne, g, hg, rfl⟩
  let eEdge : G.edgeSet ≃ Fin G.edgeSet.ncard :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let g' : V ⊕ G.edgeSet → ℕ := Sum.elim g (fun e ↦ Fintype.card V + 1 + (eEdge e).val)
  have hbij_e : Set.BijOn (fun e : G.edgeSet ↦ Fintype.card V + 1 + (eEdge e).val) Set.univ
      (Set.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard)) := by
    refine ⟨fun e _ ↦ ⟨by dsimp only; omega, by have := (eEdge e).isLt; dsimp only; omega⟩,
      fun e₁ _ e₂ _ h ↦ eEdge.injective (Fin.ext (by dsimp only at h; omega)),
      fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    refine ⟨eEdge.symm ⟨y - (Fintype.card V + 1), by omega⟩, trivial, ?_⟩
    dsimp only; simp only [Equiv.apply_symm_apply]; omega
  have hbij : Set.BijOn g' Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) := by
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro (v | e) _
      · have hv1 := (hg.mapsTo (x := v) trivial).1
        have hv2 := (hg.mapsTo (x := v) trivial).2
        change 1 ≤ g v ∧ g v ≤ Fintype.card V + G.edgeSet.ncard
        omega
      · have he1 : Fintype.card V + 1 ≤ Fintype.card V + 1 + (eEdge e).val :=
          (hbij_e.mapsTo (x := e) trivial).1
        have he2 : Fintype.card V + 1 + (eEdge e).val ≤ Fintype.card V + G.edgeSet.ncard :=
          (hbij_e.mapsTo (x := e) trivial).2
        change 1 ≤ Fintype.card V + 1 + (eEdge e).val ∧
          Fintype.card V + 1 + (eEdge e).val ≤ Fintype.card V + G.edgeSet.ncard
        omega
    · rintro (v₁ | e₁) _ (v₂ | e₂) _ h
      · exact congrArg Sum.inl (hg.injOn trivial trivial h)
      · have hv := (hg.mapsTo (x := v₁) trivial).2
        have he : Fintype.card V + 1 ≤ Fintype.card V + 1 + (eEdge e₂).val :=
          (hbij_e.mapsTo (x := e₂) trivial).1
        change g v₁ = Fintype.card V + 1 + (eEdge e₂).val at h; omega
      · have he : Fintype.card V + 1 ≤ Fintype.card V + 1 + (eEdge e₁).val :=
          (hbij_e.mapsTo (x := e₁) trivial).1
        have hv := (hg.mapsTo (x := v₂) trivial).2
        change Fintype.card V + 1 + (eEdge e₁).val = g v₂ at h; omega
      · exact congrArg Sum.inr (hbij_e.injOn trivial trivial h)
    · by_cases hle : y ≤ Fintype.card V
      · obtain ⟨v, _, hv⟩ := hg.2.2 ⟨hy1, hle⟩; exact ⟨.inl v, trivial, hv⟩
      · obtain ⟨e, _, he⟩ := hbij_e.2.2 ⟨by omega, hy2⟩; exact ⟨.inr e, trivial, he⟩
  have hesum : G.edgeLabelSum g' =
      ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i := by
    rw [G.edgeLabelSum_eq_sum]
    refine Finset.sum_bij (fun e _ ↦ Fintype.card V + 1 + (eEdge e).val)
      (fun e _ ↦ Finset.mem_Icc.mpr (hbij_e.mapsTo trivial))
      (fun e₁ _ e₂ _ h ↦ hbij_e.injOn trivial trivial h)
      (fun y hy ↦ let ⟨e, _, he⟩ := hbij_e.2.2 (Finset.mem_Icc.mp hy); ⟨e, Finset.mem_univ e, he⟩)
      (fun _ _ ↦ rfl)
  refine ⟨hne, g', hbij, ?_⟩
  simp only [g', Sum.elim_inl, hesum]

/-- The super edge-magic interval is contained in the edge-magic interval:
$I_G \subseteq \lambda_G$. -/
theorem superEdgeMagicInterval_subset_edgeMagicInterval [Fintype V] :
    G.superEdgeMagicInterval ⊆ G.edgeMagicInterval := by
  intro k hk
  rw [mem_superEdgeMagicInterval_iff] at hk
  rw [mem_edgeMagicInterval_iff]
  rcases hk with ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
  exact ⟨⟨r₁, G.superEdgeMagicValenceCandidates_subset_edgeMagicValenceCandidates hr₁, h₁⟩,
    ⟨r₂, G.superEdgeMagicValenceCandidates_subset_edgeMagicValenceCandidates hr₂, h₂⟩⟩

/-- The realized super edge-magic valence set is contained in the realized edge-magic valence set:
$\sigma_G \subseteq \tau_G$. -/
theorem superEdgeMagicValences_subset_edgeMagicValences [Fintype V] :
    G.superEdgeMagicValences ⊆ G.edgeMagicValences := by
  intro k hk
  rw [mem_superEdgeMagicValences_iff] at hk
  rw [mem_edgeMagicValences_iff]
  rcases hk with ⟨hkI, f, hf⟩
  exact ⟨G.superEdgeMagicInterval_subset_edgeMagicInterval hkI, f, hf.toIsEdgeMagicLabeling⟩

private lemma bijOn_Icc_one_sub {α : Type*} {g : α → ℕ} {m : ℕ}
    (hg : Set.BijOn g Set.univ (Set.Icc 1 m)) :
    Set.BijOn (fun x ↦ m + 1 - g x) Set.univ (Set.Icc 1 m) := by
  refine ⟨fun x _ ↦ ?_, fun x _ y _ h ↦ ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
  · have := (hg.mapsTo (x := x) trivial).1; have := (hg.mapsTo (x := x) trivial).2
    dsimp only; exact ⟨by omega, by omega⟩
  · have := (hg.mapsTo (x := x) trivial).2; have := (hg.mapsTo (x := y) trivial).2
    dsimp only at h; exact hg.injOn trivial trivial (by omega)
  · obtain ⟨x, _, hx⟩ := hg.2.2 (show m + 1 - y ∈ Set.Icc 1 m from ⟨by omega, by omega⟩)
    exact ⟨x, trivial, by dsimp only; omega⟩

/-- Reflection symmetry of $S_G$: $4|V| + |E| + 3 - r \in S_G$ whenever $r \in S_G$. -/
theorem sub_mem_superEdgeMagicValenceCandidates [Fintype V] {r : ℚ}
    (hr : r ∈ G.superEdgeMagicValenceCandidates) :
    (4 * Fintype.card V + G.edgeSet.ncard + 3 : ℚ) - r ∈ G.superEdgeMagicValenceCandidates := by
  rw [mem_superEdgeMagicValenceCandidates_iff] at hr ⊢
  rcases hr with ⟨hne, g, hg, rfl⟩
  let p := Fintype.card V
  let q := G.edgeSet.ncard
  let g' : V → ℕ := fun v ↦ p + 1 - g v
  refine ⟨hne, g', bijOn_Icc_one_sub hg, ?_⟩
  have hq : (0 : ℚ) < q := by exact_mod_cast hne.ncard_pos (Set.toFinite _)
  have hdeg := G.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet
  have hIcc : 2 * ∑ i ∈ Finset.Icc (p + 1) (p + q), i = q * (2 * p + q + 1) := by
    clear hne hq hg
    induction q with
    | zero => simp
    | succ q' ih =>
      have hsplit : Finset.Icc (p + 1) (p + (q' + 1)) =
          insert (p + q' + 1) (Finset.Icc (p + 1) (p + q')) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : p + q' + 1 ∉ Finset.Icc (p + 1) (p + q') := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
      ring
  have hnat : (∑ u : V, (G.neighborSet u).ncard * g' u + ∑ i ∈ Finset.Icc (p + 1) (p + q), i) +
      (∑ u : V, (G.neighborSet u).ncard * g u + ∑ i ∈ Finset.Icc (p + 1) (p + q), i) =
      q * (4 * p + q + 3) := by
    have hpair : ∑ u : V, (G.neighborSet u).ncard * g' u +
        ∑ u : V, (G.neighborSet u).ncard * g u = 2 * q * (p + 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u : V, ((G.neighborSet u).ncard * g' u + (G.neighborSet u).ncard * g u)
          = ∑ u : V, (G.neighborSet u).ncard * (p + 1) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              have := (hg.mapsTo (x := u) trivial).2
              change (G.neighborSet u).ncard * (p + 1 - g u) +
                (G.neighborSet u).ncard * g u = _
              rw [← mul_add, Nat.sub_add_cancel (by omega)]
        _ = (∑ u : V, (G.neighborSet u).ncard) * (p + 1) := by rw [← Finset.sum_mul]
        _ = 2 * q * (p + 1) := by rw [hdeg]
    calc _ = (∑ u : V, (G.neighborSet u).ncard * g' u +
              ∑ u : V, (G.neighborSet u).ncard * g u) +
            2 * ∑ i ∈ Finset.Icc (p + 1) (p + q), i := by ring
      _ = 2 * q * (p + 1) + q * (2 * p + q + 1) := by rw [hpair, hIcc]
      _ = q * (4 * p + q + 3) := by ring
  have hqrat := congrArg (Nat.cast (R := ℚ)) hnat
  dsimp only [p, q] at hqrat hq ⊢
  field_simp [ne_of_gt hq]
  push_cast at hqrat ⊢
  linarith

/-- Reflection invariance equivalence for $S_G$ under $r \mapsto 4|V| + |E| + 3 - r$. -/
theorem sub_mem_superEdgeMagicValenceCandidates_iff [Fintype V] (r : ℚ) :
    (4 * Fintype.card V + G.edgeSet.ncard + 3 : ℚ) - r ∈ G.superEdgeMagicValenceCandidates ↔
      r ∈ G.superEdgeMagicValenceCandidates :=
  ⟨fun h ↦ by simpa using G.sub_mem_superEdgeMagicValenceCandidates h,
    G.sub_mem_superEdgeMagicValenceCandidates⟩

/-- Reflection symmetry of $T_G$: $3(|V| + |E| + 1) - r \in T_G$ whenever $r \in T_G$. -/
theorem sub_mem_edgeMagicValenceCandidates [Fintype V] {r : ℚ}
    (hr : r ∈ G.edgeMagicValenceCandidates) :
    (3 * (Fintype.card V + G.edgeSet.ncard + 1) : ℚ) - r ∈ G.edgeMagicValenceCandidates := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [mem_edgeMagicValenceCandidates_iff] at hr ⊢
  rcases hr with ⟨hne, g, hg, rfl⟩
  let p := Fintype.card V
  let q := G.edgeSet.ncard
  let g' : V ⊕ G.edgeSet → ℕ := fun x ↦ p + q + 1 - g x
  refine ⟨hne, g', bijOn_Icc_one_sub hg, ?_⟩
  have hq : (0 : ℚ) < q := by exact_mod_cast hne.ncard_pos (Set.toFinite _)
  have hdeg := G.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet
  have hcard : Fintype.card G.edgeSet = q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hesum : G.edgeLabelSum g' + G.edgeLabelSum g = q * (p + q + 1) := by
    rw [G.edgeLabelSum_eq_sum, G.edgeLabelSum_eq_sum, ← Finset.sum_add_distrib]
    calc ∑ e : G.edgeSet, (g' (.inr e) + g (.inr e))
        = ∑ _e : G.edgeSet, (p + q + 1) := by
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have := (hg.mapsTo (x := .inr e) trivial).2
            change (p + q + 1 - g (.inr e)) + g (.inr e) = _
            omega
      _ = q * (p + q + 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]
  have hvsum : ∑ u : V, (G.neighborSet u).ncard * g' (.inl u) +
      ∑ u : V, (G.neighborSet u).ncard * g (.inl u) = 2 * q * (p + q + 1) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ u : V, ((G.neighborSet u).ncard * g' (.inl u) + (G.neighborSet u).ncard * g (.inl u))
        = ∑ u : V, (G.neighborSet u).ncard * (p + q + 1) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have := (hg.mapsTo (x := .inl u) trivial).2
            change (G.neighborSet u).ncard * (p + q + 1 - g (.inl u)) +
              (G.neighborSet u).ncard * g (.inl u) = _
            rw [← mul_add, Nat.sub_add_cancel (by omega)]
      _ = (∑ u : V, (G.neighborSet u).ncard) * (p + q + 1) := by rw [← Finset.sum_mul]
      _ = 2 * q * (p + q + 1) := by rw [hdeg]
  have hnat : (∑ u : V, (G.neighborSet u).ncard * g' (.inl u) + G.edgeLabelSum g') +
      (∑ u : V, (G.neighborSet u).ncard * g (.inl u) + G.edgeLabelSum g) =
      q * (3 * (p + q + 1)) := by
    calc _ = (∑ u : V, (G.neighborSet u).ncard * g' (.inl u) +
              ∑ u : V, (G.neighborSet u).ncard * g (.inl u)) +
            (G.edgeLabelSum g' + G.edgeLabelSum g) := by ring
      _ = 2 * q * (p + q + 1) + q * (p + q + 1) := by rw [hvsum, hesum]
      _ = q * (3 * (p + q + 1)) := by ring
  have hqrat := congrArg (Nat.cast (R := ℚ)) hnat
  dsimp only [p, q] at hqrat hq ⊢
  field_simp [ne_of_gt hq]
  push_cast at hqrat ⊢
  linarith

/-- Reflection invariance equivalence for $T_G$ under $r \mapsto 3(|V| + |E| + 1) - r$. -/
theorem sub_mem_edgeMagicValenceCandidates_iff [Fintype V] (r : ℚ) :
    (3 * (Fintype.card V + G.edgeSet.ncard + 1) : ℚ) - r ∈ G.edgeMagicValenceCandidates ↔
      r ∈ G.edgeMagicValenceCandidates :=
  ⟨fun h ↦ by simpa using G.sub_mem_edgeMagicValenceCandidates h,
    G.sub_mem_edgeMagicValenceCandidates⟩

/-- Reflection symmetry of $I_G$: for `k ≤ 4 * |V| + |E| + 3`,
`4 * |V| + |E| + 3 - k ∈ I_G ↔ k ∈ I_G`. -/
theorem sub_mem_superEdgeMagicInterval_iff [Fintype V] {k : ℕ}
    (hk : k ≤ 4 * Fintype.card V + G.edgeSet.ncard + 3) :
    4 * Fintype.card V + G.edgeSet.ncard + 3 - k ∈ G.superEdgeMagicInterval ↔
      k ∈ G.superEdgeMagicInterval := by
  rw [mem_superEdgeMagicInterval_iff, mem_superEdgeMagicInterval_iff]
  let C : ℕ := 4 * Fintype.card V + G.edgeSet.ncard + 3
  have hC : ((C - k : ℕ) : ℚ) = (C : ℚ) - (k : ℚ) := by rw [Nat.cast_sub hk]
  have hsub : ∀ {r : ℚ}, r ∈ G.superEdgeMagicValenceCandidates →
      (C : ℚ) - r ∈ G.superEdgeMagicValenceCandidates :=
    fun hr ↦ by simpa [C] using G.sub_mem_superEdgeMagicValenceCandidates hr
  constructor
  · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    rw [hC] at h₁ h₂
    exact ⟨⟨(C : ℚ) - r₂, hsub hr₂, by linarith⟩, ⟨(C : ℚ) - r₁, hsub hr₁, by linarith⟩⟩
  · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    refine ⟨⟨(C : ℚ) - r₂, hsub hr₂, ?_⟩, ⟨(C : ℚ) - r₁, hsub hr₁, ?_⟩⟩ <;>
    · rw [hC]; linarith

/-- Reflection symmetry of $\lambda_G$: for `k ≤ 3 * (|V| + |E| + 1)`,
`3 * (|V| + |E| + 1) - k ∈ λ_G ↔ k ∈ λ_G`. -/
theorem sub_mem_edgeMagicInterval_iff [Fintype V] {k : ℕ}
    (hk : k ≤ 3 * (Fintype.card V + G.edgeSet.ncard + 1)) :
    3 * (Fintype.card V + G.edgeSet.ncard + 1) - k ∈ G.edgeMagicInterval ↔
      k ∈ G.edgeMagicInterval := by
  rw [mem_edgeMagicInterval_iff, mem_edgeMagicInterval_iff]
  let C : ℕ := 3 * (Fintype.card V + G.edgeSet.ncard + 1)
  have hC : ((C - k : ℕ) : ℚ) = (C : ℚ) - (k : ℚ) := by rw [Nat.cast_sub hk]
  have hsub : ∀ {r : ℚ}, r ∈ G.edgeMagicValenceCandidates →
      (C : ℚ) - r ∈ G.edgeMagicValenceCandidates :=
    fun hr ↦ by simpa [C] using G.sub_mem_edgeMagicValenceCandidates hr
  constructor
  · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    rw [hC] at h₁ h₂
    exact ⟨⟨(C : ℚ) - r₂, hsub hr₂, by linarith⟩, ⟨(C : ℚ) - r₁, hsub hr₁, by linarith⟩⟩
  · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    refine ⟨⟨(C : ℚ) - r₂, hsub hr₂, ?_⟩, ⟨(C : ℚ) - r₁, hsub hr₁, ?_⟩⟩ <;>
    · rw [hC]; linarith

/-- Reflection symmetry of $\sigma_G$: for every $k \in \sigma_G$,
$4|V| + |E| + 3 - k \in \sigma_G$. -/
theorem sub_mem_superEdgeMagicValences [Fintype V] {k : ℕ}
    (hk : k ∈ G.superEdgeMagicValences) :
    4 * Fintype.card V + G.edgeSet.ncard + 3 - k ∈ G.superEdgeMagicValences := by
  rw [mem_superEdgeMagicValences_iff] at hk
  rcases hk with ⟨hkI, f, hf⟩
  rw [mem_superEdgeMagicInterval_iff] at hkI
  rcases hkI with ⟨⟨r₁, hr₁, _⟩, _⟩
  have hne : G.edgeSet.Nonempty := ((G.mem_superEdgeMagicValenceCandidates_iff r₁).mp hr₁).1
  exact (hf.compl hne).valence_mem_valences hne

/-- Reflection invariance equivalence for $\sigma_G$: for `k ≤ 4 * |V| + |E| + 3`,
`4 * |V| + |E| + 3 - k ∈ σ_G ↔ k ∈ σ_G`. -/
theorem sub_mem_superEdgeMagicValences_iff [Fintype V] {k : ℕ}
    (hk : k ≤ 4 * Fintype.card V + G.edgeSet.ncard + 3) :
    4 * Fintype.card V + G.edgeSet.ncard + 3 - k ∈ G.superEdgeMagicValences ↔
      k ∈ G.superEdgeMagicValences := by
  refine ⟨fun h ↦ ?_, G.sub_mem_superEdgeMagicValences⟩
  have h' := G.sub_mem_superEdgeMagicValences h
  rwa [Nat.sub_sub_self hk] at h'

/-- Reflection symmetry of $\tau_G$: for every $k \in \tau_G$,
$3(|V| + |E| + 1) - k \in \tau_G$. -/
theorem sub_mem_edgeMagicValences [Fintype V] {k : ℕ}
    (hk : k ∈ G.edgeMagicValences) :
    3 * (Fintype.card V + G.edgeSet.ncard + 1) - k ∈ G.edgeMagicValences := by
  rw [mem_edgeMagicValences_iff] at hk
  rcases hk with ⟨hkI, f, hf⟩
  rw [mem_edgeMagicInterval_iff] at hkI
  rcases hkI with ⟨⟨r₁, hr₁, _⟩, _⟩
  have hne : G.edgeSet.Nonempty := ((G.mem_edgeMagicValenceCandidates_iff r₁).mp hr₁).1
  exact (hf.compl hne).valence_mem_valences hne

/-- Reflection invariance equivalence for $\tau_G$: for `k ≤ 3 * (|V| + |E| + 1)`,
`3 * (|V| + |E| + 1) - k ∈ τ_G ↔ k ∈ τ_G`. -/
theorem sub_mem_edgeMagicValences_iff [Fintype V] {k : ℕ}
    (hk : k ≤ 3 * (Fintype.card V + G.edgeSet.ncard + 1)) :
    3 * (Fintype.card V + G.edgeSet.ncard + 1) - k ∈ G.edgeMagicValences ↔
      k ∈ G.edgeMagicValences := by
  refine ⟨fun h ↦ ?_, G.sub_mem_edgeMagicValences⟩
  have h' := G.sub_mem_edgeMagicValences h
  rwa [Nat.sub_sub_self hk] at h'

end NestingAndSymmetry

/-! ### 3. Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma Iso.ncard_neighborSet_eq (φ : G ≃g H) (u : V) :
    (G.neighborSet u).ncard = (H.neighborSet (φ u)).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (φ.mapNeighborSet u)

private lemma Iso.edgeSet_ncard_eq (φ : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr φ.mapEdgeSet

private lemma Iso.edgeSet_nonempty_iff (φ : G ≃g H) :
    G.edgeSet.Nonempty ↔ H.edgeSet.Nonempty := by
  constructor <;> rintro ⟨e, he⟩
  · exact ⟨φ.mapEdgeSet ⟨e, he⟩, (φ.mapEdgeSet ⟨e, he⟩).property⟩
  · exact ⟨φ.symm.mapEdgeSet ⟨e, he⟩, (φ.symm.mapEdgeSet ⟨e, he⟩).property⟩

/-- Graph isomorphisms preserve the super edge-magic candidate set $S_G$. -/
theorem Iso.superEdgeMagicValenceCandidates_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.superEdgeMagicValenceCandidates = H.superEdgeMagicValenceCandidates := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hecard : G.edgeSet.ncard = H.edgeSet.ncard := φ.edgeSet_ncard_eq
  ext r
  simp only [mem_superEdgeMagicValenceCandidates_iff]
  constructor
  · rintro ⟨hne, g, hg, rfl⟩
    refine ⟨φ.edgeSet_nonempty_iff.mp hne, g ∘ φ.symm, ?_, ?_⟩
    · simpa [hcard] using hg.comp φ.symm.toEquiv.bijective.bijOn_univ
    · rw [hcard, hecard]
      congr 2
      have := Fintype.sum_equiv φ.toEquiv (fun u ↦ (G.neighborSet u).ncard * g u)
        (fun w ↦ (H.neighborSet w).ncard * (g ∘ φ.symm) w) fun u ↦ by
          simp [φ.ncard_neighborSet_eq u]
      rw [this]
  · rintro ⟨hne, g, hg, rfl⟩
    refine ⟨φ.edgeSet_nonempty_iff.mpr hne, g ∘ φ, ?_, ?_⟩
    · simpa [hcard] using hg.comp φ.toEquiv.bijective.bijOn_univ
    · rw [hcard, hecard]
      congr 2
      have := Fintype.sum_equiv φ.symm.toEquiv (fun w ↦ (H.neighborSet w).ncard * g w)
        (fun u ↦ (G.neighborSet u).ncard * (g ∘ φ) u) fun w ↦ by
          simp [φ.symm.ncard_neighborSet_eq w]
      rw [this]

/-- Graph isomorphisms preserve the edge-magic candidate set $T_G$. -/
theorem Iso.edgeMagicValenceCandidates_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.edgeMagicValenceCandidates = H.edgeMagicValenceCandidates := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hecard : G.edgeSet.ncard = H.edgeSet.ncard := φ.edgeSet_ncard_eq
  let eSum : V ⊕ G.edgeSet ≃ W ⊕ H.edgeSet := φ.toEquiv.sumCongr φ.mapEdgeSet
  ext r
  simp only [mem_edgeMagicValenceCandidates_iff]
  constructor
  · rintro ⟨hne, g, hg, rfl⟩
    refine ⟨φ.edgeSet_nonempty_iff.mp hne, g ∘ eSum.symm, ?_, ?_⟩
    · simpa [hcard, hecard] using hg.comp eSum.symm.bijective.bijOn_univ
    · have hsum_v : ∑ u : V, (G.neighborSet u).ncard * g (.inl u) =
          ∑ w : W, (H.neighborSet w).ncard * (g ∘ eSum.symm) (.inl w) :=
        Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ by
          rw [φ.ncard_neighborSet_eq u]
          change (H.neighborSet (φ u)).ncard * g (.inl u) =
            (H.neighborSet (φ u)).ncard * g (eSum.symm (eSum (.inl u)))
          rw [eSum.symm_apply_apply]
      have hsum_e : G.edgeLabelSum g = H.edgeLabelSum (g ∘ eSum.symm) := by
        rw [← G.edgeLabelSum_comp_iso φ (g ∘ eSum.symm)]
        congr 1; funext x
        cases x with
        | inl u => exact congrArg g (eSum.symm_apply_apply (.inl u)).symm
        | inr e => exact congrArg g (eSum.symm_apply_apply (.inr e)).symm
      rw [hecard, hsum_v, hsum_e]
  · rintro ⟨hne, g, hg, rfl⟩
    refine ⟨φ.edgeSet_nonempty_iff.mpr hne, g ∘ eSum, ?_, ?_⟩
    · simpa [hcard, hecard] using hg.comp eSum.bijective.bijOn_univ
    · have hsum_v : ∑ w : W, (H.neighborSet w).ncard * g (.inl w) =
          ∑ u : V, (G.neighborSet u).ncard * (g ∘ eSum) (.inl u) :=
        Fintype.sum_equiv φ.symm.toEquiv _ _ fun w ↦ by
          rw [φ.symm.ncard_neighborSet_eq w]
          change (G.neighborSet (φ.symm w)).ncard * g (.inl w) =
            (G.neighborSet (φ.symm w)).ncard * g (eSum (eSum.symm (.inl w)))
          rw [eSum.apply_symm_apply]
      have hsum_e : H.edgeLabelSum g = G.edgeLabelSum (g ∘ eSum) := by
        rw [← G.edgeLabelSum_comp_iso φ g]
        rfl
      rw [hecard, hsum_v, hsum_e]

/-- Graph isomorphisms preserve the super edge-magic interval $I_G$. -/
theorem Iso.superEdgeMagicInterval_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.superEdgeMagicInterval = H.superEdgeMagicInterval := by
  rw [superEdgeMagicInterval_def, superEdgeMagicInterval_def,
    φ.superEdgeMagicValenceCandidates_eq]

/-- Graph isomorphisms preserve the edge-magic interval $\lambda_G$. -/
theorem Iso.edgeMagicInterval_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.edgeMagicInterval = H.edgeMagicInterval := by
  rw [edgeMagicInterval_def, edgeMagicInterval_def, φ.edgeMagicValenceCandidates_eq]

/-- Graph isomorphisms preserve the realized super edge-magic valence set $\sigma_G$. -/
theorem Iso.superEdgeMagicValences_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.superEdgeMagicValences = H.superEdgeMagicValences := by
  ext k
  simp only [mem_superEdgeMagicValences_iff, φ.superEdgeMagicInterval_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · exact ⟨f ∘ Sum.map φ.symm φ.symm.mapEdgeSet, φ.symm.isSuperEdgeMagicLabeling_comp hf⟩
  · exact ⟨f ∘ Sum.map φ φ.mapEdgeSet, φ.isSuperEdgeMagicLabeling_comp hf⟩

/-- Graph isomorphisms preserve the realized edge-magic valence set $\tau_G$. -/
theorem Iso.edgeMagicValences_eq [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.edgeMagicValences = H.edgeMagicValences := by
  ext k
  simp only [mem_edgeMagicValences_iff, φ.edgeMagicInterval_eq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · exact ⟨f ∘ Sum.map φ.symm φ.symm.mapEdgeSet, φ.symm.isEdgeMagicLabeling_comp hf⟩
  · exact ⟨f ∘ Sum.map φ φ.mapEdgeSet, φ.isEdgeMagicLabeling_comp hf⟩

/-- Being perfect super edge-magic is invariant under graph isomorphism. -/
theorem Iso.isPerfectSuperEdgeMagic_iff [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.IsPerfectSuperEdgeMagic ↔ H.IsPerfectSuperEdgeMagic := by
  rw [SimpleGraph.isPerfectSuperEdgeMagic_iff, SimpleGraph.isPerfectSuperEdgeMagic_iff,
    φ.edgeSet_nonempty_iff, φ.isSuperEdgeMagic_iff, φ.superEdgeMagicValences_eq,
    φ.superEdgeMagicInterval_eq]

/-- Being perfect edge-magic is invariant under graph isomorphism. -/
theorem Iso.isPerfectEdgeMagic_iff [Fintype V] [Fintype W] (φ : G ≃g H) :
    G.IsPerfectEdgeMagic ↔ H.IsPerfectEdgeMagic := by
  rw [SimpleGraph.isPerfectEdgeMagic_iff, SimpleGraph.isPerfectEdgeMagic_iff,
    φ.edgeSet_nonempty_iff, φ.isEdgeMagic_iff, φ.edgeMagicValences_eq, φ.edgeMagicInterval_eq]

end IsoInvariance

end SimpleGraph
