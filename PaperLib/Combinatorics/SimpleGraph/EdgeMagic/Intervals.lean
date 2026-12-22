module

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Edge-Magic Valence Identities, Candidate Sets, and Valence Intervals

Degree-weighted valence identities, rational candidate sets $S_G, T_G \subset \mathbb{Q}$, integer
valence intervals $I_G, \lambda_G$, and realized valence sets $\sigma_G, \tau_G$ of López,
Muntaner-Batle, and Rius-Font (2012, 2014), proved under standard Lean axioms.

All definitions and theorems are formulated universe-polymorphically on canonical Mathlib
`SimpleGraph V` carriers with `[Fintype V]` and no extra decidability typeclasses on public
signatures.

## Main declarations

- **Degree-weighted valence identities**: `SimpleGraph.edgeLabelSum`,
  `SimpleGraph.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet`,
  `IsEdgeMagicLabeling.ncard_edgeSet_mul_valence_eq`,
  `IsSuperEdgeMagicLabeling.edgeLabelSum_eq`,
  `IsSuperEdgeMagicLabeling.ncard_edgeSet_mul_valence_eq`.
- **Candidate sets, intervals, and realized valence sets**:
  `SimpleGraph.superEdgeMagicValenceCandidates` ($S_G$),
  `SimpleGraph.edgeMagicValenceCandidates` ($T_G$),
  `SimpleGraph.superEdgeMagicInterval` ($I_G$),
  `SimpleGraph.edgeMagicInterval` ($\lambda_G$),
  `SimpleGraph.superEdgeMagicValences` ($\sigma_G$),
  `SimpleGraph.edgeMagicValences` ($\tau_G$),
  `SimpleGraph.superEdgeMagicInterval_eq_Icc`, `SimpleGraph.edgeMagicInterval_eq_Icc`,
  `SimpleGraph.mem_superEdgeMagicValences_iff_exists`,
  `SimpleGraph.mem_edgeMagicValences_iff_exists`.

## References

* Yukio Takahashi, Francesc A. Muntaner-Batle, Rikio Ichishima, *Some results concerning the
  valences of (super) edge-magic graphs*, arXiv:2306.15986 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Degree-Weighted Valence Identities -/

section ValenceIdentities

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Total sum of the edge labels assigned by `f : V ⊕ G.edgeSet → ℕ` on a finite simple graph. -/
noncomputable def edgeLabelSum (G : SimpleGraph V) [Finite V] (f : V ⊕ G.edgeSet → ℕ) : ℕ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, f (.inr e)

lemma edgeLabelSum_def (G : SimpleGraph V) [Finite V] (f : V ⊕ G.edgeSet → ℕ) :
    G.edgeLabelSum f = ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, f (.inr e) := by
  rfl

lemma edgeLabelSum_eq_sum [Finite V] [Fintype G.edgeSet] (f : V ⊕ G.edgeSet → ℕ) :
    G.edgeLabelSum f = ∑ e : G.edgeSet, f (.inr e) := by
  classical
  rw [edgeLabelSum_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext e; simp

lemma edgeLabelSum_comp_iso [Finite V] [Finite W] (φ : G ≃g H) (f : W ⊕ H.edgeSet → ℕ) :
    G.edgeLabelSum (f ∘ Sum.map φ φ.mapEdgeSet) = H.edgeLabelSum f := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have : Fintype H.edgeSet := Fintype.ofFinite _
  rw [edgeLabelSum_eq_sum, edgeLabelSum_eq_sum]
  exact Fintype.sum_equiv φ.mapEdgeSet _ _ fun _ ↦ rfl

private lemma sum_dart_fst_eq_sum_ncard_neighborSet [Fintype V] [DecidableRel G.Adj]
    (f : V → ℕ) : ∑ d : G.Dart, f d.fst = ∑ u : V, (G.neighborSet u).ncard * f u := by
  classical
  have h1 : ∑ d : G.Dart, f d.fst = ∑ u : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u),
      f d.fst := by
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart ↦ d.fst) (fun d ↦ f d.fst)]
  rw [h1]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), f d.fst =
      (Finset.univ.filter (fun d : G.Dart ↦ d.fst = u)).card * f u := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
  rw [hconst, G.dart_fst_fiber_card_eq_degree u, G.ncard_neighborSet u]

private lemma sum_dart_snd_eq_sum_dart_fst [Fintype V] [DecidableRel G.Adj] (f : V → ℕ) :
    ∑ d : G.Dart, f d.snd = ∑ d : G.Dart, f d.fst :=
  Fintype.sum_equiv (Equiv.mk Dart.symm Dart.symm Dart.symm_symm Dart.symm_symm) _ _ fun _ ↦ rfl

private lemma sum_edgeSet_add_eq_sum_ncard_neighborSet_mul [Fintype V] [Fintype G.edgeSet]
    (f : V → ℕ) :
    ∑ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ Nat.add_comm _ _⟩ e.val =
      ∑ u : V, (G.neighborSet u).ncard * f u := by
  classical
  let eSum : Sym2 V → ℕ := Sym2.lift ⟨fun u v ↦ f u + f v, fun _ _ ↦ Nat.add_comm _ _⟩
  have hed : ∀ d : G.Dart, f d.fst + f d.snd = eSum d.edge := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have h2 : ∑ d : G.Dart, (f d.fst + f d.snd) =
      ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), eSum d.edge := by
    simp_rw [hed]
    rw [← Finset.sum_fiberwise Finset.univ (fun d : G.Dart ↦ d.edge) (fun d ↦ eSum d.edge)]
    refine (Finset.sum_subset (Finset.subset_univ G.edgeFinset) fun e _ he ↦ ?_).symm
    have hempty : Finset.univ.filter (fun d : G.Dart ↦ d.edge = e) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun d _ hd ↦ he (mem_edgeFinset.mpr (hd ▸ d.edge_mem))
    rw [hempty, Finset.sum_empty]
  have h3 : ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
      eSum d.edge = 2 * ∑ e : G.edgeSet, eSum e.val := by
    have hfib : ∀ e ∈ G.edgeFinset,
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), eSum d.edge = 2 * eSum e := by
      intro e he
      have hcard := G.dart_edge_fiber_card e (mem_edgeFinset.mp he)
      have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), eSum d.edge =
          (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card * eSum e := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      rw [hconst, hcard]
    calc ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), eSum d.edge
        = ∑ e ∈ G.edgeFinset, 2 * eSum e := Finset.sum_congr rfl hfib
      _ = 2 * ∑ e ∈ G.edgeFinset, eSum e := by rw [← Finset.mul_sum]
      _ = 2 * ∑ e : G.edgeSet, eSum e.val := by
          congr 1
          rw [← Finset.sum_subtype G.edgeFinset (fun _ ↦ mem_edgeFinset)]
  have hsum : ∑ d : G.Dart, (f d.fst + f d.snd) = 2 * ∑ u : V, (G.neighborSet u).ncard * f u := by
    rw [Finset.sum_add_distrib, sum_dart_snd_eq_sum_dart_fst,
      sum_dart_fst_eq_sum_ncard_neighborSet, two_mul]
  change ∑ e : G.edgeSet, eSum e.val = _
  omega

/-- Handshaking lemma without `[DecidableRel G.Adj]`: the sum of `(G.neighborSet u).ncard` equals
`2 * G.edgeSet.ncard`. -/
theorem sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet (G : SimpleGraph V) [Fintype V] :
    ∑ u : V, (G.neighborSet u).ncard = 2 * G.edgeSet.ncard := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ u : V, (G.neighborSet u).ncard = ∑ u : V, G.degree u :=
    Finset.sum_congr rfl fun u _ ↦ G.ncard_neighborSet u
  have hedge : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hdeg, hedge, h]

/-- **Degree-weighted valence identity for edge-magic labelings**:
`|E(G)| * k = ∑ u, deg(u) * f(u) + ∑ e, f(e)`. -/
theorem IsEdgeMagicLabeling.ncard_edgeSet_mul_valence_eq [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsEdgeMagicLabeling f k) :
    G.edgeSet.ncard * k =
      ∑ u : V, (G.neighborSet u).ncard * f (.inl u) + G.edgeLabelSum f := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [G.edgeLabelSum_eq_sum]
  have hcard : G.edgeSet.ncard = Fintype.card G.edgeSet := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum : ∑ e : G.edgeSet, (Sym2.lift ⟨fun u v ↦ f (.inl u) + f (.inl v),
      fun _ _ ↦ Nat.add_comm _ _⟩ e.val + f (.inr e)) = G.edgeSet.ncard * k := by
    have hconst : ∀ e : G.edgeSet, Sym2.lift ⟨fun u v ↦ f (.inl u) + f (.inl v),
        fun _ _ ↦ Nat.add_comm _ _⟩ e.val + f (.inr e) = k := fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v => exact hf.edge_sum (u := u) (v := v) he
    rw [Finset.sum_congr rfl fun e _ ↦ hconst e, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, hcard]
  rw [Finset.sum_add_distrib] at hsum
  have hdeg := sum_edgeSet_add_eq_sum_ncard_neighborSet_mul (G := G) (fun u ↦ f (.inl u))
  omega

/-- For any super edge-magic labeling, the sum of all edge labels equals
`∑ i ∈ [|V| + 1, |V| + |E|], i`. -/
theorem IsSuperEdgeMagicLabeling.edgeLabelSum_eq [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.edgeLabelSum f =
      ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [G.edgeLabelSum_eq_sum]
  have hbij := hf.bijOn_edge
  refine Finset.sum_bij (fun e _ ↦ f (.inr e)) (fun e _ ↦ ?_) (fun e₁ _ e₂ _ h ↦ ?_)
    (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · exact Finset.mem_Icc.mpr (hbij.mapsTo trivial)
  · exact hbij.injOn trivial trivial h
  · obtain ⟨e, _, he⟩ := hbij.2.2 (Finset.mem_Icc.mp hy)
    exact ⟨e, Finset.mem_univ e, he⟩

/-- **Degree-weighted valence identity for super edge-magic labelings**:
`|E(G)| * k = ∑ u, deg(u) * f(u) + ∑ i ∈ [|V| + 1, |V| + |E|], i`. -/
theorem IsSuperEdgeMagicLabeling.ncard_edgeSet_mul_valence_eq [Fintype V]
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    G.edgeSet.ncard * k = ∑ u : V, (G.neighborSet u).ncard * f (.inl u) +
      ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i := by
  rw [hf.toIsEdgeMagicLabeling.ncard_edgeSet_mul_valence_eq, hf.edgeLabelSum_eq]

end ValenceIdentities

/-! ### 2. Rational Candidate Sets, Valence Intervals, and Realized Sets -/

section Intervals

variable {V : Type*} {G : SimpleGraph V}

/-- The **super edge-magic rational candidate set** $S_G \subset \mathbb{Q}$ (empty when $G$ has
no edges). -/
noncomputable def superEdgeMagicValenceCandidates (G : SimpleGraph V) [Fintype V] : Set ℚ :=
  {r : ℚ | G.edgeSet.Nonempty ∧ ∃ g : V → ℕ, Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V)) ∧
    r = ((∑ u : V, (G.neighborSet u).ncard * g u +
      ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i : ℕ) : ℚ) /
      (G.edgeSet.ncard : ℚ)}

/-- The **edge-magic rational candidate set** $T_G \subset \mathbb{Q}$ (empty when $G$ has no
edges). -/
noncomputable def edgeMagicValenceCandidates (G : SimpleGraph V) [Fintype V] : Set ℚ :=
  {r : ℚ | G.edgeSet.Nonempty ∧ ∃ g : V ⊕ G.edgeSet → ℕ,
    Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
    r = ((∑ u : V, (G.neighborSet u).ncard * g (.inl u) + G.edgeLabelSum g : ℕ) : ℚ) /
      (G.edgeSet.ncard : ℚ)}

lemma superEdgeMagicValenceCandidates_def (G : SimpleGraph V) [Fintype V] :
    G.superEdgeMagicValenceCandidates =
      {r : ℚ | G.edgeSet.Nonempty ∧ ∃ g : V → ℕ,
        Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V)) ∧
        r = ((∑ u : V, (G.neighborSet u).ncard * g u +
          ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i : ℕ) : ℚ) /
          (G.edgeSet.ncard : ℚ)} := by
  rfl

lemma edgeMagicValenceCandidates_def (G : SimpleGraph V) [Fintype V] :
    G.edgeMagicValenceCandidates =
      {r : ℚ | G.edgeSet.Nonempty ∧ ∃ g : V ⊕ G.edgeSet → ℕ,
        Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
        r = ((∑ u : V, (G.neighborSet u).ncard * g (.inl u) + G.edgeLabelSum g : ℕ) : ℚ) /
          (G.edgeSet.ncard : ℚ)} := by
  rfl

@[simp, grind =]
lemma mem_superEdgeMagicValenceCandidates_iff [Fintype V] (r : ℚ) :
    r ∈ G.superEdgeMagicValenceCandidates ↔ G.edgeSet.Nonempty ∧ ∃ g : V → ℕ,
      Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V)) ∧
      r = ((∑ u : V, (G.neighborSet u).ncard * g u +
        ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i : ℕ) : ℚ) /
        (G.edgeSet.ncard : ℚ) := by
  rfl

@[simp, grind =]
lemma mem_edgeMagicValenceCandidates_iff [Fintype V] (r : ℚ) :
    r ∈ G.edgeMagicValenceCandidates ↔ G.edgeSet.Nonempty ∧ ∃ g : V ⊕ G.edgeSet → ℕ,
      Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card V + G.edgeSet.ncard)) ∧
      r = ((∑ u : V, (G.neighborSet u).ncard * g (.inl u) + G.edgeLabelSum g : ℕ) : ℚ) /
        (G.edgeSet.ncard : ℚ) := by
  rfl

lemma superEdgeMagicValenceCandidates_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.superEdgeMagicValenceCandidates = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hne, _⟩ ↦ hne.ne_empty he

lemma edgeMagicValenceCandidates_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.edgeMagicValenceCandidates = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hne, _⟩ ↦ hne.ne_empty he

lemma superEdgeMagicValenceCandidates_nonempty [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.superEdgeMagicValenceCandidates.Nonempty := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let g : V → ℕ := fun v ↦ (e v).val + 1
  refine ⟨_, hne, g, ⟨fun v _ ↦ ⟨Nat.succ_pos _, (e v).isLt⟩, fun v₁ _ v₂ _ h ↦ ?_,
    fun y ⟨hy1, hy2⟩ ↦ ?_⟩, rfl⟩
  · exact e.injective (Fin.ext (by dsimp [g] at h; omega))
  · refine ⟨e.symm ⟨y - 1, by omega⟩, trivial, ?_⟩
    dsimp [g]; simp only [Equiv.apply_symm_apply]; omega

lemma edgeMagicValenceCandidates_nonempty [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.edgeMagicValenceCandidates.Nonempty := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  have hcard : Fintype.card (V ⊕ G.edgeSet) = Fintype.card V + G.edgeSet.ncard := by
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := G.edgeSet), Nat.card_coe_set_eq]
  let e : V ⊕ G.edgeSet ≃ Fin (Fintype.card V + G.edgeSet.ncard) :=
    Fintype.equivFinOfCardEq hcard
  let g : V ⊕ G.edgeSet → ℕ := fun x ↦ (e x).val + 1
  refine ⟨_, hne, g, ⟨fun x _ ↦ ⟨Nat.succ_pos _, (e x).isLt⟩, fun x₁ _ x₂ _ h ↦ ?_,
    fun y ⟨hy1, hy2⟩ ↦ ?_⟩, rfl⟩
  · exact e.injective (Fin.ext (by dsimp [g] at h; omega))
  · refine ⟨e.symm ⟨y - 1, by omega⟩, trivial, ?_⟩
    dsimp [g]; simp only [Equiv.apply_symm_apply]; omega

lemma superEdgeMagicValenceCandidates_finite [Fintype V] :
    G.superEdgeMagicValenceCandidates.Finite := by
  classical
  let B : Set (V → ℕ) := {g | ∀ v, g v ≤ Fintype.card V}
  have hB : B.Finite := Set.Finite.pi' fun _ ↦ Set.finite_le_nat (Fintype.card V)
  refine (hB.image fun g ↦
    ((∑ u : V, (G.neighborSet u).ncard * g u +
      ∑ i ∈ Finset.Icc (Fintype.card V + 1) (Fintype.card V + G.edgeSet.ncard), i : ℕ) : ℚ) /
      (G.edgeSet.ncard : ℚ)).subset ?_
  rintro r ⟨_, g, hg, rfl⟩
  exact ⟨g, fun v ↦ (hg.mapsTo trivial).2, rfl⟩

lemma edgeMagicValenceCandidates_finite [Fintype V] :
    G.edgeMagicValenceCandidates.Finite := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  let B : Set (V ⊕ G.edgeSet → ℕ) := {g | ∀ x, g x ≤ Fintype.card V + G.edgeSet.ncard}
  have hB : B.Finite := Set.Finite.pi' fun _ ↦ Set.finite_le_nat _
  refine (hB.image fun g ↦
    ((∑ u : V, (G.neighborSet u).ncard * g (.inl u) + G.edgeLabelSum g : ℕ) : ℚ) /
      (G.edgeSet.ncard : ℚ)).subset ?_
  rintro r ⟨_, g, hg, rfl⟩
  exact ⟨g, fun x ↦ (hg.mapsTo trivial).2, rfl⟩

lemma nonneg_of_mem_superEdgeMagicValenceCandidates [Fintype V] {r : ℚ}
    (hr : r ∈ G.superEdgeMagicValenceCandidates) : 0 ≤ r := by
  rcases hr with ⟨_, _, _, rfl⟩; positivity

lemma nonneg_of_mem_edgeMagicValenceCandidates [Fintype V] {r : ℚ}
    (hr : r ∈ G.edgeMagicValenceCandidates) : 0 ≤ r := by
  rcases hr with ⟨_, _, _, rfl⟩; positivity

/-- The **super edge-magic interval** $I_G = [\lceil \min S_G \rceil, \lfloor \max S_G \rfloor]$
(empty when $G$ has no edges). -/
noncomputable def superEdgeMagicInterval (G : SimpleGraph V) [Fintype V] : Set ℕ :=
  {k : ℕ | (∃ r ∈ G.superEdgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
    (∃ r ∈ G.superEdgeMagicValenceCandidates, (k : ℚ) ≤ r)}

/-- The **edge-magic interval** $\lambda_G = [\lceil \min T_G \rceil, \lfloor \max T_G \rfloor]$
(empty when $G$ has no edges). -/
noncomputable def edgeMagicInterval (G : SimpleGraph V) [Fintype V] : Set ℕ :=
  {k : ℕ | (∃ r ∈ G.edgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
    (∃ r ∈ G.edgeMagicValenceCandidates, (k : ℚ) ≤ r)}

lemma superEdgeMagicInterval_def (G : SimpleGraph V) [Fintype V] :
    G.superEdgeMagicInterval =
      {k : ℕ | (∃ r ∈ G.superEdgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
        (∃ r ∈ G.superEdgeMagicValenceCandidates, (k : ℚ) ≤ r)} := by
  rfl

lemma edgeMagicInterval_def (G : SimpleGraph V) [Fintype V] :
    G.edgeMagicInterval =
      {k : ℕ | (∃ r ∈ G.edgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
        (∃ r ∈ G.edgeMagicValenceCandidates, (k : ℚ) ≤ r)} := by
  rfl

@[simp, grind =]
lemma mem_superEdgeMagicInterval_iff [Fintype V] (k : ℕ) :
    k ∈ G.superEdgeMagicInterval ↔
      (∃ r ∈ G.superEdgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
        (∃ r ∈ G.superEdgeMagicValenceCandidates, (k : ℚ) ≤ r) := by
  rfl

@[simp, grind =]
lemma mem_edgeMagicInterval_iff [Fintype V] (k : ℕ) :
    k ∈ G.edgeMagicInterval ↔
      (∃ r ∈ G.edgeMagicValenceCandidates, r ≤ (k : ℚ)) ∧
        (∃ r ∈ G.edgeMagicValenceCandidates, (k : ℚ) ≤ r) := by
  rfl

lemma superEdgeMagicInterval_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.superEdgeMagicInterval = ∅ := by
  ext k; simp [superEdgeMagicValenceCandidates_eq_empty he]

lemma edgeMagicInterval_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.edgeMagicInterval = ∅ := by
  ext k; simp [edgeMagicValenceCandidates_eq_empty he]

private lemma interval_eq_Icc_of_finite {S : Set ℚ} (hfin : S.Finite) (hne : S.Nonempty)
    (hnonneg : ∀ r ∈ S, 0 ≤ r) :
    {k : ℕ | (∃ r ∈ S, r ≤ (k : ℚ)) ∧ (∃ r ∈ S, (k : ℚ) ≤ r)} =
      Set.Icc ⌈hfin.toFinset.min' (hfin.toFinset_nonempty.mpr hne)⌉₊
        ⌊hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne)⌋₊ := by
  set F := hfin.toFinset
  have hF : F.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hmax_nonneg : 0 ≤ F.max' hF := hnonneg _ (hfin.mem_toFinset.mp (Finset.max'_mem F hF))
  ext k
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
    exact ⟨Nat.ceil_le.mpr ((Finset.min'_le F r₁ (hfin.mem_toFinset.mpr hr₁)).trans h₁),
      (Nat.le_floor_iff hmax_nonneg).mpr
        (h₂.trans (Finset.le_max' F r₂ (hfin.mem_toFinset.mpr hr₂)))⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨F.min' hF, hfin.mem_toFinset.mp (Finset.min'_mem F hF), Nat.ceil_le.mp h₁⟩,
      ⟨F.max' hF, hfin.mem_toFinset.mp (Finset.max'_mem F hF),
        (Nat.le_floor_iff hmax_nonneg).mp h₂⟩⟩

/-- When $G$ has at least one edge, `G.superEdgeMagicInterval` equals the closed integer interval
$[\lceil \min S_G \rceil, \lfloor \max S_G \rfloor]$. -/
theorem superEdgeMagicInterval_eq_Icc [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.superEdgeMagicInterval =
      Set.Icc ⌈G.superEdgeMagicValenceCandidates_finite.toFinset.min'
          (G.superEdgeMagicValenceCandidates_finite.toFinset_nonempty.mpr
            (G.superEdgeMagicValenceCandidates_nonempty hne))⌉₊
        ⌊G.superEdgeMagicValenceCandidates_finite.toFinset.max'
          (G.superEdgeMagicValenceCandidates_finite.toFinset_nonempty.mpr
            (G.superEdgeMagicValenceCandidates_nonempty hne))⌋₊ :=
  interval_eq_Icc_of_finite G.superEdgeMagicValenceCandidates_finite
    (G.superEdgeMagicValenceCandidates_nonempty hne)
    fun _ hr ↦ nonneg_of_mem_superEdgeMagicValenceCandidates hr

/-- When $G$ has at least one edge, `G.edgeMagicInterval` equals the closed integer interval
$[\lceil \min T_G \rceil, \lfloor \max T_G \rfloor]$. -/
theorem edgeMagicInterval_eq_Icc [Fintype V] (hne : G.edgeSet.Nonempty) :
    G.edgeMagicInterval =
      Set.Icc ⌈G.edgeMagicValenceCandidates_finite.toFinset.min'
          (G.edgeMagicValenceCandidates_finite.toFinset_nonempty.mpr
            (G.edgeMagicValenceCandidates_nonempty hne))⌉₊
        ⌊G.edgeMagicValenceCandidates_finite.toFinset.max'
          (G.edgeMagicValenceCandidates_finite.toFinset_nonempty.mpr
            (G.edgeMagicValenceCandidates_nonempty hne))⌋₊ :=
  interval_eq_Icc_of_finite G.edgeMagicValenceCandidates_finite
    (G.edgeMagicValenceCandidates_nonempty hne)
    fun _ hr ↦ nonneg_of_mem_edgeMagicValenceCandidates hr

lemma superEdgeMagicInterval_finite [Fintype V] : G.superEdgeMagicInterval.Finite := by
  by_cases hne : G.edgeSet.Nonempty
  · rw [G.superEdgeMagicInterval_eq_Icc hne]; exact Set.finite_Icc _ _
  · rw [G.superEdgeMagicInterval_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact Set.finite_empty

lemma edgeMagicInterval_finite [Fintype V] : G.edgeMagicInterval.Finite := by
  by_cases hne : G.edgeSet.Nonempty
  · rw [G.edgeMagicInterval_eq_Icc hne]; exact Set.finite_Icc _ _
  · rw [G.edgeMagicInterval_eq_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    exact Set.finite_empty

/-- The **super edge-magic set** $\sigma_G = \{k \in I_G \mid G \text{ has a super edge-magic
labeling of valence } k\}$. -/
def superEdgeMagicValences (G : SimpleGraph V) [Fintype V] : Set ℕ :=
  {k ∈ G.superEdgeMagicInterval | ∃ f, G.IsSuperEdgeMagicLabeling f k}

/-- The **edge-magic set** $\tau_G = \{k \in \lambda_G \mid G \text{ has an edge-magic labeling
of valence } k\}$. -/
def edgeMagicValences (G : SimpleGraph V) [Fintype V] : Set ℕ :=
  {k ∈ G.edgeMagicInterval | ∃ f, G.IsEdgeMagicLabeling f k}

lemma superEdgeMagicValences_def (G : SimpleGraph V) [Fintype V] :
    G.superEdgeMagicValences =
      {k ∈ G.superEdgeMagicInterval | ∃ f, G.IsSuperEdgeMagicLabeling f k} := by
  rfl

lemma edgeMagicValences_def (G : SimpleGraph V) [Fintype V] :
    G.edgeMagicValences = {k ∈ G.edgeMagicInterval | ∃ f, G.IsEdgeMagicLabeling f k} := by
  rfl

@[simp, grind =]
lemma mem_superEdgeMagicValences_iff [Fintype V] (k : ℕ) :
    k ∈ G.superEdgeMagicValences ↔
      k ∈ G.superEdgeMagicInterval ∧ ∃ f, G.IsSuperEdgeMagicLabeling f k := by
  rfl

@[simp, grind =]
lemma mem_edgeMagicValences_iff [Fintype V] (k : ℕ) :
    k ∈ G.edgeMagicValences ↔
      k ∈ G.edgeMagicInterval ∧ ∃ f, G.IsEdgeMagicLabeling f k := by
  rfl

lemma superEdgeMagicValences_subset_superEdgeMagicInterval [Fintype V] :
    G.superEdgeMagicValences ⊆ G.superEdgeMagicInterval := fun _ hk ↦ hk.1

lemma edgeMagicValences_subset_edgeMagicInterval [Fintype V] :
    G.edgeMagicValences ⊆ G.edgeMagicInterval := fun _ hk ↦ hk.1

lemma superEdgeMagicValences_finite [Fintype V] : G.superEdgeMagicValences.Finite :=
  G.superEdgeMagicInterval_finite.subset G.superEdgeMagicValences_subset_superEdgeMagicInterval

lemma edgeMagicValences_finite [Fintype V] : G.edgeMagicValences.Finite :=
  G.edgeMagicInterval_finite.subset G.edgeMagicValences_subset_edgeMagicInterval

lemma superEdgeMagicValences_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.superEdgeMagicValences = ∅ :=
  Set.eq_empty_of_subset G.superEdgeMagicValences_subset_superEdgeMagicInterval
    (G.superEdgeMagicInterval_eq_empty he)

lemma edgeMagicValences_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    G.edgeMagicValences = ∅ :=
  Set.eq_empty_of_subset G.edgeMagicValences_subset_edgeMagicInterval
    (G.edgeMagicInterval_eq_empty he)

/-- Every realized valence of a super edge-magic labeling lies in `S_G` (hence in `I_G` and
`σ_G`). -/
theorem IsSuperEdgeMagicLabeling.valence_mem_candidates [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    (k : ℚ) ∈ G.superEdgeMagicValenceCandidates := by
  refine ⟨hne, f ∘ .inl, hf.bijOn_vertex, ?_⟩
  have hpos : (0 : ℚ) < G.edgeSet.ncard := by
    exact_mod_cast hne.ncard_pos (Set.toFinite _)
  have hid := congrArg (Nat.cast (R := ℚ)) hf.ncard_edgeSet_mul_valence_eq
  push_cast at hid
  refine eq_div_of_mul_eq (ne_of_gt hpos) ?_
  push_cast
  exact (mul_comm (k : ℚ) _).trans hid

/-- Every realized valence of an edge-magic labeling lies in `T_G` (hence in `λ_G` and `τ_G`). -/
theorem IsEdgeMagicLabeling.valence_mem_candidates [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsEdgeMagicLabeling f k) :
    (k : ℚ) ∈ G.edgeMagicValenceCandidates := by
  refine ⟨hne, f, hf.bijOn, ?_⟩
  have hpos : (0 : ℚ) < G.edgeSet.ncard := by
    exact_mod_cast hne.ncard_pos (Set.toFinite _)
  have hid := congrArg (Nat.cast (R := ℚ)) hf.ncard_edgeSet_mul_valence_eq
  push_cast at hid
  refine eq_div_of_mul_eq (ne_of_gt hpos) ?_
  push_cast
  exact (mul_comm (k : ℚ) _).trans hid

lemma IsSuperEdgeMagicLabeling.valence_mem_interval [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    k ∈ G.superEdgeMagicInterval :=
  ⟨⟨k, hf.valence_mem_candidates hne, le_rfl⟩, ⟨k, hf.valence_mem_candidates hne, le_rfl⟩⟩

lemma IsEdgeMagicLabeling.valence_mem_interval [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsEdgeMagicLabeling f k) :
    k ∈ G.edgeMagicInterval :=
  ⟨⟨k, hf.valence_mem_candidates hne, le_rfl⟩, ⟨k, hf.valence_mem_candidates hne, le_rfl⟩⟩

lemma IsSuperEdgeMagicLabeling.valence_mem_valences [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsSuperEdgeMagicLabeling f k) :
    k ∈ G.superEdgeMagicValences :=
  ⟨hf.valence_mem_interval hne, f, hf⟩

lemma IsEdgeMagicLabeling.valence_mem_valences [Fintype V] (hne : G.edgeSet.Nonempty)
    {f : V ⊕ G.edgeSet → ℕ} {k : ℕ} (hf : G.IsEdgeMagicLabeling f k) :
    k ∈ G.edgeMagicValences :=
  ⟨hf.valence_mem_interval hne, f, hf⟩

/-- When $G$ has at least one edge, `k ∈ σ_G` holds if and only if $G$ admits a super edge-magic
labeling of valence `k`. -/
theorem mem_superEdgeMagicValences_iff_exists [Fintype V] (hne : G.edgeSet.Nonempty) (k : ℕ) :
    k ∈ G.superEdgeMagicValences ↔ ∃ f, G.IsSuperEdgeMagicLabeling f k :=
  ⟨fun hk ↦ hk.2, fun ⟨_, hf⟩ ↦ hf.valence_mem_valences hne⟩

/-- When $G$ has at least one edge, `k ∈ τ_G` holds if and only if $G$ admits an edge-magic
labeling of valence `k`. -/
theorem mem_edgeMagicValences_iff_exists [Fintype V] (hne : G.edgeSet.Nonempty) (k : ℕ) :
    k ∈ G.edgeMagicValences ↔ ∃ f, G.IsEdgeMagicLabeling f k :=
  ⟨fun hk ↦ hk.2, fun ⟨_, hf⟩ ↦ hf.valence_mem_valences hne⟩

/-- When $G$ has at least one edge, $G$ is super edge-magic if and only if $\sigma_G$ is
nonempty. -/
theorem isSuperEdgeMagic_iff_superEdgeMagicValences_nonempty [Fintype V]
    (hne : G.edgeSet.Nonempty) : G.IsSuperEdgeMagic ↔ G.superEdgeMagicValences.Nonempty := by
  rw [isSuperEdgeMagic_iff]
  exact ⟨fun ⟨_, k, hf⟩ ↦ ⟨k, hf.valence_mem_valences hne⟩,
    fun ⟨k, hk⟩ ↦ let ⟨f, hf⟩ := hk.2; ⟨f, k, hf⟩⟩

/-- When $G$ has at least one edge, $G$ is edge-magic if and only if $\tau_G$ is nonempty. -/
theorem isEdgeMagic_iff_edgeMagicValences_nonempty [Fintype V]
    (hne : G.edgeSet.Nonempty) : G.IsEdgeMagic ↔ G.edgeMagicValences.Nonempty := by
  rw [isEdgeMagic_iff]
  exact ⟨fun ⟨_, k, hf⟩ ↦ ⟨k, hf.valence_mem_valences hne⟩,
    fun ⟨k, hk⟩ ↦ let ⟨f, hf⟩ := hk.2; ⟨f, k, hf⟩⟩

end Intervals

end SimpleGraph
