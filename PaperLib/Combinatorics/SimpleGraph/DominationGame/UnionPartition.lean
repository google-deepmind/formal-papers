module

public import PaperLib.Combinatorics.SimpleGraph.DominationGame.Basic
public import PaperLib.Combinatorics.Domination.Product

/-!
# Disjoint Unions and Boundary-Separated Partitions in Domination Games

Structural decomposition theorems for domination and total domination games on finite simple graphs:
1. **Disjoint-union Staller-pass upper bounds (Union Lemma)**: Bellman subadditivity of
   `stallerPassGameDominationNumberFrom` and `stallerPassStallerGameDominationNumberFrom` across
   binary disjoint sums `G ⊕g H` and finite indexed disjoint unions `SimpleGraph.sigmaGraph`,
   yielding upper bounds on `gameDominationNumberFrom` and `stallerGameDominationNumberFrom`.
2. **Boundary-separated partition Dominator-pass lower bounds**: Bellman superadditivity of
   `dominatorPassGameDominationNumberFrom` and `dominatorPassGameTotalDominationNumberFrom` across
   pairwise-disjoint vertex blocks whose external neighbors enter each block only inside a boundary
   set, yielding lower bounds on both ordinary and total game domination numbers.

All theorems are proved under standard Lean axioms.

## Main declarations

- **Disjoint-union Staller-pass upper bounds**:
  `SimpleGraph.stallerPassGameDominationNumberFrom_sum_le`,
  `SimpleGraph.stallerPassStallerGameDominationNumberFrom_sum_le`,
  `SimpleGraph.gameDominationNumberFrom_sum_le`,
  `SimpleGraph.stallerGameDominationNumberFrom_sum_le`,
  `SimpleGraph.stallerPassStallerGameDominationNumberFrom_sigmaGraph_le`,
  `SimpleGraph.stallerPassGameDominationNumberFrom_sigmaGraph_le`,
  `SimpleGraph.gameDominationNumberFrom_sigmaGraph_le`,
  `SimpleGraph.stallerGameDominationNumberFrom_sigmaGraph_le`,
  `SimpleGraph.stallerPassGameDominationNumberFrom_sigmaGraph_le_add_sum_erase`,
  `SimpleGraph.gameDominationNumberFrom_sigmaGraph_le_add_sum_erase`,
  `SimpleGraph.gameDominationNumber_sigmaGraph_le`,
  `SimpleGraph.stallerGameDominationNumber_sigmaGraph_le`.
- **Boundary-separated partition Dominator-pass lower bounds**:
  `SimpleGraph.sum_dominatorPass_le_gameDominationNumberFrom`,
  `SimpleGraph.sum_dominatorPass_le_stallerGameDominationNumberFrom`,
  `SimpleGraph.add_sum_erase_dominatorPass_le_stallerGameDominationNumberFrom`,
  `SimpleGraph.sum_dominatorPass_le_gameDominationNumber`,
  `SimpleGraph.sum_dominatorPass_le_stallerGameDominationNumber`,
  `SimpleGraph.sum_dominatorPassTotal_le_gameTotalDominationNumberFrom`,
  `SimpleGraph.sum_dominatorPassTotal_le_stallerGameTotalDominationNumberFrom`,
  `SimpleGraph.add_sum_erase_dominatorPassTotal_le_stallerGameTotalDominationNumberFrom`,
  `SimpleGraph.sum_dominatorPassTotal_le_gameTotalDominationNumber`,
  `SimpleGraph.sum_dominatorPassTotal_le_stallerGameTotalDominationNumber`.

## References

* Tanja Dravec, Daniel P. Johnston, Sandi Klavžar, *Domination game and total domination game
  played on Sierpiński graphs*, arXiv:2608.21225 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section UncoveredMeasure

private noncomputable def uncovCard {α : Type*} [Fintype α] (C : Set α) : ℕ := by
  classical exact (Finset.univ.filter fun w ↦ w ∉ C).card

private lemma uncovCard_lt_of_subset {α : Type*} [Fintype α] {C C' : Set α} (hsub : C ⊆ C')
    {w : α} (hw' : w ∈ C') (hw : w ∉ C) : uncovCard C' < uncovCard C := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun h ↦ hx (hsub h)
  · have hmem : w ∈ Finset.univ.filter (fun x ↦ x ∉ C) := by simp [hw]
    rw [← heq] at hmem
    simp [hw'] at hmem

private lemma uncovCard_union_lt {α : Type*} [Fintype α] {C S : Set α} (hS : ¬ S ⊆ C) :
    uncovCard (C ∪ S) < uncovCard C :=
  let ⟨_, hwS, hwC⟩ := Set.not_subset.mp hS
  uncovCard_lt_of_subset Set.subset_union_left (Or.inr hwS) hwC

end UncoveredMeasure

/-! ### 1. Disjoint-Union Staller-Pass Upper Bounds (Union Lemma) -/

section DisjointUnion

section BinarySum

variable {V W : Type*}

private lemma closedNeighborSet_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    (G ⊕g H).closedNeighborSet (Sum.inl v) = Sum.inl '' G.closedNeighborSet v := by
  ext (x | y) <;> simp [mem_closedNeighborSet]

private lemma closedNeighborSet_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).closedNeighborSet (Sum.inr w) = Sum.inr '' H.closedNeighborSet w := by
  ext (x | y) <;> simp [mem_closedNeighborSet]

private lemma sum_image_union_inl (A₁ B₁ : Set V) (A₂ : Set W) :
    (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪ Sum.inl '' B₁ = Sum.inl '' (A₁ ∪ B₁) ∪ Sum.inr '' A₂ := by
  rw [Set.union_right_comm, ← Set.image_union]

private lemma sum_image_union_inr (A₁ : Set V) (A₂ B₂ : Set W) :
    (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪ Sum.inr '' B₂ = Sum.inl '' A₁ ∪ Sum.inr '' (A₂ ∪ B₂) := by
  rw [Set.union_assoc, ← Set.image_union]

private lemma not_closedNeighborSet_sum_inl_subset (G : SimpleGraph V) (H : SimpleGraph W)
    {A₁ : Set V} {A₂ : Set W} {v : V} :
    ¬ (G ⊕g H).closedNeighborSet (Sum.inl v) ⊆ Sum.inl '' A₁ ∪ Sum.inr '' A₂ ↔
      ¬ G.closedNeighborSet v ⊆ A₁ := by
  rw [closedNeighborSet_sum_inl]
  refine not_congr ⟨fun h x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩ | ⟨_, _, ⟨⟩⟩
    exact Sum.inl.inj hyx ▸ hy
  · rcases hw with ⟨x, hx, rfl⟩
    exact Or.inl ⟨x, h hx, rfl⟩

private lemma not_closedNeighborSet_sum_inr_subset (G : SimpleGraph V) (H : SimpleGraph W)
    {A₁ : Set V} {A₂ : Set W} {w : W} :
    ¬ (G ⊕g H).closedNeighborSet (Sum.inr w) ⊆ Sum.inl '' A₁ ∪ Sum.inr '' A₂ ↔
      ¬ H.closedNeighborSet w ⊆ A₂ := by
  rw [closedNeighborSet_sum_inr]
  refine not_congr ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
  · rcases h ⟨y, hy, rfl⟩ with ⟨_, _, ⟨⟩⟩ | ⟨y', hy', hyy⟩
    exact Sum.inr.inj hyy ▸ hy'
  · rcases hz with ⟨y, hy, rfl⟩
    exact Or.inr ⟨y, h hy, rfl⟩

private lemma sum_image_eq_univ_of_univ {A₁ : Set V} {A₂ : Set W} (h₁ : A₁ = Set.univ)
    (h₂ : A₂ = Set.univ) : (Sum.inl '' A₁ ∪ Sum.inr '' A₂ : Set (V ⊕ W)) = Set.univ := by
  subst h₁; subst h₂; ext (x | y) <;> simp

end BinarySum

section BinarySumFinite

variable {V W : Type*} [Fintype V] [Fintype W]

private lemma sum_stallerPass_bounds (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ (n : ℕ) (A₁ : Set V) (A₂ : Set W),
      uncovCard (Sum.inl '' A₁ ∪ Sum.inr '' A₂ : Set (V ⊕ W)) = n →
        ((G ⊕g H).stallerPassGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
            G.stallerPassGameDominationNumberFrom A₁ +
              H.stallerPassStallerGameDominationNumberFrom A₂ ∧
          (G ⊕g H).stallerPassGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
            G.stallerPassStallerGameDominationNumberFrom A₁ +
              H.stallerPassGameDominationNumberFrom A₂) ∧
          (G ⊕g H).stallerPassStallerGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
            G.stallerPassStallerGameDominationNumberFrom A₁ +
              H.stallerPassStallerGameDominationNumberFrom A₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A₁ A₂ hmeas
    have hD1 : (G ⊕g H).stallerPassGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
        G.stallerPassGameDominationNumberFrom A₁ +
          H.stallerPassStallerGameDominationNumberFrom A₂ := by
      by_cases hA₁ : A₁ = Set.univ
      · by_cases hA₂ : A₂ = Set.univ
        · rw [(G ⊕g H).stallerPassGameDominationNumberFrom_of_eq_univ
            (sum_image_eq_univ_of_univ hA₁ hA₂)]
          exact Nat.zero_le _
        · obtain ⟨v₂, hv₂, heq₂⟩ := H.exists_move_stallerPassGameDominationNumberFrom hA₂
          have hv₂' : ¬ (G ⊕g H).closedNeighborSet (Sum.inr v₂) ⊆
              Sum.inl '' A₁ ∪ Sum.inr '' A₂ :=
            (not_closedNeighborSet_sum_inr_subset G H).mpr hv₂
          have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
              (G ⊕g H).closedNeighborSet (Sum.inr v₂)) < n :=
            hmeas ▸ uncovCard_union_lt hv₂'
          have hstep := (G ⊕g H).stallerPassGameDominationNumberFrom_le_one_add hv₂'
          rw [closedNeighborSet_sum_inr, sum_image_union_inr] at hlt hstep
          have hih := (ih _ hlt A₁ (A₂ ∪ H.closedNeighborSet v₂) rfl).2
          have h0 := G.stallerPassStallerGameDominationNumberFrom_of_eq_univ hA₁
          have hle :=
            H.stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom A₂
          omega
      · obtain ⟨v₁, hv₁, heq₁⟩ := G.exists_move_stallerPassGameDominationNumberFrom hA₁
        have hv₁' : ¬ (G ⊕g H).closedNeighborSet (Sum.inl v₁) ⊆
            Sum.inl '' A₁ ∪ Sum.inr '' A₂ :=
          (not_closedNeighborSet_sum_inl_subset G H).mpr hv₁
        have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
            (G ⊕g H).closedNeighborSet (Sum.inl v₁)) < n :=
          hmeas ▸ uncovCard_union_lt hv₁'
        have hstep := (G ⊕g H).stallerPassGameDominationNumberFrom_le_one_add hv₁'
        rw [closedNeighborSet_sum_inl, sum_image_union_inl] at hlt hstep
        have hih := (ih _ hlt (A₁ ∪ G.closedNeighborSet v₁) A₂ rfl).2
        omega
    have hD2 : (G ⊕g H).stallerPassGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
        G.stallerPassStallerGameDominationNumberFrom A₁ +
          H.stallerPassGameDominationNumberFrom A₂ := by
      by_cases hA₂ : A₂ = Set.univ
      · by_cases hA₁ : A₁ = Set.univ
        · rw [(G ⊕g H).stallerPassGameDominationNumberFrom_of_eq_univ
            (sum_image_eq_univ_of_univ hA₁ hA₂)]
          exact Nat.zero_le _
        · obtain ⟨v₁, hv₁, heq₁⟩ := G.exists_move_stallerPassGameDominationNumberFrom hA₁
          have hv₁' : ¬ (G ⊕g H).closedNeighborSet (Sum.inl v₁) ⊆
              Sum.inl '' A₁ ∪ Sum.inr '' A₂ :=
            (not_closedNeighborSet_sum_inl_subset G H).mpr hv₁
          have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
              (G ⊕g H).closedNeighborSet (Sum.inl v₁)) < n :=
            hmeas ▸ uncovCard_union_lt hv₁'
          have hstep := (G ⊕g H).stallerPassGameDominationNumberFrom_le_one_add hv₁'
          rw [closedNeighborSet_sum_inl, sum_image_union_inl] at hlt hstep
          have hih := (ih _ hlt (A₁ ∪ G.closedNeighborSet v₁) A₂ rfl).2
          have h0 := H.stallerPassStallerGameDominationNumberFrom_of_eq_univ hA₂
          have hle :=
            G.stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom A₁
          omega
      · obtain ⟨v₂, hv₂, heq₂⟩ := H.exists_move_stallerPassGameDominationNumberFrom hA₂
        have hv₂' : ¬ (G ⊕g H).closedNeighborSet (Sum.inr v₂) ⊆
            Sum.inl '' A₁ ∪ Sum.inr '' A₂ :=
          (not_closedNeighborSet_sum_inr_subset G H).mpr hv₂
        have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
            (G ⊕g H).closedNeighborSet (Sum.inr v₂)) < n :=
          hmeas ▸ uncovCard_union_lt hv₂'
        have hstep := (G ⊕g H).stallerPassGameDominationNumberFrom_le_one_add hv₂'
        rw [closedNeighborSet_sum_inr, sum_image_union_inr] at hlt hstep
        have hih := (ih _ hlt A₁ (A₂ ∪ H.closedNeighborSet v₂) rfl).2
        omega
    refine ⟨⟨hD1, hD2⟩, ?_⟩
    by_cases hC : (Sum.inl '' A₁ ∪ Sum.inr '' A₂ : Set (V ⊕ W)) = Set.univ
    · rw [(G ⊕g H).stallerPassStallerGameDominationNumberFrom_of_eq_univ hC]
      exact Nat.zero_le _
    · rcases (G ⊕g H).eq_or_exists_move_stallerPassStallerGameDominationNumberFrom hC with
        hpass | ⟨v₁ | v₂, hv, heq⟩
      · have hle :=
          G.stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom A₁
        omega
      · have hv₁ : ¬ G.closedNeighborSet v₁ ⊆ A₁ :=
          (not_closedNeighborSet_sum_inl_subset G H).mp hv
        have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
            (G ⊕g H).closedNeighborSet (Sum.inl v₁)) < n :=
          hmeas ▸ uncovCard_union_lt hv
        rw [closedNeighborSet_sum_inl, sum_image_union_inl] at hlt heq
        have hih := (ih _ hlt (A₁ ∪ G.closedNeighborSet v₁) A₂ rfl).1.1
        have hstep := G.one_add_stallerPassGameDominationNumberFrom_le hv₁
        omega
      · have hv₂ : ¬ H.closedNeighborSet v₂ ⊆ A₂ :=
          (not_closedNeighborSet_sum_inr_subset G H).mp hv
        have hlt : uncovCard ((Sum.inl '' A₁ ∪ Sum.inr '' A₂) ∪
            (G ⊕g H).closedNeighborSet (Sum.inr v₂)) < n :=
          hmeas ▸ uncovCard_union_lt hv
        rw [closedNeighborSet_sum_inr, sum_image_union_inr] at hlt heq
        have hih := (ih _ hlt A₁ (A₂ ∪ H.closedNeighborSet v₂) rfl).1.2
        have hstep := H.one_add_stallerPassGameDominationNumberFrom_le hv₂
        omega

/-- **Binary Bellman Subadditivity** (Dominator-start Staller-pass): on `G ⊕g H`,
$\gamma_{\mathrm{g}}^{\mathrm{sp}}((G \oplus H) \mid (A_1 \sqcup A_2)) \le
\min\{\gamma_{\mathrm{g}}^{\mathrm{sp}}(G \mid A_1) +
\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(H \mid A_2),\;
\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G \mid A_1) +
\gamma_{\mathrm{g}}^{\mathrm{sp}}(H \mid A_2)\}$. -/
theorem stallerPassGameDominationNumberFrom_sum_le (G : SimpleGraph V) (H : SimpleGraph W)
    (A₁ : Set V) (A₂ : Set W) :
    (G ⊕g H).stallerPassGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
      min (G.stallerPassGameDominationNumberFrom A₁ +
            H.stallerPassStallerGameDominationNumberFrom A₂)
        (G.stallerPassStallerGameDominationNumberFrom A₁ +
          H.stallerPassGameDominationNumberFrom A₂) :=
  let ⟨⟨h₁, h₂⟩, _⟩ := sum_stallerPass_bounds G H _ A₁ A₂ rfl
  le_min h₁ h₂

/-- **Binary Bellman Subadditivity** (Staller-start Staller-pass): on `G ⊕g H`,
$\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}((G \oplus H) \mid (A_1 \sqcup A_2)) \le
\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G \mid A_1) +
\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(H \mid A_2)$. -/
theorem stallerPassStallerGameDominationNumberFrom_sum_le (G : SimpleGraph V) (H : SimpleGraph W)
    (A₁ : Set V) (A₂ : Set W) :
    (G ⊕g H).stallerPassStallerGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
      G.stallerPassStallerGameDominationNumberFrom A₁ +
        H.stallerPassStallerGameDominationNumberFrom A₂ :=
  (sum_stallerPass_bounds G H _ A₁ A₂ rfl).2

/-- Dominator-start game domination number on `G ⊕g H` bounded by Staller-pass values on `G` and
`H`. -/
theorem gameDominationNumberFrom_sum_le (G : SimpleGraph V) (H : SimpleGraph W) (A₁ : Set V)
    (A₂ : Set W) :
    (G ⊕g H).gameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
      G.stallerPassStallerGameDominationNumberFrom A₁ +
        H.stallerPassStallerGameDominationNumberFrom A₂ :=
  ((G ⊕g H).gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom _).trans <|
    ((G ⊕g H).stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom
      _).trans (G.stallerPassStallerGameDominationNumberFrom_sum_le H A₁ A₂)

/-- Staller-start game domination number on `G ⊕g H` bounded by Staller-pass values on `G` and
`H`. -/
theorem stallerGameDominationNumberFrom_sum_le (G : SimpleGraph V) (H : SimpleGraph W) (A₁ : Set V)
    (A₂ : Set W) :
    (G ⊕g H).stallerGameDominationNumberFrom (Sum.inl '' A₁ ∪ Sum.inr '' A₂) ≤
      G.stallerPassStallerGameDominationNumberFrom A₁ +
        H.stallerPassStallerGameDominationNumberFrom A₂ :=
  ((G ⊕g H).stallerGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom _).trans
    (G.stallerPassStallerGameDominationNumberFrom_sum_le H A₁ A₂)

end BinarySumFinite

section SigmaUnion

private lemma image_sigmaGraphCongrIso_refl {α β : Type*} {U : β → Type*}
    {H : ∀ b, SimpleGraph (U b)} (e : α ≃ β) (A : ∀ b, Set (U b)) :
    (sigmaGraphCongrIso e fun a ↦ (Iso.refl : H (e a) ≃g H (e a))) ''
        {x : Σ a : α, U (e a) | x.2 ∈ A (e x.1)} =
      {y : Σ b : β, U b | y.2 ∈ A y.1} := by
  let iso := sigmaGraphCongrIso e fun a ↦ (Iso.refl : H (e a) ≃g H (e a))
  ext ⟨b, u⟩
  obtain ⟨a, rfl⟩ := e.surjective b
  refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun hu ↦ ⟨⟨a, u⟩, hu, rfl⟩⟩
  have hxa : x = ⟨a, u⟩ := by
    have hs := congrArg iso.symm hEq
    simpa [iso] using hs
  subst hxa
  exact hx

private lemma image_sigmaGraphOptionIso {α : Type*} {U : Option α → Type*}
    (H : ∀ i, SimpleGraph (U i)) (A : ∀ i, Set (U i)) :
    sigmaGraphOptionIso H '' {x : Σ i : Option α, U i | x.2 ∈ A x.1} =
      Sum.inl '' A none ∪ Sum.inr '' {p : Σ i : α, U (some i) | p.2 ∈ A (some p.1)} := by
  let iso := sigmaGraphOptionIso H
  ext (u | p)
  · refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hxn : x = ⟨none, u⟩ := by
        have hs := congrArg iso.symm hEq
        simpa [iso] using hs
      subst hxn
      exact Or.inl ⟨u, hx, rfl⟩
    · rcases h with ⟨v, hv, hvu⟩ | ⟨_, _, ⟨⟩⟩
      obtain rfl := Sum.inl.inj hvu
      exact ⟨⟨none, v⟩, hv, rfl⟩
  · refine ⟨fun ⟨x, hx, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hxs : x = ⟨some p.1, p.2⟩ := by
        have hs := congrArg iso.symm hEq
        simpa [iso] using hs
      subst hxs
      exact Or.inr ⟨p, hx, rfl⟩
    · rcases h with ⟨_, _, ⟨⟩⟩ | ⟨q, hq, hqp⟩
      obtain rfl := Sum.inr.inj hqp
      exact ⟨⟨some q.1, q.2⟩, hq, rfl⟩

private def optionSubtypeNeEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    Option {i : ι // i ≠ i₀} ≃ ι where
  toFun
    | none => i₀
    | some j => j.val
  invFun i := if h : i = i₀ then none else some ⟨i, h⟩
  left_inv
    | none => by simp
    | some ⟨i, hi⟩ => by simp [hi]
  right_inv i := by by_cases h : i = i₀ <;> simp [h]

/-- **Indexed Union Lemma** (Staller-pass): across a finite indexed disjoint union
`sigmaGraph Gᵢ`, $\gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(\bigsqcup_i G_i \mid \bigsqcup_i A_i)
\le \sum_i \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i \mid A_i)$. -/
theorem stallerPassStallerGameDominationNumberFrom_sigmaGraph_le {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) (Aᵢ : ∀ i, Set (W i)) :
    (sigmaGraph Gᵢ).stallerPassStallerGameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (U : α → Type _) [∀ i, Fintype (U i)] (H : ∀ i, SimpleGraph (U i)) (A : ∀ i, Set (U i)),
        (sigmaGraph H).stallerPassStallerGameDominationNumberFrom {x | x.2 ∈ A x.1} ≤
          ∑ i : α, (H i).stallerPassStallerGameDominationNumberFrom (A i))
    ?_ ?_ ?_ ι W Gᵢ Aᵢ
  · intro α β _ e ih U _ H A
    let instFintypeAlpha : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun a ↦
      (Iso.refl : H (e a) ≃g H (e a))).stallerPassStallerGameDominationNumberFrom_eq
      {x : Σ a : α, U (e a) | x.2 ∈ A (e x.1)}
    rw [image_sigmaGraphCongrIso_refl e A] at heq
    rw [← heq]
    exact (ih (fun a ↦ U (e a)) (fun a ↦ H (e a)) (fun a ↦ A (e a))).trans_eq
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl)
  · intro U _ H A
    have huniv : ({x : Σ i : PEmpty, U i | x.2 ∈ A x.1} : Set (Σ i : PEmpty, U i)) = Set.univ :=
      Set.eq_univ_of_forall fun ⟨i, _⟩ ↦ PEmpty.elim i
    rw [(sigmaGraph H).stallerPassStallerGameDominationNumberFrom_of_eq_univ huniv]
    simp
  · intro α _ ih U _ H A
    rw [(sigmaGraphOptionIso H).stallerPassStallerGameDominationNumberFrom_eq,
      image_sigmaGraphOptionIso H A, Fintype.sum_option]
    exact ((H none).stallerPassStallerGameDominationNumberFrom_sum_le _ _ _).trans
      (Nat.add_le_add_left (ih (fun i ↦ U (some i)) (fun i ↦ H (some i)) (fun i ↦ A (some i))) _)

/-- Dominator-start Staller-pass upper bound across a finite indexed disjoint union
`sigmaGraph Gᵢ`. -/
theorem stallerPassGameDominationNumberFrom_sigmaGraph_le {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) (Aᵢ : ∀ i, Set (W i)) :
    (sigmaGraph Gᵢ).stallerPassGameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) :=
  ((sigmaGraph Gᵢ).stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom
    _).trans (stallerPassStallerGameDominationNumberFrom_sigmaGraph_le Gᵢ Aᵢ)

/-- **Indexed Union Lemma** (Dominator-start): across a finite indexed disjoint union
`sigmaGraph Gᵢ`, $\gamma_{\mathrm{g}}(\bigsqcup_i G_i \mid \bigsqcup_i A_i) \le
\sum_i \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i \mid A_i)$. -/
theorem gameDominationNumberFrom_sigmaGraph_le {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) (Aᵢ : ∀ i, Set (W i)) :
    (sigmaGraph Gᵢ).gameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) :=
  ((sigmaGraph Gᵢ).gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom _).trans
    (stallerPassGameDominationNumberFrom_sigmaGraph_le Gᵢ Aᵢ)

/-- **Indexed Union Lemma** (Staller-start): across a finite indexed disjoint union
`sigmaGraph Gᵢ`, $\gamma_{\mathrm{g}}'(\bigsqcup_i G_i \mid \bigsqcup_i A_i) \le
\sum_i \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i \mid A_i)$. -/
theorem stallerGameDominationNumberFrom_sigmaGraph_le {ι : Type*} [Fintype ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) (Aᵢ : ∀ i, Set (W i)) :
    (sigmaGraph Gᵢ).stallerGameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) :=
  ((sigmaGraph Gᵢ).stallerGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom
    _).trans (stallerPassStallerGameDominationNumberFrom_sigmaGraph_le Gᵢ Aᵢ)

/-- Distinguished-summand Dominator-start Staller-pass bound across `sigmaGraph Gᵢ`: Dominator may
initiate play in `i₀`, giving
$\gamma_{\mathrm{g}}^{\mathrm{sp}}(\bigsqcup_i G_i \mid \bigsqcup_i A_i) \le
\gamma_{\mathrm{g}}^{\mathrm{sp}}(G_{i_0} \mid A_{i_0}) +
\sum_{i \ne i_0} \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i \mid A_i)$. -/
theorem stallerPassGameDominationNumberFrom_sigmaGraph_le_add_sum_erase {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i))
    (Aᵢ : ∀ i, Set (W i)) (i₀ : ι) :
    (sigmaGraph Gᵢ).stallerPassGameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      (Gᵢ i₀).stallerPassGameDominationNumberFrom (Aᵢ i₀) +
        ∑ i ∈ Finset.univ.erase i₀, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) := by
  let e := optionSubtypeNeEquiv i₀
  have heq := (sigmaGraphCongrIso e fun o ↦
    (Iso.refl : Gᵢ (e o) ≃g Gᵢ (e o))).stallerPassGameDominationNumberFrom_eq
    {x : Σ o : Option {i : ι // i ≠ i₀}, W (e o) | x.2 ∈ Aᵢ (e x.1)}
  rw [image_sigmaGraphCongrIso_refl e Aᵢ] at heq
  rw [← heq, (sigmaGraphOptionIso fun o ↦ Gᵢ (e o)).stallerPassGameDominationNumberFrom_eq,
    image_sigmaGraphOptionIso (fun o ↦ Gᵢ (e o)) (fun o ↦ Aᵢ (e o))]
  have hsum : ∑ j : {i : ι // i ≠ i₀},
      (Gᵢ j.val).stallerPassStallerGameDominationNumberFrom (Aᵢ j.val) =
      ∑ i ∈ Finset.univ.erase i₀, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) := by
    refine (Finset.sum_subtype (Finset.univ.erase i₀) ?_
      fun i ↦ (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i)).symm
    intro i
    simp
  exact (((Gᵢ i₀).stallerPassGameDominationNumberFrom_sum_le _ _ _).trans
    (min_le_left _ _)).trans <| Nat.add_le_add_left
      ((stallerPassStallerGameDominationNumberFrom_sigmaGraph_le
        (fun j : {i : ι // i ≠ i₀} ↦ Gᵢ j.val) (fun j ↦ Aᵢ j.val)).trans_eq hsum) _

/-- Distinguished-summand Dominator-start bound across `sigmaGraph Gᵢ`:
$\gamma_{\mathrm{g}}(\bigsqcup_i G_i \mid \bigsqcup_i A_i) \le
\gamma_{\mathrm{g}}^{\mathrm{sp}}(G_{i_0} \mid A_{i_0}) +
\sum_{i \ne i_0} \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i \mid A_i)$. -/
theorem gameDominationNumberFrom_sigmaGraph_le_add_sum_erase {ι : Type*} [Fintype ι]
    [DecidableEq ι] {W : ι → Type*} [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i))
    (Aᵢ : ∀ i, Set (W i)) (i₀ : ι) :
    (sigmaGraph Gᵢ).gameDominationNumberFrom {x | x.2 ∈ Aᵢ x.1} ≤
      (Gᵢ i₀).stallerPassGameDominationNumberFrom (Aᵢ i₀) +
        ∑ i ∈ Finset.univ.erase i₀, (Gᵢ i).stallerPassStallerGameDominationNumberFrom (Aᵢ i) :=
  ((sigmaGraph Gᵢ).gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom _).trans
    (stallerPassGameDominationNumberFrom_sigmaGraph_le_add_sum_erase Gᵢ Aᵢ i₀)

/-- Global Dominator-start Union Lemma at `∅`:
$\gamma_{\mathrm{g}}(\bigsqcup_i G_i) \le \sum_i \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i)$. -/
theorem gameDominationNumber_sigmaGraph_le {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph Gᵢ).gameDominationNumber ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom ∅ := by
  rw [gameDominationNumber_def]
  have h := gameDominationNumberFrom_sigmaGraph_le Gᵢ (fun _ ↦ ∅)
  have hempty : ({x : Σ i, W i | x.2 ∈ (∅ : Set (W x.1))} : Set (Σ i, W i)) = ∅ := by ext; simp
  rwa [hempty] at h

/-- Global Staller-start Union Lemma at `∅`:
$\gamma_{\mathrm{g}}'(\bigsqcup_i G_i) \le
\sum_i \gamma_{\mathrm{g}}^{\prime\,\mathrm{sp}}(G_i)$. -/
theorem stallerGameDominationNumber_sigmaGraph_le {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (Gᵢ : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph Gᵢ).stallerGameDominationNumber ≤
      ∑ i : ι, (Gᵢ i).stallerPassStallerGameDominationNumberFrom ∅ := by
  rw [stallerGameDominationNumber_def]
  have h := stallerGameDominationNumberFrom_sigmaGraph_le Gᵢ (fun _ ↦ ∅)
  have hempty : ({x : Σ i, W i | x.2 ∈ (∅ : Set (W x.1))} : Set (Σ i, W i)) = ∅ := by ext; simp
  rwa [hempty] at h

end SigmaUnion

end DisjointUnion

/-! ### 2. Boundary-Separated Partition Dominator-Pass Lower Bounds -/

section BoundaryPartition

private def partLocSet {V ι : Type*} (Vᵢ Eᵢ : ι → Set V) (A : Set V) (i : ι) : Set (Vᵢ i) :=
  {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i}

private lemma partition_lower_bound_engine {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    {Vᵢ Eᵢ : ι → Set V} (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (covG : V → Set V) (covL : ∀ i, Vᵢ i → Set (Vᵢ i))
    (gD gS : Set V → ℕ) (dpD dpS : ∀ i, Set (Vᵢ i) → ℕ)
    (h_legal : ∀ A i (v : Vᵢ i), ¬ covL i v ⊆ partLocSet Vᵢ Eᵢ A i → ¬ covG v.val ⊆ A)
    (h_upd_out : ∀ A j w, w ∉ Vᵢ j → partLocSet Vᵢ Eᵢ (A ∪ covG w) j = partLocSet Vᵢ Eᵢ A j)
    (h_upd_in : ∀ A i (w : Vᵢ i),
      partLocSet Vᵢ Eᵢ (A ∪ covG w.val) i = partLocSet Vᵢ Eᵢ A i ∪ covL i w)
    (h_dp_zero : ∀ i B, (∀ v, covL i v ⊆ B) → dpD i B = 0 ∧ dpS i B = 0)
    (h_dp_le : ∀ i B, dpD i B ≤ dpS i B)
    (h_dpD_step : ∀ i B v, ¬ covL i v ⊆ B → dpD i B ≤ 1 + dpS i (B ∪ covL i v))
    (h_dpS_opt : ∀ i B, (∃ v, ¬ covL i v ⊆ B) →
      ∃ v, ¬ covL i v ⊆ B ∧ dpS i B = 1 + dpD i (B ∪ covL i v))
    (h_gD_opt : ∀ A, (∃ w, ¬ covG w ⊆ A) → ∃ w, ¬ covG w ⊆ A ∧ gD A = 1 + gS (A ∪ covG w))
    (h_gS_step : ∀ A w, ¬ covG w ⊆ A → 1 + gD (A ∪ covG w) ≤ gS A) :
    ∀ (n : ℕ) (A : Set V), uncovCard A = n →
      (∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gS A) ∧
        (∀ i₀ : ι, dpS i₀ (partLocSet Vᵢ Eᵢ A i₀) +
            ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gS A) ∧
        (∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gD A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hmeas
    by_cases hexG : ∃ w : V, ¬ covG w ⊆ A
    · have hS_of_ne : ∀ j : ι, (∃ v : Vᵢ j, ¬ covL j v ⊆ partLocSet Vᵢ Eᵢ A j) →
          dpS j (partLocSet Vᵢ Eᵢ A j) +
            ∑ i ∈ Finset.univ.erase j, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gS A := by
        intro j hexL
        obtain ⟨v, hv, heq⟩ := h_dpS_opt j _ hexL
        have hvG : ¬ covG v.val ⊆ A := h_legal A j v hv
        have hlt : uncovCard (A ∪ covG v.val) < n := hmeas ▸ uncovCard_union_lt hvG
        have hihD := (ih _ hlt (A ∪ covG v.val) rfl).2.2
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ dpD i (partLocSet Vᵢ Eᵢ (A ∪ covG v.val) i)) (Finset.mem_univ j),
          h_upd_in A j v] at hihD
        have hrest : ∑ i ∈ Finset.univ.erase j, dpD i (partLocSet Vᵢ Eᵢ (A ∪ covG v.val) i) =
            ∑ i ∈ Finset.univ.erase j, dpD i (partLocSet Vᵢ Eᵢ A i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          have hnotMem : v.val ∉ Vᵢ i :=
            Set.disjoint_left.mp (hdisj trivial trivial hij.symm) v.property
          rw [h_upd_out A i v.val hnotMem]
        rw [hrest] at hihD
        have hstep := h_gS_step A v.val hvG
        omega
      have hS_sum : ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gS A := by
        by_cases hexAny : ∃ j : ι, ∃ v : Vᵢ j, ¬ covL j v ⊆ partLocSet Vᵢ Eᵢ A j
        · obtain ⟨j, hexj⟩ := hexAny
          rw [← Finset.add_sum_erase Finset.univ
            (fun i ↦ dpD i (partLocSet Vᵢ Eᵢ A i)) (Finset.mem_univ j)]
          have hle := h_dp_le j (partLocSet Vᵢ Eᵢ A j)
          have hb := hS_of_ne j hexj
          omega
        · push Not at hexAny
          have h0 : ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ (h_dp_zero i _ (hexAny i)).1
          rw [h0]
          exact Nat.zero_le _
      have hS_dist : ∀ i₀ : ι, dpS i₀ (partLocSet Vᵢ Eᵢ A i₀) +
          ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ A i) ≤ gS A := by
        intro i₀
        by_cases hexi₀ : ∃ v : Vᵢ i₀, ¬ covL i₀ v ⊆ partLocSet Vᵢ Eᵢ A i₀
        · exact hS_of_ne i₀ hexi₀
        · push Not at hexi₀
          rw [(h_dp_zero i₀ _ hexi₀).2, zero_add]
          have herase : ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ A i) ≤
              ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) := by
            rw [← Finset.add_sum_erase Finset.univ
              (fun i ↦ dpD i (partLocSet Vᵢ Eᵢ A i)) (Finset.mem_univ i₀)]
            omega
          exact herase.trans hS_sum
      refine ⟨hS_sum, hS_dist, ?_⟩
      obtain ⟨w, hw, heq⟩ := h_gD_opt A hexG
      have hlt : uncovCard (A ∪ covG w) < n := hmeas ▸ uncovCard_union_lt hw
      by_cases hexMem : ∃ i₀ : ι, w ∈ Vᵢ i₀
      · obtain ⟨i₀, hwi₀⟩ := hexMem
        let w₀ : Vᵢ i₀ := ⟨w, hwi₀⟩
        have hihS := (ih _ hlt (A ∪ covG w) rfl).2.1 i₀
        rw [h_upd_in A i₀ w₀] at hihS
        have hrest : ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ (A ∪ covG w) i) =
            ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ A i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          have hnotMem : w ∉ Vᵢ i :=
            Set.disjoint_left.mp (hdisj trivial trivial hij.symm) hwi₀
          rw [h_upd_out A i w hnotMem]
        rw [hrest] at hihS
        have hloc_step : dpD i₀ (partLocSet Vᵢ Eᵢ A i₀) ≤
            1 + dpS i₀ (partLocSet Vᵢ Eᵢ A i₀ ∪ covL i₀ w₀) := by
          by_cases hwloc : ¬ covL i₀ w₀ ⊆ partLocSet Vᵢ Eᵢ A i₀
          · exact h_dpD_step i₀ _ w₀ hwloc
          · push Not at hwloc
            rw [Set.union_eq_self_of_subset_right hwloc]
            have hle := h_dp_le i₀ (partLocSet Vᵢ Eᵢ A i₀)
            omega
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ dpD i (partLocSet Vᵢ Eᵢ A i)) (Finset.mem_univ i₀)]
        omega
      · push Not at hexMem
        have hihS := (ih _ hlt (A ∪ covG w) rfl).1
        have hsame : ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ (A ∪ covG w) i) =
            ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [h_upd_out A i w (hexMem i)]
        rw [hsame] at hihS
        omega
    · push Not at hexG
      have hloc : ∀ i : ι, ∀ v : Vᵢ i, covL i v ⊆ partLocSet Vᵢ Eᵢ A i := fun i v ↦ by
        by_contra hv
        exact h_legal A i v hv (hexG v.val)
      have hsum0 : ∑ i : ι, dpD i (partLocSet Vᵢ Eᵢ A i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (h_dp_zero i _ (hloc i)).1
      refine ⟨hsum0.trans_le (Nat.zero_le _), fun i₀ ↦ ?_, hsum0.trans_le (Nat.zero_le _)⟩
      have herase0 : ∑ i ∈ Finset.univ.erase i₀, dpD i (partLocSet Vᵢ Eᵢ A i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (h_dp_zero i _ (hloc i)).1
      rw [(h_dp_zero i₀ _ (hloc i₀)).2, herase0]
      exact Nat.zero_le _

section OrdinaryPartition

variable {V ι : Type*} [Fintype V] [Fintype ι]

private lemma ordinary_partition_bounds {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V}
    [∀ i, Fintype (Vᵢ i)] [DecidableEq ι] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    (∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
        G.stallerGameDominationNumberFrom A) ∧
      (∀ i₀ : ι,
        (G.induce (Vᵢ i₀)).dominatorPassStallerGameDominationNumberFrom (partLocSet Vᵢ Eᵢ A i₀) +
          ∑ i ∈ Finset.univ.erase i₀,
            (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
          G.stallerGameDominationNumberFrom A) ∧
      (∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
        G.gameDominationNumberFrom A) := by
  refine partition_lower_bound_engine hdisj G.closedNeighborSet
    (fun i ↦ (G.induce (Vᵢ i)).closedNeighborSet)
    G.gameDominationNumberFrom G.stallerGameDominationNumberFrom
    (fun i ↦ (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom)
    (fun i ↦ (G.induce (Vᵢ i)).dominatorPassStallerGameDominationNumberFrom)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (uncovCard A) A rfl
  · intro B i v hv hsub
    apply hv
    intro u hu
    refine Or.inl (hsub ?_)
    rcases (mem_closedNeighborSet _ _ _).mp hu with rfl | hadj
    · exact G.self_mem_closedNeighborSet u.val
    · exact (G.mem_closedNeighborSet _ _).mpr (Or.inr hadj)
  · intro B j w hw
    ext u
    simp only [partLocSet, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.imp Or.inl id⟩
    rcases h with (hB | hN) | hE
    · exact Or.inl hB
    · rcases (G.mem_closedNeighborSet w u.val).mp hN with rfl | hadj
      · exact (hw u.property).elim
      · exact Or.inr (hbd j w hw ⟨hadj, u.property⟩)
    · exact Or.inr hE
  · intro B i w
    ext u
    simp only [partLocSet, Set.mem_ofPred_eq, Set.mem_union, mem_closedNeighborSet,
      Subtype.ext_iff, induce_adj]
    tauto
  · intro i B hall
    have huniv : B = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun u ↦ hall u ((G.induce (Vᵢ i)).self_mem_closedNeighborSet u)
    exact ⟨(G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom_of_eq_univ huniv,
      (G.induce (Vᵢ i)).dominatorPassStallerGameDominationNumberFrom_of_eq_univ huniv⟩
  · exact fun i B ↦
      dominatorPassGameDominationNumberFrom_le_dominatorPassStallerGameDominationNumberFrom
        (G.induce (Vᵢ i)) B
  · exact fun _ _ _ hv ↦ dominatorPassGameDominationNumberFrom_le_one_add hv
  · intro i B ⟨v, hv⟩
    exact exists_move_dominatorPassStallerGameDominationNumberFrom
      (fun hu ↦ hv (hu ▸ Set.subset_univ _))
  · intro B ⟨w, hw⟩
    exact G.exists_move_gameDominationNumberFrom (fun hu ↦ hw (hu ▸ Set.subset_univ _))
  · exact fun _ _ hw ↦ G.one_add_gameDominationNumberFrom_le hw

/-- **Boundary-Separated Partition Lower Bound** (Dominator-start ordinary domination game): across
pairwise-disjoint blocks `Vᵢ` whose external neighbors enter `Vᵢ i` only inside `Eᵢ i`,
$\sum_i \gamma_{\mathrm{g}}^{\mathrm{dp}}(G[V_i] \mid (A \cap V_i) \cup E_i) \le
\gamma_{\mathrm{g}}(G \mid A)$. -/
theorem sum_dominatorPass_le_gameDominationNumberFrom {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V}
    [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.gameDominationNumberFrom A := by
  classical exact (ordinary_partition_bounds hdisj hbd A).2.2

/-- **Boundary-Separated Partition Lower Bound** (Staller-start ordinary domination game): across
pairwise-disjoint blocks `Vᵢ` whose external neighbors enter `Vᵢ i` only inside `Eᵢ i`,
$\sum_i \gamma_{\mathrm{g}}^{\mathrm{dp}}(G[V_i] \mid (A \cap V_i) \cup E_i) \le
\gamma_{\mathrm{g}}'(G \mid A)$. -/
theorem sum_dominatorPass_le_stallerGameDominationNumberFrom {G : SimpleGraph V}
    {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.stallerGameDominationNumberFrom A := by
  classical exact (ordinary_partition_bounds hdisj hbd A).1

/-- Distinguished-block Staller-start lower bound for the ordinary domination game: Staller may
open in block `i₀`, giving $\gamma_{\mathrm{g}}^{\prime\,\mathrm{dp}}(G[V_{i_0}] \mid B_{i_0}) +
\sum_{i \ne i_0} \gamma_{\mathrm{g}}^{\mathrm{dp}}(G[V_i] \mid B_i) \le
\gamma_{\mathrm{g}}'(G \mid A)$. -/
theorem add_sum_erase_dominatorPass_le_stallerGameDominationNumberFrom [DecidableEq ι]
    {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)]
    (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) (i₀ : ι) :
    (G.induce (Vᵢ i₀)).dominatorPassStallerGameDominationNumberFrom
        {u : Vᵢ i₀ | u.val ∈ A ∨ u.val ∈ Eᵢ i₀} +
      ∑ i ∈ Finset.univ.erase i₀, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.stallerGameDominationNumberFrom A :=
  (ordinary_partition_bounds hdisj hbd A).2.1 i₀

/-- Global Dominator-start partition lower bound at `A = ∅`:
$\sum_i \gamma_{\mathrm{g}}^{\mathrm{dp}}(G[V_i] \mid E_i) \le \gamma_{\mathrm{g}}(G)$. -/
theorem sum_dominatorPass_le_gameDominationNumber {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V}
    [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom
        {u : Vᵢ i | u.val ∈ Eᵢ i} ≤
      G.gameDominationNumber := by
  rw [gameDominationNumber_def]
  refine (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_).trans
    (sum_dominatorPass_le_gameDominationNumberFrom hdisj hbd ∅)
  congr 1; ext; simp

/-- Global Staller-start partition lower bound at `A = ∅`:
$\sum_i \gamma_{\mathrm{g}}^{\mathrm{dp}}(G[V_i] \mid E_i) \le \gamma_{\mathrm{g}}'(G)$. -/
theorem sum_dominatorPass_le_stallerGameDominationNumber {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V}
    [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameDominationNumberFrom
        {u : Vᵢ i | u.val ∈ Eᵢ i} ≤
      G.stallerGameDominationNumber := by
  rw [stallerGameDominationNumber_def]
  refine (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_).trans
    (sum_dominatorPass_le_stallerGameDominationNumberFrom hdisj hbd ∅)
  congr 1; ext; simp

end OrdinaryPartition

section TotalPartition

variable {V ι : Type*} [Fintype V] [Fintype ι]

private lemma total_partition_bounds {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V}
    [∀ i, Fintype (Vᵢ i)] [DecidableEq ι] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    (∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
        G.stallerGameTotalDominationNumberFrom A) ∧
      (∀ i₀ : ι,
        (G.induce (Vᵢ i₀)).dominatorPassStallerGameTotalDominationNumberFrom
            (partLocSet Vᵢ Eᵢ A i₀) +
          ∑ i ∈ Finset.univ.erase i₀,
            (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
          G.stallerGameTotalDominationNumberFrom A) ∧
      (∑ i : ι,
          (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom (partLocSet Vᵢ Eᵢ A i) ≤
        G.gameTotalDominationNumberFrom A) := by
  refine partition_lower_bound_engine hdisj G.neighborSet
    (fun i ↦ (G.induce (Vᵢ i)).neighborSet)
    G.gameTotalDominationNumberFrom G.stallerGameTotalDominationNumberFrom
    (fun i ↦ (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom)
    (fun i ↦ (G.induce (Vᵢ i)).dominatorPassStallerGameTotalDominationNumberFrom)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (uncovCard A) A rfl
  · exact fun _ _ _ hv hsub ↦ hv fun _ hu ↦ Or.inl (hsub hu)
  · intro B j w hw
    ext u
    simp only [partLocSet, Set.mem_ofPred_eq, Set.mem_union]
    refine ⟨fun h ↦ ?_, fun h ↦ h.imp Or.inl id⟩
    rcases h with (hB | hN) | hE
    · exact Or.inl hB
    · exact Or.inr (hbd j w hw ⟨hN, u.property⟩)
    · exact Or.inr hE
  · intro B i w
    ext u
    simp only [partLocSet, Set.mem_ofPred_eq, Set.mem_union, mem_neighborSet, induce_adj]
    tauto
  · intro i B hall
    exact ⟨((G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom_eq_zero_iff B).mpr hall,
      ((G.induce (Vᵢ i)).dominatorPassStallerGameTotalDominationNumberFrom_eq_zero_iff B).mpr hall⟩
  · intro i B; exact
    dominatorPassGameTotalDominationNumberFrom_le_dominatorPassStallerGameTotalDominationNumberFrom
      (G.induce (Vᵢ i)) B
  · exact fun _ _ _ hv ↦ dominatorPassGameTotalDominationNumberFrom_le_one_add hv
  · exact fun _ _ hex ↦ exists_move_dominatorPassStallerGameTotalDominationNumberFrom hex
  · exact fun _ hex ↦ G.exists_move_gameTotalDominationNumberFrom hex
  · exact fun _ _ hw ↦ G.one_add_gameTotalDominationNumberFrom_le hw

/-- **Boundary-Separated Partition Lower Bound** (Dominator-start total domination game): across
pairwise-disjoint blocks `Vᵢ` whose external neighbors enter `Vᵢ i` only inside `Eᵢ i`,
$\sum_i \gamma_{\mathrm{tg}}^{\mathrm{dp}}(G[V_i] \mid (A \cap V_i) \cup E_i) \le
\gamma_{\mathrm{tg}}(G \mid A)$. -/
theorem sum_dominatorPassTotal_le_gameTotalDominationNumberFrom {G : SimpleGraph V}
    {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.gameTotalDominationNumberFrom A := by
  classical exact (total_partition_bounds hdisj hbd A).2.2

/-- **Boundary-Separated Partition Lower Bound** (Staller-start total domination game): across
pairwise-disjoint blocks `Vᵢ` whose external neighbors enter `Vᵢ i` only inside `Eᵢ i`,
$\sum_i \gamma_{\mathrm{tg}}^{\mathrm{dp}}(G[V_i] \mid (A \cap V_i) \cup E_i) \le
\gamma_{\mathrm{tg}}'(G \mid A)$. -/
theorem sum_dominatorPassTotal_le_stallerGameTotalDominationNumberFrom {G : SimpleGraph V}
    {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.stallerGameTotalDominationNumberFrom A := by
  classical exact (total_partition_bounds hdisj hbd A).1

/-- Distinguished-block Staller-start lower bound for the total domination game: Staller may open
in block `i₀`, giving $\gamma_{\mathrm{tg}}^{\prime\,\mathrm{dp}}(G[V_{i_0}] \mid B_{i_0}) +
\sum_{i \ne i_0} \gamma_{\mathrm{tg}}^{\mathrm{dp}}(G[V_i] \mid B_i) \le
\gamma_{\mathrm{tg}}'(G \mid A)$. -/
theorem add_sum_erase_dominatorPassTotal_le_stallerGameTotalDominationNumberFrom [DecidableEq ι]
    {G : SimpleGraph V} {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)]
    (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) (A : Set V) (i₀ : ι) :
    (G.induce (Vᵢ i₀)).dominatorPassStallerGameTotalDominationNumberFrom
        {u : Vᵢ i₀ | u.val ∈ A ∨ u.val ∈ Eᵢ i₀} +
      ∑ i ∈ Finset.univ.erase i₀, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom
        {u : Vᵢ i | u.val ∈ A ∨ u.val ∈ Eᵢ i} ≤
      G.stallerGameTotalDominationNumberFrom A :=
  (total_partition_bounds hdisj hbd A).2.1 i₀

/-- Global Dominator-start total partition lower bound at `A = ∅`:
$\sum_i \gamma_{\mathrm{tg}}^{\mathrm{dp}}(G[V_i] \mid E_i) \le \gamma_{\mathrm{tg}}(G)$. -/
theorem sum_dominatorPassTotal_le_gameTotalDominationNumber {G : SimpleGraph V}
    {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom
        {u : Vᵢ i | u.val ∈ Eᵢ i} ≤
      G.gameTotalDominationNumber := by
  rw [gameTotalDominationNumber_def]
  refine (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_).trans
    (sum_dominatorPassTotal_le_gameTotalDominationNumberFrom hdisj hbd ∅)
  congr 1; ext; simp

/-- Global Staller-start total partition lower bound at `A = ∅`:
$\sum_i \gamma_{\mathrm{tg}}^{\mathrm{dp}}(G[V_i] \mid E_i) \le \gamma_{\mathrm{tg}}'(G)$. -/
theorem sum_dominatorPassTotal_le_stallerGameTotalDominationNumber {G : SimpleGraph V}
    {Vᵢ Eᵢ : ι → Set V} [∀ i, Fintype (Vᵢ i)] (hdisj : Set.univ.PairwiseDisjoint Vᵢ)
    (hbd : ∀ (i : ι) (w : V), w ∉ Vᵢ i → G.neighborSet w ∩ Vᵢ i ⊆ Eᵢ i) :
    ∑ i : ι, (G.induce (Vᵢ i)).dominatorPassGameTotalDominationNumberFrom
        {u : Vᵢ i | u.val ∈ Eᵢ i} ≤
      G.stallerGameTotalDominationNumber := by
  rw [stallerGameTotalDominationNumber_def]
  refine (Finset.sum_le_sum fun i _ ↦ le_of_eq ?_).trans
    (sum_dominatorPassTotal_le_stallerGameTotalDominationNumberFrom hdisj hbd ∅)
  congr 1; ext; simp

end TotalPartition

end BoundaryPartition

end SimpleGraph

end
