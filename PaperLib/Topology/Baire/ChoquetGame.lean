module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Sets.Opens

import Mathlib.Data.Rat.Encodable

/-!
# Choquet and Banach–Mazur Topological Games

This module formalizes the Choquet (Banach–Mazur) game $G_X$ and Choquet spaces on an arbitrary
topological space $X$. Players I and II alternate nonempty open sets
$U_0 \supseteq V_0 \supseteq U_1 \supseteq V_1 \supseteq \cdots$; Player II wins when
$\bigcap_{n \in \mathbb{N}} V_n \neq \emptyset$, and Player I wins otherwise. We prove Oxtoby's
theorem characterizing Baire spaces by the nonexistence of a Player I winning strategy in $G_X$,
deduce that every Choquet space is Baire, establish permanence under homeomorphisms, open subspaces,
and dense $G_\delta$ subspaces, and give nontrivial witnesses on $\mathbb{Z}$ and $\mathbb{Q}$.

## Main declarations

- `TopologicalSpace.ChoquetPlayerOneStrategy`,
  `TopologicalSpace.ChoquetPlayerOneStrategy.IsWinning`: Player I strategies and winning condition.
- `TopologicalSpace.ChoquetPlayerTwoStrategy`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning`: Player II strategies and winning condition.
- `TopologicalSpace.IsChoquetSpace`, `TopologicalSpace.instIsChoquetSpaceOfIsEmpty`: Choquet space
  class and empty-space instance.
- `TopologicalSpace.baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy`,
  `TopologicalSpace.IsChoquetSpace.baireSpace`: Oxtoby's theorem and the Baire property of Choquet
  spaces.
- `TopologicalSpace.choquetScanMoves`, `TopologicalSpace.choquetScanMoves_ofFn`,
  `TopologicalSpace.liftSubspaceOpen`, `TopologicalSpace.comap_liftSubspaceOpen`:
  move-history scanning and canonical ambient open lifting for subspace strategy transfer.
- `Homeomorph.mapChoquetPlayerTwoStrategy`, `Homeomorph.isChoquetSpace_iff`,
  `IsOpen.isChoquetSpace`, `IsGδ.isChoquetSpace_of_dense`: permanence of Choquet spaces.
- `TopologicalSpace.isChoquetSpace_int`,
  `TopologicalSpace.exists_winning_choquetPlayerOneStrategy_rat`,
  `TopologicalSpace.not_isChoquetSpace_rat`: nontrivial witnesses on $\mathbb{Z}$ and $\mathbb{Q}$.

## Source correspondence

- Subsection: Choquet and Banach–Mazur games.
- Definition:
  `TopologicalSpace.ChoquetPlayerOneStrategy`,
  `TopologicalSpace.ChoquetPlayerOneStrategy.IsWinning`,
  `TopologicalSpace.ChoquetPlayerOneStrategy.iInter_eq_iInter_move`,
  `TopologicalSpace.ChoquetPlayerOneStrategy.isWinning_iff_iInter_move_eq_empty`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.iInter_move_eq_iInter`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.isWinning_iff_iInter_nonempty`,
  `TopologicalSpace.IsChoquetSpace`, `TopologicalSpace.instIsChoquetSpaceOfIsEmpty`.
- Theorem:
  `TopologicalSpace.baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy`,
  `TopologicalSpace.not_baireSpace_iff_exists_winning_choquetPlayerOneStrategy`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning.not_isWinning`,
  `TopologicalSpace.not_exists_winning_choquetPlayerOneStrategy_and_two`,
  `TopologicalSpace.IsChoquetSpace.baireSpace`.
- Theorem:
  `TopologicalSpace.choquetScanMoves`, `TopologicalSpace.choquetScanMoves_ofFn`,
  `TopologicalSpace.liftSubspaceOpen`, `TopologicalSpace.comap_liftSubspaceOpen`,
  `Homeomorph.mapChoquetPlayerTwoStrategy`, `Homeomorph.mapChoquetPlayerTwoStrategy_def`,
  `Homeomorph.mapChoquetPlayerTwoStrategy_move`, `Homeomorph.isChoquetSpace`,
  `Homeomorph.isChoquetSpace_iff`, `IsOpen.isChoquetSpace`, `IsGδ.isChoquetSpace_of_dense`,
  `TopologicalSpace.isChoquetSpace_of_discreteTopology`.
- Proposition: `TopologicalSpace.isChoquetSpace_int`,
  `TopologicalSpace.not_exists_winning_choquetPlayerOneStrategy_int`,
  `TopologicalSpace.exists_winning_choquetPlayerOneStrategy_rat`,
  `TopologicalSpace.not_isChoquetSpace_rat`.
-/

@[expose] public section

open Filter Set TopologicalSpace

namespace TopologicalSpace

section Games

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A strategy for Player I in the Choquet (Banach–Mazur) game $G_X$ on a topological space $X$:
Player I opens with a nonempty open set $\sigma([])$ and responds to any finite history $h$ of
Player II's moves followed by a nonempty open set $V \subseteq \sigma(h)$ with a nonempty open set
$\sigma(h \mathbin{+\!\!+} [V]) \subseteq V$. -/
@[ext]
structure ChoquetPlayerOneStrategy where
  /-- Player I's open-set response to history `[V_0, ..., V_{n-1}]` (`[]` at round $0$). -/
  move : List (Opens X) → Opens X
  /-- Player I's initial move $U_0 = \sigma([])$ is nonempty. -/
  move_nil_nonempty : (move [] : Set X).Nonempty
  /-- Whenever Player II plays a nonempty open set $V \subseteq \sigma(h)$, Player I's next move
  $\sigma(h \mathbin{+\!\!+} [V])$ is nonempty. -/
  move_concat_nonempty : ∀ (h : List (Opens X)) (V : Opens X),
    (V : Set X).Nonempty → V ≤ move h → (move (h ++ [V]) : Set X).Nonempty
  /-- Whenever Player II plays a nonempty open set $V \subseteq \sigma(h)$, Player I's next move
  satisfies $\sigma(h \mathbin{+\!\!+} [V]) \subseteq V$. -/
  move_concat_le : ∀ (h : List (Opens X)) (V : Opens X),
    (V : Set X).Nonempty → V ≤ move h → move (h ++ [V]) ≤ V

namespace ChoquetPlayerOneStrategy

/-- An empty topological space admits no `ChoquetPlayerOneStrategy`. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (ChoquetPlayerOneStrategy X) :=
  ⟨fun σ ↦ IsEmpty.false σ.move_nil_nonempty.some⟩

/-- A Player I strategy $\sigma$ in $G_X$ is *winning* if every legal counterplay $V$ by Player II
satisfies $\bigcap_{n \in \mathbb{N}} V_n = \emptyset$. -/
def IsWinning (σ : ChoquetPlayerOneStrategy X) : Prop :=
  ∀ V : ℕ → Opens X,
    (∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) →
    (⋂ n, (V n : Set X)) = ∅

/-- Definitional expansion of `TopologicalSpace.ChoquetPlayerOneStrategy.IsWinning`. -/
lemma isWinning_def (σ : ChoquetPlayerOneStrategy X) :
    σ.IsWinning = ∀ V : ℕ → Opens X,
      (∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) →
      (⋂ n, (V n : Set X)) = ∅ := rfl

/-- Logical characterization of `TopologicalSpace.ChoquetPlayerOneStrategy.IsWinning`. -/
@[simp, grind =]
lemma isWinning_iff {σ : ChoquetPlayerOneStrategy X} :
    σ.IsWinning ↔ ∀ V : ℕ → Opens X,
      (∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) →
      (⋂ n, (V n : Set X)) = ∅ := Iff.rfl

/-- Along any legal Player II counterplay $V$ against $\sigma$ in $G_X$, the intersection of
Player II's moves equals the intersection of Player I's moves. -/
theorem iInter_eq_iInter_move (σ : ChoquetPlayerOneStrategy X) {V : ℕ → Opens X}
    (hV : ∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) :
    (⋂ n, (V n : Set X)) = ⋂ n, (σ.move (List.ofFn (fun i : Fin n ↦ V i)) : Set X) := by
  refine Subset.antisymm (iInter_mono fun n ↦ (hV n).2) fun x hx ↦ mem_iInter.mpr fun n ↦ ?_
  have hx1 : x ∈ σ.move (List.ofFn (fun i : Fin (n + 1) ↦ V i)) := mem_iInter.mp hx (n + 1)
  rw [List.ofFn_succ', List.concat_eq_append] at hx1
  exact σ.move_concat_le _ (V n) (hV n).1 (hV n).2 hx1

/-- Equivalent characterization of `TopologicalSpace.ChoquetPlayerOneStrategy.IsWinning` via the
intersection of Player I's open moves. -/
theorem isWinning_iff_iInter_move_eq_empty {σ : ChoquetPlayerOneStrategy X} :
    σ.IsWinning ↔ ∀ V : ℕ → Opens X,
      (∀ n, (V n : Set X).Nonempty ∧ V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i))) →
      (⋂ n, (σ.move (List.ofFn (fun i : Fin n ↦ V i)) : Set X)) = ∅ :=
  forall_congr' fun _ ↦ imp_congr_right fun hV ↦ by rw [σ.iInter_eq_iInter_move hV]

end ChoquetPlayerOneStrategy

variable (X) in
/-- A strategy for Player II in the Choquet (Banach–Mazur) game $G_X$ on a topological space $X$:
to any finite history $h \mathbin{+\!\!+} [U]$ ending in a nonempty open move $U$ of Player I,
Player II responds with a nonempty open subset $\tau(h \mathbin{+\!\!+} [U]) \subseteq U$. -/
@[ext]
structure ChoquetPlayerTwoStrategy where
  /-- Player II's open-set response to a finite history `[U_0, ..., U_n]` of Player I's moves. -/
  move : List (Opens X) → Opens X
  /-- Player II's response $\tau(h \mathbin{+\!\!+} [U])$ to nonempty open $U$ is nonempty. -/
  move_concat_nonempty : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → (move (h ++ [U]) : Set X).Nonempty
  /-- Player II's response satisfies $\tau(h \mathbin{+\!\!+} [U]) \subseteq U$. -/
  move_concat_le : ∀ (h : List (Opens X)) (U : Opens X),
    (U : Set X).Nonempty → move (h ++ [U]) ≤ U

namespace ChoquetPlayerTwoStrategy

/-- The trivial Player II strategy in $G_X$ that echoes Player I's latest open move. -/
instance instInhabited : Inhabited (ChoquetPlayerTwoStrategy X) :=
  ⟨{ move := fun l ↦ l.getLastD ⊥
     move_concat_nonempty := fun _ _ hU ↦ by simpa using hU
     move_concat_le := fun _ _ _ ↦ by simp }⟩

/-- A Player II strategy $\tau$ in $G_X$ is *winning* if every legal play $U$ by Player I satisfies
$\bigcap_{n \in \mathbb{N}} \tau([U_0, \ldots, U_n]) \neq \emptyset$. -/
def IsWinning (τ : ChoquetPlayerTwoStrategy X) : Prop :=
  ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
    (∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
    (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set X)).Nonempty

/-- Definitional expansion of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning`. -/
lemma isWinning_def (τ : ChoquetPlayerTwoStrategy X) :
    τ.IsWinning = ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set X)).Nonempty := rfl

/-- Logical characterization of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning`. -/
@[simp, grind =]
lemma isWinning_iff {τ : ChoquetPlayerTwoStrategy X} :
    τ.IsWinning ↔ ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set X)).Nonempty := Iff.rfl

/-- Along any legal Player I play $U$ against $\tau$ in $G_X$, the intersection of Player II's
responses equals $\bigcap_{n \in \mathbb{N}} U_n$. -/
theorem iInter_move_eq_iInter (τ : ChoquetPlayerTwoStrategy X) {U : ℕ → Opens X}
    (hU0 : (U 0 : Set X).Nonempty)
    (hU : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) :
    (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set X)) = ⋂ n, (U n : Set X) := by
  have hUne : ∀ n, (U n : Set X).Nonempty := fun n ↦ Nat.casesOn n hU0 fun k ↦ (hU k).1
  refine Subset.antisymm (iInter_mono fun n ↦ ?_) fun x hx ↦
    mem_iInter.mpr fun n ↦ (hU n).2 (mem_iInter.mp hx (n + 1))
  rw [List.ofFn_succ', List.concat_eq_append]
  exact τ.move_concat_le _ (U n) (hUne n)

/-- Equivalent characterization of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinning` via
nonemptiness of $\bigcap_{n \in \mathbb{N}} U_n$. -/
theorem isWinning_iff_iInter_nonempty {τ : ChoquetPlayerTwoStrategy X} :
    τ.IsWinning ↔ ∀ U : ℕ → Opens X, (U 0 : Set X).Nonempty →
      (∀ n, (U (n + 1) : Set X).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (U n : Set X)).Nonempty :=
  forall_congr' fun _ ↦ imp_congr_right fun hU0 ↦ imp_congr_right fun hU ↦ by
    rw [τ.iInter_move_eq_iInter hU0 hU]

end ChoquetPlayerTwoStrategy

variable (X) in
/-- A topological space $X$ is a *Choquet space* if Player II has a winning strategy in $G_X$. -/
@[mk_iff]
class IsChoquetSpace : Prop where
  /-- Existence of a winning strategy for Player II in the Choquet game on $X$. -/
  exists_winningStrategy : ∃ τ : ChoquetPlayerTwoStrategy X, τ.IsWinning

/-- Any empty topological space is vacuously a Choquet space. -/
instance instIsChoquetSpaceOfIsEmpty [IsEmpty X] : IsChoquetSpace X :=
  ⟨default, fun _ ⟨x, _⟩ _ ↦ IsEmpty.elim ‹_› x⟩

/-- Every discrete topological space is a Choquet space: Player II shrinks Player I's nonempty move
to an open singleton. -/
theorem isChoquetSpace_of_discreteTopology [DiscreteTopology X] : IsChoquetSpace X := by
  classical
  let τ : ChoquetPlayerTwoStrategy X :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some U => if h : (U : Set X).Nonempty then ⟨{h.some}, isOpen_discrete _⟩ else ⊥
      move_concat_nonempty := fun _ _ hUne ↦ by simp [hUne]
      move_concat_le := fun _ _ hUne ↦ by
        simp only [List.getLast?_concat, hUne, ↓reduceDIte]
        exact singleton_subset_iff.mpr hUne.some_mem }
  refine ⟨τ, τ.isWinning_iff_iInter_nonempty.mpr fun U hU0 hU ↦ ⟨hU0.some, mem_iInter.mpr ?_⟩⟩
  have hUne : ∀ n, (U n : Set X).Nonempty := fun n ↦ Nat.casesOn n hU0 fun k ↦ (hU k).1
  have hanti : ∀ k, U (k + 1) ≤ U k := fun k ↦ (hU k).2.trans <| by
    rw [List.ofFn_succ', List.concat_eq_append]
    exact τ.move_concat_le _ (U k) (hUne k)
  have hsub1 : ∀ k, U (k + 1) ≤ U 1 :=
    fun k ↦ Nat.rec le_rfl (fun m ih ↦ (hanti (m + 1)).trans ih) k
  have hU1 : (U 1 : Set X) ⊆ {hU0.some} := fun y hy ↦ by
    simpa [τ, hU0] using (hU 0).2 hy
  exact fun n ↦ Nat.casesOn n hU0.some_mem fun k ↦
    let ⟨y, hy⟩ := (hU k).1; (mem_singleton_iff.mp (hU1 (hsub1 k hy))) ▸ hy

end Games

section Oxtoby

variable {X : Type*} [TopologicalSpace X]

private def oxtobyAdmissible (σ : ChoquetPlayerOneStrategy X) (h : List (Opens X))
    (S : Set (Opens X)) : Prop :=
  (∀ V ∈ S, (V : Set X).Nonempty ∧ V ≤ σ.move h) ∧
    S.PairwiseDisjoint (fun V ↦ (σ.move (h ++ [V]) : Set X))

private lemma exists_maximal_oxtobyAdmissible (σ : ChoquetPlayerOneStrategy X)
    (h : List (Opens X)) : ∃ C : Set (Opens X), Maximal (oxtobyAdmissible σ h) C := by
  refine zorn_subset {S | oxtobyAdmissible σ h S} fun c hc hchain ↦
    ⟨⋃₀ c, ⟨fun V ⟨s, hsc, hVs⟩ ↦ (hc hsc).1 V hVs, ?_⟩, fun _ hs ↦ subset_sUnion_of_mem hs⟩
  rintro V₁ ⟨s₁, hs₁c, hV₁⟩ V₂ ⟨s₂, hs₂c, hV₂⟩ hne
  rcases hchain.total hs₁c hs₂c with hle | hle
  · exact (hc hs₂c).2 (hle hV₁) hV₂ hne
  · exact (hc hs₁c).2 hV₁ (hle hV₂) hne

private lemma maximal_oxtobyAdmissible_inter_nonempty (σ : ChoquetPlayerOneStrategy X)
    (h : List (Opens X)) {C : Set (Opens X)} (hC : Maximal (oxtobyAdmissible σ h) C)
    {O : Opens X} (hOne : (O : Set X).Nonempty) (hOle : O ≤ σ.move h) :
    ((O : Set X) ∩ ⋃ V ∈ C, (σ.move (h ++ [V]) : Set X)).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hdisj_all : ∀ V ∈ C, Disjoint (O : Set X) (σ.move (h ++ [V]) : Set X) := fun V hVC ↦
    disjoint_iff_inter_eq_empty.mpr <| eq_empty_of_subset
      (inter_subset_inter_right _
        (subset_biUnion_of_mem (u := fun V ↦ (σ.move (h ++ [V]) : Set X)) hVC)) h_empty
  have hWO_ne : (σ.move (h ++ [O]) : Set X).Nonempty := σ.move_concat_nonempty h O hOne hOle
  have hWO_le : σ.move (h ++ [O]) ≤ O := σ.move_concat_le h O hOne hOle
  have hO_notMem : O ∉ C := fun hOC ↦
    let ⟨y, hy⟩ := hWO_ne; disjoint_left.mp ((hdisj_all O hOC).mono_left hWO_le) hy hy
  have hins : oxtobyAdmissible σ h (insert O C) :=
    ⟨fun V hV ↦ hV.elim (fun hEq ↦ hEq ▸ ⟨hOne, hOle⟩) (hC.prop.1 V),
      pairwiseDisjoint_insert.mpr ⟨hC.prop.2, fun V hVC _ ↦ (hdisj_all V hVC).mono_left hWO_le⟩⟩
  exact hO_notMem (hC.eq_of_subset hins (subset_insert O C) ▸ mem_insert O C)

/-- **Oxtoby's theorem**: a topological space $X$ is a Baire space if and only if Player I has no
winning strategy in the Choquet (Banach–Mazur) game $G_X$. -/
theorem baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy :
    BaireSpace X ↔ ¬ ∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning := by
  constructor
  · rintro hBaire ⟨σ, hwin⟩
    choose C hC using exists_maximal_oxtobyAdmissible σ
    let U₀ : Opens X := σ.move []
    let T : ℕ → Set (List (Opens X)) := fun n ↦
      Nat.rec {[]} (fun _ Tn ↦ {h' | ∃ h ∈ Tn, ∃ V ∈ C h, h' = h ++ [V]}) n
    have hT_props : ∀ n,
        (∀ h ∈ T n, h.length = n ∧ (σ.move h : Set X).Nonempty ∧ σ.move h ≤ U₀) ∧
        (T n).PairwiseDisjoint (fun h ↦ (σ.move h : Set X)) := by
      intro n
      induction n with
      | zero =>
        exact ⟨fun _ h ↦ h ▸ ⟨rfl, σ.move_nil_nonempty, le_rfl⟩, pairwiseDisjoint_singleton [] _⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, ht, V, hVC, rfl⟩
          obtain ⟨hlen, _, hleU₀⟩ := ih.1 h ht
          obtain ⟨hVne, hVle⟩ := (hC h).prop.1 V hVC
          exact ⟨by simp [hlen], σ.move_concat_nonempty h V hVne hVle,
            (σ.move_concat_le h V hVne hVle).trans (hVle.trans hleU₀)⟩
        · rintro _ ⟨h₁, hh₁, V₁, hV₁C, rfl⟩ _ ⟨h₂, hh₂, V₂, hV₂C, rfl⟩ hne
          by_cases hh : h₁ = h₂
          · subst hh; exact (hC h₁).prop.2 hV₁C hV₂C fun hV ↦ hne (by rw [hV])
          · have hle₁ : σ.move (h₁ ++ [V₁]) ≤ σ.move h₁ :=
              (σ.move_concat_le h₁ V₁ ((hC h₁).prop.1 V₁ hV₁C).1
                ((hC h₁).prop.1 V₁ hV₁C).2).trans ((hC h₁).prop.1 V₁ hV₁C).2
            have hle₂ : σ.move (h₂ ++ [V₂]) ≤ σ.move h₂ :=
              (σ.move_concat_le h₂ V₂ ((hC h₂).prop.1 V₂ hV₂C).1
                ((hC h₂).prop.1 V₂ hV₂C).2).trans ((hC h₂).prop.1 V₂ hV₂C).2
            exact (ih.2 hh₁ hh₂ hh).mono hle₁ hle₂
    let G : ℕ → Set X := fun n ↦ ⋃ h ∈ T n, (σ.move h : Set X)
    have hG_rel_dense : ∀ n (O : Opens X), (O : Set X).Nonempty → O ≤ U₀ →
        ((O : Set X) ∩ G n).Nonempty := by
      intro n
      induction n with
      | zero =>
        intro O hOne hOle
        have hG0 : G 0 = (U₀ : Set X) := by simp [G, T, U₀]
        rwa [hG0, inter_eq_self_of_subset_left hOle]
      | succ n ih =>
        intro O hOne hOle
        obtain ⟨y, hyO, hyGn⟩ := ih O hOne hOle
        obtain ⟨h, hh, hyWh⟩ := mem_iUnion₂.mp hyGn
        obtain ⟨z, ⟨hzO, _⟩, hzU⟩ := maximal_oxtobyAdmissible_inter_nonempty σ h (hC h)
          (O := O ⊓ σ.move h) ⟨y, hyO, hyWh⟩ inf_le_right
        obtain ⟨V, hVC, hzWV⟩ := mem_iUnion₂.mp hzU
        exact ⟨z, hzO, mem_iUnion₂.mpr ⟨h ++ [V], ⟨h, hh, V, hVC, rfl⟩, hzWV⟩⟩
    let D : ℕ → Set X := fun n ↦ G n ∪ (closure (U₀ : Set X))ᶜ
    have hD_open : ∀ n, IsOpen (D n) := fun n ↦
      (isOpen_biUnion fun h _ ↦ (σ.move h).isOpen).union isClosed_closure.isOpen_compl
    have hD_dense : ∀ n, Dense (D n) := fun n ↦ dense_iff_inter_open.mpr fun O hO hOne ↦ by
      by_cases hOU₀ : (O ∩ (U₀ : Set X)).Nonempty
      · obtain ⟨y, ⟨hyO, _⟩, hyGn⟩ := hG_rel_dense n (⟨O, hO⟩ ⊓ U₀) hOU₀ inf_le_right
        exact ⟨y, hyO, Or.inl hyGn⟩
      · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hOU₀
        obtain ⟨y, hyO⟩ := hOne
        exact ⟨y, hyO, Or.inr (disjoint_left.mp (hOU₀.closure_right hO) hyO)⟩
    obtain ⟨x, hxU₀, hxD⟩ := (dense_iInter_of_isOpen_nat hD_open hD_dense).inter_open_nonempty
      U₀ U₀.isOpen σ.move_nil_nonempty
    have hxG : ∀ n, ∃ h, h ∈ T n ∧ x ∈ σ.move h := fun n ↦
      (mem_iInter.mp hxD n).elim
        (fun hxGn ↦ let ⟨h, hh, hxWh⟩ := mem_iUnion₂.mp hxGn; ⟨h, hh, hxWh⟩)
        fun hxCompl ↦ False.elim (hxCompl (subset_closure hxU₀))
    choose hSeq hhSeq using hxG
    have hhSeq_uniq : ∀ n {h : List (Opens X)}, h ∈ T n → x ∈ σ.move h → h = hSeq n :=
      fun n h hh hxh ↦ by_contra fun hne ↦
        disjoint_left.mp ((hT_props n).2 hh (hhSeq n).1 hne) hxh (hhSeq n).2
    let V : ℕ → Opens X := fun n ↦ (hSeq (n + 1)).getLastD ⊥
    have hStep : ∀ n, hSeq (n + 1) = hSeq n ++ [V n] ∧ V n ∈ C (hSeq n) := by
      intro n
      obtain ⟨h', hh', w, hwC, hEq⟩ := (hhSeq (n + 1)).1
      have hxh' : x ∈ σ.move h' :=
        ((hC h').prop.1 w hwC).2 (σ.move_concat_le h' w ((hC h').prop.1 w hwC).1
          ((hC h').prop.1 w hwC).2 (hEq ▸ (hhSeq (n + 1)).2))
      have hh'_eq : h' = hSeq n := hhSeq_uniq n hh' hxh'
      subst hh'_eq
      have hVw : V n = w := by simp [V, hEq]
      exact ⟨hVw ▸ hEq, hVw ▸ hwC⟩
    have hhSeq_ofFn : ∀ n, hSeq n = List.ofFn (fun i : Fin n ↦ V i) := fun n ↦ by
      induction n with
      | zero => simpa [T] using (hhSeq 0).1
      | succ n ih => rw [(hStep n).1, ih, List.ofFn_succ', List.concat_eq_append]; rfl
    have hV_legal : ∀ n, (V n : Set X).Nonempty ∧
        V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i)) := fun n ↦ by
      rw [← hhSeq_ofFn n]; exact (hC (hSeq n)).prop.1 (V n) (hStep n).2
    have hx_mem_V : x ∈ ⋂ n, (V n : Set X) := mem_iInter.mpr fun n ↦
      σ.move_concat_le (hSeq n) (V n) (hV_legal n).1 (hhSeq_ofFn n ▸ (hV_legal n).2)
        ((hStep n).1 ▸ (hhSeq (n + 1)).2)
    exact (Set.Nonempty.ne_empty ⟨x, hx_mem_V⟩) (hwin V hV_legal)
  · intro hno
    rw [baireSpace_iff]
    by_contra hnotBaire; push Not at hnotBaire
    obtain ⟨f, ho, hd, hnotDense⟩ := hnotBaire
    rw [dense_iff_inter_open] at hnotDense; push Not at hnotDense
    obtain ⟨U₀s, hU₀o, hU₀ne, hU₀disj⟩ := hnotDense
    let U₀ : Opens X := ⟨U₀s, hU₀o⟩
    let D : ℕ → Opens X := fun n ↦ ⟨f n, ho n⟩
    let σ : ChoquetPlayerOneStrategy X :=
      { move := fun l ↦ match l.getLast? with
          | none => U₀
          | some V => V ⊓ D (l.length - 1)
        move_nil_nonempty := hU₀ne
        move_concat_nonempty := fun h V hVne _ ↦ by
          simp only [List.getLast?_concat, List.length_append, List.length_singleton,
            Nat.add_sub_cancel, Opens.coe_inf]
          exact (hd h.length).inter_open_nonempty V V.isOpen hVne
        move_concat_le := fun _ _ _ _ ↦ by simp }
    refine hno ⟨σ, fun V hV ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    have hxV : ∀ n, x ∈ V n := fun n ↦ mem_iInter.mp hx n
    have hxf : x ∈ ⋂ n, f n := mem_iInter.mpr fun n ↦ by
      have hle := (hV (n + 1)).2
      rw [List.ofFn_succ', List.concat_eq_append] at hle
      exact (by simpa [σ] using hle (hxV (n + 1)) : x ∈ V n ⊓ D n).2
    exact eq_empty_iff_forall_notMem.mp hU₀disj x ⟨(hV 0).2 (hxV 0), hxf⟩

/-- Contrapositive form of Oxtoby's theorem: $X$ fails to be a Baire space if and only if Player I
has a winning strategy in the Choquet game $G_X$. -/
theorem not_baireSpace_iff_exists_winning_choquetPlayerOneStrategy :
    ¬ BaireSpace X ↔ ∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning := by
  rw [baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy, Classical.not_not]

/-- If Player II has a winning strategy $\tau$ in $G_X$, then no Player I strategy $\sigma$ in $G_X$
is winning. -/
theorem ChoquetPlayerTwoStrategy.IsWinning.not_isWinning {τ : ChoquetPlayerTwoStrategy X}
    (hτ : τ.IsWinning) (σ : ChoquetPlayerOneStrategy X) : ¬ σ.IsWinning := by
  intro hσ
  let hist : ℕ → List (Opens X) × List (Opens X) := fun n ↦
    Nat.rec ([], []) (fun _ p ↦
      let hU' := p.1 ++ [σ.move p.2]; (hU', p.2 ++ [τ.move hU'])) n
  let U : ℕ → Opens X := fun n ↦ σ.move (hist n).2
  let V : ℕ → Opens X := fun n ↦ τ.move ((hist n).1 ++ [U n])
  have hhist_eq : ∀ n,
      (hist n).1 = List.ofFn (fun i : Fin n ↦ U i) ∧
      (hist n).2 = List.ofFn (fun i : Fin n ↦ V i) := fun n ↦ by
    induction n with
    | zero => simp [hist]
    | succ n ih =>
      exact ⟨by
          change (hist n).1 ++ [U n] = _
          rw [ih.1, List.ofFn_succ', List.concat_eq_append]; rfl,
        by
          change (hist n).2 ++ [V n] = _
          rw [ih.2, List.ofFn_succ', List.concat_eq_append]; rfl⟩
  have hUV : ∀ n, (U n : Set X).Nonempty ∧ (V n : Set X).Nonempty ∧ V n ≤ U n := fun n ↦ by
    induction n with
    | zero =>
      have hU0 : (U 0 : Set X).Nonempty := σ.move_nil_nonempty
      exact ⟨hU0, τ.move_concat_nonempty [] (U 0) hU0, τ.move_concat_le [] (U 0) hU0⟩
    | succ n ih =>
      have hUn1 := σ.move_concat_nonempty (hist n).2 (V n) ih.2.1 ih.2.2
      exact ⟨hUn1, τ.move_concat_nonempty (hist (n + 1)).1 (U (n + 1)) hUn1,
        τ.move_concat_le (hist (n + 1)).1 (U (n + 1)) hUn1⟩
  have hV_legal : ∀ n, (V n : Set X).Nonempty ∧
      V n ≤ σ.move (List.ofFn (fun i : Fin n ↦ V i)) := fun n ↦ by
    rw [← (hhist_eq n).2]; exact ⟨(hUV n).2.1, (hUV n).2.2⟩
  have hU_legal : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
    refine ⟨(hUV (n + 1)).1, ?_⟩
    rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [← (hhist_eq n).1]
    exact σ.move_concat_le (hist n).2 (V n) (hUV n).2.1 (hUV n).2.2
  have hV_eq : ∀ n, τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) = V n := fun n ↦ by
    rw [List.ofFn_succ', List.concat_eq_append, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [← (hhist_eq n).1]
  have hne := hτ U (hUV 0).1 hU_legal
  simp_rw [hV_eq] at hne
  exact hne.ne_empty (hσ V hV_legal)

/-- Player I and Player II cannot both possess winning strategies in the Choquet game $G_X$. -/
theorem not_exists_winning_choquetPlayerOneStrategy_and_two :
    ¬ ((∃ σ : ChoquetPlayerOneStrategy X, σ.IsWinning) ∧
        ∃ τ : ChoquetPlayerTwoStrategy X, τ.IsWinning) :=
  fun ⟨⟨σ, hσ⟩, ⟨_, hτ⟩⟩ ↦ hτ.not_isWinning σ hσ

/-- Every Choquet space is a Baire space. -/
instance (priority := 100) IsChoquetSpace.baireSpace [IsChoquetSpace X] : BaireSpace X :=
  let ⟨_, hτ⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  baireSpace_iff_not_exists_winning_choquetPlayerOneStrategy.mpr
    fun ⟨σ, hσ⟩ ↦ hτ.not_isWinning σ hσ

end Oxtoby
end TopologicalSpace

namespace Homeomorph

section Transfer

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma opensCongr_nonempty (e : X ≃ₜ Y) {U : Opens X} (hU : (U : Set X).Nonempty) :
    (e.opensCongr U : Set Y).Nonempty :=
  let ⟨x, hx⟩ := hU; ⟨e x, by simpa using hx⟩

/-- Pushforward of a `TopologicalSpace.ChoquetPlayerTwoStrategy` along a homeomorphism
$e : X \simeq_t Y$. -/
def mapChoquetPlayerTwoStrategy (e : X ≃ₜ Y) (τ : ChoquetPlayerTwoStrategy X) :
    ChoquetPlayerTwoStrategy Y where
  move l := e.opensCongr (τ.move (l.map e.symm.opensCongr))
  move_concat_nonempty _ _ hUne := by
    rw [List.map_append, List.map_singleton]
    exact e.opensCongr_nonempty (τ.move_concat_nonempty _ _ (e.symm.opensCongr_nonempty hUne))
  move_concat_le _ _ hUne := by
    rw [List.map_append, List.map_singleton]
    exact e.opensCongr.le_symm_apply.mp (τ.move_concat_le _ _ (e.symm.opensCongr_nonempty hUne))

/-- Definitional expansion of `Homeomorph.mapChoquetPlayerTwoStrategy`. -/
lemma mapChoquetPlayerTwoStrategy_def (e : X ≃ₜ Y) (τ : ChoquetPlayerTwoStrategy X) :
    e.mapChoquetPlayerTwoStrategy τ =
      ⟨fun l ↦ e.opensCongr (τ.move (l.map e.symm.opensCongr)),
        (e.mapChoquetPlayerTwoStrategy τ).move_concat_nonempty,
        (e.mapChoquetPlayerTwoStrategy τ).move_concat_le⟩ := rfl

/-- Evaluation of `Homeomorph.mapChoquetPlayerTwoStrategy` on a finite move history. -/
@[simp, grind =]
lemma mapChoquetPlayerTwoStrategy_move (e : X ≃ₜ Y) (τ : ChoquetPlayerTwoStrategy X)
    (l : List (Opens Y)) :
    (e.mapChoquetPlayerTwoStrategy τ).move l = e.opensCongr (τ.move (l.map e.symm.opensCongr)) :=
  rfl

/-- Transfer of `TopologicalSpace.IsChoquetSpace` along a homeomorphism $e : X \simeq_t Y$. -/
theorem isChoquetSpace (e : X ≃ₜ Y) [IsChoquetSpace X] : IsChoquetSpace Y := by
  obtain ⟨τ, hτ⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  refine ⟨e.mapChoquetPlayerTwoStrategy τ, fun U hU0 hUstep ↦ ?_⟩
  let UX : ℕ → Opens X := fun n ↦ e.symm.opensCongr (U n)
  have hmap : ∀ n, (List.ofFn (fun i : Fin n ↦ U i)).map e.symm.opensCongr =
      List.ofFn (fun i : Fin n ↦ UX i) := fun n ↦ by rw [List.map_ofFn]; rfl
  have hUX_step : ∀ n, (UX (n + 1) : Set X).Nonempty ∧
      UX (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ UX i)) := fun n ↦ by
    refine ⟨e.symm.opensCongr_nonempty (hUstep n).1, ?_⟩
    have hle := (hUstep n).2; rw [mapChoquetPlayerTwoStrategy_move, hmap (n + 1)] at hle
    exact e.opensCongr.symm_apply_le.mpr hle
  obtain ⟨x, hx⟩ := hτ UX (e.symm.opensCongr_nonempty hU0) hUX_step
  refine ⟨e x, mem_iInter.mpr fun n ↦ ?_⟩
  rw [mapChoquetPlayerTwoStrategy_move, hmap (n + 1)]; simpa using mem_iInter.mp hx n

/-- Homeomorphism invariance of `TopologicalSpace.IsChoquetSpace`. -/
theorem isChoquetSpace_iff (e : X ≃ₜ Y) : IsChoquetSpace X ↔ IsChoquetSpace Y :=
  ⟨fun _ ↦ e.isChoquetSpace, fun _ ↦ e.symm.isChoquetSpace⟩

end Transfer

end Homeomorph

namespace TopologicalSpace

section MoveScan

/-- Iteratively transforms a finite move history `l : List α` into a translated history of type
`List β` by folding `step` with the accumulated translated prefix at each round. -/
def choquetScanMoves {α β : Type*} (step : List β → α → β) (l : List α) : List β :=
  l.foldl (fun acc a ↦ acc ++ [step acc a]) []

/-- Definitional expansion of `TopologicalSpace.choquetScanMoves`. -/
lemma choquetScanMoves_def {α β : Type*} (step : List β → α → β) (l : List α) :
    choquetScanMoves step l = l.foldl (fun acc a ↦ acc ++ [step acc a]) [] :=
  rfl

/-- Scanning an empty move history yields the empty history. -/
@[simp, grind =]
lemma choquetScanMoves_nil {α β : Type*} (step : List β → α → β) :
    choquetScanMoves step ([] : List α) = [] :=
  rfl

/-- Appending a single move extends the scanned history by one application of `step`. -/
@[simp, grind =]
lemma choquetScanMoves_append_singleton {α β : Type*} (step : List β → α → β) (l : List α)
    (a : α) :
    choquetScanMoves step (l ++ [a]) =
      choquetScanMoves step l ++ [step (choquetScanMoves step l) a] := by
  simp [choquetScanMoves_def]

/-- Scanning preserves the length of a finite move history. -/
@[simp, grind =]
lemma choquetScanMoves_length {α β : Type*} (step : List β → α → β) (l : List α) :
    (choquetScanMoves step l).length = l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih => simp [ih]

/-- Scanning a prefix `List.ofFn (fun i : Fin n ↦ f i)` applies `step` recursively to each
scanned proper prefix and the corresponding move `f i`. -/
lemma choquetScanMoves_ofFn {α β : Type*} (step : List β → α → β) (f : ℕ → α) (n : ℕ) :
    choquetScanMoves step (List.ofFn (fun i : Fin n ↦ f i)) =
      List.ofFn (fun i : Fin n ↦
        step (choquetScanMoves step (List.ofFn (fun j : Fin i.val ↦ f j))) (f i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, choquetScanMoves_append_singleton,
      List.ofFn_succ', List.concat_eq_append]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact congrArg (· ++ _) ih

end MoveScan

section LiftSubspaceOpen

variable {X : Type*} [TopologicalSpace X]

/-- The largest open subset of $X$ whose trace on a subspace $s \subseteq X$ is contained in
(equivalently, equals) a given relatively open subset $u$ of $s$. -/
def liftSubspaceOpen {s : Set X} (u : Opens s) : Opens X :=
  sSup {W : Opens X | Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ W ≤ u}

/-- Definitional expansion of `TopologicalSpace.liftSubspaceOpen`. -/
lemma liftSubspaceOpen_def {s : Set X} (u : Opens s) :
    liftSubspaceOpen u =
      sSup {W : Opens X | Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ W ≤ u} :=
  rfl

/-- Pulling `TopologicalSpace.liftSubspaceOpen u` back along the subspace inclusion recovers `u`. -/
@[simp, grind =]
lemma comap_liftSubspaceOpen {s : Set X} (u : Opens s) :
    Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ (liftSubspaceOpen u) = u := by
  obtain ⟨W₀, hW₀o, hW₀eq⟩ := isOpen_induced_iff.mp u.isOpen
  refine Opens.ext (Set.ext fun y ↦ ?_)
  simp only [SetLike.mem_coe, Opens.mem_comap, ContinuousMap.coe_mk, liftSubspaceOpen_def,
    Opens.mem_sSup, mem_ofPred_eq]
  exact ⟨fun ⟨_, hW, hyW⟩ ↦ hW hyW, fun hyu ↦ ⟨⟨W₀, hW₀o⟩,
    fun z hz ↦ Set.ext_iff.mp hW₀eq z |>.mp hz, Set.ext_iff.mp hW₀eq.symm y |>.mp hyu⟩⟩

/-- A subtype point `y : s` lies in `u` if and only if its ambient value `y.1` lies in
`TopologicalSpace.liftSubspaceOpen u`. -/
@[simp, grind =]
lemma coe_mem_liftSubspaceOpen_iff {s : Set X} {u : Opens s} {y : s} :
    y.val ∈ liftSubspaceOpen u ↔ y ∈ u := by
  change y ∈ Opens.comap ⟨Subtype.val, continuous_subtypeVal⟩ (liftSubspaceOpen u) ↔ y ∈ u
  rw [comap_liftSubspaceOpen]

/-- If `y ∈ u` for a relatively open set `u : Opens s`, then `y.1 ∈ liftSubspaceOpen u`. -/
lemma mem_liftSubspaceOpen {s : Set X} {u : Opens s} {y : s} (hy : y ∈ u) :
    y.val ∈ liftSubspaceOpen u :=
  coe_mem_liftSubspaceOpen_iff.mpr hy

end LiftSubspaceOpen

end TopologicalSpace

section Subspaces

variable {X : Type*} [TopologicalSpace X]

/-- Every open subset of a Choquet space is a Choquet space in the subspace topology. -/
theorem IsOpen.isChoquetSpace [IsChoquetSpace X] {s : Set X} (hs : IsOpen s) :
    IsChoquetSpace s := by
  obtain ⟨τX, hτX⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  let valMap : C(s, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let pushOpen : Opens s → Opens X :=
    fun u ↦ ⟨Subtype.val '' (u : Set s), hs.isOpenMap_subtypeVal u u.isOpen⟩
  let τs : ChoquetPlayerTwoStrategy s :=
    { move := fun l ↦ Opens.comap valMap (τX.move (l.map pushOpen))
      move_concat_nonempty := fun h u hune ↦ by
        rw [List.map_append, List.map_singleton]
        obtain ⟨z, hz⟩ := τX.move_concat_nonempty (h.map pushOpen) (pushOpen u) (hune.image _)
        obtain ⟨y, _, rfl⟩ := τX.move_concat_le (h.map pushOpen) (pushOpen u) (hune.image _) hz
        exact ⟨y, hz⟩
      move_concat_le := fun h u hune y hy ↦ by
        rw [List.map_append, List.map_singleton] at hy
        obtain ⟨y', hy', hy_eq⟩ := τX.move_concat_le (h.map pushOpen) (pushOpen u) (hune.image _) hy
        exact Subtype.val_injective hy_eq ▸ hy' }
  refine ⟨τs, fun u hu0 hustep ↦ ?_⟩
  have hpush_ne : ∀ n, (pushOpen (u n) : Set X).Nonempty := fun n ↦
    (Nat.casesOn n hu0 fun k ↦ (hustep k).1 : (u n : Set s).Nonempty).image Subtype.val
  have hmap_ofFn : ∀ n, (List.ofFn (fun i : Fin n ↦ u i)).map pushOpen =
      List.ofFn (fun i : Fin n ↦ pushOpen (u i)) := fun n ↦ by rw [List.map_ofFn]; rfl
  have hUX_step : ∀ n, (pushOpen (u (n + 1)) : Set X).Nonempty ∧
      pushOpen (u (n + 1)) ≤ τX.move (List.ofFn (fun i : Fin (n + 1) ↦ pushOpen (u i))) := by
    refine fun n ↦ ⟨hpush_ne (n + 1), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyV : y.val ∈ τX.move ((List.ofFn (fun i : Fin (n + 1) ↦ u i)).map pushOpen) :=
      (hustep n).2 hy
    rwa [hmap_ofFn (n + 1)] at hyV
  obtain ⟨z, hz⟩ := hτX (fun n ↦ pushOpen (u n)) (hpush_ne 0) hUX_step
  have hle0 : τX.move (List.ofFn (fun i : Fin 1 ↦ pushOpen (u i))) ≤ pushOpen (u 0) := by
    rw [List.ofFn_succ', List.concat_eq_append]
    exact τX.move_concat_le [] (pushOpen (u 0)) (hpush_ne 0)
  obtain ⟨y₀, _, rfl⟩ := hle0 (mem_iInter.mp hz 0)
  refine ⟨y₀, mem_iInter.mpr fun n ↦ ?_⟩
  change y₀.val ∈ τX.move ((List.ofFn (fun i : Fin (n + 1) ↦ u i)).map pushOpen)
  rw [hmap_ofFn (n + 1)]; exact mem_iInter.mp hz n

/-- Every dense $G_\delta$ subset of a Choquet space is a Choquet space in the subspace topology. -/
theorem IsGδ.isChoquetSpace_of_dense [IsChoquetSpace X] {s : Set X} (hs : IsGδ s)
    (hd : Dense s) : IsChoquetSpace s := by
  classical
  obtain ⟨τX, hτX⟩ := IsChoquetSpace.exists_winningStrategy (X := X)
  obtain ⟨Gs, hGs_open, hs_eq⟩ := hs.eq_iInter_nat
  let G : ℕ → Opens X := fun n ↦ ⟨Gs n, hGs_open n⟩
  let valMap : C(s, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let stepFn : List (Opens X) → Opens s → Opens X := fun acc u_next ↦
    liftSubspaceOpen u_next ⊓ G acc.length ⊓ (if acc.isEmpty then ⊤ else τX.move acc)
  let rawMove : List (Opens s) → Opens s :=
    fun l ↦ Opens.comap valMap (τX.move (choquetScanMoves stepFn l))
  let τs : ChoquetPlayerTwoStrategy s :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊥
        | some u => if (rawMove l : Set s).Nonempty ∧ rawMove l ≤ u then rawMove l else u
      move_concat_nonempty := fun _ u hune ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.1, hune]
      move_concat_le := fun _ _ _ ↦ by
        simp only [List.getLast?_concat]; split_ifs with hcond; exacts [hcond.2, le_rfl] }
  refine ⟨τs, fun u hu0 hustep ↦ ?_⟩
  let U : ℕ → Opens X := fun n ↦
    stepFn (choquetScanMoves stepFn (List.ofFn (fun j : Fin n ↦ u j))) (u n)
  have hsim : ∀ n, choquetScanMoves stepFn (List.ofFn (fun i : Fin n ↦ u i)) =
      List.ofFn (fun i : Fin n ↦ U i) := fun n ↦ choquetScanMoves_ofFn stepFn u n
  have hUn_eq : ∀ n, U n = liftSubspaceOpen (u n) ⊓ G n ⊓
      (if n = 0 then ⊤ else τX.move (List.ofFn (fun i : Fin n ↦ U i))) := fun n ↦ by
    dsimp only [U, stepFn]
    rw [choquetScanMoves_length, List.length_ofFn, hsim n]
    cases n with
    | zero => simp only [List.ofFn_zero, List.isEmpty_nil, ↓reduceIte]
    | succ k =>
      have hne : (List.ofFn (fun i : Fin (k + 1) ↦ U i)).isEmpty = false := by simp
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false]; rfl
  have hraw_eq : ∀ n, (U n : Set X).Nonempty →
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ u i)) := fun n hUne ↦ by
    let Vn : Opens X := τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ u i)))
    have hVn_ne : (Vn : Set X).Nonempty := by
      dsimp only [Vn]; rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
      exact τX.move_concat_nonempty _ (U n) hUne
    obtain ⟨z, hzVn, hzs⟩ := hd.inter_open_nonempty (Vn : Set X) Vn.isOpen hVn_ne
    have hraw_ne : (rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) : Set s).Nonempty :=
      ⟨⟨z, hzs⟩, hzVn⟩
    have hraw_le : rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) ≤ u n := by
      have hleX : Vn ≤ liftSubspaceOpen (u n) := by
        dsimp only [Vn]; rw [hsim (n + 1), List.ofFn_succ', List.concat_eq_append]
        exact (τX.move_concat_le _ (U n) hUne).trans (hUn_eq n ▸ inf_le_left.trans inf_le_left)
      exact (Opens.comap_mono valMap hleX).trans (comap_liftSubspaceOpen (u n)).le
    have hlast : (List.ofFn (fun i : Fin (n + 1) ↦ u i)).getLast? = some (u n) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLast?_concat]; rfl
    simp only [τs, hlast, hraw_ne, hraw_le, and_self, ↓reduceIte]
  have hU_valid : ∀ n, (U n : Set X).Nonempty ∧
      rawMove (List.ofFn (fun i : Fin (n + 1) ↦ u i)) =
        τs.move (List.ofFn (fun i : Fin (n + 1) ↦ u i)) := fun n ↦ by
    induction n with
    | zero =>
      obtain ⟨y₀, hy₀⟩ := hu0
      have hU0_ne : (U 0 : Set X).Nonempty := by
        rw [hUn_eq 0]
        exact ⟨y₀.val, ⟨mem_liftSubspaceOpen hy₀, mem_iInter.mp (hs_eq ▸ y₀.property) 0⟩, trivial⟩
      exact ⟨hU0_ne, hraw_eq 0 hU0_ne⟩
    | succ k ih =>
      obtain ⟨yk, hyk⟩ := (hustep k).1
      have hyk_prev : yk.val ∈ τX.move (List.ofFn (fun i : Fin (k + 1) ↦ U i)) := by
        have h1 : yk ∈ rawMove (List.ofFn (fun i : Fin (k + 1) ↦ u i)) := ih.2 ▸ (hustep k).2 hyk
        rwa [← hsim (k + 1)]
      have hUk_ne : (U (k + 1) : Set X).Nonempty := by
        rw [hUn_eq (k + 1)]
        exact ⟨yk.val, ⟨mem_liftSubspaceOpen hyk, mem_iInter.mp (hs_eq ▸ yk.property) (k + 1)⟩,
          by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact hyk_prev⟩
      exact ⟨hUk_ne, hraw_eq (k + 1) hUk_ne⟩
  have hUX_step : ∀ n, (U (n + 1) : Set X).Nonempty ∧
      U (n + 1) ≤ τX.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦
    ⟨(hU_valid (n + 1)).1, by rw [hUn_eq (n + 1)]; simp⟩
  obtain ⟨z, hz⟩ := hτX U (hU_valid 0).1 hUX_step
  have hzs : z ∈ s := hs_eq ▸ mem_iInter.mpr fun n ↦ by
    have hleU : τX.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) ≤ U n := by
      rw [List.ofFn_succ', List.concat_eq_append]
      exact τX.move_concat_le _ (U n) (hU_valid n).1
    exact (hUn_eq n ▸ inf_le_left.trans inf_le_right : U n ≤ G n) (hleU (mem_iInter.mp hz n))
  refine ⟨⟨z, hzs⟩, mem_iInter.mpr fun n ↦ ?_⟩
  rw [← (hU_valid n).2]
  change z ∈ τX.move (choquetScanMoves stepFn (List.ofFn (fun i : Fin (n + 1) ↦ u i)))
  rw [hsim (n + 1)]; exact mem_iInter.mp hz n

end Subspaces

namespace TopologicalSpace

section Witnesses

/-- Positive witness on $\mathbb{Z}$: the discrete space of integers is a Choquet space. -/
theorem isChoquetSpace_int : IsChoquetSpace ℤ := isChoquetSpace_of_discreteTopology

/-- Negative witness on $\mathbb{Z}$: Player I has no winning strategy in $G_{\mathbb{Z}}$. -/
theorem not_exists_winning_choquetPlayerOneStrategy_int :
    ¬ ∃ σ : ChoquetPlayerOneStrategy ℤ, σ.IsWinning := fun h ↦
  not_exists_winning_choquetPlayerOneStrategy_and_two ⟨h, isChoquetSpace_int.exists_winningStrategy⟩

/-- Player I has a winning strategy in the Choquet (Banach–Mazur) game on $\mathbb{Q}$. -/
theorem exists_winning_choquetPlayerOneStrategy_rat :
    ∃ σ : ChoquetPlayerOneStrategy ℚ, σ.IsWinning := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  have hdense_compl : ∀ q : ℚ, Dense ({q}ᶜ : Set ℚ) := fun q ↦ Metric.dense_iff.mpr fun x r hr ↦ by
    by_cases hxq : x = q
    · subst hxq
      obtain ⟨y, hxy, hyr⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + r by linarith)
      refine ⟨y, ?_, ne_of_gt (Rat.cast_lt.mp hxy)⟩
      rw [Metric.mem_ball, Rat.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; linarith
    · exact ⟨x, Metric.mem_ball_self hr, hxq⟩
  let D : ℕ → Opens ℚ := fun n ↦ ⟨{e n}ᶜ, isClosed_singleton.isOpen_compl⟩
  let σ : ChoquetPlayerOneStrategy ℚ :=
    { move := fun l ↦ match l.getLast? with
        | none => ⊤
        | some V => V ⊓ D (l.length - 1)
      move_nil_nonempty := ⟨0, trivial⟩
      move_concat_nonempty := fun h V hVne _ ↦ by
        simp only [List.getLast?_concat, List.length_append, List.length_singleton,
          Nat.add_sub_cancel, Opens.coe_inf]
        exact (hdense_compl (e h.length)).inter_open_nonempty V V.isOpen hVne
      move_concat_le := fun _ _ _ _ ↦ by simp }
  refine ⟨σ, fun V hV ↦ eq_empty_iff_forall_notMem.mpr fun q hq ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he q
  have hle := (hV (n + 1)).2
  rw [List.ofFn_succ', List.concat_eq_append] at hle
  exact (by simpa [σ] using hle (mem_iInter.mp hq (n + 1)) : e n ∈ V n ⊓ D n).2 rfl

/-- The space $\mathbb{Q}$ of rational numbers is not a Choquet space. -/
theorem not_isChoquetSpace_rat : ¬ IsChoquetSpace ℚ := fun h ↦
  not_exists_winning_choquetPlayerOneStrategy_and_two
    ⟨exists_winning_choquetPlayerOneStrategy_rat, h.exists_winningStrategy⟩

end Witnesses

end TopologicalSpace
