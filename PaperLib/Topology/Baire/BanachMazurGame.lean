module

public import PaperLib.Topology.Baire.ChoquetGame

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Banach–Mazur Games for Comeagre Sets and Metric Open-Ball Strategies

This module formalizes the Banach–Mazur game $G^{**}(H)$ for an arbitrary target subset $H$ of a
topological space $T$, building directly on `TopologicalSpace.ChoquetPlayerTwoStrategy` from
`PaperLib.Topology.Baire.ChoquetGame`. Players I and II alternate nonempty open sets
$U_0 \supseteq V_0 \supseteq U_1 \supseteq V_1 \supseteq \cdots$, and Player II wins for $H$ when
$\bigcap_{n \in \mathbb{N}} V_n \subseteq H$. We prove the Oxtoby–Kechris theorem characterizing
residual (comeagre) sets $H \in \mathcal{R}(T)$ by the existence of a winning Player II strategy
for $H$, establish its equivalence with the open-ball Banach–Mazur game on any pseudometric space
together with a round-indexed ball-strategy criterion, prove the shrinking closed-ball singleton
intersection lemma on complete metric spaces, and exhibit nontrivial positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.isWinningFor_iff_iInter_subset`,
  `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor.mono`: Player II winning condition for a
  target set $H$.
- `TopologicalSpace.HasWinningBanachMazurStrategyII`,
  `TopologicalSpace.HasWinningBanachMazurStrategyII.mono`: existence of a Player II winning
  strategy for $H$.
- `TopologicalSpace.mem_residual_iff_hasWinningBanachMazurStrategyII`: Oxtoby–Kechris theorem
  characterizing comeagre subsets of an arbitrary topological space via Player II strategies.
- `TopologicalSpace.MetricBanachMazurStrategyII`,
  `TopologicalSpace.MetricBanachMazurStrategyII.IsWinningFor`,
  `TopologicalSpace.HasWinningMetricBanachMazurStrategyII`: open-ball Banach–Mazur strategies on a
  pseudometric space.
- `TopologicalSpace.mem_residual_iff_hasWinningMetricBanachMazurStrategyII`,
  `TopologicalSpace.mem_residual_of_ball_strategy`: equivalence of comeagreness with open-ball
  winning strategies and round-indexed ball-strategy criterion.
- `Metric.exists_iInter_closedBall_eq_singleton`,
  `Metric.exists_iInter_ball_eq_singleton_of_closedBall_subset`: shrinking closed-ball singleton
  intersection lemmas on complete metric spaces.
- `TopologicalSpace.hasWinningBanachMazurStrategyII_compl_singleton_real`,
  `TopologicalSpace.hasWinningMetricBanachMazurStrategyII_compl_singleton_real`,
  `TopologicalSpace.not_hasWinningBanachMazurStrategyII_singleton_real`,
  `TopologicalSpace.not_hasWinningMetricBanachMazurStrategyII_singleton_real`: nontrivial positive
  and negative witnesses on $\mathbb{R}$.

## Source correspondence

- Subsection: Banach–Mazur games for comeagre sets
  and metric open-ball strategies.
- Definition: `ChoquetPlayerTwoStrategy.IsWinningFor`,
  `isWinningFor_def`, `isWinningFor_iff`, `isWinningFor_iff_iInter_subset`, `IsWinningFor.mono`,
  `HasWinningBanachMazurStrategyII`, `hasWinningBanachMazurStrategyII_def`,
  `hasWinningBanachMazurStrategyII_iff`, `HasWinningBanachMazurStrategyII.mono`.
- Theorem:
  `TopologicalSpace.mem_residual_iff_hasWinningBanachMazurStrategyII`.
- Definition: `MetricBanachMazurStrategyII`,
  `instInhabited`, `IsWinningFor`, `isWinningFor_def`, `isWinningFor_iff`,
  `iInter_move_eq_iInter`, `isWinningFor_iff_iInter_subset`, `IsWinningFor.mono`,
  `HasWinningMetricBanachMazurStrategyII`, `hasWinningMetricBanachMazurStrategyII_def`,
  `hasWinningMetricBanachMazurStrategyII_iff`, `HasWinningMetricBanachMazurStrategyII.mono`.
- Theorem:
  `TopologicalSpace.mem_residual_iff_hasWinningMetricBanachMazurStrategyII`,
  `TopologicalSpace.mem_residual_of_ball_strategy`.
- Proposition:
  `Metric.exists_iInter_closedBall_eq_singleton`,
  `Metric.exists_iInter_ball_eq_singleton_of_closedBall_subset`.
- Proposition:
  `TopologicalSpace.hasWinningBanachMazurStrategyII_compl_singleton_real`,
  `TopologicalSpace.hasWinningMetricBanachMazurStrategyII_compl_singleton_real`,
  `TopologicalSpace.not_hasWinningBanachMazurStrategyII_singleton_real`,
  `TopologicalSpace.not_hasWinningMetricBanachMazurStrategyII_singleton_real`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace TopologicalSpace

section BanachMazurGame

variable {T : Type*} [TopologicalSpace T]

namespace ChoquetPlayerTwoStrategy

/-- A Player II strategy $\tau$ is *winning for a target set $H \subseteq T$* in the Banach–Mazur
game on $T$ if every legal Player I play $U$ against $\tau$ satisfies
$\bigcap_{n \in \mathbb{N}} \tau([U_0, \ldots, U_n]) \subseteq H$. -/
def IsWinningFor (τ : ChoquetPlayerTwoStrategy T) (H : Set T) : Prop :=
  ∀ U : ℕ → Opens T, (U 0 : Set T).Nonempty →
    (∀ n, (U (n + 1) : Set T).Nonempty ∧
      U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
    (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set T)) ⊆ H

/-- Definitional expansion of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor`. -/
lemma isWinningFor_def (τ : ChoquetPlayerTwoStrategy T) (H : Set T) :
    τ.IsWinningFor H = ∀ U : ℕ → Opens T, (U 0 : Set T).Nonempty →
      (∀ n, (U (n + 1) : Set T).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set T)) ⊆ H :=
  rfl

/-- Logical characterization of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor`. -/
@[simp, grind =]
lemma isWinningFor_iff {τ : ChoquetPlayerTwoStrategy T} {H : Set T} :
    τ.IsWinningFor H ↔ ∀ U : ℕ → Opens T, (U 0 : Set T).Nonempty →
      (∀ n, (U (n + 1) : Set T).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set T)) ⊆ H :=
  Iff.rfl

/-- Equivalent characterization of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor` via
inclusion of $\bigcap_{n \in \mathbb{N}} U_n$ in $H$. -/
theorem isWinningFor_iff_iInter_subset {τ : ChoquetPlayerTwoStrategy T} {H : Set T} :
    τ.IsWinningFor H ↔ ∀ U : ℕ → Opens T, (U 0 : Set T).Nonempty →
      (∀ n, (U (n + 1) : Set T).Nonempty ∧
        U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i))) →
      (⋂ n, (U n : Set T)) ⊆ H :=
  forall_congr' fun _ ↦ imp_congr_right fun hU0 ↦ imp_congr_right fun hU ↦ by
    rw [τ.iInter_move_eq_iInter hU0 hU]

/-- Monotonicity of `TopologicalSpace.ChoquetPlayerTwoStrategy.IsWinningFor` in the target set. -/
theorem IsWinningFor.mono {τ : ChoquetPlayerTwoStrategy T} {H₁ H₂ : Set T}
    (hτ : τ.IsWinningFor H₁) (hH : H₁ ⊆ H₂) : τ.IsWinningFor H₂ :=
  fun U hU0 hU ↦ (hτ U hU0 hU).trans hH

end ChoquetPlayerTwoStrategy

/-- Player II has a winning strategy for the target set $H \subseteq T$ in the topological
Banach–Mazur game on $T$. -/
def HasWinningBanachMazurStrategyII (H : Set T) : Prop :=
  ∃ τ : ChoquetPlayerTwoStrategy T, τ.IsWinningFor H

/-- Definitional expansion of `TopologicalSpace.HasWinningBanachMazurStrategyII`. -/
lemma hasWinningBanachMazurStrategyII_def (H : Set T) :
    HasWinningBanachMazurStrategyII H = ∃ τ : ChoquetPlayerTwoStrategy T, τ.IsWinningFor H :=
  rfl

/-- Logical characterization of `TopologicalSpace.HasWinningBanachMazurStrategyII`. -/
@[simp, grind =]
lemma hasWinningBanachMazurStrategyII_iff {H : Set T} :
    HasWinningBanachMazurStrategyII H ↔ ∃ τ : ChoquetPlayerTwoStrategy T, τ.IsWinningFor H :=
  Iff.rfl

/-- Monotonicity of `TopologicalSpace.HasWinningBanachMazurStrategyII` in the target set. -/
theorem HasWinningBanachMazurStrategyII.mono {H₁ H₂ : Set T}
    (h : HasWinningBanachMazurStrategyII H₁) (hH : H₁ ⊆ H₂) :
    HasWinningBanachMazurStrategyII H₂ :=
  let ⟨τ, hτ⟩ := h; ⟨τ, hτ.mono hH⟩

private lemma exists_dense_open_seq_of_mem_residual {H : Set T} (hH : H ∈ residual T) :
    ∃ D : ℕ → Opens T, (∀ n, Dense (D n : Set T)) ∧ (⋂ n, (D n : Set T)) ⊆ H := by
  rw [mem_residual_iff] at hH
  obtain ⟨S, hSo, hSd, hSct, hSH⟩ := hH
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ ↦ ⊤, fun _ ↦ dense_univ, by simpa using hSH⟩
  · obtain ⟨f, rfl⟩ := hSct.exists_eq_range hSne
    exact ⟨fun n ↦ ⟨f n, hSo _ ⟨n, rfl⟩⟩, fun n ↦ hSd _ ⟨n, rfl⟩,
      by simpa [sInter_range] using hSH⟩

private def bmBound (τ : ChoquetPlayerTwoStrategy T) (h : List (Opens T)) : Opens T :=
  if h.isEmpty then ⊤ else τ.move h

private lemma bmBound_append_singleton (τ : ChoquetPlayerTwoStrategy T) (h : List (Opens T))
    (U : Opens T) : bmBound τ (h ++ [U]) = τ.move (h ++ [U]) := by
  simp [bmBound]

private def bmAdmissible (τ : ChoquetPlayerTwoStrategy T) (h : List (Opens T))
    (S : Set (Opens T)) : Prop :=
  (∀ U ∈ S, (U : Set T).Nonempty ∧ U ≤ bmBound τ h) ∧
    S.PairwiseDisjoint (fun U ↦ (τ.move (h ++ [U]) : Set T))

private lemma exists_maximal_bmAdmissible (τ : ChoquetPlayerTwoStrategy T) (h : List (Opens T)) :
    ∃ C : Set (Opens T), Maximal (bmAdmissible τ h) C := by
  refine zorn_subset {S | bmAdmissible τ h S} fun c hc hchain ↦
    ⟨⋃₀ c, ⟨fun U ⟨s, hsc, hUs⟩ ↦ (hc hsc).1 U hUs, ?_⟩,
      fun _ hs ↦ subset_sUnion_of_mem hs⟩
  rintro U₁ ⟨s₁, hs₁c, hU₁⟩ U₂ ⟨s₂, hs₂c, hU₂⟩ hne
  rcases hchain.total hs₁c hs₂c with hle | hle
  · exact (hc hs₂c).2 (hle hU₁) hU₂ hne
  · exact (hc hs₁c).2 hU₁ (hle hU₂) hne

private lemma maximal_bmAdmissible_inter_nonempty (τ : ChoquetPlayerTwoStrategy T)
    (h : List (Opens T)) {C : Set (Opens T)} (hC : Maximal (bmAdmissible τ h) C)
    {O : Opens T} (hOne : (O : Set T).Nonempty) (hOle : O ≤ bmBound τ h) :
    ((O : Set T) ∩ ⋃ U ∈ C, (τ.move (h ++ [U]) : Set T)).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  have hdisj_all : ∀ U ∈ C, Disjoint (O : Set T) (τ.move (h ++ [U]) : Set T) := fun U hUC ↦
    disjoint_iff_inter_eq_empty.mpr <| eq_empty_of_subset
      (inter_subset_inter_right _
        (subset_biUnion_of_mem (u := fun U ↦ (τ.move (h ++ [U]) : Set T)) hUC)) h_empty
  have hWO_ne : (τ.move (h ++ [O]) : Set T).Nonempty := τ.move_concat_nonempty h O hOne
  have hWO_le : τ.move (h ++ [O]) ≤ O := τ.move_concat_le h O hOne
  have hO_notMem : O ∉ C := fun hOC ↦
    let ⟨y, hy⟩ := hWO_ne; disjoint_left.mp ((hdisj_all O hOC).mono_left hWO_le) hy hy
  have hins : bmAdmissible τ h (insert O C) :=
    ⟨fun U hU ↦ hU.elim (fun hEq ↦ hEq ▸ ⟨hOne, hOle⟩) (hC.prop.1 U),
      pairwiseDisjoint_insert.mpr
        ⟨hC.prop.2, fun U hUC _ ↦ (hdisj_all U hUC).mono_left hWO_le⟩⟩
  exact hO_notMem (hC.eq_of_subset hins (subset_insert O C) ▸ mem_insert O C)

/-- **Oxtoby–Kechris theorem** (Banach–Mazur characterization of comeagre sets): a subset
$H \subseteq T$ of an arbitrary topological space is residual (comeagre) if and only if Player II
has a winning strategy for $H$ in the topological Banach–Mazur game on $T$. -/
theorem mem_residual_iff_hasWinningBanachMazurStrategyII {H : Set T} :
    H ∈ residual T ↔ HasWinningBanachMazurStrategyII H := by
  constructor
  · intro hH
    obtain ⟨D, hD_dense, hD_sub⟩ := exists_dense_open_seq_of_mem_residual hH
    let τ : ChoquetPlayerTwoStrategy T :=
      { move := fun l ↦ match l.getLast? with
          | none => ⊥
          | some U => U ⊓ D (l.length - 1)
        move_concat_nonempty := fun h U hUne ↦ by
          simp only [List.getLast?_concat, List.length_append, List.length_singleton,
            Nat.add_sub_cancel, Opens.coe_inf]
          exact (hD_dense h.length).inter_open_nonempty U U.isOpen hUne
        move_concat_le := fun _ _ _ ↦ by simp }
    refine ⟨τ, fun U _ _ x hx ↦ hD_sub <| mem_iInter.mpr fun n ↦ ?_⟩
    have hxn : x ∈ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := mem_iInter.mp hx n
    rw [List.ofFn_succ', List.concat_eq_append] at hxn
    exact (by simpa [τ] using hxn : x ∈ U n ⊓ D n).2
  · rintro ⟨τ, hτ⟩
    choose C hC using exists_maximal_bmAdmissible τ
    let L : ℕ → Set (List (Opens T)) := fun n ↦
      Nat.rec {[]} (fun _ Ln ↦ {h' | ∃ h ∈ Ln, ∃ U ∈ C h, h' = h ++ [U]}) n
    have hL_disj : ∀ n, (L n).PairwiseDisjoint (fun h ↦ (bmBound τ h : Set T)) := fun n ↦ by
      induction n with
      | zero => exact pairwiseDisjoint_singleton [] _
      | succ n ih =>
        rintro _ ⟨h₁, hh₁, U₁, hU₁C, rfl⟩ _ ⟨h₂, hh₂, U₂, hU₂C, rfl⟩ hne
        dsimp only [Function.onFun]
        rw [bmBound_append_singleton, bmBound_append_singleton]
        by_cases hh : h₁ = h₂
        · subst hh; exact (hC h₁).prop.2 hU₁C hU₂C fun hU ↦ hne (by rw [hU])
        · obtain ⟨hU₁ne, hU₁le⟩ := (hC h₁).prop.1 U₁ hU₁C
          obtain ⟨hU₂ne, hU₂le⟩ := (hC h₂).prop.1 U₂ hU₂C
          exact (ih hh₁ hh₂ hh).mono
            ((τ.move_concat_le h₁ U₁ hU₁ne).trans hU₁le)
            ((τ.move_concat_le h₂ U₂ hU₂ne).trans hU₂le)
    let G : ℕ → Set T := fun n ↦ ⋃ h ∈ L n, (bmBound τ h : Set T)
    have hG_open : ∀ n, IsOpen (G n) := fun n ↦ isOpen_biUnion fun h _ ↦ (bmBound τ h).isOpen
    have hG_dense : ∀ n, Dense (G n) := fun n ↦ by
      induction n with
      | zero =>
        have hG0 : G 0 = univ := by simp [G, L, bmBound]
        rw [hG0]; exact dense_univ
      | succ n ih =>
        refine dense_iff_inter_open.mpr fun O hO hOne ↦ ?_
        obtain ⟨y, hyO, hyGn⟩ := ih.inter_open_nonempty O hO hOne
        obtain ⟨h, hh, hyBh⟩ := mem_iUnion₂.mp hyGn
        obtain ⟨z, ⟨hzO, _⟩, hzU⟩ := maximal_bmAdmissible_inter_nonempty τ h (hC h)
          (O := ⟨O, hO⟩ ⊓ bmBound τ h) ⟨y, hyO, hyBh⟩ inf_le_right
        obtain ⟨U, hUC, hzWU⟩ := mem_iUnion₂.mp hzU
        refine ⟨z, hzO, mem_iUnion₂.mpr ⟨h ++ [U], ⟨h, hh, U, hUC, rfl⟩, ?_⟩⟩
        rwa [bmBound_append_singleton]
    refine mem_residual_iff.mpr ⟨range (fun n ↦ G (n + 1)), ?_, ?_, countable_range _, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hG_open (n + 1)
    · rintro _ ⟨n, rfl⟩; exact hG_dense (n + 1)
    · intro x hx
      have hxG : ∀ n, ∃ h, h ∈ L n ∧ x ∈ bmBound τ h := fun n ↦ by
        cases n with
        | zero => exact ⟨[], rfl, by simp [bmBound]⟩
        | succ k =>
          have hxk : x ∈ G (k + 1) := mem_sInter.mp hx _ ⟨k, rfl⟩
          exact let ⟨h, hh, hxh⟩ := mem_iUnion₂.mp hxk; ⟨h, hh, hxh⟩
      choose hSeq hhSeq using hxG
      have hhSeq_uniq : ∀ n {h : List (Opens T)},
          h ∈ L n → x ∈ bmBound τ h → h = hSeq n := fun n h hh hxh ↦
        by_contra fun hne ↦ disjoint_left.mp (hL_disj n hh (hhSeq n).1 hne) hxh (hhSeq n).2
      let U : ℕ → Opens T := fun n ↦ (hSeq (n + 1)).getLastD ⊥
      have hStep : ∀ n, hSeq (n + 1) = hSeq n ++ [U n] ∧ U n ∈ C (hSeq n) := fun n ↦ by
        obtain ⟨h', hh', w, hwC, hEq⟩ := (hhSeq (n + 1)).1
        have hxw : x ∈ τ.move (h' ++ [w]) := by
          have := (hhSeq (n + 1)).2; rwa [hEq, bmBound_append_singleton] at this
        have hxh' : x ∈ bmBound τ h' :=
          ((hC h').prop.1 w hwC).2 (τ.move_concat_le h' w ((hC h').prop.1 w hwC).1 hxw)
        have hh'_eq : h' = hSeq n := hhSeq_uniq n hh' hxh'
        subst hh'_eq
        have hUw : U n = w := by simp [U, hEq]
        exact ⟨hUw ▸ hEq, hUw ▸ hwC⟩
      have hhSeq_ofFn : ∀ n, hSeq n = List.ofFn (fun i : Fin n ↦ U i) := fun n ↦ by
        induction n with
        | zero => simpa [L] using (hhSeq 0).1
        | succ n ih => rw [(hStep n).1, ih, List.ofFn_succ', List.concat_eq_append]; rfl
      have hU0 : (U 0 : Set T).Nonempty := ((hC (hSeq 0)).prop.1 (U 0) (hStep 0).2).1
      have hU_legal : ∀ n, (U (n + 1) : Set T).Nonempty ∧
          U (n + 1) ≤ τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) := fun n ↦ by
        obtain ⟨hUne, hUle⟩ := (hC (hSeq (n + 1))).prop.1 (U (n + 1)) (hStep (n + 1)).2
        rw [(hStep n).1, bmBound_append_singleton, ← (hStep n).1, hhSeq_ofFn (n + 1)] at hUle
        exact ⟨hUne, hUle⟩
      have hx_mem : x ∈ ⋂ n, (τ.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set T) :=
        mem_iInter.mpr fun n ↦ by
          have h1 := (hhSeq (n + 1)).2
          rwa [(hStep n).1, bmBound_append_singleton, ← (hStep n).1, hhSeq_ofFn (n + 1)] at h1
      exact hτ U hU0 hU_legal hx_mem

end BanachMazurGame

section MetricBanachMazurGame

variable {T : Type*} [PseudoMetricSpace T]

variable (T) in
/-- A strategy for Player II in the open-ball Banach–Mazur game on a pseudometric space $T$: to
any prior history $h$ of Player I's ball moves together with Player I's latest ball move $(x, r)$
with $r > 0$, Player II responds with a ball $(y, s)$ satisfying $s > 0$ and
$B(y, s) \subseteq B(x, r)$. -/
@[ext]
structure MetricBanachMazurStrategyII where
  /-- Player II's open-ball response `(y, s)` to prior history `h` and current move `(x, r)`. -/
  move : List (T × ℝ) → T × ℝ → T × ℝ
  /-- Player II's response radius is strictly positive whenever the latest move has $r > 0$. -/
  move_pos : ∀ (h : List (T × ℝ)) (x : T) (r : ℝ), 0 < r → 0 < (move h (x, r)).2
  /-- Player II's response open ball is contained in $B(x, r)$ whenever $r > 0$. -/
  move_subset : ∀ (h : List (T × ℝ)) (x : T) (r : ℝ), 0 < r →
    Metric.ball (move h (x, r)).1 (move h (x, r)).2 ⊆ Metric.ball x r

namespace MetricBanachMazurStrategyII

/-- The trivial Player II open-ball strategy that echoes Player I's latest move. -/
instance instInhabited : Inhabited (MetricBanachMazurStrategyII T) :=
  ⟨{ move := fun _ p ↦ p
     move_pos := fun _ _ _ hr ↦ hr
     move_subset := fun _ _ _ _ ↦ Subset.rfl }⟩

/-- A Player II open-ball strategy $\tau$ is *winning for a target set $H \subseteq T$* if every
legal open-ball play $(x_n, r_n)_{n \in \mathbb{N}}$ by Player I against $\tau$ satisfies
$\bigcap_{n \in \mathbb{N}} B(y_n, s_n) \subseteq H$, where $(y_n, s_n)$ is Player II's round-$n$
response. -/
def IsWinningFor (τ : MetricBanachMazurStrategyII T) (H : Set T) : Prop :=
  ∀ (x : ℕ → T) (r : ℕ → ℝ),
    (∀ n, 0 < r n) →
    (∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
      Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
        (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) →
    (⋂ n, Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
      (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) ⊆ H

/-- Definitional expansion of `TopologicalSpace.MetricBanachMazurStrategyII.IsWinningFor`. -/
lemma isWinningFor_def (τ : MetricBanachMazurStrategyII T) (H : Set T) :
    τ.IsWinningFor H = ∀ (x : ℕ → T) (r : ℕ → ℝ),
      (∀ n, 0 < r n) →
      (∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
        Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
          (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) →
      (⋂ n, Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
        (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) ⊆ H :=
  rfl

/-- Logical characterization of `TopologicalSpace.MetricBanachMazurStrategyII.IsWinningFor`. -/
@[simp, grind =]
lemma isWinningFor_iff {τ : MetricBanachMazurStrategyII T} {H : Set T} :
    τ.IsWinningFor H ↔ ∀ (x : ℕ → T) (r : ℕ → ℝ),
      (∀ n, 0 < r n) →
      (∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
        Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
          (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) →
      (⋂ n, Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
        (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) ⊆ H :=
  Iff.rfl

/-- Along any legal open-ball play $(x, r)$ against $\tau$, the intersection of Player II's
response balls equals $\bigcap_{n \in \mathbb{N}} B(x_n, r_n)$. -/
theorem iInter_move_eq_iInter (τ : MetricBanachMazurStrategyII T) {x : ℕ → T} {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n)
    (hstep : ∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
      Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
        (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) :
    (⋂ n, Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
      (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) =
      ⋂ n, Metric.ball (x n) (r n) :=
  Subset.antisymm
    (iInter_mono fun n ↦ τ.move_subset _ (x n) (r n) (hr n))
    fun _ hz ↦ mem_iInter.mpr fun n ↦ hstep n (mem_iInter.mp hz (n + 1))

/-- Equivalent characterization of `TopologicalSpace.MetricBanachMazurStrategyII.IsWinningFor` via
inclusion of $\bigcap_{n \in \mathbb{N}} B(x_n, r_n)$ in $H$. -/
theorem isWinningFor_iff_iInter_subset {τ : MetricBanachMazurStrategyII T} {H : Set T} :
    τ.IsWinningFor H ↔ ∀ (x : ℕ → T) (r : ℕ → ℝ),
      (∀ n, 0 < r n) →
      (∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
        Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
          (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2) →
      (⋂ n, Metric.ball (x n) (r n)) ⊆ H :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun hr ↦
    imp_congr_right fun hstep ↦ by rw [τ.iInter_move_eq_iInter hr hstep]

/-- Monotonicity of `TopologicalSpace.MetricBanachMazurStrategyII.IsWinningFor` in the target
set. -/
theorem IsWinningFor.mono {τ : MetricBanachMazurStrategyII T} {H₁ H₂ : Set T}
    (hτ : τ.IsWinningFor H₁) (hH : H₁ ⊆ H₂) : τ.IsWinningFor H₂ :=
  fun x r hr hstep ↦ (hτ x r hr hstep).trans hH

end MetricBanachMazurStrategyII

/-- Player II has a winning open-ball strategy for the target set $H \subseteq T$ in the metric
Banach–Mazur game on a pseudometric space $T$. -/
def HasWinningMetricBanachMazurStrategyII (H : Set T) : Prop :=
  ∃ τ : MetricBanachMazurStrategyII T, τ.IsWinningFor H

/-- Definitional expansion of `TopologicalSpace.HasWinningMetricBanachMazurStrategyII`. -/
lemma hasWinningMetricBanachMazurStrategyII_def (H : Set T) :
    HasWinningMetricBanachMazurStrategyII H =
      ∃ τ : MetricBanachMazurStrategyII T, τ.IsWinningFor H :=
  rfl

/-- Logical characterization of `TopologicalSpace.HasWinningMetricBanachMazurStrategyII`. -/
@[simp, grind =]
lemma hasWinningMetricBanachMazurStrategyII_iff {H : Set T} :
    HasWinningMetricBanachMazurStrategyII H ↔
      ∃ τ : MetricBanachMazurStrategyII T, τ.IsWinningFor H :=
  Iff.rfl

/-- Monotonicity of `TopologicalSpace.HasWinningMetricBanachMazurStrategyII` in the target set. -/
theorem HasWinningMetricBanachMazurStrategyII.mono {H₁ H₂ : Set T}
    (h : HasWinningMetricBanachMazurStrategyII H₁) (hH : H₁ ⊆ H₂) :
    HasWinningMetricBanachMazurStrategyII H₂ :=
  let ⟨τ, hτ⟩ := h; ⟨τ, hτ.mono hH⟩

private lemma exists_round_ball_strategy {P : ℕ → T → ℝ → T → ℝ → Prop}
    (hstep : ∀ (k : ℕ) (x : T) (r : ℝ), 0 < r →
      ∃ (y : T) (s : ℝ), 0 < s ∧ Metric.ball y s ⊆ Metric.ball x r ∧ P k x r y s) :
    ∃ τ : MetricBanachMazurStrategyII T, ∀ (h : List (T × ℝ)) (x : T) (r : ℝ), 0 < r →
      P h.length x r (τ.move h (x, r)).1 (τ.move h (x, r)).2 := by
  classical
  have hex : ∀ (k : ℕ) (x : T) (r : ℝ), 0 < r →
      ∃ p : T × ℝ, 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ Metric.ball x r ∧ P k x r p.1 p.2 :=
    fun k x r hr ↦ let ⟨y, s, hs, hsub, hP⟩ := hstep k x r hr; ⟨(y, s), hs, hsub, hP⟩
  refine ⟨{ move := fun h p ↦ if hr : 0 < p.2 then (hex h.length p.1 p.2 hr).choose else p
            move_pos := fun h x r hr ↦ by
              simp only [hr, ↓reduceDIte]; exact (hex h.length x r hr).choose_spec.1
            move_subset := fun h x r hr ↦ by
              simp only [hr, ↓reduceDIte]; exact (hex h.length x r hr).choose_spec.2.1 },
    fun h x r hr ↦ ?_⟩
  simp only [hr, ↓reduceDIte]
  exact (hex h.length x r hr).choose_spec.2.2

/-- On any pseudometric space $T$, a subset $H \subseteq T$ is residual (comeagre) if and only if
Player II has a winning open-ball strategy for $H$ in the metric Banach–Mazur game. -/
theorem mem_residual_iff_hasWinningMetricBanachMazurStrategyII {H : Set T} :
    H ∈ residual T ↔ HasWinningMetricBanachMazurStrategyII H := by
  classical
  constructor
  · intro hH
    obtain ⟨D, hD_dense, hD_sub⟩ := exists_dense_open_seq_of_mem_residual hH
    obtain ⟨τ, hτP⟩ := exists_round_ball_strategy
      (P := fun k _ _ y s ↦ Metric.ball y s ⊆ (D k : Set T)) fun k x r hr ↦ by
      obtain ⟨y, hyB, hyD⟩ := (hD_dense k).inter_open_nonempty
        (Metric.ball x r) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
      obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.inter (D k).isOpen) y ⟨hyB, hyD⟩
      exact ⟨y, s, hs, hsub.trans inter_subset_left, hsub.trans inter_subset_right⟩
    refine ⟨τ, fun x r hr _ z hz ↦ hD_sub <| mem_iInter.mpr fun n ↦ ?_⟩
    have hP := hτP (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n) (r n) (hr n)
    rw [List.length_ofFn] at hP
    exact hP (mem_iInter.mp hz n)
  · rintro ⟨τ, hτ⟩
    rcases isEmpty_or_nonempty T with hEmpty | hNe
    · rw [eq_univ_of_forall (s := H) fun x ↦ IsEmpty.elim hEmpty x]; exact univ_mem
    · refine mem_residual_iff_hasWinningBanachMazurStrategyII.mpr ?_
      have hball : ∀ U : Opens T, (U : Set T).Nonempty →
          ∃ p : T × ℝ, 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ (U : Set T) := fun U hUne ↦ by
        obtain ⟨x, hx⟩ := hUne
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp U.isOpen x hx
        exact ⟨(x, r), hr, hsub⟩
      let pick : Opens T → T × ℝ :=
        fun U ↦ if hU : (U : Set T).Nonempty then (hball U hU).choose else (hNe.some, 1)
      have hpick_pos : ∀ {U : Opens T}, (U : Set T).Nonempty → 0 < (pick U).2 := fun hU ↦ by
        simp only [pick, hU, ↓reduceDIte]; exact (hball _ hU).choose_spec.1
      have hpick_sub : ∀ {U : Opens T}, (U : Set T).Nonempty →
          Metric.ball (pick U).1 (pick U).2 ⊆ (U : Set T) := fun hU ↦ by
        simp only [pick, hU, ↓reduceDIte]; exact (hball _ hU).choose_spec.2
      let τ' : ChoquetPlayerTwoStrategy T :=
        { move := fun l ↦ match l.reverse with
            | [] => ⊥
            | U :: revInit =>
              let m := τ.move (revInit.reverse.map pick) (pick U)
              ⟨Metric.ball m.1 m.2, Metric.isOpen_ball⟩
          move_concat_nonempty := fun h U hUne ↦ by
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.reverse_reverse, Opens.coe_mk]
            exact ⟨_, Metric.mem_ball_self (τ.move_pos _ _ _ (hpick_pos hUne))⟩
          move_concat_le := fun h U hUne ↦ by
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.reverse_reverse]
            exact (τ.move_subset _ _ _ (hpick_pos hUne)).trans (hpick_sub hUne) }
      refine ⟨τ', fun U hU0 hUstep ↦ ?_⟩
      have hUne : ∀ n, (U n : Set T).Nonempty := fun n ↦
        Nat.casesOn n hU0 fun k ↦ (hUstep k).1
      let x : ℕ → T := fun n ↦ (pick (U n)).1
      let r : ℕ → ℝ := fun n ↦ (pick (U n)).2
      have hmove_eq : ∀ n, (τ'.move (List.ofFn (fun i : Fin (n + 1) ↦ U i)) : Set T) =
          Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
            (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2 := fun n ↦ by
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [τ', List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.reverse_reverse, Opens.coe_mk, List.map_ofFn, Fin.val_castSucc, Fin.val_last]
        rfl
      have hstep : ∀ n, Metric.ball (x (n + 1)) (r (n + 1)) ⊆
          Metric.ball (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).1
            (τ.move (List.ofFn (fun i : Fin n ↦ (x i, r i))) (x n, r n)).2 := fun n ↦ by
        rw [← hmove_eq n]
        exact (hpick_sub (hUne (n + 1))).trans (hUstep n).2
      simpa only [hmove_eq] using hτ x r (fun n ↦ hpick_pos (hUne n)) hstep

/-- Round-indexed open-ball Banach–Mazur criterion for comeagreness on a pseudometric space: if at
each round $k$, from any positive-radius open ball $B(x, r)$ Player II can choose a subball
$B(y, s) \subseteq B(x, r)$ satisfying a round relation $P_k(x, r, y, s)$, and every legal play
satisfying $P_k$ at every round has $\bigcap_{k \in \mathbb{N}} B(y_k, s_k) \subseteq H$, then $H$
is residual. -/
theorem mem_residual_of_ball_strategy {H : Set T} {P : ℕ → T → ℝ → T → ℝ → Prop}
    (hstep : ∀ (k : ℕ) (x : T) (r : ℝ), 0 < r →
      ∃ (y : T) (s : ℝ), 0 < s ∧ Metric.ball y s ⊆ Metric.ball x r ∧ P k x r y s)
    (hwin : ∀ (x y : ℕ → T) (r s : ℕ → ℝ),
      (∀ k, 0 < r k) → (∀ k, 0 < s k) →
      (∀ k, Metric.ball (y k) (s k) ⊆ Metric.ball (x k) (r k)) →
      (∀ k, Metric.ball (x (k + 1)) (r (k + 1)) ⊆ Metric.ball (y k) (s k)) →
      (∀ k, P k (x k) (r k) (y k) (s k)) →
      (⋂ k, Metric.ball (y k) (s k)) ⊆ H) :
    H ∈ residual T := by
  obtain ⟨τ, hτP⟩ := exists_round_ball_strategy hstep
  refine mem_residual_iff_hasWinningMetricBanachMazurStrategyII.mpr
    ⟨τ, fun x r hr hplay ↦ ?_⟩
  let h : ℕ → List (T × ℝ) := fun k ↦ List.ofFn (fun i : Fin k ↦ (x i, r i))
  exact hwin x (fun k ↦ (τ.move (h k) (x k, r k)).1) r
    (fun k ↦ (τ.move (h k) (x k, r k)).2) hr
    (fun k ↦ τ.move_pos (h k) (x k) (r k) (hr k))
    (fun k ↦ τ.move_subset (h k) (x k) (r k) (hr k))
    hplay
    (fun k ↦ by simpa [h] using hτP (h k) (x k) (r k) (hr k))

end MetricBanachMazurGame

end TopologicalSpace

namespace Metric

section ShrinkingClosedBall

variable {T : Type*} [MetricSpace T] [CompleteSpace T]

/-- **Shrinking closed-ball singleton intersection lemma**: in a complete metric space, any nested
sequence of nonempty closed balls $\overline{B}(x_{n+1}, r_{n+1}) \subseteq \overline{B}(x_n, r_n)$
with radii $r_n \to 0$ intersects in a unique singleton $\{z\}$. -/
theorem exists_iInter_closedBall_eq_singleton {x : ℕ → T} {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n)
    (hsub : ∀ n, closedBall (x (n + 1)) (r (n + 1)) ⊆ closedBall (x n) (r n))
    (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ z : T, (⋂ n, closedBall (x n) (r n)) = {z} := by
  have hanti : Antitone (fun n ↦ closedBall (x n) (r n)) := antitone_nat_of_succ_le hsub
  have hdiam : Tendsto (fun n ↦ diam (closedBall (x n) (r n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ diam_nonneg) (fun n ↦ diam_closedBall (hr n))
      (by simpa using hlim.const_mul (2 : ℝ))
  have hne : (⋂ n, closedBall (x n) (r n)).Nonempty :=
    nonempty_iInter_of_nonempty_biInter (fun _ ↦ isClosed_closedBall)
      (fun _ ↦ isBounded_closedBall)
      (fun N ↦ ⟨x N, mem_iInter₂.mpr fun _ hn ↦ hanti hn (mem_closedBall_self (hr N))⟩)
      hdiam
  obtain ⟨z, hz⟩ := hne
  refine ⟨z, Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_)
    (singleton_subset_iff.mpr hz)⟩
  have hdist_le : ∀ n, dist y z ≤ 2 * r n := fun n ↦ by
    have hy' : dist y (x n) ≤ r n := mem_closedBall.mp (mem_iInter.mp hy n)
    have hz' : dist z (x n) ≤ r n := mem_closedBall.mp (mem_iInter.mp hz n)
    calc dist y z ≤ dist y (x n) + dist (x n) z := dist_triangle y (x n) z
      _ = dist y (x n) + dist z (x n) := by rw [dist_comm (x n) z]
      _ ≤ r n + r n := add_le_add hy' hz'
      _ = 2 * r n := by ring
  have hdist0 : dist y z ≤ 0 :=
    ge_of_tendsto (by simpa using hlim.const_mul (2 : ℝ)) (Eventually.of_forall hdist_le)
  exact dist_le_zero.mp hdist0

/-- In a complete metric space, if closed balls satisfy
$\overline{B}(x_{n+1}, r_{n+1}) \subseteq B(x_n, r_n)$ with $r_n \ge 0$ and $r_n \to 0$, then the
open balls intersect in a unique singleton $\{z\}$ and the centers $x_n$ converge to $z$. -/
theorem exists_iInter_ball_eq_singleton_of_closedBall_subset {x : ℕ → T} {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n)
    (hsub : ∀ n, closedBall (x (n + 1)) (r (n + 1)) ⊆ ball (x n) (r n))
    (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ z : T, (⋂ n, ball (x n) (r n)) = {z} ∧ Tendsto x atTop (𝓝 z) := by
  obtain ⟨z, hz⟩ := exists_iInter_closedBall_eq_singleton hr
    (fun n ↦ (hsub n).trans ball_subset_closedBall) hlim
  have heq : (⋂ n, ball (x n) (r n)) = ⋂ n, closedBall (x n) (r n) :=
    Subset.antisymm (iInter_mono fun _ ↦ ball_subset_closedBall)
      fun y hy ↦ mem_iInter.mpr fun n ↦ hsub n (mem_iInter.mp hy (n + 1))
  have hdist : Tendsto (fun n ↦ dist (x n) z) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by
        rw [dist_comm]
        exact mem_closedBall.mp (mem_iInter.mp (hz.symm ▸ mem_singleton z) n)) hlim
  exact ⟨z, heq.trans hz, tendsto_iff_dist_tendsto_zero.mpr hdist⟩

end ShrinkingClosedBall

end Metric

namespace TopologicalSpace

section Witnesses

/-- Positive witness on $\mathbb{R}$: Player II has a winning strategy in the topological
Banach–Mazur game for $\{0\}^c \subseteq \mathbb{R}$. -/
theorem hasWinningBanachMazurStrategyII_compl_singleton_real :
    HasWinningBanachMazurStrategyII ({(0 : ℝ)}ᶜ) :=
  mem_residual_iff_hasWinningBanachMazurStrategyII.mp <|
    residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (0 : ℝ))

/-- Positive witness on $\mathbb{R}$: Player II has a winning open-ball strategy in the metric
Banach–Mazur game for $\{0\}^c \subseteq \mathbb{R}$. -/
theorem hasWinningMetricBanachMazurStrategyII_compl_singleton_real :
    HasWinningMetricBanachMazurStrategyII ({(0 : ℝ)}ᶜ) :=
  mem_residual_iff_hasWinningMetricBanachMazurStrategyII.mp <|
    residual_of_dense_open isClosed_singleton.isOpen_compl (dense_compl_singleton (0 : ℝ))

/-- Negative witness on $\mathbb{R}$: Player II has no winning strategy in the topological
Banach–Mazur game for $\{0\} \subseteq \mathbb{R}$. -/
theorem not_hasWinningBanachMazurStrategyII_singleton_real :
    ¬ HasWinningBanachMazurStrategyII ({(0 : ℝ)}) := by
  intro h
  have hd : Dense ({(0 : ℝ)}) :=
    dense_of_mem_residual (mem_residual_iff_hasWinningBanachMazurStrategyII.mpr h)
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := by
    simpa [isClosed_singleton.closure_eq] using hd (1 : ℝ)
  exact one_ne_zero (mem_singleton_iff.mp h1)

/-- Negative witness on $\mathbb{R}$: Player II has no winning open-ball strategy in the metric
Banach–Mazur game for $\{0\} \subseteq \mathbb{R}$. -/
theorem not_hasWinningMetricBanachMazurStrategyII_singleton_real :
    ¬ HasWinningMetricBanachMazurStrategyII ({(0 : ℝ)}) := fun h ↦
  not_hasWinningBanachMazurStrategyII_singleton_real <|
    mem_residual_iff_hasWinningBanachMazurStrategyII.mp <|
      mem_residual_iff_hasWinningMetricBanachMazurStrategyII.mpr h

end Witnesses

end TopologicalSpace
