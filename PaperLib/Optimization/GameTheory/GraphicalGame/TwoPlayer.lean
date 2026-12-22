module

public import PaperLib.Optimization.GameTheory.GraphicalGame.Defs
public import PaperLib.Optimization.GameTheory.GraphicalGame.TightGameForm

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases

/-!
# Positional Determinacy and Nash-Solvability of Two-Player Graphical Games

This module establishes win–lose positional determinacy, normal-form tightness, and pure-strategy
Nash-solvability for finite two-person deterministic graphical (DG) games over arbitrary position
quivers under standard Lean axioms:

1. **Player-index embeddings and symmetry**: transport of DG game structures and Nash-solvability
   along injective player maps (`mapPlayers`, `isNashSolvable_of_mapPlayers`, `flipPlayers`).
2. **Win–lose positional determinacy and tightness**: backward-induction sink-attractor
   decomposition proving `positional_determinacy_scc_two_player`,
   `positional_determinacy_two_player`, and `isTightTwo_normalForm`.
3. **Gurvich's two-player Nash-solvability theorem**: target-vertex strategy reduction proving
   `isNashSolvable_two_player`, `exists_isNashEquilibriumPref_two_player`, and arbitrary finite
   player-type forms (`isNashSolvable_of_card_le_two`, `isNashSolvable_of_card_two`).
4. **Cyclic two-player witness**: an explicit cyclic two-person DG game (`cyclicTwoGame`)
   realizing both terminal and inner cyclic outcomes.

## Main declarations

- `GameTheory.GraphicalGame.mapPlayers`, `GameTheory.GraphicalGame.isNashSolvable_of_mapPlayers`,
  `GameTheory.GraphicalGame.flipPlayers`
- `GameTheory.GraphicalGame.positional_determinacy_scc_two_player`,
  `GameTheory.GraphicalGame.positional_determinacy_two_player`,
  `GameTheory.GraphicalGame.isTightTwo_normalForm`
- `GameTheory.GraphicalGame.isNashSolvable_two_player`,
  `GameTheory.GraphicalGame.exists_isNashEquilibriumPref_two_player`,
  `GameTheory.GraphicalGame.isNashSolvable_of_card_le_two`,
  `GameTheory.GraphicalGame.isNashSolvable_of_card_two`
- `GameTheory.GraphicalGame.CyclicTwoPos`, `GameTheory.GraphicalGame.cyclicTwoGame`,
  `GameTheory.GraphicalGame.exists_innerOutcome_cyclicTwoGame`,
  `GameTheory.GraphicalGame.isNashSolvable_cyclicTwoGame`

## References

* Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin, *A
  counterexample to conjecture "Catch 22"*, arXiv:2406.14587 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Relation

namespace GameTheory

namespace GraphicalGame

section DigraphAndPlayerTransport

universe uι uι' uV uE

private def sccEquivOfEq {V : Type uV} {D₁ D₂ : Digraph V} (h : D₁ = D₂) : D₁.SCC ≃ D₂.SCC :=
  h ▸ Equiv.refl _

private theorem sccEquivOfEq_symm {V : Type uV} {D₁ D₂ : Digraph V} (h : D₁ = D₂) :
    (sccEquivOfEq h).symm = sccEquivOfEq h.symm := by subst h; rfl

private theorem sccEquivOfEq_toSCC {V : Type uV} {D₁ D₂ : Digraph V} (h : D₁ = D₂) (v : V) :
    sccEquivOfEq h (D₁.toSCC v) = D₂.toSCC v := by subst h; rfl

private theorem carrier_sccEquivOfEq {V : Type uV} {D₁ D₂ : Digraph V} (h : D₁ = D₂)
    (C : D₁.SCC) : (sccEquivOfEq h C).carrier = C.carrier := by subst h; rfl

private theorem isSink_sccEquivOfEq {V : Type uV} {D₁ D₂ : Digraph V} (h : D₁ = D₂)
    (C : D₁.SCC) : (sccEquivOfEq h C).IsSink ↔ C.IsSink := by subst h; rfl

variable {ι : Type uι} {ι' : Type uι'} {V : Type uV} [Quiver.{uE} V]

private theorem toDigraph_eq (G₁ : GraphicalGame ι V) (G₂ : GraphicalGame ι' V) :
    G₁.toDigraph = G₂.toDigraph :=
  (G₁.toDigraph_def).trans (G₂.toDigraph_def).symm

private def outcomeCast (G₁ : GraphicalGame ι V) (G₂ : GraphicalGame ι' V) (ω : G₁.Outcome) :
    G₂.Outcome :=
  ⟨sccEquivOfEq (toDigraph_eq G₁ G₂) ω.val, by
    simpa only [isTransientSCC_iff, carrier_sccEquivOfEq] using ω.property⟩

private theorem outcomeCast_normalForm_of_play_eq [Fintype V] (G₁ : GraphicalGame ι V)
    (G₂ : GraphicalGame ι' V) {x₁ : G₁.StrategyProfile} {x₂ : G₂.StrategyProfile}
    (hplay : G₁.play x₁ (Fintype.card V) = G₂.play x₂ (Fintype.card V)) :
    outcomeCast G₁ G₂ (G₁.normalForm x₁) = G₂.normalForm x₂ := by
  apply Subtype.ext
  change sccEquivOfEq (toDigraph_eq G₁ G₂) (G₁.normalForm x₁).val = (G₂.normalForm x₂).val
  rw [normalForm_val, normalForm_val, hplay, sccEquivOfEq_toSCC]

/-- Relabel player indices of a DG game structure along an embedding `f : ι ↪ ι'`. -/
def mapPlayers (f : ι ↪ ι') (G : GraphicalGame ι V) : GraphicalGame ι' V where
  playerOf v := f (G.playerOf v)
  init := G.init

/-- Definitional equality for `mapPlayers`. -/
theorem mapPlayers_def (f : ι ↪ ι') (G : GraphicalGame ι V) :
    G.mapPlayers f = ⟨fun v ↦ f (G.playerOf v), G.init⟩ := by rfl

@[simp] theorem mapPlayers_toDigraph (f : ι ↪ ι') (G : GraphicalGame ι V) :
    (G.mapPlayers f).toDigraph = G.toDigraph := toDigraph_eq (G.mapPlayers f) G

@[simp] theorem mapPlayers_init (f : ι ↪ ι') (G : GraphicalGame ι V) :
    (G.mapPlayers f).init = G.init := by rfl

private def pullStrategyProfile (f : ι ↪ ι') (G : GraphicalGame ι V)
    (x' : (G.mapPlayers f).StrategyProfile) : G.StrategyProfile :=
  fun i v ↦ x' (f i) ⟨v.val, congrArg f v.property⟩

private def pushDeviation (f : ι ↪ ι') (G : GraphicalGame ι V) {i : ι}
    (y : G.Strategy i) : (G.mapPlayers f).Strategy (f i) :=
        fun v ↦ y ⟨v.val, f.injective v.property⟩

private theorem update_pullStrategyProfile [DecidableEq ι] [DecidableEq ι'] (f : ι ↪ ι')
    (G : GraphicalGame ι V) (x' : (G.mapPlayers f).StrategyProfile) (i : ι) (y : G.Strategy i) :
    Function.update (pullStrategyProfile f G x') i y =
      pullStrategyProfile f G (Function.update x' (f i) (pushDeviation f G y)) := by
  funext k v; by_cases hk : k = i
  · subst hk; simp only [Function.update_self, pullStrategyProfile, pushDeviation]
  · simp only [pullStrategyProfile, Function.update_of_ne hk,
      Function.update_of_ne (fun h : f k = f i ↦ hk (f.injective h))]

private theorem play_pullStrategyProfile (f : ι ↪ ι') (G : GraphicalGame ι V)
    (x' : (G.mapPlayers f).StrategyProfile) (t : ℕ) :
    G.play (pullStrategyProfile f G x') t = (G.mapPlayers f).play x' t := by
  induction t with
  | zero => simp only [play_zero, mapPlayers_init]
  | succ t ih =>
    rw [play_succ, play_succ, ih]
    by_cases h : Nonempty (Σ w : V, (G.mapPlayers f).play x' t ⟶ w)
    · rw [step_of_nonempty G _ h, step_of_nonempty (G.mapPlayers f) _ h]; rfl
    · have hemp : IsEmpty (Σ w : V, (G.mapPlayers f).play x' t ⟶ w) := not_nonempty_iff.mp h
      rw [step_of_isEmpty G _ hemp, step_of_isEmpty (G.mapPlayers f) _ hemp]

/-- If `G.mapPlayers f` has a Nash-solvable normal form on a finite vertex set `V`, then so does
`G`. -/
theorem isNashSolvable_of_mapPlayers [DecidableEq ι] [DecidableEq ι'] [Fintype V]
    (f : ι ↪ ι') (G : GraphicalGame ι V) (hsol : IsNashSolvable (G.mapPlayers f).normalForm) :
    IsNashSolvable G.normalForm := by
  classical
  rw [isNashSolvable_iff] at hsol ⊢; intro u
  let u' : ι' → (G.mapPlayers f).Outcome → ℝ := fun j ω' ↦
    if h : ∃ i : ι, f i = j then u h.choose (outcomeCast (G.mapPlayers f) G ω') else 0
  obtain ⟨x', hx'⟩ := hsol u'
  refine ⟨pullStrategyProfile f G x', isNashEquilibrium_iff.mpr fun i y ↦ ?_⟩
  have hex : ∃ k : ι, f k = f i := ⟨i, rfl⟩
  have hdev := (isNashEquilibrium_iff.mp hx') (f i) (pushDeviation f G y)
  simp only [u', dite_eq_left_of_eq_true (eq_true hex), f.injective hex.choose_spec] at hdev
  have hnf₀ := outcomeCast_normalForm_of_play_eq (G.mapPlayers f) G
    (play_pullStrategyProfile f G x' (Fintype.card V)).symm
  have hnf₁ : outcomeCast (G.mapPlayers f) G
      ((G.mapPlayers f).normalForm (Function.update x' (f i) (pushDeviation f G y))) =
      G.normalForm (Function.update (pullStrategyProfile f G x') i y) := by
    rw [update_pullStrategyProfile]
    exact outcomeCast_normalForm_of_play_eq (G.mapPlayers f) G
      (play_pullStrategyProfile f G _ (Fintype.card V)).symm
  rwa [hnf₀, hnf₁] at hdev

end DigraphAndPlayerTransport

section PlayerSymmetryAndAttractor

universe uV uE

private theorem fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private def swapFinTwoEmb : Fin 2 ↪ Fin 2 :=
  ⟨fun i ↦ 1 - i, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- Swapping players `0` and `1` in a two-person DG game structure. -/
def flipPlayers {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V) :
    GraphicalGame (Fin 2) V := G.mapPlayers swapFinTwoEmb

/-- Definitional equality for `flipPlayers`. -/
theorem flipPlayers_def {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V) :
    G.flipPlayers = ⟨fun v ↦ 1 - G.playerOf v, G.init⟩ := by rfl

@[simp] theorem flipPlayers_toDigraph {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V) :
    G.flipPlayers.toDigraph = G.toDigraph := G.mapPlayers_toDigraph swapFinTwoEmb

@[simp] theorem flipPlayers_init {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V) :
    G.flipPlayers.init = G.init := by rfl

private def toFlipStrategy {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V)
    (i : Fin 2) (x : G.Strategy (1 - i)) : G.flipPlayers.Strategy i :=
  fun v ↦ x ⟨v.val, by have hv : 1 - G.playerOf v.val = i := v.property; omega⟩

private def ofFlipStrategy {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V)
    (i : Fin 2) (xf : G.flipPlayers.Strategy (1 - i)) : G.Strategy i :=
  fun v ↦ xf ⟨v.val, by have hv : G.playerOf v.val = i := v.property; change 1 - _ = 1 - i; rw [hv]⟩

private theorem sccEquiv_normalForm_flipPlayers {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (x₀ : G.Strategy 0) (x₁ : G.Strategy 1) :
    sccEquivOfEq (toDigraph_eq G.flipPlayers G)
        (G.flipPlayers.normalForm
          (finTwoPair (toFlipStrategy G 0 x₁) (toFlipStrategy G 1 x₀))).val =
      (G.normalForm (finTwoPair x₀ x₁)).val := by
  let xf := finTwoPair (toFlipStrategy G 0 x₁) (toFlipStrategy G 1 x₀)
  have hp : pullStrategyProfile swapFinTwoEmb G xf = finTwoPair x₀ x₁ := by
    funext i v; rcases fin_two_eq_zero_or_one i with rfl | rfl
    · change finTwoPair (toFlipStrategy G 0 x₁) (toFlipStrategy G 1 x₀) 1 ⟨v.val, _⟩ =
        finTwoPair x₀ x₁ 0 v
      rw [finTwoPair_one, finTwoPair_zero]; rfl
    · change finTwoPair (toFlipStrategy G 0 x₁) (toFlipStrategy G 1 x₀) 0 ⟨v.val, _⟩ =
        finTwoPair x₀ x₁ 1 v
      rw [finTwoPair_zero, finTwoPair_one]; rfl
  have hplay : G.play (finTwoPair x₀ x₁) (Fintype.card V) =
      G.flipPlayers.play xf (Fintype.card V) := hp ▸ play_pullStrategyProfile swapFinTwoEmb G xf _
  rw [normalForm_val, normalForm_val, hplay, sccEquivOfEq_toSCC]

@[instance_reducible]
private def inducedSubquiver {V : Type uV} [Quiver.{uE} V] (U : Set V) :
    Quiver.{uE} {v : V // v ∉ U} where
  Hom u v := u.val ⟶ v.val

private def restrictCompl {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V)
    (U : Set V) (hinit : G.init ∉ U) :
    @GraphicalGame (Fin 2) {v : V // v ∉ U} (inducedSubquiver U) :=
  let _ := inducedSubquiver U
  { playerOf := fun v ↦ G.playerOf ⟨v.val.val, let ⟨w, e⟩ := v.property.some; ⟨w.val, e⟩⟩
    init := ⟨G.init, hinit⟩ }

private theorem reflTransGen_toDigraph_of_restrictCompl {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame (Fin 2) V) (U : Set V) (hinit : G.init ∉ U) {u v : {v : V // v ∉ U}} :
    let _ := inducedSubquiver U
    ReflTransGen (G.restrictCompl U hinit).toDigraph.Adj u v →
      ReflTransGen G.toDigraph.Adj u.val v.val := by
  intro _ hreach; let _ := inducedSubquiver U
  exact ReflTransGen.head_induction_on hreach .refl fun hxy _ ih ↦
    .head (G.toDigraph_adj.mpr ⟨((G.restrictCompl U hinit).toDigraph_adj.mp hxy).some⟩) ih

private theorem play_restrictCompl_eq {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V)
    (U : Set V) (hinit : G.init ∉ U)
    (hnotU0 : ∀ v ∉ U, G.owner v = some 0 → ∀ w : V, Nonempty (v ⟶ w) → w ∉ U)
    (hnotU1 : ∀ v ∉ U, G.owner v = some 1 → ∃ w ∉ U, Nonempty (v ⟶ w))
    (x₀ : G.Strategy 0) (x₁ : G.Strategy 1) :
    let _ := inducedSubquiver U
    let G' := G.restrictCompl U hinit
    ∀ (x'₀ : G'.Strategy 0) (x'₁ : G'.Strategy 1),
      (∀ t : ℕ, (G.play (finTwoPair x₀ x₁) t = (G'.play (finTwoPair x'₀ x'₁) t).val) →
        G.step (finTwoPair x₀ x₁) (G'.play (finTwoPair x'₀ x'₁) t).val ∉ U) →
      (∀ (u' : {v : V // v ∉ U}) (hne : Nonempty (Σ w : V, u'.val ⟶ w))
         (hne' : Nonempty (Σ w' : {v : V // v ∉ U}, u' ⟶ w'))
         (hp : G.playerOf ⟨u'.val, hne⟩ = 0) (hp' : G'.playerOf ⟨u', hne'⟩ = 0),
         (x₀ ⟨⟨u'.val, hne⟩, hp⟩).1 = (x'₀ ⟨⟨u', hne'⟩, hp'⟩).1.val) →
      (∀ (u' : {v : V // v ∉ U}) (hne : Nonempty (Σ w : V, u'.val ⟶ w))
         (hne' : Nonempty (Σ w' : {v : V // v ∉ U}, u' ⟶ w'))
         (hp : G.playerOf ⟨u'.val, hne⟩ = 1) (hp' : G'.playerOf ⟨u', hne'⟩ = 1),
         (x₁ ⟨⟨u'.val, hne⟩, hp⟩).1 ∉ U →
         (x₁ ⟨⟨u'.val, hne⟩, hp⟩).1 = (x'₁ ⟨⟨u', hne'⟩, hp'⟩).1.val) →
      ∀ t : ℕ, G.play (finTwoPair x₀ x₁) t = (G'.play (finTwoPair x'₀ x'₁) t).val := by
  intro _ G' x'₀ x'₁ hstepU h0 h1 t; let _ := inducedSubquiver U
  induction t with
  | zero => simp only [play_zero]; rfl
  | succ t ih =>
    let u' := G'.play (finTwoPair x'₀ x'₁) t
    have hsu : G.step (finTwoPair x₀ x₁) u'.val ∉ U := hstepU t ih
    rw [play_succ, play_succ, ih]
    by_cases hne' : Nonempty (Σ w' : {v : V // v ∉ U}, u' ⟶ w')
    · have hne : Nonempty (Σ w : V, u'.val ⟶ w) := ⟨⟨hne'.some.1.val, hne'.some.2⟩⟩
      rcases fin_two_eq_zero_or_one (G'.playerOf ⟨u', hne'⟩) with hp' | hp'
      · have hp : G.playerOf ⟨u'.val, hne⟩ = 0 := hp'
        rw [step_eq_of_playerOf G _ hne hp, step_eq_of_playerOf G' _ hne' hp',
          finTwoPair_zero, finTwoPair_zero]
        exact h0 u' hne hne' hp hp'
      · have hp : G.playerOf ⟨u'.val, hne⟩ = 1 := hp'
        have hst : G.step (finTwoPair x₀ x₁) u'.val = (x₁ ⟨⟨u'.val, hne⟩, hp⟩).1 := by
          rw [step_eq_of_playerOf G _ hne hp, finTwoPair_one]
        rw [hst] at hsu
        rw [step_eq_of_playerOf G _ hne hp, step_eq_of_playerOf G' _ hne' hp',
          finTwoPair_one, finTwoPair_one]
        exact h1 u' hne hne' hp hp' hsu
    · have hemp' : IsEmpty (Σ w' : {v : V // v ∉ U}, u' ⟶ w') := not_nonempty_iff.mp hne'
      have hemp : IsEmpty (Σ w : V, u'.val ⟶ w) := ⟨fun ⟨w, e⟩ ↦ by
        have hne : Nonempty (Σ w : V, u'.val ⟶ w) := ⟨⟨w, e⟩⟩
        rcases fin_two_eq_zero_or_one (G.playerOf ⟨u'.val, hne⟩) with hp | hp
        · exact hemp'.false ⟨⟨w, hnotU0 u'.val u'.property
            (G.owner_eq_some_iff.mpr ⟨hne, hp⟩) w ⟨e⟩⟩, e⟩
        · obtain ⟨w', hw'U, ⟨e'⟩⟩ := hnotU1 u'.val u'.property (G.owner_eq_some_iff.mpr ⟨hne, hp⟩)
          exact hemp'.false ⟨⟨w', hw'U⟩, e'⟩⟩
      rw [step_of_isEmpty G _ hemp, step_of_isEmpty G' _ hemp']

private noncomputable def attractorStep {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame (Fin 2) V) (S : Set V) : Set V :=
  S ∪ {v : V | (G.owner v = some 0 ∧ ∃ w ∈ S, Nonempty (v ⟶ w)) ∨
               (G.owner v = some 1 ∧ ∀ w : V, Nonempty (v ⟶ w) → w ∈ S)}

private noncomputable def attractor {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame (Fin 2) V) (S : Set V) : ℕ → Set V
  | 0 => S
  | k + 1 => attractorStep G (attractor G S k)

private theorem attractor_mono {V : Type uV} [Quiver.{uE} V] (G : GraphicalGame (Fin 2) V)
    (S : Set V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : attractor G S k₁ ⊆ attractor G S k₂ := by
  induction hk with
  | refl => exact Set.Subset.refl _
  | step _ ih => exact ih.trans Set.subset_union_left

private theorem attractor_stabilizes {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (S : Set V) :
    attractor G S (Fintype.card V + 1) = attractor G S (Fintype.card V) := by
  classical
  by_contra hne
  have hneq_all : ∀ k ≤ Fintype.card V, attractor G S (k + 1) ≠ attractor G S k := fun k hk heq ↦ by
    have hconst : ∀ d : ℕ, attractor G S (k + d) = attractor G S k := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih => change attractorStep G (attractor G S (k + d)) = _; rw [ih]; exact heq
    have hk1 : Fintype.card V = k + (Fintype.card V - k) := (Nat.add_sub_cancel' hk).symm
    have hk2 : Fintype.card V + 1 = k + (Fintype.card V - k + 1) := by omega
    rw [hk2, hk1, hconst, hconst] at hne; exact hne rfl
  let cardAt : ℕ → ℕ := fun k ↦ (Finset.univ.filter fun v ↦ v ∈ attractor G S k).card
  have hlt : ∀ k ≤ Fintype.card V, cardAt k < cardAt (k + 1) := fun k hk ↦ by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Set.subset_union_left hv
    · obtain ⟨v, hv1, hv0⟩ := Set.not_subset.mp fun hsub ↦
        hneq_all k hk (Set.Subset.antisymm hsub Set.subset_union_left)
      exact ⟨v, by simp [hv1], by simp [hv0]⟩
  have hle_card : ∀ k ≤ Fintype.card V + 1, k ≤ cardAt k := fun k hk ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hk))
        (hlt k (Nat.lt_succ_iff.mp hk)))
  have hcard_le : cardAt (Fintype.card V + 1) ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset V)
      (fun v ↦ v ∈ attractor G S (Fintype.card V + 1))
  have hbound := le_trans (hle_card (Fintype.card V + 1) le_rfl) hcard_le; omega

private theorem positional_determinacy_of_sink_in_W {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (W : G.toDigraph.SCC → Prop)
    (S : G.toDigraph.SCC) (hS : S.IsSink) (hWS : W S)
    (ih : ∀ {V' : Type uV} [Quiver.{uE} V'] [Fintype V'], Fintype.card V' < Fintype.card V →
      ∀ (G' : GraphicalGame (Fin 2) V') (W' : G'.toDigraph.SCC → Prop),
        (∃ x'₀ : G'.Strategy 0, ∀ x'₁ : G'.Strategy 1,
          W' (G'.normalForm (finTwoPair x'₀ x'₁)).val) ∨
        (∃ x'₁ : G'.Strategy 1, ∀ x'₀ : G'.Strategy 0,
          ¬ W' (G'.normalForm (finTwoPair x'₀ x'₁)).val)) :
    (∃ x₀ : G.Strategy 0, ∀ x₁ : G.Strategy 1, W (G.normalForm (finTwoPair x₀ x₁)).val) ∨
    (∃ x₁ : G.Strategy 1, ∀ x₀ : G.Strategy 0, ¬ W (G.normalForm (finTwoPair x₀ x₁)).val) := by
  classical
  let U : Set V := attractor G S.carrier (Fintype.card V)
  have hSU : S.carrier ⊆ U := attractor_mono G S.carrier (Nat.zero_le _)
  have hstepU : attractorStep G U = U := attractor_stabilizes G S.carrier
  let rank : {v : V // v ∈ U} → ℕ :=
    fun v ↦ Nat.find (⟨Fintype.card V, v.property⟩ : ∃ k, v.val ∈ attractor G S.carrier k)
  have hattr_pred : ∀ v : {v : V // v ∈ U}, v.val ∉ S.carrier →
      (G.owner v.val = some 0 ∧ ∃ w : {w : V // w ∈ U}, Nonempty (v.val ⟶ w.val) ∧
          rank w < rank v) ∨
      (G.owner v.val = some 1 ∧
        ∀ w : V, Nonempty (v.val ⟶ w) → ∃ hwU : w ∈ U, rank ⟨w, hwU⟩ < rank v) := fun v hvS ↦ by
    have hmem : v.val ∈ attractor G S.carrier (rank v) :=
      Nat.find_spec (⟨Fintype.card V, v.property⟩ : ∃ k, v.val ∈ attractor G S.carrier k)
    have hrv_le : rank v ≤ Fintype.card V := Nat.find_le v.property
    cases hrv : rank v with
    | zero => rw [hrv] at hmem; exact (hvS hmem).elim
    | succ k =>
      rw [hrv] at hmem; have hk_le : k ≤ Fintype.card V := by omega
      rcases hmem with hv_prev | ⟨⟨hv0, w, hw, hvw⟩ | ⟨hv1, hall⟩⟩
      · exact (Nat.find_min _ (by omega : k < rank v) hv_prev).elim
      · have hwU : w ∈ U := attractor_mono G S.carrier hk_le hw
        have hfw : rank ⟨w, hwU⟩ ≤ k := Nat.find_le hw
        exact Or.inl ⟨hv0, ⟨w, hwU⟩, hvw, by omega⟩
      · refine Or.inr ⟨hv1, fun w hvw ↦ ?_⟩
        have hwU : w ∈ U := attractor_mono G S.carrier hk_le (hall w hvw)
        have hfw : rank ⟨w, hwU⟩ ≤ k := Nat.find_le (hall w hvw)
        exact ⟨hwU, by omega⟩
  have hex_attr0 : ∀ v : {v : V // v ∈ U}, v.val ∉ S.carrier → G.owner v.val = some 0 →
      ∃ w : {w : V // w ∈ U}, Nonempty (v.val ⟶ w.val) ∧ rank w < rank v := fun v hvS hv0 ↦ by
    rcases hattr_pred v hvS with ⟨_, hex⟩ | ⟨hv1, _⟩
    · exact hex
    · exact (Fin.zero_ne_one (Option.some.inj (hv0.symm.trans hv1))).elim
  have hnotU0 : ∀ v ∉ U, G.owner v = some 0 → ∀ w : V, Nonempty (v ⟶ w) → w ∉ U :=
    fun v hvU hv0 w hvw hwU ↦ hvU (hstepU ▸ Or.inr (Or.inl ⟨hv0, w, hwU, hvw⟩))
  have hnotU1 : ∀ v ∉ U, G.owner v = some 1 → ∃ w ∉ U, Nonempty (v ⟶ w) := fun v hvU hv1 ↦ by
    by_contra hnot; push Not at hnot
    exact hvU (hstepU ▸
      Or.inr (Or.inr ⟨hv1, fun w hvw ↦ by_contra fun hwU ↦ (hnot w hwU).elim hvw.some⟩))
  let x₀U : G.Strategy 0 := fun v ↦
    if hvU : v.val.val ∈ U then
      if hvS : v.val.val ∈ S.carrier then ⟨v.val.property.some.1, v.val.property.some.2⟩
      else
        let p := hex_attr0 ⟨v.val.val, hvU⟩ hvS
            (G.owner_eq_some_iff.mpr ⟨v.val.property, v.property⟩)
        ⟨p.choose.val, p.choose_spec.1.some⟩
    else ⟨v.val.property.some.1, v.val.property.some.2⟩
  have hreachS_of_memU : ∀ (x₀ : G.Strategy 0)
      (hx₀ : ∀ v : {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = 0},
        v.val.val ∈ U → x₀ v = x₀U v)
      (x₁ : G.Strategy 1) (u : V) (hu : u ∈ U),
      ∃ t : ℕ, (G.step (finTwoPair x₀ x₁))^[t] u ∈ S.carrier := fun x₀ hx₀ x₁ u hu ↦ by
    obtain ⟨k, hk⟩ : ∃ k, rank ⟨u, hu⟩ = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing u with
    | ind k ihk =>
      by_cases huS : u ∈ S.carrier
      · exact ⟨0, huS⟩
      · rcases hattr_pred ⟨u, hu⟩ huS with ⟨hu0, _⟩ | ⟨hu1, hall⟩
        · obtain ⟨hne, hp⟩ := G.owner_eq_some_iff.mp hu0
          let p := hex_attr0 ⟨u, hu⟩ huS hu0
          have hstep_eq : G.step (finTwoPair x₀ x₁) u = p.choose.val := by
            rw [step_eq_of_playerOf G _ hne hp, finTwoPair_zero, hx₀ ⟨⟨u, hne⟩, hp⟩ hu]
            simp only [x₀U, dite_eq_left_of_eq_true (eq_true hu),
              dite_eq_right_of_eq_false (eq_false huS)]
          obtain ⟨t, ht⟩ :=
              ihk (rank p.choose) (hk ▸ p.choose_spec.2) p.choose.val p.choose.property rfl
          exact ⟨t + 1, by rw [Function.iterate_succ_apply, hstep_eq]; exact ht⟩
        · obtain ⟨hne, _⟩ := G.owner_eq_some_iff.mp hu1
          obtain ⟨hwU, hlt_w⟩ :=
            hall _ (G.toDigraph_adj.mp (G.adj_step_of_nonempty (finTwoPair x₀ x₁) hne))
          obtain ⟨t, ht⟩ := ihk (rank ⟨G.step (finTwoPair x₀ x₁) u, hwU⟩) (hk ▸ hlt_w) _ hwU rfl
          exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩
  by_cases hinitU : G.init ∈ U
  · refine Or.inl ⟨x₀U, fun x₁ ↦ ?_⟩
    obtain ⟨t, ht⟩ := hreachS_of_memU x₀U (fun _ _ ↦ rfl) x₁ G.init hinitU
    have ht_play : G.play (finTwoPair x₀U x₁) t ∈ S.carrier := by rw [G.play_def]; exact ht
    rw [G.normalForm_eq_of_mem_sink (finTwoPair x₀U x₁) hS ht_play]; exact hWS
  · let _ : Quiver.{uE} {v : V // v ∉ U} := inducedSubquiver U
    let G' := G.restrictCompl U hinitU
    have hcard_lt : Fintype.card {v : V // v ∉ U} < Fintype.card V := by
      obtain ⟨s₀, hs₀⟩ := S.carrier_nonempty
      simpa only [Fintype.card_subtype, Finset.card_univ] using
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨s₀, Finset.mem_univ s₀, by simp [hSU hs₀]⟩)
    let W' : G'.toDigraph.SCC → Prop := fun C' ↦ ∃ v' ∈ C'.carrier, W (G.toDigraph.toSCC v'.val)
    rcases ih hcard_lt G' W' with ⟨x'₀, hx'₀⟩ | ⟨x'₁, hx'₁⟩
    · let x₀ : G.Strategy 0 := fun v ↦
        if hvU : v.val.val ∈ U then x₀U v
        else
          have hwU := hnotU0 v.val.val hvU (G.owner_eq_some_iff.mpr ⟨v.val.property, v.property⟩)
            v.val.property.some.1 ⟨v.val.property.some.2⟩
          let m := x'₀ ⟨⟨⟨v.val.val, hvU⟩, ⟨⟨⟨v.val.property.some.1, hwU⟩,
              v.val.property.some.2⟩⟩⟩, v.property⟩
          ⟨m.1.val, m.2⟩
      refine Or.inl ⟨x₀, fun x₁ ↦ ?_⟩
      by_cases hexU : ∃ t : ℕ, G.play (finTwoPair x₀ x₁) t ∈ U
      · obtain ⟨t₁, ht₁⟩ := hexU
        obtain ⟨t₂, ht₂⟩ := hreachS_of_memU x₀
          (fun _ hvU ↦ dite_eq_left_of_eq_true (eq_true hvU)) x₁ (G.play (finTwoPair x₀ x₁) t₁) ht₁
        rw [← G.play_add] at ht₂
        rw [G.normalForm_eq_of_mem_sink (finTwoPair x₀ x₁) hS ht₂]; exact hWS
      · push Not at hexU
        let x'₁ : G'.Strategy 1 := fun v' ↦
          have hv' : Nonempty (Σ w : V, v'.val.val.val ⟶ w) :=
              ⟨⟨v'.val.property.some.1.val, v'.val.property.some.2⟩⟩
          let m := x₁ ⟨⟨v'.val.val.val, hv'⟩, v'.property⟩
          if hmU : m.1 ∉ U then ⟨⟨m.1, hmU⟩, m.2⟩
          else
            let hex_w := hnotU1 v'.val.val.val v'.val.val.property
                (G.owner_eq_some_iff.mpr ⟨hv', v'.property⟩)
            ⟨⟨hex_w.choose, hex_w.choose_spec.1⟩, hex_w.choose_spec.2.some⟩
        have hplay_eq := play_restrictCompl_eq G U hinitU hnotU0 hnotU1 x₀ x₁ x'₀ x'₁
          (fun t iht ↦ by rw [← iht, ← play_succ]; exact hexU (t + 1))
          (fun u' _ _ _ _ ↦ by simp only [x₀, dite_eq_right_of_eq_false (eq_false u'.property)])
          (fun _ _ _ _ _ hmu ↦ by simp only [x'₁, dite_eq_left_of_eq_true (eq_true hmu)])
        obtain ⟨v', hv'_mem, hv'W⟩ := hx'₀ x'₁
        have hq_eq : G'.toDigraph.toSCC (G'.play (finTwoPair x'₀ x'₁) (Fintype.card V)) =
            (G'.normalForm (finTwoPair x'₀ x'₁)).val := by
          rw [normalForm_val]; exact G'.toSCC_play_eq_of_le _ (le_of_lt hcard_lt)
        obtain ⟨hr1, hr2⟩ :=
          Digraph.toSCC_eq_iff.mp (hq_eq.trans (Digraph.SCC.mem_carrier.mp hv'_mem).symm)
        have hscc_eq : (G.normalForm (finTwoPair x₀ x₁)).val = G.toDigraph.toSCC v'.val := by
          rw [normalForm_val, hplay_eq (Fintype.card V)]
          exact Digraph.toSCC_eq_iff.mpr
            ⟨reflTransGen_toDigraph_of_restrictCompl G U hinitU hr1,
             reflTransGen_toDigraph_of_restrictCompl G U hinitU hr2⟩
        rwa [hscc_eq]
    · let x₁ : G.Strategy 1 := fun v ↦
        if hvU : v.val.val ∈ U then ⟨v.val.property.some.1, v.val.property.some.2⟩
        else
          let hex_w := hnotU1 v.val.val hvU (G.owner_eq_some_iff.mpr ⟨v.val.property, v.property⟩)
          let m := x'₁ ⟨⟨⟨v.val.val, hvU⟩,
            ⟨⟨⟨hex_w.choose, hex_w.choose_spec.1⟩, hex_w.choose_spec.2.some⟩⟩⟩, v.property⟩
          ⟨m.1.val, m.2⟩
      refine Or.inr ⟨x₁, fun x₀ ↦ ?_⟩
      let x'₀ : G'.Strategy 0 := fun v' ↦
        have hv' : Nonempty (Σ w : V, v'.val.val.val ⟶ w) :=
            ⟨⟨v'.val.property.some.1.val, v'.val.property.some.2⟩⟩
        let m := x₀ ⟨⟨v'.val.val.val, hv'⟩, v'.property⟩
        ⟨⟨m.1, hnotU0 v'.val.val.val v'.val.val.property
            (G.owner_eq_some_iff.mpr ⟨hv', v'.property⟩) m.1 ⟨m.2⟩⟩, m.2⟩
      have hplay_eq := play_restrictCompl_eq G U hinitU hnotU0 hnotU1 x₀ x₁ x'₀ x'₁
        (fun t _ ↦ by
          let u' := G'.play (finTwoPair x'₀ x'₁) t
          by_cases hne : Nonempty (Σ w : V, u'.val ⟶ w)
          · rcases fin_two_eq_zero_or_one (G.playerOf ⟨u'.val, hne⟩) with hp | hp
            · rw [step_eq_of_playerOf G _ hne hp, finTwoPair_zero]
              exact hnotU0 u'.val u'.property (G.owner_eq_some_iff.mpr ⟨hne, hp⟩) _
                ⟨(x₀ ⟨⟨u'.val, hne⟩, hp⟩).2⟩
            · rw [step_eq_of_playerOf G _ hne hp, finTwoPair_one]
              simp only [x₁, dite_eq_right_of_eq_false (eq_false u'.property)]; exact
                  (x'₁ _).1.property
          · rw [step_of_isEmpty G _ (not_nonempty_iff.mp hne)]; exact u'.property)
        (fun _ _ _ _ _ ↦ rfl)
        (fun u' _ _ _ _ _ ↦ by simp only [x₁, dite_eq_right_of_eq_false (eq_false u'.property)])
      let u' := G'.play (finTwoPair x'₀ x'₁) (Fintype.card V)
      have hu'_mem : u' ∈ (G'.normalForm (finTwoPair x'₀ x'₁)).val.carrier := by
        rw [Digraph.SCC.mem_carrier, normalForm_val]
        exact G'.toSCC_play_eq_of_le _ (le_of_lt hcard_lt)
      have hscc_eq : (G.normalForm (finTwoPair x₀ x₁)).val = G.toDigraph.toSCC u'.val := by
        rw [normalForm_val, hplay_eq (Fintype.card V)]
      rw [hscc_eq]; exact fun hW ↦ hx'₁ x'₀ ⟨u', hu'_mem, hW⟩

/-- Win–lose positional determinacy of finite two-person DG games at the strongly connected
component level: for any predicate `W : G.toDigraph.SCC → Prop`, either player `0` has a pure
stationary strategy forcing `W` or player `1` has a pure stationary strategy forcing `¬ W`. -/
theorem positional_determinacy_scc_two_player {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (W : G.toDigraph.SCC → Prop) :
    (∃ x₀ : G.Strategy 0, ∀ x₁ : G.Strategy 1, W (G.normalForm (finTwoPair x₀ x₁)).val) ∨
    (∃ x₁ : G.Strategy 1, ∀ x₀ : G.Strategy 0, ¬ W (G.normalForm (finTwoPair x₀ x₁)).val) := by
  obtain ⟨S, hS, _⟩ := G.exists_isSink
  by_cases hWS : W S
  · exact positional_determinacy_of_sink_in_W G W S hS hWS
      (fun _ G' W' ↦ positional_determinacy_scc_two_player G' W')
  · let hDG := toDigraph_eq G G.flipPlayers
    let Sf : G.flipPlayers.toDigraph.SCC := sccEquivOfEq hDG S
    have hSf : Sf.IsSink := (isSink_sccEquivOfEq hDG S).mpr hS
    let Wf : G.flipPlayers.toDigraph.SCC → Prop := fun Cf ↦ ¬ W (sccEquivOfEq hDG.symm Cf)
    have hWSf : Wf Sf := by
      dsimp only [Wf, Sf]; rw [← sccEquivOfEq_symm hDG, Equiv.symm_apply_apply]; exact hWS
    rcases positional_determinacy_of_sink_in_W G.flipPlayers Wf Sf hSf hWSf
        (fun _ G' W' ↦ positional_determinacy_scc_two_player G' W') with
      ⟨x₁f, hx₁f⟩ | ⟨x₀f, hx₀f⟩
    · refine Or.inr ⟨ofFlipStrategy G 1 x₁f, fun x₀ ↦ ?_⟩
      have hspec := hx₁f (toFlipStrategy G 1 x₀); dsimp only [Wf] at hspec
      have hrew : x₁f = toFlipStrategy G 0 (ofFlipStrategy G 1 x₁f) := rfl
      rw [hrew, sccEquiv_normalForm_flipPlayers] at hspec; exact hspec
    · refine Or.inl ⟨ofFlipStrategy G 0 x₀f, fun x₁ ↦ ?_⟩
      have hspec := hx₀f (toFlipStrategy G 0 x₁); dsimp only [Wf] at hspec
      have hrew : x₀f = toFlipStrategy G 1 (ofFlipStrategy G 0 x₀f) := rfl
      rw [hrew, sccEquiv_normalForm_flipPlayers] at hspec; exact not_not.mp hspec
termination_by Fintype.card V

/-- Win–lose positional determinacy of finite two-person DG games on outcomes: for any subset
`W : Set G.Outcome`, either player `0` has a pure stationary strategy forcing `W` or player `1`
has a pure stationary strategy avoiding `W`. -/
theorem positional_determinacy_two_player {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (W : Set G.Outcome) :
    (∃ x₀ : G.Strategy 0, ∀ x₁ : G.Strategy 1, G.normalForm (finTwoPair x₀ x₁) ∈ W) ∨
    (∃ x₁ : G.Strategy 1, ∀ x₀ : G.Strategy 0, G.normalForm (finTwoPair x₀ x₁) ∉ W) := by
  rcases G.positional_determinacy_scc_two_player
      (fun C ↦ ∃ h : ¬ G.IsTransientSCC C, (⟨C, h⟩ : G.Outcome) ∈ W) with
    ⟨x₀, hx₀⟩ | ⟨x₁, hx₁⟩
  · exact Or.inl ⟨x₀, fun x₁ ↦ (hx₀ x₁).2⟩
  · exact Or.inr ⟨x₁, fun x₀ hmem ↦ hx₁ x₀ ⟨(G.normalForm (finTwoPair x₀ x₁)).property, hmem⟩⟩

/-- The normal-form game form of any finite two-person DG game structure is tight (Washburn, 1990;
Boros and Gurvich, 2003; Gurvich, 2018). -/
theorem isTightTwo_normalForm {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) :
    IsTightTwo (fun (x₀ : G.Strategy 0) (x₁ : G.Strategy 1) ↦ G.normalForm (finTwoPair x₀ x₁)) :=
  isTightTwo_iff.mpr G.positional_determinacy_two_player

end PlayerSymmetryAndAttractor

section TwoPlayerNashSolvability

universe uι uV uE

private abbrev TargetStrategy {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) : Type _ :=
  ∀ v : {v : {v : V // Nonempty (Σ w : V, v ⟶ w)} // G.playerOf v = i},
    {w : V // Nonempty (v.val.val ⟶ w)}

private noncomputable def toStrategy {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) (ts : TargetStrategy G i) : G.Strategy i :=
  fun v ↦ ⟨(ts v).val, (ts v).property.some⟩

private noncomputable def ofStrategy {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    (G : GraphicalGame ι V) (i : ι) (s : G.Strategy i) : TargetStrategy G i :=
  fun v ↦ ⟨(s v).1, ⟨(s v).2⟩⟩

private theorem normalForm_toStrategy_ofStrategy {ι : Type uι} {V : Type uV} [Quiver.{uE} V]
    [Fintype V] (G : GraphicalGame ι V) (x : G.StrategyProfile) :
    G.normalForm (fun i ↦ toStrategy G i (ofStrategy G i (x i))) = G.normalForm x := by
  have hplay : ∀ t : ℕ,
      G.play (fun i ↦ toStrategy G i (ofStrategy G i (x i))) t = G.play x t := fun t ↦ by
    induction t with
    | zero => simp only [play_zero]
    | succ t ih =>
      rw [play_succ, play_succ, ih]
      by_cases h : Nonempty (Σ w : V, G.play x t ⟶ w)
      · rw [step_of_nonempty G _ h, step_of_nonempty G _ h]; rfl
      · have hemp : IsEmpty (Σ w : V, G.play x t ⟶ w) := not_nonempty_iff.mp h
        rw [step_of_isEmpty G _ hemp, step_of_isEmpty G _ hemp]
  apply Subtype.ext; rw [normalForm_val, normalForm_val, hplay]

/-- Gurvich (2018): the normal form of every finite two-person DG game structure on `Fin 2` is
Nash-solvable over real payoffs. -/
theorem isNashSolvable_two_player {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) : IsNashSolvable G.normalForm := by
  classical
  let _ : ∀ i, Nonempty (TargetStrategy G i) :=
      fun _ ↦ ⟨fun v ↦ ⟨v.val.property.some.1, ⟨v.val.property.some.2⟩⟩⟩
  let gT (ts : ∀ i : Fin 2, TargetStrategy G i) : G.Outcome :=
    G.normalForm (fun i ↦ toStrategy G i (ts i))
  have hsolT : IsNashSolvable gT := isNashSolvable_of_isTightTwo (isTightTwo_iff.mpr fun A ↦ by
    rcases isTightTwo_iff.mp G.isTightTwo_normalForm A with ⟨x₀, hx₀⟩ | ⟨x₁, hx₁⟩
    · refine Or.inl ⟨ofStrategy G 0 x₀, fun ts₁ ↦ ?_⟩
      have h1 : (fun i : Fin 2 ↦ toStrategy G i (finTwoPair (ofStrategy G 0 x₀) ts₁ i)) =
          (fun i ↦ toStrategy G i (ofStrategy G i (finTwoPair x₀ (toStrategy G 1 ts₁) i))) := by
        funext i; rcases fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [finTwoPair_zero]
        · simp only [finTwoPair_one]; rfl
      dsimp only [gT]; rw [h1, G.normalForm_toStrategy_ofStrategy]; exact hx₀ _
    · refine Or.inr ⟨ofStrategy G 1 x₁, fun ts₀ ↦ ?_⟩
      have h1 : (fun i : Fin 2 ↦ toStrategy G i (finTwoPair ts₀ (ofStrategy G 1 x₁) i)) =
          (fun i ↦ toStrategy G i (ofStrategy G i (finTwoPair (toStrategy G 0 ts₀) x₁ i))) := by
        funext i; rcases fin_two_eq_zero_or_one i with rfl | rfl
        · simp only [finTwoPair_zero]; rfl
        · simp only [finTwoPair_one]
      dsimp only [gT]; rw [h1, G.normalForm_toStrategy_ofStrategy]; exact hx₁ _)
  rw [isNashSolvable_iff] at hsolT ⊢; intro u
  obtain ⟨ts, hts⟩ := hsolT u
  refine ⟨fun i ↦ toStrategy G i (ts i), isNashEquilibrium_iff.mpr fun i y ↦ ?_⟩
  have hdev := (isNashEquilibrium_iff.mp hts) i (ofStrategy G i y)
  have hupd : (fun j ↦ toStrategy G j (Function.update ts i (ofStrategy G i y) j)) =
      (fun j ↦ toStrategy G j (ofStrategy G j
        (Function.update (fun k ↦ toStrategy G k (ts k)) i y j))) := by
    funext j; by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]; rfl
  dsimp only [gT] at hdev; rwa [hupd, G.normalForm_toStrategy_ofStrategy] at hdev

/-- Gurvich (2018): every finite two-person DG game on `Fin 2` admits a pure stationary Nash
equilibrium for every profile of strict linear preference orders. -/
theorem exists_isNashEquilibriumPref_two_player {V : Type uV} [Quiver.{uE} V] [Fintype V]
    (G : GraphicalGame (Fin 2) V) (pref : Fin 2 → LinearOrder G.Outcome) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x :=
  (isNashSolvable_iff_forall_linearOrder G.normalForm).mp G.isNashSolvable_two_player pref

/-- The normal form of every finite DG game structure with `Fintype.card ι ≤ 2` is Nash-solvable
over real payoffs. -/
theorem isNashSolvable_of_card_le_two {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {V : Type uV} [Quiver.{uE} V] [Fintype V] (G : GraphicalGame ι V)
    (hcard : Fintype.card ι ≤ 2) : IsNashSolvable G.normalForm := by
  let emb : ι ↪ Fin 2 :=
    (Fintype.equivFin ι).toEmbedding.trans ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
  exact G.isNashSolvable_of_mapPlayers emb (G.mapPlayers emb).isNashSolvable_two_player

/-- Every finite DG game structure over at most two players (`Fintype.card ι ≤ 2`) admits a pure
stationary Nash equilibrium for every profile of strict linear preference orders. -/
theorem exists_isNashEquilibriumPref_of_card_le_two {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {V : Type uV} [Quiver.{uE} V] [Fintype V] (G : GraphicalGame ι V)
    (hcard : Fintype.card ι ≤ 2) (pref : ι → LinearOrder G.Outcome) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x :=
  (isNashSolvable_iff_forall_linearOrder G.normalForm).mp
    (G.isNashSolvable_of_card_le_two hcard) pref

/-- Gurvich (2018): the normal form of every finite two-person DG game structure (`Fintype.card ι =
2`) is Nash-solvable over real payoffs. -/
theorem isNashSolvable_of_card_two {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {V : Type uV} [Quiver.{uE} V] [Fintype V] (G : GraphicalGame ι V)
    (hcard : Fintype.card ι = 2) : IsNashSolvable G.normalForm :=
  G.isNashSolvable_of_card_le_two (le_of_eq hcard)

/-- Every finite DG game structure over any two-player index type (`Fintype.card ι = 2`) admits a
pure stationary Nash equilibrium for every profile of strict linear preference orders. -/
theorem exists_isNashEquilibriumPref_of_card_two {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {V : Type uV} [Quiver.{uE} V] [Fintype V] (G : GraphicalGame ι V)
    (hcard : Fintype.card ι = 2) (pref : ι → LinearOrder G.Outcome) :
    ∃ x : G.StrategyProfile, IsNashEquilibriumPref G.normalForm pref x :=
  G.exists_isNashEquilibriumPref_of_card_le_two (le_of_eq hcard) pref

end TwoPlayerNashSolvability

section CyclicTwoPlayerWitness

/-- Three-position arena for a canonical cyclic two-person DG game: `pos0` (player `0`), `pos1`
(player `1`), and dead-end terminal position `term`. -/
inductive CyclicTwoPos : Type | pos0 | pos1 | term deriving DecidableEq

/-- Directed moves of `CyclicTwoPos`: each non-terminal position can either continue around the
two-cycle `{pos0, pos1}` or exit to `term`. -/
inductive CyclicTwoMove : CyclicTwoPos → CyclicTwoPos → Type
  | toPos1 : CyclicTwoMove .pos0 .pos1
  | p0ToTerm : CyclicTwoMove .pos0 .term
  | toPos0 : CyclicTwoMove .pos1 .pos0
  | p1ToTerm : CyclicTwoMove .pos1 .term

/-- Quiver instance on `CyclicTwoPos`. -/
instance instQuiverCyclicTwoPos : Quiver CyclicTwoPos := ⟨CyclicTwoMove⟩

/-- `Fintype` instance on `CyclicTwoPos`. -/
instance instFintypeCyclicTwoPos : Fintype CyclicTwoPos where
  elems := {.pos0, .pos1, .term}
  complete x := by cases x <;> simp

@[simp] theorem card_cyclicTwoPos : Fintype.card CyclicTwoPos = 3 := by rfl

/-- Canonical cyclic two-person DG game on `CyclicTwoPos` starting at `pos0`. -/
def cyclicTwoGame : GraphicalGame (Fin 2) CyclicTwoPos where
  playerOf
    | ⟨.pos0, _⟩ => 0
    | ⟨.pos1, _⟩ => 1
    | ⟨.term, h⟩ => nomatch h.some.2
  init := .pos0

/-- `CyclicTwoPos.term` is a dead-end terminal position of `cyclicTwoGame`. -/
theorem term_mem_terminals_cyclicTwoGame : CyclicTwoPos.term ∈ cyclicTwoGame.terminals := by
  rw [mem_terminals_iff]; exact ⟨fun ⟨_, e⟩ ↦ nomatch e⟩

private def cycStrat₀ : cyclicTwoGame.Strategy 0
  | ⟨⟨.pos0, _⟩, _⟩ => ⟨.pos1, .toPos1⟩
  | ⟨⟨.pos1, _⟩, hp⟩ => nomatch hp
  | ⟨⟨.term, hu⟩, _⟩ => nomatch hu.some.2

private def cycStrat₁ : cyclicTwoGame.Strategy 1
  | ⟨⟨.pos0, _⟩, hp⟩ => nomatch hp
  | ⟨⟨.pos1, _⟩, _⟩ => ⟨.pos0, .toPos0⟩
  | ⟨⟨.term, hu⟩, _⟩ => nomatch hu.some.2

/-- `cyclicTwoGame` realizes an inner cyclic outcome `{pos0, pos1}` when both players choose to
stay on the directed cycle. -/
theorem exists_innerOutcome_cyclicTwoGame :
    ∃ x : cyclicTwoGame.StrategyProfile, (cyclicTwoGame.normalForm x).IsInner := by
  let x := finTwoPair cycStrat₀ cycStrat₁
  refine ⟨x, Outcome.isInner_iff.mpr fun hsink ↦ ?_⟩
  have hne0 : Nonempty (Σ w : CyclicTwoPos, CyclicTwoPos.pos0 ⟶ w) := ⟨⟨.pos1, .toPos1⟩⟩
  have hne1 : Nonempty (Σ w : CyclicTwoPos, CyclicTwoPos.pos1 ⟶ w) := ⟨⟨.pos0, .toPos0⟩⟩
  have hstep0 : cyclicTwoGame.step x .pos0 = .pos1 := by
    rw [step_eq_of_playerOf cyclicTwoGame x hne0 (rfl : cyclicTwoGame.playerOf ⟨.pos0, hne0⟩ = 0)]
    change (finTwoPair cycStrat₀ cycStrat₁ 0 ⟨⟨.pos0, hne0⟩, rfl⟩).1 = .pos1
    rw [finTwoPair_zero]; rfl
  have hstep1 : cyclicTwoGame.step x .pos1 = .pos0 := by
    rw [step_eq_of_playerOf cyclicTwoGame x hne1 (rfl : cyclicTwoGame.playerOf ⟨.pos1, hne1⟩ = 1)]
    change (finTwoPair cycStrat₀ cycStrat₁ 1 ⟨⟨.pos1, hne1⟩, rfl⟩).1 = .pos0
    rw [finTwoPair_one]; rfl
  have hplay3 : cyclicTwoGame.play x 3 = .pos1 := by
    have hinit : cyclicTwoGame.init = .pos0 := rfl
    rw [play_succ, play_succ, play_succ, play_zero, hinit, hstep0, hstep1, hstep0]
  rw [normalForm_val, card_cyclicTwoPos, hplay3] at hsink
  have hmem_term : CyclicTwoPos.term ∈ (cyclicTwoGame.toDigraph.toSCC .pos1).carrier :=
    hsink.mem_carrier_of_adj (Digraph.SCC.mem_carrier_self _ _)
      (cyclicTwoGame.toDigraph_adj.mpr ⟨.p1ToTerm⟩)
  rcases ReflTransGen.cases_head
      (Digraph.toSCC_eq_iff.mp (Digraph.SCC.mem_carrier.mp hmem_term)).1 with h_eq | ⟨_, htz, _⟩
  · exact CyclicTwoPos.noConfusion h_eq
  · exact nomatch (cyclicTwoGame.toDigraph_adj.mp htz).some

/-- `cyclicTwoGame` has a Nash-solvable normal form. -/
theorem isNashSolvable_cyclicTwoGame : IsNashSolvable cyclicTwoGame.normalForm :=
  cyclicTwoGame.isNashSolvable_two_player

end CyclicTwoPlayerWitness

end GraphicalGame

end GameTheory
