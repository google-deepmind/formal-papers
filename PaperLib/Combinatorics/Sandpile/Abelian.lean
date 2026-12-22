/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Recurrence
import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Abelian Sandpile Model and Dhar's Burning Criterion

General theory of the Abelian sandpile model (ASM) on finite connected sinked simple graphs
`G : SimpleGraph (Option V)`, where `none` represents the absorbing sink vertex and `some v`
represents each non-sink vertex `v : V`.

## Main declarations

- `SimpleGraph.IsSandpileStable`, `SimpleGraph.StableSandpile`,
  `SimpleGraph.one_le_degree_some`, `SimpleGraph.maxStableSandpile`: stability predicate
  `∀ v, c v < G.degree (some v)`, finite subtype of stable configurations, positivity of non-sink
  degrees on connected sinked graphs, and the maximal stable configuration `deg(v) - 1`.
- `SimpleGraph.detToppleAt`, `SimpleGraph.DetToppleStep`,
  `SimpleGraph.isSandpileStable_iff_forall_not_detToppleStep`,
  `SimpleGraph.degree_le_detToppleAt_of_ne`, `SimpleGraph.detToppleAt_comm`,
  `SimpleGraph.sandpileWeight`, `SimpleGraph.sandpileWeight_lt_of_detToppleStep`: deterministic
  toppling steps, normal-form characterization of stability, diamond confluence, and explicit
  sink-distance Lyapunov termination.
- `SimpleGraph.detStab`, `SimpleGraph.reflTransGen_detToppleStep_iff_eq_detStab`,
  `SimpleGraph.detStab_coe_of_stable`, `SimpleGraph.detStab_detToppleAt`,
  `SimpleGraph.detStab_add_left`, `SimpleGraph.detStab_add_right`: order-independent deterministic
  stabilisation and Abelian addition compatibility.
- `SimpleGraph.asmStepPMF`, `SimpleGraph.asmKernel`, `SimpleGraph.IsDetRecurrent`,
  `SimpleGraph.reaches_maxStableSandpile`,
  `SimpleGraph.isDetRecurrent_iff_reaches_from_maxStableSandpile`,
  `SimpleGraph.isDetRecurrent_iff_ae_infinite_visits`: the ASM Markov chain on
  `G.StableSandpile` and equivalence of recurrence with reachability from `maxStableSandpile` and
  almost-sure infinite visits from every initial probability law.
- `SimpleGraph.IsDharAllowed`, `SimpleGraph.sinkNeighbors`,
  `SimpleGraph.exists_reflTransGen_detToppleStep_nsmul_sinkNeighbors_ge`,
  `SimpleGraph.isDetRecurrent_iff_isDharAllowed`: Dhar's allowed/burning characterization of
  deterministically recurrent configurations.

## References

* Thomas Selig, Haoyue Zhu, *Abelian and stochastic sandpile models on complete bipartite
  graphs*, arXiv:2409.11811 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace SimpleGraph

/-! ### Sandpile configurations, stability, and maximal stable configuration -/

section Stable

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- A non-sink grain configuration `c : V → ℕ` on a sinked graph `G : SimpleGraph (Option V)` is
**sandpile-stable** if every non-sink vertex `v : V` holds strictly fewer grains than its degree
`G.degree (some v)` in `G` (counting both non-sink neighbors and the sink `none`). -/
def IsSandpileStable (c : V → ℕ) : Prop :=
  ∀ v : V, c v < G.degree (some v)

theorem isSandpileStable_def (c : V → ℕ) :
    G.IsSandpileStable c = ∀ v : V, c v < G.degree (some v) := rfl

@[simp, grind =]
theorem isSandpileStable_iff {c : V → ℕ} :
    G.IsSandpileStable c ↔ ∀ v : V, c v < G.degree (some v) := Iff.rfl

/-- Decidability of `IsSandpileStable` on finite vertex sets. -/
instance instDecidablePredIsSandpileStable : DecidablePred G.IsSandpileStable :=
  fun c ↦ decidable_of_iff (∀ v : V, c v < G.degree (some v)) G.isSandpileStable_iff.symm

/-- The type of stable sandpile configurations on a sinked graph `G : SimpleGraph (Option V)`,
defined as the subtype `{c : V → ℕ // G.IsSandpileStable c}`. -/
def StableSandpile : Type _ :=
  {c : V → ℕ // G.IsSandpileStable c}
  deriving DecidableEq, Countable, MeasurableSpace, DiscreteMeasurableSpace,
    MeasurableSingletonClass

/-- Coercion of a stable sandpile configuration to its underlying grain-count function `V → ℕ`. -/
instance instCoeFunStableSandpile : CoeFun G.StableSandpile (fun _ ↦ V → ℕ) where
  coe c := c.val

/-- Construct a `G.StableSandpile` from a configuration `c : V → ℕ` and a stability proof. -/
def StableSandpile.mk (c : V → ℕ) (hc : G.IsSandpileStable c) : G.StableSandpile :=
  ⟨c, hc⟩

@[simp, grind =]
theorem StableSandpile.mk_apply (c : V → ℕ) (hc : G.IsSandpileStable c) (v : V) :
    StableSandpile.mk G c hc v = c v := rfl

/-- Two stable sandpile configurations are equal if and only if they have the same grain count at
every non-sink vertex. -/
@[ext]
theorem StableSandpile.ext {c₁ c₂ : G.StableSandpile} (h : ∀ v : V, c₁ v = c₂ v) : c₁ = c₂ :=
  Subtype.ext (funext h)

/-- Every stable sandpile configuration satisfies the vertexwise degree bound
`c v < G.degree (some v)`. -/
theorem StableSandpile.lt_degree (c : G.StableSandpile) (v : V) :
    c v < G.degree (some v) :=
  c.property v

/-- Canonical equivalence between `G.StableSandpile` and the finite product
`∀ v : V, Fin (G.degree (some v))`. -/
def stableSandpileEquivPiFin :
    G.StableSandpile ≃ ∀ v : V, Fin (G.degree (some v)) where
  toFun c v := ⟨c.val v, c.property v⟩
  invFun f := ⟨fun v ↦ (f v).val, fun v ↦ (f v).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem stableSandpileEquivPiFin_apply (c : G.StableSandpile) (v : V) :
    (G.stableSandpileEquivPiFin c v : ℕ) = c v := rfl

@[simp, grind =]
theorem stableSandpileEquivPiFin_symm_apply
    (f : ∀ v : V, Fin (G.degree (some v))) (v : V) :
    G.stableSandpileEquivPiFin.symm f v = (f v).val := rfl

/-- Computable finite-type structure on `G.StableSandpile` induced by
`stableSandpileEquivPiFin`. -/
instance instFintypeStableSandpile [DecidableEq V] : Fintype G.StableSandpile :=
  Fintype.ofEquiv (∀ v : V, Fin (G.degree (some v))) G.stableSandpileEquivPiFin.symm

/-- The number of stable sandpile configurations on `G` equals `∏ v : V, G.degree (some v)`. -/
theorem card_stableSandpile [DecidableEq V] :
    Fintype.card G.StableSandpile = ∏ v : V, G.degree (some v) := by
  rw [Fintype.card_congr G.stableSandpileEquivPiFin, Fintype.card_pi]
  simp

/-- On a connected sinked graph `G : SimpleGraph (Option V)`, every non-sink vertex `v : V` has
degree at least `1` (since `some v ≠ none` admits a walk to the sink `none`). -/
theorem one_le_degree_some (hG : G.Connected) (v : V) : 1 ≤ G.degree (some v) := by
  obtain ⟨p⟩ := hG (some v) none
  have hnil : ¬ p.Nil := fun h ↦ Option.some_ne_none v h.eq
  exact Finset.card_pos.mpr ⟨p.snd, (G.mem_neighborFinset _ _).mpr (p.adj_snd hnil)⟩

/-- The **maximal stable sandpile configuration** `c^{\max}` on a connected sinked graph `G`,
assigning `G.degree (some v) - 1` grains to each non-sink vertex `v : V`. -/
def maxStableSandpile (hG : G.Connected) : G.StableSandpile :=
  ⟨fun v ↦ G.degree (some v) - 1, fun v ↦ by
    dsimp only
    have hdeg := G.one_le_degree_some hG v
    omega⟩

theorem maxStableSandpile_def (hG : G.Connected) :
    (G.maxStableSandpile hG).val = fun v ↦ G.degree (some v) - 1 := rfl

@[simp, grind =]
theorem maxStableSandpile_apply (hG : G.Connected) (v : V) :
    G.maxStableSandpile hG v = G.degree (some v) - 1 := rfl

/-- Every stable configuration `c : G.StableSandpile` is pointwise bounded above by
`G.maxStableSandpile hG`. -/
theorem le_maxStableSandpile (hG : G.Connected) (c : G.StableSandpile) (v : V) :
    c v ≤ G.maxStableSandpile hG v := by
  have hc := c.property v
  rw [maxStableSandpile_apply]
  omega

end Stable

/-! ### Deterministic toppling, diamond confluence, and Lyapunov termination -/

section Toppling

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Elementary deterministic toppling of configuration `c : V → ℕ` at vertex `v : V`: `v` loses
`G.degree (some v)` grains and each non-sink neighbor `u ≠ v` adjacent to `v` receives `1` grain
(while any grain sent to the sink `none` exits the system). -/
def detToppleAt (c : V → ℕ) (v : V) : V → ℕ :=
  fun u ↦
    if u = v then c v - G.degree (some v)
    else c u + if G.Adj (some v) (some u) then 1 else 0

theorem detToppleAt_def (c : V → ℕ) (v : V) :
    G.detToppleAt c v = fun u ↦
      if u = v then c v - G.degree (some v)
      else c u + if G.Adj (some v) (some u) then 1 else 0 := rfl

theorem detToppleAt_apply (c : V → ℕ) (v u : V) :
    G.detToppleAt c v u =
      if u = v then c v - G.degree (some v)
      else c u + if G.Adj (some v) (some u) then 1 else 0 := rfl

@[simp, grind =]
theorem detToppleAt_self (c : V → ℕ) (v : V) :
    G.detToppleAt c v v = c v - G.degree (some v) := by
  simp [detToppleAt]

theorem detToppleAt_of_ne (c : V → ℕ) {v u : V} (huv : u ≠ v) :
    G.detToppleAt c v u = c u + if G.Adj (some v) (some u) then 1 else 0 := by
  simp [detToppleAt, huv]

/-- Legal one-step deterministic toppling relation `c → c'`: some unstable vertex `v : V`
(`G.degree (some v) ≤ c v`) topples to produce `c' = G.detToppleAt c v`. -/
def DetToppleStep (c c' : V → ℕ) : Prop :=
  ∃ v : V, G.degree (some v) ≤ c v ∧ c' = G.detToppleAt c v

theorem detToppleStep_def (c c' : V → ℕ) :
    G.DetToppleStep c c' = (∃ v : V, G.degree (some v) ≤ c v ∧ c' = G.detToppleAt c v) := rfl

@[simp, grind =]
theorem detToppleStep_iff {c c' : V → ℕ} :
    G.DetToppleStep c c' ↔ ∃ v : V, G.degree (some v) ≤ c v ∧ c' = G.detToppleAt c v := Iff.rfl

/-- A configuration `c` is sandpile-stable if and only if no legal deterministic toppling step
`G.DetToppleStep c c'` is available from `c`. -/
theorem isSandpileStable_iff_forall_not_detToppleStep {c : V → ℕ} :
    G.IsSandpileStable c ↔ ∀ c', ¬ G.DetToppleStep c c' := by
  constructor
  · rintro hc _ ⟨v, hv, -⟩
    exact Nat.not_le_of_gt (hc v) hv
  · intro h v
    by_contra hv
    exact h (G.detToppleAt c v) ⟨v, Nat.le_of_not_lt hv, rfl⟩

/-- Toppling a vertex `u ≠ v` preserves instability of `v`. -/
theorem degree_le_detToppleAt_of_ne {c : V → ℕ} {u v : V} (huv : u ≠ v)
    (hv : G.degree (some v) ≤ c v) :
    G.degree (some v) ≤ G.detToppleAt c u v := by
  rw [G.detToppleAt_of_ne c (Ne.symm huv)]
  omega

/-- **Diamond commutation of deterministic topplings**: toppling two distinct unstable vertices
`u ≠ v` in either order yields the exact same configuration. -/
theorem detToppleAt_comm {c : V → ℕ} {u v : V} (huv : u ≠ v)
    (hu : G.degree (some u) ≤ c u) (hv : G.degree (some v) ≤ c v) :
    G.detToppleAt (G.detToppleAt c u) v = G.detToppleAt (G.detToppleAt c v) u := by
  funext w
  by_cases hwu : w = u
  · subst hwu
    rw [G.detToppleAt_of_ne _ huv, G.detToppleAt_self, G.detToppleAt_self,
      G.detToppleAt_of_ne _ huv]
    by_cases h : G.Adj (some v) (some w)
    · simp only [h, ↓reduceIte]; omega
    · simp [h]
  · by_cases hwv : w = v
    · subst hwv
      rw [G.detToppleAt_self, G.detToppleAt_of_ne _ (Ne.symm huv),
        G.detToppleAt_of_ne _ (Ne.symm huv), G.detToppleAt_self]
      by_cases h : G.Adj (some u) (some w)
      · simp only [h, ↓reduceIte]; omega
      · simp [h]
    · rw [G.detToppleAt_of_ne _ hwv, G.detToppleAt_of_ne _ hwu,
        G.detToppleAt_of_ne _ hwu, G.detToppleAt_of_ne _ hwv]
      omega

/-- Strong one-step diamond property for `DetToppleStep`: any two legal toppling steps from `c`
either produce the same configuration or reconverge in a single legal step each. -/
theorem detToppleStep_diamond {c c₁ c₂ : V → ℕ}
    (h₁ : G.DetToppleStep c c₁) (h₂ : G.DetToppleStep c c₂) :
    c₁ = c₂ ∨ ∃ c₃, G.DetToppleStep c₁ c₃ ∧ G.DetToppleStep c₂ c₃ := by
  rcases h₁ with ⟨u, hu, rfl⟩
  rcases h₂ with ⟨v, hv, rfl⟩
  by_cases huv : u = v
  · exact Or.inl (huv ▸ rfl)
  · refine Or.inr ⟨G.detToppleAt (G.detToppleAt c u) v,
      ⟨v, G.degree_le_detToppleAt_of_ne huv hv, rfl⟩, ?_⟩
    exact ⟨u, G.degree_le_detToppleAt_of_ne (Ne.symm huv) hu,
      G.detToppleAt_comm huv hu hv⟩

end Toppling

section Weight

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V]

/-- Explicit sink-distance **Lyapunov weight** on sandpile configurations: a grain at vertex `u`
at distance `d = G.dist (some u) none` from the sink carries weight
`∑ r ∈ Icc 1 d, (|V| + 1) ^ (|V| + 1 - r)`. -/
noncomputable def sandpileWeight (c : V → ℕ) : ℕ :=
  ∑ u : V, c u *
    (∑ r ∈ Finset.Icc 1 (G.dist (some u) none),
      (Fintype.card V + 1) ^ (Fintype.card V + 1 - r))

theorem sandpileWeight_def (c : V → ℕ) :
    G.sandpileWeight c =
      ∑ u : V, c u *
        (∑ r ∈ Finset.Icc 1 (G.dist (some u) none),
          (Fintype.card V + 1) ^ (Fintype.card V + 1 - r)) := rfl

private noncomputable def vertexDistWeight (x : Option V) : ℕ :=
  ∑ r ∈ Finset.Icc 1 (G.dist x none),
    (Fintype.card V + 1) ^ (Fintype.card V + 1 - r)

private theorem vertexDistWeight_none : G.vertexDistWeight none = 0 := by
  simp [vertexDistWeight]

private theorem dist_none_le_card (hG : G.Connected) (x : Option V) :
    G.dist x none ≤ Fintype.card V := by
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist x none
  have hnodup := hp_path.support_nodup.length_le_card
  rw [Walk.length_support, Fintype.card_option] at hnodup
  omega

private theorem vertexDistWeight_le_of_dist_le {x : Option V} {m : ℕ}
    (hm : G.dist x none ≤ m) :
    G.vertexDistWeight x ≤
      ∑ r ∈ Finset.Icc 1 m, (Fintype.card V + 1) ^ (Fintype.card V + 1 - r) :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hm)

private theorem sum_Icc_succ_dist (N d : ℕ) :
    (∑ r ∈ Finset.Icc 1 (d + 1), N ^ (N - r)) =
      (∑ r ∈ Finset.Icc 1 d, N ^ (N - r)) + N ^ (N - (d + 1)) := by
  have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  omega

variable [DecidableEq V] [DecidableRel G.Adj]

/-- **Strict Lyapunov termination**: on a connected sinked graph `G`, every legal deterministic
toppling step strictly decreases `G.sandpileWeight`. -/
theorem sandpileWeight_lt_of_detToppleStep (hG : G.Connected) {c c' : V → ℕ}
    (h : G.DetToppleStep c c') :
    G.sandpileWeight c' < G.sandpileWeight c := by
  rcases h with ⟨v, hv_deg, rfl⟩
  set w := G.vertexDistWeight
  have hbal :
      G.sandpileWeight (G.detToppleAt c v) + G.degree (some v) * w (some v) =
        G.sandpileWeight c + ∑ x ∈ G.neighborFinset (some v), w x := by
    have hnbr :
        ∑ x ∈ G.neighborFinset (some v), w x =
          ∑ u : V, if G.Adj (some v) (some u) then w (some u) else 0 := by
      have hite := (Finset.sum_ite_mem (Finset.univ : Finset (Option V))
        (G.neighborFinset (some v)) w).symm
      rw [Finset.univ_inter] at hite
      rw [hite, Fintype.sum_option]
      simp [G.mem_neighborFinset, w, G.vertexDistWeight_none]
    rw [hnbr]
    have hsplit :
        ∀ u : V,
          G.detToppleAt c v u * w (some u) +
              (if u = v then G.degree (some v) * w (some v) else 0) =
            c u * w (some u) +
              (if G.Adj (some v) (some u) then w (some u) else 0) := by
      intro u
      by_cases huv : u = v
      · subst huv
        simp only [detToppleAt_self, ↓reduceIte, SimpleGraph.irrefl]
        rw [← Nat.add_mul, Nat.sub_add_cancel hv_deg, add_zero]
      · rw [G.detToppleAt_of_ne c huv]
        simp only [huv, ↓reduceIte, add_zero, Nat.add_mul]
        by_cases hadj : G.Adj (some v) (some u) <;> simp [hadj]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ ↦ hsplit u
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.sum_ite_eq'] at hsum
    change (∑ u : V, G.detToppleAt c v u * w (some u)) + G.degree (some v) * w (some v) =
      (∑ u : V, c u * w (some u)) + ∑ u : V, if G.Adj (some v) (some u) then w (some u) else 0
    exact hsum
  suffices hlt : ∑ x ∈ G.neighborFinset (some v), w x < G.degree (some v) * w (some v) by
    omega
  set d := G.dist (some v) none
  have hd_pos : 1 ≤ d := hG.pos_dist_of_ne (Option.some_ne_none v)
  have hd_le : d ≤ Fintype.card V := G.dist_none_le_card hG (some v)
  obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist (some v) none
  have hnil : ¬ p.Nil := fun hn ↦ by have := Walk.Nil.length_eq_zero hn; omega
  set x₀ := p.snd
  have hx₀_mem : x₀ ∈ G.neighborFinset (some v) := (G.mem_neighborFinset _ _).mpr (p.adj_snd hnil)
  have hx₀_dist : G.dist x₀ none ≤ d - 1 := by
    have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnil
    have hle : G.dist x₀ none ≤ p.tail.length := G.dist_le p.tail
    omega
  set N := Fintype.card V + 1
  set S_prev := ∑ r ∈ Finset.Icc 1 (d - 1), N ^ (N - r)
  have hw_v : w (some v) = S_prev + N ^ (N - d) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    change (∑ r ∈ Finset.Icc 1 d, N ^ (N - r)) = S_prev + N ^ (N - d)
    conv_lhs => rw [hd_eq]
    simpa [N, S_prev, ← hd_eq] using sum_Icc_succ_dist N (d - 1)
  have hw_x₀ : w x₀ ≤ S_prev := G.vertexDistWeight_le_of_dist_le hx₀_dist
  have hw_other :
      ∀ x ∈ (G.neighborFinset (some v)).erase x₀, w x ≤ w (some v) + N ^ (N - (d + 1)) := by
    intro x hx
    have hx_adj : G.Adj (some v) x :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
    have hx_dist : G.dist x none ≤ d + 1 := by
      have htri := hG.dist_triangle (u := x) (v := some v) (w := none)
      have hxv : G.dist x (some v) = 1 := G.dist_eq_one_iff_adj.mpr hx_adj.symm
      omega
    calc
      w x ≤ ∑ r ∈ Finset.Icc 1 (d + 1), N ^ (N - r) := G.vertexDistWeight_le_of_dist_le hx_dist
      _ = w (some v) + N ^ (N - (d + 1)) := sum_Icc_succ_dist N d
  set k := G.degree (some v)
  have hk_pos : 1 ≤ k := G.one_le_degree_some hG v
  have hk_lt : k < N := by simpa [Fintype.card_option, N, k] using G.degree_lt_card_verts (some v)
  have herase_card : ((G.neighborFinset (some v)).erase x₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem hx₀_mem, G.card_neighborFinset_eq_degree]
  have hsum_le :
      ∑ x ∈ G.neighborFinset (some v), w x ≤
        S_prev + (k - 1) * (w (some v) + N ^ (N - (d + 1))) := by
    rw [← Finset.insert_erase hx₀_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hsum_er : ∑ x ∈ (G.neighborFinset (some v)).erase x₀, w x ≤
        (k - 1) * (w (some v) + N ^ (N - (d + 1))) := by
      have h := Finset.sum_le_card_nsmul ((G.neighborFinset (some v)).erase x₀) w
        (w (some v) + N ^ (N - (d + 1))) hw_other
      simpa [herase_card, smul_eq_mul] using h
    exact add_le_add hw_x₀ hsum_er
  have hmul_lt : (k - 1) * N ^ (N - (d + 1)) < N ^ (N - d) := by
    have hexp : N - d = (N - (d + 1)) + 1 := by omega
    rw [hexp, pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  have hkw : k * w (some v) = w (some v) + (k - 1) * w (some v) := by
    have hk_eq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [hk_eq, Nat.add_mul, one_mul]
  rw [Nat.mul_add] at hsum_le
  omega

end Weight

/-! ### Deterministic stabilisation `detStab`, confluence, and Abelian compatibility -/

section DetStab

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private theorem exists_stable_reflTransGen (hG : G.Connected) (c : V → ℕ) :
    ∃ s : G.StableSandpile, Relation.ReflTransGen G.DetToppleStep c s.val := by
  suffices ∀ n : ℕ, ∀ c : V → ℕ, G.sandpileWeight c = n →
      ∃ s : G.StableSandpile, Relation.ReflTransGen G.DetToppleStep c s.val from
    this (G.sandpileWeight c) c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hwn
    by_cases hc : G.IsSandpileStable c
    · exact ⟨⟨c, hc⟩, .refl⟩
    · rw [G.isSandpileStable_iff_forall_not_detToppleStep] at hc
      push Not at hc
      obtain ⟨c', hc'⟩ := hc
      obtain ⟨s, hs⟩ := ih (G.sandpileWeight c')
        (hwn ▸ G.sandpileWeight_lt_of_detToppleStep hG hc') c' rfl
      exact ⟨s, .head hc' hs⟩

private theorem unique_stable_reflTransGen (hG : G.Connected) (c : V → ℕ)
    {s₁ s₂ : G.StableSandpile}
    (h₁ : Relation.ReflTransGen G.DetToppleStep c s₁.val)
    (h₂ : Relation.ReflTransGen G.DetToppleStep c s₂.val) :
    s₁ = s₂ := by
  apply Subtype.ext
  suffices ∀ n : ℕ, ∀ c : V → ℕ, G.sandpileWeight c = n →
      ∀ {d₁ d₂ : V → ℕ}, G.IsSandpileStable d₁ → G.IsSandpileStable d₂ →
        Relation.ReflTransGen G.DetToppleStep c d₁ →
        Relation.ReflTransGen G.DetToppleStep c d₂ → d₁ = d₂ from
    this (G.sandpileWeight c) c rfl s₁.property s₂.property h₁ h₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hwn d₁ d₂ hd₁ hd₂ hr₁ hr₂
    cases hr₁ using Relation.ReflTransGen.head_induction_on with
    | refl =>
      cases hr₂ using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ =>
        exact False.elim ((G.isSandpileStable_iff_forall_not_detToppleStep.mp hd₁) _ hstep)
    | @head _ c₁ hstep₁ htail₁ =>
      cases hr₂ using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact False.elim ((G.isSandpileStable_iff_forall_not_detToppleStep.mp hd₂) _ hstep₁)
      | @head _ c₂ hstep₂ htail₂ =>
        have hlt₁ : G.sandpileWeight c₁ < n :=
          hwn ▸ G.sandpileWeight_lt_of_detToppleStep hG hstep₁
        have hlt₂ : G.sandpileWeight c₂ < n :=
          hwn ▸ G.sandpileWeight_lt_of_detToppleStep hG hstep₂
        rcases G.detToppleStep_diamond hstep₁ hstep₂ with rfl | ⟨c₃, hc₁₃, hc₂₃⟩
        · exact ih (G.sandpileWeight c₁) hlt₁ c₁ rfl hd₁ hd₂ htail₁ htail₂
        · obtain ⟨s₃, hs₃⟩ := G.exists_stable_reflTransGen hG c₃
          have heq₁ : d₁ = s₃.val :=
            ih (G.sandpileWeight c₁) hlt₁ c₁ rfl hd₁ s₃.property htail₁ (.head hc₁₃ hs₃)
          have heq₂ : s₃.val = d₂ :=
            ih (G.sandpileWeight c₂) hlt₂ c₂ rfl s₃.property hd₂ (.head hc₂₃ hs₃) htail₂
          exact heq₁.trans heq₂

/-- Every configuration `c : V → ℕ` on a connected sinked graph `G` reduces via deterministic
toppling steps to a unique stable configuration `s : G.StableSandpile`. -/
theorem existsUnique_stable_reflTransGen_detToppleStep (hG : G.Connected) (c : V → ℕ) :
    ∃! s : G.StableSandpile, Relation.ReflTransGen G.DetToppleStep c s.val := by
  obtain ⟨s, hs⟩ := G.exists_stable_reflTransGen hG c
  exact ⟨s, hs, fun s' hs' ↦ G.unique_stable_reflTransGen hG c hs' hs⟩

/-- **Deterministic sandpile stabilisation** `DetStab`: the unique stable configuration reached
from `c : V → ℕ` by toppling unstable vertices in any order on a connected sinked graph `G`. -/
noncomputable def detStab (hG : G.Connected) (c : V → ℕ) : G.StableSandpile :=
  (G.existsUnique_stable_reflTransGen_detToppleStep hG c).choose

theorem detStab_def (hG : G.Connected) (c : V → ℕ) :
    G.detStab hG c = (G.existsUnique_stable_reflTransGen_detToppleStep hG c).choose := rfl

/-- Any configuration `c` reduces to `(G.detStab hG c).1` via deterministic topplings. -/
theorem reflTransGen_detToppleStep_detStab (hG : G.Connected) (c : V → ℕ) :
    Relation.ReflTransGen G.DetToppleStep c (G.detStab hG c).val :=
  (G.existsUnique_stable_reflTransGen_detToppleStep hG c).choose_spec.1

/-- **Order-independence (unique confluence) of deterministic stabilisation**: a stable
configuration `s` is reachable from `c` via deterministic topplings if and only if
`s = G.detStab hG c`. -/
theorem reflTransGen_detToppleStep_iff_eq_detStab (hG : G.Connected) (c : V → ℕ)
    (s : G.StableSandpile) :
    Relation.ReflTransGen G.DetToppleStep c s.val ↔ s = G.detStab hG c :=
  ⟨(G.existsUnique_stable_reflTransGen_detToppleStep hG c).choose_spec.2 s,
    fun h ↦ h ▸ G.reflTransGen_detToppleStep_detStab hG c⟩

/-- Stabilising an already-stable configuration `c` leaves its grain counts unchanged. -/
@[grind =]
theorem detStab_coe_of_stable (hG : G.Connected) {c : V → ℕ} (hc : G.IsSandpileStable c) :
    (G.detStab hG c).val = c :=
  congrArg Subtype.val
    ((G.reflTransGen_detToppleStep_iff_eq_detStab hG c ⟨c, hc⟩).mp .refl).symm

@[simp, grind =]
theorem detStab_val (hG : G.Connected) (s : G.StableSandpile) :
    G.detStab hG s.val = s :=
  ((G.reflTransGen_detToppleStep_iff_eq_detStab hG s.val s).mp .refl).symm

/-- Deterministic stabilisation is invariant along any sequence of deterministic toppling steps. -/
theorem detStab_eq_of_reflTransGen (hG : G.Connected) {c c' : V → ℕ}
    (h : Relation.ReflTransGen G.DetToppleStep c c') :
    G.detStab hG c = G.detStab hG c' :=
  ((G.reflTransGen_detToppleStep_iff_eq_detStab hG c (G.detStab hG c')).mp
    (h.trans (G.reflTransGen_detToppleStep_detStab hG c'))).symm

/-- Deterministic stabilisation is invariant under a single legal deterministic toppling step. -/
theorem detStab_eq_of_detToppleStep (hG : G.Connected) {c c' : V → ℕ}
    (h : G.DetToppleStep c c') :
    G.detStab hG c = G.detStab hG c' :=
  G.detStab_eq_of_reflTransGen hG (.single h)

/-- Toppling an unstable vertex `v` preserves `G.detStab hG`. -/
@[simp, grind =]
theorem detStab_detToppleAt (hG : G.Connected) {c : V → ℕ} {v : V}
    (hv : G.degree (some v) ≤ c v) :
    G.detStab hG (G.detToppleAt c v) = G.detStab hG c :=
  (G.detStab_eq_of_detToppleStep hG ⟨v, hv, rfl⟩).symm

/-- Adding a configuration `a` commutes with toppling any vertex `v` that is already unstable in
`b`. -/
theorem detToppleAt_add_left (a : V → ℕ) {b : V → ℕ} {v : V}
    (hv : G.degree (some v) ≤ b v) :
    G.detToppleAt (a + b) v = a + G.detToppleAt b v := by
  funext u
  by_cases huv : u = v
  · subst huv
    simp only [Pi.add_apply, detToppleAt_self]
    omega
  · simp only [Pi.add_apply, G.detToppleAt_of_ne _ huv]
    omega

/-- Adding a non-negative grain vector `a` on the left preserves legal one-step deterministic
topplings. -/
theorem detToppleStep_add_left (a : V → ℕ) {b b' : V → ℕ}
    (h : G.DetToppleStep b b') :
    G.DetToppleStep (a + b) (a + b') := by
  rcases h with ⟨v, hv, rfl⟩
  exact ⟨v, by simp only [Pi.add_apply]; omega, (G.detToppleAt_add_left a hv).symm⟩

/-- Adding a configuration `a` on the left preserves multi-step deterministic toppling
reductions. -/
theorem reflTransGen_detToppleStep_add_left (a : V → ℕ) {b b' : V → ℕ}
    (h : Relation.ReflTransGen G.DetToppleStep b b') :
    Relation.ReflTransGen G.DetToppleStep (a + b) (a + b') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (G.detToppleStep_add_left a hstep)

/-- Adding a configuration `b` on the right preserves multi-step deterministic toppling
reductions. -/
theorem reflTransGen_detToppleStep_add_right {a a' : V → ℕ} (b : V → ℕ)
    (h : Relation.ReflTransGen G.DetToppleStep a a') :
    Relation.ReflTransGen G.DetToppleStep (a + b) (a' + b) := by
  simpa [add_comm] using G.reflTransGen_detToppleStep_add_left b h

/-- Scaling a multi-step deterministic toppling reduction `a →* b` by `k : ℕ` yields a valid
reduction `k • a →* k • b`. -/
theorem reflTransGen_detToppleStep_nsmul (k : ℕ) {a b : V → ℕ}
    (h : Relation.ReflTransGen G.DetToppleStep a b) :
    Relation.ReflTransGen G.DetToppleStep (k • a) (k • b) := by
  induction k with
  | zero => simp [Relation.ReflTransGen.refl]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (G.reflTransGen_detToppleStep_add_right a ih).trans
      (G.reflTransGen_detToppleStep_add_left (k • b) h)

/-- **Toppling monotonicity**: if `a ≤ b` pointwise and `a` reduces to `a'`, then `b` reduces to
`(b - a) + a'` (which dominates `a'` pointwise). -/
theorem reflTransGen_detToppleStep_sub_add_of_le {a a' b : V → ℕ} (hab : a ≤ b)
    (h : Relation.ReflTransGen G.DetToppleStep a a') :
    Relation.ReflTransGen G.DetToppleStep b (b - a + a') := by
  have hba : b - a + a = b := funext fun u ↦ Nat.sub_add_cancel (hab u)
  simpa [hba] using G.reflTransGen_detToppleStep_add_left (b - a) h

/-- **Abelian addition compatibility (left)**: stabilising `a + b` agrees with first stabilising
`a` and then stabilising `(G.detStab hG a).1 + b`. -/
theorem detStab_add_left (hG : G.Connected) (a b : V → ℕ) :
    G.detStab hG (a + b) = G.detStab hG ((G.detStab hG a).val + b) :=
  G.detStab_eq_of_reflTransGen hG
    (G.reflTransGen_detToppleStep_add_right b (G.reflTransGen_detToppleStep_detStab hG a))

/-- **Abelian addition compatibility (right)**: stabilising `a + b` agrees with first stabilising
`b` and then stabilising `a + (G.detStab hG b).1`. -/
theorem detStab_add_right (hG : G.Connected) (a b : V → ℕ) :
    G.detStab hG (a + b) = G.detStab hG (a + (G.detStab hG b).val) := by
  rw [add_comm a b, G.detStab_add_left hG b a, add_comm]

end DetStab

/-! ### The ASM Markov chain on `G.StableSandpile` and recurrence characterizations -/

section Markov

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  [Nonempty V]

/-- One-step probability mass function of the **Abelian sandpile Markov chain** from stable
configuration `c`: pick a non-sink vertex `v : V` uniformly at random, add `1` grain at `v`, and
apply `G.detStab hG`. -/
noncomputable def asmStepPMF (hG : G.Connected) (c : G.StableSandpile) :
    PMF G.StableSandpile :=
  (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
    (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)])).map
    (fun v ↦ G.detStab hG (c.val + Pi.single v 1))

theorem asmStepPMF_def (hG : G.Connected) (c : G.StableSandpile) :
    G.asmStepPMF hG c =
      (PMF.ofFintype (fun _ : V ↦ (Fintype.card V : ℝ≥0∞)⁻¹)
        (by simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])).map
        (fun v ↦ G.detStab hG (c.val + Pi.single v 1)) := rfl

/-- A transition `c → c'` under `asmStepPMF` has strictly positive probability if and only if
`c' = G.detStab hG (c.1 + Pi.single v 1)` for some non-sink vertex `v : V`. -/
theorem asmStepPMF_pos_iff (hG : G.Connected) (c c' : G.StableSandpile) :
    0 < G.asmStepPMF hG c c' ↔ ∃ v : V, G.detStab hG (c.val + Pi.single v 1) = c' := by
  rw [pos_iff_ne_zero, ← PMF.mem_support_iff, asmStepPMF, PMF.mem_support_map_iff]
  simp [ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Transition kernel of the **Abelian sandpile Markov chain** on `G.StableSandpile`. -/
noncomputable def asmKernel (hG : G.Connected) :
    Kernel G.StableSandpile G.StableSandpile :=
  Kernel.ofPMF (G.asmStepPMF hG)

theorem asmKernel_def (hG : G.Connected) :
    G.asmKernel hG = Kernel.ofPMF (G.asmStepPMF hG) := rfl

/-- `G.asmKernel hG` is a Markov kernel on `G.StableSandpile`. -/
instance instIsMarkovKernelAsmKernel (hG : G.Connected) :
    IsMarkovKernel (G.asmKernel hG) := by
  unfold asmKernel
  infer_instance

@[simp, grind =]
theorem asmKernel_apply_singleton (hG : G.Connected) (c c' : G.StableSandpile) :
    G.asmKernel hG c {c'} = G.asmStepPMF hG c c' :=
  Kernel.ofPMF_apply_singleton _ _ _

/-- A one-step transition `c → c'` of `G.asmKernel hG` has positive mass if and only if adding a
single grain at some `v : V` and stabilising produces `c'`. -/
theorem asmKernel_pos_iff (hG : G.Connected) (c c' : G.StableSandpile) :
    0 < G.asmKernel hG c {c'} ↔ ∃ v : V, G.detStab hG (c.val + Pi.single v 1) = c' := by
  rw [asmKernel_apply_singleton, G.asmStepPMF_pos_iff]

/-- A stable sandpile configuration `c` is **deterministically recurrent** if it is a recurrent
state of the ASM Markov kernel `G.asmKernel hG`. -/
def IsDetRecurrent (hG : G.Connected) (c : G.StableSandpile) : Prop :=
  (G.asmKernel hG).IsRecurrent c

theorem isDetRecurrent_def (hG : G.Connected) (c : G.StableSandpile) :
    G.IsDetRecurrent hG c = (G.asmKernel hG).IsRecurrent c := rfl

@[simp, grind =]
theorem isDetRecurrent_iff (hG : G.Connected) (c : G.StableSandpile) :
    G.IsDetRecurrent hG c ↔ (G.asmKernel hG).IsRecurrent c := Iff.rfl

/-- Multi-step reachability `c ⇝ c'` under `G.asmKernel hG` holds if and only if there exists a
non-negative added grain configuration `e : V → ℕ` such that `G.detStab hG (c.1 + e) = c'`. -/
theorem reaches_asmKernel_iff_exists_add (hG : G.Connected) (c c' : G.StableSandpile) :
    (G.asmKernel hG).Reaches c c' ↔ ∃ e : V → ℕ, G.detStab hG (c.val + e) = c' := by
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := (Kernel.reaches_def c c').mp hr
    clear hr
    induction n generalizing c' with
    | zero =>
      have hc' : c = c' := by
        by_contra hne
        rw [show ((G.asmKernel hG) ^ 0 : Kernel G.StableSandpile G.StableSandpile) =
              Kernel.id from rfl,
            Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton c'),
            Set.indicator_of_notMem (by simpa using hne)] at hn
        exact lt_irrefl _ hn
      exact ⟨0, by simp [hc']⟩
    | succ n ih =>
      rw [Kernel.pow_add_apply_eq_tsum _ n 1 c {c'}, pos_iff_ne_zero, Ne, tsum_eq_zero_iff] at hn
      push Not at hn
      obtain ⟨b, hb⟩ := hn
      have hb₁ : 0 < ((G.asmKernel hG) ^ n) c {b} :=
        pos_iff_ne_zero.mpr (left_ne_zero_of_mul hb)
      have hb₂ : 0 < G.asmKernel hG b {c'} := by
        simpa [pow_one, pos_iff_ne_zero] using right_ne_zero_of_mul hb
      obtain ⟨e₁, he₁⟩ := ih b hb₁
      obtain ⟨v, hv⟩ := (G.asmKernel_pos_iff hG b c').mp hb₂
      refine ⟨e₁ + Pi.single v 1, ?_⟩
      rw [← add_assoc, G.detStab_add_left hG (c.val + e₁), he₁, hv]
  · rintro ⟨e, he⟩
    suffices ∀ m : ℕ, ∀ (a : G.StableSandpile) (d : V → ℕ), ∑ u : V, d u = m →
        G.detStab hG (a.val + d) = c' → (G.asmKernel hG).Reaches a c' from
      this (∑ u : V, e u) c e rfl he
    intro m
    induction m with
    | zero =>
      intro a d hd hstab
      have hd0 : d = 0 := funext fun u ↦ Finset.sum_eq_zero_iff.mp hd u (Finset.mem_univ u)
      subst hd0
      rw [add_zero, G.detStab_val hG a] at hstab
      exact hstab ▸ Kernel.Reaches.refl a
    | succ m ih =>
      intro a d hd hstab
      obtain ⟨v, -, hv_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [hd]; exact Nat.succ_ne_zero m)
      set d' : V → ℕ := d - Pi.single v 1
      have hd_decomp : (Pi.single v 1 : V → ℕ) + d' = d := by
        funext u
        by_cases huv : u = v
        · subst huv
          simp only [d', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [d', huv]
      have hd'_sum : ∑ u : V, d' u = m := by
        have hsum : (∑ u : V, (Pi.single v 1 : V → ℕ) u) + ∑ u : V, d' u = ∑ u : V, d u := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ congrFun hd_decomp u
        have h1 : ∑ u : V, (Pi.single v 1 : V → ℕ) u = 1 := by simp [Pi.single_apply]
        omega
      set b := G.detStab hG (a.val + Pi.single v 1)
      have hab : (G.asmKernel hG).Reaches a b :=
        Kernel.reaches_of_pos ((G.asmKernel_pos_iff hG a b).mpr ⟨v, rfl⟩)
      have hb_stab : G.detStab hG (b.val + d') = c' := by
        rw [← G.detStab_add_left hG (a.val + Pi.single v 1) d', add_assoc, hd_decomp, hstab]
      exact hab.trans (ih b d' hd'_sum hb_stab)

/-- Every stable configuration `c₀ : G.StableSandpile` reaches `G.maxStableSandpile hG` under the
ASM Markov chain (by adding grains up to `deg(v) - 1`, triggering zero topplings). -/
theorem reaches_maxStableSandpile (hG : G.Connected) (c₀ : G.StableSandpile) :
    (G.asmKernel hG).Reaches c₀ (G.maxStableSandpile hG) := by
  rw [G.reaches_asmKernel_iff_exists_add hG]
  refine ⟨(G.maxStableSandpile hG).val - c₀.val, ?_⟩
  have hadd : c₀.val + ((G.maxStableSandpile hG).val - c₀.val) = (G.maxStableSandpile hG).val :=
    funext fun v ↦ Nat.add_sub_of_le (G.le_maxStableSandpile hG c₀ v)
  rw [hadd, G.detStab_val hG]

/-- The maximal stable configuration `G.maxStableSandpile hG` is deterministically recurrent. -/
theorem isDetRecurrent_maxStableSandpile (hG : G.Connected) :
    G.IsDetRecurrent hG (G.maxStableSandpile hG) := by
  have : Nonempty G.StableSandpile := ⟨G.maxStableSandpile hG⟩
  obtain ⟨y, hy⟩ := (G.asmKernel hG).exists_isRecurrent
  exact hy.of_reaches (G.reaches_maxStableSandpile hG y)

/-- **Reachability characterization of ASM recurrence**: a stable configuration `c` is
deterministically recurrent if and only if `c` is reachable from `G.maxStableSandpile hG` under
`G.asmKernel hG`. -/
theorem isDetRecurrent_iff_reaches_from_maxStableSandpile (hG : G.Connected)
    (c : G.StableSandpile) :
    G.IsDetRecurrent hG c ↔ (G.asmKernel hG).Reaches (G.maxStableSandpile hG) c :=
  ⟨fun hc ↦ hc.reaches_of_reaches (G.reaches_maxStableSandpile hG c),
    fun hr ↦ (G.isDetRecurrent_maxStableSandpile hG).of_reaches hr⟩

/-- **Infinite-visit characterization of ASM recurrence**: a stable configuration `c` is
deterministically recurrent if and only if for every initial probability measure `ν` on
`G.StableSandpile`, almost every trajectory of `markovChainLaw ν (G.asmKernel hG)` visits `c`
infinitely often. -/
theorem isDetRecurrent_iff_ae_infinite_visits (hG : G.Connected) (c : G.StableSandpile) :
    G.IsDetRecurrent hG c ↔
      ∀ (ν : Measure G.StableSandpile) [IsProbabilityMeasure ν],
        ∀ᵐ ω ∂markovChainLaw ν (G.asmKernel hG), {t : ℕ | ω t = c}.Infinite := by
  constructor
  · intro hc ν _
    have hmax_c := (G.isDetRecurrent_iff_reaches_from_maxStableSandpile hG c).mp hc
    have hreach : ∀ x : G.StableSandpile, ∃ n : ℕ, 0 < ((G.asmKernel hG) ^ n) x {c} :=
      fun x ↦ (Kernel.reaches_def x c).mp ((G.reaches_maxStableSandpile hG x).trans hmax_c)
    have hhit := (G.asmKernel hG).ae_hittingAfter_ne_top_of_finite
      (measurableSet_singleton c) hreach ν
    have hinf := Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top ν (G.asmKernel hG)
      (Kernel.isRecurrent_iff.mp hc)
    filter_upwards [hhit, hinf] with ω h₁ h₂ using h₂ h₁
  · intro hall
    rw [IsDetRecurrent, Kernel.isRecurrent_iff]
    have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac c) (G.asmKernel hG),
        Function.hittingAfter ω {c} 1 ≠ ⊤ := by
      filter_upwards [hall (Measure.dirac c)] with ω hω
      obtain ⟨t, ht_eq, ht_pos⟩ := hω.exists_gt 0
      exact ne_top_of_le_ne_top WithTop.coe_ne_top
        (Function.hittingAfter_le_of_mem (Nat.succ_le_of_lt ht_pos)
          (Set.mem_singleton_iff.mpr ht_eq))
    have hmeas : MeasurableSet
        {ω : ℕ → G.StableSandpile | Function.hittingAfter ω {c} 1 ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton c) 1
    exact (prob_compl_eq_zero_iff hmeas).mp (ae_iff.mp hae)

end Markov

/-! ### Dhar's allowed configurations and burning characterization of recurrence -/

section DharDefs

variable {V : Type*} (G : SimpleGraph (Option V)) [DecidableRel G.Adj]

/-- A grain configuration `c : V → ℕ` is **Dhar-allowed** (contains no forbidden subconfiguration)
if every nonempty subset `U : Finset V` has at least one vertex `u ∈ U` whose grain count `c u` is
at least its induced degree `(U.filter fun w ↦ G.Adj (some u) (some w)).card` inside `U`. -/
def IsDharAllowed (c : V → ℕ) : Prop :=
  ∀ U : Finset V, U.Nonempty →
    ∃ u ∈ U, (U.filter fun w ↦ G.Adj (some u) (some w)).card ≤ c u

theorem isDharAllowed_def (c : V → ℕ) :
    G.IsDharAllowed c =
      ∀ U : Finset V, U.Nonempty →
        ∃ u ∈ U, (U.filter fun w ↦ G.Adj (some u) (some w)).card ≤ c u := rfl

@[simp, grind =]
theorem isDharAllowed_iff {c : V → ℕ} :
    G.IsDharAllowed c ↔
      ∀ U : Finset V, U.Nonempty →
        ∃ u ∈ U, (U.filter fun w ↦ G.Adj (some u) (some w)).card ≤ c u := Iff.rfl

/-- Decidability of `IsDharAllowed` on finite vertex sets. -/
instance instDecidablePredIsDharAllowed [Fintype V] : DecidablePred G.IsDharAllowed :=
  fun c ↦ decidable_of_iff _ (G.isDharAllowed_iff (c := c)).symm

/-- Pointwise larger configurations preserve `IsDharAllowed`. -/
theorem isDharAllowed_mono {c c' : V → ℕ} (hc : G.IsDharAllowed c) (hle : c ≤ c') :
    G.IsDharAllowed c' := fun U hU ↦
  let ⟨u, huU, hu⟩ := hc U hU
  ⟨u, huU, hu.trans (hle u)⟩

/-- Adding any non-negative grain configuration preserves `IsDharAllowed`. -/
theorem isDharAllowed_add_right {c : V → ℕ} (hc : G.IsDharAllowed c) (d : V → ℕ) :
    G.IsDharAllowed (c + d) :=
  G.isDharAllowed_mono hc fun u ↦ Nat.le_add_right (c u) (d u)

/-- The **sink-neighbor burning configuration** `β_G : V → ℕ` assigning `1` grain to each non-sink
vertex adjacent to the sink `none`, and `0` otherwise. -/
def sinkNeighbors : V → ℕ :=
  fun u ↦ if G.Adj none (some u) then 1 else 0

theorem sinkNeighbors_def :
    G.sinkNeighbors = fun u ↦ if G.Adj none (some u) then 1 else 0 := rfl

@[simp, grind =]
theorem sinkNeighbors_apply (u : V) :
    G.sinkNeighbors u = if G.Adj none (some u) then 1 else 0 := rfl

end DharDefs

section DharTheorem

variable {V : Type*} (G : SimpleGraph (Option V)) [Fintype V] [DecidableRel G.Adj]

/-- On a connected sinked graph `G`, `G.maxStableSandpile hG` is Dhar-allowed (witnessed on each
nonempty `U` by a vertex `u ∈ U` minimizing `G.dist (some u) none`). -/
theorem isDharAllowed_maxStableSandpile (hG : G.Connected) :
    G.IsDharAllowed (G.maxStableSandpile hG).val := by
  classical
  intro U hU
  obtain ⟨u, huU, hmin⟩ := Finset.exists_min_image U (fun w ↦ G.dist (some w) none) hU
  set d := G.dist (some u) none
  have hd_pos : 1 ≤ d := hG.pos_dist_of_ne (Option.some_ne_none u)
  obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist (some u) none
  have hnil : ¬ p.Nil := fun hn ↦ by have := Walk.Nil.length_eq_zero hn; omega
  set x₀ := p.snd
  have hx₀_mem : x₀ ∈ G.neighborFinset (some u) :=
    (G.mem_neighborFinset _ _).mpr (p.adj_snd hnil)
  have hx₀_dist : G.dist x₀ none ≤ d - 1 := by
    have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnil
    have hle : G.dist x₀ none ≤ p.tail.length := G.dist_le p.tail
    omega
  refine ⟨u, huU, ?_⟩
  let emb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  have hsub :
      (U.filter fun w ↦ G.Adj (some u) (some w)).map emb ⊆
        (G.neighborFinset (some u)).erase x₀ := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_erase, G.mem_neighborFinset]
    refine ⟨fun hwx₀ ↦ ?_, hw.2⟩
    have hw_min : d ≤ G.dist (some w) none := hmin w hw.1
    change some w = x₀ at hwx₀
    rw [hwx₀] at hw_min
    omega
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem hx₀_mem,
      G.card_neighborFinset_eq_degree] at hcard_le
  exact hcard_le

private theorem degree_some_eq_sinkNeighbors_add_card_univ (u : V) :
    G.degree (some u) =
      G.sinkNeighbors u + (Finset.univ.filter fun w : V ↦ G.Adj (some u) (some w)).card := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hite := (Finset.sum_ite_mem (Finset.univ : Finset (Option V))
    (G.neighborFinset (some u)) (fun _ ↦ (1 : ℕ))).symm
  rw [Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one] at hite
  rw [hite, Fintype.sum_option, sinkNeighbors_apply, Finset.card_filter]
  have hsymm : G.Adj (some u) none ↔ G.Adj none (some u) := G.adj_comm _ _
  simp [G.mem_neighborFinset, hsymm]

variable [DecidableEq V]

/-- `IsDharAllowed` is preserved under any legal deterministic toppling step `G.DetToppleStep`. -/
theorem isDharAllowed_of_detToppleStep {c c' : V → ℕ}
    (hc : G.IsDharAllowed c) (hstep : G.DetToppleStep c c') :
    G.IsDharAllowed c' := by
  rcases hstep with ⟨x, _, rfl⟩
  intro U hU
  by_cases hxU : x ∈ U
  · by_cases hUer : (U.erase x).Nonempty
    · obtain ⟨u, hu_er, hu_le⟩ := hc (U.erase x) hUer
      have huU : u ∈ U := Finset.mem_of_mem_erase hu_er
      have hux : u ≠ x := Finset.ne_of_mem_erase hu_er
      refine ⟨u, huU, ?_⟩
      have hU_eq : U = insert x (U.erase x) := (Finset.insert_erase hxU).symm
      conv_lhs => rw [hU_eq, Finset.filter_insert]
      rw [G.detToppleAt_of_ne c hux]
      have hsymm : G.Adj (some x) (some u) ↔ G.Adj (some u) (some x) := G.adj_comm _ _
      by_cases hadj : G.Adj (some u) (some x)
      · simp only [hadj, hsymm, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · simp only [hadj, hsymm, ↓reduceIte, add_zero]
        exact hu_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hUer
      have hU_sing : U = {x} := by rw [← Finset.insert_erase hxU, hUer]; rfl
      refine ⟨x, hxU, ?_⟩
      rw [hU_sing, Finset.filter_singleton]
      simp
  · obtain ⟨u, huU, hu_le⟩ := hc U hU
    have hux : u ≠ x := fun h ↦ hxU (h ▸ huU)
    refine ⟨u, huU, ?_⟩
    rw [G.detToppleAt_of_ne c hux]
    omega

/-- `IsDharAllowed` is preserved along multi-step deterministic toppling reductions. -/
theorem isDharAllowed_of_reflTransGen_detToppleStep {c c' : V → ℕ}
    (hc : G.IsDharAllowed c) (h : Relation.ReflTransGen G.DetToppleStep c c') :
    G.IsDharAllowed c' := by
  induction h with
  | refl => exact hc
  | tail _ hstep ih => exact G.isDharAllowed_of_detToppleStep ih hstep

private theorem card_univ_adj_split (U : Finset V) (u : V) :
    (Finset.univ.filter fun w : V ↦ G.Adj (some u) (some w)).card =
      (U.filter fun w : V ↦ G.Adj (some u) (some w)).card +
        (Finset.univ.filter fun w : V ↦ w ∉ U ∧ G.Adj (some u) (some w)).card := by
  have hdisj :
      Disjoint (U.filter fun w : V ↦ G.Adj (some u) (some w))
        (Finset.univ.filter fun w : V ↦ w ∉ U ∧ G.Adj (some u) (some w)) :=
    Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦
      (Finset.mem_filter.mp hw₂).2.1 (Finset.mem_filter.mp hw₁).1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  by_cases hw : w ∈ U <;> simp [hw]

/-- **Dhar's burning reduction**: if `c : V → ℕ` is Dhar-allowed, then starting from
`c + G.sinkNeighbors`, every vertex of `V` topples once in a legal deterministic toppling sequence
that returns to `c`. -/
theorem reflTransGen_detToppleStep_add_sinkNeighbors {c : V → ℕ} (hc : G.IsDharAllowed c) :
    Relation.ReflTransGen G.DetToppleStep (c + G.sinkNeighbors) c := by
  let burnInv (U : Finset V) (b : V → ℕ) : Prop :=
    (∀ u ∈ U,
      b u = c u + G.sinkNeighbors u +
        (Finset.univ.filter fun w : V ↦ w ∉ U ∧ G.Adj (some u) (some w)).card) ∧
    (∀ u, u ∉ U →
      b u + (U.filter fun w : V ↦ G.Adj (some u) (some w)).card = c u)
  suffices ∀ k : ℕ, ∀ (U : Finset V) (b : V → ℕ), U.card = k → burnInv U b →
      Relation.ReflTransGen G.DetToppleStep b c by
    exact this (Finset.univ : Finset V).card Finset.univ (c + G.sinkNeighbors) rfl
      ⟨fun u _ ↦ by simp, fun u hu ↦ False.elim (hu (Finset.mem_univ u))⟩
  intro k
  induction k with
  | zero =>
    intro U b hk hinv
    obtain rfl : U = ∅ := Finset.card_eq_zero.mp hk
    obtain rfl : b = c := funext fun u ↦ by simpa using hinv.2 u (Finset.notMem_empty u)
    exact .refl
  | succ k ih =>
    intro U b hk hinv
    obtain ⟨x, hxU, hx_le⟩ := hc U (Finset.card_pos.mp (by omega))
    have hdeg_x : G.degree (some x) =
        G.sinkNeighbors x + (U.filter fun w ↦ G.Adj (some x) (some w)).card +
          (Finset.univ.filter fun w ↦ w ∉ U ∧ G.Adj (some x) (some w)).card := by
      rw [G.degree_some_eq_sinkNeighbors_add_card_univ x, G.card_univ_adj_split U x, add_assoc]
    have hbx := hinv.1 x hxU
    have hx_deg_le : G.degree (some x) ≤ b x := by omega
    set b' := G.detToppleAt b x
    set U' := U.erase x
    have hcard' : U'.card = k := by rw [Finset.card_erase_of_mem hxU]; omega
    refine .head ⟨x, hx_deg_le, rfl⟩ (ih U' b' hcard' ⟨?_, ?_⟩)
    · intro u huU'
      have huU : u ∈ U := Finset.mem_of_mem_erase huU'
      have hux : u ≠ x := Finset.ne_of_mem_erase huU'
      have hbu := hinv.1 u huU
      have hsymm : G.Adj (some x) (some u) ↔ G.Adj (some u) (some x) := G.adj_comm _ _
      rw [show b' u = b u + if G.Adj (some x) (some u) then 1 else 0 from G.detToppleAt_of_ne b hux]
      by_cases hadj : G.Adj (some u) (some x)
      · have hfilt :
            (Finset.univ.filter fun w : V ↦ w ∉ U' ∧ G.Adj (some u) (some w)) =
              insert x (Finset.univ.filter fun w : V ↦ w ∉ U ∧ G.Adj (some u) (some w)) := by
          ext w
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and,
            Finset.mem_insert]
          exact ⟨fun hw ↦ if hwx : w = x then Or.inl hwx else Or.inr ⟨hw.1 hwx, hw.2⟩,
            by rintro (rfl | hw); exacts [⟨fun h ↦ False.elim (h rfl), hadj⟩, ⟨fun _ ↦ hw.1, hw.2⟩]⟩
        simp only [hadj, hsymm, ↓reduceIte]
        rw [hfilt, Finset.card_insert_of_notMem (by simp [hxU])]
        omega
      · have hfilt :
            (Finset.univ.filter fun w : V ↦ w ∉ U' ∧ G.Adj (some u) (some w)) =
              (Finset.univ.filter fun w : V ↦ w ∉ U ∧ G.Adj (some u) (some w)) := by
          ext w
          simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and]
          exact ⟨fun hw ↦ ⟨fun hwU ↦ hw.1 (fun h ↦ hadj (h ▸ hw.2)) hwU, hw.2⟩,
            fun hw ↦ ⟨fun _ ↦ hw.1, hw.2⟩⟩
        simp only [hadj, hsymm, ↓reduceIte, hfilt, add_zero]
        exact hbu
    · intro u huU'
      by_cases hux : u = x
      · subst hux
        have hfilt_eq :
            (U'.filter fun w ↦ G.Adj (some u) (some w)) =
              (U.filter fun w ↦ G.Adj (some u) (some w)) := by
          ext w
          simp only [U', Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h ↦ ⟨h.1.2, h.2⟩,
            fun h ↦ ⟨⟨fun hwu ↦ G.ne_of_adj h.2 (congrArg some hwu.symm), h.1⟩, h.2⟩⟩
        rw [show b' u = b u - G.degree (some u) from G.detToppleAt_self b u, hfilt_eq]
        omega
      · have huU : u ∉ U := fun h ↦ huU' (Finset.mem_erase.mpr ⟨hux, h⟩)
        have hbu := hinv.2 u huU
        have hU_eq : U = insert x U' := (Finset.insert_erase hxU).symm
        rw [hU_eq, Finset.filter_insert] at hbu
        have hsymm : G.Adj (some x) (some u) ↔ G.Adj (some u) (some x) := G.adj_comm _ _
        rw [show b' u = b u + if G.Adj (some x) (some u) then 1 else 0 from
              G.detToppleAt_of_ne b hux]
        by_cases hadj : G.Adj (some u) (some x)
        · simp only [hadj, hsymm, ↓reduceIte] at hbu ⊢
          rw [Finset.card_insert_of_notMem (by simp [U'])] at hbu
          omega
        · simp only [hadj, hsymm, ↓reduceIte, add_zero] at hbu ⊢
          exact hbu

/-- If `c : G.StableSandpile` is Dhar-allowed, adding `G.sinkNeighbors` and stabilising recovers
`c`. -/
theorem detStab_add_sinkNeighbors (hG : G.Connected) {c : G.StableSandpile}
    (hc : G.IsDharAllowed c.val) :
    G.detStab hG (c.val + G.sinkNeighbors) = c :=
  ((G.reflTransGen_detToppleStep_iff_eq_detStab hG (c.val + G.sinkNeighbors) c).mp
    (G.reflTransGen_detToppleStep_add_sinkNeighbors hc)).symm

/-- If `c : G.StableSandpile` is Dhar-allowed, adding any multiple `K • G.sinkNeighbors` and
stabilising recovers `c`. -/
theorem detStab_add_nsmul_sinkNeighbors (hG : G.Connected) {c : G.StableSandpile}
    (hc : G.IsDharAllowed c.val) (K : ℕ) :
    G.detStab hG (c.val + K • G.sinkNeighbors) = c := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [succ_nsmul, ← add_assoc, G.detStab_add_left hG (c.val + K • G.sinkNeighbors), ih,
        G.detStab_add_sinkNeighbors hG hc]

private theorem exists_topple_finset_once (S : Finset V) (y₀ : V → ℕ)
    (hy₀ : ∀ w ∈ S, G.degree (some w) + 1 ≤ y₀ w) :
    ∃ y : V → ℕ,
      Relation.ReflTransGen G.DetToppleStep y₀ y ∧
      (∀ w ∈ S, 1 ≤ y w) ∧
      (∀ u, u ∉ S →
        y u = y₀ u + (S.filter fun w ↦ G.Adj (some w) (some u)).card) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨y₀, .refl, fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ _ ↦ by simp⟩
  | @insert x T hxT ih =>
    obtain ⟨y₁, hy₁_step, hy₁_mem, hy₁_out⟩ :=
      ih fun w hw ↦ hy₀ w (Finset.mem_insert_of_mem hw)
    have hy₁_x : G.degree (some x) + 1 ≤ y₁ x := by
      have hx0 := hy₀ x (Finset.mem_insert_self x T)
      have hxout := hy₁_out x hxT
      omega
    set y₂ := G.detToppleAt y₁ x
    refine ⟨y₂, hy₁_step.tail ⟨x, by omega, rfl⟩, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwT
      · simp only [y₂, detToppleAt_self]
        omega
      · have hwx : w ≠ x := fun h ↦ hxT (h ▸ hwT)
        have hw1 := hy₁_mem w hwT
        rw [show y₂ w = y₁ w + if G.Adj (some x) (some w) then 1 else 0 from
          G.detToppleAt_of_ne y₁ hwx]
        omega
    · intro u hu
      have hu_x : u ≠ x := fun h ↦ hu (h ▸ Finset.mem_insert_self x T)
      have hu_T : u ∉ T := fun h ↦ hu (Finset.mem_insert_of_mem h)
      rw [show y₂ u = y₁ u + if G.Adj (some x) (some u) then 1 else 0 from
            G.detToppleAt_of_ne y₁ hu_x,
          hy₁_out u hu_T, Finset.filter_insert]
      by_cases hadj : G.Adj (some x) (some u)
      · simp only [hadj, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hxT])]
        omega
      · simp [hadj]

private theorem exists_nsmul_sinkNeighbors_ge_one_of_dist_le (hG : G.Connected) (d : ℕ) :
    ∃ (K : ℕ) (z : V → ℕ),
      Relation.ReflTransGen G.DetToppleStep (K • G.sinkNeighbors) z ∧
      ∀ u : V, G.dist (some u) none ≤ d → 1 ≤ z u := by
  induction d with
  | zero =>
    refine ⟨0, 0, by simp [Relation.ReflTransGen.refl], fun u hu ↦ ?_⟩
    have hpos := hG.pos_dist_of_ne (Option.some_ne_none u)
    omega
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨1, G.sinkNeighbors, by simp [Relation.ReflTransGen.refl], fun u hu ↦ ?_⟩
      have hpos := hG.pos_dist_of_ne (Option.some_ne_none u)
      have h1 : G.dist (some u) none = 1 := by omega
      simp [sinkNeighbors_apply, (G.dist_eq_one_iff_adj.mp h1).symm]
    | succ d' =>
      set d₁ := d' + 1
      obtain ⟨K₀, z₀, hz₀_step, hz₀_le⟩ := ih
      set M := Fintype.card V + 1
      have hM_step :
          Relation.ReflTransGen G.DetToppleStep ((M * K₀) • G.sinkNeighbors) (M • z₀) := by
        rw [mul_smul]
        exact G.reflTransGen_detToppleStep_nsmul M hz₀_step
      set S := Finset.univ.filter fun w : V ↦ G.dist (some w) none ≤ d₁
      have hdeg_le_M : ∀ w ∈ S, G.degree (some w) + 1 ≤ (M • z₀) w := by
        intro w hw
        have hw1 : 1 ≤ z₀ w := hz₀_le w (Finset.mem_filter.mp hw).2
        have hdeg_lt := G.degree_lt_card_verts (some w)
        rw [Fintype.card_option] at hdeg_lt
        simp only [Pi.smul_apply, smul_eq_mul]
        have hmul : M * 1 ≤ M * z₀ w := Nat.mul_le_mul_left M hw1
        omega
      obtain ⟨z, hz_step, hz_in, hz_out⟩ := G.exists_topple_finset_once S (M • z₀) hdeg_le_M
      refine ⟨M * K₀, z, hM_step.trans hz_step, fun u hu ↦ ?_⟩
      by_cases huS : u ∈ S
      · exact hz_in u huS
      · have hud : G.dist (some u) none = d₁ + 1 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at huS
          omega
        obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist (some u) none
        have hnil : ¬ p.Nil := fun hn ↦ by have := Walk.Nil.length_eq_zero hn; omega
        have hadj_snd : G.Adj (some u) p.snd := p.adj_snd hnil
        have hsnd_dist : G.dist p.snd none ≤ d₁ := by
          have htail : p.tail.length + 1 = p.length := p.length_tail_add_one hnil
          have hle := G.dist_le p.tail
          omega
        cases hx : p.snd with
        | none =>
          rw [hx] at hadj_snd
          have h1 : G.dist (some u) none = 1 := G.dist_eq_one_iff_adj.mpr hadj_snd
          omega
        | some w =>
          rw [hx] at hadj_snd hsnd_dist
          have hw_filt : w ∈ S.filter (fun w' ↦ G.Adj (some w') (some u)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsnd_dist⟩,
              hadj_snd.symm⟩
          have hcard_pos : 0 < (S.filter fun w' ↦ G.Adj (some w') (some u)).card :=
            Finset.card_pos.mpr ⟨w, hw_filt⟩
          have hz_u := hz_out u huS
          omega

/-- **Sink-flooding lemma**: on a connected sinked graph `G`, for every bound `B : ℕ` there exist a
sink-firing multiple `K : ℕ` and a configuration `z : V → ℕ` reachable via deterministic topplings
from `K • G.sinkNeighbors` such that `B ≤ z u` for every non-sink vertex `u : V`. -/
theorem exists_reflTransGen_detToppleStep_nsmul_sinkNeighbors_ge (hG : G.Connected) (B : ℕ) :
    ∃ (K : ℕ) (z : V → ℕ),
      Relation.ReflTransGen G.DetToppleStep (K • G.sinkNeighbors) z ∧
      ∀ u : V, B ≤ z u := by
  obtain ⟨K₁, z₁, hz₁_step, hz₁_le⟩ :=
    G.exists_nsmul_sinkNeighbors_ge_one_of_dist_le hG (Fintype.card V)
  refine ⟨B * K₁, B • z₁, ?_, fun u ↦ ?_⟩
  · rw [mul_smul]
    exact G.reflTransGen_detToppleStep_nsmul B hz₁_step
  · have h1 : 1 ≤ z₁ u := hz₁_le u (G.dist_none_le_card hG (some u))
    simp only [Pi.smul_apply, smul_eq_mul]
    simpa using Nat.mul_le_mul_left B h1

/-- **Dhar's Allowed / Burning Theorem**: on a finite connected sinked graph `G` with `Nonempty V`,
a stable configuration `c : G.StableSandpile` is deterministically recurrent under the ASM Markov
chain if and only if `c.1` is Dhar-allowed. -/
theorem isDetRecurrent_iff_isDharAllowed [Nonempty V] (hG : G.Connected)
    (c : G.StableSandpile) :
    G.IsDetRecurrent hG c ↔ G.IsDharAllowed c.val := by
  constructor
  · intro hc
    obtain ⟨e, he⟩ := (G.reaches_asmKernel_iff_exists_add hG (G.maxStableSandpile hG) c).mp
      ((G.isDetRecurrent_iff_reaches_from_maxStableSandpile hG c).mp hc)
    have hstep : Relation.ReflTransGen G.DetToppleStep ((G.maxStableSandpile hG).val + e) c.val :=
      (G.reflTransGen_detToppleStep_iff_eq_detStab hG _ c).mpr he.symm
    exact G.isDharAllowed_of_reflTransGen_detToppleStep
      (G.isDharAllowed_add_right (G.isDharAllowed_maxStableSandpile hG) e) hstep
  · intro hc
    rw [G.isDetRecurrent_iff_reaches_from_maxStableSandpile hG c,
        G.reaches_asmKernel_iff_exists_add hG]
    set B := Finset.univ.sup fun u : V ↦ G.degree (some u)
    obtain ⟨K, z, hz_step, hz_ge⟩ :=
      G.exists_reflTransGen_detToppleStep_nsmul_sinkNeighbors_ge hG B
    have hmax_le_z : ∀ u : V, (G.maxStableSandpile hG).val u ≤ z u := by
      intro u
      have hdeg_le_B : G.degree (some u) ≤ B :=
        Finset.le_sup (f := fun w : V ↦ G.degree (some w)) (Finset.mem_univ u)
      have hB_le : B ≤ z u := hz_ge u
      have hmax_u : (G.maxStableSandpile hG).val u = G.degree (some u) - 1 := rfl
      omega
    set e : V → ℕ := (c.val + z) - (G.maxStableSandpile hG).val
    have hadd_eq : (G.maxStableSandpile hG).val + e = c.val + z := by
      funext u
      have hle := hmax_le_z u
      simp only [e, Pi.add_apply, Pi.sub_apply]
      omega
    refine ⟨e, ?_⟩
    rw [hadd_eq]
    have hcz : G.detStab hG (c.val + K • G.sinkNeighbors) = G.detStab hG (c.val + z) :=
      G.detStab_eq_of_reflTransGen hG (G.reflTransGen_detToppleStep_add_left c.val hz_step)
    rw [← hcz, G.detStab_add_nsmul_sinkNeighbors hG hc K]

end DharTheorem

/-! ### Concrete non-vacuity and separation witnesses on `Option (Fin 2)` -/

section Witnesses

private theorem degree_top_option_fin_two (x : Option (Fin 2)) :
    (⊤ : SimpleGraph (Option (Fin 2))).degree x = 2 := by
  simp

/-- Non-vacuity witness on the complete sinked graph `K₃ = (⊤ : SimpleGraph (Option (Fin 2)))`:
there exists a deterministically recurrent stable configuration `(1, 0)` strictly distinct from
`maxStableSandpile = (1, 1)`. -/
theorem exists_isDetRecurrent_ne_maxStableSandpile_fin_two :
    ∃ c : (⊤ : SimpleGraph (Option (Fin 2))).StableSandpile,
      c ≠ (⊤ : SimpleGraph (Option (Fin 2))).maxStableSandpile SimpleGraph.connected_top ∧
      (⊤ : SimpleGraph (Option (Fin 2))).IsDetRecurrent SimpleGraph.connected_top c := by
  let f : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  have hc_stab : (⊤ : SimpleGraph (Option (Fin 2))).IsSandpileStable f := by
    intro v
    rw [degree_top_option_fin_two]
    by_cases hv : v = 0 <;> simp [f, hv]
  have hc_dhar : (⊤ : SimpleGraph (Option (Fin 2))).IsDharAllowed f := by
    intro U hU
    by_cases h0 : (0 : Fin 2) ∈ U
    · refine ⟨0, h0, ?_⟩
      have hsub :
          (U.filter fun w : Fin 2 ↦
            (⊤ : SimpleGraph (Option (Fin 2))).Adj (some 0) (some w)) ⊆ {1} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hw_ne : w ≠ 0 := fun h ↦ by
          subst h
          exact (⊤ : SimpleGraph (Option (Fin 2))).loopless.irrefl _ hw.2
        rw [Finset.mem_singleton]
        omega
      have hle := Finset.card_le_card hsub
      simpa [f] using hle
    · obtain ⟨u, huU⟩ := hU
      refine ⟨u, huU, ?_⟩
      have hu1 : u = 1 := by
        have hu_ne : u ≠ 0 := fun h ↦ h0 (h ▸ huU)
        omega
      subst hu1
      have hemp :
          (U.filter fun w : Fin 2 ↦
            (⊤ : SimpleGraph (Option (Fin 2))).Adj (some 1) (some w)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hwU hadj
        have hw_ne0 : w ≠ 0 := fun h ↦ h0 (h ▸ hwU)
        have hw1 : w = 1 := by omega
        subst hw1
        exact (⊤ : SimpleGraph (Option (Fin 2))).loopless.irrefl _ hadj
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  let c : (⊤ : SimpleGraph (Option (Fin 2))).StableSandpile :=
    StableSandpile.mk _ f hc_stab
  refine ⟨c, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (fun s : (⊤ : SimpleGraph (Option (Fin 2))).StableSandpile ↦ s 1) heq
    change f 1 = (⊤ : SimpleGraph (Option (Fin 2))).degree (some (1 : Fin 2)) - 1 at h1
    rw [degree_top_option_fin_two] at h1
    simp [f] at h1
  · rw [(⊤ : SimpleGraph (Option (Fin 2))).isDetRecurrent_iff_isDharAllowed
        SimpleGraph.connected_top]
    exact hc_dhar

/-- Separation witness on `K₃ = (⊤ : SimpleGraph (Option (Fin 2)))`: the all-zero configuration
`(0, 0)` is sandpile-stable, fails `IsDharAllowed`, and is therefore transient (not
deterministically recurrent) under the ASM Markov chain. -/
theorem exists_not_isDetRecurrent_zero_fin_two :
    ∃ c : (⊤ : SimpleGraph (Option (Fin 2))).StableSandpile,
      c.val = 0 ∧
      ¬ (⊤ : SimpleGraph (Option (Fin 2))).IsDharAllowed c.val ∧
      ¬ (⊤ : SimpleGraph (Option (Fin 2))).IsDetRecurrent SimpleGraph.connected_top c := by
  have hc_stab : (⊤ : SimpleGraph (Option (Fin 2))).IsSandpileStable 0 := by
    intro v
    rw [degree_top_option_fin_two]
    exact Nat.zero_lt_two
  have hnot_dhar : ¬ (⊤ : SimpleGraph (Option (Fin 2))).IsDharAllowed 0 := by
    intro hdhar
    obtain ⟨u, -, hu⟩ := hdhar Finset.univ Finset.univ_nonempty
    let w : Fin 2 := if u = 0 then 1 else 0
    have hwu : w ≠ u := by
      by_cases h : u = 0
      · subst h; decide
      · have hu1 : u = 1 := by omega
        subst hu1; decide
    have hmem :
        w ∈ (Finset.univ : Finset (Fin 2)).filter
          (fun w' ↦ (⊤ : SimpleGraph (Option (Fin 2))).Adj (some u) (some w')) := by
      simp [hwu.symm]
    have hpos :
        0 < ((Finset.univ : Finset (Fin 2)).filter
          (fun w' ↦ (⊤ : SimpleGraph (Option (Fin 2))).Adj (some u) (some w'))).card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    simp only [Pi.zero_apply] at hu
    omega
  let c : (⊤ : SimpleGraph (Option (Fin 2))).StableSandpile :=
    StableSandpile.mk _ 0 hc_stab
  refine ⟨c, rfl, hnot_dhar, ?_⟩
  rw [(⊤ : SimpleGraph (Option (Fin 2))).isDetRecurrent_iff_isDharAllowed SimpleGraph.connected_top]
  exact hnot_dhar

end Witnesses

end SimpleGraph
