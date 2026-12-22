module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hypergraph Container Theorem for Uniform Multi-Hypergraphs

This module proves the sparse-subset **hypergraph container theorem** (Balogh–Morris–Samotij,
*J. Amer. Math. Soc.* **28** (2015), no. 3, 669–709; Saxton–Thomason, *Invent. Math.* **201**
(2015), no. 3, 925–992) for finite $r$-uniform multi-hypergraphs under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Multi-hypergraph degree and co-degree identities**: `coDegree`, `vertexDegree`,
   `inducedSubhypergraph`, handshaking (`sum_vertexDegree_eq_mul_card`), and $\ell$-subset
   co-degree double counting (`sum_coDegree_powersetCard_eq`).
2. **Greedy maximum-degree scythe step and replay invariance**: a deterministic one-step reduction
   that either drops hyperedge density to $\le 3/4$ (shrinking the carrier by a constant factor
   without losing any vertex of $I$) or constructs a co-degree-bounded $(r - 1)$-uniform link
   multi-hypergraph with exact query-replay invariance.
3. **Sparse-subset hypergraph container theorem**
   (`PaperLib.Hypergraph.exists_containerMap_of_codegree_bound`): given $r \ge 1$, $K \ge 1$, and
   $\eta \in (0, 1)$, there exist constants $C_T, C_{\mathrm{loss}}, B > 0$ such that every
   nonempty $r$-uniform multi-hypergraph $\mathcal{H}$ on a finite linearly ordered vertex type $V$
   satisfying the co-degree bound
   `coDegree H σ ≤ K * p ^ (ℓ - 1) * H.card / |V|` for all $1 \le \ell \le r$ admits a container
   map `C : Finset V → Finset V` with `|(inducedSubhypergraph H (C T))| ≤ η * |H|` for all `T`,
   and such that every sparse subset `I` with `|(inducedSubhypergraph H I)| ≤ δ * p ^ r * |H|`
   has a fingerprint `T ⊆ I` of size `|T| ≤ C_T * p * |V|` with
   `|I \ C T| ≤ C_loss * δ * p * |V|`.

## Main definitions

- `PaperLib.Hypergraph.coDegree`, `PaperLib.Hypergraph.vertexDegree`,
  `PaperLib.Hypergraph.inducedSubhypergraph`.

## Main results

- `PaperLib.Hypergraph.sum_vertexDegree_eq_mul_card`,
  `PaperLib.Hypergraph.sum_coDegree_powersetCard_eq`,
  `PaperLib.Hypergraph.exists_containerMap_of_codegree_bound`.

## References

- J. Balogh, R. Morris, and W. Samotij, *Independent sets in hypergraphs*, J. Amer. Math. Soc.
  **28** (2015), no. 3, 669–709, `doi:10.1090/S0894-0347-2014-00816-X`, MR3327533.
- D. Saxton and A. Thomason, *Hypergraph containers*, Invent. Math. **201** (2015), no. 3,
  925–992, `doi:10.1007/s00222-015-0572-1`, MR3385638.
* Noga Alon, Michael Krivelevich, Wojciech Samotij, *Largest subgraph from a hereditary property
  in a random graph*, arXiv:2210.12754 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Hypergraph

open Finset

/-! ### 1. Multi-Hypergraph Degrees, Co-Degrees, and Induced Sub-Hypergraphs -/

section MultiHypergraphBasics

variable {V : Type*} [DecidableEq V]

/-- The co-degree `d_H(σ)` of a vertex subset `σ : Finset V` in a multi-hypergraph
`H : Multiset (Finset V)`, counting hyperedges containing `σ` with multiplicity. -/
def coDegree (H : Multiset (Finset V)) (σ : Finset V) : ℕ :=
  (H.filter (σ ⊆ ·)).card

/-- Definitional unfolding of `PaperLib.Hypergraph.coDegree`. -/
theorem coDegree_def (H : Multiset (Finset V)) (σ : Finset V) :
    coDegree H σ = (H.filter (σ ⊆ ·)).card := by rfl

/-- The vertex degree `d_H(v)` of `v : V` in a multi-hypergraph `H : Multiset (Finset V)`,
counting hyperedges containing `v` with multiplicity. -/
def vertexDegree (H : Multiset (Finset V)) (v : V) : ℕ :=
  (H.filter (v ∈ ·)).card

/-- Definitional unfolding of `PaperLib.Hypergraph.vertexDegree`. -/
theorem vertexDegree_def (H : Multiset (Finset V)) (v : V) :
    vertexDegree H v = (H.filter (v ∈ ·)).card := by rfl

/-- The sub-multi-hypergraph of `H` induced on a vertex subset `U : Finset V`, consisting of all
hyperedges `e ∈ H` with `e ⊆ U` (with multiplicity). -/
def inducedSubhypergraph (H : Multiset (Finset V)) (U : Finset V) : Multiset (Finset V) :=
  H.filter (· ⊆ U)

/-- Definitional unfolding of `PaperLib.Hypergraph.inducedSubhypergraph`. -/
theorem inducedSubhypergraph_def (H : Multiset (Finset V)) (U : Finset V) :
    inducedSubhypergraph H U = H.filter (· ⊆ U) := by rfl

@[simp]
theorem coDegree_zero (σ : Finset V) : coDegree (0 : Multiset (Finset V)) σ = 0 := by
  simp [coDegree_def]

@[simp]
theorem vertexDegree_zero (v : V) : vertexDegree (0 : Multiset (Finset V)) v = 0 := by
  simp [vertexDegree_def]

@[simp]
theorem coDegree_singleton (H : Multiset (Finset V)) (v : V) :
    coDegree H {v} = vertexDegree H v := by
  simp [coDegree_def, vertexDegree_def]

theorem coDegree_add (H₁ H₂ : Multiset (Finset V)) (σ : Finset V) :
    coDegree (H₁ + H₂) σ = coDegree H₁ σ + coDegree H₂ σ := by
  simp [coDegree_def]

theorem vertexDegree_add (H₁ H₂ : Multiset (Finset V)) (v : V) :
    vertexDegree (H₁ + H₂) v = vertexDegree H₁ v + vertexDegree H₂ v := by
  simp [vertexDegree_def]

theorem coDegree_mono {H₁ H₂ : Multiset (Finset V)} (h : H₁ ≤ H₂) (σ : Finset V) :
    coDegree H₁ σ ≤ coDegree H₂ σ :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

theorem vertexDegree_mono {H₁ H₂ : Multiset (Finset V)} (h : H₁ ≤ H₂) (v : V) :
    vertexDegree H₁ v ≤ vertexDegree H₂ v :=
  Multiset.card_le_card (Multiset.filter_le_filter _ h)

theorem inducedSubhypergraph_le (H : Multiset (Finset V)) (U : Finset V) :
    inducedSubhypergraph H U ≤ H :=
  Multiset.filter_le _ _

theorem inducedSubhypergraph_add (H₁ H₂ : Multiset (Finset V)) (U : Finset V) :
    inducedSubhypergraph (H₁ + H₂) U =
      inducedSubhypergraph H₁ U + inducedSubhypergraph H₂ U := by
  simp [inducedSubhypergraph_def]

theorem inducedSubhypergraph_mono {H₁ H₂ : Multiset (Finset V)} (h : H₁ ≤ H₂) (U : Finset V) :
    inducedSubhypergraph H₁ U ≤ inducedSubhypergraph H₂ U :=
  Multiset.filter_le_filter _ h

theorem inducedSubhypergraph_subset_mono (H : Multiset (Finset V)) {U₁ U₂ : Finset V}
    (h : U₁ ⊆ U₂) :
    inducedSubhypergraph H U₁ ≤ inducedSubhypergraph H U₂ := by
  rw [inducedSubhypergraph_def, inducedSubhypergraph_def, Multiset.le_iff_count]
  intro e; simp only [Multiset.count_filter]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (h1.trans h)).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-- **Handshaking identity for $k$-uniform multi-hypergraphs**: if every hyperedge `e ∈ H` is a
`k`-element subset of `U`, then `∑ v ∈ U, vertexDegree H v = k * H.card`. -/
theorem sum_vertexDegree_eq_mul_card {H : Multiset (Finset V)} {U : Finset V} {k : ℕ}
    (hH : ∀ e ∈ H, e ⊆ U ∧ e.card = k) :
    ∑ v ∈ U, vertexDegree H v = k * H.card := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons e H ih =>
    have he := hH e (Multiset.mem_cons_self e H)
    have hstep : ∀ v : V,
        vertexDegree (e ::ₘ H) v = (if v ∈ e then 1 else 0) + vertexDegree H v := fun v ↦ by
      rw [vertexDegree_def, vertexDegree_def, Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih fun f hf ↦ hH f (Multiset.mem_cons_of_mem hf)]
    have hsum_e : (∑ v ∈ U, if v ∈ e then 1 else 0) = k := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr he.1, he.2]
    rw [hsum_e, Multiset.card_cons]; ring

/-- **$\ell$-subset co-degree double-counting identity**: if every hyperedge `e ∈ H` is a
`k`-element subset of `U`, then `∑ σ ∈ U.powersetCard ℓ, coDegree H σ = k.choose ℓ * H.card`. -/
theorem sum_coDegree_powersetCard_eq {H : Multiset (Finset V)} {U : Finset V} {k : ℕ} (ℓ : ℕ)
    (hH : ∀ e ∈ H, e ⊆ U ∧ e.card = k) :
    ∑ σ ∈ U.powersetCard ℓ, coDegree H σ = k.choose ℓ * H.card := by
  induction H using Multiset.induction_on with
  | empty => simp
  | cons e H ih =>
    have he := hH e (Multiset.mem_cons_self e H)
    have hstep : ∀ σ : Finset V,
        coDegree (e ::ₘ H) σ = (if σ ⊆ e then 1 else 0) + coDegree H σ := fun σ ↦ by
      rw [coDegree_def, coDegree_def, Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih fun f hf ↦ hH f (Multiset.mem_cons_of_mem hf)]
    have hfilt : (U.powersetCard ℓ).filter (· ⊆ e) = e.powersetCard ℓ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨⟨hs.trans he.1, hc⟩, hs⟩⟩
    have hsum_e : (∑ σ ∈ U.powersetCard ℓ, if σ ⊆ e then 1 else 0) = k.choose ℓ := by
      rw [← Finset.card_filter, hfilt, Finset.card_powersetCard, he.2]
    rw [hsum_e, Multiset.card_cons]; ring

private lemma sum_vertexDegree_le_mul {H : Multiset (Finset V)} {A : Finset V} {c : ℝ}
    (hc : ∀ v ∈ A, (vertexDegree H v : ℝ) ≤ c) :
    (∑ v ∈ A, (vertexDegree H v : ℝ)) ≤ (A.card : ℝ) * c :=
  (Finset.sum_le_sum hc).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private lemma card_le_sum_vertexDegree_of_cover {M H : Multiset (Finset V)} {A : Finset V}
    (hMH : M ≤ H) (hcov : ∀ e ∈ M, ∃ v ∈ A, v ∈ e) :
    M.card ≤ ∑ v ∈ A, vertexDegree H v := by
  have hle : M ≤ ∑ v ∈ A, H.filter (v ∈ ·) := by
    rw [Multiset.le_iff_count]; intro e; rw [Multiset.count_sum']
    by_cases heM : e ∈ M
    · obtain ⟨v, hvA, hve⟩ := hcov e heM
      calc M.count e ≤ H.count e := Multiset.le_iff_count.mp hMH e
        _ = (H.filter (v ∈ ·)).count e := by simp [hve]
        _ ≤ ∑ w ∈ A, (H.filter (w ∈ ·)).count e :=
            Finset.single_le_sum (f := fun w ↦ (H.filter (w ∈ ·)).count e)
              (fun _ _ ↦ Nat.zero_le _) hvA
    · simp [Multiset.count_eq_zero.mpr heM]
  simpa [Multiset.card_sum, vertexDegree_def] using Multiset.card_le_card hle

end MultiHypergraphBasics

/-! ### 2. Deterministic Maximum-Degree Vertex and Scythe Reduction -/

section ScytheStep

variable {V : Type*} [LinearOrder V]

/-- Deterministic tie-broken maximum-degree vertex in `U` for a multi-hypergraph `G`. -/
private def maxDegVertex (U : Finset V) (G : Multiset (Finset V)) : Option V :=
  if hU : U.Nonempty then
    let M : ℕ := U.sup (vertexDegree G)
    let best : Finset V := U.filter (fun v ↦ vertexDegree G v = M)
    have hbest : best.Nonempty := by
      obtain ⟨v, hv, hvm⟩ := Finset.exists_mem_eq_sup U hU (vertexDegree G)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvm.symm⟩⟩
    some (best.min' hbest)
  else
    none

private lemma maxDegVertex_eq_some {U : Finset V} {G : Multiset (Finset V)} (hU : U.Nonempty) :
    ∃ w : V, maxDegVertex U G = some w ∧ w ∈ U ∧
      ∀ u ∈ U, vertexDegree G u ≤ vertexDegree G w := by
  let M : ℕ := U.sup (vertexDegree G)
  let best : Finset V := U.filter (fun x ↦ vertexDegree G x = M)
  have hbest : best.Nonempty := by
    obtain ⟨x, hx, hxm⟩ := Finset.exists_mem_eq_sup U hU (vertexDegree G)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxm.symm⟩⟩
  refine ⟨best.min' hbest, by simp [maxDegVertex, hU, best, M],
    (Finset.mem_filter.mp (Finset.min'_mem best hbest)).1, fun u hu ↦ ?_⟩
  rw [(Finset.mem_filter.mp (Finset.min'_mem best hbest)).2]
  exact Finset.le_sup (f := vertexDegree G) hu

private lemma mul_card_le_card_mul_vertexDegree_of_max {U : Finset V} {G : Multiset (Finset V)}
    {k : ℕ} {v : V} (hG : ∀ e ∈ G, e ⊆ U ∧ e.card = k)
    (hmax : ∀ u ∈ U, vertexDegree G u ≤ vertexDegree G v) :
    k * G.card ≤ U.card * vertexDegree G v := by
  calc k * G.card = ∑ u ∈ U, vertexDegree G u := (sum_vertexDegree_eq_mul_card hG).symm
    _ ≤ ∑ _u ∈ U, vertexDegree G v := Finset.sum_le_sum fun u hu ↦ hmax u hu
    _ = U.card * vertexDegree G v := by rw [Finset.sum_const, smul_eq_mul]

/-- State maintained by the one-step greedy maximum-degree scythe loop. -/
private structure ScytheState (V : Type*) where
  G : Multiset (Finset V)
  A : Multiset (Finset V)
  T : Finset V
  S : Finset V

/-- One iteration of the greedy maximum-degree scythe procedure. -/
private noncomputable def scytheStep (U : Finset V) (k H_card b : ℕ) (D : ℕ → ℝ) (I : Finset V)
    (st : ScytheState V) : ScytheState V := by
  classical
  exact
    if ((st.G.card : ℝ) ≤ (H_card : ℝ) / 2) ∨ b ≤ st.T.card then
      st
    else
      match maxDegVertex U st.G with
      | none => st
      | some v =>
        if v ∈ I then
          let A' : Multiset (Finset V) := st.A + (st.G.filter (v ∈ ·)).map (fun e ↦ e.erase v)
          let G' : Multiset (Finset V) :=
            st.G.filter (fun e ↦ v ∉ e ∧
              ∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 → ((coDegree A' σ : ℝ) < D σ.card))
          ⟨G', A', insert v st.T, st.S⟩
        else
          ⟨st.G.filter (v ∉ ·), st.A, st.T, insert v st.S⟩

/-- Iterating `scytheStep` for `m` steps starting from `(H, 0, ∅, ∅)`. -/
private noncomputable def scytheLoop (U : Finset V) (k H_card b : ℕ) (D : ℕ → ℝ) (I : Finset V)
    (H : Multiset (Finset V)) : ℕ → ScytheState V
  | 0 => ⟨H, 0, ∅, ∅⟩
  | m + 1 => scytheStep U k H_card b D I (scytheLoop U k H_card b D I H m)

private lemma scytheStep_T_subset (U : Finset V) (k H_card b : ℕ) (D : ℕ → ℝ) (I : Finset V)
    (st : ScytheState V) :
    st.T ⊆ (scytheStep U k H_card b D I st).T := by
  classical
  unfold scytheStep; split_ifs
  · exact Finset.Subset.rfl
  · cases maxDegVertex U st.G with
    | none => exact Finset.Subset.rfl
    | some v =>
      dsimp only
      split_ifs
      · exact Finset.subset_insert v st.T
      · exact Finset.Subset.rfl

/-- **Query-replay invariance for `scytheLoop`**: if `T_end ⊆ Y ⊆ I`, running `scytheLoop` on `Y`
produces the exact same terminal state as running it on `I`. -/
private lemma scytheLoop_replay (U : Finset V) (k H_card b : ℕ) (D : ℕ → ℝ)
    (H : Multiset (Finset V)) {I Y : Finset V} (m : ℕ)
    (hTY : (scytheLoop U k H_card b D I H m).T ⊆ Y) (hYI : Y ⊆ I) :
    scytheLoop U k H_card b D Y H m = scytheLoop U k H_card b D I H m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev := ih ((scytheStep_T_subset U k H_card b D I _).trans hTY)
    change scytheStep U k H_card b D Y (scytheLoop U k H_card b D Y H m) =
      scytheStep U k H_card b D I (scytheLoop U k H_card b D I H m)
    rw [hprev]
    set st := scytheLoop U k H_card b D I H m
    classical
    unfold scytheStep; split_ifs with hstop
    · rfl
    · cases hmax : maxDegVertex U st.G with
      | none => rfl
      | some v =>
        dsimp only
        have hiff : v ∈ Y ↔ v ∈ I := by
          refine ⟨fun hvY ↦ hYI hvY, fun hvI ↦ hTY ?_⟩
          change v ∈ (scytheStep U k H_card b D I st).T
          unfold scytheStep; simp [hstop, hmax, hvI]
        simp only [hiff]

/-- Comprehensive invariant bundle maintained by `scytheLoop`. -/
private structure ScytheInv (U : Finset V) (k b : ℕ) (K p : ℝ) (D : ℕ → ℝ)
    (I : Finset V) (H : Multiset (Finset V)) (st : ScytheState V) : Prop where
  T_sub_I : st.T ⊆ I
  S_disj_I : Disjoint st.S I
  T_disj_S : Disjoint st.T st.S
  T_sub_U : st.T ⊆ U
  S_sub_U : st.S ⊆ U
  T_card_le : st.T.card ≤ b
  G_le_H : st.G ≤ H
  G_disj_TS : ∀ e ∈ st.G, ∀ v ∈ st.T ∪ st.S, v ∉ e
  A_unif : ∀ e ∈ st.A, e ⊆ U ∧ e.card = k - 1
  G_unsat : ∀ e ∈ st.G, ∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 →
    ((coDegree st.A σ : ℝ) < D σ.card)
  A_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 → ∀ σ : Finset V, σ.card = ℓ →
    (coDegree st.A σ : ℝ) ≤ D ℓ + K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ)
  A_card_ge : (st.T.card : ℝ) * ((H.card : ℝ) / (U.card : ℝ)) ≤ (st.A.card : ℝ)
  A_card_le : (st.A.card : ℝ) ≤ (st.T.card : ℝ) * (K * (H.card : ℝ) / (U.card : ℝ))
  ind_I_le : (inducedSubhypergraph st.A I).card + (inducedSubhypergraph st.G I).card ≤
    (inducedSubhypergraph H I).card
  survive : ∀ e : Finset V, Disjoint e st.S → Disjoint e st.T →
    (∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 → ((coDegree st.A σ : ℝ) < D σ.card)) →
    st.G.count e = H.count e

private lemma card_map_erase_filter_subset {M : Multiset (Finset V)} {v : V} {I : Finset V}
    (hvI : v ∈ I) (hM : ∀ e ∈ M, v ∈ e) :
    ((M.map (fun e ↦ e.erase v)).filter (· ⊆ I)).card = (M.filter (· ⊆ I)).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih =>
    have hM' : ∀ f ∈ M, v ∈ f := fun f hf ↦ hM f (Multiset.mem_cons_of_mem hf)
    have hiff : e.erase v ⊆ I ↔ e ⊆ I :=
      ⟨fun h x hx ↦ if hxv : x = v then hxv ▸ hvI else h (Finset.mem_erase.mpr ⟨hxv, hx⟩),
        fun h x hx ↦ h (Finset.erase_subset v e hx)⟩
    by_cases he : e ⊆ I
    · simp [Multiset.map_cons, hiff.mpr he, he, ih hM']
    · simp [Multiset.map_cons, mt hiff.mp he, he, ih hM']

private lemma coDegree_map_erase_le {M : Multiset (Finset V)} {v : V} {σ : Finset V}
    (hM : ∀ e ∈ M, v ∈ e) :
    coDegree (M.map (fun e ↦ e.erase v)) σ ≤
      if v ∈ σ then 0 else coDegree M (insert v σ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons e M ih =>
    have hve : v ∈ e := hM e (Multiset.mem_cons_self e M)
    have hih := ih fun f hf ↦ hM f (Multiset.mem_cons_of_mem hf)
    by_cases hvσ : v ∈ σ
    · have hnot : ¬ σ ⊆ e.erase v := fun hsub ↦ Finset.notMem_erase v e (hsub hvσ)
      simp only [hvσ, ↓reduceIte] at hih ⊢
      simpa [coDegree_def, Multiset.map_cons, Multiset.filter_cons, hnot] using hih
    · simp only [hvσ, ↓reduceIte] at hih ⊢
      have hiff : σ ⊆ e.erase v ↔ insert v σ ⊆ e :=
        ⟨fun hsub ↦ Finset.insert_subset_iff.mpr ⟨hve, hsub.trans (Finset.erase_subset v e)⟩,
          fun hins x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxv ↦ hvσ (hxv ▸ hx), hins (Finset.mem_insert_of_mem hx)⟩⟩
      by_cases hsub : σ ⊆ e.erase v
      · simp only [coDegree_def, Multiset.map_cons, Multiset.filter_cons, hsub, hiff.mp hsub,
          ↓reduceIte]
        simpa [coDegree_def] using Nat.add_le_add_right hih 1
      · simp only [coDegree_def, Multiset.map_cons, Multiset.filter_cons, hsub, mt hiff.mpr hsub,
          ↓reduceIte]
        simpa [coDegree_def] using hih

private lemma scytheInv_zero {U : Finset V} {k b : ℕ} {K p : ℝ} {D : ℕ → ℝ}
    {I : Finset V} {H : Multiset (Finset V)}
    (hD_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 → 0 < D ℓ) (hK : 0 ≤ K) (hp : 0 ≤ p) :
    ScytheInv U k b K p D I H ⟨H, 0, ∅, ∅⟩ where
  T_sub_I := Finset.empty_subset _
  S_disj_I := Finset.disjoint_empty_left _
  T_disj_S := Finset.disjoint_empty_left _
  T_sub_U := Finset.empty_subset _
  S_sub_U := Finset.empty_subset _
  T_card_le := Nat.zero_le _
  G_le_H := le_rfl
  G_disj_TS := by simp
  A_unif := by simp
  G_unsat := fun _ _ σ _ h1 h2 ↦ by simpa using hD_pos σ.card h1 h2
  A_codeg := fun ℓ h1 h2 σ _ ↦ by
    have hD := (hD_pos ℓ h1 h2).le
    have hterm : 0 ≤ K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ) := by positivity
    simp only [coDegree_zero, Nat.cast_zero]; linarith
  A_card_ge := by simp
  A_card_le := by simp
  ind_I_le := by simp [inducedSubhypergraph_def]
  survive := fun _ _ _ _ ↦ rfl

omit [LinearOrder V] in
private lemma nonempty_of_uniform_ne_zero {U : Finset V} {k : ℕ} {H : Multiset (Finset V)}
    (hk : 1 ≤ k) (hH_ne : H ≠ 0) (hH_unif : ∀ e ∈ H, e ⊆ U ∧ e.card = k) : U.Nonempty := by
  obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hH_ne
  exact (Finset.card_pos.mp (by rw [(hH_unif e he).2]; omega)).mono (hH_unif e he).1

private lemma scytheInv_step {U : Finset V} {k b : ℕ} {K p : ℝ} {D : ℕ → ℝ}
    {I : Finset V} {H : Multiset (Finset V)} {st : ScytheState V}
    (hk : 2 ≤ k) (hH_ne : H ≠ 0) (hH_unif : ∀ e ∈ H, e ⊆ U ∧ e.card = k)
    (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hcodeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ σ : Finset V, σ.card = ℓ →
      (coDegree H σ : ℝ) ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ))
    (hinv : ScytheInv U k b K p D I H st) :
    ScytheInv U k b K p D I H (scytheStep U k H.card b D I st) := by
  classical
  have hU_ne : U.Nonempty := nonempty_of_uniform_ne_zero (by omega) hH_ne hH_unif
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hH_ne)
  unfold scytheStep; split_ifs with hstop
  · exact hinv
  · push Not at hstop; obtain ⟨hG_gt, hT_lt⟩ := hstop
    obtain ⟨v, hv_eq, hvU, hv_max⟩ := maxDegVertex_eq_some (G := st.G) hU_ne
    rw [hv_eq]; dsimp only
    have hG_unif : ∀ e ∈ st.G, e ⊆ U ∧ e.card = k := fun e he ↦
      hH_unif e (Multiset.mem_of_le hinv.G_le_H he)
    have hdeg_ge : (H.card : ℝ) / (U.card : ℝ) ≤ (vertexDegree st.G v : ℝ) := by
      have hmulR : (k : ℝ) * (st.G.card : ℝ) ≤ (U.card : ℝ) * (vertexDegree st.G v : ℝ) := by
        exact_mod_cast mul_card_le_card_mul_vertexDegree_of_max hG_unif hv_max
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_iff₀ hU_pos]; nlinarith
    have hdeg_pos : 0 < vertexDegree st.G v := by
      exact_mod_cast (div_pos hH_pos hU_pos).trans_le hdeg_ge
    have hv_not_TS : v ∉ st.T ∪ st.S := fun hvTS ↦ by
      obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hdeg_pos
      rw [Multiset.mem_filter] at he
      exact hinv.G_disj_TS e he.1 v hvTS he.2
    have hv_not_T : v ∉ st.T := fun h ↦ hv_not_TS (Finset.mem_union_left _ h)
    have hv_not_S : v ∉ st.S := fun h ↦ hv_not_TS (Finset.mem_union_right _ h)
    split_ifs with hvI
    · set added : Multiset (Finset V) := (st.G.filter (v ∈ ·)).map (fun e ↦ e.erase v)
      set A' : Multiset (Finset V) := st.A + added
      set G' : Multiset (Finset V) :=
        st.G.filter (fun e ↦ v ∉ e ∧
          ∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 → ((coDegree A' σ : ℝ) < D σ.card))
      have hadded_card : added.card = vertexDegree st.G v := by simp [added, vertexDegree_def]
      have hdeg_le_H : (vertexDegree st.G v : ℝ) ≤ K * (H.card : ℝ) / (U.card : ℝ) := by
        have h1 := hcodeg 1 le_rfl (by omega) {v} (Finset.card_singleton v)
        simp only [coDegree_singleton, Nat.sub_self, pow_zero, mul_one] at h1
        exact (Nat.cast_le (α := ℝ).mpr (vertexDegree_mono hinv.G_le_H v)).trans h1
      refine
        { T_sub_I := Finset.insert_subset hvI hinv.T_sub_I
          S_disj_I := hinv.S_disj_I
          T_disj_S := Finset.disjoint_insert_left.mpr ⟨hv_not_S, hinv.T_disj_S⟩
          T_sub_U := Finset.insert_subset hvU hinv.T_sub_U
          S_sub_U := hinv.S_sub_U
          T_card_le := by rw [Finset.card_insert_of_notMem hv_not_T]; omega
          G_le_H := (Multiset.filter_le _ _).trans hinv.G_le_H
          G_disj_TS := fun e he w hw ↦ by
            rw [Multiset.mem_filter] at he; rw [Finset.mem_union, Finset.mem_insert] at hw
            rcases hw with (rfl | hwT) | hwS
            · exact he.2.1
            · exact hinv.G_disj_TS e he.1 w (Finset.mem_union_left _ hwT)
            · exact hinv.G_disj_TS e he.1 w (Finset.mem_union_right _ hwS)
          A_unif := fun f hf ↦ by
            rcases Multiset.mem_add.mp hf with hfA | hfadd
            · exact hinv.A_unif f hfA
            · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hfadd
              rw [Multiset.mem_filter] at he
              exact ⟨(Finset.erase_subset v e).trans (hG_unif e he.1).1,
                by rw [Finset.card_erase_of_mem he.2, (hG_unif e he.1).2]⟩
          G_unsat := fun e he σ hσ h1 h2 ↦ (Multiset.mem_filter.mp he).2.2 σ hσ h1 h2
          A_codeg := fun ℓ h1 h2 σ hσcard ↦ by
            rw [coDegree_add, Nat.cast_add]
            by_cases hsat : D ℓ ≤ (coDegree st.A σ : ℝ)
            · have hadd0 : coDegree added σ = 0 := by
                rw [coDegree_def, Multiset.card_eq_zero, Multiset.filter_eq_nil]
                intro f hf hσf
                obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hf
                rw [Multiset.mem_filter] at he
                have hlt := hinv.G_unsat e he.1 σ
                  (Finset.mem_powerset.mpr (hσf.trans (Finset.erase_subset v e)))
                  (by omega) (by omega)
                rw [hσcard] at hlt; linarith
              rw [hadd0, Nat.cast_zero, add_zero]; exact hinv.A_codeg ℓ h1 h2 σ hσcard
            · push Not at hsat
              have hle_ins := coDegree_map_erase_le (M := st.G.filter (v ∈ ·)) (v := v) (σ := σ)
                (fun e he ↦ (Multiset.mem_filter.mp he).2)
              have hadd_le : (coDegree added σ : ℝ) ≤ K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ) := by
                by_cases hvσ : v ∈ σ
                · simp only [hvσ, ↓reduceIte] at hle_ins
                  rw [Nat.le_zero.mp hle_ins, Nat.cast_zero]; positivity
                · simp only [hvσ, ↓reduceIte] at hle_ins
                  have hsub_H : coDegree added σ ≤ coDegree H (insert v σ) :=
                    hle_ins.trans (coDegree_mono ((Multiset.filter_le _ _).trans hinv.G_le_H) _)
                  have hbound := hcodeg (ℓ + 1) (by omega) (by omega) (insert v σ)
                    (by rw [Finset.card_insert_of_notMem hvσ, hσcard])
                  simp only [Nat.add_sub_cancel] at hbound
                  exact (Nat.cast_le (α := ℝ).mpr hsub_H).trans hbound
              linarith
          A_card_ge := by
            rw [Finset.card_insert_of_notMem hv_not_T, Multiset.card_add, hadded_card,
              Nat.cast_add, Nat.cast_add, Nat.cast_one]
            linarith [hinv.A_card_ge]
          A_card_le := by
            rw [Finset.card_insert_of_notMem hv_not_T, Multiset.card_add, hadded_card,
              Nat.cast_add, Nat.cast_add, Nat.cast_one]
            linarith [hinv.A_card_le]
          ind_I_le := by
            rw [inducedSubhypergraph_add, Multiset.card_add]
            have hadd_I : (inducedSubhypergraph added I).card =
                (inducedSubhypergraph (st.G.filter (v ∈ ·)) I).card :=
              card_map_erase_filter_subset hvI (fun e he ↦ (Multiset.mem_filter.mp he).2)
            have hG'_le : G' ≤ st.G.filter (v ∉ ·) := by
              rw [Multiset.le_iff_count]; intro e; simp only [G', Multiset.count_filter]
              split_ifs <;> simp_all
            have hG'_I : (inducedSubhypergraph G' I).card ≤
                (inducedSubhypergraph (st.G.filter (v ∉ ·)) I).card :=
              Multiset.card_le_card (inducedSubhypergraph_mono hG'_le I)
            have hsplit : (inducedSubhypergraph (st.G.filter (v ∈ ·)) I).card +
                (inducedSubhypergraph (st.G.filter (v ∉ ·)) I).card =
                (inducedSubhypergraph st.G I).card := by
              simp only [inducedSubhypergraph_def, Multiset.filter_filter]
              have h1 : (st.G.filter fun a ↦ a ⊆ I ∧ v ∈ a) =
                  (st.G.filter (· ⊆ I)).filter (v ∈ ·) := by
                rw [Multiset.filter_filter]; congr 1; ext a; exact and_comm
              have h2 : (st.G.filter fun a ↦ a ⊆ I ∧ v ∉ a) =
                  (st.G.filter (· ⊆ I)).filter (v ∉ ·) := by
                rw [Multiset.filter_filter]; congr 1; ext a; exact and_comm
              rw [h1, h2, ← Multiset.card_add, Multiset.filter_add_not]
            linarith [hinv.ind_I_le]
          survive := fun e hS hT hunsat ↦ by
            have hv_ne : v ∉ e := fun hve ↦
              (Finset.disjoint_left.mp hT hve) (Finset.mem_insert_self v st.T)
            have hunsat_old : ∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 →
                ((coDegree st.A σ : ℝ) < D σ.card) := fun σ hσ h1 h2 ↦
              lt_of_le_of_lt
                (Nat.cast_le (α := ℝ).mpr (coDegree_mono (Multiset.le_add_right st.A added) σ))
                (hunsat σ hσ h1 h2)
            have hG'c : G'.count e = st.G.count e := by
              rw [Multiset.count_filter]
              split_ifs with hc
              · rfl
              · exact (hc ⟨hv_ne, hunsat⟩).elim
            rw [hG'c]
            exact hinv.survive e hS (hT.mono_right (Finset.subset_insert v st.T)) hunsat_old }
    · refine
        { T_sub_I := hinv.T_sub_I
          S_disj_I := Finset.disjoint_insert_left.mpr ⟨hvI, hinv.S_disj_I⟩
          T_disj_S := Finset.disjoint_insert_right.mpr ⟨hv_not_T, hinv.T_disj_S⟩
          T_sub_U := hinv.T_sub_U
          S_sub_U := Finset.insert_subset hvU hinv.S_sub_U
          T_card_le := hinv.T_card_le
          G_le_H := (Multiset.filter_le _ _).trans hinv.G_le_H
          G_disj_TS := fun e he w hw ↦ by
            rw [Multiset.mem_filter] at he; rw [Finset.mem_union, Finset.mem_insert] at hw
            rcases hw with hwT | (rfl | hwS)
            · exact hinv.G_disj_TS e he.1 w (Finset.mem_union_left _ hwT)
            · exact he.2
            · exact hinv.G_disj_TS e he.1 w (Finset.mem_union_right _ hwS)
          A_unif := hinv.A_unif
          G_unsat := fun e he σ hσ h1 h2 ↦ hinv.G_unsat e (Multiset.mem_filter.mp he).1 σ hσ h1 h2
          A_codeg := hinv.A_codeg
          A_card_ge := hinv.A_card_ge
          A_card_le := hinv.A_card_le
          ind_I_le := by
            have hle : (inducedSubhypergraph (st.G.filter (v ∉ ·)) I).card ≤
                (inducedSubhypergraph st.G I).card :=
              Multiset.card_le_card (inducedSubhypergraph_mono (Multiset.filter_le _ _) I)
            linarith [hinv.ind_I_le]
          survive := fun e hS hT hunsat ↦ by
            have hv_ne : v ∉ e := fun hve ↦
              (Finset.disjoint_left.mp hS hve) (Finset.mem_insert_self v st.S)
            simp only [Multiset.count_filter, hv_ne]
            exact hinv.survive e (hS.mono_right (Finset.subset_insert v st.S)) hT hunsat }

private lemma scytheLoop_inv {U : Finset V} {k b : ℕ} {K p : ℝ} {D : ℕ → ℝ}
    {I : Finset V} {H : Multiset (Finset V)}
    (hk : 2 ≤ k) (hH_ne : H ≠ 0) (hH_unif : ∀ e ∈ H, e ⊆ U ∧ e.card = k)
    (hD_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 → 0 < D ℓ) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hcodeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ σ : Finset V, σ.card = ℓ →
      (coDegree H σ : ℝ) ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ)) (m : ℕ) :
    ScytheInv U k b K p D I H (scytheLoop U k H.card b D I H m) := by
  induction m with
  | zero => exact scytheInv_zero hD_pos hK hp
  | succ m ih => exact scytheInv_step hk hH_ne hH_unif hK hp hcodeg ih

/-- After `U.card` iterations of `scytheStep`, the loop has reached a stopping condition. -/
private lemma scytheLoop_stops {U : Finset V} {k b : ℕ} {K p : ℝ} {D : ℕ → ℝ}
    {I : Finset V} {H : Multiset (Finset V)}
    (hk : 2 ≤ k) (hH_ne : H ≠ 0) (hH_unif : ∀ e ∈ H, e ⊆ U ∧ e.card = k)
    (hD_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 → 0 < D ℓ) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hcodeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ σ : Finset V, σ.card = ℓ →
      (coDegree H σ : ℝ) ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ)) :
    let st := scytheLoop U k H.card b D I H U.card
    ((st.G.card : ℝ) ≤ (H.card : ℝ) / 2) ∨ b ≤ st.T.card := by
  classical
  have hU_ne : U.Nonempty := nonempty_of_uniform_ne_zero (by omega) hH_ne hH_unif
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hH_ne)
  have hprog : ∀ m : ℕ,
      let st := scytheLoop U k H.card b D I H m
      ((st.G.card : ℝ) ≤ (H.card : ℝ) / 2) ∨ b ≤ st.T.card ∨ m ≤ (st.T ∪ st.S).card := by
    intro m; induction m with
    | zero => exact Or.inr (Or.inr (Nat.zero_le _))
    | succ m ih =>
      set st := scytheLoop U k H.card b D I H m
      set st' := scytheLoop U k H.card b D I H (m + 1)
      have hinv := scytheLoop_inv (b := b) (I := I) hk hH_ne hH_unif hD_pos hK hp hcodeg m
      by_cases hstop : ((st.G.card : ℝ) ≤ (H.card : ℝ) / 2) ∨ b ≤ st.T.card
      · have heq : st' = st := by
          change scytheStep U k H.card b D I st = st; unfold scytheStep; simp [hstop]
        rw [heq]; exact hstop.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      · have hm_le : m ≤ (st.T ∪ st.S).card :=
          ih.elim (fun h ↦ (hstop (Or.inl h)).elim)
            (fun h ↦ h.elim (fun h2 ↦ (hstop (Or.inr h2)).elim) id)
        push Not at hstop; obtain ⟨hG_gt, hT_lt⟩ := hstop
        obtain ⟨v, hv_eq, _, hv_max⟩ := maxDegVertex_eq_some (G := st.G) hU_ne
        have hdeg_pos : 0 < vertexDegree st.G v := by
          have hmulR : (k : ℝ) * (st.G.card : ℝ) ≤ (U.card : ℝ) * (vertexDegree st.G v : ℝ) := by
            exact_mod_cast mul_card_le_card_mul_vertexDegree_of_max
              (fun e he ↦ hH_unif e (Multiset.mem_of_le hinv.G_le_H he)) hv_max
          have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hposR : (0 : ℝ) < (U.card : ℝ) * (vertexDegree st.G v : ℝ) := by nlinarith
          exact_mod_cast pos_of_mul_pos_right hposR hU_pos.le
        have hv_not_TS : v ∉ st.T ∪ st.S := fun hvTS ↦ by
          obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hdeg_pos
          rw [Multiset.mem_filter] at he
          exact hinv.G_disj_TS e he.1 v hvTS he.2
        have hTS_eq : st'.T ∪ st'.S = insert v (st.T ∪ st.S) := by
          change (scytheStep U k H.card b D I st).T ∪ (scytheStep U k H.card b D I st).S = _
          unfold scytheStep
          have hnot : ¬ ((st.G.card : ℝ) ≤ (H.card : ℝ) / 2 ∨ b ≤ st.T.card) := by
            push Not; exact ⟨hG_gt, hT_lt⟩
          simp only [hnot, ↓reduceIte, hv_eq]; split_ifs
          · exact Finset.insert_union _ _ _
          · exact Finset.union_insert _ _ _
        right; right; rw [hTS_eq, Finset.card_insert_of_notMem hv_not_TS]; omega
  rcases hprog U.card with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · set st := scytheLoop U k H.card b D I H U.card
    have hinv := scytheLoop_inv (b := b) (I := I) hk hH_ne hH_unif hD_pos hK hp hcodeg U.card
    have heq : st.T ∪ st.S = U :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hinv.T_sub_U hinv.S_sub_U) h3
    have hG0 : st.G = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
      obtain ⟨heU, hec⟩ := hH_unif e (Multiset.mem_of_le hinv.G_le_H he)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.card)
      exact hinv.G_disj_TS e he v (heq.symm ▸ heU hv) hv
    left; rw [hG0, Multiset.card_zero, Nat.cast_zero]; positivity

/-- Multiset union-bound helper: edges of `H` in `U \ S` are bounded by `st.G` plus edges touching
`T` plus edges containing a saturated `ℓ`-subset (`1 ≤ ℓ ≤ k - 1`). -/
private lemma card_induced_sdiff_le_of_scytheInv {U : Finset V} {k b : ℕ} {K p : ℝ} {D : ℕ → ℝ}
    {I : Finset V} {H : Multiset (Finset V)} {st : ScytheState V}
    (hH_unif : ∀ e ∈ H, e ⊆ U ∧ e.card = k) (hinv : ScytheInv U k b K p D I H st) :
    (inducedSubhypergraph H (U \ st.S)).card ≤
      st.G.card + (∑ v ∈ st.T, vertexDegree H v) +
        ∑ ℓ ∈ Finset.Icc 1 (k - 1),
          ∑ σ ∈ (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ)),
            coDegree H σ := by
  classical
  have hle_ms : inducedSubhypergraph H (U \ st.S) ≤
      st.G + (∑ v ∈ st.T, H.filter (v ∈ ·)) +
        ∑ ℓ ∈ Finset.Icc 1 (k - 1),
          ∑ σ ∈ (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ)),
            H.filter (σ ⊆ ·) := by
    rw [Multiset.le_iff_count]; intro e
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_sum', Multiset.count_sum']
    simp_rw [Multiset.count_sum']
    by_cases heH : e ∈ H
    · by_cases heUS : e ⊆ U \ st.S
      · have hdisjS : Disjoint e st.S :=
          Finset.disjoint_left.mpr fun x hx ↦ (Finset.mem_sdiff.mp (heUS hx)).2
        simp only [inducedSubhypergraph_def, Multiset.count_filter, heUS, ↓reduceIte]
        by_cases hdisjT : Disjoint e st.T
        · by_cases hunsat : ∀ σ ∈ e.powerset, 1 ≤ σ.card → σ.card ≤ k - 1 →
              ((coDegree st.A σ : ℝ) < D σ.card)
          · have hsurv := hinv.survive e hdisjS hdisjT hunsat; omega
          · push Not at hunsat; obtain ⟨σ, hσe, h1, h2, hsat⟩ := hunsat
            have hσsub : σ ⊆ e := Finset.mem_powerset.mp hσe
            have hσ_mem : σ ∈ (U.powersetCard σ.card).filter
                (fun τ ↦ D σ.card ≤ (coDegree st.A τ : ℝ)) :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨hσsub.trans (hH_unif e heH).1, rfl⟩, hsat⟩
            have hbound : H.count e ≤
                ∑ ℓ ∈ Finset.Icc 1 (k - 1),
                  ∑ τ ∈ (U.powersetCard ℓ).filter (fun τ ↦ D ℓ ≤ (coDegree st.A τ : ℝ)),
                    (H.filter (τ ⊆ ·)).count e := by
              calc H.count e = (H.filter (σ ⊆ ·)).count e := by simp [hσsub]
                _ ≤ ∑ τ ∈ (U.powersetCard σ.card).filter
                      (fun τ ↦ D σ.card ≤ (coDegree st.A τ : ℝ)),
                      (H.filter (τ ⊆ ·)).count e :=
                    Finset.single_le_sum (f := fun τ ↦ (H.filter (τ ⊆ ·)).count e)
                      (fun _ _ ↦ Nat.zero_le _) hσ_mem
                _ ≤ _ := Finset.single_le_sum (f := fun ℓ ↦
                      ∑ τ ∈ (U.powersetCard ℓ).filter (fun τ ↦ D ℓ ≤ (coDegree st.A τ : ℝ)),
                        (H.filter (τ ⊆ ·)).count e) (fun _ _ ↦ Nat.zero_le _)
                      (Finset.mem_Icc.mpr ⟨h1, h2⟩)
            simp_rw [Multiset.count_filter] at hbound
            exact hbound.trans (Nat.le_add_left _ _)
        · obtain ⟨v, hve, hvT⟩ := Finset.not_disjoint_iff.mp hdisjT
          have hterm : H.count e ≤ ∑ w ∈ st.T, (H.filter (w ∈ ·)).count e := by
            calc H.count e = (H.filter (v ∈ ·)).count e := by simp [hve]
              _ ≤ _ := Finset.single_le_sum (f := fun w ↦ (H.filter (w ∈ ·)).count e)
                  (fun _ _ ↦ Nat.zero_le _) hvT
          simp_rw [Multiset.count_filter] at hterm
          exact (hterm.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
      · simp [inducedSubhypergraph_def, Multiset.count_filter, heUS]
    · simp [inducedSubhypergraph_def, Multiset.count_filter, Multiset.count_eq_zero.mpr heH]
  simpa [Multiset.card_add, Multiset.card_sum, vertexDegree_def, coDegree_def] using
    Multiset.card_le_card hle_ms

end ScytheStep

/-! ### 3. Recursive Single-Round Shrinkage and Outer Container Iteration -/

section ContainerTheorem

variable {V : Type*} [LinearOrder V]

private noncomputable def shrinkBeta (K : ℝ) : ℝ := 1 / (16 * K)

private noncomputable def shrinkSatConst (k : ℕ) (K : ℝ) : ℝ := (k : ℝ) * (2 : ℝ) ^ (k - 1) * K

private noncomputable def shrinkNextK (k : ℕ) (K : ℝ) : ℝ :=
  16 * K ^ 2 * ((k : ℝ) * (2 : ℝ) ^ (k - 1) + 1)

private noncomputable def shrinkMinPN : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | k + 2, K => max (16 * K) (shrinkMinPN (k + 1) (shrinkNextK (k + 2) K))

private noncomputable def shrinkFrac : ℕ → ℝ → ℝ
  | 0, _ => 1 / 2
  | 1, K => 1 / (2 * K)
  | k + 2, K => min (1 / (4 * K)) (shrinkFrac (k + 1) (shrinkNextK (k + 2) K))

private noncomputable def shrinkFingerConst : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, K => 2 * shrinkBeta K + shrinkFingerConst (k + 1) (shrinkNextK (k + 2) K)

private noncomputable def shrinkLossConst : ℕ → ℝ → ℝ
  | 0, _ => 2
  | 1, _ => 2
  | k + 2, K => (16 * K) * shrinkLossConst (k + 1) (shrinkNextK (k + 2) K)

private lemma one_le_shrinkNextK {k : ℕ} {K : ℝ} (hK : 1 ≤ K) : 1 ≤ shrinkNextK k K := by
  unfold shrinkNextK
  have : (0 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) := by positivity
  nlinarith

private lemma shrinkMinPN_pos : ∀ (k : ℕ) {K : ℝ}, 1 ≤ K → 0 < shrinkMinPN k K
  | 0, _, _ => by simp [shrinkMinPN]
  | 1, _, _ => by simp [shrinkMinPN]
  | k + 2, K, hK => lt_of_lt_of_le (by linarith) (le_max_left _ _)

private lemma shrinkFrac_bounds : ∀ (k : ℕ) {K : ℝ}, 1 ≤ K →
    0 < shrinkFrac k K ∧ shrinkFrac k K ≤ 1 / 2
  | 0, _, _ => by simp [shrinkFrac]
  | 1, K, hK => by
    unfold shrinkFrac; refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  | k + 2, K, hK => by
    unfold shrinkFrac
    have hrec := shrinkFrac_bounds (k + 1) (one_le_shrinkNextK (k := k + 2) hK)
    exact ⟨lt_min (by positivity) hrec.1, (min_le_right _ _).trans hrec.2⟩

private lemma shrinkFingerConst_nonneg : ∀ (k : ℕ) {K : ℝ}, 1 ≤ K → 0 ≤ shrinkFingerConst k K
  | 0, _, _ => by simp [shrinkFingerConst]
  | 1, _, _ => by simp [shrinkFingerConst]
  | k + 2, K, hK => by
    unfold shrinkFingerConst shrinkBeta
    have := shrinkFingerConst_nonneg (k + 1) (one_le_shrinkNextK (k := k + 2) hK); positivity

private lemma shrinkLossConst_pos : ∀ (k : ℕ) {K : ℝ}, 1 ≤ K → 0 < shrinkLossConst k K
  | 0, _, _ => by simp [shrinkLossConst]
  | 1, _, _ => by simp [shrinkLossConst]
  | k + 2, K, hK => by
    unfold shrinkLossConst
    have := shrinkLossConst_pos (k + 1) (one_le_shrinkNextK (k := k + 2) hK); positivity

/-- Recursive single-round vertex-carrier shrinking procedure returning `(U', T)`. -/
private noncomputable def shrinkRound :
    ℕ → Multiset (Finset V) → Finset V → ℝ → ℝ → Finset V → Finset V × Finset V
  | 0, _, U, _, _, _ => (U, ∅)
  | 1, H, U, _, _, _ => by
      classical
      exact (U \ U.filter (fun u ↦ (H.card : ℝ) / (2 * (U.card : ℝ)) ≤ (vertexDegree H u : ℝ)), ∅)
  | k + 2, H, U, K, p, I => by
      classical
      let b : ℕ := ⌈shrinkBeta K * p * (U.card : ℝ)⌉₊
      let D : ℕ → ℝ := fun ℓ ↦ shrinkSatConst (k + 2) K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ)
      let st : ScytheState V := scytheLoop U (k + 2) H.card b D I H U.card
      exact
        if (st.G.card : ℝ) ≤ (H.card : ℝ) / 2 then (U \ st.S, st.T)
        else
          let res := shrinkRound (k + 1) st.A U (shrinkNextK (k + 2) K) p I
          (res.1, st.T ∪ res.2)

/-- **Query-replay invariance for `shrinkRound`**: if `T ⊆ Y ⊆ I`, replaying `shrinkRound` on `Y`
yields the exact same `(U', T)`. -/
private lemma shrinkRound_replay :
    ∀ (k : ℕ) (H : Multiset (Finset V)) (U : Finset V) (K p : ℝ) {I Y : Finset V},
      (shrinkRound k H U K p I).2 ⊆ Y → Y ⊆ I →
      shrinkRound k H U K p Y = shrinkRound k H U K p I
  | 0, _, _, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, _, _, _ => rfl
  | k + 2, H, U, K, p, I, Y, hTY, hYI => by
      classical
      let b : ℕ := ⌈shrinkBeta K * p * (U.card : ℝ)⌉₊
      let D : ℕ → ℝ := fun ℓ ↦ shrinkSatConst (k + 2) K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ)
      let stI : ScytheState V := scytheLoop U (k + 2) H.card b D I H U.card
      have hTI_sub : stI.T ⊆ (shrinkRound (k + 2) H U K p I).2 := by
        unfold shrinkRound; dsimp only; split_ifs
        · exact Finset.Subset.rfl
        · exact Finset.subset_union_left
      have hst_eq : scytheLoop U (k + 2) H.card b D Y H U.card = stI :=
        scytheLoop_replay U (k + 2) H.card b D H U.card (hTI_sub.trans hTY) hYI
      have hdefY : shrinkRound (k + 2) H U K p Y =
          if (stI.G.card : ℝ) ≤ (H.card : ℝ) / 2 then (U \ stI.S, stI.T)
          else
            let res := shrinkRound (k + 1) stI.A U (shrinkNextK (k + 2) K) p Y
            (res.1, stI.T ∪ res.2) := by
        change (if ((scytheLoop U (k + 2) H.card b D Y H U.card).G.card : ℝ) ≤ (H.card : ℝ) / 2
            then (U \ (scytheLoop U (k + 2) H.card b D Y H U.card).S,
                  (scytheLoop U (k + 2) H.card b D Y H U.card).T)
            else
              let res := shrinkRound (k + 1) (scytheLoop U (k + 2) H.card b D Y H U.card).A U
                (shrinkNextK (k + 2) K) p Y
              (res.1, (scytheLoop U (k + 2) H.card b D Y H U.card).T ∪ res.2)) = _
        rw [hst_eq]
      have hdefI : shrinkRound (k + 2) H U K p I =
          if (stI.G.card : ℝ) ≤ (H.card : ℝ) / 2 then (U \ stI.S, stI.T)
          else
            let res := shrinkRound (k + 1) stI.A U (shrinkNextK (k + 2) K) p I
            (res.1, stI.T ∪ res.2) := rfl
      rw [hdefY, hdefI]; split_ifs with hstop
      · rfl
      · have hrec_sub :
            (shrinkRound (k + 1) stI.A U (shrinkNextK (k + 2) K) p I).2 ⊆
              (shrinkRound (k + 2) H U K p I).2 := by
          rw [hdefI]; simp only [hstop, ↓reduceIte]; exact Finset.subset_union_right
        rw [shrinkRound_replay (k + 1) stI.A U (shrinkNextK (k + 2) K) p (hrec_sub.trans hTY) hYI]

private lemma nat_choose_le_two_pow (n ℓ : ℕ) : n.choose ℓ ≤ 2 ^ n := by
  have hsub : (Finset.univ : Finset (Fin n)).powersetCard ℓ ⊆
      (Finset.univ : Finset (Fin n)).powerset := fun s hs ↦
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hs).1
  simpa [Finset.card_powersetCard, Finset.card_powerset] using Finset.card_le_card hsub

/-- **Main inductive guarantee of `shrinkRound k`**: for every `k ≥ 1`, `shrinkRound k` shrinks
`U` by at least a `shrinkFrac k K` fraction, collects a fingerprint `T ⊆ I` of size
`≤ shrinkFingerConst k K * p * |U|`, and loses at most `shrinkLossConst k K * δ * p * |U|`
vertices of `I ∩ U`. -/
private lemma shrinkRound_spec :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (H : Multiset (Finset V)) (U : Finset V) (K p : ℝ) (I : Finset V) (δ : ℝ),
        1 ≤ K → 0 < p → p ≤ 1 → shrinkMinPN k K ≤ p * (U.card : ℝ) →
        H ≠ 0 → (∀ e ∈ H, e ⊆ U ∧ e.card = k) →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k → ∀ σ : Finset V, σ.card = ℓ →
          (coDegree H σ : ℝ) ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ)) →
        0 ≤ δ → ((inducedSubhypergraph H I).card : ℝ) ≤ δ * p ^ k * (H.card : ℝ) →
        let res := shrinkRound k H U K p I
        res.1 ⊆ U ∧ res.2 ⊆ I ∧
        (res.1.card : ℝ) ≤ (1 - shrinkFrac k K) * (U.card : ℝ) ∧
        (res.2.card : ℝ) ≤ shrinkFingerConst k K * p * (U.card : ℝ) ∧
        (((I ∩ U) \ res.1).card : ℝ) ≤ shrinkLossConst k K * δ * p * (U.card : ℝ)
  | 0, hk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, H, U, K, p, I, δ, hK, hp0, _, _, hH_ne, hH_unif, hcodeg, hδ, hI_edge => by
      classical
      have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
        Nat.cast_pos.mpr (nonempty_of_uniform_ne_zero le_rfl hH_ne hH_unif).card_pos
      have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hH_ne)
      let W : Finset V :=
        U.filter (fun u ↦ (H.card : ℝ) / (2 * (U.card : ℝ)) ≤ (vertexDegree H u : ℝ))
      change (U \ W ⊆ U) ∧ ((∅ : Finset V) ⊆ I) ∧
        ((U \ W).card : ℝ) ≤ (1 - shrinkFrac 1 K) * (U.card : ℝ) ∧
        ((∅ : Finset V).card : ℝ) ≤ shrinkFingerConst 1 K * p * (U.card : ℝ) ∧
        (((I ∩ U) \ (U \ W)).card : ℝ) ≤ shrinkLossConst 1 K * δ * p * (U.card : ℝ)
      refine ⟨Finset.sdiff_subset, Finset.empty_subset _, ?_, by simp [shrinkFingerConst], ?_⟩
      · have hsum_all : (∑ u ∈ U, (vertexDegree H u : ℝ)) = (H.card : ℝ) := by
          have hnat := sum_vertexDegree_eq_mul_card hH_unif; rw [one_mul] at hnat
          exact_mod_cast hnat
        have hsplit : (∑ u ∈ U, (vertexDegree H u : ℝ)) =
            (∑ u ∈ W, (vertexDegree H u : ℝ)) + (∑ u ∈ U \ W, (vertexDegree H u : ℝ)) := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
        have hW_le : (∑ u ∈ W, (vertexDegree H u : ℝ)) ≤
            (W.card : ℝ) * (K * (H.card : ℝ) / (U.card : ℝ)) :=
          sum_vertexDegree_le_mul fun u _ ↦ by
            simpa using hcodeg 1 le_rfl le_rfl {u} (Finset.card_singleton u)
        have hUW_le : (∑ u ∈ U \ W, (vertexDegree H u : ℝ)) ≤ (H.card : ℝ) / 2 :=
          (sum_vertexDegree_le_mul fun u hu ↦ by
            obtain ⟨huU, huW⟩ := Finset.mem_sdiff.mp hu
            have : ¬ ((H.card : ℝ) / (2 * (U.card : ℝ)) ≤ (vertexDegree H u : ℝ)) :=
              fun h ↦ huW (Finset.mem_filter.mpr ⟨huU, h⟩)
            linarith).trans <|
          (mul_le_mul_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card Finset.sdiff_subset))
            (by positivity)).trans_eq (by field_simp [hU_pos.ne'])
        have hW_ge : (U.card : ℝ) / (2 * K) ≤ (W.card : ℝ) := by
          have h1 : (H.card : ℝ) / 2 ≤ ((W.card : ℝ) * K * (H.card : ℝ)) / (U.card : ℝ) := by
            have : (W.card : ℝ) * (K * (H.card : ℝ) / (U.card : ℝ)) =
                ((W.card : ℝ) * K * (H.card : ℝ)) / (U.card : ℝ) := by ring
            linarith
          have := (le_div_iff₀ hU_pos).mp h1
          rw [div_le_iff₀ (by positivity)]
          exact le_of_mul_le_mul_right (by linarith) hH_pos
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _)), shrinkFrac]
        have : (1 - 1 / (2 * K)) * (U.card : ℝ) = (U.card : ℝ) - (U.card : ℝ) / (2 * K) := by ring
        linarith
      · have hsub_IW : (I ∩ U) \ (U \ W) ⊆ I ∩ W := fun u hu ↦ by
          rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_sdiff] at hu
          exact Finset.mem_inter.mpr ⟨hu.1.1, by by_contra huW; exact hu.2 ⟨hu.1.2, huW⟩⟩
        have hsum_IW :
            (∑ u ∈ I ∩ W, (vertexDegree H u : ℝ)) ≤ ((inducedSubhypergraph H I).card : ℝ) := by
          have hnat : ∑ u ∈ I ∩ W, vertexDegree H u ≤ (inducedSubhypergraph H I).card := by
            have h1 : ∑ u ∈ I ∩ W, vertexDegree H u =
                ∑ u ∈ I ∩ W, (inducedSubhypergraph H I).count {u} :=
              Finset.sum_congr rfl fun u hu ↦ by
                have hsubu : ({u} : Finset V) ⊆ I :=
                  Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hu).1
                simp only [vertexDegree_def, inducedSubhypergraph_def, Multiset.count_filter, hsubu,
                  ↓reduceIte]
                have hfilt_eq : H.filter (u ∈ ·) = H.filter ({u} = ·) :=
                  Multiset.filter_congr fun e he ↦
                    ⟨fun hue ↦ by
                      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hH_unif e he).2
                      rw [Finset.mem_singleton.mp hue],
                    fun heq ↦ heq ▸ Finset.mem_singleton_self u⟩
                rw [hfilt_eq, ← Multiset.count_eq_card_filter_eq]
            rw [h1]; clear h1
            generalize inducedSubhypergraph H I = M
            induction M using Multiset.induction_on with
            | empty => simp
            | cons e M ih =>
              simp_rw [Multiset.count_cons, Finset.sum_add_distrib]
              rw [Multiset.card_cons]
              have h01 : (∑ u ∈ I ∩ W, if {u} = e then 1 else 0) ≤ 1 := by
                rw [← Finset.card_filter]
                exact Finset.card_le_one.mpr fun a ha b hb ↦
                  Finset.singleton_injective
                    ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
              omega
          exact_mod_cast hnat
        have hlow : ((I ∩ W).card : ℝ) * ((H.card : ℝ) / (2 * (U.card : ℝ))) ≤
            ∑ u ∈ I ∩ W, (vertexDegree H u : ℝ) :=
          (by rw [Finset.sum_const, nsmul_eq_mul] : _ = _).trans_le
            (Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2)
        have hIW_le : ((I ∩ W).card : ℝ) ≤ 2 * δ * p * (U.card : ℝ) := by
          rw [pow_one] at hI_edge
          have hchain : (((I ∩ W).card : ℝ) * (H.card : ℝ)) / (2 * (U.card : ℝ)) ≤
              δ * p * (H.card : ℝ) := by
            have := (hlow.trans hsum_IW).trans hI_edge; rwa [← mul_div_assoc] at this
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (U.card : ℝ))).mp hchain
          exact le_of_mul_le_mul_right (by linarith) hH_pos
        rw [shrinkLossConst]
        exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub_IW)).trans hIW_le
  | k + 2, _, H, U, K, p, I, δ, hK, hp0, hp1, hmin, hH_ne, hH_unif, hcodeg, hδ, hI_edge => by
      classical
      have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
        Nat.cast_pos.mpr (nonempty_of_uniform_ne_zero (by omega) hH_ne hH_unif).card_pos
      have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hH_ne)
      have hK_pos : 0 < K := by linarith
      let b : ℕ := ⌈shrinkBeta K * p * (U.card : ℝ)⌉₊
      let D : ℕ → ℝ := fun ℓ ↦ shrinkSatConst (k + 2) K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ)
      have hβpU_ge1 : 1 ≤ shrinkBeta K * p * (U.card : ℝ) := by
        unfold shrinkBeta; rw [one_div, mul_assoc, inv_mul_eq_div, one_le_div (by positivity)]
        exact (le_max_left _ _).trans hmin
      have hb_ge : shrinkBeta K * p * (U.card : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
      have hb_le : (b : ℝ) ≤ 2 * shrinkBeta K * p * (U.card : ℝ) := by
        have := Nat.ceil_lt_add_one (by linarith : 0 ≤ shrinkBeta K * p * (U.card : ℝ)); linarith
      have hD_pos : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k + 2 - 1 → 0 < D ℓ := fun _ _ _ ↦ by
        dsimp only [D, shrinkSatConst]; positivity
      set st : ScytheState V := scytheLoop U (k + 2) H.card b D I H U.card
      have hinv := scytheLoop_inv (k := k + 2) (b := b) (K := K) (p := p) (D := D) (I := I)
        (by omega) hH_ne hH_unif hD_pos hK_pos.le hp0.le hcodeg U.card
      have hstop := scytheLoop_stops (k := k + 2) (b := b) (K := K) (p := p) (D := D) (I := I)
        (by omega) hH_ne hH_unif hD_pos hK_pos.le hp0.le hcodeg
      have hT_le : (st.T.card : ℝ) ≤ 2 * shrinkBeta K * p * (U.card : ℝ) :=
        (Nat.cast_le (α := ℝ).mpr hinv.T_card_le).trans hb_le
      unfold shrinkRound; dsimp only
      change
        let res :=
          if (st.G.card : ℝ) ≤ (H.card : ℝ) / 2 then (U \ st.S, st.T)
          else
            let r1 := shrinkRound (k + 1) st.A U (shrinkNextK (k + 2) K) p I
            (r1.1, st.T ∪ r1.2)
        res.1 ⊆ U ∧ res.2 ⊆ I ∧
          (res.1.card : ℝ) ≤ (1 - shrinkFrac (k + 2) K) * (U.card : ℝ) ∧
          (res.2.card : ℝ) ≤ shrinkFingerConst (k + 2) K * p * (U.card : ℝ) ∧
          (((I ∩ U) \ res.1).card : ℝ) ≤ shrinkLossConst (k + 2) K * δ * p * (U.card : ℝ)
      split_ifs with hcase
      · have h2βK : (2 * shrinkBeta K * p * (U.card : ℝ)) * (K * (H.card : ℝ) / (U.card : ℝ)) =
            (1 / 8 : ℝ) * p * (H.card : ℝ) := by
          unfold shrinkBeta; field_simp [hK_pos.ne', hU_pos.ne']; ring
        have hA_le : (st.A.card : ℝ) ≤ (1 / 8 : ℝ) * p * (H.card : ℝ) :=
          hinv.A_card_le.trans <|
            (mul_le_mul_of_nonneg_right hT_le (by positivity)).trans_eq h2βK
        have hT_edges_le : (∑ v ∈ st.T, (vertexDegree H v : ℝ)) ≤ (H.card : ℝ) / 8 := by
          have h1 := (sum_vertexDegree_le_mul (A := st.T) fun v _ ↦ by
            simpa using hcodeg 1 le_rfl (by omega) {v} (Finset.card_singleton v)).trans
            ((mul_le_mul_of_nonneg_right hT_le (by positivity)).trans_eq h2βK)
          nlinarith
        have hsat_edges_le :
            (∑ ℓ ∈ Finset.Icc 1 (k + 1),
              ∑ σ ∈ (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ)),
                (coDegree H σ : ℝ)) ≤ (H.card : ℝ) / 8 := by
          have hterm : ∀ ℓ ∈ Finset.Icc 1 (k + 1),
              (∑ σ ∈ (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ)),
                (coDegree H σ : ℝ)) ≤ (H.card : ℝ) / (8 * ((k + 2 : ℕ) : ℝ)) := by
            intro ℓ hℓ; obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.mp hℓ
            set Mℓ := (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ))
            have hMℓ_bound : (Mℓ.card : ℝ) * D ℓ ≤ (2 : ℝ) ^ (k + 1) * (st.A.card : ℝ) := by
              have h1 : (Mℓ.card : ℝ) * D ℓ ≤ ∑ σ ∈ Mℓ, (coDegree st.A σ : ℝ) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                exact Finset.sum_le_sum fun σ hσ ↦ (Finset.mem_filter.mp hσ).2
              have hdouble : (∑ σ ∈ U.powersetCard ℓ, (coDegree st.A σ : ℝ)) =
                  (((k + 1).choose ℓ : ℕ) : ℝ) * (st.A.card : ℝ) := by
                have hnat := sum_coDegree_powersetCard_eq ℓ hinv.A_unif
                simpa using congrArg (Nat.cast (R := ℝ)) hnat
              have h2 : (∑ σ ∈ Mℓ, (coDegree st.A σ : ℝ)) ≤
                  (((k + 1).choose ℓ : ℕ) : ℝ) * (st.A.card : ℝ) :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq hdouble
              exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast nat_choose_le_two_pow (k + 1) ℓ) (Nat.cast_nonneg _))
            have hDℓ_pos : 0 < D ℓ := hD_pos ℓ hℓ1 (by omega)
            have hMℓ_div : (Mℓ.card : ℝ) ≤
                (2 : ℝ) ^ (k + 1) * ((1 / 8 : ℝ) * p * (H.card : ℝ)) / D ℓ := by
              have h1 := (le_div_iff₀ hDℓ_pos).mpr hMℓ_bound
              have hDℓ_nn : 0 ≤ D ℓ := hDℓ_pos.le
              exact h1.trans (by gcongr)
            have hp_pow : p * p ^ (ℓ - 1) = p ^ ℓ := by
              rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hℓ1]
            have hident :
                ((2 : ℝ) ^ (k + 1) * ((1 / 8 : ℝ) * p * (H.card : ℝ)) / D ℓ) *
                  (K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ)) =
                (H.card : ℝ) / (8 * ((k + 2 : ℕ) : ℝ)) := by
              dsimp only [D, shrinkSatConst]
              have hpℓ : p ^ ℓ ≠ 0 := (pow_pos hp0 ℓ).ne'
              have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              have h2p : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
              rw [show k + 2 - 1 = k + 1 by omega]
              calc _ = (2 : ℝ) ^ (k + 1) * (1 / 8) * (p * p ^ (ℓ - 1)) * K * (H.card : ℝ) ^ 2 /
                    (((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * K * p ^ ℓ * (H.card : ℝ)) := by
                      field_simp [hU_pos.ne', hH_pos.ne', hK_pos.ne', hpℓ, hk2, h2p]
                _ = _ := by rw [hp_pow]; field_simp [hH_pos.ne', hK_pos.ne', hpℓ, hk2, h2p]
            calc (∑ σ ∈ Mℓ, (coDegree H σ : ℝ))
                ≤ (Mℓ.card : ℝ) * (K * p ^ (ℓ - 1) * (H.card : ℝ) / (U.card : ℝ)) :=
                  (Finset.sum_le_sum fun σ hσ ↦ hcodeg ℓ hℓ1 (by omega) σ
                    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hσ).1).2).trans_eq
                    (by rw [Finset.sum_const, nsmul_eq_mul])
              _ ≤ _ := (mul_le_mul_of_nonneg_right hMℓ_div (by positivity)).trans_eq hident
          calc _ ≤ ((k + 1 : ℕ) : ℝ) * ((H.card : ℝ) / (8 * ((k + 2 : ℕ) : ℝ))) :=
                (Finset.sum_le_sum hterm).trans_eq (by
                  rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega,
                    nsmul_eq_mul])
            _ ≤ ((k + 2 : ℕ) : ℝ) * ((H.card : ℝ) / (8 * ((k + 2 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right
                  (Nat.cast_le (α := ℝ).mpr (Nat.le_succ _)) (by positivity)
            _ = (H.card : ℝ) / 8 := by field_simp [show ((k + 2 : ℕ) : ℝ) ≠ 0 by positivity]
        have hind_le : ((inducedSubhypergraph H (U \ st.S)).card : ℝ) ≤
            (3 / 4 : ℝ) * (H.card : ℝ) := by
          have hreal : ((inducedSubhypergraph H (U \ st.S)).card : ℝ) ≤
              (st.G.card : ℝ) + (∑ v ∈ st.T, (vertexDegree H v : ℝ)) +
                ∑ ℓ ∈ Finset.Icc 1 (k + 1),
                  ∑ σ ∈ (U.powersetCard ℓ).filter (fun σ ↦ D ℓ ≤ (coDegree st.A σ : ℝ)),
                    (coDegree H σ : ℝ) := by
            simpa [show k + 2 - 1 = k + 1 by omega] using
              (Nat.cast_le (α := ℝ).mpr (card_induced_sdiff_le_of_scytheInv hH_unif hinv))
          linarith
        have hS_edges_ge : (H.card : ℝ) / 4 ≤
            (st.S.card : ℝ) * (K * (H.card : ℝ) / (U.card : ℝ)) := by
          have hnat_cover : H.card ≤ (inducedSubhypergraph H (U \ st.S)).card +
              ∑ v ∈ st.S, vertexDegree H v := by
            have hpart : H.card = (inducedSubhypergraph H (U \ st.S)).card +
                (H.filter (fun e ↦ ¬ e ⊆ U \ st.S)).card := by
              rw [inducedSubhypergraph_def, ← Multiset.card_add, Multiset.filter_add_not]
            have hrem : (H.filter (fun e ↦ ¬ e ⊆ U \ st.S)).card ≤ ∑ v ∈ st.S, vertexDegree H v :=
              card_le_sum_vertexDegree_of_cover (Multiset.filter_le _ _) fun e he ↦ by
                rw [Multiset.mem_filter] at he
                have hnd : ¬ Disjoint e st.S := fun hd ↦ he.2 fun x hx ↦
                  Finset.mem_sdiff.mpr ⟨(hH_unif e he.1).1 hx, Finset.disjoint_left.mp hd hx⟩
                obtain ⟨v, hve, hvS⟩ := Finset.not_disjoint_iff.mp hnd
                exact ⟨v, hvS, hve⟩
            omega
          have hreal_cover : (H.card : ℝ) ≤ ((inducedSubhypergraph H (U \ st.S)).card : ℝ) +
              ∑ v ∈ st.S, (vertexDegree H v : ℝ) := by exact_mod_cast hnat_cover
          have hsum_S := sum_vertexDegree_le_mul (A := st.S) fun v _ ↦ by
            simpa using hcodeg 1 le_rfl (by omega) {v} (Finset.card_singleton v)
          linarith
        have hS_ge : (U.card : ℝ) / (4 * K) ≤ (st.S.card : ℝ) := by
          have h1 : (H.card : ℝ) / 4 ≤ ((st.S.card : ℝ) * K * (H.card : ℝ)) / (U.card : ℝ) := by
            have : (st.S.card : ℝ) * (K * (H.card : ℝ) / (U.card : ℝ)) =
                ((st.S.card : ℝ) * K * (H.card : ℝ)) / (U.card : ℝ) := by ring
            linarith
          have := (le_div_iff₀ hU_pos).mp h1
          rw [div_le_iff₀ (by positivity)]
          exact le_of_mul_le_mul_right (by linarith) hH_pos
        have hzero_loss : (I ∩ U) \ (U \ st.S) = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
          rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_sdiff] at hx
          exact hx.2 ⟨hx.1.2, fun hxS ↦ Finset.disjoint_left.mp hinv.S_disj_I hxS hx.1.1⟩
        refine ⟨Finset.sdiff_subset, hinv.T_sub_I, ?_, ?_, ?_⟩
        · rw [Finset.card_sdiff_of_subset hinv.S_sub_U,
            Nat.cast_sub (Finset.card_le_card hinv.S_sub_U)]
          have hfrac_le : shrinkFrac (k + 2) K ≤ 1 / (4 * K) := min_le_left _ _
          have : (1 - 1 / (4 * K)) * (U.card : ℝ) = (U.card : ℝ) - (U.card : ℝ) / (4 * K) := by ring
          have hstep : (U.card : ℝ) - (st.S.card : ℝ) ≤ (1 - 1 / (4 * K)) * (U.card : ℝ) := by
            linarith
          exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) hU_pos.le)
        · have := shrinkFingerConst_nonneg (k + 1) (one_le_shrinkNextK (k := k + 2) hK)
          unfold shrinkFingerConst; nlinarith [mul_nonneg hp0.le hU_pos.le]
        · rw [hzero_loss, Finset.card_empty, Nat.cast_zero]
          have := shrinkLossConst_pos (k + 2) hK; positivity
      · have hT_ge_b : b ≤ st.T.card := hstop.elim (fun h ↦ (hcase h).elim) id
        have hA_ge : shrinkBeta K * p * (H.card : ℝ) ≤ (st.A.card : ℝ) := by
          have h2 : (shrinkBeta K * p * (U.card : ℝ)) * ((H.card : ℝ) / (U.card : ℝ)) ≤
              (st.T.card : ℝ) * ((H.card : ℝ) / (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (hb_ge.trans (Nat.cast_le (α := ℝ).mpr hT_ge_b)) (by positivity)
          have h3 : (shrinkBeta K * p * (U.card : ℝ)) * ((H.card : ℝ) / (U.card : ℝ)) =
              shrinkBeta K * p * (H.card : ℝ) := by field_simp [hU_pos.ne']
          linarith [hinv.A_card_ge]
        have hA_ne : st.A ≠ 0 := fun hA0 ↦ by
          rw [hA0, Multiset.card_zero, Nat.cast_zero] at hA_ge
          have : 0 < shrinkBeta K * p * (H.card : ℝ) := by unfold shrinkBeta; positivity
          linarith
        have hA_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k + 1 → ∀ σ : Finset V, σ.card = ℓ →
            (coDegree st.A σ : ℝ) ≤
              shrinkNextK (k + 2) K * p ^ (ℓ - 1) * (st.A.card : ℝ) / (U.card : ℝ) := by
          intro ℓ hℓ1 hℓ2 σ hσc
          have hβ_pos : 0 < shrinkBeta K := by unfold shrinkBeta; positivity
          have hH_le_A : p * (H.card : ℝ) ≤ (st.A.card : ℝ) / shrinkBeta K :=
            (le_div_iff₀ hβ_pos).mpr (by linarith)
          have hp_pow : p ^ ℓ = p ^ (ℓ - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hℓ1]
          have hcoef_eq :
              (shrinkSatConst (k + 2) K + K) / shrinkBeta K = shrinkNextK (k + 2) K := by
            unfold shrinkSatConst shrinkBeta shrinkNextK; field_simp [hK_pos.ne']
          calc (coDegree st.A σ : ℝ)
              ≤ D ℓ + K * p ^ ℓ * (H.card : ℝ) / (U.card : ℝ) := hinv.A_codeg ℓ hℓ1 (by omega) σ hσc
            _ = (shrinkSatConst (k + 2) K + K) * p ^ (ℓ - 1) *
                  (p * (H.card : ℝ)) / (U.card : ℝ) := by
                dsimp only [D]; rw [hp_pow]; ring
            _ ≤ (shrinkSatConst (k + 2) K + K) * p ^ (ℓ - 1) * ((st.A.card : ℝ) / shrinkBeta K) /
                  (U.card : ℝ) := by gcongr; dsimp only [shrinkSatConst]; positivity
            _ = shrinkNextK (k + 2) K * p ^ (ℓ - 1) * (st.A.card : ℝ) / (U.card : ℝ) := by
                rw [← hcoef_eq]; ring
        have hA_I : ((inducedSubhypergraph st.A I).card : ℝ) ≤
            (16 * K * δ) * p ^ (k + 1) * (st.A.card : ℝ) := by
          have h1 : ((inducedSubhypergraph st.A I).card : ℝ) ≤
              ((inducedSubhypergraph H I).card : ℝ) :=
            Nat.cast_le (α := ℝ).mpr (Nat.le_of_add_right_le hinv.ind_I_le)
          have hH_le_A : p * (H.card : ℝ) ≤ 16 * K * (st.A.card : ℝ) := by
            unfold shrinkBeta at hA_ge
            have hdiv : p * (H.card : ℝ) / (16 * K) ≤ (st.A.card : ℝ) := by
              have : 1 / (16 * K) * p * (H.card : ℝ) = p * (H.card : ℝ) / (16 * K) := by ring
              linarith
            linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 16 * K)).mp hdiv]
          calc ((inducedSubhypergraph st.A I).card : ℝ)
              ≤ δ * p ^ (k + 2) * (H.card : ℝ) := h1.trans hI_edge
            _ = δ * p ^ (k + 1) * (p * (H.card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ δ * p ^ (k + 1) * (16 * K * (st.A.card : ℝ)) :=
                mul_le_mul_of_nonneg_left hH_le_A (by positivity)
            _ = (16 * K * δ) * p ^ (k + 1) * (st.A.card : ℝ) := by ring
        obtain ⟨hU_sub, hT2_sub, hcard_le, hT2_card, hloss⟩ :=
          shrinkRound_spec (k + 1) (by omega) st.A U (shrinkNextK (k + 2) K) p I (16 * K * δ)
            (one_le_shrinkNextK hK) hp0 hp1 ((le_max_right _ _).trans hmin) hA_ne hinv.A_unif
            hA_codeg (by positivity) hA_I
        refine ⟨hU_sub, Finset.union_subset hinv.T_sub_I hT2_sub, ?_, ?_, ?_⟩
        · have : shrinkFrac (k + 2) K ≤ shrinkFrac (k + 1) (shrinkNextK (k + 2) K) :=
            min_le_right _ _
          exact hcard_le.trans (mul_le_mul_of_nonneg_right (by linarith) hU_pos.le)
        · set T2 := (shrinkRound (k + 1) st.A U (shrinkNextK (k + 2) K) p I).2
          have hunion : ((st.T ∪ T2).card : ℝ) ≤ (st.T.card : ℝ) + (T2.card : ℝ) := by
            exact_mod_cast Finset.card_union_le st.T T2
          unfold shrinkFingerConst; linarith
        · unfold shrinkLossConst; linarith

/-- Outer container iteration repeating `shrinkRound` up to `m` rounds while
`|inducedSubhypergraph H U| > η * |H|`. -/
private noncomputable def containerLoop (r : ℕ) (H : Multiset (Finset V)) (K η p : ℝ)
    (I : Finset V) : ℕ → Finset V → Finset V → Finset V × Finset V
  | 0, U, Tacc => (U, Tacc)
  | m + 1, U, Tacc => by
      classical
      exact
        if ((inducedSubhypergraph H U).card : ℝ) ≤ η * (H.card : ℝ) then (U, Tacc)
        else
          let res := shrinkRound r (inducedSubhypergraph H U) U (K / η) p I
          containerLoop r H K η p I m res.1 (Tacc ∪ res.2)

private lemma containerLoop_T_sub (r : ℕ) (H : Multiset (Finset V)) (K η p : ℝ)
    (I : Finset V) : ∀ (m : ℕ) (U Tacc : Finset V),
      Tacc ⊆ (containerLoop r H K η p I m U Tacc).2
  | 0, _, _ => Finset.Subset.rfl
  | m + 1, U, Tacc => by
      classical
      unfold containerLoop
      split_ifs
      · exact Finset.Subset.rfl
      · exact Finset.subset_union_left.trans (containerLoop_T_sub r H K η p I m _ _)

/-- **Query-replay invariance for `containerLoop`**: if `T_final ⊆ Y ⊆ I`, replaying
`containerLoop` on `Y` gives the exact same `(U_final, T_final)`. -/
private lemma containerLoop_replay (r : ℕ) (H : Multiset (Finset V)) (K η p : ℝ)
    {I Y : Finset V} : ∀ (m : ℕ) (U Tacc : Finset V),
      (containerLoop r H K η p I m U Tacc).2 ⊆ Y → Y ⊆ I →
      containerLoop r H K η p Y m U Tacc = containerLoop r H K η p I m U Tacc
  | 0, _, _, _, _ => rfl
  | m + 1, U, Tacc, hTY, hYI => by
      classical
      have hdefI : containerLoop r H K η p I (m + 1) U Tacc =
          if ((inducedSubhypergraph H U).card : ℝ) ≤ η * (H.card : ℝ) then (U, Tacc)
          else
            let res := shrinkRound r (inducedSubhypergraph H U) U (K / η) p I
            containerLoop r H K η p I m res.1 (Tacc ∪ res.2) := rfl
      have hdefY : containerLoop r H K η p Y (m + 1) U Tacc =
          if ((inducedSubhypergraph H U).card : ℝ) ≤ η * (H.card : ℝ) then (U, Tacc)
          else
            let res := shrinkRound r (inducedSubhypergraph H U) U (K / η) p Y
            containerLoop r H K η p Y m res.1 (Tacc ∪ res.2) := rfl
      rw [hdefY, hdefI]; split_ifs with hstop
      · rfl
      · set resI := shrinkRound r (inducedSubhypergraph H U) U (K / η) p I
        have hI_eq : containerLoop r H K η p I (m + 1) U Tacc =
            containerLoop r H K η p I m resI.1 (Tacc ∪ resI.2) := by
          rw [hdefI]; simp only [hstop, ↓reduceIte]
        have hresI_sub : resI.2 ⊆ (containerLoop r H K η p I (m + 1) U Tacc).2 := by
          rw [hI_eq]
          exact Finset.subset_union_right.trans (containerLoop_T_sub r H K η p I m resI.1 _)
        have hstep_eq : shrinkRound r (inducedSubhypergraph H U) U (K / η) p Y = resI :=
          shrinkRound_replay r (inducedSubhypergraph H U) U (K / η) p (hresI_sub.trans hTY) hYI
        rw [hstep_eq]
        exact containerLoop_replay r H K η p m resI.1 (Tacc ∪ resI.2) (hI_eq ▸ hTY) hYI

/-- **Sparse-Subset Hypergraph Container Theorem** (Balogh–Morris–Samotij 2015;
Saxton–Thomason 2015): for every uniformity `r ≥ 1`, co-degree constant `K ≥ 1`, and target
density fraction `η ∈ (0, 1)`, there exist positive constants `C_T`, `C_loss`, `B` depending only
on `(r, K, η)` such that every nonempty `r`-uniform multi-hypergraph `H` on a finite linearly
ordered vertex type `V` with `p ∈ (0, 1]`, `B ≤ p * |V|`, and
`coDegree H σ ≤ K * p ^ (ℓ - 1) * H.card / |V|` (`1 ≤ ℓ ≤ r`) admits a deterministic container
map `C : Finset V → Finset V` such that:
1. `(inducedSubhypergraph H (C T)).card ≤ η * H.card` for every `T : Finset V`,
2. for every `I : Finset V` and `0 ≤ δ` with
   `(inducedSubhypergraph H I).card ≤ δ * p ^ r * H.card`, there exists a fingerprint `T ⊆ I`
   with `T.card ≤ C_T * p * |V|` and `(I \ C T).card ≤ C_loss * δ * p * |V|`. -/
theorem exists_containerMap_of_codegree_bound {r : ℕ} (hr : 1 ≤ r) {K η : ℝ}
    (hK : 1 ≤ K) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (C_T C_loss B : ℝ), 0 < C_T ∧ 0 < C_loss ∧ 0 < B ∧
      ∀ {V : Type*} [Fintype V] [LinearOrder V] (H : Multiset (Finset V)) (p : ℝ),
        0 < p → p ≤ 1 → B ≤ p * (Fintype.card V : ℝ) →
        H ≠ 0 → (∀ e ∈ H, e.card = r) →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ σ : Finset V, σ.card = ℓ →
          (coDegree H σ : ℝ) ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (Fintype.card V : ℝ)) →
        ∃ C : Finset V → Finset V,
          (∀ T : Finset V, ((inducedSubhypergraph H (C T)).card : ℝ) ≤ η * (H.card : ℝ)) ∧
          (∀ (I : Finset V) (δ : ℝ), 0 ≤ δ →
            ((inducedSubhypergraph H I).card : ℝ) ≤ δ * p ^ r * (H.card : ℝ) →
            ∃ T ⊆ I,
              (T.card : ℝ) ≤ C_T * p * (Fintype.card V : ℝ) ∧
              ((I \ C T).card : ℝ) ≤ C_loss * δ * p * (Fintype.card V : ℝ)) := by
  have hKout : 1 ≤ K / η := (one_le_div hη0).mpr (by linarith)
  have hfrac := shrinkFrac_bounds r hKout
  set c : ℝ := shrinkFrac r (K / η)
  have h1c_nn : 0 ≤ 1 - c := by linarith [hfrac.2]
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nn (by linarith [hfrac.1] : 1 - c < 1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (div_pos hη0 (by linarith : 0 < K))))
  let M' : ℕ := max M 1
  have hM'_pow : (1 - c) ^ M' ≤ η / K := (hM M' (le_max_left M 1)).le
  have hM'_pos : (0 : ℝ) < (M' : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
  let C_T : ℝ := (M' : ℝ) * (shrinkFingerConst r (K / η) + 1)
  let C_loss : ℝ := (M' : ℝ) * (shrinkLossConst r (K / η) / η)
  let B : ℝ := (K / η) * shrinkMinPN r (K / η)
  refine ⟨C_T, C_loss, B,
    by have := shrinkFingerConst_nonneg r hKout; positivity,
    by have := shrinkLossConst_pos r hKout; positivity,
    by have := shrinkMinPN_pos r hKout; positivity, ?_⟩
  intro V _ _ H p hp0 hp1 hB hH_ne hH_unif hcodeg
  classical
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Multiset.card_pos.mpr hH_ne)
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero hH_ne
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [hH_unif e he]; omega : 0 < e.card)
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  have hU_large : ∀ U : Finset V, η * (H.card : ℝ) < ((inducedSubhypergraph H U).card : ℝ) →
      (η / K) * (Fintype.card V : ℝ) < (U.card : ℝ) := by
    intro U hU_gt
    have hnat : (inducedSubhypergraph H U).card ≤ ∑ v ∈ U, vertexDegree H v :=
      card_le_sum_vertexDegree_of_cover (inducedSubhypergraph_le H U) fun e he ↦ by
        rw [inducedSubhypergraph_def, Multiset.mem_filter] at he
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hH_unif e he.1]; omega : 0 < e.card)
        exact ⟨v, he.2 hv, hv⟩
    have hnatR : ((inducedSubhypergraph H U).card : ℝ) ≤ ∑ v ∈ U, (vertexDegree H v : ℝ) := by
      exact_mod_cast hnat
    have hreal : ((inducedSubhypergraph H U).card : ℝ) ≤
        (U.card : ℝ) * (K * (H.card : ℝ) / (Fintype.card V : ℝ)) :=
      hnatR.trans <| sum_vertexDegree_le_mul fun v _ ↦ by
        simpa using hcodeg 1 le_rfl hr {v} (Finset.card_singleton v)
    have heq : (η / K) * (Fintype.card V : ℝ) * (K * (H.card : ℝ) / (Fintype.card V : ℝ)) =
        η * (H.card : ℝ) := by field_simp [hN_pos.ne', (by linarith : K ≠ 0)]
    have hlt : (η / K) * (Fintype.card V : ℝ) * (K * (H.card : ℝ) / (Fintype.card V : ℝ)) <
        (U.card : ℝ) * (K * (H.card : ℝ) / (Fintype.card V : ℝ)) := by linarith
    exact lt_of_mul_lt_mul_right hlt (by positivity)
  let C : Finset V → Finset V := fun T ↦
    let U := (containerLoop r H K η p T M' Finset.univ ∅).1
    if ((inducedSubhypergraph H U).card : ℝ) ≤ η * (H.card : ℝ) then U else ∅
  refine ⟨C, ?_, ?_⟩
  · intro T; dsimp only [C]; split_ifs with hle
    · exact hle
    · have hemp : inducedSubhypergraph H ∅ = 0 := by
        rw [inducedSubhypergraph_def, Multiset.filter_eq_nil]
        intro e he hsub
        have := hH_unif e he; rw [Finset.subset_empty.mp hsub, Finset.card_empty] at this; omega
      rw [hemp, Multiset.card_zero, Nat.cast_zero]; positivity
  · intro I δ hδ hI_edge
    have hloop_ind : ∀ (m : ℕ) (U Tacc : Finset V), Tacc ⊆ I →
        let res := containerLoop r H K η p I m U Tacc
        res.1 ⊆ U ∧ res.2 ⊆ I ∧
        (((inducedSubhypergraph H res.1).card : ℝ) ≤ η * (H.card : ℝ) ∨
          (res.1.card : ℝ) ≤ (1 - c) ^ m * (U.card : ℝ)) ∧
        (res.2.card : ℝ) ≤ (Tacc.card : ℝ) +
          (m : ℝ) * shrinkFingerConst r (K / η) * p * (Fintype.card V : ℝ) ∧
        (((I ∩ U) \ res.1).card : ℝ) ≤
          (m : ℝ) * (shrinkLossConst r (K / η) / η) * δ * p * (Fintype.card V : ℝ) := by
      intro m; induction m with
      | zero =>
        intro U Tacc hTacc; dsimp only [containerLoop]
        refine ⟨Finset.Subset.rfl, hTacc, Or.inr (by simp), by simp, ?_⟩
        have hzero : (I ∩ U) \ U = ∅ := by ext x; simp
        simp [hzero]
      | succ m ih =>
        intro U Tacc hTacc; unfold containerLoop; dsimp only; split_ifs with hstop
        · have hzero : (I ∩ U) \ U = ∅ := by ext x; simp
          have := shrinkFingerConst_nonneg r hKout; have := shrinkLossConst_pos r hKout
          refine ⟨Finset.Subset.rfl, hTacc, Or.inl hstop, ?_,
            by rw [hzero, Finset.card_empty, Nat.cast_zero]; positivity⟩
          have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * shrinkFingerConst r (K / η) * p *
              (Fintype.card V : ℝ) := by positivity
          linarith
        · push Not at hstop
          have hU_gt := hU_large U hstop
          have hU_min : shrinkMinPN r (K / η) ≤ p * (U.card : ℝ) := by
            have hKpos : (0 : ℝ) < K := by linarith
            have hdiv := (le_div_iff₀ (show 0 < K / η by positivity)).mpr
              (by linarith [hB] : shrinkMinPN r (K / η) * (K / η) ≤ p * (Fintype.card V : ℝ))
            have heq : p * (Fintype.card V : ℝ) / (K / η) =
                p * ((η / K) * (Fintype.card V : ℝ)) := by field_simp [hη0.ne', hKpos.ne']
            exact (by linarith : shrinkMinPN r (K / η) ≤ p * ((η / K) * (Fintype.card V : ℝ))).trans
              (mul_le_mul_of_nonneg_left hU_gt.le hp0.le)
          set HU := inducedSubhypergraph H U
          have hHU_ne : HU ≠ 0 := fun h0 ↦ by
            rw [h0, Multiset.card_zero, Nat.cast_zero] at hstop; linarith [mul_pos hη0 hH_pos]
          have hHU_unif : ∀ e ∈ HU, e ⊆ U ∧ e.card = r := fun e he ↦ by
            rw [show HU = inducedSubhypergraph H U from rfl,
              inducedSubhypergraph_def, Multiset.mem_filter] at he
            exact ⟨he.2, hH_unif e he.1⟩
          have hU_le_N : (U.card : ℝ) ≤ (Fintype.card V : ℝ) := by
            exact_mod_cast Finset.card_le_univ U
          have hH_le_HU : (H.card : ℝ) ≤ (HU.card : ℝ) / η := (le_div_iff₀ hη0).mpr (by linarith)
          have hHU_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ σ : Finset V, σ.card = ℓ →
              (coDegree HU σ : ℝ) ≤ (K / η) * p ^ (ℓ - 1) * (HU.card : ℝ) / (U.card : ℝ) := by
            intro ℓ hℓ1 hℓ2 σ hσc
            have hU_pos : (0 : ℝ) < (U.card : ℝ) := lt_trans (by positivity) hU_gt
            calc (coDegree HU σ : ℝ) ≤ (coDegree H σ : ℝ) := by
                  exact_mod_cast coDegree_mono (inducedSubhypergraph_le H U) σ
              _ ≤ K * p ^ (ℓ - 1) * (H.card : ℝ) / (Fintype.card V : ℝ) := hcodeg ℓ hℓ1 hℓ2 σ hσc
              _ ≤ K * p ^ (ℓ - 1) * ((HU.card : ℝ) / η) / (U.card : ℝ) :=
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hH_le_HU (by positivity)) hN_pos.le).trans
                    (div_le_div_of_nonneg_left (by positivity) hU_pos hU_le_N)
              _ = (K / η) * p ^ (ℓ - 1) * (HU.card : ℝ) / (U.card : ℝ) := by ring
          have hHU_I : ((inducedSubhypergraph HU I).card : ℝ) ≤
              (δ / η) * p ^ r * (HU.card : ℝ) :=
            ((Nat.cast_le (α := ℝ).mpr (Multiset.card_le_card
              (inducedSubhypergraph_mono (inducedSubhypergraph_le H U) I))).trans hI_edge).trans
              ((mul_le_mul_of_nonneg_left hH_le_HU (by positivity)).trans_eq (by ring))
          obtain ⟨hU1_sub, hT1_sub, hU1_card, hT1_card, hstep_loss⟩ :=
            shrinkRound_spec r hr HU U (K / η) p I (δ / η) hKout hp0 hp1 hU_min
              hHU_ne hHU_unif hHU_codeg (by positivity) hHU_I
          set stepRes := shrinkRound r HU U (K / η) p I
          obtain ⟨hU2_sub, hT2_sub, hterm, hT2_card, hrec_loss⟩ :=
            ih stepRes.1 (Tacc ∪ stepRes.2) (Finset.union_subset hTacc hT1_sub)
          refine ⟨hU2_sub.trans hU1_sub, hT2_sub, ?_, ?_, ?_⟩
          · rcases hterm with hdone | hpow
            · exact Or.inl hdone
            · right
              exact hpow.trans <| (mul_le_mul_of_nonneg_left hU1_card
                (pow_nonneg h1c_nn m)).trans_eq (by rw [pow_succ]; ring)
          · have hunion : ((Tacc ∪ stepRes.2).card : ℝ) ≤
                (Tacc.card : ℝ) + (stepRes.2.card : ℝ) := by
              exact_mod_cast Finset.card_union_le Tacc stepRes.2
            have hT1_N : (stepRes.2.card : ℝ) ≤
                shrinkFingerConst r (K / η) * p * (Fintype.card V : ℝ) := by
              have := shrinkFingerConst_nonneg r hKout
              exact hT1_card.trans (mul_le_mul_of_nonneg_left hU_le_N (by positivity))
            push_cast; linarith
          · have hloss_split :
                (I ∩ U) \ (containerLoop r H K η p I m stepRes.1 (Tacc ∪ stepRes.2)).1 ⊆
                  ((I ∩ U) \ stepRes.1) ∪
                    ((I ∩ stepRes.1) \
                      (containerLoop r H K η p I m stepRes.1 (Tacc ∪ stepRes.2)).1) := by
              intro x hx
              rw [Finset.mem_sdiff, Finset.mem_inter] at hx
              rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_inter,
                Finset.mem_inter]
              exact if hx1 : x ∈ stepRes.1 then Or.inr ⟨⟨hx.1.1, hx1⟩, hx.2⟩
                else Or.inl ⟨⟨hx.1.1, hx.1.2⟩, hx1⟩
            have hloss_card :
                (((I ∩ U) \
                  (containerLoop r H K η p I m stepRes.1 (Tacc ∪ stepRes.2)).1).card : ℝ) ≤
                  (((I ∩ U) \ stepRes.1).card : ℝ) +
                  (((I ∩ stepRes.1) \
                    (containerLoop r H K η p I m stepRes.1 (Tacc ∪ stepRes.2)).1).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hloss_split).trans (Finset.card_union_le _ _)
            have hstep_loss_N : (((I ∩ U) \ stepRes.1).card : ℝ) ≤
                (shrinkLossConst r (K / η) / η) * δ * p * (Fintype.card V : ℝ) := by
              have := shrinkLossConst_pos r hKout
              exact (hstep_loss.trans_eq (by ring)).trans
                (mul_le_mul_of_nonneg_left hU_le_N (by positivity))
            push_cast; linarith
    obtain ⟨_, hT_sub, hterm, hT_card, hloss⟩ := hloop_ind M' Finset.univ ∅ (Finset.empty_subset I)
    set res := containerLoop r H K η p I M' Finset.univ ∅
    have hdone : ((inducedSubhypergraph H res.1).card : ℝ) ≤ η * (H.card : ℝ) := by
      rcases hterm with hle | hpow
      · exact hle
      · by_contra! hgt
        have hgt_U := hU_large res.1 hgt
        rw [Finset.card_univ] at hpow
        have := hpow.trans (mul_le_mul_of_nonneg_right hM'_pow hN_pos.le)
        linarith
    have hreplay := containerLoop_replay r H K η p M' Finset.univ ∅ Finset.Subset.rfl hT_sub
    have hCT_eq : C res.2 = res.1 := by
      dsimp only [C]
      rw [hreplay]
      split_ifs with h
      · rfl
      · exact (h hdone).elim
    refine ⟨res.2, hT_sub, ?_, ?_⟩
    · rw [Finset.card_empty, Nat.cast_zero, zero_add] at hT_card
      dsimp only [C_T]; nlinarith [mul_pos hp0 hN_pos, hM'_pos]
    · rw [hCT_eq]; simpa [Finset.inter_univ] using hloss

end ContainerTheorem

end PaperLib.Hypergraph
