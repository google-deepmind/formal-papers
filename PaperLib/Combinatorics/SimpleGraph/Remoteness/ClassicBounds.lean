/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.Basic

/-!
# Classic Distance-Remoteness Bounds for Simple Graphs and Digraphs

This module establishes the three classical upper bounds on vertex transmission and distance
remoteness for finite connected simple graphs and strongly connected directed graphs, together with
their equality characterizations and concrete non-vacuity and sharpness witnesses:

1. **Zelinka (1968) / Aouchiche–Hansen (2011) (`SimpleGraph`)**:
   Every connected finite simple graph `G` on `n` vertices satisfies
   `2 * G.transmission v ≤ n * (n - 1)` for every vertex `v`, and when `Nontrivial V`,
   `G.remoteness ≤ n / 2` with equality if and only if `G` is isomorphic to `pathGraph n`.
2. **Entringer–Jackson–Snyder (1976) (`SimpleGraph`)**:
   Every connected finite simple graph `G` on `n` vertices satisfies
   `G.transmission v ≤ (n - 1) + Gᶜ.edgeFinset.card` for every vertex `v`, yielding
   `G.remoteness ≤ (n + 2) / 2 - m / (n - 1)` whenever `Nontrivial V` and `m ≤ G.edgeFinset.card`.
3. **Ai–Gerke–Gutin–Mafunda (2021) (`Digraph`)**:
   Every strongly connected finite digraph `D` on `n` vertices satisfies
   `2 * D.outTransmission u ≤ n * (n - 1)` for every vertex `u`, and when `Nontrivial V`,
   `D.distRemoteness ≤ n / 2` with equality if and only if `D` admits a spanning directed path
   `v₀ → v₁ → ⋯ → v_{n-1}` having no forward shortcut arc `vᵢ → vⱼ` (`i + 1 < j`).
4. **Sharpness and non-vacuity witnesses**:
   Strict inequality and non-pathness of `cycleGraph 4` in Zelinka's bound, tightness of
   Entringer–Jackson–Snyder on `pathGraph 4` versus strict inequality on `cycleGraph 4`, and
   equality (`directedCycle 3`, and `directedCycle 3` plus backward chord `0 → 2`) versus strict
   inequality (`(⊤ : SimpleGraph (Fin 3)).toDigraph`) in Ai–Gerke–Gutin–Mafunda.

## Main declarations

- **Zelinka / Aouchiche–Hansen (`SimpleGraph`)**:
  `SimpleGraph.Connected.two_mul_transmission_le_mul_sub_one`,
  `SimpleGraph.Connected.remoteness_le_half_card`,
  `SimpleGraph.Connected.remoteness_eq_half_card_iff`.
- **Entringer–Jackson–Snyder (`SimpleGraph`)**:
  `SimpleGraph.Connected.transmission_le_card_sub_one_add_card_compl_edgeFinset`,
  `SimpleGraph.Connected.remoteness_le_entringer_jackson_snyder_card`,
  `SimpleGraph.Connected.remoteness_le_entringer_jackson_snyder`.
- **Ai–Gerke–Gutin–Mafunda (`Digraph`)**:
  `Digraph.IsStronglyConnected.two_mul_outTransmission_le_mul_sub_one`,
  `Digraph.IsStronglyConnected.distRemoteness_le_half_card`,
  `Digraph.IsStronglyConnected.distRemoteness_eq_half_card_iff`.
- **Concrete sharpness and non-vacuity witnesses**:
  `SimpleGraph.cycleGraph_four_zelinka_witness`,
  `SimpleGraph.entringer_jackson_snyder_fin_four_witness`,
  `Digraph.directedCycle_fin_three_half_card_witness`,
  `Digraph.directedCycle_fin_three_chord_half_card_witness`,
  `Digraph.complete_simpleGraph_toDigraph_fin_three_strict_witness`.

## References

* Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu, *Remoteness of graphs with given size and
  connectivity constraints*, arXiv:2405.15058 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma two_mul_sum_range_succ_eq (e : ℕ) :
    2 * ∑ i ∈ Finset.range (e + 1), i = e * (e + 1) := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma two_mul_sum_layer_bound {e n : ℕ} {L : ℕ → ℕ}
    (hpos : ∀ i ∈ Finset.range (e + 1), 1 ≤ L i)
    (hsum : ∑ i ∈ Finset.range (e + 1), L i = n) :
    e + 1 ≤ n ∧
      2 * (∑ i ∈ Finset.range (e + 1), i * L i) + (n - 1 - e) * (n - e) ≤ n * (n - 1) := by
  have hle_n : e + 1 ≤ n := by
    calc
      e + 1 = ∑ _i ∈ Finset.range (e + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (e + 1), L i := Finset.sum_le_sum hpos
      _ = n := hsum
  refine ⟨hle_n, ?_⟩
  let k : ℕ := n - 1 - e
  have hn_eq : n = e + 1 + k := by omega
  have hsub1 : n - 1 = e + k := by omega
  have hsub_e : n - e = k + 1 := by omega
  have hexcess_sum : ∑ i ∈ Finset.range (e + 1), (L i - 1) = k := by
    have hadd : (∑ i ∈ Finset.range (e + 1), (L i - 1)) + (e + 1) = n := by
      calc
        (∑ i ∈ Finset.range (e + 1), (L i - 1)) + (e + 1)
            = ∑ i ∈ Finset.range (e + 1), ((L i - 1) + 1) := by
              simp [Finset.sum_add_distrib]
        _ = ∑ i ∈ Finset.range (e + 1), L i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi_pos : 1 ≤ L i := hpos i hi
              omega
        _ = n := hsum
    omega
  have hweighted :
      ∑ i ∈ Finset.range (e + 1), i * L i =
        (∑ i ∈ Finset.range (e + 1), i * (L i - 1)) + ∑ i ∈ Finset.range (e + 1), i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_pos : 1 ≤ L i := hpos i hi
    calc
      i * L i = i * ((L i - 1) + 1) := by rw [Nat.sub_add_cancel hi_pos]
      _ = i * (L i - 1) + i := by ring
  have hweighted_le : ∑ i ∈ Finset.range (e + 1), i * (L i - 1) ≤ e * k := by
    calc
      ∑ i ∈ Finset.range (e + 1), i * (L i - 1)
          ≤ ∑ i ∈ Finset.range (e + 1), e * (L i - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = e * ∑ i ∈ Finset.range (e + 1), (L i - 1) := (Finset.mul_sum _ _ _).symm
      _ = e * k := by rw [hexcess_sum]
  have hbound :
      2 * (∑ i ∈ Finset.range (e + 1), i * L i) ≤ 2 * (e * k) + e * (e + 1) := by
    rw [hweighted, mul_add, two_mul_sum_range_succ_eq e]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hweighted_le) _
  have hid : 2 * (e * k) + e * (e + 1) + k * (k + 1) = n * (n - 1) := by
    rw [hsub1, hn_eq]
    ring
  rw [hsub_e]
  calc
    2 * (∑ i ∈ Finset.range (e + 1), i * L i) + (n - 1 - e) * (k + 1)
        ≤ (2 * (e * k) + e * (e + 1)) + k * (k + 1) := Nat.add_le_add_right hbound _
    _ = n * (n - 1) := hid

private lemma layer_bound_of_two_mul_transmission_le_iff {e n T : ℕ}
    (hle_n : e + 1 ≤ n) (hT : 2 * T + (n - 1 - e) * (n - e) ≤ n * (n - 1))
    (heq : 2 * T = n * (n - 1)) : e = n - 1 := by
  have hk0 : (n - 1 - e) * (n - e) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hk0 with h1 | h2
  · omega
  · omega

private lemma sum_fin_val_eq_mul (n : ℕ) : 2 * ∑ j : Fin n, j.val = n * (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j)]
  cases n with
  | zero => simp
  | succ m =>
    simpa [Nat.add_sub_cancel, mul_comm] using two_mul_sum_range_succ_eq m

namespace SimpleGraph

/-! ### 1. Zelinka (1968) and Aouchiche–Hansen (2011) -/

section Zelinka

variable {V : Type*}

private lemma Connected.dist_getVert_of_length_eq_dist {G : SimpleGraph V} (hG : G.Connected)
    {v w : V} {p : G.Walk v w} (hp : p.length = G.dist v w) {i : ℕ} (hi : i ≤ p.length) :
    G.dist v (p.getVert i) = i := by
  have hleft : G.dist v (p.getVert i) ≤ i := by
    have hle := dist_le (p.take i)
    rw [Walk.take_length] at hle
    exact hle.trans (Nat.min_le_left _ _)
  have hright : G.dist (p.getVert i) w ≤ p.length - i := by
    have hle := dist_le (p.drop i)
    rw [Walk.drop_length] at hle
    exact hle
  have htri : p.length ≤ G.dist v (p.getVert i) + G.dist (p.getVert i) w := by
    rw [hp]
    exact hG.dist_triangle
  omega

private lemma Connected.two_mul_transmission_add_sq_le [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    let e := Finset.univ.sup (G.dist v)
    e + 1 ≤ Fintype.card V ∧
      2 * G.transmission v + (Fintype.card V - 1 - e) * (Fintype.card V - e) ≤
        Fintype.card V * (Fintype.card V - 1) := by
  classical
  have : Nonempty V := hG.nonempty
  let e : ℕ := Finset.univ.sup (G.dist v)
  let L : ℕ → ℕ := fun i ↦ (Finset.univ.filter fun w : V ↦ G.dist v w = i).card
  have hmaps : ∀ w ∈ (Finset.univ : Finset V), G.dist v w ∈ Finset.range (e + 1) :=
    fun w _ ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := G.dist v) (Finset.mem_univ w)))
  have hpos : ∀ i ∈ Finset.range (e + 1), 1 ≤ L i := by
    intro i hi
    have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    obtain ⟨wmax, _, hwmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (G.dist v)
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v wmax
    have hip : i ≤ p.length := by rw [hp, ← hwmax]; exact hi_le
    have hmem : p.getVert i ∈ Finset.univ.filter fun w : V ↦ G.dist v w = i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.dist_getVert_of_length_eq_dist hp hip⟩
    exact Finset.card_pos.mpr ⟨p.getVert i, hmem⟩
  have hsum : ∑ i ∈ Finset.range (e + 1), L i = Fintype.card V := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := G.dist v)
      (fun w hw ↦ Finset.mem_coe.mpr (hmaps w hw))).symm
  have htr : G.transmission v = ∑ i ∈ Finset.range (e + 1), i * L i := by
    rw [transmission_def, ← Finset.sum_fiberwise_of_maps_to' hmaps (fun i : ℕ ↦ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  simpa [e, htr] using two_mul_sum_layer_bound hpos hsum

/-- **Zelinka (1968) / Aouchiche–Hansen (2011) transmission bound**: in any connected finite
simple graph `G`, twice the transmission of any vertex `v` is at most `|V| * (|V| - 1)`. -/
theorem Connected.two_mul_transmission_le_mul_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) :
    2 * G.transmission v ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hbound := (hG.two_mul_transmission_add_sq_le v).2
  omega

/-- **Zelinka (1968) / Aouchiche–Hansen (2011) remoteness bound**: every connected finite simple
graph `G` on a nontrivial vertex type satisfies `G.remoteness ≤ |V| / 2`. -/
theorem Connected.remoteness_le_half_card [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : G.remoteness ≤ (Fintype.card V : ℝ) / 2 := by
  rw [remoteness_le_iff]
  intro v
  rw [avgDist_def]
  have hnat : 2 * G.transmission v ≤ Fintype.card V * (Fintype.card V - 1) :=
    hG.two_mul_transmission_le_mul_sub_one v
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hreal :
      2 * (G.transmission v : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast :
        ((2 * G.transmission v : ℕ) : ℝ) ≤
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hcard1, Nat.cast_one] at hcast
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))
  rw [div_le_div_iff₀ hden zero_lt_two]
  linarith

/-- **Zelinka (1968) / Aouchiche–Hansen (2011) equality characterization**: a connected finite
simple graph `G` on a nontrivial vertex type satisfies `G.remoteness = |V| / 2` if and only if
`G` is isomorphic to the path graph `pathGraph |V|`. -/
theorem Connected.remoteness_eq_half_card_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.remoteness = (Fintype.card V : ℝ) / 2 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  constructor
  · intro heq
    obtain ⟨v, hv⟩ := G.exists_transmission_eq_maxTransmission
    have hcard_pos : 1 < Fintype.card V := Fintype.one_lt_card
    have hden_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have h1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hcard_pos
      linarith
    have hmax_real :
        2 * (G.maxTransmission : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      rw [remoteness_def] at heq
      have hmul :
          (G.maxTransmission : ℝ) =
            ((Fintype.card V : ℝ) / 2) * ((Fintype.card V : ℝ) - 1) :=
        (div_eq_iff hden_ne).mp heq
      linarith
    have hmax_nat : 2 * G.maxTransmission = Fintype.card V * (Fintype.card V - 1) := by
      exact_mod_cast (by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hcard_pos.le, Nat.cast_one]
        exact hmax_real :
          ((2 * G.maxTransmission : ℕ) : ℝ) = ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ))
    have htr_eq : 2 * G.transmission v = Fintype.card V * (Fintype.card V - 1) := by
      rw [hv]; exact hmax_nat
    obtain ⟨hle_n, hT⟩ := hG.two_mul_transmission_add_sq_le v
    have he_eq : Finset.univ.sup (G.dist v) = Fintype.card V - 1 :=
      layer_bound_of_two_mul_transmission_le_iff hle_n hT htr_eq
    obtain ⟨wmax, -, hwmax⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (G.dist v)
    have hdist_wmax : G.dist v wmax = Fintype.card V - 1 := hwmax.symm.trans he_eq
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v wmax
    have hplen : p.length = Fintype.card V - 1 := hp.trans hdist_wmax
    let f : Fin (Fintype.card V) → V := fun i ↦ p.getVert i.val
    have hdist_f : ∀ i : Fin (Fintype.card V), G.dist v (f i) = i.val := fun i ↦
      hG.dist_getVert_of_length_eq_dist hp (by rw [hplen]; exact Nat.le_pred_of_lt i.isLt)
    have hinj : Function.Injective f := fun i j hij ↦ by
      have hd := congrArg (G.dist v) hij
      rw [hdist_f i, hdist_f j] at hd
      exact Fin.ext hd
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    let eqv : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
    refine ⟨RelIso.symm ⟨eqv, ?_⟩⟩
    intro i j
    constructor
    · intro hadj
      have hadj' : G.Adj (f i) (f j) := hadj
      have hne_val : i.val ≠ j.val := fun h ↦ hadj'.ne (congrArg f (Fin.ext h))
      have hdiff := hadj'.diff_dist_adj (u := v)
      rw [hdist_f i, hdist_f j] at hdiff
      rw [pathGraph_adj]
      omega
    · intro hadj
      rcases pathGraph_adj.mp hadj with h1 | h1
      · have hij : i.val < p.length := by rw [hplen]; omega
        have hadj_step : G.Adj (p.getVert i.val) (p.getVert (i.val + 1)) :=
          p.adj_getVert_succ hij
        simpa [eqv, f, h1] using hadj_step
      · have hji : j.val < p.length := by rw [hplen]; omega
        have hadj_step : G.Adj (p.getVert j.val) (p.getVert (j.val + 1)) :=
          p.adj_getVert_succ hji
        simpa [eqv, f, h1] using hadj_step.symm
  · rintro ⟨φ⟩
    rw [φ.remoteness_eq, remoteness_pathGraph (Fintype.card V) Fintype.one_lt_card]

end Zelinka

/-! ### 2. Entringer–Jackson–Snyder (1976) -/

section EntringerJacksonSnyder

variable {V : Type*}

/-- **Entringer–Jackson–Snyder (1976) transmission bound**: in any connected finite simple graph
`G`, every vertex `v` satisfies `G.transmission v ≤ (|V| - 1) + |E(Gᶜ)|`. -/
theorem Connected.transmission_le_card_sub_one_add_card_compl_edgeFinset [Fintype V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj] (hG : G.Connected) (v : V) :
    G.transmission v ≤ (Fintype.card V - 1) + Gᶜ.edgeFinset.card := by
  classical
  have hsum_split :
      G.transmission v = (Fintype.card V - 1) + ∑ w : V, (G.dist v w - 1) := by
    rw [transmission_def]
    have hsplit : ∑ w : V, G.dist v w =
        (∑ _w ∈ Finset.univ.erase v, 1) + ∑ w : V, (G.dist v w - 1) := by
      have h1 : ∀ w : V, G.dist v w = (if w = v then 0 else 1) + (G.dist v w - 1) := by
        intro w
        by_cases hwv : w = v
        · subst hwv; simp
        · have hpos : 1 ≤ G.dist v w := hG.pos_dist_of_ne (Ne.symm hwv)
          simp [hwv]; omega
      calc
        ∑ w : V, G.dist v w = ∑ w : V, ((if w = v then 0 else 1) + (G.dist v w - 1)) :=
          Finset.sum_congr rfl fun w _ ↦ h1 w
        _ = (∑ w : V, if w = v then 0 else 1) + ∑ w : V, (G.dist v w - 1) :=
          Finset.sum_add_distrib
        _ = (∑ _w ∈ Finset.univ.erase v, 1) + ∑ w : V, (G.dist v w - 1) := by
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun w : V ↦ if w = v then 0 else 1)
            (Finset.mem_univ v)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          simp [(Finset.mem_erase.mp hw).1]
    rw [hsplit, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [hsum_split]
  refine Nat.add_le_add_left ?_ _
  let p : ∀ w : V, G.Walk v w := fun w ↦ (hG.exists_walk_length_eq_dist v w).choose
  have hp : ∀ w : V, (p w).length = G.dist v w :=
    fun w ↦ (hG.exists_walk_length_eq_dist v w).choose_spec
  let φ : (Σ w : V, Fin (G.dist v w - 1)) → Gᶜ.edgeFinset := fun ⟨w, k⟩ ↦ by
    have hk : k.val + 2 ≤ G.dist v w := by have := k.isLt; omega
    have hdist_u : G.dist v ((p w).getVert k.val) = k.val :=
      hG.dist_getVert_of_length_eq_dist (hp w) (by rw [hp w]; omega)
    have hne : (p w).getVert k.val ≠ w := fun heq ↦ by
      rw [heq] at hdist_u
      omega
    have hnadj : ¬ G.Adj ((p w).getVert k.val) w := fun hadj ↦ by
      have htri := hG.dist_triangle (u := v) (v := (p w).getVert k.val) (w := w)
      rw [hdist_u, dist_eq_one_iff_adj.mpr hadj] at htri
      omega
    exact ⟨s((p w).getVert k.val, w), mem_edgeFinset.mpr ((compl_adj G _ _).mpr ⟨hne, hnadj⟩)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨w₁, k₁⟩ ⟨w₂, k₂⟩ h
    have heq : s((p w₁).getVert k₁.val, w₁) = s((p w₂).getVert k₂.val, w₂) := congrArg Subtype.val h
    have hk₁ : k₁.val + 2 ≤ G.dist v w₁ := by have := k₁.isLt; omega
    have hk₂ : k₂.val + 2 ≤ G.dist v w₂ := by have := k₂.isLt; omega
    have hd₁ : G.dist v ((p w₁).getVert k₁.val) = k₁.val :=
      hG.dist_getVert_of_length_eq_dist (hp w₁) (by rw [hp w₁]; omega)
    have hd₂ : G.dist v ((p w₂).getVert k₂.val) = k₂.val :=
      hG.dist_getVert_of_length_eq_dist (hp w₂) (by rw [hp w₂]; omega)
    rcases Sym2.eq_iff.mp heq with ⟨hu, hw⟩ | ⟨h12, h21⟩
    · subst hw
      have hk_val : k₁.val = k₂.val := by rw [← hd₁, ← hd₂, hu]
      exact congrArg (Sigma.mk w₁) (Fin.ext hk_val)
    · have hc₁ : G.dist v w₂ = k₁.val := by rw [← h12, hd₁]
      have hc₂ : G.dist v w₁ = k₂.val := by rw [h21, hd₂]
      omega
  calc
    ∑ w : V, (G.dist v w - 1)
        = Fintype.card (Σ w : V, Fin (G.dist v w - 1)) := by
          rw [Fintype.card_sigma]
          simp
    _ ≤ Fintype.card Gᶜ.edgeFinset := Fintype.card_le_of_injective φ hφ_inj
    _ = Gᶜ.edgeFinset.card := Fintype.card_coe _

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring

private lemma card_edgeFinset_add_card_compl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    disjoint_edgeFinset.mpr disjoint_compl_right
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    by_cases hadj : G.Adj u v
    · simp [compl_adj, hadj, hadj.ne]
    · simp [compl_adj, hadj]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

/-- **Entringer–Jackson–Snyder (1976) remoteness bound (graph edge count)**: for any connected
finite simple graph `G` on a nontrivial vertex type,
`G.remoteness ≤ (|V| + 2) / 2 - |E(G)| / (|V| - 1)`. -/
theorem Connected.remoteness_le_entringer_jackson_snyder_card [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.remoteness ≤
      ((Fintype.card V : ℝ) + 2) / 2 - (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hdecCompl : DecidableRel Gᶜ.Adj := Classical.decRel _
  rw [remoteness_le_iff]
  intro v
  rw [avgDist_def]
  have htr : G.transmission v ≤ (Fintype.card V - 1) + Gᶜ.edgeFinset.card :=
    hG.transmission_le_card_sub_one_add_card_compl_edgeFinset v
  have hcomp : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 :=
    @card_edgeFinset_add_card_compl V _ G _ hdecCompl
  have hnat :
      2 * G.transmission v + 2 * G.edgeFinset.card ≤
        (Fintype.card V + 2) * (Fintype.card V - 1) := by
    have hchoose : 2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card =
        Fintype.card V * (Fintype.card V - 1) := by
      have h2 := congrArg (2 * ·) hcomp
      rw [mul_add, two_mul_choose_two] at h2
      exact h2
    have hle2 : 2 * G.transmission v ≤ 2 * (Fintype.card V - 1) + 2 * Gᶜ.edgeFinset.card := by
      omega
    calc
      2 * G.transmission v + 2 * G.edgeFinset.card
          ≤ 2 * (Fintype.card V - 1) + (2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card) := by
            omega
      _ = 2 * (Fintype.card V - 1) + Fintype.card V * (Fintype.card V - 1) := by rw [hchoose]
      _ = (Fintype.card V + 2) * (Fintype.card V - 1) := by ring
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hreal :
      2 * (G.transmission v : ℝ) + 2 * (G.edgeFinset.card : ℝ) ≤
        ((Fintype.card V : ℝ) + 2) * ((Fintype.card V : ℝ) - 1) := by
    have hcast :
        ((2 * G.transmission v + 2 * G.edgeFinset.card : ℕ) : ℝ) ≤
          (((Fintype.card V + 2) * (Fintype.card V - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hcard1, Nat.cast_one] at hcast
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))
  rw [le_sub_iff_add_le, ← add_div, div_le_div_iff₀ hden zero_lt_two]
  linarith

/-- **Entringer–Jackson–Snyder (1976) remoteness bound**: for any connected finite simple graph `G`
on a nontrivial vertex type with at least `m` edges,
`G.remoteness ≤ (|V| + 2) / 2 - m / (|V| - 1)`. -/
theorem Connected.remoteness_le_entringer_jackson_snyder [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {m : ℕ}
    (hm : m ≤ G.edgeFinset.card) :
    G.remoteness ≤
      ((Fintype.card V : ℝ) + 2) / 2 - (m : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hcard : G.remoteness ≤
      ((Fintype.card V : ℝ) + 2) / 2 - (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    hG.remoteness_le_entringer_jackson_snyder_card
  have hden : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := V))
  have hdiv : (m : ℝ) / ((Fintype.card V : ℝ) - 1) ≤
      (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) hden
  linarith

end EntringerJacksonSnyder

end SimpleGraph

namespace Digraph

/-! ### 3. Ai–Gerke–Gutin–Mafunda (2021) -/

section AiGerkeGutinMafunda

variable {V : Type*}

private lemma IsStronglyConnected.two_mul_outTransmission_add_sq_le [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) :
    D.ecc u + 1 ≤ Fintype.card V ∧
      2 * D.outTransmission u + (Fintype.card V - 1 - D.ecc u) * (Fintype.card V - D.ecc u) ≤
        Fintype.card V * (Fintype.card V - 1) := by
  classical
  let e : ℕ := D.ecc u
  let L : ℕ → ℕ := fun i ↦ (D.distLayer u i).ncard
  have hpos : ∀ i ∈ Finset.range (e + 1), 1 ≤ L i := fun i hi ↦
    (Set.ncard_pos (Set.toFinite _)).mpr
      (hD.distLayer_nonempty_of_le_ecc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have hsum : ∑ i ∈ Finset.range (e + 1), L i = Fintype.card V :=
    hD.sum_ncard_distLayer_eq_card u
  have hmaps : ∀ w ∈ (Finset.univ : Finset V), D.dist u w ∈ Finset.range (e + 1) := fun w _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hD.dist_le_ecc u w))
  have htr : D.outTransmission u = ∑ i ∈ Finset.range (e + 1), i * L i := by
    rw [outTransmission_def, ← Finset.sum_fiberwise_of_maps_to' hmaps (fun i : ℕ ↦ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilter :
        Finset.univ.filter (fun w : V ↦ D.dist u w = i) = (D.distLayer u i).toFinset := by
      ext w
      simp [hD.mem_distLayer_iff_dist]
    rw [Finset.sum_const, smul_eq_mul, hfilter, ← Set.ncard_eq_toFinset_card', mul_comm]
  simpa [e, htr] using two_mul_sum_layer_bound hpos hsum

/-- **Ai–Gerke–Gutin–Mafunda (2021) directed transmission bound**: in any strongly connected finite
digraph `D`, twice the out-transmission of any vertex `u` is at most `|V| * (|V| - 1)`. -/
theorem IsStronglyConnected.two_mul_outTransmission_le_mul_sub_one [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (u : V) :
    2 * D.outTransmission u ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hbound := (hD.two_mul_outTransmission_add_sq_le u).2
  omega

/-- **Ai–Gerke–Gutin–Mafunda (2021) directed remoteness bound**: every strongly connected finite
digraph `D` on a nontrivial vertex type satisfies `D.distRemoteness ≤ |V| / 2`. -/
theorem IsStronglyConnected.distRemoteness_le_half_card [Fintype V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.distRemoteness ≤ (Fintype.card V : ℝ) / 2 := by
  rw [distRemoteness_le_iff]
  intro u
  rw [vertexAvgDist_def]
  have hnat : 2 * D.outTransmission u ≤ Fintype.card V * (Fintype.card V - 1) :=
    hD.two_mul_outTransmission_le_mul_sub_one u
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hreal :
      2 * (D.outTransmission u : ℝ) ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hcast :
        ((2 * D.outTransmission u : ℕ) : ℝ) ≤
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hcard1, Nat.cast_one] at hcast
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))
  rw [div_le_div_iff₀ hden zero_lt_two]
  linarith

private lemma quiver_path_split_length {W : Type*} [Quiver W] {u w : W} (p : Quiver.Path u w)
    {i : ℕ} (hi : i < p.vertices.length) :
    ∃ (x : W) (p₁ : Quiver.Path u x) (p₂ : Quiver.Path x w),
      p.length = p₁.length + p₂.length ∧ p₁.length = i ∧ x = p.vertices[i]'hi := by
  obtain ⟨x, p₁, p₂, hcomp, hp₁_len, hx⟩ := p.exists_eq_comp_and_length_eq_of_lt_length i hi
  exact ⟨x, p₁, p₂, by rw [hcomp, Quiver.Path.length_comp], hp₁_len, hx⟩

private lemma quiver_path_index_le_add_length {W : Type*} [Quiver W] {n : ℕ} (v : Fin n ≃ W)
    (hstep : ∀ x y : W, Nonempty (x ⟶ y) → (v.symm y).val ≤ (v.symm x).val + 1)
    {x y : W} (p : Quiver.Path x y) :
    (v.symm y).val ≤ (v.symm x).val + p.length := by
  induction p with
  | nil => simp
  | @cons y z q e ih =>
    have hle := hstep y z ⟨e⟩
    rw [Quiver.Path.length_cons]
    omega

private lemma IsStronglyConnected.dist_vertices_eq_of_length_eq_dist {D : Digraph V}
    (hD : D.IsStronglyConnected) {u w : V} {p : TauCeti.ArrowWalk D.AdjHom u w}
    (hp : p.length = D.dist u w) {i : ℕ} (hi : i < p.vertices.length) :
    D.dist u (p.vertices[i]'hi) = i := by
  obtain ⟨x, p₁, p₂, hlen, hp₁_len, hx⟩ :=
    @quiver_path_split_length V ⟨D.AdjHom⟩ u w p i hi
  rw [← hx]
  have hp₁_eq : TauCeti.ArrowWalk.length p₁ = i := hp₁_len
  have hlen_eq : D.dist u w = i + TauCeti.ArrowWalk.length p₂ := by
    rw [← hp, ← hp₁_eq]
    exact hlen
  have hleft : D.dist u x ≤ i := hp₁_eq ▸ hD.dist_le_length p₁
  have hright : D.dist x w ≤ TauCeti.ArrowWalk.length p₂ := hD.dist_le_length p₂
  have htri : D.dist u w ≤ D.dist u x + D.dist x w := hD.dist_triangle u x w
  omega

private lemma arrowWalk_index_le_add_length {D : Digraph V} {n : ℕ} (v : Fin n ≃ V)
    (hnoshort : ∀ i j : Fin n, i.val + 1 < j.val → ¬ D.Adj (v i) (v j))
    {x y : V} (p : TauCeti.ArrowWalk D.AdjHom x y) :
    (v.symm y).val ≤ (v.symm x).val + p.length := by
  refine @quiver_path_index_le_add_length V ⟨D.AdjHom⟩ n v (fun a b ⟨e⟩ ↦ ?_) x y p
  have hadj : D.Adj (v (v.symm a)) (v (v.symm b)) := by
    simpa [Equiv.apply_symm_apply] using e.down
  exact Nat.le_of_not_lt fun hlt ↦ hnoshort (v.symm a) (v.symm b) hlt hadj

/-- **Ai–Gerke–Gutin–Mafunda (2021) equality characterization**: a strongly connected finite
digraph `D` on a nontrivial vertex type satisfies `D.distRemoteness = |V| / 2` if and only if
its vertices admit a linear ordering `v₀, v₁, ..., v_{n-1}` forming a spanning directed path with
no forward shortcut arcs `vᵢ → vⱼ` (`i + 1 < j`). -/
theorem IsStronglyConnected.distRemoteness_eq_half_card_iff [Fintype V] [Nontrivial V]
    {D : Digraph V} (hD : D.IsStronglyConnected) :
    D.distRemoteness = (Fintype.card V : ℝ) / 2 ↔
      ∃ v : Fin (Fintype.card V) ≃ V,
        (∀ i : Fin (Fintype.card V), (hi : i.val + 1 < Fintype.card V) →
          D.Adj (v i) (v ⟨i.val + 1, hi⟩)) ∧
        (∀ i j : Fin (Fintype.card V), i.val + 1 < j.val → ¬ D.Adj (v i) (v j)) := by
  constructor
  · intro heq
    obtain ⟨u, hu⟩ := D.exists_outTransmission_eq_maxOutTransmission
    have hcard_pos : 1 < Fintype.card V := Fintype.one_lt_card
    have hden_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have h1 : (1 : ℝ) < Fintype.card V := by exact_mod_cast hcard_pos
      linarith
    have hmax_real :
        2 * (D.maxOutTransmission : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      rw [distRemoteness_def] at heq
      have hmul :
          (D.maxOutTransmission : ℝ) =
            ((Fintype.card V : ℝ) / 2) * ((Fintype.card V : ℝ) - 1) :=
        (div_eq_iff hden_ne).mp heq
      linarith
    have hmax_nat : 2 * D.maxOutTransmission = Fintype.card V * (Fintype.card V - 1) := by
      exact_mod_cast (by
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hcard_pos.le, Nat.cast_one]
        exact hmax_real :
          ((2 * D.maxOutTransmission : ℕ) : ℝ) =
            ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ))
    have htr_eq : 2 * D.outTransmission u = Fintype.card V * (Fintype.card V - 1) := by
      rw [hu]; exact hmax_nat
    obtain ⟨hle_n, hT⟩ := hD.two_mul_outTransmission_add_sq_le u
    have hecc_eq : D.ecc u = Fintype.card V - 1 :=
      layer_bound_of_two_mul_transmission_le_iff hle_n hT htr_eq
    obtain ⟨wmax, hwmax⟩ := hD.exists_dist_eq_ecc u
    have hdist_wmax : D.dist u wmax = Fintype.card V - 1 := hwmax.trans hecc_eq
    obtain ⟨p, hp_path, hp_len⟩ := hD.exists_isPath_length_eq_dist u wmax
    have hvlen : p.vertices.length = Fintype.card V := by
      have hv_len : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u wmax p
      omega
    let f : Fin (Fintype.card V) → V := fun i ↦ p.vertices[i.val]'(by omega)
    have hdist_f : ∀ i : Fin (Fintype.card V), D.dist u (f i) = i.val := fun i ↦
      hD.dist_vertices_eq_of_length_eq_dist hp_len (by omega)
    have hinj : Function.Injective f := fun i j hij ↦ by
      have hd := congrArg (D.dist u) hij
      rw [hdist_f i, hdist_f j] at hd
      exact Fin.ext hd
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, Fintype.card_fin _⟩
    let v : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
    refine ⟨v, ?_, ?_⟩
    · intro i hi
      have hchain : p.vertices.IsChain D.Adj := Digraph.isChain_vertices p
      exact (List.isChain_iff_getElem.mp hchain) i.val (by omega)
    · intro i j hij hadj
      have htri := hD.dist_triangle u (v i) (v j)
      have h1 : D.dist (v i) (v j) ≤ 1 := hD.dist_le_of_adj hadj
      have hvi : D.dist u (v i) = i.val := hdist_f i
      have hvj : D.dist u (v j) = j.val := hdist_f j
      omega
  · rintro ⟨v, hforw, hnoshort⟩
    refine le_antisymm hD.distRemoteness_le_half_card ?_
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
    let u₀ : V := v ⟨0, hcard_pos⟩
    have hdist_le : ∀ j : Fin (Fintype.card V), D.dist u₀ (v j) ≤ j.val := by
      intro j
      obtain ⟨k, hk⟩ := j
      induction k with
      | zero => simp [u₀]
      | succ m ih =>
        have hm_lt : m < Fintype.card V := Nat.lt_of_succ_lt hk
        have ih_m := ih hm_lt
        have hstep : D.Adj (v ⟨m, hm_lt⟩) (v ⟨m + 1, hk⟩) := hforw ⟨m, hm_lt⟩ hk
        have htri := hD.dist_triangle u₀ (v ⟨m, hm_lt⟩) (v ⟨m + 1, hk⟩)
        have h1 : D.dist (v ⟨m, hm_lt⟩) (v ⟨m + 1, hk⟩) ≤ 1 := hD.dist_le_of_adj hstep
        dsimp at htri ih_m ⊢
        omega
    have hdist_ge : ∀ j : Fin (Fintype.card V), j.val ≤ D.dist u₀ (v j) := by
      intro j
      obtain ⟨p, _, hp_len⟩ := hD.exists_isPath_length_eq_dist u₀ (v j)
      have hle := arrowWalk_index_le_add_length v hnoshort p
      have hu₀ : (v.symm u₀).val = 0 := by simp [u₀]
      rw [Equiv.symm_apply_apply, hu₀, zero_add, hp_len] at hle
      exact hle
    have hdist_eq : ∀ j : Fin (Fintype.card V), D.dist u₀ (v j) = j.val :=
      fun j ↦ le_antisymm (hdist_le j) (hdist_ge j)
    have htr_u₀ : 2 * D.outTransmission u₀ = Fintype.card V * (Fintype.card V - 1) := by
      rw [outTransmission_def]
      have hsum_eq : ∑ w : V, D.dist u₀ w = ∑ j : Fin (Fintype.card V), j.val := by
        rw [← Fintype.sum_equiv v.symm (fun w ↦ D.dist u₀ w) (fun j ↦ j.val)]
        intro w
        simpa [Equiv.apply_symm_apply] using hdist_eq (v.symm w)
      rw [hsum_eq]
      exact sum_fin_val_eq_mul (Fintype.card V)
    have hmax_ge : Fintype.card V * (Fintype.card V - 1) ≤ 2 * D.maxOutTransmission :=
      htr_u₀ ▸ Nat.mul_le_mul_left 2 (D.outTransmission_le_maxOutTransmission u₀)
    have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hmax_real :
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≤ 2 * (D.maxOutTransmission : ℝ) := by
      have hcast :
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) ≤
            ((2 * D.maxOutTransmission : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmax_ge
      rwa [Nat.cast_mul, Nat.cast_sub hcard1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
    have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))
    rw [distRemoteness_def, div_le_div_iff₀ zero_lt_two hden]
    linarith

end AiGerkeGutinMafunda

end Digraph

/-! ### 4. Concrete Sharpness and Non-Vacuity Witnesses -/

namespace SimpleGraph

section ClassicWitnesses

/-- Sharpness and non-vacuity witness on `Fin 4`: `cycleGraph 4` is connected and satisfies
strict inequality `(cycleGraph 4).remoteness < 4 / 2` in Zelinka's bound, hence is not isomorphic
to `pathGraph 4`. -/
theorem cycleGraph_four_zelinka_witness :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).remoteness < (Fintype.card (Fin 4) : ℝ) / 2 ∧
      ¬ Nonempty (cycleGraph 4 ≃g pathGraph (Fintype.card (Fin 4))) := by
  have hc : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hlt : (cycleGraph 4).remoteness < (Fintype.card (Fin 4) : ℝ) / 2 := by
    rw [remoteness_cycleGraph_four, Fintype.card_fin]
    norm_num
  have hniso : ¬ Nonempty (cycleGraph 4 ≃g pathGraph (Fintype.card (Fin 4))) := by
    rw [← hc.remoteness_eq_half_card_iff]
    exact hlt.ne
  exact ⟨hc, hlt, hniso⟩

/-- Tightness and strictness witness for Entringer–Jackson–Snyder on `Fin 4`: `pathGraph 4`
attains equality `(4 + 2) / 2 - |E(P_4)| / 3 = 2`, whereas `cycleGraph 4` satisfies strict
inequality `4 / 3 < (4 + 2) / 2 - |E(C_4)| / 3`. -/
theorem entringer_jackson_snyder_fin_four_witness :
    ((pathGraph 4).Connected ∧
      (pathGraph 4).remoteness =
        ((Fintype.card (Fin 4) : ℝ) + 2) / 2 -
          ((pathGraph 4).edgeFinset.card : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1)) ∧
    ((cycleGraph 4).Connected ∧
      (cycleGraph 4).remoteness <
        ((Fintype.card (Fin 4) : ℝ) + 2) / 2 -
          ((cycleGraph 4).edgeFinset.card : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1)) := by
  have hp_conn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hc_conn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hp_edges : (pathGraph 4).edgeFinset.card = 3 := by decide
  have hc_edges : (cycleGraph 4).edgeFinset.card = 4 := by decide
  have hp_eq : (pathGraph 4).remoteness =
      ((Fintype.card (Fin 4) : ℝ) + 2) / 2 -
        ((pathGraph 4).edgeFinset.card : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1) := by
    rw [remoteness_pathGraph_four, hp_edges, Fintype.card_fin]
    norm_num
  have hc_lt : (cycleGraph 4).remoteness <
      ((Fintype.card (Fin 4) : ℝ) + 2) / 2 -
        ((cycleGraph 4).edgeFinset.card : ℝ) / ((Fintype.card (Fin 4) : ℝ) - 1) := by
    rw [remoteness_cycleGraph_four, hc_edges, Fintype.card_fin]
    norm_num
  exact ⟨⟨hp_conn, hp_eq⟩, ⟨hc_conn, hc_lt⟩⟩

end ClassicWitnesses

end SimpleGraph

namespace Digraph

section ClassicWitnesses

/-- Equality witness for Ai–Gerke–Gutin–Mafunda on `Fin 3`: `directedCycle 3` is strongly
connected, satisfies `(directedCycle 3).distRemoteness = 3 / 2`, and exhibits the spanning path
ordering without forward shortcuts. -/
theorem directedCycle_fin_three_half_card_witness :
    (directedCycle 3).IsStronglyConnected ∧
      (directedCycle 3).distRemoteness = (Fintype.card (Fin 3) : ℝ) / 2 ∧
      ∃ v : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
        (∀ i : Fin (Fintype.card (Fin 3)), (hi : i.val + 1 < Fintype.card (Fin 3)) →
          (directedCycle 3).Adj (v i) (v ⟨i.val + 1, hi⟩)) ∧
        (∀ i j : Fin (Fintype.card (Fin 3)), i.val + 1 < j.val →
          ¬ (directedCycle 3).Adj (v i) (v j)) := by
  have hsc : (directedCycle 3).IsStronglyConnected :=
    Digraph.isStronglyConnected_iff.mp
      (hasDirectedHamiltonCycle_cycle (n := 3) (by decide)).isStronglyConnected
  have heq : (directedCycle 3).distRemoteness = (Fintype.card (Fin 3) : ℝ) / 2 := by
    rw [distRemoteness_directedCycle_fin_three, Fintype.card_fin]
    norm_num
  exact ⟨hsc, heq, hsc.distRemoteness_eq_half_card_iff.mp heq⟩

/-- Non-cycle equality witness for Ai–Gerke–Gutin–Mafunda on `Fin 3`: adding the single chord
`0 → 2` to `directedCycle 3` preserves `distRemoteness = 3 / 2` because the spanning directed
path `1 → 2 → 0` still has no forward shortcut `1 → 0`. -/
theorem directedCycle_fin_three_chord_half_card_witness :
    let D : Digraph (Fin 3) := directedCycle 3 ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩
    D.IsStronglyConnected ∧ D.distRemoteness = (Fintype.card (Fin 3) : ℝ) / 2 := by
  let D : Digraph (Fin 3) := directedCycle 3 ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩
  have hsc_cyc : (directedCycle 3).IsStronglyConnected :=
    Digraph.isStronglyConnected_iff.mp
      (hasDirectedHamiltonCycle_cycle (n := 3) (by decide)).isStronglyConnected
  have hle : directedCycle 3 ≤ D := le_sup_left
  have hsc : D.IsStronglyConnected := fun x y ↦ by
    induction hsc_cyc x y with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hle h)
  let perm : Fin 3 ≃ Fin 3 :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hforw : ∀ i : Fin (Fintype.card (Fin 3)), (hi : i.val + 1 < Fintype.card (Fin 3)) →
      D.Adj (perm i) (perm ⟨i.val + 1, hi⟩) := by
    intro i hi
    fin_cases i
    · exact Or.inl (by simp only [directedCycle_adj, perm, Equiv.coe_fn_mk]; rfl)
    · exact Or.inl (by simp only [directedCycle_adj, perm, Equiv.coe_fn_mk]; rfl)
    · exfalso; exact absurd hi (by decide)
  have hnoshort : ∀ i j : Fin (Fintype.card (Fin 3)), i.val + 1 < j.val →
      ¬ D.Adj (perm i) (perm j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp only [D, sup_adj, directedCycle_adj, perm, Equiv.coe_fn_mk]; decide)
  have heq : D.distRemoteness = (Fintype.card (Fin 3) : ℝ) / 2 :=
    hsc.distRemoteness_eq_half_card_iff.mpr ⟨perm, hforw, hnoshort⟩
  exact ⟨hsc, heq⟩

/-- Strict-inequality witness for Ai–Gerke–Gutin–Mafunda on `Fin 3`: the bidirected complete
digraph `(⊤ : SimpleGraph (Fin 3)).toDigraph` is strongly connected, satisfies
`distRemoteness < 3 / 2`, and fails the spanning-path no-forward-shortcut condition. -/
theorem complete_simpleGraph_toDigraph_fin_three_strict_witness :
    let D : Digraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toDigraph
    D.IsStronglyConnected ∧ D.distRemoteness < (Fintype.card (Fin 3) : ℝ) / 2 ∧
      ¬ ∃ v : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
        (∀ i : Fin (Fintype.card (Fin 3)), (hi : i.val + 1 < Fintype.card (Fin 3)) →
          D.Adj (v i) (v ⟨i.val + 1, hi⟩)) ∧
        (∀ i j : Fin (Fintype.card (Fin 3)), i.val + 1 < j.val → ¬ D.Adj (v i) (v j)) := by
  let D : Digraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toDigraph
  have hsc : D.IsStronglyConnected := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · exact .single hxy
  have hdist : ∀ u v : Fin 3, D.dist u v = if u = v then 0 else 1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      exact hsc.dist_eq_one_of_adj_of_ne huv huv
  have htr : ∀ u : Fin 3, D.outTransmission u = 2 := fun u ↦ by
    rw [outTransmission_def]
    simp_rw [hdist]
    fin_cases u <;> decide
  have hmax : D.maxOutTransmission = 2 := by
    rw [maxOutTransmission_def]
    refine le_antisymm (Finset.sup_le fun u _ ↦ by rw [htr u]) ?_
    simpa only [htr 0] using Finset.le_sup (f := D.outTransmission) (Finset.mem_univ (0 : Fin 3))
  have hlt : D.distRemoteness < (Fintype.card (Fin 3) : ℝ) / 2 := by
    rw [distRemoteness_def, hmax, Fintype.card_fin]
    norm_num
  have hno :
      ¬ ∃ v : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
        (∀ i : Fin (Fintype.card (Fin 3)), (hi : i.val + 1 < Fintype.card (Fin 3)) →
          D.Adj (v i) (v ⟨i.val + 1, hi⟩)) ∧
        (∀ i j : Fin (Fintype.card (Fin 3)), i.val + 1 < j.val → ¬ D.Adj (v i) (v j)) := by
    rw [← hsc.distRemoteness_eq_half_card_iff]
    exact hlt.ne
  exact ⟨hsc, hlt, hno⟩

end ClassicWitnesses

end Digraph
