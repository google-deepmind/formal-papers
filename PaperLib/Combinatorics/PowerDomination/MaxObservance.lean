module

public import PaperLib.Combinatorics.PowerDomination.Basic

/-!
# Maximum Power-Domination Observance and Finite Bridges

Reusable extensions of `PaperLib.Combinatorics.PowerDomination.Basic` providing finite
power-domination decidability, stalled closed-neighborhood characterization, finset attainment of
$\gamma_P(G)$, and maximum observability $\mathrm{maxobs}(G; k)$ under fixed-size sensor budgets.

## Main declarations

- **Finite & stalled-closure bridges**: `SimpleGraph.powerDomClosure_of_zeroForcingStep_eq`,
  `SimpleGraph.isPowerDominatingSet_coe_iff_iterate`,
  `SimpleGraph.PowerDomination.instDecidableIsPowerDominatingSetCoe`,
  `SimpleGraph.exists_isPowerDominatingSet_finset_card_eq`,
  `SimpleGraph.powerDomNumber_le_card_of_isPowerDominatingSet`.
- **Maximum observance**: `SimpleGraph.powerDomMaxObs`, `SimpleGraph.powerDomMaxObs_def`,
  `SimpleGraph.powerDomMaxObs_zero`, `SimpleGraph.powerDomMaxObs_le_natCard`,
  `SimpleGraph.ncard_powerDomClosure_le_powerDomMaxObs`,
  `SimpleGraph.exists_finset_card_eq_powerDomMaxObs`, `SimpleGraph.powerDomMaxObs_mono`,
  `SimpleGraph.powerDomMaxObs_eq_natCard_of_powerDomNumber_le`,
  `SimpleGraph.powerDomMaxObs_lt_natCard_of_lt_powerDomNumber`,
  `SimpleGraph.powerDomMaxObs_lt_succ`, `SimpleGraph.powerDomMaxObs_strictMono`,
  `SimpleGraph.Iso.powerDomMaxObs_eq`.

## References

* Beth Bjorkman, Sean English, Johnathan Koch, *Cost-Benefit Analysis for PMU Placement in Power
  Grids*, arXiv:2601.19775 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Finite and Stalled-Closure Power Domination Bridges -/

section Bridges

variable {V : Type*}

/-- If one zero-forcing step fixes the closed neighborhood `G.setClosedNeighborSet S`, then
the power domination closure equals `G.setClosedNeighborSet S`. -/
lemma powerDomClosure_of_zeroForcingStep_eq {G : SimpleGraph V} {S : Set V}
    (hS : G.zeroForcingStep (G.setClosedNeighborSet S) = G.setClosedNeighborSet S) :
    G.powerDomClosure S = G.setClosedNeighborSet S :=
  (G.powerDomClosure_subset_of_zeroForcingStep_eq Set.Subset.rfl hS).antisymm
    (G.setClosedNeighborSet_subset_powerDomClosure S)

private lemma coe_finClosedNeighbor [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ((Finset.univ.filter fun u ↦ u ∈ S ∨ ∃ v ∈ S, G.Adj v u : Finset V) : Set V) =
      G.setClosedNeighborSet (S : Set V) := by
  ext u; simp [mem_setClosedNeighborSet]

private lemma coe_finZeroForcingStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    ((B ∪ Finset.univ.filter fun v ↦
        ∃ u ∈ B, v ∉ B ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ B → w = v : Finset V) : Set V) =
      G.zeroForcingStep (B : Set V) := by
  ext v; simp [mem_zeroForcingStep, zeroForces_iff]

private lemma coe_finZeroForcingStep_iterate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) :
    ∀ n : ℕ, (((fun C : Finset V ↦ C ∪ Finset.univ.filter fun v ↦
        ∃ u ∈ C, v ∉ C ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ C → w = v)^[n] B : Finset V) :
        Set V) = (G.zeroForcingStep)^[n] (B : Set V)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_finZeroForcingStep, coe_finZeroForcingStep_iterate G B n]

/-- Finite iterative characterization of power domination for `Finset V`. -/
theorem isPowerDominatingSet_coe_iff_iterate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.IsPowerDominatingSet (S : Set V) ↔
      ((fun C : Finset V ↦ C ∪ Finset.univ.filter fun v ↦
          ∃ u ∈ C, v ∉ C ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ C → w = v)^[Fintype.card V]
        (Finset.univ.filter fun u ↦ u ∈ S ∨ ∃ v ∈ S, G.Adj v u)) = Finset.univ := by
  rw [isPowerDominatingSet_iff, ← G.powerDomStep_iterate_natCard_eq_powerDomClosure (S : Set V),
    powerDomStep_def, Nat.card_eq_fintype_card, ← coe_finClosedNeighbor G S,
    ← coe_finZeroForcingStep_iterate, ← Finset.coe_univ, Finset.coe_inj]

namespace PowerDomination

/-- Computable decidability of power domination for finite decidable graphs and finsets, scoped
under `SimpleGraph.PowerDomination`. -/
scoped instance instDecidableIsPowerDominatingSetCoe
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (G.IsPowerDominatingSet (S : Set V)) :=
  decidable_of_iff' _ (isPowerDominatingSet_coe_iff_iterate G S)

end PowerDomination

/-- Every finite graph admits a power dominating finset attaining `G.powerDomNumber`. -/
theorem exists_isPowerDominatingSet_finset_card_eq [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsPowerDominatingSet (S : Set V) ∧ S.card = G.powerDomNumber := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨S, hS, hcard⟩ := G.exists_isPowerDominatingSet_ncard_eq
  exact ⟨S.toFinset, by simpa [Set.coe_toFinset] using hS,
    by rw [← Set.ncard_coe_finset, Set.coe_toFinset, hcard]⟩

/-- The power domination number never exceeds the cardinality of any power dominating finset. -/
lemma powerDomNumber_le_card_of_isPowerDominatingSet {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsPowerDominatingSet (S : Set V)) : G.powerDomNumber ≤ S.card := by
  simpa [Set.ncard_coe_finset] using G.powerDomNumber_le_of_isPowerDominatingSet hS

end Bridges

/-! ### 2. Maximum Power-Domination Observance -/

section MaxObservance

variable {V W : Type*}

/-- The **maximum observance** $\mathrm{maxObs}(G; k)$ of `G` with `k` sensors: the maximum
cardinality of `G.powerDomClosure S` over all `k`-element vertex finsets `S`. -/
noncomputable def powerDomMaxObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = m}

/-- Definitional expansion of `SimpleGraph.powerDomMaxObs`. -/
theorem powerDomMaxObs_def (G : SimpleGraph V) (k : ℕ) :
    G.powerDomMaxObs k =
      sSup {m : ℕ | ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = m} := by
  rfl

/-- With zero sensors, maximum observability is `0`. -/
@[simp]
lemma powerDomMaxObs_zero (G : SimpleGraph V) : G.powerDomMaxObs 0 = 0 := by
  rw [powerDomMaxObs_def]
  have hset : {m : ℕ | ∃ S : Finset V, S.card = 0 ∧
      (G.powerDomClosure (S : Set V)).ncard = m} = {0} := by
    ext m; simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨S, hS, hm⟩ ↦ by subst hS; simpa using hm.symm, fun hm ↦ ⟨∅, rfl, by simp [hm]⟩⟩
  rw [hset, csSup_singleton]

private lemma bddAbove_powerDomMaxObs [Finite V] (G : SimpleGraph V) (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = m} :=
  ⟨Nat.card V, fun _ ⟨_, _, hm⟩ ↦
    hm ▸ (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ V)⟩

/-- Maximum observability on a finite graph never exceeds `Nat.card V`. -/
lemma powerDomMaxObs_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.powerDomMaxObs k ≤ Nat.card V := by
  classical
  by_cases hk : ∃ S : Finset V, S.card = k
  · obtain ⟨S, hS⟩ := hk; rw [powerDomMaxObs_def]
    exact csSup_le ⟨_, S, hS, rfl⟩ fun _ ⟨_, _, hm⟩ ↦
      hm ▸ (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq (Set.ncard_univ V)
  · have hemp : {m : ℕ | ∃ S : Finset V, S.card = k ∧
        (G.powerDomClosure (S : Set V)).ncard = m} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, hS, _⟩ ↦ hk ⟨S, hS⟩
    rw [powerDomMaxObs_def, hemp, sSup_empty]; exact Nat.zero_le _

/-- Every finset `S` observes at most `G.powerDomMaxObs S.card` vertices. -/
lemma ncard_powerDomClosure_le_powerDomMaxObs [Finite V] (G : SimpleGraph V) (S : Finset V) :
    (G.powerDomClosure (S : Set V)).ncard ≤ G.powerDomMaxObs S.card := by
  rw [powerDomMaxObs_def]
  exact le_csSup (G.bddAbove_powerDomMaxObs S.card) ⟨S, rfl, rfl⟩

/-- For every `k ≤ Nat.card V` in a finite graph, some `k`-element finset attains
`SimpleGraph.powerDomMaxObs`. -/
theorem exists_finset_card_eq_powerDomMaxObs [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Nat.card V) :
    ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = G.powerDomMaxObs k := by
  classical
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ] at hk
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq hk
  rw [powerDomMaxObs_def]
  exact Nat.sSup_mem
    (s := {m : ℕ | ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = m})
    ⟨(G.powerDomClosure (S₀ : Set V)).ncard, S₀, hS₀, rfl⟩
    (G.bddAbove_powerDomMaxObs k)

private lemma exists_superset_card_eq [Finite V] (S : Finset V) {k : ℕ} (hSk : S.card ≤ k)
    (hk : k ≤ Nat.card V) : ∃ U : Finset V, S ⊆ U ∧ U.card = k := by
  classical
  let _ := Fintype.ofFinite V
  have hrest : k - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      ← Nat.card_eq_fintype_card]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrest
  refine ⟨S ∪ T, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hxS hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS), hTcard]; omega

/-- Maximum observability is monotone in `k` up to `Nat.card V`. -/
theorem powerDomMaxObs_mono [Finite V] (G : SimpleGraph V) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ Nat.card V) : G.powerDomMaxObs i ≤ G.powerDomMaxObs j := by
  obtain ⟨S, hSi, hSobs⟩ := G.exists_finset_card_eq_powerDomMaxObs (hij.trans hj)
  obtain ⟨U, hSU, hUcard⟩ := exists_superset_card_eq S (hSi.symm ▸ hij) hj
  calc
    G.powerDomMaxObs i = (G.powerDomClosure (S : Set V)).ncard := hSobs.symm
    _ ≤ (G.powerDomClosure (U : Set V)).ncard :=
      Set.ncard_le_ncard (powerDomClosure_mono (Finset.coe_subset.mpr hSU)) (Set.toFinite _)
    _ ≤ G.powerDomMaxObs j :=
      hUcard ▸ G.ncard_powerDomClosure_le_powerDomMaxObs U

/-- Once `k ≥ γ_P(G)` (and `k ≤ Nat.card V`), maximum observability equals `Nat.card V`. -/
theorem powerDomMaxObs_eq_natCard_of_powerDomNumber_le [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk₁ : G.powerDomNumber ≤ k) (hk₂ : k ≤ Nat.card V) :
    G.powerDomMaxObs k = Nat.card V := by
  refine le_antisymm (G.powerDomMaxObs_le_natCard k) ?_
  obtain ⟨S₀, hS₀, hcard₀⟩ := G.exists_isPowerDominatingSet_finset_card_eq
  obtain ⟨U, hSU, hUcard⟩ := exists_superset_card_eq S₀ (hcard₀.symm ▸ hk₁) hk₂
  have hobs : (G.powerDomClosure (U : Set V)).ncard = Nat.card V := by
    rw [(G.isPowerDominatingSet_iff _).mp (hS₀.mono (Finset.coe_subset.mpr hSU)), Set.ncard_univ]
  exact hobs ▸ hUcard ▸ G.ncard_powerDomClosure_le_powerDomMaxObs U

/-- Below `γ_P(G)`, no sensor placement observes the entire graph. -/
theorem powerDomMaxObs_lt_natCard_of_lt_powerDomNumber [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.powerDomNumber) : G.powerDomMaxObs k < Nat.card V := by
  obtain ⟨S, hScard, hSobs⟩ :=
    G.exists_finset_card_eq_powerDomMaxObs (hk.le.trans G.powerDomNumber_le_natCard)
  have hnot : ¬ G.IsPowerDominatingSet (S : Set V) := fun hpds ↦
    Nat.not_lt_of_ge (G.powerDomNumber_le_card_of_isPowerDominatingSet hpds) (hScard ▸ hk)
  simpa [hSobs, Set.ncard_univ] using Set.ncard_lt_ncard
    ((Set.subset_univ _).ssubset_of_ne ((G.isPowerDominatingSet_iff _).not.mp hnot))
    Set.finite_univ

/-- Adding one sensor strictly increases maximum observability below `γ_P(G)`. -/
theorem powerDomMaxObs_lt_succ [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < G.powerDomNumber) : G.powerDomMaxObs k < G.powerDomMaxObs (k + 1) := by
  classical
  obtain ⟨S, hScard, hSobs⟩ :=
    G.exists_finset_card_eq_powerDomMaxObs (hk.le.trans G.powerDomNumber_le_natCard)
  have hnot : ¬ G.IsPowerDominatingSet (S : Set V) := fun hpds ↦
    Nat.not_lt_of_ge (G.powerDomNumber_le_card_of_isPowerDominatingSet hpds) (hScard ▸ hk)
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr ((G.isPowerDominatingSet_iff _).not.mp hnot)
  have hvS : v ∉ S := fun h ↦ hv (G.subset_powerDomClosure _ h)
  have hcard1 : (insert v S).card = k + 1 := by rw [Finset.card_insert_of_notMem hvS, hScard]
  have hss : G.powerDomClosure (S : Set V) ⊂
      G.powerDomClosure ((insert v S : Finset V) : Set V) :=
    (powerDomClosure_mono (by simp)).ssubset_of_ne fun heq ↦
      hv (heq ▸ G.subset_powerDomClosure _ (by simp))
  have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
  rw [hSobs] at hlt
  exact hlt.trans_le (hcard1 ▸ G.ncard_powerDomClosure_le_powerDomMaxObs _)

/-- Maximum observability is strictly increasing up to `γ_P(G)`. -/
theorem powerDomMaxObs_strictMono [Finite V] (G : SimpleGraph V) {i j : ℕ} (hij : i < j)
    (hj : j ≤ G.powerDomNumber) : G.powerDomMaxObs i < G.powerDomMaxObs j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact G.powerDomMaxObs_lt_succ (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := G.powerDomMaxObs_lt_succ (k := i + d + 1) (by omega)
    rw [← Nat.add_assoc i d 1]; exact h1.trans h2

private lemma powerDomMaxObs_set_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) :
    {m : ℕ | ∃ S : Finset V, S.card = k ∧ (G.powerDomClosure (S : Set V)).ncard = m} =
      {m : ℕ | ∃ T : Finset W, T.card = k ∧ (H.powerDomClosure (T : Set W)).ncard = m} := by
  ext m
  refine ⟨fun ⟨S, hSk, hm⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, by simpa using hSk, ?_⟩,
    fun ⟨T, hTk, hm⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, by simpa using hTk, ?_⟩⟩
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    rw [show (⇑e.toEquiv '' (S : Set V)) = e '' (S : Set V) from rfl,
      ← e.powerDomClosure (S : Set V), Set.ncard_image_of_injective _ e.injective, hm]
  · simp only [Finset.coe_map, Equiv.coe_toEmbedding]
    rw [show (⇑e.symm.toEquiv '' (T : Set W)) = e.symm '' (T : Set W) from rfl,
      ← e.symm.powerDomClosure (T : Set W), Set.ncard_image_of_injective _ e.symm.injective, hm]

/-- Graph isomorphisms preserve maximum observability. -/
theorem Iso.powerDomMaxObs_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.powerDomMaxObs k = H.powerDomMaxObs k := by
  rw [powerDomMaxObs_def, powerDomMaxObs_def, powerDomMaxObs_set_eq_of_iso e k]

end MaxObservance

end SimpleGraph
