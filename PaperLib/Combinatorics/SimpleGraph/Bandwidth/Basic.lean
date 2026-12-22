module

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Data.ENat.Lattice

/-!
# Graph Bandwidth and Effective Minimum Degree

This module develops graph bandwidth and effective minimum degree relative to host graphs and
path-power graphs on `SimpleGraph`:

* `SimpleGraph.HasBandwidthLe`, `SimpleGraph.bandwidth`: linear-ordering dilation bound
  `bw(G) ≤ k`, path-power pullback and `IsContained` characterizations, subgraph and
  isomorphism invariance, and exact evaluations on `⊥`, `pathGraph n`, and `⊤`.
* `SimpleGraph.HasEffectiveMinDegree`, `SimpleGraph.effectiveMinDegree`: `ℓ`-capped minimum
  degree `deg_G(v) ≥ min ℓ (deg_H(v))` relative to a spanning host `H` on a finite vertex set,
  taking values in `ℕ∞` (`effectiveMinDegree H H = ⊤`), with downward closure, monotonicity in
  `G`, antitonicity in `H`, and isomorphism invariance.
* `SimpleGraph.HasBandwidthEffectiveMinDegree`, `SimpleGraph.bandwidthEffectiveMinDegree`:
  existence of a labelling of bandwidth at most `k` achieving effective minimum degree `ℓ`
  relative to `(pathGraph n).graphPower k`, with `bw ≤ k` implication, monotonicity, and
  isomorphism invariance.
* Nontrivial witnesses on `pathGraph 4` evaluating bandwidth and effective minimum degrees.

## References

* Alberto Espuny Díaz, Pranshu Gupta, Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia,
  *Dirac's theorem for graphs of bounded bandwidth*, arXiv:2407.05889 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### Graph Bandwidth -/

/-- A simple graph `G` has *bandwidth at most `k`* if there is a bijection `v : Fin n ≃ V` such
that `|i - j| ≤ k` for every edge `G.Adj (v i) (v j)`. -/
def HasBandwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Fin n ≃ V),
    ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k

/-- Definitional expansion of `SimpleGraph.HasBandwidthLe`. -/
lemma hasBandwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasBandwidthLe k =
      (∃ (n : ℕ) (v : Fin n ≃ V),
        ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k) := rfl

@[grind =]
lemma hasBandwidthLe_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasBandwidthLe k ↔
      ∃ (n : ℕ) (v : Fin n ≃ V),
        ∀ ⦃i j : Fin n⦄, G.Adj (v i) (v j) → Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ k :=
  Iff.rfl

/-- `G` has bandwidth at most `k` if and only if some linear labelling pulls `G` back into
`(pathGraph n).graphPower k`. -/
theorem hasBandwidthLe_iff_exists_comap_le_graphPower {G : SimpleGraph V} {k : ℕ} :
    G.HasBandwidthLe k ↔ ∃ (n : ℕ) (v : Fin n ≃ V), G.comap v ≤ (pathGraph n).graphPower k := by
  refine ⟨fun ⟨n, v, hv⟩ ↦ ⟨n, v, fun i j hij ↦ ?_⟩, fun ⟨n, v, hv⟩ ↦ ⟨n, v, fun i j hij ↦ ?_⟩⟩
  · rw [comap_adj] at hij
    rw [graphPower_pathGraph_adj]
    exact ⟨fun heq ↦ G.ne_of_adj hij (congrArg v heq), hv hij⟩
  · have hadj := hv ((comap_adj).mpr hij)
    rw [graphPower_pathGraph_adj] at hadj
    exact hadj.2

/-- On a finite vertex type `V`, `G` has bandwidth at most `k` if and only if `G` embeds as a
subgraph of `(pathGraph (Fintype.card V)).graphPower k`. -/
theorem hasBandwidthLe_iff_isContained_graphPower [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasBandwidthLe k ↔ G ⊑ (pathGraph (Fintype.card V)).graphPower k := by
  rw [hasBandwidthLe_iff_exists_comap_le_graphPower]
  constructor
  · rintro ⟨n, v, hv⟩
    have hn : Fintype.card V = n := (Fintype.card_congr v).symm.trans (Fintype.card_fin n)
    subst hn
    exact ⟨⟨⟨v.symm, fun h ↦ hv ((comap_adj).mpr (by simpa using h))⟩, v.symm.injective⟩⟩
  · rintro ⟨f⟩
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by simp⟩
    let v : Fin (Fintype.card V) ≃ V := (Equiv.ofBijective f hbij).symm
    refine ⟨Fintype.card V, v, fun i j hij ↦ ?_⟩
    rw [comap_adj] at hij
    have hmem : ((pathGraph (Fintype.card V)).graphPower k).Adj (f (v i)) (f (v j)) :=
      f.toHom.map_adj hij
    have hf_v : ∀ x, f (v x) = x := (Equiv.ofBijective f hbij).apply_symm_apply
    rwa [hf_v i, hf_v j] at hmem

/-- Monotonicity of `HasBandwidthLe` with respect to the bound `k`. -/
theorem HasBandwidthLe.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : G.HasBandwidthLe k₁) : G.HasBandwidthLe k₂ :=
  let ⟨n, v, hv⟩ := h; ⟨n, v, fun _ _ hij ↦ (hv hij).trans hk⟩

/-- Antitonicity of `HasBandwidthLe` under spanning subgraphs. -/
theorem HasBandwidthLe.anti_left {G G' : SimpleGraph V} {k : ℕ} (hGG' : G ≤ G')
    (h : G'.HasBandwidthLe k) : G.HasBandwidthLe k :=
  let ⟨n, v, hv⟩ := h; ⟨n, v, fun _ _ hij ↦ hv (hGG' hij)⟩

/-- Graph isomorphisms preserve `HasBandwidthLe`. -/
theorem Iso.hasBandwidthLe_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasBandwidthLe k ↔ H.HasBandwidthLe k := by
  refine ⟨fun ⟨n, v, hv⟩ ↦ ⟨n, v.trans e.toEquiv, fun i j hij ↦ ?_⟩,
    fun ⟨n, v, hv⟩ ↦ ⟨n, v.trans e.symm.toEquiv, fun i j hij ↦ ?_⟩⟩
  · exact hv (e.map_adj_iff.mp hij)
  · exact hv (e.symm.map_adj_iff.mp hij)

/-- Every finite edgeless graph has bandwidth at most `k`. -/
@[simp]
theorem hasBandwidthLe_bot [Finite V] (k : ℕ) : (⊥ : SimpleGraph V).HasBandwidthLe k := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, (Fintype.equivFin V).symm, fun _ _ h ↦ False.elim h⟩

/-- `(pathGraph n)` has bandwidth at most `k` whenever `1 ≤ k`, and when `n ≤ 1` it has
bandwidth at most `0`. -/
theorem hasBandwidthLe_pathGraph {n k : ℕ} (hk : 1 ≤ k ∨ n ≤ 1) :
    (pathGraph n).HasBandwidthLe k := by
  refine ⟨n, Equiv.refl (Fin n), fun i j hij ↦ ?_⟩
  dsimp at hij
  rw [pathGraph_adj] at hij
  rcases hk with hk1 | hn1
  · omega
  · have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    omega

/-- Every graph on `n` vertices has bandwidth at most `n - 1`. -/
theorem hasBandwidthLe_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.HasBandwidthLe (Fintype.card V - 1) :=
  ⟨Fintype.card V, (Fintype.equivFin V).symm, fun i j _ ↦ by
    have hi : i.val < Fintype.card V := i.isLt
    have hj : j.val < Fintype.card V := j.isLt
    omega⟩

/-- Every graph on `n` vertices has bandwidth at most `n`. -/
theorem hasBandwidthLe_card [Fintype V] (G : SimpleGraph V) :
    G.HasBandwidthLe (Fintype.card V) :=
  G.hasBandwidthLe_card_sub_one.mono (Nat.sub_le _ _)

/-- A complete graph on `n` vertices cannot have bandwidth strictly below `n - 1`. -/
theorem not_hasBandwidthLe_top_of_lt [Fintype V] {k : ℕ} (hk : k + 1 < Fintype.card V) :
    ¬ (⊤ : SimpleGraph V).HasBandwidthLe k := by
  rintro ⟨n, v, hv⟩
  have hn : Fintype.card V = n := (Fintype.card_congr v).symm.trans (Fintype.card_fin n)
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    Fin.ext_iff.ne.mpr (by dsimp; omega)
  have hadj : (⊤ : SimpleGraph V).Adj (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) :=
    (top_adj _ _).mpr (v.injective.ne h0n)
  have hle := hv hadj
  dsimp at hle
  omega

/-- The *bandwidth* `bw(G)` of a finite graph `G` is the least `k : ℕ` such that
`G.HasBandwidthLe k`. -/
@[nolint unusedArguments]
noncomputable def bandwidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.HasBandwidthLe k}

/-- Definitional expansion of `SimpleGraph.bandwidth`. -/
lemma bandwidth_def [Fintype V] (G : SimpleGraph V) :
    G.bandwidth = sInf {k : ℕ | G.HasBandwidthLe k} := rfl

/-- A finite graph has `G.bandwidth ≤ k` if and only if `G.HasBandwidthLe k`. -/
theorem bandwidth_le_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.bandwidth ≤ k ↔ G.HasBandwidthLe k :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k : ℕ | G.HasBandwidthLe k})
    ⟨Fintype.card V, G.hasBandwidthLe_card⟩).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Lower bound characterization of `SimpleGraph.bandwidth`. -/
theorem le_bandwidth_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.bandwidth ↔ ∀ m, G.HasBandwidthLe m → k ≤ m :=
  ⟨fun h _ hm ↦ h.trans (bandwidth_le_iff.mpr hm),
    fun h ↦ le_csInf ⟨Fintype.card V, G.hasBandwidthLe_card⟩ h⟩

/-- Every finite graph attains its own bandwidth bound. -/
theorem hasBandwidthLe_bandwidth [Fintype V] (G : SimpleGraph V) :
    G.HasBandwidthLe G.bandwidth :=
  Nat.sInf_mem (s := {k : ℕ | G.HasBandwidthLe k}) ⟨Fintype.card V, G.hasBandwidthLe_card⟩

/-- Monotonicity of bandwidth under spanning subgraphs. -/
theorem bandwidth_mono [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G') :
    G.bandwidth ≤ G'.bandwidth :=
  bandwidth_le_iff.mpr (G'.hasBandwidthLe_bandwidth.anti_left h)

/-- Graph isomorphisms preserve bandwidth. -/
theorem Iso.bandwidth_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.bandwidth = H.bandwidth :=
  le_antisymm (bandwidth_le_iff.mpr (e.hasBandwidthLe_iff.mpr H.hasBandwidthLe_bandwidth))
    (bandwidth_le_iff.mpr (e.hasBandwidthLe_iff.mp G.hasBandwidthLe_bandwidth))

/-- The edgeless graph on a finite vertex type has bandwidth `0`. -/
@[simp]
theorem bandwidth_bot [Fintype V] : (⊥ : SimpleGraph V).bandwidth = 0 :=
  Nat.eq_zero_of_le_zero (bandwidth_le_iff.mpr (hasBandwidthLe_bot 0))

/-- Exact bandwidth of `pathGraph n`: `0` when `n ≤ 1` and `1` when `2 ≤ n`. -/
theorem bandwidth_pathGraph (n : ℕ) : (pathGraph n).bandwidth = if n ≤ 1 then 0 else 1 := by
  split_ifs with hn
  · exact Nat.eq_zero_of_le_zero (bandwidth_le_iff.mpr (hasBandwidthLe_pathGraph (.inr hn)))
  · refine le_antisymm (bandwidth_le_iff.mpr (hasBandwidthLe_pathGraph (.inl le_rfl))) ?_
    rw [le_bandwidth_iff]
    rintro m ⟨k, v, hv⟩
    have hkn : n = k :=
      ((Fintype.card_fin n).symm.trans (Fintype.card_congr v.symm)).trans (Fintype.card_fin k)
    subst k
    have h01 : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := pathGraph_adj.mpr (.inl rfl)
    have heq := hv (i := v.symm ⟨0, by omega⟩) (j := v.symm ⟨1, by omega⟩) (by simpa using h01)
    have hne : v.symm ⟨0, by omega⟩ ≠ v.symm ⟨1, by omega⟩ :=
      v.symm.injective.ne (Fin.ext_iff.ne.mpr (by dsimp; omega))
    have hval : (v.symm ⟨0, by omega⟩).val ≠ (v.symm ⟨1, by omega⟩).val :=
      Fin.val_injective.ne hne
    omega

/-- Exact bandwidth of the complete graph `⊤` on `V`: `Fintype.card V - 1`. -/
@[simp]
theorem bandwidth_top [Fintype V] : (⊤ : SimpleGraph V).bandwidth = Fintype.card V - 1 := by
  refine le_antisymm (bandwidth_le_iff.mpr (hasBandwidthLe_card_sub_one ⊤)) ?_
  by_cases hcard : Fintype.card V ≤ 1
  · omega
  · rw [le_bandwidth_iff]
    rintro m ⟨k, v, hv⟩
    have hk : Fintype.card V = k := (Fintype.card_congr v).symm.trans (Fintype.card_fin k)
    have h0k : (⟨0, by omega⟩ : Fin k) ≠ ⟨k - 1, by omega⟩ :=
      Fin.ext_iff.ne.mpr (by dsimp; omega)
    have hadj : (⊤ : SimpleGraph V).Adj (v ⟨0, by omega⟩) (v ⟨k - 1, by omega⟩) :=
      (top_adj _ _).mpr (v.injective.ne h0k)
    have hle := hv hadj
    dsimp at hle
    omega

/-- Concrete evaluation on `pathGraph 4`: `bandwidth = 1`. -/
theorem bandwidth_pathGraph_four : (pathGraph 4).bandwidth = 1 := by
  rw [bandwidth_pathGraph]; decide

/-! ### Effective Minimum Degree -/

/-- Relative to a host graph `H` on a finite vertex set `V`, a spanning subgraph `G ≤ H` has
*effective minimum degree at least `ℓ`* if `deg_G(v) ≥ min ℓ (deg_H(v))` for every `v : V`. -/
@[nolint unusedArguments]
def HasEffectiveMinDegree [Finite V] (G H : SimpleGraph V) (ℓ : ℕ) : Prop :=
  G ≤ H ∧ ∀ v : V, min ℓ (H.neighborSet v).ncard ≤ (G.neighborSet v).ncard

/-- Definitional expansion of `SimpleGraph.HasEffectiveMinDegree`. -/
lemma hasEffectiveMinDegree_def [Finite V] (G H : SimpleGraph V) (ℓ : ℕ) :
    G.HasEffectiveMinDegree H ℓ =
      (G ≤ H ∧ ∀ v : V, min ℓ (H.neighborSet v).ncard ≤ (G.neighborSet v).ncard) := rfl

@[grind =]
lemma hasEffectiveMinDegree_iff [Finite V] (G H : SimpleGraph V) (ℓ : ℕ) :
    G.HasEffectiveMinDegree H ℓ ↔
      G ≤ H ∧ ∀ v : V, min ℓ (H.neighborSet v).ncard ≤ (G.neighborSet v).ncard := Iff.rfl

/-- Degree form of `HasEffectiveMinDegree` when `Fintype` and decidable adjacencies are
available. -/
theorem hasEffectiveMinDegree_iff_degree [Fintype V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ℓ : ℕ) :
    G.HasEffectiveMinDegree H ℓ ↔ G ≤ H ∧ ∀ v : V, min ℓ (H.degree v) ≤ G.degree v := by
  simp [hasEffectiveMinDegree_iff, ncard_neighborSet]

/-- Threshold `0` holds whenever `G ≤ H`. -/
@[simp]
theorem hasEffectiveMinDegree_zero [Finite V] {G H : SimpleGraph V} :
    G.HasEffectiveMinDegree H 0 ↔ G ≤ H :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ by simp⟩⟩

/-- Every host graph has effective minimum degree at least `ℓ` relative to itself. -/
@[simp]
theorem hasEffectiveMinDegree_self [Finite V] (H : SimpleGraph V) (ℓ : ℕ) :
    H.HasEffectiveMinDegree H ℓ :=
  ⟨le_rfl, fun _ ↦ min_le_right _ _⟩

/-- Monotonicity of `HasEffectiveMinDegree` in the subgraph `G`. -/
theorem HasEffectiveMinDegree.mono_left [Finite V] {G G' H : SimpleGraph V} {ℓ : ℕ}
    (hGG' : G ≤ G') (hG'H : G' ≤ H) (h : G.HasEffectiveMinDegree H ℓ) :
    G'.HasEffectiveMinDegree H ℓ :=
  ⟨hG'H, fun v ↦ (h.2 v).trans (Set.ncard_le_ncard (neighborSet_mono hGG' v))⟩

/-- Antitonicity of `HasEffectiveMinDegree` in the host graph `H`. -/
theorem HasEffectiveMinDegree.anti_right [Finite V] {G H H' : SimpleGraph V} {ℓ : ℕ}
    (hGH : G ≤ H) (hHH' : H ≤ H') (h : G.HasEffectiveMinDegree H' ℓ) :
    G.HasEffectiveMinDegree H ℓ :=
  ⟨hGH, fun v ↦
    (min_le_min_left ℓ (Set.ncard_le_ncard (neighborSet_mono hHH' v))).trans (h.2 v)⟩

/-- Downward closure of `HasEffectiveMinDegree` in the degree threshold `ℓ`. -/
theorem HasEffectiveMinDegree.anti_deg [Finite V] {G H : SimpleGraph V} {ℓ₁ ℓ₂ : ℕ}
    (hle : ℓ₁ ≤ ℓ₂) (h : G.HasEffectiveMinDegree H ℓ₂) : G.HasEffectiveMinDegree H ℓ₁ :=
  ⟨h.1, fun v ↦ (min_le_min_right _ hle).trans (h.2 v)⟩

/-- Graph isomorphisms preserve `HasEffectiveMinDegree`. -/
theorem Iso.hasEffectiveMinDegree_iff [Finite V] [Finite W] {G H : SimpleGraph V}
    {G' H' : SimpleGraph W} (e : G ≃g G') (hHH' : ∀ x y, H.Adj x y ↔ H'.Adj (e x) (e y)) (ℓ : ℕ) :
    G.HasEffectiveMinDegree H ℓ ↔ G'.HasEffectiveMinDegree H' ℓ := by
  have himg_G : ∀ v : V, (G'.neighborSet (e v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet]
  let eH : H ≃g H' := ⟨e.toEquiv, fun {_ _} ↦ (hHH' _ _).symm⟩
  have himg_H : ∀ v : V, (H'.neighborSet (e v)).ncard = (H.neighborSet v).ncard := fun v ↦ by
    have h1 : eH '' H.neighborSet v = H'.neighborSet (e v) := eH.image_neighborSet
    rw [← h1, Set.ncard_image_of_injective _ eH.injective]
  refine ⟨fun ⟨hle, hdeg⟩ ↦ ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩,
    fun ⟨hle, hdeg⟩ ↦ ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩⟩
  · have hxy' := hle (e.symm.map_adj_iff.mpr hxy)
    have hres := (hHH' (e.symm x) (e.symm y)).mp hxy'
    simpa using hres
  · obtain ⟨v, rfl⟩ := e.surjective w
    rw [himg_G v, himg_H v]
    exact hdeg v
  · exact (hHH' x y).mpr (hle (e.map_adj_iff.mpr hxy))
  · simpa [himg_G v, himg_H v] using hdeg (e v)

/-- Comap equivalence invariance for `HasEffectiveMinDegree`. -/
theorem Equiv.hasEffectiveMinDegree_comap_iff [Finite V] [Finite W] (e : W ≃ V)
    (G H : SimpleGraph V) (ℓ : ℕ) :
    (G.comap e).HasEffectiveMinDegree (H.comap e) ℓ ↔ G.HasEffectiveMinDegree H ℓ :=
  Iso.hasEffectiveMinDegree_iff (Iso.comap e G) (fun _ _ ↦ Iff.rfl) ℓ

/-- The *effective minimum degree* `δ_e^H(G) ∈ ℕ∞` of `G` with respect to `H` is the supremum of
all `ℓ : ℕ` such that `G.HasEffectiveMinDegree H ℓ`. It equals `⊤` when `G = H` and an integer
whenever `G < H`. -/
noncomputable def effectiveMinDegree [Finite V] (G H : SimpleGraph V) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasEffectiveMinDegree H ℓ}

/-- Definitional expansion of `SimpleGraph.effectiveMinDegree`. -/
lemma effectiveMinDegree_def [Finite V] (G H : SimpleGraph V) :
    G.effectiveMinDegree H = sSup {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasEffectiveMinDegree H ℓ} :=
  rfl

private lemma le_sSup_natCast_downward_iff {P : ℕ → Prop} (hp0 : P 0)
    (hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → P b → P a) {ℓ : ℕ} :
    (ℓ : ℕ∞) ≤ sSup {n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m} ↔ P ℓ := by
  constructor
  · intro hle
    by_contra hnot
    have hub : ∀ m, P m → m < ℓ := fun m hm ↦ by
      by_contra hge
      exact hnot (hdown (not_lt.mp hge) hm)
    cases ℓ with
    | zero => exact hnot hp0
    | succ ℓ' =>
      have hle_pred : sSup {n : ℕ∞ | ∃ m : ℕ, n = m ∧ P m} ≤ (ℓ' : ℕ∞) := by
        refine sSup_le ?_
        rintro _ ⟨m, rfl, hm⟩
        exact Nat.cast_le.mpr (Nat.le_of_lt_succ (hub m hm))
      have hcontr : ((ℓ' + 1 : ℕ) : ℕ∞) ≤ (ℓ' : ℕ∞) := hle.trans hle_pred
      rw [Nat.cast_le] at hcontr
      omega
  · intro hP
    exact le_sSup ⟨ℓ, rfl, hP⟩

/-- For `G ≤ H`, `ℓ ≤ effectiveMinDegree G H` in `ℕ∞` if and only if
`G.HasEffectiveMinDegree H ℓ`. -/
theorem coe_le_effectiveMinDegree_iff [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ G.effectiveMinDegree H ↔ G.HasEffectiveMinDegree H ℓ := by
  simpa [effectiveMinDegree] using
    le_sSup_natCast_downward_iff (hasEffectiveMinDegree_zero.mpr hGH)
      (fun _ _ hle (h : G.HasEffectiveMinDegree H _) ↦ h.anti_deg hle) (ℓ := ℓ)

/-- For any positive threshold `1 ≤ ℓ`, `ℓ ≤ effectiveMinDegree G H` in `ℕ∞` holds unconditionally
if and only if `G.HasEffectiveMinDegree H ℓ` (which itself forces `G ≤ H`). -/
theorem coe_le_effectiveMinDegree_iff_of_pos [Finite V] {G H : SimpleGraph V} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) : (ℓ : ℕ∞) ≤ G.effectiveMinDegree H ↔ G.HasEffectiveMinDegree H ℓ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (coe_le_effectiveMinDegree_iff h.1 ℓ).mpr h⟩
  by_cases hGH : G ≤ H
  · exact (coe_le_effectiveMinDegree_iff hGH ℓ).mp h
  · have hemp : {n : ℕ∞ | ∃ m : ℕ, n = m ∧ G.HasEffectiveMinDegree H m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m _ hm
      exact hGH hm.1
    rw [effectiveMinDegree, hemp, sSup_empty] at h
    have hcontr : (ℓ : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by simpa using h
    rw [Nat.cast_le] at hcontr
    omega

/-- A host graph has effective minimum degree `⊤` relative to itself. -/
@[simp]
theorem effectiveMinDegree_self [Finite V] (H : SimpleGraph V) :
    H.effectiveMinDegree H = ⊤ := by
  cases h : H.effectiveMinDegree H with
  | top => rfl
  | coe n =>
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ H.effectiveMinDegree H :=
      (coe_le_effectiveMinDegree_iff le_rfl (n + 1)).mpr (hasEffectiveMinDegree_self H (n + 1))
    rw [h, Nat.cast_le] at hle
    omega

/-- Monotonicity of `effectiveMinDegree` in `G ≤ G' ≤ H`. -/
theorem effectiveMinDegree_mono_left [Finite V] {G G' H : SimpleGraph V} (hGG' : G ≤ G')
    (hG'H : G' ≤ H) : G.effectiveMinDegree H ≤ G'.effectiveMinDegree H := by
  refine sSup_le ?_
  rintro _ ⟨ℓ, rfl, h⟩
  exact le_sSup ⟨ℓ, rfl, h.mono_left hGG' hG'H⟩

/-- Antitonicity of `effectiveMinDegree` in the host graph `G ≤ H ≤ H'`. -/
theorem effectiveMinDegree_anti_right [Finite V] {G H H' : SimpleGraph V} (hGH : G ≤ H)
    (hHH' : H ≤ H') : G.effectiveMinDegree H' ≤ G.effectiveMinDegree H := by
  refine sSup_le ?_
  rintro _ ⟨ℓ, rfl, h⟩
  exact le_sSup ⟨ℓ, rfl, h.anti_right hGH hHH'⟩

/-- Graph isomorphism invariance of `effectiveMinDegree`. -/
theorem Iso.effectiveMinDegree_eq [Finite V] [Finite W] {G H : SimpleGraph V}
    {G' H' : SimpleGraph W} (e : G ≃g G') (hHH' : ∀ x y, H.Adj x y ↔ H'.Adj (e x) (e y)) :
    G.effectiveMinDegree H = G'.effectiveMinDegree H' := by
  have heq : {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasEffectiveMinDegree H ℓ} =
      {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G'.HasEffectiveMinDegree H' ℓ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun ℓ ↦ and_congr_right fun _ ↦ e.hasEffectiveMinDegree_iff hHH' ℓ
  rw [effectiveMinDegree, effectiveMinDegree, heq]

/-- A simple graph `G` has *bandwidth-`k` effective minimum degree at least `ℓ`*
(`δ_e^k(G) ≥ ℓ`) if there is a bijection `v : Fin n ≃ V` such that `G.comap v` has effective
minimum degree at least `ℓ` relative to `(pathGraph n).graphPower k`. -/
def HasBandwidthEffectiveMinDegree (G : SimpleGraph V) (k ℓ : ℕ) : Prop :=
  ∃ (n : ℕ) (v : Fin n ≃ V), (G.comap v).HasEffectiveMinDegree ((pathGraph n).graphPower k) ℓ

/-- Definitional expansion of `SimpleGraph.HasBandwidthEffectiveMinDegree`. -/
lemma hasBandwidthEffectiveMinDegree_def (G : SimpleGraph V) (k ℓ : ℕ) :
    G.HasBandwidthEffectiveMinDegree k ℓ =
      (∃ (n : ℕ) (v : Fin n ≃ V),
        (G.comap v).HasEffectiveMinDegree ((pathGraph n).graphPower k) ℓ) := rfl

@[grind =]
lemma hasBandwidthEffectiveMinDegree_iff (G : SimpleGraph V) (k ℓ : ℕ) :
    G.HasBandwidthEffectiveMinDegree k ℓ ↔
      ∃ (n : ℕ) (v : Fin n ≃ V),
        (G.comap v).HasEffectiveMinDegree ((pathGraph n).graphPower k) ℓ := Iff.rfl

/-- Having bandwidth-`k` effective minimum degree at least `ℓ` implies bandwidth at most `k`. -/
theorem HasBandwidthEffectiveMinDegree.hasBandwidthLe {G : SimpleGraph V} {k ℓ : ℕ}
    (h : G.HasBandwidthEffectiveMinDegree k ℓ) : G.HasBandwidthLe k :=
  hasBandwidthLe_iff_exists_comap_le_graphPower.mpr
    (let ⟨n, v, hv⟩ := h; ⟨n, v, hv.1⟩)

/-- Downward closure of `HasBandwidthEffectiveMinDegree` in `ℓ`. -/
theorem HasBandwidthEffectiveMinDegree.anti_ell {G : SimpleGraph V} {k ℓ₁ ℓ₂ : ℕ}
    (hle : ℓ₁ ≤ ℓ₂) (h : G.HasBandwidthEffectiveMinDegree k ℓ₂) :
    G.HasBandwidthEffectiveMinDegree k ℓ₁ :=
  let ⟨n, v, hv⟩ := h; ⟨n, v, hv.anti_deg hle⟩

/-- Bandwidth effective minimum degree at threshold `0` reduces to `HasBandwidthLe k`. -/
@[simp]
theorem hasBandwidthEffectiveMinDegree_zero (G : SimpleGraph V) (k : ℕ) :
    G.HasBandwidthEffectiveMinDegree k 0 ↔ G.HasBandwidthLe k := by
  rw [hasBandwidthEffectiveMinDegree_iff, hasBandwidthLe_iff_exists_comap_le_graphPower]
  simp

/-- Graph isomorphisms preserve `HasBandwidthEffectiveMinDegree`. -/
theorem Iso.hasBandwidthEffectiveMinDegree_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k ℓ : ℕ} :
    G.HasBandwidthEffectiveMinDegree k ℓ ↔ H.HasBandwidthEffectiveMinDegree k ℓ := by
  refine ⟨fun ⟨n, v, hv⟩ ↦ ⟨n, v.trans e.toEquiv, ?_⟩,
    fun ⟨n, v, hv⟩ ↦ ⟨n, v.trans e.symm.toEquiv, ?_⟩⟩
  · have heq : H.comap (v.trans e.toEquiv) = G.comap v := by
      ext i j; simp [e.map_adj_iff]
    rwa [heq]
  · have heq : G.comap (v.trans e.symm.toEquiv) = H.comap v := by
      ext i j; simp [e.symm.map_adj_iff]
    rwa [heq]

/-- `(pathGraph n).graphPower k` has bandwidth-`k` effective minimum degree at least `ℓ` for
every `ℓ : ℕ`. -/
@[simp]
theorem hasBandwidthEffectiveMinDegree_graphPower_pathGraph (n k ℓ : ℕ) :
    ((pathGraph n).graphPower k).HasBandwidthEffectiveMinDegree k ℓ :=
  ⟨n, Equiv.refl (Fin n), hasEffectiveMinDegree_self _ ℓ⟩

/-- The *bandwidth-`k` effective minimum degree* `δ_e^k(G) ∈ ℕ∞` of `G` is the supremum of all
`ℓ : ℕ` such that `G.HasBandwidthEffectiveMinDegree k ℓ`. -/
@[nolint unusedArguments]
noncomputable def bandwidthEffectiveMinDegree [Finite V] (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  sSup {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasBandwidthEffectiveMinDegree k ℓ}

/-- Definitional expansion of `SimpleGraph.bandwidthEffectiveMinDegree`. -/
lemma bandwidthEffectiveMinDegree_def [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.bandwidthEffectiveMinDegree k =
      sSup {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasBandwidthEffectiveMinDegree k ℓ} := rfl

/-- When `G` has bandwidth at most `k`, `ℓ ≤ G.bandwidthEffectiveMinDegree k` if and only if
`G.HasBandwidthEffectiveMinDegree k ℓ`. -/
theorem coe_le_bandwidthEffectiveMinDegree_iff [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hbw : G.HasBandwidthLe k) (ℓ : ℕ) :
    (ℓ : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k ↔ G.HasBandwidthEffectiveMinDegree k ℓ := by
  simpa [bandwidthEffectiveMinDegree] using
    le_sSup_natCast_downward_iff ((hasBandwidthEffectiveMinDegree_zero G k).mpr hbw)
      (fun _ _ hle (h : G.HasBandwidthEffectiveMinDegree k _) ↦ h.anti_ell hle) (ℓ := ℓ)

/-- For any positive threshold `1 ≤ ℓ`, `ℓ ≤ G.bandwidthEffectiveMinDegree k` holds unconditionally
if and only if `G.HasBandwidthEffectiveMinDegree k ℓ`. -/
theorem coe_le_bandwidthEffectiveMinDegree_iff_of_pos [Finite V] {G : SimpleGraph V} {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (ℓ : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k ↔ G.HasBandwidthEffectiveMinDegree k ℓ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (coe_le_bandwidthEffectiveMinDegree_iff h.hasBandwidthLe ℓ).mpr h⟩
  by_cases hbw : G.HasBandwidthLe k
  · exact (coe_le_bandwidthEffectiveMinDegree_iff hbw ℓ).mp h
  · have hemp : {n : ℕ∞ | ∃ m : ℕ, n = m ∧ G.HasBandwidthEffectiveMinDegree k m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m _ hm
      exact hbw hm.hasBandwidthLe
    rw [bandwidthEffectiveMinDegree, hemp, sSup_empty] at h
    have hcontr : (ℓ : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := by simpa using h
    rw [Nat.cast_le] at hcontr
    omega

/-- Graph isomorphisms preserve `bandwidthEffectiveMinDegree`. -/
theorem Iso.bandwidthEffectiveMinDegree_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.bandwidthEffectiveMinDegree k = H.bandwidthEffectiveMinDegree k := by
  have heq : {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ G.HasBandwidthEffectiveMinDegree k ℓ} =
      {n : ℕ∞ | ∃ ℓ : ℕ, n = ℓ ∧ H.HasBandwidthEffectiveMinDegree k ℓ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    exact exists_congr fun ℓ ↦ and_congr_right fun _ ↦ e.hasBandwidthEffectiveMinDegree_iff
  rw [bandwidthEffectiveMinDegree, bandwidthEffectiveMinDegree, heq]

/-- `(pathGraph n).graphPower k` has `bandwidthEffectiveMinDegree k = ⊤`. -/
@[simp]
theorem bandwidthEffectiveMinDegree_graphPower_pathGraph (n k : ℕ) :
    ((pathGraph n).graphPower k).bandwidthEffectiveMinDegree k = ⊤ := by
  cases h : ((pathGraph n).graphPower k).bandwidthEffectiveMinDegree k with
  | top => rfl
  | coe m =>
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤
        ((pathGraph n).graphPower k).bandwidthEffectiveMinDegree k := by
      rw [coe_le_bandwidthEffectiveMinDegree_iff
        (hasBandwidthEffectiveMinDegree_graphPower_pathGraph n k 0).hasBandwidthLe]
      exact hasBandwidthEffectiveMinDegree_graphPower_pathGraph n k (m + 1)
    rw [h, Nat.cast_le] at hle
    omega

private lemma pathGraph_four_le_graphPower_two :
    pathGraph 4 ≤ (pathGraph 4).graphPower 2 := by
  have hmono := graphPower_mono (le_rfl : pathGraph 4 ≤ pathGraph 4) (by decide : 1 ≤ 2)
  simpa [graphPower_one] using hmono

/-- Concrete effective minimum degree evaluation on `pathGraph 4` inside
`(pathGraph 4).graphPower 2`: `effectiveMinDegree = 1` (since boundary vertices `0` and `3`
have degree `1`). -/
theorem effectiveMinDegree_pathGraph_four_graphPower_two :
    (pathGraph 4).effectiveMinDegree ((pathGraph 4).graphPower 2) = 1 := by
  have hle : pathGraph 4 ≤ (pathGraph 4).graphPower 2 := pathGraph_four_le_graphPower_two
  have h1 : (pathGraph 4).HasEffectiveMinDegree ((pathGraph 4).graphPower 2) 1 := by
    refine ⟨hle, fun v ↦ ?_⟩
    rw [ncard_neighborSet_graphPower_pathGraph]
    have hdeg1 : ((pathGraph 4).neighborSet v).ncard =
        (((pathGraph 4).graphPower 1).neighborSet v).ncard := by
      rw [graphPower_one]
    rw [hdeg1, ncard_neighborSet_graphPower_pathGraph]
    fin_cases v <;> decide
  have hnot2 : ¬ (pathGraph 4).HasEffectiveMinDegree ((pathGraph 4).graphPower 2) 2 := by
    rintro ⟨_, hdeg⟩
    have h0 := hdeg 0
    have hdeg1 : ((pathGraph 4).neighborSet 0).ncard =
        (((pathGraph 4).graphPower 1).neighborSet 0).ncard := by
      rw [graphPower_one]
    rw [hdeg1, ncard_neighborSet_graphPower_pathGraph,
      ncard_neighborSet_graphPower_pathGraph] at h0
    simp only [Fin.val_zero] at h0
    omega
  refine le_antisymm ?_ ((coe_le_effectiveMinDegree_iff hle 1).mpr h1)
  refine sSup_le ?_
  rintro _ ⟨ℓ, rfl, hℓ⟩
  rcases le_or_gt ℓ 1 with h | h
  · exact Nat.cast_le.mpr h
  · exact absurd (hℓ.anti_deg (show 2 ≤ ℓ by omega)) hnot2

/-- Concrete bandwidth effective minimum degree evaluation: `(pathGraph 4)` achieves
`1 ≤ bandwidthEffectiveMinDegree 2`. -/
theorem one_le_bandwidthEffectiveMinDegree_pathGraph_four :
    1 ≤ (pathGraph 4).bandwidthEffectiveMinDegree 2 := by
  have hbw : (pathGraph 4).HasBandwidthLe 2 := hasBandwidthLe_pathGraph (.inl (by decide))
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) by rfl,
    coe_le_bandwidthEffectiveMinDegree_iff hbw 1]
  refine ⟨4, Equiv.refl (Fin 4), ?_⟩
  rw [← coe_le_effectiveMinDegree_iff
    (by simpa using pathGraph_four_le_graphPower_two)]
  exact effectiveMinDegree_pathGraph_four_graphPower_two.ge

/-- Concrete bandwidth-`2` effective minimum degree `≥ 2` witness on `cycleGraph 4`
via the vertex ordering `0, 1, 3, 2`. -/
theorem two_le_bandwidthEffectiveMinDegree_cycleGraph_four :
    2 ≤ (cycleGraph 4).bandwidthEffectiveMinDegree 2 := by
  have hadj_c4 : ∀ i j : Fin 4,
      (cycleGraph 4).Adj (Equiv.swap (2 : Fin 4) 3 i) (Equiv.swap (2 : Fin 4) 3 j) →
        i ≠ j ∧ Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ 2 := by
    intro i j hij
    have h1 : ((cycleGraph 4).graphPower 1).Adj
        (Equiv.swap (2 : Fin 4) 3 i) (Equiv.swap (2 : Fin 4) 3 j) := by
      rwa [graphPower_one]
    rw [graphPower_cycleGraph_adj] at h1
    rcases h1 with ⟨hne, hmin⟩
    refine ⟨fun heq ↦ hne (congrArg _ heq), ?_⟩
    fin_cases i <;> fin_cases j <;> revert hmin <;> decide
  have hbw : (cycleGraph 4).HasBandwidthLe 2 :=
    ⟨4, Equiv.swap (2 : Fin 4) 3, fun i j hij ↦ (hadj_c4 i j hij).2⟩
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl,
    coe_le_bandwidthEffectiveMinDegree_iff hbw 2]
  refine ⟨4, Equiv.swap (2 : Fin 4) 3, fun i j hij ↦ ?_, fun v ↦ ?_⟩
  · rw [comap_adj] at hij
    rw [graphPower_pathGraph_adj]
    exact hadj_c4 i j hij
  · let e := Equiv.swap (2 : Fin 4) 3
    let hiso : (cycleGraph 4).comap e ≃g cycleGraph 4 := Iso.comap e (cycleGraph 4)
    have hcomap_deg : (((cycleGraph 4).comap e).neighborSet v).ncard = 2 := by
      have himg : (hiso '' ((cycleGraph 4).comap e).neighborSet v).ncard =
          (((cycleGraph 4).comap e).neighborSet v).ncard :=
        Set.ncard_image_of_injective _ hiso.injective
      rw [← himg, hiso.image_neighborSet]
      have hcard : (((cycleGraph 4).graphPower 1).neighborSet (hiso v)).ncard = 2 :=
        ncard_neighborSet_graphPower_cycleGraph (by decide : 2 * 1 < 4) (hiso v)
      rwa [graphPower_one] at hcard
    rw [hcomap_deg]
    exact min_le_left _ _

end SimpleGraph
