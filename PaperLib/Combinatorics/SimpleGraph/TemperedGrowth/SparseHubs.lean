module

public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Combinatorics.SimpleGraph.TemperedGrowth.Basic

/-!
# Sparse-Hub Graphs and Temperedness Witnesses

The sparse-hubs sufficient condition for tempered degree growth together with concrete positive
and negative witnesses under standard Lean axioms:

1. **Sparse hubs (`SimpleGraph.HasSparseHubs`)**: vertices of degree `≥ n₀` are separated by
   graph distance at least `phi (min (G.degree x) (G.degree y))`.
2. **Connected metric ball lower bound (`SimpleGraph.Connected.le_ncard_metricBall`)**: any
   connected graph with at least `m + 1` vertices has `m + 1 ≤ (G.metricBall v₀ m).ncard`.
3. **Sparse-hubs temperedness theorem (`SimpleGraph.exists_isTempered_of_hasSparseHubs`,
   `SimpleGraph.isTempered_of_hasSparseHubs_nonneg`)**: for monotone `g`, monotone positive `phi`,
   strictly increasing `t`, and summable band ratios `max (g (t (k + 1))) 0 / phi (t k)`, any
   locally finite graph satisfying `G.HasSparseHubs phi n₀` is
   `(g, max (g (max n₀ (t 0))) 0 + 2 * ∑' k, max (g (t (k + 1))) 0 / phi (t k))`-tempered.
   Because hub separation only constrains vertices of degree `≥ n₀` and the band partition
   `t k ≤ G.degree v < t (k + 1)` only covers degrees `≥ t 0`, low-degree vertices below
   `max n₀ (t 0)` contribute up to `max (g (max n₀ (t 0))) 0` to the animal average.
4. **Concrete positive and negative witnesses**:
   - Bounded-degree tempered witness on `ℤ`: `SimpleGraph.isTempered_intLineGraph`.
   - Infinite unbounded-degree tempered witness: `SimpleGraph.sparseCombGraph` (attaching `m + 1`
     leaves at `2 ^ (m + 4)` along `SimpleGraph.intLineGraph`), proved via
     `SimpleGraph.exists_isTempered_of_hasSparseHubs`.
   - Rapidly-growing non-tempered rooted tree witness: `SimpleGraph.factorialTree`, where every
     vertex at depth `l` has degree at least `(l + 1)!`, proving
     `SimpleGraph.not_isTempered_factorialTree`.

## Main declarations

- `SimpleGraph.HasSparseHubs`, `SimpleGraph.hasSparseHubs_def`, `SimpleGraph.hasSparseHubs_iff`,
  `SimpleGraph.hasSparseHubs_iff_edist`, `SimpleGraph.HasSparseHubs.le_of_edist_le`.
- `SimpleGraph.Connected.le_ncard_metricBall`.
- `SimpleGraph.exists_isTempered_of_hasSparseHubs`,
  `SimpleGraph.isTempered_of_hasSparseHubs_nonneg`.
- `SimpleGraph.isTempered_intLineGraph_of_le`, `SimpleGraph.isTempered_intLineGraph`.
- `SimpleGraph.sparseCombAdj`, `SimpleGraph.sparseCombGraph`, `SimpleGraph.sparseCombGraph_adj`,
  `SimpleGraph.instDecidableSparseCombAdj`, `SimpleGraph.instDecidableRelSparseCombGraphAdj`,
  `SimpleGraph.sparseCombNeighborFinset`, `SimpleGraph.instLocallyFiniteSparseCombGraph`,
  `SimpleGraph.connected_sparseCombGraph`, `SimpleGraph.degree_sparseCombGraph_hub`,
  `SimpleGraph.unbounded_degree_sparseCombGraph`, `SimpleGraph.hasSparseHubs_sparseCombGraph`,
  `SimpleGraph.exists_isTempered_sparseCombGraph`.
- `SimpleGraph.IsFactPath`, `SimpleGraph.isFactPath_cons_iff`, `SimpleGraph.factorialTree`,
  `SimpleGraph.factorialTree_adj`, `SimpleGraph.factorialTreeParent`,
  `SimpleGraph.factorialTreeNeighborFinset`, `SimpleGraph.instLocallyFiniteFactorialTree`,
  `SimpleGraph.connected_factorialTree`, `SimpleGraph.le_degree_factorialTree`,
  `SimpleGraph.not_isTempered_factorialTree`.

## References

* Dorota Kepa-Maksymowicz, Yuri Kozitsky, *Uniqueness of Markov random fields with higher-order
  dependencies*, arXiv:2304.11369 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section SparseHubs

variable {V : Type*}

/-- A locally finite graph `G` belongs to the **sparse-hubs class** $\mathbb{G}_-(\phi)$ with
threshold `n₀` (`HasSparseHubs G phi n₀`) if every pair of distinct vertices `x ≠ y` with
`min (G.degree x) (G.degree y) ≥ n₀` has every connecting walk `p : G.Walk x y` of length at least
`phi (min (G.degree x) (G.degree y))` (equivalently `G.edist x y ≥ phi (min ...)` when reachable,
and vacuously true when disconnected). -/
def HasSparseHubs (G : SimpleGraph V) [G.LocallyFinite] (phi : ℕ → ℝ) (n₀ : ℕ) : Prop :=
  ∀ x y : V, x ≠ y → n₀ ≤ min (G.degree x) (G.degree y) →
    ∀ p : G.Walk x y, phi (min (G.degree x) (G.degree y)) ≤ (p.length : ℝ)

/-- Definitional expansion of `SimpleGraph.HasSparseHubs`. -/
lemma hasSparseHubs_def (G : SimpleGraph V) [G.LocallyFinite] (phi : ℕ → ℝ) (n₀ : ℕ) :
    G.HasSparseHubs phi n₀ =
      (∀ x y : V, x ≠ y → n₀ ≤ min (G.degree x) (G.degree y) →
        ∀ p : G.Walk x y, phi (min (G.degree x) (G.degree y)) ≤ (p.length : ℝ)) := rfl

/-- Logical characterization of `SimpleGraph.HasSparseHubs`. -/
lemma hasSparseHubs_iff {G : SimpleGraph V} [G.LocallyFinite] {phi : ℕ → ℝ} {n₀ : ℕ} :
    G.HasSparseHubs phi n₀ ↔
      ∀ x y : V, x ≠ y → n₀ ≤ min (G.degree x) (G.degree y) →
        ∀ p : G.Walk x y, phi (min (G.degree x) (G.degree y)) ≤ (p.length : ℝ) := Iff.rfl

/-- Characterization of `SimpleGraph.HasSparseHubs` in terms of extended graph distance
`G.edist x y ≤ (d : ℕ∞)`. -/
theorem hasSparseHubs_iff_edist (G : SimpleGraph V) [G.LocallyFinite] (phi : ℕ → ℝ) (n₀ : ℕ) :
    G.HasSparseHubs phi n₀ ↔
      ∀ x y : V, x ≠ y → n₀ ≤ min (G.degree x) (G.degree y) →
        ∀ d : ℕ, G.edist x y ≤ (d : ℕ∞) → phi (min (G.degree x) (G.degree y)) ≤ (d : ℝ) := by
  constructor
  · intro h x y hne hmin d hd
    obtain ⟨p, hp⟩ := G.mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hd)
    exact (h x y hne hmin p).trans (Nat.cast_le.mpr hp)
  · intro h x y hne hmin p
    exact h x y hne hmin p.length p.edist_le

/-- Extraction form of `SimpleGraph.HasSparseHubs` from an extended-distance bound. -/
lemma HasSparseHubs.le_of_edist_le {G : SimpleGraph V} [G.LocallyFinite] {phi : ℕ → ℝ} {n₀ : ℕ}
    (h : G.HasSparseHubs phi n₀) {x y : V} (hne : x ≠ y)
    (hmin : n₀ ≤ min (G.degree x) (G.degree y)) {d : ℕ} (hd : G.edist x y ≤ (d : ℕ∞)) :
    phi (min (G.degree x) (G.degree y)) ≤ (d : ℝ) :=
  (G.hasSparseHubs_iff_edist phi n₀).mp h x y hne hmin d hd

/-- In a connected graph whose vertex set has `ncard ≥ m + 1` (in particular, finite with at least
`m + 1` vertices), every closed metric ball of radius `m` has `ncard ≥ m + 1`. -/
theorem Connected.le_ncard_metricBall {G : SimpleGraph V} (hG : G.Connected)
    (v₀ : V) {m : ℕ} (hm : m + 1 ≤ (Set.univ : Set V).ncard) :
    m + 1 ≤ (G.metricBall v₀ m).ncard := by
  have hfin : (Set.univ : Set V).Finite := Set.finite_of_ncard_pos (by omega)
  by_cases huniv : G.metricBall v₀ m = Set.univ
  · rwa [huniv]
  · have hne : (Set.univ \ G.metricBall v₀ m).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact huniv (Set.Subset.antisymm (Set.subset_univ _) hempty)
    obtain ⟨w, _, hw⟩ := hne
    have hlt : (m : ℕ∞) < G.edist v₀ w := lt_of_not_ge (by simpa [mem_metricBall_iff] using hw)
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_edist v₀ w
    have hm_lt : m < p.length := by
      rw [← hp] at hlt
      exact Nat.cast_lt.mp hlt
    have hdist_vert : ∀ i : Fin (m + 1), G.edist v₀ (p.getVert i.val) = (i.val : ℕ∞) := by
      intro i
      have hi_le : i.val ≤ p.length := by omega
      have hle : G.edist v₀ (p.getVert i.val) ≤ (i.val : ℕ∞) := by
        simpa [Walk.take_length, Nat.min_eq_left hi_le] using (p.take i.val).edist_le
      have hdrop : G.edist (p.getVert i.val) w ≤ ((p.length - i.val : ℕ) : ℕ∞) := by
        simpa [Walk.drop_length] using (p.drop i.val).edist_le
      refine le_antisymm hle ?_
      by_contra hlt_i
      have hlt_i' : G.edist v₀ (p.getVert i.val) < (i.val : ℕ∞) := lt_of_not_ge hlt_i
      have hne_top : G.edist v₀ (p.getVert i.val) ≠ ⊤ := ne_top_of_lt hlt_i'
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have ha_lt : a < i.val := by
        rw [← ha] at hlt_i'
        exact Nat.cast_lt.mp hlt_i'
      have htri : (p.length : ℕ∞) ≤ ((a + (p.length - i.val) : ℕ) : ℕ∞) := by
        calc (p.length : ℕ∞) = G.edist v₀ w := hp
          _ ≤ G.edist v₀ (p.getVert i.val) + G.edist (p.getVert i.val) w := G.edist_triangle
          _ ≤ (a : ℕ∞) + ((p.length - i.val : ℕ) : ℕ∞) := by
              rw [← ha]; exact add_le_add le_rfl hdrop
          _ = ((a + (p.length - i.val) : ℕ) : ℕ∞) := by norm_cast
      have hnat : p.length ≤ a + (p.length - i.val) := Nat.cast_le.mp htri
      omega
    let f : Fin (m + 1) → V := fun i ↦ p.getVert i.val
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 : (i.val : ℕ∞) = (j.val : ℕ∞) := by
        simpa [f, hdist_vert] using congrArg (G.edist v₀) hij
      exact Fin.ext (Nat.cast_injective h1)
    have hsub : Set.range f ⊆ G.metricBall v₀ m := by
      rintro _ ⟨i, rfl⟩
      rw [mem_metricBall_iff, hdist_vert i]
      exact Nat.cast_le.mpr (by omega)
    have hcard_range : (Set.range f).ncard = m + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]
    calc m + 1 = (Set.range f).ncard := hcard_range.symm
      _ ≤ (G.metricBall v₀ m).ncard := Set.ncard_le_ncard hsub (hfin.subset (Set.subset_univ _))

private lemma exists_good_radius_of_hasSparseHubs {G : SimpleGraph V} [G.LocallyFinite]
    {phi : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} (hG : G.HasSparseHubs phi n₀)
    (hg_mono : Monotone g) (hphi_mono : Monotone phi) (hphi_pos : ∀ n : ℕ, 0 < phi n)
    (ht_mono : StrictMono t) (hsumm : Summable fun k : ℕ ↦ max (g (t (k + 1))) 0 / phi (t k))
    (x : V) (r₀ : ℕ) :
    ∃ r : ℕ, r₀ < r ∧ 0 < r ∧ ∀ A ∈ G.animalFamily x r,
      G.animalAvg g A ≤
        max (g (max n₀ (t 0))) 0 + 2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k) := by
  classical
  let r₁ : ℕ := max (r₀ + 1) (Nat.ceil (phi n₀ / 2) + 1)
  have hr₁_gt : r₀ < r₁ := lt_of_lt_of_le (Nat.lt_succ_self r₀) (le_max_left _ _)
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (Nat.zero_le r₀) hr₁_gt
  have hphi_n₀_lt : phi n₀ < 2 * ((r₁ : ℝ) + 1) := by
    have hceil : phi n₀ / 2 ≤ (Nat.ceil (phi n₀ / 2) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (phi n₀ / 2) + 1 ≤ r₁ := le_max_right _ _
    have hleR : (Nat.ceil (phi n₀ / 2) : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hle
    linarith
  have hB₁_fin := G.finite_metricBall x r₁
  have hB₁_ne : hB₁_fin.toFinset.Nonempty :=
    ⟨x, hB₁_fin.mem_toFinset.mpr (G.self_mem_metricBall x r₁)⟩
  obtain ⟨v₁, hv₁_mem, hv₁_max⟩ :=
    Finset.exists_max_image hB₁_fin.toFinset (fun v ↦ G.degree v) hB₁_ne
  have hv₁_ball : v₁ ∈ G.metricBall x r₁ := hB₁_fin.mem_toFinset.mp hv₁_mem
  have hv₁_deg : ∀ v ∈ G.metricBall x r₁, G.degree v ≤ G.degree v₁ := fun v hv ↦
    hv₁_max v (hB₁_fin.mem_toFinset.mpr hv)
  let M₁ : ℕ := G.degree v₁
  let r : ℕ := if phi M₁ ≤ 2 * ((r₁ : ℝ) + 1) then r₁ else Nat.floor (phi M₁ / 2)
  have hr_gt : r₀ < r ∧ 0 < r := by
    by_cases hM : phi M₁ ≤ 2 * ((r₁ : ℝ) + 1)
    · simp only [r, hM, ↓reduceIte]
      exact ⟨hr₁_gt, hr₁_pos⟩
    · have hM_gt : 2 * ((r₁ : ℝ) + 1) < phi M₁ := lt_of_not_ge hM
      have hr_ge : r₁ + 1 ≤ Nat.floor (phi M₁ / 2) := by
        refine Nat.le_floor ?_
        push_cast
        linarith
      have hreq : r = Nat.floor (phi M₁ / 2) := by simp [r, hM]
      rw [hreq]
      exact ⟨by omega, by omega⟩
  have hdeg_le_M₁ : ∀ w ∈ G.metricBall x r, G.degree w ≤ M₁ := by
    intro w hw
    by_cases hM : phi M₁ ≤ 2 * ((r₁ : ℝ) + 1)
    · have hreq : r = r₁ := by simp [r, hM]
      rw [hreq] at hw
      exact hv₁_deg w hw
    · have hM_gt : 2 * ((r₁ : ℝ) + 1) < phi M₁ := lt_of_not_ge hM
      have hreq : r = Nat.floor (phi M₁ / 2) := by simp [r, hM]
      by_contra hnot
      have hw_gt : M₁ < G.degree w := lt_of_not_ge hnot
      have hw_not_B₁ : w ∉ G.metricBall x r₁ := fun hmem ↦ by
        have := hv₁_deg w hmem
        omega
      have hv₁_ne_w : v₁ ≠ w := fun heq ↦ hw_not_B₁ (heq ▸ hv₁_ball)
      have hn₀_le_M₁ : n₀ ≤ M₁ := by
        by_contra hlt_n₀
        have hM₁_le : M₁ ≤ n₀ := le_of_not_ge hlt_n₀
        have hphi_le : phi M₁ ≤ phi n₀ := hphi_mono hM₁_le
        linarith
      have hmin_eq : min (G.degree v₁) (G.degree w) = M₁ := min_eq_left hw_gt.le
      have hed : G.edist v₁ w ≤ ((r₁ + r : ℕ) : ℕ∞) := by
        calc G.edist v₁ w ≤ G.edist v₁ x + G.edist x w := G.edist_triangle
          _ = G.edist x v₁ + G.edist x w := by rw [edist_comm]
          _ ≤ (r₁ : ℕ∞) + (r : ℕ∞) := add_le_add
              (mem_metricBall_iff.mp hv₁_ball)
              (mem_metricBall_iff.mp hw)
          _ = ((r₁ + r : ℕ) : ℕ∞) := by norm_cast
      have hhub : phi M₁ ≤ ((r₁ + r : ℕ) : ℝ) := by
        have := hG.le_of_edist_le hv₁_ne_w (hmin_eq ▸ hn₀_le_M₁) hed
        rwa [hmin_eq] at this
      have hr_ge : r₁ + 1 ≤ r := by
        rw [hreq]
        exact Nat.le_floor (by push_cast; linarith)
      have hr_floor : (r : ℝ) ≤ phi M₁ / 2 := by
        rw [hreq]
        exact Nat.floor_le (by linarith [hphi_pos M₁])
      have hcontra : ((r₁ + r : ℕ) : ℝ) < phi M₁ := by
        have hr₁_le : (r₁ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_ge
        push_cast
        linarith
      linarith
  have hphi_deg_le : ∀ w ∈ G.metricBall x r, phi (G.degree w) ≤ 2 * ((r : ℝ) + 1) := by
    intro w hw
    have h1 : phi (G.degree w) ≤ phi M₁ := hphi_mono (hdeg_le_M₁ w hw)
    by_cases hM : phi M₁ ≤ 2 * ((r₁ : ℝ) + 1)
    · have hreq : r = r₁ := by simp [r, hM]
      rw [hreq]
      exact h1.trans hM
    · have hreq : r = Nat.floor (phi M₁ / 2) := by simp [r, hM]
      have hlt : phi M₁ / 2 < (r : ℝ) + 1 := by
        rw [hreq]
        exact Nat.lt_floor_add_one (phi M₁ / 2)
      linarith
  refine ⟨r, hr_gt.1, hr_gt.2, fun A hA ↦ ?_⟩
  rcases hA with ⟨hA_ball, _, hA_card, hA_anim⟩
  have hA_fin := hA_anim.finite
  have hA_con := hA_anim.connected
  have hA_pos : 0 < A.ncard := hA_anim.pos_ncard
  let A_fin : Finset V := hA_fin.toFinset
  let J : ℕ := A_fin.sup (fun v ↦ G.degree v) + 1
  have hJ_lt : ∀ v ∈ A_fin, G.degree v < t J := fun v hv ↦ by
    have hsup : G.degree v ≤ A_fin.sup (fun v ↦ G.degree v) :=
      Finset.le_sup (f := fun v ↦ G.degree v) hv
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hsup) (ht_mono.id_le J)
  let A_low : Finset V := A_fin.filter fun v ↦ G.degree v < max n₀ (t 0)
  let S : ℕ → Finset V := fun j ↦
    A_fin.filter fun v ↦
      max n₀ (t 0) ≤ G.degree v ∧ t j ≤ G.degree v ∧ G.degree v < t (j + 1)
  have hS_disj : Set.Pairwise (Finset.range J : Set ℕ) fun i j ↦ Disjoint (S i) (S j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [S, Finset.mem_filter] at hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have : t (i + 1) ≤ t j := ht_mono.monotone hlt
      omega
    · have : t (j + 1) ≤ t i := ht_mono.monotone hlt
      omega
  have hpart : A_fin = A_low ∪ (Finset.range J).biUnion S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, A_low, S]
    constructor
    · intro hv
      by_cases hlow : G.degree v < max n₀ (t 0)
      · exact Or.inl ⟨hv, hlow⟩
      · right
        have hge : max n₀ (t 0) ≤ G.degree v := le_of_not_gt hlow
        have hex : ∃ k : ℕ, G.degree v < t (k + 1) :=
          ⟨J, (hJ_lt v hv).trans (ht_mono (Nat.lt_succ_self J))⟩
        let j := Nat.find hex
        have hj_spec : G.degree v < t (j + 1) := Nat.find_spec hex
        have hj_lo : t j ≤ G.degree v := by
          cases hj : j with
          | zero => exact (le_max_right n₀ (t 0)).trans hge
          | succ k =>
            have hk_min : ¬ (G.degree v < t (k + 1)) := Nat.find_min hex (by omega)
            exact le_of_not_gt hk_min
        have hj_lt : j < J := by
          by_contra hnot
          have hJ_le : J ≤ j := le_of_not_gt hnot
          have htJ_le : t J ≤ t j := ht_mono.monotone hJ_le
          have := hJ_lt v hv
          omega
        exact ⟨j, hj_lt, hv, hge, hj_lo, hj_spec⟩
    · rintro (⟨hv, _⟩ | ⟨_, _, hv, _⟩) <;> exact hv
  have hdisj_low : Disjoint A_low ((Finset.range J).biUnion S) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [A_low, S, Finset.mem_filter, Finset.mem_biUnion] at hv1 hv2
    obtain ⟨_, _, _, hge, _⟩ := hv2
    omega
  have hS_card_le : ∀ j : ℕ, ((S j).card : ℝ) ≤ 2 * (A.ncard : ℝ) / phi (t j) := by
    intro j
    have hphi_j_pos : 0 < phi (t j) := hphi_pos (t j)
    by_cases hcase : 2 * (r : ℝ) < phi (t j)
    · have hcard_one : (S j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro u hu w hw
        by_contra hne
        simp only [S, Finset.mem_filter] at hu hw
        have hu_ball : u ∈ G.metricBall x r := hA_ball (hA_fin.mem_toFinset.mp hu.1)
        have hw_ball : w ∈ G.metricBall x r := hA_ball (hA_fin.mem_toFinset.mp hw.1)
        have hed : G.edist u w ≤ ((2 * r : ℕ) : ℕ∞) := by
          calc G.edist u w ≤ G.edist u x + G.edist x w := G.edist_triangle
            _ = G.edist x u + G.edist x w := by rw [edist_comm]
            _ ≤ (r : ℕ∞) + (r : ℕ∞) := add_le_add
                (mem_metricBall_iff.mp hu_ball)
                (mem_metricBall_iff.mp hw_ball)
            _ = ((2 * r : ℕ) : ℕ∞) := by rw [two_mul]; norm_cast
        have hn₀_min : n₀ ≤ min (G.degree u) (G.degree w) :=
          le_min ((le_max_left n₀ (t 0)).trans hu.2.1) ((le_max_left n₀ (t 0)).trans hw.2.1)
        have ht_min : t j ≤ min (G.degree u) (G.degree w) := le_min hu.2.2.1 hw.2.2.1
        have hhub : phi (min (G.degree u) (G.degree w)) ≤ ((2 * r : ℕ) : ℝ) :=
          hG.le_of_edist_le hne hn₀_min hed
        have hle : phi (t j) ≤ 2 * (r : ℝ) :=
          (hphi_mono ht_min).trans (by exact_mod_cast hhub)
        linarith
      by_cases h0 : (S j).card = 0
      · rw [h0, Nat.cast_zero]
        positivity
      · have hpos_j : 0 < (S j).card := Nat.pos_of_ne_zero h0
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_j
        have hv' := hv
        simp only [S, Finset.mem_filter] at hv'
        have hv_ball : v ∈ G.metricBall x r := hA_ball (hA_fin.mem_toFinset.mp hv'.1)
        have hphi_le : phi (t j) ≤ 2 * (A.ncard : ℝ) := by
          calc phi (t j) ≤ phi (G.degree v) := hphi_mono hv'.2.2.1
            _ ≤ 2 * ((r : ℝ) + 1) := hphi_deg_le v hv_ball
            _ ≤ 2 * (A.ncard : ℝ) := by
              gcongr
              exact_mod_cast hA_card
        have h1 : (1 : ℝ) ≤ 2 * (A.ncard : ℝ) / phi (t j) :=
          (one_le_div hphi_j_pos).mpr hphi_le
        have hcardR : ((S j).card : ℝ) ≤ 1 := by exact_mod_cast hcard_one
        exact hcardR.trans h1
    · have hphi_le : phi (t j) ≤ 2 * (r : ℝ) := le_of_not_gt hcase
      let k : ℕ := Nat.ceil (phi (t j) / 2)
      have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
      let m : ℕ := k - 1
      have hm_succ : m + 1 = k := Nat.sub_add_cancel hk_pos
      have hm_lt : (m : ℝ) < phi (t j) / 2 := Nat.lt_ceil.mp (by omega)
      have hk_le_r : k ≤ r := Nat.ceil_le.mpr (by linarith)
      have hm_le_card : m + 1 ≤ (Set.univ : Set ↥A).ncard := by
        rw [Set.ncard_univ, Nat.card_coe_set_eq]
        omega
      have hA_univ_fin : (Set.univ : Set ↥A).Finite := Set.finite_univ_iff.mpr hA_fin.to_subtype
      let B_A : {u : V // u ∈ S j} → Finset ↥A := fun u ↦
        hA_univ_fin.toFinset.filter fun z ↦
          z ∈ (G.induce A).metricBall
            ⟨u.val, hA_fin.mem_toFinset.mp (Finset.filter_subset _ _ u.property)⟩ m
      have hBA_card : ∀ u : {u : V // u ∈ S j}, phi (t j) / 2 ≤ ((B_A u).card : ℝ) := by
        intro u
        have hcoe : (B_A u : Set ↥A) =
            (G.induce A).metricBall
              ⟨u.val, hA_fin.mem_toFinset.mp (Finset.filter_subset _ _ u.property)⟩ m := by
          ext z
          simp [B_A, hA_univ_fin.mem_toFinset]
        have hnc : m + 1 ≤ (B_A u).card := by
          rw [← Set.ncard_coe_finset, hcoe]
          exact hA_con.le_ncard_metricBall _ hm_le_card
        have hk_ge : phi (t j) / 2 ≤ (k : ℝ) := Nat.le_ceil _
        have hkm : (k : ℝ) ≤ ((B_A u).card : ℝ) := by
          exact_mod_cast (hm_succ ▸ hnc)
        exact hk_ge.trans hkm
      have hBA_disj : Set.Pairwise ((S j).attach : Set {u : V // u ∈ S j})
          fun u w ↦ Disjoint (B_A u) (B_A w) := by
        intro u _ w _ huw
        rw [Finset.disjoint_left]
        intro z hzu hzw
        have hne_vw : u.val ≠ w.val := fun heq ↦ huw (Subtype.ext heq)
        simp only [B_A, Finset.mem_filter, mem_metricBall_iff] at hzu hzw
        let emb : G.induce A →g G := ⟨Subtype.val, fun h ↦ h⟩
        have hed_u : G.edist u.val z.val ≤ (m : ℕ∞) :=
          (emb.edist_le _ z).trans hzu.2
        have hed_w : G.edist w.val z.val ≤ (m : ℕ∞) :=
          (emb.edist_le _ z).trans hzw.2
        have hed_uw : G.edist u.val w.val ≤ ((2 * m : ℕ) : ℕ∞) := by
          calc G.edist u.val w.val ≤ G.edist u.val z.val + G.edist z.val w.val := G.edist_triangle
            _ = G.edist u.val z.val + G.edist w.val z.val := by rw [edist_comm (u := z.val)]
            _ ≤ (m : ℕ∞) + (m : ℕ∞) := add_le_add hed_u hed_w
            _ = ((2 * m : ℕ) : ℕ∞) := by rw [two_mul]; norm_cast
        have huS := u.property
        have hwS := w.property
        simp only [S, Finset.mem_filter] at huS hwS
        have hn₀_min : n₀ ≤ min (G.degree u.val) (G.degree w.val) :=
          le_min ((le_max_left n₀ (t 0)).trans huS.2.1) ((le_max_left n₀ (t 0)).trans hwS.2.1)
        have ht_min : t j ≤ min (G.degree u.val) (G.degree w.val) := le_min huS.2.2.1 hwS.2.2.1
        have hhub : phi (min (G.degree u.val) (G.degree w.val)) ≤ ((2 * m : ℕ) : ℝ) :=
          hG.le_of_edist_le hne_vw hn₀_min hed_uw
        have hle : phi (t j) ≤ 2 * (m : ℝ) :=
          (hphi_mono ht_min).trans (by exact_mod_cast hhub)
        linarith
      have hsum_balls : ((S j).card : ℝ) * (phi (t j) / 2) ≤ (A.ncard : ℝ) := by
        calc ((S j).card : ℝ) * (phi (t j) / 2)
            = ∑ _u ∈ (S j).attach, (phi (t j) / 2) := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          _ ≤ ∑ u ∈ (S j).attach, ((B_A u).card : ℝ) :=
              Finset.sum_le_sum fun u _ ↦ hBA_card u
          _ = (((S j).attach.biUnion B_A).card : ℝ) := by
              norm_cast
              exact (Finset.card_biUnion hBA_disj).symm
          _ ≤ (hA_univ_fin.toFinset.card : ℝ) := by
              gcongr
              exact Finset.biUnion_subset.mpr fun u _ z hz ↦ (Finset.mem_filter.mp hz).1
          _ = (A.ncard : ℝ) := by
              congr 1
              rw [← Set.ncard_coe_finset, hA_univ_fin.coe_toFinset, Set.ncard_univ,
                Nat.card_coe_set_eq]
      rw [le_div_iff₀ hphi_j_pos]
      linarith
  have hsum_A : ∑ v ∈ A_fin, g (G.degree v) ≤
      (A.ncard : ℝ) *
        (max (g (max n₀ (t 0))) 0 + 2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k)) := by
    have hsplit : ∑ v ∈ A_fin, g (G.degree v) =
        (∑ v ∈ A_low, g (G.degree v)) + ∑ j ∈ Finset.range J, ∑ v ∈ S j, g (G.degree v) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj_low, Finset.sum_biUnion hS_disj]
    have hlow_bd : ∑ v ∈ A_low, g (G.degree v) ≤ (A.ncard : ℝ) * max (g (max n₀ (t 0))) 0 := by
      calc ∑ v ∈ A_low, g (G.degree v)
          ≤ ∑ _v ∈ A_low, max (g (max n₀ (t 0))) 0 := Finset.sum_le_sum fun v hv ↦ by
            have hlt : G.degree v < max n₀ (t 0) := (Finset.mem_filter.mp hv).2
            exact (hg_mono hlt.le).trans (le_max_left _ _)
        _ = (A_low.card : ℝ) * max (g (max n₀ (t 0))) 0 := by simp
        _ ≤ (A_fin.card : ℝ) * max (g (max n₀ (t 0))) 0 :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
              (le_max_right _ _)
        _ = (A.ncard : ℝ) * max (g (max n₀ (t 0))) 0 := by
            congr 1
            rw [← Set.ncard_coe_finset, hA_fin.coe_toFinset]
    have hband_bd : ∀ j ∈ Finset.range J,
        ∑ v ∈ S j, g (G.degree v) ≤
          2 * (A.ncard : ℝ) * (max (g (t (j + 1))) 0 / phi (t j)) := by
      intro j _
      calc ∑ v ∈ S j, g (G.degree v)
          ≤ ∑ _v ∈ S j, max (g (t (j + 1))) 0 := Finset.sum_le_sum fun v hv ↦ by
            have hlt : G.degree v < t (j + 1) := (Finset.mem_filter.mp hv).2.2.2
            exact (hg_mono hlt.le).trans (le_max_left _ _)
        _ = ((S j).card : ℝ) * max (g (t (j + 1))) 0 := by simp
        _ ≤ (2 * (A.ncard : ℝ) / phi (t j)) * max (g (t (j + 1))) 0 :=
            mul_le_mul_of_nonneg_right (hS_card_le j) (le_max_right _ _)
        _ = 2 * (A.ncard : ℝ) * (max (g (t (j + 1))) 0 / phi (t j)) := by ring
    have htsum_bd :
        ∑ j ∈ Finset.range J, ∑ v ∈ S j, g (G.degree v) ≤
          (A.ncard : ℝ) * (2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k)) := by
      calc ∑ j ∈ Finset.range J, ∑ v ∈ S j, g (G.degree v)
          ≤ ∑ j ∈ Finset.range J, 2 * (A.ncard : ℝ) * (max (g (t (j + 1))) 0 / phi (t j)) :=
            Finset.sum_le_sum hband_bd
        _ = 2 * (A.ncard : ℝ) * ∑ j ∈ Finset.range J, max (g (t (j + 1))) 0 / phi (t j) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (A.ncard : ℝ) * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k) := by
            gcongr
            exact hsumm.sum_le_tsum (Finset.range J) fun k _ ↦ by
              exact div_nonneg (le_max_right _ _) (hphi_pos (t k)).le
        _ = (A.ncard : ℝ) * (2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k)) := by ring
    linarith
  rw [animalAvg_eq_div_sum G g hA_fin]
  have hposR : (0 : ℝ) < (A.ncard : ℝ) := Nat.cast_pos.mpr hA_pos
  rw [div_le_iff₀ hposR]
  linarith [mul_comm (A.ncard : ℝ)
    (max (g (max n₀ (t 0))) 0 + 2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k))]

private noncomputable def chooseNextGoodRadius {G : SimpleGraph V} [G.LocallyFinite]
    {phi : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} (hG : G.HasSparseHubs phi n₀)
    (hg_mono : Monotone g) (hphi_mono : Monotone phi) (hphi_pos : ∀ n : ℕ, 0 < phi n)
    (ht_mono : StrictMono t) (hsumm : Summable fun k : ℕ ↦ max (g (t (k + 1))) 0 / phi (t k))
    (x : V) (r₀ : ℕ) : ℕ :=
  Classical.choose
    (exists_good_radius_of_hasSparseHubs hG hg_mono hphi_mono hphi_pos ht_mono hsumm x r₀)

private noncomputable def sparseHubsTemperedSeq {G : SimpleGraph V} [G.LocallyFinite]
    {phi : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} (hG : G.HasSparseHubs phi n₀)
    (hg_mono : Monotone g) (hphi_mono : Monotone phi) (hphi_pos : ∀ n : ℕ, 0 < phi n)
    (ht_mono : StrictMono t) (hsumm : Summable fun k : ℕ ↦ max (g (t (k + 1))) 0 / phi (t k))
    (x : V) : ℕ → ℕ
  | 0 => chooseNextGoodRadius hG hg_mono hphi_mono hphi_pos ht_mono hsumm x 0
  | k + 1 =>
    chooseNextGoodRadius hG hg_mono hphi_mono hphi_pos ht_mono hsumm x
      (sparseHubsTemperedSeq hG hg_mono hphi_mono hphi_pos ht_mono hsumm x k)

/-- **Sparse-hubs temperedness theorem**: if `G` satisfies `HasSparseHubs G phi n₀`, `g` is
monotone, `phi` is monotone and strictly positive, `t` is strictly increasing, and
`∑' k, max (g (t (k + 1))) 0 / phi (t k)` converges, then `G` is
`(g, max (g (max n₀ (t 0))) 0 + 2 * ∑' k, max (g (t (k + 1))) 0 / phi (t k))`-tempered, where
`max (g (max n₀ (t 0))) 0` bounds the contribution of vertices of degree below
`max n₀ (t 0)`. -/
theorem exists_isTempered_of_hasSparseHubs {G : SimpleGraph V} [G.LocallyFinite]
    {phi : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} (hG : G.HasSparseHubs phi n₀)
    (hg_mono : Monotone g) (hphi_mono : Monotone phi) (hphi_pos : ∀ n : ℕ, 0 < phi n)
    (ht_mono : StrictMono t) (hsumm : Summable fun k : ℕ ↦ max (g (t (k + 1))) 0 / phi (t k)) :
    G.IsTempered g
      (max (g (max n₀ (t 0))) 0 + 2 * ∑' k : ℕ, max (g (t (k + 1))) 0 / phi (t k)) := by
  intro x
  let N := sparseHubsTemperedSeq hG hg_mono hphi_mono hphi_pos ht_mono hsumm x
  refine ⟨N, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_, fun k A hA ↦ ?_⟩
  · exact (Classical.choose_spec (exists_good_radius_of_hasSparseHubs
      hG hg_mono hphi_mono hphi_pos ht_mono hsumm x (N k))).1
  · cases k with
    | zero =>
      exact (Classical.choose_spec (exists_good_radius_of_hasSparseHubs
        hG hg_mono hphi_mono hphi_pos ht_mono hsumm x 0)).2.1
    | succ k =>
      exact (Classical.choose_spec (exists_good_radius_of_hasSparseHubs
        hG hg_mono hphi_mono hphi_pos ht_mono hsumm x (N k))).2.1
  · cases k with
    | zero =>
      exact (Classical.choose_spec (exists_good_radius_of_hasSparseHubs
        hG hg_mono hphi_mono hphi_pos ht_mono hsumm x 0)).2.2 A hA
    | succ k =>
      exact (Classical.choose_spec (exists_good_radius_of_hasSparseHubs
        hG hg_mono hphi_mono hphi_pos ht_mono hsumm x (N k))).2.2 A hA

/-- Non-negative test-function specialization of
`SimpleGraph.exists_isTempered_of_hasSparseHubs`. -/
theorem isTempered_of_hasSparseHubs_nonneg {G : SimpleGraph V} [G.LocallyFinite]
    {phi : ℕ → ℝ} {n₀ : ℕ} {g : ℕ → ℝ} {t : ℕ → ℕ} (hG : G.HasSparseHubs phi n₀)
    (hg_mono : Monotone g) (hg_nonneg : ∀ n : ℕ, 0 ≤ g n)
    (hphi_mono : Monotone phi) (hphi_pos : ∀ n : ℕ, 0 < phi n)
    (ht_mono : StrictMono t) (hsumm : Summable fun k : ℕ ↦ g (t (k + 1)) / phi (t k)) :
    G.IsTempered g (g (max n₀ (t 0)) + 2 * ∑' k : ℕ, g (t (k + 1)) / phi (t k)) := by
  have hmax : ∀ n : ℕ, max (g n) 0 = g n := fun n ↦ max_eq_left (hg_nonneg n)
  have hsumm' : Summable fun k : ℕ ↦ max (g (t (k + 1))) 0 / phi (t k) := by
    simpa only [hmax] using hsumm
  have ht := exists_isTempered_of_hasSparseHubs hG hg_mono hphi_mono hphi_pos ht_mono hsumm'
  simpa only [hmax] using ht

end SparseHubs

section Witnesses

/-- Every `intLineGraph` vertex `v : ℤ` has degree `2`, so `intLineGraph` is `(g, a)`-tempered
whenever `g 2 ≤ a`. -/
theorem isTempered_intLineGraph_of_le {g : ℕ → ℝ} {a : ℝ} (hga : g 2 ≤ a) :
    intLineGraph.IsTempered g a :=
  intLineGraph.isTempered_of_forall_degree_le fun v ↦
    (degree_intLineGraph v).symm ▸ hga

/-- Positive bounded-degree witness: `SimpleGraph.intLineGraph` is
`(fun n ↦ Real.log n, Real.log 2)`-tempered. -/
theorem isTempered_intLineGraph :
    intLineGraph.IsTempered (fun n : ℕ ↦ Real.log n) (Real.log 2) :=
  isTempered_intLineGraph_of_le le_rfl

/-- Adjacency relation for `SimpleGraph.sparseCombGraph`: `intLineGraph` on `ℤ` with `m + 1`
pendant leaves attached at each hub `2 ^ (m + 4)`. -/
def sparseCombAdj :
    (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) → (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) → Prop
  | Sum.inl a, Sum.inl b => |a - b| = 1
  | Sum.inl a, Sum.inr ⟨m, _⟩ => a = (2 ^ (m + 4) : ℤ)
  | Sum.inr ⟨m, _⟩, Sum.inl a => a = (2 ^ (m + 4) : ℤ)
  | Sum.inr _, Sum.inr _ => False

/-- Infinite locally finite unbounded-degree tempered graph: `intLineGraph` on `ℤ` with `m + 1`
pendant leaves attached to `2 ^ (m + 4)` for each `m : ℕ`. -/
def sparseCombGraph : SimpleGraph (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) where
  Adj := sparseCombAdj
  symm := ⟨fun u v h ↦ by
    rcases u with a | ⟨m, i⟩ <;> rcases v with b | ⟨n, j⟩ <;> simp only [sparseCombAdj] at h ⊢
    · rwa [abs_sub_comm]
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with a | ⟨m, i⟩ <;> simp only [sparseCombAdj] at h
    · norm_num at h⟩

/-- Definitional adjacency characterization in `SimpleGraph.sparseCombGraph`. -/
@[simp, grind =]
lemma sparseCombGraph_adj {u v : ℤ ⊕ (Σ m : ℕ, Fin (m + 1))} :
    sparseCombGraph.Adj u v ↔ sparseCombAdj u v := Iff.rfl

/-- Decidable adjacency for `SimpleGraph.sparseCombAdj`. -/
instance instDecidableSparseCombAdj :
    ∀ u v : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)), Decidable (sparseCombAdj u v)
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (|a - b| = 1))
  | Sum.inl a, Sum.inr ⟨m, _⟩ => inferInstanceAs (Decidable (a = (2 ^ (m + 4) : ℤ)))
  | Sum.inr ⟨m, _⟩, Sum.inl a => inferInstanceAs (Decidable (a = (2 ^ (m + 4) : ℤ)))
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Adjacency in `SimpleGraph.sparseCombGraph` is decidable. -/
instance instDecidableRelSparseCombGraphAdj : DecidableRel sparseCombGraph.Adj := fun u v ↦
  decidable_of_iff (sparseCombAdj u v) sparseCombGraph_adj.symm

/-- Explicit neighbor finset for `SimpleGraph.sparseCombGraph`. -/
def sparseCombNeighborFinset :
    (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) → Finset (ℤ ⊕ (Σ m : ℕ, Fin (m + 1)))
  | Sum.inl a =>
    {Sum.inl (a - 1), Sum.inl (a + 1)} ∪
      (Finset.range a.toNat).biUnion fun m ↦
        if a = (2 ^ (m + 4) : ℤ) then
          Finset.univ.image fun i : Fin (m + 1) ↦ Sum.inr ⟨m, i⟩
        else ∅
  | Sum.inr ⟨m, _⟩ => {Sum.inl (2 ^ (m + 4) : ℤ)}

private lemma mem_sparseCombNeighborFinset (u v : ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) :
    v ∈ sparseCombNeighborFinset u ↔ sparseCombGraph.Adj u v := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      simp only [sparseCombNeighborFinset, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_range, sparseCombGraph_adj,
        sparseCombAdj]
      constructor
      · rintro ((h | h) | ⟨m, _, hm⟩)
        · obtain ⟨rfl⟩ := Sum.inl.inj h
          norm_num
        · obtain ⟨rfl⟩ := Sum.inl.inj h
          norm_num
        · split_ifs at hm <;> simp at hm
      · intro hab
        left
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hab
        rcases hab with h | h
        · left; congr 1; omega
        · right; congr 1; omega
    | inr p =>
      rcases p with ⟨m, i⟩
      simp only [sparseCombNeighborFinset, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, or_self, Finset.mem_biUnion, Finset.mem_range,
        false_or, sparseCombGraph_adj, sparseCombAdj]
      constructor
      · rintro ⟨m', _, hm'⟩
        split_ifs at hm' with hpow
        · simp only [Finset.mem_image, Finset.mem_univ, Sum.inr.injEq, Sigma.mk.inj_iff,
            true_and] at hm'
          obtain ⟨i', rfl, _⟩ := hm'
          exact hpow
        · simp at hm'
      · intro hpow
        refine ⟨m, ?_, ?_⟩
        · have hm_lt : m < 2 ^ (m + 4) := by
            calc m < m + 4 := by omega
              _ < 2 ^ (m + 4) := Nat.lt_two_pow_self
          have ha_nonneg : (0 : ℤ) ≤ (2 ^ (m + 4) : ℤ) := by positivity
          have ha_toNat : a.toNat = 2 ^ (m + 4) := by rw [hpow]; norm_cast
          omega
        · simp only [hpow, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  | inr p =>
    rcases p with ⟨m, i⟩
    cases v with
    | inl b =>
      simp only [sparseCombNeighborFinset, Finset.mem_singleton, Sum.inl.injEq,
        sparseCombGraph_adj, sparseCombAdj]
    | inr q =>
      simp [sparseCombNeighborFinset, sparseCombAdj]

/-- `SimpleGraph.sparseCombGraph` is locally finite. -/
instance instLocallyFiniteSparseCombGraph : LocallyFinite sparseCombGraph :=
  fun u ↦ Fintype.ofFinset (sparseCombNeighborFinset u) fun v ↦ by
    rw [mem_neighborSet, mem_sparseCombNeighborFinset]

/-- `SimpleGraph.sparseCombGraph` is connected. -/
theorem connected_sparseCombGraph : sparseCombGraph.Connected := by
  have hreach_zero : ∀ u : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)),
      sparseCombGraph.Reachable (Sum.inl 0) u := by
    let hemb : intLineGraph →g sparseCombGraph :=
      { toFun := Sum.inl
        map_rel' := fun h ↦ sparseCombGraph_adj.mpr (intLineGraph_adj.mp h) }
    intro u
    cases u with
    | inl a => exact (connected_intLineGraph.preconnected 0 a).map hemb
    | inr p =>
      rcases p with ⟨m, i⟩
      have h1 : sparseCombGraph.Reachable (Sum.inl 0) (Sum.inl (2 ^ (m + 4) : ℤ)) :=
        (connected_intLineGraph.preconnected 0 (2 ^ (m + 4) : ℤ)).map hemb
      have h2 : sparseCombGraph.Adj (Sum.inl (2 ^ (m + 4) : ℤ)) (Sum.inr ⟨m, i⟩) := by
        simp [sparseCombAdj]
      exact h1.trans h2.reachable
  exact @Connected.mk _ _ (fun u v ↦ (hreach_zero u).symm.trans (hreach_zero v)) ⟨Sum.inl 0⟩

/-- At each hub `Sum.inl (2 ^ (m + 4))`, `sparseCombGraph` has degree `m + 3`. -/
theorem degree_sparseCombGraph_hub (m : ℕ) :
    sparseCombGraph.degree (Sum.inl (2 ^ (m + 4) : ℤ)) = m + 3 := by
  have hcard : sparseCombGraph.degree (Sum.inl (2 ^ (m + 4) : ℤ)) =
      (sparseCombNeighborFinset (Sum.inl (2 ^ (m + 4) : ℤ))).card := by
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext v
    rw [mem_neighborFinset, mem_sparseCombNeighborFinset]
  rw [hcard]
  have hrange : ((Finset.range ((2 ^ (m + 4) : ℤ).toNat)).biUnion fun m' ↦
      if (2 ^ (m + 4) : ℤ) = (2 ^ (m' + 4) : ℤ) then
        Finset.univ.image fun i : Fin (m' + 1) ↦
          (Sum.inr ⟨m', i⟩ : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)))
      else ∅) =
      Finset.univ.image fun i : Fin (m + 1) ↦
        (Sum.inr ⟨m, i⟩ : ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨m', _, hm'⟩
      split_ifs at hm' with hpow
      · have hnat : 2 ^ (m + 4) = 2 ^ (m' + 4) := by exact_mod_cast hpow
        have hm_eq : m + 4 = m' + 4 := Nat.pow_right_injective (by decide : 1 < 2) hnat
        have hm'eq : m = m' := by omega
        subst hm'eq
        simpa using hm'
      · simp at hm'
    · rintro ⟨i, rfl⟩
      refine ⟨m, ?_, ?_⟩
      · have htoNat : ((2 ^ (m + 4) : ℤ)).toNat = 2 ^ (m + 4) := by norm_cast
        rw [htoNat]
        calc m < m + 4 := by omega
          _ < 2 ^ (m + 4) := Nat.lt_two_pow_self
      · simp
  simp only [sparseCombNeighborFinset, hrange]
  have hdisj : Disjoint
      ({Sum.inl ((2 ^ (m + 4) : ℤ) - 1), Sum.inl ((2 ^ (m + 4) : ℤ) + 1)} :
        Finset (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))))
      (Finset.univ.image fun i : Fin (m + 1) ↦ Sum.inr ⟨m, i⟩) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv2
    rcases hv2 with ⟨i, rfl⟩
    rcases hv1 with h | h <;> cases h
  rw [Finset.card_union_of_disjoint hdisj]
  have hpair : ({Sum.inl ((2 ^ (m + 4) : ℤ) - 1), Sum.inl ((2 ^ (m + 4) : ℤ) + 1)} :
      Finset (ℤ ⊕ (Σ m : ℕ, Fin (m + 1)))).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := Sum.inl.inj h
    omega
  have himg : (Finset.univ.image fun i : Fin (m + 1) ↦
      (Sum.inr ⟨m, i⟩ : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)))).card = m + 1 := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ by
      have := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
      exact eq_of_heq this.2, Finset.card_fin]
  omega

private lemma degree_sparseCombGraph_eq (u : ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) :
    (∃ m : ℕ, u = Sum.inl (2 ^ (m + 4) : ℤ) ∧ sparseCombGraph.degree u = m + 3) ∨
      sparseCombGraph.degree u ≤ 2 := by
  cases u with
  | inr p =>
    right
    rcases p with ⟨m, i⟩
    have hcard : sparseCombGraph.degree (Sum.inr ⟨m, i⟩) =
        (sparseCombNeighborFinset (Sum.inr ⟨m, i⟩)).card := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
    rw [hcard]
    simp [sparseCombNeighborFinset]
  | inl a =>
    by_cases hex : ∃ m : ℕ, a = (2 ^ (m + 4) : ℤ)
    · left
      obtain ⟨m, rfl⟩ := hex
      exact ⟨m, rfl, degree_sparseCombGraph_hub m⟩
    · right
      have hcard : sparseCombGraph.degree (Sum.inl a) =
          (sparseCombNeighborFinset (Sum.inl a)).card := by
        rw [← card_neighborFinset_eq_degree]
        congr 1
        ext v
        simp [mem_neighborFinset, mem_sparseCombNeighborFinset]
      rw [hcard]
      have hbi : ((Finset.range a.toNat).biUnion fun m ↦
          if a = (2 ^ (m + 4) : ℤ) then
            Finset.univ.image fun i : Fin (m + 1) ↦
              (Sum.inr ⟨m, i⟩ : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)))
          else ∅) = ∅ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.notMem_empty, iff_false, not_exists,
          not_and]
        intro m _
        have hne : a ≠ (2 ^ (m + 4) : ℤ) := fun h ↦ hex ⟨m, h⟩
        simp [hne]
      simp only [sparseCombNeighborFinset, hbi, Finset.union_empty]
      exact (Finset.card_insert_le _ _).trans (by simp)

/-- `SimpleGraph.sparseCombGraph` has unbounded vertex degrees. -/
theorem unbounded_degree_sparseCombGraph :
    ∀ d : ℕ, ∃ v : ℤ ⊕ (Σ m : ℕ, Fin (m + 1)), d ≤ sparseCombGraph.degree v := fun d ↦
  ⟨Sum.inl (2 ^ (d + 4) : ℤ), by rw [degree_sparseCombGraph_hub d]; omega⟩

private def sparseCombProj : (ℤ ⊕ (Σ m : ℕ, Fin (m + 1))) → ℤ
  | Sum.inl a => a
  | Sum.inr ⟨m, _⟩ => (2 ^ (m + 4) : ℤ)

private lemma natAbs_proj_sub_le_length {u v : ℤ ⊕ (Σ m : ℕ, Fin (m + 1))}
    (p : sparseCombGraph.Walk u v) :
    (sparseCombProj u - sparseCombProj v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hstep : (sparseCombProj a - sparseCombProj b).natAbs ≤ 1 := by
      rcases a with x | ⟨m, i⟩
      · rcases b with y | ⟨n, j⟩
        · simp only [sparseCombGraph_adj, sparseCombAdj] at hab
          rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hab
          simp only [sparseCombProj]
          omega
        · simp only [sparseCombGraph_adj, sparseCombAdj] at hab
          simp only [sparseCombProj, hab, sub_self, Int.natAbs_zero, zero_le_one]
      · rcases b with y | ⟨n, j⟩
        · simp only [sparseCombGraph_adj, sparseCombAdj] at hab
          simp only [sparseCombProj, hab, sub_self, Int.natAbs_zero, zero_le_one]
        · simp only [sparseCombGraph_adj, sparseCombAdj] at hab
    simp only [Walk.length_cons]
    have htri : (sparseCombProj a - sparseCombProj c).natAbs ≤
        (sparseCombProj a - sparseCombProj b).natAbs +
          (sparseCombProj b - sparseCombProj c).natAbs := by
      have := Int.natAbs_add_le (sparseCombProj a - sparseCombProj b)
        (sparseCombProj b - sparseCombProj c)
      simpa [sub_add_sub_cancel] using this
    omega

/-- `SimpleGraph.sparseCombGraph` belongs to $\mathbb{G}_-(2^n)$ with threshold `n₀ = 3`. -/
theorem hasSparseHubs_sparseCombGraph :
    sparseCombGraph.HasSparseHubs (fun n : ℕ ↦ (2 : ℝ) ^ n) 3 := by
  intro x y hne hmin p
  have hx3 : 3 ≤ sparseCombGraph.degree x := le_trans hmin (min_le_left _ _)
  have hy3 : 3 ≤ sparseCombGraph.degree y := le_trans hmin (min_le_right _ _)
  rcases degree_sparseCombGraph_eq x with ⟨m₁, rfl, hdeg₁⟩ | hle₁
  · rcases degree_sparseCombGraph_eq y with ⟨m₂, rfl, hdeg₂⟩ | hle₂
    · have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (by rw [h])
      have hproj : (sparseCombProj (Sum.inl (2 ^ (m₁ + 4) : ℤ)) -
          sparseCombProj (Sum.inl (2 ^ (m₂ + 4) : ℤ))).natAbs ≤ p.length :=
        natAbs_proj_sub_le_length p
      simp only [sparseCombProj] at hproj
      rw [hdeg₁, hdeg₂]
      have hpow_le : 2 ^ (min (m₁ + 3) (m₂ + 3)) ≤ p.length := by
        rcases lt_or_gt_of_ne hm_ne with hlt | hlt
        · have hmin_eq : min (m₁ + 3) (m₂ + 3) = m₁ + 3 := by omega
          rw [hmin_eq]
          have hpow : 4 * 2 ^ (m₁ + 3) ≤ 2 ^ (m₂ + 4) := by
            calc 4 * 2 ^ (m₁ + 3) = 2 ^ (m₁ + 5) := by ring
              _ ≤ 2 ^ (m₂ + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hpow2 : 2 ^ (m₁ + 4) = 2 * 2 ^ (m₁ + 3) := by ring
          have hle_nat : 2 ^ (m₁ + 4) ≤ 2 ^ (m₂ + 4) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hcast : ((2 ^ (m₂ + 4) - 2 ^ (m₁ + 4) : ℕ) : ℤ) =
              (2 ^ (m₂ + 4) : ℤ) - (2 ^ (m₁ + 4) : ℤ) := by
            rw [Nat.cast_sub hle_nat]; push_cast; rfl
          have hdiff : ((2 ^ (m₁ + 4) : ℤ) - (2 ^ (m₂ + 4) : ℤ)).natAbs =
              2 ^ (m₂ + 4) - 2 ^ (m₁ + 4) := by
            rw [← Int.natAbs_neg, neg_sub, ← hcast, Int.natAbs_natCast]
          rw [hdiff] at hproj
          omega
        · have hmin_eq : min (m₁ + 3) (m₂ + 3) = m₂ + 3 := by omega
          rw [hmin_eq]
          have hpow : 4 * 2 ^ (m₂ + 3) ≤ 2 ^ (m₁ + 4) := by
            calc 4 * 2 ^ (m₂ + 3) = 2 ^ (m₂ + 5) := by ring
              _ ≤ 2 ^ (m₁ + 4) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hpow2 : 2 ^ (m₂ + 4) = 2 * 2 ^ (m₂ + 3) := by ring
          have hle_nat : 2 ^ (m₂ + 4) ≤ 2 ^ (m₁ + 4) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hcast : ((2 ^ (m₁ + 4) - 2 ^ (m₂ + 4) : ℕ) : ℤ) =
              (2 ^ (m₁ + 4) : ℤ) - (2 ^ (m₂ + 4) : ℤ) := by
            rw [Nat.cast_sub hle_nat]; push_cast; rfl
          have hdiff : ((2 ^ (m₁ + 4) : ℤ) - (2 ^ (m₂ + 4) : ℤ)).natAbs =
              2 ^ (m₁ + 4) - 2 ^ (m₂ + 4) := by
            rw [← hcast, Int.natAbs_natCast]
          rw [hdiff] at hproj
          omega
      have hcast : ((2 ^ (min (m₁ + 3) (m₂ + 3)) : ℕ) : ℝ) ≤ (p.length : ℝ) := by
        exact_mod_cast hpow_le
      simpa using hcast
    · omega
  · omega

/-- Positive unbounded-degree tempered witness: `SimpleGraph.sparseCombGraph` is
`(fun n ↦ Real.log n, a)`-tempered for some `a : ℝ`, proved via
`SimpleGraph.exists_isTempered_of_hasSparseHubs`. -/
theorem exists_isTempered_sparseCombGraph :
    ∃ a : ℝ, sparseCombGraph.IsTempered (fun n : ℕ ↦ Real.log n) a := by
  let g_id : ℕ → ℝ := fun n ↦ (n : ℝ)
  let phi : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  let t : ℕ → ℕ := fun k ↦ 2 ^ k
  have hg_mono : Monotone g_id := fun _ _ h ↦ Nat.cast_le.mpr h
  have hphi_mono : Monotone phi := fun _ _ h ↦ pow_le_pow_right₀ (by norm_num) h
  have hphi_pos : ∀ n : ℕ, 0 < phi n := fun n ↦ by positivity
  have ht_mono : StrictMono t := fun _ _ h ↦ Nat.pow_lt_pow_right (by norm_num) h
  have h2k : ∀ k : ℕ, 2 * k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · norm_num
      · have h1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have h2 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) h1
        calc 2 * (k + 1) = 2 * k + 2 := by ring
          _ ≤ 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
  have hsumm : Summable fun k : ℕ ↦ max (g_id (t (k + 1))) 0 / phi (t k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_two).mul_left 2)
    have hmax : max (g_id (t (k + 1))) 0 = ((2 ^ (k + 1) : ℕ) : ℝ) :=
      max_eq_left (Nat.cast_nonneg _)
    rw [hmax]
    have hpow_le : (2 : ℝ) ^ (2 * k) ≤ (2 : ℝ) ^ (2 ^ k) :=
      pow_le_pow_right₀ (by norm_num) (h2k k)
    calc (((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (2 ^ k)
        = (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 ^ k) := by norm_cast
      _ ≤ (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      _ = 2 * (1 / 2 : ℝ) ^ k := by
          have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ', show 2 * k = k + k from two_mul k, pow_add, one_div, inv_pow]
          field_simp [hpos]
  have htemp_id :=
    exists_isTempered_of_hasSparseHubs hasSparseHubs_sparseCombGraph hg_mono hphi_mono hphi_pos
      ht_mono hsumm
  have hlog_le : ∀ n : ℕ, Real.log n ≤ g_id n := fun n ↦ by
    cases n with
    | zero => simp [g_id]
    | succ n =>
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  exact ⟨_, htemp_id.mono_fun hlog_le⟩

/-- Vertex invariant for the factorial-degree rooted tree `SimpleGraph.factorialTree`: lists
`l : List ℕ` (ordered child-to-root) where each branching index `k` satisfies
`k < (l'.length + 1)!`. -/
inductive IsFactPath : List ℕ → Prop
  | nil : IsFactPath []
  | cons {k : ℕ} {l : List ℕ} : k < (l.length + 1).factorial → IsFactPath l → IsFactPath (k :: l)

/-- Characterization of `SimpleGraph.IsFactPath` on a cons list `k :: l`. -/
lemma isFactPath_cons_iff {k : ℕ} {l : List ℕ} :
    IsFactPath (k :: l) ↔ k < (l.length + 1).factorial ∧ IsFactPath l := by
  constructor
  · intro h
    cases h with
    | cons hk hl => exact ⟨hk, hl⟩
  · rintro ⟨hk, hl⟩
    exact IsFactPath.cons hk hl

private lemma isFactPath_replicate_zero (n : ℕ) : IsFactPath (List.replicate n 0) := by
  induction n with
  | zero => exact IsFactPath.nil
  | succ n ih => exact IsFactPath.cons (Nat.factorial_pos _) ih

/-- Rooted tree whose vertices at depth `l` have `(l + 1)!` children (hence degree at least
`(l + 1)!`), serving as the negative witness for temperedness. -/
def factorialTree : SimpleGraph {l : List ℕ // IsFactPath l} where
  Adj u v := (∃ k : ℕ, v.val = k :: u.val) ∨ (∃ k : ℕ, u.val = k :: v.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      · have := congrArg List.length hk
        simp only [List.length_cons] at this
        omega⟩

/-- Definitional adjacency characterization in `SimpleGraph.factorialTree`. -/
@[simp, grind =]
lemma factorialTree_adj {u v : {l : List ℕ // IsFactPath l}} :
    factorialTree.Adj u v ↔ (∃ k : ℕ, v.val = k :: u.val) ∨ (∃ k : ℕ, u.val = k :: v.val) := Iff.rfl

/-- Parent neighbor finset helper for `SimpleGraph.factorialTree`. -/
def factorialTreeParent : ∀ l : List ℕ, IsFactPath l → Finset {l : List ℕ // IsFactPath l}
  | [], _ => ∅
  | _ :: l', hl => {⟨l', (isFactPath_cons_iff.mp hl).2⟩}

/-- Explicit neighbor finset for `SimpleGraph.factorialTree`. -/
def factorialTreeNeighborFinset (u : {l : List ℕ // IsFactPath l}) :
    Finset {l : List ℕ // IsFactPath l} :=
  let children : Finset {l : List ℕ // IsFactPath l} :=
    (Finset.range (u.val.length + 1).factorial).attach.image fun ⟨k, hk⟩ ↦
      ⟨k :: u.val, IsFactPath.cons (Finset.mem_range.mp hk) u.property⟩
  children ∪ factorialTreeParent u.val u.property

private lemma mem_factorialTreeNeighborFinset (u v : {l : List ℕ // IsFactPath l}) :
    v ∈ factorialTreeNeighborFinset u ↔ factorialTree.Adj u v := by
  classical
  rcases u with ⟨u, hu⟩
  simp only [factorialTreeNeighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists, Finset.mem_range, factorialTree_adj]
  constructor
  · rintro (⟨k, _, rfl⟩ | hp)
    · exact Or.inl ⟨k, rfl⟩
    · cases u with
      | nil => simp [factorialTreeParent] at hp
      | cons k l' =>
        simp only [factorialTreeParent, Finset.mem_singleton] at hp
        subst hp
        exact Or.inr ⟨k, rfl⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · left
      have hv2 : IsFactPath (k :: u) := hk ▸ v.property
      refine ⟨k, (isFactPath_cons_iff.mp hv2).1, ?_⟩
      exact Subtype.ext hk.symm
    · right
      cases u with
      | nil => simp at hk
      | cons k' l' =>
        simp only [List.cons.injEq] at hk
        simp only [factorialTreeParent, Finset.mem_singleton]
        exact Subtype.ext hk.2.symm

/-- `SimpleGraph.factorialTree` is locally finite. -/
instance instLocallyFiniteFactorialTree : LocallyFinite factorialTree :=
  fun u ↦ Fintype.ofFinset (factorialTreeNeighborFinset u) fun v ↦ by
    rw [mem_neighborSet, mem_factorialTreeNeighborFinset]

/-- `SimpleGraph.factorialTree` is connected. -/
theorem connected_factorialTree : factorialTree.Connected := by
  have hreach_root : ∀ l : List ℕ, ∀ hl : IsFactPath l,
      factorialTree.Reachable ⟨[], IsFactPath.nil⟩ ⟨l, hl⟩ := by
    intro l
    induction l with
    | nil => intro _; exact Reachable.refl _
    | cons k l ih =>
      intro hl
      have hl' := (isFactPath_cons_iff.mp hl).2
      have hadj : factorialTree.Adj ⟨l, hl'⟩ ⟨k :: l, hl⟩ :=
        factorialTree_adj.mpr (Or.inl ⟨k, rfl⟩)
      exact (ih hl').trans hadj.reachable
  exact @Connected.mk _ _
    (fun u v ↦ (hreach_root u.val u.property).symm.trans (hreach_root v.val v.property))
    ⟨⟨[], IsFactPath.nil⟩⟩

/-- Every vertex at depth `v.1.length` in `SimpleGraph.factorialTree` has degree at least
`(v.1.length + 1)!`. -/
theorem le_degree_factorialTree (v : {l : List ℕ // IsFactPath l}) :
    (v.val.length + 1).factorial ≤ factorialTree.degree v := by
  classical
  let f : Fin (v.val.length + 1).factorial → {l : List ℕ // IsFactPath l} :=
    fun k ↦ ⟨k.val :: v.val, IsFactPath.cons k.isLt v.property⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (List.cons.inj (congrArg Subtype.val hab)).1
  have hsub : Finset.univ.image f ⊆ factorialTree.neighborFinset v := by
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    rw [mem_neighborFinset]
    exact factorialTree_adj.mpr (Or.inl ⟨k.val, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_fin,
    card_neighborFinset_eq_degree] at hcard

private def factTreeRay (n : ℕ) : {l : List ℕ // IsFactPath l} :=
  ⟨List.replicate n 0, isFactPath_replicate_zero n⟩

private lemma factTreeRay_inj : Function.Injective factTreeRay := fun a b hab ↦ by
  have := congrArg (fun x ↦ x.val.length) hab
  simpa [factTreeRay] using this

private def factTreeRayWalk : ∀ n : ℕ, factorialTree.Walk (factTreeRay 0) (factTreeRay n)
  | 0 => Walk.nil
  | n + 1 => (factTreeRayWalk n).concat (factorialTree_adj.mpr (Or.inl ⟨0, rfl⟩))

private lemma length_factTreeRayWalk (n : ℕ) : (factTreeRayWalk n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factTreeRayWalk, ih]

private lemma mem_support_factTreeRayWalk_iff (n : ℕ) (v : {l : List ℕ // IsFactPath l}) :
    v ∈ (factTreeRayWalk n).support ↔ ∃ m : ℕ, m ≤ n ∧ v = factTreeRay m := by
  induction n with
  | zero =>
    simp only [factTreeRayWalk, Walk.support_nil, List.mem_singleton, Nat.le_zero]
    exact ⟨fun h ↦ ⟨0, rfl, h⟩, fun ⟨_, hm, h⟩ ↦ hm ▸ h⟩
  | succ n ih =>
    rw [factTreeRayWalk, Walk.concat_eq_append, Walk.support_append]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
      List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨m, hm, rfl⟩ | rfl)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · left; exact ⟨m, by omega, rfl⟩
      · right; rw [heq]

private lemma isPath_factTreeRayWalk (n : ℕ) : (factTreeRayWalk n).IsPath := by
  rw [Walk.isPath_def]
  induction n with
  | zero => simp [factTreeRayWalk]
  | succ n ih =>
    rw [factTreeRayWalk, Walk.concat_eq_append, Walk.support_append]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun v hv1 w hw ↦ ?_⟩
    rw [List.mem_singleton] at hw
    subst hw
    intro hvw
    subst hvw
    obtain ⟨m, hm, heq⟩ := (mem_support_factTreeRayWalk_iff n _).mp hv1
    have hlen := congrArg (fun x ↦ x.val.length) heq
    simp only [factTreeRay, List.length_replicate] at hlen
    omega

private lemma two_pow_le_succ_factorial (l : ℕ) : 2 ^ l ≤ (l + 1).factorial := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc 2 ^ l * 2 ≤ (l + 1).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (l + 1).factorial * (l + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (l + 2) * (l + 1).factorial := Nat.mul_comm _ _

private lemma sum_range_nat_cast_real (r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), (i : ℝ) = (r : ℝ) * ((r : ℝ) + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Negative witness: `SimpleGraph.factorialTree` is NOT `(fun n ↦ Real.log n, a)`-tempered
for any `a : ℝ`. -/
theorem not_isTempered_factorialTree (a : ℝ) :
    ¬ factorialTree.IsTempered (fun n : ℕ ↦ Real.log n) a := by
  intro htemp
  obtain ⟨N, hN⟩ := htemp (factTreeRay 0)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * a / Real.log 2)
  let r : ℕ := N k
  have hk_le_r : k ≤ r := hN.1.id_le k
  let p := factTreeRayWalk r
  let A : Set {l : List ℕ // IsFactPath l} := {v | v ∈ p.support}
  have hp_path : p.IsPath := isPath_factTreeRayWalk r
  have hp_mem : (⟨factTreeRay r, p⟩ : Σ y, factorialTree.Walk (factTreeRay 0) y) ∈
      factorialTree.ballSimplePaths (factTreeRay 0) r := by
    refine ⟨hp_path, (length_factTreeRayWalk r).ge, fun v hv ↦ ?_⟩
    obtain ⟨m, hm, rfl⟩ := (mem_support_factTreeRayWalk_iff r v).mp hv
    rw [mem_metricBall_iff]
    exact (factTreeRayWalk m).edist_le.trans (by rw [length_factTreeRayWalk m]; exact_mod_cast hm)
  have hA_fam : A ∈ factorialTree.animalFamily (factTreeRay 0) r :=
    factorialTree.support_mem_animalFamily_of_mem_ballSimplePaths hp_mem
  have hA_avg_le : factorialTree.animalAvg (fun n : ℕ ↦ Real.log n) A ≤ a := hN.2.2 k A hA_fam
  have hA_fin := (isAnimal_walk_support p).finite
  have hA_card : A.ncard = r + 1 := by
    rw [ncard_support_of_isPath hp_path, length_factTreeRayWalk r]
  have hsum_eq : ∑ v ∈ hA_fin.toFinset, Real.log (factorialTree.degree v) =
      ∑ i ∈ Finset.range (r + 1), Real.log (factorialTree.degree (factTreeRay i)) := by
    refine (Finset.sum_bij (fun i _ ↦ factTreeRay i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [hA_fin.mem_toFinset]
      exact (mem_support_factTreeRayWalk_iff r _).mpr
        ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩
    · intro i _ j _ hij
      exact factTreeRay_inj hij
    · intro v hv
      obtain ⟨m, hm, rfl⟩ := (mem_support_factTreeRayWalk_iff r v).mp (hA_fin.mem_toFinset.mp hv)
      exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm), rfl⟩
    · intro _ _
      rfl
  have hterm_ge : ∀ i ∈ Finset.range (r + 1),
      (i : ℝ) * Real.log 2 ≤ Real.log (factorialTree.degree (factTreeRay i)) := by
    intro i _
    have hpow_le : 2 ^ i ≤ factorialTree.degree (factTreeRay i) := by
      calc 2 ^ i ≤ (i + 1).factorial := two_pow_le_succ_factorial i
        _ = ((factTreeRay i).val.length + 1).factorial := by simp [factTreeRay]
        _ ≤ factorialTree.degree (factTreeRay i) := le_degree_factorialTree (factTreeRay i)
    have hpow_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
    calc (i : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ i) := (Real.log_pow 2 i).symm
      _ = Real.log ((2 ^ i : ℕ) : ℝ) := by norm_cast
      _ ≤ Real.log (factorialTree.degree (factTreeRay i)) :=
          Real.log_le_log hpow_pos (by exact_mod_cast hpow_le)
  have hsum_ge : (r : ℝ) * ((r : ℝ) + 1) / 2 * Real.log 2 ≤
      ∑ v ∈ hA_fin.toFinset, Real.log (factorialTree.degree v) := by
    calc (r : ℝ) * ((r : ℝ) + 1) / 2 * Real.log 2
        = (∑ i ∈ Finset.range (r + 1), (i : ℝ)) * Real.log 2 := by
          rw [sum_range_nat_cast_real]
      _ = ∑ i ∈ Finset.range (r + 1), (i : ℝ) * Real.log 2 := Finset.sum_mul ..
      _ ≤ ∑ i ∈ Finset.range (r + 1), Real.log (factorialTree.degree (factTreeRay i)) :=
          Finset.sum_le_sum hterm_ge
      _ = ∑ v ∈ hA_fin.toFinset, Real.log (factorialTree.degree v) := hsum_eq.symm
  have havg_ge :
      (r : ℝ) / 2 * Real.log 2 ≤ factorialTree.animalAvg (fun n : ℕ ↦ Real.log n) A := by
    rw [animalAvg_eq_div_sum factorialTree (fun n : ℕ ↦ Real.log n) hA_fin, hA_card]
    have hpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    calc (r : ℝ) / 2 * Real.log 2 * ((r + 1 : ℕ) : ℝ)
        = (r : ℝ) * ((r : ℝ) + 1) / 2 * Real.log 2 := by push_cast; ring
      _ ≤ ∑ v ∈ hA_fin.toFinset, Real.log (factorialTree.degree v) := hsum_ge
  have hk_lt : a < (r : ℝ) / 2 * Real.log 2 := by
    have hk' : 2 * a / Real.log 2 < (r : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast hk_le_r)
    have hmul : 2 * a < (r : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hk'
    linarith
  linarith

end Witnesses

end SimpleGraph
