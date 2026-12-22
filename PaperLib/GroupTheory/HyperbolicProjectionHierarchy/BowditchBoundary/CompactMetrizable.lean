module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.BowditchBoundary.Basic

/-!
# Compact Metrizability and Polishness of Bowditch Compactifications

Continuation of `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.BowditchBoundary.Basic`,
establishing boundary convergence, the topological embedding of the Gromov boundary into the
Bowditch compactification $\Delta K$, sequential compactness, compactness, metrizability, and
Polishness of $\Delta K$ and of the graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ for any
countable connected Rips-hyperbolic fine simple graph $K$, together with naturality under graph
isomorphisms.

## Main declarations

- `SimpleGraph.BowditchCompactification.isEmbedding_inr`
- `SimpleGraph.Iso.bowditchCompactificationHomeomorph`
- `SimpleGraph.BowditchCompactification.seqCompactSpace`,
  `SimpleGraph.BowditchCompactification.compactSpace`,
  `SimpleGraph.BowditchCompactification.metrizableSpace`,
  `SimpleGraph.BowditchCompactification.polishSpace`,
  `SimpleGraph.BowditchCompactification.isOpen_singleton_inl_of_finite_neighborSet`
- `SimpleGraph.GraphBowditchBoundary`, `SimpleGraph.graphBowditchBoundary_def`,
  `SimpleGraph.isClosed_graphBowditchBoundary`,
  `SimpleGraph.GraphBowditchBoundary.inr`,
  `SimpleGraph.GraphBowditchBoundary.compactSpace`,
  `SimpleGraph.GraphBowditchBoundary.t2Space`,
  `SimpleGraph.GraphBowditchBoundary.metrizableSpace`,
  `SimpleGraph.GraphBowditchBoundary.polishSpace`,
  `SimpleGraph.GraphBowditchBoundary.isEmbedding_inr`
- `SimpleGraph.Iso.graphBowditchBoundaryHomeomorph`

## References

* Chris Karpinski, *Hyperfiniteness of boundary actions of relatively hyperbolic groups*,
  arXiv:2212.00236 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped ENNReal

namespace SimpleGraph

section BowditchGeometry

variable {V : Type*} {K : SimpleGraph V} {δ : ℕ}

/-! ### 4. Boundary Convergence, Embedding of `GromovBoundary`, and Compactness -/

private noncomputable def konigBranch (f : ℕ → ℕ → V)
    (hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite → ∃ v : V, (S ∩ {n | f n i = v}).Infinite) :
    ℕ → {q : V × Set ℕ // q.2.Infinite}
  | 0 =>
    let h := hstep 0 Set.univ Set.infinite_univ
    ⟨(h.choose, Set.univ ∩ {n | f n 0 = h.choose}), h.choose_spec⟩
  | i + 1 =>
    let prev := konigBranch f hstep i
    let h := hstep (i + 1) prev.val.2 prev.property
    ⟨(h.choose, prev.val.2 ∩ {n | f n (i + 1) = h.choose}), h.choose_spec⟩

private lemma getVert_mem_pathCutFinset_of_close {hconn : K.Connected} {hfine : K.IsFine}
    {v x : V} {p : K.Walk v x} (hp : p.IsGeodesic) {ρ : ℕ → V} (hρ : K.IsCombGeodesicRay ρ)
    (hρ0 : ρ 0 = v) {k : ℕ} (hk : k + 2 * δ + 2 ≤ p.length)
    (hclose : K.dist (p.getVert (k + 2 * δ + 2)) (ρ (k + 2 * δ + 2)) ≤ 2 * δ) :
    p.getVert k ∈ pathCutFinset hconn hfine v (ρ (k + 2 * δ + 2)) (k + 4 * δ + 2) := by
  classical
  let t : ℕ := k + 2 * δ + 2
  let α := hconn.geodesicWalk (p.getVert t) (ρ t)
  have hα_len : α.length ≤ 2 * δ := by rw [hconn.geodesicWalk_length]; exact hclose
  let p_pre : K.Walk v (p.getVert k) := p.take k
  let p_mid : K.Walk (p.getVert k) (p.getVert t) :=
    ((p.drop k).take (t - k)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le (by omega)])
  let W_tail : K.Walk (p.getVert k) (ρ t) := p_mid.append α
  let q_tail : K.Walk (p.getVert k) (ρ t) := W_tail.toPath.val
  have hdisj : ∀ w ∈ q_tail.support.tail, w ∉ p_pre.support := fun w hw hw_pre ↦ by
    have hw_W : w ∈ W_tail.support :=
      Walk.support_toPath_subset_support W_tail (List.mem_of_mem_tail hw)
    have hdw_pre : K.dist v w ≤ k := by
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hw_pre
      have hj_le : j ≤ p_pre.length := by rw [Walk.length_support] at hj_lt; omega
      have hj_k : j ≤ k := hj_le.trans (by rw [Walk.take_length]; exact min_le_left _ _)
      have hget := p_pre.getVert_eq_support_getElem hj_le
      rw [Walk.take_getVert, min_eq_right hj_k] at hget
      have hd := hp.dist_getVert (Nat.zero_le j) (by omega)
      rw [Walk.getVert_zero, Nat.sub_zero, hget, hj_eq] at hd; omega
    have hw_ne_pk : w ≠ p.getVert k := fun heq ↦ by
      have hnd := W_tail.toPath.property.support_nodup
      let rec go : ∀ {a b : V} (q : K.Walk a b), q.support.Nodup → w ∈ q.support.tail → w ≠ a
        | _, _, .nil, _, hmem => by simp at hmem
        | a, _, .cons _ r, hnd', hmem => fun heq' ↦ by
          rw [Walk.support_cons, List.nodup_cons] at hnd'
          rw [Walk.support_cons, List.tail_cons] at hmem
          exact hnd'.1 (heq' ▸ hmem)
      exact go q_tail hnd hw heq
    rw [Walk.support_append, List.mem_append] at hw_W
    rcases hw_W with hmid | hα
    · rw [Walk.support_copy] at hmid
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hmid
      have hj_le : j ≤ ((p.drop k).take (t - k)).length := by
        rw [Walk.length_support] at hj_lt; omega
      have hj_tk : j ≤ t - k := hj_le.trans (by rw [Walk.take_length]; exact min_le_left _ _)
      have hget := ((p.drop k).take (t - k)).getVert_eq_support_getElem hj_le
      rw [Walk.take_getVert, min_eq_right hj_tk, Walk.drop_getVert] at hget
      have hd := hp.dist_getVert (Nat.zero_le (k + j)) (by omega)
      rw [Walk.getVert_zero, Nat.sub_zero, hget, hj_eq] at hd
      have hj0 : j = 0 := by omega
      subst hj0; rw [Nat.add_zero] at hget; exact hw_ne_pk (hj_eq.symm.trans hget.symm)
    · have hsum := dist_add_dist_eq_of_mem_geodesic'
        (hconn.isGeodesic_geodesicWalk (p.getVert t) (ρ t)) (List.tail_subset _ hα)
      have hdv_ρ : K.dist v (ρ t) = t := by
        rw [← hρ0, hρ.dist_of_le (Nat.zero_le t), Nat.sub_zero]
      have htri := hconn.dist_triangle (u := v) (v := w) (w := ρ t)
      have hclose' : K.dist (p.getVert t) (ρ t) ≤ 2 * δ := hclose
      omega
  let q : K.Walk v (ρ t) := p_pre.append q_tail
  have hq_path : q.IsPath :=
    isPath_append_of_disjoint_tail (Walk.isPath_of_isSubwalk (p.isSubwalk_take k) hp.isPath)
      W_tail.toPath.property hdisj
  have hq_len : q.length ≤ k + 4 * δ + 2 := by
    have h1 : q_tail.length ≤ W_tail.length := Walk.length_bypass_le_length W_tail
    have hpre_l : p_pre.length ≤ k := by rw [Walk.take_length]; exact min_le_left _ _
    have hmid_l : p_mid.length ≤ 2 * δ + 2 := by
      simp only [p_mid, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
    simp only [q, W_tail, Walk.length_append] at h1 ⊢; omega
  exact support_subset_pathCutFinset hconn hfine hq_path hq_len (p.getVert k)
    (Walk.support_append p_pre q_tail ▸ List.mem_append_left _ p_pre.end_mem_support)

private lemma tendsto_inr_of_extGromovProduct_tendsto_top {hrips : K.IsRipsHyperbolicWith δ}
    (hfine : K.IsFine) (o : V)
    {η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic}
    {z : ℕ → BowditchCompactification hrips o}
    (htend : let _ : MetricSpace V := hrips.connected.metricSpace
      let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
      Tendsto (fun n ↦ Metric.extGromovProduct o (z n).toGromovCompactification (.inr o η))
        atTop (𝓝 ⊤)) :
    Tendsto z atTop (𝓝 (BowditchCompactification.inr hrips o η)) := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  rw [nhds_generateFrom, tendsto_iInf]
  rintro U; rw [tendsto_iInf]; rintro ⟨hηU, v, F, hv, rfl⟩
  rw [tendsto_principal]
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, z n ∉ bowditchBasicSet hrips o v F :=
    Filter.not_eventually.mp hnot
  obtain ⟨φ, hφ_mono, hφ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  have htend_φ : Tendsto (fun n ↦ Metric.extGromovProduct o (z (φ n)).toGromovCompactification
      (.inr o η)) atTop (𝓝 ⊤) := htend.comp hφ_mono.tendsto_atTop
  obtain ⟨ρ, hρ_ray, hρ0, hρ_lim⟩ := nonempty_cgrSet_of_isFine hrips hfine o v η
  have hhit : ∀ n, ∃ (g : ℕ → V) (L : ℕ∞),
      g 0 = v ∧
      (∀ (i j : ℕ), (i : ℕ∞) ≤ L → (j : ℕ∞) ≤ L → K.dist (g i) (g j) = Nat.dist i j) ∧
      (∃ t : ℕ, (t : ℕ∞) ≤ L ∧ g t ∈ F) ∧
      (∀ x : V, z (φ n) = BowditchCompactification.inl hrips o x →
        L = (K.dist v x : ℕ∞) ∧ g (K.dist v x) = x) ∧
      (∀ ζ, z (φ n) = BowditchCompactification.inr hrips o ζ →
        L = ⊤ ∧ ∃ hγ : K.IsCombGeodesicRay g, g 0 = v ∧ hγ.limit hrips o = ζ) := by
    intro n
    have hzn := hφ_not n
    rcases (z (φ n)).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
    · rw [hx, mem_bowditchBasicSet_inl] at hzn; push Not at hzn
      obtain ⟨p, hp, u, huF, hup⟩ := hzn
      obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hup
      have ht_le : t ≤ p.length := by rw [Walk.length_support] at ht_lt; omega
      refine ⟨fun i ↦ p.getVert i, (p.length : ℕ∞), Walk.getVert_zero p,
        fun i j hi hj ↦ ?_, ⟨t, by exact_mod_cast ht_le, ?_⟩, fun x' hx' ↦ ?_, fun ζ' hζ' ↦ ?_⟩
      · have hi' : i ≤ p.length := by exact_mod_cast hi
        have hj' : j ≤ p.length := by exact_mod_cast hj
        rcases le_total i j with hle | hle
        · rw [hp.dist_getVert hle hj', Nat.dist_eq_sub_of_le hle]
        · rw [SimpleGraph.dist_comm, hp.dist_getVert hle hi', Nat.dist_comm,
            Nat.dist_eq_sub_of_le hle]
      · change p.getVert t ∈ F
        rw [p.getVert_eq_support_getElem ht_le, ht_eq]; exact huF
      · obtain rfl : x' = x := BowditchCompactification.inl_inj.mp (hx'.symm.trans hx)
        exact ⟨by rw [hp], by change p.getVert (K.dist v x') = x'; rw [← hp, Walk.getVert_length]⟩
      · exact ((BowditchCompactification.inl_ne_inr x ζ') (hx.symm.trans hζ')).elim
    · rw [hζ, mem_bowditchBasicSet_inr] at hzn; push Not at hzn
      obtain ⟨γ, ⟨hγ_ray, hγ0, hγ_lim⟩, t, htF⟩ := hzn
      refine ⟨γ, ⊤, hγ0, fun i j _ _ ↦ hγ_ray i j, ⟨t, le_top, htF⟩, fun x' hx' ↦ ?_,
        fun ζ' hζ' ↦ ?_⟩
      · exact ((BowditchCompactification.inl_ne_inr x' ζ) (hx'.symm.trans hζ)).elim
      · obtain rfl : ζ' = ζ := BowditchCompactification.inr_inj.mp (hζ'.symm.trans hζ)
        exact ⟨rfl, hγ_ray, hγ0, hγ_lim⟩
  choose g L hg0 hg_iso hg_hit hg_inl hg_inr using hhit
  let R_F : ℕ := F.sup (K.dist v)
  have hhit_le : ∀ n, ∃ t ≤ R_F, (t : ℕ∞) ≤ L n ∧ g n t ∈ F := fun n ↦ by
    obtain ⟨t, htL, htF⟩ := hg_hit n
    have hdt : K.dist v (g n t) = t := by
      rw [← hg0 n, hg_iso n 0 t (by simp) htL, Nat.dist_zero_left]
    exact ⟨t, hdt ▸ Finset.le_sup (f := K.dist v) htF, htL, htF⟩
  have hg_walk : ∀ (n m : ℕ), (m : ℕ∞) ≤ L n →
      ∃ p : K.Walk v (g n m), p.IsGeodesic ∧ ∀ i ≤ m, p.getVert i = g n i := by
    intro n m hm
    induction m with
    | zero =>
      refine ⟨Walk.nil.copy rfl (hg0 n).symm, ?_, fun i hi ↦ ?_⟩
      · rw [Walk.isGeodesic_iff, Walk.length_copy, Walk.length_nil, hg0 n, SimpleGraph.dist_self]
      · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; simp [hg0 n]
    | succ m ih =>
      obtain ⟨p, hp, hp_get⟩ := ih ((Nat.cast_le.mpr (Nat.le_succ m)).trans hm)
      have hadj : K.Adj (g n m) (g n (m + 1)) :=
        (dist_eq_one_iff_adj (G := K)).mp (by
          rw [hg_iso n m (m + 1) ((Nat.cast_le.mpr (Nat.le_succ m)).trans hm) hm,
            Nat.dist_eq_sub_of_le (Nat.le_succ m)]; omega)
      refine ⟨p.append (.cons hadj .nil), ?_, fun i hi ↦ ?_⟩
      · rw [Walk.isGeodesic_iff, Walk.length_append, Walk.length_cons, Walk.length_nil, hp,
          ← hg0 n, hg_iso n 0 m (by simp) ((Nat.cast_le.mpr (Nat.le_succ m)).trans hm),
          hg_iso n 0 (m + 1) (by simp) hm, Nat.dist_zero_left, Nat.dist_zero_left]
      · rw [Walk.getVert_append]
        have hplen : p.length = m := by
          rw [hp, ← hg0 n, hg_iso n 0 m (by simp) ((Nat.cast_le.mpr (Nat.le_succ m)).trans hm),
            Nat.dist_zero_left]
        split_ifs with hlt
        · exact hp_get i (by omega)
        · rcases lt_or_eq_of_le hi with hlt' | rfl
          · obtain rfl : i = m := by omega
            simp [hplen]
          · simp [hplen]
  have hclose_ev : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (m : ℕ∞) ≤ L n ∧ K.dist (g n m) (ρ m) ≤ 2 * δ := by
    intro m
    let B_nat : ℕ := m + 2 * δ + K.dist o v + 2 * (3 * δ + 1) + 4
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp htend_φ B_nat)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgp_big : ENNReal.ofReal (B_nat : ℝ) <
        Metric.extGromovProduct o (z (φ n)).toGromovCompactification (.inr o η) := by
      simpa only [ENNReal.ofReal_natCast] using hN n hn
    rcases (z (φ n)).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
    · rw [hx, BowditchCompactification.toGromovCompactification_inl] at hgp_big
      obtain ⟨hLn, hgx⟩ := hg_inl n x hx
      have hup : Metric.extGromovProduct o (.inl o x) (.inr o η) ≤
          Metric.seqPairLiminf o (fun _ ↦ x) ρ + ENNReal.ofReal (2 * (3 * (δ : ℝ) + 1)) := by
        rw [← hρ_lim]
        have h1 := Metric.extGromovProduct_inl_inr_le_seqPairLiminf_add hrips.isGromovHyperbolicWith
          (o := o) x (hρ_ray.isGromovSeq hrips.connected o)
        exact h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith)))
      have hlt_spl : ENNReal.ofReal ((m : ℝ) + 2 * (δ : ℝ) + (K.dist o v : ℝ) + 4) <
          Metric.seqPairLiminf o (fun _ ↦ x) ρ := by
        refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (2 * (3 * (δ : ℝ) + 1)))
          ENNReal.ofReal_ne_top).mp ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have heq : (m : ℝ) + 2 * (δ : ℝ) + (K.dist o v : ℝ) + 4 + 2 * (3 * (δ : ℝ) + 1) =
            (B_nat : ℝ) := by simp only [B_nat]; push_cast; ring
        rw [heq]; exact lt_of_lt_of_le hgp_big hup
      obtain ⟨M₀, hM₀⟩ := Metric.exists_nat_of_lt_seqPairLiminf hlt_spl
      let M : ℕ := max M₀ (m + δ + 2)
      have hgp_o : (m : ℝ) + 2 * (δ : ℝ) + (K.dist o v : ℝ) + 4 < Metric.gromovProduct o x (ρ M) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
          (hM₀ M (le_max_left _ _) M (le_max_left _ _))
      have hshift := (abs_le.mp (Metric.abs_gromovProduct_sub_le_dist o v x (ρ M))).2
      rw [Connected.metricSpace_dist_eq] at hshift
      have hgp_v : (m : ℝ) + 2 * (δ : ℝ) + 4 < Metric.gromovProduct v x (ρ M) := by linarith
      have hdvM : K.dist v (ρ M) = M := by
        rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le M), Nat.sub_zero]
      rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
        Connected.metricSpace_dist_eq, hdvM] at hgp_v
      have hgp_nat : 2 * (m + δ + 1) + K.dist x (ρ M) ≤ K.dist v x + M := by
        have hr : (2 * (m + 2 * δ + 4) : ℝ) + (K.dist x (ρ M) : ℝ) ≤
            (K.dist v x : ℝ) + (M : ℝ) := by
          linarith
        have hn' : 2 * (m + 2 * δ + 4) + K.dist x (ρ M) ≤ K.dist v x + M := by exact_mod_cast hr
        omega
      have hdvx_ge : m ≤ K.dist v x := by
        have htri := hrips.connected.dist_triangle (u := v) (v := x) (w := ρ M)
        rw [hdvM] at htri; omega
      have hmL : (m : ℕ∞) ≤ L n := by rw [hLn]; exact_mod_cast hdvx_ge
      refine ⟨hmL, ?_⟩
      obtain ⟨px, hpx, hpx_get⟩ := hg_walk n (K.dist v x) (by rw [hLn])
      let p₁ : K.Walk v x := px.copy rfl hgx
      have hp₁ : p₁.IsGeodesic := by rw [Walk.isGeodesic_iff, Walk.length_copy, hpx, hgx]
      let p₂ : K.Walk v (ρ M) := (hρ_ray.walk 0 M).copy hρ0 (by rw [Nat.zero_add])
      have hp₂ : p₂.IsGeodesic := by
        rw [Walk.isGeodesic_iff, Walk.length_copy, hρ_ray.walk_length, ← hρ0,
          hρ_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
      have hp₁_m : p₁.getVert m = g n m := by
        rw [Walk.getVert_copy]; exact hpx_get m hdvx_ge
      have hm_supp : g n m ∈ p₁.support := hp₁_m ▸ p₁.getVert_mem_support m
      have hdm : K.dist v (g n m) = m := by
        rw [← hg0 n, hg_iso n 0 m (by simp) hmL, Nat.dist_zero_left]
      obtain ⟨y, hy, hdy⟩ := hrips.2 hp₁ hp₂
        (hrips.connected.isGeodesic_geodesicWalk (ρ M) x) (g n m) hm_supp
      rcases hy with hy₂ | hy₃
      · rw [Walk.support_copy] at hy₂
        obtain ⟨r, hr_le, rfl⟩ := mem_ray_of_mem_walk_support hρ_ray hy₂
        have htri₁ := hrips.connected.dist_triangle (u := v) (v := g n m) (w := ρ r)
        have htri₂ := hrips.connected.dist_triangle (u := v) (v := ρ r) (w := g n m)
        have hdr : K.dist v (ρ r) = r := by
          rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        rw [SimpleGraph.dist_comm (u := ρ r) (v := g n m)] at htri₂
        have hrm : K.dist (ρ r) (ρ m) = Nat.dist r m := hρ_ray r m
        have htri₃ := hrips.connected.dist_triangle (u := g n m) (v := ρ r) (w := ρ m)
        rcases le_total r m with hle | hle
        · rw [Nat.dist_eq_sub_of_le hle] at hrm; omega
        · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hrm; omega
      · exfalso
        have hsum := dist_add_dist_eq_of_mem_geodesic'
          (hrips.connected.isGeodesic_geodesicWalk (ρ M) x) hy₃
        have h1 := hrips.connected.dist_triangle (u := v) (v := y) (w := x)
        have h2 := hrips.connected.dist_triangle (u := v) (v := y) (w := ρ M)
        have h3 := hrips.connected.dist_triangle (u := v) (v := g n m) (w := y)
        have hdv_M : K.dist v (ρ M) = M := by
          rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le M), Nat.sub_zero]
        rw [SimpleGraph.dist_comm (u := y) (v := ρ M)] at h2
        rw [SimpleGraph.dist_comm (u := ρ M) (v := x)] at hsum; omega
    · rw [hζ, BowditchCompactification.toGromovCompactification_inr,
        Metric.extGromovProduct_inr_inr] at hgp_big
      obtain ⟨hLn, hγ_ray, hγ0, hγ_lim⟩ := hg_inr n ζ hζ
      refine ⟨by simp [hLn], ?_⟩
      have hbig : ENNReal.ofReal ((m : ℝ) + (δ : ℝ) + (K.dist o v : ℝ) +
          2 * (3 * (δ : ℝ) + 1) + 2) < Metric.boundaryGromovProduct o ζ η := by
        refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hgp_big
        simp only [B_nat]; push_cast; linarith
      exact dist_le_two_mul_of_lt_boundaryGromovProduct hrips o v
        ⟨hγ_ray, hγ0, hγ_lim⟩ ⟨hρ_ray, hρ0, hρ_lim⟩ m hbig m le_rfl
  have hslice_fin : ∀ k : ℕ, (Set.range fun n ↦ g n k).Finite := fun k ↦ by
    obtain ⟨N, hN⟩ := hclose_ev (k + 2 * δ + 2)
    let P := pathCutFinset hrips.connected hfine v (ρ (k + 2 * δ + 2)) (k + 4 * δ + 2)
    refine (((Finset.range N).finite_toSet.image fun n ↦ g n k).union P.finite_toSet).subset ?_
    rintro w ⟨n, rfl⟩
    by_cases hn : n < N
    · exact Or.inl ⟨n, Finset.mem_range.mpr hn, rfl⟩
    · right
      obtain ⟨hL, hclose⟩ := hN n (Nat.le_of_not_lt hn)
      obtain ⟨p, hp, hp_get⟩ := hg_walk n (k + 2 * δ + 2) hL
      have hplen : p.length = k + 2 * δ + 2 := by
        rw [hp, ← hg0 n, hg_iso n 0 _ (by simp) hL, Nat.dist_zero_left]
      have hmem := getVert_mem_pathCutFinset_of_close (δ := δ) (hconn := hrips.connected)
        (hfine := hfine) hp hρ_ray hρ0 (k := k) (by omega) (by rwa [hp_get _ le_rfl])
      rwa [hp_get k (by omega)] at hmem
  have hstep : ∀ (i : ℕ) (S : Set ℕ), S.Infinite →
      ∃ w : V, (S ∩ {n : ℕ | g n i = w}).Infinite := fun i S hS ↦ by
    by_contra hall; push Not at hall
    exact hS (((hslice_fin i).biUnion fun w _ ↦ hall w).subset fun n hn ↦
      Set.mem_iUnion₂.mpr ⟨g n i, ⟨n, rfl⟩, hn, rfl⟩)
  let B := konigBranch g hstep
  let γ : ℕ → V := fun i ↦ (B i).val.1; let S : ℕ → Set ℕ := fun i ↦ (B i).val.2
  have hS_inf : ∀ i, (S i).Infinite := fun i ↦ (B i).property
  have hS_sub : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := fun {i j} hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | @step k _ ih => exact (Set.inter_subset_left : S (k + 1) ⊆ S k).trans ih
  have hS_eq : ∀ i n, n ∈ S i → g n i = γ i := fun i n hn ↦ by
    cases i with | zero => exact hn.2 | succ _ => exact hn.2
  have hγ0 : γ 0 = v := by
    obtain ⟨n, hn⟩ := (hS_inf 0).nonempty; exact (hS_eq 0 n hn).symm.trans (hg0 n)
  have hγ_ray : K.IsCombGeodesicRay γ := fun i j ↦ by
    obtain ⟨N, hN⟩ := hclose_ev (max i j)
    obtain ⟨n, hnS, hnge⟩ := (hS_inf (max i j)).exists_gt N
    have hL := (hN n hnge.le).1
    rw [← hS_eq i n (hS_sub (le_max_left i j) hnS), ← hS_eq j n (hS_sub (le_max_right i j) hnS)]
    exact hg_iso n i j ((Nat.cast_le.mpr (le_max_left i j)).trans hL)
      ((Nat.cast_le.mpr (le_max_right i j)).trans hL)
  have hγ_close : ∀ m : ℕ, K.dist (γ m) (ρ m) ≤ 2 * δ := fun m ↦ by
    obtain ⟨N, hN⟩ := hclose_ev m
    obtain ⟨n, hnS, hnge⟩ := (hS_inf m).exists_gt N
    rw [← hS_eq m n hnS]; exact (hN n hnge.le).2
  have hγ_lim : hγ_ray.limit hrips o = η := by
    rw [← hρ_lim]
    change Metric.GromovBoundary.mk γ _ = Metric.GromovBoundary.mk ρ _
    rw [Metric.GromovBoundary.mk_eq_mk_iff]
    refine Metric.GromovSeqEquiv.changeBasepoint o (o := v) fun M ↦ ?_
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (M + (δ : ℝ) + 1)
    refine ⟨K₀, fun i hi j hj ↦ ?_⟩
    have htri := hrips.connected.dist_triangle (u := γ i) (v := ρ i) (w := ρ j)
    have hci := hγ_close i; have hρij := hρ_ray i j
    rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
      Connected.metricSpace_dist_eq,
      show K.dist v (γ i) = i by rw [← hγ0, hγ_ray.dist_of_le (Nat.zero_le i), Nat.sub_zero],
      show K.dist v (ρ j) = j by rw [← hρ0, hρ_ray.dist_of_le (Nat.zero_le j), Nat.sub_zero]]
    rcases le_total i j with hij | hji
    · rw [Nat.dist_eq_sub_of_le hij] at hρij
      have hreal : (K.dist (γ i) (ρ j) : ℝ) ≤ (2 * δ : ℝ) + ((j - i : ℕ) : ℝ) := by
        exact_mod_cast (htri.trans (by omega :
          K.dist (γ i) (ρ i) + K.dist (ρ i) (ρ j) ≤ 2 * δ + (j - i)))
      rw [Nat.cast_sub hij] at hreal
      have hi' : (K₀ : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      linarith
    · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji] at hρij
      have hreal : (K.dist (γ i) (ρ j) : ℝ) ≤ (2 * δ : ℝ) + ((i - j : ℕ) : ℝ) := by
        exact_mod_cast (htri.trans (by omega :
          K.dist (γ i) (ρ i) + K.dist (ρ i) (ρ j) ≤ 2 * δ + (i - j)))
      rw [Nat.cast_sub hji] at hreal
      have hj' : (K₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
  obtain ⟨n, hnS⟩ := (hS_inf R_F).nonempty
  obtain ⟨t, ht_le, _, htF⟩ := hhit_le n
  have hγt : γ t = g n t := (hS_eq t n (hS_sub ht_le hnS)).symm
  exact hηU γ ⟨hγ_ray, hγ0, hγ_lim⟩ t (hγt ▸ htF)

/-- The canonical inclusion `BowditchCompactification.inr : ∂K → ΔK` is a topological embedding
for every connected Rips-hyperbolic fine simple graph `K`. -/
theorem BowditchCompactification.isEmbedding_inr (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Topology.IsEmbedding (BowditchCompactification.inr hrips o) := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  refine Topology.IsEmbedding.mk ?_ (inr_injective hrips o)
  rw [Topology.isInducing_iff_nhds]
  intro η
  refine le_antisymm ?_ ?_
  · have hcont : Continuous (BowditchCompactification.inr hrips o) :=
      SeqContinuous.continuous fun ζs ξ hζs ↦
        tendsto_inr_of_extGromovProduct_tendsto_top hfine o (by
          change Tendsto (fun n ↦ Metric.extGromovProduct o
            (inr hrips o (ζs n)).toGromovCompactification (.inr o ξ)) atTop (𝓝 ⊤)
          simpa only [toGromovCompactification_inr, Metric.extGromovProduct_inr_inr] using
            Metric.tendsto_gromovBoundary_iff.mp hζs)
    exact Filter.tendsto_iff_comap.mp hcont.continuousAt
  · intro s hs
    rw [(Metric.isClosedEmbedding_inr o).isInducing.nhds_eq_comap] at hs
    obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp hs
    obtain ⟨r, hr⟩ := Metric.mem_nhds_inr_iff.mp ht
    obtain ⟨m, hm⟩ := exists_nat_ge (max r 0)
    obtain ⟨B, F, hB, hηBF, hBF_sub⟩ := exists_bowditchBasicSet_subset_gromovNbhd hfine o η m
    refine Filter.mem_comap.mpr ⟨bowditchBasicSet hrips o B F,
      (isOpen_bowditchBasicSet hB).mem_nhds hηBF, fun ζ hζ ↦ hsub (hr ?_)⟩
    rw [Metric.mem_gromovNbhd_iff]
    have h1 := hBF_sub (inr hrips o ζ) hζ
    rw [toGromovCompactification_inr] at h1
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ((le_max_left r 0).trans hm)) h1

private lemma exists_mem_support_of_dist_ge {hrips : K.IsRipsHyperbolicWith δ}
    {a b c : V} {p₁ : K.Walk a b} {p₂ : K.Walk a c} {p₃ : K.Walk c b}
    (hp₁ : p₁.IsGeodesic) (hp₂ : p₂.IsGeodesic) (hp₃ : p₃.IsGeodesic)
    {w : V} (hw : w ∈ p₁.support) (hfar : K.dist a c + δ < K.dist a w) :
    ∃ u ∈ p₃.support, K.dist w u ≤ δ := by
  obtain ⟨u, hu, hdu⟩ := hrips.2 hp₁ hp₂ hp₃ w hw
  rcases hu with hu₂ | hu₃
  · exfalso
    have hsum := dist_add_dist_eq_of_mem_geodesic' hp₂ hu₂
    have htri := hrips.connected.dist_triangle (u := a) (v := u) (w := w)
    rw [SimpleGraph.dist_comm (u := u) (v := w)] at htri; omega
  · exact ⟨u, hu₃, hdu⟩

private lemma first_dart_of_toPath_ne {a b : V} [DecidableEq V] (hne : a ≠ b) (W : K.Walk a b) :
    ∃ hpos : 0 < W.toPath.val.length, W.toPath.val.getVert 1 ≠ a ∧
      ⟨(a, W.toPath.val.getVert 1),
        by simpa using W.toPath.val.adj_getVert_succ hpos⟩ ∈ W.darts := by
  let q := W.toPath.val
  have hq_pos : 0 < q.length := by
    cases hq : q with | nil => exact (hne rfl).elim | cons _ _ => simp
  have hne1 : q.getVert 1 ≠ a := fun heq ↦ by
    have h0 : q.support[0]'(by rw [Walk.length_support]; omega) = a := by
      rw [← q.getVert_eq_support_getElem (Nat.zero_le _), Walk.getVert_zero]
    have h1 : q.support[1]'(by rw [Walk.length_support]; omega) = q.getVert 1 := by
      rw [← q.getVert_eq_support_getElem hq_pos]
    have h0_lt : 0 < q.support.length := by rw [Walk.length_support]; omega
    have h1_lt : 1 < q.support.length := by rw [Walk.length_support]; omega
    have := (List.nodup_iff_injective_getElem.mp W.toPath.property.support_nodup)
      (a₁ := ⟨0, h0_lt⟩) (a₂ := ⟨1, h1_lt⟩) (by simpa [h0, h1] using heq.symm)
    simp at this
  have hdart := Walk.darts_toPath_subset_darts W (by
    have hi_d : 0 < q.darts.length := by rw [Walk.length_darts]; exact hq_pos
    have hmem : q.darts[0]'hi_d ∈ q.darts := List.getElem_mem hi_d
    have heq : q.darts[0]'hi_d = ⟨(q.getVert 0, q.getVert 1), q.adj_getVert_succ hq_pos⟩ :=
      Walk.darts_getElem_eq_getVert 0 hi_d
    rwa [heq] at hmem)
  refine ⟨hq_pos, hne1, ?_⟩
  simpa only [Walk.getVert_zero] using hdart

private lemma exists_bowditchBasicSet_subset_of_inl_mem {hrips : K.IsRipsHyperbolicWith δ}
    (hfine : K.IsFine) (o : V) {v u : V} {F : Finset V}
    (hu : BowditchCompactification.inl hrips o u ∈ bowditchBasicSet hrips o v F) :
    ∃ F' : Finset V, u ∉ F' ∧ bowditchBasicSet hrips o u F' ⊆ bowditchBasicSet hrips o v F := by
  classical
  by_cases huv : u = v
  · subst huv
    have hu_not : u ∉ F := fun huF ↦
      hu Walk.nil (by rw [Walk.isGeodesic_iff, Walk.length_nil, SimpleGraph.dist_self]) u huF
        (Walk.start_mem_support Walk.nil)
    exact ⟨F, hu_not, Subset.rfl⟩
  · have hu_not : u ∉ F := fun huF ↦
      hu (hrips.connected.geodesicWalk v u) (hrips.connected.isGeodesic_geodesicWalk v u) u huF
        (Walk.end_mem_support _)
    let d := K.dist v u
    let R₀ : ℕ := F.sup (K.dist v) + d + 2 * δ + 4
    let P : Finset V := pathCutFinset hrips.connected hfine v u (3 * R₀ + 4 * δ + 4)
    let F' : Finset V := (P ∪ F).erase u
    refine ⟨F', Finset.notMem_erase _ _, fun z hz ↦ ?_⟩
    have hcore : ∀ (x : V) (σ_v : K.Walk v x) (σ_u : K.Walk u x)
        (hσv : σ_v.IsGeodesic) (hσu : σ_u.IsGeodesic),
        (∀ w ∈ F', w ∉ σ_u.support) →
        (∀ (q : K.Walk u x), q.IsGeodesic → ∀ w ∈ F', w ∉ q.support) →
        ∀ f ∈ F, f ∈ σ_v.support → False := by
      intro x σ_v σ_u hσv hσu hav_u hall_u f hfF hf_v
      have hfF' : f ∈ F' := Finset.mem_erase.mpr ⟨fun heq ↦ hu_not (heq ▸ hfF),
        Finset.mem_union_right _ hfF⟩
      have hdf : K.dist v f ≤ F.sup (K.dist v) := Finset.le_sup (f := K.dist v) hfF
      by_cases hu_on_v : u ∈ σ_v.support
      · obtain ⟨i_u, hi_u_lt, hi_u_eq⟩ := List.mem_iff_getElem.mp hu_on_v
        obtain ⟨i_f, hi_f_lt, hi_f_eq⟩ := List.mem_iff_getElem.mp hf_v
        have hi_u : i_u ≤ σ_v.length := by rw [Walk.length_support] at hi_u_lt; omega
        have hi_f : i_f ≤ σ_v.length := by rw [Walk.length_support] at hi_f_lt; omega
        have hgu := σ_v.getVert_eq_support_getElem hi_u |>.trans hi_u_eq
        have hgf := σ_v.getVert_eq_support_getElem hi_f |>.trans hi_f_eq
        rcases le_total i_f i_u with hfu | huf
        · let p_vu : K.Walk v u := (σ_v.take i_u).copy rfl hgu
          have hp_vu : p_vu.IsGeodesic := by
            rw [Walk.isGeodesic_iff, Walk.length_copy]
            have := hσv.subwalk (σ_v.isSubwalk_take i_u)
            rw [this, hgu]
          refine hu p_vu hp_vu f hfF ?_
          have htake_f : (σ_v.take i_u).getVert i_f = f := by
            rw [Walk.take_getVert, min_eq_right hfu, hgf]
          rw [Walk.support_copy, ← htake_f]; exact Walk.getVert_mem_support _ i_f
        · let q_ux : K.Walk u x := (σ_v.drop i_u).copy hgu rfl
          have hq_ux : q_ux.IsGeodesic := by
            rw [Walk.isGeodesic_iff, Walk.length_copy]
            have := hσv.subwalk (σ_v.isSubwalk_drop i_u)
            rw [this, hgu]
          refine hall_u q_ux hq_ux f hfF' ?_
          rw [Walk.support_copy, ← hgf,
            show σ_v.getVert i_f = (σ_v.drop i_u).getVert (i_f - i_u) by
              rw [Walk.drop_getVert, Nat.add_sub_of_le huf]]
          exact Walk.getVert_mem_support _ (i_f - i_u)
      · by_cases hshort : K.dist v x ≤ R₀
        · have hdux : K.dist u x ≤ R₀ + d := by
            have := hrips.connected.dist_triangle (u := u) (v := v) (w := x)
            rw [SimpleGraph.dist_comm (u := u) (v := v)] at this; omega
          let W : K.Walk u v := σ_u.append σ_v.reverse
          have hW_len : W.toPath.val.length ≤ 3 * R₀ + 4 * δ + 4 := by
            have h1 : W.toPath.val.length ≤ W.length := Walk.length_bypass_le_length W
            rw [Walk.length_append, Walk.length_reverse, hσu, hσv] at h1; omega
          obtain ⟨_, hw_ne, hdart_W⟩ := first_dart_of_toPath_ne huv W
          have hw_P : W.toPath.val.getVert 1 ∈ P :=
            support_subset_pathCutFinset hrips.connected hfine W.toPath.property.reverse
              (by rw [Walk.length_reverse]; exact hW_len) _
              (Walk.support_reverse _ ▸ List.mem_reverse.mpr (W.toPath.val.getVert_mem_support 1))
          simp only [W, Walk.darts_append, List.mem_append] at hdart_W
          rcases hdart_W with hd₁ | hd₂
          · exact hav_u _ (Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_union_left _ hw_P⟩)
              (Walk.dart_snd_mem_support_of_mem_darts σ_u hd₁)
          · have hu_in := Walk.dart_fst_mem_support_of_mem_darts σ_v.reverse hd₂
            rw [Walk.support_reverse, List.mem_reverse] at hu_in
            exact hu_on_v hu_in
        · push Not at hshort
          have hR_le : R₀ ≤ σ_v.length := by rw [hσv]; omega
          let w₀ := σ_v.getVert R₀
          have hdw₀ : K.dist v w₀ = F.sup (K.dist v) + d + 2 * δ + 4 := by
            simpa [w₀, R₀] using hσv.dist_getVert (Nat.zero_le R₀) hR_le
          obtain ⟨w₀', hw₀', hdw₀'⟩ := exists_mem_support_of_dist_ge (hrips := hrips) hσv
            (hrips.connected.isGeodesic_geodesicWalk v u) hσu (σ_v.getVert_mem_support R₀)
            (by rw [show σ_v.getVert R₀ = w₀ from rfl, hdw₀]; omega)
          let β := hrips.connected.geodesicWalk w₀' w₀
          have hβ_len : β.length ≤ δ := by
            rw [hrips.connected.geodesicWalk_length, SimpleGraph.dist_comm]; exact hdw₀'
          have hdu_w₀' : K.dist u w₀' ≤ R₀ + d + δ := by
            have h1 := hrips.connected.dist_triangle (u := u) (v := v) (w := w₀)
            have h2 := hrips.connected.dist_triangle (u := u) (v := w₀) (w := w₀')
            have hdw : K.dist w₀ w₀' ≤ δ := hdw₀'
            rw [SimpleGraph.dist_comm (u := u) (v := v)] at h1
            dsimp only [R₀, w₀]; omega
          let W₁ : K.Walk u w₀' := σ_u.takeUntil w₀' hw₀'
          let W₃ : K.Walk w₀ v := (σ_v.take R₀).reverse
          let W : K.Walk u v := W₁.append (β.append W₃)
          have hW_len : W.toPath.val.length ≤ 3 * R₀ + 4 * δ + 4 := by
            have h1 : W.toPath.val.length ≤ W.length := Walk.length_bypass_le_length W
            have hW₁ : W₁.length ≤ R₀ + d + δ := by
              rw [hσu.subwalk (σ_u.isSubwalk_takeUntil hw₀')]; exact hdu_w₀'
            have hW₃ : W₃.length ≤ R₀ := by
              rw [Walk.length_reverse, Walk.take_length]; exact min_le_left _ _
            have hW_eq : W.length = W₁.length + (β.length + W₃.length) := by
              simp only [W, Walk.length_append]
            dsimp only [d, R₀] at hW₁ ⊢; omega
          obtain ⟨_, hw_ne, hdart_W⟩ := first_dart_of_toPath_ne huv W
          have hw_P : W.toPath.val.getVert 1 ∈ P :=
            support_subset_pathCutFinset hrips.connected hfine W.toPath.property.reverse
              (by rw [Walk.length_reverse]; exact hW_len) _
              (Walk.support_reverse _ ▸ List.mem_reverse.mpr (W.toPath.val.getVert_mem_support 1))
          simp only [W, Walk.darts_append, List.mem_append] at hdart_W
          rcases hdart_W with hd₁ | hd₂ | hd₃
          · exact hav_u _ (Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_union_left _ hw_P⟩)
              ((σ_u.isSubwalk_takeUntil hw₀').support_subset
                (Walk.dart_snd_mem_support_of_mem_darts W₁ hd₁))
          · have hu_β : u ∈ β.support := Walk.dart_fst_mem_support_of_mem_darts β hd₂
            have hsum := dist_add_dist_eq_of_mem_geodesic'
              (hrips.connected.isGeodesic_geodesicWalk w₀' w₀) hu_β
            have htri := hrips.connected.dist_triangle (u := v) (v := u) (w := w₀)
            have hdw : K.dist w₀ w₀' ≤ δ := hdw₀'
            rw [SimpleGraph.dist_comm (u := w₀') (v := u),
              SimpleGraph.dist_comm (u := w₀') (v := w₀)] at hsum
            rw [SimpleGraph.dist_comm (u := u) (v := w₀)] at htri hsum
            dsimp only [d, w₀] at htri hdw₀ hdw hsum; omega
          · have hu_in := Walk.dart_fst_mem_support_of_mem_darts W₃ hd₃
            rw [Walk.support_reverse, List.mem_reverse] at hu_in
            exact hu_on_v ((σ_v.isSubwalk_take R₀).support_subset hu_in)
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ζ, rfl⟩
    · intro σ_v hσv f hfF hf_v
      exact hcore x σ_v (hrips.connected.geodesicWalk u x) hσv
        (hrips.connected.isGeodesic_geodesicWalk u x)
        (hz _ (hrips.connected.isGeodesic_geodesicWalk u x)) (fun q hq ↦ hz q hq) f hfF hf_v
    · intro γ₁ ⟨hγ₁_ray, hγ₁0, hγ₁_lim⟩ t htF
      let _ : MetricSpace V := hrips.connected.metricSpace
      let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
      obtain ⟨γ₂, hγ₂_ray, hγ₂0, hγ₂_lim⟩ := nonempty_cgrSet_of_isFine hrips hfine o u ζ
      have hfF' : γ₁ t ∈ F' := Finset.mem_erase.mpr ⟨fun heq ↦ hu_not (heq ▸ htF),
        Finset.mem_union_right _ htF⟩
      by_cases hu_on : ∃ k : ℕ, γ₁ k = u
      · obtain ⟨k, hku⟩ := hu_on
        rcases le_total t k with htk | hkt
        · let p_vu : K.Walk v u := (hγ₁_ray.walk 0 k).copy hγ₁0 (by simpa using hku)
          have hp_vu : p_vu.IsGeodesic := by
            rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁_ray.walk_length, ← hγ₁0, ← hku,
              hγ₁_ray.dist_of_le (Nat.zero_le k), Nat.sub_zero]
          refine hu p_vu hp_vu (γ₁ t) htF ?_
          rw [Walk.support_copy]; simpa using hγ₁_ray.mem_support_walk 0 k htk
        · have hshift : (fun j ↦ γ₁ (k + j)) ∈ cgrSet hrips o u ζ :=
            ⟨hγ₁_ray.shift k, by simpa using hku, (hγ₁_ray.limit_shift hrips o k).trans hγ₁_lim⟩
          exact hz _ hshift (t - k) (by rw [Nat.add_sub_of_le hkt]; exact hfF')
      · push Not at hu_on
        have heqv : Metric.GromovSeqEquiv v γ₁ γ₂ :=
          ((Metric.GromovBoundary.mk_eq_mk_iff _ _).mp
            (hγ₁_lim.trans hγ₂_lim.symm)).changeBasepoint v
        obtain ⟨N, hN⟩ := heqv ((R₀ + 2 * δ + 4 : ℕ) : ℝ)
        let R : ℕ := max N (R₀ + 2 * δ + 4)
        have hgp := hN R (le_max_left _ _) R (le_max_left _ _)
        have hdv_γ₁ : K.dist v (γ₁ R) = R := by
          rw [← hγ₁0, hγ₁_ray.dist_of_le (Nat.zero_le R), Nat.sub_zero]
        rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
          Connected.metricSpace_dist_eq, hdv_γ₁] at hgp
        have hgp_nat : 2 * (R₀ + 2 * δ + 4) + K.dist (γ₁ R) (γ₂ R) ≤ R + K.dist v (γ₂ R) := by
          have hr : (2 * (R₀ + 2 * δ + 4) : ℝ) + (K.dist (γ₁ R) (γ₂ R) : ℝ) ≤
              (R : ℝ) + (K.dist v (γ₂ R) : ℝ) := by push_cast at hgp ⊢; linarith
          exact_mod_cast hr
        let p₁ : K.Walk v (γ₁ R) := (hγ₁_ray.walk 0 R).copy hγ₁0 (by rw [Nat.zero_add])
        let p₂ : K.Walk u (γ₂ R) := (hγ₂_ray.walk 0 R).copy hγ₂0 (by rw [Nat.zero_add])
        have hp₁ : p₁.IsGeodesic := by
          rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁_ray.walk_length, ← hγ₁0,
            hγ₁_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hp₂ : p₂.IsGeodesic := by
          rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₂_ray.walk_length, ← hγ₂0,
            hγ₂_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        let diag := hrips.connected.geodesicWalk v (γ₂ R)
        have hdiag := hrips.connected.isGeodesic_geodesicWalk v (γ₂ R)
        have hw₀_supp : γ₁ R₀ ∈ p₁.support := by
          rw [Walk.support_copy]; simpa using hγ₁_ray.mem_support_walk 0 R (i := R₀) (by omega)
        have hdw₀ : K.dist v (γ₁ R₀) = R₀ := by
          rw [← hγ₁0, hγ₁_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hdv_R : K.dist v (γ₁ R) = R := by
          rw [← hγ₁0, hγ₁_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        obtain ⟨y, hy_diag, hdy⟩ : ∃ y ∈ diag.support, K.dist (γ₁ R₀) y ≤ δ := by
          obtain ⟨y, hy, hdy⟩ := hrips.2 hp₁ hdiag
            (hrips.connected.isGeodesic_geodesicWalk (γ₂ R) (γ₁ R)) (γ₁ R₀) hw₀_supp
          rcases hy with hy₁ | hy₂
          · exact ⟨y, hy₁, hdy⟩
          · exfalso
            have hsum := dist_add_dist_eq_of_mem_geodesic'
              (hrips.connected.isGeodesic_geodesicWalk (γ₂ R) (γ₁ R)) hy₂
            have h1 := hrips.connected.dist_triangle (u := v) (v := y) (w := γ₁ R)
            have h2 := hrips.connected.dist_triangle (u := v) (v := y) (w := γ₂ R)
            have h3 := hrips.connected.dist_triangle (u := v) (v := γ₁ R₀) (w := y)
            rw [SimpleGraph.dist_comm (u := y) (v := γ₂ R)] at h2
            rw [SimpleGraph.dist_comm (u := γ₂ R) (v := γ₁ R)] at hsum; omega
        have hdy_v : d + δ < K.dist v y := by
          have := hrips.connected.dist_triangle (u := v) (v := y) (w := γ₁ R₀)
          rw [SimpleGraph.dist_comm (u := y) (v := γ₁ R₀)] at this; omega
        obtain ⟨w₀', hw₀', hdw₀'_y⟩ := exists_mem_support_of_dist_ge (hrips := hrips) hdiag
          (hrips.connected.isGeodesic_geodesicWalk v u) hp₂ hy_diag hdy_v
        have hdw₀' : K.dist (γ₁ R₀) w₀' ≤ 2 * δ :=
          (hrips.connected.dist_triangle (u := γ₁ R₀) (v := y) (w := w₀')).trans (by omega)
        let β := hrips.connected.geodesicWalk w₀' (γ₁ R₀)
        have hβ_len : β.length ≤ 2 * δ := by
          rw [hrips.connected.geodesicWalk_length, SimpleGraph.dist_comm]; exact hdw₀'
        have hdu_w₀' : K.dist u w₀' ≤ R₀ + d + 2 * δ := by
          have h1 := hrips.connected.dist_triangle (u := u) (v := v) (w := γ₁ R₀)
          have h2 := hrips.connected.dist_triangle (u := u) (v := γ₁ R₀) (w := w₀')
          rw [SimpleGraph.dist_comm (u := u) (v := v)] at h1; omega
        let W₁ : K.Walk u w₀' := p₂.takeUntil w₀' hw₀'
        let W₃ : K.Walk (γ₁ R₀) v := ((hγ₁_ray.walk 0 R₀).copy hγ₁0 (by rw [Nat.zero_add])).reverse
        let W : K.Walk u v := W₁.append (β.append W₃)
        have hW_len : W.toPath.val.length ≤ 3 * R₀ + 4 * δ + 4 := by
          have h1 : W.toPath.val.length ≤ W.length := Walk.length_bypass_le_length W
          have hW₁ : W₁.length ≤ R₀ + d + 2 * δ := by
            rw [hp₂.subwalk (p₂.isSubwalk_takeUntil hw₀')]; exact hdu_w₀'
          have hW₃ : W₃.length = R₀ := by simp [W₃]
          have hW_eq : W.length = W₁.length + (β.length + W₃.length) := by
            simp only [W, Walk.length_append]
          omega
        obtain ⟨_, hw_ne, hdart_W⟩ := first_dart_of_toPath_ne huv W
        have hw_P : W.toPath.val.getVert 1 ∈ P :=
          support_subset_pathCutFinset hrips.connected hfine W.toPath.property.reverse
            (by rw [Walk.length_reverse]; exact hW_len) _
            (Walk.support_reverse _ ▸ List.mem_reverse.mpr (W.toPath.val.getVert_mem_support 1))
        simp only [W, Walk.darts_append, List.mem_append] at hdart_W
        rcases hdart_W with hd₁ | hd₂ | hd₃
        · have hw_p₂ := (p₂.isSubwalk_takeUntil hw₀').support_subset
            (Walk.dart_snd_mem_support_of_mem_darts W₁ hd₁)
          rw [Walk.support_copy] at hw_p₂
          obtain ⟨i, _, hi⟩ := mem_ray_of_mem_walk_support hγ₂_ray hw_p₂
          exact hz γ₂ ⟨hγ₂_ray, hγ₂0, hγ₂_lim⟩ i
            (hi ▸ Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_union_left _ hw_P⟩)
        · have hu_β : u ∈ β.support := Walk.dart_fst_mem_support_of_mem_darts β hd₂
          have hsum := dist_add_dist_eq_of_mem_geodesic'
            (hrips.connected.isGeodesic_geodesicWalk w₀' (γ₁ R₀)) hu_β
          have htri := hrips.connected.dist_triangle (u := v) (v := u) (w := γ₁ R₀)
          rw [SimpleGraph.dist_comm (u := w₀') (v := γ₁ R₀)] at hsum; omega
        · have hu_W₃ := Walk.dart_fst_mem_support_of_mem_darts W₃ hd₃
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hu_W₃
          obtain ⟨i, _, hi⟩ := mem_ray_of_mem_walk_support hγ₁_ray hu_W₃
          exact hu_on i hi

private lemma tendsto_inl_of_injective_first_step {hrips : K.IsRipsHyperbolicWith δ}
    (hfine : K.IsFine) (o u : V) {z : ℕ → BowditchCompactification hrips o}
    {w : ℕ → V} (hw_inj : Function.Injective w)
    (hw_step : ∀ n : ℕ, match (z n).toSum with
      | Sum.inl x => ∃ p : K.Walk u x, p.IsGeodesic ∧ 1 ≤ p.length ∧ p.getVert 1 = w n
      | Sum.inr ζ => ∃ γ ∈ cgrSet hrips o u ζ, γ 1 = w n) :
    Tendsto z atTop (𝓝 (BowditchCompactification.inl hrips o u)) := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  rw [nhds_generateFrom, tendsto_iInf]
  rintro U; rw [tendsto_iInf]; rintro ⟨huU, v, F, hv, rfl⟩
  obtain ⟨F', huF', hsub⟩ := exists_bowditchBasicSet_subset_of_inl_mem hfine o huU
  rw [tendsto_principal]
  refine Filter.mem_of_superset (x := {n | z n ∈ bowditchBasicSet hrips o u F'}) ?_
    (fun n hn ↦ hsub hn)
  have hfin_f : ∀ f ∈ F', {n : ℕ | z n ∉ bowditchBasicSet hrips o u {f}}.Finite := fun f hfF' ↦ by
    have hfu : f ≠ u := fun h ↦ huF' (h ▸ hfF')
    let R := K.dist u f + 4 * δ + 4
    let A : Finset V := pathCutFinset hrips.connected hfine u f (K.dist u f)
    have hfin_a : ∀ a ∈ A, {n : ℕ | K.Adj u a ∧ ∃ q : K.Walk u a,
        q.IsPath ∧ q.length ≤ 2 * R + 4 * δ + 4 ∧ q.getVert 1 = w n}.Finite := fun a _ ↦ by
      by_cases hadj : K.Adj u a
      · have hpaths := hfine hadj (2 * R + 4 * δ + 4)
        refine ((hpaths.image fun q ↦ q.getVert 1).preimage hw_inj.injOn).subset ?_
        rintro n ⟨_, q, hqp, hql, hq1⟩; exact ⟨q, ⟨hqp, hql⟩, hq1⟩
      · exact Set.finite_empty.subset fun _ h ↦ hadj h.1
    refine (A.finite_toSet.biUnion hfin_a).subset fun n hn ↦ ?_
    have hstep_n := hw_step n
    have hex_pair : ∃ (a : V) (q : K.Walk u a),
        a ∈ A ∧ K.Adj u a ∧ q.IsPath ∧ q.length ≤ 2 * R + 4 * δ + 4 ∧ q.getVert 1 = w n := by
      have hbuild : ∀ {x₁ x₂ : V} (σ : K.Walk u x₁) (τ : K.Walk u x₂),
          σ.IsGeodesic → τ.IsGeodesic → 1 ≤ σ.length → σ.getVert 1 = w n →
          f ∈ τ.support → K.dist x₁ x₂ ≤ 2 * δ →
          ((x₁ = x₂ ∧ K.dist u x₁ ≤ R) ∨ (K.dist u x₁ = R ∧ K.dist u x₂ ≤ R + 2 * δ)) →
          ∃ (a : V) (q : K.Walk u a),
            a ∈ A ∧ K.Adj u a ∧ q.IsPath ∧ q.length ≤ 2 * R + 4 * δ + 4 ∧ q.getVert 1 = w n := by
        intro x₁ x₂ σ τ hσ hτ hσ1 hσ_w hfτ hx12 hlen_case
        have hτ_pos : 1 ≤ τ.length := by
          cases hτ0 : τ with
          | nil => rw [hτ0, Walk.support_nil, List.mem_singleton] at hfτ; exact (hfu hfτ).elim
          | cons _ _ => simp
        let a := τ.getVert 1
        have hadj_ua : K.Adj u a := by simpa [a] using τ.adj_getVert_succ (by omega : 0 < τ.length)
        have ha_A : a ∈ A := by
          let τ_f : K.Walk u f := τ.takeUntil f hfτ
          have hτf_geo : τ_f.IsGeodesic := hτ.subwalk (τ.isSubwalk_takeUntil hfτ)
          have hτf_pos : 1 ≤ τ_f.length := by
            rw [hτf_geo]; by_contra h0
            exact hfu (hrips.connected.dist_eq_zero_iff.mp (by omega)).symm
          have ha_eq : τ_f.getVert 1 = a := by
            have hspec := Walk.take_spec τ hfτ
            have hget := congrArg (fun q ↦ q.getVert 1) hspec
            rw [Walk.getVert_append] at hget
            split_ifs at hget with hlt
            · exact hget
            · have hlen1 : τ_f.length = 1 := by dsimp only [τ_f] at *; omega
              rw [hlen1, Nat.sub_self, Walk.getVert_zero] at hget
              have hget1 : τ_f.getVert 1 = f := by rw [← hlen1, Walk.getVert_length]
              exact hget1.trans hget
          have hτf_len : τ_f.length ≤ K.dist u f := by
            have : τ_f.length = K.dist u f := hτf_geo
            omega
          exact support_subset_pathCutFinset hrips.connected hfine hτf_geo.isPath
            hτf_len a (ha_eq ▸ τ_f.getVert_mem_support 1)
        by_cases hwa : w n = a
        · exact ⟨a, Walk.cons hadj_ua Walk.nil, ha_A, hadj_ua,
            (Walk.cons_isPath_iff hadj_ua Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hadj_ua.ne]⟩,
            by simp, by simp [hwa]⟩
        · have hadj_uw : K.Adj u (w n) := by
            rw [← hσ_w]
            simpa only [Walk.getVert_zero] using σ.adj_getVert_succ (by omega : 0 < σ.length)
          let σ_tail : K.Walk (w n) x₁ := (σ.drop 1).copy hσ_w rfl
          let β := hrips.connected.geodesicWalk x₁ x₂
          let τ_tail : K.Walk x₂ a := (τ.drop 1).reverse
          let W_rest : K.Walk (w n) a := σ_tail.append (β.append τ_tail)
          have hu_not_rest : u ∉ W_rest.support := fun hu_in ↦ by
            rw [Walk.support_append, List.mem_append] at hu_in
            rcases hu_in with h1 | h23
            · rw [Walk.support_copy] at h1
              obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp h1
              have hj_le : j ≤ (σ.drop 1).length := by rw [Walk.length_support] at hj_lt; omega
              have hget := (σ.drop 1).getVert_eq_support_getElem hj_le
              rw [Walk.drop_getVert] at hget
              have hd := hσ.dist_getVert (Nat.zero_le (1 + j))
                (by rw [Walk.drop_length] at hj_le; omega)
              rw [Walk.getVert_zero, Nat.sub_zero, hget, hj_eq, SimpleGraph.dist_self] at hd; omega
            · have h23' : u ∈ (β.append τ_tail).support := List.mem_of_mem_tail h23
              rw [Walk.support_append, List.mem_append] at h23'
              rcases h23' with h2 | h3
              · have hsum := dist_add_dist_eq_of_mem_geodesic'
                  (hrips.connected.isGeodesic_geodesicWalk x₁ x₂) h2
                rcases hlen_case with ⟨rfl, _⟩ | ⟨hR1, _⟩
                · rw [SimpleGraph.dist_self] at hsum
                  have hux : u = x₁ := hrips.connected.dist_eq_zero_iff.mp (by omega)
                  rw [hσ, ← hux, SimpleGraph.dist_self] at hσ1; omega
                · rw [SimpleGraph.dist_comm (u := x₁) (v := u)] at hsum; omega
              · have h3' := List.mem_of_mem_tail h3
                rw [Walk.support_reverse, List.mem_reverse] at h3'
                obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp h3'
                have hj_le : j ≤ (τ.drop 1).length := by rw [Walk.length_support] at hj_lt; omega
                have hget := (τ.drop 1).getVert_eq_support_getElem hj_le
                rw [Walk.drop_getVert] at hget
                have hd := hτ.dist_getVert (Nat.zero_le (1 + j))
                  (by rw [Walk.drop_length] at hj_le; omega)
                rw [Walk.getVert_zero, Nat.sub_zero, hget, hj_eq, SimpleGraph.dist_self] at hd
                omega
          let q : K.Walk u a := Walk.cons hadj_uw W_rest.toPath.val
          have hq_path : q.IsPath := (Walk.cons_isPath_iff hadj_uw _).mpr
            ⟨W_rest.toPath.property,
              fun huq ↦ hu_not_rest (Walk.support_toPath_subset_support _ huq)⟩
          have hq_len : q.length ≤ 2 * R + 4 * δ + 4 := by
            have htp : W_rest.toPath.val.length ≤ W_rest.length :=
              Walk.length_bypass_le_length W_rest
            have hσt : σ_tail.length ≤ R := by
              simp only [σ_tail, Walk.length_copy, Walk.drop_length]
              have hσl : σ.length = K.dist u x₁ := hσ
              rcases hlen_case with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega
            have hβl : β.length ≤ 2 * δ := by rw [hrips.connected.geodesicWalk_length]; exact hx12
            have hτt : τ_tail.length ≤ R + 2 * δ := by
              simp only [τ_tail, Walk.length_reverse, Walk.drop_length]
              have hτl : τ.length = K.dist u x₂ := hτ
              rcases hlen_case with ⟨rfl, h1⟩ | ⟨_, h2⟩ <;> omega
            have hW_eq : W_rest.length = σ_tail.length + (β.length + τ_tail.length) := by
              simp only [W_rest, Walk.length_append]
            have hq_eq : q.length = W_rest.toPath.val.length + 1 := Walk.length_cons _ _
            omega
          exact ⟨a, q, ha_A, hadj_ua, hq_path, hq_len, by simp [q]⟩
      rcases (z n).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
      · rw [hx] at hstep_n
        dsimp only [Set.mem_ofPred_eq] at hn; rw [hx, mem_bowditchBasicSet_inl] at hn
        simp only [BowditchCompactification.toSum_inl] at hstep_n
        obtain ⟨σ, hσ, hσ1, hσ_w⟩ := hstep_n
        push Not at hn
        obtain ⟨τ, hτ, f', hf', hfτ⟩ := hn
        obtain rfl : f' = f := Finset.mem_singleton.mp hf'
        by_cases hshort : K.dist u x ≤ R
        · exact hbuild σ τ hσ hτ hσ1 hσ_w hfτ (by simp) (Or.inl ⟨rfl, hshort⟩)
        · push Not at hshort
          have hR_le : R ≤ σ.length := by rw [hσ]; omega
          let x₁ := σ.getVert R
          have hd_ux₁ : K.dist u x₁ = R := by simpa [x₁] using hσ.dist_getVert (Nat.zero_le R) hR_le
          obtain ⟨x₂, hx₂, hdx12⟩ := hrips.2 hσ hτ
            (show (Walk.nil : K.Walk x x).IsGeodesic by simp [Walk.isGeodesic_iff])
            x₁ (σ.getVert_mem_support R)
          have hx₂_τ : x₂ ∈ τ.support := hx₂.elim id fun h ↦ by
            simp only [Walk.support_nil, List.mem_singleton] at h; subst h; exact τ.end_mem_support
          have hd_ux₂ : K.dist u x₂ ≤ R + 2 * δ :=
            (hrips.connected.dist_triangle (u := u) (v := x₁) (w := x₂)).trans (by omega)
          have hd_ux₂_ge : K.dist u f' ≤ K.dist u x₂ := by
            have := hrips.connected.dist_triangle (u := u) (v := x₂) (w := x₁)
            rw [SimpleGraph.dist_comm (u := x₂) (v := x₁)] at this
            dsimp only [R] at hd_ux₁; omega
          have hf_on_take : f' ∈ (τ.takeUntil x₂ hx₂_τ).support := by
            obtain ⟨i_f, hi_f_lt, hi_f_eq⟩ := List.mem_iff_getElem.mp hfτ
            have hi_f : i_f ≤ τ.length := by rw [Walk.length_support] at hi_f_lt; omega
            have hgf := τ.getVert_eq_support_getElem hi_f |>.trans hi_f_eq
            have hif_eq : i_f = K.dist u f' := by
              have := hτ.dist_getVert (Nat.zero_le i_f) hi_f
              rw [Walk.getVert_zero, Nat.sub_zero, hgf] at this; exact this.symm
            have hlen_tu : (τ.takeUntil x₂ hx₂_τ).length = K.dist u x₂ :=
              hτ.subwalk (τ.isSubwalk_takeUntil hx₂_τ)
            have hspec := Walk.take_spec τ hx₂_τ
            have hget := congrArg (fun q ↦ q.getVert i_f) hspec
            rw [Walk.getVert_append] at hget
            split_ifs at hget with hlt
            · rw [← hgf, ← hget]; exact Walk.getVert_mem_support _ i_f
            · have h_eq : i_f = (τ.takeUntil x₂ hx₂_τ).length := by omega
              rw [h_eq, Nat.sub_self, Walk.getVert_zero] at hget
              rw [← hgf, h_eq, ← hget]; exact Walk.end_mem_support _
          let σ_cut : K.Walk u x₁ := σ.take R
          have hσ_cut : σ_cut.IsGeodesic := hσ.subwalk (σ.isSubwalk_take R)
          have hσ_cut_len : 1 ≤ σ_cut.length := by rw [hσ_cut, hd_ux₁]; omega
          have hσ_cut_w : σ_cut.getVert 1 = w n := by
            rw [Walk.take_getVert, min_eq_right (by omega : 1 ≤ R), hσ_w]
          exact hbuild σ_cut (τ.takeUntil x₂ hx₂_τ) hσ_cut
            (hτ.subwalk (τ.isSubwalk_takeUntil hx₂_τ))
            hσ_cut_len hσ_cut_w hf_on_take (by omega) (Or.inr ⟨hd_ux₁, hd_ux₂⟩)
      · rw [hζ] at hstep_n
        dsimp only [Set.mem_ofPred_eq] at hn; rw [hζ, mem_bowditchBasicSet_inr] at hn
        simp only [BowditchCompactification.toSum_inr] at hstep_n
        obtain ⟨γ₁, ⟨hγ₁_ray, hγ₁0, hγ₁_lim⟩, hγ₁_w⟩ := hstep_n
        push Not at hn
        obtain ⟨γ₂, ⟨hγ₂_ray, hγ₂0, hγ₂_lim⟩, t, ht_mem⟩ := hn
        obtain rfl : γ₂ t = f := Finset.mem_singleton.mp ht_mem
        have ht_le : t ≤ R := by
          have : K.dist u (γ₂ t) = t := by
            rw [← hγ₂0, hγ₂_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
          omega
        let σ_cut : K.Walk u (γ₁ R) := (hγ₁_ray.walk 0 R).copy hγ₁0 (by rw [Nat.zero_add])
        let τ_cut : K.Walk u (γ₂ R) := (hγ₂_ray.walk 0 R).copy hγ₂0 (by rw [Nat.zero_add])
        have hσ_cut : σ_cut.IsGeodesic := by
          rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₁_ray.walk_length, ← hγ₁0,
            hγ₁_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hτ_cut : τ_cut.IsGeodesic := by
          rw [Walk.isGeodesic_iff, Walk.length_copy, hγ₂_ray.walk_length, ← hγ₂0,
            hγ₂_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hclose := dist_le_two_mul_of_mem_cgrSet hrips o u
          ⟨hγ₁_ray, hγ₁0, hγ₁_lim⟩ ⟨hγ₂_ray, hγ₂0, hγ₂_lim⟩ R
        have hd_u1 : K.dist u (γ₁ R) = R := by
          rw [← hγ₁0, hγ₁_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hd_u2 : K.dist u (γ₂ R) = R := by
          rw [← hγ₂0, hγ₂_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
        have hσ_w' : σ_cut.getVert 1 = w n := by
          rw [Walk.getVert_copy, hγ₁_ray.walk_getVert 0 R (by omega), Nat.zero_add, hγ₁_w]
        have hf_τ : γ₂ t ∈ τ_cut.support := by
          rw [Walk.support_copy]; simpa using hγ₂_ray.mem_support_walk 0 R ht_le
        exact hbuild σ_cut τ_cut hσ_cut hτ_cut (by simp [σ_cut]; omega) hσ_w' hf_τ hclose
          (Or.inr ⟨hd_u1, by omega⟩)
    obtain ⟨a, q, ha_A, hadj_ua, hqp, hql, hq1⟩ := hex_pair
    exact Set.mem_iUnion₂.mpr ⟨a, ha_A, hadj_ua, q, hqp, hql, hq1⟩
  have hfin_all : (⋃ f ∈ F', {n : ℕ | z n ∉ bowditchBasicSet hrips o u {f}}).Finite :=
    F'.finite_toSet.biUnion hfin_f
  obtain ⟨N, hN⟩ := hfin_all.bddAbove
  refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  rcases (z n).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
  · rw [hx, mem_bowditchBasicSet_inl]
    intro p hp f hfF' hfp
    have hnot_mem : n ∉ ⋃ f ∈ F', {n : ℕ | z n ∉ bowditchBasicSet hrips o u {f}} := fun hmem ↦ by
      have := hN hmem; omega
    refine hnot_mem (Set.mem_iUnion₂.mpr ⟨f, hfF', ?_⟩)
    rw [Set.mem_ofPred_eq, hx, mem_bowditchBasicSet_inl]; push Not
    exact ⟨p, hp, f, Finset.mem_singleton_self f, hfp⟩
  · rw [hζ, mem_bowditchBasicSet_inr]
    intro γ hγ k hkF'
    have hnot_mem : n ∉ ⋃ f ∈ F', {n : ℕ | z n ∉ bowditchBasicSet hrips o u {f}} := fun hmem ↦ by
      have := hN hmem; omega
    refine hnot_mem (Set.mem_iUnion₂.mpr ⟨γ k, hkF', ?_⟩)
    rw [Set.mem_ofPred_eq, hζ, mem_bowditchBasicSet_inr]; push Not
    exact ⟨γ, hγ, k, Finset.mem_singleton_self _⟩

/-- Every sequence in the Bowditch compactification $\Delta K$ of a connected Rips-hyperbolic fine
simple graph has a convergent subsequence (`SeqCompactSpace`). -/
theorem BowditchCompactification.seqCompactSpace (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : SeqCompactSpace (BowditchCompactification hrips o) := by
  classical
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  refine isSeqCompact_univ_iff.mp fun z _ ↦ ?_
  have hrep : ∀ n, ∃ (g : ℕ → V) (L : ℕ∞),
      g 0 = o ∧
      (∀ (i j : ℕ), (i : ℕ∞) ≤ L → (j : ℕ∞) ≤ L → K.dist (g i) (g j) = Nat.dist i j) ∧
      (∀ x : V, z n = inl hrips o x → L = (K.dist o x : ℕ∞) ∧ g (K.dist o x) = x) ∧
      (∀ ζ, z n = inr hrips o ζ →
        L = ⊤ ∧ ∃ hγ : K.IsCombGeodesicRay g, g 0 = o ∧ hγ.limit hrips o = ζ) := by
    intro n
    rcases (z n).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
    · let p := hrips.connected.geodesicWalk o x
      have hp := hrips.connected.isGeodesic_geodesicWalk o x
      refine ⟨fun i ↦ p.getVert i, (p.length : ℕ∞), Walk.getVert_zero p,
        fun i j hi hj ↦ ?_, fun x' hx' ↦ ?_, fun ζ' hζ' ↦ ?_⟩
      · have hi' : i ≤ p.length := by exact_mod_cast hi
        have hj' : j ≤ p.length := by exact_mod_cast hj
        rcases le_total i j with hle | hle
        · rw [hp.dist_getVert hle hj', Nat.dist_eq_sub_of_le hle]
        · rw [SimpleGraph.dist_comm, hp.dist_getVert hle hi', Nat.dist_comm,
            Nat.dist_eq_sub_of_le hle]
      · obtain rfl : x' = x := inl_inj.mp (hx'.symm.trans hx)
        exact ⟨by rw [hp], by change p.getVert (K.dist o x') = x'; rw [← hp, Walk.getVert_length]⟩
      · exact ((inl_ne_inr x ζ') (hx.symm.trans hζ')).elim
    · obtain ⟨γ, hγ_ray, hγ0, hγ_lim⟩ := nonempty_cgrSet_of_isFine hrips hfine o o ζ
      refine ⟨γ, ⊤, hγ0, fun i j _ _ ↦ hγ_ray i j, fun x' hx' ↦ ?_, fun ζ' hζ' ↦ ?_⟩
      · exact ((inl_ne_inr x' ζ) (hx'.symm.trans hζ)).elim
      · obtain rfl : ζ' = ζ := inr_inj.mp (hζ'.symm.trans hζ)
        exact ⟨rfl, hγ_ray, hγ0, hγ_lim⟩
  choose g L hg0 hg_iso hg_inl hg_inr using hrep
  have hstep_from : ∀ (n k : ℕ), ((k + 1 : ℕ) : ℕ∞) ≤ L n →
      match (z n).toSum with
      | Sum.inl x => ∃ p : K.Walk (g n k) x, p.IsGeodesic ∧ 1 ≤ p.length ∧ p.getVert 1 = g n (k + 1)
      | Sum.inr ζ => ∃ γ ∈ cgrSet hrips o (g n k) ζ, γ 1 = g n (k + 1) := by
    intro n k hk
    rcases (z n).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
    · rw [hx]; simp only [inl]
      obtain ⟨hLn, hgx⟩ := hg_inl n x hx
      have hkd : k + 1 ≤ K.dist o x := by rw [hLn] at hk; exact_mod_cast hk
      have hex_walk : ∀ d : ℕ, k + d ≤ K.dist o x →
          ∃ p : K.Walk (g n k) (g n (k + d)),
            p.length = d ∧ ∀ i ≤ d, p.getVert i = g n (k + i) := by
        intro d hd
        induction d with
        | zero => exact ⟨Walk.nil, rfl, fun i hi ↦ by
            obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
            simp only [Walk.getVert_zero, Nat.add_zero]⟩
        | succ d ih =>
          obtain ⟨p, hpl, hpget⟩ := ih (by omega)
          have hadj : K.Adj (g n (k + d)) (g n (k + d + 1)) :=
            (dist_eq_one_iff_adj (G := K)).mp (by
              rw [hg_iso n (k + d) (k + d + 1)
                (by rw [hLn]; exact_mod_cast (by omega : k + d ≤ K.dist o x))
                (by rw [hLn]; exact_mod_cast hd), Nat.dist_eq_sub_of_le (Nat.le_succ _)]; omega)
          refine ⟨p.append (.cons hadj .nil), by simp [hpl], fun i hi ↦ ?_⟩
          rw [Walk.getVert_append, hpl]
          split_ifs with hlt
          · exact hpget i (by omega)
          · rcases lt_or_eq_of_le hi with hlt' | rfl
            · obtain rfl : i = d := by omega
              simp
            · simp [Nat.add_assoc]
      obtain ⟨p, hpl, hpget⟩ := hex_walk (K.dist o x - k) (by omega)
      let p' : K.Walk (g n k) x := p.copy rfl (by rw [Nat.add_sub_of_le (by omega), hgx])
      refine ⟨p', ?_, by rw [Walk.length_copy, hpl]; omega, ?_⟩
      · rw [Walk.isGeodesic_iff, Walk.length_copy, hpl]
        have heq_sub : K.dist (g n k) (g n (K.dist o x)) = K.dist o x - k := by
          rw [hg_iso n k (K.dist o x)
            (by rw [hLn]; exact_mod_cast (by omega : k ≤ K.dist o x)) (by rw [hLn]),
            Nat.dist_eq_sub_of_le (by omega)]
        rw [hgx] at heq_sub; exact heq_sub.symm
      · rw [Walk.getVert_copy]; exact hpget 1 (by omega)
    · rw [hζ]; simp only [inr]
      obtain ⟨_, hγ_ray, _, hγ_lim⟩ := hg_inr n ζ hζ
      exact ⟨fun i ↦ g n (k + i),
        ⟨hγ_ray.shift k, rfl, (hγ_ray.limit_shift hrips o k).trans hγ_lim⟩, rfl⟩
  by_cases hbranch : ∃ (k : ℕ) (S : Set ℕ), S.Infinite ∧ (∀ n ∈ S, (k : ℕ∞) ≤ L n) ∧
      (∃ u : V, ∀ n ∈ S, g n k = u) ∧
      ((S ∩ {n | L n = (k : ℕ∞)}).Infinite ∨
        ((fun n ↦ g n (k + 1)) '' (S ∩ {n | ((k + 1 : ℕ) : ℕ∞) ≤ L n})).Infinite)
  · obtain ⟨k, S, _, _, ⟨u, hgu⟩, hterm | hinf_img⟩ := hbranch
    · obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop
        (Nat.frequently_atTop_iff_infinite.mpr hterm)
      refine ⟨inl hrips o u, Set.mem_univ _, φ, hφ_mono, ?_⟩
      have hconst : ∀ m, z (φ m) = inl hrips o u := fun m ↦ by
        obtain ⟨hnS, hLn⟩ := hφ_mem m
        rcases (z (φ m)).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
        · obtain ⟨hL', hgx⟩ := hg_inl (φ m) x hx
          have hkd : K.dist o x = k := by exact_mod_cast hL'.symm.trans hLn
          rw [hx, inl_inj, ← hgx, hkd, hgu (φ m) hnS]
        · obtain ⟨hL', _⟩ := hg_inr (φ m) ζ hζ
          exact absurd (hL'.symm.trans hLn) (by simp)
      change Tendsto (fun m ↦ z (φ m)) atTop (𝓝 (inl hrips o u))
      simp_rw [hconst]; exact tendsto_const_nhds
    · let T : Set ℕ := S ∩ {n | ((k + 1 : ℕ) : ℕ∞) ≤ L n}
      have hex_next : ∀ (M : ℕ) (prev : Finset V),
          ∃ n ∈ T, M < n ∧ g n (k + 1) ∉ prev := fun M prev ↦ by
        by_contra hnone; push Not at hnone
        have hsub : (fun n ↦ g n (k + 1)) '' T ⊆
            (((Finset.range (M + 1)).image fun n ↦ g n (k + 1)) ∪ prev : Finset V) := by
          rintro w ⟨n, hnT, rfl⟩
          by_cases hn : n ≤ M
          · exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hnone n hnT (by omega)))
        exact hinf_img ((Finset.finite_toSet _).subset hsub)
      let recBuild : ℕ → {p : ℕ × Finset V // p.1 ∈ T ∧ g p.1 (k + 1) ∈ p.2} := Nat.rec
        (let h := hex_next 0 ∅
         ⟨(h.choose, {g h.choose (k + 1)}), h.choose_spec.1, Finset.mem_singleton_self _⟩)
        (fun _ prev ↦
          let h := hex_next prev.val.1 prev.val.2
          ⟨(h.choose, insert (g h.choose (k + 1)) prev.val.2),
            h.choose_spec.1, Finset.mem_insert_self _ _⟩)
      let φ : ℕ → ℕ := fun m ↦ (recBuild m).val.1
      have hφ_mem : ∀ m, φ m ∈ T := fun m ↦ (recBuild m).property.1
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        (hex_next (recBuild m).val.1 (recBuild m).val.2).choose_spec.2.1
      have hsub_fin : ∀ {i j : ℕ}, i ≤ j → (recBuild i).val.2 ⊆ (recBuild j).val.2 :=
        fun {i j} hij ↦ by
        induction hij with
        | refl => exact Subset.rfl
        | @step m _ ih => exact ih.trans (Finset.subset_insert _ _)
      have hw_inj : Function.Injective fun m ↦ g (φ m) (k + 1) := by
        intro i j heq
        rcases lt_trichotomy i j with hij | rfl | hji
        · exfalso
          have hmem_i : g (φ i) (k + 1) ∈ (recBuild (j - 1)).val.2 :=
            hsub_fin (by omega : i ≤ j - 1) (recBuild i).property.2
          have hnot : g (φ j) (k + 1) ∉ (recBuild (j - 1)).val.2 := by
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simpa only [Nat.add_sub_cancel] using
              (hex_next (recBuild j').val.1 (recBuild j').val.2).choose_spec.2.2
          change g (φ i) (k + 1) = g (φ j) (k + 1) at heq
          exact hnot (heq ▸ hmem_i)
        · rfl
        · exfalso
          have hmem_j : g (φ j) (k + 1) ∈ (recBuild (i - 1)).val.2 :=
            hsub_fin (by omega : j ≤ i - 1) (recBuild j).property.2
          have hnot : g (φ i) (k + 1) ∉ (recBuild (i - 1)).val.2 := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            simpa only [Nat.add_sub_cancel] using
              (hex_next (recBuild i').val.1 (recBuild i').val.2).choose_spec.2.2
          change g (φ i) (k + 1) = g (φ j) (k + 1) at heq
          exact hnot (heq.symm ▸ hmem_j)
      refine ⟨inl hrips o u, Set.mem_univ _, φ, hφ_mono,
        tendsto_inl_of_injective_first_step hfine o u hw_inj fun m ↦ ?_⟩
      have hstep := hstep_from (φ m) k (hφ_mem m).2
      rwa [hgu (φ m) (hφ_mem m).1] at hstep
  · push Not at hbranch
    have step : ∀ (k : ℕ) (S : Set ℕ), S.Infinite → (∀ n ∈ S, (k : ℕ∞) ≤ L n) →
        (∃ u : V, ∀ n ∈ S, g n k = u) →
        ∃ (w : V), (S ∩ {n | ((k + 1 : ℕ) : ℕ∞) ≤ L n ∧ g n (k + 1) = w}).Infinite := by
      intro k S hS_inf hS_len hS_eq
      obtain ⟨hterm_fin, himg_fin⟩ := hbranch k S hS_inf hS_len hS_eq
      let T : Set ℕ := S ∩ {n | ((k + 1 : ℕ) : ℕ∞) ≤ L n}
      have hT_inf : T.Infinite := by
        intro hT_fin
        have hS_sub : S ⊆ (S ∩ {n | L n = (k : ℕ∞)}) ∪ T := fun n hn ↦ by
          have hkL := hS_len n hn
          cases hLn : L n with
          | top => exact Or.inr ⟨hn, by simp [hLn]⟩
          | coe d =>
            have hkd : k ≤ d := by rw [hLn] at hkL; exact_mod_cast hkL
            rcases eq_or_lt_of_le hkd with rfl | hlt
            · exact Or.inl ⟨hn, hLn⟩
            · refine Or.inr ⟨hn, ?_⟩
              change ((k + 1 : ℕ) : ℕ∞) ≤ L n
              rw [hLn]; exact_mod_cast hlt
        exact hS_inf ((hterm_fin.union hT_fin).subset hS_sub)
      by_contra hnone; push Not at hnone
      refine hT_inf ((himg_fin.biUnion fun w _ ↦ hnone w).subset fun n hnT ↦ ?_)
      exact Set.mem_iUnion₂.mpr ⟨g n (k + 1), ⟨n, hnT, rfl⟩, hnT.1, hnT.2, rfl⟩
    let chain : ∀ k : ℕ,
        {q : V × Set ℕ // q.2.Infinite ∧ ∀ n ∈ q.2, (k : ℕ∞) ≤ L n ∧ g n k = q.1} :=
      Nat.rec
        ⟨(o, Set.univ), Set.infinite_univ, fun n _ ↦ ⟨by simp, hg0 n⟩⟩
        (fun k prev ↦
          let h := step k prev.val.2 prev.property.1 (fun n hn ↦ (prev.property.2 n hn).1)
            ⟨prev.val.1, fun n hn ↦ (prev.property.2 n hn).2⟩
          ⟨(h.choose, prev.val.2 ∩ {n | ((k + 1 : ℕ) : ℕ∞) ≤ L n ∧ g n (k + 1) = h.choose}),
            h.choose_spec, fun _ hn ↦ hn.2⟩)
    let γ : ℕ → V := fun k ↦ (chain k).val.1
    let S : ℕ → Set ℕ := fun k ↦ (chain k).val.2
    have hS_inf : ∀ k, (S k).Infinite := fun k ↦ (chain k).property.1
    have hS_prop : ∀ k n, n ∈ S k → (k : ℕ∞) ≤ L n ∧ g n k = γ k :=
      fun k n hn ↦ (chain k).property.2 n hn
    have hS_sub : ∀ {i j : ℕ}, i ≤ j → S j ⊆ S i := fun {i j} hij ↦ by
      induction hij with
      | refl => exact Subset.rfl
      | @step k _ ih => exact (Set.inter_subset_left : S (k + 1) ⊆ S k).trans ih
    have hγ0 : γ 0 = o := rfl
    have hγ_ray : K.IsCombGeodesicRay γ := fun i j ↦ by
      obtain ⟨n, hn⟩ := (hS_inf (max i j)).nonempty
      have hi := hS_prop i n (hS_sub (le_max_left i j) hn)
      have hj := hS_prop j n (hS_sub (le_max_right i j) hn)
      rw [← hi.2, ← hj.2]; exact hg_iso n i j hi.1 hj.1
    let φ : ℕ → ℕ := Nat.rec ((hS_inf 0).nonempty.some)
      (fun k prev ↦ ((hS_inf (k + 1)).exists_gt prev).choose)
    have hφ_mem : ∀ k, φ k ∈ S k := fun k ↦ by
      cases k with
      | zero => exact (hS_inf 0).nonempty.some_mem
      | succ k => exact ((hS_inf (k + 1)).exists_gt (φ k)).choose_spec.1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      ((hS_inf (k + 1)).exists_gt (φ k)).choose_spec.2
    let η := hγ_ray.limit hrips o
    refine ⟨inr hrips o η, Set.mem_univ _, φ, hφ_mono,
      tendsto_inr_of_extGromovProduct_tendsto_top hfine o ?_⟩
    rw [ENNReal.tendsto_nhds_top_iff_nat]
    intro m
    refine eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩
    have hprop := hS_prop (m + 1) (φ k) (hS_sub hk (hφ_mem k))
    have hgp_ge : ∀ (w : V) (d : ℕ),
        m + 1 ≤ d → K.dist o w = d → K.dist (γ (m + 1)) w = d - (m + 1) →
        ∀ j ≥ m + 1, (m + 1 : ℝ) ≤ Metric.gromovProduct o w (γ j) := by
      intro w d hmd hdow hdγw j hj
      have hdoγ : K.dist o (γ j) = j := by
        rw [← hγ0, hγ_ray.dist_of_le (Nat.zero_le _), Nat.sub_zero]
      have hdγ : K.dist (γ (m + 1)) (γ j) = j - (m + 1) := hγ_ray.dist_of_le hj
      have htri := hrips.connected.dist_triangle (u := w) (v := γ (m + 1)) (w := γ j)
      rw [SimpleGraph.dist_comm (u := w) (v := γ (m + 1))] at htri
      rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
        Connected.metricSpace_dist_eq, hdow, hdoγ]
      have hnat : 2 * (m + 1) + K.dist w (γ j) ≤ d + j := by omega
      have hreal : (2 * (m + 1) : ℝ) + (K.dist w (γ j) : ℝ) ≤ (d : ℝ) + (j : ℝ) := by
        exact_mod_cast hnat
      linarith
    rcases (z (φ k)).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ζ, hζ⟩
    · change (m : ℝ≥0∞) < Metric.extGromovProduct o (z (φ k)).toGromovCompactification (.inr o η)
      rw [hx, toGromovCompactification_inl]
      obtain ⟨hLn, hgx⟩ := hg_inl (φ k) x hx
      have hmd : m + 1 ≤ K.dist o x := by rw [hLn] at hprop; exact_mod_cast hprop.1
      have hdγx : K.dist (γ (m + 1)) x = K.dist o x - (m + 1) := by
        have hiso := hg_iso (φ k) (m + 1) (K.dist o x) hprop.1 (by rw [hLn])
        rw [hprop.2, hgx, Nat.dist_eq_sub_of_le hmd] at hiso
        exact hiso
      have hspl : ENNReal.ofReal ((m + 1 : ℕ) : ℝ) ≤ Metric.seqPairLiminf o (fun _ ↦ x) γ :=
        Metric.le_seqPairLiminf_of_exists ⟨m + 1, fun _ _ j hj ↦
          ENNReal.ofReal_le_ofReal (by push_cast; exact hgp_ge x (K.dist o x) hmd rfl hdγx j hj)⟩
      have hle := hspl.trans (Metric.seqPairLiminf_le_extGromovProduct
        (z := .inl o x) (w := .inr o η) rfl ⟨hγ_ray.isGromovSeq hrips.connected o, rfl⟩)
      exact lt_of_lt_of_le (by rw [ENNReal.ofReal_natCast]; exact_mod_cast Nat.lt_succ_self m) hle
    · change (m : ℝ≥0∞) < Metric.extGromovProduct o (z (φ k)).toGromovCompactification (.inr o η)
      rw [hζ, toGromovCompactification_inr]
      obtain ⟨_, hζ_ray, hζ0, hζ_lim⟩ := hg_inr (φ k) ζ hζ
      have hspl : ENNReal.ofReal ((m + 1 : ℕ) : ℝ) ≤ Metric.seqPairLiminf o (g (φ k)) γ :=
        Metric.le_seqPairLiminf_of_exists ⟨m + 1, fun i hi j hj ↦
          ENNReal.ofReal_le_ofReal (by
            push_cast
            have hdoi : K.dist o (g (φ k) i) = i := by
              rw [← hζ0, hζ_ray.dist_of_le (Nat.zero_le i), Nat.sub_zero]
            have hdγi : K.dist (γ (m + 1)) (g (φ k) i) = i - (m + 1) := by
              rw [← hprop.2, hζ_ray.dist_of_le hi]
            exact hgp_ge (g (φ k) i) i hi hdoi hdγi j hj)⟩
      have hle := hspl.trans (Metric.seqPairLiminf_le_extGromovProduct
        (z := .inr o ζ) (w := .inr o η)
        ⟨hζ_ray.isGromovSeq hrips.connected o, hζ_lim⟩
        ⟨hγ_ray.isGromovSeq hrips.connected o, rfl⟩)
      exact lt_of_lt_of_le (by rw [ENNReal.ofReal_natCast]; exact_mod_cast Nat.lt_succ_self m) hle

/-- The Bowditch compactification $\Delta K$ of any countable connected Rips-hyperbolic fine simple
graph is compact. -/
theorem BowditchCompactification.compactSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : CompactSpace (BowditchCompactification hrips o) := by
  have _ : SeqCompactSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.seqCompactSpace hrips hfine o
  exact LindelofSpace.compactSpace

/-- The Bowditch compactification $\Delta K$ of any countable connected Rips-hyperbolic fine simple
graph is metrizable. -/
theorem BowditchCompactification.metrizableSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : MetrizableSpace (BowditchCompactification hrips o) := by
  have _ : T2Space (BowditchCompactification hrips o) :=
    BowditchCompactification.t2Space hrips hfine o
  have _ : CompactSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.compactSpace hrips hfine o
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- The Bowditch compactification $\Delta K$ of any countable connected Rips-hyperbolic fine simple
graph is Polish. -/
theorem BowditchCompactification.polishSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : PolishSpace (BowditchCompactification hrips o) := by
  have _ : CompactSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.compactSpace hrips hfine o
  have _ : MetrizableSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.metrizableSpace hrips hfine o
  exact CompactSpace.polishSpace_of_metrizableSpace

/-- Every finite-degree vertex `v` defines an isolated singleton `{inl v} = M(v, N_K(v))` in
`BowditchCompactification hrips o`. -/
theorem BowditchCompactification.isOpen_singleton_inl_of_finite_neighborSet
    (hrips : K.IsRipsHyperbolicWith δ) (hfine : K.IsFine) (o v : V)
    (hfin : (K.neighborSet v).Finite) :
    IsOpen ({BowditchCompactification.inl hrips o v} : Set (BowditchCompactification hrips o)) := by
  have hv_not : v ∉ hfin.toFinset := by
    simp only [Set.Finite.mem_toFinset, mem_neighborSet]; exact K.loopless.irrefl v
  have heq : ({BowditchCompactification.inl hrips o v} : Set (BowditchCompactification hrips o)) =
      bowditchBasicSet hrips o v hfin.toFinset := by
    ext z; simp only [Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact inl_self_mem_bowditchBasicSet hv_not
    · intro hz
      rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
      · rw [inl_inj]
        by_contra hne
        let p := hrips.connected.geodesicWalk v x
        have hp := hrips.connected.isGeodesic_geodesicWalk v x
        have hpos : 0 < p.length := by
          rw [hp]; by_contra h0; exact hne (hrips.connected.dist_eq_zero_iff.mp (by omega)).symm
        have hadj : K.Adj v (p.getVert 1) := by simpa using p.adj_getVert_succ hpos
        exact hz p hp (p.getVert 1) (hfin.mem_toFinset.mpr hadj) (p.getVert_mem_support 1)
      · exfalso
        obtain ⟨γ, hγ_ray, hγ0, hγ_lim⟩ := nonempty_cgrSet_of_isFine hrips hfine o v η
        have hadj : K.Adj v (γ 1) := by rw [← hγ0]; exact hγ_ray.adj_succ 0
        exact hz γ ⟨hγ_ray, hγ0, hγ_lim⟩ 1 (hfin.mem_toFinset.mpr hadj)
  rw [heq]; exact isOpen_bowditchBasicSet hv_not

end BowditchGeometry

/-! ### 5. Graph Bowditch Boundary $\partial_{\mathrm{Bow}} K$ -/

section GraphBowditchBoundary

variable {V : Type*} {K : SimpleGraph V} {δ : ℕ}

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K \subseteq \Delta K$, obtained by
removing all finite-degree vertices from $\Delta K$: it consists of all infinite-degree vertices
together with the Gromov boundary $\partial K$. -/
def GraphBowditchBoundary (hrips : K.IsRipsHyperbolicWith δ) (o : V) :
    Set (BowditchCompactification hrips o) :=
  {z | ∀ v : V, z = BowditchCompactification.inl hrips o v → (K.neighborSet v).Infinite}

theorem graphBowditchBoundary_def (hrips : K.IsRipsHyperbolicWith δ) (o : V) :
    GraphBowditchBoundary hrips o =
      {z | ∀ v : V, z = BowditchCompactification.inl hrips o v → (K.neighborSet v).Infinite} := rfl

@[simp]
theorem mem_graphBowditchBoundary_inl {hrips : K.IsRipsHyperbolicWith δ} {o v : V} :
    BowditchCompactification.inl hrips o v ∈ GraphBowditchBoundary hrips o ↔
      (K.neighborSet v).Infinite := by
  simp [GraphBowditchBoundary]

@[simp]
theorem inr_mem_graphBowditchBoundary (hrips : K.IsRipsHyperbolicWith δ) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) :
    BowditchCompactification.inr hrips o η ∈ GraphBowditchBoundary hrips o := by
  intro v hv; exact (BowditchCompactification.inr_ne_inl η v hv).elim

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ is closed in $\Delta K$. -/
theorem isClosed_graphBowditchBoundary (hrips : K.IsRipsHyperbolicWith δ) (hfine : K.IsFine)
    (o : V) : IsClosed (GraphBowditchBoundary hrips o) := by
  rw [← isOpen_compl_iff]
  have hcompl : (GraphBowditchBoundary hrips o)ᶜ =
      ⋃ (v : V) (_ : (K.neighborSet v).Finite),
        ({BowditchCompactification.inl hrips o v} : Set (BowditchCompactification hrips o)) := by
    ext z; simp only [Set.mem_compl_iff, GraphBowditchBoundary, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_singleton_iff, Set.Infinite, not_forall, not_not]
    constructor
    · rintro ⟨v, rfl, hfin⟩; exact ⟨v, hfin, rfl⟩
    · rintro ⟨v, hfin, rfl⟩; exact ⟨v, rfl, hfin⟩
  rw [hcompl]
  exact isOpen_iUnion fun v ↦ isOpen_iUnion fun hfin ↦
    BowditchCompactification.isOpen_singleton_inl_of_finite_neighborSet hrips hfine o v hfin

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ of any countable connected
Rips-hyperbolic fine simple graph is compact. -/
theorem GraphBowditchBoundary.compactSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : CompactSpace (GraphBowditchBoundary hrips o) := by
  have _ : CompactSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.compactSpace hrips hfine o
  exact isCompact_iff_compactSpace.mp
    (isClosed_graphBowditchBoundary hrips hfine o).isCompact

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ of any countable connected
Rips-hyperbolic fine simple graph is Hausdorff. -/
theorem GraphBowditchBoundary.t2Space (hrips : K.IsRipsHyperbolicWith δ) (hfine : K.IsFine)
    (o : V) : T2Space (GraphBowditchBoundary hrips o) := by
  have _ : T2Space (BowditchCompactification hrips o) :=
    BowditchCompactification.t2Space hrips hfine o
  infer_instance

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ of any countable connected
Rips-hyperbolic fine simple graph is metrizable. -/
theorem GraphBowditchBoundary.metrizableSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : MetrizableSpace (GraphBowditchBoundary hrips o) := by
  have _ : MetrizableSpace (BowditchCompactification hrips o) :=
    BowditchCompactification.metrizableSpace hrips hfine o
  infer_instance

/-- The graph Bowditch boundary $\partial_{\mathrm{Bow}} K$ of any countable connected
Rips-hyperbolic fine simple graph is Polish. -/
theorem GraphBowditchBoundary.polishSpace [Countable V] (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) : PolishSpace (GraphBowditchBoundary hrips o) := by
  have _ : CompactSpace (GraphBowditchBoundary hrips o) :=
    GraphBowditchBoundary.compactSpace hrips hfine o
  have _ : MetrizableSpace (GraphBowditchBoundary hrips o) :=
    GraphBowditchBoundary.metrizableSpace hrips hfine o
  exact CompactSpace.polishSpace_of_metrizableSpace

/-- Canonical inclusion of the Gromov boundary $\partial K$ into the graph Bowditch boundary
$\partial_{\mathrm{Bow}} K$. -/
def GraphBowditchBoundary.inr (hrips : K.IsRipsHyperbolicWith δ) (o : V)
    (η : @Metric.GromovBoundary V hrips.connected.metricSpace.toPseudoMetricSpace o
      hrips.isGromovHyperbolic) : GraphBowditchBoundary hrips o :=
  ⟨BowditchCompactification.inr hrips o η, inr_mem_graphBowditchBoundary hrips o η⟩

/-- The canonical inclusion $\partial K \hookrightarrow \partial_{\mathrm{Bow}} K$ is a
topological embedding. -/
theorem GraphBowditchBoundary.isEmbedding_inr (hrips : K.IsRipsHyperbolicWith δ)
    (hfine : K.IsFine) (o : V) :
    let _ : MetricSpace V := hrips.connected.metricSpace
    let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
    Topology.IsEmbedding (GraphBowditchBoundary.inr hrips o) := by
  let _ : MetricSpace V := hrips.connected.metricSpace
  let _ : Metric.IsGromovHyperbolic V := hrips.isGromovHyperbolic
  exact Topology.IsEmbedding.codRestrict
    (BowditchCompactification.isEmbedding_inr hrips hfine o) _ _

theorem graphBowditchBoundary_map_mem {W : Type*} {L : SimpleGraph W}
    {δ₁ δ₂ : ℕ} (φ : K ≃g L) (hrips₁ : K.IsRipsHyperbolicWith δ₁)
    (hrips₂ : L.IsRipsHyperbolicWith δ₂) (o₁ : V) (o₂ : W)
    {z : BowditchCompactification hrips₁ o₁} (hz : z ∈ GraphBowditchBoundary hrips₁ o₁) :
    φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂ z ∈
      GraphBowditchBoundary hrips₂ o₂ := by
  rcases z.eq_inl_or_eq_inr with ⟨v, rfl⟩ | ⟨η, rfl⟩
  · rw [Iso.bowditchCompactificationHomeomorph_inl, mem_graphBowditchBoundary_inl]
    have himg : φ '' K.neighborSet v = L.neighborSet (φ v) := by
      ext w; simp only [Set.mem_image, mem_neighborSet]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact φ.map_rel_iff.mpr hu
      · intro hw; exact ⟨φ.symm w, by simpa using φ.symm.map_rel_iff.mpr hw, φ.apply_symm_apply w⟩
    rw [← himg, Set.infinite_image_iff φ.injective.injOn]
    exact mem_graphBowditchBoundary_inl.mp hz
  · rw [Iso.bowditchCompactificationHomeomorph_inr]; exact inr_mem_graphBowditchBoundary _ _ _

/-- Graph isomorphisms preserve the graph Bowditch boundary and induce homeomorphisms between
graph Bowditch boundaries. -/
noncomputable def Iso.graphBowditchBoundaryHomeomorph {W : Type*} {L : SimpleGraph W}
    {δ₁ δ₂ : ℕ} (φ : K ≃g L) (hrips₁ : K.IsRipsHyperbolicWith δ₁)
    (hrips₂ : L.IsRipsHyperbolicWith δ₂) (o₁ : V) (o₂ : W) :
    GraphBowditchBoundary hrips₁ o₁ ≃ₜ GraphBowditchBoundary hrips₂ o₂ where
  toFun z := ⟨φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂ z.val,
    graphBowditchBoundary_map_mem φ hrips₁ hrips₂ o₁ o₂ z.property⟩
  invFun w := ⟨φ.symm.bowditchCompactificationHomeomorph hrips₂ hrips₁ o₂ o₁ w.val,
    graphBowditchBoundary_map_mem φ.symm hrips₂ hrips₁ o₂ o₁ w.property⟩
  left_inv z := Subtype.ext
    ((φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂).symm_apply_apply z.val)
  right_inv w := Subtype.ext
    ((φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂).apply_symm_apply w.val)
  continuous_toFun :=
    ((φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂).continuous.comp
      continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    ((φ.bowditchCompactificationHomeomorph hrips₁ hrips₂ o₁ o₂).symm.continuous.comp
      continuous_subtypeVal).subtype_mk _

@[simp]
theorem Iso.graphBowditchBoundaryHomeomorph_inr {W : Type*} {L : SimpleGraph W}
    {δ₁ δ₂ : ℕ} (φ : K ≃g L) (hrips₁ : K.IsRipsHyperbolicWith δ₁)
    (hrips₂ : L.IsRipsHyperbolicWith δ₂) (o₁ : V) (o₂ : W)
    (η : @Metric.GromovBoundary V hrips₁.connected.metricSpace.toPseudoMetricSpace o₁
      hrips₁.isGromovHyperbolic) :
    φ.graphBowditchBoundaryHomeomorph hrips₁ hrips₂ o₁ o₂
      (GraphBowditchBoundary.inr hrips₁ o₁ η) =
      GraphBowditchBoundary.inr hrips₂ o₂
        (@Metric.gromovBoundaryHomeomorph V W
          hrips₁.connected.metricSpace.toPseudoMetricSpace
          hrips₂.connected.metricSpace.toPseudoMetricSpace
          hrips₁.isGromovHyperbolic hrips₂.isGromovHyperbolic
          hrips₁.connected.isRoughlyGeodesic hrips₂.connected.isRoughlyGeodesic
          1 0 (φ.isometryEquiv hrips₁.connected hrips₂.connected)
          (@IsometryEquiv.isQuasiIsometry V W
            hrips₁.connected.metricSpace.toPseudoMetricSpace
            hrips₂.connected.metricSpace.toPseudoMetricSpace
            (φ.isometryEquiv hrips₁.connected hrips₂.connected))
          o₁ o₂ η) := rfl

end GraphBowditchBoundary

end SimpleGraph
