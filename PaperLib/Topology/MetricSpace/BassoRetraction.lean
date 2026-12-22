module

public import PaperLib.Analysis.Normed.LipschitzFreeP.PMetricSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Basso's Finite Metric and `q`-Metric Retraction Theorems

For a finite pseudometric (in particular, metric) space `M` and any nonempty subset `S ⊆ M` whose
complement `Sᶜ` has cardinality `k`, there exists a `(k + 1)`-Lipschitz retraction `r : M → M` onto
`S` (`∀ x, r x ∈ S` and `∀ x ∈ S, r x = x`). Following Basso (*Lipschitz extensions to finitely
many points*, 2018), the retraction is obtained without `ε`-slack by choosing a simple graph `G` on
`M` that maximizes edge cardinality among all acyclic graphs having at most one vertex of `S` per
connected component, and minimizes total edge length `∑ e ∈ G.edgeFinset, dist e` within that
maximum-cardinality family. Every vertex `x : M` is then connected in `G` to a unique root
`r x ∈ S`, edge-exchange optimality bounds every path edge when `r x ≠ r y` by `dist x y`, and
disjointness of non-root path vertices in `Sᶜ` yields `dist (r x) (r y) ≤ (k + 1) * dist x y`.

Combining the finite metric retraction theorem with snowflaking (`d^q` via
`PaperLib.Metric.IsPMetric`) yields Basso's finite `q`-metric retraction theorem for `0 < q ≤ 1`
with sharp Lipschitz constant `(k + 1) ^ (1 / q)`, as well as target-universal Lipschitz extension
corollaries. Explicit witnesses on `{0, 1, 2} ⊆ ℝ` and on `{0, 1, ..., k + 1}` with
`|i - j| ^ (1 / q)` establish sharpness of `(k + 1)` and `(k + 1) ^ (1 / q)` for every `k ≥ 1` and
`0 < q ≤ 1`.

## Main declarations

* `Metric.IsSetRetraction`, `Metric.isSetRetraction_def`, `Metric.isSetRetraction_iff`,
  `Metric.IsSetRetraction.idem`, `Metric.IsSetRetraction.range_eq`,
  `Metric.not_exists_isSetRetraction_empty`, `Metric.IsSetRetraction.comp_lipschitz`:
  set retractions, basic calculus, nonemptiness obstruction, and Lipschitz extension transfer.
* `Metric.powDist`, `Metric.powDist_def`, `Metric.powDist_self`, `Metric.isPMetric_powDist`,
  `Metric.isPMetric_half_sqDist`:
  power-stretched Euclidean distances and `q`-metric (`PaperLib.Metric.IsPMetric`) examples.
* `Metric.exists_lipschitz_retraction`, `Metric.exists_lipschitzWith_retraction`,
  `Metric.exists_lipschitzWith_retraction_ncard`, `Metric.exists_lipschitzWith_retraction_filter`,
  `Metric.exists_lipschitz_retraction_filter`, `Metric.exists_lipschitzWith_retraction_finset`,
  `Metric.exists_lipschitz_retraction_finset`,
  `Metric.exists_lipschitzOnWith_retraction_subset_finset`,
  `Metric.exists_lipschitzWith_two_retraction_of_ncard_compl_le_one`,
  `Metric.exists_lipschitzWith_two_retraction_of_ncard_compl_eq_one`,
  `Metric.exists_lipschitzWith_two_retraction_of_natCard_compl_eq_one`:
  `Set`, `Finset`, finite-subset, and single-point complement (`2`-Lipschitz) retraction theorems.
* `Metric.bassoRetraction`, `Metric.bassoRetraction_mem`, `Metric.bassoRetraction_of_mem`,
  `Metric.bassoRetraction_idem`, `Metric.isSetRetraction_bassoRetraction`,
  `Metric.lipschitzWith_bassoRetraction`, `Metric.lipschitzWith_bassoRetraction_ncard`,
  `Metric.lipschitzWith_bassoRetraction_filter`, `Metric.dist_bassoRetraction_le`,
  `Metric.dist_bassoRetraction_le_filter`:
  canonical finite-space Basso retraction and its Lipschitz bounds.
* `Metric.IsPMetric.exists_retraction`, `Metric.IsPMetric.exists_retraction_ncard`,
  `Metric.IsPMetric.exists_retraction_filter`, `Metric.IsPMetric.exists_retraction_finset`,
  `Metric.IsPMetric.exists_retraction_subset_finset`,
  `Metric.IsPMetric.exists_retraction_of_ncard_compl_le_one`,
  `Metric.IsPMetric.exists_retraction_of_ncard_compl_eq_one`,
  `Metric.exists_retraction_of_isPMetric`, `Metric.exists_retraction_of_isPMetric_filter`:
  Basso's `(k + 1) ^ (1 / q)` retraction theorems for finite `q`-metric spaces.
* `LipschitzOnWith.exists_extension_finite_basso`,
  `LipschitzOnWith.exists_extension_fintype_basso`,
  `Metric.IsPMetric.exists_lipschitz_extension`:
  target-universal `(k + 1) * L` and `(k + 1) ^ (1 / q) * L` Lipschitz extension corollaries.
* `Metric.ThreePointReal`, `Metric.nontrivial_threePointReal`, `Metric.finite_threePointReal`,
  `Metric.threePointEndpoints`, `Metric.exists_lipschitzWith_two_retraction_threePointEndpoints`,
  `Metric.two_le_of_retraction_threePointEndpoints`,
  `Metric.not_exists_lipschitzWith_lt_two_retraction_threePointEndpoints`,
  `Metric.finPowDist`, `Metric.finPowDist_self`, `Metric.isPMetric_finPowDist`,
  `Metric.finEndpoints`, `Metric.exists_retraction_finEndpoints_finPowDist`,
  `Metric.rpow_le_of_retraction_finEndpoints_finPowDist`,
  `Metric.add_one_le_of_retraction_finEndpoints`:
  nontrivial positive and sharpness witnesses for `k = 1` and for arbitrary `k ≥ 1`, `0 < q ≤ 1`.

## References

* Marek Cúth, Tomáš Raunig, *Canonical embedding of Lipschitz-free $p$-spaces*, arXiv:2311.02920
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open PaperLib.Metric (IsPMetric isPMetric_iff)
open scoped NNReal

namespace Metric

/-! ### Set Retractions, Power Distances, and Lipschitz Extension Transfer -/

section RetractionAndPowDist

variable {X Y : Type*}

/-- A mapping `r : X → X` is a *retraction onto `S : Set X`* if `r` maps every point of `X` into
`S` and fixes `S` pointwise. -/
def IsSetRetraction (S : Set X) (r : X → X) : Prop := (∀ x, r x ∈ S) ∧ ∀ x ∈ S, r x = x

/-- Definitional equality for `Metric.IsSetRetraction`. -/
theorem isSetRetraction_def (S : Set X) (r : X → X) :
    IsSetRetraction S r = ((∀ x, r x ∈ S) ∧ ∀ x ∈ S, r x = x) := by rfl

@[grind =] theorem isSetRetraction_iff {S : Set X} {r : X → X} :
    IsSetRetraction S r ↔ (∀ x, r x ∈ S) ∧ ∀ x ∈ S, r x = x := by rfl

/-- Every point of `X` is mapped into `S` by a retraction onto `S`. -/
theorem IsSetRetraction.apply_mem {S : Set X} {r : X → X} (hr : IsSetRetraction S r) (x : X) :
    r x ∈ S := hr.1 x

/-- Every point of `S` is fixed by a retraction onto `S`. -/
theorem IsSetRetraction.eq_of_mem {S : Set X} {r : X → X} (hr : IsSetRetraction S r) {x : X}
    (hx : x ∈ S) : r x = x := hr.2 x hx

/-- Every set retraction is idempotent (`r (r x) = r x`). -/
theorem IsSetRetraction.idem {S : Set X} {r : X → X} (hr : IsSetRetraction S r) (x : X) :
    r (r x) = r x := hr.eq_of_mem (hr.apply_mem x)

/-- The range of a retraction onto `S` equals `S`. -/
theorem IsSetRetraction.range_eq {S : Set X} {r : X → X} (hr : IsSetRetraction S r) :
    range r = S := Subset.antisymm (range_subset_iff.2 hr.1) fun x hx ↦ ⟨x, hr.2 x hx⟩

/-- The identity map on `X` is a retraction onto `univ`. -/
@[simp] theorem isSetRetraction_id : IsSetRetraction (univ : Set X) id :=
  ⟨fun _ ↦ mem_univ _, fun _ _ ↦ rfl⟩

/-- A nonempty type admits no retraction onto the empty set. -/
theorem not_exists_isSetRetraction_empty [Nonempty X] :
    ¬ ∃ r : X → X, IsSetRetraction (∅ : Set X) r := fun ⟨_, hr, _⟩ ↦ hr (Classical.arbitrary X)

/-- A constant map `fun _ ↦ x₀` with `x₀ ∉ S` is not a retraction onto `S`. -/
theorem not_isSetRetraction_const_of_notMem {S : Set X} {x₀ : X} (hx₀ : x₀ ∉ S) :
    ¬ IsSetRetraction S (fun _ : X ↦ x₀) := fun hr ↦ hx₀ (hr.1 x₀)

/-- When `S` contains two distinct points, no constant map on `X` is a retraction onto `S`. -/
theorem not_isSetRetraction_const_of_nontrivial {S : Set X} (hS : S.Nontrivial) (c : X) :
    ¬ IsSetRetraction S (fun _ : X ↦ c) := fun hr ↦
  let ⟨x, hx, y, hy, hxy⟩ := hS; hxy ((hr.2 x hx).symm.trans (hr.2 y hy))

/-- Composing a map `f : X → Y` satisfying a Lipschitz-type bound on `S` with a retraction
`r : X → X` onto `S` produces an extension `f ∘ r` agreeing with `f` on `S` whose global constant
multiplies by the retraction constant. -/
theorem IsSetRetraction.comp_lipschitz {S : Set X} {r : X → X} {f : X → Y}
    (hr : IsSetRetraction S r) {dX : X → X → ℝ} {dY : Y → Y → ℝ} {K L : ℝ} (hL : 0 ≤ L)
    (hrK : ∀ x y, dX (r x) (r y) ≤ K * dX x y)
    (hf : ∀ u ∈ S, ∀ v ∈ S, dY (f u) (f v) ≤ L * dX u v) :
    EqOn (f ∘ r) f S ∧ ∀ x y, dY ((f ∘ r) x) ((f ∘ r) y) ≤ (K * L) * dX x y := by
  refine ⟨fun x hx ↦ congrArg f (hr.2 x hx), fun x y ↦ ?_⟩
  calc
    dY (f (r x)) (f (r y)) ≤ L * dX (r x) (r y) := hf (r x) (hr.1 x) (r y) (hr.1 y)
    _ ≤ L * (K * dX x y) := mul_le_mul_of_nonneg_left (hrK x y) hL
    _ = (K * L) * dX x y := by ring

/-- The power-stretched distance `powDist q x y := dist x y ^ (1 / q)` on a metric space. -/
noncomputable def powDist [Dist X] (q : ℝ) (x y : X) : ℝ := dist x y ^ (1 / q)

/-- Definitional unfolding of `Metric.powDist`. -/
theorem powDist_def [Dist X] (q : ℝ) (x y : X) : powDist q x y = dist x y ^ (1 / q) := by rfl

@[simp]
theorem powDist_self [PseudoMetricSpace X] {q : ℝ} (hq : q ≠ 0) (x : X) : powDist q x x = 0 := by
  rw [powDist_def, dist_self, Real.zero_rpow (one_div_ne_zero hq)]

/-- For any metric space `X` and `0 < q ≤ 1`, `powDist q x y = dist x y ^ (1 / q)` is a `q`-metric
(`Metric.IsPMetric`) on `X`. -/
theorem isPMetric_powDist [MetricSpace X] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    IsPMetric q (powDist q : X → X → ℝ) := by
  have hpow : ∀ x y : X, (powDist q x y) ^ q = dist x y := fun x y ↦ by
    rw [powDist_def, ← Real.rpow_mul dist_nonneg, one_div_mul_cancel hq₀.ne', Real.rpow_one]
  refine isPMetric_iff.mpr ⟨hq₀, hq₁, fun x y ↦ Real.rpow_nonneg dist_nonneg _, fun x y ↦ ?_,
    fun x y ↦ by simp only [powDist_def, dist_comm], fun x y z ↦ ?_⟩
  · refine ⟨fun h ↦ by_contra fun hxy ↦ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (1 / q)).ne' h, ?_⟩
    rintro rfl; exact powDist_self hq₀.ne' x
  · rw [hpow, hpow, hpow]; exact dist_triangle x y z

/-- On `ℝ`, the squared Euclidean distance `(x - y) ^ 2` is a `(1 / 2)`-metric. -/
theorem isPMetric_half_sqDist : IsPMetric (1 / 2) (fun x y : ℝ ↦ (x - y) ^ 2) := by
  have heq : (fun x y : ℝ ↦ (x - y) ^ 2) = powDist (1 / 2) := by
    ext x y; rw [powDist_def, Real.dist_eq, one_div_one_div, Real.rpow_two, sq_abs]
  exact heq ▸ isPMetric_powDist (by norm_num) (by norm_num)

end RetractionAndPowDist

/-! ### Minimum-Weight `S`-Forests and Basso's Finite Metric Retraction Theorem -/

section ForestHelpers

private lemma reachable_sup_edge_iff {V : Type*} {H : SimpleGraph V} {a b u v : V} :
    (H ⊔ SimpleGraph.edge a b).Reachable u v ↔
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable b v) ∨
        (H.Reachable u b ∧ H.Reachable a v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl .rfl
    | @cons u z v hadj p ih =>
      rcases hadj with hadjH | hadjE
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hadjH.reachable.trans h)
        · exact Or.inr (Or.inl ⟨hadjH.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hadjH.reachable.trans h1, h2⟩)
      · rw [SimpleGraph.edge_adj] at hadjE
        rcases hadjE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨.rfl, h⟩)
          · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
          · exact Or.inl h2
        · rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨.rfl, h⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨.rfl, h2⟩)
  · have hab : (H ⊔ SimpleGraph.edge a b).Reachable a b := by
      rcases eq_or_ne a b with rfl | hne
      · exact .rfl
      · exact SimpleGraph.Adj.reachable (Or.inr (by simp [SimpleGraph.edge_adj, hne]))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono le_sup_left
    · exact (h1.mono le_sup_left).trans (hab.trans (h2.mono le_sup_left))
    · exact (h1.mono le_sup_left).trans (hab.symm.trans (h2.mono le_sup_left))

private lemma not_reachable_deleteEdges_of_mem_path {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} {p : G.Walk u v} (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) :
    ¬ (G.deleteEdges {e}).Reachable u v := by
  intro hreach
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  let qG : G.Walk u v := q.mapLe (G.deleteEdges_le {e})
  have hpq : (⟨p, hp⟩ : G.Path u v) = ⟨qG, hq.mapLe (G.deleteEdges_le {e})⟩ :=
    (hG.subsingleton_path u v).elim _ _
  have he_qG : e ∈ qG.edges := by
    have hp_eq : p = qG := congrArg Subtype.val hpq
    rwa [← hp_eq]
  have he_q : e ∈ q.edges := by simpa [qG, SimpleGraph.Walk.edges_map] using he_qG
  have he_del : e ∈ (G.deleteEdges {e}).edgeSet := q.edges_subset_edgeSet he_q
  rw [SimpleGraph.edgeSet_deleteEdges] at he_del
  exact he_del.2 rfl

private lemma dist_le_length_mul_of_walk {M : Type*} [PseudoMetricSpace M] {G : SimpleGraph M}
    {B : ℝ} {u v : M} (p : G.Walk u v)
    (hB : ∀ e ∈ p.edges, Sym2.lift ⟨dist, dist_comm⟩ e ≤ B) :
    dist u v ≤ (p.length : ℝ) * B := by
  induction p with
  | nil => simp
  | @cons u w v hadj q ih =>
    have hw : dist u w ≤ B := hB s(u, w) (by simp)
    have hq : dist w v ≤ (q.length : ℝ) * B := ih fun e he ↦ hB e (by simp [he])
    calc
      dist u v ≤ dist u w + dist w v := dist_triangle u w v
      _ ≤ B + (q.length : ℝ) * B := add_le_add hw hq
      _ = ((q.length + 1 : ℕ) : ℝ) * B := by push_cast; ring

/-- Existence and edge-exchange optimality of a minimum-weight maximum-size `S`-separated forest. -/
private theorem exists_opt_sForest {M : Type*} [PseudoMetricSpace M] [Finite M] {S : Set M}
    (hS : S.Nonempty) :
    ∃ (G : SimpleGraph M) (r : M → M),
      G.IsAcyclic ∧ (∀ ⦃u v : M⦄, u ∈ S → v ∈ S → G.Reachable u v → u = v) ∧
      IsSetRetraction S r ∧ (∀ x, G.Reachable (r x) x) ∧
      ∀ ⦃x y : M⦄, r x ≠ r y → ∀ {p : G.Walk (r x) x}, p.IsPath →
        ∀ {e : Sym2 M}, e ∈ p.edges → Sym2.lift ⟨dist, dist_comm⟩ e ≤ dist x y := by
  let _ : Fintype M := Fintype.ofFinite M
  classical
  let isSForest : SimpleGraph M → Prop := fun H ↦
    H.IsAcyclic ∧ ∀ ⦃u v : M⦄, u ∈ S → v ∈ S → H.Reachable u v → u = v
  let edgesOf : SimpleGraph M → Finset (Sym2 M) := fun H ↦ Finset.univ.filter (· ∈ H.edgeSet)
  let edgeLen : Sym2 M → ℝ := Sym2.lift ⟨dist, dist_comm⟩
  let weight : SimpleGraph M → ℝ := fun H ↦ ∑ e ∈ edgesOf H, edgeLen e
  let ℱ : Finset (SimpleGraph M) := Finset.univ.filter isSForest
  have hbot_mem : (⊥ : SimpleGraph M) ∈ ℱ := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.isAcyclic_bot, fun u v _ _ hr ↦ ?_⟩
    obtain ⟨w⟩ := hr
    cases w with
    | nil => rfl
    | cons hadj _ => exact False.elim hadj
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ :=
    ℱ.exists_max_image (fun H : SimpleGraph M ↦ (edgesOf H).card) ⟨⊥, hbot_mem⟩
  let ℱmax : Finset (SimpleGraph M) := ℱ.filter fun H ↦ (edgesOf H).card = (edgesOf G₀).card
  obtain ⟨G, hG_mem_max, hG_min⟩ := ℱmax.exists_min_image weight ⟨G₀, by simp [ℱmax, hG₀_mem]⟩
  have hG_mem : G ∈ ℱ := (Finset.mem_filter.1 hG_mem_max).1
  have hG_card_eq : (edgesOf G).card = (edgesOf G₀).card := (Finset.mem_filter.1 hG_mem_max).2
  obtain ⟨hG_acyc, hG_uniq⟩ := (Finset.mem_filter.1 hG_mem).2
  have hG_max : ∀ H : SimpleGraph M, isSForest H → (edgesOf H).card ≤ (edgesOf G).card :=
    fun H hH ↦ hG_card_eq.symm ▸ hG₀_max H (Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩)
  have hG_opt : ∀ H : SimpleGraph M, isSForest H → (edgesOf H).card = (edgesOf G).card →
      weight G ≤ weight H := fun H hH hcard ↦
    hG_min H (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩,
      hcard.trans hG_card_eq⟩)
  have hex_root : ∀ x : M, ∃ s ∈ S, G.Reachable s x := by
    intro x
    by_contra! hno
    obtain ⟨s₀, hs₀⟩ := hS
    have hnot_reach : ¬ G.Reachable x s₀ := fun h ↦ hno s₀ hs₀ h.symm
    have hxs₀ : x ≠ s₀ := fun h ↦ hnot_reach (h ▸ .rfl)
    let G' : SimpleGraph M := G ⊔ SimpleGraph.edge x s₀
    have hG'_forest : isSForest G' := by
      refine ⟨hG_acyc.sup_edge_of_not_reachable hnot_reach, fun u v hu hv hreach ↦ ?_⟩
      rcases reachable_sup_edge_iff.1 hreach with huv | ⟨hux, _⟩ | ⟨_, hxv⟩
      · exact hG_uniq hu hv huv
      · exact False.elim (hno u hu hux)
      · exact False.elim (hno v hv hxv.symm)
    have hsub' : edgesOf G ⊆ edgesOf G' := fun f hf ↦ by
      simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact SimpleGraph.edgeSet_mono le_sup_left hf
    have hnotMem : s(x, s₀) ∉ edgesOf G := by
      simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
      exact fun hadj ↦ hnot_reach hadj.reachable
    have hmem' : s(x, s₀) ∈ edgesOf G' := by simp [edgesOf, G', hxs₀]
    have hlt : (edgesOf G).card < (edgesOf G').card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub').2 ⟨s(x, s₀), hmem', hnotMem⟩)
    exact (hG_max G' hG'_forest).not_gt hlt
  let r : M → M := fun x ↦ (hex_root x).choose
  have hr_mem : ∀ x, r x ∈ S := fun x ↦ (hex_root x).choose_spec.1
  have hr_reach : ∀ x, G.Reachable (r x) x := fun x ↦ (hex_root x).choose_spec.2
  have hr_eq_of_reach : ∀ {x s : M}, s ∈ S → G.Reachable s x → r x = s := fun {x s} hs hreach ↦
    hG_uniq (hr_mem x) hs ((hr_reach x).trans hreach.symm)
  refine ⟨G, r, hG_acyc, hG_uniq, ⟨hr_mem, fun x hx ↦ hr_eq_of_reach hx .rfl⟩, hr_reach, ?_⟩
  intro x y hxy_root p hp e he
  have hnot_reach_xy : ¬ G.Reachable x y := fun hreach ↦
    hxy_root (hr_eq_of_reach (hr_mem y) ((hr_reach y).trans hreach.symm))
  have hxy_ne : x ≠ y := fun h ↦ hnot_reach_xy (h ▸ .rfl)
  let H : SimpleGraph M := G.deleteEdges {e}
  let G'' : SimpleGraph M := H ⊔ SimpleGraph.edge x y
  have hnot_reach_H_xy : ¬ H.Reachable x y := fun h ↦ hnot_reach_xy (h.mono (G.deleteEdges_le {e}))
  have hnot_reach_H_rx : ¬ H.Reachable (r x) x :=
    not_reachable_deleteEdges_of_mem_path hG_acyc hp he
  have hG''_forest : isSForest G'' := by
    refine ⟨(hG_acyc.anti (G.deleteEdges_le {e})).sup_edge_of_not_reachable hnot_reach_H_xy,
      fun u v hu hv hreach ↦ ?_⟩
    rcases reachable_sup_edge_iff.1 hreach with huv | ⟨hux, _⟩ | ⟨_, hxv⟩
    · exact hG_uniq hu hv (huv.mono (G.deleteEdges_le {e}))
    · exact False.elim (hnot_reach_H_rx (hr_eq_of_reach hu (hux.mono (G.deleteEdges_le {e})) ▸ hux))
    · exact False.elim
        (hnot_reach_H_rx (hr_eq_of_reach hv (hxv.symm.mono (G.deleteEdges_le {e})) ▸ hxv.symm))
  have he_mem : e ∈ edgesOf G := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact p.edges_subset_edgeSet he
  have hH_edges : edgesOf H = (edgesOf G).erase e := by
    ext f; simp [edgesOf, H, SimpleGraph.edgeSet_deleteEdges, and_comm]
  have hxy_notMem_H : s(x, y) ∉ edgesOf H := by
    simp only [edgesOf, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
    exact fun hadj ↦ hnot_reach_H_xy hadj.reachable
  have hG''_edges : edgesOf G'' = insert s(x, y) (edgesOf H) := by
    ext f; simp [edgesOf, G'', SimpleGraph.edgeSet_edge_of_ne hxy_ne]
  have hcard_eq : (edgesOf G'').card = (edgesOf G).card := by
    rw [hG''_edges, Finset.card_insert_of_notMem hxy_notMem_H, hH_edges,
      Finset.card_erase_add_one he_mem]
  have hw_le : weight G ≤ weight G'' := hG_opt G'' hG''_forest hcard_eq
  have hwG : weight G = edgeLen e + weight H := by
    dsimp only [weight]
    rw [← Finset.insert_erase he_mem, Finset.sum_insert (Finset.notMem_erase e _), ← hH_edges]
  have hwG'' : weight G'' = dist x y + weight H := by
    dsimp only [weight]; rw [hG''_edges, Finset.sum_insert hxy_notMem_H]; rfl
  linarith

/-- Core deduction of the `(Nat.card ↥Sᶜ + 1)`-Lipschitz bound from `exists_opt_sForest`. -/
private theorem exists_basso_retraction_aux {M : Type*} [PseudoMetricSpace M] [Finite M]
    {S : Set M} (hS : S.Nonempty) :
    ∃ r : M → M, IsSetRetraction S r ∧
      ∀ x y : M, dist (r x) (r y) ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) * dist x y := by
  let _ : Fintype M := Fintype.ofFinite M
  classical
  obtain ⟨G, r, _, hG_uniq, hr, hr_reach, hedge_le⟩ := exists_opt_sForest hS
  have hwalk_cons : ∀ {u v : M} (q : G.Walk u v), q.support = u :: q.support.tail := by
    intro u v q; cases q <;> rfl
  have htail_compl : ∀ {x : M} {p : G.Walk (r x) x} (hp : p.IsPath) {z : M},
      z ∈ p.support.tail → z ∉ S ∧ G.Reachable (r x) z := by
    intro x p hp z hz
    have hnodup : (r x :: p.support.tail).Nodup := hwalk_cons p ▸ hp.support_nodup
    have hz_ne : z ≠ r x := fun h ↦ (List.nodup_cons.1 hnodup).1 (h ▸ hz)
    have hz_reach : G.Reachable (r x) z := (p.takeUntil z (List.mem_of_mem_tail hz)).reachable
    exact ⟨fun hzS ↦ hz_ne (hG_uniq hzS (hr.1 x) hz_reach.symm), hz_reach⟩
  refine ⟨r, hr, fun x y ↦ ?_⟩
  by_cases hxy_root : r x = r y
  · rw [hxy_root, dist_self]; positivity
  · obtain ⟨px, hpx⟩ := (hr_reach x).exists_isPath
    obtain ⟨py, hpy⟩ := (hr_reach y).exists_isPath
    have hdx : dist (r x) x ≤ (px.length : ℝ) * dist x y :=
      dist_le_length_mul_of_walk px fun e he ↦ hedge_le hxy_root hpx he
    have hdy : dist y (r y) ≤ (py.length : ℝ) * dist x y := by
      rw [dist_comm y (r y)]
      refine dist_le_length_mul_of_walk py fun e he ↦ ?_
      rw [dist_comm x y]
      exact hedge_le (Ne.symm hxy_root) hpy he
    have hnodup_app : (px.support.tail ++ py.support.tail).Nodup := by
      refine List.nodup_append.2 ⟨hpx.support_nodup.tail, hpy.support_nodup.tail, ?_⟩
      intro a ha b hb hab
      subst hab
      exact hxy_root (hG_uniq (hr.1 x) (hr.1 y)
        ((htail_compl hpx ha).2.trans (htail_compl hpy hb).2.symm))
    let ScFin : Finset M := Finset.univ.filter (· ∉ S)
    have hsub : (px.support.tail ++ py.support.tail).toFinset ⊆ ScFin := by
      intro z hz
      rw [List.mem_toFinset, List.mem_append] at hz
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact hz.elim (fun hzx ↦ (htail_compl hpx hzx).1) (fun hzy ↦ (htail_compl hpy hzy).1)
    have hlen_tail : ∀ {u v : M} (q : G.Walk u v), q.support.tail.length = q.length := fun q ↦ by
      rw [List.length_tail, q.length_support, Nat.add_sub_cancel]
    have hsum_le : px.length + py.length ≤ Nat.card ↥Sᶜ := by
      have hSc_coe : (ScFin : Set M) = Sᶜ := by ext z; simp [ScFin]
      have hcard_fin : ScFin.card = Nat.card ↥Sᶜ := by
        rw [Nat.card_coe_set_eq, ← hSc_coe, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard,
          ENat.toNat_natCast]
      rw [← hcard_fin, ← hlen_tail px, ← hlen_tail py, ← List.length_append,
        ← List.toFinset_card_of_nodup hnodup_app]
      exact Finset.card_le_card hsub
    have hsum_real : (px.length : ℝ) + (py.length : ℝ) ≤ (Nat.card ↥Sᶜ : ℝ) := by
      exact_mod_cast hsum_le
    calc
      dist (r x) (r y) ≤ dist (r x) x + dist x y + dist y (r y) := dist_triangle4 (r x) x y (r y)
      _ ≤ (px.length : ℝ) * dist x y + dist x y + (py.length : ℝ) * dist x y := by linarith
      _ = ((px.length : ℝ) + (py.length : ℝ) + 1) * dist x y := by ring
      _ ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

private lemma filter_notMem_card_eq_natCard_compl {M : Type*} [Fintype M] (S : Set M)
    [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∉ S)).card = Nat.card ↥Sᶜ := by
  let F : Finset M := Finset.univ.filter (· ∉ S)
  have hF : (F : Set M) = Sᶜ := by ext x; simp [F]
  rw [Nat.card_coe_set_eq, ← hF, Set.ncard_def, Set.encard_coe_eq_coe_finsetCard,
    ENat.toNat_natCast]

end ForestHelpers

section FiniteMetricRetraction

variable {M : Type*} [PseudoMetricSpace M] [Finite M] {S : Set M}

/-- **Basso's Finite Metric Retraction Theorem** (distance-inequality form on `[Finite M]`): every
nonempty subset `S` of a finite pseudometric space `M` admits a retraction `r : M → M` onto `S`
satisfying `dist (r x) (r y) ≤ (Nat.card ↥Sᶜ + 1) * dist x y`. -/
theorem exists_lipschitz_retraction (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, dist (r x) (r y) ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) * dist x y := by
  obtain ⟨r, hr, hdist⟩ := exists_basso_retraction_aux hS
  exact ⟨r, hr.1, hr.2, hdist⟩

/-- Canonical Basso retraction of a finite pseudometric space `M` onto a nonempty subset `S`,
mapping `M` into `S`, fixing `S` pointwise, and satisfying the `(|Sᶜ| + 1)`-Lipschitz bound. -/
noncomputable def bassoRetraction (hS : S.Nonempty) : M → M :=
  (exists_lipschitz_retraction hS).choose

/-- `Metric.bassoRetraction` is a set retraction onto `S`. -/
theorem isSetRetraction_bassoRetraction (hS : S.Nonempty) :
    IsSetRetraction S (bassoRetraction hS) :=
  ⟨(exists_lipschitz_retraction hS).choose_spec.1,
    (exists_lipschitz_retraction hS).choose_spec.2.1⟩

@[simp] theorem bassoRetraction_mem (hS : S.Nonempty) (x : M) : bassoRetraction hS x ∈ S :=
  (isSetRetraction_bassoRetraction hS).apply_mem x

@[simp] theorem bassoRetraction_of_mem (hS : S.Nonempty) {x : M} (hx : x ∈ S) :
    bassoRetraction hS x = x := (isSetRetraction_bassoRetraction hS).eq_of_mem hx

theorem bassoRetraction_idem (hS : S.Nonempty) (x : M) :
    bassoRetraction hS (bassoRetraction hS x) = bassoRetraction hS x :=
  (isSetRetraction_bassoRetraction hS).idem x

/-- Distance bound for `Metric.bassoRetraction` in terms of `Nat.card ↥Sᶜ`. -/
theorem dist_bassoRetraction_le (hS : S.Nonempty) (x y : M) :
    dist (bassoRetraction hS x) (bassoRetraction hS y) ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) * dist x y :=
  (exists_lipschitz_retraction hS).choose_spec.2.2 x y

/-- `Metric.bassoRetraction` is `(Nat.card ↥Sᶜ + 1)`-Lipschitz. -/
theorem lipschitzWith_bassoRetraction (hS : S.Nonempty) :
    LipschitzWith ((Nat.card ↥Sᶜ : ℝ≥0) + 1) (bassoRetraction hS) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      dist_bassoRetraction_le hS x y

/-- `Metric.bassoRetraction` is `(Sᶜ.ncard + 1)`-Lipschitz. -/
theorem lipschitzWith_bassoRetraction_ncard (hS : S.Nonempty) :
    LipschitzWith ((Sᶜ.ncard : ℝ≥0) + 1) (bassoRetraction hS) := lipschitzWith_bassoRetraction hS

/-- **Basso's Finite Metric Retraction Theorem** (`LipschitzWith` form on `[Finite M]`): every
nonempty subset `S` of a finite pseudometric space `M` is a `(Nat.card ↥Sᶜ + 1)`-Lipschitz retract
of `M`. -/
theorem exists_lipschitzWith_retraction (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      LipschitzWith ((Nat.card ↥Sᶜ : ℝ≥0) + 1) r :=
  ⟨bassoRetraction hS, bassoRetraction_mem hS, fun _ hx ↦ bassoRetraction_of_mem hS hx,
    lipschitzWith_bassoRetraction hS⟩

/-- **Basso's Finite Metric Retraction Theorem** (`Sᶜ.ncard` form on `[Finite M]`). -/
theorem exists_lipschitzWith_retraction_ncard (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧ LipschitzWith ((Sᶜ.ncard : ℝ≥0) + 1) r :=
  exists_lipschitzWith_retraction hS

/-- Single-point complement specialization (`Sᶜ.ncard ≤ 1`): every nonempty subset `S` of a finite
pseudometric space `M` with `Sᶜ.ncard ≤ 1` admits a `2`-Lipschitz retraction. -/
theorem exists_lipschitzWith_two_retraction_of_ncard_compl_le_one (hS : S.Nonempty)
    (hSc : Sᶜ.ncard ≤ 1) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧ LipschitzWith 2 r := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := exists_lipschitzWith_retraction_ncard hS
  refine ⟨r, hr_mem, hr_id, hr_lip.weaken ?_⟩
  have hle : (Sᶜ.ncard : ℝ≥0) ≤ 1 := by exact_mod_cast hSc
  exact (add_le_add_left hle 1).trans_eq one_add_one_eq_two

/-- Single-point complement specialization (`Sᶜ.ncard = 1`): adjoining a single point to a nonempty
finite pseudometric space admits a `2`-Lipschitz retraction. -/
theorem exists_lipschitzWith_two_retraction_of_ncard_compl_eq_one (hS : S.Nonempty)
    (hSc : Sᶜ.ncard = 1) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧ LipschitzWith 2 r :=
  exists_lipschitzWith_two_retraction_of_ncard_compl_le_one hS hSc.le

/-- Single-point complement specialization (`Nat.card ↥Sᶜ = 1`): adjoining a single point to a
nonempty finite pseudometric space admits a `2`-Lipschitz retraction. -/
theorem exists_lipschitzWith_two_retraction_of_natCard_compl_eq_one (hS : S.Nonempty)
    (hSc : Nat.card ↥Sᶜ = 1) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧ LipschitzWith 2 r :=
  exists_lipschitzWith_two_retraction_of_ncard_compl_eq_one hS hSc

end FiniteMetricRetraction

section FintypeAndFinsetMetricRetraction

variable {M : Type*} [PseudoMetricSpace M] [Fintype M]

/-- On a `Fintype` pseudometric space `M`, `Metric.bassoRetraction` is `(k + 1)`-Lipschitz with
`k = (Finset.univ.filter (· ∉ S)).card`. -/
theorem lipschitzWith_bassoRetraction_filter {S : Set M} [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    LipschitzWith (((Finset.univ.filter (· ∉ S)).card : ℝ≥0) + 1) (bassoRetraction hS) := by
  rw [filter_notMem_card_eq_natCard_compl S]
  exact lipschitzWith_bassoRetraction hS

/-- Distance bound for `Metric.bassoRetraction` on a `Fintype` pseudometric space in terms of
`(Finset.univ.filter (· ∉ S)).card`. -/
theorem dist_bassoRetraction_le_filter {S : Set M} [DecidablePred (· ∈ S)] (hS : S.Nonempty)
    (x y : M) :
    dist (bassoRetraction hS x) (bassoRetraction hS y) ≤
      (((Finset.univ.filter (· ∉ S)).card : ℝ) + 1) * dist x y := by
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    (lipschitzWith_bassoRetraction_filter hS).dist_le_mul x y

/-- **Basso's Finite Metric Retraction Theorem** (`Fintype` filter `LipschitzWith` form): for any
finite pseudometric space `M` and nonempty `S : Set M`, there exists a retraction `r : M → M` onto
`S` that is `((Finset.univ.filter (· ∉ S)).card + 1)`-Lipschitz. -/
theorem exists_lipschitzWith_retraction_filter {S : Set M} [DecidablePred (· ∈ S)]
    (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      LipschitzWith (((Finset.univ.filter (· ∉ S)).card : ℝ≥0) + 1) r :=
  ⟨bassoRetraction hS, bassoRetraction_mem hS, fun _ hx ↦ bassoRetraction_of_mem hS hx,
    lipschitzWith_bassoRetraction_filter hS⟩

/-- **Basso's Finite Metric Retraction Theorem** (`Fintype` filter distance-inequality form). -/
theorem exists_lipschitz_retraction_filter {S : Set M} [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, dist (r x) (r y) ≤ (((Finset.univ.filter (· ∉ S)).card : ℝ) + 1) * dist x y :=
  ⟨bassoRetraction hS, bassoRetraction_mem hS, fun _ hx ↦ bassoRetraction_of_mem hS hx,
    dist_bassoRetraction_le_filter hS⟩

/-- `Finset` form of Basso's finite metric retraction theorem (`LipschitzWith` version): for any
nonempty `S : Finset M` in a finite pseudometric space `M`, there exists a retraction `r : M → M`
onto `S` that is `(Fintype.card M - S.card + 1)`-Lipschitz. -/
theorem exists_lipschitzWith_retraction_finset {S : Finset M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      LipschitzWith (((Fintype.card M - S.card : ℕ) : ℝ≥0) + 1) r := by
  classical
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := exists_lipschitzWith_retraction_filter (S := (S : Set M)) hS
  have hcard : (Finset.univ.filter (· ∉ (S : Set M))).card = Fintype.card M - S.card := by
    have heq : Finset.univ.filter (· ∉ (S : Set M)) = Sᶜ := by ext x; simp
    rw [heq, Finset.card_compl]
  rw [hcard] at hr_lip
  exact ⟨r, hr_mem, hr_id, hr_lip⟩

/-- `Finset` form of Basso's finite metric retraction theorem (distance-inequality version). -/
theorem exists_lipschitz_retraction_finset {S : Finset M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, dist (r x) (r y) ≤ (((Fintype.card M - S.card : ℕ) : ℝ) + 1) * dist x y := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := exists_lipschitzWith_retraction_finset hS
  refine ⟨r, hr_mem, hr_id, fun x y ↦ ?_⟩
  simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hr_lip.dist_le_mul x y

end FintypeAndFinsetMetricRetraction

private lemma extend_retraction_of_finset {X : Type*} [DecidableEq X] {S T : Finset X}
    (hS : S.Nonempty) (hST : S ⊆ T) {r₀ : ↥T → ↥T}
    (hr₀_mem : ∀ u, r₀ u ∈ S.subtype (· ∈ T)) (hr₀_id : ∀ u ∈ S.subtype (· ∈ T), r₀ u = u) :
    ∃ r : X → X, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x (hx : x ∈ T), r x = (r₀ ⟨x, hx⟩ : X) := by
  let r : X → X := fun x ↦ if hx : x ∈ T then (r₀ ⟨x, hx⟩ : X) else hS.choose
  refine ⟨r, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ by simp only [r, hx, ↓reduceDIte]⟩
  · by_cases hx : x ∈ T
    · simp only [r, hx, ↓reduceDIte]; exact Finset.mem_subtype.1 (hr₀_mem ⟨x, hx⟩)
    · simp only [r, hx, ↓reduceDIte]; exact hS.choose_spec
  · have hxT : x ∈ T := hST hx
    simp only [r, hxT, ↓reduceDIte]
    exact congrArg Subtype.val (hr₀_id ⟨x, hxT⟩ (Finset.mem_subtype.2 hx))

/-- Finite-subset form in an arbitrary (possibly infinite) pseudometric space `X`: for finite
subsets `∅ ≠ S ⊆ T` of `X`, there exists a retraction `r : X → X` onto `S` that is
`(T.card - S.card + 1)`-Lipschitz on `T`. -/
theorem exists_lipschitzOnWith_retraction_subset_finset {X : Type*} [PseudoMetricSpace X]
    {S T : Finset X} (hS : S.Nonempty) (hST : S ⊆ T) :
    ∃ r : X → X, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      LipschitzOnWith (((T.card - S.card : ℕ) : ℝ≥0) + 1) r (T : Set X) := by
  classical
  let ST : Finset ↥T := S.subtype (· ∈ T)
  have hST_ne : ST.Nonempty :=
    ⟨⟨hS.choose, hST hS.choose_spec⟩, Finset.mem_subtype.2 hS.choose_spec⟩
  have hST_card : ST.card = S.card := (Finset.card_subtype _ _).trans
    (congrArg Finset.card (Finset.filter_true_of_mem fun _ h ↦ hST h))
  obtain ⟨r₀, hr₀_mem, hr₀_id, hr₀_lip⟩ := exists_lipschitzWith_retraction_finset (M := ↥T) hST_ne
  obtain ⟨r, hr_mem, hr_id, hr_eq⟩ := extend_retraction_of_finset hS hST hr₀_mem hr₀_id
  refine ⟨r, hr_mem, hr_id, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [hr_eq x (Finset.mem_coe.1 hx), hr_eq y (Finset.mem_coe.1 hy)]
  have hle := hr₀_lip.dist_le_mul ⟨x, Finset.mem_coe.1 hx⟩ ⟨y, Finset.mem_coe.1 hy⟩
  rwa [Fintype.card_coe T, hST_card] at hle

/-! ### Snowflaking and Basso's Finite `q`-Metric Retraction Theorem -/

section PMetricRetraction

/-- Private 1-field wrapper avoiding typeclass diamonds when equipping an arbitrary type `M` with
the snowflaked metric `d x y ^ q` induced by `IsPMetric q d`. -/
private structure QSnowflake (M : Type*) where
  val : M

/-- **Basso's Finite `q`-Metric Retraction Theorem** (`Nat.card ↥Sᶜ` form on `[Finite M]`): if
`d : M → M → ℝ` is a `q`-metric (`Metric.IsPMetric q d`, `0 < q ≤ 1`) on a finite type `M` and
`S ⊆ M` is nonempty, there exists a retraction `r : M → M` onto `S` satisfying
`d (r x) (r y) ≤ (Nat.card ↥Sᶜ + 1) ^ (1 / q) * d x y` for all `x, y : M`. -/
theorem IsPMetric.exists_retraction {M : Type*} [Finite M] {q : ℝ} {d : M → M → ℝ}
    (hd : IsPMetric q d) {S : Set M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, d (r x) (r y) ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) ^ (1 / q) * d x y := by
  let ev : QSnowflake M ≃ M := ⟨QSnowflake.val, QSnowflake.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Finite (QSnowflake M) := Finite.of_equiv M ev.symm
  let hd' : IsPMetric q (fun a b : QSnowflake M ↦ d a.val b.val) :=
    hd.comp_injective fun a b h ↦ by cases a; cases b; cases h; rfl
  let _ : MetricSpace (QSnowflake M) := hd'.toMetricSpace
  let S' : Set (QSnowflake M) := QSnowflake.val ⁻¹' S
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨r', hr'_mem, hr'_id, hr'_dist⟩ :=
    exists_lipschitz_retraction (M := QSnowflake M) (S := S') ⟨⟨s₀⟩, hs₀⟩
  have hcard : Nat.card ↥S'ᶜ = Nat.card ↥Sᶜ :=
    Nat.card_congr ⟨fun z ↦ ⟨z.val.val, z.property⟩, fun z ↦ ⟨⟨z.val⟩, z.property⟩,
      fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let r : M → M := fun x ↦ (r' ⟨x⟩).val
  refine ⟨r, fun x ↦ hr'_mem ⟨x⟩, fun x hx ↦ congrArg QSnowflake.val (hr'_id ⟨x⟩ hx), fun x y ↦ ?_⟩
  have hq_dist : d (r x) (r y) ^ q ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) * d x y ^ q :=
    hcard ▸ hr'_dist ⟨x⟩ ⟨y⟩
  have hpow_cancel : ∀ a : ℝ, 0 ≤ a → (a ^ q) ^ (1 / q) = a := fun a ha ↦ by
    rw [← Real.rpow_mul ha, mul_one_div_cancel hd.pos.ne', Real.rpow_one]
  calc
    d (r x) (r y) = (d (r x) (r y) ^ q) ^ (1 / q) := (hpow_cancel _ (hd.nonneg (r x) (r y))).symm
    _ ≤ (((Nat.card ↥Sᶜ : ℝ) + 1) * d x y ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (hd.nonneg (r x) (r y)) q) hq_dist
        (one_div_pos.2 hd.pos).le
    _ = ((Nat.card ↥Sᶜ : ℝ) + 1) ^ (1 / q) * (d x y ^ q) ^ (1 / q) :=
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (hd.nonneg x y) q)
    _ = ((Nat.card ↥Sᶜ : ℝ) + 1) ^ (1 / q) * d x y := by rw [hpow_cancel _ (hd.nonneg x y)]

/-- `Sᶜ.ncard` form of Basso's finite `q`-metric retraction theorem. -/
theorem IsPMetric.exists_retraction_ncard {M : Type*} [Finite M] {q : ℝ} {d : M → M → ℝ}
    (hd : IsPMetric q d) {S : Set M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, d (r x) (r y) ≤ ((Sᶜ.ncard : ℝ) + 1) ^ (1 / q) * d x y :=
  IsPMetric.exists_retraction hd hS

/-- `Fintype` filter form of Basso's finite `q`-metric retraction theorem. -/
theorem IsPMetric.exists_retraction_filter {M : Type*} [Fintype M] {q : ℝ} {d : M → M → ℝ}
    (hd : IsPMetric q d) {S : Set M} [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M,
        d (r x) (r y) ≤ (((Finset.univ.filter (· ∉ S)).card : ℝ) + 1) ^ (1 / q) * d x y := by
  rw [filter_notMem_card_eq_natCard_compl S]; exact IsPMetric.exists_retraction hd hS

/-- `Finset` form of Basso's finite `q`-metric retraction theorem. -/
theorem IsPMetric.exists_retraction_finset {M : Type*} [Fintype M] {q : ℝ} {d : M → M → ℝ}
    (hd : IsPMetric q d) {S : Finset M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M,
        d (r x) (r y) ≤ (((Fintype.card M - S.card : ℕ) : ℝ) + 1) ^ (1 / q) * d x y := by
  classical
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ :=
    IsPMetric.exists_retraction_filter hd (S := (S : Set M)) hS
  have hcard : (Finset.univ.filter (· ∉ (S : Set M))).card = Fintype.card M - S.card := by
    have heq : Finset.univ.filter (· ∉ (S : Set M)) = Sᶜ := by ext x; simp
    rw [heq, Finset.card_compl]
  rw [hcard] at hr_lip
  exact ⟨r, hr_mem, hr_id, hr_lip⟩

/-- Finite-subset form of Basso's `q`-metric retraction theorem on an arbitrary ambient type `X`. -/
theorem IsPMetric.exists_retraction_subset_finset {X : Type*} {q : ℝ} {d : X → X → ℝ}
    (hd : IsPMetric q d) {S T : Finset X} (hS : S.Nonempty) (hST : S ⊆ T) :
    ∃ r : X → X, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x ∈ T, ∀ y ∈ T,
        d (r x) (r y) ≤ (((T.card - S.card : ℕ) : ℝ) + 1) ^ (1 / q) * d x y := by
  classical
  have hdT : IsPMetric q (fun a b : ↥T ↦ d a.val b.val) := hd.restrict (T : Set X)
  let ST : Finset ↥T := S.subtype (· ∈ T)
  have hST_ne : ST.Nonempty :=
    ⟨⟨hS.choose, hST hS.choose_spec⟩, Finset.mem_subtype.2 hS.choose_spec⟩
  have hST_card : ST.card = S.card := (Finset.card_subtype _ _).trans
    (congrArg Finset.card (Finset.filter_true_of_mem fun _ h ↦ hST h))
  obtain ⟨r₀, hr₀_mem, hr₀_id, hr₀_lip⟩ := IsPMetric.exists_retraction_finset hdT hST_ne
  obtain ⟨r, hr_mem, hr_id, hr_eq⟩ := extend_retraction_of_finset hS hST hr₀_mem hr₀_id
  refine ⟨r, hr_mem, hr_id, fun x hx y hy ↦ ?_⟩
  rw [hr_eq x hx, hr_eq y hy]
  have hle := hr₀_lip ⟨x, hx⟩ ⟨y, hy⟩
  rwa [Fintype.card_coe T, hST_card] at hle

/-- Single-point complement specialization (`Sᶜ.ncard ≤ 1`) for finite `q`-metric spaces: `S`
admits a `2 ^ (1 / q)`-Lipschitz retraction. -/
theorem IsPMetric.exists_retraction_of_ncard_compl_le_one {M : Type*} [Finite M] {q : ℝ}
    {d : M → M → ℝ} (hd : IsPMetric q d) {S : Set M} (hS : S.Nonempty) (hSc : Sᶜ.ncard ≤ 1) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, d (r x) (r y) ≤ (2 : ℝ) ^ (1 / q) * d x y := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := IsPMetric.exists_retraction_ncard hd hS
  refine ⟨r, hr_mem, hr_id, fun x y ↦ (hr_lip x y).trans (mul_le_mul_of_nonneg_right ?_
    (hd.nonneg x y))⟩
  have h1 : (Sᶜ.ncard : ℝ) ≤ 1 := by exact_mod_cast hSc
  exact Real.rpow_le_rpow (by positivity) (by linarith) (one_div_pos.2 hd.pos).le

/-- Single-point complement specialization (`Sᶜ.ncard = 1`) for finite `q`-metric spaces. -/
theorem IsPMetric.exists_retraction_of_ncard_compl_eq_one {M : Type*} [Finite M] {q : ℝ}
    {d : M → M → ℝ} (hd : IsPMetric q d) {S : Set M} (hS : S.Nonempty) (hSc : Sᶜ.ncard = 1) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, d (r x) (r y) ≤ (2 : ℝ) ^ (1 / q) * d x y :=
  IsPMetric.exists_retraction_of_ncard_compl_le_one hd hS hSc.le

/-- Unbundled `q`-metric form of Basso's finite retraction theorem (`[Finite M]`, `Nat.card ↥Sᶜ`).
-/
theorem exists_retraction_of_isPMetric {M : Type*} [Finite M] {q : ℝ} {d : M → M → ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hnonneg : ∀ x y, 0 ≤ d x y)
    (heq_zero : ∀ x y, d x y = 0 ↔ x = y) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ^ q ≤ d x y ^ q + d y z ^ q) {S : Set M} (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M, d (r x) (r y) ≤ ((Nat.card ↥Sᶜ : ℝ) + 1) ^ (1 / q) * d x y :=
  IsPMetric.exists_retraction (isPMetric_iff.mpr ⟨hq₀, hq₁, hnonneg, heq_zero, hsymm, htri⟩) hS

/-- Unbundled `q`-metric form of Basso's finite retraction theorem (`[Fintype M]`, filter
cardinality). -/
theorem exists_retraction_of_isPMetric_filter {M : Type*} [Fintype M] {q : ℝ} {d : M → M → ℝ}
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hnonneg : ∀ x y, 0 ≤ d x y)
    (heq_zero : ∀ x y, d x y = 0 ↔ x = y) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ^ q ≤ d x y ^ q + d y z ^ q)
    {S : Set M} [DecidablePred (· ∈ S)] (hS : S.Nonempty) :
    ∃ r : M → M, (∀ x, r x ∈ S) ∧ (∀ x ∈ S, r x = x) ∧
      ∀ x y : M,
        d (r x) (r y) ≤ (((Finset.univ.filter (· ∉ S)).card : ℝ) + 1) ^ (1 / q) * d x y :=
  IsPMetric.exists_retraction_filter
    (isPMetric_iff.mpr ⟨hq₀, hq₁, hnonneg, heq_zero, hsymm, htri⟩) hS

end PMetricRetraction

end Metric

/-! ### Target-Universal Lipschitz Extension Corollaries -/

/-- Target-universal Lipschitz extension on a finite pseudometric space `M`: any `L`-Lipschitz map
`f : M → Y` on a nonempty subset `S ⊆ M` into an arbitrary pseudometric space `Y` extends to a
`((Nat.card ↥Sᶜ + 1) * L)`-Lipschitz map `F : M → Y` agreeing with `f` on `S`. -/
theorem LipschitzOnWith.exists_extension_finite_basso {M Y : Type*} [PseudoMetricSpace M] [Finite M]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : M → Y} {S : Set M} (hS : S.Nonempty)
    (hf : LipschitzOnWith L f S) :
    ∃ F : M → Y, EqOn F f S ∧ LipschitzWith (((Nat.card ↥Sᶜ : ℝ≥0) + 1) * L) F := by
  have hcomp := (Metric.isSetRetraction_bassoRetraction hS).comp_lipschitz (f := f) (dX := dist)
    (dY := dist) L.coe_nonneg (Metric.dist_bassoRetraction_le hS)
    fun u hu v hv ↦ hf.dist_le_mul u hu v hv
  refine ⟨f ∘ Metric.bassoRetraction hS, hcomp.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hcomp.2 x y

/-- `Fintype` filter version of target-universal Lipschitz extension via Basso's retraction. -/
theorem LipschitzOnWith.exists_extension_fintype_basso {M Y : Type*} [PseudoMetricSpace M]
    [Fintype M] [PseudoMetricSpace Y] {L : ℝ≥0} {f : M → Y} {S : Set M} [DecidablePred (· ∈ S)]
    (hS : S.Nonempty) (hf : LipschitzOnWith L f S) :
    ∃ F : M → Y, EqOn F f S ∧
      LipschitzWith ((((Finset.univ.filter (· ∉ S)).card : ℝ≥0) + 1) * L) F := by
  have hcomp := (Metric.isSetRetraction_bassoRetraction hS).comp_lipschitz (f := f) (dX := dist)
    (dY := dist) L.coe_nonneg (Metric.dist_bassoRetraction_le_filter hS)
    fun u hu v hv ↦ hf.dist_le_mul u hu v hv
  refine ⟨f ∘ Metric.bassoRetraction hS, hcomp.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hcomp.2 x y

namespace Metric

/-- Target-universal Lipschitz extension from a nonempty subset `S` of a finite `q`-metric space
`(M, dM)` into any kernel `(Y, dY)`: an `L`-Lipschitz map on `S` (`0 ≤ L`) extends to a map on `M`
with constant `((Nat.card ↥Sᶜ + 1) ^ (1 / q) * L)`. -/
theorem IsPMetric.exists_lipschitz_extension {M Y : Type*} [Finite M] {q : ℝ} {dM : M → M → ℝ}
    (hdM : IsPMetric q dM) {dY : Y → Y → ℝ} {L : ℝ} (hL : 0 ≤ L) {S : Set M} (hS : S.Nonempty)
    {f : M → Y} (hf : ∀ u ∈ S, ∀ v ∈ S, dY (f u) (f v) ≤ L * dM u v) :
    ∃ F : M → Y, EqOn F f S ∧
      ∀ x y : M, dY (F x) (F y) ≤ (((Nat.card ↥Sᶜ : ℝ) + 1) ^ (1 / q) * L) * dM x y := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ := IsPMetric.exists_retraction hdM hS
  exact ⟨f ∘ r, IsSetRetraction.comp_lipschitz ⟨hr_mem, hr_id⟩ hL hr_lip hf⟩

/-! ### Explicit Positive and Sharpness Witnesses -/

section Witnesses

/-- The three-point Euclidean metric subspace `{0, 1, 2} ⊆ ℝ`. -/
abbrev ThreePointReal : Type := ↥({0, 1, 2} : Set ℝ)

/-- Nontriviality of the three-point Euclidean subspace `{0, 1, 2} ⊆ ℝ`. -/
theorem nontrivial_threePointReal : Nontrivial ThreePointReal :=
  ⟨⟨0, by simp⟩, ⟨2, by simp⟩, fun h ↦ by norm_num [Subtype.ext_iff] at h⟩

/-- Finiteness of the three-point Euclidean subspace `{0, 1, 2} ⊆ ℝ`. -/
theorem finite_threePointReal : Finite ThreePointReal :=
  (Set.Finite.insert 0 (Set.Finite.insert 1 (Set.finite_singleton 2))).to_subtype

/-- The two-endpoint subset `{(0 : ℝ), 2}` inside `ThreePointReal = {0, 1, 2}`. -/
def threePointEndpoints : Set ThreePointReal := {x | (x : ℝ) = 0 ∨ (x : ℝ) = 2}

/-- Definitional unfolding of `Metric.threePointEndpoints`. -/
theorem threePointEndpoints_def :
    threePointEndpoints = {x : ThreePointReal | (x : ℝ) = 0 ∨ (x : ℝ) = 2} := by rfl

@[simp, grind =] theorem mem_threePointEndpoints {x : ThreePointReal} :
    x ∈ threePointEndpoints ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 2 := by rfl

/-- `threePointEndpoints` is nonempty (it contains `0`). -/
theorem threePointEndpoints_nonempty : threePointEndpoints.Nonempty := ⟨⟨0, by simp⟩, Or.inl rfl⟩

/-- The complement of `{(0 : ℝ), 2}` in `{0, 1, 2}` has cardinality `1` (namely `{(1 : ℝ)}`). -/
theorem natCard_compl_threePointEndpoints : Nat.card ↥threePointEndpointsᶜ = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b ↦ ?_⟩, ⟨⟨⟨1, by simp⟩, by simp⟩⟩⟩
  have h1 : ∀ z : ↥threePointEndpointsᶜ, (z.val : ℝ) = 1 := by
    rintro ⟨⟨x, hx⟩, hxc⟩
    rcases hx with rfl | rfl | rfl
    · exact False.elim (hxc (Or.inl rfl))
    · rfl
    · exact False.elim (hxc (Or.inr rfl))
  exact Subtype.ext (Subtype.ext ((h1 a).trans (h1 b).symm))

/-- Positive witness (`k = 1`): `{(0 : ℝ), 2} ⊆ {0, 1, 2}` admits a `2`-Lipschitz retraction. -/
theorem exists_lipschitzWith_two_retraction_threePointEndpoints :
    ∃ r : ThreePointReal → ThreePointReal,
      (∀ x, r x ∈ threePointEndpoints) ∧ (∀ x ∈ threePointEndpoints, r x = x) ∧
        LipschitzWith 2 r := by
  let _ : Finite ThreePointReal := finite_threePointReal
  exact exists_lipschitzWith_two_retraction_of_natCard_compl_eq_one
    threePointEndpoints_nonempty natCard_compl_threePointEndpoints

/-- Sharpness witness (`k = 1`): every retraction `r` of `{0, 1, 2} ⊆ ℝ` onto `{(0 : ℝ), 2}`
satisfying `dist (r x) (r y) ≤ L * dist x y` has `2 ≤ L`. -/
theorem two_le_of_retraction_threePointEndpoints {r : ThreePointReal → ThreePointReal} {L : ℝ}
    (hr_mem : ∀ x, r x ∈ threePointEndpoints) (hr_id : ∀ x ∈ threePointEndpoints, r x = x)
    (hr_lip : ∀ x y : ThreePointReal, dist (r x) (r y) ≤ L * dist x y) :
    2 ≤ L := by
  let x₀ : ThreePointReal := ⟨0, by simp⟩
  let x₁ : ThreePointReal := ⟨1, by simp⟩
  let x₂ : ThreePointReal := ⟨2, by simp⟩
  have hx₀ : r x₀ = x₀ := hr_id x₀ (Or.inl rfl)
  have hx₂ : r x₂ = x₂ := hr_id x₂ (Or.inr rfl)
  rcases hr_mem x₁ with h0 | h2
  · have hbound := hr_lip x₁ x₂
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, h0, hx₂] at hbound
    norm_num [x₁, x₂] at hbound; exact hbound
  · have hbound := hr_lip x₀ x₁
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hx₀, h2] at hbound
    norm_num [x₀, x₁] at hbound; exact hbound

/-- Sharpness witness (`k = 1`, `LipschitzWith` form): no retraction of `{0, 1, 2} ⊆ ℝ` onto
`{(0 : ℝ), 2}` has Lipschitz constant `< 2`. -/
theorem not_exists_lipschitzWith_lt_two_retraction_threePointEndpoints {K : ℝ≥0} (hK : K < 2) :
    ¬ ∃ r : ThreePointReal → ThreePointReal,
        (∀ x, r x ∈ threePointEndpoints) ∧ (∀ x ∈ threePointEndpoints, r x = x) ∧
          LipschitzWith K r := by
  rintro ⟨r, hr_mem, hr_id, hr_lip⟩
  have hle : (2 : ℝ) ≤ (K : ℝ) :=
    two_le_of_retraction_threePointEndpoints hr_mem hr_id fun x y ↦ hr_lip.dist_le_mul x y
  exact (NNReal.coe_lt_coe.2 hK).not_ge (by exact_mod_cast hle)

/-- Power-snowflaked `q`-metric `|(i : ℝ) - (j : ℝ)| ^ (1 / q)` on the `(k + 2)`-point discrete
interval `Fin (k + 2)`. -/
noncomputable def finPowDist (k : ℕ) (q : ℝ) (i j : Fin (k + 2)) : ℝ :=
  |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (1 / q)

/-- Definitional unfolding of `Metric.finPowDist`. -/
theorem finPowDist_def (k : ℕ) (q : ℝ) (i j : Fin (k + 2)) :
    finPowDist k q i j = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ^ (1 / q) := by rfl

@[simp] theorem finPowDist_self (k : ℕ) {q : ℝ} (hq : q ≠ 0) (i : Fin (k + 2)) :
    finPowDist k q i i = 0 := by
  rw [finPowDist_def, sub_self, abs_zero, Real.zero_rpow (one_div_ne_zero hq)]

/-- For every `k : ℕ` and `0 < q ≤ 1`, `finPowDist k q` is a `q`-metric (`Metric.IsPMetric`) on
`Fin (k + 2)`. -/
theorem isPMetric_finPowDist (k : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    IsPMetric q (finPowDist k q) := by
  have hpow_real := isPMetric_powDist (X := ℝ) hq₀ hq₁
  have hinj : Function.Injective (fun i : Fin (k + 2) ↦ ((i : ℕ) : ℝ)) := fun i j h ↦
    Fin.ext (Nat.cast_injective h)
  have heq : (finPowDist k q) =
      fun i j : Fin (k + 2) ↦ powDist q ((i : ℕ) : ℝ) ((j : ℕ) : ℝ) := by
    ext i j; rw [finPowDist_def, powDist_def, Real.dist_eq]
  rw [heq]
  exact hpow_real.comp_injective hinj

/-- The two-endpoint subset `{0, Fin.last (k + 1)}` of `Fin (k + 2)`. -/
def finEndpoints (k : ℕ) : Set (Fin (k + 2)) := {0, Fin.last (k + 1)}

/-- Definitional unfolding of `Metric.finEndpoints`. -/
theorem finEndpoints_def (k : ℕ) : finEndpoints k = ({0, Fin.last (k + 1)} : Set (Fin (k + 2))) :=
  by rfl

@[simp, grind =] theorem mem_finEndpoints {k : ℕ} {i : Fin (k + 2)} :
    i ∈ finEndpoints k ↔ i = 0 ∨ i = Fin.last (k + 1) := by rfl

/-- `finEndpoints k` is nonempty. -/
theorem finEndpoints_nonempty (k : ℕ) : (finEndpoints k).Nonempty := ⟨0, Or.inl rfl⟩

/-- The complement of `{0, Fin.last (k + 1)}` in `Fin (k + 2)` has cardinality `k`. -/
theorem natCard_compl_finEndpoints (k : ℕ) : Nat.card ↥(finEndpoints k)ᶜ = k := by
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin,
    finEndpoints_def, Set.ncard_pair (by simp [Fin.ext_iff])]
  omega

/-- Positive witness for arbitrary `k : ℕ` and `0 < q ≤ 1`: `finEndpoints k` admits a retraction
with `q`-Lipschitz constant `(k + 1) ^ (1 / q)` on `(Fin (k + 2), finPowDist k q)`. -/
theorem exists_retraction_finEndpoints_finPowDist (k : ℕ) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    ∃ r : Fin (k + 2) → Fin (k + 2),
      (∀ i, r i ∈ finEndpoints k) ∧ (∀ i ∈ finEndpoints k, r i = i) ∧
        ∀ i j, finPowDist k q (r i) (r j) ≤ ((k : ℝ) + 1) ^ (1 / q) * finPowDist k q i j := by
  obtain ⟨r, hr_mem, hr_id, hr_lip⟩ :=
    IsPMetric.exists_retraction (isPMetric_finPowDist k hq₀ hq₁) (finEndpoints_nonempty k)
  rw [natCard_compl_finEndpoints k] at hr_lip
  exact ⟨r, hr_mem, hr_id, hr_lip⟩

/-- Sharpness witness for arbitrary `k : ℕ` and `q : ℝ`: every retraction of `Fin (k + 2)` onto
`{0, Fin.last (k + 1)}` with `finPowDist k q (r i) (r j) ≤ L * finPowDist k q i j` satisfies
`(k + 1) ^ (1 / q) ≤ L`. -/
theorem rpow_le_of_retraction_finEndpoints_finPowDist {k : ℕ} {q L : ℝ}
    {r : Fin (k + 2) → Fin (k + 2)}
    (hr_mem : ∀ i, r i ∈ finEndpoints k) (hr_id : ∀ i ∈ finEndpoints k, r i = i)
    (hr_lip : ∀ i j, finPowDist k q (r i) (r j) ≤ L * finPowDist k q i j) :
    ((k : ℝ) + 1) ^ (1 / q) ≤ L := by
  have hr0 : r 0 = 0 := hr_id 0 (Or.inl rfl)
  have hrlast : r (Fin.last (k + 1)) = Fin.last (k + 1) := hr_id _ (Or.inr rfl)
  have hex_step : ∃ m : Fin (k + 1), r m.castSucc ≠ r m.succ := by
    by_contra! hall
    have hconst : ∀ n : ℕ, (hn : n ≤ k + 1) → r ⟨n, Nat.lt_succ_of_le hn⟩ = 0 := by
      intro n
      induction n with
      | zero => intro _; exact hr0
      | succ n ih =>
        intro hn
        have hn_lt : n < k + 1 := Nat.lt_of_succ_le hn
        simpa [Fin.castSucc_mk, Fin.succ_mk, ih hn_lt.le] using (hall ⟨n, hn_lt⟩).symm
    have hlast0 : r (Fin.last (k + 1)) = 0 := hconst (k + 1) le_rfl
    rw [hrlast] at hlast0
    exact (by simp [Fin.ext_iff] : Fin.last (k + 1) ≠ (0 : Fin (k + 2))) hlast0
  obtain ⟨m, hm_ne⟩ := hex_step
  have hadj_dist : finPowDist k q m.castSucc m.succ = 1 := by
    rw [finPowDist_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hsub : ((m : ℕ) : ℝ) - (((m : ℕ) : ℝ) + 1) = -1 := by ring
    rw [hsub, abs_neg, abs_one, Real.one_rpow]
  have hend_dist : finPowDist k q (r m.castSucc) (r m.succ) = ((k : ℝ) + 1) ^ (1 / q) := by
    rcases hr_mem m.castSucc with h1 | h1 <;> rcases hr_mem m.succ with h2 | h2
    · exact False.elim (hm_ne (h1.trans h2.symm))
    · rw [h1, h2, finPowDist_def]
      simp only [Fin.val_zero, Nat.cast_zero, Fin.val_last, Nat.cast_add, Nat.cast_one, zero_sub,
        abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    · rw [h1, h2, finPowDist_def]
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, Fin.val_zero, Nat.cast_zero, sub_zero,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    · exact False.elim (hm_ne (h1.trans h2.symm))
  have hbound := hr_lip m.castSucc m.succ
  rwa [hend_dist, hadj_dist, mul_one] at hbound

/-- Metric sharpness (`q = 1`) for every `k : ℕ`: any retraction `r` of `Fin (k + 2)` onto
`{0, Fin.last (k + 1)}` satisfying `|(r i : ℝ) - (r j : ℝ)| ≤ L * |(i : ℝ) - (j : ℝ)|` has
`(k : ℝ) + 1 ≤ L`. -/
theorem add_one_le_of_retraction_finEndpoints {k : ℕ} {L : ℝ} {r : Fin (k + 2) → Fin (k + 2)}
    (hr_mem : ∀ i, r i ∈ finEndpoints k) (hr_id : ∀ i ∈ finEndpoints k, r i = i)
    (hr_lip : ∀ i j : Fin (k + 2),
      |((r i : ℕ) : ℝ) - ((r j : ℕ) : ℝ)| ≤ L * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) :
    (k : ℝ) + 1 ≤ L := by
  have h := rpow_le_of_retraction_finEndpoints_finPowDist (q := 1) hr_mem hr_id fun i j ↦ by
    simpa only [finPowDist_def, div_one, Real.rpow_one] using hr_lip i j
  simpa only [div_one, Real.rpow_one] using h

end Witnesses

end Metric
