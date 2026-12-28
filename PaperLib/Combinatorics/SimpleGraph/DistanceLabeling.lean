module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Fin.VecNotation

/-!
# Distance Labelings, $L(2,1)$-Labelings, and the Griggs--Yeh Lower Bound

Reusable combinatorics for $L(p, q)$-labelings, $L(2, 1)$-labelings, label spans,
the $\lambda_{p,q}$-number and $\lambda$-number of simple graphs, degree lower bounds, and the
Griggs--Yeh $\Delta + 2$ lower bound on canonical Mathlib `SimpleGraph` carriers (finite or
infinite).

## Main declarations

- **$L(p, q)$-labelings and $L(2, 1)$-labelings**: `SimpleGraph.IsLpqLabeling`,
  `SimpleGraph.isLpqLabeling_def`, `SimpleGraph.isLpqLabeling_iff`,
  `SimpleGraph.isLpqLabeling_iff_dist`, `SimpleGraph.IsLpqLabeling.adj`,
  `SimpleGraph.IsLpqLabeling.of_edist_eq_two`, `SimpleGraph.IsLpqLabeling.of_dist_eq_two`,
  `SimpleGraph.IsLpqLabeling.mono`, `SimpleGraph.IsLpqLabeling.add_const`,
  `SimpleGraph.IsLpqLabeling.sub_const`, `SimpleGraph.IsLpqLabeling.const_sub`,
  `SimpleGraph.IsLpqLabeling.mul_const`, `SimpleGraph.IsLpqLabeling.of_le`,
  `SimpleGraph.Iso.isLpqLabeling_comp_iff`, `SimpleGraph.isLpqLabeling_bot`,
  `SimpleGraph.isLpqLabeling_top_iff`, `SimpleGraph.IsL21Labeling`,
  `SimpleGraph.isL21Labeling_def`, `SimpleGraph.isL21Labeling_iff`,
  `SimpleGraph.isL21Labeling_iff_edist`, `SimpleGraph.isL21Labeling_iff_dist`,
  `SimpleGraph.IsL21Labeling.adj`, `SimpleGraph.IsL21Labeling.of_edist_eq_two`,
  `SimpleGraph.IsL21Labeling.ne_of_edist_eq_two`, `SimpleGraph.IsL21Labeling.ne_of_adj`,
  `SimpleGraph.IsL21Labeling.ne_of_edist_le_two`, `SimpleGraph.IsL21Labeling.injOn_ball_two`,
  `SimpleGraph.IsL21Labeling.of_injective`, `SimpleGraph.IsL21Labeling.add_const`,
  `SimpleGraph.IsL21Labeling.sub_const`, `SimpleGraph.IsL21Labeling.const_sub`,
  `SimpleGraph.IsL21Labeling.of_le`, `SimpleGraph.Iso.isL21Labeling_comp_iff`.
- **Label span, $\lambda_{p,q}(G)$, and $\lambda(G)$**: `SimpleGraph.HasLpqSpan`,
  `SimpleGraph.hasLpqSpan_def`, `SimpleGraph.hasLpqSpan_iff`, `SimpleGraph.HasLpqSpan.mono`,
  `SimpleGraph.HasLpqSpan.of_le`, `SimpleGraph.Iso.hasLpqSpan_iff`, `SimpleGraph.HasL21Span`,
  `SimpleGraph.hasL21Span_def`, `SimpleGraph.hasL21Span_iff`,
  `SimpleGraph.hasL21Span_iff_exists`, `SimpleGraph.HasL21Span.mono`,
  `SimpleGraph.HasL21Span.of_le`, `SimpleGraph.Iso.hasL21Span_iff`, `SimpleGraph.labelSpan`,
  `SimpleGraph.labelSpan_def`, `SimpleGraph.labelSpan_of_isEmpty`,
  `SimpleGraph.labelSpan_le_of_le`, `SimpleGraph.labelSpan_eq_finset_sup'_sub_inf'`,
  `SimpleGraph.IsLpqLabeling.hasLpqSpan_labelSpan`,
  `SimpleGraph.IsL21Labeling.hasL21Span_labelSpan`, `SimpleGraph.lpqNumberENat`,
  `SimpleGraph.lpqNumber`, `SimpleGraph.lambdaNumber`,
  `SimpleGraph.exists_hasLpqSpan_of_finite`, `SimpleGraph.lpqNumberENat_ne_top_of_finite`,
  `SimpleGraph.coe_lpqNumber_eq_lpqNumberENat`, `SimpleGraph.lpqNumber_spec`,
  `SimpleGraph.lpqNumber_le_of_hasLpqSpan`, `SimpleGraph.le_lpqNumber_of_forall`,
  `SimpleGraph.lpqNumber_le_iff`, `SimpleGraph.le_lpqNumber_iff`,
  `SimpleGraph.lpqNumber_eq_sInf_labelSpan`, `SimpleGraph.lambdaNumber_spec`,
  `SimpleGraph.lambdaNumber_le_of_isL21Labeling`,
  `SimpleGraph.le_lambdaNumber_of_not_hasL21Span`, `SimpleGraph.lambdaNumber_le_iff`,
  `SimpleGraph.le_lambdaNumber_iff`, `SimpleGraph.lambdaNumber_eq_sInf_labelSpan`,
  `SimpleGraph.lambdaNumber_le_of_le`, `SimpleGraph.Iso.lambdaNumber_eq`,
  `SimpleGraph.lambdaNumber_bot`, `SimpleGraph.lambdaNumber_top_fin`.
- **Degree lower bounds and the Griggs--Yeh $\Delta + 2$ theorem**:
  `SimpleGraph.degree_add_one_le_lambdaNumber`,
  `SimpleGraph.maxDegree_add_one_le_lambdaNumber`,
  `SimpleGraph.IsL21Labeling.eq_zero_or_eq_of_degree_eq`,
  `SimpleGraph.three_degree_add_two_le_lambdaNumber`,
  `SimpleGraph.maxDegree_add_two_le_lambdaNumber`.
- **Concrete witnesses and sharpness**: `SimpleGraph.lambdaNumber_cycleGraph_four`,
  `SimpleGraph.lambdaNumber_pathGraph_two`, `SimpleGraph.lambdaNumber_pathGraph_three`,
  `SimpleGraph.lambdaNumber_pathGraph_four`, `SimpleGraph.lambdaNumber_pathGraph_five`,
  `SimpleGraph.not_isLpqLabeling_of_le_sharpness`.

## References

* Jerrold R. Griggs and Roger K. Yeh, *Labelling graphs with a condition at distance 2*,
  SIAM Journal on Discrete Mathematics **5** (1992), no. 4, 586–595,
  doi:10.1137/0405048, Section 1.
* Irena Hrastnik Ladinek, *Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over
  cycles*, arXiv:2411.18992 (2024) (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

section Helpers

variable {V : Type*}

private lemma dist_eq_two_iff_edist_eq_two {G : SimpleGraph V} {u v : V} :
    G.dist u v = 2 ↔ G.edist u v = 2 := by
  rw [dist, ENat.toNat_eq_iff (by decide : (2 : ℕ) ≠ 0)]; rfl

private lemma edist_eq_one_or_two_of_ne_of_le_two {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hle : G.edist u v ≤ 2) : G.edist u v = 1 ∨ G.edist u v = 2 := by
  have hpos : 0 < G.edist u v := edist_pos_of_ne hne
  rcases eq_or_ne (G.edist u v) ⊤ with htop | hfin
  · rw [htop] at hle; exact absurd hle (not_le_of_gt (ENat.natCast_lt_top 2))
  · lift G.edist u v to ℕ using hfin with d
    have hd_pos : 0 < d := Nat.cast_lt.mp hpos
    have hd_le : d ≤ 2 := Nat.cast_le.mp hle
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

end Helpers

end SimpleGraph

public section

namespace SimpleGraph

/-! ### 1. $L(p, q)$-Labelings and $L(2, 1)$-Labelings -/

section Labeling

variable {V W : Type*}

/-- A vertex labeling `f : V → ℕ` is an **$L(p, q)$-labeling** of a simple graph `G` if adjacent
vertices receive labels differing by at least `p` and vertices at extended shortest-path distance
`2` receive labels differing by at least `q`. -/
@[expose] def IsLpqLabeling (G : SimpleGraph V) (p q : ℕ) (f : V → ℕ) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → p ≤ ((f u : ℤ) - f v).natAbs) ∧
    (∀ ⦃u v : V⦄, G.edist u v = 2 → q ≤ ((f u : ℤ) - f v).natAbs)

lemma isLpqLabeling_def (G : SimpleGraph V) (p q : ℕ) (f : V → ℕ) :
    G.IsLpqLabeling p q f =
      ((∀ ⦃u v : V⦄, G.Adj u v → p ≤ ((f u : ℤ) - f v).natAbs) ∧
        (∀ ⦃u v : V⦄, G.edist u v = 2 → q ≤ ((f u : ℤ) - f v).natAbs)) := rfl

lemma isLpqLabeling_iff {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ} :
    G.IsLpqLabeling p q f ↔
      (∀ ⦃u v : V⦄, G.Adj u v → p ≤ ((f u : ℤ) - f v).natAbs) ∧
        (∀ ⦃u v : V⦄, G.edist u v = 2 → q ≤ ((f u : ℤ) - f v).natAbs) := Iff.rfl

/-- Characterization of `SimpleGraph.IsLpqLabeling` in terms of the `ℕ`-valued graph distance
`G.dist` (free of disconnected junk-value ambiguity since `1 ≠ 0` and `2 ≠ 0`). -/
theorem isLpqLabeling_iff_dist {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ} :
    G.IsLpqLabeling p q f ↔
      (∀ ⦃u v : V⦄, G.dist u v = 1 → p ≤ ((f u : ℤ) - f v).natAbs) ∧
        (∀ ⦃u v : V⦄, G.dist u v = 2 → q ≤ ((f u : ℤ) - f v).natAbs) := by
  simp only [isLpqLabeling_iff, dist_eq_one_iff_adj, dist_eq_two_iff_edist_eq_two]

/-- Adjacent vertices differ in label by at least `p` under an $L(p, q)$-labeling. -/
lemma IsLpqLabeling.adj {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) {u v : V} (h : G.Adj u v) : p ≤ ((f u : ℤ) - f v).natAbs :=
  hf.1 h

/-- Vertices at extended distance `2` differ in label by at least `q` under an
$L(p, q)$-labeling. -/
lemma IsLpqLabeling.of_edist_eq_two {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) {u v : V} (h : G.edist u v = 2) :
    q ≤ ((f u : ℤ) - f v).natAbs :=
  hf.2 h

/-- Vertices at `ℕ`-valued distance `2` differ in label by at least `q` under an
$L(p, q)$-labeling. -/
lemma IsLpqLabeling.of_dist_eq_two {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) {u v : V} (h : G.dist u v = 2) :
    q ≤ ((f u : ℤ) - f v).natAbs :=
  hf.2 (dist_eq_two_iff_edist_eq_two.mp h)

/-- Antitonicity of `IsLpqLabeling` in the separation thresholds `p` and `q`. -/
theorem IsLpqLabeling.mono {G : SimpleGraph V} {p q p' q' : ℕ} {f : V → ℕ}
    (hp : p' ≤ p) (hq : q' ≤ q) (hf : G.IsLpqLabeling p q f) : G.IsLpqLabeling p' q' f :=
  ⟨fun _ _ hadj ↦ hp.trans (hf.adj hadj), fun _ _ hd ↦ hq.trans (hf.of_edist_eq_two hd)⟩

/-- Translating all labels upward by a constant preserves `IsLpqLabeling`. -/
theorem IsLpqLabeling.add_const {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) (c : ℕ) : G.IsLpqLabeling p q (fun v ↦ f v + c) := by
  have heq : ∀ u v : V,
      (((f u + c : ℕ) : ℤ) - (f v + c : ℕ)).natAbs = ((f u : ℤ) - f v).natAbs := fun u v ↦ by
    push_cast; congr 1; omega
  exact ⟨fun u v hadj ↦ (heq u v).symm ▸ hf.adj hadj,
    fun u v hd ↦ (heq u v).symm ▸ hf.of_edist_eq_two hd⟩

/-- Translating all labels downward by a constant `c` bounded above by every `f v` preserves
`IsLpqLabeling`. -/
theorem IsLpqLabeling.sub_const {G : SimpleGraph V} {p q c : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) (hc : ∀ v : V, c ≤ f v) :
    G.IsLpqLabeling p q (fun v ↦ f v - c) := by
  have heq : ∀ u v : V,
      (((f u - c : ℕ) : ℤ) - (f v - c : ℕ)).natAbs = ((f u : ℤ) - f v).natAbs := fun u v ↦ by
    have hcu := hc u; have hcv := hc v; omega
  exact ⟨fun u v hadj ↦ (heq u v).symm ▸ hf.adj hadj,
    fun u v hd ↦ (heq u v).symm ▸ hf.of_edist_eq_two hd⟩

/-- Reflecting all labels via `v ↦ k - f v` when `∀ v, f v ≤ k` preserves `IsLpqLabeling`. -/
theorem IsLpqLabeling.const_sub {G : SimpleGraph V} {p q k : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) (hk : ∀ v : V, f v ≤ k) :
    G.IsLpqLabeling p q (fun v ↦ k - f v) := by
  have heq : ∀ u v : V,
      (((k - f u : ℕ) : ℤ) - (k - f v : ℕ)).natAbs = ((f u : ℤ) - f v).natAbs := fun u v ↦ by
    have hku := hk u; have hkv := hk v; omega
  exact ⟨fun u v hadj ↦ (heq u v).symm ▸ hf.adj hadj,
    fun u v hd ↦ (heq u v).symm ▸ hf.of_edist_eq_two hd⟩

/-- Scaling all labels by a factor `c : ℕ` yields an $L(c p, c q)$-labeling. -/
theorem IsLpqLabeling.mul_const {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) (c : ℕ) :
    G.IsLpqLabeling (c * p) (c * q) (fun v ↦ c * f v) := by
  have heq : ∀ u v : V,
      (((c * f u : ℕ) : ℤ) - (c * f v : ℕ)).natAbs = c * ((f u : ℤ) - f v).natAbs := fun u v ↦ by
    have hsub : ((c * f u : ℕ) : ℤ) - (c * f v : ℕ) = (c : ℤ) * ((f u : ℤ) - f v) := by
      push_cast; exact (Int.mul_sub _ _ _).symm
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨fun u v hadj ↦ (heq u v).symm ▸ Nat.mul_le_mul_left c (hf.adj hadj),
    fun u v hd ↦ (heq u v).symm ▸ Nat.mul_le_mul_left c (hf.of_edist_eq_two hd)⟩

/-- When `q ≤ p`, every $L(p, q)$-labeling of `G` restricts to an $L(p, q)$-labeling of any
spanning subgraph `H ≤ G`. -/
theorem IsLpqLabeling.of_le {G H : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hHG : H ≤ G) (hqp : q ≤ p) (hf : G.IsLpqLabeling p q f) : H.IsLpqLabeling p q f := by
  refine ⟨fun u v hadj ↦ hf.adj (hHG hadj), fun u v hd ↦ ?_⟩
  rcases edist_eq_one_or_two_of_ne_of_le_two (edist_eq_two_iff.mp hd).1
      ((edist_anti hHG).trans_eq hd) with h1 | h2
  · exact hqp.trans (hf.adj (edist_eq_one_iff_adj.mp h1))
  · exact hf.of_edist_eq_two h2

/-- Graph isomorphisms preserve and reflect $L(p, q)$-labelings under precomposition. -/
theorem Iso.isLpqLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {p q : ℕ} {f : W → ℕ} : G.IsLpqLabeling p q (f ∘ e) ↔ H.IsLpqLabeling p q f := by
  refine ⟨fun hf ↦ ⟨fun u v hadj ↦ ?_, fun u v hd ↦ ?_⟩,
    fun hf ↦ ⟨fun u v hadj ↦ hf.adj (e.map_adj_iff.mpr hadj),
      fun u v hd ↦ hf.of_edist_eq_two ((e.edist_eq u v).trans hd)⟩⟩
  · simpa [Function.comp_apply] using hf.adj (e.symm.map_adj_iff.mpr hadj)
  · simpa [Function.comp_apply] using hf.of_edist_eq_two ((e.symm.edist_eq u v).trans hd)

/-- Every labeling is vacuously an $L(p, q)$-labeling of the edgeless graph `⊥`. -/
@[simp]
theorem isLpqLabeling_bot (p q : ℕ) (f : V → ℕ) : (⊥ : SimpleGraph V).IsLpqLabeling p q f := by
  refine ⟨fun _ _ hadj ↦ False.elim hadj, fun u v hd ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp at hd
  · rw [edist_bot_of_ne huv] at hd; exact absurd hd (ENat.top_ne_ofNat 2)

/-- On the complete graph `⊤`, `f` is an $L(p, q)$-labeling if and only if distinct vertices
receive labels differing by at least `p` (no pair of vertices has distance `2`). -/
theorem isLpqLabeling_top_iff {p q : ℕ} {f : V → ℕ} :
    (⊤ : SimpleGraph V).IsLpqLabeling p q f ↔
      ∀ ⦃u v : V⦄, u ≠ v → p ≤ ((f u : ℤ) - f v).natAbs := by
  refine ⟨fun hf u v hne ↦ hf.adj ((top_adj u v).mpr hne),
    fun h ↦ ⟨fun u v hadj ↦ h hadj.ne, fun u v hd ↦ ?_⟩⟩
  by_cases huv : u = v
  · subst huv; simp at hd
  · rw [edist_top_of_ne huv] at hd; exact absurd hd (by decide)

/-- A vertex labeling `f : V → ℕ` is an **$L(2, 1)$-labeling** of `G` if adjacent vertices receive
labels differing by at least `2` and vertices at extended distance `2` receive distinct labels. -/
@[expose] def IsL21Labeling (G : SimpleGraph V) (f : V → ℕ) : Prop := G.IsLpqLabeling 2 1 f

lemma isL21Labeling_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsL21Labeling f = G.IsLpqLabeling 2 1 f := rfl

@[grind =]
lemma isL21Labeling_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsL21Labeling f ↔ G.IsLpqLabeling 2 1 f := Iff.rfl

/-- Characterization of `SimpleGraph.IsL21Labeling` in terms of `G.Adj` and `G.edist`. -/
theorem isL21Labeling_iff_edist {G : SimpleGraph V} {f : V → ℕ} :
    G.IsL21Labeling f ↔
      (∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ ((f u : ℤ) - f v).natAbs) ∧
        (∀ ⦃u v : V⦄, G.edist u v = 2 → 1 ≤ ((f u : ℤ) - f v).natAbs) := Iff.rfl

/-- Characterization of `SimpleGraph.IsL21Labeling` in terms of `G.dist`. -/
theorem isL21Labeling_iff_dist {G : SimpleGraph V} {f : V → ℕ} :
    G.IsL21Labeling f ↔
      (∀ ⦃u v : V⦄, G.dist u v = 1 → 2 ≤ ((f u : ℤ) - f v).natAbs) ∧
        (∀ ⦃u v : V⦄, G.dist u v = 2 → 1 ≤ ((f u : ℤ) - f v).natAbs) := isLpqLabeling_iff_dist

/-- Adjacent vertices differ in label by at least `2` under an $L(2, 1)$-labeling. -/
lemma IsL21Labeling.adj {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) {u v : V} (h : G.Adj u v) : 2 ≤ ((f u : ℤ) - f v).natAbs :=
  IsLpqLabeling.adj hf h

/-- Vertices at extended distance `2` differ in label by at least `1` under an
$L(2, 1)$-labeling. -/
lemma IsL21Labeling.of_edist_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) {u v : V} (h : G.edist u v = 2) : 1 ≤ ((f u : ℤ) - f v).natAbs :=
  IsLpqLabeling.of_edist_eq_two hf h

/-- Vertices at extended distance `2` receive distinct labels under an $L(2, 1)$-labeling. -/
theorem IsL21Labeling.ne_of_edist_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) {u v : V} (h : G.edist u v = 2) : f u ≠ f v := by
  have h1 := hf.of_edist_eq_two h; omega

/-- Adjacent vertices receive distinct labels under an $L(2, 1)$-labeling. -/
theorem IsL21Labeling.ne_of_adj {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) {u v : V} (h : G.Adj u v) : f u ≠ f v := by
  have h2 := hf.adj h; omega

/-- Distinct vertices at extended distance at most `2` receive distinct labels under an
$L(2, 1)$-labeling. -/
theorem IsL21Labeling.ne_of_edist_le_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) {u v : V} (hne : u ≠ v) (hd : G.edist u v ≤ 2) : f u ≠ f v := by
  rcases edist_eq_one_or_two_of_ne_of_le_two hne hd with h1 | h2
  · exact hf.ne_of_adj (edist_eq_one_iff_adj.mp h1)
  · exact hf.ne_of_edist_eq_two h2

/-- Every $L(2, 1)$-labeling is injective on the closed neighborhood `G.ball u 2 = insert u
(G.neighborSet u)` of each vertex `u`. -/
theorem IsL21Labeling.injOn_ball_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) (u : V) : Set.InjOn f (G.ball u 2) := by
  intro x hx y hy hxy
  by_contra hne
  have hxu : G.edist x u ≤ 1 := Order.le_of_lt_add_one (mem_ball.mp hx)
  have huy : G.edist u y ≤ 1 := by
    rw [edist_comm]; exact Order.le_of_lt_add_one (mem_ball.mp hy)
  exact hf.ne_of_edist_le_two hne (G.edist_triangle.trans (add_le_add hxu huy)) hxy

/-- Any injective labeling satisfying the adjacency gap `2` is automatically an $L(2, 1)$-labeling.
-/
theorem IsL21Labeling.of_injective {G : SimpleGraph V} {f : V → ℕ}
    (hinj : Function.Injective f)
    (hadj : ∀ ⦃u v : V⦄, G.Adj u v → 2 ≤ ((f u : ℤ) - f v).natAbs) : G.IsL21Labeling f := by
  refine ⟨hadj, fun u v hd ↦ ?_⟩
  have hne : f u ≠ f v := hinj.ne (edist_eq_two_iff.mp hd).1; omega

/-- Translating all labels upward by a constant preserves `IsL21Labeling`. -/
theorem IsL21Labeling.add_const {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) (c : ℕ) : G.IsL21Labeling (fun v ↦ f v + c) :=
  IsLpqLabeling.add_const hf c

/-- Translating all labels downward by `c` when `∀ v, c ≤ f v` preserves `IsL21Labeling`. -/
theorem IsL21Labeling.sub_const {G : SimpleGraph V} {c : ℕ} {f : V → ℕ}
    (hf : G.IsL21Labeling f) (hc : ∀ v : V, c ≤ f v) : G.IsL21Labeling (fun v ↦ f v - c) :=
  IsLpqLabeling.sub_const hf hc

/-- Reflecting all labels via `v ↦ k - f v` when `∀ v, f v ≤ k` preserves `IsL21Labeling`. -/
theorem IsL21Labeling.const_sub {G : SimpleGraph V} {k : ℕ} {f : V → ℕ}
    (hf : G.IsL21Labeling f) (hk : ∀ v : V, f v ≤ k) : G.IsL21Labeling (fun v ↦ k - f v) :=
  IsLpqLabeling.const_sub hf hk

/-- Every $L(2, 1)$-labeling of `G` restricts to an $L(2, 1)$-labeling of any spanning subgraph
`H ≤ G`. -/
theorem IsL21Labeling.of_le {G H : SimpleGraph V} {f : V → ℕ}
    (hHG : H ≤ G) (hf : G.IsL21Labeling f) : H.IsL21Labeling f :=
  IsLpqLabeling.of_le hHG (by decide) hf

/-- Graph isomorphisms preserve and reflect $L(2, 1)$-labelings under precomposition. -/
theorem Iso.isL21Labeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsL21Labeling (f ∘ e) ↔ H.IsL21Labeling f := e.isLpqLabeling_comp_iff

end Labeling

/-! ### 2. Label Span, $\lambda_{p,q}(G)$, and $\lambda(G)$ -/

section Span

variable {V W : Type*}

/-- `G.HasLpqSpan p q k` holds if `G` admits an $L(p, q)$-labeling with values in `{0, …, k}`. -/
@[expose] def HasLpqSpan (G : SimpleGraph V) (p q k : ℕ) : Prop :=
  ∃ f : V → ℕ, G.IsLpqLabeling p q f ∧ ∀ v : V, f v ≤ k

lemma hasLpqSpan_def (G : SimpleGraph V) (p q k : ℕ) :
    G.HasLpqSpan p q k = ∃ f : V → ℕ, G.IsLpqLabeling p q f ∧ ∀ v : V, f v ≤ k := rfl

lemma hasLpqSpan_iff {G : SimpleGraph V} {p q k : ℕ} :
    G.HasLpqSpan p q k ↔ ∃ f : V → ℕ, G.IsLpqLabeling p q f ∧ ∀ v : V, f v ≤ k := Iff.rfl

/-- `HasLpqSpan` is antitone in `p, q` and monotone in the span bound `k`. -/
theorem HasLpqSpan.mono {G : SimpleGraph V} {p q p' q' k k' : ℕ}
    (hp : p' ≤ p) (hq : q' ≤ q) (hk : k ≤ k') (h : G.HasLpqSpan p q k) :
    G.HasLpqSpan p' q' k' :=
  let ⟨f, hf, hfk⟩ := h; ⟨f, hf.mono hp hq, fun v ↦ (hfk v).trans hk⟩

/-- When `q ≤ p`, `HasLpqSpan p q k` passes to spanning subgraphs `H ≤ G`. -/
theorem HasLpqSpan.of_le {G H : SimpleGraph V} {p q k : ℕ}
    (hHG : H ≤ G) (hqp : q ≤ p) (h : G.HasLpqSpan p q k) : H.HasLpqSpan p q k :=
  let ⟨f, hf, hfk⟩ := h; ⟨f, hf.of_le hHG hqp, hfk⟩

/-- Graph isomorphisms preserve and reflect `HasLpqSpan`. -/
theorem Iso.hasLpqSpan_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {p q k : ℕ} :
    G.HasLpqSpan p q k ↔ H.HasLpqSpan p q k :=
  ⟨fun ⟨f, hf, hfk⟩ ↦ ⟨f ∘ e.symm, e.symm.isLpqLabeling_comp_iff.mpr hf, fun w ↦ hfk (e.symm w)⟩,
    fun ⟨f, hf, hfk⟩ ↦ ⟨f ∘ e, e.isLpqLabeling_comp_iff.mpr hf, fun v ↦ hfk (e v)⟩⟩

/-- `G.HasL21Span k` holds if `G` admits an $L(2, 1)$-labeling with values in `{0, …, k}`. -/
@[expose] def HasL21Span (G : SimpleGraph V) (k : ℕ) : Prop := G.HasLpqSpan 2 1 k

lemma hasL21Span_def (G : SimpleGraph V) (k : ℕ) : G.HasL21Span k = G.HasLpqSpan 2 1 k := rfl

@[grind =]
lemma hasL21Span_iff {G : SimpleGraph V} {k : ℕ} : G.HasL21Span k ↔ G.HasLpqSpan 2 1 k := Iff.rfl

/-- Existential characterization of `SimpleGraph.HasL21Span` directly in terms of
`SimpleGraph.IsL21Labeling`. -/
theorem hasL21Span_iff_exists {G : SimpleGraph V} {k : ℕ} :
    G.HasL21Span k ↔ ∃ f : V → ℕ, G.IsL21Labeling f ∧ ∀ v : V, f v ≤ k := Iff.rfl

/-- Upward monotonicity of `HasL21Span` in the span bound `k`. -/
theorem HasL21Span.mono {G : SimpleGraph V} {k k' : ℕ}
    (hk : k ≤ k') (h : G.HasL21Span k) : G.HasL21Span k' := HasLpqSpan.mono le_rfl le_rfl hk h

/-- `HasL21Span` passes to spanning subgraphs `H ≤ G`. -/
theorem HasL21Span.of_le {G H : SimpleGraph V} {k : ℕ}
    (hHG : H ≤ G) (h : G.HasL21Span k) : H.HasL21Span k := HasLpqSpan.of_le hHG (by decide) h

/-- Graph isomorphisms preserve and reflect `HasL21Span`. -/
theorem Iso.hasL21Span_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasL21Span k ↔ H.HasL21Span k := e.hasLpqSpan_iff

/-- The natural-valued **span** of a vertex labeling `f : V → ℕ`, equal to
$\max_{v \in V} f(v) - \min_{v \in V} f(v)$ when the range is nonempty and bounded above.
It returns `0` on empty or unbounded ranges by the natural-number supremum convention and
truncated subtraction; in particular an unbounded labeling does not have true span zero. -/
@[expose] noncomputable def labelSpan (f : V → ℕ) : ℕ := sSup (Set.range f) - sInf (Set.range f)

lemma labelSpan_def (f : V → ℕ) : labelSpan f = sSup (Set.range f) - sInf (Set.range f) := rfl

/-- On an empty vertex type, `labelSpan f = 0`. -/
@[simp]
theorem labelSpan_of_isEmpty [IsEmpty V] (f : V → ℕ) : labelSpan f = 0 := by
  simp [labelSpan, Set.range_eq_empty]

/-- If every label `f v` is at most `k`, then `labelSpan f ≤ k`. -/
theorem labelSpan_le_of_le {f : V → ℕ} {k : ℕ} (hf : ∀ v : V, f v ≤ k) : labelSpan f ≤ k := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · refine (Nat.sub_le _ _).trans (csSup_le (Set.range_nonempty f) ?_)
    rintro _ ⟨v, rfl⟩; exact hf v

/-- On a nonempty finite vertex type, `labelSpan f` equals the difference between the maximum and
minimum values of `f` over `Finset.univ`. -/
theorem labelSpan_eq_finset_sup'_sub_inf' [Fintype V] [Nonempty V] (f : V → ℕ) :
    labelSpan f =
      Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty f := by
  rw [labelSpan_def]
  have hsup : sSup (Set.range f) = Finset.univ.sup' Finset.univ_nonempty f := by
    refine IsGreatest.csSup_eq ⟨?_, fun _ ⟨v, h⟩ ↦ h ▸ Finset.le_sup' f (Finset.mem_univ v)⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨v, hv.symm⟩
  have hinf : sInf (Set.range f) = Finset.univ.inf' Finset.univ_nonempty f := by
    refine IsLeast.csInf_eq ⟨?_, fun _ ⟨v, h⟩ ↦ h ▸ Finset.inf'_le f (Finset.mem_univ v)⟩
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    exact ⟨v, hv.symm⟩
  rw [hsup, hinf]

/-- Shifting any $L(p, q)$-labeling `f` on a finite graph down by its minimum label produces an
$L(p, q)$-labeling with values in `{0, …, labelSpan f}`. -/
theorem IsLpqLabeling.hasLpqSpan_labelSpan [Finite V] {G : SimpleGraph V} {p q : ℕ} {f : V → ℕ}
    (hf : G.IsLpqLabeling p q f) : G.HasLpqSpan p q (labelSpan f) := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact ⟨f, hf, fun v ↦ isEmptyElim v⟩
  · have hmin : ∀ v : V, sInf (Set.range f) ≤ f v := fun v ↦ Nat.sInf_le ⟨v, rfl⟩
    have hmax : ∀ v : V, f v ≤ sSup (Set.range f) :=
      fun v ↦ le_csSup (Set.finite_range f).bddAbove ⟨v, rfl⟩
    exact ⟨fun v ↦ f v - sInf (Set.range f), hf.sub_const hmin,
      fun v ↦ Nat.sub_le_sub_right (hmax v) _⟩

/-- Shifting any $L(2, 1)$-labeling `f` on a finite graph down by its minimum label witnesses
`G.HasL21Span (labelSpan f)`. -/
theorem IsL21Labeling.hasL21Span_labelSpan [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsL21Labeling f) : G.HasL21Span (labelSpan f) :=
  IsLpqLabeling.hasLpqSpan_labelSpan hf

/-- The extended-natural **$L(p, q)$-span** $\lambda_{p,q}^{\infty}(G) \in \mathbb{N}_\infty$,
equal to `⊤` if `G` admits no bounded $L(p, q)$-labeling. -/
@[expose] noncomputable def lpqNumberENat (G : SimpleGraph V) (p q : ℕ) : ℕ∞ :=
  sInf ((↑) '' {k : ℕ | G.HasLpqSpan p q k})

lemma lpqNumberENat_def (G : SimpleGraph V) (p q : ℕ) :
    G.lpqNumberENat p q = sInf ((↑) '' {k : ℕ | G.HasLpqSpan p q k}) := rfl

/-- The natural-valued **$L(p, q)$-labeling number** $\lambda_{p,q}(G)$: the least `k` such that
`G` admits an $L(p, q)$-labeling with values in `{0, …, k}`, provided such a bound exists
(in particular, for every finite graph). If no bounded labeling exists, the attainable-span set
is empty and its infimum in `ℕ` is `0`. In this case use `lpqNumberENat`, which returns `⊤`.
For example, the complete graph on `ℕ` has no bounded $L(2, 1)$-labeling, although its
`lpqNumber` at `2, 1` is `0`. -/
@[expose] noncomputable def lpqNumber (G : SimpleGraph V) (p q : ℕ) : ℕ :=
  sInf {k : ℕ | G.HasLpqSpan p q k}

lemma lpqNumber_def (G : SimpleGraph V) (p q : ℕ) :
    G.lpqNumber p q = sInf {k : ℕ | G.HasLpqSpan p q k} := rfl

/-- The **$\lambda$-number** (or **$L(2, 1)$-labeling number**) $\lambda(G) := \lambda_{2,1}(G)$
of a simple graph `G`, inheriting the natural-valued convention of `lpqNumber`.
If `G` admits no bounded $L(2, 1)$-labeling, this returns `0` rather than a feasible span;
the extended-valued parameter `G.lpqNumberENat 2 1` then equals `⊤`. -/
@[expose] noncomputable def lambdaNumber (G : SimpleGraph V) : ℕ := G.lpqNumber 2 1

lemma lambdaNumber_def (G : SimpleGraph V) : G.lambdaNumber = G.lpqNumber 2 1 := rfl

/-- Every finite simple graph `G` admits an $L(p, q)$-labeling of span at most
`max p q * (Nat.card V - 1)`. -/
theorem exists_hasLpqSpan_of_finite [Finite V] (G : SimpleGraph V) (p q : ℕ) :
    G.HasLpqSpan p q (max p q * (Nat.card V - 1)) := by
  classical
  cases nonempty_fintype V
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let f : V → ℕ := fun v ↦ max p q * (e v).val
  have hsep : ∀ ⦃u v : V⦄, u ≠ v → max p q ≤ ((f u : ℤ) - f v).natAbs := by
    intro u v hne
    have he_ne : (e u).val ≠ (e v).val := fun hval ↦ hne (e.injective (Fin.ext hval))
    have hsub : (f u : ℤ) - f v = ((max p q : ℕ) : ℤ) * (((e u).val : ℤ) - (e v).val) := by
      simp only [f, Nat.cast_mul]; exact (Int.mul_sub _ _ _).symm
    rw [hsub, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨f, ⟨fun u v hadj ↦ (le_max_left p q).trans (hsep hadj.ne),
    fun u v hd ↦ (le_max_right p q).trans (hsep (edist_eq_two_iff.mp hd).1)⟩, fun v ↦ ?_⟩
  have hlt : (e v).val < Nat.card V := by rw [Nat.card_eq_fintype_card]; exact (e v).isLt
  exact Nat.mul_le_mul_left _ (by omega)

/-- On every finite simple graph, `G.lpqNumberENat p q ≠ ⊤`. -/
theorem lpqNumberENat_ne_top_of_finite [Finite V] (G : SimpleGraph V) (p q : ℕ) :
    G.lpqNumberENat p q ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (sInf_le ⟨_, G.exists_hasLpqSpan_of_finite p q, rfl⟩)

/-- On a finite simple graph, `G.lpqNumber p q` is attained by an $L(p, q)$-labeling. -/
theorem lpqNumber_spec [Finite V] (G : SimpleGraph V) (p q : ℕ) :
    G.HasLpqSpan p q (G.lpqNumber p q) := by
  rw [lpqNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | G.HasLpqSpan p q k}) ⟨_, G.exists_hasLpqSpan_of_finite p q⟩

/-- Any `HasLpqSpan p q k` witness bounds `G.lpqNumber p q` from above. -/
theorem lpqNumber_le_of_hasLpqSpan {G : SimpleGraph V} {p q k : ℕ}
    (h : G.HasLpqSpan p q k) : G.lpqNumber p q ≤ k := Nat.sInf_le h

/-- On a finite simple graph, `(G.lpqNumber p q : ℕ∞) = G.lpqNumberENat p q`. -/
theorem coe_lpqNumber_eq_lpqNumberENat [Finite V] (G : SimpleGraph V) (p q : ℕ) :
    (G.lpqNumber p q : ℕ∞) = G.lpqNumberENat p q := by
  refine le_antisymm (le_sInf ?_) (sInf_le ⟨G.lpqNumber p q, G.lpqNumber_spec p q, rfl⟩)
  rintro _ ⟨k, hk, rfl⟩; exact Nat.cast_le.mpr (lpqNumber_le_of_hasLpqSpan hk)

/-- Lower-bound rule for `G.lpqNumber p q` on a finite graph. -/
theorem le_lpqNumber_of_forall [Finite V] {G : SimpleGraph V} {p q m : ℕ}
    (h : ∀ k : ℕ, G.HasLpqSpan p q k → m ≤ k) : m ≤ G.lpqNumber p q :=
  h _ (G.lpqNumber_spec p q)

/-- On a finite graph, `G.lpqNumber p q ≤ k` if and only if `G.HasLpqSpan p q k`. -/
theorem lpqNumber_le_iff [Finite V] {G : SimpleGraph V} {p q k : ℕ} :
    G.lpqNumber p q ≤ k ↔ G.HasLpqSpan p q k :=
  ⟨fun hle ↦ (G.lpqNumber_spec p q).mono le_rfl le_rfl hle, lpqNumber_le_of_hasLpqSpan⟩

/-- Lower-bound characterization of `G.lpqNumber p q` on a finite graph. -/
theorem le_lpqNumber_iff [Finite V] {G : SimpleGraph V} {p q m : ℕ} :
    m ≤ G.lpqNumber p q ↔ ∀ k : ℕ, G.HasLpqSpan p q k → m ≤ k :=
  ⟨fun hm _ hk ↦ hm.trans (lpqNumber_le_of_hasLpqSpan hk), le_lpqNumber_of_forall⟩

/-- Equivalence of the $[0, k]$ definition of $\lambda_{p,q}(G)$ with the minimum of
`labelSpan f = max f - min f` over all $L(p, q)$-labelings `f : V → ℕ`. -/
theorem lpqNumber_eq_sInf_labelSpan [Finite V] (G : SimpleGraph V) (p q : ℕ) :
    G.lpqNumber p q = sInf (labelSpan '' {f : V → ℕ | G.IsLpqLabeling p q f}) := by
  obtain ⟨f₀, hf₀, hle₀⟩ := G.lpqNumber_spec p q
  let S : Set ℕ := labelSpan '' {f : V → ℕ | G.IsLpqLabeling p q f}
  refine le_antisymm ?_ ((Nat.sInf_le (s := S) ⟨f₀, hf₀, rfl⟩).trans (labelSpan_le_of_le hle₀))
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨labelSpan f₀, f₀, hf₀, rfl⟩
  obtain ⟨f, hf, hspan⟩ := hmem
  exact hspan ▸ lpqNumber_le_of_hasLpqSpan hf.hasLpqSpan_labelSpan

/-- Graph isomorphisms preserve `lpqNumber`. -/
theorem Iso.lpqNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p q : ℕ) :
    G.lpqNumber p q = H.lpqNumber p q := by simp only [lpqNumber_def, e.hasLpqSpan_iff]

/-- The edgeless graph `⊥` has $\lambda_{p,q}(\bot) = 0$. -/
@[simp]
theorem lpqNumber_bot (p q : ℕ) : (⊥ : SimpleGraph V).lpqNumber p q = 0 :=
  Nat.eq_zero_of_le_zero <| lpqNumber_le_of_hasLpqSpan ⟨fun _ ↦ 0, isLpqLabeling_bot p q _,
    fun _ ↦ le_rfl⟩

/-- On a finite simple graph, `G.lambdaNumber` is attained by an $L(2, 1)$-labeling. -/
theorem lambdaNumber_spec [Finite V] (G : SimpleGraph V) : G.HasL21Span G.lambdaNumber :=
  G.lpqNumber_spec 2 1

/-- Any $L(2, 1)$-labeling `f` bounded above by `k` yields `G.lambdaNumber ≤ k`. -/
theorem lambdaNumber_le_of_isL21Labeling {G : SimpleGraph V} {f : V → ℕ} {k : ℕ}
    (hf : G.IsL21Labeling f) (hk : ∀ v : V, f v ≤ k) : G.lambdaNumber ≤ k :=
  lpqNumber_le_of_hasLpqSpan ⟨f, hf, hk⟩

/-- On a finite graph, `G.lambdaNumber ≤ k` if and only if `G.HasL21Span k`. -/
theorem lambdaNumber_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.lambdaNumber ≤ k ↔ G.HasL21Span k := lpqNumber_le_iff

/-- Lower-bound characterization of `G.lambdaNumber` on a finite graph. -/
theorem le_lambdaNumber_iff [Finite V] {G : SimpleGraph V} {m : ℕ} :
    m ≤ G.lambdaNumber ↔ ∀ k : ℕ, G.HasL21Span k → m ≤ k := le_lpqNumber_iff

/-- On a finite graph, refuting `G.HasL21Span k` yields `k + 1 ≤ G.lambdaNumber`. -/
theorem le_lambdaNumber_of_not_hasL21Span [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.HasL21Span k) : k + 1 ≤ G.lambdaNumber := by
  by_contra hlt; exact h (lambdaNumber_le_iff.mp (by omega))

/-- Equivalence of `G.lambdaNumber` with the minimum of `labelSpan f = max f - min f` over all
$L(2, 1)$-labelings `f : V → ℕ`. -/
theorem lambdaNumber_eq_sInf_labelSpan [Finite V] (G : SimpleGraph V) :
    G.lambdaNumber = sInf (labelSpan '' {f : V → ℕ | G.IsL21Labeling f}) :=
  G.lpqNumber_eq_sInf_labelSpan 2 1

/-- Monotonicity of `lambdaNumber` with respect to spanning subgraphs `H ≤ G` on a finite vertex
type. -/
theorem lambdaNumber_le_of_le [Finite V] {G H : SimpleGraph V} (hHG : H ≤ G) :
    H.lambdaNumber ≤ G.lambdaNumber :=
  lambdaNumber_le_iff.mpr (G.lambdaNumber_spec.of_le hHG)

/-- Graph isomorphisms preserve `lambdaNumber`. -/
theorem Iso.lambdaNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.lambdaNumber = H.lambdaNumber := e.lpqNumber_eq 2 1

/-- The edgeless graph `⊥` has $\lambda(\bot) = 0$. -/
@[simp]
theorem lambdaNumber_bot : (⊥ : SimpleGraph V).lambdaNumber = 0 := lpqNumber_bot 2 1

/-- The complete graph $K_n$ on `Fin n` satisfies $\lambda(K_n) = 2(n - 1)$ for all `n : ℕ`. -/
@[simp]
theorem lambdaNumber_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).lambdaNumber = 2 * (n - 1) := by
  refine le_antisymm ?_ ?_
  · refine lambdaNumber_le_of_isL21Labeling (f := fun i : Fin n ↦ 2 * i.val) ?_
      fun i ↦ by have := i.isLt; omega
    rw [isL21Labeling_iff, isLpqLabeling_top_iff]
    intro u v hne; have := Fin.val_ne_of_ne hne; omega
  · refine le_lambdaNumber_iff.mpr fun k hk_span ↦ ?_
    obtain ⟨f, hf, hk⟩ := hasL21Span_iff_exists.mp hk_span
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let g : Fin n → Fin (k / 2 + 1) := fun i ↦ ⟨f i / 2, by have := hk i; omega⟩
      have hginj : Function.Injective g := fun i j hij ↦ by
        by_contra hne
        have h2 := hf.adj ((top_adj i j).mpr hne)
        have hdiv : f i / 2 = f j / 2 := Fin.ext_iff.mp hij
        omega
      have hcard : n ≤ k / 2 + 1 := by simpa using Fintype.card_le_of_injective g hginj
      omega

end Span

/-! ### 3. Degree Lower Bounds and the Griggs--Yeh $\Delta + 2$ Theorem -/

section GriggsYeh

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `G` has a vertex `u` of positive degree, then `G.degree u + 1 ≤ G.lambdaNumber`. -/
theorem degree_add_one_le_lambdaNumber {u : V} (hd : 1 ≤ G.degree u) :
    G.degree u + 1 ≤ G.lambdaNumber := by
  classical
  set d := G.degree u with hd_eq
  refine le_lambdaNumber_of_not_hasL21Span fun hspan ↦ ?_
  obtain ⟨f, hf, hle⟩ := hasL21Span_iff_exists.mp hspan
  let B : Finset V := insert u (G.neighborFinset u)
  have hB_card : B.card = d + 1 := by
    rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self G u),
      card_neighborFinset_eq_degree, ← hd_eq]
  have hB_ball : (B : Set V) = G.ball u 2 := by simp [B, ball_two]
  have hinj : Set.InjOn f (B : Set V) := hB_ball ▸ hf.injOn_ball_two u
  have hsub : B.image f ⊆ Finset.range (d + 1) := fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle x))
  have himg_eq : B.image f = Finset.range (d + 1) :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injOn hinj, hB_card, Finset.card_range])
  let target : ℕ := if f u = 0 then 1 else f u - 1
  have htarget_mem : target ∈ B.image f := by
    rw [himg_eq, Finset.mem_range]; have := hle u; dsimp only [target]; split_ifs <;> omega
  obtain ⟨x, hxB, hfx⟩ := Finset.mem_image.mp htarget_mem
  rcases Finset.mem_insert.mp hxB with rfl | hxu
  · dsimp only [target] at hfx; split_ifs at hfx <;> omega
  · have := hf.adj ((G.mem_neighborFinset u x).mp hxu)
    dsimp only [target] at hfx; split_ifs at hfx <;> omega

/-- Every finite graph `G` with `1 ≤ G.maxDegree` satisfies `G.maxDegree + 1 ≤ G.lambdaNumber`. -/
theorem maxDegree_add_one_le_lambdaNumber (hΔ : 1 ≤ G.maxDegree) :
    G.maxDegree + 1 ≤ G.lambdaNumber := by
  have hNE : Nonempty V := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have hzero : G.maxDegree = 0 := maxDegree_of_subsingleton G; omega
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  rw [hu] at hΔ ⊢; exact degree_add_one_le_lambdaNumber hΔ

/-- **Extremal label forced on a degree-`d` vertex under span `d + 1`** (Griggs--Yeh): if `f` is an
$L(2, 1)$-labeling of `G` with values in `{0, …, d + 1}` and `G.degree u = d`, then `f u` must be
one of the two extreme labels `0` or `d + 1`. -/
theorem IsL21Labeling.eq_zero_or_eq_of_degree_eq {f : V → ℕ} {d : ℕ} {u : V}
    (hf : G.IsL21Labeling f) (hle : ∀ x : V, f x ≤ d + 1) (hdeg : G.degree u = d) :
    f u = 0 ∨ f u = d + 1 := by
  by_contra hmid
  push Not at hmid
  have hfu_le : f u ≤ d + 1 := hle u
  let F : Finset ℕ := {f u - 1, f u, f u + 1}
  have hF_sub : F ⊆ Finset.range (d + 2) := fun y hy ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_range]; rcases hy with rfl | rfl | rfl <;> omega
  have hF_card : F.card = 3 := by
    have hne1 : f u - 1 ∉ ({f u, f u + 1} : Finset ℕ) := by simp; omega
    have hne2 : f u ∉ ({f u + 1} : Finset ℕ) := by simp
    rw [show F = insert (f u - 1) (insert (f u) {f u + 1}) from rfl,
      Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2, Finset.card_singleton]
  have hinj : Set.InjOn f (G.neighborFinset u : Set V) :=
    (hf.injOn_ball_two u).mono (by rw [coe_neighborFinset, ball_two]; exact Set.subset_insert u _)
  have himg_sub : (G.neighborFinset u).image f ⊆ Finset.range (d + 2) \ F := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_sdiff, Finset.mem_range]
    have := hf.adj ((G.mem_neighborFinset u x).mp hx)
    have := hle x
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hcard_le : d ≤ (Finset.range (d + 2) \ F).card := by
    calc d = (G.neighborFinset u).card := hdeg.symm
      _ = ((G.neighborFinset u).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (d + 2) \ F).card := Finset.card_le_card himg_sub
  rw [Finset.card_sdiff_of_subset hF_sub, Finset.card_range, hF_card] at hcard_le
  omega

/-- **Three-vertex degree-$d$ lower bound** (generalized Griggs--Yeh Lemma 1): if `u` is adjacent
to two distinct vertices `v` and `w` and all three have degree `d` in `G`, then
`d + 2 ≤ G.lambdaNumber`. -/
theorem three_degree_add_two_le_lambdaNumber {d : ℕ} {u v w : V}
    (hvw : v ≠ w) (huv : G.Adj u v) (huw : G.Adj u w)
    (hdu : G.degree u = d) (hdv : G.degree v = d) (hdw : G.degree w = d) :
    d + 2 ≤ G.lambdaNumber := by
  refine le_lambdaNumber_of_not_hasL21Span fun hspan ↦ ?_
  obtain ⟨f, hf, hle⟩ := hasL21Span_iff_exists.mp hspan
  have hu := hf.eq_zero_or_eq_of_degree_eq hle hdu
  have hv := hf.eq_zero_or_eq_of_degree_eq hle hdv
  have hw := hf.eq_zero_or_eq_of_degree_eq hle hdw
  have hfuv : f u ≠ f v := hf.ne_of_adj huv
  have hfuw : f u ≠ f w := hf.ne_of_adj huw
  have hvw_dist : G.edist v w ≤ 2 := by
    calc G.edist v w ≤ G.edist v u + G.edist u w := G.edist_triangle
      _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr huv.symm, edist_eq_one_iff_adj.mpr huw]
      _ = 2 := rfl
  have hfvw : f v ≠ f w := hf.ne_of_edist_le_two hvw hvw_dist
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> rcases hw with hw | hw <;> omega

/-- **Griggs--Yeh $\Delta + 2$ lower bound**: if `2 ≤ G.maxDegree` and `G` contains three pairwise
distinct vertices `u, v, w` of maximum degree `G.maxDegree` with `u` adjacent to both `v` and `w`,
then `G.maxDegree + 2 ≤ G.lambdaNumber`. -/
theorem maxDegree_add_two_le_lambdaNumber (hΔ : 2 ≤ G.maxDegree) {u v w : V}
    (huv_ne : u ≠ v) (huw_ne : u ≠ w) (hvw : v ≠ w)
    (hdu : G.degree u = G.maxDegree) (hdv : G.degree v = G.maxDegree)
    (hdw : G.degree w = G.maxDegree) (huv : G.Adj u v) (huw : G.Adj u w) :
    G.maxDegree + 2 ≤ G.lambdaNumber := by
  classical
  refine le_lambdaNumber_of_not_hasL21Span fun hspan ↦ ?_
  obtain ⟨f, hf, hle⟩ := hasL21Span_iff_exists.mp hspan
  let T : Finset V := {u, v, w}
  have hT_card : T.card = 3 := Finset.card_eq_three.mpr ⟨u, v, w, huv_ne, huw_ne, hvw, rfl⟩
  have hT_ball : (T : Set V) ⊆ G.ball u 2 := fun x hx ↦ by
    rw [ball_two]
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Set.mem_insert x _
    · exact Set.mem_insert_of_mem u huv
    · exact Set.mem_insert_of_mem u huw
  have hinj : Set.InjOn f (T : Set V) := (hf.injOn_ball_two u).mono hT_ball
  have himg_sub : T.image f ⊆ ({0, G.maxDegree + 1} : Finset ℕ) := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact hf.eq_zero_or_eq_of_degree_eq hle hdu
    · exact hf.eq_zero_or_eq_of_degree_eq hle hdv
    · exact hf.eq_zero_or_eq_of_degree_eq hle hdw
  have hpair_card : ({0, G.maxDegree + 1} : Finset ℕ).card = 2 :=
    Finset.card_pair (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_succ_of_le hΔ)))
  have hle_card : T.card ≤ ({0, G.maxDegree + 1} : Finset ℕ).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg_sub
  rw [hT_card, hpair_card] at hle_card
  exact absurd hle_card (by decide)

end GriggsYeh

/-! ### 4. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Exact $\lambda$-number of the $4$-cycle: $\lambda(C_4) = 4 = \Delta(C_4) + 2$, witnessing that
`maxDegree_add_two_le_lambdaNumber` is attained. -/
theorem lambdaNumber_cycleGraph_four : (cycleGraph 4).lambdaNumber = 4 := by
  refine le_antisymm ?_ ?_
  · refine lambdaNumber_le_of_isL21Labeling (f := ![0, 3, 1, 4])
      (IsL21Labeling.of_injective (fun i j hij ↦ ?_) (fun i j hadj ↦ ?_))
      (fun i ↦ by fin_cases i <;> decide)
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> fin_cases j <;> revert hadj <;> decide
  · have hdeg : ∀ x : Fin 4, (cycleGraph 4).degree x = 2 :=
      fun x ↦ cycleGraph_degree_three_le (n := 1) (v := x)
    have hmax : (cycleGraph 4).maxDegree = 2 :=
      le_antisymm (maxDegree_le_of_forall_degree_le _ 2 fun x ↦ (hdeg x).le)
        ((hdeg 0) ▸ (cycleGraph 4).degree_le_maxDegree 0)
    have hle := maxDegree_add_two_le_lambdaNumber (G := cycleGraph 4)
      (by omega) (u := 1) (v := 0) (w := 2) (by decide) (by decide) (by decide)
      ((hdeg 1).trans hmax.symm) ((hdeg 0).trans hmax.symm) ((hdeg 2).trans hmax.symm)
      (by decide) (by decide)
    omega

/-- Exact $\lambda$-number of the $2$-vertex path: $\lambda(P_2) = 2$. -/
theorem lambdaNumber_pathGraph_two : (pathGraph 2).lambdaNumber = 2 := by
  rw [pathGraph_two_eq_top, lambdaNumber_top_fin]

/-- Exact $\lambda$-number of the $3$-vertex path: $\lambda(P_3) = 3 < \Delta(P_3) + 2 = 4$
($P_3$ has only one vertex of maximum degree $\Delta = 2$). -/
theorem lambdaNumber_pathGraph_three : (pathGraph 3).lambdaNumber = 3 := by
  refine le_antisymm ?_ ?_
  · refine lambdaNumber_le_of_isL21Labeling (f := ![1, 3, 0])
      (IsL21Labeling.of_injective (fun i j hij ↦ ?_) (fun i j hadj ↦ ?_))
      (fun i ↦ by fin_cases i <;> decide)
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> fin_cases j <;> revert hadj <;> decide
  · have hdeg1 : (pathGraph 3).degree 1 = 2 := by decide
    have hle := degree_add_one_le_lambdaNumber (G := pathGraph 3) (u := 1) (by decide)
    omega

/-- Exact $\lambda$-number of the $4$-vertex path: $\lambda(P_4) = 3 < \Delta(P_4) + 2 = 4$
($P_4$ has two adjacent vertices of maximum degree $\Delta = 2$, demonstrating that three
degree-$\Delta$ vertices in `three_degree_add_two_le_lambdaNumber` are necessary). -/
theorem lambdaNumber_pathGraph_four : (pathGraph 4).lambdaNumber = 3 := by
  refine le_antisymm ?_ ?_
  · refine lambdaNumber_le_of_isL21Labeling (f := ![1, 3, 0, 2])
      (IsL21Labeling.of_injective (fun i j hij ↦ ?_) (fun i j hadj ↦ ?_))
      (fun i ↦ by fin_cases i <;> decide)
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> fin_cases j <;> revert hadj <;> decide
  · have hdeg1 : (pathGraph 4).degree 1 = 2 := by decide
    have hle := degree_add_one_le_lambdaNumber (G := pathGraph 4) (u := 1) (by decide)
    omega

/-- Exact $\lambda$-number of the $5$-vertex path: $\lambda(P_5) = 4 = \Delta(P_5) + 2$
(as soon as a third degree-$2$ vertex appears on $P_5$, `three_degree_add_two_le_lambdaNumber`
forces $\lambda(P_5) \ge 4$). -/
theorem lambdaNumber_pathGraph_five : (pathGraph 5).lambdaNumber = 4 := by
  refine le_antisymm ?_ ?_
  · refine lambdaNumber_le_of_isL21Labeling (f := ![0, 3, 1, 4, 0]) ?_
      (fun i ↦ by fin_cases i <;> decide)
    rw [isL21Labeling_iff_edist]
    refine ⟨fun i j hadj ↦ ?_, fun i j hd ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert hadj <;> decide
    · have hne : i ≠ j := (edist_eq_two_iff.mp hd).1
      obtain ⟨k, hk⟩ := (edist_eq_two_iff.mp hd).2.2
      rw [mem_commonNeighbors] at hk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> revert hne hk <;> decide
  · exact three_degree_add_two_le_lambdaNumber (G := pathGraph 5) (d := 2)
      (u := 2) (v := 1) (w := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- **Sharpness of `q ≤ p` in `IsLpqLabeling.of_le`**: for `(p, q) = (1, 2)`, the labeling
`![0, 2, 1]` on `Fin 3` is an $L(1, 2)$-labeling of `⊤ : SimpleGraph (Fin 3)` (which has no
distance-`2` pairs), yet fails to be an $L(1, 2)$-labeling of the spanning subgraph `pathGraph 3`
(where `edist 0 2 = 2` while `|0 - 1| = 1 < 2`). -/
theorem not_isLpqLabeling_of_le_sharpness :
    ∃ (H G : SimpleGraph (Fin 3)) (f : Fin 3 → ℕ),
      H ≤ G ∧ G.IsLpqLabeling 1 2 f ∧ ¬ H.IsLpqLabeling 1 2 f := by
  refine ⟨pathGraph 3, ⊤, ![0, 2, 1], le_top, ?_, ?_⟩
  · rw [isLpqLabeling_top_iff]; intro i j hne
    fin_cases i <;> fin_cases j <;> revert hne <;> decide
  · intro hf
    have hed : (pathGraph 3).edist 0 2 = 2 :=
      edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by rw [mem_commonNeighbors]; decide⟩⟩
    have hle := hf.of_edist_eq_two hed
    revert hle; decide

end Witnesses

end SimpleGraph
