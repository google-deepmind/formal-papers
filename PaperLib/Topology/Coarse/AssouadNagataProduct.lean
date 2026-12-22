module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.WordMetric
public import PaperLib.Topology.Coarse.AssouadNagataDimension

/-!
# Assouad--Nagata Dimension of Metric Trees, Finite Products, and Uniformly Discrete Spaces

This module proves three structural theorems for Assouad--Nagata dimension
(`Metric.assouadNagataDim`) and asymptotic Assouad--Nagata dimension
(`Metric.asymptoticAssouadNagataDim`) on pseudometric spaces:

1. **Metric trees have Assouad--Nagata dimension at most $1$**: every metric tree
   (`Metric.IsRealTree`) admits an explicit $2$-coloring at every scale $s > 0$ with diameter bound
   $5 s$ obtained by partitioning radial annuli of width $2 s$ into Gromov-product equivalence
   classes, yielding `dim_AN T ≤ 1` and `asdim_AN T ≤ 1`.
2. **General finite product permanence**: the Cartesian product of metric colorings shows that
   `HasAssouadNagataDimLE m X` and `HasAssouadNagataDimLE n Y` imply
   `HasAssouadNagataDimLE ((m + 1) * (n + 1) - 1) (X × Y)`, and analogously for
   `HasAsymptoticAssouadNagataDimLE` and arbitrary finite $\ell^\infty$ products `∀ i : ι, X i`
   with bound `(∏ i, (n i + 1)) - 1`. Combining this with the metric-tree bound yields
   `HasAsymptoticAssouadNagataDimLE (2 ^ m - 1) X` (hence `asdim_AN X < ⊤`) for every space
   admitting a rank-$m$ metric-tree-product embedding (`Metric.AdmitsTreeProductEmbedding m X`).
3. **Uniformly discrete spaces satisfy `dim_AN = asdim_AN`**: we introduce the space-level
   uniform discreteness predicate `Metric.IsUniformlyDiscreteSpace` (distinct from the subset-level
   `Metric.IsUniformlyDiscrete`), prove that uniformly discrete spaces satisfy
   `HasAssouadNagataDimLE n X ↔ HasAsymptoticAssouadNagataDimLE n X` and
   `assouadNagataDim X = asymptoticAssouadNagataDim X`, and establish uniform discreteness with
   separation $\delta = 1$ for group word metric spaces (`Group.wordMetricSpace`) and shortest-walk
   vertex metric spaces of connected simple graphs (`SimpleGraph.Connected.metricSpace`).

We conclude with concrete `[Nontrivial]` witnesses: `assouadNagataDim (StarTree (Fin 3)) = 1`,
`asymptoticAssouadNagataDim (ℝ × ℝ) < ⊤`, `IsUniformlyDiscreteSpace ℤ`, and
`¬ IsUniformlyDiscreteSpace ℝ`.

## Main declarations

- `Metric.IsRealTree.hasAssouadNagataDimLE_one`, `Metric.IsRealTree.assouadNagataDim_le_one`,
  `Metric.IsRealTree.hasAsymptoticAssouadNagataDimLE_one`,
  `Metric.IsRealTree.asymptoticAssouadNagataDim_le_one`.
- `Metric.HasMetricColoring.prod`, `Metric.hasMetricColoring_pi`,
  `Metric.HasAssouadNagataDimLE.prod`, `Metric.HasAsymptoticAssouadNagataDimLE.prod`,
  `Metric.assouadNagataDim_prod_lt_top`, `Metric.asymptoticAssouadNagataDim_prod_lt_top`,
  `Metric.hasAssouadNagataDimLE_pi`, `Metric.hasAsymptoticAssouadNagataDimLE_pi`,
  `Metric.assouadNagataDim_pi_lt_top`, `Metric.asymptoticAssouadNagataDim_pi_lt_top`,
  `Metric.AdmitsTreeProductEmbedding.hasAsymptoticAssouadNagataDimLE`,
  `Metric.AdmitsTreeProductEmbedding.asymptoticAssouadNagataDim_lt_top`.
- `Metric.IsUniformlyDiscreteSpace`, `Metric.isUniformlyDiscreteSpace_def`,
  `Metric.isUniformlyDiscreteSpace_iff`, `Isometry.isUniformlyDiscreteSpace`,
  `IsometryEquiv.isUniformlyDiscreteSpace_iff`, `Metric.IsUniformlyDiscreteSpace.subtype`,
  `Metric.IsUniformlyDiscreteSpace.hasAssouadNagataDimLE_iff_hasAsymptoticAssouadNagataDimLE`,
  `Metric.IsUniformlyDiscreteSpace.assouadNagataDim_eq_asymptoticAssouadNagataDim`,
  `Group.isUniformlyDiscreteSpace_wordMetricSpace`,
  `SimpleGraph.Connected.isUniformlyDiscreteSpace_metricSpace`.
- `Metric.assouadNagataDim_starTree_fin_three`,
  `Metric.asymptoticAssouadNagataDim_prod_real_lt_top`,
  `Metric.isUniformlyDiscreteSpace_int`, `Metric.not_isUniformlyDiscreteSpace_real`.
-/

@[expose] public section

open Set

namespace Metric

/-! ### 1. Metric Trees Have Assouad--Nagata Dimension at Most One -/

section RealTreeDimension

/-- Every metric tree (`Metric.IsRealTree`) has Assouad--Nagata dimension at most `1`, witnessed
explicitly by a `2`-coloring of diameter bound `5 * s` at every scale `s > 0`. -/
theorem IsRealTree.hasAssouadNagataDimLE_one (T : Type*) [MetricSpace T] [IsRealTree T] :
    HasAssouadNagataDimLE 1 T := by
  by_cases hne : Nonempty T
  · obtain ⟨o⟩ := hne
    refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨5, by norm_num, fun s hs ↦ ?_⟩
    set r : ℝ := 2 * s
    have hr : 0 < r := by positivity
    let base : Fin 2 → ℕ → ℝ := fun c k ↦ (2 * (k : ℝ) + (c.val : ℝ)) * r
    let ann : Fin 2 → ℕ → Set T := fun c k ↦
      {x : T | base c k ≤ dist o x ∧ dist o x < base c k + r}
    let cell : Fin 2 → ℕ → T → Set T := fun c k a ↦
      {y : T | y ∈ ann c k ∧ base c k - s / 2 ≤ gromovProduct o a y}
    let 𝒰 : Fin 2 → Set (Set T) := fun c ↦
      {U : Set T | ∃ k : ℕ, ∃ a ∈ ann c k, U = cell c k a}
    have hcell_eq : ∀ {c : Fin 2} {k : ℕ} {a₁ a₂ : T},
        base c k - s / 2 ≤ gromovProduct o a₁ a₂ → cell c k a₁ = cell c k a₂ := by
      intro c k a₁ a₂ hgp
      ext y
      refine ⟨fun ⟨hy, h1⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, h2⟩ ↦ ⟨hy, ?_⟩⟩
      · exact (le_min (by rwa [gromovProduct_comm]) h1).trans
          (IsRealTree.min_le_gromovProduct o a₂ a₁ y)
      · exact (le_min hgp h2).trans (IsRealTree.min_le_gromovProduct o a₁ a₂ y)
    refine ⟨𝒰, ?_, ?_, ?_⟩
    · rintro c _ ⟨k, a, _, rfl⟩ x ⟨hx, hax⟩ y ⟨hy, hay⟩
      have hxy_gp : base c k - s / 2 ≤ gromovProduct o x y :=
        (le_min (by rwa [gromovProduct_comm]) hay).trans (IsRealTree.min_le_gromovProduct o x a y)
      have hgp_eq := gromovProduct_eq o x y
      linarith [hx.2, hy.2]
    · rintro c _ ⟨k₁, a₁, _, rfl⟩ _ ⟨k₂, a₂, _, rfl⟩ hneU x ⟨hx, hax⟩ y ⟨hy, hay⟩
      by_cases hk : k₁ = k₂
      · subst hk
        have ha_lt : gromovProduct o a₁ a₂ < base c k₁ - s / 2 :=
          lt_of_not_ge fun hge ↦ hneU (hcell_eq hge)
        have hxy_lt : gromovProduct o x y < base c k₁ - s / 2 := by
          by_contra hnot
          have hge : base c k₁ - s / 2 ≤ gromovProduct o x y := not_lt.mp hnot
          have ha₁y : base c k₁ - s / 2 ≤ gromovProduct o a₁ y :=
            (le_min hax hge).trans (IsRealTree.min_le_gromovProduct o a₁ x y)
          have ha₁a₂ : base c k₁ - s / 2 ≤ gromovProduct o a₁ a₂ :=
            (le_min ha₁y (by rwa [gromovProduct_comm])).trans
              (IsRealTree.min_le_gromovProduct o a₁ y a₂)
          linarith
        have hgp_eq := gromovProduct_eq o x y
        linarith [hx.1, hy.1]
      · rcases lt_or_gt_of_ne hk with hlt | hgt
        · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have htri : dist o y ≤ dist o x + dist x y := dist_triangle o x y
          have hbase : base c k₁ + 2 * r ≤ base c k₂ := by
            dsimp only [base]; nlinarith
          linarith [hx.2, hy.1]
        · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have htri : dist o x ≤ dist o y + dist x y := by
            rw [dist_comm x y]; exact dist_triangle o y x
          have hbase : base c k₂ + 2 * r ≤ base c k₁ := by
            dsimp only [base]; nlinarith
          linarith [hx.1, hy.2]
    · intro x
      let m : ℕ := ⌊dist o x / r⌋₊
      let k : ℕ := m / 2
      let c : Fin 2 := ⟨m % 2, Nat.mod_lt m zero_lt_two⟩
      have hm_eq : (m : ℝ) = 2 * (k : ℝ) + (c.val : ℝ) := by
        have hdiv : 2 * k + c.val = m := Nat.div_add_mod m 2
        exact_mod_cast hdiv.symm
      have hm₁ : (m : ℝ) * r ≤ dist o x :=
        (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg dist_nonneg hr.le))
      have hm₂ : dist o x < ((m : ℝ) + 1) * r :=
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (dist o x / r))
      rw [hm_eq] at hm₁ hm₂
      have hx_ann : x ∈ ann c k := by
        refine ⟨?_, ?_⟩
        · dsimp only [base]; linarith
        · dsimp only [base]; linarith
      have hx_self : x ∈ cell c k x := by
        refine ⟨hx_ann, ?_⟩
        have hgp : gromovProduct o x x = dist o x := by
          rw [gromovProduct_eq, dist_self]; ring
        linarith [hx_ann.1]
      exact ⟨cell c k x, mem_iUnion.mpr ⟨c, k, x, hx_ann, rfl⟩, hx_self⟩
  · have : Subsingleton T := ⟨fun x ↦ (hne ⟨x⟩).elim⟩
    exact (hasAssouadNagataDimLE_zero_of_subsingleton (X := T)).mono (Nat.zero_le 1)

/-- Every metric tree satisfies `assouadNagataDim T ≤ 1`. -/
theorem IsRealTree.assouadNagataDim_le_one (T : Type*) [MetricSpace T] [IsRealTree T] :
    assouadNagataDim T ≤ 1 :=
  assouadNagataDim_le_natCast_iff.mpr (IsRealTree.hasAssouadNagataDimLE_one T)

/-- Every metric tree satisfies `HasAsymptoticAssouadNagataDimLE 1 T`. -/
theorem IsRealTree.hasAsymptoticAssouadNagataDimLE_one (T : Type*) [MetricSpace T] [IsRealTree T] :
    HasAsymptoticAssouadNagataDimLE 1 T :=
  (IsRealTree.hasAssouadNagataDimLE_one T).hasAsymptoticAssouadNagataDimLE

/-- Every metric tree satisfies `asymptoticAssouadNagataDim T ≤ 1`. -/
theorem IsRealTree.asymptoticAssouadNagataDim_le_one (T : Type*) [MetricSpace T] [IsRealTree T] :
    asymptoticAssouadNagataDim T ≤ 1 :=
  asymptoticAssouadNagataDim_le_natCast_iff.mpr
    (IsRealTree.hasAsymptoticAssouadNagataDimLE_one T)

end RealTreeDimension

/-! ### 2. General Finite Product Permanence and Tree-Product Corollaries -/

section ProductPermanence

/-- The Cartesian product of an `(m + 1)`-metric coloring at scale `s` and diameter `D₁` on `X`
with an `(n + 1)`-metric coloring at scale `s` and diameter `D₂` on `Y` is an
`((m + 1) * (n + 1))`-metric coloring at scale `s` and diameter `max D₁ D₂` on `X × Y`. -/
theorem HasMetricColoring.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s D₁ D₂ : ℝ} {m n : ℕ} {𝒰 : Fin (m + 1) → Set (Set X)} {𝒱 : Fin (n + 1) → Set (Set Y)}
    (hX : HasMetricColoring s D₁ m 𝒰) (hY : HasMetricColoring s D₂ n 𝒱) :
    ∃ 𝒲 : Fin (((m + 1) * (n + 1) - 1) + 1) → Set (Set (X × Y)),
      HasMetricColoring s (max D₁ D₂) ((m + 1) * (n + 1) - 1) 𝒲 := by
  have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  let e : Fin (((m + 1) * (n + 1) - 1) + 1) ≃ Fin (m + 1) × Fin (n + 1) :=
    (finCongr (Nat.sub_add_cancel hpos)).trans finProdFinEquiv.symm
  let 𝒲 : Fin (((m + 1) * (n + 1) - 1) + 1) → Set (Set (X × Y)) := fun k ↦
    {W : Set (X × Y) | ∃ U ∈ 𝒰 (e k).1, ∃ V ∈ 𝒱 (e k).2, U.Nonempty ∧ V.Nonempty ∧ W = U ×ˢ V}
  refine ⟨𝒲, ?_, ?_, ?_⟩
  · rintro k _ ⟨U, hU, V, hV, -, -, rfl⟩ p hp q hq
    rw [Prod.dist_eq]
    exact max_le_max (hX.1 (e k).1 U hU p.1 hp.1 q.1 hq.1) (hY.1 (e k).2 V hV p.2 hp.2 q.2 hq.2)
  · rintro k _ ⟨U₁, hU₁, V₁, hV₁, -, -, rfl⟩ _ ⟨U₂, hU₂, V₂, hV₂, -, -, rfl⟩ hne p hp q hq
    rw [Prod.dist_eq]
    rcases not_and_or.mp (fun h : U₁ = U₂ ∧ V₁ = V₂ ↦ hne (h.1 ▸ h.2 ▸ rfl)) with hU | hV
    · exact (hX.2.1 (e k).1 hU₁ hU₂ hU p.1 hp.1 q.1 hq.1).trans_le (le_max_left _ _)
    · exact (hY.2.1 (e k).2 hV₁ hV₂ hV p.2 hp.2 q.2 hq.2).trans_le (le_max_right _ _)
  · rintro ⟨x, y⟩
    obtain ⟨U, hU, hxU⟩ := hX.2.2 x
    obtain ⟨i, hUi⟩ := mem_iUnion.mp hU
    obtain ⟨V, hV, hyV⟩ := hY.2.2 y
    obtain ⟨j, hVj⟩ := mem_iUnion.mp hV
    refine ⟨U ×ˢ V, mem_iUnion.mpr ⟨e.symm (i, j), ?_⟩, hxU, hyV⟩
    refine ⟨U, ?_, V, ?_, ⟨x, hxU⟩, ⟨y, hyV⟩, rfl⟩
    · simpa [e] using hUi
    · simpa [e] using hVj

/-- Binary product permanence for `HasAssouadNagataDimLE`: if `X` has dimension `≤ m` and `Y` has
dimension `≤ n`, then `X × Y` has Assouad--Nagata dimension at most `(m + 1) * (n + 1) - 1`. -/
theorem HasAssouadNagataDimLE.prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {m n : ℕ} (hX : HasAssouadNagataDimLE m X) (hY : HasAssouadNagataDimLE n Y) :
    HasAssouadNagataDimLE ((m + 1) * (n + 1) - 1) (X × Y) := by
  obtain ⟨c₁, hc₁, hcovX⟩ := hasAssouadNagataDimLE_iff_coloring.mp hX
  obtain ⟨c₂, _, hcovY⟩ := hasAssouadNagataDimLE_iff_coloring.mp hY
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨max c₁ c₂, lt_max_of_lt_left hc₁, fun s hs ↦ ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := hcovX s hs
  obtain ⟨𝒱, h𝒱⟩ := hcovY s hs
  obtain ⟨𝒲, h𝒲⟩ := h𝒰.prod h𝒱
  exact ⟨𝒲, h𝒲.mono_bound (max_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le))⟩

/-- Binary product permanence for `HasAsymptoticAssouadNagataDimLE`: if `X` has dimension `≤ m`
and `Y` has dimension `≤ n`, then `X × Y` has asymptotic Assouad--Nagata dimension at most
`(m + 1) * (n + 1) - 1`. -/
theorem HasAsymptoticAssouadNagataDimLE.prod {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {m n : ℕ} (hX : HasAsymptoticAssouadNagataDimLE m X)
    (hY : HasAsymptoticAssouadNagataDimLE n Y) :
    HasAsymptoticAssouadNagataDimLE ((m + 1) * (n + 1) - 1) (X × Y) := by
  obtain ⟨c₁, b₁, hc₁, hb₁, hcovX⟩ := hasAsymptoticAssouadNagataDimLE_iff_coloring.mp hX
  obtain ⟨c₂, b₂, _, _, hcovY⟩ := hasAsymptoticAssouadNagataDimLE_iff_coloring.mp hY
  refine hasAsymptoticAssouadNagataDimLE_iff_coloring.mpr
    ⟨max c₁ c₂, max b₁ b₂, lt_max_of_lt_left hc₁, le_max_of_le_left hb₁, fun s hs ↦ ?_⟩
  obtain ⟨𝒰, h𝒰⟩ := hcovX s hs
  obtain ⟨𝒱, h𝒱⟩ := hcovY s hs
  obtain ⟨𝒲, h𝒲⟩ := h𝒰.prod h𝒱
  exact ⟨𝒲, h𝒲.mono_bound (max_le
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le) (le_max_left _ _))
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) (le_max_right _ _)))⟩

/-- Finite Assouad--Nagata dimension is preserved under binary products. -/
theorem assouadNagataDim_prod_lt_top {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hX : assouadNagataDim X < ⊤) (hY : assouadNagataDim Y < ⊤) :
    assouadNagataDim (X × Y) < ⊤ := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hX.ne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hY.ne
  have hXm : HasAssouadNagataDimLE m X := assouadNagataDim_le_natCast_iff.mp (hm ▸ le_rfl)
  have hYn : HasAssouadNagataDimLE n Y := assouadNagataDim_le_natCast_iff.mp (hn ▸ le_rfl)
  exact (assouadNagataDim_le_natCast_iff.mpr (hXm.prod hYn)).trans_lt (WithTop.coe_lt_top _)

/-- Finite asymptotic Assouad--Nagata dimension is preserved under binary products. -/
theorem asymptoticAssouadNagataDim_prod_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (hX : asymptoticAssouadNagataDim X < ⊤)
    (hY : asymptoticAssouadNagataDim Y < ⊤) :
    asymptoticAssouadNagataDim (X × Y) < ⊤ := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hX.ne
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hY.ne
  have hXm : HasAsymptoticAssouadNagataDimLE m X :=
    asymptoticAssouadNagataDim_le_natCast_iff.mp (hm ▸ le_rfl)
  have hYn : HasAsymptoticAssouadNagataDimLE n Y :=
    asymptoticAssouadNagataDim_le_natCast_iff.mp (hn ▸ le_rfl)
  exact (asymptoticAssouadNagataDim_le_natCast_iff.mpr (hXm.prod hYn)).trans_lt
    (WithTop.coe_lt_top _)

/-- The finite $\ell^\infty$ product of `(n i + 1)`-metric colorings at scale `s` and uniform
nonnegative diameter bound `D` is a `(∏ i, (n i + 1))`-metric coloring at scale `s` and diameter
bound `D`. -/
theorem hasMetricColoring_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {s D : ℝ} (hD : 0 ≤ D) {n : ι → ℕ}
    {𝒰 : ∀ i, Fin (n i + 1) → Set (Set (X i))}
    (h𝒰 : ∀ i, HasMetricColoring s D (n i) (𝒰 i)) :
    ∃ 𝒲 : Fin (((∏ i : ι, (n i + 1)) - 1) + 1) → Set (Set (∀ i : ι, X i)),
      HasMetricColoring s D ((∏ i : ι, (n i + 1)) - 1) 𝒲 := by
  classical
  have hpos : 1 ≤ ∏ i : ι, (n i + 1) := Finset.one_le_prod fun i _ ↦ Nat.succ_pos (n i)
  have hcard : Fintype.card (∀ i : ι, Fin (n i + 1)) = ((∏ i : ι, (n i + 1)) - 1) + 1 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Nat.sub_add_cancel hpos).symm
  let e : Fin (((∏ i : ι, (n i + 1)) - 1) + 1) ≃ (∀ i : ι, Fin (n i + 1)) :=
    (Fintype.equivFinOfCardEq hcard).symm
  let 𝒲 : Fin (((∏ i : ι, (n i + 1)) - 1) + 1) → Set (Set (∀ i : ι, X i)) := fun k ↦
    {W : Set (∀ i : ι, X i) |
      ∃ U : ∀ i : ι, Set (X i), (∀ i, U i ∈ 𝒰 i (e k i)) ∧ W = Set.univ.pi U}
  refine ⟨𝒲, ?_, ?_, ?_⟩
  · rintro k _ ⟨U, hU, rfl⟩ x hx y hy
    exact (dist_pi_le_iff hD).mpr fun i ↦
      (h𝒰 i).1 (e k i) (U i) (hU i) (x i) (hx i trivial) (y i) (hy i trivial)
  · rintro k _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne x hx y hy
    have hUne : U₁ ≠ U₂ := fun h ↦ hne (h ▸ rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hUne
    exact ((h𝒰 i).2.1 (e k i) (hU₁ i) (hU₂ i) hi (x i) (hx i trivial) (y i) (hy i trivial)).trans_le
      (dist_le_pi_dist x y i)
  · intro x
    have hcov : ∀ i : ι, ∃ j : Fin (n i + 1), ∃ U ∈ 𝒰 i j, x i ∈ U := fun i ↦ by
      obtain ⟨U, hU, hxU⟩ := (h𝒰 i).2.2 (x i)
      obtain ⟨j, hUj⟩ := mem_iUnion.mp hU
      exact ⟨j, U, hUj, hxU⟩
    choose c U hU hxU using hcov
    refine ⟨Set.univ.pi U, mem_iUnion.mpr ⟨e.symm c, U, fun i ↦ ?_, rfl⟩, fun i _ ↦ hxU i⟩
    simpa only [Equiv.apply_symm_apply] using hU i

/-- Finite product permanence for `HasAssouadNagataDimLE` on $\ell^\infty$ `Pi` spaces. -/
theorem hasAssouadNagataDimLE_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {n : ι → ℕ}
    (hX : ∀ i : ι, HasAssouadNagataDimLE (n i) (X i)) :
    HasAssouadNagataDimLE ((∏ i : ι, (n i + 1)) - 1) (∀ i : ι, X i) := by
  classical
  have hcol : ∀ i : ι, ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s →
      ∃ 𝒰 : Fin (n i + 1) → Set (Set (X i)), HasMetricColoring s (c * s) (n i) 𝒰 :=
    fun i ↦ hasAssouadNagataDimLE_iff_coloring.mp (hX i)
  choose c hc hcov using hcol
  let S : Finset ℝ := insert 1 (Finset.univ.image c)
  let C : ℝ := S.max' (Finset.insert_nonempty _ _)
  have hC : 0 < C := zero_lt_one.trans_le (S.le_max' 1 (Finset.mem_insert_self _ _))
  have hcC : ∀ i : ι, c i ≤ C := fun i ↦
    S.le_max' (c i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  refine hasAssouadNagataDimLE_iff_coloring.mpr ⟨C, hC, fun s hs ↦ ?_⟩
  choose 𝒰 h𝒰 using fun i ↦ hcov i s hs
  exact hasMetricColoring_pi (by positivity) fun i ↦
    (h𝒰 i).mono_bound (mul_le_mul_of_nonneg_right (hcC i) hs.le)

/-- Finite product permanence for `HasAsymptoticAssouadNagataDimLE` on $\ell^\infty$ `Pi` spaces. -/
theorem hasAsymptoticAssouadNagataDimLE_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] {n : ι → ℕ}
    (hX : ∀ i : ι, HasAsymptoticAssouadNagataDimLE (n i) (X i)) :
    HasAsymptoticAssouadNagataDimLE ((∏ i : ι, (n i + 1)) - 1) (∀ i : ι, X i) := by
  classical
  have hcol : ∀ i : ι, ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ s : ℝ, 0 < s →
      ∃ 𝒰 : Fin (n i + 1) → Set (Set (X i)), HasMetricColoring s (c * s + b) (n i) 𝒰 :=
    fun i ↦ hasAsymptoticAssouadNagataDimLE_iff_coloring.mp (hX i)
  choose c b hc hb hcov using hcol
  let Sc : Finset ℝ := insert 1 (Finset.univ.image c)
  let Sb : Finset ℝ := insert 0 (Finset.univ.image b)
  let C : ℝ := Sc.max' (Finset.insert_nonempty _ _)
  let B : ℝ := Sb.max' (Finset.insert_nonempty _ _)
  have hC : 0 < C := zero_lt_one.trans_le (Sc.le_max' 1 (Finset.mem_insert_self _ _))
  have hB : 0 ≤ B := Sb.le_max' 0 (Finset.mem_insert_self _ _)
  have hcC : ∀ i : ι, c i ≤ C := fun i ↦
    Sc.le_max' (c i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hbB : ∀ i : ι, b i ≤ B := fun i ↦
    Sb.le_max' (b i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  refine hasAsymptoticAssouadNagataDimLE_iff_coloring.mpr ⟨C, B, hC, hB, fun s hs ↦ ?_⟩
  choose 𝒰 h𝒰 using fun i ↦ hcov i s hs
  exact hasMetricColoring_pi (by positivity) fun i ↦
    (h𝒰 i).mono_bound (add_le_add (mul_le_mul_of_nonneg_right (hcC i) hs.le) (hbB i))

/-- Finite Assouad--Nagata dimension is preserved under finite $\ell^\infty$ `Pi` products. -/
theorem assouadNagataDim_pi_lt_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (hX : ∀ i : ι, assouadNagataDim (X i) < ⊤) :
    assouadNagataDim (∀ i : ι, X i) < ⊤ := by
  have hle : ∀ i : ι, ∃ n : ℕ, HasAssouadNagataDimLE n (X i) := fun i ↦ by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hX i).ne
    exact ⟨n, assouadNagataDim_le_natCast_iff.mp (hn ▸ le_rfl)⟩
  choose n hn using hle
  exact (assouadNagataDim_le_natCast_iff.mpr (hasAssouadNagataDimLE_pi hn)).trans_lt
    (WithTop.coe_lt_top _)

/-- Finite asymptotic Assouad--Nagata dimension is preserved under finite $\ell^\infty$ `Pi`
products. -/
theorem asymptoticAssouadNagataDim_pi_lt_top {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] (hX : ∀ i : ι, asymptoticAssouadNagataDim (X i) < ⊤) :
    asymptoticAssouadNagataDim (∀ i : ι, X i) < ⊤ := by
  have hle : ∀ i : ι, ∃ n : ℕ, HasAsymptoticAssouadNagataDimLE n (X i) := fun i ↦ by
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hX i).ne
    exact ⟨n, asymptoticAssouadNagataDim_le_natCast_iff.mp (hn ▸ le_rfl)⟩
  choose n hn using hle
  exact (asymptoticAssouadNagataDim_le_natCast_iff.mpr
    (hasAsymptoticAssouadNagataDimLE_pi hn)).trans_lt (WithTop.coe_lt_top _)

/-- Every pseudometric space admitting a rank-$m$ metric-tree-product embedding has asymptotic
Assouad--Nagata dimension at most `2 ^ m - 1`. -/
theorem AdmitsTreeProductEmbedding.hasAsymptoticAssouadNagataDimLE {m : ℕ} {X : Type*}
    [PseudoMetricSpace X] (h : AdmitsTreeProductEmbedding m X) :
    HasAsymptoticAssouadNagataDimLE (2 ^ m - 1) X := by
  obtain ⟨L, C, T, instT, _, htree, f, hf⟩ := h
  let _ : ∀ j, MetricSpace (T j) := instT
  have _ : ∀ j, IsRealTree (T j) := htree
  have hpi : HasAsymptoticAssouadNagataDimLE ((∏ _j : Fin m, (1 + 1)) - 1) (∀ j : Fin m, T j) :=
    hasAsymptoticAssouadNagataDimLE_pi fun j ↦ IsRealTree.hasAsymptoticAssouadNagataDimLE_one (T j)
  have hprod : (∏ _j : Fin m, (1 + 1)) = 2 ^ m := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hpi
  exact hf.hasAsymptoticAssouadNagataDimLE hpi

/-- Every pseudometric space admitting a finite metric-tree-product embedding has finite
asymptotic Assouad--Nagata dimension (`asymptoticAssouadNagataDim X < ⊤`). -/
theorem AdmitsTreeProductEmbedding.asymptoticAssouadNagataDim_lt_top {m : ℕ} {X : Type*}
    [PseudoMetricSpace X] (h : AdmitsTreeProductEmbedding m X) :
    asymptoticAssouadNagataDim X < ⊤ :=
  (asymptoticAssouadNagataDim_le_natCast_iff.mpr h.hasAsymptoticAssouadNagataDimLE).trans_lt
    (WithTop.coe_lt_top _)

end ProductPermanence

/-! ### 3. Uniformly Discrete Spaces: `dim_AN = asdim_AN` -/

section UniformlyDiscreteSpace

/-- A pseudometric space `X` is **uniformly discrete** if there exists `δ > 0` such that every
pair of distinct points `x, y : X` satisfies `δ ≤ dist x y`. -/
def IsUniformlyDiscreteSpace (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y

/-- Definitional unfolding of `Metric.IsUniformlyDiscreteSpace`. -/
theorem isUniformlyDiscreteSpace_def (X : Type*) [PseudoMetricSpace X] :
    IsUniformlyDiscreteSpace X = ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y := rfl

/-- Characterization of `Metric.IsUniformlyDiscreteSpace`. -/
@[simp, grind =]
theorem isUniformlyDiscreteSpace_iff {X : Type*} [PseudoMetricSpace X] :
    IsUniformlyDiscreteSpace X ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x y : X, x ≠ y → δ ≤ dist x y := Iff.rfl

/-- Pulling back uniform discreteness along an isometry from a metric space. -/
theorem _root_.Isometry.isUniformlyDiscreteSpace {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hY : IsUniformlyDiscreteSpace Y) :
    IsUniformlyDiscreteSpace X :=
  let ⟨δ, hδ, hsep⟩ := hY
  ⟨δ, hδ, fun x y hxy ↦ hf.dist_eq x y ▸ hsep (f x) (f y) (hf.injective.ne hxy)⟩

/-- Isometric equivalences preserve uniform discreteness. -/
theorem _root_.IsometryEquiv.isUniformlyDiscreteSpace_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsUniformlyDiscreteSpace X ↔ IsUniformlyDiscreteSpace Y :=
  ⟨fun ⟨δ, hδ, hsep⟩ ↦
      ⟨δ, hδ, fun x y hxy ↦ e.symm.isometry.dist_eq x y ▸ hsep _ _ (e.symm.injective.ne hxy)⟩,
    fun ⟨δ, hδ, hsep⟩ ↦
      ⟨δ, hδ, fun x y hxy ↦ e.isometry.dist_eq x y ▸ hsep _ _ (e.injective.ne hxy)⟩⟩

/-- Subspaces of uniformly discrete pseudometric spaces are uniformly discrete. -/
theorem IsUniformlyDiscreteSpace.subtype {X : Type*} [PseudoMetricSpace X]
    (hX : IsUniformlyDiscreteSpace X) (S : Set X) : IsUniformlyDiscreteSpace S :=
  let ⟨δ, hδ, hsep⟩ := hX
  ⟨δ, hδ, fun x y hxy ↦ hsep x.val y.val (Subtype.val_injective.ne hxy)⟩

/-- On any uniformly discrete pseudometric space `X`, `HasAssouadNagataDimLE n X` is equivalent
to `HasAsymptoticAssouadNagataDimLE n X` for every `n : ℕ`. -/
theorem IsUniformlyDiscreteSpace.hasAssouadNagataDimLE_iff_hasAsymptoticAssouadNagataDimLE
    {X : Type*} [PseudoMetricSpace X] (hX : IsUniformlyDiscreteSpace X) (n : ℕ) :
    HasAssouadNagataDimLE n X ↔ HasAsymptoticAssouadNagataDimLE n X := by
  refine ⟨HasAssouadNagataDimLE.hasAsymptoticAssouadNagataDimLE, fun h ↦ ?_⟩
  obtain ⟨δ, hδ, hsep⟩ := hX
  obtain ⟨c, b, hc, hb, hcov⟩ := h
  refine ⟨c + b / δ, by positivity, fun s hs ↦ ?_⟩
  by_cases hds : δ ≤ s
  · obtain ⟨𝒰, hCov, hBdd, hMult⟩ := hcov s hs
    have hbd : c * s + b ≤ (c + b / δ) * s := by
      have hb_le : b ≤ b / δ * s := by
        calc b = b / δ * δ := by field_simp [hδ.ne']
          _ ≤ b / δ * s := mul_le_mul_of_nonneg_left hds (div_nonneg hb hδ.le)
      linarith
    exact ⟨𝒰, hCov, hBdd.mono_bound hbd, hMult⟩
  · have hsd : s < δ := lt_of_not_ge hds
    refine ⟨Set.range (fun x : X ↦ ({x} : Set X)),
      isCoverFamily_range.mpr fun x ↦ ⟨x, mem_singleton x⟩,
      isBoundedCover_range.mpr fun a x hx y hy ↦ by
        rw [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy, dist_self]; positivity,
      fun x ↦ ?_⟩
    have hsub : {U ∈ Set.range (fun a : X ↦ ({a} : Set X)) |
        (Metric.closedBall x s ∩ U).Nonempty} ⊆ {({x} : Set X)} := by
      rintro _ ⟨⟨a, rfl⟩, y, hyB, hyA⟩
      have hya : y = a := mem_singleton_iff.mp hyA
      rw [hya] at hyB
      have hax : a = x := by
        by_contra hne
        exact (lt_of_le_of_lt (Metric.mem_closedBall.mp hyB) hsd).not_ge (hsep a x hne)
      rw [hax]
      exact mem_singleton _
    exact (Set.encard_mono hsub).trans (by
      rw [Set.encard_singleton]
      exact_mod_cast Nat.succ_pos n)

/-- On any uniformly discrete pseudometric space `X`, Assouad--Nagata dimension and asymptotic
Assouad--Nagata dimension coincide: `assouadNagataDim X = asymptoticAssouadNagataDim X`. -/
theorem IsUniformlyDiscreteSpace.assouadNagataDim_eq_asymptoticAssouadNagataDim
    {X : Type*} [PseudoMetricSpace X] (hX : IsUniformlyDiscreteSpace X) :
    assouadNagataDim X = asymptoticAssouadNagataDim X := by
  refine le_antisymm ?_ (asymptoticAssouadNagataDim_le_assouadNagataDim X)
  cases h : asymptoticAssouadNagataDim X with
  | top => exact le_top
  | coe n =>
    exact assouadNagataDim_le_natCast_iff.mpr
      ((hX.hasAssouadNagataDimLE_iff_hasAsymptoticAssouadNagataDimLE n).mpr
        (asymptoticAssouadNagataDim_le_natCast_iff.mp (h ▸ le_rfl)))

/-- Every group word metric space `Group.wordMetricSpace hP` is uniformly discrete with
separation constant `1`. -/
theorem _root_.Group.isUniformlyDiscreteSpace_wordMetricSpace {G : Type*} [Group G]
    {P : Set G} (hP : Subgroup.closure P = ⊤) :
    @IsUniformlyDiscreteSpace G (Group.wordMetricSpace hP).toPseudoMetricSpace := by
  refine ⟨1, zero_lt_one, fun x y hxy ↦ ?_⟩
  rw [Group.wordMetricSpace_dist_eq hP x y]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    fun h0 ↦ hxy ((Group.signedWordDist_eq_zero_iff hP).mp h0)

/-- The shortest-walk vertex metric space `SimpleGraph.Connected.metricSpace` of any connected
simple graph is uniformly discrete with separation constant `1`. -/
theorem _root_.SimpleGraph.Connected.isUniformlyDiscreteSpace_metricSpace {V : Type*}
    {G : SimpleGraph V} (hconn : G.Connected) :
    @IsUniformlyDiscreteSpace V hconn.metricSpace.toPseudoMetricSpace := by
  refine ⟨1, zero_lt_one, fun u v huv ↦ ?_⟩
  rw [hconn.metricSpace_dist_eq u v]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h0 ↦ huv (hconn.dist_eq_zero_iff.mp h0)

end UniformlyDiscreteSpace

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The 3-spoke metric star tree `StarTree (Fin 3)` has exact Assouad--Nagata dimension `1`. -/
@[simp]
theorem assouadNagataDim_starTree_fin_three : assouadNagataDim (StarTree (Fin 3)) = 1 := by
  let f : Set.Icc (0 : ℝ) 1 → StarTree (Fin 3) := fun t ↦
    if h : 0 < t.val then StarTree.spoke 0 ⟨t.val, h, t.property.2⟩ else StarTree.center
  have hf : Isometry f := Isometry.of_dist_eq fun a b ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]
    by_cases ha : 0 < a.val <;> by_cases hb : 0 < b.val
    · simp only [f, ha, hb, ↓reduceDIte, StarTree.dist_spoke_spoke_same]
    · have hb0 : b.val = 0 := le_antisymm (not_lt.mp hb) b.property.1
      simp only [f, ha, hb, ↓reduceDIte, StarTree.dist_spoke_center]
      rw [hb0, sub_zero, abs_of_pos ha]
    · have ha0 : a.val = 0 := le_antisymm (not_lt.mp ha) a.property.1
      simp only [f, ha, hb, ↓reduceDIte, StarTree.dist_center_spoke]
      rw [ha0, zero_sub, abs_neg, abs_of_pos hb]
    · have ha0 : a.val = 0 := le_antisymm (not_lt.mp ha) a.property.1
      have hb0 : b.val = 0 := le_antisymm (not_lt.mp hb) b.property.1
      simp only [f, ha, hb, ↓reduceDIte, dist_self]
      rw [ha0, hb0, sub_self, abs_zero]
  exact (assouadNagataDim_eq_natCast_iff (n := 0)).mpr
    ⟨IsRealTree.hasAssouadNagataDimLE_one (StarTree (Fin 3)),
      fun h0 ↦ not_hasAssouadNagataDimLE_zero_Icc_zero_one (hf.hasAssouadNagataDimLE h0)⟩

/-- The $\ell^\infty$ plane `ℝ × ℝ` has finite asymptotic Assouad--Nagata dimension. -/
theorem asymptoticAssouadNagataDim_prod_real_lt_top :
    asymptoticAssouadNagataDim (ℝ × ℝ) < ⊤ :=
  admitsTreeProductEmbedding_two_prod_real.asymptoticAssouadNagataDim_lt_top

/-- Positive `[Nontrivial]` witness: `ℤ` is a uniformly discrete metric space. -/
theorem isUniformlyDiscreteSpace_int : IsUniformlyDiscreteSpace ℤ :=
  ⟨1, zero_lt_one, fun x y hxy ↦ by
    rw [Int.dist_eq]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hxy)⟩

/-- Negative `[Nontrivial]` witness: `ℝ` is not a uniformly discrete metric space. -/
theorem not_isUniformlyDiscreteSpace_real : ¬ IsUniformlyDiscreteSpace ℝ := by
  rintro ⟨δ, hδ, h⟩
  have h1 := h 0 (δ / 2) (by linarith)
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)] at h1
  linarith

end Witnesses

end Metric
