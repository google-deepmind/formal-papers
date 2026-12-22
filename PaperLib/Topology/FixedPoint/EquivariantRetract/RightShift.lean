module

public import PaperLib.Topology.FixedPoint.EquivariantRetract.ArensEells
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Adjoined $G$-Fixed Basepoints and Right-Shift Normed $G$-Space Envelopes

This module develops two isometric equivariant constructions for compact-group transformation
theory:

1. **Adjoined $G$-fixed basepoints** (`PaperLib.TopologicalSpace.FixedBasepoint`): adding a formal
   $G$-fixed point `base` to any metric $G$-space `X` via the invariant orbital height function
   `orbitRadius`, producing a closed isometric equivariant embedding $X \hookrightarrow X^+$ into
   an invariantly metric $G$-space with a fixed point, plus $1$-Lipschitz functoriality under
   equivariant $1$-Lipschitz maps (`PaperLib.TopologicalSpace.FixedBasepoint.map`).
2. **Right-shift normed $G$-spaces** (`PaperLib.MulAction.RightShiftSpace`): the real normed
   space $C(G, E)$ equipped with the supremum norm and right translation
   $(h \cdot \varphi)(g) = \varphi(g h)$, joint continuity for compact topological groups $G$,
   postcomposition continuous linear functoriality (`PaperLib.MulAction.RightShiftSpace.mapCLM`),
   and closed isometric equivariant embeddings $X \hookrightarrow C(G, M(X^+))$
   (`PaperLib.MulAction.RightShiftSpace.embed`,
   `PaperLib.MulAction.RightShiftSpace.mapCLM_embed`).

## Main definitions

* `PaperLib.TopologicalSpace.FixedBasepoint`,
  `PaperLib.TopologicalSpace.FixedBasepoint.orbitRadius`,
  `PaperLib.TopologicalSpace.FixedBasepoint.orbitMetricSpace`,
  `PaperLib.TopologicalSpace.FixedBasepoint.emptyMetricSpace`,
  `PaperLib.TopologicalSpace.FixedBasepoint.map`: adjoined $G$-fixed basepoints, orbital metric
  extension, and functorial maps.
* `PaperLib.MulAction.RightShiftSpace`: compact-group right-shift normed $G$-space $C(G, E)$.
* `PaperLib.MulAction.RightShiftSpace.evalOne`, `PaperLib.MulAction.RightShiftSpace.mapCLM`,
  `PaperLib.MulAction.RightShiftSpace.embed`: evaluation, postcomposition, and basepoint-shifted
  embedding into $C(G, M(X^+))$.

## Main results

* `PaperLib.TopologicalSpace.FixedBasepoint.isIsometricSMul_orbitMetricSpace`,
  `PaperLib.TopologicalSpace.FixedBasepoint.continuousSMul_orbitMetricSpace`,
  `PaperLib.TopologicalSpace.FixedBasepoint.isClosedEmbedding_of_orbitMetricSpace`,
  `PaperLib.TopologicalSpace.FixedBasepoint.lipschitzWith_map_orbitMetricSpace`: $G$-invariant
  continuous orbital metric extension and $1$-Lipschitz functoriality.
* `PaperLib.MulAction.RightShiftSpace.instIsIsometricSMul`,
  `PaperLib.MulAction.RightShiftSpace.instContinuousSMul`,
  `PaperLib.MulAction.RightShiftSpace.isometry_embed`,
  `PaperLib.MulAction.RightShiftSpace.isClosedEmbedding_embed`,
  `PaperLib.MulAction.RightShiftSpace.mapCLM_embed`: jointly continuous isometric right-shift
  action and functorial closed isometric equivariant embeddings into $C(G, M(X^+))$.

## References

* S. A. Antonian and S. Mardešić, *Equivariant shape*, Fund. Math. 127 (1987), 213–224,
  DOI `10.4064/fm-127-3-213-224`.
* R. Arens and J. Eells, *On embedding uniform and topological spaces*, Pacific J. Math. 6 (1956),
  397–403, DOI `10.2140/pjm.1956.6.397`.
* S. A. Antonyan, *Compact group actions on equivariant absolute neighborhood retracts and their
  orbit spaces*, Topology Appl. 157 (2010), 2737–2745, DOI `10.1016/j.topol.2010.08.012`.
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
* N. Weaver, *Lipschitz Algebras*, World Scientific, Singapore, 1999, DOI `10.1142/4100`.
* Pavel S. Gevorgyan, *Yu. M. Smirnov's General Equivariant Shape Theory*, arXiv:2307.06012
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric OptimalTransport Set Topology
open PaperLib
open PaperLib.OptimalTransport.ZeroMassSignedMeasure
open scoped BigOperators NNReal

noncomputable section

universe u v

/-! ### 1. Adjoining a $G$-Fixed Basepoint -/

namespace PaperLib.TopologicalSpace

/-- Disjoint union `X ⊔ {θ}` with an adjoined formal $G$-fixed basepoint `FixedBasepoint.base`. -/
inductive FixedBasepoint (X : Type u) : Type u
  | base : FixedBasepoint X
  | of (toVal : X) : FixedBasepoint X
  deriving DecidableEq

namespace FixedBasepoint

variable {X : Type u}

instance instInhabited : Inhabited (FixedBasepoint X) := ⟨base⟩

section Action

variable {G : Type v} [Monoid G] [MulAction G X]

instance instSMul : SMul G (FixedBasepoint X) where
  smul g
    | base => base
    | of x => of (g • x)

@[simp, grind =] theorem smul_base (g : G) : g • (base : FixedBasepoint X) = base := rfl

@[simp, grind =] theorem smul_of (g : G) (x : X) : g • (of x) = of (g • x) := rfl

instance instMulAction : MulAction G (FixedBasepoint X) where
  one_smul p := by cases p with | base => rfl | of x => simp [one_smul]
  mul_smul g₁ g₂ p := by cases p with | base => rfl | of x => simp [mul_smul]

end Action

section Metric

variable [MetricSpace X]

/-- Extended distance on `FixedBasepoint X` given a basepoint height function `dθ : X → ℝ`. -/
@[expose]
def baseDist (dθ : X → ℝ) : FixedBasepoint X → FixedBasepoint X → ℝ
  | base, base => 0
  | base, of y => dθ y
  | of x, base => dθ x
  | of x, of y => dist x y

@[simp, grind =] theorem baseDist_base_base (dθ : X → ℝ) : baseDist dθ base base = 0 := rfl

@[simp, grind =] theorem baseDist_base_of (dθ : X → ℝ) (y : X) :
    baseDist dθ base (of y) = dθ y := rfl

@[simp, grind =] theorem baseDist_of_base (dθ : X → ℝ) (x : X) :
    baseDist dθ (of x) base = dθ x := rfl

@[simp, grind =] theorem baseDist_of_of (dθ : X → ℝ) (x y : X) :
    baseDist dθ (of x) (of y) = dist x y := rfl

/-- Builds a `MetricSpace` on `FixedBasepoint X` from a positive `1`-Lipschitz height function
`dθ : X → ℝ` satisfying `dist x y ≤ dθ x + dθ y`. -/
@[expose, instance_reducible]
def metricSpace (dθ : X → ℝ) (hpos : ∀ x, 0 < dθ x)
    (hlip : ∀ x y, |dθ x - dθ y| ≤ dist x y) (hsum : ∀ x y, dist x y ≤ dθ x + dθ y) :
    MetricSpace (FixedBasepoint X) where
  dist := baseDist dθ
  dist_self p := by cases p <;> simp
  dist_comm p q := by cases p <;> cases q <;> simp [dist_comm]
  dist_triangle p q r := by
    cases p with
    | base =>
      cases q with
      | base => cases r <;> simp
      | of y => cases r with
        | base =>
          simp only [baseDist_base_base, baseDist_base_of, baseDist_of_base]
          linarith [hpos y]
        | of z =>
          simp only [baseDist_base_of, baseDist_of_of]
          linarith [abs_le.mp (hlip y z)]
    | of x =>
      cases q with
      | base => cases r with
        | base => simp
        | of z =>
          simp only [baseDist_of_base, baseDist_base_of, baseDist_of_of]
          exact hsum x z
      | of y => cases r with
        | base =>
          simp only [baseDist_of_of, baseDist_of_base]
          linarith [abs_le.mp (hlip x y)]
        | of z =>
          simp only [baseDist_of_of]
          exact dist_triangle x y z
  eq_of_dist_eq_zero {p q} h := by
    cases p <;> cases q
    · rfl
    · exact False.elim ((hpos _).ne' h)
    · exact False.elim ((hpos _).ne' h)
    · exact congrArg of (dist_eq_zero.mp h)

theorem metricSpace_dist (dθ : X → ℝ) (hpos : ∀ x, 0 < dθ x)
    (hlip : ∀ x y, |dθ x - dθ y| ≤ dist x y) (hsum : ∀ x y, dist x y ≤ dθ x + dθ y)
    (p q : FixedBasepoint X) :
    @dist (FixedBasepoint X) (metricSpace dθ hpos hlip hsum).toDist p q = baseDist dθ p q := rfl

section EmptyMetric

variable [IsEmpty X]

/-- Trivial `MetricSpace` on `FixedBasepoint X` when `X` is empty (single point `base`). -/
@[expose, instance_reducible]
def emptyMetricSpace : MetricSpace (FixedBasepoint X) :=
  metricSpace (fun _ ↦ 1) (fun x ↦ isEmptyElim x) (fun x ↦ isEmptyElim x)
    (fun x ↦ isEmptyElim x)

theorem isIsometricSMul_emptyMetricSpace (G : Type v) [Group G] [MulAction G X] :
    @IsIsometricSMul G (FixedBasepoint X) (emptyMetricSpace (X := X)).toPseudoEMetricSpace _ :=
  @IsIsometricSMul.mk G (FixedBasepoint X) (emptyMetricSpace (X := X)).toPseudoEMetricSpace _
    fun _ ↦ @Isometry.of_dist_eq _ _ emptyMetricSpace.toPseudoMetricSpace
      emptyMetricSpace.toPseudoMetricSpace _ fun p q ↦ by
      cases p with
      | base => cases q with | base => rfl | of y => exact isEmptyElim y
      | of x => exact isEmptyElim x

theorem continuousSMul_emptyMetricSpace (G : Type v) [Group G] [_root_.TopologicalSpace G]
    [MulAction G X] :
    @ContinuousSMul G (FixedBasepoint X) _ _
      (emptyMetricSpace (X := X)).toUniformSpace.toTopologicalSpace := by
  let : MetricSpace (FixedBasepoint X) := emptyMetricSpace
  refine @ContinuousSMul.mk G (FixedBasepoint X) _ _ _ ?_
  refine (continuous_const (y := base)).congr fun ⟨g, p⟩ ↦ ?_
  cases p with
  | base => rfl
  | of x => exact isEmptyElim x

theorem isClosedEmbedding_of_emptyMetricSpace :
    @IsClosedEmbedding X (FixedBasepoint X) inferInstance
      (emptyMetricSpace (X := X)).toUniformSpace.toTopologicalSpace of := by
  let : MetricSpace (FixedBasepoint X) := emptyMetricSpace
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
    (fun x ↦ isEmptyElim x) fun s _ ↦ ?_
  have : of '' s = (∅ : Set (FixedBasepoint X)) :=
    Set.eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ ↦ isEmptyElim x
  rw [this]
  exact isClosed_empty

end EmptyMetric

/-- Canonical `G`-invariant height function $1 + \sup_{g \in G} d(x, g \cdot x_1)$. -/
@[expose]
def orbitRadius (G : Type v) [Group G] [MulAction G X] (x₁ x : X) : ℝ :=
  1 + sSup (Set.range fun g : G ↦ dist x (g • x₁))

section OrbitRadiusBasic

variable {G : Type v} [Group G] [_root_.TopologicalSpace G] [CompactSpace G]
  [MulAction G X] [ContinuousSMul G X]

private lemma bddAbove_orbitDist_range (x₁ x : X) :
    BddAbove (Set.range fun g : G ↦ dist x (g • x₁)) :=
  (isCompact_range (continuous_const.dist (continuous_id.smul continuous_const))).bddAbove

theorem one_le_orbitRadius (x₁ x : X) : 1 ≤ orbitRadius G x₁ x := by
  have h0 : 0 ≤ sSup (Set.range fun g : G ↦ dist x (g • x₁)) :=
    (dist_nonneg).trans (le_csSup (bddAbove_orbitDist_range x₁ x) (Set.mem_range_self 1))
  rw [orbitRadius]; linarith

theorem pos_orbitRadius (x₁ x : X) : 0 < orbitRadius G x₁ x :=
  lt_of_lt_of_le zero_lt_one (one_le_orbitRadius x₁ x)

theorem abs_orbitRadius_sub_le (x₁ x y : X) :
    |orbitRadius G x₁ x - orbitRadius G x₁ y| ≤ dist x y := by
  have hle : ∀ a b : X, orbitRadius G x₁ a - orbitRadius G x₁ b ≤ dist a b := fun a b ↦ by
    simp only [orbitRadius]
    have hsup : sSup (Set.range fun g : G ↦ dist a (g • x₁)) ≤
        dist a b + sSup (Set.range fun g : G ↦ dist b (g • x₁)) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨g, rfl⟩
      exact (dist_triangle a b (g • x₁)).trans
        (add_le_add le_rfl (le_csSup (bddAbove_orbitDist_range x₁ b) (Set.mem_range_self g)))
    linarith
  exact abs_le.mpr ⟨by linarith [hle y x, dist_comm x y], hle x y⟩

theorem dist_le_orbitRadius_add (x₁ x y : X) :
    dist x y ≤ orbitRadius G x₁ x + orbitRadius G x₁ y := by
  have hx := le_csSup (bddAbove_orbitDist_range x₁ x) (Set.mem_range_self (1 : G))
  have hy := le_csSup (bddAbove_orbitDist_range x₁ y) (Set.mem_range_self (1 : G))
  have h1 : dist x y ≤ dist x ((1 : G) • x₁) + dist y ((1 : G) • x₁) := by
    rw [dist_comm y]; exact dist_triangle x _ y
  simp only [orbitRadius]; linarith

variable (G) in
/-- Canonical $G$-invariant metric on `FixedBasepoint X` extending `X` around an anchor
`x₁ : X`. -/
@[expose, instance_reducible]
def orbitMetricSpace (x₁ : X) : MetricSpace (FixedBasepoint X) :=
  metricSpace (orbitRadius G x₁) (pos_orbitRadius x₁) (abs_orbitRadius_sub_le x₁)
    (dist_le_orbitRadius_add x₁)

theorem continuousSMul_orbitMetricSpace (x₁ : X) :
    @ContinuousSMul G (FixedBasepoint X) _ _
      (orbitMetricSpace G x₁).toUniformSpace.toTopologicalSpace := by
  let : MetricSpace (FixedBasepoint X) := orbitMetricSpace G x₁
  refine @ContinuousSMul.mk G (FixedBasepoint X) _ _
    (orbitMetricSpace G x₁).toUniformSpace.toTopologicalSpace ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, p₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  cases p₀ with
  | base =>
    rw [Filter.Eventually, nhds_prod_eq]
    refine Filter.mem_prod_iff.mpr
      ⟨Set.univ, Filter.univ_mem, {base}, ?_, fun ⟨g, p⟩ ⟨_, hp⟩ ↦ ?_⟩
    · rw [Metric.mem_nhds_iff]
      refine ⟨1, one_pos, fun q hq ↦ ?_⟩
      cases q with
      | base => rfl
      | of y =>
        have h1 : (1 : ℝ) ≤ orbitRadius G x₁ y := one_le_orbitRadius (G := G) x₁ y
        rw [Metric.mem_ball] at hq
        change baseDist (orbitRadius G x₁) (of y) base < 1 at hq
        rw [baseDist_of_base] at hq
        linarith
    · have hpb : p = base := hp
      subst hpb
      change dist (g • base) (g₀ • base) < ε
      rw [smul_base, smul_base, dist_self]
      exact hε
  | of x₀ =>
    have hcont : ∀ᶠ p : G × X in 𝓝 (g₀, x₀), dist (p.1 • p.2) (g₀ • x₀) < ε :=
      (Metric.tendsto_nhds.mp (continuous_smul.continuousAt (x := (g₀, x₀)))) ε hε
    rw [Filter.Eventually, nhds_prod_eq] at hcont
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := Filter.mem_prod_iff.mp hcont
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    rw [Filter.Eventually, nhds_prod_eq]
    refine Filter.mem_prod_iff.mpr
      ⟨U, hU_nhds, of '' Metric.ball x₀ (min (1 / 2) δ), ?_, ?_⟩
    · rw [Metric.mem_nhds_iff]
      refine ⟨min (1 / 2) δ, lt_min (by norm_num) hδ_pos, fun q hq ↦ ?_⟩
      cases q with
      | base =>
        have h1 : (1 : ℝ) ≤ orbitRadius G x₁ x₀ := one_le_orbitRadius (G := G) x₁ x₀
        rw [Metric.mem_ball] at hq
        change baseDist (orbitRadius G x₁) base (of x₀) < min (1 / 2) δ at hq
        rw [baseDist_base_of] at hq
        linarith [min_le_left (1 / 2 : ℝ) δ]
      | of y =>
        exact ⟨y, by
          change baseDist (orbitRadius G x₁) (of y) (of x₀) < min (1 / 2) δ at hq
          simpa using hq, rfl⟩
    · rintro ⟨g, p⟩ ⟨hgU, y, hy, rfl⟩
      change baseDist (orbitRadius G x₁) (g • of y) (g₀ • of x₀) < ε
      rw [smul_of, smul_of, baseDist_of_of]
      exact @hUV (g, y) ⟨hgU, hδ_ball ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))⟩

theorem isometry_of_orbitMetricSpace (x₁ : X) :
    @Isometry X (FixedBasepoint X) inferInstance (orbitMetricSpace G x₁).toPseudoEMetricSpace
      of := by
  let : MetricSpace (FixedBasepoint X) := orbitMetricSpace G x₁
  refine @Isometry.of_dist_eq X (FixedBasepoint X) inferInstance
    (orbitMetricSpace G x₁).toPseudoMetricSpace of fun x y ↦ ?_
  change baseDist (orbitRadius G x₁) (of x) (of y) = dist x y
  rfl

theorem isClosed_range_of_orbitMetricSpace (x₁ : X) :
    @IsClosed (FixedBasepoint X) (orbitMetricSpace G x₁).toUniformSpace.toTopologicalSpace
      (Set.range (of : X → FixedBasepoint X)) := by
  let : MetricSpace (FixedBasepoint X) := orbitMetricSpace G x₁
  rw [← isOpen_compl_iff]
  have hcompl : (Set.range (of : X → FixedBasepoint X))ᶜ = {base} := by
    ext p
    cases p <;> simp
  rw [hcompl, Metric.isOpen_singleton_iff]
  refine ⟨1, one_pos, fun q hq ↦ ?_⟩
  cases q with
  | base => rfl
  | of y =>
    have h1 : (1 : ℝ) ≤ orbitRadius G x₁ y := one_le_orbitRadius (G := G) x₁ y
    change baseDist (orbitRadius G x₁) (of y) base < 1 at hq
    rw [baseDist_of_base] at hq
    linarith

theorem isClosedEmbedding_of_orbitMetricSpace (x₁ : X) :
    @IsClosedEmbedding X (FixedBasepoint X) inferInstance
      (orbitMetricSpace G x₁).toUniformSpace.toTopologicalSpace of :=
  let : MetricSpace (FixedBasepoint X) := orbitMetricSpace G x₁
  ⟨(isometry_of_orbitMetricSpace x₁).isEmbedding, isClosed_range_of_orbitMetricSpace x₁⟩

end OrbitRadiusBasic

section OrbitRadiusEquivariant

variable {G : Type v} [Group G] [MulAction G X] [IsIsometricSMul G X]

theorem orbitRadius_smul (g : G) (x₁ x : X) : orbitRadius G x₁ (g • x) = orbitRadius G x₁ x := by
  simp only [orbitRadius]
  congr 1
  have hr : (fun h : G ↦ dist (g • x) (h • x₁)) =
      (fun k : G ↦ dist x (k • x₁)) ∘ Equiv.mulLeft g⁻¹ := by
    ext h
    simp only [Function.comp_apply, Equiv.coe_mulLeft]
    rw [← dist_smul g x ((g⁻¹ * h) • x₁), mul_smul, smul_inv_smul]
  rw [hr, (Equiv.mulLeft g⁻¹).surjective.range_comp]

theorem isIsometricSMul_orbitMetricSpace [_root_.TopologicalSpace G] [CompactSpace G]
    [ContinuousSMul G X] (x₁ : X) :
    @IsIsometricSMul G (FixedBasepoint X) (orbitMetricSpace G x₁).toPseudoEMetricSpace _ := by
  refine @IsIsometricSMul.mk G (FixedBasepoint X) (orbitMetricSpace G x₁).toPseudoEMetricSpace _
    fun g ↦ @Isometry.of_dist_eq _ _ (orbitMetricSpace G x₁).toPseudoMetricSpace
      (orbitMetricSpace G x₁).toPseudoMetricSpace (g • ·) fun p q ↦ ?_
  cases p with
  | base =>
    cases q with
    | base => rfl
    | of y =>
      change baseDist (orbitRadius G x₁) base (of (g • y)) = baseDist (orbitRadius G x₁) base (of y)
      exact orbitRadius_smul g x₁ y
  | of x =>
    cases q with
    | base =>
      change baseDist (orbitRadius G x₁) (of (g • x)) base = baseDist (orbitRadius G x₁) (of x) base
      exact orbitRadius_smul g x₁ x
    | of y =>
      change baseDist (orbitRadius G x₁) (of (g • x)) (of (g • y)) =
        baseDist (orbitRadius G x₁) (of x) (of y)
      exact dist_smul g x y

end OrbitRadiusEquivariant

end Metric

section Map

variable {Y : Type*}

/-- Pointed functorial extension `X⁺ → Y⁺` of a map `p : X → Y`, fixing `FixedBasepoint.base`. -/
@[expose]
def map (p : X → Y) : FixedBasepoint X → FixedBasepoint Y
  | base => base
  | of x => of (p x)

@[simp, grind =] theorem map_base (p : X → Y) : map p base = base := rfl

@[simp, grind =] theorem map_of (p : X → Y) (x : X) : map p (of x) = of (p x) := rfl

@[simp, grind =]
theorem map_id : map (id : X → X) = id := by
  ext p
  cases p <;> rfl

@[simp, grind =]
theorem map_comp {Z : Type*} (q : Y → Z) (p : X → Y) :
    map (q ∘ p) = map q ∘ map p := by
  ext a
  cases a <;> rfl

theorem map_smul {G : Type v} [Monoid G] [MulAction G X] [MulAction G Y] {p : X → Y}
    (hp : ∀ (g : G) (x : X), p (g • x) = g • p x) (g : G) (a : FixedBasepoint X) :
    map p (g • a) = g • map p a := by
  cases a with
  | base => rfl
  | of x => simp [hp]

theorem orbitRadius_map_le {G : Type v} [Group G] [_root_.TopologicalSpace G] [CompactSpace G]
    [MetricSpace X] [MetricSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousSMul G X] {p : X → Y} (hp_lip : LipschitzWith 1 p)
    (hp_smul : ∀ (g : G) (x : X), p (g • x) = g • p x) (x₁ x : X) :
    orbitRadius G (p x₁) (p x) ≤ orbitRadius G x₁ x := by
  simp only [orbitRadius]
  refine add_le_add le_rfl (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨g, rfl⟩
  have h1 : dist (p x) (g • p x₁) ≤ dist x (g • x₁) := by
    rw [← hp_smul g x₁]
    simpa using hp_lip.dist_le_mul x (g • x₁)
  exact h1.trans (le_csSup (bddAbove_orbitDist_range x₁ x) (Set.mem_range_self g))

theorem lipschitzWith_map_orbitMetricSpace {G : Type v} [Group G] [_root_.TopologicalSpace G]
    [CompactSpace G] [MetricSpace X] [MetricSpace Y] [MulAction G X] [MulAction G Y]
    [ContinuousSMul G X] [ContinuousSMul G Y] {p : X → Y} (hp_lip : LipschitzWith 1 p)
    (hp_smul : ∀ (g : G) (x : X), p (g • x) = g • p x) (x₁ : X) :
    @LipschitzWith (FixedBasepoint X) (FixedBasepoint Y)
      (orbitMetricSpace G x₁).toPseudoEMetricSpace
      (orbitMetricSpace G (p x₁)).toPseudoEMetricSpace 1 (map p) := by
  refine @LipschitzWith.of_dist_le_mul (FixedBasepoint X) (FixedBasepoint Y)
    (orbitMetricSpace G x₁).toPseudoMetricSpace (orbitMetricSpace G (p x₁)).toPseudoMetricSpace
    1 (map p) fun a b ↦ ?_
  rw [NNReal.coe_one, one_mul]
  cases a with
  | base =>
    cases b with
    | base =>
      change baseDist (orbitRadius G (p x₁)) base base ≤ baseDist (orbitRadius G x₁) base base
      simp
    | of y =>
      change baseDist (orbitRadius G (p x₁)) base (of (p y)) ≤
        baseDist (orbitRadius G x₁) base (of y)
      simpa using orbitRadius_map_le (G := G) hp_lip hp_smul x₁ y
  | of x =>
    cases b with
    | base =>
      change baseDist (orbitRadius G (p x₁)) (of (p x)) base ≤
        baseDist (orbitRadius G x₁) (of x) base
      simpa using orbitRadius_map_le (G := G) hp_lip hp_smul x₁ x
    | of y =>
      change baseDist (orbitRadius G (p x₁)) (of (p x)) (of (p y)) ≤
        baseDist (orbitRadius G x₁) (of x) (of y)
      simpa using hp_lip.dist_le_mul x y

theorem lipschitzWith_map_emptyMetricSpace [MetricSpace X] [MetricSpace Y]
    [IsEmpty X] [IsEmpty Y] (p : X → Y) :
    @LipschitzWith (FixedBasepoint X) (FixedBasepoint Y)
      (emptyMetricSpace (X := X)).toPseudoEMetricSpace
      (emptyMetricSpace (X := Y)).toPseudoEMetricSpace 1 (map p) := by
  refine @LipschitzWith.of_dist_le_mul (FixedBasepoint X) (FixedBasepoint Y)
    emptyMetricSpace.toPseudoMetricSpace emptyMetricSpace.toPseudoMetricSpace 1 (map p)
    fun a b ↦ ?_
  cases a with
  | base =>
    cases b with
    | base => simp
    | of y => exact isEmptyElim y
  | of x => exact isEmptyElim x

end Map

end FixedBasepoint

end PaperLib.TopologicalSpace

/-! ### 2. Compact-Group Right-Shift Normed $G$-Space Envelopes -/

namespace PaperLib.MulAction

/-- The normed linear $G$-space of continuous maps $C(G, E)$ equipped with the supremum norm
and the right-translation $G$-action $(h \cdot \varphi)(g) = \varphi(g h)$. -/
structure RightShiftSpace (G : Type v) (E : Type u) [_root_.TopologicalSpace G]
    [NormedAddCommGroup E] where
  /-- Underlying continuous function `G → E`. -/
  toContinuousMap : C(G, E)

namespace RightShiftSpace

section CoeBasic

variable {G : Type v} {E : Type u} [_root_.TopologicalSpace G] [NormedAddCommGroup E]

@[ext]
theorem ext {φ ψ : RightShiftSpace G E} (h : ∀ g, φ.toContinuousMap g = ψ.toContinuousMap g) :
    φ = ψ := by
  cases φ; cases ψ; congr; exact ContinuousMap.ext h

instance instCoeFun : CoeFun (RightShiftSpace G E) (fun _ ↦ G → E) where
  coe φ := φ.toContinuousMap

@[simp, grind =] theorem coe_mk (f : C(G, E)) : ((⟨f⟩ : RightShiftSpace G E) : G → E) = f := rfl

end CoeBasic

section Algebraic

variable {G : Type v} {E : Type u} [_root_.TopologicalSpace G] [NormedAddCommGroup E]

instance instZero : Zero (RightShiftSpace G E) := ⟨⟨0⟩⟩

instance instAdd : Add (RightShiftSpace G E) := ⟨fun φ ψ ↦ ⟨φ.toContinuousMap + ψ.toContinuousMap⟩⟩

instance instNeg : Neg (RightShiftSpace G E) := ⟨fun φ ↦ ⟨-φ.toContinuousMap⟩⟩

instance instSub : Sub (RightShiftSpace G E) := ⟨fun φ ψ ↦ ⟨φ.toContinuousMap - ψ.toContinuousMap⟩⟩

@[simp, grind =] theorem toContinuousMap_zero : (0 : RightShiftSpace G E).toContinuousMap = 0 := rfl

@[simp, grind =] theorem toContinuousMap_add (φ ψ : RightShiftSpace G E) :
    (φ + ψ).toContinuousMap = φ.toContinuousMap + ψ.toContinuousMap := rfl

@[simp, grind =] theorem toContinuousMap_neg (φ : RightShiftSpace G E) : (-φ).toContinuousMap =
    -φ.toContinuousMap := rfl

@[simp, grind =] theorem toContinuousMap_sub (φ ψ : RightShiftSpace G E) :
    (φ - ψ).toContinuousMap = φ.toContinuousMap - ψ.toContinuousMap := rfl

instance instAddCommGroup : AddCommGroup (RightShiftSpace G E) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext g; exact add_assoc (a g) (b g) (c g)
  zero_add a := by ext g; exact zero_add (a g)
  add_zero a := by ext g; exact add_zero (a g)
  neg_add_cancel a := by ext g; exact neg_add_cancel (a g)
  add_comm a b := by ext g; exact add_comm (a g) (b g)
  sub_eq_add_neg a b := by ext g; exact sub_eq_add_neg (a g) (b g)

variable [NormedSpace ℝ E]

instance instSMulReal : SMul ℝ (RightShiftSpace G E) := ⟨fun c φ ↦ ⟨c • φ.toContinuousMap⟩⟩

@[simp, grind =] theorem toContinuousMap_smul (c : ℝ) (φ : RightShiftSpace G E) :
    (c • φ).toContinuousMap = c • φ.toContinuousMap := rfl

instance instModule : Module ℝ (RightShiftSpace G E) where
  one_smul a := by ext g; exact one_smul ℝ (a g)
  mul_smul c d a := by ext g; exact mul_smul c d (a g)
  smul_zero c := by ext g; exact smul_zero c
  smul_add c a b := by ext g; exact smul_add c (a g) (b g)
  add_smul c d a := by ext g; exact add_smul c d (a g)
  zero_smul a := by ext g; exact zero_smul ℝ (a g)

end Algebraic

section Norm

variable {G : Type v} {E : Type u} [_root_.TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (RightShiftSpace G E) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖φ.toContinuousMap‖
      map_zero' := norm_zero
      add_le' := fun φ ψ ↦ norm_add_le φ.toContinuousMap ψ.toContinuousMap
      neg' := fun φ ↦ norm_neg φ.toContinuousMap
      eq_zero_of_map_eq_zero' := fun _ h ↦
        ext fun g ↦ congrArg (fun f : C(G, E) ↦ f g) (norm_eq_zero.mp h) }

theorem norm_def (φ : RightShiftSpace G E) : ‖φ‖ = ‖φ.toContinuousMap‖ := rfl

@[simp, grind =]
theorem norm_toContinuousMap (φ : RightShiftSpace G E) : ‖φ.toContinuousMap‖ = ‖φ‖ := rfl

@[simp, grind =]
theorem dist_toContinuousMap (φ ψ : RightShiftSpace G E) :
    dist φ.toContinuousMap ψ.toContinuousMap = dist φ ψ := by
  rw [dist_eq_norm, dist_eq_norm, ← toContinuousMap_sub, norm_def]

noncomputable instance instNormedSpace [NormedSpace ℝ E] : NormedSpace ℝ (RightShiftSpace G E) where
  norm_smul_le c φ := norm_smul_le c φ.toContinuousMap

/-- The isometric linear equivalence between `RightShiftSpace G E` and `C(G, E)`. -/
@[expose]
def linearIsometryEquiv [NormedSpace ℝ E] : RightShiftSpace G E ≃ₗᵢ[ℝ] C(G, E) where
  toFun := toContinuousMap
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[grind =]
theorem norm_le_iff {φ : RightShiftSpace G E} {C : ℝ} (hC : 0 ≤ C) :
    ‖φ‖ ≤ C ↔ ∀ g : G, ‖φ g‖ ≤ C :=
  ContinuousMap.norm_le φ.toContinuousMap hC

@[grind =]
theorem dist_le_iff {φ ψ : RightShiftSpace G E} {C : ℝ} (hC : 0 ≤ C) :
    dist φ ψ ≤ C ↔ ∀ g : G, dist (φ g) (ψ g) ≤ C := by
  rw [← dist_toContinuousMap]
  exact ContinuousMap.dist_le hC

theorem norm_coe_le_norm (φ : RightShiftSpace G E) (g : G) : ‖φ g‖ ≤ ‖φ‖ :=
  φ.toContinuousMap.norm_coe_le_norm g

end Norm

section Maps

variable {G : Type v} {E : Type u} [_root_.TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluation at the identity `1 : G`, which is `1`-Lipschitz and continuous linear. -/
@[expose]
def evalOne [One G] : RightShiftSpace G E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun φ ↦ by
    change ‖φ 1‖ ≤ 1 * ‖φ‖
    simpa only [one_mul] using norm_coe_le_norm φ 1

@[simp, grind =]
theorem evalOne_apply [One G] (φ : RightShiftSpace G E) : evalOne φ = φ 1 := rfl

/-- Postcomposition along a continuous linear map `T : E →L[ℝ] F` induces an equivariant
continuous linear map `RightShiftSpace G E → RightShiftSpace G F` of operator norm `≤ ‖T‖`. -/
@[expose]
def mapCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : RightShiftSpace G E →L[ℝ] RightShiftSpace G F :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ⟨⟨fun g ↦ T (φ g), T.continuous.comp φ.toContinuousMap.continuous⟩⟩
      map_add' := fun φ ψ ↦ by ext g; exact T.map_add (φ g) (ψ g)
      map_smul' := fun c φ ↦ by ext g; exact T.map_smul c (φ g) }
    ‖T‖ fun φ ↦ by
      change ‖(⟨fun g ↦ T (φ g), _⟩ : C(G, F))‖ ≤ ‖T‖ * ‖φ‖
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg φ))]
      intro g
      exact (T.le_opNorm (φ g)).trans
        (mul_le_mul_of_nonneg_left (norm_coe_le_norm φ g) (norm_nonneg T))

@[simp, grind =]
theorem mapCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (φ : RightShiftSpace G E) (g : G) :
    mapCLM T φ g = T (φ g) := rfl

theorem norm_mapCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (φ : RightShiftSpace G E) : ‖mapCLM T φ‖ ≤ ‖T‖ * ‖φ‖ := by
  rw [← norm_toContinuousMap, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg φ))]
  intro g
  change ‖T (φ g)‖ ≤ ‖T‖ * ‖φ‖
  exact (T.le_opNorm (φ g)).trans (mul_le_mul_of_nonneg_left (norm_coe_le_norm φ g) (norm_nonneg T))

@[simp, grind =]
theorem mapCLM_id (φ : RightShiftSpace G E) :
    mapCLM (ContinuousLinearMap.id ℝ E) φ = φ := by
  ext g
  simp only [mapCLM_apply, ContinuousLinearMap.id_apply]

@[simp, grind =]
theorem mapCLM_comp {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : F →L[ℝ] H) (T : E →L[ℝ] F) (φ : RightShiftSpace G E) :
    mapCLM (S.comp T) φ = mapCLM S (mapCLM T φ) := by
  ext g
  simp only [mapCLM_apply, ContinuousLinearMap.comp_apply]

end Maps

section ActionMul

variable {G : Type v} {E : Type u} [Group G] [_root_.TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E]

instance instMulAction : MulAction G (RightShiftSpace G E) where
  smul h φ :=
    ⟨⟨fun g ↦ φ (g * h),
      φ.toContinuousMap.continuous.comp (continuous_id.mul continuous_const)⟩⟩
  one_smul φ := by
    ext g
    change φ (g * 1) = φ g
    rw [mul_one]
  mul_smul h₁ h₂ φ := by
    ext g
    change φ (g * (h₁ * h₂)) = φ (g * h₁ * h₂)
    rw [mul_assoc]

@[simp, grind =]
theorem smul_apply (h : G) (φ : RightShiftSpace G E) (g : G) : (h • φ) g = φ (g * h) := rfl

instance instDistribMulAction : DistribMulAction G (RightShiftSpace G E) where
  smul_zero _ := by ext g; rfl
  smul_add _ _ _ := by ext g; rfl

instance instSMulCommClass [NormedSpace ℝ E] : SMulCommClass G ℝ (RightShiftSpace G E) where
  smul_comm _ _ _ := by ext g; rfl

end ActionMul

section Action

variable {G : Type v} {E : Type u} [Group G] [_root_.TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E]

instance instIsIsometricSMul : IsIsometricSMul G (RightShiftSpace G E) where
  isometry_smul h := Isometry.of_dist_eq fun φ ψ ↦ le_antisymm
    ((dist_le_iff dist_nonneg).mpr fun g ↦ by
      rw [smul_apply, smul_apply, ← dist_toContinuousMap]
      exact ContinuousMap.dist_apply_le_dist (g * h))
    ((dist_le_iff dist_nonneg).mpr fun g ↦ by
      have hle := ContinuousMap.dist_apply_le_dist (f := (h • φ).toContinuousMap)
        (g := (h • ψ).toContinuousMap) (g * h⁻¹)
      rw [dist_toContinuousMap] at hle
      simpa [mul_assoc] using hle)

/-- Joint continuity of the right-shift $G$-action on $C(G, E)$ for compact topological
groups $G$. -/
instance instContinuousSMul : ContinuousSMul G (RightShiftSpace G E) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨h₀, φ₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let W : Set (G × G) := {p | dist (φ₀ (p.1 * p.2)) (φ₀ (p.1 * h₀)) < ε / 2}
    have hW_open : IsOpen W :=
      isOpen_lt ((φ₀.toContinuousMap.continuous.comp continuous_mul).dist
        (φ₀.toContinuousMap.continuous.comp (continuous_fst.mul continuous_const))) continuous_const
    have hsub : (Set.univ : Set G) ×ˢ ({h₀} : Set G) ⊆ W := by
      rintro ⟨g, _⟩ ⟨-, rfl⟩
      simpa [W] using half_pos hε
    obtain ⟨U, V, -, hV_open, hU_univ, hh₀_V, hUV⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hW_open hsub
    rw [Filter.Eventually, nhds_prod_eq]
    refine Filter.mem_prod_iff.mpr
      ⟨V, hV_open.mem_nhds (hh₀_V rfl), Metric.ball φ₀ (ε / 2),
        Metric.ball_mem_nhds φ₀ (half_pos hε), fun ⟨h, φ⟩ ⟨hhV, hφ_ball⟩ ↦ ?_⟩
    have h1 : dist (h • φ) (h • φ₀) = dist φ φ₀ := (isometry_smul _ h).dist_eq φ φ₀
    have h2 : dist (h • φ₀) (h₀ • φ₀) ≤ ε / 2 :=
      (dist_le_iff (half_pos hε).le).mpr fun g ↦
        (@hUV (g, h) ⟨hU_univ (Set.mem_univ g), hhV⟩).le
    have h3 : dist φ φ₀ < ε / 2 := Metric.mem_ball.mp hφ_ball
    exact (dist_triangle (h • φ) (h • φ₀) (h₀ • φ₀)).trans_lt (by linarith)

theorem mapCLM_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℝ E]
    (T : E →L[ℝ] F) (h : G) (φ : RightShiftSpace G E) :
    mapCLM T (h • φ) = h • mapCLM T φ := by
  ext g
  simp only [mapCLM_apply, smul_apply]

end Action

section EmbeddingBase

variable {G : Type v} {X : Type u} [Group G] [_root_.TopologicalSpace G]
  [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Closed isometric equivariant embedding of `X` into
`RightShiftSpace G (ZeroMassSignedMeasure (PaperLib.TopologicalSpace.FixedBasepoint X))` sending
`x` to `g ↦ δ_{g • x} - δ_{base}`, given a `MetricSpace (FixedBasepoint X)` extending `X`. -/
@[expose]
def embed (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof : @Continuous X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toUniformSpace.toTopologicalSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (x : X) :
    RightShiftSpace G
      (OptimalTransport.ZeroMassSignedMeasure (PaperLib.TopologicalSpace.FixedBasepoint X)) :=
  let := instFB
  ⟨⟨fun g ↦ diracSub .base (.of (g • x)),
    (isometry_diracSub .base).continuous.comp
      (hof.comp (continuous_id.smul continuous_const))⟩⟩

@[simp, grind =]
theorem embed_apply (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof : @Continuous X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toUniformSpace.toTopologicalSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (x : X) (g : G) :
    embed (G := G) instFB hof x g = diracSub .base (.of (g • x)) := rfl

end EmbeddingBase

section EmbeddingSMul

variable {G : Type v} {X : Type u} [Group G] [_root_.TopologicalSpace G]
  [IsTopologicalGroup G] [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

theorem embed_smul (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof : @Continuous X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toUniformSpace.toTopologicalSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (h : G) (x : X) :
    embed (G := G) instFB hof (h • x) = h • embed (G := G) instFB hof x := by
  ext g
  simp only [smul_apply, embed_apply, mul_smul]

end EmbeddingSMul

section EmbeddingIsom

variable {G : Type v} {X : Type u} [Group G] [_root_.TopologicalSpace G] [CompactSpace G]
  [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

theorem isometry_embed [IsIsometricSMul G X]
    (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof_iso : @Isometry X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toPseudoEMetricSpace PaperLib.TopologicalSpace.FixedBasepoint.of) :
    Isometry (embed (G := G) instFB hof_iso.continuous) := by
  let := instFB
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm ?_ ?_
  · rw [RightShiftSpace.dist_le_iff dist_nonneg]
    intro g
    rw [embed_apply, embed_apply, dist_diracSub, hof_iso.dist_eq, dist_smul]
  · have h1 := ContinuousMap.dist_apply_le_dist
      (f := (embed (G := G) instFB hof_iso.continuous x).toContinuousMap)
      (g := (embed (G := G) instFB hof_iso.continuous y).toContinuousMap) (1 : G)
    rw [dist_toContinuousMap] at h1
    simpa [hof_iso.dist_eq] using h1

theorem mapCLM_embed {Y : Type*} [MetricSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (instFBX : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (instFBY : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint Y))
    (hofX : @Continuous X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFBX.toUniformSpace.toTopologicalSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (hofY : @Continuous Y (PaperLib.TopologicalSpace.FixedBasepoint Y) _
      instFBY.toUniformSpace.toTopologicalSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    {p : X → Y} (hp_smul : ∀ (g : G) (x : X), p (g • x) = g • p x) {K : ℝ≥0}
    (hp_lip : @LipschitzWith (PaperLib.TopologicalSpace.FixedBasepoint X)
      (PaperLib.TopologicalSpace.FixedBasepoint Y) instFBX.toPseudoEMetricSpace
      instFBY.toPseudoEMetricSpace K (PaperLib.TopologicalSpace.FixedBasepoint.map p)) (x : X) :
    mapCLM (@PaperLib.OptimalTransport.ZeroMassSignedMeasure.mapCLM
      (PaperLib.TopologicalSpace.FixedBasepoint X) (PaperLib.TopologicalSpace.FixedBasepoint Y)
      instFBX instFBY _ K hp_lip) (embed (G := G) instFBX hofX x) =
      embed (G := G) instFBY hofY (p x) := by
  ext g
  simp [mapCLM_apply, embed_apply, hp_smul g x]

theorem isClosed_range_embed [IsIsometricSMul G X]
    (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof_iso : @Isometry X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toPseudoEMetricSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (hof_closed : @IsClosed (PaperLib.TopologicalSpace.FixedBasepoint X)
      instFB.toUniformSpace.toTopologicalSpace
      (Set.range
        (PaperLib.TopologicalSpace.FixedBasepoint.of :
          X → PaperLib.TopologicalSpace.FixedBasepoint X))) :
    IsClosed (Set.range (embed (G := G) instFB hof_iso.continuous)) := by
  let := instFB
  refine closure_subset_iff_isClosed.mp fun φ hφ ↦ ?_
  have hcl_dirac : IsClosed (Set.range (fun x : X ↦
      diracSub (PaperLib.TopologicalSpace.FixedBasepoint.base :
        PaperLib.TopologicalSpace.FixedBasepoint X) (.of x))) := by
    have hcomp : (fun x : X ↦ diracSub
        (PaperLib.TopologicalSpace.FixedBasepoint.base :
          PaperLib.TopologicalSpace.FixedBasepoint X) (.of x)) =
        diracSub .base ∘
          (PaperLib.TopologicalSpace.FixedBasepoint.of :
            X → PaperLib.TopologicalSpace.FixedBasepoint X) := rfl
    rw [hcomp]
    exact ((isClosedEmbedding_diracSub .base).comp
      ⟨hof_iso.isEmbedding, hof_closed⟩).isClosed_range
  have hev : (evalOne (G := G) φ) ∈
      closure (Set.range (fun x : X ↦
        diracSub (PaperLib.TopologicalSpace.FixedBasepoint.base :
          PaperLib.TopologicalSpace.FixedBasepoint X) (.of x))) := by
    have himg : (Set.range (fun x : X ↦
        diracSub (PaperLib.TopologicalSpace.FixedBasepoint.base :
          PaperLib.TopologicalSpace.FixedBasepoint X) (.of x))) =
        evalOne (G := G) '' Set.range (embed (G := G) instFB hof_iso.continuous) := by
      ext m
      simp [evalOne_apply, embed_apply]
    rw [himg]
    exact image_closure_subset_closure_image evalOne.continuous ⟨φ, hφ, rfl⟩
  rw [hcl_dirac.closure_eq] at hev
  obtain ⟨x, hx⟩ := hev
  refine ⟨x, ?_⟩
  have h_eq_eval : φ 1 = embed (G := G) instFB hof_iso.continuous x 1 := by
    simpa using hx.symm
  have h_dist_zero : dist φ (embed (G := G) instFB hof_iso.continuous x) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
    rw [zero_add]
    obtain ⟨_, ⟨x', rfl⟩, hx'⟩ := Metric.mem_closure_iff.mp hφ (ε / 2) (half_pos hε)
    have hx'_eval : dist (φ 1) (embed (G := G) instFB hof_iso.continuous x' 1) < ε / 2 := by
      have h1 := ContinuousMap.dist_apply_le_dist
        (f := φ.toContinuousMap)
        (g := (embed (G := G) instFB hof_iso.continuous x').toContinuousMap)
        (1 : G)
      rw [dist_toContinuousMap] at h1
      exact h1.trans_lt hx'
    have hxx' : dist (embed (G := G) instFB hof_iso.continuous x')
        (embed (G := G) instFB hof_iso.continuous x) < ε / 2 := by
      have hisom := (isometry_embed (G := G) instFB hof_iso).dist_eq x' x
      rw [hisom]
      rw [h_eq_eval, embed_apply, embed_apply, one_smul, one_smul,
        dist_diracSub, hof_iso.dist_eq, dist_comm] at hx'_eval
      exact hx'_eval
    exact ((dist_triangle φ (embed (G := G) instFB hof_iso.continuous x')
      (embed (G := G) instFB hof_iso.continuous x)).trans_lt
      ((add_lt_add hx' hxx').trans_eq (add_halves ε))).le
  exact (dist_eq_zero.mp h_dist_zero).symm

theorem isClosedEmbedding_embed [IsIsometricSMul G X]
    (instFB : MetricSpace (PaperLib.TopologicalSpace.FixedBasepoint X))
    (hof_iso : @Isometry X (PaperLib.TopologicalSpace.FixedBasepoint X) _
      instFB.toPseudoEMetricSpace PaperLib.TopologicalSpace.FixedBasepoint.of)
    (hof_closed : @IsClosed (PaperLib.TopologicalSpace.FixedBasepoint X)
      instFB.toUniformSpace.toTopologicalSpace
      (Set.range
        (PaperLib.TopologicalSpace.FixedBasepoint.of :
          X → PaperLib.TopologicalSpace.FixedBasepoint X))) :
    IsClosedEmbedding (embed (G := G) instFB hof_iso.continuous) :=
  ⟨(isometry_embed (G := G) instFB hof_iso).isEmbedding,
    isClosed_range_embed (G := G) instFB hof_iso hof_closed⟩

end EmbeddingIsom

end RightShiftSpace

end PaperLib.MulAction
