module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.WithTop

import PaperLib.Topology.Dimension.NobelingPontryagin
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.FixedPoint.KyFanEquilibrium

/-!
# Gromov Width Dimension and Cube Lower Bounds

This module develops topology-compatible metrics on topological spaces, $(\rho, \varepsilon)$- and
metric $\varepsilon$-embeddings, Gromov's $\varepsilon$-width dimension
$\mathrm{widim}_\varepsilon(X, \rho) \in \mathbb{N}_\infty$, polyhedral attainment via barycentric
open-cover nerve maps along the real moment curve, binary and finite $\ell^\infty$-product
subadditivity, small-scale recovery of Lebesgue covering dimension as $\varepsilon \to 0^+$, and
exact $\ell^\infty$ cube and coordinate-box width dimension bounds via the
Knaster–Kuratowski–Mazurkiewicz simplex intersection theorem.

## Main declarations

- `TopologicalSpace.IsCompatibleMetric`, `TopologicalSpace.isCompatibleMetric_dist`,
  `TopologicalSpace.exists_isCompatibleMetric`, `TopologicalSpace.IsCompatibleMetric.comap`,
  `TopologicalSpace.IsCompatibleMetric.prod`, `TopologicalSpace.IsCompatibleMetric.pi`,
  `TopologicalSpace.IsCompatibleMetric.continuous`,
  `TopologicalSpace.IsCompatibleMetric.exists_pos_forall_lt_of_compact`: topology-compatible
  metrics, embedding pullback, $\ell^\infty$ products, joint continuity, and uniform-continuity
  comparison on compact spaces.
- `Dynamics.IsEpsEmbeddingWith`, `Metric.IsEpsEmbedding`,
  `Dynamics.exists_isEpsEmbeddingWith_nontrivial`,
  `Dynamics.exists_not_isEpsEmbeddingWith_nontrivial`: $(\rho, \varepsilon)$-embeddings and metric
  $\varepsilon$-embeddings with nontrivial positive and negative witnesses.
- `Dynamics.widimWith`, `Metric.widim`,
  `Dynamics.widimWith_le_coveringDim_of_isEpsEmbeddingWith`,
  `Dynamics.widimWith_le_nat_iff_exists_isOpen_cover`, `Dynamics.widimWith_lt_top`,
  `Dynamics.isLeast_widimWith`: Gromov width dimension, universe-independent covering-dimension
  comparison, open-cover mesh equivalence, finiteness, and polyhedral minimum attainment.
- `Dynamics.widimWith_anti`, `Dynamics.widimWith_le_of_distanceIncreasing`,
  `Dynamics.widimWith_prod_le`, `Dynamics.widimWith_pi_le`,
  `Dynamics.iSup_widimWith_eq_coveringDim`, `Dynamics.tendsto_widimWith_nhdsGT_zero`,
  `Metric.tendsto_widim_nhdsGT_zero`: scale antitonicity, distance-increasing monotonicity,
  product subadditivity, and small-scale convergence to `coveringDim X`.
- `Metric.widim_pi_Icc_const`, `Metric.widim_Icc_const`, `Metric.widim_pi_Icc_le`,
  `Metric.widim_pi_Icc_ge_card`: exact $\ell^\infty$ cube width dimension
  $\mathrm{widim}_\delta([0, \tau]^n) = n$ for $0 < \delta < \tau$ and wide-coordinate lower bounds
  for coordinate boxes.

## References

* Lei Jin, Yixiao Qiao, *The Hilbert cube contains a minimal subshift of full mean dimension*,
  arXiv:2102.10339 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Filter Set Topology
open scoped BigOperators ENNReal

universe u v w

/-! ### Compatible metrics on topological spaces -/

namespace TopologicalSpace

section CompatibleMetric

variable {X : Type u} [TopologicalSpace X]

/-- A real-valued distance function $\rho : X \to X \to \mathbb{R}$ is a *compatible metric* on a
topological space $X$ if it satisfies the metric axioms and its open balls generate the topology of
$X$. -/
structure IsCompatibleMetric (ρ : X → X → ℝ) : Prop where
  /-- Nonnegativity of $\rho$. -/
  nonneg : ∀ x y, 0 ≤ ρ x y
  /-- Vanishing of $\rho$ on the diagonal. -/
  dist_self : ∀ x, ρ x x = 0
  /-- Symmetry of $\rho$. -/
  dist_comm : ∀ x y, ρ x y = ρ y x
  /-- Triangle inequality for $\rho$. -/
  dist_triangle : ∀ x y z, ρ x z ≤ ρ x y + ρ y z
  /-- Definiteness of $\rho$. -/
  eq_of_dist_eq_zero : ∀ {x y}, ρ x y = 0 → x = y
  /-- Open-ball characterization of open subsets of $X$. -/
  isOpen_iff : ∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, ρ y x < r → y ∈ s

/-- Equivalence characterization of `TopologicalSpace.IsCompatibleMetric`. -/
@[grind =]
theorem isCompatibleMetric_iff {ρ : X → X → ℝ} :
    IsCompatibleMetric ρ ↔
      (∀ x y, 0 ≤ ρ x y) ∧
      (∀ x, ρ x x = 0) ∧
      (∀ x y, ρ x y = ρ y x) ∧
      (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧
      (∀ {x y}, ρ x y = 0 → x = y) ∧
      (∀ s : Set X, IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, ρ y x < r → y ∈ s) :=
  ⟨fun h ↦ ⟨h.nonneg, h.dist_self, h.dist_comm, h.dist_triangle, h.eq_of_dist_eq_zero,
    h.isOpen_iff⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Under `IsCompatibleMetric ρ`, $\rho(x, y) = 0$ if and only if $x = y$. -/
theorem IsCompatibleMetric.dist_eq_zero {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) {x y : X} :
    ρ x y = 0 ↔ x = y :=
  ⟨hρ.eq_of_dist_eq_zero, fun h ↦ h ▸ hρ.dist_self x⟩

/-- Under `IsCompatibleMetric ρ`, $0 < \rho(x, y)$ if and only if $x \ne y$. -/
theorem IsCompatibleMetric.dist_pos {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) {x y : X} :
    0 < ρ x y ↔ x ≠ y :=
  ⟨fun h heq ↦ h.ne' (heq ▸ hρ.dist_self x),
    fun hne ↦ lt_of_le_of_ne (hρ.nonneg x y) (Ne.symm (hρ.dist_eq_zero.not.mpr hne))⟩

private structure MetricCopy {ρ : X → X → ℝ} (_ : IsCompatibleMetric ρ) : Type u where
  ofVal ::
  val : X

private instance instMetricSpaceMetricCopy {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) :
    MetricSpace (MetricCopy hρ) :=
  @MetricSpace.ofDistTopology (MetricCopy hρ) (TopologicalSpace.induced MetricCopy.val ‹_›)
    (fun a b ↦ ρ a.val b.val)
    (fun a ↦ hρ.dist_self a.val)
    (fun a b ↦ hρ.dist_comm a.val b.val)
    (fun a b c ↦ hρ.dist_triangle a.val b.val c.val)
    (fun s ↦ by
      constructor
      · rintro ⟨t, ht_open, rfl⟩ a ha
        obtain ⟨r, hr, hsub⟩ := (hρ.isOpen_iff t).mp ht_open a.val ha
        exact ⟨r, hr, fun b hb ↦ hsub b.val (by rwa [hρ.dist_comm])⟩
      · intro hs
        refine ⟨MetricCopy.ofVal ⁻¹' s, (hρ.isOpen_iff _).mpr fun x hx ↦ ?_, rfl⟩
        obtain ⟨r, hr, hsub⟩ := hs ⟨x⟩ hx
        exact ⟨r, hr, fun y hy ↦ hsub ⟨y⟩ (by rwa [hρ.dist_comm])⟩)
    (fun a b hab ↦ congr_arg MetricCopy.ofVal (hρ.eq_of_dist_eq_zero hab))

@[simp]
private lemma dist_metricCopy {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ)
    (a b : MetricCopy hρ) : dist a b = ρ a.val b.val := rfl

private def metricCopyHomeomorph {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) :
    MetricCopy hρ ≃ₜ X where
  toFun := MetricCopy.val
  invFun := MetricCopy.ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun s hs ↦ ⟨s, hs, rfl⟩
  continuous_invFun := continuous_def.mpr fun _ ⟨_, ht, hpre⟩ ↦ hpre ▸ ht

@[simp]
private lemma metricCopyHomeomorph_apply {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ)
    (a : MetricCopy hρ) : metricCopyHomeomorph hρ a = a.val := rfl

@[simp]
private lemma metricCopyHomeomorph_symm_apply {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ)
    (x : X) : (metricCopyHomeomorph hρ).symm x = ⟨x⟩ := rfl

/-- Any space admitting a compatible metric is metrizable. -/
theorem IsCompatibleMetric.metrizableSpace {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) :
    TopologicalSpace.MetrizableSpace X :=
  (metricCopyHomeomorph hρ).symm.isEmbedding.metrizableSpace

/-- Any space admitting a compatible metric is Hausdorff ($T_2$). -/
theorem IsCompatibleMetric.t2Space {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) : T2Space X :=
  (metricCopyHomeomorph hρ).t2Space

/-- A compatible metric $\rho : X \times X \to \mathbb{R}$ is jointly continuous on $X \times X$. -/
@[continuity]
theorem IsCompatibleMetric.continuous {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) :
    Continuous fun p : X × X ↦ ρ p.1 p.2 :=
  let e := metricCopyHomeomorph hρ
  continuous_dist.comp ((e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd))

/-- Pulling back a compatible metric along a topological embedding yields a compatible metric. -/
theorem IsCompatibleMetric.comap {Y : Type v} [TopologicalSpace Y] {ρ : X → X → ℝ}
    (hρ : IsCompatibleMetric ρ) {ι : Y → X} (hι : Topology.IsEmbedding ι) :
    IsCompatibleMetric fun y₁ y₂ ↦ ρ (ι y₁) (ι y₂) where
  nonneg y₁ y₂ := hρ.nonneg (ι y₁) (ι y₂)
  dist_self y := hρ.dist_self (ι y)
  dist_comm y₁ y₂ := hρ.dist_comm (ι y₁) (ι y₂)
  dist_triangle y₁ y₂ y₃ := hρ.dist_triangle (ι y₁) (ι y₂) (ι y₃)
  eq_of_dist_eq_zero h := hι.injective (hρ.eq_of_dist_eq_zero h)
  isOpen_iff s := by
    rw [hι.isInducing.isOpen_iff]
    constructor
    · rintro ⟨U, hUo, rfl⟩ y hy
      obtain ⟨r, hr, hsub⟩ := (hρ.isOpen_iff U).mp hUo (ι y) hy
      exact ⟨r, hr, fun y' hy' ↦ hsub (ι y') hy'⟩
    · intro hs
      refine ⟨⋃ (y : Y) (hy : y ∈ s), {x : X | ρ x (ι y) < (hs y hy).choose},
        isOpen_iUnion fun y ↦ isOpen_iUnion fun hy ↦ isOpen_lt
          ((hρ.continuous.comp (Continuous.prodMk_left (ι y))).congr fun _ ↦ rfl)
          continuous_const, ?_⟩
      ext y'
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨y, hy, hr⟩ ↦ (hs y hy).choose_spec.2 y' hr,
        fun hy' ↦ ⟨y', hy', by rw [hρ.dist_self]; exact (hs y' hy').choose_spec.1⟩⟩

private lemma exists_pos_forall_lt_of_compact_continuous [CompactSpace X]
    {ρ d₂ : X → X → ℝ} (hρ_cont : Continuous fun q : X × X ↦ ρ q.1 q.2)
    (hd₂_cont : Continuous fun q : X × X ↦ d₂ q.1 q.2) {ε : ℝ}
    (hpos_on : ∀ x x' : X, ε ≤ ρ x x' → 0 < d₂ x x') :
    ∃ δ > 0, ∀ x x' : X, d₂ x x' < δ → ρ x x' < ε := by
  let C : Set (X × X) := {q : X × X | ε ≤ ρ q.1 q.2}
  have hC_comp : IsCompact C := (isClosed_le continuous_const hρ_cont).isCompact
  rcases C.eq_empty_or_nonempty with hC_emp | hC_ne
  · refine ⟨1, zero_lt_one, fun x x' _ ↦ lt_of_not_ge fun hge ↦ ?_⟩
    have hmem : (x, x') ∈ C := hge
    rw [hC_emp] at hmem; exact hmem.elim
  · obtain ⟨q₀, hq₀C, hmin⟩ := hC_comp.exists_isMinOn hC_ne hd₂_cont.continuousOn
    exact ⟨d₂ q₀.1 q₀.2, hpos_on q₀.1 q₀.2 hq₀C, fun x x' hlt ↦
      lt_of_not_ge fun hge ↦ hlt.not_ge (isMinOn_iff.mp hmin (x, x') hge)⟩

/-- Uniform-continuity comparison of compatible metrics on a compact topological space: for any
two compatible metrics $\rho_1, \rho_2$ on a compact space $X$ and any $\varepsilon > 0$, there
exists $\delta > 0$ such that $\rho_2(x, x') < \delta \implies \rho_1(x, x') < \varepsilon$. -/
theorem IsCompatibleMetric.exists_pos_forall_lt_of_compact [CompactSpace X]
    {ρ₁ ρ₂ : X → X → ℝ} (h₁ : IsCompatibleMetric ρ₁) (h₂ : IsCompatibleMetric ρ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x x' : X, ρ₂ x x' < δ → ρ₁ x x' < ε :=
  exists_pos_forall_lt_of_compact_continuous h₁.continuous h₂.continuous fun _ _ hge ↦
    h₂.dist_pos.mpr (h₁.dist_pos.mp (hε.trans_le hge))

/-- On any nontrivial topological space, the identically zero function is not a compatible
metric. -/
theorem not_isCompatibleMetric_zero [Nontrivial X] :
    ¬ IsCompatibleMetric (fun _ _ : X ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨x, y, hne⟩ := exists_pair_ne X
  exact hne (h.eq_of_dist_eq_zero rfl)

end CompatibleMetric

section MetricAndProducts

/-- The canonical distance `dist` on any `MetricSpace` is a compatible metric. -/
theorem isCompatibleMetric_dist {X : Type u} [MetricSpace X] :
    IsCompatibleMetric (dist : X → X → ℝ) where
  nonneg _ _ := dist_nonneg
  dist_self := dist_self
  dist_comm := dist_comm
  dist_triangle := dist_triangle
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero h
  isOpen_iff _ := Metric.isOpen_iff

/-- Every metrizable topological space admits a compatible metric. -/
theorem exists_isCompatibleMetric (X : Type u) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] :
    ∃ ρ : X → X → ℝ, IsCompatibleMetric ρ :=
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  ⟨@dist X m.toDist, @isCompatibleMetric_dist X m⟩

/-- The $\ell^\infty$ maximum of compatible metrics on $X$ and $Y$ is a compatible metric on
$X \times Y$. -/
theorem IsCompatibleMetric.prod {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {ρX : X → X → ℝ} {ρY : Y → Y → ℝ}
    (hX : IsCompatibleMetric ρX) (hY : IsCompatibleMetric ρY) :
    IsCompatibleMetric fun p q : X × Y ↦ max (ρX p.1 q.1) (ρY p.2 q.2) := by
  let e := (metricCopyHomeomorph hX).prodCongr (metricCopyHomeomorph hY)
  have hdist : ∀ p q : X × Y, dist (e.symm p) (e.symm q) = max (ρX p.1 q.1) (ρY p.2 q.2) :=
    fun p q ↦ Prod.dist_eq
  simpa only [hdist] using isCompatibleMetric_dist.comap e.symm.isEmbedding

/-- On a nonempty finite product $\prod_{i \in \iota} A_i$, the $\ell^\infty$ supremum of
compatible metrics $\rho_i$ is a compatible metric. -/
theorem IsCompatibleMetric.pi {ι : Type w} [Fintype ι] [Nonempty ι] {A : ι → Type u}
    [∀ i, TopologicalSpace (A i)] {ρ : ∀ i, A i → A i → ℝ}
    (hρ : ∀ i, IsCompatibleMetric (ρ i)) :
    IsCompatibleMetric fun x y : (∀ i, A i) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ i (x i) (y i) := by
  let e : (∀ i, MetricCopy (hρ i)) ≃ₜ (∀ i, A i) :=
    Homeomorph.piCongrRight fun i ↦ metricCopyHomeomorph (hρ i)
  have hdist : ∀ x y : (∀ i, A i),
      dist (e.symm x) (e.symm y) =
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ i (x i) (y i) := fun x y ↦
    le_antisymm
      (dist_pi_le_iff'.mpr fun i ↦ Finset.le_sup' (fun j ↦ ρ j (x j) (y j)) (Finset.mem_univ i))
      (Finset.sup'_le _ _ fun i _ ↦ dist_le_pi_dist (e.symm x) (e.symm y) i)
  simpa only [hdist] using isCompatibleMetric_dist.comap e.symm.isEmbedding

end MetricAndProducts

end TopologicalSpace

/-! ### $(\rho, \varepsilon)$-embeddings and metric $\varepsilon$-embeddings -/

namespace Dynamics

section EpsEmbeddingWith

variable {X : Type u} {Y : Type v} {P : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

/-- A map $f : X \to P$ is a $(\rho, \varepsilon)$-embedding if $f$ is continuous and every fiber
of $f$ has $\rho$-diameter strictly less than $\varepsilon$. -/
def IsEpsEmbeddingWith (ρ : X → X → ℝ) (ε : ℝ) (f : X → P) : Prop :=
  Continuous f ∧ ∀ x x' : X, f x = f x' → ρ x x' < ε

/-- Definitional formula for `Dynamics.IsEpsEmbeddingWith`. -/
theorem isEpsEmbeddingWith_def (ρ : X → X → ℝ) (ε : ℝ) (f : X → P) :
    IsEpsEmbeddingWith ρ ε f = (Continuous f ∧ ∀ x x' : X, f x = f x' → ρ x x' < ε) := rfl

/-- Equivalence characterization of `Dynamics.IsEpsEmbeddingWith`. -/
@[simp, grind =]
theorem isEpsEmbeddingWith_iff {ρ : X → X → ℝ} {ε : ℝ} {f : X → P} :
    IsEpsEmbeddingWith ρ ε f ↔ Continuous f ∧ ∀ x x' : X, f x = f x' → ρ x x' < ε := Iff.rfl

/-- Every $(\rho, \varepsilon)$-embedding is continuous. -/
theorem IsEpsEmbeddingWith.continuous {ρ : X → X → ℝ} {ε : ℝ} {f : X → P}
    (hf : IsEpsEmbeddingWith ρ ε f) : Continuous f := hf.1

/-- Points in the same fiber of a $(\rho, \varepsilon)$-embedding have $\rho$-distance strictly
less than $\varepsilon$. -/
theorem IsEpsEmbeddingWith.lt_of_eq {ρ : X → X → ℝ} {ε : ℝ} {f : X → P}
    (hf : IsEpsEmbeddingWith ρ ε f) {x x' : X} (h : f x = f x') : ρ x x' < ε := hf.2 x x' h

/-- Monotonicity of `Dynamics.IsEpsEmbeddingWith` in the scale $\varepsilon$. -/
theorem IsEpsEmbeddingWith.mono {ρ : X → X → ℝ} {ε₁ ε₂ : ℝ} {f : X → P}
    (hf : IsEpsEmbeddingWith ρ ε₁ f) (hε : ε₁ ≤ ε₂) : IsEpsEmbeddingWith ρ ε₂ f :=
  ⟨hf.1, fun x x' h ↦ (hf.2 x x' h).trans_le hε⟩

/-- Any continuous injective map is a $(\rho, \varepsilon)$-embedding for $\varepsilon > 0$
whenever $\rho$ vanishes on the diagonal. -/
theorem IsEpsEmbeddingWith.of_injective {ρ : X → X → ℝ} {ε : ℝ} {f : X → P}
    (hf_cont : Continuous f) (hf_inj : Injective f) (hε : 0 < ε) (h0 : ∀ x, ρ x x = 0) :
    IsEpsEmbeddingWith ρ ε f :=
  ⟨hf_cont, fun x _ h ↦ by rw [hf_inj h, h0]; exact hε⟩

/-- For $\varepsilon > 0$ and $\rho(x, x) = 0$, the identity map on $X$ is a
$(\rho, \varepsilon)$-embedding. -/
theorem IsEpsEmbeddingWith.id {ρ : X → X → ℝ} {ε : ℝ} (hε : 0 < ε) (h0 : ∀ x : X, ρ x x = 0) :
    IsEpsEmbeddingWith ρ ε (id : X → X) :=
  IsEpsEmbeddingWith.of_injective continuous_id injective_id hε h0

/-- Postcomposing a $(\rho, \varepsilon)$-embedding with a continuous injective map preserves the
$(\rho, \varepsilon)$-embedding property. -/
theorem IsEpsEmbeddingWith.comp_injective {Q : Type*} [TopologicalSpace Q]
    {ρ : X → X → ℝ} {ε : ℝ} {f : X → P} (hf : IsEpsEmbeddingWith ρ ε f) {j : P → Q}
    (hj_cont : Continuous j) (hj_inj : Injective j) : IsEpsEmbeddingWith ρ ε (j ∘ f) :=
  ⟨hj_cont.comp hf.1, fun x x' h ↦ hf.2 x x' (hj_inj h)⟩

/-- Precomposing a $(\rho_2, \varepsilon)$-embedding with a continuous distance-nondecreasing map
yields a $(\rho_1, \varepsilon)$-embedding. -/
theorem IsEpsEmbeddingWith.comp_distanceIncreasing {ρ₁ : X → X → ℝ} {ρ₂ : Y → Y → ℝ} {ε : ℝ}
    {f : Y → P} (hf : IsEpsEmbeddingWith ρ₂ ε f) {g : X → Y} (hg_cont : Continuous g)
    (hg_dist : ∀ x x' : X, ρ₁ x x' ≤ ρ₂ (g x) (g x')) :
    IsEpsEmbeddingWith ρ₁ ε (f ∘ g) :=
  ⟨hf.1.comp hg_cont, fun x x' h ↦ (hg_dist x x').trans_lt (hf.2 (g x) (g x') h)⟩

/-- Product of two $\varepsilon$-embeddings with respect to the $\ell^\infty$ product distance. -/
theorem IsEpsEmbeddingWith.prodMap {Q : Type*} [TopologicalSpace Q]
    {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {ε : ℝ} {f₁ : X → P} {f₂ : Y → Q}
    (hf₁ : IsEpsEmbeddingWith ρX ε f₁) (hf₂ : IsEpsEmbeddingWith ρY ε f₂) :
    IsEpsEmbeddingWith (fun p q : X × Y ↦ max (ρX p.1 q.1) (ρY p.2 q.2)) ε
      (Prod.map f₁ f₂) :=
  ⟨hf₁.1.prodMap hf₂.1, fun p q h ↦ max_lt
    (hf₁.2 p.1 q.1 (congr_arg Prod.fst h)) (hf₂.2 p.2 q.2 (congr_arg Prod.snd h))⟩

end EpsEmbeddingWith

/-- Nontrivial positive witness: there exist nontrivial compact/metrizable spaces $X, P$, a
compatible metric $\rho$ on $X$, $\varepsilon > 0$, and a non-injective map $f : X \to P$
satisfying `Dynamics.IsEpsEmbeddingWith ρ ε f`. -/
theorem exists_isEpsEmbeddingWith_nontrivial :
    ∃ (X P : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace P)
      (_ : Nontrivial X) (_ : Nontrivial P) (ρ : X → X → ℝ) (ε : ℝ) (f : X → P),
      TopologicalSpace.IsCompatibleMetric ρ ∧ 0 < ε ∧ ¬ Injective f ∧
      IsEpsEmbeddingWith ρ ε f := by
  have hx0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hxhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, hx0⟩, ⟨1, hx1⟩, fun h ↦ zero_ne_one (congr_arg Subtype.val h)⟩
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun x ↦ min x.val (1 / 2 : ℝ)
  refine ⟨Set.Icc (0 : ℝ) 1, ℝ, inferInstance, inferInstance, hnt, inferInstance, dist, 1, f,
    TopologicalSpace.isCompatibleMetric_dist, zero_lt_one, ?_, ?_⟩
  · intro hinj
    have hf_eq : f ⟨1 / 2, hxhalf⟩ = f ⟨1, hx1⟩ := by
      change min (1 / 2 : ℝ) (1 / 2) = min (1 : ℝ) (1 / 2)
      rw [min_self, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have heq := congr_arg Subtype.val (hinj hf_eq)
    norm_num at heq
  · refine ⟨continuous_subtypeVal.min continuous_const, fun x x' h ↦ ?_⟩
    change min x.val (1 / 2 : ℝ) = min x'.val (1 / 2 : ℝ) at h
    rw [Subtype.dist_eq, Real.dist_eq]
    by_cases hx : x.val ≤ 1 / 2
    · by_cases hx' : x'.val ≤ 1 / 2
      · rw [min_eq_left hx, min_eq_left hx'] at h
        simp [h]
      · push Not at hx'
        rw [min_eq_left hx, min_eq_right hx'.le] at h
        rw [abs_lt]; constructor <;> linarith [x'.property.2]
    · push Not at hx
      have hx' : 1 / 2 ≤ x'.val := by
        by_contra hlt; push Not at hlt
        rw [min_eq_right hx.le, min_eq_left hlt.le] at h
        linarith
      rw [abs_lt]; constructor <;> linarith [x.property.2, x'.property.2]

/-- Nontrivial negative witness: there exist nontrivial spaces $X, P$, a compatible metric $\rho$
on $X$, $\varepsilon > 0$, and a continuous map $f : X \to P$ failing
`Dynamics.IsEpsEmbeddingWith ρ ε f`. -/
theorem exists_not_isEpsEmbeddingWith_nontrivial :
    ∃ (X P : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace P)
      (_ : Nontrivial X) (_ : Nontrivial P) (ρ : X → X → ℝ) (ε : ℝ) (f : X → P),
      TopologicalSpace.IsCompatibleMetric ρ ∧ 0 < ε ∧ Continuous f ∧
      ¬ IsEpsEmbeddingWith ρ ε f := by
  have hx0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hx1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnt : Nontrivial (Set.Icc (0 : ℝ) 1) :=
    ⟨⟨0, hx0⟩, ⟨1, hx1⟩, fun h ↦ zero_ne_one (congr_arg Subtype.val h)⟩
  refine ⟨Set.Icc (0 : ℝ) 1, ℝ, inferInstance, inferInstance, hnt, inferInstance, dist, 1 / 2,
    fun _ ↦ 0, TopologicalSpace.isCompatibleMetric_dist, by norm_num, continuous_const, ?_⟩
  intro hf
  have hlt := hf.lt_of_eq (x := ⟨0, hx0⟩) (x' := ⟨1, hx1⟩) rfl
  rw [Subtype.dist_eq, Real.dist_eq] at hlt
  norm_num at hlt

end Dynamics

namespace Metric

/-- On a pseudometric space $X$, $f : X \to P$ is an $\varepsilon$-embedding if it is a
$(\mathrm{dist}, \varepsilon)$-embedding. -/
abbrev IsEpsEmbedding {X : Type u} {P : Type v} [PseudoMetricSpace X] [TopologicalSpace P]
    (ε : ℝ) (f : X → P) : Prop :=
  Dynamics.IsEpsEmbeddingWith dist ε f

/-- Definitional formula for `Metric.IsEpsEmbedding`. -/
theorem isEpsEmbedding_def {X : Type u} {P : Type v} [PseudoMetricSpace X] [TopologicalSpace P]
    (ε : ℝ) (f : X → P) :
    IsEpsEmbedding ε f = (Continuous f ∧ ∀ x x' : X, f x = f x' → dist x x' < ε) := rfl

/-- Equivalence characterization of `Metric.IsEpsEmbedding`. -/
@[grind =]
theorem isEpsEmbedding_iff {X : Type u} {P : Type v} [PseudoMetricSpace X] [TopologicalSpace P]
    {ε : ℝ} {f : X → P} :
    IsEpsEmbedding ε f ↔ Continuous f ∧ ∀ x x' : X, f x = f x' → dist x x' < ε := Iff.rfl

end Metric

/-! ### Simplex products and moment-curve polyhedral skeletons -/

section PolyhedralSkeletonHelpers

private lemma kkmSimplex_proj_continuous_and_injective (d : ℕ) :
    Continuous (fun w : kkmSimplex (Fin (d + 1)) ↦ fun i : Fin d ↦ w.val i.succ) ∧
      Injective (fun w : kkmSimplex (Fin (d + 1)) ↦ fun i : Fin d ↦ w.val i.succ) := by
  refine ⟨continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_subtypeVal,
    fun w₁ w₂ h ↦ Subtype.ext <| funext <| Fin.cases ?_ (congr_fun h)⟩
  have h1 := (mem_kkmSimplex_iff.mp w₁.property).2
  have h2 := (mem_kkmSimplex_iff.mp w₂.property).2
  rw [Fin.sum_univ_succ] at h1 h2
  have htail : ∑ i : Fin d, w₁.val i.succ = ∑ i : Fin d, w₂.val i.succ :=
    Finset.sum_congr rfl fun i _ ↦ congr_fun h i
  linarith

private noncomputable def kkmSimplexHomeomorphConvexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d : ℕ} {v : Fin (d + 1) → E} (hv : AffineIndependent ℝ v) :
    kkmSimplex (Fin (d + 1)) ≃ₜ convexHull ℝ (range v) := by
  have : CompactSpace (kkmSimplex (Fin (d + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (d + 1)))
  let φ : kkmSimplex (Fin (d + 1)) → E := fun w ↦ ∑ i : Fin (d + 1), w.val i • v i
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const
  have hφ_range : range φ = convexHull ℝ (range v) := Subset.antisymm
    (by
      rintro _ ⟨w, rfl⟩
      have hw := mem_kkmSimplex_iff.mp w.property
      exact mem_convexHull_of_exists_fintype w.val v hw.1 hw.2 (fun i ↦ mem_range_self i) rfl)
    (fun x hx ↦ by
      rw [convexHull_range_eq_exists_affineCombination] at hx
      rcases hx with ⟨s, w, hw0, hw1, rfl⟩
      classical
      let w' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ s then w i else 0
      have hw'0 : ∀ i, 0 ≤ w' i := fun i ↦ by
        dsimp [w']; split_ifs with hi; exacts [hw0 i hi, le_rfl]
      have hw'1 : ∑ i : Fin (d + 1), w' i = 1 := by
        simpa [w', Finset.sum_ite, Finset.filter_mem_eq_inter] using hw1
      refine ⟨⟨w', mem_kkmSimplex_iff.mpr ⟨hw'0, hw'1⟩⟩, ?_⟩
      rw [Finset.affineCombination_eq_linear_combination s v w hw1]
      simp [φ, w', ite_smul])
  rw [affineIndependent_iff_of_fintype] at hv
  have hφ_inj : Injective φ := fun w₁ w₂ heq ↦ Subtype.ext <| funext fun i ↦ by
    have hsum0 : ∑ j : Fin (d + 1), (w₁.val j - w₂.val j) = 0 := by
      have h1 := (mem_kkmSimplex_iff.mp w₁.property).2
      have h2 := (mem_kkmSimplex_iff.mp w₂.property).2
      simp [Finset.sum_sub_distrib, h1, h2]
    have hcomb0 : Finset.univ.weightedVSub v (fun j ↦ w₁.val j - w₂.val j) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 (0 : E),
        Finset.weightedVSubOfPoint_apply]
      simpa [φ, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using heq
    exact sub_eq_zero.mp (hv _ hsum0 hcomb0 i)
  exact (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hφ_range)

private def prodFinArrowHomeomorph (a b : ℕ) :
    ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₜ (Fin (a + b) → ℝ) where
  toFun q := Sum.elim q.1 q.2 ∘ finSumFinEquiv.symm
  invFun f := (f ∘ finSumFinEquiv ∘ Sum.inl, f ∘ finSumFinEquiv ∘ Sum.inr)
  left_inv q := by ext <;> simp
  right_inv f := by
    ext k
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s <;> simp
  continuous_toFun := continuous_pi fun k ↦ by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s with
    | inl i => exact ((continuous_apply i).comp continuous_fst).congr fun _ ↦ by simp
    | inr j => exact ((continuous_apply j).comp continuous_snd).congr fun _ ↦ by simp
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun i ↦ continuous_apply (finSumFinEquiv (Sum.inl i)))
    (continuous_pi fun j ↦ continuous_apply (finSumFinEquiv (Sum.inr j)))

private noncomputable def kkmSimplexHomeomorphFinsetConvexHull {k r : ℕ}
    {p : Fin r → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : EuclideanSpace.InGeneralPosition p)
    {S : Finset (Fin r)} (hSne : S.Nonempty) (hS : S.card ≤ k + 1) :
    kkmSimplex (Fin (S.card - 1 + 1)) ≃ₜ convexHull ℝ (p '' (S : Set (Fin r))) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  let eqv : Fin (S.card - 1 + 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; omega)).symm
  have hv_aff : AffineIndependent ℝ (fun j : Fin (S.card - 1 + 1) ↦ p (eqv j).val) :=
    (hp.affineIndependent (by omega)).comp_embedding eqv.toEmbedding
  have hrng : convexHull ℝ (range fun j : Fin (S.card - 1 + 1) ↦ p (eqv j).val) =
      convexHull ℝ (p '' (S : Set (Fin r))) := by
    congr 1; ext u; simp only [mem_range, mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨(eqv j).val, (eqv j).property, hj⟩,
      fun ⟨i, hi, hiu⟩ ↦ ⟨eqv.symm ⟨i, hi⟩, by simp [hiu]⟩⟩
  exact (kkmSimplexHomeomorphConvexHull hv_aff).trans (Homeomorph.setCongr hrng)

private lemma isCompact_convexHull_finset_of_inGeneralPosition {k r : ℕ}
    {p : Fin r → EuclideanSpace ℝ (Fin (2 * k + 1))} (hp : EuclideanSpace.InGeneralPosition p)
    {S : Finset (Fin r)} (hS : S.card ≤ k + 1) :
    IsCompact (convexHull ℝ (p '' (S : Set (Fin r)))) ∧
      HasCoveringDimLE (convexHull ℝ (p '' (S : Set (Fin r)))) k := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have : IsEmpty (convexHull ℝ (p '' ((∅ : Finset (Fin r)) : Set (Fin r)))) :=
      ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
    exact ⟨by simp, hasCoveringDimLT_of_isEmpty _ _⟩
  · have hpos : 0 < S.card := Finset.card_pos.mpr hSne
    let a : ℕ := S.card - 1
    let e := kkmSimplexHomeomorphFinsetConvexHull hp hSne hS
    have : CompactSpace (kkmSimplex (Fin (a + 1))) :=
      isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (a + 1)))
    have hΔ_dim : HasCoveringDimLE (kkmSimplex (Fin (a + 1))) a :=
      ((kkmSimplex_proj_continuous_and_injective a).1.isClosedEmbedding
        (kkmSimplex_proj_continuous_and_injective a).2).hasCoveringDimLE
        (hasCoveringDimLE_pi_real a)
    exact ⟨isCompact_iff_compactSpace.mpr e.compactSpace,
      ((e.hasCoveringDimLE a).mp hΔ_dim).mono (by omega)⟩

private noncomputable def momentSkeletonSet (d r : ℕ) : Set (EuclideanSpace ℝ (Fin (2 * d + 1))) :=
  let p : Fin r → EuclideanSpace ℝ (Fin (2 * d + 1)) :=
    fun i ↦ EuclideanSpace.momentCurve (2 * d + 1) (i.val : ℝ)
  ⋃ S : {S : Finset (Fin r) // S.card ≤ d + 1}, convexHull ℝ (p '' (S.val : Set (Fin r)))

private lemma inGeneralPosition_momentSkeletonVertices (d r : ℕ) :
    EuclideanSpace.InGeneralPosition
      (fun i : Fin r ↦ EuclideanSpace.momentCurve (2 * d + 1) (i.val : ℝ)) :=
  EuclideanSpace.inGeneralPosition_momentCurve (Nat.cast_injective.comp Fin.val_injective)

private lemma isCompact_and_hasCoveringDimLE_momentSkeletonSet (d r : ℕ) :
    IsCompact (momentSkeletonSet d r) ∧ HasCoveringDimLE (momentSkeletonSet d r) d := by
  let p : Fin r → EuclideanSpace ℝ (Fin (2 * d + 1)) :=
    fun i ↦ EuclideanSpace.momentCurve (2 * d + 1) (i.val : ℝ)
  have hp := inGeneralPosition_momentSkeletonVertices d r
  let C : {S : Finset (Fin r) // S.card ≤ d + 1} → Set (EuclideanSpace ℝ (Fin (2 * d + 1))) :=
    fun S ↦ convexHull ℝ (p '' (S.val : Set (Fin r)))
  have hC : ∀ S, IsCompact (C S) ∧ HasCoveringDimLE (C S) d := fun S ↦
    isCompact_convexHull_finset_of_inGeneralPosition hp S.property
  let F : {S : Finset (Fin r) // S.card ≤ d + 1} → Set (momentSkeletonSet d r) :=
    fun S ↦ (Subtype.val : momentSkeletonSet d r → _) ⁻¹' C S
  have hF_cov : (⋃ S, F S) = univ := eq_univ_of_forall fun ⟨_, hu⟩ ↦
    let ⟨S, huS⟩ := mem_iUnion.mp hu; mem_iUnion.mpr ⟨S, huS⟩
  exact ⟨isCompact_iUnion fun S ↦ (hC S).1,
    hasCoveringDimLE_of_finite_closed_cover
      (fun S ↦ (hC S).1.isClosed.preimage continuous_subtypeVal) hF_cov fun S ↦
        ((Set.subtypePreimageHomeomorph (subset_iUnion C S)).hasCoveringDimLE d).mpr (hC S).2⟩

private lemma hasCoveringDimLE_prod_momentSkeletonSet (d₁ r₁ d₂ r₂ : ℕ) :
    HasCoveringDimLE (momentSkeletonSet d₁ r₁ × momentSkeletonSet d₂ r₂) (d₁ + d₂) := by
  let p₁ : Fin r₁ → EuclideanSpace ℝ (Fin (2 * d₁ + 1)) :=
    fun i ↦ EuclideanSpace.momentCurve (2 * d₁ + 1) (i.val : ℝ)
  let p₂ : Fin r₂ → EuclideanSpace ℝ (Fin (2 * d₂ + 1)) :=
    fun i ↦ EuclideanSpace.momentCurve (2 * d₂ + 1) (i.val : ℝ)
  have hp₁ := inGeneralPosition_momentSkeletonVertices d₁ r₁
  have hp₂ := inGeneralPosition_momentSkeletonVertices d₂ r₂
  let ι₁ := {S : Finset (Fin r₁) // S.card ≤ d₁ + 1}
  let ι₂ := {S : Finset (Fin r₂) // S.card ≤ d₂ + 1}
  let C₁ : ι₁ → Set (EuclideanSpace ℝ (Fin (2 * d₁ + 1))) :=
    fun S ↦ convexHull ℝ (p₁ '' (S.val : Set (Fin r₁)))
  let C₂ : ι₂ → Set (EuclideanSpace ℝ (Fin (2 * d₂ + 1))) :=
    fun S ↦ convexHull ℝ (p₂ '' (S.val : Set (Fin r₂)))
  let F : ι₁ × ι₂ → Set (momentSkeletonSet d₁ r₁ × momentSkeletonSet d₂ r₂) := fun q ↦
    ((Subtype.val : momentSkeletonSet d₁ r₁ → _) ⁻¹' C₁ q.1) ×ˢ
      ((Subtype.val : momentSkeletonSet d₂ r₂ → _) ⁻¹' C₂ q.2)
  have hF_closed : ∀ q, IsClosed (F q) := fun q ↦
    ((isCompact_convexHull_finset_of_inGeneralPosition hp₁ q.1.property).1.isClosed.preimage
      continuous_subtypeVal).prod
    ((isCompact_convexHull_finset_of_inGeneralPosition hp₂ q.2.property).1.isClosed.preimage
      continuous_subtypeVal)
  have hF_cov : (⋃ q, F q) = univ := eq_univ_of_forall fun ⟨⟨_, hu₁⟩, ⟨_, hu₂⟩⟩ ↦ by
    obtain ⟨S₁, hS₁⟩ := mem_iUnion.mp hu₁
    obtain ⟨S₂, hS₂⟩ := mem_iUnion.mp hu₂
    exact mem_iUnion.mpr ⟨(S₁, S₂), hS₁, hS₂⟩
  refine hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov fun ⟨S₁, S₂⟩ ↦ ?_
  let eProd : ↥(F (S₁, S₂)) ≃ₜ ↥(C₁ S₁) × ↥(C₂ S₂) :=
    (Homeomorph.Set.prod _ _).trans
      ((Set.subtypePreimageHomeomorph (subset_iUnion C₁ S₁)).prodCongr
        (Set.subtypePreimageHomeomorph (subset_iUnion C₂ S₂)))
  refine (eProd.hasCoveringDimLE (d₁ + d₂)).mpr ?_
  rcases S₁.val.eq_empty_or_nonempty with hS₁e | hS₁ne
  · have : IsEmpty (C₁ S₁) := ⟨fun ⟨_, hx⟩ ↦ by simp [C₁, hS₁e] at hx⟩
    exact hasCoveringDimLT_of_isEmpty _ _
  · rcases S₂.val.eq_empty_or_nonempty with hS₂e | hS₂ne
    · have : IsEmpty (C₂ S₂) := ⟨fun ⟨_, hx⟩ ↦ by simp [C₂, hS₂e] at hx⟩
      exact hasCoveringDimLT_of_isEmpty _ _
    · let a : ℕ := S₁.val.card - 1
      let b : ℕ := S₂.val.card - 1
      let eSimp : (kkmSimplex (Fin (a + 1)) × kkmSimplex (Fin (b + 1))) ≃ₜ ↥(C₁ S₁) × ↥(C₂ S₂) :=
        (kkmSimplexHomeomorphFinsetConvexHull hp₁ hS₁ne S₁.property).prodCongr
          (kkmSimplexHomeomorphFinsetConvexHull hp₂ hS₂ne S₂.property)
      have : CompactSpace (kkmSimplex (Fin (a + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (a + 1)))
      have : CompactSpace (kkmSimplex (Fin (b + 1))) :=
        isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (b + 1)))
      have hproj_prod : HasCoveringDimLE
          (kkmSimplex (Fin (a + 1)) × kkmSimplex (Fin (b + 1))) (a + b) :=
        (((kkmSimplex_proj_continuous_and_injective a).1.prodMap
          (kkmSimplex_proj_continuous_and_injective b).1).isClosedEmbedding
          ((kkmSimplex_proj_continuous_and_injective a).2.prodMap
            (kkmSimplex_proj_continuous_and_injective b).2)).hasCoveringDimLE
          (((prodFinArrowHomeomorph a b).hasCoveringDimLE (a + b)).mpr
            (hasCoveringDimLE_pi_real (a + b)))
      have hab_le : a + b ≤ d₁ + d₂ := by have := S₁.property; have := S₂.property; omega
      exact ((eSimp.hasCoveringDimLE (a + b)).mp hproj_prod).mono hab_le

private lemma exists_momentSkeleton_epsEmbedding {X : Type u} [TopologicalSpace X] [Nonempty X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} {d r : ℕ}
    {U : Fin r → Set X} (hU_open : ∀ i, IsOpen (U i)) (hU_cov : (⋃ i, U i) = univ)
    (hU_mult : ∀ x : X, {i : Fin r | x ∈ U i}.ncard ≤ d + 1)
    (hU_mesh : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ρ x y < ε) :
    ∃ (_ : Nonempty (momentSkeletonSet d r)) (f : X → momentSkeletonSet d r),
      Dynamics.IsEpsEmbeddingWith ρ ε f := by
  let e := TopologicalSpace.metricCopyHomeomorph hρ
  let U' : Fin r → Set (TopologicalSpace.MetricCopy hρ) := fun i ↦ e ⁻¹' U i
  have hU'_open : ∀ i, IsOpen (U' i) := fun i ↦ (hU_open i).preimage e.continuous
  have hU'_cov : (⋃ i, U' i) = univ := by rw [← preimage_iUnion, hU_cov, preimage_univ]
  have hU'_mult : ∀ z : TopologicalSpace.MetricCopy hρ, {i : Fin r | z ∈ U' i}.ncard ≤ d + 1 :=
    fun z ↦ hU_mult (e z)
  have hU'_mesh : ∀ i, ∀ u ∈ U' i, ∀ v ∈ U' i, dist u v < ε :=
    fun i u hu v hv ↦ hU_mesh i (e u) hu (e v) hv
  let p : Fin r → EuclideanSpace ℝ (Fin (2 * d + 1)) :=
    fun i ↦ EuclideanSpace.momentCurve (2 * d + 1) (i.val : ℝ)
  have hp := inGeneralPosition_momentSkeletonVertices d r
  have hν_mem : ∀ z : TopologicalSpace.MetricCopy hρ,
      Metric.openCoverNerveMap U' p z ∈ momentSkeletonSet d r := fun z ↦ by
    classical
    let S : Finset (Fin r) := Finset.univ.filter fun i ↦ z ∈ U' i
    have hS_coe : (S : Set (Fin r)) = {i : Fin r | z ∈ U' i} := by ext i; simp [S]
    have hS_card : S.card ≤ d + 1 := by rw [← Set.ncard_coe_finset, hS_coe]; exact hU'_mult z
    refine mem_iUnion.mpr ⟨⟨S, hS_card⟩, ?_⟩
    rw [hS_coe]
    exact Metric.openCoverNerveMap_mem_convexHull hU'_open hU'_cov p z
  let f : X → momentSkeletonSet d r :=
    fun x ↦ ⟨Metric.openCoverNerveMap U' p (e.symm x), hν_mem (e.symm x)⟩
  have hf_cont : Continuous f :=
    ((Metric.continuous_openCoverNerveMap hU'_open hU'_cov p).comp e.symm.continuous).subtype_mk _
  have hf_eps : Dynamics.IsEpsEmbeddingWith ρ ε f := ⟨hf_cont, fun x y hxy ↦ by
    by_contra hge
    have hdist : ε ≤ dist (e.symm x) (e.symm y) := not_lt.mp hge
    exact Metric.openCoverNerveMap_ne_of_dist_ge hU'_open hU'_cov hU'_mult hU'_mesh hp hdist
      (congr_arg Subtype.val hxy)⟩
  exact ⟨Nonempty.map f ‹Nonempty X›, f, hf_eps⟩

end PolyhedralSkeletonHelpers

/-! ### Gromov width dimension, mesh characterization, and dimension recovery -/

namespace Dynamics

section WidimDefsAndBasic

/-- Gromov's $\varepsilon$-width dimension $\mathrm{widim}_\varepsilon(X, \rho) \in
\mathbb{N}_\infty$, defined as the infimum of $d \in \mathbb{N}_\infty$ over nonempty compact
metrizable spaces $P$ with $\dim(P) \le d$ admitting a $(\rho, \varepsilon)$-embedding
$f : X \to P$. -/
noncomputable def widimWith {X : Type u} [TopologicalSpace X]
    (ρ : X → X → ℝ) (ε : ℝ) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
    IsEpsEmbeddingWith ρ ε f ∧ coveringDim P ≤ (d : WithBot ℕ∞)}

/-- Definitional formula for `Dynamics.widimWith`. -/
theorem widimWith_def {X : Type u} [TopologicalSpace X] (ρ : X → X → ℝ) (ε : ℝ) :
    widimWith ρ ε = sInf {d : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsEmbeddingWith ρ ε f ∧ coveringDim P ≤ (d : WithBot ℕ∞)} := rfl

/-- Exact-dimension `sInf` formula for `Dynamics.widimWith`: replacing `coveringDim P ≤ d` by
`coveringDim P = d` defines the same infimum in `ℕ∞`. -/
theorem widimWith_eq_sInf_eq {X : Type u} [TopologicalSpace X] (ρ : X → X → ℝ) (ε : ℝ) :
    widimWith ρ ε = sInf {d : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = (d : WithBot ℕ∞)} := by
  let S_eq : Set ℕ∞ := {d : ℕ∞ | ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
    (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
    IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = (d : WithBot ℕ∞)}
  refine le_antisymm (le_sInf fun d ⟨P, tP, cP, mP, neP, f, hf, hd⟩ ↦
    sInf_le ⟨P, tP, cP, mP, neP, f, hf, hd.le⟩)
    (le_sInf fun d ⟨P, tP, cP, mP, neP, f, hf, hd⟩ ↦ ?_)
  rcases hdim : @coveringDim P tP with _ | d'
  · exact False.elim ((@coveringDim_eq_bot_iff P tP).mp hdim |>.false neP.some)
  · rw [hdim] at hd
    have hmem : d' ∈ S_eq := ⟨P, tP, cP, mP, neP, f, hf, hdim⟩
    exact (sInf_le hmem).trans (WithBot.coe_le_coe.mp hd)

/-- On an empty topological space, `Dynamics.widimWith ρ ε = 0`. -/
@[simp, grind =]
theorem widimWith_of_isEmpty {X : Type u} [TopologicalSpace X] [IsEmpty X]
    (ρ : X → X → ℝ) (ε : ℝ) : widimWith ρ ε = 0 := by
  refine nonpos_iff_eq_zero.mp (sInf_le ⟨PUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, IsEmpty.elim ‹IsEmpty X›,
    ⟨continuous_of_discreteTopology, fun x ↦ isEmptyElim x⟩, ?_⟩)
  exact coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)

/-- `Dynamics.widimWith ρ` is antitone in $\varepsilon$: larger tolerances require smaller or equal
target covering dimension. -/
theorem widimWith_anti {X : Type u} [TopologicalSpace X] {ρ : X → X → ℝ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : widimWith ρ ε₂ ≤ widimWith ρ ε₁ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f, hf.mono hε, hdim⟩

/-- Bundled `Antitone` form of `Dynamics.widimWith_anti`. -/
theorem antitone_widimWith {X : Type u} [TopologicalSpace X] (ρ : X → X → ℝ) :
    Antitone (widimWith ρ) :=
  fun _ _ hε ↦ widimWith_anti hε

/-- Distance-nondecreasing pullback inequality for `Dynamics.widimWith`: if $g : X \to Y$ is
continuous and $\rho_X(x, x') \le \rho_Y(g(x), g(x'))$ for all $x, x' \in X$, then
$\mathrm{widim}_\varepsilon(X, \rho_X) \le \mathrm{widim}_\varepsilon(Y, \rho_Y)$. -/
theorem widimWith_le_of_distanceIncreasing {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {ρX : X → X → ℝ} {ρY : Y → Y → ℝ} {g : X → Y}
    (hg_cont : Continuous g) (hg_dist : ∀ x x' : X, ρX x x' ≤ ρY (g x) (g x')) {ε : ℝ} :
    widimWith ρX ε ≤ widimWith ρY ε :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f ∘ g, hf.comp_distanceIncreasing hg_cont hg_dist, hdim⟩

end WidimDefsAndBasic

section MeshAndAttainment

private lemma exists_isOpen_cover_of_isEpsEmbeddingWith {X : Type u} {P : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace.MetrizableSpace P] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} {f : X → P}
    (hf : IsEpsEmbeddingWith ρ ε f) {d : ℕ} (hP_dim : HasCoveringDimLE P d) :
    ∃ (r : ℕ) (U : Fin r → Set X), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
      (∀ x : X, {i : Fin r | x ∈ U i}.ncard ≤ d + 1) ∧
      ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ρ x y < ε := by
  obtain ⟨ρP, hρP⟩ := TopologicalSpace.exists_isCompatibleMetric P
  let eP := TopologicalSpace.metricCopyHomeomorph hρP
  have : CompactSpace (TopologicalSpace.MetricCopy hρP) := eP.symm.compactSpace
  have hP'_dim : HasCoveringDimLE (TopologicalSpace.MetricCopy hρP) d :=
    (eP.hasCoveringDimLE d).mpr hP_dim
  let f' : X → TopologicalSpace.MetricCopy hρP := eP.symm ∘ f
  have hf'_cont : Continuous f' := eP.symm.continuous.comp hf.continuous
  obtain ⟨δ₀, hδ₀, hδ₀_sep⟩ := TopologicalSpace.exists_pos_forall_lt_of_compact_continuous
    (d₂ := fun x y ↦ dist (f' x) (f' y)) hρ.continuous
    ((continuous_dist.comp ((hf'_cont.comp continuous_fst).prodMk
      (hf'_cont.comp continuous_snd))).congr fun _ ↦ rfl)
    fun _ _ hge ↦ dist_pos.mpr fun heq ↦ (hf.lt_of_eq (eP.symm.injective heq)).not_ge hge
  obtain ⟨r, V, hVo, hVc, hVcard, hVmesh⟩ :=
    Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hP'_dim δ₀ hδ₀
  refine ⟨r, fun i ↦ f' ⁻¹' V i, fun i ↦ (hVo i).preimage hf'_cont,
    by rw [← preimage_iUnion, hVc, preimage_univ], fun x ↦ hVcard (f' x),
    fun i x hx y hy ↦ hδ₀_sep x y (hVmesh i (f' x) hx (f' y) hy)⟩

/-- Universe-polymorphic lower bound: for any nonempty compact topological space $(X, \rho)$ with
compatible metric $\rho$ and any $(\rho, \varepsilon)$-embedding $f : X \to P$ into a compact
metrizable space $P$ (in an arbitrary universe `v`),
$(\mathrm{widim}_\varepsilon(X, \rho) : \mathrm{WithBot}\,\mathbb{N}_\infty) \le \dim(P)$. -/
theorem widimWith_le_coveringDim_of_isEpsEmbeddingWith {X : Type u} {P : Type v}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace.MetrizableSpace P]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} {f : X → P}
    (hf : IsEpsEmbeddingWith ρ ε f) :
    (widimWith ρ ε : WithBot ℕ∞) ≤ coveringDim P := by
  have : Nonempty P := Nonempty.map f ‹Nonempty X›
  rcases hdim : coveringDim P with _ | _ | d
  · exact False.elim (coveringDim_eq_bot_iff.mp hdim |>.false ‹Nonempty P›.some)
  · exact le_top
  · have hP_dim : HasCoveringDimLE P d := coveringDim_le_iff.mp hdim.le
    obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
      exists_isOpen_cover_of_isEpsEmbeddingWith hρ hf hP_dim
    obtain ⟨hneK, fK, hfK⟩ := exists_momentSkeleton_epsEmbedding hρ hUo hUc hUmult hUmesh
    obtain ⟨hK_comp, hK_dim⟩ := isCompact_and_hasCoveringDimLE_momentSkeletonSet d r
    have : CompactSpace (momentSkeletonSet d r) := isCompact_iff_compactSpace.mp hK_comp
    exact WithBot.coe_le_coe.mpr (sInf_le ⟨momentSkeletonSet d r, inferInstance, inferInstance,
      inferInstance, hneK, fK, hfK, coveringDim_le_iff.mpr hK_dim⟩)

/-- **Open-cover mesh characterization of Gromov width dimension**: on a nonempty compact space $X$
with compatible metric $\rho$, $\mathrm{widim}_\varepsilon(X, \rho) \le d$ ($d \in \mathbb{N}$)
holds if and only if $X$ admits a finite open cover of pointwise multiplicity at most $d + 1$ whose
sets have $\rho$-diameter strictly less than $\varepsilon$. -/
theorem widimWith_le_nat_iff_exists_isOpen_cover {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {ε : ℝ} {d : ℕ} :
    widimWith ρ ε ≤ (d : ℕ∞) ↔
      ∃ (r : ℕ) (U : Fin r → Set X), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
        (∀ x : X, {i : Fin r | x ∈ U i}.ncard ≤ d + 1) ∧
        ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ρ x y < ε := by
  constructor
  · intro hle
    have hex : ∃ m : ℕ∞, m ≤ (d : ℕ∞) ∧
        ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
          (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
          IsEpsEmbeddingWith ρ ε f ∧ coveringDim P ≤ (m : WithBot ℕ∞) := by
      by_contra hnot
      push Not at hnot
      have hge : ((d + 1 : ℕ) : ℕ∞) ≤ widimWith ρ ε := le_sInf fun m hm ↦ by
        by_cases hmd : m ≤ (d : ℕ∞)
        · obtain ⟨P, tP, cP, mP, neP, f, hf, hdim⟩ := hm
          exact False.elim ((hnot m hmd P tP cP mP neP f hf).not_ge hdim)
        · exact Order.add_one_le_of_lt (not_le.mp hmd)
      exact (Nat.cast_lt.mpr (Nat.lt_succ_self d)).not_ge (hge.trans hle)
    obtain ⟨m, hmd, P, tP, cP, mP, _, f, hf, hdim⟩ := hex
    let _ := tP; let _ := cP; let _ := mP
    have hP_le : coveringDim P ≤ (d : WithBot ℕ∞) := hdim.trans (WithBot.coe_le_coe.mpr hmd)
    exact exists_isOpen_cover_of_isEpsEmbeddingWith hρ hf (coveringDim_le_iff.mp hP_le)
  · rintro ⟨r, U, hUo, hUc, hUmult, hUmesh⟩
    obtain ⟨hneK, fK, hfK⟩ := exists_momentSkeleton_epsEmbedding hρ hUo hUc hUmult hUmesh
    obtain ⟨hK_comp, hK_dim⟩ := isCompact_and_hasCoveringDimLE_momentSkeletonSet d r
    have : CompactSpace (momentSkeletonSet d r) := isCompact_iff_compactSpace.mp hK_comp
    exact sInf_le ⟨momentSkeletonSet d r, inferInstance, inferInstance, inferInstance,
      hneK, fK, hfK, coveringDim_le_iff.mpr hK_dim⟩

/-- On any compact topological space $(X, \rho)$ with compatible metric $\rho$ and $\varepsilon >
0$, the Gromov width dimension $\mathrm{widim}_\varepsilon(X, \rho)$ is finite. -/
theorem widimWith_lt_top {X : Type u} [TopologicalSpace X] [CompactSpace X] {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    widimWith ρ ε < ⊤ := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · let e := TopologicalSpace.metricCopyHomeomorph hρ
    have : CompactSpace (TopologicalSpace.MetricCopy hρ) := e.symm.compactSpace
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun z : TopologicalSpace.MetricCopy hρ ↦ Metric.ball z (ε / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hε)⟩)
    let eqv := t.equivFin
    let U : Fin t.card → Set X := fun i ↦ e.symm ⁻¹' Metric.ball (eqv.symm i).val (ε / 2)
    have hUo : ∀ i, IsOpen (U i) := fun i ↦ Metric.isOpen_ball.preimage e.symm.continuous
    have hUc : (⋃ i, U i) = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov (mem_univ (e.symm x)))
      exact mem_iUnion.mpr ⟨eqv ⟨z, hzt⟩, by simpa [U] using hxz⟩
    have hUmult : ∀ x : X, {i : Fin t.card | x ∈ U i}.ncard ≤ t.card + 1 := fun x ↦
      ((Set.ncard_le_ncard (subset_univ _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])).trans
        (Nat.le_succ _)
    have hUmesh : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ρ x y < ε := fun i x hx y hy ↦ by
      have hx' : dist (e.symm x) (eqv.symm i).val < ε / 2 := Metric.mem_ball.mp hx
      have hy' : dist (eqv.symm i).val (e.symm y) < ε / 2 := by
        rw [dist_comm]; exact Metric.mem_ball.mp hy
      have htri := dist_triangle (e.symm x) (eqv.symm i).val (e.symm y)
      change dist (e.symm x) (e.symm y) < ε
      linarith
    exact ((widimWith_le_nat_iff_exists_isOpen_cover hρ).mpr
      ⟨t.card, U, hUo, hUc, hUmult, hUmesh⟩).trans_lt (ENat.natCast_lt_top t.card)

/-- **Polyhedral minimum attainment and universe independence**: in every universe `v`,
$(\mathrm{widim}_\varepsilon(X, \rho) : \mathrm{WithBot}\,\mathbb{N}_\infty)$ is the least covering
dimension of a nonempty compact metrizable space $P : \mathrm{Type}\,v$ admitting a
$(\rho, \varepsilon)$-embedding $f : X \to P$. -/
theorem isLeast_widimWith {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    IsLeast {dimP : WithBot ℕ∞ | ∃ (P : Type v) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsEmbeddingWith ρ ε f ∧ coveringDim P = dimP}
      (widimWith ρ ε : WithBot ℕ∞) := by
  refine ⟨?_, fun dimP ⟨P, tP, cP, mP, _, f, hf, hdim⟩ ↦ by
    let _ := tP; let _ := cP; let _ := mP
    exact hdim ▸ widimWith_le_coveringDim_of_isEpsEmbeddingWith hρ hf⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (widimWith_lt_top hρ hε).ne
  obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover hρ).mp hd.symm.le
  obtain ⟨hneK, fK, hfK⟩ := exists_momentSkeleton_epsEmbedding hρ hUo hUc hUmult hUmesh
  obtain ⟨hK_comp, hK_dim⟩ := isCompact_and_hasCoveringDimLE_momentSkeletonSet d r
  have : CompactSpace (momentSkeletonSet d r) := isCompact_iff_compactSpace.mp hK_comp
  let P : Type v := ULift.{v} (momentSkeletonSet d r)
  have : CompactSpace P := Homeomorph.ulift.symm.compactSpace
  have hneP : Nonempty P := Nonempty.map ULift.up hneK
  let fP : X → P := ULift.up ∘ fK
  have hfP : IsEpsEmbeddingWith ρ ε fP :=
    hfK.comp_injective continuous_uliftUp ULift.up_injective
  have hP_le : coveringDim P ≤ (widimWith ρ ε : WithBot ℕ∞) := by
    rw [Homeomorph.ulift.coveringDim_congr, ← hd]
    exact coveringDim_le_iff.mpr hK_dim
  have hP_ge : (widimWith ρ ε : WithBot ℕ∞) ≤ coveringDim P :=
    widimWith_le_coveringDim_of_isEpsEmbeddingWith hρ hfP
  exact ⟨P, inferInstance, inferInstance, inferInstance, hneP, fP, hfP, le_antisymm hP_le hP_ge⟩

end MeshAndAttainment

section ProductsAndRecovery

/-- **Binary product subadditivity of Gromov width dimension**: for nonempty compact spaces
$(X, \rho_X)$ and $(Y, \rho_Y)$ with compatible metrics and $\varepsilon > 0$,
$\mathrm{widim}_\varepsilon(X \times Y, \rho_X \vee \rho_Y) \le
\mathrm{widim}_\varepsilon(X, \rho_X) + \mathrm{widim}_\varepsilon(Y, \rho_Y)$. -/
theorem widimWith_prod_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {ρX : X → X → ℝ} {ρY : Y → Y → ℝ}
    (hX : TopologicalSpace.IsCompatibleMetric ρX)
    (hY : TopologicalSpace.IsCompatibleMetric ρY)
    {ε : ℝ} (hε : 0 < ε) :
    widimWith (fun p q : X × Y ↦ max (ρX p.1 q.1) (ρY p.2 q.2)) ε ≤
      widimWith ρX ε + widimWith ρY ε := by
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp (widimWith_lt_top hX hε).ne
  obtain ⟨d₂, hd₂⟩ := ENat.ne_top_iff_exists.mp (widimWith_lt_top hY hε).ne
  rw [← hd₁, ← hd₂, ← Nat.cast_add]
  obtain ⟨r₁, U₁, hU₁o, hU₁c, hU₁m, hU₁d⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover hX).mp hd₁.symm.le
  obtain ⟨r₂, U₂, hU₂o, hU₂c, hU₂m, hU₂d⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover hY).mp hd₂.symm.le
  obtain ⟨hne₁, f₁, hf₁⟩ := exists_momentSkeleton_epsEmbedding hX hU₁o hU₁c hU₁m hU₁d
  obtain ⟨hne₂, f₂, hf₂⟩ := exists_momentSkeleton_epsEmbedding hY hU₂o hU₂c hU₂m hU₂d
  have : CompactSpace (momentSkeletonSet d₁ r₁) :=
    isCompact_iff_compactSpace.mp (isCompact_and_hasCoveringDimLE_momentSkeletonSet d₁ r₁).1
  have : CompactSpace (momentSkeletonSet d₂ r₂) :=
    isCompact_iff_compactSpace.mp (isCompact_and_hasCoveringDimLE_momentSkeletonSet d₂ r₂).1
  have hneProd : Nonempty (momentSkeletonSet d₁ r₁ × momentSkeletonSet d₂ r₂) :=
    @instNonemptyProd _ _ hne₁ hne₂
  exact sInf_le ⟨momentSkeletonSet d₁ r₁ × momentSkeletonSet d₂ r₂, inferInstance, inferInstance,
    inferInstance, hneProd, Prod.map f₁ f₂, hf₁.prodMap hf₂,
    coveringDim_le_iff.mpr (hasCoveringDimLE_prod_momentSkeletonSet d₁ r₁ d₂ r₂)⟩

private lemma widimWith_pi_fin_le :
    ∀ (n : ℕ) {B : Fin (n + 1) → Type u} [∀ k, TopologicalSpace (B k)]
      [∀ k, CompactSpace (B k)] [∀ k, Nonempty (B k)] {ρ : ∀ k, B k → B k → ℝ}
      (_ : ∀ k, TopologicalSpace.IsCompatibleMetric (ρ k)) {ε : ℝ} (_ : 0 < ε),
      widimWith (fun x y : (∀ k : Fin (n + 1), B k) ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ k (x k) (y k)) ε ≤
        ∑ k : Fin (n + 1), widimWith (ρ k) ε
  | 0, B, _, _, _, ρ, _, ε, _ => by
    have hle : widimWith (fun x y : (∀ k : Fin 1, B k) ↦
        Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ k (x k) (y k)) ε ≤
        widimWith (ρ 0) ε :=
      widimWith_le_of_distanceIncreasing (g := fun x ↦ x 0) (continuous_apply 0)
        (fun x x' ↦ Finset.sup'_le _ _ fun k _ ↦ by rw [Fin.eq_zero k])
    simpa using hle
  | n + 1, B, _, _, _, ρ, hρ, ε, hε => by
    let ρInit : (∀ k : Fin (n + 1), B k.castSucc) → (∀ k : Fin (n + 1), B k.castSucc) → ℝ :=
      fun x y ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ k.castSucc (x k) (y k)
    have hρInit : TopologicalSpace.IsCompatibleMetric ρInit :=
      TopologicalSpace.IsCompatibleMetric.pi fun k ↦ hρ k.castSucc
    let g : (∀ k : Fin (n + 2), B k) →
        (∀ k : Fin (n + 1), B k.castSucc) × B (Fin.last (n + 1)) :=
      fun x ↦ (fun k ↦ x k.castSucc, x (Fin.last (n + 1)))
    have hg_cont : Continuous g :=
      (continuous_pi fun k ↦ continuous_apply k.castSucc).prodMk
        (continuous_apply (Fin.last (n + 1)))
    have hg_dist : ∀ x y : (∀ k : Fin (n + 2), B k),
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ k (x k) (y k)) ≤
          max (ρInit (g x).1 (g y).1) (ρ (Fin.last (n + 1)) (g x).2 (g y).2) :=
      fun x y ↦ Finset.sup'_le _ _ fun k _ ↦ Fin.lastCases (le_max_right _ _)
        (fun j ↦ (Finset.le_sup' (fun i : Fin (n + 1) ↦
          ρ i.castSucc (x i.castSucc) (y i.castSucc)) (Finset.mem_univ j)).trans
          (le_max_left _ _)) k
    calc widimWith (fun x y : (∀ k : Fin (n + 2), B k) ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ k (x k) (y k)) ε
        ≤ widimWith (fun p q ↦ max (ρInit p.1 q.1) (ρ (Fin.last (n + 1)) p.2 q.2)) ε :=
          widimWith_le_of_distanceIncreasing hg_cont hg_dist
      _ ≤ widimWith ρInit ε + widimWith (ρ (Fin.last (n + 1))) ε :=
          widimWith_prod_le hρInit (hρ (Fin.last (n + 1))) hε
      _ ≤ (∑ k : Fin (n + 1), widimWith (ρ k.castSucc) ε) +
            widimWith (ρ (Fin.last (n + 1))) ε :=
          add_le_add (widimWith_pi_fin_le n (fun k ↦ hρ k.castSucc) hε) le_rfl
      _ = ∑ k : Fin (n + 2), widimWith (ρ k) ε :=
          (Fin.sum_univ_castSucc fun k : Fin (n + 2) ↦ widimWith (ρ k) ε).symm

/-- **Finite $\ell^\infty$-product subadditivity of Gromov width dimension**: for a nonempty finite
family $((A_i, \rho_i))_{i \in \iota}$ of nonempty compact spaces with compatible metrics and
$\varepsilon > 0$, the $\ell^\infty$ product width dimension is at most
$\sum_{i \in \iota} \mathrm{widim}_\varepsilon(A_i, \rho_i)$. -/
theorem widimWith_pi_le {ι : Type w} [Fintype ι] [Nonempty ι] {A : ι → Type u}
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    {ρ : ∀ i, A i → A i → ℝ} (hρ : ∀ i, TopologicalSpace.IsCompatibleMetric (ρ i))
    {ε : ℝ} (hε : 0 < ε) :
    widimWith (fun x y : (∀ i, A i) ↦
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ i (x i) (y i)) ε ≤
      ∑ i : ι, widimWith (ρ i) ε := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let n : ℕ := Fintype.card ι - 1
  let e : Fin (n + 1) ≃ ι := (Fintype.equivFinOfCardEq (by omega)).symm
  let g : (∀ i : ι, A i) → (∀ k : Fin (n + 1), A (e k)) := fun x k ↦ x (e k)
  have hg_cont : Continuous g := continuous_pi fun k ↦ continuous_apply (e k)
  have hg_dist : ∀ x y : (∀ i : ι, A i),
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ i (x i) (y i)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 1) ↦
          ρ (e k) (g x k) (g y k) := fun x y ↦
    Finset.sup'_le _ _ fun i _ ↦ by
      have hi : ρ i (x i) (y i) = ρ (e (e.symm i)) (g x (e.symm i)) (g y (e.symm i)) := by
        change ρ i (x i) (y i) = ρ (e (e.symm i)) (x (e (e.symm i))) (y (e (e.symm i)))
        rw [e.apply_symm_apply]
      rw [hi]
      exact Finset.le_sup' (fun k : Fin (n + 1) ↦ ρ (e k) (g x k) (g y k))
        (Finset.mem_univ (e.symm i))
  calc widimWith (fun x y : (∀ i, A i) ↦
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ ρ i (x i) (y i)) ε
      ≤ widimWith (fun x y : (∀ k : Fin (n + 1), A (e k)) ↦
          Finset.univ.sup' Finset.univ_nonempty fun k ↦ ρ (e k) (x k) (y k)) ε :=
        widimWith_le_of_distanceIncreasing hg_cont hg_dist
    _ ≤ ∑ k : Fin (n + 1), widimWith (ρ (e k)) ε :=
        widimWith_pi_fin_le n (fun k ↦ hρ (e k)) hε
    _ = ∑ i : ι, widimWith (ρ i) ε := e.sum_comp (fun i ↦ widimWith (ρ i) ε)

/-- For every $\varepsilon > 0$ on a nonempty compact space $(X, \rho)$ with compatible metric
$\rho$, $(\mathrm{widim}_\varepsilon(X, \rho) : \mathrm{WithBot}\,\mathbb{N}_\infty) \le
\dim(X)$. -/
theorem widimWith_le_coveringDim {X : Type u} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    (widimWith ρ ε : WithBot ℕ∞) ≤ coveringDim X := by
  have : TopologicalSpace.MetrizableSpace X := hρ.metrizableSpace
  exact widimWith_le_coveringDim_of_isEpsEmbeddingWith hρ
    (IsEpsEmbeddingWith.id hε hρ.dist_self)

/-- **Supremum recovery of Lebesgue covering dimension**: on a nonempty compact space $(X, \rho)$
with compatible metric $\rho$,
$\sup_{\varepsilon > 0} \mathrm{widim}_\varepsilon(X, \rho) = \dim(X)$. -/
theorem iSup_widimWith_eq_coveringDim {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    (⨆ (ε : ℝ) (_ : 0 < ε), (widimWith ρ ε : WithBot ℕ∞)) = coveringDim X := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ widimWith_le_coveringDim hρ hε) ?_
  set S : WithBot ℕ∞ := ⨆ (ε : ℝ) (_ : 0 < ε), (widimWith ρ ε : WithBot ℕ∞)
  have h0S : ((0 : ℕ∞) : WithBot ℕ∞) ≤ S :=
    (WithBot.coe_le_coe.mpr (zero_le : 0 ≤ widimWith ρ 1)).trans
      (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦ (widimWith ρ ε : WithBot ℕ∞)) 1 zero_lt_one)
  have hne_bot : S ≠ ⊥ := fun hbot ↦ (WithBot.bot_lt_coe (0 : ℕ∞)).not_ge (hbot ▸ h0S)
  obtain ⟨s, hS⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
  rw [← hS]
  by_cases hs : s = ⊤
  · rw [hs]; exact le_top
  · obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hs
    refine coveringDim_le_iff.mpr ?_
    let e := TopologicalSpace.metricCopyHomeomorph hρ
    have : CompactSpace (TopologicalSpace.MetricCopy hρ) := e.symm.compactSpace
    refine (e.hasCoveringDimLE d).mp
      (Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mpr fun ε hε ↦ ?_)
    have hle : widimWith ρ ε ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp <|
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ (widimWith ρ r : WithBot ℕ∞)) ε hε).trans_eq
        hS.symm
    obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
      (widimWith_le_nat_iff_exists_isOpen_cover hρ).mp hle
    refine ⟨r, fun i ↦ e ⁻¹' U i, fun i ↦ (hUo i).preimage e.continuous,
      by rw [← preimage_iUnion, hUc, preimage_univ], fun z ↦ hUmult (e z),
      fun i u hu v hv ↦ hUmesh i (e u) hu (e v) hv⟩

/-- **Small-scale convergence of Gromov width dimension to covering dimension**: as
$\varepsilon \to 0^+$, $(\mathrm{widim}_\varepsilon(X, \rho) : \mathrm{WithBot}\,\mathbb{N}_\infty)$
converges in the order topology to $\dim(X)$. -/
theorem tendsto_widimWith_nhdsGT_zero {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    Tendsto (fun ε : ℝ ↦ (widimWith ρ ε : WithBot ℕ∞)) (𝓝[>] 0) (𝓝 (coveringDim X)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← iSup_widimWith_eq_coveringDim hρ] at ha
    simp only [lt_iSup_iff] at ha
    obtain ⟨ε₀, hε₀, ha₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact ha₀.trans_le (WithBot.coe_le_coe.mpr (widimWith_anti hε.2.le))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (widimWith_le_coveringDim hρ hε).trans_lt hb

end ProductsAndRecovery

end Dynamics

/-! ### Metric specializations and exact width dimension of cubes and coordinate boxes -/

namespace Metric

section MetricWidimAPI

/-- Gromov's metric $\varepsilon$-width dimension $\mathrm{widim}_\varepsilon(X) \in
\mathbb{N}_\infty$ of a pseudometric space $X$. -/
noncomputable abbrev widim (ε : ℝ) (X : Type u) [PseudoMetricSpace X] : ℕ∞ :=
  Dynamics.widimWith (X := X) dist ε

/-- Definitional formula for `Metric.widim`. -/
theorem widim_def (ε : ℝ) (X : Type u) [PseudoMetricSpace X] :
    widim ε X = Dynamics.widimWith (X := X) dist ε := rfl

/-- Scale antitonicity of `Metric.widim`. -/
theorem widim_anti {X : Type u} [PseudoMetricSpace X] {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    widim ε₂ X ≤ widim ε₁ X :=
  Dynamics.widimWith_anti hε

/-- Distance-nondecreasing pullback inequality for `Metric.widim`. -/
theorem widim_le_of_distanceIncreasing {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {g : X → Y}
    (hg_cont : Continuous g) (hg_dist : ∀ x x' : X, dist x x' ≤ dist (g x) (g x')) {ε : ℝ} :
    widim ε X ≤ widim ε Y :=
  Dynamics.widimWith_le_of_distanceIncreasing hg_cont hg_dist

/-- Universe-polymorphic lower bound for `Metric.widim` from any $\varepsilon$-embedding into a
compact metrizable space $P : \mathrm{Type}\,v$. -/
theorem widim_le_coveringDim_of_isEpsEmbedding {X : Type u} {P : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace.MetrizableSpace P]
    {ε : ℝ} {f : X → P} (hf : IsEpsEmbedding ε f) :
    (widim ε X : WithBot ℕ∞) ≤ coveringDim P :=
  Dynamics.widimWith_le_coveringDim_of_isEpsEmbeddingWith
    TopologicalSpace.isCompatibleMetric_dist hf

/-- Open-cover mesh characterization of `Metric.widim` on a nonempty compact metric space. -/
theorem widim_le_nat_iff_exists_isOpen_cover {X : Type u} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {ε : ℝ} {d : ℕ} :
    widim ε X ≤ (d : ℕ∞) ↔
      ∃ (r : ℕ) (U : Fin r → Set X), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
        (∀ x : X, {i : Fin r | x ∈ U i}.ncard ≤ d + 1) ∧
        ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε :=
  Dynamics.widimWith_le_nat_iff_exists_isOpen_cover TopologicalSpace.isCompatibleMetric_dist

/-- Finiteness of `Metric.widim` on any compact metric space for $\varepsilon > 0$. -/
theorem widim_lt_top {X : Type u} [MetricSpace X] [CompactSpace X] {ε : ℝ} (hε : 0 < ε) :
    widim ε X < ⊤ :=
  Dynamics.widimWith_lt_top TopologicalSpace.isCompatibleMetric_dist hε

/-- Attainment of `Metric.widim` as a minimum over compact metrizable spaces in any universe `v`. -/
theorem isLeast_widim {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) :
    IsLeast {dimP : WithBot ℕ∞ | ∃ (P : Type v) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (_ : TopologicalSpace.MetrizableSpace P) (_ : Nonempty P) (f : X → P),
      IsEpsEmbedding ε f ∧ coveringDim P = dimP}
      (widim ε X : WithBot ℕ∞) :=
  Dynamics.isLeast_widimWith TopologicalSpace.isCompatibleMetric_dist hε

/-- Binary product subadditivity of `Metric.widim` on nonempty compact metric spaces. -/
theorem widim_prod_le {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] {ε : ℝ} (hε : 0 < ε) :
    widim ε (X × Y) ≤ widim ε X + widim ε Y := by
  simpa only [widim, ← Prod.dist_eq] using
    Dynamics.widimWith_prod_le (X := X) (Y := Y)
      TopologicalSpace.isCompatibleMetric_dist TopologicalSpace.isCompatibleMetric_dist hε

/-- Finite $\ell^\infty$-product subadditivity of `Metric.widim` on nonempty compact metric
spaces. -/
theorem widim_pi_le {ι : Type w} [Fintype ι] {A : ι → Type u}
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, Nonempty (A i)]
    {ε : ℝ} (hε : 0 < ε) :
    widim ε (∀ i, A i) ≤ ∑ i : ι, widim ε (A i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (∀ i, A i) := ⟨fun x y ↦ funext fun i ↦ hι.elim i⟩
    have hle : (widim ε (∀ i, A i) : WithBot ℕ∞) ≤ 0 :=
      (Dynamics.widimWith_le_coveringDim TopologicalSpace.isCompatibleMetric_dist hε).trans
        (coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton _))
    exact (nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp hle)).trans_le zero_le
  · have hdist : (dist : (∀ i, A i) → (∀ i, A i) → ℝ) =
        fun x y ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (x i) (y i) := by
      ext x y
      exact le_antisymm
        (dist_pi_le_iff'.mpr fun i ↦ Finset.le_sup' (fun j ↦ dist (x j) (y j)) (Finset.mem_univ i))
        (Finset.sup'_le _ _ fun i _ ↦ dist_le_pi_dist x y i)
    rw [widim, hdist]
    exact Dynamics.widimWith_pi_le (fun _ ↦ TopologicalSpace.isCompatibleMetric_dist) hε

/-- Upper bound $(\mathrm{widim}_\varepsilon(X) : \mathrm{WithBot}\,\mathbb{N}_\infty) \le
\dim(X)$ on a nonempty compact metric space for $\varepsilon > 0$. -/
theorem widim_le_coveringDim {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) :
    (widim ε X : WithBot ℕ∞) ≤ coveringDim X :=
  Dynamics.widimWith_le_coveringDim TopologicalSpace.isCompatibleMetric_dist hε

/-- Supremum recovery $\sup_{\varepsilon > 0} \mathrm{widim}_\varepsilon(X) = \dim(X)$ on a
nonempty compact metric space. -/
theorem iSup_widim_eq_coveringDim {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (⨆ (ε : ℝ) (_ : 0 < ε), (widim ε X : WithBot ℕ∞)) = coveringDim X :=
  Dynamics.iSup_widimWith_eq_coveringDim TopologicalSpace.isCompatibleMetric_dist

/-- Convergence $\lim_{\varepsilon \to 0^+} \mathrm{widim}_\varepsilon(X) = \dim(X)$ on a nonempty
compact metric space. -/
theorem tendsto_widim_nhdsGT_zero {X : Type u} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    Tendsto (fun ε : ℝ ↦ (widim ε X : WithBot ℕ∞)) (𝓝[>] 0) (𝓝 (coveringDim X)) :=
  Dynamics.tendsto_widimWith_nhdsGT_zero TopologicalSpace.isCompatibleMetric_dist

end MetricWidimAPI

section CubeAndBoxBounds

private def piIccHomeomorph {m : ℕ} (a b : Fin m → ℝ) :
    (∀ j : Fin m, Set.Icc (a j) (b j)) ≃ₜ Set.Icc a b where
  toFun x := ⟨fun j ↦ (x j).val, fun j ↦ (x j).property.1, fun j ↦ (x j).property.2⟩
  invFun y j := ⟨y.val j, y.property.1 j, y.property.2 j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply j)).subtype_mk _
  continuous_invFun :=
    continuous_pi fun j ↦ ((continuous_apply j).comp continuous_subtypeVal).subtype_mk _

private lemma dist_piIccHomeomorph {m : ℕ} (a b : Fin m → ℝ)
    (x x' : ∀ j : Fin m, Set.Icc (a j) (b j)) :
    dist (piIccHomeomorph a b x) (piIccHomeomorph a b x') = dist x x' :=
  le_antisymm
    ((Subtype.dist_eq _ _).trans_le ((dist_pi_le_iff dist_nonneg).mpr fun j ↦
      dist_le_pi_dist x x' j))
    ((dist_pi_le_iff dist_nonneg).mpr fun j ↦
      dist_le_pi_dist (piIccHomeomorph a b x).val (piIccHomeomorph a b x').val j)

/-- **Exact Gromov width dimension of the $\ell^\infty$ cube** (`Fin n → Set.Icc 0 τ` form): for
$0 < \delta < \tau$ and $n \in \mathbb{N}$,
$\mathrm{widim}_\delta([0, \tau]^n) = n$. -/
theorem widim_pi_Icc_const {δ τ : ℝ} (hδ : 0 < δ) (hδτ : δ < τ) (n : ℕ) :
    widim δ (Fin n → Set.Icc (0 : ℝ) τ) = (n : ℕ∞) := by
  have hτ : 0 < τ := hδ.trans hδτ
  have : Nonempty (Set.Icc (0 : ℝ) τ) := ⟨⟨0, le_rfl, hτ.le⟩⟩
  have hle : widim δ (Fin n → Set.Icc (0 : ℝ) τ) ≤ (n : ℕ∞) := by
    have hdim : coveringDim (Fin n → Set.Icc (0 : ℝ) τ) ≤ (n : WithBot ℕ∞) := by
      rw [(piIccHomeomorph (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ)).coveringDim_congr]
      exact coveringDim_Icc_const_le n 0 τ
    exact WithBot.coe_le_coe.mp ((widim_le_coveringDim hδ).trans hdim)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_antisymm hle zero_le
  · refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    let d : ℕ := n - 1
    have hnd : d + 1 = n := Nat.sub_add_cancel hn
    have hwd : widim δ (Fin n → Set.Icc (0 : ℝ) τ) ≤ (d : ℕ∞) := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le (le_top)).ne
      rw [← hk] at hlt ⊢
      exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
    obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
      widim_le_nat_iff_exists_isOpen_cover.mp hwd
    let Δ := kkmSimplex (Fin (n + 1))
    have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (n + 1)))
    let g : Δ → (Fin n → Set.Icc (0 : ℝ) τ) := fun w i ↦
      ⟨min τ ((n : ℝ) * τ * w.val i.succ),
        le_min hτ.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hτ.le)
          ((mem_kkmSimplex_iff.mp w.property).1 i.succ)),
        min_le_left _ _⟩
    have hg_cont : Continuous g := continuous_pi fun i ↦
      (continuous_const.min ((continuous_const.mul
        ((continuous_apply i.succ).comp continuous_subtypeVal)))).subtype_mk _
    have hface : ∀ m : Fin r, ∃ j : Fin (n + 1), ∀ w : Δ, g w ∈ U m → 0 < w.val j := by
      intro m
      by_contra hno
      push Not at hno
      have hex0 : ∀ j : Fin (n + 1), ∃ w : Δ, g w ∈ U m ∧ w.val j = 0 := fun j ↦ by
        obtain ⟨w, hwU, hwle⟩ := hno j
        exact ⟨w, hwU, le_antisymm hwle ((mem_kkmSimplex_iff.mp w.property).1 j)⟩
      obtain ⟨w₀, hw₀U, hw₀0⟩ := hex0 0
      have hsum_tail : ∑ i : Fin n, w₀.val i.succ = 1 := by
        have h1 := (mem_kkmSimplex_iff.mp w₀.property).2
        rw [Fin.sum_univ_succ, hw₀0, zero_add] at h1
        exact h1
      have hex_i : ∃ i : Fin n, 1 ≤ (n : ℝ) * w₀.val i.succ := by
        by_contra hall_lt
        push Not at hall_lt
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hsum_lt : ∑ i : Fin n, (n : ℝ) * w₀.val i.succ < ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall_lt i
        rw [← Finset.mul_sum, hsum_tail, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_one] at hsum_lt
        exact lt_irrefl _ hsum_lt
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hgw₀ : (g w₀ i₀).val = τ := min_eq_left <| by nlinarith
      obtain ⟨w₁, hw₁U, hw₁0⟩ := hex0 i₀.succ
      have hgw₁ : (g w₁ i₀).val = 0 := by
        change min τ ((n : ℝ) * τ * w₁.val i₀.succ) = 0
        rw [hw₁0, mul_zero]
        exact min_eq_right hτ.le
      have hcoord : τ ≤ dist (g w₀ i₀) (g w₁ i₀) := by
        rw [Subtype.dist_eq, Real.dist_eq, hgw₀, hgw₁, sub_zero, abs_of_pos hτ]
      have hdist_lt : dist (g w₀) (g w₁) < δ := hUmesh m (g w₀) hw₀U (g w₁) hw₁U
      linarith [hcoord.trans (dist_le_pi_dist (g w₀) (g w₁) i₀)]
    choose idx hidx using hface
    let V : Fin (n + 1) → Set Δ := fun j ↦ ⋃ (m : Fin r) (_ : idx m = j), g ⁻¹' U m
    have hVo : ∀ j, IsOpen (V j) := fun j ↦
      isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hUo m).preimage hg_cont
    have hV_sub : ∀ j : Fin (n + 1), ∀ w ∈ V j, 0 < w.val j := fun j w hw ↦ by
      rcases mem_iUnion₂.mp hw with ⟨m, rfl, hwm⟩
      exact hidx m w hwm
    have hVc : (⋃ j, V j) = univ := eq_univ_of_forall fun w ↦ by
      obtain ⟨m, hwm⟩ := mem_iUnion.mp (hUc ▸ mem_univ (g w))
      exact mem_iUnion.mpr ⟨idx m, mem_iUnion₂.mpr ⟨m, rfl, hwm⟩⟩
    have hVcard : ∀ w : Δ, {j : Fin (n + 1) | w ∈ V j}.ncard ≤ n := fun w ↦ by
      have hsub : {j : Fin (n + 1) | w ∈ V j} ⊆ idx '' {m : Fin r | g w ∈ U m} := by
        intro j hj
        rcases mem_iUnion₂.mp hj with ⟨m, rfl, hwm⟩
        exact ⟨m, hwm, rfl⟩
      exact ((Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (toFinite _))).trans
        ((hUmult (g w)).trans_eq hnd)
    obtain ⟨W, -, -, hW_cov, -, hW_cl⟩ :=
      exists_pointFinite_open_closure_subset hVo (pointFinite_of_finite V) hVc
    have hW_ne : ∀ j : Fin (n + 1), (closure (W j)).Nonempty := fun j ↦ by
      let v : Δ := ⟨fun l ↦ if l = j then 1 else 0, by
        rw [mem_kkmSimplex_iff]
        refine ⟨fun l ↦ by by_cases hlj : l = j <;> simp [hlj], by simp⟩⟩
      obtain ⟨l, hvl⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ v)
      have hv_pos : 0 < v.val l := hV_sub l v (hW_cl l (subset_closure hvl))
      have hlj : l = j := by by_contra hne; simp [v, hne] at hv_pos
      subst hlj; exact ⟨v, subset_closure hvl⟩
    have hΔ_closed : IsClosed Δ := (isCompact_kkmSimplex (Fin (n + 1))).isClosed
    let C : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun j ↦ (Subtype.val : Δ → _) '' closure (W j)
    have hC_closed : ∀ j, IsClosed (C j) := fun j ↦
      hΔ_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
    have hcov : ∀ w ∈ Δ, ∃ j, 0 < w j ∧ w ∈ C j := fun w hw ↦ by
      obtain ⟨j, hwj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨w, hw⟩ : Δ))
      exact ⟨j, hV_sub j ⟨w, hw⟩ (hW_cl j (subset_closure hwj)), ⟨w, hw⟩, subset_closure hwj, rfl⟩
    obtain ⟨w, hw, hall⟩ :=
      exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed (fun j ↦ (hW_ne j).image _) hcov
    have hwV : ∀ j : Fin (n + 1), (⟨w, hw⟩ : Δ) ∈ V j := fun j ↦ by
      rcases hall j with ⟨w', hw', heq⟩
      have hww' : w' = ⟨w, hw⟩ := Subtype.ext heq
      exact hW_cl j (hww' ▸ hw')
    have hcard := hVcard ⟨w, hw⟩
    rw [show {j : Fin (n + 1) | (⟨w, hw⟩ : Δ) ∈ V j} = univ from eq_univ_of_forall hwV,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

/-- **Exact Gromov width dimension of the $\ell^\infty$ cube** (`Set.Icc 0 (fun _ ↦ τ)` form): for
$0 < \delta < \tau$ and $n \in \mathbb{N}$,
$\mathrm{widim}_\delta\bigl(\mathrm{Icc}\,0\,(\text{const}\,\tau)\bigr) = n$. -/
theorem widim_Icc_const {δ τ : ℝ} (hδ : 0 < δ) (hδτ : δ < τ) (n : ℕ) :
    widim δ (Set.Icc (0 : Fin n → ℝ) (fun _ ↦ τ)) = (n : ℕ∞) := by
  rw [Pi.zero_def]
  let e := piIccHomeomorph (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ)
  have h1 : widim δ (Fin n → Set.Icc (0 : ℝ) τ) ≤
      widim δ (Set.Icc (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ)) :=
    widim_le_of_distanceIncreasing e.continuous fun x x' ↦
      (dist_piIccHomeomorph (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ) x x').ge
  have h2 : widim δ (Set.Icc (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ)) ≤
      widim δ (Fin n → Set.Icc (0 : ℝ) τ) :=
    widim_le_of_distanceIncreasing e.symm.continuous fun y y' ↦ by
      have heq := dist_piIccHomeomorph (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ τ) (e.symm y) (e.symm y')
      rw [e.apply_symm_apply, e.apply_symm_apply] at heq
      exact heq.le
  exact (le_antisymm h2 h1).trans (widim_pi_Icc_const hδ hδτ n)

/-- Upper bound $\mathrm{widim}_\delta\bigl(\prod_{j=0}^{m-1} [a_j, b_j]\bigr) \le m$ for every
nonempty coordinate box and $\delta > 0$. -/
theorem widim_pi_Icc_le {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j) {δ : ℝ} (hδ : 0 < δ) :
    widim δ (∀ j : Fin m, Set.Icc (a j) (b j)) ≤ (m : ℕ∞) := by
  have : ∀ j, Nonempty (Set.Icc (a j) (b j)) := fun j ↦ ⟨⟨a j, le_rfl, hab j⟩⟩
  have hdim : coveringDim (∀ j : Fin m, Set.Icc (a j) (b j)) ≤ (m : WithBot ℕ∞) := by
    rw [(piIccHomeomorph a b).coveringDim_congr]
    exact coveringDim_Icc_pi_le m a b
  exact WithBot.coe_le_coe.mp ((widim_le_coveringDim hδ).trans hdim)

/-- **Coordinate-box width dimension lower bound**: for $a_j \le b_j$ ($j \in \mathrm{Fin}\,m$) and
$0 < \delta < \tau$, the $\delta$-width dimension of $\prod_{j=0}^{m-1} [a_j, b_j]$ is at least the
number of coordinates of length $b_j - a_j \ge \tau$. -/
theorem widim_pi_Icc_ge_card {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j)
    {δ τ : ℝ} (hδ : 0 < δ) (hδτ : δ < τ) :
    ((Finset.univ.filter fun j : Fin m ↦ τ ≤ b j - a j).card : ℕ∞) ≤
      widim δ (∀ j : Fin m, Set.Icc (a j) (b j)) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ τ ≤ b j - a j
  let e : Fin S.card ≃ S := S.equivFin.symm
  let g : (Fin S.card → Set.Icc (0 : ℝ) τ) → (∀ j : Fin m, Set.Icc (a j) (b j)) :=
    fun x j ↦
      if hj : j ∈ S then
        ⟨a j + (x (e.symm ⟨j, hj⟩)).val,
          le_add_of_nonneg_right (x (e.symm ⟨j, hj⟩)).property.1,
          by
            have hτj : τ ≤ b j - a j := (Finset.mem_filter.mp hj).2
            linarith [(x (e.symm ⟨j, hj⟩)).property.2]⟩
      else
        ⟨a j, le_rfl, hab j⟩
  have hg_cont : Continuous g := continuous_pi fun j ↦ by
    by_cases hj : j ∈ S
    · have hval : Continuous fun x : (Fin S.card → Set.Icc (0 : ℝ) τ) ↦
          a j + (x (e.symm ⟨j, hj⟩)).val :=
        Continuous.add continuous_const
          ((continuous_subtypeVal.comp (continuous_apply (e.symm ⟨j, hj⟩))).congr fun _ ↦ rfl)
      refine (hval.subtype_mk fun x ↦
        ⟨le_add_of_nonneg_right (x (e.symm ⟨j, hj⟩)).property.1, by
          have hτj : τ ≤ b j - a j := (Finset.mem_filter.mp hj).2
          linarith [(x (e.symm ⟨j, hj⟩)).property.2]⟩).congr fun x ↦ ?_
      simp [g, hj]
    · exact (continuous_const (y := (⟨a j, le_rfl, hab j⟩ : Set.Icc (a j) (b j)))).congr
        fun x ↦ by simp [g, hj]
  have hg_dist : ∀ x x' : (Fin S.card → Set.Icc (0 : ℝ) τ), dist x x' ≤ dist (g x) (g x') := by
    intro x x'
    rw [dist_pi_le_iff dist_nonneg]
    intro k
    let j : Fin m := (e k).val
    have hj : j ∈ S := (e k).property
    have hgx : (g x j).val = a j + (x k).val := by simp [g, j, hj]
    have hgx' : (g x' j).val = a j + (x' k).val := by simp [g, j, hj]
    have heq : dist (x k) (x' k) = dist (g x j) (g x' j) := by
      rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hgx, hgx']
      ring_nf
    exact heq.trans_le (dist_le_pi_dist (g x) (g x') j)
  calc (S.card : ℕ∞)
      = widim δ (Fin S.card → Set.Icc (0 : ℝ) τ) := (widim_pi_Icc_const hδ hδτ S.card).symm
    _ ≤ widim δ (∀ j : Fin m, Set.Icc (a j) (b j)) :=
        widim_le_of_distanceIncreasing hg_cont hg_dist

end CubeAndBoxBounds

end Metric
