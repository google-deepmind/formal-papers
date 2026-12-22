module

public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.PointProcess.SubgraphCoupling.IntensitySubgraph
import PaperLib.Probability.PointProcess.SubgraphCoupling.TotalVariation
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Subcritical Regime for Poisson Boolean / Gilbert Percolation

Graph-theoretic foundations, measurability, affine invariance, Poisson superposition, the branching
path-counting lower bound (`v_d⁻¹ ≤ z_c(d)`), and subcritical box-to-boundary crossing decay for
the Poisson–Gilbert connection graph on `EuclideanSpace ℝ (Fin d)`.

## Main declarations
- **Volume & graph**: `unitBallVolume`, `volume_closedBall_eq_unitBallVolume`, `gilbertConfigGraph`,
  `gilbertConfigGraph_adj_iff`, `gilbertConfigGraph_mono`.
- **Chains, paths & clusters**: `HasGilbertChainLen`, `HasGilbertPath`,
  `hasGilbertPath_iff_reachable`, `measurable_tsum_distinctTuples`,
  `measurableSet_hasGilbertChainLen`, `measurableSet_hasGilbertPath`, `gilbertClusterFrom`,
  `gilbertOriginCluster`, `gilbertClusterInfEvent`, `gilbertOriginInfEvent`,
  `mem_gilbertClusterInfEvent_iff_forall_hasGilbertPath`, `measurableSet_gilbertOriginInfEvent`.
- **Symmetries & threshold**: `PointConfig.translate`, `PointConfig.scale`,
  `map_translate_poissonConfigMeasure`, `map_scale_poissonConfigMeasure`,
  `map_union_prod_poissonConfigMeasure`, `poissonConfigMeasure_mono_intensity`,
  `gilbertPercolationProb`, `poissonConfigMeasure_gilbertClusterInfEvent_eq`,
  `gilbertPercolationProb_scaling`, `unitConnectionThreshold`,
  `gilbertPercolationProb_eq_zero_of_mul_lt_unitConnectionThreshold`,
  `unitConnectionThreshold_le_of_pos`.
- **Branching bound & decay**: `poissonConfigMeasure_hasGilbertChainLen_closedBall_le`,
  `gilbertPercolationProb_le_pow`, `gilbertPercolationProb_eq_zero_of_mul_lt_one`,
  `inv_unitBallVolume_le_unitConnectionThreshold`, `unitConnectionThreshold_pos`,
  `poissonConfigMeasure_iInter_hasGilbertPath_le`,
  `tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall`.
- **Witnesses**: `exists_gilbertConfigGraph_adj_and_not_adj`,
  `exists_hasGilbertPath_and_not_hasGilbertPath`, `unitConnectionThreshold_one_ge_half`.
-/
public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Unit ball volume and Gilbert connection graph -/

/-- Volume `v_d` of the closed Euclidean unit ball in `EuclideanSpace ℝ (Fin d)`. -/
def unitBallVolume (d : ℕ) : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

theorem unitBallVolume_def (d : ℕ) :
    unitBallVolume d = (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := (rfl)

@[simp] theorem volume_closedBall_zero_one_eq_ofReal (d : ℕ) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = ENNReal.ofReal (unitBallVolume d) := by
  rw [unitBallVolume_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  ENNReal.toReal_pos ((isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).trans_le
    (measure_mono ball_subset_closedBall)).ne' measure_closedBall_lt_top.ne

theorem unitBallVolume_nonneg (d : ℕ) : 0 ≤ unitBallVolume d := (unitBallVolume_pos d).le

/-- Volume of any closed ball `closedBall x r` (`0 ≤ r`) in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_closedBall_eq_unitBallVolume {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) : volume (closedBall x r) = ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  rw [Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    volume_closedBall_zero_one_eq_ofReal, ← ENNReal.ofReal_mul (pow_nonneg hr d)]

private lemma volume_fin0_univ : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet,
    preimage_univ]; simp [volume_pi]

@[simp, grind =] theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  rw [unitBallVolume_def, show closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = univ by
    ext x; simp [mem_closedBall, Subsingleton.elim x 0], volume_fin0_univ]; simp

@[simp, grind =] theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume_def, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_one, ENNReal.ofReal_one, one_mul,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq, pow_one]
  rw [show √Real.pi / (1 / 2 * √Real.pi) = 2 by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']]
  simp

section PseudoMetricTheory

variable {S : Type*} [PseudoMetricSpace S]

/-- The **Gilbert connection graph** on `ω : PointConfig S` at threshold radius `r : ℝ`: distinct
points `x, y ∈ ω.pts` are adjacent iff `dist x.1 y.1 ≤ r`. -/
def gilbertConfigGraph (r : ℝ) (ω : PointConfig S) : SimpleGraph ω.pts :=
  SimpleGraph.geometricGraph (Subtype.val : ω.pts → S) r

theorem gilbertConfigGraph_def (r : ℝ) (ω : PointConfig S) :
    gilbertConfigGraph r ω = SimpleGraph.geometricGraph (Subtype.val : ω.pts → S) r := (rfl)

@[simp, grind =] theorem gilbertConfigGraph_adj_iff (r : ℝ) (ω : PointConfig S) (x y : ω.pts) :
    (gilbertConfigGraph r ω).Adj x y ↔ x ≠ y ∧ dist x.val y.val ≤ r :=
  SimpleGraph.geometricGraph_adj Subtype.val r x y

theorem gilbertConfigGraph_mono (ω : PointConfig S) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gilbertConfigGraph r₁ ω ≤ gilbertConfigGraph r₂ ω := SimpleGraph.geometricGraph_mono _ hr

theorem gilbertConfigGraph_reachable_mono_radius {ω : PointConfig S} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {x y : ω.pts} (h : (gilbertConfigGraph r₁ ω).Reachable x y) :
    (gilbertConfigGraph r₂ ω).Reachable x y := h.mono (gilbertConfigGraph_mono ω hr)

theorem gilbertConfigGraph_reachable_mono_pts {r : ℝ} {ω₁ ω₂ : PointConfig S}
    (hsub : ω₁.pts ⊆ ω₂.pts) {x y : S} (hx : x ∈ ω₁.pts) (hy : y ∈ ω₁.pts)
    (h : (gilbertConfigGraph r ω₁).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    (gilbertConfigGraph r ω₂).Reachable ⟨x, hsub hx⟩ ⟨y, hsub hy⟩ :=
  h.map (⟨fun u ↦ ⟨u.val, hsub u.property⟩, fun {u v} huv ↦ by
    rw [gilbertConfigGraph_adj_iff] at huv ⊢
    exact ⟨fun h ↦ huv.1 (Subtype.ext (congrArg (Subtype.val : ω₂.pts → S) h)), huv.2⟩⟩ :
    gilbertConfigGraph r ω₁ →g gilbertConfigGraph r ω₂)

/-! ### 2. Simple Gilbert chains, reachability, measurability, and origin percolation event -/

/-- Existence of a simple (pairwise distinct) Gilbert chain of `n` steps (`n + 1` vertices) in
`ω.pts` starting in `A`, ending in `B`, with consecutive distances at most `r`. -/
def HasGilbertChainLen (r : ℝ) (n : ℕ) (A B : Set S) (ω : PointConfig S) : Prop :=
  ∃ t ∈ distinctTuples (n + 1) ω.pts,
    t 0 ∈ A ∧ t (Fin.last n) ∈ B ∧ ∀ i : Fin n, dist (t i.castSucc) (t i.succ) ≤ r

@[grind =] theorem hasGilbertChainLen_iff {r : ℝ} {n : ℕ} {A B : Set S} {ω : PointConfig S} :
    HasGilbertChainLen r n A B ω ↔ ∃ t ∈ distinctTuples (n + 1) ω.pts,
      t 0 ∈ A ∧ t (Fin.last n) ∈ B ∧ ∀ i : Fin n, dist (t i.castSucc) (t i.succ) ≤ r := Iff.rfl

@[simp, grind =] theorem hasGilbertChainLen_zero_iff {r : ℝ} {A B : Set S} {ω : PointConfig S} :
    HasGilbertChainLen r 0 A B ω ↔ ∃ x ∈ ω.pts, x ∈ A ∧ x ∈ B :=
  ⟨fun ⟨t, ht, hA, hB, _⟩ ↦ ⟨t 0, (mem_distinctTuples_iff.mp ht).2 ⟨0, rfl⟩, hA, hB⟩,
   fun ⟨x, hx, hA, hB⟩ ↦ ⟨fun _ ↦ x, mem_distinctTuples_iff.mpr ⟨fun _ _ _ ↦ Fin.ext (by omega),
     fun _ ⟨_, hy⟩ ↦ hy ▸ hx⟩, hA, hB, fun i ↦ Fin.elim0 i⟩⟩

theorem HasGilbertChainLen.mono {r₁ r₂ : ℝ} {n : ℕ} {A₁ A₂ B₁ B₂ : Set S} {ω₁ ω₂ : PointConfig S}
    (hr : r₁ ≤ r₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hω : ω₁.pts ⊆ ω₂.pts)
    (h : HasGilbertChainLen r₁ n A₁ B₁ ω₁) : HasGilbertChainLen r₂ n A₂ B₂ ω₂ :=
  let ⟨t, ht, htA, htB, hstep⟩ := h
  ⟨t, distinctTuples_mono (n + 1) hω ht, hA htA, hB htB, fun i ↦ (hstep i).trans hr⟩

theorem HasGilbertChainLen.truncate {r : ℝ} {m n : ℕ} {A B : Set S} {ω : PointConfig S}
    (hmn : m ≤ n) (h : HasGilbertChainLen r n A B ω) : HasGilbertChainLen r m A univ ω := by
  rcases h with ⟨t, ht, htA, _, hstep⟩; obtain ⟨hinj, hrange⟩ := mem_distinctTuples_iff.mp ht
  exact ⟨t ∘ Fin.castLE (Nat.succ_le_succ hmn), mem_distinctTuples_iff.mpr
    ⟨hinj.comp (Fin.castLE_injective _), (range_comp_subset_range _ _).trans hrange⟩,
    by simpa using htA, mem_univ _, fun i ↦ hstep (Fin.castLE hmn i)⟩

/-- Triangle-inequality distance bound along a chain of `n` steps of length at most `r`. -/
theorem dist_le_mul_of_chain {n : ℕ} {r : ℝ} {t : Fin (n + 1) → S}
    (hstep : ∀ i : Fin n, dist (t i.castSucc) (t i.succ) ≤ r) :
    dist (t 0) (t (Fin.last n)) ≤ (n : ℝ) * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpre := ih (t := Fin.init t) fun i ↦ by simpa [Fin.init] using hstep i.castSucc
    have hlast : dist (t (Fin.last n).castSucc) (t (Fin.last (n + 1))) ≤ r := by
      simpa using hstep (Fin.last n)
    have htri := dist_triangle (t 0) (t (Fin.last n).castSucc) (t (Fin.last (n + 1)))
    simp only [Fin.init, Fin.castSucc_zero] at hpre; push_cast; linarith

/-- Existence of a simple Gilbert path of arbitrary finite length in `ω.pts` from `A` to `B`. -/
def HasGilbertPath (r : ℝ) (A B : Set S) (ω : PointConfig S) : Prop :=
  ∃ n : ℕ, HasGilbertChainLen r n A B ω

@[grind =] theorem hasGilbertPath_iff {r : ℝ} {A B : Set S} {ω : PointConfig S} :
    HasGilbertPath r A B ω ↔ ∃ n : ℕ, HasGilbertChainLen r n A B ω := Iff.rfl

theorem HasGilbertPath.mono {r₁ r₂ : ℝ} {A₁ A₂ B₁ B₂ : Set S} {ω₁ ω₂ : PointConfig S}
    (hr : r₁ ≤ r₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (hω : ω₁.pts ⊆ ω₂.pts)
    (h : HasGilbertPath r₁ A₁ B₁ ω₁) : HasGilbertPath r₂ A₂ B₂ ω₂ :=
  let ⟨n, hn⟩ := h; ⟨n, hn.mono hr hA hB hω⟩

private lemma reachable_of_chain {r : ℝ} {ω : PointConfig S} :
    ∀ {n : ℕ} {t : Fin (n + 1) → S} (ht : t ∈ distinctTuples (n + 1) ω.pts),
      (∀ i : Fin n, dist (t i.castSucc) (t i.succ) ≤ r) →
      (gilbertConfigGraph r ω).Reachable ⟨t 0, (mem_distinctTuples_iff.mp ht).2 ⟨0, rfl⟩⟩
        ⟨t (Fin.last n), (mem_distinctTuples_iff.mp ht).2 ⟨Fin.last n, rfl⟩⟩ := by
  intro n; induction n with
  | zero => intro _ _ _; exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro t ht hstep; obtain ⟨hinj, hrange⟩ := mem_distinctTuples_iff.mp ht
    have hinit : Fin.init t ∈ distinctTuples (n + 1) ω.pts := mem_distinctTuples_iff.mpr
      ⟨fun _ _ hij ↦ Fin.castSucc_inj.mp (hinj hij), fun _ ⟨i, hi⟩ ↦ hi ▸ hrange ⟨i.castSucc, rfl⟩⟩
    exact (by simpa [Fin.init] using ih hinit fun i ↦ by simpa [Fin.init] using hstep i.castSucc :
      (gilbertConfigGraph r ω).Reachable ⟨t 0, hrange ⟨0, rfl⟩⟩
        ⟨t (Fin.last n).castSucc, hrange ⟨(Fin.last n).castSucc, rfl⟩⟩).trans
      (SimpleGraph.Adj.reachable <| (gilbertConfigGraph_adj_iff _ _ _ _).mpr
        ⟨fun h ↦ absurd (congrArg Fin.val (hinj (congrArg Subtype.val h))) (by simp),
         by simpa using hstep (Fin.last n)⟩)

/-- Equivalence between `HasGilbertPath r A B ω` and graph reachability in `gilbertConfigGraph r ω`
between a point in `ω.pts ∩ A` and a point in `ω.pts ∩ B`. -/
theorem hasGilbertPath_iff_reachable {r : ℝ} {A B : Set S} {ω : PointConfig S} :
    HasGilbertPath r A B ω ↔
      ∃ (x y : ω.pts), x.val ∈ A ∧ y.val ∈ B ∧ (gilbertConfigGraph r ω).Reachable x y := by
  constructor
  · rintro ⟨n, t, ht, htA, htB, hstep⟩
    exact ⟨⟨t 0, (mem_distinctTuples_iff.mp ht).2 ⟨0, rfl⟩⟩,
      ⟨t (Fin.last n), (mem_distinctTuples_iff.mp ht).2 ⟨Fin.last n, rfl⟩⟩,
      htA, htB, reachable_of_chain ht hstep⟩
  · rintro ⟨x, y, hxA, hyB, ⟨w⟩⟩; classical
    let p := w.toPath; let n := p.val.length
    refine ⟨n, fun i ↦ (p.val.getVert i.val).val, mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ ?_,
      fun _ ⟨i, hi⟩ ↦ hi ▸
          (p.val.getVert i.val).property⟩, by simpa using hxA, by simpa [n] using hyB,
      fun i ↦ ((gilbertConfigGraph_adj_iff r ω _ _).mp (p.val.adj_getVert_succ i.isLt)).2⟩
    have hlen : p.val.support.length = n + 1 := p.val.length_support
    have hget : p.val.support[i.val]'(by omega) = p.val.support[j.val]'(by omega) := by
      rw [← p.val.getVert_eq_support_getElem (by omega), ← p.val.getVert_eq_support_getElem
          (by omega)]
      exact Subtype.ext hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff p.property.support_nodup).mp hget)

theorem HasGilbertPath.symm {r : ℝ} {A B : Set S} {ω : PointConfig S}
    (h : HasGilbertPath r A B ω) : HasGilbertPath r B A ω :=
  let ⟨x, y, hx, hy, hr⟩ := hasGilbertPath_iff_reachable.mp h
  hasGilbertPath_iff_reachable.mpr ⟨y, x, hy, hx, hr.symm⟩

/-- The Gilbert cluster of `x` in `ω.insertPt x` at connection radius `r`. -/
def gilbertClusterFrom (x : S) (r : ℝ) (ω : PointConfig S) : Set S :=
  {y | ∃ hy : y ∈ (ω.insertPt x).pts,
    (gilbertConfigGraph r (ω.insertPt x)).Reachable ⟨x, by simp⟩ ⟨y, hy⟩}

theorem gilbertClusterFrom_def (x : S) (r : ℝ) (ω : PointConfig S) :
    gilbertClusterFrom x r ω = {y | ∃ hy : y ∈ (ω.insertPt x).pts,
      (gilbertConfigGraph r (ω.insertPt x)).Reachable ⟨x, by simp⟩ ⟨y, hy⟩} := (rfl)

@[simp, grind =] theorem mem_gilbertClusterFrom_iff {x y : S} {r : ℝ} {ω : PointConfig S} :
    y ∈ gilbertClusterFrom x r ω ↔ ∃ hy : y ∈ (ω.insertPt x).pts,
      (gilbertConfigGraph r (ω.insertPt x)).Reachable ⟨x, by simp⟩ ⟨y, hy⟩ := Iff.rfl

theorem mem_gilbertClusterFrom_self (x : S) (r : ℝ) (ω : PointConfig S) :
    x ∈ gilbertClusterFrom x r ω := ⟨by simp, SimpleGraph.Reachable.refl _⟩

theorem gilbertClusterFrom_subset_insertPt (x : S) (r : ℝ) (ω : PointConfig S) :
    gilbertClusterFrom x r ω ⊆ (ω.insertPt x).pts := fun _ ⟨hy, _⟩ ↦ hy

@[simp, grind =] theorem gilbertClusterFrom_insertPt_self (x : S) (r : ℝ) (ω : PointConfig S) :
    gilbertClusterFrom x r (ω.insertPt x) = gilbertClusterFrom x r ω := by
  have h : ((ω.insertPt x).insertPt x).pts = (ω.insertPt x).pts := by rw [PointConfig.insertPt_idem]
  exact Set.ext fun _ ↦
    ⟨fun ⟨hy, hr⟩ ↦ ⟨h.subset hy, gilbertConfigGraph_reachable_mono_pts h.subset (by simp) hy hr⟩,
     fun ⟨hy, hr⟩ ↦ ⟨h.symm.subset hy,
       gilbertConfigGraph_reachable_mono_pts h.symm.subset (by simp) hy hr⟩⟩

theorem gilbertClusterFrom_mono_radius (x : S) (ω : PointConfig S) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gilbertClusterFrom x r₁ ω ⊆ gilbertClusterFrom x r₂ ω :=
  fun _ ⟨hy, h⟩ ↦ ⟨hy, gilbertConfigGraph_reachable_mono_radius hr h⟩

theorem gilbertClusterFrom_mono_pts (x : S) (r : ℝ) {ω₁ ω₂ : PointConfig S}
    (hsub : ω₁.pts ⊆ ω₂.pts) : gilbertClusterFrom x r ω₁ ⊆ gilbertClusterFrom x r ω₂ := by
  have hsub' : (ω₁.insertPt x).pts ⊆ (ω₂.insertPt x).pts := by
    rw [PointConfig.pts_insertPt, PointConfig.pts_insertPt]; exact insert_subset_insert hsub
  exact fun _ ⟨hy, h⟩ ↦ ⟨hsub' hy, gilbertConfigGraph_reachable_mono_pts hsub' (by simp) hy h⟩

private lemma path_cons_of_ne {V : Type*} {G : SimpleGraph V} {u v : V} (hne : v ≠ u)
    (p : G.Path u v) : ∃ w : V, G.Adj u w ∧ ∃ q : G.Walk w v, u ∉ q.support := by
  rcases p with ⟨walk, hpath⟩; cases walk with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj rest => exact ⟨w, hadj, rest, (List.nodup_cons.mp hpath.support_nodup).1⟩

private lemma walk_reachable_sub {x : S} {r : ℝ} {ω : PointConfig S} {a b : (ω.insertPt x).pts}
    (q : (gilbertConfigGraph r (ω.insertPt x)).Walk a b) (hsup : ∀ c ∈ q.support, c.val ∈ ω.pts)
    (ha : a.val ∈ ω.pts) (hb : b.val ∈ ω.pts) :
    (gilbertConfigGraph r ω).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons _ a₂ _ h₁₂ _ ih =>
    have ha₂ : a₂.val ∈ ω.pts := hsup a₂ (by simp)
    have h₁₂' := (gilbertConfigGraph_adj_iff _ _ _ _).mp h₁₂
    exact (SimpleGraph.Adj.reachable <| (gilbertConfigGraph_adj_iff _ _ _ _).mpr
      ⟨fun h ↦ h₁₂'.1 (Subtype.ext (congrArg (Subtype.val : ω.pts → S) h)), h₁₂'.2⟩).trans
      (ih (fun c hc ↦ hsup c (by simp [hc])) ha₂ hb)

/-- For `y ≠ x`, `y ∈ gilbertClusterFrom x r ω` iff `HasGilbertPath r (closedBall x r) {y} ω`. -/
theorem mem_gilbertClusterFrom_iff_hasGilbertPath_of_ne {x y : S} (hxy : y ≠ x) (r : ℝ)
    (ω : PointConfig S) :
    y ∈ gilbertClusterFrom x r ω ↔ HasGilbertPath r (closedBall x r) {y} ω := by
  constructor
  · rintro ⟨hy, ⟨w⟩⟩; classical
    obtain ⟨v, hadj, rest, hx_not⟩ :=
      path_cons_of_ne (fun h ↦ hxy (congrArg Subtype.val h)) w.toPath
    have hadj' := (gilbertConfigGraph_adj_iff r (ω.insertPt x) ⟨x, by simp⟩ v).mp hadj
    have mem_of_ne : ∀ {z : S}, z ∈ (ω.insertPt x).pts → z ≠ x → z ∈ ω.pts := fun hz hzx ↦
      (mem_insert_iff.mp (by simpa [PointConfig.pts_insertPt] using hz)).resolve_left hzx
    have hv_ω := mem_of_ne v.property fun h ↦ hadj'.1 (Subtype.ext h.symm)
    have hy_ω := mem_of_ne hy hxy
    exact hasGilbertPath_iff_reachable.mpr ⟨⟨v.val, hv_ω⟩, ⟨y, hy_ω⟩,
      by rw [mem_closedBall, dist_comm]; exact hadj'.2, mem_singleton y,
      walk_reachable_sub rest (fun a ha ↦ mem_of_ne a.property fun hax ↦
        hx_not (by convert ha using 1; exact Subtype.ext hax.symm)) hv_ω hy_ω⟩
  · intro hpath; rcases hasGilbertPath_iff_reachable.mp hpath with ⟨u, v, huB, hvY, hreach⟩
    have hvy : v.val = y := mem_singleton_iff.mp hvY
    have hsub : ω.pts ⊆ (ω.insertPt x).pts := by
      rw [PointConfig.pts_insertPt]; exact subset_insert x ω.pts
    refine ⟨hvy ▸ hsub v.property, (?_ : (gilbertConfigGraph r
        (ω.insertPt x)).Reachable ⟨x, by simp⟩
      ⟨u.val, hsub u.property⟩).trans ((Subtype.ext hvy : (⟨v.val, hsub v.property⟩ :
          (ω.insertPt x).pts) =
      ⟨y, hvy ▸ hsub v.property⟩) ▸ gilbertConfigGraph_reachable_mono_pts hsub u.property
          v.property hreach)⟩
    by_cases hux : u.val = x
    · exact (Subtype.ext hux.symm : (⟨x, by simp⟩ : (ω.insertPt x).pts) =
        ⟨u.val, hsub u.property⟩) ▸
        SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((gilbertConfigGraph_adj_iff _ _ _ _).mpr
        ⟨fun h ↦ hux (congrArg Subtype.val h).symm, by rw [dist_comm]; exact mem_closedBall.mp huB⟩)

/-- The event that the Gilbert cluster of `x` in `ω.insertPt x` at radius `r` is infinite. -/
def gilbertClusterInfEvent (x : S) (r : ℝ) : Set (PointConfig S) :=
  {ω | (gilbertClusterFrom x r ω).Infinite}

@[simp, grind =] theorem mem_gilbertClusterInfEvent_iff {x : S} {r : ℝ} {ω : PointConfig S} :
    ω ∈ gilbertClusterInfEvent x r ↔ (gilbertClusterFrom x r ω).Infinite := Iff.rfl

@[grind =] theorem gilbertClusterInfEvent_insertPt_self {x : S} {r : ℝ} {ω : PointConfig S} :
    ω.insertPt x ∈ gilbertClusterInfEvent x r ↔ ω ∈ gilbertClusterInfEvent x r := by
  simp [gilbertClusterInfEvent]

theorem gilbertClusterInfEvent_mono_pts {x : S} {r : ℝ} {ω₁ ω₂ : PointConfig S}
    (hsub : ω₁.pts ⊆ ω₂.pts) (h : ω₁ ∈ gilbertClusterInfEvent x r) :
    ω₂ ∈ gilbertClusterInfEvent x r := h.mono (gilbertClusterFrom_mono_pts x r hsub)

theorem gilbertClusterInfEvent_mono_radius (x : S) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gilbertClusterInfEvent x r₁ ⊆ gilbertClusterInfEvent x r₂ :=
  fun _ h ↦ h.mono (gilbertClusterFrom_mono_radius x _ hr)

/-- **König / local-finiteness characterization**: `gilbertClusterFrom x r ω` is infinite iff `ω`
has a simple Gilbert path from `closedBall x r` to `(closedBall x k)ᶜ` for all `k`. -/
theorem mem_gilbertClusterInfEvent_iff_forall_hasGilbertPath {x : S} {r : ℝ} {ω : PointConfig S} :
    ω ∈ gilbertClusterInfEvent x r ↔
      ∀ k : ℕ, HasGilbertPath r (closedBall x r) (closedBall x k)ᶜ ω := by
  constructor
  · intro hinf k
    have hfin : (gilbertClusterFrom x r ω ∩ closedBall x k).Finite :=
      ((ω.insertPt x).finite_inter isBounded_closedBall).subset
        (inter_subset_inter_left _ (gilbertClusterFrom_subset_insertPt x r ω))
    obtain ⟨y, hyC, hyNot⟩ := (hinf.sdiff hfin).nonempty
    have hyCompl : y ∉ closedBall x k := fun hmem ↦ hyNot ⟨hyC, hmem⟩
    exact ((mem_gilbertClusterFrom_iff_hasGilbertPath_of_ne
      (fun heq ↦ hyCompl (by simp [heq, mem_closedBall])) r ω).mp hyC).mono
      le_rfl Subset.rfl (singleton_subset_iff.mpr hyCompl) Subset.rfl
  · intro hpath; by_contra hfin; rw [mem_gilbertClusterInfEvent_iff, Set.not_infinite] at hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.subset_closedBall x; obtain ⟨k, hk⟩ := exists_nat_ge R
    obtain ⟨u, y, huB, hyCompl, hreach⟩ := (hasGilbertPath_iff_reachable).mp (hpath k)
    exact hyCompl (closedBall_subset_closedBall hk (hR
      ((mem_gilbertClusterFrom_iff_hasGilbertPath_of_ne
        (fun heq ↦ hyCompl (by simp [heq, mem_closedBall])) r ω).mpr
        (hasGilbertPath_iff_reachable.mpr ⟨u, y, huB, mem_singleton _, hreach⟩))))

private def chainTupleSet (r : ℝ) (n : ℕ) (A B : Set S) : Set (Fin (n + 1) → S) :=
  {t | t 0 ∈ A ∧ t (Fin.last n) ∈ B ∧ ∀ i : Fin n, dist (t i.castSucc) (t i.succ) ≤ r}

private lemma gilbertClusterFrom_map_equiv (e : S ≃ S) {c : ℝ} (hc : 0 < c)
    (hdist : ∀ a b : S, dist (e a) (e b) = c * dist a b) (x : S) (r : ℝ) (ω η : PointConfig S)
    (hpts : η.pts = e '' ω.pts) :
    gilbertClusterFrom (e x) (c * r) η = e '' gilbertClusterFrom x r ω := by
  have hins : (η.insertPt (e x)).pts = e '' (ω.insertPt x).pts := by
    rw [PointConfig.pts_insertPt, PointConfig.pts_insertPt, hpts, image_insert_eq]
  have hmem : ∀ {z : S}, z ∈ (η.insertPt (e x)).pts → e.symm z ∈ (ω.insertPt x).pts := fun hz ↦ by
    rw [hins] at hz; rcases hz with ⟨u, hu, rfl⟩; simpa using hu
  ext y; simp only [mem_gilbertClusterFrom_iff, mem_image]; constructor
  · rintro ⟨hy, hreach⟩; refine ⟨e.symm y, ⟨hmem hy, ?_⟩, e.apply_symm_apply y⟩
    simpa using hreach.map (⟨fun u ↦ ⟨e.symm u.val, hmem u.property⟩, fun {a b} hab ↦ by
      rw [gilbertConfigGraph_adj_iff] at hab ⊢
      have hd := hdist (e.symm a.val) (e.symm b.val); simp only [Equiv.apply_symm_apply] at hd
      exact ⟨fun h ↦ hab.1 (Subtype.ext (e.symm.injective (congrArg Subtype.val h))),
        le_of_mul_le_mul_left (hd ▸ hab.2) hc⟩⟩ :
      gilbertConfigGraph (c * r) (η.insertPt (e x)) →g gilbertConfigGraph r (ω.insertPt x))
  · rintro ⟨u, ⟨hu, hreach⟩, rfl⟩; refine ⟨by rw [hins]; exact ⟨u, hu, rfl⟩, ?_⟩
    simpa using hreach.map (⟨fun a ↦ ⟨e a.val, by rw [hins]; exact ⟨a.val, a.property, rfl⟩⟩,
      fun {a b} hab ↦ by
        rw [gilbertConfigGraph_adj_iff] at hab ⊢
        exact ⟨fun h ↦ hab.1 (Subtype.ext (e.injective (congrArg Subtype.val h))),
          by rw [hdist]; exact mul_le_mul_of_nonneg_left hab.2 hc.le⟩⟩ :
      gilbertConfigGraph r (ω.insertPt x) →g gilbertConfigGraph (c * r) (η.insertPt (e x)))

end PseudoMetricTheory

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] {m : ℕ}
    {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_; rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
  · convert hv using 1; ext a; simp

private lemma measurable_sumToMeasure {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] :
    Measurable fun p : PointConfig S × PointConfig S ↦ p.1.toMeasure + p.2.toMeasure :=
  (PointConfig.measurable_toMeasure.comp measurable_fst).add
    (PointConfig.measurable_toMeasure.comp measurable_snd)

private lemma measurable_tsum_pts_prod {S X : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] [MeasurableSpace X] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    rw [show (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val)) =
        fun p ↦ ⨆ k : ℕ, ∑' y : ↑(p.2.pts ∩ closedBall x₀ k), g (p.1, y.val) by
      ext ⟨a, ω⟩; refine le_antisymm ?_ (iSup_le fun k ↦ tsum_comp_le_tsum_of_injective
        (f := fun y : ↑(ω.pts ∩ closedBall x₀ k) ↦ (⟨y.val, y.property.1⟩ : ω.pts))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ω.pts → S) h)) (fun y ↦ g (a, y.val)))
      rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
      obtain ⟨R, hR⟩ := ((F.finite_toSet.image Subtype.val).isBounded).subset_closedBall x₀
      obtain ⟨k, hk⟩ := exists_nat_ge R
      let emb : {u : ω.pts // u ∈ F} → ↑(ω.pts ∩ closedBall x₀ k) := fun u ↦
        ⟨u.val.val, u.val.property, closedBall_subset_closedBall hk (hR ⟨u.val, u.property, rfl⟩)⟩
      calc ∑ u ∈ F, g (a, u.val) = ∑' u : {u : ω.pts // u ∈ F}, g (a, (emb u).val) := by
              rw [tsum_fintype, ← Finset.sum_coe_sort F (fun u ↦ g (a, u.val))]
        _ ≤ ∑' y : ↑(ω.pts ∩ closedBall x₀ k), g (a, y.val) := tsum_comp_le_tsum_of_injective
              (f := emb) (fun _ _ h ↦ Subtype.ext (Subtype.ext
                (congrArg (Subtype.val : ↑(ω.pts ∩ _) → S) h))) (fun y ↦ g (a, y.val))
        _ ≤ _ := le_iSup (fun m : ℕ ↦ ∑' y : ↑(ω.pts ∩ closedBall x₀ m), g (a, y.val)) k]
    exact Measurable.iSup fun _ ↦
      measurable_tsum_window_prod isBounded_closedBall measurableSet_closedBall hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

section ProperBorelTheory

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

private lemma measurable_tsum_distinctTuples_param (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.val) := by
  induction m with
  | zero =>
    intro _ F hF
    convert hF.comp (measurable_fst.prodMk (measurable_const (a := Fin.elim0))) using 1
    ext ⟨_, ω⟩
    exact tsum_eq_single (⟨Fin.elim0, by simp [distinctTuples_zero]⟩ : distinctTuples 0 ω.pts)
      fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2 (q.1 (Fin.last k)))
    have hF' : Measurable F' := hF.comp
      (((Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.castSucc).comp
        measurable_fst).prodMk (measurable_snoc_pair measurable_snd
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.val q.2)) =
        (fun r : (Fin (k + 1) → S) × PointConfig S ↦
          ∑' x : distinctTuples m r.2.pts, F' (r.1, x.val)) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_; dsimp only [F', mapG, comp_apply]
      rw [show Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a by ext i; simp [Fin.init],
        Fin.snoc_last]
    convert (measurable_tsum_pts_prod (X := (Fin k → S) × PointConfig S)
      (hG_eq ▸ (ih hF').comp hmapG)).comp (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z _ ↦ F (a, z))

/-- For any measurable `F : (Fin m → S) → ℝ≥0∞` on a proper metric Borel space `S`, the sum over
ordered distinct `m`-tuples `ω ↦ ∑' x : distinctTuples m ω.pts, F x.1` is measurable. -/
theorem measurable_tsum_distinctTuples (m : ℕ) {F : (Fin m → S) → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω : PointConfig S ↦ ∑' x : distinctTuples m ω.pts, F x.val :=
  (measurable_tsum_distinctTuples_param (S := S) m (k := 0)
    (F := fun p : (Fin 0 → S) × (Fin m → S) ↦ F p.2) (hF.comp measurable_snd)).comp
    ((measurable_const (a := (Fin.elim0 : Fin 0 → S))).prodMk measurable_id)

private lemma measurableSet_chainTupleSet (r : ℝ) (n : ℕ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (chainTupleSet r n A B) := by
  rw [show chainTupleSet r n A B = ((fun t : Fin (n + 1) → S ↦ t 0) ⁻¹' A) ∩
      ((fun t : Fin (n + 1) → S ↦ t (Fin.last n)) ⁻¹' B) ∩
      ⋂ i : Fin n, {t : Fin (n + 1) → S | dist (t i.castSucc) (t i.succ) ≤ r} by
    ext t; simp [chainTupleSet, and_assoc]]
  exact ((hA.preimage (measurable_pi_apply 0)).inter
    (hB.preimage (measurable_pi_apply (Fin.last n)))).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le
      (measurable_dist.comp ((measurable_pi_apply i.castSucc).prodMk (measurable_pi_apply i.succ)))
      measurable_const)

/-- Measurability of `{ω | HasGilbertChainLen r n A B ω}` for Borel sets `A, B`. -/
theorem measurableSet_hasGilbertChainLen (r : ℝ) (n : ℕ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {ω : PointConfig S | HasGilbertChainLen r n A B ω} := by
  let g : (Fin (n + 1) → S) → ℝ≥0∞ := (chainTupleSet r n A B).indicator 1
  rw [show {ω : PointConfig S | HasGilbertChainLen r n A B ω} =
      {ω : PointConfig S | (0 : ℝ≥0∞) < ∑' t : distinctTuples (n + 1) ω.pts, g t.val} by
    ext ω; simp only [mem_ofPred_eq, HasGilbertChainLen, pos_iff_ne_zero, ne_eq, tsum_eq_zero_iff,
      not_forall]
    exact ⟨fun ⟨t, ht, h0, hL, hst⟩ ↦ ⟨⟨t, ht⟩, by simp [g, chainTupleSet, h0, hL, hst]⟩,
      fun ⟨⟨t, ht⟩, hne⟩ ↦ by_contra fun hnot ↦ hne (indicator_of_notMem
        (fun (h : t ∈ chainTupleSet r n A B) ↦ hnot ⟨t, ht, h.1, h.2.1, h.2.2⟩) _)⟩]
  exact measurableSet_lt measurable_const (measurable_tsum_distinctTuples (S := S) (n + 1)
    (measurable_one.indicator (measurableSet_chainTupleSet r n hA hB)))

/-- Measurability of `{ω | HasGilbertPath r A B ω}` for Borel sets `A, B`. -/
theorem measurableSet_hasGilbertPath (r : ℝ) {A B : Set S}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet {ω : PointConfig S | HasGilbertPath r A B ω} := by
  rw [show {ω : PointConfig S | HasGilbertPath r A B ω} =
    ⋃ n : ℕ, {ω : PointConfig S | HasGilbertChainLen r n A B ω} by ext ω; simp [HasGilbertPath]]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_hasGilbertChainLen r n hA hB

/-- Measurability of `gilbertClusterInfEvent x r` on any proper metric Borel space `S`. -/
theorem measurableSet_gilbertClusterInfEvent (x : S) (r : ℝ) :
    MeasurableSet (gilbertClusterInfEvent x r) := by
  rw [show gilbertClusterInfEvent x r = ⋂ k : ℕ, {ω : PointConfig S |
    HasGilbertPath r (closedBall x r) (closedBall x k)ᶜ ω} by
    ext ω; rw [mem_iInter]; exact mem_gilbertClusterInfEvent_iff_forall_hasGilbertPath]
  exact MeasurableSet.iInter fun _ ↦
    measurableSet_hasGilbertPath r measurableSet_closedBall measurableSet_closedBall.compl

private lemma map_eq_of_isPoissonRandomMeasure_toMeasure {P₁ P₂ : Measure (PointConfig S)}
    {f : PointConfig S → PointConfig S} (hf : Measurable f) {Λ : Measure S}
    (h1 : IsPoissonRandomMeasure P₁ (PointConfig.toMeasure ∘ f) Λ)
    (h2 : IsPoissonRandomMeasure P₂ PointConfig.toMeasure Λ) : P₁.map f = P₂ := by
  have hpush := congrArg (fun M : Measure (Measure S) ↦ M.map PointConfig.ofMeasure) (h1.map_eq h2)
  rw [Measure.map_map PointConfig.measurable_ofMeasure (PointConfig.measurable_toMeasure.comp hf),
    Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure] at hpush
  simpa [show PointConfig.ofMeasure ∘ (PointConfig.toMeasure ∘ f) = f from funext fun _ ↦ by simp,
    show (PointConfig.ofMeasure ∘ PointConfig.toMeasure : PointConfig S → PointConfig S) = id from
      funext fun _ ↦ by simp] using hpush

private lemma isPoissonRandomMeasure_prod_add (z₁ z₂ : ℝ≥0) (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] :
    IsPoissonRandomMeasure ((poissonConfigMeasure z₁ ν).prod (poissonConfigMeasure z₂ ν))
      (fun p : PointConfig S × PointConfig S ↦ p.1.toMeasure + p.2.toMeasure) ((z₁ + z₂) • ν) := by
  let P₁ := poissonConfigMeasure z₁ ν; let P₂ := poissonConfigMeasure z₂ ν; let P := P₁.prod P₂
  have hproj {w : ℝ≥0} {π : PointConfig S × PointConfig S → PointConfig S} (hπ : Measurable π)
      (hmap : P.map π = poissonConfigMeasure w ν) :
      IsPoissonRandomMeasure P (PointConfig.toMeasure ∘ π) (w • ν) :=
    (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure w ν).of_identDistrib
      (PointConfig.measurable_toMeasure.comp hπ) ⟨PointConfig.measurable_toMeasure.aemeasurable,
        (PointConfig.measurable_toMeasure.comp hπ).aemeasurable, by
          rw [← Measure.map_map PointConfig.measurable_toMeasure hπ, hmap]⟩
  have h1 := hproj (w := z₁) measurable_fst (by rw [Measure.map_fst_prod, measure_univ, one_smul])
  have h2 := hproj (w := z₂) measurable_snd (by rw [Measure.map_snd_prod, measure_univ, one_smul])
  let N : Bool → PointConfig S × PointConfig S → Measure S :=
    fun b p ↦ if b then p.1.toMeasure else p.2.toMeasure
  let Λ : Bool → Measure S := fun b ↦ if b then z₁ • ν else z₂ • ν
  have hind : iIndepFun N P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
    by_cases hT : true ∈ s <;> by_cases hF : false ∈ s
    · rw [show s = {true, false} from Finset.ext fun b ↦ by cases b <;> simp [hT, hF],
        Finset.prod_pair (by decide : true ≠ false),
        show (⋂ i ∈ ({true, false} : Finset Bool), N i ⁻¹' sets i) =
          (N true ⁻¹' sets true) ∩ (N false ⁻¹' sets false) by ext p; simp [and_comm]]
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_prod (μ := P₁) (ν := P₂)
        PointConfig.measurable_toMeasure PointConfig.measurable_toMeasure)
        _ _ (hsets true hT) (hsets false hF)
    · rw [show s = {true} from Finset.ext fun b ↦ by cases b <;> simp [hT, hF]]; simp
    · rw [show s = {false} from Finset.ext fun b ↦ by cases b <;> simp [hT, hF]]; simp
    · rw [show s = ∅ from Finset.ext fun b ↦ by cases b <;> simp [hT, hF]]; simp
  simpa only [show (fun p : PointConfig S × PointConfig S ↦ ∑ b ∈ Finset.univ, N b p) =
      fun p ↦ p.1.toMeasure + p.2.toMeasure from funext fun p ↦ by simp [N],
    show (∑ b ∈ (Finset.univ : Finset Bool), Λ b) = (z₁ + z₂) • ν by simp [Λ, add_smul]] using
    isPoissonRandomMeasure_finsetSum (s := (Finset.univ : Finset Bool)) (N := N) (Λ := Λ)
      (fun b _ ↦ match b with | false => h2 | true => h1) (hind.precomp Subtype.val_injective)

private lemma ae_ofMeasure_add_eq_union (z₁ z₂ : ℝ≥0) (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] :
    (fun p : PointConfig S × PointConfig S ↦
      PointConfig.ofMeasure (p.1.toMeasure + p.2.toMeasure)) =ᵐ[
      (poissonConfigMeasure z₁ ν).prod (poissonConfigMeasure z₂ ν)]
      fun p ↦ p.1.union p.2 := by
  have : NullSingletonClass ((z₁ + z₂) • ν) := ⟨fun _ ↦ by simp⟩
  have hlaw := ae_isSimpleLocallyFiniteIntegerValued_poissonLaw ((z₁ + z₂) • ν)
  rw [← (isPoissonRandomMeasure_prod_add z₁ z₂ ν).map_eq_poissonLaw] at hlaw
  have h0 : ((poissonConfigMeasure z₁ ν).prod (poissonConfigMeasure z₂ ν))
      ((fun p : PointConfig S × PointConfig S ↦ p.1.toMeasure + p.2.toMeasure) ⁻¹'
        {μ : Measure S | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1}ᶜ) = 0 := by
    rw [← Measure.map_apply measurable_sumToMeasure
      measurableSet_isSimpleLocallyFiniteIntegerValued.compl]; exact ae_iff.mp hlaw
  filter_upwards [compl_mem_ae_iff.mpr h0] with p hp
  simp only [mem_compl_iff, mem_preimage, not_not, mem_ofPred_eq] at hp
  have hdisj : Disjoint p.1.pts p.2.pts := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have hle := hp.2.2 x; simp [add_apply, hx1, hx2] at hle; norm_num at hle
  have hmeq : p.1.toMeasure + p.2.toMeasure = (p.1.union p.2).toMeasure := by
    ext A hA; simp only [add_apply, PointConfig.toMeasure_apply _ hA, PointConfig.pts_union,
      union_inter_distrib_right]
    rw [encard_union_eq (hdisj.mono inter_subset_left inter_subset_left), ENat.toENNReal_add]
  change PointConfig.ofMeasure (p.1.toMeasure + p.2.toMeasure) = p.1.union p.2
  rw [hmeq, PointConfig.ofMeasure_toMeasure]

/-- **Poisson superposition on `PointConfig S`**: the pointwise union of two independent Poisson
configurations of intensities `z₁ • ν` and `z₂ • ν` has law `poissonConfigMeasure (z₁ + z₂) ν`. -/
theorem map_union_prod_poissonConfigMeasure (z₁ z₂ : ℝ≥0) (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] :
    ((poissonConfigMeasure z₁ ν).prod (poissonConfigMeasure z₂ ν)).map
        (fun p : PointConfig S × PointConfig S ↦ p.1.union p.2) =
      poissonConfigMeasure (z₁ + z₂) ν := by
  rw [← Measure.map_congr (ae_ofMeasure_add_eq_union z₁ z₂ ν),
    show (fun p : PointConfig S × PointConfig S ↦
        PointConfig.ofMeasure (p.1.toMeasure + p.2.toMeasure)) =
      PointConfig.ofMeasure ∘ (fun p ↦ p.1.toMeasure + p.2.toMeasure) from rfl,
    ← Measure.map_map PointConfig.measurable_ofMeasure measurable_sumToMeasure,
    (isPoissonRandomMeasure_prod_add z₁ z₂ ν).map_eq_poissonLaw, poissonConfigMeasure_def]

/-- **Intensity monotonicity for upward-closed events**: if `E` is Borel measurable and closed
under adding points, then `z₁ ≤ z₂` implies `poissonConfigMeasure z₁ ν E ≤ ... z₂ ν E`. -/
theorem poissonConfigMeasure_mono_intensity {ν : Measure S} [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] {z₁ z₂ : ℝ≥0} (hz : z₁ ≤ z₂) {E : Set (PointConfig S)}
    (hEm : MeasurableSet E)
    (hmono : ∀ ⦃ω₁ ω₂ : PointConfig S⦄, ω₁.pts ⊆ ω₂.pts → ω₁ ∈ E → ω₂ ∈ E) :
    poissonConfigMeasure z₁ ν E ≤ poissonConfigMeasure z₂ ν E := by
  let δ : ℝ≥0 := z₂ - z₁; let P := (poissonConfigMeasure z₁ ν).prod (poissonConfigMeasure δ ν)
  have hlaw : P.map (PointConfig.ofMeasure ∘ fun p ↦ p.1.toMeasure + p.2.toMeasure) =
      poissonConfigMeasure z₂ ν := by
    rw [← add_tsub_cancel_of_le hz,
      ← Measure.map_map PointConfig.measurable_ofMeasure measurable_sumToMeasure,
      (isPoissonRandomMeasure_prod_add z₁ δ ν).map_eq_poissonLaw, poissonConfigMeasure_def]
  rw [← hlaw, Measure.map_apply (PointConfig.measurable_ofMeasure.comp measurable_sumToMeasure) hEm]
  calc poissonConfigMeasure z₁ ν E = P (Prod.fst ⁻¹' E) := by
          rw [← Measure.map_apply measurable_fst hEm, Measure.map_fst_prod, measure_univ, one_smul]
    _ ≤ P ((PointConfig.ofMeasure ∘ fun p ↦ p.1.toMeasure + p.2.toMeasure) ⁻¹' E) :=
          measure_mono_ae <| (ae_ofMeasure_add_eq_union z₁ δ ν).mono fun p hp hmem ↦ by
            dsimp only at hp; change PointConfig.ofMeasure (p.1.toMeasure + p.2.toMeasure) ∈ E
            rw [hp]; exact hmono (by rw [PointConfig.pts_union]; exact subset_union_left) hmem

end ProperBorelTheory

/-- The Gilbert cluster of the origin `0 ∈ EuclideanSpace ℝ (Fin d)`. -/
def gilbertOriginCluster (d : ℕ) (r : ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) := gilbertClusterFrom 0 r ω

theorem gilbertOriginCluster_def (d : ℕ) (r : ℝ) (ω : PointConfig (EuclideanSpace ℝ (Fin d))) :
    gilbertOriginCluster d r ω = gilbertClusterFrom 0 r ω := (rfl)

@[simp, grind =] theorem mem_gilbertOriginCluster_iff {d : ℕ} {r : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ gilbertOriginCluster d r ω ↔ y ∈ gilbertClusterFrom 0 r ω := Iff.rfl

/-- The origin percolation event in `EuclideanSpace ℝ (Fin d)` at connection radius `r`. -/
def gilbertOriginInfEvent (d : ℕ) (r : ℝ) : Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
  gilbertClusterInfEvent 0 r

theorem gilbertOriginInfEvent_def (d : ℕ) (r : ℝ) :
    gilbertOriginInfEvent d r = gilbertClusterInfEvent 0 r := (rfl)

@[simp, grind =] theorem mem_gilbertOriginInfEvent_iff {d : ℕ} {r : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} :
    ω ∈ gilbertOriginInfEvent d r ↔ (gilbertOriginCluster d r ω).Infinite := Iff.rfl

theorem mem_gilbertOriginInfEvent_iff_forall_hasGilbertPath {d : ℕ} {r : ℝ}
    {ω : PointConfig (EuclideanSpace ℝ (Fin d))} :
    ω ∈ gilbertOriginInfEvent d r ↔
      ∀ k : ℕ, HasGilbertPath r (closedBall 0 r) (closedBall 0 k)ᶜ ω :=
  mem_gilbertClusterInfEvent_iff_forall_hasGilbertPath

theorem measurableSet_gilbertOriginInfEvent (d : ℕ) (r : ℝ) :
    MeasurableSet (gilbertOriginInfEvent d r) := measurableSet_gilbertClusterInfEvent 0 r

theorem gilbertOriginInfEvent_mono_pts {d : ℕ} {r : ℝ}
    {ω₁ ω₂ : PointConfig (EuclideanSpace ℝ (Fin d))} (hsub : ω₁.pts ⊆ ω₂.pts)
    (h : ω₁ ∈ gilbertOriginInfEvent d r) : ω₂ ∈ gilbertOriginInfEvent d r :=
  gilbertClusterInfEvent_mono_pts hsub h

theorem gilbertOriginInfEvent_mono_radius (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gilbertOriginInfEvent d r₁ ⊆ gilbertOriginInfEvent d r₂ :=
  gilbertClusterInfEvent_mono_radius 0 hr

theorem gilbertOriginInfEvent_eq_empty_of_nonpos (d : ℕ) {r : ℝ} (hr : r ≤ 0) :
    gilbertOriginInfEvent d r = ∅ := by
  ext ω; simp only [mem_gilbertOriginInfEvent_iff, mem_empty_iff_false, iff_false, Set.not_infinite]
  refine (finite_singleton (0 : EuclideanSpace ℝ (Fin d))).subset fun _ ⟨_, ⟨w⟩⟩ ↦ ?_
  cases w with
  | nil => exact mem_singleton 0
  | @cons _ _ _ hadj _ =>
    rw [gilbertConfigGraph_adj_iff] at hadj
    exact absurd (Subtype.ext (dist_le_zero.mp (hadj.2.trans hr))) hadj.1

@[simp] theorem gilbertOriginInfEvent_zero_dim (r : ℝ) : gilbertOriginInfEvent 0 r = ∅ :=
  by ext ω; simp [Set.toFinite]

/-! ### 3. Affine configuration maps, Poisson invariance, and critical threshold -/

/-- Translate every point of a locally finite configuration `ω` by `v`. -/
def PointConfig.translate {E : Type*} [NormedAddCommGroup E] (v : E) (ω : PointConfig E) :
    PointConfig E :=
  ⟨(· + v) '' ω.pts, isLocallyFiniteSet_iff.mpr fun _ hΛb ↦ by
    obtain ⟨R, hR⟩ := hΛb.subset_closedBall v; rw [← image_inter_preimage]
    exact (ω.finite_inter (isBounded_closedBall (x := (0 : E)) (r := R).subset
      fun x hx ↦ by simpa [mem_closedBall, dist_eq_norm] using hR hx)).image _⟩

@[simp, grind =] theorem PointConfig.pts_translate {E : Type*} [NormedAddCommGroup E] (v : E)
    (ω : PointConfig E) : (ω.translate v).pts = (· + v) '' ω.pts := (rfl)

/-- Scaling every point of a locally finite configuration `ω` by a nonzero real scalar `c ≠ 0`. -/
def PointConfig.scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (ω : PointConfig E) : PointConfig E :=
  ⟨(c • ·) '' ω.pts, isLocallyFiniteSet_iff.mpr fun _ hΛb ↦ by
    obtain ⟨R, hR⟩ := hΛb.subset_closedBall 0; rw [← image_inter_preimage]
    refine (ω.finite_inter (isBounded_closedBall (x := (0 : E)) (r := |c|⁻¹ * R).subset
      fun x hx ↦ ?_)).image _
    rw [mem_closedBall, dist_zero_right]
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mpr (by
      simpa [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs] using hR hx)⟩

@[simp, grind =] theorem PointConfig.pts_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (ω : PointConfig E) : (PointConfig.scale hc ω).pts = (c • ·) '' ω.pts :=
  (rfl)

private lemma toMeasure_image_eq_map {S : Type*} [Bornology S] [MeasurableSpace S] (f : S → S)
    (hf_inj : Injective f) (hf_meas : Measurable f) (ω η : PointConfig S)
    (hpts : η.pts = f '' ω.pts) : η.toMeasure = ω.toMeasure.map f := by
  ext A hA; rw [η.toMeasure_apply hA, Measure.map_apply hf_meas hA, ω.toMeasure_apply (hf_meas hA),
    hpts, ← image_inter_preimage, hf_inj.injOn.encard_image]

private lemma mem_gilbertClusterInfEvent_iff_translate {E : Type*} [NormedAddCommGroup E]
    (x : E) (r : ℝ) (ω : PointConfig E) :
    ω ∈ gilbertClusterInfEvent x r ↔ ω.translate (-x) ∈ gilbertClusterInfEvent 0 r := by
  have hcl := gilbertClusterFrom_map_equiv (Equiv.addRight (-x)) one_pos
    (fun a b ↦ by simp [dist_add_right]) x r ω (ω.translate (-x)) (PointConfig.pts_translate _ _)
  simp only [Equiv.coe_addRight, add_neg_cancel, one_mul] at hcl
  simp only [mem_gilbertClusterInfEvent_iff, hcl]
  exact ⟨fun h ↦ h.image (add_left_injective (-x)).injOn, fun h ↦ h.of_image⟩

section NormedMeasurable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_of_image_pts {g : PointConfig E → PointConfig E} {f : E → E}
    (hf_inj : Injective f) (hf_meas : Measurable f) (hpts : ∀ ω, (g ω).pts = f '' ω.pts) :
    Measurable g := by
  rw [show g = fun ω ↦ PointConfig.ofMeasure (ω.toMeasure.map f) from funext fun ω ↦ by
    rw [← toMeasure_image_eq_map f hf_inj hf_meas ω (g ω) (hpts ω),
      PointConfig.ofMeasure_toMeasure]]
  exact PointConfig.measurable_ofMeasure.comp
    ((Measure.measurable_map _ hf_meas).comp PointConfig.measurable_toMeasure)

theorem measurable_translate (v : E) :
    Measurable (PointConfig.translate v : PointConfig E → PointConfig E) :=
  measurable_of_image_pts (add_left_injective v) (measurable_add_const v)
    (PointConfig.pts_translate _)

theorem measurable_scale {c : ℝ} (hc : c ≠ 0) :
    Measurable (PointConfig.scale hc : PointConfig E → PointConfig E) :=
  measurable_of_image_pts (smul_right_injective E hc) (measurable_const_smul c)
    (PointConfig.pts_scale _)

/-- Joint measurability of `(v, ω) ↦ ω.translate (-v)` on `E × PointConfig E`. -/
theorem measurable_translate_neg_pair :
    Measurable fun p : E × PointConfig E ↦ p.2.translate (-p.1) := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  let g : E × E → ℝ≥0∞ := ({q : E × E | q.2 + (-q.1) ∈ Λ}).indicator 1
  have hg : Measurable g :=
    measurable_one.indicator (hΛm.preimage (measurable_snd.add measurable_fst.neg))
  have hcast : ∀ p : E × PointConfig E,
      (((p.2.translate (-p.1)).pts ∩ Λ).ncard : ℝ≥0∞) = ∑' y : p.2.pts, g (p.1, y.val) := by
    rintro ⟨v, ω⟩; have hpre := hΛm.preimage (measurable_add_const (-v))
    have hpts : (ω.translate (-v)).pts ∩ Λ = (· + (-v)) '' (ω.pts ∩ (· + (-v)) ⁻¹' Λ) := by
      rw [PointConfig.pts_translate, ← image_inter_preimage]
    have hfin := (hpts ▸ (ω.translate (-v)).finite_inter hΛb).of_finite_image
      (add_left_injective (-v)).injOn
    rw [hpts, (add_left_injective (-v)).injOn.ncard_image, ncard_eq_toFinset_card _ hfin,
      ← ENat.toENNReal_coe, ← hfin.encard_eq_coe_toFinset_card, ← ω.toMeasure_apply hpre,
      ← lintegral_indicator_one hpre, ← show (fun y : E ↦ g (v, y)) =
        ((· + (-v)) ⁻¹' Λ).indicator 1 by ext y; by_cases h : y + (-v) ∈ Λ <;> simp [g, h]]
    exact ω.lintegral_toMeasure (hg.comp (measurable_const.prodMk measurable_id))
  intro s _; rw [show (fun p : E × PointConfig E ↦ ((p.2.translate (-p.1)).pts ∩ Λ).ncard) ⁻¹' s =
      ⋃ k ∈ s, (fun p : E × PointConfig E ↦ ∑' y : p.2.pts, g (p.1, y.val)) ⁻¹' {(k : ℝ≥0∞)} by
    ext p; simp [← hcast p]]
  exact MeasurableSet.biUnion (to_countable s) fun _ _ ↦
    measurable_tsum_pts_prod (X := E) hg (measurableSet_singleton _)

end NormedMeasurable

/-- Translation invariance of the homogeneous Euclidean Poisson configuration law. -/
theorem map_translate_poissonConfigMeasure {d : ℕ} (z : ℝ≥0) (v : EuclideanSpace ℝ (Fin d)) :
    (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        (PointConfig.translate v) = poissonConfigMeasure z volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (PointConfig.translate v : PointConfig (EuclideanSpace ℝ (Fin 0)) → _) = id by
      ext ω x; simp [Subsingleton.elim x 0, Subsingleton.elim v 0], Measure.map_id]
  · have : NeZero d := ⟨hd.ne'⟩
    have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hcomp : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ω.toMeasure.map (fun x ↦ x + v)) = PointConfig.toMeasure ∘ PointConfig.translate v :=
      funext fun ω ↦ (toMeasure_image_eq_map (· + v) (add_left_injective v)
        (measurable_add_const v) ω (ω.translate v) (PointConfig.pts_translate v ω)).symm
    exact map_eq_of_isPoissonRandomMeasure_toMeasure (measurable_translate v)
      (hcomp ▸ hprm.map_add_const_smul_addHaar volume v) hprm

/-- Scaling invariance of the homogeneous Euclidean Poisson configuration law: scaling points by
`r⁻¹` (`0 < r`) transforms intensity `z` into `z * NNReal.mk (r ^ d) _`. -/
theorem map_scale_poissonConfigMeasure {d : ℕ} (z : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
        (PointConfig.scale (inv_ne_zero hr.ne')) =
      poissonConfigMeasure (z * NNReal.mk (r ^ d) (pow_nonneg hr.le d)) volume := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (PointConfig.scale (inv_ne_zero hr.ne') :
        PointConfig (EuclideanSpace ℝ (Fin 0)) → _) = id by
      ext ω x; simp only [PointConfig.pts_scale, mem_image, id_eq]
      exact ⟨fun ⟨y, hy, _⟩ ↦ by rwa [Subsingleton.elim x y],
        fun hx ↦ ⟨x, hx, Subsingleton.elim _ _⟩⟩,
      Measure.map_id, show z * NNReal.mk (r ^ 0) (pow_nonneg hr.le 0) = z by ext; simp]
  · have : NeZero d := ⟨hd.ne'⟩
    let z' : ℝ≥0 := z * NNReal.mk (r ^ d) (pow_nonneg hr.le d)
    let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • LinearMap.id
    have hdet : LinearMap.det L = (r⁻¹) ^ d := by simp [L, LinearMap.det_smul]
    have hsc := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).map_linearMap_add_smul_addHaar volume
      (L := L) (by rw [hdet]; positivity) 0
    have hint_eq : ((z : ℝ≥0∞) / ENNReal.ofReal |LinearMap.det L|) = (z' : ℝ≥0∞) := by
      rw [hdet, abs_of_pos (by positivity), inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hr d),
        div_eq_mul_inv, inv_inv, ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hr.le d)]
      exact (ENNReal.coe_mul z _).symm
    have hcomp : (fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
        ω.toMeasure.map (fun x ↦ L x + 0)) =
        PointConfig.toMeasure ∘ PointConfig.scale (inv_ne_zero hr.ne') := funext fun ω ↦ by
      simp only [L, LinearMap.smul_apply, LinearMap.id_apply, add_zero, comp_apply]
      exact (toMeasure_image_eq_map (r⁻¹ • ·) (smul_right_injective _ (inv_ne_zero hr.ne'))
        (measurable_const_smul r⁻¹) ω (PointConfig.scale (inv_ne_zero hr.ne') ω)
        (PointConfig.pts_scale _ ω)).symm
    rw [hint_eq, hcomp] at hsc
    exact map_eq_of_isPoissonRandomMeasure_toMeasure (measurable_scale (inv_ne_zero hr.ne'))
      hsc (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z' volume)

/-- The origin percolation probability `θ_d(z, r)` of the homogeneous Poisson–Gilbert graph at
intensity `z : ℝ≥0` and connection radius `r : ℝ` in `EuclideanSpace ℝ (Fin d)`. -/
def gilbertPercolationProb (d : ℕ) (z : ℝ≥0) (r : ℝ) : ℝ≥0∞ :=
  poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d))) (gilbertOriginInfEvent d r)

theorem gilbertPercolationProb_def (d : ℕ) (z : ℝ≥0) (r : ℝ) :
    gilbertPercolationProb d z r = poissonConfigMeasure z
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (gilbertOriginInfEvent d r) := (rfl)

theorem gilbertPercolationProb_le_one (d : ℕ) (z : ℝ≥0) (r : ℝ) :
    gilbertPercolationProb d z r ≤ 1 := prob_le_one

@[simp, grind =] theorem gilbertPercolationProb_zero_dim (z : ℝ≥0) (r : ℝ) :
    gilbertPercolationProb 0 z r = 0 := by rw [gilbertPercolationProb_def]; simp

@[simp, grind =] theorem gilbertPercolationProb_zero_left (d : ℕ) (r : ℝ) :
    gilbertPercolationProb d 0 r = 0 := by
  rw [gilbertPercolationProb_def, poissonConfigMeasure_zero_left,
    Measure.dirac_apply' _ (measurableSet_gilbertOriginInfEvent d r)]
  refine indicator_of_notMem (mem_gilbertOriginInfEvent_iff.not.mpr (Set.not_infinite.mpr ?_)) _
  exact (finite_singleton (0 : EuclideanSpace ℝ (Fin d))).subset fun _ hy ↦ by
    simpa using gilbertClusterFrom_subset_insertPt 0 r PointConfig.empty hy

theorem gilbertPercolationProb_eq_zero_of_nonpos (d : ℕ) (z : ℝ≥0) {r : ℝ} (hr : r ≤ 0) :
    gilbertPercolationProb d z r = 0 := by
  rw [gilbertPercolationProb_def, gilbertOriginInfEvent_eq_empty_of_nonpos d hr, measure_empty]

/-- **Translation invariance of cluster percolation probability**: every anchor `x` has the same
infinite-cluster probability as the origin. -/
theorem poissonConfigMeasure_gilbertClusterInfEvent_eq {d : ℕ} (z : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (gilbertClusterInfEvent x r) = gilbertPercolationProb d z r := by
  rw [gilbertPercolationProb_def,
    show gilbertClusterInfEvent x r = PointConfig.translate (-x) ⁻¹' (gilbertOriginInfEvent d r) by
      ext ω; exact mem_gilbertClusterInfEvent_iff_translate x r ω,
    ← Measure.map_apply (measurable_translate (-x)) (measurableSet_gilbertOriginInfEvent d r),
    map_translate_poissonConfigMeasure z (-x)]

/-- **Scaling invariance**: for `0 < r`, `gilbertPercolationProb d z r` equals
`gilbertPercolationProb d (z * NNReal.mk (r ^ d) _) 1`. -/
theorem gilbertPercolationProb_scaling {d : ℕ} (z : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    gilbertPercolationProb d z r =
      gilbertPercolationProb d (z * NNReal.mk (r ^ d) (pow_nonneg hr.le d)) 1 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ EuclideanSpace ℝ (Fin d) :=
    ⟨(r⁻¹ • ·), (r • ·), smul_inv_smul₀ hr.ne', inv_smul_smul₀ hr.ne'⟩
  have hpre : gilbertOriginInfEvent d r =
      PointConfig.scale (inv_ne_zero hr.ne') ⁻¹' (gilbertOriginInfEvent d 1) := by
    ext ω; have hcl := gilbertClusterFrom_map_equiv e (inv_pos.mpr hr)
      (fun a b ↦ by simp [e, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)])
      0 r ω (PointConfig.scale (inv_ne_zero hr.ne') ω) (PointConfig.pts_scale _ ω)
    simp only [e, Equiv.coe_fn_mk, smul_zero, inv_mul_cancel₀ hr.ne'] at hcl
    simp only [mem_preimage, mem_gilbertOriginInfEvent_iff, gilbertOriginCluster_def, hcl]
    exact ⟨fun h ↦ h.image (smul_right_injective _ (inv_ne_zero hr.ne')).injOn, fun h ↦ h.of_image⟩
  rw [gilbertPercolationProb_def, gilbertPercolationProb_def, hpre,
    ← Measure.map_apply (measurable_scale (inv_ne_zero hr.ne'))
      (measurableSet_gilbertOriginInfEvent d 1), map_scale_poissonConfigMeasure z hr]

theorem gilbertPercolationProb_mono_intensity (d : ℕ) {z₁ z₂ : ℝ≥0} (hz : z₁ ≤ z₂) (r : ℝ) :
    gilbertPercolationProb d z₁ r ≤ gilbertPercolationProb d z₂ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : NeZero d := ⟨hd.ne'⟩
    exact poissonConfigMeasure_mono_intensity hz (measurableSet_gilbertOriginInfEvent d r)
      fun _ _ hsub h ↦ gilbertOriginInfEvent_mono_pts hsub h

theorem gilbertPercolationProb_mono_radius (d : ℕ) (z : ℝ≥0) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    gilbertPercolationProb d z r₁ ≤ gilbertPercolationProb d z r₂ :=
  measure_mono (gilbertOriginInfEvent_mono_radius d hr)

/-- The **critical intensity** `z_c(d) ∈ [0, ∞]` for unit-radius Poisson–Gilbert percolation in
`EuclideanSpace ℝ (Fin d)`. -/
def unitConnectionThreshold (d : ℕ) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | ∃ z : ℝ≥0, (z : ℝ≥0∞) = t ∧ gilbertPercolationProb d z 1 = 0}

theorem unitConnectionThreshold_def (d : ℕ) : unitConnectionThreshold d =
    sSup {t : ℝ≥0∞ | ∃ z : ℝ≥0, (z : ℝ≥0∞) = t ∧ gilbertPercolationProb d z 1 = 0} := (rfl)

@[simp] theorem unitConnectionThreshold_zero_dim : unitConnectionThreshold 0 = ⊤ := by
  rw [unitConnectionThreshold_def, sSup_eq_top]; intro b hb
  exact ⟨b + 1, ⟨(b + 1).toNNReal, ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hb.ne, by simp⟩),
    gilbertPercolationProb_zero_dim _ 1⟩, ENNReal.lt_add_right hb.ne one_ne_zero⟩

/-- Below `unitConnectionThreshold d`, the unit-radius percolation probability vanishes. -/
theorem gilbertPercolationProb_eq_zero_of_lt_unitConnectionThreshold {d : ℕ} {z : ℝ≥0}
    (hz : (z : ℝ≥0∞) < unitConnectionThreshold d) : gilbertPercolationProb d z 1 = 0 := by
  rw [unitConnectionThreshold_def, lt_sSup_iff] at hz; rcases hz with ⟨_, ⟨z', rfl, hz'⟩, hlt⟩
  exact le_antisymm
    ((gilbertPercolationProb_mono_intensity d (ENNReal.coe_lt_coe.mp hlt).le 1).trans_eq hz') bot_le

/-- Below `(z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d` (`0 < r`),
`gilbertPercolationProb d z r = 0`. -/
theorem gilbertPercolationProb_eq_zero_of_mul_lt_unitConnectionThreshold {d : ℕ} {z : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hz : (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d) :
    gilbertPercolationProb d z r = 0 := by
  rw [gilbertPercolationProb_scaling z hr]
  exact gilbertPercolationProb_eq_zero_of_lt_unitConnectionThreshold <| by
    rwa [ENNReal.coe_mul, ← ENNReal.ofReal_eq_coe_nnreal (pow_nonneg hr.le d)]

/-- Any intensity `z` with `0 < gilbertPercolationProb d z 1` upper-bounds
`unitConnectionThreshold d`. -/
theorem unitConnectionThreshold_le_of_pos {d : ℕ} {z : ℝ≥0}
    (hz : 0 < gilbertPercolationProb d z 1) : unitConnectionThreshold d ≤ (z : ℝ≥0∞) := by
  refine sSup_le fun _ ⟨z', hz', hz0⟩ ↦ by_contra fun hgt ↦ hz.ne' <| le_antisymm ?_ bot_le
  subst hz'; exact (gilbertPercolationProb_mono_intensity d
    (ENNReal.coe_lt_coe.mp (not_le.mp hgt)).le 1).trans_eq hz0

/-! ### 4. Branching / path-counting lower bound (`v_d⁻¹ ≤ z_c(d)`) -/

private lemma lintegral_pi_fin_snoc_symm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ x : Fin m → X, ∫⁻ y : X, h (Fin.snoc x y) ∂μ ∂Measure.pi (fun _ ↦ μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh,
    lintegral_prod_symm (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma pi_volume_chainTupleSet_univ {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (chainTupleSet r n (closedBall x₀ r) univ) =
      (ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (n + 1) := by
  let E := EuclideanSpace ℝ (Fin d); let C (k : ℕ) := chainTupleSet r k (closedBall x₀ r) univ
  change Measure.pi (fun _ ↦ (volume : Measure E)) (C n) = _
  induction n with
  | zero =>
    rw [show C 0 = univ.pi fun _ : Fin 1 ↦ closedBall x₀ r by ext t; simp [C, chainTupleSet],
      Measure.pi_pi, Fin.prod_univ_one, pow_one, volume_closedBall_eq_unitBallVolume x₀ hr]
  | succ n ih =>
    have hm (k : ℕ) : MeasurableSet (C k) :=
      measurableSet_chainTupleSet r k measurableSet_closedBall MeasurableSet.univ
    have hsnoc (x : Fin (n + 1) → E) (y : E) : Fin.snoc (α := fun _ ↦ E) x y ∈ C (n + 1) ↔
        x ∈ C n ∧ y ∈ closedBall (x (Fin.last n)) r := by
      simp only [C, chainTupleSet, mem_univ, true_and, mem_closedBall]
      refine ⟨fun ⟨h0, hst⟩ ↦ ⟨⟨by simpa [Fin.snoc_castSucc] using h0, fun i ↦ by
          have hi := hst i.castSucc
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc] at hi; exact hi⟩,
        by rw [dist_comm]; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hst (Fin.last n)⟩,
        fun ⟨⟨h0, hst⟩, hy⟩ ↦ ⟨by simpa [Fin.snoc_castSucc] using h0, fun i ↦ ?_⟩⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [show Fin.snoc (α := fun _ ↦ E) x y j.castSucc.castSucc = x j.castSucc from
          Fin.snoc_castSucc _ _ _, show Fin.snoc (α := fun _ ↦ E) x y j.castSucc.succ = x j.succ
          by rw [Fin.succ_castSucc, Fin.snoc_castSucc]]; exact hst j
      · rw [dist_comm] at hy; simpa [Fin.snoc_castSucc, Fin.snoc_last] using hy
    rw [← lintegral_indicator_one (hm (n + 1)),
      lintegral_pi_fin_snoc_symm (volume : Measure E) (n + 1) (measurable_one.indicator (hm _))]
    have hind (x : Fin (n + 1) → E) :
        (fun y : E ↦ (C (n + 1)).indicator (1 : (Fin (n + 2) → E) → ℝ≥0∞) (Fin.snoc x y)) =
          fun y ↦ (C n).indicator 1 x * (closedBall (x (Fin.last n)) r).indicator 1 y := by
      ext y; by_cases hx : x ∈ C n <;> by_cases hy : y ∈ closedBall (x (Fin.last n)) r <;>
        simp [hx, hy, hsnoc]
    simp_rw [hind, lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
      lintegral_indicator_one measurableSet_closedBall, volume_closedBall_eq_unitBallVolume _ hr]
    rw [lintegral_mul_const _ (measurable_one.indicator (hm n)), lintegral_indicator_one (hm n),
      ih, ← pow_succ]

/-- **Branching / path-counting bound**: for `0 ≤ r` and `n : ℕ`, the probability that a Poisson
configuration contains an `n`-step self-avoiding Gilbert chain starting in `closedBall 0 r` is at
most `(z * (r ^ d * unitBallVolume d)) ^ (n + 1)`. -/
theorem poissonConfigMeasure_hasGilbertChainLen_closedBall_le {d : ℕ} (z : ℝ≥0) {r : ℝ}
    (hr : 0 ≤ r) (n : ℕ) :
    poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {ω | HasGilbertChainLen r n (closedBall 0 r) univ ω} ≤
      ((z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [pow_zero, unitBallVolume_zero, mul_one, ENNReal.ofReal_one]; cases n with
    | zero =>
      let E0 := EuclideanSpace ℝ (Fin 0)
      have hvoid := (isPoissonRandomMeasure_poissonLaw
        (z • (volume : Measure E0))).voidProb_eq MeasurableSet.univ
      rw [Measure.voidProb_def, show (z • (volume : Measure E0)) univ = (z : ℝ≥0∞) by
        rw [smul_apply, volume_fin0_univ]; simp] at hvoid; simp only [id_eq] at hvoid
      have hsub : PointConfig.ofMeasure ⁻¹' {ω : PointConfig E0 |
          HasGilbertChainLen r 0 (closedBall 0 r) univ ω} ⊆ {μ : Measure E0 | μ univ ≠ 0} :=
        fun μ hμ h0 ↦ by
          rw [mem_preimage, mem_ofPred_eq, Measure.measure_univ_eq_zero.mp h0,
            PointConfig.ofMeasure_zero, hasGilbertChainLen_zero_iff] at hμ
          rcases hμ with ⟨_, hm, _⟩; rw [PointConfig.pts_empty] at hm; exact hm
      rw [pow_one, poissonConfigMeasure_def, Measure.map_apply PointConfig.measurable_ofMeasure
        (measurableSet_hasGilbertChainLen (S := E0) r 0 (A := closedBall 0 r) (B := univ)
          measurableSet_closedBall MeasurableSet.univ)]
      refine (measure_mono hsub).trans (le_trans (le_of_eq ?_) (ENNReal.one_sub_expNeg_le _))
      rw [show {μ : Measure E0 | μ univ ≠ 0} = {μ | μ univ = 0}ᶜ by ext; simp,
        prob_compl_eq_one_sub (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ)
          measurable_const), hvoid]
    | succ n =>
      rw [show {ω : PointConfig (EuclideanSpace ℝ (Fin 0)) |
          HasGilbertChainLen r (n + 1) (closedBall 0 r) univ ω} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨t, ht, _⟩
        exact absurd (congrArg Fin.val ((mem_distinctTuples_iff.mp ht).1
          (Subsingleton.elim (t 0) (t 1)))) (by simp), measure_empty]; exact bot_le
  · have : NeZero d := ⟨hd.ne'⟩
    let E := EuclideanSpace ℝ (Fin d); let P := poissonConfigMeasure z (volume : Measure E)
    let ev : Set (PointConfig E) := {ω | HasGilbertChainLen r n (closedBall 0 r) univ ω}
    let S_c := chainTupleSet r n (closedBall (0 : E) r) univ
    have hm_S : MeasurableSet S_c :=
      measurableSet_chainTupleSet r n measurableSet_closedBall MeasurableSet.univ
    let F : (Fin (n + 1) → E) × PointConfig E → ℝ≥0∞ := fun p ↦ S_c.indicator 1 p.1
    calc P ev = ∫⁻ ω, ev.indicator 1 ω ∂P := (lintegral_indicator_one
            (measurableSet_hasGilbertChainLen (S := E) r n (A := closedBall 0 r) (B := univ)
              measurableSet_closedBall MeasurableSet.univ)).symm
      _ ≤ ∫⁻ ω, (∑' t : distinctTuples (n + 1) ω.pts, F (t.val, ω.eraseSet (range t.val))) ∂P :=
            lintegral_mono fun ω ↦ by
              by_cases h : ω ∈ ev
              · rw [indicator_of_mem h, Pi.one_apply]; rcases h with ⟨t, ht, h0, hL, hstep⟩
                have hm : t ∈ S_c := ⟨h0, hL, hstep⟩
                exact (show (1 : ℝ≥0∞) = F (t, ω.eraseSet (range t)) by simp [F, hm]).trans_le
                  (le_tsum (f := fun u : distinctTuples (n + 1) ω.pts ↦
                    F (u.val, ω.eraseSet (range u.val))) ⟨t, ht⟩)
              · rw [indicator_of_notMem h]; exact bot_le
      _ = (z : ℝ≥0∞) ^ (n + 1) * ∫⁻ t : Fin (n + 1) → E, ∫⁻ _ω, S_c.indicator 1 t ∂P
            ∂Measure.pi (fun _ ↦ volume) :=
            lintegral_tsum_distinctTuples_poissonConfigMeasure z volume (n + 1)
              ((measurable_one.indicator hm_S).comp measurable_fst)
      _ = ((z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (n + 1) := by
            simp only [lintegral_const, measure_univ, mul_one, lintegral_indicator_one hm_S]
            rw [pi_volume_chainTupleSet_univ (0 : E) hr n, mul_pow]

/-- For every `0 ≤ r` and `n : ℕ`, `gilbertPercolationProb d z r` is bounded above by
`((z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (n + 1)`. -/
theorem gilbertPercolationProb_le_pow {d : ℕ} (z : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    gilbertPercolationProb d z r ≤
      ((z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d)) ^ (n + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · rw [gilbertPercolationProb_eq_zero_of_nonpos d z le_rfl]; exact bot_le
  · refine (measure_mono fun ω hω ↦ ?_).trans
      (poissonConfigMeasure_hasGilbertChainLen_closedBall_le z hr n)
    obtain ⟨k, hk⟩ := exists_nat_ge (((n + 1 : ℕ) : ℝ) * r)
    obtain ⟨m, t, ht, ht0, htk, hstep⟩ :=
      (mem_gilbertOriginInfEvent_iff_forall_hasGilbertPath.mp hω) k
    have hdist_le : dist (t (Fin.last m)) 0 ≤ ((m + 1 : ℕ) : ℝ) * r := by
      have := add_le_add (dist_le_mul_of_chain hstep) (mem_closedBall.mp ht0)
      have htri := dist_triangle (t (Fin.last m)) (t 0) 0
      rw [dist_comm (t (Fin.last m)) (t 0)] at htri; push_cast; linarith
    have hlt : ((n : ℝ) + 1) * r < ((m : ℝ) + 1) * r := by
      have h1 := hk.trans_lt ((by simpa [mem_closedBall, not_le] using htk :
        (k : ℝ) < dist (t (Fin.last m)) 0).trans_le hdist_le); push_cast at h1; exact h1
    exact HasGilbertChainLen.truncate (Nat.le_of_lt (by
      exact_mod_cast (by linarith [lt_of_mul_lt_mul_right hlt hpos.le] : (n : ℝ) < m)))
      ⟨t, ht, ht0, htk, hstep⟩

/-- **Subcritical vanishing from branching domination**: if
`(z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d) < 1` (`0 ≤ r`), then
`gilbertPercolationProb d z r = 0`. -/
theorem gilbertPercolationProb_eq_zero_of_mul_lt_one {d : ℕ} {z : ℝ≥0} {r : ℝ} (hr : 0 ≤ r)
    (h : (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d * unitBallVolume d) < 1) :
    gilbertPercolationProb d z r = 0 :=
  le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).comp (tendsto_add_atTop_nat 1))
    fun n ↦ gilbertPercolationProb_le_pow z hr n) bot_le

/-- **Branching lower bound (`v_d⁻¹ ≤ z_c(d)`)**: for every `d : ℕ`,
`ENNReal.ofReal (unitBallVolume d)⁻¹ ≤ unitConnectionThreshold d`. -/
theorem inv_unitBallVolume_le_unitConnectionThreshold (d : ℕ) :
    ENNReal.ofReal (unitBallVolume d)⁻¹ ≤ unitConnectionThreshold d := by
  have hv_pos := unitBallVolume_pos d
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ?_
  let t : ℝ≥0∞ := a * ENNReal.ofReal (unitBallVolume d)⁻¹
  have hz_eq : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) = t := ENNReal.coe_toNNReal
    (ENNReal.mul_ne_top (lt_trans ha ENNReal.one_lt_top).ne ENNReal.ofReal_ne_top)
  exact le_sSup ⟨t.toNNReal, hz_eq, gilbertPercolationProb_eq_zero_of_mul_lt_one zero_le_one (by
    rw [hz_eq, one_pow, one_mul, mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne', ENNReal.ofReal_one, mul_one]; exact ha)⟩

/-- The critical intensity `unitConnectionThreshold d` is strictly positive for every `d : ℕ`. -/
theorem unitConnectionThreshold_pos (d : ℕ) : 0 < unitConnectionThreshold d :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr (unitBallVolume_pos d))).trans_le
    (inv_unitBallVolume_le_unitConnectionThreshold d)

/-! ### 5. Subcritical box-to-boundary crossing decay -/

private lemma measurableSet_clusterInf_pair {d : ℕ} (r : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) |
      p.2 ∈ gilbertClusterInfEvent p.1 r} := by
  rw [show {p : EuclideanSpace ℝ (Fin d) × PointConfig (EuclideanSpace ℝ (Fin d)) |
    p.2 ∈ gilbertClusterInfEvent p.1 r} = (fun p ↦ p.2.translate (-p.1)) ⁻¹'
      gilbertOriginInfEvent d r by ext ⟨x, ω⟩; exact mem_gilbertClusterInfEvent_iff_translate x r ω]
  exact (measurableSet_gilbertOriginInfEvent d r).preimage measurable_translate_neg_pair

/-- **Slivnyak–Mecke bound for persistent crossings**: for any bounded Borel `Δ` in
`EuclideanSpace ℝ (Fin d)`, the probability that `ω` has Gilbert paths from `Δ` to
`(closedBall 0 R)ᶜ` for every `R : ℕ` is at most
`(z : ℝ≥0∞) * volume Δ * gilbertPercolationProb d z r`. -/
theorem poissonConfigMeasure_iInter_hasGilbertPath_le {d : ℕ} (z : ℝ≥0) (r : ℝ)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔb : IsBounded Δ) (hΔm : MeasurableSet Δ) :
    poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⋂ R : ℕ, {ω | HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}) ≤
      (z : ℝ≥0∞) * volume Δ * gilbertPercolationProb d z r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show (⋂ R : ℕ, {ω : PointConfig (EuclideanSpace ℝ (Fin 0)) |
        HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}) = ∅ by
      ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨0, fun h ↦ let ⟨_, y, _, hy, _⟩ := hasGilbertPath_iff_reachable.mp h
        hy (by simp [Subsingleton.elim y.val 0])⟩, measure_empty]; exact bot_le
  · have : NeZero d := ⟨hd.ne'⟩
    let E := EuclideanSpace ℝ (Fin d); let P := poissonConfigMeasure z (volume : Measure E)
    let C : Set (PointConfig E) := ⋂ R : ℕ, {ω | HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}
    let Ainf : Set (E × PointConfig E) := {q | q.2 ∈ gilbertClusterInfEvent q.1 r}
    let Φ : E × PointConfig E → ℝ≥0∞ := fun p ↦ Δ.indicator 1 p.1 * Ainf.indicator 1 p
    have hΦ : Measurable Φ := ((measurable_one.indicator hΔm).comp measurable_fst).mul
      (measurable_one.indicator (measurableSet_clusterInf_pair r))
    have hincl : ∀ ω ∈ C, ∃ x ∈ ω.pts ∩ Δ, ω ∈ gilbertClusterInfEvent x r := fun ω hω ↦ by
      by_contra hnone; push Not at hnone
      obtain ⟨B, hB⟩ := ((ω.finite_inter hΔb).biUnion fun x hx ↦
        Set.not_infinite.mp (hnone x hx)).isBounded.subset_closedBall (0 : E)
      obtain ⟨R, hR⟩ := exists_nat_ge B
      obtain ⟨x, y, hxΔ, hyCompl, hreach⟩ := hasGilbertPath_iff_reachable.mp (mem_iInter.mp hω R)
      have hins : ω.pts ⊆ (ω.insertPt x.val).pts := by
        rw [PointConfig.pts_insertPt]; exact subset_insert _ _
      exact hyCompl (closedBall_subset_closedBall hR (hB (mem_biUnion ⟨x.property, hxΔ⟩
        ⟨hins y.property, gilbertConfigGraph_reachable_mono_pts hins x.property y.property
            hreach⟩)))
    calc P C = ∫⁻ ω, C.indicator 1 ω ∂P := (lintegral_indicator_one (MeasurableSet.iInter fun _ ↦
            measurableSet_hasGilbertPath r hΔm measurableSet_closedBall.compl)).symm
      _ ≤ ∫⁻ ω, (∑' x : ω.pts, Φ (x.val, ω)) ∂P := lintegral_mono fun ω ↦ by
            by_cases hω : ω ∈ C
            · rw [indicator_of_mem hω, Pi.one_apply]
              obtain ⟨x, ⟨hxω, hxΔ⟩, hinf⟩ := hincl ω hω; have hmemA : (x, ω) ∈ Ainf := hinf
              exact (show (1 : ℝ≥0∞) = Φ (x, ω) by
                dsimp only [Φ]; rw [indicator_of_mem hxΔ, indicator_of_mem hmemA]; simp).trans_le
                (le_tsum (f := fun u : ω.pts ↦ Φ (u.val, ω)) ⟨x, hxω⟩)
            · rw [indicator_of_notMem hω]; exact bot_le
      _ = (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, Φ (x, ω.insertPt x) ∂P ∂volume :=
            lintegral_tsum_poissonConfigMeasure z volume hΦ
      _ = (z : ℝ≥0∞) * ∫⁻ x, Δ.indicator 1 x * gilbertPercolationProb d z r ∂volume := by
            congr 1; refine lintegral_congr fun x ↦ ?_
            rw [show (fun ω : PointConfig E ↦ Φ (x, ω.insertPt x)) =
                fun ω ↦ Δ.indicator 1 x * (gilbertClusterInfEvent x r).indicator 1 ω by
              ext ω; dsimp only [Φ]; by_cases h2 : ω ∈ gilbertClusterInfEvent x r
              · have h2' : (x, ω.insertPt x) ∈ Ainf := by simpa [Ainf] using h2
                rw [indicator_of_mem h2', indicator_of_mem h2, Pi.one_apply, Pi.one_apply]
              · have h2' : (x, ω.insertPt x) ∉ Ainf := by simpa [Ainf] using h2
                rw [indicator_of_notMem h2', indicator_of_notMem h2],
              lintegral_const_mul _
                (measurable_one.indicator (measurableSet_gilbertClusterInfEvent x r)),
              lintegral_indicator_one (measurableSet_gilbertClusterInfEvent x r),
              poissonConfigMeasure_gilbertClusterInfEvent_eq z x r]
      _ = (z : ℝ≥0∞) * volume Δ * gilbertPercolationProb d z r := by
            rw [lintegral_mul_const _ (measurable_one.indicator hΔm), lintegral_indicator_one hΔm,
              mul_assoc]

/-- **Subcritical box-to-boundary crossing decay**: whenever `gilbertPercolationProb d z r = 0`,
for every bounded measurable `Δ ⊆ EuclideanSpace ℝ (Fin d)` the probability of a Gilbert path from
`Δ` to `(closedBall 0 R)ᶜ` converges to `0` as `R → ∞`. -/
theorem tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall_of_eq_zero {d : ℕ}
    {z : ℝ≥0} {r : ℝ} (hsub : gilbertPercolationProb d z r = 0)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔb : IsBounded Δ) (hΔm : MeasurableSet Δ) :
    Tendsto (fun R : ℕ ↦ poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {ω | HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}) atTop (nhds 0) := by
  let P := poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let s : ℕ → Set (PointConfig (EuclideanSpace ℝ (Fin d))) :=
    fun R ↦ {ω | HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}
  have hlim : P (⋂ R : ℕ, s R) = 0 := le_antisymm
    ((poissonConfigMeasure_iInter_hasGilbertPath_le z r hΔb hΔm).trans_eq (by rw [hsub, mul_zero]))
    bot_le
  simpa only [comp_def, s, P, hlim] using tendsto_measure_iInter_atTop (s := s)
    (fun _ ↦ (measurableSet_hasGilbertPath r hΔm measurableSet_closedBall.compl).nullMeasurableSet)
    (fun _ _ hle _ hω ↦ hω.mono le_rfl Subset.rfl
      (compl_subset_compl.mpr (closedBall_subset_closedBall (Nat.cast_le.mpr hle))) Subset.rfl)
    ⟨0, measure_ne_top P _⟩

/-- Corollary of subcritical crossing decay when `0 < r` and
`(z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d`. -/
theorem tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall {d : ℕ} {z : ℝ≥0} {r : ℝ}
    (hr : 0 < r) (hz : (z : ℝ≥0∞) * ENNReal.ofReal (r ^ d) < unitConnectionThreshold d)
    {Δ : Set (EuclideanSpace ℝ (Fin d))} (hΔb : IsBounded Δ) (hΔm : MeasurableSet Δ) :
    Tendsto (fun R : ℕ ↦ poissonConfigMeasure z (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {ω | HasGilbertPath r Δ (closedBall 0 R)ᶜ ω}) atTop (nhds 0) :=
  tendsto_poissonConfigMeasure_hasGilbertPath_compl_closedBall_of_eq_zero
    (gilbertPercolationProb_eq_zero_of_mul_lt_unitConnectionThreshold hr hz) hΔb hΔm

/-! ### 6. Nontrivial witnesses -/

/-- Non-vacuity witness for `gilbertConfigGraph`: on `ℝ` with `{0, 1, 3}` and `r = 1`, `0` and `1`
are adjacent while `0` and `3` are not. -/
theorem exists_gilbertConfigGraph_adj_and_not_adj :
    ∃ (ω : PointConfig ℝ) (x y z : ω.pts),
      (gilbertConfigGraph 1 ω).Adj x y ∧ ¬ (gilbertConfigGraph 1 ω).Adj x z := by
  let ω : PointConfig ℝ := ⟨{0, 1, 3}, IsLocallyFiniteSet.of_finite (by simp)⟩
  refine ⟨ω, ⟨0, by simp [ω]⟩, ⟨1, by simp [ω]⟩, ⟨3, by simp [ω]⟩, ?_, ?_⟩
  · rw [gilbertConfigGraph_adj_iff]; exact ⟨by simp, by norm_num [Real.dist_eq]⟩
  · rw [gilbertConfigGraph_adj_iff]; rintro ⟨_, hle⟩; norm_num [Real.dist_eq] at hle

/-- Positive and negative witnesses for `HasGilbertPath` on `ℝ`. -/
theorem exists_hasGilbertPath_and_not_hasGilbertPath :
    ∃ (ω : PointConfig ℝ), HasGilbertPath 1 {0} {2} ω ∧ ¬ HasGilbertPath 1 {0} {5} ω := by
  let ω : PointConfig ℝ := ⟨{0, 1, 2, 5}, IsLocallyFiniteSet.of_finite (by simp)⟩
  refine ⟨ω, ⟨2, ![0, 1, 2], mem_distinctTuples_iff.mpr ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun _ ⟨i, hi⟩ ↦ by fin_cases i <;> simp [ω, ← hi]⟩,
    by simp, by simp, fun i ↦ by fin_cases i <;> norm_num [Real.dist_eq]⟩, ?_⟩
  rintro ⟨n, t, ht, ht0, ht5, hstep⟩; obtain ⟨hinj, hrange⟩ := mem_distinctTuples_iff.mp ht
  have h5 : t (Fin.last n) = 5 := mem_singleton_iff.mp ht5; cases n with
  | zero => exact absurd ((mem_singleton_iff.mp ht0).symm.trans h5) (by norm_num)
  | succ m =>
    have hlast := hstep (Fin.last m); rw [show t (Fin.last m).succ = 5 by simpa using h5] at hlast
    have hm_ne : t (Fin.last m).castSucc ≠ 5 := fun heq ↦
      absurd (congrArg Fin.val (hinj (heq.trans h5.symm))) (by simp)
    have hm_mem : t (Fin.last m).castSucc ∈ ω.pts := hrange ⟨(Fin.last m).castSucc, rfl⟩
    simp only [ω, mem_insert_iff, mem_singleton_iff] at hm_mem
    rcases hm_mem with h | h | h | h <;>
      first | exact hm_ne h | (rw [h] at hlast; norm_num [Real.dist_eq] at hlast)

/-- Quantitative `d = 1` witness: `ENNReal.ofReal (1 / 2) ≤ unitConnectionThreshold 1` and
`0 < unitConnectionThreshold 1`. -/
theorem unitConnectionThreshold_one_ge_half :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ unitConnectionThreshold 1 ∧ 0 < unitConnectionThreshold 1 :=
  ⟨by have h := inv_unitBallVolume_le_unitConnectionThreshold 1
      rw [unitBallVolume_one, inv_eq_one_div] at h; exact h, unitConnectionThreshold_pos 1⟩

end ProbabilityTheory
