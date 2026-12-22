module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

/-!
# Metric Porosity and the Lipschitz Derivative of the Distance Function

This module develops metric porosity and its Lipschitz-derivative counterpart on pseudometric and
metric spaces, establishing boundary bounds, the two-sided comparison between porosity and the big
Lipschitz derivative of the distance-to-set function, unit Lipschitz porosity at isolated points,
and concrete positive and negative witnesses on `ℝ`.

## Main declarations

- `Metric.porosityRadius`, `Metric.porosityRadius_def`, `Metric.porosityRadius_ofReal_eq`,
  `Metric.porosityRadius_zero`, `Metric.porosityRadius_univ`, `Metric.porosityRadius_anti`,
  `Metric.porosityRadius_closure`: maximal radius of an open extended ball contained in
  `Metric.eball x ε \ E`.
- `Metric.porosityAt`, `Metric.porosityAt_def`, `Metric.porosityAt_eq_two_mul_limsup_real`,
  `Metric.porosityAt_univ`, `Metric.porosityAt_anti`, `Metric.porosityAt_closure`: pointwise
  porosity $p(E, x)$ in `ℝ≥0∞`.
- `Metric.porosity`, `Metric.porosity_def`, `Metric.porosity_empty`, `Metric.porosity_closure`,
  `Metric.IsPorous`, `Metric.isPorous_def`, `Metric.isPorous_iff`, `Metric.IsPorous.subset`,
  `Metric.IsPorous.empty`, `Metric.isPorous_closure_iff`, `Metric.isPorous_iff_porosity_pos`:
  uniform porosity on `closure E` and its positivity characterization.
- `Metric.lipPorosityAt`, `Metric.lipPorosityAt_def`, `Metric.lipPorosityAt_of_mem_closure`,
  `Metric.lipPorosityAt_of_notMem_closure`, `Metric.lipPorosityAt_closure`,
  `Metric.lipPorosityAt_le_one`, `Metric.lipPorosityAt_empty`, `Metric.lipPorosityAt_univ`,
  `Metric.lipPorosity`, `Metric.lipPorosity_def`, `Metric.lipPorosity_empty`,
  `Metric.lipPorosity_closure`: Lipschitz porosity $\widetilde{p}(E, x)$ and $\widetilde{p}(E)$ via
  `TauCeti.localLipschitzConstant`.
- `Metric.two_le_porosityAt_of_notMem_closure`, `Metric.porosityAt_le_two_of_mem_closure`:
  exterior lower bound $2 \le p(E, x)$ and closure upper bound $p(E, x) \le 2$.
- `Metric.porosityAt_div_two_le_lipPorosityAt`, `Metric.lipPorosityAt_le_porosityAt`,
  `Metric.porosity_div_two_le_lipPorosity`, `Metric.lipPorosity_le_porosity`,
  `Metric.isPorous_iff_lipPorosity_pos`: two-sided comparison
  $\frac{1}{2} p(E, x) \le \widetilde{p}(E, x) \le p(E, x)$ on `closure E` and global equivalence
  with `Metric.IsPorous`.
- `Metric.infDist_eq_dist_of_ball_inter_eq_singleton`,
  `Metric.lipPorosityAt_eq_one_of_ball_inter_eq_singleton`,
  `Metric.lipPorosityAt_eq_one_of_not_accPt`: unit Lipschitz porosity at isolated points.
- `Metric.lipPorosityAt_singleton_real`, `Metric.isPorous_singleton_real`,
  `Metric.lipPorosityAt_Icc_mid_real`, `Metric.not_isPorous_Icc_zero_one`: nontrivial positive and
  negative witnesses on `ℝ`.

## References

* Theresa C. Anderson, Juha Lehrbäck, Carlos Mudarra, Antti V. Vähäkangas, *Weakly porous sets
  and Muckenhoupt $A_p$ distance functions*, arXiv:2209.06284 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Metric

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- The *porosity radius* of a subset `E` at `x` and scale `ε` is the supremum of radii `r : ℝ≥0`
such that some open extended ball `Metric.eball u r` is contained in `Metric.eball x ε \ E`. -/
def porosityRadius (E : Set X) (x : X) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : ∃ u : X, eball u r ⊆ eball x ε \ E), (r : ℝ≥0∞)

/-- Defining formula for `Metric.porosityRadius`. -/
theorem porosityRadius_def (E : Set X) (x : X) (ε : ℝ≥0∞) :
    porosityRadius E x ε =
      ⨆ (r : ℝ≥0) (_ : ∃ u : X, eball u r ⊆ eball x ε \ E), (r : ℝ≥0∞) :=
  (rfl)

private lemma eball_coe_nnreal_eq_ball (u : X) (r : ℝ≥0) :
    eball u (r : ℝ≥0∞) = ball u (r : ℝ) := by
  ext y
  rw [mem_eball, mem_ball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · rw [← hr0, ENNReal.ofReal_zero]
    simp [dist_nonneg]
  · exact ENNReal.ofReal_lt_ofReal_iff hr_pos

private lemma eball_ofReal_eq_ball (x : X) {ε : ℝ} (hε : 0 < ε) :
    eball x (ENNReal.ofReal ε) = ball x ε := by
  ext y
  rw [mem_eball, mem_ball, edist_dist]
  exact ENNReal.ofReal_lt_ofReal_iff hε

/-- For a positive real scale `ε > 0`, `Metric.porosityRadius E x (ENNReal.ofReal ε)` equals the
supremum of `(r : ℝ≥0∞)` over `r : ℝ≥0` admitting `u : X` with `ball u r ⊆ ball x ε \ E`. -/
theorem porosityRadius_ofReal_eq (E : Set X) (x : X) {ε : ℝ} (hε : 0 < ε) :
    porosityRadius E x (ENNReal.ofReal ε) =
      ⨆ (r : ℝ≥0) (_ : ∃ u : X, ball u (r : ℝ) ⊆ ball x ε \ E), (r : ℝ≥0∞) := by
  rw [porosityRadius_def]
  refine iSup_congr fun r ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  refine exists_congr fun u ↦ ?_
  rw [eball_coe_nnreal_eq_ball, eball_ofReal_eq_ball x hε]

/-- At scale `0`, the porosity radius vanishes. -/
@[simp]
theorem porosityRadius_zero (E : Set X) (x : X) :
    porosityRadius E x 0 = 0 := by
  rw [porosityRadius_def]
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun r hex ↦ ?_)
  rcases hex with ⟨u, hu⟩
  rcases eq_or_lt_of_le (zero_le (a := (r : ℝ≥0∞))) with hr0 | hr_pos
  · exact hr0.symm.le
  · exfalso
    simpa using (hu (mem_eball_self hr_pos)).1

/-- The porosity radius of the whole space `univ` vanishes at every point and scale. -/
@[simp]
theorem porosityRadius_univ (x : X) (ε : ℝ≥0∞) :
    porosityRadius (univ : Set X) x ε = 0 := by
  rw [porosityRadius_def]
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun r hex ↦ ?_)
  rcases hex with ⟨u, hu⟩
  rcases eq_or_lt_of_le (zero_le (a := (r : ℝ≥0∞))) with hr0 | hr_pos
  · exact hr0.symm.le
  · exfalso
    exact (hu (mem_eball_self hr_pos)).2 (mem_univ u)

/-- Enlarging `E` decreases the porosity radius `porosityRadius E x ε`. -/
theorem porosityRadius_anti {E F : Set X} (hEF : E ⊆ F) (x : X) (ε : ℝ≥0∞) :
    porosityRadius F x ε ≤ porosityRadius E x ε := by
  rw [porosityRadius_def, porosityRadius_def]
  exact iSup_mono fun r ↦ iSup_le fun ⟨u, hu⟩ ↦
    le_iSup_of_le ⟨u, hu.trans (sdiff_subset_sdiff_right hEF)⟩ le_rfl

/-- Replacing `E` by `closure E` preserves `porosityRadius`. -/
@[simp]
theorem porosityRadius_closure (E : Set X) (x : X) (ε : ℝ≥0∞) :
    porosityRadius (closure E) x ε = porosityRadius E x ε := by
  refine le_antisymm (porosityRadius_anti subset_closure x ε) ?_
  rw [porosityRadius_def, porosityRadius_def]
  refine iSup_mono fun r ↦ iSup_le fun ⟨u, hu⟩ ↦
    le_iSup_of_le ⟨u, fun y hy ↦ ⟨(hu hy).1, fun hy_cl ↦ ?_⟩⟩ le_rfl
  rcases (_root_.mem_closure_iff.1 hy_cl) _ isOpen_eball hy with ⟨z, hzb, hzE⟩
  exact (hu hzb).2 hzE

/-- The *porosity* of `E` at `x` is `2 * limsup_{ε → 0⁺} (porosityRadius E x ε / ε)` in `ℝ≥0∞`. -/
def porosityAt (E : Set X) (x : X) : ℝ≥0∞ :=
  2 * limsup (fun ε : ℝ≥0∞ ↦ porosityRadius E x ε / ε) (𝓝[>] 0)

/-- Defining formula for `Metric.porosityAt`. -/
theorem porosityAt_def (E : Set X) (x : X) :
    porosityAt E x = 2 * limsup (fun ε : ℝ≥0∞ ↦ porosityRadius E x ε / ε) (𝓝[>] 0) :=
  (rfl)

private lemma map_ofReal_nhdsGT_zero :
    Filter.map ENNReal.ofReal (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact ENNReal.ofReal_pos.2 hr
  · intro s hs
    rw [Filter.mem_map] at *
    rw [(nhdsGT_basis (0 : ℝ)).mem_iff] at hs
    rcases hs with ⟨δ, hδ, hsub⟩
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (ENNReal.ofReal_pos.2 hδ)) ?_
    intro r ⟨hr0, hrδ⟩
    have hr_top : r ≠ ⊤ := ne_top_of_lt (hrδ.trans ENNReal.ofReal_lt_top)
    have htr : r.toReal ∈ Ioo (0 : ℝ) δ :=
      ⟨ENNReal.toReal_pos hr0.ne' hr_top, (ENNReal.lt_ofReal_iff_toReal_lt hr_top).1 hrδ⟩
    simpa [ENNReal.ofReal_toReal hr_top] using hsub htr

/-- Real-scale upper-limit formula for `Metric.porosityAt`. -/
theorem porosityAt_eq_two_mul_limsup_real (E : Set X) (x : X) :
    porosityAt E x =
      2 * limsup
        (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε) (𝓝[>] 0) := by
  rw [porosityAt_def, ← map_ofReal_nhdsGT_zero, ← limsup_comp]
  rfl

/-- The pointwise porosity of `univ` vanishes everywhere. -/
@[simp]
theorem porosityAt_univ (x : X) :
    porosityAt (univ : Set X) x = 0 := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  simp [porosityAt_eq_two_mul_limsup_real]

/-- Enlarging `E` decreases the pointwise porosity `porosityAt E x`. -/
theorem porosityAt_anti {E F : Set X} (hEF : E ⊆ F) (x : X) :
    porosityAt F x ≤ porosityAt E x := by
  rw [porosityAt_def, porosityAt_def]
  refine mul_le_mul_of_nonneg_left (limsup_le_limsup ?_) zero_le
  exact Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right (porosityRadius_anti hEF x ε) ε

/-- Replacing `E` by `closure E` preserves `porosityAt`. -/
@[simp]
theorem porosityAt_closure (E : Set X) (x : X) :
    porosityAt (closure E) x = porosityAt E x := by
  simp [porosityAt_def]

/-- The global *porosity* of `E` is the infimum of `porosityAt E x` over `x ∈ closure E`
(taking value `⊤` when `E = ∅`). -/
def porosity (E : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ closure E, porosityAt E x

/-- Defining formula for `Metric.porosity`. -/
theorem porosity_def (E : Set X) :
    porosity E = ⨅ x ∈ closure E, porosityAt E x :=
  (rfl)

/-- The empty subset has global porosity `⊤`. -/
@[simp]
theorem porosity_empty :
    porosity (∅ : Set X) = ⊤ := by
  simp [porosity_def]

/-- Replacing `E` by `closure E` preserves `porosity`. -/
@[simp]
theorem porosity_closure (E : Set X) :
    porosity (closure E) = porosity E := by
  simp [porosity_def]

/-- A subset `E` of a pseudometric space is *porous* if there exists `c > 0` in `ℝ≥0∞` such that
`c ≤ porosityAt E x` for every `x : X`. -/
def IsPorous (E : Set X) : Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ porosityAt E x

/-- Defining formula for `Metric.IsPorous`. -/
theorem isPorous_def (E : Set X) :
    IsPorous E = ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ porosityAt E x :=
  (rfl)

/-- Unpacking equivalence for `Metric.IsPorous`. -/
@[simp, grind =]
theorem isPorous_iff {E : Set X} :
    IsPorous E ↔ ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x : X, c ≤ porosityAt E x :=
  (Iff.rfl)

/-- Any subset of a porous set is porous. -/
theorem IsPorous.subset {E F : Set X} (hF : IsPorous F) (hEF : E ⊆ F) :
    IsPorous E := by
  rcases hF with ⟨c, hc0, hc⟩
  exact ⟨c, hc0, fun x ↦ (hc x).trans (porosityAt_anti hEF x)⟩

/-- A set `E` is porous if and only if `closure E` is porous. -/
theorem isPorous_closure_iff {E : Set X} :
    IsPorous (closure E) ↔ IsPorous E := by
  simp [isPorous_iff]

/-- The *Lipschitz porosity* of `E` at `x`: the big Lipschitz derivative of `u ↦ infDist u E` at
`x` when `x ∈ closure E`, and `1` when `x ∉ closure E`. -/
def lipPorosityAt (E : Set X) (x : X) : ℝ≥0∞ := by
  classical
  exact if x ∈ closure E then TauCeti.localLipschitzConstant (fun u ↦ infDist u E) x else 1

/-- Defining formula for `Metric.lipPorosityAt`. -/
theorem lipPorosityAt_def (E : Set X) (x : X) :
    lipPorosityAt E x = by
      classical exact
        if x ∈ closure E then TauCeti.localLipschitzConstant (fun u ↦ infDist u E) x else 1 :=
  (rfl)

/-- For `x ∈ closure E`, `lipPorosityAt E x` equals the big Lipschitz derivative of `infDist · E`
at `x`. -/
theorem lipPorosityAt_of_mem_closure {E : Set X} {x : X} (hx : x ∈ closure E) :
    lipPorosityAt E x = TauCeti.localLipschitzConstant (fun u ↦ infDist u E) x := by
  classical simp [lipPorosityAt_def, hx]

/-- For `x ∉ closure E`, `lipPorosityAt E x = 1`. -/
theorem lipPorosityAt_of_notMem_closure {E : Set X} {x : X} (hx : x ∉ closure E) :
    lipPorosityAt E x = 1 := by
  classical simp [lipPorosityAt_def, hx]

/-- Replacing `E` by `closure E` preserves `lipPorosityAt`. -/
@[simp]
theorem lipPorosityAt_closure (E : Set X) (x : X) :
    lipPorosityAt (closure E) x = lipPorosityAt E x := by
  by_cases hx : x ∈ closure E
  · rw [lipPorosityAt_of_mem_closure (by simpa using hx), lipPorosityAt_of_mem_closure hx]
    simp_rw [infDist_closure]
  · rw [lipPorosityAt_of_notMem_closure (by simpa using hx), lipPorosityAt_of_notMem_closure hx]

/-- Since `u ↦ infDist u E` is `1`-Lipschitz, `lipPorosityAt E x ≤ 1` for every `x : X`. -/
theorem lipPorosityAt_le_one (E : Set X) (x : X) :
    lipPorosityAt E x ≤ 1 := by
  by_cases hx : x ∈ closure E
  · rw [lipPorosityAt_of_mem_closure hx]
    simpa using (lipschitz_infDist_pt E).localLipschitzConstant_le x
  · rw [lipPorosityAt_of_notMem_closure hx]

/-- The empty set has Lipschitz porosity `1` at every point. -/
@[simp]
theorem lipPorosityAt_empty (x : X) :
    lipPorosityAt (∅ : Set X) x = 1 :=
  lipPorosityAt_of_notMem_closure (by simp)

/-- The whole space `univ` has Lipschitz porosity `0` at every point. -/
@[simp]
theorem lipPorosityAt_univ (x : X) :
    lipPorosityAt (univ : Set X) x = 0 := by
  rw [lipPorosityAt_of_mem_closure (by simp)]
  have hconst : (fun u : X ↦ infDist u (univ : Set X)) = fun _ ↦ 0 := by
    ext u
    exact infDist_zero_of_mem (mem_univ u)
  rw [hconst, TauCeti.localLipschitzConstant_const]

/-- The global *Lipschitz porosity* of `E` is the infimum of `lipPorosityAt E x` over
`x ∈ closure E` (taking value `⊤` when `E = ∅`). -/
def lipPorosity (E : Set X) : ℝ≥0∞ :=
  ⨅ x ∈ closure E, lipPorosityAt E x

/-- Defining formula for `Metric.lipPorosity`. -/
theorem lipPorosity_def (E : Set X) :
    lipPorosity E = ⨅ x ∈ closure E, lipPorosityAt E x :=
  (rfl)

/-- The empty subset has global Lipschitz porosity `⊤`. -/
@[simp]
theorem lipPorosity_empty :
    lipPorosity (∅ : Set X) = ⊤ := by
  simp [lipPorosity_def]

/-- Replacing `E` by `closure E` preserves `lipPorosity`. -/
@[simp]
theorem lipPorosity_closure (E : Set X) :
    lipPorosity (closure E) = lipPorosity E := by
  simp [lipPorosity_def]

end Definitions

section BoundaryAndCharacterization

variable {X : Type*} [PseudoMetricSpace X]

/-- At any point `x` outside `closure E`, the porosity `porosityAt E x` is at least `2`. -/
theorem two_le_porosityAt_of_notMem_closure {E : Set X} {x : X} (hx : x ∉ closure E) :
    2 ≤ porosityAt E x := by
  rcases Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hx) with ⟨δ, hδ, hball⟩
  have hsubE : ball x δ ⊆ Eᶜ := fun y hy ↦ fun hyE ↦ hball hy (subset_closure hyE)
  rw [porosityAt_eq_two_mul_limsup_real]
  have hneBot : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  suffices hlim : (1 : ℝ≥0∞) ≤
      limsup (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε) (𝓝[>] 0) by
    simpa using mul_le_mul_of_nonneg_left hlim zero_le
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hεδ⟩
  let r : ℝ≥0 := ⟨ε, hε0.le⟩
  have hex : ∃ u : X, ball u (r : ℝ) ⊆ ball x ε \ E := by
    refine ⟨x, fun y hy ↦ ⟨hy, ?_⟩⟩
    exact hsubE (ball_subset_ball hεδ.le hy)
  have hrad : (r : ℝ≥0∞) ≤ porosityRadius E x (ENNReal.ofReal ε) := by
    rw [porosityRadius_ofReal_eq E x hε0]
    exact le_iSup₂_of_le r hex le_rfl
  have hε_eq : ENNReal.ofReal ε = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hε0.le
  rw [hε_eq] at hrad ⊢
  have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := by
    rw [← hε_eq]
    exact (ENNReal.ofReal_pos.2 hε0).ne'
  calc
    (1 : ℝ≥0∞) = (r : ℝ≥0∞) / (r : ℝ≥0∞) := (ENNReal.div_self hr_ne0 ENNReal.coe_ne_top).symm
    _ ≤ porosityRadius E x (r : ℝ≥0∞) / (r : ℝ≥0∞) := ENNReal.div_le_div_right hrad _

/-- At any point `x ∈ closure E`, the porosity `porosityAt E x` is at most `2`. -/
theorem porosityAt_le_two_of_mem_closure {E : Set X} {x : X} (hx : x ∈ closure E) :
    porosityAt E x ≤ 2 := by
  rw [porosityAt_eq_two_mul_limsup_real]
  suffices hlim :
      limsup (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε) (𝓝[>] 0) ≤
        1 by
    simpa using mul_le_mul_of_nonneg_left hlim zero_le
  refine limsup_le_of_le (h := ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, porosityRadius_ofReal_eq E x hε]
  refine iSup₂_le fun r hex ↦ ?_
  rcases hex with ⟨u, hu⟩
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · have hr0' : r = 0 := NNReal.coe_eq_zero.1 hr0.symm
    simp [hr0']
  · have hu_mem : u ∈ ball u (r : ℝ) := mem_ball_self hr_pos
    have hux : dist u x < ε := mem_ball.1 (hu hu_mem).1
    have hδ_pos : 0 < ε - dist u x := sub_pos.2 hux
    rcases Metric.mem_closure_iff.1 hx (ε - dist u x) hδ_pos with ⟨y, hyE, hxy⟩
    have hy_not_ball : y ∉ ball u (r : ℝ) := fun hyb ↦ (hu hyb).2 hyE
    have hr_le_uy : (r : ℝ) ≤ dist y u := not_lt.1 (mt mem_ball.2 hy_not_ball)
    have hr_le_ε : (r : ℝ) ≤ ε := by
      have htri : dist y u ≤ dist x y + dist x u := dist_triangle_left y u x
      have hux' : dist x u = dist u x := dist_comm x u
      linarith
    calc
      (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hr_le_ε

/-- A subset `E` is porous if and only if its global porosity `porosity E` is strictly positive. -/
theorem isPorous_iff_porosity_pos {E : Set X} :
    IsPorous E ↔ 0 < porosity E := by
  constructor
  · rintro ⟨c, hc0, hc⟩
    have hc' : min c 2 ≤ porosity E := by
      rw [porosity_def]
      exact le_iInf₂ fun x _ ↦ (min_le_left c 2).trans (hc x)
    exact (lt_min hc0 (by norm_num)).trans_le hc'
  · intro hp
    refine ⟨min (porosity E) 2, lt_min hp (by norm_num), fun x ↦ ?_⟩
    by_cases hx : x ∈ closure E
    · refine (min_le_left _ _).trans ?_
      rw [porosity_def]
      exact iInf₂_le x hx
    · exact (min_le_right _ _).trans (two_le_porosityAt_of_notMem_closure hx)

/-- The empty subset is porous. -/
theorem IsPorous.empty : IsPorous (∅ : Set X) := by
  rw [isPorous_iff_porosity_pos, porosity_empty]
  exact ENNReal.zero_lt_top

end BoundaryAndCharacterization

section Comparison

variable {X : Type*} [PseudoMetricSpace X]

private lemma two_mul_div_two (a : ℝ≥0∞) : 2 * a / 2 = a := by
  rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

/-- For `x ∈ closure E`, half the porosity `porosityAt E x / 2` is bounded above by the Lipschitz
porosity `lipPorosityAt E x`. -/
theorem porosityAt_div_two_le_lipPorosityAt {E : Set X} {x : X} (hx : x ∈ closure E) :
    porosityAt E x / 2 ≤ lipPorosityAt E x := by
  have hE_ne : E.Nonempty := closure_nonempty_iff.1 ⟨x, hx⟩
  have hfx : infDist x E = 0 := infDist_zero_of_mem_closure hx
  rw [lipPorosityAt_of_mem_closure hx, porosityAt_eq_two_mul_limsup_real, two_mul_div_two]
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  by_cases hb0 : b = 0
  · simp [hb0]
  have hb_top : b ≠ ⊤ := by
    have hle1 : limsup (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε)
        (𝓝[>] 0) ≤ 1 := by
      have h2 := porosityAt_le_two_of_mem_closure hx
      rw [porosityAt_eq_two_mul_limsup_real] at h2
      have hdiv := ENNReal.div_le_div_right h2 2
      rwa [two_mul_div_two, ENNReal.div_self (by norm_num) (by norm_num)] at hdiv
    exact ne_top_of_lt (hb.trans_le hle1)
  have hbasis := Metric.nhdsWithin_basis_ball (x := x) (s := ({x} : Set X)ᶜ)
  rw [TauCeti.localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup]
  refine le_iInf₂ fun δ hδ ↦ ?_
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0,
      b < porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hb
  rcases (hfreq.and_eventually (Ioo_mem_nhdsGT hδ)).exists with ⟨ε, hbε, hε0, hεδ⟩
  have hε_ne0 : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε0).ne'
  have hε_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : b * ENNReal.ofReal ε < porosityRadius E x (ENNReal.ofReal ε) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hε_ne0) (Or.inl hε_top)).1 hbε
  rw [porosityRadius_ofReal_eq E x hε0] at hmul
  rcases lt_iSup_iff.1 hmul with ⟨r, hr⟩
  rcases lt_iSup_iff.1 hr with ⟨⟨u, hu⟩, hbr⟩
  have hr_pos : 0 < (r : ℝ) := by
    by_contra! hr0
    have hr_eq0 : r = 0 := NNReal.coe_eq_zero.1 (le_antisymm hr0 r.coe_nonneg)
    simp [hr_eq0] at hbr
  have hu_in_r : u ∈ ball u (r : ℝ) := mem_ball_self hr_pos
  have hu_in_ε : u ∈ ball x ε := (hu hu_in_r).1
  have hu_in_δ : u ∈ ball x δ := ball_subset_ball hεδ.le hu_in_ε
  have hr_le_inf : (r : ℝ) ≤ infDist u E := by
    rw [le_infDist hE_ne]
    intro y hyE
    by_contra! hlt
    exact (hu (mem_ball'.2 hlt)).2 hyE
  have hux_ne : u ≠ x := by
    rintro rfl
    linarith [hr_pos, hr_le_inf, hfx]
  have hd_le_ε : edist u x ≤ ENNReal.ofReal ε := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (mem_ball.1 hu_in_ε).le
  have hinf_ge_r : (r : ℝ≥0∞) ≤ edist (infDist u E) (infDist x E) := by
    rw [hfx, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg,
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hr_le_inf
  have hb_le_quot : b ≤ edist (infDist u E) (infDist x E) / edist u x := by
    by_cases hdux0 : edist u x = 0
    · have hed_pos : edist (infDist u E) (infDist x E) ≠ 0 := by
        have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (NNReal.coe_ne_zero.1 hr_pos.ne')
        exact (lt_of_lt_of_le (pos_iff_ne_zero.2 hr_ne0) hinf_ge_r).ne'
      rw [hdux0, ENNReal.div_zero hed_pos]
      exact le_top
    · refine (ENNReal.le_div_iff_mul_le (Or.inl hdux0) (Or.inl (edist_ne_top u x))).2 ?_
      exact (mul_le_mul_of_nonneg_left hd_le_ε zero_le).trans (hbr.le.trans hinf_ge_r)
  exact hb_le_quot.trans (le_iSup₂_of_le u ⟨hu_in_δ, hux_ne⟩ le_rfl)

/-- For `x ∈ closure E`, the Lipschitz porosity `lipPorosityAt E x` is bounded above by the
porosity `porosityAt E x`. -/
theorem lipPorosityAt_le_porosityAt {E : Set X} {x : X} (hx : x ∈ closure E) :
    lipPorosityAt E x ≤ porosityAt E x := by
  have hfx : infDist x E = 0 := infDist_zero_of_mem_closure hx
  have hle1 : lipPorosityAt E x ≤ 1 := lipPorosityAt_le_one E x
  rw [lipPorosityAt_of_mem_closure hx] at hle1 ⊢
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  by_cases hb0 : b = 0
  · simp [hb0]
  have hb_lt1 : b < 1 := hb.trans_le hle1
  have hb_top : b ≠ ⊤ := ne_top_of_lt hb_lt1
  have hb_real_pos : 0 < b.toReal := ENNReal.toReal_pos hb0 hb_top
  have hb_real_lt1 : b.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hb_top ENNReal.one_ne_top).2 hb_lt1
  rw [porosityAt_eq_two_mul_limsup_real]
  suffices hlim : b / 2 ≤
      limsup (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε) (𝓝[>] 0) by
    calc
      b = 2 * (b / 2) := (ENNReal.mul_div_cancel (by norm_num) (by norm_num)).symm
      _ ≤ 2 * limsup
            (fun ε : ℝ ↦ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε) (𝓝[>] 0) :=
        mul_le_mul_of_nonneg_left hlim zero_le
  refine le_limsup_of_frequently_le ?_
  rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
  intro δ hδ
  have hbasis := Metric.nhdsWithin_basis_ball (x := x) (s := ({x} : Set X)ᶜ)
  rw [TauCeti.localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup] at hb
  have hlt : b < ⨆ u ∈ ball x (δ / 2) ∩ {x}ᶜ,
      edist (infDist u E) (infDist x E) / edist u x :=
    hb.trans_le (iInf₂_le (δ / 2) (half_pos hδ))
  rcases lt_iSup_iff.1 hlt with ⟨u, hu⟩
  rcases lt_iSup_iff.1 hu with ⟨⟨hu_ball, _⟩, hquot⟩
  have hdux_pos : 0 < dist u x := by
    by_contra! hd0
    have hd_eq0 : dist u x = 0 := le_antisymm hd0 dist_nonneg
    have hinf_le : infDist u E ≤ infDist x E + dist u x := infDist_le_infDist_add_dist
    have hinf0 : infDist u E = 0 := le_antisymm (by linarith [hfx, hd_eq0]) infDist_nonneg
    simp [edist_dist, hd_eq0, hfx, hinf0] at hquot
  have hedux_ne0 : edist u x ≠ 0 := by
    rw [edist_dist]
    exact (ENNReal.ofReal_pos.2 hdux_pos).ne'
  have hmul : b * edist u x < edist (infDist u E) (infDist x E) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hedux_ne0) (Or.inl (edist_ne_top u x))).1 hquot
  have hreal_lt : b.toReal * dist u x < infDist u E := by
    rw [← ENNReal.ofReal_toReal hb_top, edist_dist, hfx, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg infDist_nonneg, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hmul
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)).1
      hmul
  let ε : ℝ := 2 * dist u x
  have hε0 : 0 < ε := by positivity
  have hεδ : ε < δ := by
    have := mem_ball.1 hu_ball
    linarith
  refine ⟨ε, ⟨hε0, hεδ⟩, ?_⟩
  let r : ℝ≥0 := ⟨b.toReal * dist u x, mul_nonneg ENNReal.toReal_nonneg dist_nonneg⟩
  have hex : ∃ v : X, ball v (r : ℝ) ⊆ ball x ε \ E := by
    refine ⟨u, fun y hy ↦ ⟨?_, ?_⟩⟩
    · rw [mem_ball] at hy ⊢
      have hy_lt : dist y u < b.toReal * dist u x := hy
      calc
        dist y x ≤ dist y u + dist u x := dist_triangle y u x
        _ < b.toReal * dist u x + dist u x := by linarith
        _ = (b.toReal + 1) * dist u x := by ring
        _ < 2 * dist u x := mul_lt_mul_of_pos_right (by linarith) hdux_pos
    · intro hyE
      have hy_lt : dist u y < infDist u E := by
        rw [dist_comm]
        exact (mem_ball.1 hy).trans hreal_lt
      exact notMem_of_dist_lt_infDist hy_lt hyE
  have hrad : (r : ℝ≥0∞) ≤ porosityRadius E x (ENNReal.ofReal ε) := by
    rw [porosityRadius_ofReal_eq E x hε0]
    exact le_iSup₂_of_le r hex le_rfl
  have hr_coe : (r : ℝ≥0∞) = b * ENNReal.ofReal (dist u x) := by
    have hrc : (r : ℝ) = b.toReal * dist u x := rfl
    rw [← ENNReal.ofReal_coe_nnreal, hrc,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb_top]
  have hε_coe : ENNReal.ofReal ε = 2 * ENNReal.ofReal (dist u x) := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    simp
  calc
    b / 2 = (b * ENNReal.ofReal (dist u x)) / (2 * ENNReal.ofReal (dist u x)) := by
      rw [ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.2 hdux_pos).ne' ENNReal.ofReal_ne_top]
    _ = (r : ℝ≥0∞) / ENNReal.ofReal ε := by rw [hr_coe, hε_coe]
    _ ≤ porosityRadius E x (ENNReal.ofReal ε) / ENNReal.ofReal ε :=
      ENNReal.div_le_div_right hrad _

/-- Half of the global porosity `porosity E / 2` is bounded above by `lipPorosity E`. -/
theorem porosity_div_two_le_lipPorosity (E : Set X) :
    porosity E / 2 ≤ lipPorosity E := by
  rw [lipPorosity_def]
  refine le_iInf₂ fun x hx ↦ ?_
  calc
    porosity E / 2 ≤ porosityAt E x / 2 := by
      rw [porosity_def]
      exact ENNReal.div_le_div_right (iInf₂_le x hx) 2
    _ ≤ lipPorosityAt E x := porosityAt_div_two_le_lipPorosityAt hx

/-- The global Lipschitz porosity `lipPorosity E` is bounded above by `porosity E`. -/
theorem lipPorosity_le_porosity (E : Set X) :
    lipPorosity E ≤ porosity E := by
  rw [lipPorosity_def, porosity_def]
  exact iInf₂_mono fun x hx ↦ lipPorosityAt_le_porosityAt hx

/-- A subset `E` is porous if and only if its global Lipschitz porosity `lipPorosity E` is strictly
positive. -/
theorem isPorous_iff_lipPorosity_pos {E : Set X} :
    IsPorous E ↔ 0 < lipPorosity E := by
  rw [isPorous_iff_porosity_pos]
  constructor
  · intro hp
    refine lt_of_lt_of_le ?_ (porosity_div_two_le_lipPorosity E)
    exact ENNReal.div_pos hp.ne' (by norm_num)
  · intro hlp
    exact hlp.trans_le (lipPorosity_le_porosity E)

end Comparison

section IsolatedPoint

variable {X : Type*}

/-- In a pseudometric space, if `0 < ε` and `ball x (2 * ε) ∩ E = {x}`, then
`infDist u E = dist u x` for every `u ∈ ball x ε`. -/
theorem infDist_eq_dist_of_ball_inter_eq_singleton [PseudoMetricSpace X] {E : Set X} {x u : X}
    {ε : ℝ} (hε : 0 < ε) (hinter : ball x (2 * ε) ∩ E = {x}) (hu : u ∈ ball x ε) :
    infDist u E = dist u x := by
  have hx_pos : 0 < 2 * ε := by positivity
  have hx_mem : x ∈ ball x (2 * ε) ∩ E := by
    rw [hinter]
    exact mem_singleton x
  have hxE : x ∈ E := hx_mem.2
  refine le_antisymm (infDist_le_dist_of_mem hxE) ?_
  rw [le_infDist ⟨x, hxE⟩]
  intro y hyE
  by_cases hyx : y = x
  · subst hyx
    exact le_rfl
  · have hy_not_ball : y ∉ ball x (2 * ε) := by
      intro hyb
      have hy_in : y ∈ ({x} : Set X) := hinter ▸ ⟨hyb, hyE⟩
      exact hyx (mem_singleton_iff.1 hy_in)
    have h2ε : 2 * ε ≤ dist y x := not_lt.1 (mt mem_ball.2 hy_not_ball)
    have hux : dist u x < ε := mem_ball.1 hu
    have htri : dist y x ≤ dist u y + dist u x := dist_triangle_left y x u
    linarith [hx_pos]

/-- At a non-isolated point `x` of the ambient metric space `X` (`[(𝓝[≠] x).NeBot]`) that is
`2 * ε`-isolated in `E` (`ball x (2 * ε) ∩ E = {x}` with `0 < ε`), the Lipschitz porosity
`lipPorosityAt E x` equals `1`. -/
theorem lipPorosityAt_eq_one_of_ball_inter_eq_singleton [MetricSpace X] {E : Set X} {x : X}
    [(𝓝[≠] x).NeBot] {ε : ℝ} (hε : 0 < ε) (hinter : ball x (2 * ε) ∩ E = {x}) :
    lipPorosityAt E x = 1 := by
  have hxE : x ∈ E := by
    have hx_mem : x ∈ ball x (2 * ε) ∩ E := hinter.symm ▸ mem_singleton x
    exact hx_mem.2
  have hx_cl : x ∈ closure E := subset_closure hxE
  refine le_antisymm (lipPorosityAt_le_one E x) ?_
  rw [lipPorosityAt_of_mem_closure hx_cl, TauCeti.localLipschitzConstant_def]
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hε), self_mem_nhdsWithin] with u hu hux
  have hinf_u : infDist u E = dist u x := infDist_eq_dist_of_ball_inter_eq_singleton hε hinter hu
  have hinf_x : infDist x E = 0 := infDist_zero_of_mem hxE
  have hd_ne0 : edist u x ≠ 0 := (edist_pos.2 hux).ne'
  have hed_eq : edist (infDist u E) (infDist x E) = edist u x := by
    rw [hinf_u, hinf_x, edist_dist, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  rw [hed_eq, ENNReal.div_self hd_ne0 (edist_ne_top u x)]

/-- At any point `x ∈ E` of a metric space `X` with `[(𝓝[≠] x).NeBot]` that is not an accumulation
point of `E`, the Lipschitz porosity `lipPorosityAt E x` equals `1`. -/
theorem lipPorosityAt_eq_one_of_not_accPt [MetricSpace X] {E : Set X} {x : X} [(𝓝[≠] x).NeBot]
    (hx : x ∈ E) (hacc : ¬ AccPt x (𝓟 E)) :
    lipPorosityAt E x = 1 := by
  rw [accPt_iff_nhds] at hacc
  push Not at hacc
  rcases hacc with ⟨U, hU, hU_eq⟩
  rcases Metric.mem_nhds_iff.1 hU with ⟨δ, hδ, hball⟩
  have hinter : ball x (2 * (δ / 2)) ∩ E = {x} := by
    ext y
    constructor
    · rintro ⟨hyb, hyE⟩
      have hyU : y ∈ U := hball (by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hyb)
      exact mem_singleton_iff.2 (hU_eq y ⟨hyU, hyE⟩)
    · rintro rfl
      exact ⟨mem_ball_self (by positivity), hx⟩
  exact lipPorosityAt_eq_one_of_ball_inter_eq_singleton (half_pos hδ) hinter

end IsolatedPoint

section RealWitnesses

/-- The singleton `{0}` in `ℝ` has Lipschitz porosity `1` at `0`. -/
theorem lipPorosityAt_singleton_real :
    lipPorosityAt ({0} : Set ℝ) 0 = 1 := by
  have hne : (𝓝[≠] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_neBot]
    intro U hU
    rcases Metric.mem_nhds_iff.1 hU with ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, hball ?_, (half_pos hδ).ne'⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hinter : ball (0 : ℝ) (2 * 1) ∩ ({0} : Set ℝ) = {0} := by
    ext y
    simp only [mem_inter_iff, mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    exact mem_ball_self (by norm_num)
  exact lipPorosityAt_eq_one_of_ball_inter_eq_singleton (by norm_num : (0 : ℝ) < 1) hinter

/-- The singleton `{0}` in `ℝ` is porous. -/
theorem isPorous_singleton_real :
    IsPorous ({0} : Set ℝ) := by
  rw [isPorous_iff_lipPorosity_pos, lipPorosity_def]
  have hcl : closure ({0} : Set ℝ) = {0} := isClosed_singleton.closure_eq
  rw [hcl, iInf_singleton, lipPorosityAt_singleton_real]
  exact zero_lt_one

/-- At the interior point `1 / 2` of `[0, 1] ⊆ ℝ`, the Lipschitz porosity vanishes. -/
theorem lipPorosityAt_Icc_mid_real :
    lipPorosityAt (Set.Icc (0 : ℝ) 1) (1 / 2) = 0 := by
  have hx_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [lipPorosityAt_of_mem_closure (subset_closure hx_mem)]
  refine nonpos_iff_eq_zero.1 <| TauCeti.localLipschitzConstant_le_of_eventually_le ?_
  have hball : ball (1 / 2 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    rw [mem_ball, Real.dist_eq, abs_lt] at hu
    constructor <;> linarith
  have hnhds : ball (1 / 2 : ℝ) (1 / 2) ∈ 𝓝 (1 / 2 : ℝ) :=
    ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [nhdsWithin_le_nhds hnhds] with u hu
  rw [infDist_zero_of_mem (hball hu), infDist_zero_of_mem hx_mem]
  simp

/-- The closed unit interval `[0, 1] ⊆ ℝ` is not porous. -/
theorem not_isPorous_Icc_zero_one :
    ¬ IsPorous (Set.Icc (0 : ℝ) 1) := by
  rw [isPorous_iff_lipPorosity_pos]
  refine not_lt.2 (nonpos_iff_eq_zero.2 ?_)
  have hx_cl : (1 / 2 : ℝ) ∈ closure (Set.Icc (0 : ℝ) 1) :=
    subset_closure ⟨by norm_num, by norm_num⟩
  refine nonpos_iff_eq_zero.1 ?_
  calc
    lipPorosity (Set.Icc (0 : ℝ) 1) ≤ lipPorosityAt (Set.Icc (0 : ℝ) 1) (1 / 2) := by
      rw [lipPorosity_def]
      exact iInf₂_le (1 / 2 : ℝ) hx_cl
    _ = 0 := lipPorosityAt_Icc_mid_real

end RealWitnesses

end Metric
