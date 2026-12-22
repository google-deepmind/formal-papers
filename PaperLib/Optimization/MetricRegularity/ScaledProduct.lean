module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

import PaperLib.Analysis.Variational.Ekeland

/-!
# Scaled Product Metric and Phelps--Ekeland Variational Principle on Complete Graphs

This module develops the $\xi$-scaled product distance on $X \times Y$,
`max (dist p.1 q.1) (ξ * dist p.2 q.2)`, the canonical metric space type synonym
`Optimization.ScaledProd ξ X Y` with uniform equivalence to `X × Y` for $\xi > 0$, completeness
permanence for subsets and graphs of set-valued maps, and Phelps's formulation of Ekeland's
variational principle together with its specialization to complete set-valued map graphs.

## Main declarations

- `Optimization.scaledProdDist`, `Optimization.scaledProdDist_def`,
  `Optimization.scaledProdDist_self`, `Optimization.scaledProdDist_comm`,
  `Optimization.dist_fst_le_scaledProdDist`, `Optimization.mul_dist_snd_le_scaledProdDist`,
  `Optimization.scaledProdDist_nonneg`, `Optimization.scaledProdDist_triangle`,
  `Optimization.scaledProdDist_eq_mul_dist_snd_of_le`,
  `Optimization.scaledProdDist_eq_dist_fst_of_le`,
  `Optimization.scaledProdDist_le_max_mul_dist`,
  `Optimization.dist_snd_le_inv_mul_scaledProdDist`,
  `Optimization.dist_le_max_inv_mul_scaledProdDist`,
  `Optimization.scaledProdDist_eq_zero_iff`, `Optimization.scaledProdDist_pos_iff`:
  the $\xi$-scaled product distance and its metric and bilipschitz comparison properties.
- `Optimization.ScaledProd`, `Optimization.ScaledProd.equivProd`,
  `Optimization.instDistScaledProd`, `Optimization.ScaledProd.dist_def`,
  `Optimization.ScaledProd.dist_eq`, `Optimization.instPseudoMetricSpaceScaledProd`,
  `Optimization.instMetricSpaceScaledProd`, `Optimization.ScaledProd.uniformEquivProd`,
  `Optimization.ScaledProd.homeomorphProd`, `Optimization.ScaledProd.continuous_fst`,
  `Optimization.ScaledProd.continuous_snd`, `Optimization.ScaledProd.instCompleteSpace`,
  `Optimization.isComplete_scaledProd_iff`,
  `Optimization.completeSpace_scaledProd_subtype_of_isComplete`:
  the scaled product metric carrier, uniform and topological equivalence with `X × Y`, and
  completeness transfer for subsets.
- `VariationalAnalysis.exists_ekeland_phelps_strict`, `VariationalAnalysis.exists_ekeland_phelps`,
  `VariationalAnalysis.exists_ekeland_on_complete_graph_scaledProdDist`:
  Phelps's Ekeland variational principle on complete metric spaces and its specialization to
  set-valued maps with complete graph under `Optimization.scaledProdDist`.
- `Optimization.scaledProdDist_half_zero_one_four`, `Optimization.scaledProd_half_dist_pos`,
  `Optimization.scaledProdDist_zero_not_eq_zero_witness`,
  `VariationalAnalysis.exists_ekeland_phelps_sq_nontrivial`,
  `VariationalAnalysis.ekeland_phelps_sq_half_minimizer`,
  `VariationalAnalysis.not_forall_sq_le_add_half_dist_one`,
  `VariationalAnalysis.exists_ekeland_on_complete_graph_id_witness`:
  concrete evaluation, non-vacuity, and sharpness witnesses on `ℝ`.
-/

@[expose] public section

open Filter Set Topology
open scoped Uniformity

/-! ### Scaled Product Distance and `Optimization.ScaledProd` -/

namespace Optimization

open Metric

section ScaledProdDist

/-- The $\xi$-scaled product distance on $X \times Y$, defined by
$\max\{\mathrm{dist}(p_1, q_1),\, \xi\,\mathrm{dist}(p_2, q_2)\}$. -/
def scaledProdDist {X Y : Type*} [Dist X] [Dist Y] (ξ : ℝ) (p q : X × Y) : ℝ :=
  max (dist p.1 q.1) (ξ * dist p.2 q.2)

/-- Unfolding formula for `Optimization.scaledProdDist`. -/
theorem scaledProdDist_def {X Y : Type*} [Dist X] [Dist Y] (ξ : ℝ) (p q : X × Y) :
    scaledProdDist ξ p q = max (dist p.1 q.1) (ξ * dist p.2 q.2) := rfl

/-- The first-coordinate distance is bounded above by `Optimization.scaledProdDist`. -/
theorem dist_fst_le_scaledProdDist {X Y : Type*} [Dist X] [Dist Y] (ξ : ℝ) (p q : X × Y) :
    dist p.1 q.1 ≤ scaledProdDist ξ p q :=
  le_max_left _ _

/-- The $\xi$-scaled second-coordinate distance is bounded above by `Optimization.scaledProdDist`.
-/
theorem mul_dist_snd_le_scaledProdDist {X Y : Type*} [Dist X] [Dist Y] (ξ : ℝ) (p q : X × Y) :
    ξ * dist p.2 q.2 ≤ scaledProdDist ξ p q :=
  le_max_right _ _

/-- When $\mathrm{dist}(p_1, q_1) \le \xi\,\mathrm{dist}(p_2, q_2)$, `Optimization.scaledProdDist`
reduces to $\xi\,\mathrm{dist}(p_2, q_2)$. -/
theorem scaledProdDist_eq_mul_dist_snd_of_le {X Y : Type*} [Dist X] [Dist Y] {ξ : ℝ}
    {p q : X × Y} (h : dist p.1 q.1 ≤ ξ * dist p.2 q.2) :
    scaledProdDist ξ p q = ξ * dist p.2 q.2 :=
  max_eq_right h

/-- When $\xi\,\mathrm{dist}(p_2, q_2) \le \mathrm{dist}(p_1, q_1)$, `Optimization.scaledProdDist`
reduces to $\mathrm{dist}(p_1, q_1)$. -/
theorem scaledProdDist_eq_dist_fst_of_le {X Y : Type*} [Dist X] [Dist Y] {ξ : ℝ}
    {p q : X × Y} (h : ξ * dist p.2 q.2 ≤ dist p.1 q.1) :
    scaledProdDist ξ p q = dist p.1 q.1 :=
  max_eq_left h

section PseudoMetric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Self-distance under `Optimization.scaledProdDist` vanishes on pseudometric factors for every
$\xi \in \mathbb{R}$. -/
@[simp, grind =]
theorem scaledProdDist_self (ξ : ℝ) (p : X × Y) : scaledProdDist ξ p p = 0 := by
  simp [scaledProdDist_def]

/-- Symmetry of `Optimization.scaledProdDist` on pseudometric factors. -/
theorem scaledProdDist_comm (ξ : ℝ) (p q : X × Y) :
    scaledProdDist ξ p q = scaledProdDist ξ q p := by
  simp only [scaledProdDist_def, dist_comm]

/-- Nonnegativity of `Optimization.scaledProdDist` on pseudometric factors for every
$\xi \in \mathbb{R}$. -/
theorem scaledProdDist_nonneg (ξ : ℝ) (p q : X × Y) : 0 ≤ scaledProdDist ξ p q :=
  dist_nonneg.trans (dist_fst_le_scaledProdDist ξ p q)

/-- Triangle inequality for `Optimization.scaledProdDist` on pseudometric factors for every
$\xi \in \mathbb{R}$. -/
theorem scaledProdDist_triangle (ξ : ℝ) (p q r : X × Y) :
    scaledProdDist ξ p r ≤ scaledProdDist ξ p q + scaledProdDist ξ q r := by
  refine max_le ?_ ?_
  · exact (dist_triangle p.1 q.1 r.1).trans
      (add_le_add (dist_fst_le_scaledProdDist ξ p q) (dist_fst_le_scaledProdDist ξ q r))
  · rcases le_total 0 ξ with hξ | hξ
    · calc ξ * dist p.2 r.2
        _ ≤ ξ * (dist p.2 q.2 + dist q.2 r.2) :=
            mul_le_mul_of_nonneg_left (dist_triangle p.2 q.2 r.2) hξ
        _ = ξ * dist p.2 q.2 + ξ * dist q.2 r.2 := mul_add _ _ _
        _ ≤ scaledProdDist ξ p q + scaledProdDist ξ q r :=
            add_le_add (mul_dist_snd_le_scaledProdDist ξ p q)
              (mul_dist_snd_le_scaledProdDist ξ q r)
    · exact (mul_nonpos_of_nonpos_of_nonneg hξ dist_nonneg).trans
        (add_nonneg (scaledProdDist_nonneg ξ p q) (scaledProdDist_nonneg ξ q r))

/-- Upper Lipschitz comparison relating `Optimization.scaledProdDist` to the supremum product
distance on $X \times Y$. -/
theorem scaledProdDist_le_max_mul_dist (ξ : ℝ) (p q : X × Y) :
    scaledProdDist ξ p q ≤ max 1 ξ * dist p q := by
  have hc : 0 ≤ max 1 ξ := zero_le_one.trans (le_max_left 1 ξ)
  refine max_le ?_ ?_
  · calc dist p.1 q.1
      _ = 1 * dist p.1 q.1 := (one_mul _).symm
      _ ≤ max 1 ξ * dist p.1 q.1 := mul_le_mul_of_nonneg_right (le_max_left 1 ξ) dist_nonneg
      _ ≤ max 1 ξ * dist p q := mul_le_mul_of_nonneg_left (le_max_left _ _) hc
  · rcases le_total 0 ξ with hξ | hξ
    · calc ξ * dist p.2 q.2
        _ ≤ max 1 ξ * dist p.2 q.2 := mul_le_mul_of_nonneg_right (le_max_right 1 ξ) dist_nonneg
        _ ≤ max 1 ξ * dist p q := mul_le_mul_of_nonneg_left (le_max_right _ _) hc
    · exact (mul_nonpos_of_nonpos_of_nonneg hξ dist_nonneg).trans (mul_nonneg hc dist_nonneg)

/-- For $\xi > 0$, the second-coordinate distance is bounded above by
$\xi^{-1}\,\mathrm{scaledProdDist}_\xi(p, q)$. -/
theorem dist_snd_le_inv_mul_scaledProdDist {ξ : ℝ} (hξ : 0 < ξ) (p q : X × Y) :
    dist p.2 q.2 ≤ ξ⁻¹ * scaledProdDist ξ p q := by
  calc dist p.2 q.2
    _ = ξ⁻¹ * (ξ * dist p.2 q.2) := (inv_mul_cancel_left₀ hξ.ne' _).symm
    _ ≤ ξ⁻¹ * scaledProdDist ξ p q :=
        mul_le_mul_of_nonneg_left (mul_dist_snd_le_scaledProdDist ξ p q) (inv_nonneg.mpr hξ.le)

/-- For $\xi > 0$, the supremum product distance on $X \times Y$ is controlled by
$\max(1, \xi^{-1})\,\mathrm{scaledProdDist}_\xi(p, q)$. -/
theorem dist_le_max_inv_mul_scaledProdDist {ξ : ℝ} (hξ : 0 < ξ) (p q : X × Y) :
    dist p q ≤ max 1 ξ⁻¹ * scaledProdDist ξ p q := by
  refine max_le ?_ ?_
  · calc dist p.1 q.1
      _ = 1 * dist p.1 q.1 := (one_mul _).symm
      _ ≤ max 1 ξ⁻¹ * dist p.1 q.1 := mul_le_mul_of_nonneg_right (le_max_left 1 ξ⁻¹) dist_nonneg
      _ ≤ max 1 ξ⁻¹ * scaledProdDist ξ p q :=
          mul_le_mul_of_nonneg_left (dist_fst_le_scaledProdDist ξ p q)
            (zero_le_one.trans (le_max_left 1 ξ⁻¹))
  · exact (dist_snd_le_inv_mul_scaledProdDist hξ p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 ξ⁻¹) (scaledProdDist_nonneg ξ p q))

end PseudoMetric

section MetricSep

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- For $\xi > 0$ on metric spaces, `Optimization.scaledProdDist` vanishes if and only if the pairs
are equal. -/
theorem scaledProdDist_eq_zero_iff {ξ : ℝ} (hξ : 0 < ξ) {p q : X × Y} :
    scaledProdDist ξ p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ scaledProdDist_self ξ p⟩
  have h1 : dist p.1 q.1 = 0 :=
    le_antisymm ((dist_fst_le_scaledProdDist ξ p q).trans_eq h) dist_nonneg
  have h2 : dist p.2 q.2 = 0 :=
    le_antisymm (by simpa [h] using dist_snd_le_inv_mul_scaledProdDist hξ p q) dist_nonneg
  exact Prod.ext (dist_eq_zero.mp h1) (dist_eq_zero.mp h2)

/-- For $\xi > 0$ on metric spaces, `Optimization.scaledProdDist` is strictly positive if and only
if the pairs are distinct. -/
theorem scaledProdDist_pos_iff {ξ : ℝ} (hξ : 0 < ξ) {p q : X × Y} :
    0 < scaledProdDist ξ p q ↔ p ≠ q := by
  rw [lt_iff_le_and_ne, and_iff_right (scaledProdDist_nonneg ξ p q), ne_comm, Ne,
    scaledProdDist_eq_zero_iff hξ]

end MetricSep

end ScaledProdDist

/-- Type synonym for $X \times Y$ carrying the $\xi$-scaled product metric
`Optimization.scaledProdDist ξ`. -/
@[ext]
structure ScaledProd (ξ : ℝ) (X : Type*) (Y : Type*) where
  /-- The first coordinate in `X`. -/
  fst : X
  /-- The second coordinate in `Y`. -/
  snd : Y

namespace ScaledProd

section Equiv

variable {ξ : ℝ} {X Y : Type*}

/-- Canonical bijection between `Optimization.ScaledProd ξ X Y` and `X × Y`. -/
def equivProd : ScaledProd ξ X Y ≃ X × Y where
  toFun p := (p.fst, p.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding formula for `Optimization.ScaledProd.equivProd`. -/
theorem equivProd_def :
    (equivProd : ScaledProd ξ X Y ≃ X × Y) =
      ⟨fun p ↦ (p.fst, p.snd), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Forward evaluation of `Optimization.ScaledProd.equivProd`. -/
@[simp, grind =]
theorem equivProd_apply (p : ScaledProd ξ X Y) : equivProd p = (p.fst, p.snd) := rfl

/-- Inverse evaluation of `Optimization.ScaledProd.equivProd`. -/
@[simp, grind =]
theorem equivProd_symm_apply (q : X × Y) :
    (equivProd.symm q : ScaledProd ξ X Y) = ⟨q.1, q.2⟩ := rfl

/-- `ScaledProd` inherits `Nonempty` from its factors. -/
instance instNonempty [Nonempty X] [Nonempty Y] : Nonempty (ScaledProd ξ X Y) :=
  equivProd.nonempty_congr.mpr inferInstance

/-- `ScaledProd` inherits `Inhabited` from its factors. -/
instance instInhabited [Inhabited X] [Inhabited Y] : Inhabited (ScaledProd ξ X Y) :=
  ⟨⟨default, default⟩⟩

end Equiv

end ScaledProd

section Instances

variable {ξ : ℝ} {X Y : Type*}

/-- Distance instance on `Optimization.ScaledProd ξ X Y` given by
`Optimization.scaledProdDist ξ`. -/
instance instDistScaledProd [Dist X] [Dist Y] : Dist (ScaledProd ξ X Y) where
  dist p q := scaledProdDist ξ (p.fst, p.snd) (q.fst, q.snd)

/-- Explicit expanded formula for `dist` on `Optimization.ScaledProd ξ X Y`. -/
theorem ScaledProd.dist_def [Dist X] [Dist Y] (p q : ScaledProd ξ X Y) :
    dist p q = max (dist p.fst q.fst) (ξ * dist p.snd q.snd) := rfl

/-- Simplification of `dist` on `Optimization.ScaledProd ξ X Y` to
`Optimization.scaledProdDist`. -/
@[simp, grind =]
theorem ScaledProd.dist_eq [Dist X] [Dist Y] (p q : ScaledProd ξ X Y) :
    dist p q = scaledProdDist ξ (p.fst, p.snd) (q.fst, q.snd) := rfl

private lemma scaledProd_uniformity_dist [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hξ : 0 < ξ) :
    𝓤[UniformSpace.comap (ScaledProd.equivProd (ξ := ξ) (X := X) (Y := Y)) inferInstance] =
      ⨅ ε > 0, 𝓟 {q : ScaledProd ξ X Y × ScaledProd ξ X Y | dist q.1 q.2 < ε} := by
  have hbasis_lhs :
      (𝓤[UniformSpace.comap (ScaledProd.equivProd (ξ := ξ) (X := X) (Y := Y))
        inferInstance]).HasBasis (fun ε : ℝ ↦ 0 < ε)
        (fun ε ↦ {q : ScaledProd ξ X Y × ScaledProd ξ X Y |
          dist (ScaledProd.equivProd q.1) (ScaledProd.equivProd q.2) < ε}) := by
    rw [uniformity_comap]
    exact (Metric.uniformity_basis_dist.comap
      (Prod.map ScaledProd.equivProd ScaledProd.equivProd)).congr
      (fun _ ↦ Iff.rfl) fun _ _ ↦ rfl
  have hbasis_rhs :
      (⨅ ε > 0, 𝓟 {q : ScaledProd ξ X Y × ScaledProd ξ X Y | dist q.1 q.2 < ε}).HasBasis
        (fun ε : ℝ ↦ 0 < ε)
        (fun ε ↦ {q : ScaledProd ξ X Y × ScaledProd ξ X Y | dist q.1 q.2 < ε}) :=
    Filter.hasBasis_biInf_principal'
      (fun ε₁ hε₁ ε₂ hε₂ ↦ ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.mp h) (min_le_left _ _),
        fun _ h ↦ lt_of_lt_of_le (mem_ofPred.mp h) (min_le_right _ _)⟩)
      ⟨1, zero_lt_one⟩
  ext s
  rw [hbasis_lhs.mem_iff, hbasis_rhs.mem_iff]
  constructor
  · rintro ⟨δ, hδ, hs⟩
    let c : ℝ := max 1 ξ⁻¹
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 ξ⁻¹)
    refine ⟨δ / c, div_pos hδ hc, fun q hq ↦ hs ?_⟩
    change dist (ScaledProd.equivProd q.1) (ScaledProd.equivProd q.2) < δ
    calc dist (ScaledProd.equivProd q.1) (ScaledProd.equivProd q.2)
      _ ≤ c * dist q.1 q.2 := dist_le_max_inv_mul_scaledProdDist hξ _ _
      _ < c * (δ / c) := mul_lt_mul_of_pos_left (mem_ofPred.mp hq) hc
      _ = δ := mul_div_cancel₀ δ hc.ne'
  · rintro ⟨ε, hε, hs⟩
    let c : ℝ := max 1 ξ
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 ξ)
    refine ⟨ε / c, div_pos hε hc, fun q hq ↦ hs ?_⟩
    change dist q.1 q.2 < ε
    calc dist q.1 q.2
      _ ≤ c * dist (ScaledProd.equivProd q.1) (ScaledProd.equivProd q.2) :=
          scaledProdDist_le_max_mul_dist ξ _ _
      _ < c * (ε / c) := mul_lt_mul_of_pos_left (mem_ofPred.mp hq) hc
      _ = ε := mul_div_cancel₀ ε hc.ne'

private lemma scaledProd_cobounded_sets [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (hξ : 0 < ξ) :
    (@Bornology.cobounded (ScaledProd ξ X Y)
      (Bornology.induced (ScaledProd.equivProd (ξ := ξ) (X := X) (Y := Y)))).sets =
      {s : Set (ScaledProd ξ X Y) | ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, dist x y ≤ C} := by
  let : Bornology (ScaledProd ξ X Y) := Bornology.induced ScaledProd.equivProd
  ext s
  change s ∈ Bornology.cobounded (ScaledProd ξ X Y) ↔
    ∃ C : ℝ, ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, dist x y ≤ C
  rw [← Bornology.isCobounded_def, ← Bornology.isBounded_compl_iff,
    Bornology.isBounded_induced, Metric.isBounded_iff]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · rintro ⟨C, hC⟩
    let c : ℝ := max 1 ξ
    have hc : 0 ≤ c := zero_le_one.trans (le_max_left 1 ξ)
    refine ⟨c * max 0 C, fun x hx y hy ↦ ?_⟩
    calc dist x y
      _ ≤ c * dist (ScaledProd.equivProd x) (ScaledProd.equivProd y) :=
          scaledProdDist_le_max_mul_dist ξ _ _
      _ ≤ c * max 0 C :=
          mul_le_mul_of_nonneg_left ((hC x hx y hy).trans (le_max_right 0 C)) hc
  · rintro ⟨C, hC⟩
    let c : ℝ := max 1 ξ⁻¹
    have hc : 0 ≤ c := zero_le_one.trans (le_max_left 1 ξ⁻¹)
    refine ⟨c * max 0 C, fun x hx y hy ↦ ?_⟩
    calc dist (ScaledProd.equivProd x) (ScaledProd.equivProd y)
      _ ≤ c * dist x y := dist_le_max_inv_mul_scaledProdDist hξ _ _
      _ ≤ c * max 0 C :=
          mul_le_mul_of_nonneg_left ((hC x hx y hy).trans (le_max_right 0 C)) hc

/-- Pseudometric space instance on `Optimization.ScaledProd ξ X Y` when `[Fact (0 < ξ)]`.

Instance-safety note: keeping `ξ : ℝ` as an explicit type parameter and gating this instance on
`[Fact (0 < ξ)]` prevents `ℝ`-parameter diamond ambiguity: `Optimization.instDistScaledProd` does
not depend on `Fact (0 < ξ)`, `toUniformSpace` and `toBornology` are pulled back along `equivProd`
independently of any `Fact` proof, `Fact` proof irrelevance ensures a unique canonical instance per
`(ξ, X, Y)`, and degenerate scales `ξ ≤ 0` cannot synthesize a spurious metric uniformity. -/
instance instPseudoMetricSpaceScaledProd [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Fact (0 < ξ)] : PseudoMetricSpace (ScaledProd ξ X Y) where
  dist := dist
  dist_self p := by exact scaledProdDist_self ξ (p.fst, p.snd)
  dist_comm p q := by exact scaledProdDist_comm ξ (p.fst, p.snd) (q.fst, q.snd)
  dist_triangle p q r := by
    exact scaledProdDist_triangle ξ (p.fst, p.snd) (q.fst, q.snd) (r.fst, r.snd)
  toUniformSpace := UniformSpace.comap ScaledProd.equivProd inferInstance
  uniformity_dist := by exact scaledProd_uniformity_dist Fact.out
  toBornology := Bornology.induced ScaledProd.equivProd
  cobounded_sets := by exact scaledProd_cobounded_sets Fact.out

/-- Metric space instance on `Optimization.ScaledProd ξ X Y` when `[Fact (0 < ξ)]`.

Instance-safety note: `[Fact (0 < ξ)]` restricts `MetricSpace` synthesis strictly to positive
scales `ξ > 0` (since `ξ = 0` fails separation on the second factor) and inherits
`toPseudoMetricSpace` definitionally from `Optimization.instPseudoMetricSpaceScaledProd`, preventing
`ℝ`-parameter diamond ambiguity across `Dist`, `UniformSpace`, `TopologicalSpace`, and
`PseudoMetricSpace`. -/
instance instMetricSpaceScaledProd [MetricSpace X] [MetricSpace Y] [Fact (0 < ξ)] :
    MetricSpace (ScaledProd ξ X Y) where
  toPseudoMetricSpace := inferInstance
  eq_of_dist_eq_zero {p q} h := by
    have hprod : (p.fst, p.snd) = (q.fst, q.snd) :=
      (scaledProdDist_eq_zero_iff (Fact.out : 0 < ξ)).mp h
    exact ScaledProd.ext (congrArg Prod.fst hprod) (congrArg Prod.snd hprod)

end Instances

namespace ScaledProd

section UniformAndComplete

variable {ξ : ℝ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fact (0 < ξ)]

/-- Canonical uniform equivalence between `Optimization.ScaledProd ξ X Y` and `X × Y` for
`[Fact (0 < ξ)]`. -/
def uniformEquivProd : ScaledProd ξ X Y ≃ᵤ X × Y where
  toEquiv := equivProd
  uniformContinuous_toFun := uniformContinuous_comap
  uniformContinuous_invFun := uniformContinuous_comap' uniformContinuous_id

/-- Unfolding formula for `Optimization.ScaledProd.uniformEquivProd`. -/
theorem uniformEquivProd_def :
    (uniformEquivProd : ScaledProd ξ X Y ≃ᵤ X × Y) =
      ⟨equivProd, uniformContinuous_comap, uniformContinuous_comap' uniformContinuous_id⟩ := rfl

/-- Underlying bijection of `Optimization.ScaledProd.uniformEquivProd`. -/
@[simp]
theorem uniformEquivProd_toEquiv :
    (uniformEquivProd : ScaledProd ξ X Y ≃ᵤ X × Y).toEquiv = equivProd := rfl

/-- Forward evaluation of `Optimization.ScaledProd.uniformEquivProd`. -/
@[simp]
theorem uniformEquivProd_apply (p : ScaledProd ξ X Y) : uniformEquivProd p = (p.fst, p.snd) := rfl

/-- Inverse evaluation of `Optimization.ScaledProd.uniformEquivProd`. -/
@[simp]
theorem uniformEquivProd_symm_apply (q : X × Y) :
    (uniformEquivProd.symm q : ScaledProd ξ X Y) = ⟨q.1, q.2⟩ := rfl

/-- Canonical homeomorphism between `Optimization.ScaledProd ξ X Y` and `X × Y` for
`[Fact (0 < ξ)]`. -/
def homeomorphProd : ScaledProd ξ X Y ≃ₜ X × Y :=
  uniformEquivProd.toHomeomorph

/-- The underlying homeomorphism of `Optimization.ScaledProd.uniformEquivProd` is
`Optimization.ScaledProd.homeomorphProd`. -/
@[simp]
theorem uniformEquivProd_toHomeomorph :
    (uniformEquivProd : ScaledProd ξ X Y ≃ᵤ X × Y).toHomeomorph = homeomorphProd := rfl

/-- Underlying bijection of `Optimization.ScaledProd.homeomorphProd`. -/
@[simp]
theorem homeomorphProd_toEquiv :
    (homeomorphProd : ScaledProd ξ X Y ≃ₜ X × Y).toEquiv = equivProd := rfl

/-- Forward evaluation of `Optimization.ScaledProd.homeomorphProd`. -/
@[simp]
theorem homeomorphProd_apply (p : ScaledProd ξ X Y) : homeomorphProd p = (p.fst, p.snd) := rfl

/-- Inverse evaluation of `Optimization.ScaledProd.homeomorphProd`. -/
@[simp]
theorem homeomorphProd_symm_apply (q : X × Y) :
    (homeomorphProd.symm q : ScaledProd ξ X Y) = ⟨q.1, q.2⟩ := rfl

/-- Continuity of the first coordinate projection on `Optimization.ScaledProd ξ X Y`. -/
@[fun_prop]
theorem continuous_fst : Continuous (fun p : ScaledProd ξ X Y ↦ p.fst) :=
  _root_.continuous_fst.comp homeomorphProd.continuous

/-- Continuity of the second coordinate projection on `Optimization.ScaledProd ξ X Y`. -/
@[fun_prop]
theorem continuous_snd : Continuous (fun p : ScaledProd ξ X Y ↦ p.snd) :=
  _root_.continuous_snd.comp homeomorphProd.continuous

/-- `Optimization.ScaledProd ξ X Y` inherits `CompleteSpace` from its factors when `[Fact (0 < ξ)]`.
-/
instance instCompleteSpace [CompleteSpace X] [CompleteSpace Y] :
    CompleteSpace (ScaledProd ξ X Y) :=
  uniformEquivProd.completeSpace_iff.mpr inferInstance

end UniformAndComplete

end ScaledProd

section Completeness

variable {ξ : ℝ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [Fact (0 < ξ)]

/-- A subset `s ⊆ X × Y` is complete in `X × Y` if and only if its preimage in
`Optimization.ScaledProd ξ X Y` is complete. -/
theorem isComplete_scaledProd_iff {s : Set (X × Y)} :
    IsComplete (ScaledProd.equivProd ⁻¹' s : Set (ScaledProd ξ X Y)) ↔ IsComplete s := by
  have himg : (ScaledProd.uniformEquivProd : ScaledProd ξ X Y ≃ᵤ X × Y).symm '' s =
      ScaledProd.equivProd ⁻¹' s :=
    ScaledProd.equivProd.symm.image_eq_preimage_symm s
  rw [← himg]
  exact ScaledProd.uniformEquivProd.symm.isUniformEmbedding.isComplete_iff

/-- Any complete subset `s ⊆ X × Y` yields a complete subtype of `Optimization.ScaledProd ξ X Y`
when `[Fact (0 < ξ)]`. -/
theorem completeSpace_scaledProd_subtype_of_isComplete {s : Set (X × Y)} (hs : IsComplete s) :
    CompleteSpace {p : ScaledProd ξ X Y // (p.fst, p.snd) ∈ s} :=
  (isComplete_scaledProd_iff.mpr hs).completeSpace_coe

end Completeness

end Optimization

/-! ### Phelps's Ekeland Variational Principle and Complete-Graph Specialization -/

namespace VariationalAnalysis

open Metric Optimization

section PhelpsEkeland

/-- **Strict Phelps formulation of Ekeland's variational principle**: on a complete metric space
`M`, if `f : M → ℝ` is lower semicontinuous and bounded below, `lam > 0`, and `xBar : M` satisfies
`f xBar ≤ sInf (Set.range f) + lam * eps`, then there exists `yBar : M` such that
`f yBar ≤ f xBar - lam * dist xBar yBar`, `dist xBar yBar ≤ eps`, and
`f yBar < f x + lam * dist x yBar` for all `x ≠ yBar` (without requiring `0 < eps`). -/
theorem exists_ekeland_phelps_strict {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → ℝ} (hf : LowerSemicontinuous f) (hbdd : BddBelow (Set.range f))
    {lam : ℝ} (hlam : 0 < lam) {xBar : M} {eps : ℝ}
    (hmin : f xBar ≤ sInf (Set.range f) + lam * eps) :
    ∃ yBar : M, f yBar ≤ f xBar - lam * dist xBar yBar ∧ dist xBar yBar ≤ eps ∧
      ∀ x : M, x ≠ yBar → f yBar < f x + lam * dist x yBar := by
  by_cases heps : 0 < eps
  · have hslope : (lam * eps) / eps = lam := mul_div_cancel_right₀ lam heps.ne'
    obtain ⟨yBar, hy_le, hy_dist, hy_strict⟩ :=
      TauCeti.ekeland_two_param hf hbdd (mul_pos hlam heps) heps hmin
    rw [hslope] at hy_le hy_strict
    refine ⟨yBar, ?_, ?_, hy_strict⟩
    · rw [dist_comm]
      linarith
    · rwa [dist_comm]
  · push Not at heps
    have hinf_le : sInf (Set.range f) ≤ f xBar := csInf_le hbdd (Set.mem_range_self xBar)
    have heps0 : eps = 0 :=
      le_antisymm heps (nonneg_of_mul_nonneg_right (by linarith) hlam)
    have hfx_le : f xBar ≤ sInf (Set.range f) := by
      simpa only [heps0, mul_zero, add_zero] using hmin
    refine ⟨xBar, ?_, ?_, fun x hne ↦ ?_⟩
    · simp
    · simp [heps0]
    · have hfx_x : f xBar ≤ f x := hfx_le.trans (csInf_le hbdd (Set.mem_range_self x))
      have hpos : 0 < lam * dist x xBar := mul_pos hlam (dist_pos.mpr hne)
      linarith

/-- **Phelps formulation of Ekeland's variational principle**: on a complete metric space `M`, if
`f : M → ℝ` is lower semicontinuous and bounded below, `lam > 0`, and `xBar : M` satisfies
`f xBar ≤ sInf (Set.range f) + lam * eps`, then there exists `yBar : M` such that
`f yBar ≤ f xBar - lam * dist xBar yBar`, `dist xBar yBar ≤ eps`, and
`f yBar ≤ f x + lam * dist x yBar` for all `x : M` (without requiring `0 < eps`). -/
theorem exists_ekeland_phelps {M : Type*} [MetricSpace M] [CompleteSpace M]
    {f : M → ℝ} (hf : LowerSemicontinuous f) (hbdd : BddBelow (Set.range f))
    {lam : ℝ} (hlam : 0 < lam) {xBar : M} {eps : ℝ}
    (hmin : f xBar ≤ sInf (Set.range f) + lam * eps) :
    ∃ yBar : M, f yBar ≤ f xBar - lam * dist xBar yBar ∧ dist xBar yBar ≤ eps ∧
      ∀ x : M, f yBar ≤ f x + lam * dist x yBar := by
  obtain ⟨yBar, hy_le, hy_dist, hy_strict⟩ :=
    exists_ekeland_phelps_strict hf hbdd hlam hmin
  refine ⟨yBar, hy_le, hy_dist, fun x ↦ ?_⟩
  rcases eq_or_ne x yBar with rfl | hne
  · simp
  · exact (hy_strict x hne).le

/-- **Ekeland variational principle on a complete set-valued map graph under `scaledProdDist`**:
for metric spaces `X` and `Y`, a correspondence `F : X → Set Y` with complete graph
`SetValuedMap.graph F`, parameters `ξ > 0`, `r > 0`, and `(x₀, v₀) ∈ SetValuedMap.graph F`
satisfying `dist v₀ y ≤ r * t`, there exists `(x₁, v₁) ∈ SetValuedMap.graph F` within
`scaledProdDist ξ`-radius `t` of `(x₀, v₀)` improving `dist · y` by at least
`r * scaledProdDist ξ (x₁, v₁) (x₀, v₀)` and minimizing
`dist w y + r * scaledProdDist ξ (u, w) (x₁, v₁)` over all `(u, w) ∈ SetValuedMap.graph F`. -/
theorem exists_ekeland_on_complete_graph_scaledProdDist
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} (hF : IsComplete (SetValuedMap.graph F))
    {ξ r t : ℝ} (hξ : 0 < ξ) (hr : 0 < r) {x₀ : X} {v₀ y : Y}
    (hx₀ : (x₀, v₀) ∈ SetValuedMap.graph F) (hdist : dist v₀ y ≤ r * t) :
    ∃ x₁ : X, ∃ v₁ : Y, (x₁, v₁) ∈ SetValuedMap.graph F ∧
      dist v₁ y ≤ dist v₀ y - r * scaledProdDist ξ (x₁, v₁) (x₀, v₀) ∧
      scaledProdDist ξ (x₁, v₁) (x₀, v₀) ≤ t ∧
      ∀ u : X, ∀ w : Y, (u, w) ∈ SetValuedMap.graph F →
        dist v₁ y ≤ dist w y + r * scaledProdDist ξ (u, w) (x₁, v₁) := by
  have : Fact (0 < ξ) := ⟨hξ⟩
  have : CompleteSpace {p : ScaledProd ξ X Y // (p.fst, p.snd) ∈ SetValuedMap.graph F} :=
    completeSpace_scaledProd_subtype_of_isComplete hF
  let φ : {p : ScaledProd ξ X Y // (p.fst, p.snd) ∈ SetValuedMap.graph F} → ℝ :=
    fun p ↦ dist p.val.snd y
  have hφ_cont : Continuous φ :=
    (ScaledProd.continuous_snd.comp continuous_subtypeVal).dist continuous_const
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨p, rfl⟩; exact dist_nonneg⟩
  have : Nonempty {p : ScaledProd ξ X Y // (p.fst, p.snd) ∈ SetValuedMap.graph F} :=
    ⟨⟨⟨x₀, v₀⟩, hx₀⟩⟩
  have hinf_nonneg : 0 ≤ sInf (Set.range φ) :=
    le_csInf (Set.range_nonempty φ) (by rintro _ ⟨p, rfl⟩; exact dist_nonneg)
  have hmin : φ ⟨⟨x₀, v₀⟩, hx₀⟩ ≤ sInf (Set.range φ) + r * t := by
    have hval : φ ⟨⟨x₀, v₀⟩, hx₀⟩ = dist v₀ y := rfl
    linarith
  obtain ⟨⟨⟨x₁, v₁⟩, hx₁⟩, h₁, h₂, h₃⟩ :=
    exists_ekeland_phelps hφ_cont.lowerSemicontinuous hφ_bdd hr hmin
  refine ⟨x₁, v₁, hx₁, ?_, ?_, fun u w huw ↦ ?_⟩
  · simpa only [φ, Subtype.dist_eq, ScaledProd.dist_eq,
      scaledProdDist_comm ξ (x₀, v₀) (x₁, v₁)] using h₁
  · simpa only [Subtype.dist_eq, ScaledProd.dist_eq,
      scaledProdDist_comm ξ (x₀, v₀) (x₁, v₁)] using h₂
  · simpa only [φ, Subtype.dist_eq, ScaledProd.dist_eq] using h₃ ⟨⟨u, w⟩, huw⟩

end PhelpsEkeland

end VariationalAnalysis

/-! ### Concrete Evaluation, Non-Vacuity, and Sharpness Witnesses on `ℝ` -/

namespace Optimization

open Metric

section Witnesses

/-- Concrete evaluation witness: `scaledProdDist (1 / 2) ((0 : ℝ), (0 : ℝ)) (1, 4) = 2`. -/
theorem scaledProdDist_half_zero_one_four :
    scaledProdDist (1 / 2) ((0 : ℝ), (0 : ℝ)) (1, 4) = 2 := by
  rw [scaledProdDist_def]
  norm_num [Real.dist_eq]

/-- Strict positive distance witness on `Optimization.ScaledProd (1 / 2) ℝ ℝ`: `(0, 0) ≠ (1, 4)`
and `0 < dist (⟨0, 0⟩ : ScaledProd (1 / 2) ℝ ℝ) ⟨1, 4⟩`. -/
theorem scaledProd_half_dist_pos :
    (⟨0, 0⟩ : ScaledProd (1 / 2) ℝ ℝ) ≠ ⟨1, 4⟩ ∧
      0 < dist (⟨0, 0⟩ : ScaledProd (1 / 2) ℝ ℝ) ⟨1, 4⟩ := by
  refine ⟨fun h ↦ zero_ne_one (congrArg ScaledProd.fst h), ?_⟩
  rw [ScaledProd.dist_eq, scaledProdDist_half_zero_one_four]
  norm_num

/-- Sharpness witness for `0 < ξ`: at `ξ = 0`, distinct pairs `((0 : ℝ), (0 : ℝ))` and `(0, 1)`
have zero `Optimization.scaledProdDist`. -/
theorem scaledProdDist_zero_not_eq_zero_witness :
    ((0 : ℝ), (0 : ℝ)) ≠ (0, 1) ∧ scaledProdDist 0 ((0 : ℝ), (0 : ℝ)) (0, 1) = 0 := by
  refine ⟨fun h ↦ zero_ne_one (congrArg Prod.snd h), ?_⟩
  rw [scaledProdDist_def]
  norm_num [Real.dist_eq]

end Witnesses

end Optimization

namespace VariationalAnalysis

section Witnesses

open Metric Optimization

/-- Active nontrivial witness of `VariationalAnalysis.exists_ekeland_phelps` on
`fun x : ℝ ↦ x ^ 2` with `lam = 1`, `xBar = 1 / 2 ≠ 0`, and `eps = 1 / 4`, yielding an Ekeland
point `yBar ≠ 0`. -/
theorem exists_ekeland_phelps_sq_nontrivial :
    ∃ yBar : ℝ, yBar ≠ 0 ∧
      yBar ^ 2 ≤ (1 / 2 : ℝ) ^ 2 - 1 * dist (1 / 2 : ℝ) yBar ∧
      dist (1 / 2 : ℝ) yBar ≤ 1 / 4 ∧
      ∀ x : ℝ, yBar ^ 2 ≤ x ^ 2 + 1 * dist x yBar := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  have hf_lsc : LowerSemicontinuous f := (continuous_pow 2).lowerSemicontinuous
  have hf_bdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨x, rfl⟩; exact sq_nonneg x⟩
  have hf_inf : sInf (Set.range f) = 0 :=
    le_antisymm (csInf_le hf_bdd ⟨0, by simp [f]⟩)
      (le_csInf (Set.range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact sq_nonneg x))
  have hmin : f (1 / 2 : ℝ) ≤ sInf (Set.range f) + 1 * (1 / 4 : ℝ) := by
    rw [hf_inf]
    norm_num [f]
  obtain ⟨yBar, hy_le, hy_dist, hy_all⟩ :=
    exists_ekeland_phelps hf_lsc hf_bdd zero_lt_one hmin
  have hy_ne : yBar ≠ 0 := by
    rw [Real.dist_eq, abs_le] at hy_dist
    linarith
  exact ⟨yBar, hy_ne, hy_le, hy_dist, hy_all⟩

/-- Explicit nontrivial perturbed minimizer witness at `yBar = 1 / 2 ≠ 0` for `fun x : ℝ ↦ x ^ 2`
with slope `lam = 1`. -/
theorem ekeland_phelps_sq_half_minimizer :
    (1 / 2 : ℝ) ≠ 0 ∧ ∀ x : ℝ, (1 / 2 : ℝ) ^ 2 ≤ x ^ 2 + 1 * dist x (1 / 2 : ℝ) := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  rw [one_mul, Real.dist_eq]
  rcases le_total x (1 / 2) with hx | hx
  · nlinarith [neg_le_abs (x - 1 / 2), sq_nonneg (x - 1 / 2)]
  · nlinarith [le_abs_self (x - 1 / 2)]

/-- Negative witness showing the Ekeland perturbed minimality inequality for `fun x : ℝ ↦ x ^ 2`
is non-tautological: at `xBar = 1 ≠ 0` and slope `lam = 1 / 2`, `x ↦ x ^ 2 + (1 / 2) * dist x 1`
is not minimized at `1`. -/
theorem not_forall_sq_le_add_half_dist_one :
    ¬ ∀ x : ℝ, (1 : ℝ) ^ 2 ≤ x ^ 2 + (1 / 2 : ℝ) * dist x 1 := by
  intro h
  have h0 := h 0
  norm_num [Real.dist_eq] at h0

/-- Active nontrivial witness of
`VariationalAnalysis.exists_ekeland_on_complete_graph_scaledProdDist` on the identity
correspondence `F : ℝ → Set ℝ := fun x ↦ {x}` (closed diagonal graph in `ℝ × ℝ`) at `ξ = 1 / 2`,
`r = 1`, `x₀ = 1`, `v₀ = 1`, `y = 0`, `t = 1`. -/
theorem exists_ekeland_on_complete_graph_id_witness :
    ∃ x₁ : ℝ, ∃ v₁ : ℝ, (x₁, v₁) ∈ SetValuedMap.graph (fun x : ℝ ↦ {x}) ∧
      dist v₁ 0 ≤ dist (1 : ℝ) 0 - 1 * scaledProdDist (1 / 2) (x₁, v₁) (1, 1) ∧
      scaledProdDist (1 / 2) (x₁, v₁) (1, 1) ≤ 1 ∧
      ∀ u w : ℝ, (u, w) ∈ SetValuedMap.graph (fun x : ℝ ↦ {x}) →
        dist v₁ 0 ≤ dist w 0 + 1 * scaledProdDist (1 / 2) (u, w) (x₁, v₁) := by
  let F : ℝ → Set ℝ := fun x ↦ {x}
  have hgraph_eq : SetValuedMap.graph F = {p : ℝ × ℝ | p.2 = p.1} := by
    ext p
    simp [SetValuedMap.mem_graph_iff, F]
  have hF : IsComplete (SetValuedMap.graph F) := by
    rw [hgraph_eq]
    exact (isClosed_eq continuous_snd continuous_fst).isComplete
  have hx₀ : ((1 : ℝ), (1 : ℝ)) ∈ SetValuedMap.graph F := by
    simp [SetValuedMap.mem_graph_iff, F]
  have hdist : dist (1 : ℝ) 0 ≤ 1 * 1 := by norm_num [Real.dist_eq]
  exact exists_ekeland_on_complete_graph_scaledProdDist hF (by norm_num) zero_lt_one hx₀ hdist

end Witnesses

end VariationalAnalysis
