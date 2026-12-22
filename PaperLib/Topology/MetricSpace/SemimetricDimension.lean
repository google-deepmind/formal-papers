module

public import PaperLib.Topology.MetricSpace.NormalSemimetric
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import PaperLib.Topology.MetricSpace.SemimetricPacking

/-!
# Semimetric Hausdorff Measure, Minkowski Dimensions, Strong Regularity, and Geometric Doubling

This module develops geometric measure theory and metric-type regularity on semimetric spaces:
- Strong regularity (`Metric.IsStronglyRegularSemimetric`) via linear small-scale control of the
  two-step triangle modulus $\Phi_c(r, r) \le \mathrm{ofReal}(C r)$ and its $\limsup$
  characterization, plus permanence for quasi-metric ($b$-metric) spaces.
- Geometric doubling (`Metric.IsSemimetricDoubling`) for open semimetric balls and iterated
  dyadic ball-covering bounds.
- Semimetric Hausdorff premeasure and outer measure (`Metric.semimetricHausdorffPremeasure`,
  `Metric.semimetricHausdorffMeasure`), open-cover Hausdorff premeasure and outer measure
  (`Metric.semimetricOpenHausdorffPremeasure`, `Metric.semimetricOpenHausdorffMeasure`), agreement
  with `MeasureTheory.Measure.hausdorffMeasure` on pseudometric spaces, Carathéodory measurability
  of Borel sets in `Metric.semimetricTopology c`, similitude scaling, and exponent monotonicity.
- Semimetric Hausdorff dimension (`Metric.semimetricHausdorffDim`) and lower/upper Minkowski
  (box-counting) dimensions (`Metric.semimetricLowerMinkowskiDim`,
  `Metric.semimetricUpperMinkowskiDim`), together with the fundamental dimension inequality
  $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{M}}(A) \le \overline{\dim}_{\mathrm{M}}(A)$.

## Main declarations

- `Metric.IsStronglyRegularSemimetric`, `Metric.IsStronglyRegularSemimetric.isRegularSemimetric`,
  `Metric.isStronglyRegularSemimetric_iff_limsup`, `Metric.isNormalSemimetric_of_quasiMetric`,
  `Metric.isStronglyRegularSemimetric_of_quasiMetric`: strong regularity, $\limsup$ equivalence,
  and quasi-metric ($b$-metric) permanence.
- `Metric.IsSemimetricDoubling`, `Metric.exists_ball_cover_pow_of_doubling`: geometric doubling
  and multi-scale dyadic covering bounds.
- `Metric.semimetricHausdorffPremeasure`, `Metric.semimetricHausdorffMeasure`,
  `Metric.semimetricOpenHausdorffPremeasure`, `Metric.semimetricOpenHausdorffMeasure`,
  `Metric.semimetricHausdorffMeasure_le_semimetricOpenHausdorffMeasure`,
  `Metric.semimetricHausdorffMeasure_dist`, `Metric.borel_le_caratheodory_semimetricHausdorff`,
  `Metric.borel_le_caratheodory_semimetricOpenHausdorff`,
  `Metric.semimetricHausdorffMeasure_image_of_similitude`,
  `Metric.semimetricOpenHausdorffMeasure_image_of_similitude`,
  `Metric.semimetricHausdorffMeasure_eq_zero_of_lt`: semimetric Hausdorff outer measures, Borel
  Carathéodory measurability, similitude scaling, and zero-measure above finite-measure exponents.
- `Metric.semimetricHausdorffDim`, `Metric.semimetricHausdorffDim_eq_of_pos_of_lt_top`,
  `Metric.semimetricCoveringNumber`, `Metric.semimetricLowerMinkowskiDim`,
  `Metric.semimetricUpperMinkowskiDim`,
  `Metric.semimetricLowerMinkowskiDim_le_semimetricUpperMinkowskiDim`,
  `Metric.semimetricHausdorffDim_le_semimetricLowerMinkowskiDim`: Hausdorff and Minkowski
  dimensions and their ordering.
-/

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Metric

/-! ### Strong regularity and quasi-metric spaces -/

section StrongRegularity

variable {X : Type*}

/-- A semimetric $c : X \to X \to \mathbb{R}$ is *strongly regular* if there exist $C > 0$ and
$R > 0$ such that $\Phi_c(r, r) \le \mathrm{ofReal}(C r)$ for all $r \in (0, R)$. -/
def IsStronglyRegularSemimetric (c : X → X → ℝ) : Prop :=
  IsSemimetric c ∧ ∃ C > 0, ∃ R > 0, ∀ r : ℝ, 0 < r → r < R →
    semimetricTriangleModulus c r r ≤ ENNReal.ofReal (C * r)

/-- Equational unfolding of `Metric.IsStronglyRegularSemimetric`. -/
theorem isStronglyRegularSemimetric_def (c : X → X → ℝ) :
    IsStronglyRegularSemimetric c =
      (IsSemimetric c ∧ ∃ C > 0, ∃ R > 0, ∀ r : ℝ, 0 < r → r < R →
        semimetricTriangleModulus c r r ≤ ENNReal.ofReal (C * r)) := rfl

/-- Logical characterization of `Metric.IsStronglyRegularSemimetric`. -/
@[simp, grind =]
theorem isStronglyRegularSemimetric_iff {c : X → X → ℝ} :
    IsStronglyRegularSemimetric c ↔
      IsSemimetric c ∧ ∃ C > 0, ∃ R > 0, ∀ r : ℝ, 0 < r → r < R →
        semimetricTriangleModulus c r r ≤ ENNReal.ofReal (C * r) := Iff.rfl

/-- Every strongly regular semimetric is a regular semimetric. -/
theorem IsStronglyRegularSemimetric.isRegularSemimetric {c : X → X → ℝ}
    (hc : IsStronglyRegularSemimetric c) : IsRegularSemimetric c := by
  obtain ⟨hsem, C, hC, R, hR, hbound⟩ := hc
  rw [isRegularSemimetric_iff]
  refine ⟨hsem, fun ε hε ↦ ?_⟩
  let δ : ℝ := min (R / 2) (ε / (2 * C))
  have hδ : 0 < δ := lt_min (half_pos hR) (div_pos hε (by positivity))
  have hδ_lt_R : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  refine ⟨δ, hδ, fun x y z hxy hyz ↦ ?_⟩
  have h1 : ENNReal.ofReal (c x z) ≤ semimetricTriangleModulus c δ δ :=
    ofReal_le_semimetricTriangleModulus hxy.le hyz.le
  have h2 : semimetricTriangleModulus c δ δ ≤ ENNReal.ofReal (C * δ) :=
    hbound δ hδ hδ_lt_R
  have h3 : C * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * C) := min_le_right _ _
    calc C * δ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hle hC.le
      _ = ε / 2 := by field_simp [hC.ne']
  have h4 : c x z ≤ C * δ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h1.trans h2)
  linarith

/-- Characterization of `Metric.IsStronglyRegularSemimetric` via finiteness of the right-hand
$\limsup$ of $\Phi_c(r, r) / \mathrm{ofReal}(r)$ as $r \to 0^+$. -/
theorem isStronglyRegularSemimetric_iff_limsup {c : X → X → ℝ} :
    IsStronglyRegularSemimetric c ↔
      IsSemimetric c ∧
        Filter.limsup (fun r : ℝ ↦ semimetricTriangleModulus c r r / ENNReal.ofReal r)
          (𝓝[>] 0) < ⊤ := by
  refine ⟨fun ⟨hsem, C, hC, R, hR, hbound⟩ ↦ ⟨hsem, ?_⟩, fun ⟨hsem, hlim⟩ ↦ ⟨hsem, ?_⟩⟩
  · have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        semimetricTriangleModulus c r r / ENNReal.ofReal r ≤ ENNReal.ofReal C := by
      filter_upwards [Ioo_mem_nhdsGT hR] with r ⟨hr0, hrR⟩
      calc semimetricTriangleModulus c r r / ENNReal.ofReal r
          ≤ ENNReal.ofReal (C * r) / ENNReal.ofReal r :=
            ENNReal.div_le_div_right (hbound r hr0 hrR) _
        _ = (ENNReal.ofReal C * ENNReal.ofReal r) / ENNReal.ofReal r := by
            rw [ENNReal.ofReal_mul hC.le]
        _ = ENNReal.ofReal C :=
            ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
    exact (Filter.limsup_le_of_le (by isBoundedDefault) hev).trans_lt ENNReal.ofReal_lt_top
  · obtain ⟨M, hlim_lt, hM_lt⟩ := exists_between hlim
    have hM_ev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        semimetricTriangleModulus c r r / ENNReal.ofReal r < M :=
      Filter.eventually_lt_of_limsup_lt hlim_lt
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhdsWithin_iff.mp hM_ev
    let C : ℝ := M.toReal + 1
    refine ⟨C, by positivity, R, hR_pos, fun r hr0 hrR ↦ ?_⟩
    have hmem : r ∈ Metric.ball (0 : ℝ) R ∩ Ioi 0 := by
      refine ⟨?_, hr0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
      exact hrR
    have hdiv_lt : semimetricTriangleModulus c r r / ENNReal.ofReal r < M := hR_sub hmem
    have hmul : semimetricTriangleModulus c r r ≤ M * ENNReal.ofReal r :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hr0).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp hdiv_lt.le
    have hM_le : M ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal hM_lt.ne]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    calc semimetricTriangleModulus c r r ≤ M * ENNReal.ofReal r := hmul
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal r :=
        mul_le_mul_of_nonneg_right hM_le zero_le
      _ = ENNReal.ofReal (C * r) := (ENNReal.ofReal_mul (by positivity)).symm

/-- Every quasi-metric ($b$-metric) semimetric space ($c(x, z) \le K (c(x, y) + c(y, z))$ with
$K \ge 1$) is normal. -/
theorem isNormalSemimetric_of_quasiMetric {c : X → X → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hq : ∀ x y z : X, c x z ≤ K * (c x y + c y z)) : IsNormalSemimetric c := by
  intro r₁ r₂
  let M : ℝ := K * (max r₁ 0 + max r₂ 0)
  rw [semimetricTriangleModulus_def]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
  have hle : c x z ≤ M := by
    calc c x z ≤ K * (c x y + c y z) := hq x y z
      _ ≤ K * (max r₁ 0 + max r₂ 0) :=
        mul_le_mul_of_nonneg_left (add_le_add (hxy.trans (le_max_left r₁ 0))
          (hyz.trans (le_max_left r₂ 0))) (by linarith)
  exact ENNReal.ofReal_le_ofReal hle

/-- Every quasi-metric ($b$-metric) semimetric space ($c(x, z) \le K (c(x, y) + c(y, z))$ with
$K \ge 1$) is strongly regular. -/
theorem isStronglyRegularSemimetric_of_quasiMetric {c : X → X → ℝ} (hc : IsSemimetric c)
    {K : ℝ} (hK : 1 ≤ K) (hq : ∀ x y z : X, c x z ≤ K * (c x y + c y z)) :
    IsStronglyRegularSemimetric c := by
  refine ⟨hc, 2 * K, by positivity, 1, zero_lt_one, fun r hr0 _ ↦ ?_⟩
  rw [semimetricTriangleModulus_def]
  refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun z ↦ iSup_le fun hxy ↦ iSup_le fun hyz ↦ ?_
  have hle : c x z ≤ 2 * K * r := by
    calc c x z ≤ K * (c x y + c y z) := hq x y z
      _ ≤ K * (r + r) := mul_le_mul_of_nonneg_left (add_le_add hxy hyz) (by linarith)
      _ = 2 * K * r := by ring
  exact ENNReal.ofReal_le_ofReal hle

end StrongRegularity

/-! ### Geometric doubling for semimetric balls -/

section GeometricDoubling

variable {X : Type*}

/-- A semimetric $c : X \to X \to \mathbb{R}$ is *geometrically doubling* if there exists
$N_0 \in \mathbb{N}$ such that every open ball $B_c(x, r)$ ($r > 0$) can be covered by at most
$N_0$ open balls of radius $r / 2$. -/
def IsSemimetricDoubling (c : X → X → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ (x : X) {r : ℝ}, 0 < r →
    ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2)

/-- Equational unfolding of `Metric.IsSemimetricDoubling`. -/
theorem isSemimetricDoubling_def (c : X → X → ℝ) :
    IsSemimetricDoubling c =
      (∃ N₀ : ℕ, ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2)) :=
  rfl

/-- Logical characterization of `Metric.IsSemimetricDoubling`. -/
@[simp, grind =]
theorem isSemimetricDoubling_iff {c : X → X → ℝ} :
    IsSemimetricDoubling c ↔
      ∃ N₀ : ℕ, ∀ (x : X) {r : ℝ}, 0 < r →
        ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2) :=
  Iff.rfl

/-- Iterated dyadic covering bound: if every ball of radius $r > 0$ is covered by at most $N_0$
balls of radius $r / 2$, then every ball of radius $r > 0$ is covered by at most $N_0^k$ balls
of radius $r / 2^k$. -/
theorem exists_ball_cover_pow_of_doubling {c : X → X → ℝ} {N₀ : ℕ}
    (hdoub : ∀ (x : X) {r : ℝ}, 0 < r →
      ∃ s : Finset X, s.card ≤ N₀ ∧ semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2))
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset X, s.card ≤ N₀ ^ k ∧
      semimetricBall c x r ⊆ ⋃ y ∈ s, semimetricBall c y (r / 2 ^ k) := by
  classical
  induction k generalizing x r with
  | zero =>
    exact ⟨{x}, by simp, fun y hy ↦ by simpa using hy⟩
  | succ k ih =>
    obtain ⟨s₁, hs₁_card, hs₁_cov⟩ := hdoub x hr
    have hr2 : 0 < r / 2 := half_pos hr
    choose f hf_card hf_cov using fun y : X ↦ ih y hr2
    refine ⟨s₁.biUnion f, ?_, fun z hz ↦ ?_⟩
    · calc (s₁.biUnion f).card ≤ ∑ y ∈ s₁, (f y).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ s₁, N₀ ^ k := Finset.sum_le_sum fun y _ ↦ hf_card y
        _ = s₁.card * N₀ ^ k := by simp
        _ ≤ N₀ * N₀ ^ k := Nat.mul_le_mul_right _ hs₁_card
        _ = N₀ ^ (k + 1) := by rw [pow_succ']
    · obtain ⟨y, hys₁, hzy⟩ := mem_iUnion₂.mp (hs₁_cov hz)
      obtain ⟨w, hwf, hzw⟩ := mem_iUnion₂.mp (hf_cov y hzy)
      have hdiv : r / 2 / 2 ^ k = r / 2 ^ (k + 1) := by rw [pow_succ', div_div]
      rw [hdiv] at hzw
      exact mem_iUnion₂.mpr ⟨w, Finset.mem_biUnion.mpr ⟨y, hys₁, hwf⟩, hzw⟩

end GeometricDoubling

/-! ### Semimetric Hausdorff outer measures and open-cover Hausdorff outer measures -/

section SemimetricHausdorff

variable {X : Type*}

/-- Scale-$\delta$ $\alpha$-dimensional Hausdorff pre-outer-measure on $(X, c)$ defined via
arbitrary coverings of $c$-diameter at most $\delta$. -/
noncomputable def semimetricHausdorffPremeasure (c : X → X → ℝ) (α : ℝ) (δ : ℝ≥0∞) :
    OuterMeasure X :=
  OuterMeasure.boundedBy <|
    extend fun (B : Set X) (_ : semimetricDiam c B ≤ δ) ↦
      ⨆ _ : B.Nonempty, semimetricDiam c B ^ α

/-- $\alpha$-dimensional Hausdorff outer measure $\mathcal{H}^\alpha_c$ on $(X, c)$. -/
noncomputable def semimetricHausdorffMeasure (c : X → X → ℝ) (α : ℝ) : OuterMeasure X :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricHausdorffPremeasure c α δ

/-- Scale-$\delta$ $\alpha$-dimensional open-cover Hausdorff pre-outer-measure
$\mathcal{H}^\alpha_{o;\delta}$ on $(X, c)$ defined via coverings by $\sigma_c$-open sets of
$c$-diameter at most $\delta$. -/
noncomputable def semimetricOpenHausdorffPremeasure (c : X → X → ℝ) (α : ℝ) (δ : ℝ≥0∞) :
    OuterMeasure X :=
  OuterMeasure.boundedBy <|
    extend fun (U : Set X)
        (_ : @IsOpen X (semimetricTopology c) U ∧ semimetricDiam c U ≤ δ) ↦
      ⨆ _ : U.Nonempty, semimetricDiam c U ^ α

/-- $\alpha$-dimensional open-cover Hausdorff outer measure $\mathcal{H}^\alpha_o$ on $(X, c)$. -/
noncomputable def semimetricOpenHausdorffMeasure (c : X → X → ℝ) (α : ℝ) : OuterMeasure X :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), semimetricOpenHausdorffPremeasure c α δ

private lemma boundedBy_extend_apply (P : Set X → Prop) (hP_empty : P ∅)
    (f : Set X → ℝ≥0∞) (s : Set X) :
    OuterMeasure.boundedBy (extend fun (B : Set X) (_ : P B) ↦ ⨆ _ : B.Nonempty, f B) s =
      ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, P (t n)),
        ∑' n, ⨆ _ : (t n).Nonempty, f (t n) := by
  rw [OuterMeasure.boundedBy_apply]
  simp only [extend]
  refine iInf_congr fun (t : ℕ → Set X) ↦ iInf_congr fun (_ : s ⊆ ⋃ n, t n) ↦
    le_antisymm (α := ℝ≥0∞) ?_ ?_
  · refine le_iInf fun hP ↦ tsum_le_tsum fun n ↦ ?_
    by_cases hne : (t n).Nonempty <;> simp [hne, hP n]
  · by_cases hP : ∀ n, P (t n)
    · refine le_trans (iInf_le (fun _ : ∀ n, P (t n) ↦
        ∑' n, ⨆ _ : (t n).Nonempty, f (t n)) hP) (tsum_le_tsum fun n ↦ ?_)
      by_cases hne : (t n).Nonempty <;> simp [hne, hP n]
    · push Not at hP
      obtain ⟨n₀, hn₀⟩ := hP
      have hne₀ : (t n₀).Nonempty := by
        rw [← ne_empty_iff_nonempty]
        intro h_empty
        rw [h_empty] at hn₀
        exact hn₀ hP_empty
      have hterm : (⨆ _ : (t n₀).Nonempty, ⨅ _ : P (t n₀),
          ⨆ _ : (t n₀).Nonempty, f (t n₀)) = ⊤ := by
        simp [hne₀, hn₀]
      have htop : (∑' n, ⨆ _ : (t n).Nonempty, ⨅ _ : P (t n),
          ⨆ _ : (t n).Nonempty, f (t n)) = ⊤ :=
        top_unique (hterm ▸ le_tsum (fun n ↦
          ⨆ _ : (t n).Nonempty, ⨅ _ : P (t n), ⨆ _ : (t n).Nonempty, f (t n)) n₀)
      rw [htop]
      exact le_top

/-- Explicit covering-infimum formula for `Metric.semimetricHausdorffPremeasure`. -/
theorem semimetricHausdorffPremeasure_apply (c : X → X → ℝ) (α : ℝ) (δ : ℝ≥0∞) (s : Set X) :
    semimetricHausdorffPremeasure c α δ s =
      ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, semimetricDiam c (t n) ≤ δ),
        ∑' n, ⨆ _ : (t n).Nonempty, semimetricDiam c (t n) ^ α :=
  boundedBy_extend_apply (fun B ↦ semimetricDiam c B ≤ δ) (by simp)
    (fun B ↦ semimetricDiam c B ^ α) s

/-- Explicit open-covering infimum formula for `Metric.semimetricOpenHausdorffPremeasure`. -/
theorem semimetricOpenHausdorffPremeasure_apply (c : X → X → ℝ) (α : ℝ) (δ : ℝ≥0∞) (s : Set X) :
    semimetricOpenHausdorffPremeasure c α δ s =
      ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n)
        (_ : ∀ n, @IsOpen X (semimetricTopology c) (t n) ∧ semimetricDiam c (t n) ≤ δ),
        ∑' n, ⨆ _ : (t n).Nonempty, semimetricDiam c (t n) ^ α :=
  boundedBy_extend_apply
    (fun B ↦ @IsOpen X (semimetricTopology c) B ∧ semimetricDiam c B ≤ δ)
    ⟨@isOpen_empty X (semimetricTopology c), by simp⟩
    (fun B ↦ semimetricDiam c B ^ α) s

/-- Scale antitonicity of `Metric.semimetricHausdorffPremeasure`. -/
theorem semimetricHausdorffPremeasure_mono_scale (c : X → X → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (h : δ₁ ≤ δ₂) :
    semimetricHausdorffPremeasure c α δ₂ ≤ semimetricHausdorffPremeasure c α δ₁ := by
  intro s
  rw [semimetricHausdorffPremeasure_apply, semimetricHausdorffPremeasure_apply]
  exact iInf_mono fun t ↦ iInf_mono fun _ ↦ iInf_mono' fun ht ↦ ⟨fun n ↦ (ht n).trans h, le_rfl⟩

/-- Scale antitonicity of `Metric.semimetricOpenHausdorffPremeasure`. -/
theorem semimetricOpenHausdorffPremeasure_mono_scale (c : X → X → ℝ) (α : ℝ) {δ₁ δ₂ : ℝ≥0∞}
    (h : δ₁ ≤ δ₂) :
    semimetricOpenHausdorffPremeasure c α δ₂ ≤ semimetricOpenHausdorffPremeasure c α δ₁ := by
  intro s
  rw [semimetricOpenHausdorffPremeasure_apply, semimetricOpenHausdorffPremeasure_apply]
  exact iInf_mono fun t ↦ iInf_mono fun _ ↦ iInf_mono' fun ht ↦
    ⟨fun n ↦ ⟨(ht n).1, (ht n).2.trans h⟩, le_rfl⟩

/-- `Metric.semimetricHausdorffPremeasure` is bounded above by
`Metric.semimetricOpenHausdorffPremeasure` at every scale. -/
theorem semimetricHausdorffPremeasure_le_semimetricOpenHausdorffPremeasure
    (c : X → X → ℝ) (α : ℝ) (δ : ℝ≥0∞) :
    semimetricHausdorffPremeasure c α δ ≤ semimetricOpenHausdorffPremeasure c α δ := by
  intro s
  rw [semimetricHausdorffPremeasure_apply, semimetricOpenHausdorffPremeasure_apply]
  exact iInf_mono fun t ↦ iInf_mono fun _ ↦ iInf_mono' fun ht ↦ ⟨fun n ↦ (ht n).2, le_rfl⟩

/-- `Metric.semimetricHausdorffMeasure` is bounded above by
`Metric.semimetricOpenHausdorffMeasure`. -/
theorem semimetricHausdorffMeasure_le_semimetricOpenHausdorffMeasure
    (c : X → X → ℝ) (α : ℝ) :
    semimetricHausdorffMeasure c α ≤ semimetricOpenHausdorffMeasure c α :=
  iSup₂_le fun δ hδ ↦
    (semimetricHausdorffPremeasure_le_semimetricOpenHausdorffPremeasure c α δ).trans
      (le_iSup₂ (f := fun δ _ ↦ semimetricOpenHausdorffPremeasure c α δ) δ hδ)

/-- On a metric space, `Metric.semimetricHausdorffMeasure dist α` agrees with
`MeasureTheory.Measure.hausdorffMeasure α`. -/
theorem semimetricHausdorffMeasure_dist [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (α : ℝ) (s : Set X) :
    semimetricHausdorffMeasure (dist : X → X → ℝ) α s =
      MeasureTheory.Measure.hausdorffMeasure α s := by
  rw [Measure.hausdorffMeasure_apply, semimetricHausdorffMeasure, OuterMeasure.iSup_apply]
  simp only [OuterMeasure.iSup_apply, semimetricHausdorffPremeasure_apply, semimetricDiam_dist]

private lemma borel_le_caratheodory_of_openPred {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (α : ℝ) (P : Set X → Prop) (hP_empty : P ∅) :
    @borel X (semimetricTopology c) ≤
      ((⨆ δ : ℝ≥0∞, ⨆ _ : 0 < δ, OuterMeasure.boundedBy
        (extend fun (B : Set X) (_ : P B ∧ semimetricDiam c B ≤ δ) ↦
          ⨆ _ : B.Nonempty, semimetricDiam c B ^ α)) : OuterMeasure X).caratheodory := by
  let _ : MetricSpace X := hc.toMetricSpace
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hborel : @borel X (semimetricTopology c) = borel X := by
    rw [← hc.toTopologicalSpace_toMetricSpace]
  rw [hborel]
  let pre (r : ℝ≥0∞) : OuterMeasure X :=
    OuterMeasure.boundedBy
      (extend fun (B : Set X) (_ : P B ∧ semimetricDiam c B ≤ r) ↦
        ⨆ _ : B.Nonempty, semimetricDiam c B ^ α)
  have hpre_apply : ∀ r s, pre r s =
      ⨅ (t : ℕ → Set X) (_ : s ⊆ ⋃ n, t n) (_ : ∀ n, P (t n) ∧ semimetricDiam c (t n) ≤ r),
        ∑' n, ⨆ _ : (t n).Nonempty, semimetricDiam c (t n) ^ α :=
    fun r s ↦ boundedBy_extend_apply (fun B ↦ P B ∧ semimetricDiam c B ≤ r)
      ⟨hP_empty, by simp⟩ (fun B ↦ semimetricDiam c B ^ α) s
  have hpre_mono : ∀ {r₁ r₂ : ℝ≥0∞}, r₁ ≤ r₂ → pre r₂ ≤ pre r₁ := by
    intro r₁ r₂ h s
    rw [hpre_apply, hpre_apply]
    exact iInf_mono fun t ↦ iInf_mono fun _ ↦ iInf_mono' fun ht ↦
      ⟨fun n ↦ ⟨(ht n).1, (ht n).2.trans h⟩, le_rfl⟩
  refine OuterMeasure.IsMetric.borel_le_caratheodory fun s t hsep ↦ ?_
  refine le_antisymm (measure_union_le s t) ?_
  obtain ⟨ε, hε_ne, hsep_dist⟩ := hsep
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε_ne htop, by simp [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨h12, _⟩ := areUniformlyEquiv_iff.mp hc.areUniformlyEquiv_toMetricSpace
  obtain ⟨δ₀, hδ₀_pos, hδ₀_imp⟩ := h12 ε₀ hε₀_pos
  let δ_cut : ℝ≥0∞ := ENNReal.ofReal (δ₀ / 2)
  have hδ_cut_pos : 0 < δ_cut := ENNReal.ofReal_pos.mpr (half_pos hδ₀_pos)
  suffices hcut : ∀ r : ℝ≥0∞, 0 < r → r ≤ δ_cut → pre r s + pre r t ≤ pre r (s ∪ t) by
    have hsup_eq : ∀ A : Set X,
        (⨆ δ : ℝ≥0∞, ⨆ _ : 0 < δ, pre δ) A =
          ⨆ (r : ℝ≥0∞) (_ : 0 < r) (_ : r ≤ δ_cut), pre r A := by
      intro A
      rw [OuterMeasure.iSup_apply]
      simp only [OuterMeasure.iSup_apply]
      refine le_antisymm (α := ℝ≥0∞) (iSup₂_le fun r hr ↦ ?_)
        (iSup₂_le fun r hr ↦ iSup_le fun _ ↦ le_iSup₂ (f := fun r _ ↦ pre r A) r hr)
      have hle_sup : pre (min r δ_cut) A ≤
          ⨆ (r : ℝ≥0∞) (_ : 0 < r) (_ : r ≤ δ_cut), pre r A :=
        le_iSup₂_of_le (min r δ_cut) (lt_min hr hδ_cut_pos)
          (le_iSup_of_le (f := fun _ : min r δ_cut ≤ δ_cut ↦ pre (min r δ_cut) A)
            (min_le_right r δ_cut) le_rfl)
      exact (hpre_mono (min_le_left r δ_cut) A).trans hle_sup
    have hle_union : ∀ (r : ℝ≥0∞) (hr : 0 < r) (hr_le : r ≤ δ_cut),
        pre r (s ∪ t) ≤ ⨆ (r : ℝ≥0∞) (_ : 0 < r) (_ : r ≤ δ_cut), pre r (s ∪ t) :=
      fun r hr hr_le ↦
        le_iSup₂_of_le r hr (le_iSup_of_le (f := fun _ : r ≤ δ_cut ↦ pre r (s ∪ t)) hr_le le_rfl)
    rw [hsup_eq s, hsup_eq t, hsup_eq (s ∪ t), ENNReal.iSup_add]
    refine iSup_le fun r₁ ↦ ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun r₂ ↦ ?_
    by_cases hr₁ : 0 < r₁ <;> by_cases hr₁_le : r₁ ≤ δ_cut <;>
      by_cases hr₂ : 0 < r₂ <;> by_cases hr₂_le : r₂ ≤ δ_cut
    · simp only [hr₁, hr₁_le, hr₂, hr₂_le, iSup_pos]
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hr_le : r ≤ δ_cut := (min_le_left r₁ r₂).trans hr₁_le
      calc pre r₁ s + pre r₂ t ≤ pre r s + pre r t :=
            add_le_add (hpre_mono (min_le_left r₁ r₂) s) (hpre_mono (min_le_right r₁ r₂) t)
        _ ≤ pre r (s ∪ t) := hcut r hr hr_le
        _ ≤ ⨆ (r : ℝ≥0∞) (_ : 0 < r) (_ : r ≤ δ_cut), pre r (s ∪ t) := hle_union r hr hr_le
    all_goals
      simp only [hr₁, hr₁_le, hr₂, hr₂_le, iSup_pos, iSup_false, bot_eq_zero, zero_add, add_zero]
      first
      | exact bot_le
      | exact (measure_mono subset_union_left).trans (hle_union r₁ hr₁ hr₁_le)
      | exact (measure_mono subset_union_right).trans (hle_union r₂ hr₂ hr₂_le)
  intro r _ hr_le
  classical
  rw [hpre_apply, hpre_apply, hpre_apply]
  refine le_iInf fun u ↦ le_iInf fun hu_cov ↦ le_iInf fun hu_prop ↦ ?_
  have hdisj : ∀ n : ℕ, ¬ ((u n ∩ s).Nonempty ∧ (u n ∩ t).Nonempty) := by
    intro n ⟨⟨x, hxu, hxs⟩, ⟨y, hyu, hyt⟩⟩
    have hc_le : ENNReal.ofReal (c x y) ≤ δ_cut :=
      (ofReal_le_semimetricDiam hxu hyu).trans ((hu_prop n).2.trans hr_le)
    have hc_lt : c x y < δ₀ := by
      have hreal := (ENNReal.ofReal_le_ofReal_iff (half_pos hδ₀_pos).le).mp hc_le
      linarith
    have hd_lt : ENNReal.ofReal (dist x y) < ε :=
      ((ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr (hδ₀_imp x y hc_lt)).trans_le hε₀_le
    rw [← edist_dist] at hd_lt
    exact (hsep_dist x hxs y hyt).not_gt hd_lt
  let vs : ℕ → Set X := fun n ↦ if (u n ∩ s).Nonempty then u n else ∅
  let vt : ℕ → Set X := fun n ↦ if (u n ∩ t).Nonempty then u n else ∅
  have hs_cov : s ⊆ ⋃ n, vs n := fun x hxs ↦ by
    obtain ⟨n, hxu⟩ := mem_iUnion.mp (hu_cov (Or.inl hxs))
    have hne : (u n ∩ s).Nonempty := ⟨x, hxu, hxs⟩
    exact mem_iUnion.mpr ⟨n, by simpa [vs, hne] using hxu⟩
  have ht_cov : t ⊆ ⋃ n, vt n := fun x hxt ↦ by
    obtain ⟨n, hxu⟩ := mem_iUnion.mp (hu_cov (Or.inr hxt))
    have hne : (u n ∩ t).Nonempty := ⟨x, hxu, hxt⟩
    exact mem_iUnion.mpr ⟨n, by simpa [vt, hne] using hxu⟩
  have hvs_prop : ∀ n, P (vs n) ∧ semimetricDiam c (vs n) ≤ r := fun n ↦ by
    dsimp [vs]; split_ifs
    · exact hu_prop n
    · exact ⟨hP_empty, by simp⟩
  have hvt_prop : ∀ n, P (vt n) ∧ semimetricDiam c (vt n) ≤ r := fun n ↦ by
    dsimp [vt]; split_ifs
    · exact hu_prop n
    · exact ⟨hP_empty, by simp⟩
  calc (⨅ (v : ℕ → Set X) (_ : s ⊆ ⋃ n, v n) (_ : ∀ n, P (v n) ∧ semimetricDiam c (v n) ≤ r),
          ∑' n, ⨆ _ : (v n).Nonempty, semimetricDiam c (v n) ^ α) +
        (⨅ (v : ℕ → Set X) (_ : t ⊆ ⋃ n, v n) (_ : ∀ n, P (v n) ∧ semimetricDiam c (v n) ≤ r),
          ∑' n, ⨆ _ : (v n).Nonempty, semimetricDiam c (v n) ^ α)
      ≤ (∑' n, ⨆ _ : (vs n).Nonempty, semimetricDiam c (vs n) ^ α) +
          (∑' n, ⨆ _ : (vt n).Nonempty, semimetricDiam c (vt n) ^ α) :=
        add_le_add (iInf₂_le_of_le vs hs_cov (iInf_le_of_le hvs_prop le_rfl))
          (iInf₂_le_of_le vt ht_cov (iInf_le_of_le hvt_prop le_rfl))
    _ = ∑' n, ((⨆ _ : (vs n).Nonempty, semimetricDiam c (vs n) ^ α) +
          (⨆ _ : (vt n).Nonempty, semimetricDiam c (vt n) ^ α)) :=
        tsum_add.symm
    _ ≤ ∑' n, ⨆ _ : (u n).Nonempty, semimetricDiam c (u n) ^ α := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hns : (u n ∩ s).Nonempty
        · have hnt : ¬ (u n ∩ t).Nonempty := fun hnt ↦ hdisj n ⟨hns, hnt⟩
          simp [vs, vt, hns, hnt]
        · by_cases hnt : (u n ∩ t).Nonempty
          · simp [vs, vt, hns, hnt]
          · simp [vs, vt, hns, hnt]

/-- Every Borel set of `Metric.semimetricTopology c` is Carathéodory measurable for
`Metric.semimetricHausdorffMeasure c α` when $c$ is a regular semimetric. -/
theorem borel_le_caratheodory_semimetricHausdorff {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (α : ℝ) :
    @borel X (semimetricTopology c) ≤ (semimetricHausdorffMeasure c α).caratheodory := by
  have heq : semimetricHausdorffMeasure c α =
      ⨆ δ : ℝ≥0∞, ⨆ _ : 0 < δ, OuterMeasure.boundedBy
        (extend fun (B : Set X) (_ : True ∧ semimetricDiam c B ≤ δ) ↦
          ⨆ _ : B.Nonempty, semimetricDiam c B ^ α) := by
    ext s
    rw [semimetricHausdorffMeasure, OuterMeasure.iSup_apply, OuterMeasure.iSup_apply]
    refine iSup_congr fun δ ↦ ?_
    rw [OuterMeasure.iSup_apply, OuterMeasure.iSup_apply]
    refine iSup_congr fun _ ↦ ?_
    rw [semimetricHausdorffPremeasure_apply,
      boundedBy_extend_apply (fun B ↦ True ∧ semimetricDiam c B ≤ δ) ⟨trivial, by simp⟩]
    exact iInf_congr fun t ↦ iInf_congr fun (_ : s ⊆ ⋃ n, t n) ↦
      le_antisymm (le_iInf fun h ↦ iInf_le_of_le (fun n ↦ h n |>.2) le_rfl)
        (le_iInf fun h ↦ iInf_le_of_le (fun n ↦ ⟨trivial, h n⟩) le_rfl)
  rw [heq]
  exact borel_le_caratheodory_of_openPred hc α (fun _ ↦ True) trivial

/-- Every Borel set of `Metric.semimetricTopology c` is Carathéodory measurable for
`Metric.semimetricOpenHausdorffMeasure c α` when $c$ is a regular semimetric. -/
theorem borel_le_caratheodory_semimetricOpenHausdorff {c : X → X → ℝ}
    (hc : IsRegularSemimetric c) (α : ℝ) :
    @borel X (semimetricTopology c) ≤ (semimetricOpenHausdorffMeasure c α).caratheodory :=
  borel_le_caratheodory_of_openPred hc α (@IsOpen X (semimetricTopology c))
    (@isOpen_empty X (semimetricTopology c))

section SimilitudeScaling

variable {Y : Type*}

/-- Semimetric diameter scales linearly under any similitude $f : (X, c_X) \to (Y, c_Y)$ with
scaling factor $r > 0$. -/
theorem semimetricDiam_image_of_similitude {cX : X → X → ℝ} {cY : Y → Y → ℝ} {f : X → Y}
    {r : ℝ} (hr : 0 < r) (hf : ∀ x₁ x₂ : X, cY (f x₁) (f x₂) = r * cX x₁ x₂) (B : Set X) :
    semimetricDiam cY (f '' B) = ENNReal.ofReal r * semimetricDiam cX B := by
  refine le_antisymm ?_ ?_
  · refine semimetricDiam_le_iff.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [hf x₁ x₂, ENNReal.ofReal_mul hr.le]
    exact mul_le_mul_of_nonneg_left (ofReal_le_semimetricDiam hx₁ hx₂) zero_le
  · rw [semimetricDiam_def, ENNReal.mul_iSup]
    refine iSup_le fun x₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hx₁ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun x₂ ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hx₂ ↦ ?_
    rw [← ENNReal.ofReal_mul hr.le, ← hf x₁ x₂]
    exact ofReal_le_semimetricDiam (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂)

/-- Scaling of `Metric.semimetricHausdorffMeasure` under a surjective similitude
$f : (X, c_X) \to (Y, c_Y)$ with scaling factor $r > 0$ for any exponent $\alpha \ge 0$. -/
theorem semimetricHausdorffMeasure_image_of_similitude {cX : X → X → ℝ} {cY : Y → Y → ℝ}
    {f : X → Y} {r α : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hsurj : Function.Surjective f)
    (hf : ∀ x₁ x₂ : X, cY (f x₁) (f x₂) = r * cX x₁ x₂) (A : Set X) :
    semimetricHausdorffMeasure cY α (f '' A) =
      ENNReal.ofReal r ^ α * semimetricHausdorffMeasure cX α A := by
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrα_pos : 0 < ENNReal.ofReal r ^ α := ENNReal.rpow_pos hr_pos hr_ne_top
  have hrα_ne_top : ENNReal.ofReal r ^ α ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hα hr_ne_top).ne
  have hpre : ∀ δ : ℝ≥0∞,
      semimetricHausdorffPremeasure cY α (ENNReal.ofReal r * δ) (f '' A) =
        ENNReal.ofReal r ^ α * semimetricHausdorffPremeasure cX α δ A := by
    intro δ
    rw [semimetricHausdorffPremeasure_apply, semimetricHausdorffPremeasure_apply]
    refine le_antisymm ?_ ?_
    · rw [mul_comm (ENNReal.ofReal r ^ α),
        ← ENNReal.div_le_iff_le_mul (Or.inl hrα_pos.ne') (Or.inl hrα_ne_top)]
      refine le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun ht_diam ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hrα_pos.ne') (Or.inl hrα_ne_top),
        mul_comm _ (ENNReal.ofReal r ^ α)]
      have hcov' : f '' A ⊆ ⋃ n, f '' (t n) := by
        calc f '' A ⊆ f '' (⋃ n, t n) := image_mono ht_cov
          _ = ⋃ n, f '' (t n) := image_iUnion
      have hdiam' : ∀ n, semimetricDiam cY (f '' (t n)) ≤ ENNReal.ofReal r * δ := fun n ↦ by
        rw [semimetricDiam_image_of_similitude hr hf]
        gcongr
        exact ht_diam n
      refine (iInf₂_le_of_le (fun n ↦ f '' (t n)) hcov' (iInf_le_of_le hdiam' le_rfl)).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      by_cases hne : (t n).Nonempty
      · have hne' : (f '' t n).Nonempty := hne.image f
        simp only [hne, hne', ciSup_unique, semimetricDiam_image_of_similitude hr hf]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα]
      · have hne' : ¬ (f '' t n).Nonempty := by simpa using hne
        simp [hne, hne']
    · refine le_iInf fun u ↦ le_iInf fun hu_cov ↦ le_iInf fun hu_diam ↦ ?_
      have hcov' : A ⊆ ⋃ n, f ⁻¹' (u n) := fun x hx ↦ by
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hu_cov (mem_image_of_mem f hx))
        exact mem_iUnion.mpr ⟨n, hxn⟩
      have hdiam' : ∀ n, semimetricDiam cX (f ⁻¹' u n) ≤ δ := fun n ↦ by
        have hsub : f '' (f ⁻¹' u n) ⊆ u n := image_preimage_subset f (u n)
        have hmul : ENNReal.ofReal r * semimetricDiam cX (f ⁻¹' u n) ≤ ENNReal.ofReal r * δ := by
          rw [← semimetricDiam_image_of_similitude hr hf]
          exact (semimetricDiam_mono hsub).trans (hu_diam n)
        exact (ENNReal.mul_le_mul_iff_right hr_pos.ne' hr_ne_top).mp hmul
      calc ENNReal.ofReal r ^ α *
              ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, semimetricDiam cX (t n) ≤ δ),
                ∑' n, ⨆ _ : (t n).Nonempty, semimetricDiam cX (t n) ^ α
          ≤ ENNReal.ofReal r ^ α *
              ∑' n, ⨆ _ : (f ⁻¹' u n).Nonempty, semimetricDiam cX (f ⁻¹' u n) ^ α := by
            gcongr
            exact iInf₂_le_of_le (fun n ↦ f ⁻¹' u n) hcov' (iInf_le_of_le hdiam' le_rfl)
        _ = ∑' n, ENNReal.ofReal r ^ α *
              ⨆ _ : (f ⁻¹' u n).Nonempty, semimetricDiam cX (f ⁻¹' u n) ^ α :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' n, ⨆ _ : (u n).Nonempty, semimetricDiam cY (u n) ^ α := by
            refine tsum_le_tsum fun n ↦ ?_
            by_cases hne : (f ⁻¹' u n).Nonempty
            · have hne' : (u n).Nonempty := by
                obtain ⟨x, hx⟩ := hne
                exact ⟨f x, hx⟩
              simp only [hne, hne', ciSup_unique]
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← semimetricDiam_image_of_similitude hr hf]
              exact ENNReal.rpow_le_rpow (semimetricDiam_mono (image_preimage_subset f (u n))) hα
            · have hne' : ¬ (u n).Nonempty := fun ⟨y, hyu⟩ ↦ by
                obtain ⟨x, rfl⟩ := hsurj y
                exact hne ⟨x, hyu⟩
              simp [hne, hne']
  rw [semimetricHausdorffMeasure, semimetricHausdorffMeasure, OuterMeasure.iSup_apply,
    OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  simp only [OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ↦ ?_
    let δ' : ℝ≥0∞ := δ / ENNReal.ofReal r
    have hδ' : 0 < δ' := ENNReal.div_pos hδ.ne' hr_ne_top
    have hmul : ENNReal.ofReal r * δ' = δ := ENNReal.mul_div_cancel hr_pos.ne' hr_ne_top
    have hle := hpre δ'
    rw [hmul] at hle
    rw [hle]
    exact le_iSup₂ (f := fun d _ ↦ ENNReal.ofReal r ^ α * semimetricHausdorffPremeasure cX α d A)
      δ' hδ'
  · refine iSup₂_le fun δ hδ ↦ ?_
    rw [← hpre δ]
    exact le_iSup₂ (f := fun d _ ↦ semimetricHausdorffPremeasure cY α d (f '' A))
      (ENNReal.ofReal r * δ) (ENNReal.mul_pos hr_pos.ne' hδ.ne')

/-- Scaling of `Metric.semimetricOpenHausdorffMeasure` under a surjective open similitude
$f : (X, c_X) \to (Y, c_Y)$ with scaling factor $r > 0$ for any exponent $\alpha \ge 0$. -/
theorem semimetricOpenHausdorffMeasure_image_of_similitude {cX : X → X → ℝ} {cY : Y → Y → ℝ}
    {f : X → Y} {r α : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hsurj : Function.Surjective f)
    (hcont : @Continuous X Y (semimetricTopology cX) (semimetricTopology cY) f)
    (hopen : @IsOpenMap X Y (semimetricTopology cX) (semimetricTopology cY) f)
    (hf : ∀ x₁ x₂ : X, cY (f x₁) (f x₂) = r * cX x₁ x₂) (A : Set X) :
    semimetricOpenHausdorffMeasure cY α (f '' A) =
      ENNReal.ofReal r ^ α * semimetricOpenHausdorffMeasure cX α A := by
  have hr_pos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hr_ne_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrα_pos : 0 < ENNReal.ofReal r ^ α := ENNReal.rpow_pos hr_pos hr_ne_top
  have hrα_ne_top : ENNReal.ofReal r ^ α ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hα hr_ne_top).ne
  have hpre : ∀ δ : ℝ≥0∞,
      semimetricOpenHausdorffPremeasure cY α (ENNReal.ofReal r * δ) (f '' A) =
        ENNReal.ofReal r ^ α * semimetricOpenHausdorffPremeasure cX α δ A := by
    intro δ
    rw [semimetricOpenHausdorffPremeasure_apply, semimetricOpenHausdorffPremeasure_apply]
    refine le_antisymm ?_ ?_
    · rw [mul_comm (ENNReal.ofReal r ^ α),
        ← ENNReal.div_le_iff_le_mul (Or.inl hrα_pos.ne') (Or.inl hrα_ne_top)]
      refine le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun ht_prop ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hrα_pos.ne') (Or.inl hrα_ne_top),
        mul_comm _ (ENNReal.ofReal r ^ α)]
      have hcov' : f '' A ⊆ ⋃ n, f '' (t n) := by
        calc f '' A ⊆ f '' (⋃ n, t n) := image_mono ht_cov
          _ = ⋃ n, f '' (t n) := image_iUnion
      have hprop' : ∀ n,
          @IsOpen Y (semimetricTopology cY) (f '' (t n)) ∧
            semimetricDiam cY (f '' (t n)) ≤ ENNReal.ofReal r * δ := fun n ↦ by
        refine ⟨hopen _ (ht_prop n).1, ?_⟩
        rw [semimetricDiam_image_of_similitude hr hf]
        gcongr
        exact (ht_prop n).2
      refine (iInf₂_le_of_le (fun n ↦ f '' (t n)) hcov' (iInf_le_of_le hprop' le_rfl)).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n ↦ ?_
      by_cases hne : (t n).Nonempty
      · have hne' : (f '' t n).Nonempty := hne.image f
        simp only [hne, hne', ciSup_unique, semimetricDiam_image_of_similitude hr hf]
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα]
      · have hne' : ¬ (f '' t n).Nonempty := by simpa using hne
        simp [hne, hne']
    · refine le_iInf fun u ↦ le_iInf fun hu_cov ↦ le_iInf fun hu_prop ↦ ?_
      have hcov' : A ⊆ ⋃ n, f ⁻¹' (u n) := fun x hx ↦ by
        obtain ⟨n, hxn⟩ := mem_iUnion.mp (hu_cov (mem_image_of_mem f hx))
        exact mem_iUnion.mpr ⟨n, hxn⟩
      have hprop' : ∀ n,
          @IsOpen X (semimetricTopology cX) (f ⁻¹' u n) ∧
            semimetricDiam cX (f ⁻¹' u n) ≤ δ := fun n ↦ by
        refine ⟨@Continuous.isOpen_preimage X Y (semimetricTopology cX) (semimetricTopology cY)
          f hcont _ (hu_prop n).1, ?_⟩
        have hsub : f '' (f ⁻¹' u n) ⊆ u n := image_preimage_subset f (u n)
        have hmul : ENNReal.ofReal r * semimetricDiam cX (f ⁻¹' u n) ≤ ENNReal.ofReal r * δ := by
          rw [← semimetricDiam_image_of_similitude hr hf]
          exact (semimetricDiam_mono hsub).trans (hu_prop n).2
        exact (ENNReal.mul_le_mul_iff_right hr_pos.ne' hr_ne_top).mp hmul
      calc ENNReal.ofReal r ^ α *
              ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
                (_ : ∀ n, @IsOpen X (semimetricTopology cX) (t n) ∧ semimetricDiam cX (t n) ≤ δ),
                ∑' n, ⨆ _ : (t n).Nonempty, semimetricDiam cX (t n) ^ α
          ≤ ENNReal.ofReal r ^ α *
              ∑' n, ⨆ _ : (f ⁻¹' u n).Nonempty, semimetricDiam cX (f ⁻¹' u n) ^ α := by
            gcongr
            exact iInf₂_le_of_le (fun n ↦ f ⁻¹' u n) hcov' (iInf_le_of_le hprop' le_rfl)
        _ = ∑' n, ENNReal.ofReal r ^ α *
              ⨆ _ : (f ⁻¹' u n).Nonempty, semimetricDiam cX (f ⁻¹' u n) ^ α :=
            ENNReal.tsum_mul_left.symm
        _ ≤ ∑' n, ⨆ _ : (u n).Nonempty, semimetricDiam cY (u n) ^ α := by
            refine tsum_le_tsum fun n ↦ ?_
            by_cases hne : (f ⁻¹' u n).Nonempty
            · have hne' : (u n).Nonempty := by
                obtain ⟨x, hx⟩ := hne
                exact ⟨f x, hx⟩
              simp only [hne, hne', ciSup_unique]
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← semimetricDiam_image_of_similitude hr hf]
              exact ENNReal.rpow_le_rpow (semimetricDiam_mono (image_preimage_subset f (u n))) hα
            · have hne' : ¬ (u n).Nonempty := fun ⟨y, hyu⟩ ↦ by
                obtain ⟨x, rfl⟩ := hsurj y
                exact hne ⟨x, hyu⟩
              simp [hne, hne']
  rw [semimetricOpenHausdorffMeasure, semimetricOpenHausdorffMeasure, OuterMeasure.iSup_apply,
    OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  simp only [OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ↦ ?_
    let δ' : ℝ≥0∞ := δ / ENNReal.ofReal r
    have hδ' : 0 < δ' := ENNReal.div_pos hδ.ne' hr_ne_top
    have hmul : ENNReal.ofReal r * δ' = δ := ENNReal.mul_div_cancel hr_pos.ne' hr_ne_top
    have hle := hpre δ'
    rw [hmul] at hle
    rw [hle]
    exact le_iSup₂
      (f := fun d _ ↦ ENNReal.ofReal r ^ α * semimetricOpenHausdorffPremeasure cX α d A) δ' hδ'
  · refine iSup₂_le fun δ hδ ↦ ?_
    rw [← hpre δ]
    exact le_iSup₂ (f := fun d _ ↦ semimetricOpenHausdorffPremeasure cY α d (f '' A))
      (ENNReal.ofReal r * δ) (ENNReal.mul_pos hr_pos.ne' hδ.ne')

end SimilitudeScaling

/-- If $\mathcal{H}^r_c(A) < \infty$ for some $r \ge 0$, then $\mathcal{H}^t_c(A) = 0$ for every
$t > r$. -/
theorem semimetricHausdorffMeasure_eq_zero_of_lt {c : X → X → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hrt : r < t) {A : Set X} (hfin : semimetricHausdorffMeasure c r A < ⊤) :
    semimetricHausdorffMeasure c t A = 0 := by
  have htr_pos : 0 < t - r := sub_pos.mpr hrt
  let M : ℝ≥0∞ :=
    ENNReal.ofReal ((semimetricHausdorffMeasure c r A).toReal + 1)
  have hlt_M : semimetricHausdorffMeasure c r A < M := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  rw [semimetricHausdorffMeasure, OuterMeasure.iSup_apply]
  simp only [OuterMeasure.iSup_apply]
  refine nonpos_iff_eq_zero.mp (iSup₂_le fun δ hδ ↦ ?_)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε_pos : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ^ (t - r)) * M ≤ ε := by
    have htend_base : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞))) atTop (𝓝 0) := by
      have : (fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞))) =
          fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        ext k; simp
      rw [this]
      exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hcont0 : ContinuousAt (fun x : ℝ≥0∞ ↦ x ^ (t - r)) 0 :=
      (ENNReal.continuous_rpow_const (y := t - r)).continuousAt
    have htend0 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ^ (t - r))) atTop (𝓝 0) := by
      have hcomp : Tendsto ((fun x : ℝ≥0∞ ↦ x ^ (t - r)) ∘
          fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞))) atTop (𝓝 ((0 : ℝ≥0∞) ^ (t - r))) :=
        hcont0.tendsto.comp htend_base
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos htr_pos] using hcomp
    have htend : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ^ (t - r)) * M) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const htend0 (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds hε_pos)).exists
    exact ⟨k, hk.le⟩
  let δ' : ℝ≥0∞ := min δ ((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞)
  have hδ'_pos : 0 < δ' := lt_min hδ (ENNReal.inv_pos.mpr ENNReal.coe_ne_top)
  have hpre_lt : semimetricHausdorffPremeasure c r δ' A < M := by
    have hle : semimetricHausdorffPremeasure c r δ' A ≤ semimetricHausdorffMeasure c r A := by
      rw [semimetricHausdorffMeasure, OuterMeasure.iSup_apply]
      simp only [OuterMeasure.iSup_apply]
      exact le_iSup₂ (f := fun d _ ↦ semimetricHausdorffPremeasure c r d A) δ' hδ'_pos
    exact hle.trans_lt hlt_M
  rw [semimetricHausdorffPremeasure_apply] at hpre_lt
  obtain ⟨u, hu_diam, hu_cov, hu_sum⟩ := by simpa [iInf_lt_iff] using hpre_lt
  calc semimetricHausdorffPremeasure c t δ A
      ≤ semimetricHausdorffPremeasure c t δ' A :=
        semimetricHausdorffPremeasure_mono_scale c t (min_le_left _ _) A
    _ ≤ ∑' n, ⨆ _ : (u n).Nonempty, semimetricDiam c (u n) ^ t := by
        rw [semimetricHausdorffPremeasure_apply]
        exact iInf₂_le_of_le u hu_cov (iInf_le_of_le hu_diam le_rfl)
    _ ≤ ∑' n, (δ' ^ (t - r) * ⨆ _ : (u n).Nonempty, semimetricDiam c (u n) ^ r) := by
        refine tsum_le_tsum fun n ↦ ?_
        by_cases hne : (u n).Nonempty
        · simp only [hne, ciSup_unique]
          have hsplit : (t - r) + r = t := sub_add_cancel t r
          calc semimetricDiam c (u n) ^ t
              = semimetricDiam c (u n) ^ ((t - r) + r) := by rw [hsplit]
            _ = semimetricDiam c (u n) ^ (t - r) * semimetricDiam c (u n) ^ r :=
                ENNReal.rpow_add_of_nonneg (y := t - r) (z := r) htr_pos.le hr
            _ ≤ δ' ^ (t - r) * semimetricDiam c (u n) ^ r := by
                gcongr
                exact hu_diam n
        · simp [hne]
    _ = δ' ^ (t - r) * ∑' n, ⨆ _ : (u n).Nonempty, semimetricDiam c (u n) ^ r :=
        ENNReal.tsum_mul_left
    _ ≤ (((k + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ^ (t - r)) * M := by
        gcongr
        exact min_le_right _ _
    _ ≤ 0 + (ε : ℝ≥0∞) := by
        rw [zero_add]
        exact hk

end SemimetricHausdorff

/-! ### Hausdorff dimension and Minkowski (box-counting) dimensions -/

section Dimension

variable {X : Type*}

/-- The Hausdorff dimension $\dim_{\mathrm{H}}(A) \in [0, \infty]$ of a subset $A \subseteq X$
with respect to a semimetric $c$, defined as $\sup\{r \ge 0 \mid \mathcal{H}^r_c(A) = \infty\}$. -/
noncomputable def semimetricHausdorffDim (c : X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (r : ℝ≥0) (_ : semimetricHausdorffMeasure c r A = ⊤), (r : ℝ≥0∞)

/-- Equational unfolding of `Metric.semimetricHausdorffDim`. -/
theorem semimetricHausdorffDim_def (c : X → X → ℝ) (A : Set X) :
    semimetricHausdorffDim c A =
      ⨆ (r : ℝ≥0) (_ : semimetricHausdorffMeasure c r A = ⊤), (r : ℝ≥0∞) := rfl

/-- If $0 < \mathcal{H}^\alpha_c(A) < \infty$ for some $\alpha \ge 0$, then
$\dim_{\mathrm{H}}(A) = \alpha$. -/
theorem semimetricHausdorffDim_eq_of_pos_of_lt_top {c : X → X → ℝ} {α : ℝ≥0} {A : Set X}
    (hpos : 0 < semimetricHausdorffMeasure c α A)
    (hlt : semimetricHausdorffMeasure c α A < ⊤) :
    semimetricHausdorffDim c A = α := by
  rw [semimetricHausdorffDim_def]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · by_contra hgt
    push Not at hgt
    have hr_gt : (α : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hgt)
    have hzero := semimetricHausdorffMeasure_eq_zero_of_lt α.coe_nonneg hr_gt hlt
    rw [hr] at hzero
    exact ENNReal.top_ne_zero hzero
  · refine le_of_forall_lt fun t ht ↦ ?_
    obtain ⟨t', ht_lt_t', ht'_lt_α⟩ := exists_between ht
    lift t' to ℝ≥0 using ne_top_of_lt ht'_lt_α
    have ht'_lt : (t' : ℝ) < (α : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp ht'_lt_α)
    have htop : semimetricHausdorffMeasure c t' A = ⊤ := by
      by_contra hne_top
      have hzero := semimetricHausdorffMeasure_eq_zero_of_lt
        t'.coe_nonneg ht'_lt (lt_top_iff_ne_top.mpr hne_top)
      exact hpos.ne' hzero
    have hle : (t' : ℝ≥0∞) ≤
        ⨆ (r : ℝ≥0) (_ : semimetricHausdorffMeasure c r A = ⊤), (r : ℝ≥0∞) :=
      le_iSup_of_le t' (le_iSup (f := fun _ : semimetricHausdorffMeasure c t' A = ⊤ ↦ (t' : ℝ≥0∞))
        htop)
    exact lt_of_lt_of_le ht_lt_t' hle

/-- The $\varepsilon$-covering number $N_c(A, \varepsilon) \in \mathbb{N} \cup \{\infty\}$ of a
subset $A \subseteq X$: the infimum of $n \in \mathbb{N}$ such that $A$ can be covered by $n$ sets
of $c$-diameter strictly less than $\mathrm{ofReal}(\varepsilon)$. -/
noncomputable def semimetricCoveringNumber (c : X → X → ℝ) (A : Set X) (ε : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ U : Fin n → Set X,
    A ⊆ ⋃ i, U i ∧ ∀ i, semimetricDiam c (U i) < ENNReal.ofReal ε), (n : ℕ∞)

/-- The lower Minkowski (box-counting) dimension $\underline{\dim}_{\mathrm{M}}(A)$ of
$A \subseteq X$ with respect to $c$ (returning $\top$ at scales where no finite cover exists). -/
noncomputable def semimetricLowerMinkowskiDim (c : X → X → ℝ) (A : Set X) : EReal :=
  Filter.liminf (fun ε : ℝ ↦
    if semimetricCoveringNumber c A ε = ⊤ then (⊤ : EReal)
    else ((Real.log (semimetricCoveringNumber c A ε).toNat / Real.log (1 / ε) : ℝ) : EReal))
    (𝓝[>] 0)

/-- The upper Minkowski (box-counting) dimension $\overline{\dim}_{\mathrm{M}}(A)$ of
$A \subseteq X$ with respect to $c$ (returning $\top$ at scales where no finite cover exists). -/
noncomputable def semimetricUpperMinkowskiDim (c : X → X → ℝ) (A : Set X) : EReal :=
  Filter.limsup (fun ε : ℝ ↦
    if semimetricCoveringNumber c A ε = ⊤ then (⊤ : EReal)
    else ((Real.log (semimetricCoveringNumber c A ε).toNat / Real.log (1 / ε) : ℝ) : EReal))
    (𝓝[>] 0)

/-- Lower Minkowski dimension is always at most upper Minkowski dimension:
$\underline{\dim}_{\mathrm{M}}(A) \le \overline{\dim}_{\mathrm{M}}(A)$. -/
theorem semimetricLowerMinkowskiDim_le_semimetricUpperMinkowskiDim
    (c : X → X → ℝ) (A : Set X) :
    semimetricLowerMinkowskiDim c A ≤ semimetricUpperMinkowskiDim c A :=
  Filter.liminf_le_limsup

/-- Fundamental dimension inequality: for every subset $A \subseteq X$ of a semimetric space,
$\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{M}}(A)$. -/
theorem semimetricHausdorffDim_le_semimetricLowerMinkowskiDim (c : X → X → ℝ) (A : Set X) :
    (semimetricHausdorffDim c A : EReal) ≤ semimetricLowerMinkowskiDim c A := by
  by_cases hA_empty : A = ∅
  · subst hA_empty
    have hH0 : semimetricHausdorffDim c ∅ = 0 := by
      rw [semimetricHausdorffDim_def]
      refine nonpos_iff_eq_zero.mp (iSup₂_le fun r hr ↦ ?_)
      simp [semimetricHausdorffMeasure] at hr
    have hM0 : semimetricLowerMinkowskiDim c ∅ = 0 := by
      have hcov0 : ∀ ε : ℝ, semimetricCoveringNumber c ∅ ε = 0 := fun ε ↦ by
        refine nonpos_iff_eq_zero.mp (iInf₂_le 0 ⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩)
      simp [semimetricLowerMinkowskiDim, hcov0]
    rw [hH0, hM0]
    rfl
  obtain ⟨x₀, hx₀A⟩ := ne_empty_iff_nonempty.mp hA_empty
  have hcov_pos : ∀ ε : ℝ,
      1 ≤ (semimetricCoveringNumber c A ε).toNat ∨ semimetricCoveringNumber c A ε = ⊤ := by
    intro ε
    cases h : semimetricCoveringNumber c A ε with
    | top => exact Or.inr rfl
    | coe n =>
      left
      simp only [ENat.toNat_natCast]
      refine Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ ?_
      subst hn0
      have hlt1 : semimetricCoveringNumber c A ε < (1 : ℕ∞) := by simp [h]
      rw [semimetricCoveringNumber, iInf_lt_iff] at hlt1
      obtain ⟨m, hm_lt⟩ := hlt1
      rw [iInf_lt_iff] at hm_lt
      obtain ⟨⟨U, hcov, _⟩, hm1⟩ := hm_lt
      have hm0 : m = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hm1)
      subst hm0
      obtain ⟨i, _⟩ := mem_iUnion.mp (hcov hx₀A)
      exact Fin.elim0 i
  have hzero_le : (0 : EReal) ≤ semimetricLowerMinkowskiDim c A := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
    have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
    by_cases htop : semimetricCoveringNumber c A ε = ⊤
    · simp [htop]
    · have hge1 : 1 ≤ (semimetricCoveringNumber c A ε).toNat :=
        (hcov_pos ε).resolve_right htop
      have hlogN : 0 ≤ Real.log (semimetricCoveringNumber c A ε).toNat :=
        Real.log_nonneg (by exact_mod_cast hge1)
      simp only [htop, ↓reduceIte]
      exact EReal.coe_nonneg.mpr (div_nonneg hlogN hlog1.le)
  have hbound_r : ∀ r : ℝ≥0, semimetricHausdorffMeasure c r A = ⊤ →
      ((r : ℝ≥0∞) : EReal) ≤ semimetricLowerMinkowskiDim c A := by
    intro r hr_top
    by_cases hr0 : r = 0
    · subst hr0
      simpa using hzero_le
    · have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
      by_contra hlt
      push Not at hlt
      have hev : ∃ᶠ ε : ℝ in 𝓝[>] 0,
          (if semimetricCoveringNumber c A ε = ⊤ then (⊤ : EReal)
            else ((Real.log (semimetricCoveringNumber c A ε).toNat / Real.log (1 / ε) : ℝ) :
              EReal)) < ((r : ℝ≥0∞) : EReal) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
      have hbound_scale : ∀ δ : ℝ≥0∞, 0 < δ → semimetricHausdorffPremeasure c r δ A ≤ 1 := by
        intro δ hδ
        obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ENNReal.ofReal δ₀ ≤ δ := by
          by_cases htop : δ = ⊤
          · exact ⟨1, zero_lt_one, by simp [htop]⟩
          · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, by simp [ENNReal.ofReal_toReal htop]⟩
        have hnhds : Ioo (0 : ℝ) (min 1 δ₀) ∈ 𝓝[>] 0 :=
          Ioo_mem_nhdsGT (lt_min zero_lt_one hδ₀_pos)
        obtain ⟨ε, hε_ratio, ⟨hε0, hε_lt_min⟩⟩ := (hev.and_eventually hnhds).exists
        have hε1 : ε < 1 := hε_lt_min.trans_le (min_le_left _ _)
        have hε_δ₀ : ε < δ₀ := hε_lt_min.trans_le (min_le_right _ _)
        have hlog1 : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
        have hcov_ne_top : semimetricCoveringNumber c A ε ≠ ⊤ := by
          intro htop
          simp only [htop, ↓reduceIte] at hε_ratio
          exact not_top_lt hε_ratio
        simp only [hcov_ne_top, ↓reduceIte] at hε_ratio
        have hratio_real :
            Real.log (semimetricCoveringNumber c A ε).toNat / Real.log (1 / ε) < (r : ℝ) :=
          EReal.coe_lt_coe_iff.mp hε_ratio
        have hcov_lt : semimetricCoveringNumber c A ε <
            ((semimetricCoveringNumber c A ε).toNat + 1 : ℕ∞) := by
          rw [← ENat.natCast_toNat hcov_ne_top]
          exact_mod_cast lt_add_one _
        rw [semimetricCoveringNumber, iInf_lt_iff] at hcov_lt
        obtain ⟨n, hn_lt⟩ := hcov_lt
        rw [iInf_lt_iff] at hn_lt
        obtain ⟨⟨U, hU_cov, hU_diam⟩, hn_le⟩ := hn_lt
        have hn_le_nat : n ≤ (semimetricCoveringNumber c A ε).toNat :=
          Nat.lt_succ_iff.mp (by exact_mod_cast hn_le)
        let t : ℕ → Set X := fun k ↦ if hk : k < n then U ⟨k, hk⟩ else ∅
        have ht_cov : A ⊆ ⋃ k, t k := fun x hx ↦ by
          obtain ⟨i, hxi⟩ := mem_iUnion.mp (hU_cov hx)
          exact mem_iUnion.mpr ⟨i.val, by simp [t, i.isLt, hxi]⟩
        have ht_diam : ∀ k, semimetricDiam c (t k) ≤ δ := fun k ↦ by
          dsimp [t]; split_ifs with hk
          · exact (hU_diam ⟨k, hk⟩).le.trans
              ((ENNReal.ofReal_le_ofReal hε_δ₀.le).trans hδ₀_le)
          · simp
        have hsum_le : (∑' k, ⨆ _ : (t k).Nonempty, semimetricDiam c (t k) ^ (r : ℝ)) ≤
            (n : ℝ≥0∞) * ENNReal.ofReal ε ^ (r : ℝ) := by
          have hfin_sum : (∑' k, ⨆ _ : (t k).Nonempty, semimetricDiam c (t k) ^ (r : ℝ)) =
              ∑ k ∈ Finset.range n,
                ⨆ _ : (t k).Nonempty, semimetricDiam c (t k) ^ (r : ℝ) := by
            refine tsum_eq_sum fun k hk ↦ ?_
            rw [Finset.mem_range, not_lt] at hk
            have hlt_n : ¬ k < n := not_lt.mpr hk
            simp [t, hlt_n]
          rw [hfin_sum]
          calc ∑ k ∈ Finset.range n, ⨆ _ : (t k).Nonempty, semimetricDiam c (t k) ^ (r : ℝ)
              ≤ ∑ _ ∈ Finset.range n, ENNReal.ofReal ε ^ (r : ℝ) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [Finset.mem_range] at hk
                simp only [t, hk, ↓reduceDIte]
                by_cases hne : (U ⟨k, hk⟩).Nonempty
                · simp only [hne, ciSup_unique]
                  exact ENNReal.rpow_le_rpow (hU_diam ⟨k, hk⟩).le r.coe_nonneg
                · simp [hne]
            _ = (n : ℝ≥0∞) * ENNReal.ofReal ε ^ (r : ℝ) := by simp
        have hN_pow : ((semimetricCoveringNumber c A ε).toNat : ℝ) ≤ (1 / ε) ^ (r : ℝ) := by
          have hlog_le :
              Real.log (semimetricCoveringNumber c A ε).toNat ≤ (r : ℝ) * Real.log (1 / ε) :=
            ((div_lt_iff₀ hlog1).mp hratio_real).le
          have hposN : 0 < ((semimetricCoveringNumber c A ε).toNat : ℝ) := by
            have h1 := (hcov_pos ε).resolve_right hcov_ne_top
            exact_mod_cast h1
          rw [← Real.exp_log hposN, Real.rpow_def_of_pos (one_div_pos.mpr hε0)]
          exact Real.exp_le_exp.mpr (by linarith)
        have hprod_le_one : (n : ℝ≥0∞) * ENNReal.ofReal ε ^ (r : ℝ) ≤ 1 := by
          have hn_real : (n : ℝ) ≤ (1 / ε) ^ (r : ℝ) :=
            (Nat.cast_le.mpr hn_le_nat).trans hN_pow
          have h1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal ((1 / ε) ^ (r : ℝ)) := by
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hn_real
          have h2 : ENNReal.ofReal ((1 / ε) ^ (r : ℝ)) * ENNReal.ofReal (ε ^ (r : ℝ)) ≤ 1 := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (one_div_nonneg.mpr hε0.le) _),
              ← Real.mul_rpow (one_div_nonneg.mpr hε0.le) hε0.le, one_div_mul_cancel hε0.ne',
              Real.one_rpow, ENNReal.ofReal_one]
          calc (n : ℝ≥0∞) * ENNReal.ofReal ε ^ (r : ℝ)
              ≤ ENNReal.ofReal ((1 / ε) ^ (r : ℝ)) * ENNReal.ofReal ε ^ (r : ℝ) := by
                gcongr
            _ = ENNReal.ofReal ((1 / ε) ^ (r : ℝ)) * ENNReal.ofReal (ε ^ (r : ℝ)) := by
                rw [ENNReal.ofReal_rpow_of_pos hε0]
            _ ≤ 1 := h2
        calc semimetricHausdorffPremeasure c r δ A
            ≤ ∑' k, ⨆ _ : (t k).Nonempty, semimetricDiam c (t k) ^ (r : ℝ) := by
              rw [semimetricHausdorffPremeasure_apply]
              exact iInf₂_le_of_le t ht_cov (iInf_le_of_le ht_diam le_rfl)
          _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal ε ^ (r : ℝ) := hsum_le
          _ ≤ 1 := hprod_le_one
      have hle1 : semimetricHausdorffMeasure c r A ≤ 1 := by
        rw [semimetricHausdorffMeasure, OuterMeasure.iSup_apply]
        simp only [OuterMeasure.iSup_apply]
        exact iSup₂_le fun δ hδ ↦ hbound_scale δ hδ
      rw [hr_top] at hle1
      exact not_lt_of_ge hle1 ENNReal.one_lt_top
  cases hM : semimetricLowerMinkowskiDim c A with
  | top => exact le_top
  | bot =>
    rw [hM] at hzero_le
    exact False.elim (not_lt_of_ge hzero_le (EReal.bot_lt_coe 0))
  | coe b =>
    rw [hM] at hzero_le
    have hb0 : 0 ≤ b := EReal.coe_nonneg.mp hzero_le
    let b₀ : ℝ≥0 := ⟨b, hb0⟩
    have hdim_le : semimetricHausdorffDim c A ≤ (b₀ : ℝ≥0∞) := by
      rw [semimetricHausdorffDim_def]
      refine iSup₂_le fun r hr ↦ ?_
      have hr_le := hbound_r r hr
      rw [hM] at hr_le
      have hr_le_real : (r : ℝ) ≤ b := EReal.coe_le_coe_iff.mp hr_le
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hr_le_real)
    have hdim_le_real : (semimetricHausdorffDim c A).toReal ≤ b := by
      have h1 := ENNReal.toReal_mono ENNReal.coe_ne_top hdim_le
      simp only [b₀] at h1
      exact h1
    have hdim_ne_top : semimetricHausdorffDim c A ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top hdim_le
    rw [← ENNReal.ofReal_toReal hdim_ne_top]
    have hofReal_le : ENNReal.ofReal (semimetricHausdorffDim c A).toReal ≤ ENNReal.ofReal b :=
      ENNReal.ofReal_le_ofReal hdim_le_real
    have h_coe : ((ENNReal.ofReal b : ℝ≥0∞) : EReal) = (b : EReal) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hb0]
      rfl
    rw [← h_coe]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hofReal_le

end Dimension

end Metric
