module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.CoveringNumbers


/-!
# Finite Diameter Coverings and Upper Box-Counting Dimension

Finite bounded-diameter coverings (`Metric.HasDiamCover`), natural-valued diameter-covering
numbers (`Metric.diamCoveringNumber`), bridges to Mathlib's covering and packing numbers
(`Metric.coveringNumber`, `Metric.externalCoveringNumber`, `Metric.packingNumber`), and extended
and real upper box-counting (Minkowski) dimensions (`Metric.eUpperBoxDim`,
`Metric.HasFiniteUpperBoxDim`, `Metric.realUpperBoxDim`) in pseudometric spaces.

## Main declarations

* `Metric.HasDiamCover`, `Metric.diamCoveringNumber`, `Metric.diamCoveringNumber_mono`,
  `Metric.exists_finset_isSeparated_card_eq_packingNumber`,
  `Metric.diamCoveringNumber_two_mul_le_packingNumber`: finite diameter coverings and bridges to
  `Metric.coveringNumber`, `Metric.externalCoveringNumber`, and `Metric.packingNumber`.
* `Metric.boxDimScaleRatio`, `Metric.eUpperBoxDim`, `Metric.HasFiniteUpperBoxDim`,
  `Metric.realUpperBoxDim`, `Metric.coe_realUpperBoxDim_of_lt_top`,
  `Metric.hasFiniteUpperBoxDim_closure_iff`: logarithmic scale ratios, upper box-counting
  dimensions, ball/packing equivalences, closure invariance, and power-law criteria
  (`Metric.hasFiniteUpperBoxDim_of_hasDiamCover_rpow`,
  `Metric.realUpperBoxDim_le_of_hasDiamCover_rpow`).
* `Metric.HasFiniteUpperBoxDim.image_of_dist_le_mul_rpow`,
  `Metric.realUpperBoxDim_image_le_of_dist_le_mul_rpow`, `Metric.HasFiniteUpperBoxDim.prod`,
  `Metric.realUpperBoxDim_prod_le`, `Metric.realUpperBoxDim_Icc_le_one`,
  `Metric.realUpperBoxDim_Icc`,
  `Metric.not_hasFiniteUpperBoxDim_closedBall_lp_top`: Hölder image scaling, product subadditivity,
  closed-interval bounds and evaluation on `[a, b] ⊆ ℝ`, and non-tautology witness on
  `ℓ^∞(ℕ, ℝ)`.

## References

* Enhui Shi, Hui Xu, *A dynamical argument for a Ramsey property*, arXiv:2104.02358 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

open Set Filter Topology Bornology
open scoped NNReal ENNReal

section DiamCover

variable {E : Type*} [PseudoMetricSpace E]

/-- A subset `K ⊆ E` admits a diameter-`r` covering of cardinality `n` if `K` is covered by `n`
bounded subsets of `E` each of metric diameter at most `r`. -/
def HasDiamCover (r : ℝ) (K : Set E) (n : ℕ) : Prop :=
  ∃ U : Fin n → Set E, K ⊆ ⋃ i, U i ∧ ∀ i, IsBounded (U i) ∧ Metric.diam (U i) ≤ r

/-- Definitional unfolding of `Metric.HasDiamCover` into an explicit `Fin n`-indexed cover by
bounded subsets of diameter at most `r`. -/
@[simp, grind =]
lemma hasDiamCover_iff {r : ℝ} {K : Set E} {n : ℕ} :
    HasDiamCover r K n ↔
      ∃ U : Fin n → Set E, K ⊆ ⋃ i, U i ∧ ∀ i, IsBounded (U i) ∧ Metric.diam (U i) ≤ r := Iff.rfl

/-- Enlarging the diameter threshold from `r₁` to `r₂ ≥ r₁` preserves `Metric.HasDiamCover`. -/
lemma HasDiamCover.mono_scale {r₁ r₂ : ℝ} {K : Set E} {n : ℕ}
    (h : HasDiamCover r₁ K n) (hr : r₁ ≤ r₂) : HasDiamCover r₂ K n :=
  let ⟨U, hU, hd⟩ := h; ⟨U, hU, fun i ↦ ⟨(hd i).1, (hd i).2.trans hr⟩⟩

/-- Restricting to a subset `A ⊆ B` preserves `Metric.HasDiamCover` at every scale and count. -/
lemma HasDiamCover.mono_set {r : ℝ} {A B : Set E} {n : ℕ}
    (h : HasDiamCover r B n) (hAB : A ⊆ B) : HasDiamCover r A n :=
  let ⟨U, hU, hd⟩ := h; ⟨U, hAB.trans hU, hd⟩

/-- The empty set admits a finite diameter-`r` covering of size `0` at every scale `r : ℝ`. -/
@[grind .]
lemma hasDiamCover_empty (r : ℝ) : HasDiamCover r (∅ : Set E) 0 :=
  ⟨Fin.elim0, empty_subset _, fun i ↦ Fin.elim0 i⟩

private lemma hasDiamCover_singleton (x : E) {r : ℝ} (hr : 0 ≤ r) :
    HasDiamCover r ({x} : Set E) 1 :=
  ⟨fun _ ↦ {x}, fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩, fun _ ↦ ⟨isBounded_singleton, by simp [hr]⟩⟩

/-- Separation witness for `Metric.HasDiamCover`: if `K` contains two points at distance strictly
greater than `r`, then `K` cannot be covered by a single bounded subset of diameter at most `r`. -/
theorem not_hasDiamCover_one_of_lt_dist {r : ℝ} {K : Set E} {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : r < dist x y) : ¬ HasDiamCover r K 1 := by
  rintro ⟨U, hU, hd⟩
  rcases mem_iUnion.mp (hU hx) with ⟨i, hi⟩
  rcases mem_iUnion.mp (hU hy) with ⟨j, hj⟩
  have hij : j = i := Subsingleton.elim j i
  exact not_le_of_gt hxy ((dist_le_diam_of_mem (hd i).1 hi (hij ▸ hj)).trans (hd i).2)

/-- Taking the topological closure preserves `Metric.HasDiamCover` at every scale and count. -/
@[grind =]
lemma hasDiamCover_closure_iff {r : ℝ} {K : Set E} {n : ℕ} :
    HasDiamCover r (closure K) n ↔ HasDiamCover r K n :=
  ⟨fun h ↦ h.mono_set subset_closure, fun ⟨U, hU, hd⟩ ↦ ⟨fun i ↦ closure (U i),
    (closure_mono hU).trans_eq (closure_iUnion_of_finite U),
    fun i ↦ ⟨(hd i).1.closure, (diam_closure (U i)).trans_le (hd i).2⟩⟩⟩

/-- The diameter-covering number of `K ⊆ E` at scale `r ∈ ℝ` is the minimal number `n : ℕ` of
bounded sets of diameter at most `r` covering `K` (or `0` if no finite diameter-`r` cover
exists). -/
noncomputable def diamCoveringNumber (r : ℝ) (K : Set E) : ℕ := sInf {n : ℕ | HasDiamCover r K n}

/-- Explicit `sInf` formula for `Metric.diamCoveringNumber`. -/
lemma diamCoveringNumber_def (r : ℝ) (K : Set E) :
    diamCoveringNumber r K = sInf {n : ℕ | HasDiamCover r K n} := rfl

/-- Any finite diameter-`r` covering of `K` of size `n` bounds `diamCoveringNumber r K` by `n`. -/
lemma diamCoveringNumber_le_of_hasDiamCover {r : ℝ} {K : Set E} {n : ℕ}
    (h : HasDiamCover r K n) : diamCoveringNumber r K ≤ n := Nat.sInf_le h

private lemma exists_hasDiamCover_of_totallyBounded {K : Set E} (hK : TotallyBounded K)
    {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, HasDiamCover r K n := by
  rcases exists_finite_isCover_of_totallyBounded (Real.toNNReal_pos.mpr (half_pos hr)).ne' hK with
    ⟨N, _, hNf, hN_cov⟩
  let e := hNf.toFinset.equivFin
  refine ⟨hNf.toFinset.card, fun i ↦ closedBall (e.symm i).val (r / 2).toNNReal, fun x hx ↦ ?_,
    fun _ ↦ ⟨isBounded_closedBall, (diam_closedBall (NNReal.coe_nonneg _)).trans
      (by rw [Real.coe_toNNReal _ (half_pos hr).le]; linarith)⟩⟩
  rcases mem_iUnion₂.mp (hN_cov.subset_iUnion_closedBall hx) with ⟨y, hyN, hxy⟩
  exact mem_iUnion.mpr ⟨e ⟨y, hNf.mem_toFinset.mpr hyN⟩, by simpa using hxy⟩

/-- For a totally bounded set `K ⊆ E` and `r > 0`, `Metric.diamCoveringNumber r K` attains a
valid diameter-`r` covering of `K`. -/
lemma hasDiamCover_diamCoveringNumber_of_totallyBounded {K : Set E} {r : ℝ}
    (hK : TotallyBounded K) (hr : 0 < r) : HasDiamCover r K (diamCoveringNumber r K) :=
  Nat.sInf_mem (s := {n : ℕ | HasDiamCover r K n}) (exists_hasDiamCover_of_totallyBounded hK hr)

private lemma totallyBounded_of_forall_pos_exists_hasDiamCover {K : Set E} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcov : ∀ r, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m) : TotallyBounded K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact totallyBounded_empty
  · refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (r₀ / 2)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    rcases hcov δ (lt_min (half_pos hε) (half_pos hr₀))
      ((min_le_right _ _).trans_lt (half_lt_self hr₀)) with ⟨m, U, hU_cov, hU_diam⟩
    have hex_pt : ∀ i : Fin m, ∃ x : E, U i ⊆ ball x ε := fun i ↦ by
      rcases (U i).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
      · exact ⟨hK_ne.some, by simp [hemp]⟩
      · exact ⟨x, fun y hy ↦ mem_ball.mpr
          ((dist_le_diam_of_mem (hU_diam i).1 hy hx).trans_lt ((hU_diam i).2.trans_lt hδε))⟩
    choose c hc using hex_pt
    exact ⟨range c, finite_range c, hU_cov.trans (iUnion_subset fun i _ hy ↦
      mem_iUnion₂.mpr ⟨c i, mem_range_self i, hc i hy⟩)⟩

/-- At every scale `r : ℝ`, `Metric.diamCoveringNumber r ∅ = 0`. -/
@[simp, grind =]
lemma diamCoveringNumber_empty (r : ℝ) : diamCoveringNumber r (∅ : Set E) = 0 :=
  Nat.eq_zero_of_le_zero (diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_empty r))

/-- For every `x : E` and `r ≥ 0`, `Metric.diamCoveringNumber r {x} = 1`. -/
@[simp, grind =]
lemma diamCoveringNumber_singleton {r : ℝ} (x : E) (hr : 0 ≤ r) :
    diamCoveringNumber r ({x} : Set E) = 1 := by
  refine le_antisymm (diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_singleton x hr)) ?_
  have hmem := Nat.sInf_mem (s := {n : ℕ | HasDiamCover r ({x} : Set E) n})
    ⟨1, hasDiamCover_singleton x hr⟩
  by_contra! hlt
  have h0 : diamCoveringNumber r ({x} : Set E) = 0 := Nat.lt_one_iff.mp hlt
  rw [diamCoveringNumber_def] at h0; rw [h0] at hmem
  exact Fin.elim0 (mem_iUnion.mp (hmem.choose_spec.1 rfl)).choose

/-- Taking the topological closure preserves `Metric.diamCoveringNumber` at every scale. -/
@[simp, grind =]
lemma diamCoveringNumber_closure (r : ℝ) (K : Set E) :
    diamCoveringNumber r (closure K) = diamCoveringNumber r K := by
  simp only [diamCoveringNumber_def, hasDiamCover_closure_iff]

/-- Subset monotonicity of `Metric.diamCoveringNumber` at positive scales when the ambient set is
totally bounded. -/
theorem diamCoveringNumber_mono {K₁ K₂ : Set E} {r : ℝ} (h : K₁ ⊆ K₂)
    (hK₂ : TotallyBounded K₂) (hr : 0 < r) :
    diamCoveringNumber r K₁ ≤ diamCoveringNumber r K₂ :=
  diamCoveringNumber_le_of_hasDiamCover
    ((hasDiamCover_diamCoveringNumber_of_totallyBounded hK₂ hr).mono_set h)

/-- Every closed ball of radius `ε : ℝ≥0` has diameter at most `2 * ε`, so `diamCoveringNumber`
at scale `2 * ε` is at most `Metric.externalCoveringNumber ε K` in `ℕ∞`. -/
theorem natCast_diamCoveringNumber_two_mul_le_externalCoveringNumber (ε : ℝ≥0) (K : Set E) :
    (diamCoveringNumber (2 * (ε : ℝ)) K : ℕ∞) ≤ externalCoveringNumber ε K := by
  refine le_iInf₂ fun C hC_cov ↦ ?_
  rcases C.finite_or_infinite with hCf | hCi
  · rw [hCf.encard_eq_coe_toFinset_card, Nat.cast_le]
    let e := hCf.toFinset.equivFin
    refine diamCoveringNumber_le_of_hasDiamCover ⟨fun i ↦ closedBall (e.symm i).val ε,
      fun x hx ↦ ?_, fun _ ↦ ⟨isBounded_closedBall, diam_closedBall ε.coe_nonneg⟩⟩
    rcases mem_iUnion₂.mp (hC_cov.subset_iUnion_closedBall hx) with ⟨y, hyC, hxy⟩
    exact mem_iUnion.mpr ⟨e ⟨y, hCf.mem_toFinset.mpr hyC⟩, by simpa using hxy⟩
  · simp [hCi.encard_eq]

/-- Selecting a point in each nonempty intersection `U i ∩ K` of a diameter-`ε` cover produces an
internal `ε`-cover of `K`, bounding `Metric.coveringNumber ε K` by `diamCoveringNumber ε K`. -/
theorem coveringNumber_le_natCast_diamCoveringNumber {ε : ℝ≥0} {K : Set E}
    (hex : ∃ n : ℕ, HasDiamCover (ε : ℝ) K n) :
    coveringNumber ε K ≤ (diamCoveringNumber (ε : ℝ) K : ℕ∞) := by
  rcases Nat.sInf_mem (s := {n : ℕ | HasDiamCover (ε : ℝ) K n}) hex with ⟨U, hU_cov, hU_diam⟩
  classical
  let S : Finset (Fin (diamCoveringNumber (ε : ℝ) K)) :=
    Finset.univ.filter fun i ↦ (U i ∩ K).Nonempty
  have hpt : ∀ i ∈ S, (U i ∩ K).Nonempty := fun i hi ↦ (Finset.mem_filter.mp hi).2
  let f : ∀ i ∈ S, E := fun i hi ↦ (hpt i hi).some
  let C : Set E := {y | ∃ (i : _) (hi : i ∈ S), f i hi = y}
  have hC_cov : IsCover ε K C := isCover_iff_subset_iUnion_closedBall.mpr fun x hx ↦ by
    rcases mem_iUnion.mp (hU_cov hx) with ⟨i, hxi⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxi, hx⟩⟩
    exact mem_iUnion₂.mpr ⟨f i hiS, ⟨i, hiS, rfl⟩, mem_closedBall.mpr
      ((dist_le_diam_of_mem (hU_diam i).1 hxi (hpt i hiS).some_mem.1).trans (hU_diam i).2)⟩
  have hC_img : C = ↑(S.attach.image fun i ↦ f i.val i.property) := by ext y; simp [C]
  have hC_sub : C ⊆ K := fun _ ⟨i, hi, hfy⟩ ↦ hfy ▸ (hpt i hi).some_mem.2
  refine (hC_cov.coveringNumber_le_encard hC_sub).trans ?_
  rw [hC_img, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact Finset.card_image_le.trans (Finset.card_attach.trans_le
    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)))

/-- For a totally bounded set `K ⊆ E` and `0 < ε`, `Metric.coveringNumber ε K` is at most
`Metric.diamCoveringNumber ε K`. -/
theorem coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded {ε : ℝ≥0} {K : Set E}
    (hε : 0 < ε) (hK : TotallyBounded K) :
    coveringNumber ε K ≤ (diamCoveringNumber (ε : ℝ) K : ℕ∞) :=
  coveringNumber_le_natCast_diamCoveringNumber
    (exists_hasDiamCover_of_totallyBounded hK (NNReal.coe_pos.mpr hε))

private lemma packingNumber_ne_top_of_totallyBounded {K : Set E} (hK : TotallyBounded K)
    {δ : ℝ} (hδ : 0 < δ) : packingNumber δ.toNNReal K ≠ ⊤ := by
  rcases exists_finite_isCover_of_totallyBounded (Real.toNNReal_pos.mpr (half_pos hδ)).ne' hK with
    ⟨N, _, hNf, hN_cov⟩
  have h2 : 2 * (δ / 2).toNNReal = δ.toNNReal := by
    ext; push_cast; rw [Real.coe_toNNReal _ (half_pos hδ).le, Real.coe_toNNReal _ hδ.le]; ring
  exact ne_top_of_le_ne_top hNf.encard_lt_top.ne
    (h2 ▸ (packingNumber_two_mul_le_externalCoveringNumber (δ / 2).toNNReal K).trans
      hN_cov.externalCoveringNumber_le_encard)

/-- Every totally bounded subset `K ⊆ E` admits at any scale `δ > 0` a `δ`-separated `Finset` in `K`
whose cardinality equals `(Metric.packingNumber δ.toNNReal K).toNat`. -/
theorem exists_finset_isSeparated_card_eq_packingNumber {K : Set E} {δ : ℝ}
    (hK : TotallyBounded K) (hδ : 0 < δ) :
    ∃ G : Finset E, (G : Set E) ⊆ K ∧ IsSeparated δ.toNNReal (G : Set E) ∧
      G.card = (packingNumber δ.toNNReal K).toNat := by
  rcases exists_set_encard_eq_packingNumber (packingNumber_ne_top_of_totallyBounded hK hδ) with
    ⟨C, hCK, hCf, hC_sep, hC_card⟩
  exact ⟨hCf.toFinset, by simpa using hCK, by simpa using hC_sep,
    by rw [← hC_card, hCf.encard_eq_coe_toFinset_card, ENat.toNat_natCast]⟩

/-- Covering-packing comparison at real scale `δ > 0`: for a totally bounded set `K ⊆ E`,
`Metric.diamCoveringNumber (2 * δ) K` is at most `(Metric.packingNumber δ.toNNReal K).toNat`. -/
theorem diamCoveringNumber_two_mul_le_packingNumber {K : Set E} {δ : ℝ}
    (hK : TotallyBounded K) (hδ : 0 < δ) :
    diamCoveringNumber (2 * δ) K ≤ (packingNumber δ.toNNReal K).toNat := by
  have hle : (diamCoveringNumber (2 * δ) K : ℕ∞) ≤ packingNumber δ.toNNReal K :=
    (Real.coe_toNNReal δ hδ.le ▸
      natCast_diamCoveringNumber_two_mul_le_externalCoveringNumber δ.toNNReal K).trans
      ((externalCoveringNumber_le_coveringNumber δ.toNNReal K).trans
        (coveringNumber_le_packingNumber δ.toNNReal K))
  exact (ENat.toNat_le_toNat hle (packingNumber_ne_top_of_totallyBounded hK hδ)).trans_eq'
    (ENat.toNat_natCast _)

end DiamCover

section UpperBoxDim

/-- Logarithmic scale ratio `(log N(r)) / (-log r)` in `EReal` associated to `N : ℝ → ℕ`. -/
noncomputable def boxDimScaleRatio (N : ℝ → ℕ) (r : ℝ) : EReal :=
  ((Real.log (N r) / -Real.log r : ℝ) : EReal)

/-- Function-level definitional formula for `Metric.boxDimScaleRatio`. -/
lemma boxDimScaleRatio_def (N : ℝ → ℕ) :
    boxDimScaleRatio N = fun r ↦ ((Real.log (N r) / -Real.log r : ℝ) : EReal) := rfl

/-- Pointwise evaluation of `Metric.boxDimScaleRatio` at scale `r : ℝ`. -/
@[simp, grind =]
lemma boxDimScaleRatio_apply (N : ℝ → ℕ) (r : ℝ) :
    boxDimScaleRatio N r = ((Real.log (N r) / -Real.log r : ℝ) : EReal) := rfl

private lemma real_log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hn)

private lemma real_log_natCast_mono {m n : ℕ} (h : m ≤ n) :
    Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using real_log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

private lemma boxDimScaleRatio_nonneg {N : ℝ → ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ boxDimScaleRatio N r :=
  EReal.coe_nonneg.mpr
    (div_nonneg (real_log_natCast_nonneg (N r)) (neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)))

private lemma limsup_boxDimScaleRatio_nonneg (N : ℝ → ℕ) :
    0 ≤ limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  rw [← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr using boxDimScaleRatio_nonneg hr.1 hr.2

private lemma limsup_boxDimScaleRatio_mono {M N : ℝ → ℕ}
    (hMN : ∀ᶠ r in 𝓝[>] (0 : ℝ), M r ≤ N r) :
    limsup (boxDimScaleRatio M) (𝓝[>] 0) ≤ limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hMN] with r hr hle
  rw [boxDimScaleRatio_apply, boxDimScaleRatio_apply, EReal.coe_le_coe_iff]
  exact div_le_div_of_nonneg_right (real_log_natCast_mono hle)
    (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))

private lemma tendsto_add_div_neg_log (a b : ℝ) :
    Tendsto (fun r : ℝ ↦ ((a + b / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (a : EReal)) := by
  refine (continuous_coe_real_ereal.tendsto a).comp ?_
  have h0 : Tendsto (fun r : ℝ ↦ b / -Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  simpa only [add_zero] using tendsto_const_nhds.add h0

private lemma limsup_boxDimScaleRatio_comp_mul_rpow_le (N : ℝ → ℕ) {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) :
    limsup (boxDimScaleRatio (fun r ↦ N (c * r ^ α))) (𝓝[>] 0) ≤
      (α : EReal) * limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  let φ : ℝ → ℝ := fun r ↦ c * r ^ α
  have hφ_tendsto : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous φ :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα.le)
      simpa [φ, Real.zero_rpow hα.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hc (Real.rpow_pos_of_pos hr α)
  have hφ_lt_one : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < φ r ∧ φ r < 1 :=
    hφ_tendsto.eventually (Ioo_mem_nhdsGT zero_lt_one)
  have hu_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ (boxDimScaleRatio N ∘ φ) r := by
    filter_upwards [hφ_lt_one] with r hr using boxDimScaleRatio_nonneg hr.1 hr.2
  have hv_lim : Tendsto (fun r : ℝ ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (α : EReal)) := by
    refine (tendsto_add_div_neg_log α (-Real.log c)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hnlog : -Real.log r ≠ 0 := neg_ne_zero.mpr (Real.log_neg hr.1 hr.2).ne
    dsimp only [φ]
    congr 1
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hr.1 α).ne', Real.log_rpow hr.1,
      show -(Real.log c + α * Real.log r) = α * (-Real.log r) + (-Real.log c) by ring,
      add_div, mul_div_cancel_right₀ α hnlog]
  have hv_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (0 : EReal) ≤ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hφ_lt_one] with r hr hφr
    exact EReal.coe_nonneg.mpr (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hφr.1.le hφr.2.le))
      (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le)))
  have h_congr : boxDimScaleRatio (fun r ↦ N (φ r)) =ᶠ[𝓝[>] 0]
      ((boxDimScaleRatio N ∘ φ) * fun r ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hφ_lt_one] with r _ hφr
    dsimp [boxDimScaleRatio]
    rw [← EReal.coe_mul, div_mul_div_cancel₀ (neg_ne_zero.mpr (Real.log_neg hφr.1 hφr.2).ne)]
  have hv_limsup := hv_lim.limsup_eq
  calc limsup (boxDimScaleRatio (fun r ↦ N (φ r))) (𝓝[>] 0)
    _ = limsup ((boxDimScaleRatio N ∘ φ) *
          fun r ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) := limsup_congr h_congr
    _ ≤ limsup (boxDimScaleRatio N ∘ φ) (𝓝[>] 0) *
          limsup (fun r : ℝ ↦ ((-Real.log (φ r) / -Real.log r : ℝ) : EReal)) (𝓝[>] 0) :=
        EReal.limsup_mul_le hu_pos.frequently hv_pos
          (Or.inr (by rw [hv_limsup]; exact EReal.coe_ne_top α))
          (Or.inr (by rw [hv_limsup]; exact EReal.coe_ne_zero.mpr hα.ne'))
    _ = (α : EReal) * limsup (boxDimScaleRatio N ∘ φ) (𝓝[>] 0) := by rw [hv_limsup, mul_comm]
    _ ≤ (α : EReal) * limsup (boxDimScaleRatio N) (𝓝[>] 0) :=
        mul_le_mul_of_nonneg_left hφ_tendsto.limsup_comp_le_limsup (EReal.coe_nonneg.mpr hα.le)

private lemma limsup_boxDimScaleRatio_comp_mul_le (M : ℝ → ℕ) {a : ℝ} (ha : 0 < a) :
    limsup (boxDimScaleRatio (fun r ↦ M (a * r))) (𝓝[>] 0) ≤
      limsup (boxDimScaleRatio M) (𝓝[>] 0) := by
  have h_eq : boxDimScaleRatio (fun r ↦ M (a * r)) =ᶠ[𝓝[>] 0]
      boxDimScaleRatio (fun r ↦ M (a * r ^ (1 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with r _ using by simp [Real.rpow_one]
  simpa only [EReal.coe_one, one_mul] using
    (limsup_congr h_eq).trans_le (limsup_boxDimScaleRatio_comp_mul_rpow_le M ha zero_lt_one)

private lemma limsup_boxDimScaleRatio_comp_mul (N : ℝ → ℕ) {c : ℝ} (hc : 0 < c) :
    limsup (boxDimScaleRatio (fun r ↦ N (c * r))) (𝓝[>] 0) =
      limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  refine le_antisymm (limsup_boxDimScaleRatio_comp_mul_le N hc) ?_
  have h_inv : boxDimScaleRatio N =ᶠ[𝓝[>] 0]
      boxDimScaleRatio (fun r ↦ N (c * (c⁻¹ * r))) := by
    filter_upwards [self_mem_nhdsWithin] with r _ using by simp [mul_inv_cancel_left₀ hc.ne']
  exact (limsup_congr h_inv).trans_le
    (limsup_boxDimScaleRatio_comp_mul_le (fun s ↦ N (c * s)) (inv_pos.mpr hc))

private lemma limsup_boxDimScaleRatio_mul_le (M N : ℝ → ℕ) :
    limsup (boxDimScaleRatio (fun r ↦ M r * N r)) (𝓝[>] 0) ≤
      limsup (boxDimScaleRatio M) (𝓝[>] 0) + limsup (boxDimScaleRatio N) (𝓝[>] 0) := by
  refine (limsup_le_limsup ?_).trans
    (EReal.limsup_add_le
      (Or.inl (ne_bot_of_le_ne_bot EReal.zero_ne_bot (limsup_boxDimScaleRatio_nonneg M)))
      (Or.inr (ne_bot_of_le_ne_bot EReal.zero_ne_bot (limsup_boxDimScaleRatio_nonneg N))))
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  dsimp [boxDimScaleRatio]; rw [← EReal.coe_add, EReal.coe_le_coe_iff, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (neg_nonneg.mpr (Real.log_nonpos hr.1.le hr.2.le))
  rcases (M r).eq_zero_or_pos with h0 | hMp
  · rw [h0, zero_mul, Nat.cast_zero, Real.log_zero, zero_add]; exact real_log_natCast_nonneg (N r)
  · rcases (N r).eq_zero_or_pos with h0 | hNp
    · rw [h0, mul_zero, Nat.cast_zero, Real.log_zero, add_zero]; exact real_log_natCast_nonneg (M r)
    · rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hMp.ne') (by exact_mod_cast hNp.ne')]

variable {E : Type*} [PseudoMetricSpace E]

/-- The extended upper box-counting (Minkowski) dimension of `K ⊆ E` in `EReal`, defined as the
upper limit as `r → 0⁺` of `log (diamCoveringNumber r K) / (-log r)`. -/
noncomputable def eUpperBoxDim (K : Set E) : EReal :=
  Filter.limsup (boxDimScaleRatio (diamCoveringNumber · K)) (𝓝[>] 0)

/-- Explicit `Filter.limsup` formula for `Metric.eUpperBoxDim`. -/
lemma eUpperBoxDim_def (K : Set E) :
    eUpperBoxDim K = Filter.limsup (boxDimScaleRatio (diamCoveringNumber · K)) (𝓝[>] 0) := rfl

private lemma coveringNumber_toNNReal_le_diamCoveringNumber {K : Set E}
    (hK : TotallyBounded K) {r : ℝ} (hr : 0 < r) :
    coveringNumber r.toNNReal K ≤ (diamCoveringNumber r K : ℕ∞) :=
  coveringNumber_le_natCast_diamCoveringNumber_of_totallyBounded
    (Real.toNNReal_pos.mpr hr) hK |>.trans_eq (by rw [Real.coe_toNNReal r hr.le])

private lemma diamCoveringNumber_two_mul_le_external_toNat {K : Set E}
    (hK : TotallyBounded K) {r : ℝ} (hr : 0 < r) :
    diamCoveringNumber (2 * r) K ≤ (externalCoveringNumber r.toNNReal K).toNat :=
  (ENat.toNat_le_toNat (by simpa only [Real.coe_toNNReal r hr.le] using
    natCast_diamCoveringNumber_two_mul_le_externalCoveringNumber r.toNNReal K)
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      ((externalCoveringNumber_le_coveringNumber r.toNNReal K).trans
        (coveringNumber_toNNReal_le_diamCoveringNumber hK hr)))).trans_eq' (ENat.toNat_natCast _)

private lemma limsup_boxDimScaleRatio_eq_of_sandwich {N M : ℝ → ℕ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h1 : ∀ r > 0, N (c₁ * r) ≤ M r) (h2 : ∀ r > 0, M r ≤ N (c₂ * r)) :
    limsup (boxDimScaleRatio M) (𝓝[>] 0) = limsup (boxDimScaleRatio N) (𝓝[>] 0) :=
  le_antisymm
    ((limsup_boxDimScaleRatio_mono (Filter.eventually_of_mem self_mem_nhdsWithin h2)).trans_eq
      (limsup_boxDimScaleRatio_comp_mul N hc₂))
    ((limsup_boxDimScaleRatio_comp_mul N hc₁).symm.trans_le
      (limsup_boxDimScaleRatio_mono (Filter.eventually_of_mem self_mem_nhdsWithin h1)))

/-- For a totally bounded subset `K ⊆ E`, `Metric.eUpperBoxDim K` coincides with the `limsup`
along `𝓝[>] 0` of the logarithmic scale ratio formed from `Metric.externalCoveringNumber`. -/
theorem eUpperBoxDim_eq_limsup_externalCoveringNumber {K : Set E} (hK : TotallyBounded K) :
    eUpperBoxDim K =
      Filter.limsup (boxDimScaleRatio (fun r ↦ (externalCoveringNumber r.toNNReal K).toNat))
        (𝓝[>] 0) :=
  (limsup_boxDimScaleRatio_eq_of_sandwich two_pos one_pos
    (fun _ hr ↦ diamCoveringNumber_two_mul_le_external_toNat hK hr) fun r hr ↦ by
      rw [one_mul]
      exact (ENat.toNat_le_toNat ((externalCoveringNumber_le_coveringNumber r.toNNReal K).trans
        (coveringNumber_toNNReal_le_diamCoveringNumber hK hr)) (ENat.natCast_ne_top _)).trans_eq
        (ENat.toNat_natCast _)).symm

/-- For a totally bounded subset `K ⊆ E`, `Metric.eUpperBoxDim K` coincides with the `limsup`
along `𝓝[>] 0` of the logarithmic scale ratio formed from Mathlib's `Metric.coveringNumber`. -/
theorem eUpperBoxDim_eq_limsup_coveringNumber {K : Set E} (hK : TotallyBounded K) :
    eUpperBoxDim K =
      Filter.limsup (boxDimScaleRatio (fun r ↦ (coveringNumber r.toNNReal K).toNat)) (𝓝[>] 0) :=
  (limsup_boxDimScaleRatio_eq_of_sandwich two_pos one_pos
    (fun r hr ↦ (diamCoveringNumber_two_mul_le_external_toNat hK hr).trans
      (ENat.toNat_le_toNat (externalCoveringNumber_le_coveringNumber r.toNNReal K)
        (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          (coveringNumber_toNNReal_le_diamCoveringNumber hK hr))))
    fun r hr ↦ by
      rw [one_mul]
      exact (ENat.toNat_le_toNat (coveringNumber_toNNReal_le_diamCoveringNumber hK hr)
        (ENat.natCast_ne_top _)).trans_eq (ENat.toNat_natCast _)).symm

/-- For a totally bounded subset `K ⊆ E`, `Metric.eUpperBoxDim K` coincides with the `limsup`
along `𝓝[>] 0` of the logarithmic scale ratio formed from Mathlib's `Metric.packingNumber`. -/
theorem eUpperBoxDim_eq_limsup_packingNumber {K : Set E} (hK : TotallyBounded K) :
    eUpperBoxDim K =
      Filter.limsup (boxDimScaleRatio (fun r ↦ (packingNumber r.toNNReal K).toNat)) (𝓝[>] 0) := by
  rw [eUpperBoxDim_eq_limsup_externalCoveringNumber hK]
  refine (limsup_boxDimScaleRatio_eq_of_sandwich one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (fun r hr ↦ ?_) fun r hr ↦ ?_).symm
  · rw [one_mul]
    exact ENat.toNat_le_toNat ((externalCoveringNumber_le_coveringNumber r.toNNReal K).trans
      (coveringNumber_le_packingNumber r.toNNReal K)) (packingNumber_ne_top_of_totallyBounded hK hr)
  · have hr2 : 0 < (1 / 2 : ℝ) * r := by positivity
    have h2 : 2 * ((1 / 2 : ℝ) * r).toNNReal = r.toNNReal := by
      ext; push_cast; rw [Real.coe_toNNReal _ hr2.le, Real.coe_toNNReal _ hr.le]; ring
    exact ENat.toNat_le_toNat (h2 ▸ packingNumber_two_mul_le_externalCoveringNumber _ K)
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        ((externalCoveringNumber_le_coveringNumber _ K).trans
          (coveringNumber_toNNReal_le_diamCoveringNumber hK hr2)))

/-- A subset `K ⊆ E` has finite upper box-counting dimension if `K` is totally bounded and its
extended upper box-counting dimension `Metric.eUpperBoxDim K` is strictly less than `⊤`. -/
def HasFiniteUpperBoxDim (K : Set E) : Prop := TotallyBounded K ∧ eUpperBoxDim K < ⊤

/-- Definitional unfolding of `Metric.HasFiniteUpperBoxDim` as total boundedness together with
`Metric.eUpperBoxDim K < ⊤`. -/
@[simp, grind =]
lemma hasFiniteUpperBoxDim_iff {K : Set E} :
    HasFiniteUpperBoxDim K ↔ TotallyBounded K ∧ eUpperBoxDim K < ⊤ := Iff.rfl

/-- Every set of finite upper box-counting dimension is totally bounded. -/
lemma HasFiniteUpperBoxDim.totallyBounded {K : Set E} (hK : HasFiniteUpperBoxDim K) :
    TotallyBounded K := hK.1

/-- For any set of finite upper box-counting dimension, `Metric.eUpperBoxDim K < ⊤`. -/
lemma HasFiniteUpperBoxDim.eUpperBoxDim_lt_top {K : Set E} (hK : HasFiniteUpperBoxDim K) :
    eUpperBoxDim K < ⊤ := hK.2

/-- The real-valued upper box-counting (Minkowski) dimension of `K ⊆ E`, defined as
`(Metric.eUpperBoxDim K).toReal` (guarded against `⊤ ↦ 0` truncation by
`Metric.HasFiniteUpperBoxDim`). -/
noncomputable def realUpperBoxDim (K : Set E) : ℝ := (eUpperBoxDim K).toReal

/-- Explicit `EReal.toReal` formula for `Metric.realUpperBoxDim`. -/
lemma realUpperBoxDim_def (K : Set E) : realUpperBoxDim K = (eUpperBoxDim K).toReal := rfl

/-- Unconditional nonnegativity of `Metric.eUpperBoxDim K` in `EReal`. -/
theorem eUpperBoxDim_nonneg (K : Set E) : 0 ≤ eUpperBoxDim K :=
  limsup_boxDimScaleRatio_nonneg (diamCoveringNumber · K)

private lemma eUpperBoxDim_ne_bot (K : Set E) : eUpperBoxDim K ≠ ⊥ :=
  ne_bot_of_le_ne_bot EReal.zero_ne_bot (eUpperBoxDim_nonneg K)

/-- Unconditional nonnegativity of `Metric.realUpperBoxDim K` in `ℝ`. -/
theorem realUpperBoxDim_nonneg (K : Set E) : 0 ≤ realUpperBoxDim K :=
  EReal.toReal_nonneg (eUpperBoxDim_nonneg K)

/-- Whenever `Metric.eUpperBoxDim K < ⊤`, coercing `Metric.realUpperBoxDim K` back to `EReal`
recovers `Metric.eUpperBoxDim K` without `⊤ ↦ 0` truncation. -/
theorem coe_realUpperBoxDim_of_lt_top {K : Set E} (hK : eUpperBoxDim K < ⊤) :
    (realUpperBoxDim K : EReal) = eUpperBoxDim K :=
  EReal.coe_toReal hK.ne (eUpperBoxDim_ne_bot K)

/-- Under `Metric.HasFiniteUpperBoxDim K`, coercing `Metric.realUpperBoxDim K` back to `EReal`
recovers `Metric.eUpperBoxDim K` without `⊤ ↦ 0` truncation. -/
theorem HasFiniteUpperBoxDim.coe_realUpperBoxDim {K : Set E} (hK : HasFiniteUpperBoxDim K) :
    (realUpperBoxDim K : EReal) = eUpperBoxDim K :=
  coe_realUpperBoxDim_of_lt_top hK.eUpperBoxDim_lt_top

/-- The extended upper box-counting dimension of `∅` is `0`. -/
@[simp, grind =]
theorem eUpperBoxDim_empty : eUpperBoxDim (∅ : Set E) = 0 := by
  rw [eUpperBoxDim_def, limsup_congr (u := boxDimScaleRatio (diamCoveringNumber · (∅ : Set E)))
    (v := fun _ ↦ 0) (Filter.Eventually.of_forall fun _ ↦ by simp [boxDimScaleRatio]), limsup_const]

/-- The empty set has finite upper box-counting dimension. -/
@[grind .]
theorem hasFiniteUpperBoxDim_empty : HasFiniteUpperBoxDim (∅ : Set E) :=
  ⟨totallyBounded_empty, by simp⟩

/-- The upper box-counting dimension of `∅` is `0`. -/
@[simp, grind =]
theorem realUpperBoxDim_empty : realUpperBoxDim (∅ : Set E) = 0 := by simp [realUpperBoxDim_def]

/-- Every singleton `{x} ⊆ E` has extended upper box-counting dimension `0`. -/
@[simp, grind =]
theorem eUpperBoxDim_singleton (x : E) : eUpperBoxDim ({x} : Set E) = 0 := by
  have h_eq : boxDimScaleRatio (diamCoveringNumber · ({x} : Set E)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp [boxDimScaleRatio, diamCoveringNumber_singleton x hr.le]
  rw [eUpperBoxDim_def, limsup_congr h_eq, limsup_const]

/-- Every singleton `{x} ⊆ E` has finite upper box-counting dimension. -/
@[grind .]
theorem hasFiniteUpperBoxDim_singleton (x : E) : HasFiniteUpperBoxDim ({x} : Set E) :=
  ⟨totallyBounded_singleton x, by simp⟩

/-- Every singleton `{x} ⊆ E` has upper box-counting dimension `0`. -/
@[simp, grind =]
theorem realUpperBoxDim_singleton (x : E) : realUpperBoxDim ({x} : Set E) = 0 := by
  simp [realUpperBoxDim_def]

/-- Subset monotonicity of `Metric.eUpperBoxDim` when the ambient set is totally bounded. -/
theorem eUpperBoxDim_mono {A B : Set E} (hAB : A ⊆ B) (hB : TotallyBounded B) :
    eUpperBoxDim A ≤ eUpperBoxDim B :=
  limsup_boxDimScaleRatio_mono
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ↦ diamCoveringNumber_mono hAB hB)

/-- Any subset of a set with finite upper box-counting dimension has finite upper box-counting
dimension. -/
theorem HasFiniteUpperBoxDim.mono {A B : Set E} (hB : HasFiniteUpperBoxDim B) (hAB : A ⊆ B) :
    HasFiniteUpperBoxDim A :=
  ⟨hB.totallyBounded.subset hAB,
    (eUpperBoxDim_mono hAB hB.totallyBounded).trans_lt hB.eUpperBoxDim_lt_top⟩

/-- Subset monotonicity of `Metric.realUpperBoxDim` under `Metric.HasFiniteUpperBoxDim B`. -/
theorem realUpperBoxDim_mono_of_hasFiniteUpperBoxDim {A B : Set E} (hAB : A ⊆ B)
    (hB : HasFiniteUpperBoxDim B) : realUpperBoxDim A ≤ realUpperBoxDim B :=
  EReal.toReal_le_toReal (eUpperBoxDim_mono hAB hB.totallyBounded)
    (eUpperBoxDim_ne_bot A) hB.eUpperBoxDim_lt_top.ne

/-- Taking the topological closure preserves `Metric.eUpperBoxDim`. -/
@[simp, grind =]
theorem eUpperBoxDim_closure (K : Set E) : eUpperBoxDim (closure K) = eUpperBoxDim K := by
  simp only [eUpperBoxDim_def, diamCoveringNumber_closure]

/-- Taking the topological closure preserves `Metric.HasFiniteUpperBoxDim`. -/
theorem HasFiniteUpperBoxDim.closure {K : Set E} (hK : HasFiniteUpperBoxDim K) :
    HasFiniteUpperBoxDim (closure K) :=
  ⟨hK.totallyBounded.closure, by simpa using hK.eUpperBoxDim_lt_top⟩

/-- A subset `K ⊆ E` has finite upper box-counting dimension if and only if its closure does. -/
@[grind =]
theorem hasFiniteUpperBoxDim_closure_iff {K : Set E} :
    HasFiniteUpperBoxDim (closure K) ↔ HasFiniteUpperBoxDim K :=
  ⟨fun h ↦ h.mono subset_closure, HasFiniteUpperBoxDim.closure⟩

/-- Taking the topological closure preserves `Metric.realUpperBoxDim`. -/
@[simp, grind =]
theorem realUpperBoxDim_closure (K : Set E) : realUpperBoxDim (closure K) = realUpperBoxDim K := by
  simp only [realUpperBoxDim_def, eUpperBoxDim_closure]

/-- Power-law upper bound on `Metric.eUpperBoxDim`: if `diamCoveringNumber r K ≤ C * r ^ (-s)` for
all `r ∈ (0, r₀)` (`C > 0`, `s ≥ 0`, `r₀ > 0`), then `eUpperBoxDim K ≤ s`. -/
theorem eUpperBoxDim_le_of_rpow_le {K : Set E} {C s r₀ : ℝ}
    (hC : 0 < C) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hcov : ∀ r, 0 < r → r < r₀ → (diamCoveringNumber r K : ℝ) ≤ C * r ^ (-s)) :
    eUpperBoxDim K ≤ (s : EReal) := by
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right C 1
  have hC'_pos : 0 < C' := hC.trans_le (le_max_left C 1)
  rw [← (tendsto_add_div_neg_log s (Real.log C')).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ zero_lt_one)] with r hr
  have hr_r₀ : r < r₀ := hr.2.trans_le (min_le_left _ _)
  have hnlog_pos : 0 < -Real.log r :=
    neg_pos.mpr (Real.log_neg hr.1 (hr.2.trans_le (min_le_right _ _)))
  rw [boxDimScaleRatio_apply]
  refine EReal.coe_le_coe_iff.mpr ?_
  rcases (diamCoveringNumber r K).eq_zero_or_pos with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
    exact add_nonneg hs (div_nonneg (Real.log_nonneg hC'1) hnlog_pos.le)
  · have hN_le : (diamCoveringNumber r K : ℝ) ≤ C' * r ^ (-s) :=
      (hcov r hr.1 hr_r₀).trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg hr.1.le _))
    have hlog_le : Real.log (diamCoveringNumber r K) ≤ Real.log C' + (-s) * Real.log r :=
      (Real.log_le_log (Nat.cast_pos.mpr hpos) hN_le).trans_eq
        ((Real.log_mul hC'_pos.ne' (Real.rpow_pos_of_pos hr.1 _).ne').trans
          (by rw [Real.log_rpow hr.1]))
    rw [div_le_iff₀ hnlog_pos]
    calc Real.log (diamCoveringNumber r K)
      _ ≤ Real.log C' + (-s) * Real.log r := hlog_le
      _ = s * (-Real.log r) + Real.log C' / (-Real.log r) * (-Real.log r) := by
          rw [div_mul_cancel₀ _ hnlog_pos.ne']; ring
      _ = (s + Real.log C' / -Real.log r) * -Real.log r := (add_mul _ _ _).symm

/-- Power-law diameter-covering criterion for `Metric.eUpperBoxDim K ≤ s`. -/
theorem eUpperBoxDim_le_of_hasDiamCover_rpow {K : Set E} {C s r₀ : ℝ}
    (hC : 0 < C) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hcov : ∀ r, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧ (m : ℝ) ≤ C * r ^ (-s)) :
    eUpperBoxDim K ≤ (s : EReal) :=
  eUpperBoxDim_le_of_rpow_le hC hs hr₀ fun r hr0 hr_lt ↦
    let ⟨_, hm_cov, hm_le⟩ := hcov r hr0 hr_lt
    (Nat.cast_le.mpr (diamCoveringNumber_le_of_hasDiamCover hm_cov)).trans hm_le

/-- Power-law diameter-covering criterion for `Metric.HasFiniteUpperBoxDim K` (establishing both
total boundedness and `eUpperBoxDim K < ⊤`). -/
theorem hasFiniteUpperBoxDim_of_hasDiamCover_rpow {K : Set E} {C s r₀ : ℝ}
    (hC : 0 < C) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hcov : ∀ r, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧ (m : ℝ) ≤ C * r ^ (-s)) :
    HasFiniteUpperBoxDim K :=
  ⟨totallyBounded_of_forall_pos_exists_hasDiamCover hr₀
    (fun r hr0 hr_lt ↦ let ⟨m, hm, _⟩ := hcov r hr0 hr_lt; ⟨m, hm⟩),
    (eUpperBoxDim_le_of_hasDiamCover_rpow hC hs hr₀ hcov).trans_lt (EReal.coe_lt_top s)⟩

/-- Power-law diameter-covering criterion for `Metric.realUpperBoxDim K ≤ s`. -/
theorem realUpperBoxDim_le_of_hasDiamCover_rpow {K : Set E} {C s r₀ : ℝ}
    (hC : 0 < C) (hs : 0 ≤ s) (hr₀ : 0 < r₀)
    (hcov : ∀ r, 0 < r → r < r₀ → ∃ m : ℕ, HasDiamCover r K m ∧ (m : ℝ) ≤ C * r ^ (-s)) :
    realUpperBoxDim K ≤ s :=
  (EReal.toReal_le_toReal (eUpperBoxDim_le_of_hasDiamCover_rpow hC hs hr₀ hcov)
    (eUpperBoxDim_ne_bot K) (EReal.coe_ne_top s)).trans_eq (EReal.toReal_coe s)

end UpperBoxDim

section HolderAndProd

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

private lemma hasDiamCover_image_of_dist_le_mul_rpow {f : E → F} {K : Set E} {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y ^ θ)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : HasDiamCover ((r / L) ^ θ⁻¹) K n) :
    HasDiamCover r (f '' K) n := by
  rcases hn with ⟨U, hU_cov, hU_diam⟩
  refine ⟨fun i ↦ f '' (U i ∩ K), fun y ⟨x, hxK, hfx⟩ ↦ ?_, fun i ↦ ?_⟩
  · rcases mem_iUnion.mp (hU_cov hxK) with ⟨i, hxi⟩
    exact mem_iUnion.mpr ⟨i, ⟨x, ⟨hxi, hxK⟩, hfx⟩⟩
  · have hdist : ∀ a ∈ f '' (U i ∩ K), ∀ b ∈ f '' (U i ∩ K), dist a b ≤ r := by
      rintro _ ⟨x, ⟨hxU, hxK⟩, rfl⟩ _ ⟨y, ⟨hyU, hyK⟩, rfl⟩
      have hxy : dist x y ≤ (r / L) ^ θ⁻¹ :=
        (dist_le_diam_of_mem (hU_diam i).1 hxU hyU).trans (hU_diam i).2
      calc dist (f x) (f y)
        _ ≤ L * dist x y ^ θ := hf x hxK y hyK
        _ ≤ L * ((r / L) ^ θ⁻¹) ^ θ := by gcongr
        _ = L * (r / L) := by
            rw [← Real.rpow_mul (div_nonneg hr.le hL.le), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
        _ = r := mul_div_cancel₀ r hL.ne'
    exact ⟨isBounded_iff.mpr ⟨r, hdist⟩, diam_le_of_forall_dist_le hr.le hdist⟩

/-- Extended upper box-counting dimension bound for a `θ`-Hölder image of a totally bounded set:
`eUpperBoxDim (f '' K) ≤ θ⁻¹ * eUpperBoxDim K` for `L ≥ 0` and `θ > 0`. -/
theorem eUpperBoxDim_image_le_of_dist_le_mul_rpow {f : E → F} {K : Set E} {L θ : ℝ}
    (hK : TotallyBounded K) (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    eUpperBoxDim (f '' K) ≤ (θ⁻¹ : ℝ) * eUpperBoxDim K := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have h_one : ∀ r > 0, diamCoveringNumber r (f '' K) ≤ 1 := fun r hr ↦ by
      have h0 : ∀ a ∈ f '' K, ∀ b ∈ f '' K, dist a b ≤ 0 := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; simpa using hf x hx y hy
      exact diamCoveringNumber_le_of_hasDiamCover ⟨fun _ ↦ f '' K,
        fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩,
        fun _ ↦ ⟨isBounded_iff.mpr ⟨0, h0⟩, (diam_le_of_forall_dist_le le_rfl h0).trans hr.le⟩⟩
    have h_zero : boxDimScaleRatio (diamCoveringNumber · (f '' K)) =ᶠ[𝓝[>] 0] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (h_one r hr) with h0 | h1 <;>
        simp [boxDimScaleRatio, *]
    rw [eUpperBoxDim_def, limsup_congr h_zero, limsup_const]
    exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr hθ.le)) (eUpperBoxDim_nonneg K)
  · have h_le_N : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        diamCoveringNumber r (f '' K) ≤ diamCoveringNumber (L ^ (-θ⁻¹) * r ^ θ⁻¹) K := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hscale : L ^ (-θ⁻¹) * r ^ θ⁻¹ = (r / L) ^ θ⁻¹ := by
        rw [div_eq_mul_inv, mul_comm r L⁻¹, Real.mul_rpow (inv_nonneg.mpr hL_pos.le) hr.le,
          Real.inv_rpow hL_pos.le, Real.rpow_neg hL_pos.le]
      rw [hscale]
      exact diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_image_of_dist_le_mul_rpow
        hL_pos hθ hf hr (hasDiamCover_diamCoveringNumber_of_totallyBounded hK
          (Real.rpow_pos_of_pos (div_pos hr hL_pos) θ⁻¹)))
    exact (limsup_boxDimScaleRatio_mono h_le_N).trans
      (limsup_boxDimScaleRatio_comp_mul_rpow_le (diamCoveringNumber · K)
        (Real.rpow_pos_of_pos hL_pos _) (inv_pos.mpr hθ))

/-- `θ`-Hölder images (`L ≥ 0`, `θ > 0`) preserve `Metric.HasFiniteUpperBoxDim`. -/
theorem HasFiniteUpperBoxDim.image_of_dist_le_mul_rpow {f : E → F} {K : Set E} {L θ : ℝ}
    (hK : HasFiniteUpperBoxDim K) (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y ^ θ) :
    HasFiniteUpperBoxDim (f '' K) := by
  have htb_img : TotallyBounded (f '' K) := by
    refine totallyBounded_of_forall_pos_exists_hasDiamCover zero_lt_one fun r hr _ ↦ ?_
    let L' : ℝ := max L 1
    have hL'_pos : 0 < L' := zero_lt_one.trans_le (le_max_right L 1)
    have hf' : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L' * dist x y ^ θ := fun x hx y hy ↦
      (hf x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left L 1)
        (Real.rpow_nonneg dist_nonneg θ))
    exact ⟨_, hasDiamCover_image_of_dist_le_mul_rpow hL'_pos hθ hf' hr
      (hasDiamCover_diamCoveringNumber_of_totallyBounded hK.totallyBounded
        (Real.rpow_pos_of_pos (div_pos hr hL'_pos) θ⁻¹))⟩
  exact ⟨htb_img, (eUpperBoxDim_image_le_of_dist_le_mul_rpow hK.totallyBounded hL hθ hf).trans_lt
    (by rw [← hK.coe_realUpperBoxDim, ← EReal.coe_mul]; exact EReal.coe_lt_top _)⟩

/-- Real upper box-counting dimension bound for a `θ`-Hölder image under
`Metric.HasFiniteUpperBoxDim K`: `realUpperBoxDim (f '' K) ≤ θ⁻¹ * realUpperBoxDim K`. -/
theorem realUpperBoxDim_image_le_of_dist_le_mul_rpow {f : E → F} {K : Set E}
    {L θ : ℝ} (hL : 0 ≤ L) (hθ : 0 < θ)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y ^ θ)
    (hK : HasFiniteUpperBoxDim K) : realUpperBoxDim (f '' K) ≤ θ⁻¹ * realUpperBoxDim K := by
  have hle := eUpperBoxDim_image_le_of_dist_le_mul_rpow hK.totallyBounded hL hθ hf
  rw [← hK.coe_realUpperBoxDim, ← EReal.coe_mul] at hle
  exact (EReal.toReal_le_toReal hle (eUpperBoxDim_ne_bot _) (EReal.coe_ne_top _)).trans_eq
    (EReal.toReal_coe _)

private lemma hasDiamCover_prod {r : ℝ} (hr : 0 ≤ r) {A : Set E} {B : Set F} {m n : ℕ}
    (hA : HasDiamCover r A m) (hB : HasDiamCover r B n) : HasDiamCover r (A ×ˢ B) (m * n) := by
  rcases hA with ⟨U, hU_cov, hU_diam⟩; rcases hB with ⟨V, hV_cov, hV_diam⟩
  refine ⟨fun p ↦ U (finProdFinEquiv.symm p).1 ×ˢ V (finProdFinEquiv.symm p).2,
    fun x hx ↦ ?_, fun p ↦ ?_⟩
  · rcases mem_iUnion.mp (hU_cov hx.1) with ⟨i, hxi⟩
    rcases mem_iUnion.mp (hV_cov hx.2) with ⟨j, hxj⟩
    exact mem_iUnion.mpr ⟨finProdFinEquiv (i, j), by simpa using mk_mem_prod hxi hxj⟩
  · let ij := finProdFinEquiv.symm p
    refine ⟨(hU_diam ij.1).1.prod (hV_diam ij.2).1,
      diam_le_of_forall_dist_le hr fun x hx y hy ↦ ?_⟩
    rw [Prod.dist_eq]
    exact max_le ((dist_le_diam_of_mem (hU_diam ij.1).1 hx.1 hy.1).trans (hU_diam ij.1).2)
      ((dist_le_diam_of_mem (hV_diam ij.2).1 hx.2 hy.2).trans (hV_diam ij.2).2)

/-- Product subadditivity of `Metric.eUpperBoxDim` for totally bounded sets `A ⊆ E` and `B ⊆ F`. -/
theorem eUpperBoxDim_prod_le {A : Set E} {B : Set F}
    (hA : TotallyBounded A) (hB : TotallyBounded B) :
    eUpperBoxDim (A ×ˢ B) ≤ eUpperBoxDim A + eUpperBoxDim B := by
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      diamCoveringNumber r (A ×ˢ B) ≤ diamCoveringNumber r A * diamCoveringNumber r B := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact diamCoveringNumber_le_of_hasDiamCover (hasDiamCover_prod hr.le
      (hasDiamCover_diamCoveringNumber_of_totallyBounded hA hr)
      (hasDiamCover_diamCoveringNumber_of_totallyBounded hB hr))
  exact (limsup_boxDimScaleRatio_mono hle).trans
    (limsup_boxDimScaleRatio_mul_le (diamCoveringNumber · A) (diamCoveringNumber · B))

/-- Finite upper box-counting dimension is closed under Cartesian products `A ×ˢ B`. -/
theorem HasFiniteUpperBoxDim.prod {A : Set E} {B : Set F}
    (hA : HasFiniteUpperBoxDim A) (hB : HasFiniteUpperBoxDim B) :
    HasFiniteUpperBoxDim (A ×ˢ B) := by
  have htb_prod : TotallyBounded (A ×ˢ B) :=
    totallyBounded_of_forall_pos_exists_hasDiamCover zero_lt_one fun r hr _ ↦
      ⟨_, hasDiamCover_prod hr.le
        (hasDiamCover_diamCoveringNumber_of_totallyBounded hA.totallyBounded hr)
        (hasDiamCover_diamCoveringNumber_of_totallyBounded hB.totallyBounded hr)⟩
  refine ⟨htb_prod, (eUpperBoxDim_prod_le hA.totallyBounded hB.totallyBounded).trans_lt ?_⟩
  rw [← hA.coe_realUpperBoxDim, ← hB.coe_realUpperBoxDim, ← EReal.coe_add]; exact EReal.coe_lt_top _

/-- Product subadditivity `realUpperBoxDim (A ×ˢ B) ≤ realUpperBoxDim A + realUpperBoxDim B` under
`Metric.HasFiniteUpperBoxDim A` and `Metric.HasFiniteUpperBoxDim B`. -/
theorem realUpperBoxDim_prod_le {A : Set E} {B : Set F}
    (hA : HasFiniteUpperBoxDim A) (hB : HasFiniteUpperBoxDim B) :
    realUpperBoxDim (A ×ˢ B) ≤ realUpperBoxDim A + realUpperBoxDim B := by
  have hle := eUpperBoxDim_prod_le hA.totallyBounded hB.totallyBounded
  rw [← hA.coe_realUpperBoxDim, ← hB.coe_realUpperBoxDim, ← EReal.coe_add] at hle
  exact (EReal.toReal_le_toReal hle (eUpperBoxDim_ne_bot _) (EReal.coe_ne_top _)).trans_eq
    (EReal.toReal_coe _)

end HolderAndProd

section ExamplesAndWitnesses

private lemma hasDiamCover_Icc_of_pos (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDiamCover r (Icc a b) (⌊(b - a) / r⌋₊ + 1) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba]
    exact ⟨fun _ ↦ ∅, empty_subset _, fun _ ↦ ⟨isBounded_empty, by simp [hr.le]⟩⟩
  · let m := ⌊(b - a) / r⌋₊ + 1
    refine ⟨fun i : Fin m ↦ Icc (a + (i.val : ℝ) * r) (a + ((i.val : ℝ) + 1) * r),
      fun x hx ↦ ?_, fun i ↦ ⟨isBounded_Icc _ _, by rw [Real.diam_Icc (by linarith)]; linarith⟩⟩
    let k : ℕ := ⌊(x - a) / r⌋₊
    have hk_lt : k < m := Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hx.2]) hr.le))
    have h1 : (k : ℝ) * r ≤ x - a :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hr.le))
    have h2 : x - a < ((k : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    exact mem_iUnion.mpr ⟨⟨k, hk_lt⟩, by linarith, by linarith⟩

private lemma sub_le_mul_of_hasDiamCover_Icc {a b r : ℝ} (hab : a < b) (hr : 0 < r) {n : ℕ}
    (hn : HasDiamCover r (Icc a b) n) : b - a ≤ (n : ℝ) * r := by
  rcases hn with ⟨U, hU_cov, hU_diam⟩
  by_contra! hlt
  rcases n.eq_zero_or_pos with rfl | hn_pos
  · exact Fin.elim0 (mem_iUnion.mp (hU_cov (left_mem_Icc.mpr hab.le))).choose
  · have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let δ : ℝ := (b - a) / n
    have hδ_gt : r < δ := (lt_div_iff₀ hn_real).mpr (by linarith)
    have hδ_pos : 0 < δ := hr.trans hδ_gt
    let f : Fin (n + 1) → ℝ := fun j ↦ a + (j.val : ℝ) * δ
    have hf_mem : ∀ j, f j ∈ ⋃ i, U i := fun j ↦ hU_cov <| by
      have hj_le : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
      refine ⟨by dsimp [f]; linarith [mul_nonneg (Nat.cast_nonneg j.val) hδ_pos.le], ?_⟩
      calc a + (j.val : ℝ) * δ ≤ a + (n : ℝ) * δ := by gcongr
        _ = b := by dsimp [δ]; field_simp [hn_real.ne']; ring
    choose g hg using fun j ↦ mem_iUnion.mp (hf_mem j)
    obtain ⟨j₁, j₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have hdist_le : dist (f j₁) (f j₂) ≤ r :=
      (dist_le_diam_of_mem (hU_diam (g j₁)).1 (hg j₁) (hgeq ▸ hg j₂)).trans (hU_diam (g j₁)).2
    have hij_int : (1 : ℤ) ≤ |(j₁.val : ℤ) - (j₂.val : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hne (Fin.ext (Int.ofNat.inj h)))
    have hij_ge : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by exact_mod_cast hij_int
    have hdist_ge : δ ≤ dist (f j₁) (f j₂) := by
      dsimp [f]
      rw [Real.dist_eq, show a + (j₁.val : ℝ) * δ - (a + (j₂.val : ℝ) * δ) =
        ((j₁.val : ℝ) - (j₂.val : ℝ)) * δ by ring, abs_mul, abs_of_pos hδ_pos]
      nlinarith
    linarith

/-- For all `a, b : ℝ`, the extended upper box-counting dimension of `Set.Icc a b` is at most
`1`. -/
theorem eUpperBoxDim_Icc_le_one (a b : ℝ) : eUpperBoxDim (Icc a b) ≤ 1 := by
  rw [show (1 : EReal) = ((1 : ℝ) : EReal) from EReal.coe_one.symm]
  refine eUpperBoxDim_le_of_hasDiamCover_rpow (C := max (b - a) 0 + 1)
    (by positivity) zero_le_one zero_lt_one fun r hr0 hr1 ↦ ⟨⌊(b - a) / r⌋₊ + 1,
      hasDiamCover_Icc_of_pos a b hr0, ?_⟩
  push_cast; rw [Real.rpow_neg_one]
  have hfl : (⌊(b - a) / r⌋₊ : ℝ) ≤ max (b - a) 0 / r := by
    rcases le_or_gt (b - a) 0 with hnp | hp
    · rw [Nat.floor_eq_zero.mpr (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hnp hr0.le)
        zero_lt_one), Nat.cast_zero]
      exact div_nonneg (le_max_right _ _) hr0.le
    · rw [max_eq_left hp.le]; exact Nat.floor_le (div_nonneg hp.le hr0.le)
  have hr_inv : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr1.le
  calc (⌊(b - a) / r⌋₊ : ℝ) + 1
    _ ≤ max (b - a) 0 * r⁻¹ + 1 := by simpa [div_eq_mul_inv] using add_le_add_right hfl 1
    _ ≤ (max (b - a) 0 + 1) * r⁻¹ := by linarith

/-- Every closed interval `Set.Icc a b ⊆ ℝ` has finite upper box-counting dimension. -/
theorem hasFiniteUpperBoxDim_Icc (a b : ℝ) : HasFiniteUpperBoxDim (Icc a b) :=
  ⟨isCompact_Icc.totallyBounded, (eUpperBoxDim_Icc_le_one a b).trans_lt (EReal.coe_lt_top 1)⟩

/-- For all `a, b : ℝ`, the upper box-counting dimension of `Set.Icc a b` is at most `1`. -/
theorem realUpperBoxDim_Icc_le_one (a b : ℝ) : realUpperBoxDim (Icc a b) ≤ 1 :=
  (EReal.toReal_le_toReal (eUpperBoxDim_Icc_le_one a b)
    (eUpperBoxDim_ne_bot _) (EReal.coe_one ▸ EReal.coe_ne_top 1)).trans_eq EReal.toReal_one

/-- Exact extended upper box-counting dimension `eUpperBoxDim (Set.Icc a b) = 1` for every
nondegenerate compact interval `a < b` in `ℝ`. -/
theorem eUpperBoxDim_Icc {a b : ℝ} (hab : a < b) : eUpperBoxDim (Icc a b) = 1 := by
  refine le_antisymm (eUpperBoxDim_Icc_le_one a b) ?_
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [show (1 : EReal) = ((1 : ℝ) : EReal) from EReal.coe_one.symm,
    ← (tendsto_add_div_neg_log 1 (Real.log (b - a))).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hnlog_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr.1 hr.2)
  have hex : (Set.Nonempty {n : ℕ | HasDiamCover r (Icc a b) n}) :=
    ⟨_, hasDiamCover_Icc_of_pos a b hr.1⟩
  have h_lb : (b - a) / r ≤ diamCoveringNumber r (Icc a b) :=
    (div_le_iff₀ hr.1).mpr (sub_le_mul_of_hasDiamCover_Icc hab hr.1 (Nat.sInf_mem hex))
  have hlog_ge : Real.log (b - a) - Real.log r ≤ Real.log (diamCoveringNumber r (Icc a b)) :=
    Real.log_div hba_pos.ne' hr.1.ne' ▸ Real.log_le_log (div_pos hba_pos hr.1) h_lb
  rw [boxDimScaleRatio_apply]
  refine EReal.coe_le_coe_iff.mpr ((le_div_iff₀ hnlog_pos).mpr ?_)
  calc (1 + Real.log (b - a) / -Real.log r) * -Real.log r
    _ = -Real.log r + Real.log (b - a) / (-Real.log r) * (-Real.log r) := by ring
    _ = Real.log (b - a) - Real.log r := by rw [div_mul_cancel₀ _ hnlog_pos.ne']; ring
    _ ≤ Real.log (diamCoveringNumber r (Icc a b)) := hlog_ge

/-- Exact upper box-counting dimension `realUpperBoxDim (Set.Icc a b) = 1` for every nondegenerate
compact interval `a < b` in `ℝ`. -/
theorem realUpperBoxDim_Icc {a b : ℝ} (hab : a < b) : realUpperBoxDim (Icc a b) = 1 := by
  rw [realUpperBoxDim_def, eUpperBoxDim_Icc hab, EReal.toReal_one]

/-- Concrete negative witness for `Metric.HasDiamCover`: the closed interval `[0, 2] ⊆ ℝ`
cannot be covered by a single bounded set of diameter at most `1`. -/
theorem not_hasDiamCover_Icc_zero_two_one : ¬ HasDiamCover (1 : ℝ) (Icc (0 : ℝ) 2) 1 :=
  not_hasDiamCover_one_of_lt_dist (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num)) (by rw [Real.dist_eq]; norm_num)

/-- Infinite-dimensional non-tautology witness: on `ℓ^∞(ℕ, ℝ)`, the closed unit ball does not have
finite upper box-counting dimension (`¬ HasFiniteUpperBoxDim (closedBall 0 1)`). -/
theorem not_hasFiniteUpperBoxDim_closedBall_lp_top :
    ¬ HasFiniteUpperBoxDim (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1) := fun hdim ↦ by
  rcases Metric.totallyBounded_iff.mp hdim.totallyBounded (1 / 2) (by norm_num) with ⟨t, htf, hcov⟩
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ n 1
  have he_mem : ∀ n, e n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) 1 := fun n ↦ by
    rw [mem_closedBall_zero_iff, lp.norm_single ENNReal.zero_lt_top]; simp
  choose c hc_mem hc_ball using fun n ↦ mem_iUnion₂.mp (hcov (he_mem n))
  obtain ⟨k₁, k₂, hne, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (htf.toFinset.card + 1) ↦ (⟨c k.val, htf.mem_toFinset.mpr (hc_mem k.val)⟩ :
      htf.toFinset)) (by simp)
  have hc12 : c k₁.val = c k₂.val := congr_arg Subtype.val hceq
  have hdist_ge : (1 : ℝ) ≤ dist (e k₁.val) (e k₂.val) := by
    rw [dist_eq_norm]
    simpa [e, lp.single_apply, show k₁.val ≠ k₂.val from fun h ↦ hne (Fin.ext h)] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (e k₁.val - e k₂.val) k₁.val
  linarith [dist_triangle_right (e k₁.val) (e k₂.val) (c k₁.val),
    mem_ball.mp (hc_ball k₁.val), hc12 ▸ mem_ball.mp (hc_ball k₂.val)]

end ExamplesAndWitnesses

end Metric
