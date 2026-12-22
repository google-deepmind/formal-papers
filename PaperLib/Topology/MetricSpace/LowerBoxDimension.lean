module

public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lower Box-Counting Dimension, Hausdorff Comparison, and Logarithmic Asymptotics

This module formalizes lower box scaling (`Metric.HasLowerBoxScaling`) and lower box-counting
(lower Minkowski--Bouligand) dimension (`Metric.lowerBoxDim`) for subsets of arbitrary pseudometric
spaces, together with the Hausdorff--lower-box--upper-box dimension hierarchy, logarithmic
`liminf`/`limsup` characterizations of both lower and upper box-counting dimensions, and geometric
discretization along exponential scales $r^n$.

Formulating lower box-counting dimension via power-law internal covering exponents along
arbitrarily small scales coupled with explicit metric boundedness (`Bornology.IsBounded`) mirrors
`Metric.HasBoxScaling` and `Metric.upperBoxDim`, avoiding division singularities at empty,
singleton, and unbounded sets while matching classical small-scale covering asymptotics.

## Main declarations

- `Metric.HasLowerBoxScaling`, `Metric.lowerBoxDim`: $(C, s)$-lower box scaling and lower
  box-counting dimension in $[0, \infty]$ defined via `Bornology.IsBounded` and
  `Metric.coveringNumber`.
- `Metric.hasLowerBoxScaling_def`, `Metric.hasLowerBoxScaling_iff`, `Metric.lowerBoxDim_def`,
  `Metric.lowerBoxDim_le_of_hasLowerBoxScaling`,
  `Metric.exists_hasLowerBoxScaling_of_lowerBoxDim_lt`, `Metric.HasLowerBoxScaling.mono_const`,
  `Metric.HasBoxScaling.hasLowerBoxScaling`, `Metric.lowerBoxDim_le_upperBoxDim`: foundational API,
  infimum characterizations, and comparison $\underline{\dim}_{\mathrm{B}}(A) \le
  \overline{\dim}_{\mathrm{B}}(A)$.
- `Metric.HasLowerBoxScaling.mono_set`, `Metric.lowerBoxDim_mono`,
  `Set.Finite.lowerBoxDim_eq_zero`, `Metric.lowerBoxDim_empty`, `Metric.lowerBoxDim_singleton`,
  `Metric.lowerBoxDim_eq_top_of_not_isBounded`, `Metric.HasLowerBoxScaling.closure`,
  `Metric.lowerBoxDim_closure`, `BiLipschitzOnWith.lowerBoxDim_image`: subset monotonicity,
  finite-set vanishing, unbounded behavior, closure invariance, and unconditional bi-Lipschitz
  invariance on subsets.
- `Metric.dimH_le_lowerBoxDim`: Hausdorff dimension comparison
  $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{B}}(A)$ in any metric space.
- `Metric.lowerBoxDim_le_liminf_log_div_neg_log`, `Metric.liminf_log_div_neg_log_le_lowerBoxDim`,
  `Metric.lowerBoxDim_eq_liminf_log_div_neg_log`, `Metric.upperBoxDim_le_limsup_log_div_neg_log`,
  `Metric.limsup_log_div_neg_log_le_upperBoxDim`, `Metric.upperBoxDim_eq_limsup_log_div_neg_log`:
  logarithmic `liminf` and `limsup` characterizations in $[0, \infty]$ for any counting function
  sandwiched between covering and packing numbers at rescaled radii.
- `Metric.liminf_log_div_neg_log_eq_liminf_pow`, `Metric.limsup_log_div_neg_log_eq_limsup_pow`:
  geometric discretization of the logarithmic `liminf` and `limsup` along scales $r^n$
  ($0 < r < 1$) for antitone counting functions.
- `Metric.lowerBoxDim_Icc_zero_one`, `Metric.exists_hasLowerBoxScaling`,
  `Metric.exists_not_hasLowerBoxScaling`: exact evaluation $\underline{\dim}_{\mathrm{B}}([0, 1])
  = 1$ and non-vacuity / non-tautology witnesses on $\mathbb{R}$.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Definitions and Infimum Characterizations -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ of a pseudometric space satisfies $(C, s)$-lower box scaling
($C, s \in \mathbb{R}_{\ge 0}$) if $A$ is bounded and for every threshold $\delta > 0$ there exists
a scale $\varepsilon \in (0, \delta]$ whose internal $\varepsilon$-covering number satisfies
$N_\varepsilon(A) \le C \cdot \varepsilon^{-s}$ in $[0, \infty]$. -/
def HasLowerBoxScaling (C s : ℝ≥0) (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ ⦃δ : ℝ≥0⦄, 0 < δ →
    ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ δ ∧ (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))

/-- The lower box-counting (lower Minkowski--Bouligand) dimension
$\underline{\dim}_{\mathrm{B}}(A) \in [0, \infty]$ of a subset $A \subseteq X$ is the infimum of
exponents $s \in \mathbb{R}_{\ge 0}$ for which $A$ satisfies $(C, s)$-lower box scaling for some
$C \in \mathbb{R}_{\ge 0}$. -/
noncomputable def lowerBoxDim (A : Set X) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasLowerBoxScaling C s A), (s : ℝ≥0∞)

section BasicAPI

variable {C C' s : ℝ≥0} {A : Set X}

/-- Definitional unfolding of `Metric.HasLowerBoxScaling`. -/
theorem hasLowerBoxScaling_def :
    HasLowerBoxScaling C s A =
      (Bornology.IsBounded A ∧ ∀ ⦃δ : ℝ≥0⦄, 0 < δ →
        ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ δ ∧ (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))) :=
  rfl

/-- Logical characterization of `Metric.HasLowerBoxScaling`. -/
@[simp, grind =]
theorem hasLowerBoxScaling_iff :
    HasLowerBoxScaling C s A ↔
      Bornology.IsBounded A ∧ ∀ ⦃δ : ℝ≥0⦄, 0 < δ →
        ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ δ ∧ (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
  Iff.rfl

/-- Definitional unfolding of `Metric.lowerBoxDim`. -/
theorem lowerBoxDim_def (A : Set X) :
    lowerBoxDim A = ⨅ (s : ℝ≥0) (_ : ∃ C : ℝ≥0, HasLowerBoxScaling C s A), (s : ℝ≥0∞) :=
  rfl

/-- If $A$ satisfies $(C, s)$-lower box scaling, then $\underline{\dim}_{\mathrm{B}}(A) \le s$. -/
theorem lowerBoxDim_le_of_hasLowerBoxScaling (h : HasLowerBoxScaling C s A) : lowerBoxDim A ≤ s :=
  iInf₂_le s ⟨C, h⟩

/-- If $\underline{\dim}_{\mathrm{B}}(A) < t$, there exist $s, C \in \mathbb{R}_{\ge 0}$ with
$(s : \mathbb{R}_{\ge 0\infty}) < t$ such that $A$ satisfies $(C, s)$-lower box scaling. -/
theorem exists_hasLowerBoxScaling_of_lowerBoxDim_lt {t : ℝ≥0∞} (ht : lowerBoxDim A < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ ∃ C : ℝ≥0, HasLowerBoxScaling C s A := by
  simp only [lowerBoxDim, iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hCs, hst⟩; exact ⟨s, hst, hCs⟩

/-- Increasing the prefactor $C$ preserves `Metric.HasLowerBoxScaling`. -/
theorem HasLowerBoxScaling.mono_const (h : HasLowerBoxScaling C s A) (hC : C ≤ C') :
    HasLowerBoxScaling C' s A :=
  ⟨h.1, fun _ hδ ↦ let ⟨ε, hε0, hεδ, hcov⟩ := h.2 hδ
    ⟨ε, hε0, hεδ, hcov.trans (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hC zero_le))⟩⟩

/-- Uniform $(C, s)$-box scaling implies $(C, s)$-lower box scaling. -/
theorem HasBoxScaling.hasLowerBoxScaling (h : HasBoxScaling C s A) : HasLowerBoxScaling C s A :=
  ⟨h.1, fun δ hδ ↦ ⟨min δ 1, lt_min hδ zero_lt_one, min_le_left δ 1,
    h.2 (lt_min hδ zero_lt_one) (min_le_right δ 1)⟩⟩

/-- Lower box-counting dimension is bounded above by upper box-counting dimension:
$\underline{\dim}_{\mathrm{B}}(A) \le \overline{\dim}_{\mathrm{B}}(A)$. -/
theorem lowerBoxDim_le_upperBoxDim (A : Set X) : lowerBoxDim A ≤ upperBoxDim A :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling hC.hasLowerBoxScaling

end BasicAPI

end Definitions

/-! ### Monotonicity, Finite Sets, Unbounded Sets, and Closure Invariance -/

section MonotonicityAndClosure

variable {X : Type*} [PseudoMetricSpace X] {A B : Set X} {C s : ℝ≥0}

/-- Scale-rescaling identity in $\mathbb{R}_{\ge 0}$:
$C (\varepsilon')^{-s} = (k^s C) (k \varepsilon')^{-s}$ for $k > 0$. -/
private lemma nnreal_mul_inv_rpow_cancel {C k ε' s : ℝ≥0} (hk : 0 < k) :
    C * ε'⁻¹ ^ (s : ℝ) = (k ^ (s : ℝ) * C) * (k * ε')⁻¹ ^ (s : ℝ) := by
  rw [mul_inv, NNReal.mul_rpow, NNReal.inv_rpow, NNReal.inv_rpow]
  calc
    C * (ε' ^ (s : ℝ))⁻¹ = 1 * (C * (ε' ^ (s : ℝ))⁻¹) := (one_mul _).symm
    _ = (k ^ (s : ℝ) * (k ^ (s : ℝ))⁻¹) * (C * (ε' ^ (s : ℝ))⁻¹) := by
      rw [mul_inv_cancel₀ (NNReal.rpow_pos hk).ne']
    _ = (k ^ (s : ℝ) * C) * ((k ^ (s : ℝ))⁻¹ * (ε' ^ (s : ℝ))⁻¹) := by ring

/-- Generic transfer of lower box scaling across any covering-number comparison of the form
$N_{k \varepsilon'}(A') \le N_{\varepsilon'}(B')$ with $k > 0$. -/
private lemma hasLowerBoxScaling_of_coveringNumber_le {Y : Type*} [PseudoMetricSpace Y]
    {A' : Set Y} {B' : Set X} {k : ℝ≥0} (hk : 0 < k) (hA'_bdd : Bornology.IsBounded A')
    (hB : HasLowerBoxScaling C s B')
    (hcov : ∀ ε' : ℝ≥0, 0 < ε' → coveringNumber (k * ε') A' ≤ coveringNumber ε' B') :
    HasLowerBoxScaling (k ^ (s : ℝ) * C) s A' := by
  refine ⟨hA'_bdd, fun δ hδ ↦ ?_⟩
  obtain ⟨ε', hε'0, hε'δ, hcov'⟩ := hB.2 (div_pos hδ hk)
  exact ⟨k * ε', mul_pos hk hε'0,
    (mul_le_mul_of_nonneg_left hε'δ zero_le).trans_eq (mul_div_cancel₀ δ hk.ne'),
    (ENat.toENNReal_mono (hcov ε' hε'0)).trans
      (hcov'.trans_eq (congrArg ENNReal.ofNNReal (nnreal_mul_inv_rpow_cancel hk)))⟩

/-- Subset transfer of lower box scaling: if $A \subseteq B$ and $B$ satisfies $(C, s)$-lower box
scaling, then $A$ satisfies $(2^s C, s)$-lower box scaling. -/
theorem HasLowerBoxScaling.mono_set (h : HasLowerBoxScaling C s B) (hAB : A ⊆ B) :
    HasLowerBoxScaling (2 ^ (s : ℝ) * C) s A :=
  hasLowerBoxScaling_of_coveringNumber_le two_pos (h.1.subset hAB) h fun ε' _ ↦ by
    simpa only [mul_div_cancel_left₀ ε' (by norm_num : (2 : ℝ≥0) ≠ 0)] using
      coveringNumber_subset_le (ε := 2 * ε') hAB

/-- Subset monotonicity of lower box-counting dimension:
$A \subseteq B \implies \underline{\dim}_{\mathrm{B}}(A) \le \underline{\dim}_{\mathrm{B}}(B)$. -/
@[gcongr]
theorem lowerBoxDim_mono (hAB : A ⊆ B) : lowerBoxDim A ≤ lowerBoxDim B :=
  le_iInf₂ fun _ ⟨_, hC⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling (hC.mono_set hAB)

/-- Every finite subset $A \subseteq X$ has lower box-counting dimension $0$. -/
theorem _root_.Set.Finite.lowerBoxDim_eq_zero (hA : A.Finite) : lowerBoxDim A = 0 :=
  le_antisymm ((lowerBoxDim_le_upperBoxDim A).trans_eq hA.upperBoxDim_eq_zero) zero_le

/-- The empty set has lower box-counting dimension $0$. -/
@[simp]
theorem lowerBoxDim_empty : lowerBoxDim (∅ : Set X) = 0 := finite_empty.lowerBoxDim_eq_zero

/-- Every singleton has lower box-counting dimension $0$. -/
@[simp]
theorem lowerBoxDim_singleton (x : X) : lowerBoxDim ({x} : Set X) = 0 :=
  (finite_singleton x).lowerBoxDim_eq_zero

/-- Any unbounded subset $A \subseteq X$ has $\underline{\dim}_{\mathrm{B}}(A) = \infty$. -/
theorem lowerBoxDim_eq_top_of_not_isBounded (hA : ¬ Bornology.IsBounded A) :
    lowerBoxDim A = ⊤ := by
  simp only [lowerBoxDim, iInf_eq_top]
  rintro s ⟨C, hC⟩; exact (hA hC.1).elim

/-- If $A$ satisfies $(C, s)$-lower box scaling, then $\overline{A}$ satisfies $(3^s C, s)$-lower
box scaling. -/
theorem HasLowerBoxScaling.closure (h : HasLowerBoxScaling C s A) :
    HasLowerBoxScaling (3 ^ (s : ℝ) * C) s (_root_.closure A) :=
  hasLowerBoxScaling_of_coveringNumber_le (by norm_num : (0 : ℝ≥0) < 3) h.1.closure h
    fun ε' hε'0 ↦ le_iInf₂ fun D hDA ↦ le_iInf fun hD_cov ↦ by
      have hcov_cl : IsCover (3 * ε') (_root_.closure A) D := by
        rw [isCover_iff_subset_iUnion_closedBall] at hD_cov ⊢
        intro z hz
        obtain ⟨a, haA, hza⟩ := Metric.mem_closure_iff.mp hz (ε' : ℝ) hε'0
        rcases mem_iUnion₂.mp (hD_cov haA) with ⟨y, hyD, hay⟩
        refine mem_iUnion₂.mpr ⟨y, hyD, ?_⟩
        rw [mem_closedBall] at hay ⊢; rw [NNReal.coe_mul, NNReal.coe_ofNat]
        have hε'pos : (0 : ℝ) < ε' := hε'0; linarith [dist_triangle z a y]
      exact hcov_cl.coveringNumber_le_encard (hDA.trans subset_closure)

/-- Closure invariance of lower box-counting dimension:
$\underline{\dim}_{\mathrm{B}}(\overline{A}) = \underline{\dim}_{\mathrm{B}}(A)$. -/
@[simp]
theorem lowerBoxDim_closure (A : Set X) : lowerBoxDim (_root_.closure A) = lowerBoxDim A :=
  le_antisymm (le_iInf₂ fun _ ⟨_, hC⟩ ↦ lowerBoxDim_le_of_hasLowerBoxScaling hC.closure)
    (lowerBoxDim_mono subset_closure)

end MonotonicityAndClosure

/-! ### Bi-Lipschitz Invariance -/

section BiLipschitzInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Zero-pseudodiameter collapse for lower box-counting dimension. -/
private lemma lowerBoxDim_eq_zero_of_forall_dist_eq_zero {Z : Type*} [PseudoMetricSpace Z]
    {S : Set Z} (h0 : ∀ x ∈ S, ∀ y ∈ S, dist x y = 0) : lowerBoxDim S = 0 := by
  refine le_antisymm ?_ zero_le
  suffices hB : HasLowerBoxScaling 1 0 S by
    simpa only [ENNReal.coe_zero] using lowerBoxDim_le_of_hasLowerBoxScaling hB
  refine ⟨Metric.isBounded_iff.mpr ⟨0, fun x hx y hy ↦ (h0 x hx y hy).le⟩,
    fun δ hδ ↦ ⟨δ, hδ, le_rfl, ?_⟩⟩
  have hed : ediam S ≤ δ :=
    (ediam_le fun a ha b hb ↦ by rw [edist_dist, h0 a ha b hb, ENNReal.ofReal_zero]).trans zero_le
  simpa using ENat.toENNReal_mono (coveringNumber_le_one_of_ediam_le hed)

/-- Boundedness preservation on subsets under $(K_1, K_2)$-bi-Lipschitz maps. -/
private lemma isBounded_image_iff_of_biLipschitzOnWith {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) : Bornology.IsBounded (f '' A) ↔ Bornology.IsBounded A := by
  have hdist := biLipschitzOnWith_iff_dist.mp hf
  rw [Metric.isBounded_iff, Metric.isBounded_iff]
  refine ⟨fun ⟨D, hD⟩ ↦ ⟨K₁ * max D 0, fun x hx y hy ↦ (hdist x hx y hy).1.trans
      (mul_le_mul_of_nonneg_left ((hD (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans
        (le_max_left D 0)) K₁.coe_nonneg)⟩,
    fun ⟨D, hD⟩ ↦ ⟨K₂ * max D 0, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hdist x hx y hy).2.trans
    (mul_le_mul_of_nonneg_left ((hD hx hy).trans (le_max_left D 0)) K₂.coe_nonneg)

/-- Bi-Lipschitz invariance of lower box-counting dimension on subsets: for any
$K_1, K_2 \in \mathbb{R}_{\ge 0}$ and any map $f : X \to Y$ that is $(K_1, K_2)$-bi-Lipschitz on
$A$, $\underline{\dim}_{\mathrm{B}}(f(A)) = \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem _root_.BiLipschitzOnWith.lowerBoxDim_image {K₁ K₂ : ℝ≥0} {f : X → Y} {A : Set X}
    (hf : BiLipschitzOnWith K₁ K₂ f A) :
    lowerBoxDim (f '' A) = lowerBoxDim A := by
  by_cases hK0 : K₁ = 0 ∨ K₂ = 0
  · obtain ⟨hfA0, hA0⟩ := forall_dist_eq_zero_of_biLipschitzOnWith_zero hf hK0
    rw [lowerBoxDim_eq_zero_of_forall_dist_eq_zero hfA0,
      lowerBoxDim_eq_zero_of_forall_dist_eq_zero hA0]
  · push Not at hK0
    have hK₁_pos : 0 < K₁ := pos_iff_ne_zero.mpr hK0.1
    have hK₂_pos : 0 < K₂ := pos_iff_ne_zero.mpr hK0.2
    by_cases hA_bdd : Bornology.IsBounded A
    · have hfA_bdd : Bornology.IsBounded (f '' A) :=
        (isBounded_image_iff_of_biLipschitzOnWith hf).mpr hA_bdd
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun s ⟨C, hC⟩ ↦
          lowerBoxDim_le_of_hasLowerBoxScaling (C := K₂ ^ (s : ℝ) * C) ?_
        exact hasLowerBoxScaling_of_coveringNumber_le hK₂_pos hfA_bdd hC fun _ _ ↦
          coveringNumber_image_le_of_lipschitzOnWith hf.lipschitzOnWith
      · refine le_iInf₂ fun s ⟨C, hC⟩ ↦
          lowerBoxDim_le_of_hasLowerBoxScaling (C := K₁ ^ (s : ℝ) * C) ?_
        exact hasLowerBoxScaling_of_coveringNumber_le hK₁_pos hA_bdd hC fun _ _ ↦
          coveringNumber_le_image_of_antilipschitzOnWith hf.antilipschitzOnWith
    · have hfA_unbdd : ¬ Bornology.IsBounded (f '' A) :=
        mt (isBounded_image_iff_of_biLipschitzOnWith hf).mp hA_bdd
      rw [lowerBoxDim_eq_top_of_not_isBounded hfA_unbdd,
        lowerBoxDim_eq_top_of_not_isBounded hA_bdd]

end BiLipschitzInvariance

/-! ### Hausdorff Dimension Comparison -/

section HausdorffComparison

variable {X : Type*} [MetricSpace X]

/-- In a metric space, the extended diameter of a closed ball of nonnegative radius $\varepsilon$ is
at most $2 \varepsilon$. -/
private lemma ediam_closedBall_le_two_mul (x : X) (ε : ℝ≥0) :
    ediam (closedBall x (ε : ℝ)) ≤ 2 * (ε : ℝ≥0∞) := by
  refine ediam_le fun a ha b hb ↦ ?_
  rw [mem_closedBall] at ha hb
  calc
    edist a b ≤ edist a x + edist x b := edist_triangle a x b
    _ = ENNReal.ofReal (dist a x) + ENNReal.ofReal (dist b x) := by
      rw [edist_dist, edist_dist, dist_comm x b]
    _ ≤ ENNReal.ofReal (ε : ℝ) + ENNReal.ofReal (ε : ℝ) :=
      add_le_add (ENNReal.ofReal_le_ofReal ha) (ENNReal.ofReal_le_ofReal hb)
    _ = 2 * (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal, two_mul]

/-- The Hausdorff dimension of any subset $A \subseteq X$ of a metric space is bounded above by its
lower box-counting dimension: $\dim_{\mathrm{H}}(A) \le \underline{\dim}_{\mathrm{B}}(A)$. -/
theorem dimH_le_lowerBoxDim (A : Set X) : dimH A ≤ lowerBoxDim A := by
  borelize X
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ dimH_le fun d' hd' ↦ ?_
  by_contra! hs_lt
  have hdiff_pos : 0 < (d' : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hs_lt)
  choose ε hε_pos hε_le hε_cov using
    fun n : ℕ ↦ hC.2 (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  have hcov_ne_top : ∀ n : ℕ, coveringNumber (ε n) A ≠ ⊤ := fun n htop ↦
    (lt_of_le_of_lt (htop ▸ hε_cov n) ENNReal.coe_lt_top).false
  let F : ℕ → Finset X := fun n ↦ (finite_minimalCover (ε := ε n) (A := A)).toFinset
  let ι : ℕ → Type _ := fun n ↦ {x : X // x ∈ F n}
  let t : ∀ n : ℕ, ι n → Set X := fun n i ↦ closedBall i.val (ε n : ℝ)
  let r : ℕ → ℝ≥0∞ := fun n ↦ 2 * (ε n : ℝ≥0∞)
  have hε_real_tendsto : Tendsto (fun n : ℕ ↦ (ε n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (ε n).coe_nonneg) (fun n ↦ by simpa using NNReal.coe_le_coe.mpr (hε_le n))
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hε_enn : Tendsto (fun n : ℕ ↦ (ε n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hε_real_tendsto
    simpa only [r, mul_zero] using ENNReal.Tendsto.const_mul hε_enn (Or.inr ENNReal.ofNat_ne_top)
  have hmeas_le : μH[(d' : ℝ)] A ≤ liminf (fun n ↦ ∑ i : ι n, ediam (t n i) ^ (d' : ℝ)) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum (d' : ℝ) A r hr_tendsto t
      (Eventually.of_forall fun n i ↦ ediam_closedBall_le_two_mul i.val (ε n))
      (Eventually.of_forall fun n a ha ↦ by
        rcases mem_iUnion₂.mp
          (isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover (hcov_ne_top n)) ha)
          with ⟨x, hx, hax⟩
        exact mem_iUnion.mpr ⟨⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩, hax⟩)
  let bound : ℕ → ℝ≥0∞ :=
    fun n ↦ ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (d' : ℝ) * (ε n : ℝ) ^ ((d' : ℝ) - (s : ℝ)))
  have hsum_le : ∀ n : ℕ, (∑ i : ι n, ediam (t n i) ^ (d' : ℝ)) ≤ bound n := fun n ↦ by
    have hcard_eq : ((F n).card : ℝ≥0∞) = (coveringNumber (ε n) A : ℝ≥0∞) := by
      have henc : ((F n).card : ℕ∞) = (minimalCover (ε n) A).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [← encard_minimalCover (hcov_ne_top n), ← henc]; simp
    have hε_pos_real : (0 : ℝ) < ε n := hε_pos n
    have hmul_eq : ((C * (ε n)⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) * (r n) ^ (d' : ℝ) = bound n := by
      have hr_eq : (r n) ^ (d' : ℝ) = ENNReal.ofReal ((2 * (ε n : ℝ)) ^ (d' : ℝ)) := by
        dsimp only [r]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (ε n).coe_nonneg) d'.coe_nonneg]
      rw [hr_eq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
      congr 1; push_cast
      rw [Real.mul_rpow zero_le_two hε_pos_real.le, Real.inv_rpow hε_pos_real.le]
      calc
        _ = (C : ℝ) * (2 : ℝ) ^ (d' : ℝ) * ((ε n : ℝ) ^ (d' : ℝ) / (ε n : ℝ) ^ (s : ℝ)) := by ring
        _ = (C : ℝ) * (2 : ℝ) ^ (d' : ℝ) * (ε n : ℝ) ^ ((d' : ℝ) - (s : ℝ)) := by
          rw [Real.rpow_sub hε_pos_real]
    calc
      ∑ i : ι n, ediam (t n i) ^ (d' : ℝ) ≤ ∑ _i : ι n, (r n) ^ (d' : ℝ) :=
        Finset.sum_le_sum fun i _ ↦
          ENNReal.rpow_le_rpow (ediam_closedBall_le_two_mul i.val (ε n)) d'.coe_nonneg
      _ = ((F n).card : ℝ≥0∞) * (r n) ^ (d' : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = (coveringNumber (ε n) A : ℝ≥0∞) * (r n) ^ (d' : ℝ) := by rw [hcard_eq]
      _ ≤ ↑(C * (ε n)⁻¹ ^ (s : ℝ)) * (r n) ^ (d' : ℝ) :=
        mul_le_mul_of_nonneg_right (hε_cov n) zero_le
      _ = bound n := hmul_eq
  have hbound_tendsto : Tendsto bound atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (ε n : ℝ) ^ ((d' : ℝ) - (s : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hdiff_pos.ne'] using
        (Real.continuousAt_rpow_const 0 ((d' : ℝ) - (s : ℝ)) (Or.inr hdiff_pos.le)).tendsto.comp
          hε_real_tendsto
    have hreal :
        Tendsto (fun n : ℕ ↦ (C : ℝ) * (2 : ℝ) ^ (d' : ℝ) * (ε n : ℝ) ^ ((d' : ℝ) - (s : ℝ)))
          atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul ((C : ℝ) * (2 : ℝ) ^ (d' : ℝ))
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hzero : μH[(d' : ℝ)] A = 0 :=
    le_antisymm (hmeas_le.trans
      ((liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq hbound_tendsto.liminf_eq)) zero_le
  rw [hd'] at hzero
  exact ENNReal.top_ne_zero hzero

end HausdorffComparison

/-! ### Logarithmic Liminf and Limsup Characterizations -/

section LogarithmicAsymptotics

variable {X : Type*} [PseudoMetricSpace X]

/-- Pointwise conversion from a logarithmic upper bound $\log N / (-\log \rho) < s$ (for
$0 < \rho < 1$) to a power-law covering bound $N \le c^s \varepsilon^{-s}$ at
$\varepsilon = c \rho$. -/
private lemma natCast_le_rpow_of_ofReal_log_div_lt {N : ℕ} {ρ c : ℝ} {s : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hlt : ENNReal.ofReal (Real.log (N : ℝ) / (-Real.log ρ)) < (s : ℝ≥0∞)) :
    (N : ℝ≥0∞) ≤ ↑(Real.toNNReal (c ^ (s : ℝ)) * (Real.toNNReal (c * ρ))⁻¹ ^ (s : ℝ)) := by
  have hneg_log_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  have hdiv_lt : Real.log (N : ℝ) / (-Real.log ρ) < (s : ℝ) := by
    by_contra! hge
    exact hlt.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hge)
  have hN_real : (N : ℝ) ≤ c ^ (s : ℝ) * (c * ρ)⁻¹ ^ (s : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [Nat.cast_zero]; positivity
    · have hexp : (N : ℝ) < Real.exp ((s : ℝ) * (-Real.log ρ)) := by
        rw [← Real.exp_log (Nat.cast_pos.mpr hNpos)]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hneg_log_pos).mp hdiv_lt)
      have hrpow_eq : Real.exp ((s : ℝ) * (-Real.log ρ)) = c ^ (s : ℝ) * (c * ρ)⁻¹ ^ (s : ℝ) := by
        rw [mul_comm, ← Real.log_inv, ← Real.rpow_def_of_pos (inv_pos.mpr hρ0), mul_inv,
          Real.mul_rpow (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hρ0.le), Real.inv_rpow hc.le,
          ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
      exact hexp.le.trans_eq hrpow_eq
  rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hc.le _), Real.coe_toNNReal _ (mul_pos hc hρ0).le]
  exact hN_real

/-- Pointwise conversion from a packing-number bound $N \le P_{2\varepsilon}(A)$ and covering
scaling $N_\varepsilon(A) \le C \varepsilon^{-s}$ at $c \rho = 2 \varepsilon$ to the logarithmic
bound $\log N / (-\log \rho) \le t$ for $t > s$ and sufficiently small $\rho$. -/
private lemma ofReal_log_div_le_of_le_packingNumber {A : Set X} {N : ℕ} {ρ c t : ℝ} {C s ε : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c) (hε0 : 0 < ε) (hst : (s : ℝ) < t)
    (hcρ : Real.toNNReal (c * ρ) = 2 * ε)
    (hρ_exp : ρ ≤ Real.exp (-((max (Real.log ((C : ℝ) * (2 / c) ^ (s : ℝ))) 0 + 1) / (t - s))))
    (hN : (N : ℕ∞) ≤ packingNumber (Real.toNNReal (c * ρ)) A)
    (hcov : (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ))) :
    ENNReal.ofReal (Real.log (N : ℝ) / (-Real.log ρ)) ≤ ENNReal.ofReal t := by
  let K : ℝ := (C : ℝ) * (2 / c) ^ (s : ℝ)
  have hN_le_cov : (N : ℕ∞) ≤ coveringNumber ε A := calc
    _ ≤ packingNumber (2 * ε) A := hcρ ▸ hN
    _ ≤ externalCoveringNumber ε A := packingNumber_two_mul_le_externalCoveringNumber ε A
    _ ≤ coveringNumber ε A := externalCoveringNumber_le_coveringNumber ε A
  have hN_enn : (N : ℝ≥0∞) ≤ ↑(C * ε⁻¹ ^ (s : ℝ)) :=
    (by simpa using ENat.toENNReal_mono hN_le_cov : (N : ℝ≥0∞) ≤ _).trans hcov
  have hN_real : (N : ℝ) ≤ K * ρ⁻¹ ^ (s : ℝ) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hN_enn
    push_cast at hN_enn
    have hcρ_real : c * ρ = 2 * (ε : ℝ) := by
      have h := congrArg NNReal.toReal hcρ
      rwa [Real.coe_toNNReal _ (mul_pos hc hρ0).le, NNReal.coe_mul, NNReal.coe_ofNat] at h
    have hε_inv : (ε : ℝ)⁻¹ = (2 / c) * ρ⁻¹ := by
      have hε_real : (ε : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hε0).ne'
      field_simp [hc.ne', hρ0.ne', hε_real]; linarith
    rw [hε_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hρ0.le), ← mul_assoc] at hN_enn
    exact hN_enn
  refine ENNReal.ofReal_le_ofReal ?_
  have hneg_log_pos : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ0 hρ1)
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [(s.coe_nonneg.trans_lt hst).le]
  · have hK_pos : 0 < K := by
      by_contra! hK0
      have hle : K * ρ⁻¹ ^ (s : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.rpow_nonneg (inv_nonneg.mpr hρ0.le) _)
      have hNpos' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
      linarith
    have hlog_N : Real.log (N : ℝ) ≤ Real.log K + (s : ℝ) * (-Real.log ρ) := calc
      Real.log (N : ℝ) ≤ Real.log (K * ρ⁻¹ ^ (s : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hNpos) hN_real
      _ = Real.log K + Real.log (ρ⁻¹ ^ (s : ℝ)) :=
        Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos (inv_pos.mpr hρ0) _).ne'
      _ = Real.log K + (s : ℝ) * (-Real.log ρ) := by
        rw [Real.log_rpow (inv_pos.mpr hρ0), Real.log_inv]
    have hlog_ρ : Real.log ρ ≤ -((max (Real.log K) 0 + 1) / (t - (s : ℝ))) :=
      (Real.log_le_log hρ0 hρ_exp).trans_eq (Real.log_exp _)
    have hdiff_pos : 0 < t - (s : ℝ) := sub_pos.mpr hst
    have hmul_ge : max (Real.log K) 0 + 1 ≤ (t - (s : ℝ)) * (-Real.log ρ) := by
      have := mul_le_mul_of_nonneg_left (show (max (Real.log K) 0 + 1) / (t - s) ≤ -Real.log ρ
        by linarith) hdiff_pos.le
      rwa [mul_div_cancel₀ _ hdiff_pos.ne'] at this
    rw [div_le_iff₀ hneg_log_pos]
    linarith [le_max_left (Real.log K) 0]

/-- Lower box-counting dimension is bounded above by the logarithmic `liminf` of any counting
function dominating internal covering numbers at rescaled radii $c \rho$. -/
theorem lowerBoxDim_le_liminf_log_div_neg_log {A : Set X} (hA : Bornology.IsBounded A)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN : ∀ ρ ∈ Ioo 0 r₀, coveringNumber (Real.toNNReal (c * ρ)) A ≤ N ρ) :
    lowerBoxDim A ≤
      liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨s, hls, hsb⟩
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hls
  refine (lowerBoxDim_le_of_hasLowerBoxScaling (C := Real.toNNReal (c ^ (s : ℝ)))
    ⟨hA, fun δ hδ ↦ ?_⟩).trans_lt hsb
  let δ₀ : ℝ := min (min ((δ : ℝ) / c) r₀) (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min (div_pos (NNReal.coe_pos.mpr hδ) hc) hr₀) (by norm_num)
  obtain ⟨ρ, hρ_lt, hρ_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hδ₀_pos)).exists
  have hρ0 : 0 < ρ := hρ_mem.1
  have hρ1 : ρ < 1 := hρ_mem.2.trans_le ((min_le_right _ _).trans (by norm_num))
  have hρ_r₀ : ρ ∈ Ioo 0 r₀ :=
    ⟨hρ0, hρ_mem.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  refine ⟨Real.toNNReal (c * ρ), Real.toNNReal_pos.mpr (mul_pos hc hρ0), ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (mul_pos hc hρ0).le]
    exact (le_div_iff₀' hc).mp (hρ_mem.2.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  · exact (by simpa using ENat.toENNReal_mono (hN ρ hρ_r₀) : _ ≤ (N ρ : ℝ≥0∞)).trans
      (natCast_le_rpow_of_ofReal_log_div_lt hρ0 hρ1 hc hρ_lt)

/-- The logarithmic `liminf` of any counting function dominated by packing numbers at rescaled
radii $c \rho$ is bounded above by the lower box-counting dimension. -/
theorem liminf_log_div_neg_log_le_lowerBoxDim {A : Set X} {c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN : ∀ ρ ∈ Ioo 0 r₀, (N ρ : ℕ∞) ≤ packingNumber (Real.toNNReal (c * ρ)) A) :
    liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) ≤
      lowerBoxDim A := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hst, htb⟩
  have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  let K : ℝ := (C : ℝ) * (2 / c) ^ (s : ℝ)
  have hfreq :
      ∃ᶠ ρ in 𝓝[>] 0,
        ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ)) ≤ ENNReal.ofReal (t : ℝ) := by
    refine (nhdsGT_basis (0 : ℝ)).frequently_iff.mpr fun δU hδU_pos ↦ ?_
    let ρmax : ℝ := min (min (min δU r₀) (1 / 2))
      (Real.exp (-((max (Real.log K) 0 + 1) / ((t : ℝ) - (s : ℝ)))))
    have hρmax_pos : 0 < ρmax :=
      lt_min (lt_min (lt_min hδU_pos hr₀) (by norm_num)) (Real.exp_pos _)
    obtain ⟨ε, hε0, hεδ, hcov⟩ :=
      hC.2 (Real.toNNReal_pos.mpr (by positivity) : 0 < Real.toNNReal (c * ρmax / 4))
    let ρ : ℝ := 2 * (ε : ℝ) / c
    have hρ0 : 0 < ρ := div_pos (mul_pos two_pos (NNReal.coe_pos.mpr hε0)) hc
    have hρ_lt_max : ρ < ρmax := by
      have hε_le := NNReal.coe_le_coe.mpr hεδ
      rw [Real.coe_toNNReal _ (by positivity)] at hε_le
      have hρ_le : ρ ≤ ρmax / 2 := (div_le_iff₀ hc).mpr (by linarith)
      linarith
    have hcρ_eq : Real.toNNReal (c * ρ) = 2 * ε := by
      ext
      rw [Real.coe_toNNReal _ (mul_pos hc hρ0).le, NNReal.coe_mul, NNReal.coe_ofNat]
      dsimp [ρ]; field_simp [hc.ne']
    refine ⟨ρ, ⟨hρ0, hρ_lt_max.trans_le
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩,
      ofReal_log_div_le_of_le_packingNumber hρ0
        (hρ_lt_max.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)))
        hc hε0 hst_real hcρ_eq (hρ_lt_max.le.trans (min_le_right _ _))
        (hN ρ ⟨hρ0, hρ_lt_max.trans_le
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))⟩) hcov⟩
  have hle_t :
      liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) ≤ t := by
    simpa only [ENNReal.ofReal_coe_nnreal] using liminf_le_of_frequently_le' hfreq
  exact hle_t.trans_lt htb

/-- Logarithmic `liminf` characterization of lower box-counting dimension for any counting function
sandwiched between covering and packing numbers at rescaled radii. -/
theorem lowerBoxDim_eq_liminf_log_div_neg_log {A : Set X} (hA : Bornology.IsBounded A)
    {c₁ c₂ r₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN_lo : ∀ ρ ∈ Ioo 0 r₀, coveringNumber (Real.toNNReal (c₂ * ρ)) A ≤ N ρ)
    (hN_hi : ∀ ρ ∈ Ioo 0 r₀, (N ρ : ℕ∞) ≤ packingNumber (Real.toNNReal (c₁ * ρ)) A) :
    lowerBoxDim A =
      liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) :=
  le_antisymm (lowerBoxDim_le_liminf_log_div_neg_log hA hc₂ hr₀ hN_lo)
    (liminf_log_div_neg_log_le_lowerBoxDim hc₁ hr₀ hN_hi)

/-- Upper box-counting dimension is bounded above by the logarithmic `limsup` of any counting
function dominating internal covering numbers at rescaled radii $c \rho$. -/
theorem upperBoxDim_le_limsup_log_div_neg_log {A : Set X} (hA : Bornology.IsBounded A)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN : ∀ ρ ∈ Ioo 0 r₀, coveringNumber (Real.toNNReal (c * ρ)) A ≤ N ρ) :
    upperBoxDim A ≤
      limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) := by
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨s, hls, hsb⟩
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (eventually_lt_of_limsup_lt hls (by isBoundedDefault)) with ⟨δ₁, hδ₁_pos, hδ₁⟩
  let δ₂ : ℝ := min (min δ₁ r₀) (1 / 2)
  have hδ₂_pos : 0 < δ₂ := lt_min (lt_min hδ₁_pos hr₀) (by norm_num)
  let C₀ : ℝ≥0 := Real.toNNReal (c ^ (s : ℝ))
  have hsmall : ∀ ⦃ε : ℝ≥0⦄, 0 < ε → (ε : ℝ) < c * δ₂ →
      (coveringNumber ε A : ℝ≥0∞) ≤ ↑(C₀ * ε⁻¹ ^ (s : ℝ)) := fun ε hε0 hε_lt ↦ by
    let ρ : ℝ := (ε : ℝ) / c
    have hρ0 : 0 < ρ := div_pos (NNReal.coe_pos.mpr hε0) hc
    have hρ_lt : ρ < δ₂ := (div_lt_iff₀' hc).mpr hε_lt
    have hcρ_eq : Real.toNNReal (c * ρ) = ε := by
      ext; rw [Real.coe_toNNReal _ (mul_pos hc hρ0).le]; exact mul_div_cancel₀ _ hc.ne'
    have hcov : (coveringNumber ε A : ℝ≥0∞) ≤ (N ρ : ℝ≥0∞) := by
      simpa [hcρ_eq] using ENat.toENNReal_mono
        (hN ρ ⟨hρ0, hρ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
    have hstep := natCast_le_rpow_of_ofReal_log_div_lt hρ0
      (hρ_lt.trans_le ((min_le_right _ _).trans (by norm_num))) hc
      (hδ₁ ⟨hρ0, hρ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    rw [hcρ_eq] at hstep
    exact hcov.trans hstep
  let ε₀ : ℝ≥0 := Real.toNNReal (c * δ₂ / 2)
  have hε₀_pos : 0 < ε₀ := Real.toNNReal_pos.mpr (by positivity)
  have hε₀_lt : (ε₀ : ℝ) < c * δ₂ := by
    rw [Real.coe_toNNReal _ (by positivity)]; linarith [mul_pos hc hδ₂_pos]
  let C : ℝ≥0 := max C₀ (C₀ * ε₀⁻¹ ^ (s : ℝ))
  refine (upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hA, fun ε hε0 hε1 ↦ ?_⟩).trans_lt hsb
  rcases lt_or_ge (ε : ℝ) (c * δ₂) with hlt | hge
  · exact (hsmall hε0 hlt).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
  · have hε₀_le : ε₀ ≤ ε := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith [mul_pos hc hδ₂_pos]
    have hone_le : (1 : ℝ≥0) ≤ ε⁻¹ ^ (s : ℝ) := by
      simpa only [NNReal.one_rpow] using
        NNReal.rpow_le_rpow ((one_le_inv₀ hε0).mpr hε1) s.coe_nonneg
    have hC_le : C₀ * ε₀⁻¹ ^ (s : ℝ) ≤ C * ε⁻¹ ^ (s : ℝ) :=
      (le_max_right _ _).trans
        ((mul_one C).symm.trans_le (mul_le_mul_of_nonneg_left hone_le zero_le))
    exact (ENat.toENNReal_mono (coveringNumber_anti hε₀_le)).trans
      ((hsmall hε₀_pos hε₀_lt).trans (ENNReal.coe_le_coe.mpr hC_le))

/-- The logarithmic `limsup` of any counting function dominated by packing numbers at rescaled
radii $c \rho$ is bounded above by the upper box-counting dimension. -/
theorem limsup_log_div_neg_log_le_upperBoxDim {A : Set X} {c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN : ∀ ρ ∈ Ioo 0 r₀, (N ρ : ℕ∞) ≤ packingNumber (Real.toNNReal (c * ρ)) A) :
    limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) ≤
      upperBoxDim A := by
  refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hst, htb⟩
  have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  let K : ℝ := (C : ℝ) * (2 / c) ^ (s : ℝ)
  let ρmax : ℝ := min (min (min r₀ (2 / c)) (1 / 2))
    (Real.exp (-((max (Real.log K) 0 + 1) / ((t : ℝ) - (s : ℝ)))))
  have hρmax_pos : 0 < ρmax :=
    lt_min (lt_min (lt_min hr₀ (by positivity)) (by norm_num)) (Real.exp_pos _)
  have hev :
      ∀ᶠ ρ in 𝓝[>] 0,
        ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ)) ≤ ENNReal.ofReal (t : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hρmax_pos] with ρ hρ
    have hρ0 : 0 < ρ := hρ.1
    let ε : ℝ≥0 := Real.toNNReal (c * ρ / 2)
    have hε0 : 0 < ε := Real.toNNReal_pos.mpr (by positivity)
    have hε1 : ε ≤ 1 := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), NNReal.coe_one]
      have hρ_2c :=
        hρ.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
      linarith [(lt_div_iff₀' hc).mp hρ_2c]
    have hcρ_eq : Real.toNNReal (c * ρ) = 2 * ε := by
      ext
      rw [Real.coe_toNNReal _ (mul_pos hc hρ0).le, NNReal.coe_mul, NNReal.coe_ofNat,
        Real.coe_toNNReal _ (by positivity)]
      ring
    exact ofReal_log_div_le_of_le_packingNumber hρ0
      (hρ.2.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)))
      hc hε0 hst_real hcρ_eq (hρ.2.le.trans (min_le_right _ _))
      (hN ρ ⟨hρ0, hρ.2.trans_le
        (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩)
      (hC.2 hε0 hε1)
  have hle_t :
      limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) ≤ t := by
    simpa only [ENNReal.ofReal_coe_nnreal] using limsup_le_of_le (by isBoundedDefault) hev
  exact hle_t.trans_lt htb

/-- Logarithmic `limsup` characterization of upper box-counting dimension for any counting function
sandwiched between covering and packing numbers at rescaled radii. -/
theorem upperBoxDim_eq_limsup_log_div_neg_log {A : Set X} (hA : Bornology.IsBounded A)
    {c₁ c₂ r₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hr₀ : 0 < r₀) {N : ℝ → ℕ}
    (hN_lo : ∀ ρ ∈ Ioo 0 r₀, coveringNumber (Real.toNNReal (c₂ * ρ)) A ≤ N ρ)
    (hN_hi : ∀ ρ ∈ Ioo 0 r₀, (N ρ : ℕ∞) ≤ packingNumber (Real.toNNReal (c₁ * ρ)) A) :
    upperBoxDim A =
      limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) :=
  le_antisymm (upperBoxDim_le_limsup_log_div_neg_log hA hc₂ hr₀ hN_lo)
    (limsup_log_div_neg_log_le_upperBoxDim hc₁ hr₀ hN_hi)

/-! ### Geometric Discretization Along Exponential Scales -/

section GeometricDiscretization

/-- Monotonicity of `Real.log` on natural numbers (including `0`, since `Real.log 0 = 0`). -/
private lemma log_natCast_mono {m k : ℕ} (h : m ≤ k) : Real.log (m : ℝ) ≤ Real.log (k : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hk)
  · exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

/-- Bracketing a small radius $\rho \in (0, r^{N_0})$ between consecutive powers
$r^{n + 1} < \rho \le r^n$ with $n \ge N_0$. -/
private lemma exists_pow_bracket {r ρ : ℝ} {N₀ : ℕ}
    (hr0 : 0 < r) (hr1 : r < 1) (hN₀ : 1 ≤ N₀) (hρ0 : 0 < ρ) (hρ_lt : ρ < r ^ N₀) :
    ∃ n : ℕ, N₀ ≤ n ∧ r ^ (n + 1) < ρ ∧ ρ ≤ r ^ n ∧ r ^ n < 1 := by
  have hlog_r_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hN₀_lt_div : (N₀ : ℝ) < Real.log ρ / Real.log r :=
    (lt_div_iff_of_neg hlog_r_neg).mpr ((Real.log_lt_log hρ0 hρ_lt).trans_eq (Real.log_pow r N₀))
  let n : ℕ := ⌊Real.log ρ / Real.log r⌋₊
  have hN₀_le_n : N₀ ≤ n := Nat.le_floor hN₀_lt_div.le
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hN₀_le_n
  refine ⟨n, hN₀_le_n, ?_, ?_, pow_lt_one₀ hr0.le hr1 hn_pos.ne'⟩
  · rw [← Real.exp_log (pow_pos hr0 (n + 1)), ← Real.exp_log hρ0, Real.log_pow]
    push_cast
    exact Real.exp_lt_exp.mpr ((div_lt_iff_of_neg hlog_r_neg).mp (Nat.lt_floor_add_one _))
  · rw [← Real.exp_log hρ0, ← Real.exp_log (pow_pos hr0 n), Real.log_pow]
    exact Real.exp_le_exp.mpr ((le_div_iff_of_neg hlog_r_neg).mp
      (Nat.floor_le ((Nat.cast_nonneg N₀).trans hN₀_lt_div.le)))

/-- Powers $r^n$ tend to $0$ from above for $0 < r < 1$. -/
private lemma tendsto_pow_nhdsGT_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1) (Eventually.of_forall fun n ↦ pow_pos hr0 n)

/-- Scaling by a sequence of real factors tending to $1$ preserves convergence to $a \ne \infty$ in
$[0, \infty]$. -/
private lemma tendsto_ofReal_mul_const_of_tendsto_one {u : ℕ → ℝ} {a : ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 1)) (ha : a ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n) * a) atTop (𝓝 a) := by
  have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hu
  simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr ha)

/-- Geometric discretization of the logarithmic `liminf` along scales $r^n$ ($0 < r < 1$) for any
counting function antitone on $(0, 1)$. -/
theorem liminf_log_div_neg_log_eq_liminf_pow {N : ℝ → ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hN : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁) :
    liminf (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) =
      liminf
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))))
        atTop := by
  set f : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))
  set g : ℕ → ℝ≥0∞ :=
    fun n ↦ ENNReal.ofReal (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r)))
  have hfg : g = f ∘ (fun n : ℕ ↦ r ^ n) := by
    ext n; simp only [f, g, Function.comp_apply, Real.log_pow, mul_neg]
  refine le_antisymm (by rw [hfg]; exact (tendsto_pow_nhdsGT_zero hr0 hr1).liminf_le_liminf_comp) ?_
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  rcases eventually_atTop.mp (eventually_lt_of_lt_liminf ha (by isBoundedDefault)) with ⟨N₁, hN₁⟩
  have hstep : ∀ N₀ : ℕ, max N₁ 1 ≤ N₀ →
      ENNReal.ofReal ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) * a ≤ liminf f (𝓝[>] 0) := fun N₀ hN₀ ↦ by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (pow_pos hr0 N₀)] with ρ hρ
    obtain ⟨n, hN₀_le_n, hrn1_lt, hρ_le_rn, hrn_lt_one⟩ :=
      exists_pow_bracket hr0 hr1 ((le_max_right N₁ 1).trans hN₀) hρ.1 hρ.2
    have hneg_log_r_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have hneg_log_ρ_pos : 0 < -Real.log ρ :=
      neg_pos.mpr (Real.log_neg hρ.1 (hρ_le_rn.trans_lt hrn_lt_one))
    have hneg_log_ρ_le : -Real.log ρ ≤ ((n : ℝ) + 1) * (-Real.log r) := by
      have hlt := (Real.log_lt_log (pow_pos hr0 (n + 1)) hrn1_lt).trans_eq' (Real.log_pow r (n + 1))
      push_cast at hlt; linarith
    have hlog_le := log_natCast_mono (hN hρ.1 hρ_le_rn hrn_lt_one)
    have hlog_nonneg : 0 ≤ Real.log (N (r ^ n) : ℝ) := by
      simpa using log_natCast_mono (Nat.zero_le (N (r ^ n)))
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) ((le_max_right N₁ 1).trans (hN₀.trans hN₀_le_n)))
    have hfrac_mono : (N₀ : ℝ) / ((N₀ : ℝ) + 1) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_le (α := ℝ).mpr hN₀_le_n]
    have hreal_le :
        ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) * (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))) ≤
          Real.log (N ρ : ℝ) / (-Real.log ρ) := calc
      _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) * (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))) :=
          mul_le_mul_of_nonneg_right hfrac_mono (div_nonneg hlog_nonneg (by positivity))
      _ = Real.log (N (r ^ n) : ℝ) / (((n : ℝ) + 1) * (-Real.log r)) := by
        field_simp [hn_pos.ne', hneg_log_r_pos.ne']
      _ ≤ Real.log (N ρ : ℝ) / (((n : ℝ) + 1) * (-Real.log r)) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ Real.log (N ρ : ℝ) / (-Real.log ρ) :=
        div_le_div_of_nonneg_left (hlog_nonneg.trans hlog_le) hneg_log_ρ_pos hneg_log_ρ_le
    calc
      ENNReal.ofReal ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) * a
        ≤ ENNReal.ofReal ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) * g n :=
          mul_le_mul_of_nonneg_left
            (hN₁ n ((le_max_left N₁ 1).trans (hN₀.trans hN₀_le_n))).le zero_le
      _ = ENNReal.ofReal (((N₀ : ℝ) / ((N₀ : ℝ) + 1)) *
            (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r)))) := by
        rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ f ρ := ENNReal.ofReal_le_ofReal hreal_le
  have hratio : Tendsto (fun N₀ : ℕ ↦ (N₀ : ℝ) / ((N₀ : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N₀ : ℕ ↦ (1 : ℝ) - 1 / ((N₀ : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hsub.congr fun N₀ ↦ ?_
    have hpos : (N₀ : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]; ring
  exact le_of_tendsto (tendsto_ofReal_mul_const_of_tendsto_one hratio ha.ne_top)
    (eventually_atTop.mpr ⟨max N₁ 1, hstep⟩)

/-- Geometric discretization of the logarithmic `limsup` along scales $r^n$ ($0 < r < 1$) for any
counting function antitone on $(0, 1)$. -/
theorem limsup_log_div_neg_log_eq_limsup_pow {N : ℝ → ℕ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hN : ∀ ⦃ρ₁ ρ₂ : ℝ⦄, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ < 1 → N ρ₂ ≤ N ρ₁) :
    limsup (fun ρ : ℝ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))) (𝓝[>] 0) =
      limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r))))
        atTop := by
  set f : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (Real.log (N ρ : ℝ) / (-Real.log ρ))
  set g : ℕ → ℝ≥0∞ :=
    fun n ↦ ENNReal.ofReal (Real.log (N (r ^ n) : ℝ) / ((n : ℝ) * (-Real.log r)))
  have hfg : g = f ∘ (fun n : ℕ ↦ r ^ n) := by
    ext n; simp only [f, g, Function.comp_apply, Real.log_pow, mul_neg]
  refine le_antisymm ?_ (by rw [hfg]; exact (tendsto_pow_nhdsGT_zero hr0 hr1).limsup_comp_le_limsup)
  refine le_of_forall_gt fun b hb ↦ ?_
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hgt, htb⟩
  rcases eventually_atTop.mp (eventually_lt_of_limsup_lt hgt (by isBoundedDefault)) with ⟨N₁, hN₁⟩
  have hstep : ∀ N₀ : ℕ, max N₁ 1 ≤ N₀ →
      limsup f (𝓝[>] 0) ≤ ENNReal.ofReal (((N₀ : ℝ) + 1) / (N₀ : ℝ)) * (t : ℝ≥0∞) := fun N₀ hN₀ ↦ by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (pow_pos hr0 N₀)] with ρ hρ
    obtain ⟨n, hN₀_le_n, hrn1_lt, hρ_le_rn, hrn_lt_one⟩ :=
      exists_pow_bracket hr0 hr1 ((le_max_right N₁ 1).trans hN₀) hρ.1 hρ.2
    have hneg_log_r_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
    have hneg_log_ρ_ge : (n : ℝ) * (-Real.log r) ≤ -Real.log ρ := by
      linarith [(Real.log_le_log hρ.1 hρ_le_rn).trans_eq (Real.log_pow r n)]
    have hlog_le :=
      log_natCast_mono (hN (pow_pos hr0 (n + 1)) hrn1_lt.le (hρ_le_rn.trans_lt hrn_lt_one))
    have hlog_nonneg : 0 ≤ Real.log (N ρ : ℝ) := by simpa using log_natCast_mono (Nat.zero_le (N ρ))
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) ((le_max_right N₁ 1).trans hN₀))
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) ((le_max_right N₁ 1).trans (hN₀.trans hN₀_le_n)))
    have hfrac_anti : ((n : ℝ) + 1) / (n : ℝ) ≤ ((N₀ : ℝ) + 1) / (N₀ : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hN₀_pos]; linarith [Nat.cast_le (α := ℝ).mpr hN₀_le_n]
    have hreal_le :
        Real.log (N ρ : ℝ) / (-Real.log ρ) ≤
          (((N₀ : ℝ) + 1) / (N₀ : ℝ)) *
            (Real.log (N (r ^ (n + 1)) : ℝ) / (((n + 1 : ℕ) : ℝ) * (-Real.log r))) := calc
      _ ≤ Real.log (N ρ : ℝ) / ((n : ℝ) * (-Real.log r)) :=
          div_le_div_of_nonneg_left hlog_nonneg (by positivity) hneg_log_ρ_ge
      _ ≤ Real.log (N (r ^ (n + 1)) : ℝ) / ((n : ℝ) * (-Real.log r)) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (((n : ℝ) + 1) / (n : ℝ)) *
            (Real.log (N (r ^ (n + 1)) : ℝ) / (((n + 1 : ℕ) : ℝ) * (-Real.log r))) := by
        push_cast; field_simp [hn_pos.ne', hneg_log_r_pos.ne']
      _ ≤ (((N₀ : ℝ) + 1) / (N₀ : ℝ)) *
            (Real.log (N (r ^ (n + 1)) : ℝ) / (((n + 1 : ℕ) : ℝ) * (-Real.log r))) :=
        mul_le_mul_of_nonneg_right hfrac_anti
          (div_nonneg (hlog_nonneg.trans hlog_le) (by positivity))
    calc
      f ρ ≤ ENNReal.ofReal ((((N₀ : ℝ) + 1) / (N₀ : ℝ)) *
            (Real.log (N (r ^ (n + 1)) : ℝ) / (((n + 1 : ℕ) : ℝ) * (-Real.log r)))) :=
        ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (((N₀ : ℝ) + 1) / (N₀ : ℝ)) * g (n + 1) := by
        rw [ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (((N₀ : ℝ) + 1) / (N₀ : ℝ)) * (t : ℝ≥0∞) :=
        mul_le_mul_of_nonneg_left
          (hN₁ (n + 1) ((le_max_left N₁ 1).trans (hN₀.trans (hN₀_le_n.trans n.le_succ)))).le zero_le
  have hratio : Tendsto (fun N₀ : ℕ ↦ ((N₀ : ℝ) + 1) / (N₀ : ℝ)) atTop (𝓝 1) := by
    have hadd : Tendsto (fun N₀ : ℕ ↦ (1 : ℝ) + 1 / (N₀ : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N₀ hN₀
    have : (N₀ : ℝ) ≠ 0 := by positivity
    field_simp
  exact (ge_of_tendsto (tendsto_ofReal_mul_const_of_tendsto_one hratio ENNReal.coe_ne_top)
    (eventually_atTop.mpr ⟨max N₁ 1, hstep⟩)).trans_lt htb

end GeometricDiscretization

end LogarithmicAsymptotics

/-! ### Exact Evaluation and Non-Vacuity Witnesses -/

section ExactEvaluations

/-- The lower box-counting dimension of $[0, 1] \subseteq \mathbb{R}$ is $1$. -/
theorem lowerBoxDim_Icc_zero_one : lowerBoxDim (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (lowerBoxDim_le_upperBoxDim _).trans_eq upperBoxDim_Icc_zero_one
  · calc
      (1 : ℝ≥0∞) = dimH (segment ℝ (0 : ℝ) 1) := (Real.dimH_segment zero_ne_one).symm
      _ = dimH (Icc (0 : ℝ) 1) := by rw [segment_eq_Icc zero_le_one]
      _ ≤ lowerBoxDim (Icc (0 : ℝ) 1) := dimH_le_lowerBoxDim _

/-- Non-vacuity witness: there exist $C, s \in \mathbb{R}_{\ge 0}$ such that
$[0, 1] \subseteq \mathbb{R}$ satisfies $(C, s)$-lower box scaling. -/
theorem exists_hasLowerBoxScaling :
    ∃ C s : ℝ≥0, HasLowerBoxScaling C s (Icc (0 : ℝ) 1) := by
  have hlt : lowerBoxDim (Icc (0 : ℝ) 1) < 2 := by
    rw [lowerBoxDim_Icc_zero_one]
    norm_num
  rcases exists_hasLowerBoxScaling_of_lowerBoxDim_lt hlt with ⟨s, _, C, hC⟩
  exact ⟨C, s, hC⟩

/-- Non-tautology witness: there exist $C, s \in \mathbb{R}_{\ge 0}$ such that $\mathbb{R}$
(as `Set.univ : Set ℝ`) does not satisfy $(C, s)$-lower box scaling. -/
theorem exists_not_hasLowerBoxScaling :
    ∃ C s : ℝ≥0, ¬ HasLowerBoxScaling C s (univ : Set ℝ) := by
  refine ⟨1, 1, fun h ↦ ?_⟩
  rcases Metric.isBounded_iff.mp h.1 with ⟨D, hD⟩
  have hle := hD (mem_univ (0 : ℝ)) (mem_univ (max D 0 + 1))
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left D 0]

end ExactEvaluations

end Metric

end
