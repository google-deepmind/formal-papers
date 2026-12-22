module

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.FixedCircle
public import PaperLib.Topology.FixedPoint.MultivaluedWardowski

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Branciari and Rhoades Integral-Type Contractions

Analytical properties of positive Lebesgue-integrable kernels on $[0, \infty)$, Branciari (2002)
integral-type contractions and Rhoades (2003) Ćirić-integral-type contractions on pseudometric and
complete metric spaces, hierarchy and constant-kernel bridges from Banach and Kannan contractions,
continuity of Branciari contractions, Rhoades's and Branciari's fixed-point theorems without
continuity assumptions on Rhoades contractions, and discontinuous, non-constant-kernel, and
boundary $k = 1$ witnesses.

## Main declarations

- `isPositiveIntegralKernel_iff_integrableOn_isCompact`,
  `IsPositiveIntegralKernel.integral_eq_zero_iff`,
  `IsPositiveIntegralKernel.continuousOn_integral`,
  `IsPositiveIntegralKernel.tendsto_integral`,
  `IsPositiveIntegralKernel.tendsto_integral_zero_iff`: compact-subset integrability equivalence,
  vanishing characterization, primitive continuity on $[0, \infty)$, and sequential zero-detection
  for `IsPositiveIntegralKernel`.
- `IsBranciariContraction`, `IsRhoadesIntegralContraction`,
  `IsBranciariContraction.isRhoadesIntegralContraction`, `IsBranciariContraction.continuous`,
  `isBranciariContraction_const_one_iff`, `ContractingWith.isBranciariContraction_const_one`,
  `IsKannanContraction.isRhoadesIntegralContraction_const_one`: Branciari and Rhoades integral-type
  contractions, inclusion, continuity, and constant-kernel bridges.
- `IsRhoadesIntegralContraction.tendsto_dist_iterate_succ`,
  `IsRhoadesIntegralContraction.isBounded_range_iterate`,
  `IsRhoadesIntegralContraction.cauchySeq_iterate`,
  `IsRhoadesIntegralContraction.dist_apply_eq_zero_of_tendsto_iterate`,
  `IsRhoadesIntegralContraction.existsUnique_fixedPt`,
  `IsRhoadesIntegralContraction.fixedPoint`, `IsBranciariContraction.existsUnique_fixedPt`,
  `IsBranciariContraction.fixedPoint`: Rhoades's and Branciari's fixed-point theorems and Picard
  orbit convergence.
- `isRhoadesIntegralContraction_kannanDiscontinuousMap`,
  `not_isBranciariContraction_kannanDiscontinuousMap`,
  `exists_nontrivial_discontinuous_isRhoadesIntegralContraction`,
  `isPositiveIntegralKernel_two_mul_id`, `isBranciariContraction_two_mul_id_half`,
  `not_exists_fixedPt_add_one`: separating discontinuous witness, non-constant linear kernel, and
  sharpness at $k = 1$.

## References

* S. Moradi, *Fixed-Point Theorem For Mappings Satisfying a General Contractive Condition Of
  Integral Type Depended an Another Function*, arXiv:0903.1574 (2009) (source licensed under CC
  BY 3.0).
-/

public section

/-! ### Analytical API for Positive Integral Kernels -/

section PositiveIntegralKernelContinuity

open Filter MeasureTheory Set
open scoped Topology

variable {φ : ℝ → ℝ}

/-- A function $\varphi : \mathbb{R} \to \mathbb{R}$ is a positive integral kernel on $[0, \infty)$
if and only if it is Lebesgue integrable on every compact subset $K \subseteq [0, \infty)$,
nonnegative on $[0, \infty)$, and strictly positive in integral over $[0, \varepsilon]$ for every
$\varepsilon > 0$. -/
theorem isPositiveIntegralKernel_iff_integrableOn_isCompact :
    IsPositiveIntegralKernel φ ↔
      (∀ K : Set ℝ, K ⊆ Set.Ici 0 → IsCompact K →
        MeasureTheory.IntegrableOn φ K MeasureTheory.volume) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ φ t) ∧
      (∀ ε : ℝ, 0 < ε → 0 < ∫ t in (0 : ℝ)..ε, φ t) := by
  rw [isPositiveIntegralKernel_iff]
  refine and_congr_left fun _ ↦ ⟨fun hint K hK0 hK ↦ ?_, fun hK a ha ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hK.bddAbove
    let a : ℝ := max b 0
    have ha : 0 ≤ a := le_max_right b 0
    have hsub : K ⊆ Icc 0 a := fun x hx ↦ ⟨hK0 hx, (hb hx).trans (le_max_left b 0)⟩
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp (hint a ha)).mono_set hsub
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
    exact hK (Icc 0 a) (fun _ hx ↦ hx.1) isCompact_Icc

/-- For a positive integral kernel $\varphi$ and $a \ge 0$, $\int_0^a \varphi(t)\,dt = 0$ if and
only if $a = 0$. -/
theorem IsPositiveIntegralKernel.integral_eq_zero_iff (hφ : IsPositiveIntegralKernel φ) {a : ℝ}
    (ha : 0 ≤ a) : (∫ t in (0 : ℝ)..a, φ t) = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h]⟩
  rcases ha.eq_or_lt with rfl | hpos
  · rfl
  · exact absurd h0 (hφ.integral_pos hpos).ne'

/-- For a positive integral kernel $\varphi$ and $a \ge 0$, $\int_0^a \varphi(t)\,dt > 0$ if and
only if $a > 0$. -/
theorem IsPositiveIntegralKernel.integral_pos_iff (hφ : IsPositiveIntegralKernel φ) {a : ℝ}
    (ha : 0 ≤ a) : 0 < (∫ t in (0 : ℝ)..a, φ t) ↔ 0 < a := by
  refine ⟨fun hpos ↦ ?_, fun hpos ↦ hφ.integral_pos hpos⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp at hpos
  · exact ha_pos

/-- For any positive integral kernel $\varphi$, the primitive $u \mapsto \int_0^u \varphi(t)\,dt$
is continuous on $[0, \infty)$. -/
theorem IsPositiveIntegralKernel.continuousOn_integral (hφ : IsPositiveIntegralKernel φ) :
    ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, φ t) (Set.Ici 0) := by
  intro L (hL : 0 ≤ L)
  have hL1 : 0 ≤ L + 1 := by linarith
  have hcont : ContinuousOn (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, φ t) (uIcc 0 (L + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' (hφ.intervalIntegrable hL1)
      (left_mem_uIcc)
  rw [uIcc_of_le hL1] at hcont
  have hmem : Icc 0 (L + 1) ∈ 𝓝[Ici 0] L := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio (L + 1), Iio_mem_nhds (lt_add_one L), fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact (hcont L ⟨hL, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- Sequential continuity of $u \mapsto \int_0^u \varphi(t)\,dt$ on $[0, \infty)$: if $L \ge 0$,
$u_n \ge 0$ eventually, and $u_n \to L$, then $\int_0^{u_n} \varphi(t)\,dt \to \int_0^L \varphi$. -/
theorem IsPositiveIntegralKernel.tendsto_integral (hφ : IsPositiveIntegralKernel φ) {u : ℕ → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hu : ∀ᶠ n in Filter.atTop, 0 ≤ u n)
    (htend : Filter.Tendsto u Filter.atTop (nhds L)) :
    Filter.Tendsto (fun n ↦ ∫ t in (0 : ℝ)..u n, φ t) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..L, φ t)) :=
  (hφ.continuousOn_integral L hL).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨htend, hu⟩)

/-- For a nonnegative sequence $(u_n)_{n \ge 0}$ and a positive integral kernel $\varphi$,
$\int_0^{u_n} \varphi(t)\,dt \to 0$ if and only if $u_n \to 0$. -/
theorem IsPositiveIntegralKernel.tendsto_integral_zero_iff (hφ : IsPositiveIntegralKernel φ)
    {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Filter.Tendsto (fun n ↦ ∫ t in (0 : ℝ)..u n, φ t) Filter.atTop (nhds 0) ↔
      Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine ⟨fun hint ↦ ?_, fun htend ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < ∫ t in (0 : ℝ)..ε, φ t := hφ.integral_pos hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hint) (∫ t in (0 : ℝ)..ε, φ t) hpos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt_int : (∫ t in (0 : ℝ)..u n, φ t) < ∫ t in (0 : ℝ)..ε, φ t := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ.integral_nonneg (hu n))] at hdist
      exact hdist
    have hlt : u n < ε := hφ.lt_of_integral_lt hε.le hlt_int
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
    exact hlt
  · simpa using hφ.tendsto_integral le_rfl (Eventually.of_forall hu) htend

end PositiveIntegralKernelContinuity

/-! ### Branciari and Rhoades Integral-Type Contractions and Hierarchy Bridges -/

section DefinitionsAndHierarchy

open Filter MeasureTheory Set
open scoped Topology NNReal

/-- A self-mapping $S : X \to X$ on a pseudometric space is a *Branciari integral-type contraction*
with kernel $\varphi$ and constant $k \in [0, 1)$ if $\varphi$ is a positive integral kernel on
$[0, \infty)$ and $\int_0^{d(Sx, Sy)} \varphi(t)\,dt \le k \int_0^{d(x, y)} \varphi(t)\,dt$ for
all $x, y \in X$. -/
@[expose]
def IsBranciariContraction {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (k : ℝ) (S : X → X) :
    Prop :=
  0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
    ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..dist x y, φ t

/-- Unfolding identity for `IsBranciariContraction`. -/
lemma isBranciariContraction_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (k : ℝ)
    (S : X → X) :
    IsBranciariContraction φ k S =
      (0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
          k * ∫ t in (0 : ℝ)..dist x y, φ t) := rfl

/-- Unfolding characterization of `IsBranciariContraction`. -/
lemma isBranciariContraction_iff {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} :
    IsBranciariContraction φ k S ↔
      0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
          k * ∫ t in (0 : ℝ)..dist x y, φ t := Iff.rfl

/-- Nonnegativity $0 \le k$ of the contraction constant in `IsBranciariContraction`. -/
lemma IsBranciariContraction.k_nonneg {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsBranciariContraction φ k S) : 0 ≤ k := h.1

/-- Strict bound $k < 1$ of the contraction constant in `IsBranciariContraction`. -/
lemma IsBranciariContraction.k_lt_one {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsBranciariContraction φ k S) : k < 1 := h.2.1

/-- Positive integral kernel hypothesis in `IsBranciariContraction`. -/
lemma IsBranciariContraction.isPositiveIntegralKernel {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {k : ℝ} {S : X → X} (h : IsBranciariContraction φ k S) :
    IsPositiveIntegralKernel φ := h.2.2.1

/-- Pointwise integral contraction inequality in `IsBranciariContraction`. -/
lemma IsBranciariContraction.integral_dist_le {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {k : ℝ} {S : X → X} (h : IsBranciariContraction φ k S) (x y : X) :
    (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..dist x y, φ t :=
  h.2.2.2 x y

/-- A self-mapping $S : X \to X$ on a pseudometric space is a *Rhoades Ćirić-integral-type
contraction* with kernel $\varphi$ and constant $k \in [0, 1)$ if $\varphi$ is a positive integral
kernel on $[0, \infty)$ and
$\int_0^{d(Sx, Sy)} \varphi(t)\,dt \le k \int_0^{m_S(x, y)} \varphi(t)\,dt$ for all $x, y \in X$,
where $m_S(x, y) = \mathrm{ciricMax}\,S\,x\,y$. -/
@[expose]
def IsRhoadesIntegralContraction {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (k : ℝ)
    (S : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
    ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
      k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t

/-- Unfolding identity for `IsRhoadesIntegralContraction`. -/
lemma isRhoadesIntegralContraction_def {X : Type*} [PseudoMetricSpace X] (φ : ℝ → ℝ) (k : ℝ)
    (S : X → X) :
    IsRhoadesIntegralContraction φ k S =
      (0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
          k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t) := rfl

/-- Unfolding characterization of `IsRhoadesIntegralContraction`. -/
lemma isRhoadesIntegralContraction_iff {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} :
    IsRhoadesIntegralContraction φ k S ↔
      0 ≤ k ∧ k < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
          k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t := Iff.rfl

/-- Nonnegativity $0 \le k$ of the contraction constant in `IsRhoadesIntegralContraction`. -/
lemma IsRhoadesIntegralContraction.k_nonneg {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {k : ℝ} {S : X → X} (h : IsRhoadesIntegralContraction φ k S) : 0 ≤ k := h.1

/-- Strict bound $k < 1$ of the contraction constant in `IsRhoadesIntegralContraction`. -/
lemma IsRhoadesIntegralContraction.k_lt_one {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {k : ℝ} {S : X → X} (h : IsRhoadesIntegralContraction φ k S) : k < 1 := h.2.1

/-- Positive integral kernel hypothesis in `IsRhoadesIntegralContraction`. -/
lemma IsRhoadesIntegralContraction.isPositiveIntegralKernel {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {k : ℝ} {S : X → X} (h : IsRhoadesIntegralContraction φ k S) :
    IsPositiveIntegralKernel φ := h.2.2.1

/-- Pointwise Ćirić-integral contraction inequality in `IsRhoadesIntegralContraction`. -/
lemma IsRhoadesIntegralContraction.integral_dist_le {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {k : ℝ} {S : X → X} (h : IsRhoadesIntegralContraction φ k S) (x y : X) :
    (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t :=
  h.2.2.2 x y

/-- Every Branciari integral-type contraction is a Rhoades integral-type contraction with the same
kernel $\varphi$ and constant $k$. -/
theorem IsBranciariContraction.isRhoadesIntegralContraction {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {k : ℝ} {S : X → X} (h : IsBranciariContraction φ k S) :
    IsRhoadesIntegralContraction φ k S :=
  ⟨h.k_nonneg, h.k_lt_one, h.isPositiveIntegralKernel, fun x y ↦
    (h.integral_dist_le x y).trans (mul_le_mul_of_nonneg_left
      (h.isPositiveIntegralKernel.integral_mono dist_nonneg (dist_le_ciricMax S x y))
      h.k_nonneg)⟩

/-- For a Rhoades integral-type contraction, $d(Sx, Sy) < m_S(x, y)$ whenever $m_S(x, y) > 0$. -/
theorem IsRhoadesIntegralContraction.dist_lt_ciricMax {X : Type*} [PseudoMetricSpace X]
    {φ : ℝ → ℝ} {k : ℝ} {S : X → X} (h : IsRhoadesIntegralContraction φ k S) {x y : X}
    (hpos : 0 < ciricMax S x y) : dist (S x) (S y) < ciricMax S x y := by
  have hint_pos : 0 < ∫ t in (0 : ℝ)..ciricMax S x y, φ t :=
    h.isPositiveIntegralKernel.integral_pos hpos
  have hlt : (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) < ∫ t in (0 : ℝ)..ciricMax S x y, φ t :=
    (h.integral_dist_le x y).trans_lt
      ((mul_lt_mul_of_pos_right h.k_lt_one hint_pos).trans_eq (one_mul _))
  exact h.isPositiveIntegralKernel.lt_of_integral_lt (ciricMax_nonneg S x y) hlt

/-- For a Branciari integral-type contraction, $d(Sx, Sy) < d(x, y)$ whenever $d(x, y) > 0$. -/
theorem IsBranciariContraction.dist_lt {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsBranciariContraction φ k S) {x y : X} (hpos : 0 < dist x y) :
    dist (S x) (S y) < dist x y := by
  have hint_pos : 0 < ∫ t in (0 : ℝ)..dist x y, φ t :=
    h.isPositiveIntegralKernel.integral_pos hpos
  have hlt : (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) < ∫ t in (0 : ℝ)..dist x y, φ t :=
    (h.integral_dist_le x y).trans_lt
      ((mul_lt_mul_of_pos_right h.k_lt_one hint_pos).trans_eq (one_mul _))
  exact h.isPositiveIntegralKernel.lt_of_integral_lt dist_nonneg hlt

/-- Every Branciari integral-type contraction is nonexpansive: $d(Sx, Sy) \le d(x, y)$ for all
$x, y \in X$. -/
theorem IsBranciariContraction.dist_le {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsBranciariContraction φ k S) (x y : X) : dist (S x) (S y) ≤ dist x y := by
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | hpos
  · have hle : (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ 0 := by
      simpa [← h0] using h.integral_dist_le x y
    have heq : (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) = 0 :=
      le_antisymm hle (h.isPositiveIntegralKernel.integral_nonneg dist_nonneg)
    rw [(h.isPositiveIntegralKernel.integral_eq_zero_iff dist_nonneg).mp heq, ← h0]
  · exact (h.dist_lt hpos).le

/-- Every Branciari integral-type contraction is $1$-Lipschitz (`LipschitzWith 1 S`). -/
theorem IsBranciariContraction.lipschitzWith_one {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ}
    {k : ℝ} {S : X → X} (h : IsBranciariContraction φ k S) : LipschitzWith 1 S :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using h.dist_le x y

/-- Every Branciari integral-type contraction is continuous. -/
theorem IsBranciariContraction.continuous {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsBranciariContraction φ k S) : Continuous S :=
  h.lipschitzWith_one.continuous

/-- For the constant kernel $\varphi \equiv 1$, `IsBranciariContraction` is equivalent to the
$k$-Lipschitz contraction condition with $0 \le k < 1$. -/
theorem isBranciariContraction_const_one_iff {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {S : X → X} :
    IsBranciariContraction (fun _ ↦ (1 : ℝ)) k S ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * dist x y := by
  simp [isBranciariContraction_iff, isPositiveIntegralKernel_const_one]

/-- For the constant kernel $\varphi \equiv 1$, `IsRhoadesIntegralContraction` is equivalent to the
Ćirić contraction inequality $d(Sx, Sy) \le k \, m_S(x, y)$ with $0 \le k < 1$. -/
theorem isRhoadesIntegralContraction_const_one_iff {X : Type*} [PseudoMetricSpace X] {k : ℝ}
    {S : X → X} :
    IsRhoadesIntegralContraction (fun _ ↦ (1 : ℝ)) k S ↔
      0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (S x) (S y) ≤ k * ciricMax S x y := by
  simp [isRhoadesIntegralContraction_iff, isPositiveIntegralKernel_const_one]

/-- Every Banach `ContractingWith` self-map on a metric space is a Branciari integral-type
contraction for the constant kernel $\varphi \equiv 1$. -/
theorem _root_.ContractingWith.isBranciariContraction_const_one {X : Type*} [MetricSpace X]
    {K : ℝ≥0} {S : X → X} (hS : ContractingWith K S) :
    IsBranciariContraction (fun _ ↦ (1 : ℝ)) K S :=
  isBranciariContraction_const_one_iff.mpr
    ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hS.1, hS.dist_le_mul⟩

/-- Every Kannan contraction with parameter $a \in [0, 1/2)$ is a Rhoades integral-type contraction
for the constant kernel $\varphi \equiv 1$ with contraction constant $k = 2a \in [0, 1)$. -/
theorem IsKannanContraction.isRhoadesIntegralContraction_const_one {X : Type*}
    [PseudoMetricSpace X] {a : ℝ} {S : X → X} (hS : IsKannanContraction a S) :
    IsRhoadesIntegralContraction (fun _ ↦ (1 : ℝ)) (2 * a) S := by
  rcases isKannanContraction_iff.mp hS with ⟨ha0, ha1, hdist⟩
  refine isRhoadesIntegralContraction_const_one_iff.mpr ⟨by linarith, by linarith, fun x y ↦ ?_⟩
  have h1 : dist x (S x) ≤ ciricMax S x y := dist_self_left_le_ciricMax S x y
  have h2 : dist y (S y) ≤ ciricMax S x y := dist_self_right_le_ciricMax S x y
  nlinarith [hdist x y]

end DefinitionsAndHierarchy

/-! ### Rhoades's and Branciari's Fixed-Point Theorems -/

namespace IsRhoadesIntegralContraction

section PseudoMetric

open Filter Function MeasureTheory Set
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ} {S : X → X}

/-- Single-step integral contraction along an orbit:
$\int_0^{d(Sx, S^2 x)} \varphi(t)\,dt \le k \int_0^{d(x, Sx)} \varphi(t)\,dt$. -/
theorem integral_step_le (h : IsRhoadesIntegralContraction φ k S) (x : X) :
    (∫ t in (0 : ℝ)..dist (S x) (S (S x)), φ t) ≤ k * ∫ t in (0 : ℝ)..dist x (S x), φ t := by
  have hm_le : ciricMax S x (S x) ≤ max (dist x (S x)) (dist (S x) (S (S x))) := by
    rw [ciricMax_le_iff]
    refine ⟨le_max_left _ _, le_max_left _ _, le_max_right _ _, ?_⟩
    have htri : dist x (S (S x)) ≤ dist x (S x) + dist (S x) (S (S x)) :=
      dist_triangle x (S x) (S (S x))
    rw [dist_self, add_zero]
    linarith [le_max_left (dist x (S x)) (dist (S x) (S (S x))),
      le_max_right (dist x (S x)) (dist (S x) (S (S x)))]
  have hstep_le : dist (S x) (S (S x)) ≤ dist x (S x) := by
    by_contra! hlt
    have hpos_step : 0 < dist (S x) (S (S x)) := lt_of_le_of_lt dist_nonneg hlt
    have hm_pos : 0 < ciricMax S x (S x) :=
      lt_of_lt_of_le hpos_step (dist_self_right_le_ciricMax S x (S x))
    have hmax : max (dist x (S x)) (dist (S x) (S (S x))) = dist (S x) (S (S x)) :=
      max_eq_right hlt.le
    exact (h.dist_lt_ciricMax hm_pos).not_ge (hm_le.trans_eq hmax)
  have hm_eq : ciricMax S x (S x) ≤ dist x (S x) :=
    hm_le.trans_eq (max_eq_left hstep_le)
  exact (h.integral_dist_le x (S x)).trans (mul_le_mul_of_nonneg_left
    (h.isPositiveIntegralKernel.integral_mono (ciricMax_nonneg S x (S x)) hm_eq) h.k_nonneg)

/-- Iterated step-distance integral decay:
$\int_0^{d(S^n x, S^{n+1} x)} \varphi(t)\,dt \le k^n \int_0^{d(x, Sx)} \varphi(t)\,dt$. -/
theorem integral_iterate_step_le (h : IsRhoadesIntegralContraction φ k S) (x : X) (n : ℕ) :
    (∫ t in (0 : ℝ)..dist (S^[n] x) (S^[n + 1] x), φ t) ≤
      k ^ n * ∫ t in (0 : ℝ)..dist x (S x), φ t := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ih' : (∫ t in (0 : ℝ)..dist (S^[m] x) (S (S^[m] x)), φ t) ≤
        k ^ m * ∫ t in (0 : ℝ)..dist x (S x), φ t := by
      simpa only [iterate_succ_apply' S m x] using ih
    rw [iterate_succ_apply' S (m + 1) x, iterate_succ_apply' S m x, pow_succ', mul_assoc]
    exact (h.integral_step_le (S^[m] x)).trans (mul_le_mul_of_nonneg_left ih' h.k_nonneg)

/-- Consecutive Picard iterate distances converge to zero:
$\lim_{n \to \infty} d(S^n x, S^{n+1} x) = 0$. -/
theorem tendsto_dist_iterate_succ (h : IsRhoadesIntegralContraction φ k S) (x : X) :
    Tendsto (fun n ↦ dist (S^[n] x) (S^[n + 1] x)) atTop (𝓝 0) := by
  refine (h.isPositiveIntegralKernel.tendsto_integral_zero_iff fun _ ↦ dist_nonneg).mp ?_
  have hpow : Tendsto (fun n : ℕ ↦ k ^ n * ∫ t in (0 : ℝ)..dist x (S x), φ t) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.k_nonneg h.k_lt_one).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ h.isPositiveIntegralKernel.integral_nonneg dist_nonneg)
    (h.integral_iterate_step_le x)

/-- Every Picard orbit $\{S^n x : n \in \mathbb{N}\}$ of a Rhoades integral-type contraction on a
pseudometric space is metrically bounded. -/
theorem isBounded_range_iterate (h : IsRhoadesIntegralContraction φ k S) (x : X) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ S^[n] x) := by
  classical
  let seq : ℕ → X := fun n ↦ S^[n] x
  by_contra hunb
  have hex : ∀ N : ℕ, ∃ m : ℕ, N < m ∧ 1 < dist (seq m) (seq N) := by
    intro N
    by_contra! hle
    have hfin : Bornology.IsBounded (seq '' {m : ℕ | m ≤ N}) :=
      ((Set.finite_le_nat N).image seq).isBounded
    have htail : Bornology.IsBounded (seq '' {m : ℕ | N < m}) := by
      refine (Metric.isBounded_closedBall (x := seq N) (r := 1)).subset ?_
      rintro _ ⟨m, hm, rfl⟩
      exact Metric.mem_closedBall.mpr (hle m hm)
    have hcov : Set.range seq ⊆ (seq '' {m : ℕ | m ≤ N}) ∪ (seq '' {m : ℕ | N < m}) := by
      rintro _ ⟨m, rfl⟩
      rcases le_or_gt m N with hm | hm
      · exact Or.inl ⟨m, hm, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
    exact hunb ((hfin.union htail).subset hcov)
  let μ : ℕ → ℕ := fun N ↦ Nat.find (hex N)
  let n : ℕ → ℕ := fun j ↦ μ^[j] 1
  have hn_succ : ∀ j, n (j + 1) = μ (n j) := fun j ↦ iterate_succ_apply' μ j 1
  have hn_lt : ∀ j, n j < n (j + 1) := fun j ↦ by
    rw [hn_succ]; exact (Nat.find_spec (hex (n j))).1
  have hn_gt_dist : ∀ j, 1 < dist (seq (n (j + 1))) (seq (n j)) := fun j ↦ by
    rw [hn_succ]; exact (Nat.find_spec (hex (n j))).2
  have hn_pred_le : ∀ j, dist (seq (n (j + 1) - 1)) (seq (n j)) ≤ 1 := fun j ↦ by
    have hlt := hn_lt j
    rcases (Nat.le_sub_one_of_lt hlt).eq_or_lt with heq | hgt
    · rw [← heq, dist_self]; norm_num
    · have hlt' : n j < μ (n j) := by simpa only [hn_succ] using hlt
      rw [hn_succ] at hgt ⊢
      have hmin := Nat.find_min (hex (n j)) (Nat.sub_lt (Nat.zero_lt_of_lt hlt') zero_lt_one)
      push Not at hmin
      exact hmin hgt
  have hn_ge : ∀ j, j + 1 ≤ n j := fun j ↦ by
    induction j with
    | zero => simp [n]
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hn_lt i))
  have hpred_tend_a : Tendsto (fun j ↦ n j - 1) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.le_sub_one_of_lt (hn_ge j)) tendsto_id
  have hpred_tend_b : Tendsto (fun j ↦ n (j + 1) - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun j ↦ Nat.le_trans (Nat.le_succ j)
        (Nat.le_sub_one_of_lt (lt_of_le_of_lt (hn_ge j) (hn_lt j))))
      tendsto_id
  have hstep : Tendsto (fun m ↦ dist (seq m) (seq (m + 1))) atTop (𝓝 0) :=
    h.tendsto_dist_iterate_succ x
  have hda : Tendsto (fun j ↦ dist (seq (n j - 1)) (seq (n j))) atTop (𝓝 0) := by
    refine (hstep.comp hpred_tend_a).congr fun j ↦ ?_
    dsimp
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 1 j) (hn_ge j))]
  have hdb : Tendsto (fun j ↦ dist (seq (n (j + 1) - 1)) (seq (n (j + 1)))) atTop (𝓝 0) := by
    refine (hstep.comp hpred_tend_b).congr fun j ↦ ?_
    dsimp
    have h1 : 1 ≤ n (j + 1) :=
      Nat.le_trans (Nat.le_add_left 1 (j + 1)) (hn_ge (j + 1))
    rw [Nat.sub_add_cancel h1]
  have hd_prev_tend :
      Tendsto (fun j ↦ dist (seq (n (j + 1) - 1)) (seq (n j - 1))) atTop (𝓝 1) := by
    have hlow : Tendsto (fun j ↦ 1 - dist (seq (n (j + 1) - 1)) (seq (n (j + 1))) -
        dist (seq (n j - 1)) (seq (n j))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hdb).sub hda
    have hupp : Tendsto (fun j ↦ 1 + dist (seq (n j - 1)) (seq (n j))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hda
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun j ↦ ?_) (fun j ↦ ?_)
    · have htri : dist (seq (n (j + 1))) (seq (n j)) ≤
          dist (seq (n (j + 1))) (seq (n (j + 1) - 1)) +
            dist (seq (n (j + 1) - 1)) (seq (n j - 1)) +
            dist (seq (n j - 1)) (seq (n j)) :=
        dist_triangle4 _ _ _ _
      rw [dist_comm (seq (n (j + 1))) (seq (n (j + 1) - 1))] at htri
      linarith [hn_gt_dist j]
    · have htri : dist (seq (n (j + 1) - 1)) (seq (n j - 1)) ≤
          dist (seq (n (j + 1) - 1)) (seq (n j)) + dist (seq (n j)) (seq (n j - 1)) :=
        dist_triangle _ _ _
      rw [dist_comm (seq (n j)) (seq (n j - 1))] at htri
      linarith [hn_pred_le j]
  have hS_a : ∀ j, S (seq (n j - 1)) = seq (n j) := fun j ↦ by
    have h1 : 1 ≤ n j := Nat.le_trans (Nat.le_add_left 1 j) (hn_ge j)
    simpa only [seq, Nat.succ_eq_add_one, Nat.sub_add_cancel h1] using
      (iterate_succ_apply' S (n j - 1) x).symm
  have hS_b : ∀ j, S (seq (n (j + 1) - 1)) = seq (n (j + 1)) := fun j ↦ by
    have h1 : 1 ≤ n (j + 1) := Nat.le_trans (Nat.le_add_left 1 (j + 1)) (hn_ge (j + 1))
    simpa only [seq, Nat.succ_eq_add_one, Nat.sub_add_cancel h1] using
      (iterate_succ_apply' S (n (j + 1) - 1) x).symm
  have hciric_tend :
      Tendsto (fun j ↦ ciricMax S (seq (n (j + 1) - 1)) (seq (n j - 1))) atTop (𝓝 1) := by
    let ub : ℕ → ℝ := fun j ↦
      max (dist (seq (n (j + 1) - 1)) (seq (n j - 1)))
        (max (dist (seq (n (j + 1) - 1)) (seq (n (j + 1))))
          (max (dist (seq (n j - 1)) (seq (n j)))
            (1 + (dist (seq (n j - 1)) (seq (n j)) +
              dist (seq (n (j + 1) - 1)) (seq (n (j + 1)))) / 2)))
    have hub_tend : Tendsto ub atTop (𝓝 1) := by
      have h4 : Tendsto (fun j ↦ 1 + (dist (seq (n j - 1)) (seq (n j)) +
          dist (seq (n (j + 1) - 1)) (seq (n (j + 1)))) / 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add ((hda.add hdb).div_const 2)
      have hm := hd_prev_tend.max (hdb.max (hda.max h4))
      simpa [ub] using hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd_prev_tend hub_tend
      (fun j ↦ dist_le_ciricMax S _ _) fun j ↦ ?_
    rw [ciricMax_le_iff, hS_b j, hS_a j]
    refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
    have htri : dist (seq (n j - 1)) (seq (n (j + 1))) ≤
        dist (seq (n j - 1)) (seq (n j)) + dist (seq (n j)) (seq (n (j + 1) - 1)) +
          dist (seq (n (j + 1) - 1)) (seq (n (j + 1))) :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (seq (n j)) (seq (n (j + 1) - 1))] at htri
    have havg : (dist (seq (n (j + 1) - 1)) (seq (n j)) +
        dist (seq (n j - 1)) (seq (n (j + 1)))) / 2 ≤
        1 + (dist (seq (n j - 1)) (seq (n j)) +
          dist (seq (n (j + 1) - 1)) (seq (n (j + 1)))) / 2 := by
      linarith [hn_pred_le j]
    exact havg.trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hint_le : ∀ j, (∫ t in (0 : ℝ)..1, φ t) ≤
      k * ∫ t in (0 : ℝ)..ciricMax S (seq (n (j + 1) - 1)) (seq (n j - 1)), φ t := fun j ↦ by
    have hmono : (∫ t in (0 : ℝ)..1, φ t) ≤
        ∫ t in (0 : ℝ)..dist (seq (n (j + 1))) (seq (n j)), φ t :=
      h.isPositiveIntegralKernel.integral_mono zero_le_one (hn_gt_dist j).le
    have hcontr := h.integral_dist_le (seq (n (j + 1) - 1)) (seq (n j - 1))
    rw [hS_b j, hS_a j] at hcontr
    exact hmono.trans hcontr
  have hrhs_tend : Tendsto (fun j ↦
      k * ∫ t in (0 : ℝ)..ciricMax S (seq (n (j + 1) - 1)) (seq (n j - 1)), φ t) atTop
      (𝓝 (k * ∫ t in (0 : ℝ)..1, φ t)) :=
    (h.isPositiveIntegralKernel.tendsto_integral zero_le_one
      (Eventually.of_forall fun j ↦ ciricMax_nonneg S _ _) hciric_tend).const_mul k
  have h1_le : (∫ t in (0 : ℝ)..1, φ t) ≤ k * ∫ t in (0 : ℝ)..1, φ t :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend (Eventually.of_forall hint_le)
  have h1_pos : 0 < ∫ t in (0 : ℝ)..1, φ t := h.isPositiveIntegralKernel.integral_pos zero_lt_one
  nlinarith [h.k_lt_one]

/-- Top-down inductive integral bound along a Picard orbit: for any $p \le n < m$, there exist
indices $s, r \in \mathbb{N}$ such that
$\int_0^{d(S^m x, S^n x)} \varphi(t)\,dt \le k^p \int_0^{d(S^r x, S^s x)} \varphi(t)\,dt$. -/
private lemma exists_integral_dist_iterate_le_pow (h : IsRhoadesIntegralContraction φ k S)
    (x : X) (p : ℕ) :
    ∀ {n m : ℕ}, p ≤ n → n < m →
      ∃ s r : ℕ, (∫ t in (0 : ℝ)..dist (S^[m] x) (S^[n] x), φ t) ≤
        k ^ p * ∫ t in (0 : ℝ)..dist (S^[r] x) (S^[s] x), φ t := by
  induction p with
  | zero =>
    intro n m _ _
    exact ⟨n, m, by simp⟩
  | succ p ih =>
    intro n m hpn hnm
    have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_add_left 1 p) hpn
    have hm1 : 1 ≤ m := Nat.le_of_lt (lt_of_le_of_lt hn1 hnm)
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hpn' : p ≤ n' := Nat.le_of_add_le_add_right hpn
    have hnm' : n' < m' := Nat.lt_of_add_lt_add_right hnm
    have hpair : ∃ n₁ m₁ : ℕ, p ≤ n₁ ∧ n₁ < m₁ ∧
        ciricMax S (S^[m'] x) (S^[n'] x) ≤ dist (S^[m₁] x) (S^[n₁] x) := by
      have havg_bound :
          (dist (S^[m'] x) (S (S^[n'] x)) + dist (S^[n'] x) (S (S^[m'] x))) / 2 ≤
            max (dist (S^[m'] x) (S^[n' + 1] x)) (dist (S^[m' + 1] x) (S^[n'] x)) := by
        rw [← iterate_succ_apply' S n' x, ← iterate_succ_apply' S m' x,
          dist_comm (S^[n'] x) (S^[m' + 1] x)]
        linarith [le_max_left (dist (S^[m'] x) (S^[n' + 1] x)) (dist (S^[m' + 1] x) (S^[n'] x)),
          le_max_right (dist (S^[m'] x) (S^[n' + 1] x)) (dist (S^[m' + 1] x) (S^[n'] x))]
      have hd_m' : dist (S^[m'] x) (S (S^[m'] x)) = dist (S^[m' + 1] x) (S^[m'] x) := by
        rw [← iterate_succ_apply' S m' x, dist_comm]
      have hd_n' : dist (S^[n'] x) (S (S^[n'] x)) = dist (S^[n' + 1] x) (S^[n'] x) := by
        rw [← iterate_succ_apply' S n' x, dist_comm]
      have hcm : ciricMax S (S^[m'] x) (S^[n'] x) ≤
          max (dist (S^[m'] x) (S^[n'] x))
            (max (dist (S^[m' + 1] x) (S^[m'] x))
              (max (dist (S^[n' + 1] x) (S^[n'] x))
                (max (dist (S^[m'] x) (S^[n' + 1] x)) (dist (S^[m' + 1] x) (S^[n'] x))))) := by
        rw [ciricMax_le_iff, hd_m', hd_n']
        refine ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
          havg_bound.trans (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))⟩
      simp only [le_max_iff] at hcm
      rcases hcm with h1 | h2 | h3 | h4 | h5
      · exact ⟨n', m', hpn', hnm', h1⟩
      · exact ⟨m', m' + 1, hpn'.trans hnm'.le, Nat.lt_succ_self m', h2⟩
      · exact ⟨n', n' + 1, hpn', Nat.lt_succ_self n', h3⟩
      · rcases (Nat.succ_le_of_lt hnm').eq_or_lt with hsucc_eq | hsucc_lt
        · have h0 : dist (S^[m'] x) (S^[n' + 1] x) = 0 := by
            rw [← hsucc_eq, Nat.succ_eq_add_one, dist_self]
          exact ⟨n', m', hpn', hnm', (h4.trans_eq h0).trans dist_nonneg⟩
        · exact ⟨n' + 1, m', Nat.le_succ_of_le hpn', hsucc_lt, h4⟩
      · exact ⟨n', m' + 1, hpn', Nat.lt_succ_of_lt hnm', h5⟩
    obtain ⟨n₁, m₁, hpn₁, hnm₁, hcm_le⟩ := hpair
    obtain ⟨s, r, hsr⟩ := ih hpn₁ hnm₁
    refine ⟨s, r, ?_⟩
    rw [iterate_succ_apply' S m' x, iterate_succ_apply' S n' x, pow_succ', mul_assoc]
    calc (∫ t in (0 : ℝ)..dist (S (S^[m'] x)) (S (S^[n'] x)), φ t)
        ≤ k * ∫ t in (0 : ℝ)..ciricMax S (S^[m'] x) (S^[n'] x), φ t := h.integral_dist_le _ _
      _ ≤ k * ∫ t in (0 : ℝ)..dist (S^[m₁] x) (S^[n₁] x), φ t :=
          mul_le_mul_of_nonneg_left
            (h.isPositiveIntegralKernel.integral_mono (ciricMax_nonneg S _ _) hcm_le) h.k_nonneg
      _ ≤ k * (k ^ p * ∫ t in (0 : ℝ)..dist (S^[r] x) (S^[s] x), φ t) :=
          mul_le_mul_of_nonneg_left hsr h.k_nonneg

/-- Every Picard orbit $(S^n x)_{n \ge 0}$ of a Rhoades integral-type contraction on a pseudometric
space is a Cauchy sequence. -/
theorem cauchySeq_iterate (h : IsRhoadesIntegralContraction φ k S) (x : X) :
    CauchySeq (fun n : ℕ ↦ S^[n] x) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (h.isBounded_range_iterate x)
  let D : ℝ := max C 0
  have hD0 : 0 ≤ D := le_max_right C 0
  have hdist_le : ∀ r s : ℕ, dist (S^[r] x) (S^[s] x) ≤ D := fun r s ↦
    (hC (Set.mem_range_self r) (Set.mem_range_self s)).trans (le_max_left C 0)
  have hpow : Tendsto (fun p : ℕ ↦ k ^ p * ∫ t in (0 : ℝ)..D, φ t) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h.k_nonneg h.k_lt_one).mul_const _
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε_int : 0 < ∫ t in (0 : ℝ)..ε, φ t := h.isPositiveIntegralKernel.integral_pos hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hpow).2 (∫ t in (0 : ℝ)..ε, φ t) hε_int)
  have hlt_of : ∀ {n m : ℕ}, N ≤ n → n < m → dist (S^[m] x) (S^[n] x) < ε := by
    intro n m hNn hnm
    obtain ⟨s, r, hsr⟩ := h.exists_integral_dist_iterate_le_pow x N hNn hnm
    have hle_D : (∫ t in (0 : ℝ)..dist (S^[m] x) (S^[n] x), φ t) ≤
        k ^ N * ∫ t in (0 : ℝ)..D, φ t :=
      hsr.trans (mul_le_mul_of_nonneg_left
        (h.isPositiveIntegralKernel.integral_mono dist_nonneg (hdist_le r s))
        (pow_nonneg h.k_nonneg N))
    exact h.isPositiveIntegralKernel.lt_of_integral_lt hε.le (hle_D.trans_lt (hN N le_rfl))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · exact hlt_of hn hnm
  · simpa using hε
  · rw [dist_comm]; exact hlt_of hm hmn

/-- Continuity-free fixed-point displacement vanishing: if $(S^n x)_{n \ge 0}$ converges to $b$ in a
pseudometric space, then $d(b, Sb) = 0$ without assuming continuity of $S$. -/
theorem dist_apply_eq_zero_of_tendsto_iterate (h : IsRhoadesIntegralContraction φ k S) {x b : X}
    (htend : Tendsto (fun n ↦ S^[n] x) atTop (𝓝 b)) : dist b (S b) = 0 := by
  have htend_succ : Tendsto (fun n ↦ S^[n + 1] x) atTop (𝓝 b) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hd_nb : Tendsto (fun n ↦ dist (S^[n] x) b) atTop (𝓝 0) := by
    simpa only [dist_self] using htend.dist (tendsto_const_nhds (x := b))
  have hd_step : Tendsto (fun n ↦ dist (S^[n] x) (S (S^[n] x))) atTop (𝓝 0) := by
    simpa only [iterate_succ_apply' S _ x] using h.tendsto_dist_iterate_succ x
  have hd_nSb : Tendsto (fun n ↦ dist (S^[n] x) (S b)) atTop (𝓝 (dist b (S b))) :=
    htend.dist (tendsto_const_nhds (x := S b))
  have hd_bsucc : Tendsto (fun n ↦ dist b (S (S^[n] x))) atTop (𝓝 0) := by
    simpa only [iterate_succ_apply' S _ x, dist_self] using
      (tendsto_const_nhds (x := b)).dist htend_succ
  have hd_succ_Sb : Tendsto (fun n ↦ dist (S (S^[n] x)) (S b)) atTop (𝓝 (dist b (S b))) := by
    simpa only [iterate_succ_apply' S _ x] using htend_succ.dist (tendsto_const_nhds (x := S b))
  have hciric_tend : Tendsto (fun n ↦ ciricMax S (S^[n] x) b) atTop (𝓝 (dist b (S b))) := by
    have havg : Tendsto (fun n ↦ (dist (S^[n] x) (S b) + dist b (S (S^[n] x))) / 2) atTop
        (𝓝 (dist b (S b) / 2)) := by
      simpa only [add_zero] using (hd_nSb.add hd_bsucc).div_const 2
    have hmax := hd_nb.max (hd_step.max ((tendsto_const_nhds (x := dist b (S b))).max havg))
    have hlim_eq : max (0 : ℝ) (max 0 (max (dist b (S b)) (dist b (S b) / 2))) = dist b (S b) := by
      have h1 : max (dist b (S b)) (dist b (S b) / 2) = dist b (S b) :=
        max_eq_left (by linarith [dist_nonneg (x := b) (y := S b)])
      have h2 : max (0 : ℝ) (dist b (S b)) = dist b (S b) := max_eq_right dist_nonneg
      rw [h1, h2, h2]
    simpa only [ciricMax_apply, hlim_eq] using hmax
  have hlhs : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..dist (S (S^[n] x)) (S b), φ t) atTop
      (𝓝 (∫ t in (0 : ℝ)..dist b (S b), φ t)) :=
    h.isPositiveIntegralKernel.tendsto_integral dist_nonneg
      (Eventually.of_forall fun _ ↦ dist_nonneg) hd_succ_Sb
  have hrhs : Tendsto (fun n ↦ k * ∫ t in (0 : ℝ)..ciricMax S (S^[n] x) b, φ t) atTop
      (𝓝 (k * ∫ t in (0 : ℝ)..dist b (S b), φ t)) :=
    (h.isPositiveIntegralKernel.tendsto_integral dist_nonneg
      (Eventually.of_forall fun _ ↦ ciricMax_nonneg S _ _) hciric_tend).const_mul k
  have hle : (∫ t in (0 : ℝ)..dist b (S b), φ t) ≤ k * ∫ t in (0 : ℝ)..dist b (S b), φ t :=
    le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ h.integral_dist_le _ b)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..dist b (S b), φ t :=
    h.isPositiveIntegralKernel.integral_nonneg dist_nonneg
  have heq0 : (∫ t in (0 : ℝ)..dist b (S b), φ t) = 0 := by nlinarith [h.k_lt_one]
  exact (h.isPositiveIntegralKernel.integral_eq_zero_iff dist_nonneg).mp heq0

end PseudoMetric

section Metric

open Filter Function Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {φ : ℝ → ℝ} {k : ℝ} {S : X → X}

/-- In a metric space, the limit of any convergent Picard orbit of a Rhoades integral-type
contraction is a fixed point of $S$, without requiring continuity of $S$. -/
theorem isFixedPt_of_tendsto_iterate (h : IsRhoadesIntegralContraction φ k S) {x b : X}
    (htend : Tendsto (fun n ↦ S^[n] x) atTop (𝓝 b)) : IsFixedPt S b :=
  (dist_eq_zero.mp (h.dist_apply_eq_zero_of_tendsto_iterate htend)).symm

/-- Uniqueness of fixed points for a Rhoades integral-type contraction on a metric space. -/
theorem eq_of_isFixedPt (h : IsRhoadesIntegralContraction φ k S) {b c : X} (hb : IsFixedPt S b)
    (hc : IsFixedPt S c) : b = c := by
  have hcm : ciricMax S b c ≤ dist b c := by
    simp only [ciricMax_le_iff, hb.eq, hc.eq, dist_self]
    refine ⟨le_rfl, dist_nonneg, dist_nonneg, ?_⟩
    rw [dist_comm c b]; linarith
  have hle : (∫ t in (0 : ℝ)..dist b c, φ t) ≤ k * ∫ t in (0 : ℝ)..dist b c, φ t := by
    have hcontr := h.integral_dist_le b c
    rw [hb.eq, hc.eq] at hcontr
    exact hcontr.trans (mul_le_mul_of_nonneg_left
      (h.isPositiveIntegralKernel.integral_mono (ciricMax_nonneg S b c) hcm) h.k_nonneg)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..dist b c, φ t :=
    h.isPositiveIntegralKernel.integral_nonneg dist_nonneg
  have heq0 : (∫ t in (0 : ℝ)..dist b c, φ t) = 0 := by nlinarith [h.k_lt_one]
  exact dist_eq_zero.mp ((h.isPositiveIntegralKernel.integral_eq_zero_iff dist_nonneg).mp heq0)

variable [CompleteSpace X] [Nonempty X]

/-- Rhoades's fixed-point theorem: every Rhoades integral-type contraction on a nonempty complete
metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsRhoadesIntegralContraction φ k S) :
    ∃! b : X, IsFixedPt S b := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfix : IsFixedPt S b := h.isFixedPt_of_tendsto_iterate hb
  exact ⟨b, hfix, fun c hc ↦ h.eq_of_isFixedPt hc hfix⟩

/-- Distinguished unique fixed point of a Rhoades integral-type contraction on a nonempty complete
metric space. -/
@[expose]
noncomputable def fixedPoint (h : IsRhoadesIntegralContraction φ k S) : X :=
  h.existsUnique_fixedPt.choose

/-- Explicit definition of `IsRhoadesIntegralContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsRhoadesIntegralContraction φ k S) :
    h.fixedPoint = h.existsUnique_fixedPt.choose :=
  rfl

/-- `IsRhoadesIntegralContraction.fixedPoint` is a fixed point of $S$. -/
@[simp]
theorem isFixedPt_fixedPoint (h : IsRhoadesIntegralContraction φ k S) :
    IsFixedPt S h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsRhoadesIntegralContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsRhoadesIntegralContraction φ k S) {c : X}
    (hc : IsFixedPt S c) : c = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 c hc

/-- The fixed-point set of a Rhoades integral-type contraction on a nonempty complete metric space
is the singleton `{h.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (h : IsRhoadesIntegralContraction φ k S) :
    fixedPoints S = {h.fixedPoint} :=
  Set.ext fun _ ↦
    ⟨fun hc ↦ h.eq_fixedPoint_of_isFixedPt hc, fun hc ↦ hc.symm ▸ h.isFixedPt_fixedPoint⟩

/-- Every Picard orbit of a Rhoades integral-type contraction on a nonempty complete metric space
converges to `IsRhoadesIntegralContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsRhoadesIntegralContraction φ k S) (x : X) :
    Tendsto (fun n ↦ S^[n] x) atTop (𝓝 h.fixedPoint) := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x)
  rwa [← h.eq_fixedPoint_of_isFixedPt (h.isFixedPt_of_tendsto_iterate hb)]

/-- Combined Rhoades fixed-point and global Picard convergence theorem: there exists a unique
$b \in X$ fixed by $S$ to which every Picard orbit $(S^n x)_{n \ge 0}$ converges. -/
theorem existsUnique_fixedPt_and_tendsto_iterate (h : IsRhoadesIntegralContraction φ k S) :
    ∃! b : X, IsFixedPt S b ∧ ∀ x : X, Tendsto (fun n ↦ S^[n] x) atTop (𝓝 b) :=
  ⟨h.fixedPoint, ⟨h.isFixedPt_fixedPoint, h.tendsto_iterate⟩,
    fun _ hc ↦ h.eq_fixedPoint_of_isFixedPt hc.1⟩

end Metric

end IsRhoadesIntegralContraction

namespace IsBranciariContraction

open Filter Function Set
open scoped Topology

/-- Every Picard orbit $(S^n x)_{n \ge 0}$ of a Branciari integral-type contraction on a
pseudometric space is a Cauchy sequence. -/
theorem cauchySeq_iterate {X : Type*} [PseudoMetricSpace X] {φ : ℝ → ℝ} {k : ℝ} {S : X → X}
    (h : IsBranciariContraction φ k S) (x : X) : CauchySeq (fun n : ℕ ↦ S^[n] x) :=
  h.isRhoadesIntegralContraction.cauchySeq_iterate x

section Metric

variable {X : Type*} [MetricSpace X] {φ : ℝ → ℝ} {k : ℝ} {S : X → X}

/-- Uniqueness of fixed points for a Branciari integral-type contraction on a metric space. -/
theorem eq_of_isFixedPt (h : IsBranciariContraction φ k S) {b c : X} (hb : IsFixedPt S b)
    (hc : IsFixedPt S c) : b = c :=
  h.isRhoadesIntegralContraction.eq_of_isFixedPt hb hc

variable [CompleteSpace X] [Nonempty X]

/-- Branciari's fixed-point theorem: every Branciari integral-type contraction on a nonempty
complete metric space admits a unique fixed point. -/
theorem existsUnique_fixedPt (h : IsBranciariContraction φ k S) : ∃! b : X, IsFixedPt S b :=
  h.isRhoadesIntegralContraction.existsUnique_fixedPt

/-- Distinguished unique fixed point of a Branciari integral-type contraction on a nonempty
complete metric space. -/
@[expose]
noncomputable def fixedPoint (h : IsBranciariContraction φ k S) : X :=
  h.isRhoadesIntegralContraction.fixedPoint

/-- Explicit definition of `IsBranciariContraction.fixedPoint`. -/
lemma fixedPoint_def (h : IsBranciariContraction φ k S) :
    h.fixedPoint = h.isRhoadesIntegralContraction.fixedPoint :=
  rfl

/-- `IsBranciariContraction.fixedPoint` is a fixed point of $S$. -/
@[simp]
theorem isFixedPt_fixedPoint (h : IsBranciariContraction φ k S) : IsFixedPt S h.fixedPoint :=
  h.isRhoadesIntegralContraction.isFixedPt_fixedPoint

/-- Uniqueness characterization of `IsBranciariContraction.fixedPoint`. -/
theorem eq_fixedPoint_of_isFixedPt (h : IsBranciariContraction φ k S) {c : X}
    (hc : IsFixedPt S c) : c = h.fixedPoint :=
  h.isRhoadesIntegralContraction.eq_fixedPoint_of_isFixedPt hc

/-- The fixed-point set of a Branciari integral-type contraction on a nonempty complete metric
space is the singleton `{h.fixedPoint}`. -/
theorem fixedPoints_eq_singleton (h : IsBranciariContraction φ k S) :
    fixedPoints S = {h.fixedPoint} :=
  h.isRhoadesIntegralContraction.fixedPoints_eq_singleton

/-- Every Picard orbit of a Branciari integral-type contraction on a nonempty complete metric space
converges to `IsBranciariContraction.fixedPoint`. -/
theorem tendsto_iterate (h : IsBranciariContraction φ k S) (x : X) :
    Tendsto (fun n ↦ S^[n] x) atTop (𝓝 h.fixedPoint) :=
  h.isRhoadesIntegralContraction.tendsto_iterate x

/-- Combined Branciari fixed-point and global Picard convergence theorem: there exists a unique
$b \in X$ fixed by $S$ to which every Picard orbit $(S^n x)_{n \ge 0}$ converges. -/
theorem existsUnique_fixedPt_and_tendsto_iterate (h : IsBranciariContraction φ k S) :
    ∃! b : X, IsFixedPt S b ∧ ∀ x : X, Tendsto (fun n ↦ S^[n] x) atTop (𝓝 b) :=
  h.isRhoadesIntegralContraction.existsUnique_fixedPt_and_tendsto_iterate

end Metric

end IsBranciariContraction

/-! ### Separating Witnesses, Non-Constant Linear Kernel, and Sharpness at $k = 1$ -/

section Witnesses

open Function MeasureTheory
open scoped Topology

/-- `kannanDiscontinuousMap` on $\mathbb{R}$ is a Rhoades integral-type contraction with constant
kernel $\varphi \equiv 1$ and contraction constant $k = 1/2$. -/
theorem isRhoadesIntegralContraction_kannanDiscontinuousMap :
    IsRhoadesIntegralContraction (fun _ ↦ (1 : ℝ)) (1 / 2) kannanDiscontinuousMap := by
  convert isKannanContraction_kannanDiscontinuousMap.isRhoadesIntegralContraction_const_one
    using 1
  norm_num

/-- `kannanDiscontinuousMap` fails `IsBranciariContraction` for every kernel $\varphi$ and every
constant $k \in \mathbb{R}$, because every Branciari contraction is continuous. -/
theorem not_isBranciariContraction_kannanDiscontinuousMap (φ : ℝ → ℝ) (k : ℝ) :
    ¬ IsBranciariContraction φ k kannanDiscontinuousMap :=
  fun h ↦ not_continuous_kannanDiscontinuousMap h.continuous

/-- Separating witness on a `Nontrivial` complete metric space: there exists a discontinuous
Rhoades integral-type contraction that fails `IsBranciariContraction` for every $(\psi, c)$. -/
theorem exists_nontrivial_discontinuous_isRhoadesIntegralContraction :
    ∃ (X : Type) (m : MetricSpace X) (φ : ℝ → ℝ) (k : ℝ) (S : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        ¬ Continuous[m.toUniformSpace.toTopologicalSpace, m.toUniformSpace.toTopologicalSpace] S ∧
        (∀ ψ c, ¬ @IsBranciariContraction X m.toPseudoMetricSpace ψ c S) ∧
        @IsRhoadesIntegralContraction X m.toPseudoMetricSpace φ k S :=
  ⟨ℝ, inferInstance, fun _ ↦ 1, 1 / 2, kannanDiscontinuousMap, inferInstance, inferInstance,
    not_continuous_kannanDiscontinuousMap, not_isBranciariContraction_kannanDiscontinuousMap,
    isRhoadesIntegralContraction_kannanDiscontinuousMap⟩

/-- Evaluation of the primitive of the linear kernel $\varphi(t) = 2t$: $\int_0^a 2t\,dt = a^2$. -/
@[simp]
theorem integral_two_mul_id (a : ℝ) : (∫ t in (0 : ℝ)..a, 2 * t) = a ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The non-constant linear function $\varphi(t) = 2t$ is a positive integral kernel on
$[0, \infty)$. -/
theorem isPositiveIntegralKernel_two_mul_id :
    IsPositiveIntegralKernel (fun t : ℝ ↦ 2 * t) :=
  ⟨fun a _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 a,
    fun _ ht ↦ by positivity,
    fun ε hε ↦ by rw [integral_two_mul_id]; positivity⟩

/-- Concrete non-constant-kernel witness: $S(x) = x / 2$ on $\mathbb{R}$ is a Branciari
integral-type contraction with linear kernel $\varphi(t) = 2t$ and constant $k = 1/4$. -/
theorem isBranciariContraction_two_mul_id_half :
    IsBranciariContraction (fun t : ℝ ↦ 2 * t) (1 / 4) (fun x : ℝ ↦ x / 2) := by
  refine ⟨by norm_num, by norm_num, isPositiveIntegralKernel_two_mul_id, fun x y ↦ ?_⟩
  rw [integral_two_mul_id, integral_two_mul_id, Real.dist_eq, Real.dist_eq]
  have hsub : x / 2 - y / 2 = (x - y) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow, sq_abs]
  linarith

/-- At the boundary value $k = 1$, the unit translation $x \mapsto x + 1$ on $\mathbb{R}$ satisfies
$\int_0^{d(x+1, y+1)} \varphi(t)\,dt = 1 \cdot \int_0^{d(x, y)} \varphi(t)\,dt$ for every
$\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem integral_dist_add_one_eq (φ : ℝ → ℝ) (x y : ℝ) :
    (∫ t in (0 : ℝ)..dist (x + 1) (y + 1), φ t) = 1 * ∫ t in (0 : ℝ)..dist x y, φ t := by
  have hd : dist (x + 1) (y + 1) = dist x y := by simp [Real.dist_eq]
  rw [hd, one_mul]

/-- At the boundary value $k = 1$, the unit translation $S(x) = x + 1$ on $\mathbb{R}$ satisfies
Rhoades's integral inequality for every positive integral kernel $\varphi$. -/
theorem integral_dist_add_one_le_ciricMax {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ)
    (x y : ℝ) :
    (∫ t in (0 : ℝ)..dist (x + 1) (y + 1), φ t) ≤
      1 * ∫ t in (0 : ℝ)..ciricMax (fun u : ℝ ↦ u + 1) x y, φ t := by
  rw [integral_dist_add_one_eq, one_mul, one_mul]
  exact hφ.integral_mono dist_nonneg (dist_le_ciricMax (fun u : ℝ ↦ u + 1) x y)

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ admits no fixed point, witnessing the
sharpness of $k < 1$ in Branciari's and Rhoades's fixed-point theorems. -/
theorem not_exists_fixedPt_add_one : ¬ ∃ b : ℝ, IsFixedPt (fun x : ℝ ↦ x + 1) b := by
  rintro ⟨b, hb⟩
  have h1 : b + 1 = b := hb
  linarith

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ fails `IsRhoadesIntegralContraction` for
every kernel $\varphi$ and constant $k$. -/
theorem not_isRhoadesIntegralContraction_add_one (φ : ℝ → ℝ) (k : ℝ) :
    ¬ IsRhoadesIntegralContraction φ k (fun x : ℝ ↦ x + 1) :=
  fun h ↦ not_exists_fixedPt_add_one ⟨h.fixedPoint, h.isFixedPt_fixedPoint⟩

/-- The unit translation $x \mapsto x + 1$ on $\mathbb{R}$ fails `IsBranciariContraction` for every
kernel $\varphi$ and constant $k$. -/
theorem not_isBranciariContraction_add_one (φ : ℝ → ℝ) (k : ℝ) :
    ¬ IsBranciariContraction φ k (fun x : ℝ ↦ x + 1) :=
  fun h ↦ not_isRhoadesIntegralContraction_add_one φ k h.isRhoadesIntegralContraction

end Witnesses
