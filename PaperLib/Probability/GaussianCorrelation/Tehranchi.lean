module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Tehranchi's Strong Gaussian Correlation Conjecture

Royen's Gaussian correlation inequality (2014) states that any two origin-symmetric convex sets
$K, T \subseteq \mathbb{R}^d$ satisfy $\gamma_d(K)\,\gamma_d(T) \le \gamma_d(K \cap T)$ under the
standard Gaussian probability measure $\gamma_d$. Tehranchi (2017) proposed a sharper inequality
incorporating the Minkowski sum $K + T$: for every $d > 0$ and all origin-symmetric convex sets
$K, T \subseteq \mathbb{R}^d$,
$$
  \gamma_d(K)\,\gamma_d(T) \le \gamma_d(K + T)\,\gamma_d(K \cap T).
$$
Since $\gamma_d(K + T) \le 1$, this conjectural inequality strengthens Royen's theorem whenever
$K + T$ has Gaussian measure strictly less than $1$.

Following Mathlib's `RiemannHypothesis` pattern, this module defines the fixed-dimension statement
`ProbabilityTheory.TehranchiGaussianCorrelationConjectureAt` and the full open problem
`ProbabilityTheory.TehranchiGaussianCorrelationConjecture` strictly as `Prop` predicates (never as
axioms), and proves under standard Lean axioms:

1. **Unconditional low-dimensional cases** ($d = 0$ and $d = 1$): in dimension $0$, every subset of
   $\mathbb{R}^0$ is either $\emptyset$ or $\mathbb{R}^0$; in dimension $1$, any two
   origin-symmetric convex subsets of $\mathbb{R}^1$ are nested ($K \subseteq T$ or
   $T \subseteq K$), and when $K$ is nonempty we have $0 \in K$, hence $T \subseteq K + T$ and
   $K \cap T = K$. Consequently, `TehranchiGaussianCorrelationConjecture` is equivalent to
   `∀ d : ℕ, TehranchiGaussianCorrelationConjectureAt d`.
2. **Conditional corollaries** assuming `(h : TehranchiGaussianCorrelationConjecture)`:
   coordinate-free transfer to `stdGaussian E` on any finite-dimensional real inner product space
   $E$ via an orthonormal basis isometry, recovery of Royen's inequality from
   $\gamma_E(K + T) \le 1$, and the quantitative correlation gap lower bound
   $$
     \left(\frac{1}{\gamma_E(K + T)} - 1\right) \gamma_E(K)\,\gamma_E(T)
       \le \gamma_E(K \cap T) - \gamma_E(K)\,\gamma_E(T)
   $$
   whenever $\gamma_E(K + T) > 0$.
3. **Sharpness counterexample** in dimension $1$: failure of the inequality without origin-symmetry
   on $K = [1, 2]$ and $T = [-2, -1]$, where $K \cap T = \emptyset$ forces
   $\gamma_1(K + T)\,\gamma_1(K \cap T) = 0 < \gamma_1(K)\,\gamma_1(T)$.

## References

* Michael R. Tehranchi, *Inequalities for the Gaussian measure of convex sets*, Electron. Commun.
  Probab. **22** (2017), no. 51, 1–7.
* Thomas Royen, *A simple proof of the Gaussian correlation conjecture extended to some
  multivariate gamma distributions*, Far East J. Theor. Stat. **48** (2014), no. 2, 139–145.
* Rotem Assouline, Arnon Chor, Shay Sadovsky, *A refinement of the \v{S}id\'ak-Khatri inequality
  and a strong Gaussian correlation conjecture*, arXiv:2407.15684 (2024) (source licensed under
  CC BY 4.0).

## Main declarations

- `ProbabilityTheory.TehranchiGaussianCorrelationConjectureAt`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjectureAt_def`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjectureAt_iff`: fixed-dimension Tehranchi
  strong Gaussian correlation predicate on `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.TehranchiGaussianCorrelationConjecture`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjecture_def`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjecture_iff`: Tehranchi's strong Gaussian
  correlation conjecture across all positive dimensions `d > 0`.
- `ProbabilityTheory.stdGaussian_mul_le_add_mul_inter_fin_zero`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjectureAt_zero`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjecture_iff_forall`,
  `ProbabilityTheory.stdGaussian_mul_le_add_mul_inter_fin_one`,
  `ProbabilityTheory.tehranchiGaussianCorrelationConjectureAt_one`: unconditional proofs in
  dimensions `0` and `1` and equivalence across all `d : ℕ`.
- `ProbabilityTheory.TehranchiGaussianCorrelationConjecture.stdGaussian_mul_le_add_mul_inter`,
  `ProbabilityTheory.TehranchiGaussianCorrelationConjecture.stdGaussian_mul_le_inter`,
  `ProbabilityTheory.TehranchiGaussianCorrelationConjecture.quantitative_gap_le`: conditional
  coordinate-free transfer, recovery of Royen's inequality, and quantitative correlation gap bound.
- `ProbabilityTheory.tehranchi_not_symmetric_counterexample`: non-symmetric sharpness
  counterexample on `EuclideanSpace ℝ (Fin 1)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace ProbabilityTheory

/-! ### Conjecture Definitions -/

section ConjectureDefs

/-- **Tehranchi's strong Gaussian correlation conjecture in dimension `d`** (Michael R. Tehranchi,
*Inequalities for the Gaussian measure of convex sets*, Electron. Commun. Probab. **22** (2017),
no. 51, 1–7): for all convex, origin-symmetric subsets `K` and `T` of `EuclideanSpace ℝ (Fin d)`,
`γ_d(K) * γ_d(T) ≤ γ_d(K + T) * γ_d(K ∩ T)`. -/
def TehranchiGaussianCorrelationConjectureAt (d : ℕ) : Prop :=
  ∀ K T : Set (EuclideanSpace ℝ (Fin d)),
    Convex ℝ K → (∀ x ∈ K, -x ∈ K) → Convex ℝ T → (∀ x ∈ T, -x ∈ T) →
      stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
        stdGaussian (EuclideanSpace ℝ (Fin d)) (K + T) *
          stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T)

/-- Definitional equality for `ProbabilityTheory.TehranchiGaussianCorrelationConjectureAt`. -/
theorem tehranchiGaussianCorrelationConjectureAt_def (d : ℕ) :
    TehranchiGaussianCorrelationConjectureAt d =
      (∀ K T : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ K → (∀ x ∈ K, -x ∈ K) → Convex ℝ T → (∀ x ∈ T, -x ∈ T) →
          stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
            stdGaussian (EuclideanSpace ℝ (Fin d)) (K + T) *
              stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T)) :=
  propext Iff.rfl

/-- Logical characterization of `ProbabilityTheory.TehranchiGaussianCorrelationConjectureAt`. -/
theorem tehranchiGaussianCorrelationConjectureAt_iff {d : ℕ} :
    TehranchiGaussianCorrelationConjectureAt d ↔
      ∀ K T : Set (EuclideanSpace ℝ (Fin d)),
        Convex ℝ K → (∀ x ∈ K, -x ∈ K) → Convex ℝ T → (∀ x ∈ T, -x ∈ T) →
          stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) T ≤
            stdGaussian (EuclideanSpace ℝ (Fin d)) (K + T) *
              stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ T) :=
  Iff.rfl

/-- **Tehranchi's strong Gaussian correlation conjecture** (open problem; Michael R. Tehranchi,
*Inequalities for the Gaussian measure of convex sets*, Electron. Commun. Probab. **22** (2017),
no. 51, 1–7): `TehranchiGaussianCorrelationConjectureAt d` holds in every positive dimension
`d > 0`. Formalized strictly as a `Prop` predicate (never as an axiom). -/
def TehranchiGaussianCorrelationConjecture : Prop :=
  ∀ d : ℕ, 0 < d → TehranchiGaussianCorrelationConjectureAt d

/-- Definitional equality for `ProbabilityTheory.TehranchiGaussianCorrelationConjecture`. -/
theorem tehranchiGaussianCorrelationConjecture_def :
    TehranchiGaussianCorrelationConjecture =
      (∀ d : ℕ, 0 < d → TehranchiGaussianCorrelationConjectureAt d) :=
  propext Iff.rfl

/-- Logical characterization of `ProbabilityTheory.TehranchiGaussianCorrelationConjecture`. -/
theorem tehranchiGaussianCorrelationConjecture_iff :
    TehranchiGaussianCorrelationConjecture ↔
      ∀ d : ℕ, 0 < d → TehranchiGaussianCorrelationConjectureAt d :=
  Iff.rfl

end ConjectureDefs

/-! ### Unconditional Low-Dimensional Theorems (`d = 0` and `d = 1`) -/

section LowDimensional

/-- Unconditional validity of the strong Gaussian correlation inequality on
`EuclideanSpace ℝ (Fin 0)`: since `EuclideanSpace ℝ (Fin 0)` is a subsingleton, every subset is
either `∅` or `Set.univ`, so the inequality holds for all subsets `K` and `T` without convexity or
symmetry assumptions. -/
theorem stdGaussian_mul_le_add_mul_inter_fin_zero
    {K T : Set (EuclideanSpace ℝ (Fin 0))} :
    stdGaussian (EuclideanSpace ℝ (Fin 0)) K * stdGaussian (EuclideanSpace ℝ (Fin 0)) T ≤
      stdGaussian (EuclideanSpace ℝ (Fin 0)) (K + T) *
        stdGaussian (EuclideanSpace ℝ (Fin 0)) (K ∩ T) := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun x y ↦ by ext i; exact Fin.elim0 i⟩
  by_cases hK : K.Nonempty
  · by_cases hT : T.Nonempty
    · obtain ⟨x, hx⟩ := hK
      obtain ⟨y, hy⟩ := hT
      have hK_univ : K = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ by rwa [hsub.elim z x]
      have hT_univ : T = Set.univ :=
        Set.eq_univ_of_forall fun z ↦ by rwa [hsub.elim z y]
      have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) + Set.univ = Set.univ := by
        ext z
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, trivial, z, trivial, zero_add z⟩⟩
      rw [hK_univ, hT_univ, huniv, Set.univ_inter]
    · rw [Set.not_nonempty_iff_eq_empty.mp hT]
      simp
  · rw [Set.not_nonempty_iff_eq_empty.mp hK]
    simp

/-- `TehranchiGaussianCorrelationConjectureAt 0` holds unconditionally. -/
theorem tehranchiGaussianCorrelationConjectureAt_zero :
    TehranchiGaussianCorrelationConjectureAt 0 :=
  fun _ _ _ _ _ _ ↦ stdGaussian_mul_le_add_mul_inter_fin_zero

/-- Since `TehranchiGaussianCorrelationConjectureAt 0` holds unconditionally,
`TehranchiGaussianCorrelationConjecture` is equivalent to validity across all dimensions `d : ℕ`. -/
theorem tehranchiGaussianCorrelationConjecture_iff_forall :
    TehranchiGaussianCorrelationConjecture ↔
      ∀ d : ℕ, TehranchiGaussianCorrelationConjectureAt d := by
  rw [tehranchiGaussianCorrelationConjecture_iff]
  constructor
  · intro h d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact tehranchiGaussianCorrelationConjectureAt_zero
    · exact h d hd
  · exact fun h d _ ↦ h d

private lemma mem_of_abs_le_of_convex_symmetric_fin_one
    {S : Set (EuclideanSpace ℝ (Fin 1))} (hS_conv : Convex ℝ S) (hS_sym : ∀ x ∈ S, -x ∈ S)
    {z w : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ S) (hwz : |w 0| ≤ |z 0|) :
    w ∈ S := by
  by_cases hz0 : z 0 = 0
  · have hw0 : w 0 = 0 := abs_nonpos_iff.mp (by simpa [hz0] using hwz)
    have hweq : w = z := by
      ext i
      rw [Fin.eq_zero i, hw0, hz0]
    rwa [hweq]
  · have habs : |w 0 / z 0| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr hz0)).mpr hwz
    obtain ⟨hge, hle⟩ := abs_le.mp habs
    have ha : 0 ≤ (1 + w 0 / z 0) / 2 := by linarith
    have hb : 0 ≤ (1 - w 0 / z 0) / 2 := by linarith
    have hab : (1 + w 0 / z 0) / 2 + (1 - w 0 / z 0) / 2 = 1 := by ring
    have hcomb : ((1 + w 0 / z 0) / 2) • z + ((1 - w 0 / z 0) / 2) • (-z) = w := by
      ext i
      rw [Fin.eq_zero i]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      calc
        (1 + w 0 / z 0) / 2 * z 0 + (1 - w 0 / z 0) / 2 * -z 0
            = (w 0 / z 0) * z 0 := by ring
        _ = w 0 := div_mul_cancel₀ (w 0) hz0
    rw [← hcomb]
    exact hS_conv hz (hS_sym z hz) ha hb hab

private lemma subset_or_subset_of_convex_symmetric_fin_one
    {K T : Set (EuclideanSpace ℝ (Fin 1))}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T) :
    K ⊆ T ∨ T ⊆ K := by
  by_cases hKT : K ⊆ T
  · exact Or.inl hKT
  · refine Or.inr fun y hy ↦ ?_
    obtain ⟨x, hxK, hxT⟩ := Set.not_subset.mp hKT
    rcases le_total |x 0| |y 0| with hxy | hyx
    · exact False.elim (hxT (mem_of_abs_le_of_convex_symmetric_fin_one hT_conv hT_sym hy hxy))
    · exact mem_of_abs_le_of_convex_symmetric_fin_one hK_conv hK_sym hxK hyx

private lemma measure_mul_le_add_mul_inter_of_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] (μ : Measure E) {K T : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K) (hKT : K ⊆ T) :
    μ K * μ T ≤ μ (K + T) * μ (K ∩ T) := by
  by_cases hK_ne : K.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hK_ne
    have h0K : (0 : E) ∈ K := by
      have hmid := hK_conv hx₀ (hK_sym x₀ hx₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa [← smul_add] using hmid
    have hT_sub : T ⊆ K + T := fun y hy ↦ ⟨0, h0K, y, hy, zero_add y⟩
    have hK_inter : K ∩ T = K := Set.inter_eq_self_of_subset_left hKT
    rw [hK_inter, mul_comm (μ K) (μ T)]
    exact mul_le_mul' (measure_mono (μ := μ) hT_sub) le_rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne, measure_empty, zero_mul]
    exact zero_le

/-- Unconditional one-dimensional strong Gaussian correlation inequality: for any two convex,
origin-symmetric subsets `K` and `T` of `EuclideanSpace ℝ (Fin 1)`,
`γ₁(K) * γ₁(T) ≤ γ₁(K + T) * γ₁(K ∩ T)`. -/
theorem stdGaussian_mul_le_add_mul_inter_fin_one
    {K T : Set (EuclideanSpace ℝ (Fin 1))}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T) :
    stdGaussian (EuclideanSpace ℝ (Fin 1)) K * stdGaussian (EuclideanSpace ℝ (Fin 1)) T ≤
      stdGaussian (EuclideanSpace ℝ (Fin 1)) (K + T) *
        stdGaussian (EuclideanSpace ℝ (Fin 1)) (K ∩ T) := by
  rcases subset_or_subset_of_convex_symmetric_fin_one hK_conv hK_sym hT_conv hT_sym with hKT | hTK
  · exact measure_mul_le_add_mul_inter_of_subset _ hK_conv hK_sym hKT
  · rw [mul_comm, add_comm, Set.inter_comm]
    exact measure_mul_le_add_mul_inter_of_subset _ hT_conv hT_sym hTK

/-- `TehranchiGaussianCorrelationConjectureAt 1` holds unconditionally. -/
theorem tehranchiGaussianCorrelationConjectureAt_one :
    TehranchiGaussianCorrelationConjectureAt 1 :=
  fun _ _ hK_conv hK_sym hT_conv hT_sym ↦
    stdGaussian_mul_le_add_mul_inter_fin_one hK_conv hK_sym hT_conv hT_sym

end LowDimensional

/-! ### Conditional Corollaries Under `TehranchiGaussianCorrelationConjecture` -/

section ConditionalCorollaries

/-- Coordinate-free transfer of `TehranchiGaussianCorrelationConjecture` to any finite-dimensional
real inner product space `E`: for all convex, origin-symmetric sets `K, T : Set E`,
`stdGaussian E K * stdGaussian E T ≤ stdGaussian E (K + T) * stdGaussian E (K ∩ T)`. -/
theorem TehranchiGaussianCorrelationConjecture.stdGaussian_mul_le_add_mul_inter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h : TehranchiGaussianCorrelationConjecture) {K T : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T) :
    stdGaussian E K * stdGaussian E T ≤ stdGaussian E (K + T) * stdGaussian E (K ∩ T) := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hmap : ∀ S : Set E,
      stdGaussian E S = stdGaussian (EuclideanSpace ℝ (Fin d)) (e ⁻¹' S) := fun S ↦ by
    rw [← stdGaussian_map e, ← e.coe_toMeasurableEquiv, MeasurableEquiv.map_apply]
  have hpre_add : e ⁻¹' (K + T) = e ⁻¹' K + e ⁻¹' T := by
    ext z
    simp only [mem_preimage, mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨e.symm x, by simpa using hx, e.symm y, by simpa using hy, ?_⟩
      apply e.injective
      simpa [map_add] using hxy
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨e u, hu, e v, hv, (map_add e u v).symm⟩
  rw [hmap K, hmap T, hmap (K + T), hmap (K ∩ T), hpre_add, Set.preimage_inter]
  exact tehranchiGaussianCorrelationConjecture_iff_forall.mp h d (e ⁻¹' K) (e ⁻¹' T)
    (hK_conv.linear_preimage e.toLinearMap)
    (fun x hx ↦ by simpa [map_neg] using hK_sym (e x) hx)
    (hT_conv.linear_preimage e.toLinearMap)
    (fun x hx ↦ by simpa [map_neg] using hT_sym (e x) hx)

/-- Recovery of Royen's Gaussian correlation inequality for `stdGaussian E` from
`TehranchiGaussianCorrelationConjecture` via `stdGaussian E (K + T) ≤ 1`. -/
theorem TehranchiGaussianCorrelationConjecture.stdGaussian_mul_le_inter
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h : TehranchiGaussianCorrelationConjecture) {K T : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T) :
    stdGaussian E K * stdGaussian E T ≤ stdGaussian E (K ∩ T) := by
  calc
    stdGaussian E K * stdGaussian E T
        ≤ stdGaussian E (K + T) * stdGaussian E (K ∩ T) :=
          h.stdGaussian_mul_le_add_mul_inter hK_conv hK_sym hT_conv hT_sym
    _ ≤ 1 * stdGaussian E (K ∩ T) := mul_le_mul' prob_le_one le_rfl
    _ = stdGaussian E (K ∩ T) := one_mul _

/-- Quantitative Gaussian correlation gap bound under `TehranchiGaussianCorrelationConjecture`:
for convex, origin-symmetric sets `K, T : Set E` with `0 < (stdGaussian E).real (K + T)`,
`(1 / (stdGaussian E).real (K + T) - 1) * ((stdGaussian E).real K * (stdGaussian E).real T) ≤
(stdGaussian E).real (K ∩ T) - (stdGaussian E).real K * (stdGaussian E).real T`. -/
theorem TehranchiGaussianCorrelationConjecture.quantitative_gap_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (h : TehranchiGaussianCorrelationConjecture) {K T : Set E}
    (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hT_conv : Convex ℝ T) (hT_sym : ∀ x ∈ T, -x ∈ T)
    (hpos : 0 < (stdGaussian E).real (K + T)) :
    (1 / (stdGaussian E).real (K + T) - 1) *
        ((stdGaussian E).real K * (stdGaussian E).real T) ≤
      (stdGaussian E).real (K ∩ T) -
        (stdGaussian E).real K * (stdGaussian E).real T := by
  have hineq := h.stdGaussian_mul_le_add_mul_inter hK_conv hK_sym hT_conv hT_sym
  have hfin : stdGaussian E (K + T) * stdGaussian E (K ∩ T) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hreal : (stdGaussian E).real K * (stdGaussian E).real T ≤
      (stdGaussian E).real (K + T) * (stdGaussian E).real (K ∩ T) := by
    simpa only [Measure.real_def, ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hineq
  have hdiv : 1 / (stdGaussian E).real (K + T) *
      ((stdGaussian E).real K * (stdGaussian E).real T) ≤
        (stdGaussian E).real (K ∩ T) := by
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  linarith

end ConditionalCorollaries

/-! ### Sharpness Counterexample -/

section Witnesses

private lemma stdGaussian_fin_one_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) {x | x 0 ∈ Set.Icc a b} := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (a + b) / 2
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo a b}
  have hU_open : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hx₀U : x₀ ∈ U := by
    change (a + b) / 2 ∈ Set.Ioo a b
    exact ⟨by linarith, by linarith⟩
  have hx₀_supp : x₀ ∈ (stdGaussian (EuclideanSpace ℝ (Fin 1))).support := by
    simp [TauCeti.Probability.support_stdGaussian]
  have hU_pos : 0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) U :=
    (Measure.mem_support_iff_forall x₀).mp hx₀_supp U (hU_open.mem_nhds hx₀U)
  exact hU_pos.trans_le (measure_mono fun x hx ↦ Ioo_subset_Icc_self hx)

/-- Hypothesis-sharpness counterexample showing that origin-symmetry is essential in Tehranchi's
strong Gaussian correlation inequality: on `EuclideanSpace ℝ (Fin 1)`, the convex intervals
`K = {x | x 0 ∈ [1, 2]}` and `T = {x | x 0 ∈ [-2, -1]}` satisfy `K ∩ T = ∅`, so
`γ₁(K + T) * γ₁(K ∩ T) = 0 < γ₁ K * γ₁ T`. -/
theorem tehranchi_not_symmetric_counterexample :
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 1 2}
    let T : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2) (-1)}
    Convex ℝ K ∧ Convex ℝ T ∧
      ¬ (∀ x ∈ K, -x ∈ K) ∧ ¬ (∀ x ∈ T, -x ∈ T) ∧
      K ∩ T = ∅ ∧
      stdGaussian (EuclideanSpace ℝ (Fin 1)) (K + T) *
        stdGaussian (EuclideanSpace ℝ (Fin 1)) (K ∩ T) = 0 ∧
      0 < stdGaussian (EuclideanSpace ℝ (Fin 1)) K *
        stdGaussian (EuclideanSpace ℝ (Fin 1)) T := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 1 2}
  let T : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2) (-1)}
  have hK_conv : Convex ℝ K :=
    (convex_Icc 1 2).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hT_conv : Convex ℝ T :=
    (convex_Icc (-2) (-1)).linear_preimage (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  have hK_nsym : ¬ (∀ x ∈ K, -x ∈ K) := by
    intro hsym
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hx : x ∈ K := by
      change (1 : ℝ) ∈ Set.Icc 1 2
      norm_num
    have hnx : (-1 : ℝ) ∈ Set.Icc 1 2 := hsym x hx
    linarith [hnx.1]
  have hT_nsym : ¬ (∀ x ∈ T, -x ∈ T) := by
    intro hsym
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    have hx : x ∈ T := by
      change (-1 : ℝ) ∈ Set.Icc (-2) (-1)
      norm_num
    have hnx : -(-1 : ℝ) ∈ Set.Icc (-2) (-1) := hsym x hx
    linarith [hnx.2]
  have hdisj : K ∩ T = ∅ := by
    ext x
    simp only [mem_inter_iff, K, T, mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩
    linarith
  refine ⟨hK_conv, hT_conv, hK_nsym, hT_nsym, hdisj, ?_,
    ENNReal.mul_pos (stdGaussian_fin_one_Icc_pos (by norm_num)).ne'
      (stdGaussian_fin_one_Icc_pos (by norm_num)).ne'⟩
  rw [hdisj, measure_empty, mul_zero]

end Witnesses

end ProbabilityTheory
