module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Restricted-Zero Polynomial Classes, Gauss–Lucas Closure, and Interval $L^p$ Bridges

Foundational definitions and structural APIs for complex polynomials of exact degree $n$ whose
complex zeros lie in a prescribed subset $K \subseteq \mathbb{C}$, specializing to the unit
interval $[-1, 1]$ (`Polynomial.unitIntervalZeroClass`) and the closed upper unit half-disk
$D^+ = \{z \in \mathbb{C} : |z| \le 1,\ \mathrm{Im}\,z \ge 0\}$
(`Polynomial.upperHalfDiskZeroClass`), together with Gauss–Lucas derivative closure, explicit
root-product factorizations, and continuous $L^p[a, b]$ (`MeasureTheory.lpNorm`) identification and
positivity lemmas.

## Main declarations

- `Complex.closedUpperHalfDisk`, `Complex.mem_closedUpperHalfDisk`,
  `Complex.convex_closedUpperHalfDisk`, `Complex.isCompact_closedUpperHalfDisk`,
  `Complex.image_ofReal_Icc_subset_closedUpperHalfDisk`.
- `Polynomial.restrictedZeroClass`, `Polynomial.unitIntervalZeroClass`,
  `Polynomial.upperHalfDiskZeroClass`, `Polynomial.restrictedZeroClass_mono`,
  `Polynomial.unitIntervalZeroClass_subset_upperHalfDiskZeroClass`.
- `Polynomial.derivative_mem_restrictedZeroClass_of_convex`,
  `Polynomial.derivative_mem_unitIntervalZeroClass`,
  `Polynomial.derivative_mem_upperHalfDiskZeroClass`.
- `Polynomial.exists_fin_roots_of_mem_restrictedZeroClass`,
  `Polynomial.exists_fin_roots_of_mem_unitIntervalZeroClass`,
  `Polynomial.map_mem_unitIntervalZeroClass_of_splits`.
- `MeasureTheory.memLp_restrict_Icc_of_continuousOn`,
  `MeasureTheory.lpNorm_restrict_Icc_top_eq_sSup`,
  `MeasureTheory.exists_mem_Icc_norm_eq_lpNorm_top`,
  `MeasureTheory.lpNorm_restrict_Icc_ofReal_eq`,
  `MeasureTheory.lpNorm_restrict_Icc_one_eq`,
  `MeasureTheory.lpNorm_restrict_Icc_pos_of_exists_pos`,
  `Polynomial.lpNorm_eval_Icc_pos`,
  `Polynomial.lpNorm_derivative_mul_one_sub_sq_rpow_pos`.

## References

* Mikhail A. Komarov, *On reverse Markov-Nikol'skii inequalities for polynomials with restricted
  zeros*, arXiv:2405.19158 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial ENNReal

namespace Complex

/-- The closed upper unit half-disk
$D^+ = \{z \in \mathbb{C} : \|z\| \le 1 \wedge 0 \le \mathrm{Im}\,z\}$. -/
def closedUpperHalfDisk : Set ℂ := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- Unfolding equation for `Complex.closedUpperHalfDisk`. -/
theorem closedUpperHalfDisk_def : closedUpperHalfDisk = {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im} := rfl

@[simp, grind =]
theorem mem_closedUpperHalfDisk {z : ℂ} : z ∈ closedUpperHalfDisk ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := Iff.rfl

/-- `Complex.closedUpperHalfDisk` is contained in the closed unit disk `Metric.closedBall 0 1`. -/
theorem closedUpperHalfDisk_subset_closedBall :
    closedUpperHalfDisk ⊆ Metric.closedBall (0 : ℂ) 1 := by
  intro z hz
  simpa [Metric.mem_closedBall] using hz.1

/-- A real number belongs to `Complex.closedUpperHalfDisk` if and only if it lies in $[-1, 1]$. -/
theorem ofReal_mem_closedUpperHalfDisk_iff {x : ℝ} :
    (x : ℂ) ∈ closedUpperHalfDisk ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  simp [closedUpperHalfDisk, abs_le]

/-- The real interval $[-1, 1] \subseteq \mathbb{C}$ lies inside `Complex.closedUpperHalfDisk`. -/
theorem image_ofReal_Icc_subset_closedUpperHalfDisk :
    Complex.ofReal '' Set.Icc (-1 : ℝ) 1 ⊆ closedUpperHalfDisk := by
  rintro _ ⟨x, hx, rfl⟩
  exact ofReal_mem_closedUpperHalfDisk_iff.mpr hx

/-- `Complex.closedUpperHalfDisk` is compact in $\mathbb{C}$. -/
theorem isCompact_closedUpperHalfDisk : IsCompact closedUpperHalfDisk := by
  have heq : closedUpperHalfDisk = Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp [closedUpperHalfDisk, Metric.mem_closedBall]
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const continuous_im)

/-- `Complex.closedUpperHalfDisk` is convex over $\mathbb{R}$. -/
theorem convex_closedUpperHalfDisk : Convex ℝ closedUpperHalfDisk := by
  have heq : closedUpperHalfDisk = Metric.closedBall (0 : ℂ) 1 ∩ imCLM ⁻¹' Set.Ici 0 := by
    ext z
    simp [closedUpperHalfDisk, Metric.mem_closedBall]
  rw [heq]
  exact (convex_closedBall (0 : ℂ) 1).inter ((convex_Ici (0 : ℝ)).linear_preimage imCLM.toLinearMap)

/-- The embedded closed real interval $[a, b] \subseteq \mathbb{C}$ is convex over $\mathbb{R}$. -/
theorem convex_image_ofReal_Icc (a b : ℝ) : Convex ℝ (Complex.ofReal '' Set.Icc a b) :=
  (convex_Icc a b).linear_image ofRealCLM.toLinearMap

end Complex

namespace Polynomial

/-- The class $\Pi_n(K)$ of complex polynomials $P \in \mathbb{C}[X]$ of exact degree $n$ all of
whose complex roots lie in $K \subseteq \mathbb{C}$. -/
def restrictedZeroClass (n : ℕ) (K : Set ℂ) : Set ℂ[X] :=
  {P : ℂ[X] | P.degree = (n : WithBot ℕ) ∧ P.rootSet ℂ ⊆ K}

/-- Unfolding equation for `Polynomial.restrictedZeroClass`. -/
theorem restrictedZeroClass_def (n : ℕ) (K : Set ℂ) :
    restrictedZeroClass n K = {P : ℂ[X] | P.degree = (n : WithBot ℕ) ∧ P.rootSet ℂ ⊆ K} := rfl

@[simp, grind =]
theorem mem_restrictedZeroClass {n : ℕ} {K : Set ℂ} {P : ℂ[X]} :
    P ∈ restrictedZeroClass n K ↔ P.degree = (n : WithBot ℕ) ∧ P.rootSet ℂ ⊆ K := Iff.rfl

/-- The class $\Pi_n = \Pi_n([-1, 1])$ of degree-$n$ complex polynomials all of whose zeros lie in
the unit interval $[-1, 1] \subseteq \mathbb{C}$. -/
def unitIntervalZeroClass (n : ℕ) : Set ℂ[X] :=
  restrictedZeroClass n (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)

/-- Unfolding equation for `Polynomial.unitIntervalZeroClass`. -/
theorem unitIntervalZeroClass_def (n : ℕ) :
    unitIntervalZeroClass n = restrictedZeroClass n (Complex.ofReal '' Set.Icc (-1 : ℝ) 1) := rfl

@[simp, grind =]
theorem mem_unitIntervalZeroClass {n : ℕ} {P : ℂ[X]} :
    P ∈ unitIntervalZeroClass n ↔
      P.degree = (n : WithBot ℕ) ∧ P.rootSet ℂ ⊆ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The class $\Pi_n(D^+)$ of degree-$n$ complex polynomials all of whose zeros lie in the closed
upper unit half-disk $D^+ = \{z \in \mathbb{C} : \|z\| \le 1 \wedge 0 \le \mathrm{Im}\,z\}$. -/
def upperHalfDiskZeroClass (n : ℕ) : Set ℂ[X] :=
  restrictedZeroClass n Complex.closedUpperHalfDisk

/-- Unfolding equation for `Polynomial.upperHalfDiskZeroClass`. -/
theorem upperHalfDiskZeroClass_def (n : ℕ) :
    upperHalfDiskZeroClass n = restrictedZeroClass n Complex.closedUpperHalfDisk := rfl

@[simp, grind =]
theorem mem_upperHalfDiskZeroClass {n : ℕ} {P : ℂ[X]} :
    P ∈ upperHalfDiskZeroClass n ↔
      P.degree = (n : WithBot ℕ) ∧ P.rootSet ℂ ⊆ Complex.closedUpperHalfDisk := Iff.rfl

/-- Every polynomial in `Polynomial.restrictedZeroClass n K` is nonzero. -/
theorem ne_zero_of_mem_restrictedZeroClass {n : ℕ} {K : Set ℂ} {P : ℂ[X]}
    (hP : P ∈ restrictedZeroClass n K) : P ≠ 0 := by
  rintro rfl
  simp at hP

/-- Monotonicity of `Polynomial.restrictedZeroClass` in the root constraint set $K$. -/
theorem restrictedZeroClass_mono {n : ℕ} {K₁ K₂ : Set ℂ} (hK : K₁ ⊆ K₂) :
    restrictedZeroClass n K₁ ⊆ restrictedZeroClass n K₂ :=
  fun _ hP ↦ ⟨hP.1, hP.2.trans hK⟩

/-- Every polynomial in $\Pi_n$ belongs to $\Pi_n(D^+)$. -/
theorem unitIntervalZeroClass_subset_upperHalfDiskZeroClass (n : ℕ) :
    unitIntervalZeroClass n ⊆ upperHalfDiskZeroClass n :=
  restrictedZeroClass_mono Complex.image_ofReal_Icc_subset_closedUpperHalfDisk

/-- Every polynomial in $\Pi_n(D^+)$ has all roots in the closed unit disk
`Metric.closedBall 0 1`. -/
theorem upperHalfDiskZeroClass_subset_closedBall (n : ℕ) :
    upperHalfDiskZeroClass n ⊆ restrictedZeroClass n (Metric.closedBall (0 : ℂ) 1) :=
  restrictedZeroClass_mono Complex.closedUpperHalfDisk_subset_closedBall

/-- Nonzero scalar multiples preserve `Polynomial.restrictedZeroClass n K`. -/
theorem C_mul_mem_restrictedZeroClass {n : ℕ} {K : Set ℂ} {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hP : P ∈ restrictedZeroClass n K) : C c * P ∈ restrictedZeroClass n K := by
  refine ⟨?_, ?_⟩
  · rw [degree_mul, degree_C hc, zero_add, hP.1]
  · intro z hz
    have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
    rw [mem_rootSet_of_ne (mul_ne_zero (C_ne_zero.mpr hc) hP0), coe_aeval_eq_eval,
      eval_mul, eval_C, mul_eq_zero] at hz
    exact hP.2 ((mem_rootSet_of_ne hP0).mpr (by simpa [coe_aeval_eq_eval] using hz.resolve_left hc))

/-- Nonzero scalar multiples preserve `Polynomial.unitIntervalZeroClass n`. -/
theorem C_mul_mem_unitIntervalZeroClass {n : ℕ} {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hP : P ∈ unitIntervalZeroClass n) : C c * P ∈ unitIntervalZeroClass n :=
  C_mul_mem_restrictedZeroClass hc hP

/-- Nonzero scalar multiples preserve `Polynomial.upperHalfDiskZeroClass n`. -/
theorem C_mul_mem_upperHalfDiskZeroClass {n : ℕ} {P : ℂ[X]} {c : ℂ} (hc : c ≠ 0)
    (hP : P ∈ upperHalfDiskZeroClass n) : C c * P ∈ upperHalfDiskZeroClass n :=
  C_mul_mem_restrictedZeroClass hc hP

/-- **Gauss–Lucas derivative closure**: for any $\mathbb{R}$-convex set $K \subseteq \mathbb{C}$
and $n \ge 2$, differentiating maps $\Pi_n(K)$ into $\Pi_{n-1}(K)$. -/
theorem derivative_mem_restrictedZeroClass_of_convex {n : ℕ} {K : Set ℂ} (hK : Convex ℝ K)
    (hn : 2 ≤ n) {P : ℂ[X]} (hP : P ∈ restrictedZeroClass n K) :
    P.derivative ∈ restrictedZeroClass (n - 1) K := by
  have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hP.1
  have hdeg_pos : 0 < P.degree := by
    rw [hP.1]
    exact_mod_cast (by omega : 0 < n)
  have hnat_ne : P.natDegree ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · rw [degree_derivative hnat_ne, hnat]
  · exact (rootSet_derivative_subset_convexHull_rootSet hdeg_pos).trans
      ((convexHull_mono hP.2).trans_eq hK.convexHull_eq)

/-- Differentiating maps $\Pi_n$ into $\Pi_{n-1}$ for every $n \ge 2$. -/
theorem derivative_mem_unitIntervalZeroClass {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) : P.derivative ∈ unitIntervalZeroClass (n - 1) :=
  derivative_mem_restrictedZeroClass_of_convex (Complex.convex_image_ofReal_Icc (-1) 1) hn hP

/-- Differentiating maps $\Pi_n(D^+)$ into $\Pi_{n-1}(D^+)$ for every $n \ge 2$. -/
theorem derivative_mem_upperHalfDiskZeroClass {n : ℕ} (hn : 2 ≤ n) {P : ℂ[X]}
    (hP : P ∈ upperHalfDiskZeroClass n) : P.derivative ∈ upperHalfDiskZeroClass (n - 1) :=
  derivative_mem_restrictedZeroClass_of_convex Complex.convex_closedUpperHalfDisk hn hP

private lemma list_prod_map_eq_fin_prod {α β : Type*} [CommMonoid β] (f : α → β) :
    ∀ l : List α, (l.map f).prod = ∏ i : Fin l.length, f (l.get i)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, list_prod_map_eq_fin_prod f l]
    exact (Fin.prod_univ_succ (fun i : Fin (l.length + 1) ↦ f ((a :: l).get i))).symm

private lemma fin_roots_factorization {K : Type*} [Field K] {P : K[X]} {n : ℕ}
    (hdeg : P.degree = (n : WithBot ℕ)) (hsp : P.Splits) :
    ∃ z : Fin n → K, (∀ i, z i ∈ P.roots) ∧
      P = C P.leadingCoeff * ∏ i : Fin n, (X - C (z i)) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have hnat : P.natDegree = n := natDegree_eq_of_degree_eq_some hdeg
  have hcard : Multiset.card P.roots = n := by rw [← hsp.natDegree_eq_card_roots, hnat]
  obtain ⟨l, hl_eq⟩ := Quotient.exists_rep P.roots
  have hlen : l.length = n := by
    rw [← hl_eq] at hcard
    simpa using hcard
  subst hlen
  refine ⟨l.get, fun i ↦ ?_, ?_⟩
  · rw [← hl_eq]
    exact Multiset.mem_coe.mpr (List.get_mem l i)
  · conv_lhs => rw [hsp.eq_prod_roots]
    rw [← hl_eq]
    congr 1
    exact list_prod_map_eq_fin_prod (fun x ↦ X - C x) l

/-- Every $P \in \Pi_n(K)$ factors completely as
$C c \cdot \prod_{i : \mathrm{Fin}\,n} (X - C (z_i))$ with $c \ne 0$ and all roots $z_i \in K$. -/
theorem exists_fin_roots_of_mem_restrictedZeroClass {n : ℕ} {K : Set ℂ} {P : ℂ[X]}
    (hP : P ∈ restrictedZeroClass n K) :
    ∃ (c : ℂ) (z : Fin n → ℂ), c ≠ 0 ∧ (∀ i, z i ∈ K) ∧
      P = C c * ∏ i : Fin n, (X - C (z i)) := by
  have hP0 : P ≠ 0 := ne_zero_of_mem_restrictedZeroClass hP
  obtain ⟨z, hz_mem, hP_eq⟩ := fin_roots_factorization hP.1 (IsAlgClosed.splits P)
  refine ⟨P.leadingCoeff, z, leadingCoeff_ne_zero.mpr hP0, fun i ↦ ?_, hP_eq⟩
  apply hP.2
  rw [mem_rootSet_of_ne hP0, coe_aeval_eq_eval, ← IsRoot.def, ← mem_roots hP0]
  exact hz_mem i

/-- Every $P \in \Pi_n$ factors over $\mathbb{R}[X]$ via `algebraMap ℝ ℂ` as
`C c * (∏ i : Fin n, (X - C (r i))).map (algebraMap ℝ ℂ)`
with $c \in \mathbb{C} \setminus \{0\}$ and real roots $r_i \in [-1, 1]$. -/
theorem exists_fin_roots_of_mem_unitIntervalZeroClass {n : ℕ} {P : ℂ[X]}
    (hP : P ∈ unitIntervalZeroClass n) :
    ∃ (c : ℂ) (r : Fin n → ℝ), c ≠ 0 ∧ (∀ i, r i ∈ Set.Icc (-1 : ℝ) 1) ∧
      P = C c * (∏ i : Fin n, (X - C (r i) : ℝ[X])).map (algebraMap ℝ ℂ) := by
  obtain ⟨c, z, hc, hz, hP_eq⟩ := exists_fin_roots_of_mem_restrictedZeroClass hP
  choose r hr_mem hr_eq using fun i ↦ hz i
  refine ⟨c, r, hc, hr_mem, ?_⟩
  rw [hP_eq, Polynomial.map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [hr_eq i]

/-- If $Q \in \mathbb{R}[X]$ has exact degree $n$, splits over $\mathbb{R}$, and has all real roots
in $[-1, 1]$, then $Q.\mathrm{map}(\mathrm{algebraMap}\,\mathbb{R}\,\mathbb{C}) \in \Pi_n$. -/
theorem map_mem_unitIntervalZeroClass_of_splits {n : ℕ} {Q : ℝ[X]}
    (hdeg : Q.degree = (n : WithBot ℕ)) (hsp : Q.Splits)
    (hroots : ∀ x : ℝ, Q.IsRoot x → x ∈ Set.Icc (-1 : ℝ) 1) :
    Q.map (algebraMap ℝ ℂ) ∈ unitIntervalZeroClass n := by
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hdeg
  obtain ⟨r, hr_mem, hQ_fac⟩ := fin_roots_factorization hdeg hsp
  refine ⟨?_, ?_⟩
  · rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
  · intro z hz
    have hmap_ne : Q.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hQ0
    rw [mem_rootSet_of_ne hmap_ne, coe_aeval_eq_eval, hQ_fac] at hz
    simp only [Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_sub, map_X,
      eval_mul, eval_C, eval_prod, eval_sub, eval_X, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, sub_eq_zero] at hz
    have hlead : (algebraMap ℝ ℂ) Q.leadingCoeff ≠ 0 := by
      simpa using leadingCoeff_ne_zero.mpr hQ0
    obtain ⟨i, rfl⟩ := hz.resolve_left hlead
    exact ⟨r i, hroots (r i) ((mem_roots hQ0).mp (hr_mem i)), rfl⟩

end Polynomial

namespace MeasureTheory

/-- Any continuous function on a compact real interval $[a, b]$ belongs to $L^p([a, b])$ for every
$p \in [0, \infty]$. -/
theorem memLp_restrict_Icc_of_continuousOn {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Set.Icc a b)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  have : Fact (volume (Set.Icc a b) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun x hx ↦ hC ⟨x, hx, rfl⟩

/-- On a nondegenerate compact interval $[a, b]$ ($a < b$), the $L^\infty$ norm of a continuous
function coincides with its pointwise supremum $\sup_{x \in [a, b]} \|f(x)\|$. -/
theorem lpNorm_restrict_Icc_top_eq_sSup {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    lpNorm f ⊤ (volume.restrict (Set.Icc a b)) = sSup ((fun x ↦ ‖f x‖) '' Set.Icc a b) := by
  have hmem : MemLp f ⊤ (volume.restrict (Set.Icc a b)) :=
    memLp_restrict_Icc_of_continuousOn hf ⊤
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf.norm
  have hSup_eq : sSup ((fun x ↦ ‖f x‖) '' Set.Icc a b) = ‖f x₀‖ := by
    apply le_antisymm
    · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
    · exact le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨x₀, hx₀, rfl⟩
  rw [hSup_eq]
  apply le_antisymm
  · rw [← toReal_eLpNorm, eLpNorm_exponent_top hmem.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (eLpNormEssSup_le_of_ae_bound ?_)
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦ hmax hx
  · by_contra! hlt
    let L := lpNorm f ⊤ (volume.restrict (Set.Icc a b))
    have hε : 0 < (‖f x₀‖ - L) / 2 := by
      have : L < ‖f x₀‖ := hlt
      linarith
    have hcont : ContinuousWithinAt (fun x ↦ ‖f x‖) (Set.Icc a b) x₀ := hf.norm x₀ hx₀
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont ((‖f x₀‖ - L) / 2) hε
    let u := max a (x₀ - δ / 2)
    let v := min b (x₀ + δ / 2)
    have huv : u < v := by
      simp only [u, v, lt_min_iff, max_lt_iff]
      exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
    have hsub : Set.Icc u v ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), ‖f x‖ ≤ L := ae_le_lpNorm_exponent_top hmem
    have hnull : (volume.restrict (Set.Icc a b)) {x : ℝ | ¬ ‖f x‖ ≤ L} = 0 := mem_ae_iff.mp hae
    have hsub_bad : Set.Icc u v ⊆ {x : ℝ | ¬ ‖f x‖ ≤ L} := by
      intro y hy
      change ¬ ‖f y‖ ≤ L
      have hy_dist : dist y x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right a (x₀ - δ / 2), min_le_right b (x₀ + δ / 2),
          hy.1, hy.2]
      have hy_close := hball (hsub hy) hy_dist
      rw [Real.dist_eq, abs_lt] at hy_close
      linarith [hy_close.1]
    have hpos : 0 < (volume.restrict (Set.Icc a b)) (Set.Icc u v) := by
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (hpos.trans_le (measure_mono hsub_bad)).ne' hnull

/-- For a continuous function on $[a, b]$ ($a < b$), $\|f(x)\| \le \|f\|_{L^\infty[a, b]}$ holds
pointwise for every $x \in [a, b]$. -/
theorem norm_le_lpNorm_restrict_Icc_top {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖f x‖ ≤ lpNorm f ⊤ (volume.restrict (Set.Icc a b)) := by
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hf]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove ⟨x, hx, rfl⟩

/-- On $[a, b]$ ($a < b$), a continuous function attains its $L^\infty[a, b]$ norm at some point
$x_0 \in [a, b]$. -/
theorem exists_mem_Icc_norm_eq_lpNorm_top {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a < b) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ x₀ ∈ Set.Icc a b, ‖f x₀‖ = lpNorm f ⊤ (volume.restrict (Set.Icc a b)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hf.norm
  refine ⟨x₀, hx₀, le_antisymm (norm_le_lpNorm_restrict_Icc_top hab hf hx₀) ?_⟩
  rw [lpNorm_restrict_Icc_top_eq_sSup hab hf]
  exact csSup_le ((Set.nonempty_Icc.mpr hab.le).image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)

/-- For finite $0 < r < \infty$ and continuous $f$ on $[a, b]$, `lpNorm` equals
$\bigl(\int_{[a, b]} \|f(x)\|^r\,dx\bigr)^{1/r}$. -/
theorem lpNorm_restrict_Icc_ofReal_eq {E : Type*} [NormedAddCommGroup E] {a b r : ℝ} (hr : 0 < r)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    lpNorm f (ENNReal.ofReal r) (volume.restrict (Set.Icc a b)) =
      (∫ x in Set.Icc a b, ‖f x‖ ^ r) ^ (1 / r) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
    (hf.aestronglyMeasurable measurableSet_Icc), ENNReal.toReal_ofReal hr.le, one_div]

/-- For $p = 1$ and continuous $f$ on $[a, b]$, `lpNorm` equals $\int_{[a, b]} \|f(x)\|\,dx$. -/
theorem lpNorm_restrict_Icc_one_eq {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b)) :
    lpNorm f 1 (volume.restrict (Set.Icc a b)) = ∫ x in Set.Icc a b, ‖f x‖ :=
  lpNorm_one_eq_integral_norm (hf.aestronglyMeasurable measurableSet_Icc)

/-- If $f$ is continuous on $[a, b]$ ($a < b$) and nonzero at some point of $[a, b]$, then
$\|f\|_{L^p[a, b]} > 0$ for every $p \ne 0$. -/
theorem lpNorm_restrict_Icc_pos_of_exists_pos {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a < b) {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℝ → E} (hf : ContinuousOn f (Set.Icc a b))
    (hex : ∃ x ∈ Set.Icc a b, 0 < ‖f x‖) :
    0 < lpNorm f p (volume.restrict (Set.Icc a b)) := by
  have hmem : MemLp f p (volume.restrict (Set.Icc a b)) :=
    memLp_restrict_Icc_of_continuousOn hf p
  refine lt_of_le_of_ne lpNorm_nonneg (Ne.symm fun h0 ↦ ?_)
  have hae : f =ᵐ[volume.restrict (Set.Icc a b)] 0 := (lpNorm_eq_zero hmem hp).mp h0
  have hnull : (volume.restrict (Set.Icc a b)) {x : ℝ | f x ≠ 0} = 0 := mem_ae_iff.mp hae
  obtain ⟨x₀, hx₀, hfx₀⟩ := hex
  have hcont : ContinuousWithinAt (fun x ↦ ‖f x‖) (Set.Icc a b) x₀ := hf.norm x₀ hx₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (‖f x₀‖ / 2) (half_pos hfx₀)
  let u := max a (x₀ - δ / 2)
  let v := min b (x₀ + δ / 2)
  have huv : u < v := by
    simp only [u, v, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have hsub : Set.Icc u v ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsub_ne : Set.Icc u v ⊆ {x : ℝ | f x ≠ 0} := by
    intro y hy hy0
    have hy_dist : dist y x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right a (x₀ - δ / 2), min_le_right b (x₀ + δ / 2),
        hy.1, hy.2]
    have hy_close := hball (hsub hy) hy_dist
    simp only [hy0, norm_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hfx₀] at hy_close
    linarith
  have hpos : 0 < (volume.restrict (Set.Icc a b)) (Set.Icc u v) := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (hpos.trans_le (measure_mono hsub_ne)).ne' hnull

end MeasureTheory

namespace Polynomial

open MeasureTheory

private lemma exists_mem_Ioo_eval_ne_zero {a b : ℝ} (hab : a < b) {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ x ∈ Set.Ioo a b, P.eval (x : ℂ) ≠ 0 := by
  by_contra! hall
  have hinf : (Complex.ofReal '' Set.Ioo a b).Infinite :=
    (Set.Ioo_infinite hab).image Complex.ofReal_injective.injOn
  have hsub : Complex.ofReal '' Set.Ioo a b ⊆ P.rootSet ℂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_rootSet_of_ne hP, coe_aeval_eq_eval]
    exact hall x hx
  exact hinf ((P.rootSet_finite ℂ).subset hsub)

/-- Every nonzero polynomial $P \in \mathbb{C}[X]$ has strictly positive $L^p[a, b]$ norm for
$a < b$ and $p \ne 0$. -/
theorem lpNorm_eval_Icc_pos {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : p ≠ 0) {P : ℂ[X]}
    (hP : P ≠ 0) :
    0 < lpNorm (fun x : ℝ ↦ P.eval (x : ℂ)) p (volume.restrict (Set.Icc a b)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc a b) :=
    (P.continuous.comp Complex.continuous_ofReal).continuousOn
  obtain ⟨x₀, hx₀, hne⟩ := exists_mem_Ioo_eval_ne_zero hab hP
  exact lpNorm_restrict_Icc_pos_of_exists_pos hab hp hcont
    ⟨x₀, Set.Ioo_subset_Icc_self hx₀, norm_pos_iff.mpr hne⟩

/-- For any polynomial $P \in \mathbb{C}[X]$ with $\deg P \ge 1$, exponent $p \ne 0$, and weight
power $\gamma \ge 0$, $\|P'(x)(1 - x^2)^\gamma\|_{L^p[-1, 1]} > 0$. -/
theorem lpNorm_derivative_mul_one_sub_sq_rpow_pos {p : ℝ≥0∞} (hp : p ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ)
    {P : ℂ[X]} (hdeg : 1 ≤ P.degree) :
    0 < lpNorm (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ γ) p
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hP' : P.derivative ≠ 0 := by
    intro hd0
    have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
    have hnat : 1 ≤ P.natDegree := by
      rw [degree_eq_natDegree hP0] at hdeg
      exact WithBot.coe_le_coe.mp hdeg
    have h0 := derivative_eq_zero.mp hd0
    omega
  have hcont : ContinuousOn
      (fun x : ℝ ↦ ‖P.derivative.eval (x : ℂ)‖ * (1 - x ^ 2) ^ γ) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (P.derivative.continuous.comp Complex.continuous_ofReal).norm.continuousOn
    · exact (continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const
        fun x _ ↦ Or.inr hγ
  obtain ⟨x₀, hx₀, hne⟩ := exists_mem_Ioo_eval_ne_zero (by norm_num : (-1 : ℝ) < 1) hP'
  refine lpNorm_restrict_Icc_pos_of_exists_pos (by norm_num) hp hcont
    ⟨x₀, Set.Ioo_subset_Icc_self hx₀, ?_⟩
  have h1 : 0 < 1 - x₀ ^ 2 := by nlinarith [hx₀.1, hx₀.2]
  have hw : 0 < (1 - x₀ ^ 2) ^ γ := Real.rpow_pos_of_pos h1 γ
  have hpos : 0 < ‖P.derivative.eval (x₀ : ℂ)‖ * (1 - x₀ ^ 2) ^ γ :=
    mul_pos (norm_pos_iff.mpr hne) hw
  simpa [Real.norm_eq_abs, abs_of_pos hw] using hpos

end Polynomial
