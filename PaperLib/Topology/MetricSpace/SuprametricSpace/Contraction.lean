module

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import PaperLib.Topology.MetricSpace.SuprametricSpace.Topology

import Mathlib.Tactic

/-!
# Contractions and Matkowski Fixed-Point Theorems on $b$-Suprametric Spaces

Building on `PaperLib.Topology.MetricSpace.SuprametricSpace.Topology` and
`PaperLib.Topology.FixedPoint.ComparisonFunction`, this module develops Picard orbits,
bounded-orbit predicates, Berzig's Matkowski fixed-point theorem, and Ćirić–Matkowski
generalized contractions on complete $b$-suprametric spaces:

1. **Picard orbits and boundedness**: `PaperLib.BMetric.picardOrbit`,
   `PaperLib.BMetric.HasBoundedOrbit`, `PaperLib.BMetric.HasBoundedOrbits`, shift stability along
   iterates, and automatic orbit boundedness for Cauchy Picard sequences in $b$-suprametric spaces.
2. **Berzig's Matkowski fixed-point theorem**:
   `PaperLib.BMetric.IsBSuprametricMatkowskiContraction`, automatic sequential and
   $\tau_d$-topological continuity, Picard orbit Cauchyness via the short-step chain inequality
   without assuming bounded orbits, unique fixed-point existence
   `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.existsUnique_fixedPt` on nonempty complete
   $b$-suprametric spaces, and specializations to suprametric and $b$-metric spaces.
3. **Ćirić–Matkowski generalized contractions**: `PaperLib.BMetric.ciricMax`,
   `PaperLib.BMetric.IsCiricMatkowskiContraction`, step decay, shift-distance convergence, Picard
   orbit Cauchyness under bounded orbits, unique fixed-point existence under either
   $\tau_d$-continuity of $T$ or sequential separate continuity of $d$, and specializations to
   strong $b$-suprametric, suprametric, $b$-metric, and interpolative metric spaces.
4. **Non-vacuity and separating witnesses**: contraction witnesses on the complete exponential
   suprametric space $(\mathbb{R}, \mathrm{expSuprametric})$ (which is not a $b$-metric space for
   any constant $s$).

## Main definitions

- `PaperLib.BMetric.picardOrbit`, `PaperLib.BMetric.HasBoundedOrbit`,
  `PaperLib.BMetric.HasBoundedOrbits`: Picard orbits and bounded-orbit predicates.
- `PaperLib.BMetric.IsBSuprametricMatkowskiContraction`,
  `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.fixedPoint`: Matkowski contractions on
  $b$-suprametric spaces and their canonical fixed points.
- `PaperLib.BMetric.ciricMax`, `PaperLib.BMetric.IsCiricMatkowskiContraction`,
  `PaperLib.BMetric.IsCiricMatkowskiContraction.fixedPoint`: the Ćirić three-term maximum,
  Ćirić–Matkowski generalized contractions, and their canonical fixed points.

## Main results

- `PaperLib.BMetric.IsBSuprametric.hasBoundedOrbit_of_isCauchySeq_iterate`: Cauchy Picard
  sequences in $b$-suprametric spaces automatically have bounded orbits.
- `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.continuous_inducedTopology`,
  `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.isCauchySeq_iterate`,
  `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.existsUnique_fixedPt`,
  `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.tendsto_iterate`: Berzig's Matkowski
  fixed-point theorem and Picard convergence on complete $b$-suprametric spaces.
- `PaperLib.BMetric.IsCiricMatkowskiContraction.isCauchySeq_iterate`,
  `PaperLib.BMetric.IsCiricMatkowskiContraction.existsUnique_fixedPt`,
  `PaperLib.BMetric.IsCiricMatkowskiContraction.tendsto_iterate`: Ćirić–Matkowski fixed-point
  theorem and Picard convergence under bounded orbits and continuity hypotheses.
- `PaperLib.BMetric.isBSuprametricMatkowskiContraction_expSuprametric_half`,
  `PaperLib.BMetric.exists_complete_suprametric_not_isBMetric_contraction`: separating
  contraction witnesses on $(\mathbb{R}, \mathrm{expSuprametric})$.

## References

- M. Berzig, *First Results in Suprametric Spaces with Applications*, Mediterranean Journal of
  Mathematics (2022), DOI `10.1007/s00009-022-02148-6`.
- M. Berzig, *Nonlinear contraction in $b$-suprametric spaces*, The Journal of Analysis (2024),
  DOI `10.1007/s41478-024-00732-5`.
- L. B. Ćirić, *A Generalization of Banach's Contraction Principle*, Proceedings of the American
  Mathematical Society (1974), DOI `10.1090/s0002-9939-1974-0356011-2`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer-Verlag, New York (2003),
  DOI `10.1007/978-0-387-21593-8`.
- W. A. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  DOI `10.1007/978-3-319-10927-5`.
- J. Matkowski, *Integrable solutions of functional equations*, Państwowe Wydawnictwo Naukowe,
  Warsaw (1975).
* Hassan Khandani, *Interpolative Metrics Are Not New: A Study of Generalized Contractions in
  b-Suprametric Spaces*, arXiv:2506.11205 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology
open _root_.BMetric

namespace PaperLib.BMetric

/-! ### Picard Orbits and Bounded-Orbit Predicates -/

section PicardOrbits

variable {X : Type*}

/-- The *Picard orbit* (or *Picard sequence range*) $\mathcal{O}_T(x) = \{T^{[n]}(x) : n \in
\mathbb{N}\}$ of a self-mapping $T : X \to X$ starting at $x \in X$. -/
@[expose] def picardOrbit (T : X → X) (x : X) : Set X :=
  Set.range (fun n : ℕ ↦ (T^[n]) x)

/-- Definitional unfolding of `PaperLib.BMetric.picardOrbit`. -/
lemma picardOrbit_def (T : X → X) (x : X) :
    picardOrbit T x = Set.range (fun n : ℕ ↦ (T^[n]) x) := rfl

/-- Membership characterization for `PaperLib.BMetric.picardOrbit`. -/
lemma mem_picardOrbit_iff {T : X → X} {x y : X} :
    y ∈ picardOrbit T x ↔ ∃ n : ℕ, (T^[n]) x = y := Iff.rfl

/-- The initial point $x$ belongs to its Picard orbit $\mathcal{O}_T(x)$. -/
@[simp]
lemma self_mem_picardOrbit (T : X → X) (x : X) : x ∈ picardOrbit T x := ⟨0, rfl⟩

/-- Every iterate $T^{[n]}(x)$ belongs to $\mathcal{O}_T(x)$. -/
lemma iterate_mem_picardOrbit (T : X → X) (x : X) (n : ℕ) :
    (T^[n]) x ∈ picardOrbit T x := ⟨n, rfl⟩

/-- A point $x \in X$ has a *$d$-bounded Picard orbit* under $T : X \to X$ if
$\mathcal{O}_T(x)$ is $d$-bounded. -/
@[expose] def HasBoundedOrbit (d : X → X → ℝ) (T : X → X) (x : X) : Prop :=
  IsBoundedSet d (picardOrbit T x)

/-- Definitional unfolding of `PaperLib.BMetric.HasBoundedOrbit`. -/
lemma hasBoundedOrbit_def (d : X → X → ℝ) (T : X → X) (x : X) :
    HasBoundedOrbit d T x = IsBoundedSet d (picardOrbit T x) := rfl

/-- Explicit pairwise distance bound characterization of `PaperLib.BMetric.HasBoundedOrbit`. -/
lemma hasBoundedOrbit_iff {d : X → X → ℝ} {T : X → X} {x : X} :
    HasBoundedOrbit d T x ↔ ∃ M > 0, ∀ m n : ℕ, d ((T^[m]) x) ((T^[n]) x) ≤ M := by
  rw [hasBoundedOrbit_def, isBoundedSet_iff]
  refine ⟨fun ⟨M, hM, h⟩ ↦ ⟨M + 1, by linarith, fun m n ↦
    (h _ ⟨m, rfl⟩ _ ⟨n, rfl⟩).trans (by linarith)⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, hM.le, ?_⟩⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  exact h m n

/-- Extract a uniform positive diameter bound along the Picard orbit of $x$. -/
lemma HasBoundedOrbit.exists_bound {d : X → X → ℝ} {T : X → X} {x : X}
    (hx : HasBoundedOrbit d T x) :
    ∃ M > 0, ∀ m n : ℕ, d ((T^[m]) x) ((T^[n]) x) ≤ M :=
  hasBoundedOrbit_iff.mp hx

/-- If $x$ has a $d$-bounded Picard orbit under $T$, then so does every iterate $T^{[k]}(x)$. -/
lemma HasBoundedOrbit.iterate {d : X → X → ℝ} {T : X → X} {x : X}
    (hx : HasBoundedOrbit d T x) (k : ℕ) :
    HasBoundedOrbit d T ((T^[k]) x) := by
  obtain ⟨M, hM, hbound⟩ := hx.exists_bound
  refine hasBoundedOrbit_iff.mpr ⟨M, hM, fun m n ↦ ?_⟩
  simpa only [← Function.iterate_add_apply] using hbound (m + k) (n + k)

/-- A mapping $T : X \to X$ *has bounded orbits* with respect to $d$ if every $x \in X$ has a
$d$-bounded Picard orbit. -/
@[expose] def HasBoundedOrbits (d : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x : X, HasBoundedOrbit d T x

/-- Definitional unfolding of `PaperLib.BMetric.HasBoundedOrbits`. -/
lemma hasBoundedOrbits_def (d : X → X → ℝ) (T : X → X) :
    HasBoundedOrbits d T = ∀ x : X, HasBoundedOrbit d T x := rfl

/-- Unfolding characterization of `PaperLib.BMetric.HasBoundedOrbits`. -/
lemma hasBoundedOrbits_iff {d : X → X → ℝ} {T : X → X} :
    HasBoundedOrbits d T ↔ ∀ x : X, HasBoundedOrbit d T x := Iff.rfl

/-- Specialize `PaperLib.BMetric.HasBoundedOrbits` to a starting point $x \in X$. -/
lemma HasBoundedOrbits.hasBoundedOrbit {d : X → X → ℝ} {T : X → X}
    (hT : HasBoundedOrbits d T) (x : X) : HasBoundedOrbit d T x := hT x

/-- In a $b$-suprametric space, any point whose Picard sequence is Cauchy automatically has a
bounded Picard orbit. -/
theorem IsBSuprametric.hasBoundedOrbit_of_isCauchySeq_iterate {s c : ℝ} {d : X → X → ℝ}
    (hd : IsBSuprametric s c d) {T : X → X} {x : X}
    (hc : IsCauchySeq d (fun n : ℕ ↦ (T^[n]) x)) :
    HasBoundedOrbit d T x :=
  hd.isBoundedSet_range_of_isCauchySeq hc

end PicardOrbits

/-! ### Berzig's Matkowski Fixed-Point Theorem on $b$-Suprametric Spaces -/

section BerzigMatkowski

variable {X : Type*}

/-- A self-mapping $T : X \to X$ is a *Matkowski contraction* with comparison function
$\theta \in \Theta_1$ on $(X, d)$ if $\theta$ is a Matkowski–Rus comparison function and
$d(T(x), T(y)) \le \theta(d(x, y))$ for all $x, y \in X$. -/
@[expose] def IsBSuprametricMatkowskiContraction (d : X → X → ℝ) (θ : ℝ → ℝ) (T : X → X) : Prop :=
  IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (d x y)

/-- Definitional unfolding of `PaperLib.BMetric.IsBSuprametricMatkowskiContraction`. -/
lemma isBSuprametricMatkowskiContraction_def (d : X → X → ℝ) (θ : ℝ → ℝ) (T : X → X) :
    IsBSuprametricMatkowskiContraction d θ T =
      (IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (d x y)) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsBSuprametricMatkowskiContraction`. -/
lemma isBSuprametricMatkowskiContraction_iff {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X} :
    IsBSuprametricMatkowskiContraction d θ T ↔
      IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (d x y) := Iff.rfl

/-- Underlying comparison function of a Matkowski contraction. -/
lemma IsBSuprametricMatkowskiContraction.isComparisonFunction {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T) :
    IsComparisonFunction θ := hT.1

/-- Contraction inequality of a Matkowski contraction. -/
lemma IsBSuprametricMatkowskiContraction.dist_le {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T) (x y : X) :
    d (T x) (T y) ≤ θ (d x y) := hT.2 x y

/-- Along a Matkowski contraction on a semimetric space, $d(T^{[n]}(x), T^{[n]}(y)) \le
\theta^{[n]}(d(x, y))$ and hence $d(T^{[n]}(x), T^{[n]}(y)) \to 0$. -/
theorem IsBSuprametricMatkowskiContraction.tendsto_iterate_dist {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T) (hd : IsSemiMetric d)
    (x y : X) :
    Tendsto (fun n : ℕ ↦ d ((T^[n]) x) ((T^[n]) y)) atTop (nhds 0) := by
  have hiter : ∀ n : ℕ, d ((T^[n]) x) ((T^[n]) y) ≤ (θ^[n]) (d x y) := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (hT.dist_le _ _).trans
        (hT.1.monotoneOn (hd.nonneg _ _) (hT.1.iterate_nonneg k (hd.nonneg x y)) ih)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hT.1.tendsto_iterate_of_nonneg (hd.nonneg x y))
    (fun n ↦ hd.nonneg _ _) hiter

/-- Every Matkowski contraction on a semimetric space is sequentially continuous with respect to
$d$. -/
theorem IsBSuprametricMatkowskiContraction.seq_continuous {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T) (hd : IsSemiMetric d)
    {seq : ℕ → X} {x : X} (hseq : ConvergesTo d seq x) :
    ConvergesTo d (fun n ↦ T (seq n)) (T x) := by
  rw [convergesTo_iff] at hseq ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hseq
    (fun n ↦ hd.nonneg _ _) (fun n ↦ ?_)
  exact (hT.dist_le (seq n) x).trans (hT.1.apply_le_self (hd.nonneg (seq n) x))

/-- Every Matkowski contraction on a $b$-suprametric space is continuous with respect to the
induced topology $\tau_d$. -/
theorem IsBSuprametricMatkowskiContraction.continuous_inducedTopology {s c : ℝ} {d : X → X → ℝ}
    {θ : ℝ → ℝ} {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) :
    @Continuous X X (inducedTopology d) (inducedTopology d) T :=
  hd.continuous_inducedTopology_iff_seq.mpr fun _ _ hseq ↦
    hT.seq_continuous hd.isSemiMetric hseq

/-- A Matkowski contraction on a semimetric space has at most one fixed point. -/
theorem IsBSuprametricMatkowskiContraction.eq_of_isFixedPt {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T) (hd : IsSemiMetric d)
    {p q : X} (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) :
    p = q := by
  by_contra hpq
  have hpos : 0 < d p q := hd.pos_of_ne hpq
  have hle : d p q ≤ θ (d p q) := by
    calc
      d p q = d (T p) (T q) := by rw [hp.eq, hq.eq]
      _ ≤ θ (d p q) := hT.dist_le p q
  exact lt_irrefl (d p q) (hle.trans_lt (hT.1.apply_lt_self hpos))

private lemma bsuprametric_triangle_small {s c a b r : ℝ}
    (hc : 0 ≤ c) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a < r / (2 * (s + c))) (hb : b < min 1 (r / (2 * (s + c)))) (hsc : 0 < s + c) :
    s * (a + b) + c * a * b < r := by
  have hb1 : b ≤ 1 := (lt_of_lt_of_le hb (min_le_left _ _)).le
  have hbr : b < r / (2 * (s + c)) := lt_of_lt_of_le hb (min_le_right _ _)
  have hcab : c * a * b ≤ c * a := by
    nlinarith [mul_nonneg hc ha0]
  have hsum : (s + c) * (a + b) < r := by
    have hlt : a + b < r / (s + c) := by
      calc
        a + b < r / (2 * (s + c)) + r / (2 * (s + c)) := add_lt_add ha hbr
        _ = (2 * r) / (2 * (s + c)) := by rw [← add_div, two_mul r, two_mul (s + c)]
        _ = r / (s + c) := mul_div_mul_left r (s + c) two_ne_zero
    calc
      (s + c) * (a + b) < (s + c) * (r / (s + c)) := mul_lt_mul_of_pos_left hlt hsc
      _ = r := mul_div_cancel₀ r hsc.ne'
  nlinarith [mul_nonneg hc hb0]

/-- In any $b$-suprametric space $(X, d)$, every Picard sequence $\{T^{[n]}(x)\}$ of a Matkowski
contraction is Cauchy (without assuming bounded orbits). -/
theorem IsBSuprametricMatkowskiContraction.isCauchySeq_iterate {s c : ℝ} {d : X → X → ℝ}
    {θ : ℝ → ℝ} {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (x : X) :
    IsCauchySeq d (fun n : ℕ ↦ (T^[n]) x) := by
  rw [isCauchySeq_iff]
  intro ε hε
  have hsc_pos : 0 < s + c := by linarith [hd.s_pos, hd.c_nonneg]
  have hsc_ge_one : 1 ≤ s + c := by linarith [hd.one_le, hd.c_nonneg]
  set δ : ℝ := min 1 (ε / (2 * (s + c)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  set δ₁ : ℝ := min 1 (δ / (2 * (s + c)))
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  set δ₂ : ℝ := min 1 (δ₁ / (2 * (s + c)))
  have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  have hstep0 : Tendsto (fun n : ℕ ↦ d ((T^[n]) x) ((T^[n + 1]) x)) atTop (nhds 0) := by
    simpa only [Function.iterate_succ_apply] using
      hT.tendsto_iterate_dist hd.isSemiMetric x (T x)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp (hT.1.tendsto_iterate_of_pos hδ₁)) δ₂ hδ₂
  have hθk : (θ^[k]) δ₁ < δ₂ := by
    have h0 := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hT.1.iterate_nonneg k hδ₁.le)] at h0
  set η : ℝ := min 1 (δ₂ / (2 * (k + 1) * (s + c) ^ (k + 1)))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hstep0) η hη
  have hstep_le : ∀ n ≥ N, d ((T^[n]) x) ((T^[n + 1]) x) < η := by
    intro n hn
    have h0 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h0
  have hchain : ∀ m ≥ N, ∀ r ≤ k,
      d ((T^[m]) x) ((T^[m + r]) x) < δ₂ := by
    intro m hm r hr
    have hshort : ∀ i < r, d ((T^[m + i]) x) ((T^[m + i + 1]) x) ≤ 1 := fun i _ ↦
      (hstep_le (m + i) (by omega)).le.trans (min_le_left _ _)
    have hsum := hd.dist_le_sum_pow_succ_mul_of_step_le_one r (fun i ↦ (T^[m + i]) x) hshort
    have hbound :
        ∑ i ∈ Finset.range r, (s + c) ^ (i + 1) * d ((T^[m + i]) x) ((T^[m + i + 1]) x) < δ₂ := by
      calc
        ∑ i ∈ Finset.range r, (s + c) ^ (i + 1) * d ((T^[m + i]) x) ((T^[m + i + 1]) x)
          ≤ ∑ _ ∈ Finset.range r, (s + c) ^ (k + 1) * η := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact mul_le_mul (pow_le_pow_right₀ hsc_ge_one (by omega))
              ((hstep_le (m + i) (by omega)).le) (hd.nonneg _ _) (by positivity)
        _ = (r : ℝ) * ((s + c) ^ (k + 1) * η) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((s + c) ^ (k + 1) * (δ₂ / (2 * (k + 1) * (s + c) ^ (k + 1)))) := by
            refine mul_le_mul (by exact_mod_cast hr)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
              (by positivity) (by positivity)
        _ < δ₂ := by
            have hk1 : (0 : ℝ) < k + 1 := by positivity
            have hsc_pow : (0 : ℝ) < (s + c) ^ (k + 1) := by positivity
            have hsimp :
                (k : ℝ) * ((s + c) ^ (k + 1) * (δ₂ / (2 * (k + 1) * (s + c) ^ (k + 1)))) =
                  ((k : ℝ) / (k + 1)) * (δ₂ / 2) := by
              field_simp [hk1.ne', hsc_pow.ne']
            rw [hsimp]
            have hlt1 : (k : ℝ) / (k + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
            nlinarith
    simpa only [Nat.add_zero] using hsum.trans_lt hbound
  have hstep_k : ∀ y : X, d ((T^[N]) x) y < δ₁ → d ((T^[N]) x) ((T^[k]) y) < δ₁ := by
    intro y hy
    have hiter_k : d ((T^[N + k]) x) ((T^[k]) y) ≤ (θ^[k]) δ₁ := by
      have h1_all : ∀ j : ℕ, d ((T^[j]) ((T^[N]) x)) ((T^[j]) y) ≤ (θ^[j]) (d ((T^[N]) x) y) := by
        intro j
        induction j with
        | zero => exact le_rfl
        | succ m ih =>
          simp only [Function.iterate_succ_apply']
          exact (hT.dist_le _ _).trans
            (hT.1.monotoneOn (hd.nonneg _ _) (hT.1.iterate_nonneg m (hd.nonneg _ _)) ih)
      have h1 : d ((T^[N + k]) x) ((T^[k]) y) ≤ (θ^[k]) (d ((T^[N]) x) y) := by
        have hk_spec := h1_all k
        rwa [← Function.iterate_add_apply, Nat.add_comm k N] at hk_spec
      have h2 : (θ^[k]) (d ((T^[N]) x) y) ≤ (θ^[k]) δ₁ :=
        hT.1.monotoneOn_iterate k (hd.nonneg _ _) hδ₁.le hy.le
      exact h1.trans h2
    have hleg1 : d ((T^[N]) x) ((T^[N + k]) x) < δ₁ / (2 * (s + c)) :=
      (hchain N le_rfl k le_rfl).trans_le (min_le_right _ _)
    have hleg2 : d ((T^[N + k]) x) ((T^[k]) y) < min 1 (δ₁ / (2 * (s + c))) :=
      hiter_k.trans_lt hθk
    exact (hd.triangle ((T^[N]) x) ((T^[k]) y) ((T^[N + k]) x)).trans_lt
      (bsuprametric_triangle_small hd.c_nonneg (hd.nonneg _ _) (hd.nonneg _ _)
        hleg1 hleg2 hsc_pos)
  have hblock : ∀ q : ℕ, d ((T^[N]) x) ((T^[N + q * k]) x) < δ₁ := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero, hd.self]
      exact hδ₁
    | succ q ih =>
      have hidx : N + (q + 1) * k = k + (N + q * k) := by ring
      rw [hidx, Function.iterate_add_apply]
      exact hstep_k _ ih
  have hnear_N : ∀ m ≥ N, d ((T^[N]) x) ((T^[m]) x) < δ := by
    intro m hm
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Function.iterate_zero_apply] at hθk
      have hδ₂_le : δ₂ ≤ δ₁ :=
        (min_le_right _ _).trans (div_le_self hδ₁.le (by linarith))
      exact False.elim (lt_irrefl δ₁ (hθk.trans_le hδ₂_le))
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      set q : ℕ := (m - N) / k
      set r : ℕ := (m - N) % k
      have hr : r ≤ k := (Nat.mod_lt _ hkpos).le
      have hm_eq : m = N + q * k + r := by
        have hdiv : q * k + r = m - N := Nat.div_add_mod' (m - N) k
        omega
      rw [hm_eq]
      have hleg1 : d ((T^[N]) x) ((T^[N + q * k]) x) < δ / (2 * (s + c)) :=
        (hblock q).trans_le (min_le_right _ _)
      have hleg2 : d ((T^[N + q * k]) x) ((T^[N + q * k + r]) x) <
          min 1 (δ / (2 * (s + c))) := by
        have hδ₁_le : δ₁ ≤ δ :=
          (min_le_right _ _).trans (div_le_self hδ.le (by linarith))
        refine (hchain (N + q * k) (by omega) r hr).trans_le ?_
        exact min_le_min le_rfl (div_le_div_of_nonneg_right hδ₁_le (by positivity))
      exact (hd.triangle ((T^[N]) x) ((T^[N + q * k + r]) x) ((T^[N + q * k]) x)).trans_lt
        (bsuprametric_triangle_small hd.c_nonneg (hd.nonneg _ _) (hd.nonneg _ _)
          hleg1 hleg2 hsc_pos)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmN : d ((T^[m]) x) ((T^[N]) x) < ε / (2 * (s + c)) := by
    rw [hd.symm]
    exact (hnear_N m hm).trans_le (min_le_right _ _)
  have hnN : d ((T^[N]) x) ((T^[n]) x) < min 1 (ε / (2 * (s + c))) := hnear_N n hn
  exact (hd.triangle ((T^[m]) x) ((T^[n]) x) ((T^[N]) x)).trans_lt
    (bsuprametric_triangle_small hd.c_nonneg (hd.nonneg _ _) (hd.nonneg _ _)
      hmN hnN hsc_pos)

/-- **Berzig's Matkowski Fixed-Point Theorem**: on any nonempty complete $b$-suprametric space
$(X, d)$, every Matkowski contraction $T : X \to X$ possesses a unique fixed point. -/
theorem IsBSuprametricMatkowskiContraction.existsUnique_fixedPt [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x₀)
  have hTp : ConvergesTo d (fun n : ℕ ↦ (T^[n + 1]) x₀) (T p) := by
    simpa only [Function.iterate_succ_apply'] using hT.seq_continuous hd.isSemiMetric hp
  have hp_shift : ConvergesTo d (fun n : ℕ ↦ (T^[n + 1]) x₀) p :=
    (convergesTo_add_iff 1).mpr hp
  have hfp : Function.IsFixedPt T p := hd.convergesTo_unique hTp hp_shift
  exact ⟨p, hfp, fun q hq ↦ hT.eq_of_isFixedPt hd.isSemiMetric hq hfp⟩

/-- Canonical fixed point of a Matkowski contraction on a nonempty complete $b$-suprametric
space. -/
@[expose] noncomputable def IsBSuprametricMatkowskiContraction.fixedPoint [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) : X :=
  (hT.existsUnique_fixedPt hd hc).choose

/-- Definitional unfolding of `PaperLib.BMetric.IsBSuprametricMatkowskiContraction.fixedPoint`. -/
lemma IsBSuprametricMatkowskiContraction.fixedPoint_def [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) :
    hT.fixedPoint hd hc = (hT.existsUnique_fixedPt hd hc).choose := rfl

/-- The canonical fixed point is a fixed point of $T$. -/
theorem IsBSuprametricMatkowskiContraction.isFixedPt_fixedPoint [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) :
    Function.IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.1

/-- Any fixed point equals the canonical fixed point. -/
theorem IsBSuprametricMatkowskiContraction.eq_fixedPoint_of_isFixedPt [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) {q : X}
    (hq : Function.IsFixedPt T q) :
    q = hT.fixedPoint hd hc :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.2 q hq

/-- Every Picard sequence $\{T^{[n]}(x)\}$ converges to the unique fixed point in $(X, d)$. -/
theorem IsBSuprametricMatkowskiContraction.tendsto_iterate [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (hc : IsComplete d) (x : X) :
    ConvergesTo d (fun n : ℕ ↦ (T^[n]) x) (hT.fixedPoint hd hc) := by
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd x)
  have hTp : ConvergesTo d (fun n : ℕ ↦ (T^[n + 1]) x) (T p) := by
    simpa only [Function.iterate_succ_apply'] using hT.seq_continuous hd.isSemiMetric hp
  have hfp : Function.IsFixedPt T p :=
    hd.convergesTo_unique hTp ((convergesTo_add_iff 1).mpr hp)
  rwa [hT.eq_fixedPoint_of_isFixedPt hd hc hfp] at hp

/-- Specialization of Berzig's Matkowski fixed-point theorem to complete suprametric spaces. -/
theorem IsBSuprametricMatkowskiContraction.existsUnique_fixedPt_of_isSuprametric [Nonempty X]
    {c : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsSuprametric c d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt hd.isBSuprametric_one hc

/-- Specialization of Berzig's Matkowski fixed-point theorem to complete $b$-metric spaces
(Czerwik–Kajántó–Lukács). -/
theorem IsBSuprametricMatkowskiContraction.existsUnique_fixedPt_of_isBMetric [Nonempty X]
    {s : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsBMetric s d) (hc : IsComplete d) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt (IsBMetric.isBSuprametric_zero hd) hc

end BerzigMatkowski

/-! ### Ćirić–Matkowski Generalized Contractions on $b$-Suprametric Spaces -/

section CiricMatkowski

variable {X : Type*}

/-- The Ćirić three-term maximum $M_T(x, y) = \max\{d(x, y), d(x, T(x)), d(y, T(y))\}$. -/
@[expose] def ciricMax (d : X → X → ℝ) (T : X → X) (x y : X) : ℝ :=
  max (d x y) (max (d x (T x)) (d y (T y)))

/-- Definitional unfolding of `PaperLib.BMetric.ciricMax`. -/
lemma ciricMax_def (d : X → X → ℝ) (T : X → X) (x y : X) :
    ciricMax d T x y = max (d x y) (max (d x (T x)) (d y (T y))) := rfl

/-- Pointwise evaluation of `PaperLib.BMetric.ciricMax`. -/
@[grind =]
lemma ciricMax_apply (d : X → X → ℝ) (T : X → X) (x y : X) :
    ciricMax d T x y = max (d x y) (max (d x (T x)) (d y (T y))) := rfl

/-- Nonnegativity of `PaperLib.BMetric.ciricMax` for a semimetric $d$. -/
lemma ciricMax_nonneg {d : X → X → ℝ} (hd : IsSemiMetric d) (T : X → X) (x y : X) :
    0 ≤ ciricMax d T x y :=
  (hd.nonneg x y).trans (le_max_left _ _)

/-- Symmetry of `PaperLib.BMetric.ciricMax` for a semimetric $d$. -/
lemma ciricMax_symm {d : X → X → ℝ} (hd : IsSemiMetric d) (T : X → X) (x y : X) :
    ciricMax d T x y = ciricMax d T y x := by
  simp only [ciricMax_apply, hd.symm x y, max_comm (d x (T x)) (d y (T y))]

/-- At two fixed points $p, q$ of $T$, `PaperLib.BMetric.ciricMax` reduces to $d(p, q)$. -/
lemma ciricMax_of_isFixedPt {d : X → X → ℝ} (hd : IsSemiMetric d) {T : X → X}
    {p q : X} (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) :
    ciricMax d T p q = d p q := by
  simp only [ciricMax_apply, hp.eq, hq.eq, hd.self, max_self]
  exact max_eq_left (hd.nonneg p q)

/-- Lower bound $d(x, y) \le M_T(x, y)$. -/
lemma dist_le_ciricMax (d : X → X → ℝ) (T : X → X) (x y : X) :
    d x y ≤ ciricMax d T x y :=
  le_max_left _ _

/-- Lower bound $d(x, T(x)) \le M_T(x, y)$. -/
lemma dist_self_apply_le_ciricMax_left (d : X → X → ℝ) (T : X → X) (x y : X) :
    d x (T x) ≤ ciricMax d T x y :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Lower bound $d(y, T(y)) \le M_T(x, y)$. -/
lemma dist_self_apply_le_ciricMax_right (d : X → X → ℝ) (T : X → X) (x y : X) :
    d y (T y) ≤ ciricMax d T x y :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- A self-mapping $T : X \to X$ is a *Ćirić–Matkowski generalized contraction* with comparison
function $\theta \in \Theta_1$ on $(X, d)$ if $\theta$ is a Matkowski–Rus comparison function and
$d(T(x), T(y)) \le \theta(\max\{d(x, y), d(x, T(x)), d(y, T(y))\})$ for all $x, y \in X$. -/
@[expose] def IsCiricMatkowskiContraction (d : X → X → ℝ) (θ : ℝ → ℝ) (T : X → X) : Prop :=
  IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (ciricMax d T x y)

/-- Definitional unfolding of `PaperLib.BMetric.IsCiricMatkowskiContraction`. -/
lemma isCiricMatkowskiContraction_def (d : X → X → ℝ) (θ : ℝ → ℝ) (T : X → X) :
    IsCiricMatkowskiContraction d θ T =
      (IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (ciricMax d T x y)) := rfl

/-- Unfolding characterization of `PaperLib.BMetric.IsCiricMatkowskiContraction`. -/
lemma isCiricMatkowskiContraction_iff {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X} :
    IsCiricMatkowskiContraction d θ T ↔
      IsComparisonFunction θ ∧ ∀ x y : X, d (T x) (T y) ≤ θ (ciricMax d T x y) := Iff.rfl

/-- Underlying comparison function of a Ćirić–Matkowski contraction. -/
lemma IsCiricMatkowskiContraction.isComparisonFunction {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsCiricMatkowskiContraction d θ T) :
    IsComparisonFunction θ := hT.1

/-- Contraction inequality of a Ćirić–Matkowski contraction. -/
lemma IsCiricMatkowskiContraction.dist_le {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (x y : X) :
    d (T x) (T y) ≤ θ (ciricMax d T x y) := hT.2 x y

/-- Every Matkowski contraction on a semimetric space is a Ćirić–Matkowski generalized
contraction. -/
theorem IsBSuprametricMatkowskiContraction.isCiricMatkowskiContraction {d : X → X → ℝ}
    {θ : ℝ → ℝ} {T : X → X} (hT : IsBSuprametricMatkowskiContraction d θ T)
    (hd : IsSemiMetric d) :
    IsCiricMatkowskiContraction d θ T := by
  refine ⟨hT.1, fun x y ↦ ?_⟩
  exact (hT.dist_le x y).trans
    (hT.1.monotoneOn (hd.nonneg x y) (ciricMax_nonneg hd T x y) (dist_le_ciricMax d T x y))

/-- A Ćirić–Matkowski contraction on a semimetric space has at most one fixed point. -/
theorem IsCiricMatkowskiContraction.eq_of_isFixedPt {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsCiricMatkowskiContraction d θ T) (hd : IsSemiMetric d)
    {p q : X} (hp : Function.IsFixedPt T p) (hq : Function.IsFixedPt T q) :
    p = q := by
  by_contra hpq
  have hpos : 0 < d p q := hd.pos_of_ne hpq
  have hle : d p q ≤ θ (d p q) := by
    calc
      d p q = d (T p) (T q) := by rw [hp.eq, hq.eq]
      _ ≤ θ (ciricMax d T p q) := hT.dist_le p q
      _ = θ (d p q) := by rw [ciricMax_of_isFixedPt hd hp hq]
  exact lt_irrefl (d p q) (hle.trans_lt (hT.1.apply_lt_self hpos))

/-- Step decay along a Picard sequence: $d(T^{[n+1]}(x), T^{[n]}(x)) \le
\theta^{[n]}(d(T(x), x))$ for all $n \in \mathbb{N}$. -/
theorem IsCiricMatkowskiContraction.step_le {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsCiricMatkowskiContraction d θ T) (hd : IsSemiMetric d)
    (x : X) (n : ℕ) :
    d ((T^[n + 1]) x) ((T^[n]) x) ≤ (θ^[n]) (d (T x) x) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep1 : d ((T^[k + 2]) x) ((T^[k + 1]) x) ≤
        θ (max (d ((T^[k + 1]) x) ((T^[k]) x)) (d ((T^[k + 2]) x) ((T^[k + 1]) x))) := by
      have hraw := hT.dist_le ((T^[k + 1]) x) ((T^[k]) x)
      have hT1 : T ((T^[k + 1]) x) = (T^[k + 2]) x :=
        (Function.iterate_succ_apply' T (k + 1) x).symm
      have hT0 : T ((T^[k]) x) = (T^[k + 1]) x := (Function.iterate_succ_apply' T k x).symm
      rw [ciricMax_apply] at hraw
      change d (T ((T^[k + 1]) x)) (T ((T^[k]) x)) ≤
        θ (max (d ((T^[k + 1]) x) ((T^[k]) x))
          (max (d ((T^[k + 1]) x) (T ((T^[k + 1]) x))) (d ((T^[k]) x) (T ((T^[k]) x))))) at hraw
      rw [hT1, hT0] at hraw
      have hsym1 : d ((T^[k]) x) ((T^[k + 1]) x) = d ((T^[k + 1]) x) ((T^[k]) x) := hd.symm _ _
      have hsym2 : d ((T^[k + 1]) x) ((T^[k + 2]) x) = d ((T^[k + 2]) x) ((T^[k + 1]) x) :=
        hd.symm _ _
      rw [hsym1, hsym2] at hraw
      have hmax_eq :
          max (d ((T^[k + 1]) x) ((T^[k]) x))
              (max (d ((T^[k + 2]) x) ((T^[k + 1]) x)) (d ((T^[k + 1]) x) ((T^[k]) x))) =
            max (d ((T^[k + 1]) x) ((T^[k]) x)) (d ((T^[k + 2]) x) ((T^[k + 1]) x)) :=
        le_antisymm
          (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
          (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      rwa [hmax_eq] at hraw
    have hle_prev : d ((T^[k + 2]) x) ((T^[k + 1]) x) ≤ d ((T^[k + 1]) x) ((T^[k]) x) := by
      by_contra hgt
      push Not at hgt
      have hpos : 0 < d ((T^[k + 2]) x) ((T^[k + 1]) x) :=
        lt_of_le_of_lt (hd.nonneg _ _) hgt
      rw [max_eq_right hgt.le] at hstep1
      exact lt_irrefl _ (hstep1.trans_lt (hT.1.apply_lt_self hpos))
    rw [max_eq_left hle_prev] at hstep1
    rw [Function.iterate_succ_apply' θ k]
    exact hstep1.trans
      (hT.1.monotoneOn (hd.nonneg _ _) (hT.1.iterate_nonneg k (hd.nonneg (T x) x)) ih)

/-- Adjacent distances along a Picard orbit converge to $0$:
$\lim_{n \to \infty} d(T^{[n+1]}(x), T^{[n]}(x)) = 0$. -/
theorem IsCiricMatkowskiContraction.tendsto_succ_iterate {d : X → X → ℝ} {θ : ℝ → ℝ}
    {T : X → X} (hT : IsCiricMatkowskiContraction d θ T) (hd : IsSemiMetric d) (x : X) :
    Tendsto (fun n : ℕ ↦ d ((T^[n + 1]) x) ((T^[n]) x)) atTop (nhds 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hT.1.tendsto_iterate_of_nonneg (hd.nonneg (T x) x))
    (fun _ ↦ hd.nonneg _ _) (hT.step_le hd x)

/-- Fixed-lag distances along a Picard orbit in a $b$-suprametric space converge to $0$:
$\lim_{n \to \infty} d(T^{[n+m]}(x), T^{[n]}(x)) = 0$ for every $m \in \mathbb{N}$. -/
theorem IsCiricMatkowskiContraction.tendsto_shift_iterate {s c : ℝ} {d : X → X → ℝ}
    {θ : ℝ → ℝ} {T : X → X} (hT : IsCiricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) (x : X) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ d ((T^[n + m]) x) ((T^[n]) x)) atTop (nhds 0) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, hd.self]
    exact tendsto_const_nhds
  | succ k ih =>
    have hstep_k : Tendsto (fun n : ℕ ↦ d ((T^[n + k + 1]) x) ((T^[n + k]) x)) atTop (nhds 0) :=
      (tendsto_add_atTop_iff_nat k).mpr (hT.tendsto_succ_iterate hd.isSemiMetric x)
    have hrhs : Tendsto (fun n : ℕ ↦
        s * (d ((T^[n + k + 1]) x) ((T^[n + k]) x) + d ((T^[n + k]) x) ((T^[n]) x)) +
          c * d ((T^[n + k + 1]) x) ((T^[n + k]) x) * d ((T^[n + k]) x) ((T^[n]) x))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          s * (d ((T^[n + k + 1]) x) ((T^[n + k]) x) + d ((T^[n + k]) x) ((T^[n]) x)))
          atTop (nhds 0) := by
        simpa using (hstep_k.add ih).const_mul s
      have h2 : Tendsto (fun n : ℕ ↦
          c * d ((T^[n + k + 1]) x) ((T^[n + k]) x) * d ((T^[n + k]) x) ((T^[n]) x))
          atTop (nhds 0) := by
        simpa using ((hstep_k.const_mul c).mul ih)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ hd.nonneg _ _) (fun n ↦ ?_)
    have hidx : n + (k + 1) = n + k + 1 := by ring
    rw [hidx]
    exact hd.triangle ((T^[n + k + 1]) x) ((T^[n]) x) ((T^[n + k]) x)

private lemma exists_unbounded_pair_seq {d : X → X → ℝ} {u : ℕ → X} (hnc : ¬ IsCauchySeq d u) :
    ∃ ε > 0, ∃ a b : ℕ → ℕ, ∀ k : ℕ, k ≤ a k ∧ k ≤ b k ∧ ε ≤ d (u (a k)) (u (b k)) := by
  rw [isCauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hpair⟩ := hnc
  choose a ha b hb hab using hpair
  exact ⟨ε, hε, a, b, fun k ↦ ⟨ha k, hb k, hab k⟩⟩

private lemma bsuprametric_five_term_bound {s c d1 d2 d3 d4 : ℝ}
    (hs : 1 ≤ s)
    {x0 x1 y1 y0 : X} {d : X → X → ℝ}
    (htri1 : d x0 y0 ≤ s * (d x0 x1 + d x1 y0) + c * d x0 x1 * d x1 y0)
    (htri2 : d x1 y0 ≤ s * (d x1 y1 + d y1 y0) + c * d x1 y1 * d y1 y0)
    (h1 : d x0 x1 = d1) (h2 : d y1 y0 = d2) (h3 : d x1 y1 = d3) (h4 : d x1 y0 = d4) :
    d x0 y0 ≤ s * d1 + s ^ 2 * d2 + s ^ 2 * d3 + s * c * d3 * d2 + c * d1 * d4 := by
  rw [h1, h4] at htri1
  rw [h3, h2, h4] at htri2
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hmul : s * d4 ≤ s * (s * (d3 + d2) + c * d3 * d2) :=
    mul_le_mul_of_nonneg_left htri2 hs0
  calc
    d x0 y0 ≤ s * d1 + s * d4 + c * d1 * d4 := by linarith
    _ ≤ s * d1 + s * (s * (d3 + d2) + c * d3 * d2) + c * d1 * d4 := by linarith
    _ = s * d1 + s ^ 2 * d2 + s ^ 2 * d3 + s * c * d3 * d2 + c * d1 * d4 := by ring

/-- In any $b$-suprametric space $(X, d)$, if a point $x \in X$ has a $d$-bounded Picard orbit
under a Ćirić–Matkowski contraction $T$, then its Picard sequence $\{T^{[n]}(x)\}$ is Cauchy. -/
theorem IsCiricMatkowskiContraction.isCauchySeq_iterate {s c : ℝ} {d : X → X → ℝ}
    {θ : ℝ → ℝ} {T : X → X} (hT : IsCiricMatkowskiContraction d θ T)
    (hd : IsBSuprametric s c d) {x : X} (horb : HasBoundedOrbit d T x) :
    IsCauchySeq d (fun n : ℕ ↦ (T^[n]) x) := by
  by_contra hnc
  obtain ⟨ε, hε, a, b, hab⟩ := exists_unbounded_pair_seq hnc
  obtain ⟨M, hM, hbound⟩ := horb.exists_bound
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hd.s_pos
  have hs2_ge_one : 1 ≤ s ^ 2 := one_le_pow₀ hd.one_le
  obtain ⟨p, hp⟩ := (Metric.tendsto_atTop.mp (hT.1.tendsto_iterate_of_pos hM))
    (ε / (2 * s ^ 2)) (by positivity)
  have hθp : (θ^[p]) M < ε / (2 * s ^ 2) := by
    have h0 := hp p le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hT.1.iterate_nonneg p hM.le)] at h0
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpeq : p = 0 := by omega
    subst hpeq
    simp only [Function.iterate_zero_apply] at hθp
    have hεM : ε ≤ M := (hab 0).2.2.trans (hbound (a 0) (b 0))
    have hdiv : ε / (2 * s ^ 2) ≤ ε := div_le_self hε.le (by nlinarith)
    linarith
  set u : ℕ → X := fun n ↦ (T^[n]) x
  have hnot_liminf_zero :
      ∀ j : ℕ, ∃ η > 0, ∃ K : ℕ, ∀ k ≥ K, η ≤ d (u (a k + j)) (u (b k + j)) := by
    intro j
    by_contra hall
    push Not at hall
    have hshift_tendsto : Tendsto (fun n : ℕ ↦ d (u (n + j)) (u n)) atTop (nhds 0) :=
      hT.tendsto_shift_iterate hd x j
    set B : ℝ := s * (1 + 1) + c * 1 * 1
    have hB0 : 0 ≤ B := by positivity [hd.s_pos, hd.c_nonneg]
    set D₁ : ℝ := s + s ^ 2 + s ^ 2 + s * c * 1 + c * B + 1
    have hD₁ : 0 < D₁ := by positivity [hd.s_pos, hd.c_nonneg]
    set δ : ℝ := min 1 (ε / (2 * D₁))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hshift_tendsto) δ hδ
    have hshift_lt : ∀ n ≥ N₁, d (u (n + j)) (u n) < δ := by
      intro n hn
      have h0 := hN₁ n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h0
    obtain ⟨k, hkN, hwk⟩ := hall δ hδ N₁
    have hak : N₁ ≤ a k := hkN.trans (hab k).1
    have hbk : N₁ ≤ b k := hkN.trans (hab k).2.1
    have hd1 : d (u (a k)) (u (a k + j)) < δ := by
      rw [hd.symm]
      exact hshift_lt (a k) hak
    have hd2 : d (u (b k + j)) (u (b k)) < δ := hshift_lt (b k) hbk
    have hd2_le1 : d (u (b k + j)) (u (b k)) ≤ 1 := hd2.le.trans (min_le_left _ _)
    have hwk_le1 : d (u (a k + j)) (u (b k + j)) ≤ 1 := hwk.le.trans (min_le_left _ _)
    have hd4_leB : d (u (a k + j)) (u (b k)) ≤ B := by
      have htri := hd.triangle (u (a k + j)) (u (b k)) (u (b k + j))
      have hprod : c * d (u (a k + j)) (u (b k + j)) * d (u (b k + j)) (u (b k)) ≤ c * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hwk_le1 hd.c_nonneg) hd2_le1
          (hd.nonneg _ _) (mul_nonneg hd.c_nonneg zero_le_one)
      nlinarith [hd.s_pos]
    have hfive := bsuprametric_five_term_bound hd.one_le
      (hd.triangle (u (a k)) (u (b k)) (u (a k + j)))
      (hd.triangle (u (a k + j)) (u (b k)) (u (b k + j)))
      rfl rfl rfl rfl
    have hsc_prod : s * c * d (u (a k + j)) (u (b k + j)) * d (u (b k + j)) (u (b k)) ≤
        s * c * 1 * δ := by
      have hsc0 : 0 ≤ s * c := mul_nonneg hd.s_nonneg hd.c_nonneg
      exact mul_le_mul (mul_le_mul_of_nonneg_left hwk_le1 hsc0) hd2.le
        (hd.nonneg _ _) (mul_nonneg hsc0 zero_le_one)
    have hc_prod : c * d (u (a k)) (u (a k + j)) * d (u (a k + j)) (u (b k)) ≤
        c * B * δ := by
      calc
        c * d (u (a k)) (u (a k + j)) * d (u (a k + j)) (u (b k))
          = c * d (u (a k + j)) (u (b k)) * d (u (a k)) (u (a k + j)) := by ring
        _ ≤ c * B * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd4_leB hd.c_nonneg) hd1.le
            (hd.nonneg _ _) (mul_nonneg hd.c_nonneg hB0)
    have hsum_le : d (u (a k)) (u (b k)) < D₁ * δ := by
      dsimp only [D₁]
      nlinarith [hd.s_pos, hs2_pos, hδ]
    have hδ_bound : D₁ * δ < ε := by
      have hδ_le : δ ≤ ε / (2 * D₁) := min_le_right _ _
      calc
        D₁ * δ ≤ D₁ * (ε / (2 * D₁)) := mul_le_mul_of_nonneg_left hδ_le hD₁.le
        _ = (D₁ * ε) / (D₁ * 2) := by ring
        _ = ε / 2 := mul_div_mul_left ε 2 hD₁.ne'
        _ < ε := half_lt_self hε
    exact not_lt_of_ge (hab k).2.2 (hsum_le.trans hδ_bound)
  choose η_seq hη_pos K_seq hK_bound using hnot_liminf_zero
  set δ_min : ℝ := (Finset.Icc 1 p).inf' (by simp [hp1]) η_seq
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hη_pos j
  set K₁ : ℕ := (Finset.Icc 1 p).sup K_seq
  have hw_ge : ∀ j ∈ Finset.Icc 1 p, ∀ k ≥ K₁, δ_min ≤ d (u (a k + j)) (u (b k + j)) := by
    intro j hj k hk
    have hk_j : K_seq j ≤ k := (Finset.le_sup hj).trans hk
    exact (Finset.inf'_le η_seq hj).trans (hK_bound j k hk_j)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp (hT.tendsto_succ_iterate hd.isSemiMetric x))
    (δ_min / 2) (half_pos hδ_min_pos)
  have hsucc_lt : ∀ r ≥ K₂, d (u r) (u (r + 1)) < δ_min / 2 := by
    intro r hr
    rw [hd.symm]
    have h0 := hK₂ r hr
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h0
  have hcontract_j : ∀ j ∈ Finset.Icc 1 p, ∀ k ≥ max K₁ K₂,
      d (u (a k + j)) (u (b k + j)) ≤ θ (d (u (a k + (j - 1))) (u (b k + (j - 1)))) := by
    intro j hj k hk
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : K₂ ≤ k := (le_max_right _ _).trans hk
    have hwj : δ_min ≤ d (u (a k + j)) (u (b k + j)) := hw_ge j hj k hk1
    have ha_step : d (u (a k + (j - 1))) (u (a k + j)) < δ_min := by
      have hidx : a k + j = a k + (j - 1) + 1 := by omega
      rw [hidx]
      exact (hsucc_lt (a k + (j - 1)) (by have := (hab k).1; omega)).trans
        (half_lt_self hδ_min_pos)
    have hb_step : d (u (b k + (j - 1))) (u (b k + j)) < δ_min := by
      have hidx : b k + j = b k + (j - 1) + 1 := by omega
      rw [hidx]
      exact (hsucc_lt (b k + (j - 1)) (by have := (hab k).2.1; omega)).trans
        (half_lt_self hδ_min_pos)
    have hraw := hT.dist_le (u (a k + (j - 1))) (u (b k + (j - 1)))
    have hTa : T (u (a k + (j - 1))) = u (a k + j) := by
      have hidx : a k + j = a k + (j - 1) + 1 := by omega
      rw [hidx]
      exact (Function.iterate_succ_apply' T (a k + (j - 1)) x).symm
    have hTb : T (u (b k + (j - 1))) = u (b k + j) := by
      have hidx : b k + j = b k + (j - 1) + 1 := by omega
      rw [hidx]
      exact (Function.iterate_succ_apply' T (b k + (j - 1)) x).symm
    rw [hTa, hTb] at hraw
    have hmax_eq : ciricMax d T (u (a k + (j - 1))) (u (b k + (j - 1))) =
        d (u (a k + (j - 1))) (u (b k + (j - 1))) := by
      rw [ciricMax_apply, hTa, hTb, max_eq_left_iff, max_le_iff]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hpos : 0 < ciricMax d T (u (a k + (j - 1))) (u (b k + (j - 1))) := by
          rw [ciricMax_apply, hTa]
          exact (lt_of_le_of_lt (hd.nonneg _ _) hlt).trans_le
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have hlt_δ : ciricMax d T (u (a k + (j - 1))) (u (b k + (j - 1))) < δ_min := by
          rw [ciricMax_apply, hTa, hTb]
          exact max_lt (hlt.trans ha_step) (max_lt ha_step hb_step)
        exact not_lt_of_ge hwj (hraw.trans_lt ((hT.1.apply_lt_self hpos).trans hlt_δ))
      · by_contra hlt
        push Not at hlt
        have hpos : 0 < ciricMax d T (u (a k + (j - 1))) (u (b k + (j - 1))) := by
          rw [ciricMax_apply, hTb]
          exact (lt_of_le_of_lt (hd.nonneg _ _) hlt).trans_le
            (le_trans (le_max_right _ _) (le_max_right _ _))
        have hlt_δ : ciricMax d T (u (a k + (j - 1))) (u (b k + (j - 1))) < δ_min := by
          rw [ciricMax_apply, hTa, hTb]
          exact max_lt (hlt.trans hb_step) (max_lt ha_step hb_step)
        exact not_lt_of_ge hwj (hraw.trans_lt ((hT.1.apply_lt_self hpos).trans hlt_δ))
    rwa [hmax_eq] at hraw
  have hiter_p : ∀ k ≥ max K₁ K₂, d (u (a k + p)) (u (b k + p)) ≤ (θ^[p]) M := by
    intro k hk
    have hiter_j : ∀ j ≤ p, d (u (a k + j)) (u (b k + j)) ≤ (θ^[j]) (d (u (a k)) (u (b k))) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ m ih =>
        have hm_mem : m + 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        have hstep := hcontract_j (m + 1) hm_mem k hk
        simp only [Nat.add_sub_cancel] at hstep
        simp only [Function.iterate_succ_apply']
        exact hstep.trans (hT.1.monotoneOn (hd.nonneg _ _)
          (hT.1.iterate_nonneg m (hd.nonneg _ _)) (ih (by omega)))
    exact (hiter_j p le_rfl).trans
      (hT.1.monotoneOn_iterate p (hd.nonneg _ _) hM.le (hbound (a k) (b k)))
  have hshift_p : Tendsto (fun n : ℕ ↦ d (u (n + p)) (u n)) atTop (nhds 0) :=
    hT.tendsto_shift_iterate hd x p
  set B_p : ℝ := s * (M + 1) + c * M * 1
  have hBp0 : 0 ≤ B_p := by positivity [hd.s_pos, hd.c_nonneg, hM]
  have hden_pos : 0 < s + s ^ 2 + s * c * M + c * B_p + 1 := by
    positivity [hd.s_pos, hd.c_nonneg, hM]
  set γ : ℝ := min 1 (ε / (4 * (s + s ^ 2 + s * c * M + c * B_p + 1)))
  have hγ : 0 < γ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨N_p, hN_p⟩ := (Metric.tendsto_atTop.mp hshift_p) γ hγ
  have hshift_p_lt : ∀ n ≥ N_p, d (u (n + p)) (u n) < γ := by
    intro n hn
    have h0 := hN_p n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h0
  set k₀ : ℕ := max (max K₁ K₂) N_p
  have ha0 : N_p ≤ a k₀ := (le_max_right _ _).trans (hab k₀).1
  have hb0 : N_p ≤ b k₀ := (le_max_right _ _).trans (hab k₀).2.1
  have hd1 : d (u (a k₀)) (u (a k₀ + p)) < γ := by
    rw [hd.symm]
    exact hshift_p_lt (a k₀) ha0
  have hd2 : d (u (b k₀ + p)) (u (b k₀)) < γ := hshift_p_lt (b k₀) hb0
  have hd3 : d (u (a k₀ + p)) (u (b k₀ + p)) < ε / (2 * s ^ 2) :=
    (hiter_p k₀ (le_max_left _ _)).trans_lt hθp
  have hd3_leM : d (u (a k₀ + p)) (u (b k₀ + p)) ≤ M := hbound _ _
  have hd2_le1 : d (u (b k₀ + p)) (u (b k₀)) ≤ 1 := hd2.le.trans (min_le_left _ _)
  have hd4_leB : d (u (a k₀ + p)) (u (b k₀)) ≤ B_p := by
    have htri := hd.triangle (u (a k₀ + p)) (u (b k₀)) (u (b k₀ + p))
    have hprod : c * d (u (a k₀ + p)) (u (b k₀ + p)) * d (u (b k₀ + p)) (u (b k₀)) ≤ c * M * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd3_leM hd.c_nonneg) hd2_le1
        (hd.nonneg _ _) (mul_nonneg hd.c_nonneg hM.le)
    nlinarith [hd.s_pos]
  have hfive := bsuprametric_five_term_bound hd.one_le
    (hd.triangle (u (a k₀)) (u (b k₀)) (u (a k₀ + p)))
    (hd.triangle (u (a k₀ + p)) (u (b k₀)) (u (b k₀ + p)))
    rfl rfl rfl rfl
  have hsc_prod : s * c * d (u (a k₀ + p)) (u (b k₀ + p)) * d (u (b k₀ + p)) (u (b k₀)) ≤
      s * c * M * γ := by
    have hsc0 : 0 ≤ s * c := mul_nonneg hd.s_nonneg hd.c_nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd3_leM hsc0) hd2.le
      (hd.nonneg _ _) (mul_nonneg hsc0 hM.le)
  have hc_prod : c * d (u (a k₀)) (u (a k₀ + p)) * d (u (a k₀ + p)) (u (b k₀)) ≤
      c * B_p * γ := by
    calc
      c * d (u (a k₀)) (u (a k₀ + p)) * d (u (a k₀ + p)) (u (b k₀))
        = c * d (u (a k₀ + p)) (u (b k₀)) * d (u (a k₀)) (u (a k₀ + p)) := by ring
      _ ≤ c * B_p * γ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd4_leB hd.c_nonneg) hd1.le
          (hd.nonneg _ _) (mul_nonneg hd.c_nonneg hBp0)
  have hs2_hd3 : s ^ 2 * d (u (a k₀ + p)) (u (b k₀ + p)) < ε / 2 := by
    calc
      s ^ 2 * d (u (a k₀ + p)) (u (b k₀ + p)) < s ^ 2 * (ε / (2 * s ^ 2)) :=
        mul_lt_mul_of_pos_left hd3 hs2_pos
      _ = (s ^ 2 / s ^ 2) * (ε / 2) := by ring
      _ = ε / 2 := by rw [div_self hs2_pos.ne', one_mul]
  have hγ_bound : (s + s ^ 2 + s * c * M + c * B_p + 1) * γ < ε / 2 := by
    set D : ℝ := s + s ^ 2 + s * c * M + c * B_p + 1
    have hD : 0 < D := hden_pos
    have hγ_le : γ ≤ ε / (4 * D) := min_le_right _ _
    calc
      D * γ ≤ D * (ε / (4 * D)) := mul_le_mul_of_nonneg_left hγ_le hD.le
      _ = (D * ε) / (D * 4) := by ring
      _ = ε / 4 := mul_div_mul_left ε 4 hD.ne'
      _ < ε / 2 := by linarith
  have htotal : d (u (a k₀)) (u (b k₀)) < ε := by
    nlinarith [hd.s_pos, hs2_pos, hγ]
  exact not_lt_of_ge (hab k₀).2.2 htotal

/-- If the Picard sequence $\{T^{[n]}(x)\}$ converges to $z \in X$ and $T$ is sequentially
continuous with respect to $d$, then $z$ is a fixed point of $T$. -/
theorem IsCiricMatkowskiContraction.isFixedPt_of_convergesTo_of_seqContinuous {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (_hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d)
    (hTcont : ∀ (y : X) (seq : ℕ → X),
      ConvergesTo d seq y → ConvergesTo d (fun n : ℕ ↦ T (seq n)) (T y))
    {x z : X} (hz : ConvergesTo d (fun n : ℕ ↦ (T^[n]) x) z) :
    Function.IsFixedPt T z := by
  have hTz : ConvergesTo d (fun n : ℕ ↦ (T^[n + 1]) x) (T z) := by
    simpa only [Function.iterate_succ_apply'] using hTcont z (fun n : ℕ ↦ (T^[n]) x) hz
  exact hd.convergesTo_unique hTz ((convergesTo_add_iff 1).mpr hz)

/-- If the Picard sequence $\{T^{[n]}(x)\}$ converges to $z \in X$ and $d$ is sequentially
separately continuous, then $z$ is a fixed point of $T$. -/
theorem IsCiricMatkowskiContraction.isFixedPt_of_convergesTo_of_isSeqSeparatelyContinuous {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d)
    (hdcont : IsSeqSeparatelyContinuous d)
    {x z : X} (hz : ConvergesTo d (fun n : ℕ ↦ (T^[n]) x) z) :
    Function.IsFixedPt T z := by
  by_contra hne
  have hpos : 0 < d z (T z) := hd.pos_of_ne (Ne.symm hne)
  have hstep0 : Tendsto (fun n : ℕ ↦ d ((T^[n]) x) ((T^[n + 1]) x)) atTop (nhds 0) := by
    have h0 := hT.tendsto_succ_iterate hd.isSemiMetric x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ hd.nonneg _ _) (fun n ↦ ?_)
    rw [hd.symm]
  obtain ⟨N₁, hN₁⟩ := (hd.isSemiMetric.convergesTo_iff_eps.mp hz) (d z (T z)) hpos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hstep0) (d z (T z)) hpos
  have hevent : ∀ n ≥ max N₁ N₂, d ((T^[n + 1]) x) (T z) ≤ θ (d z (T z)) := by
    intro n hn
    have h1 : d ((T^[n]) x) z ≤ d z (T z) := (hN₁ n ((le_max_left _ _).trans hn)).le
    have h2 : d ((T^[n]) x) ((T^[n.succ]) x) ≤ d z (T z) := by
      have h0 := hN₂ n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h0
      exact h0.le
    have hmax : ciricMax d T ((T^[n]) x) z = d z (T z) := by
      rw [ciricMax_apply, ← Function.iterate_succ_apply' T n x]
      exact le_antisymm (max_le h1 (max_le h2 le_rfl))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    calc
      d ((T^[n + 1]) x) (T z) = d (T ((T^[n]) x)) (T z) := by
        rw [Function.iterate_succ_apply']
      _ ≤ θ (ciricMax d T ((T^[n]) x) z) := hT.dist_le ((T^[n]) x) z
      _ = θ (d z (T z)) := by rw [hmax]
  have hlim : Tendsto (fun n : ℕ ↦ d ((T^[n + 1]) x) (T z)) atTop (nhds (d z (T z))) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (hd.isSemiMetric.tendsto_left_of_isSeqSeparatelyContinuous hdcont (T z) hz)
  have hle_θ : d z (T z) ≤ θ (d z (T z)) :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨max N₁ N₂, hevent⟩)
  exact lt_irrefl (d z (T z)) (hle_θ.trans_lt (hT.1.apply_lt_self hpos))

/-- **Ćirić–Matkowski Fixed-Point Theorem (sequentially continuous mapping)**: on a nonempty
complete $b$-suprametric space $(X, d)$, if $T : X \to X$ is a sequentially continuous
Ćirić–Matkowski contraction with bounded Picard orbits, then $T$ has a unique fixed point. -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_seqContinuous [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hTcont : ∀ (y : X) (seq : ℕ → X),
      ConvergesTo d seq y → ConvergesTo d (fun n : ℕ ↦ T (seq n)) (T y))
    (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd (horb x₀))
  have hfp : Function.IsFixedPt T p :=
    hT.isFixedPt_of_convergesTo_of_seqContinuous hd hTcont hp
  exact ⟨p, hfp, fun q hq ↦ hT.eq_of_isFixedPt hd.isSemiMetric hq hfp⟩

/-- **Ćirić–Matkowski Fixed-Point Theorem (separately continuous distance)**: on a nonempty
complete $b$-suprametric space $(X, d)$, if $d$ is sequentially separately continuous and
$T : X \to X$ is a Ćirić–Matkowski contraction with bounded Picard orbits, then $T$ has a unique
fixed point. -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_isSeqSeparatelyContinuous [Nonempty X]
    {s c : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hdcont : IsSeqSeparatelyContinuous d) (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd (horb x₀))
  have hfp : Function.IsFixedPt T p :=
    hT.isFixedPt_of_convergesTo_of_isSeqSeparatelyContinuous hd hdcont hp
  exact ⟨p, hfp, fun q hq ↦ hT.eq_of_isFixedPt hd.isSemiMetric hq hfp⟩

/-- **Khandani–Ćirić–Matkowski Fixed-Point Theorem on $b$-Suprametric Spaces**: on a nonempty
complete $b$-suprametric space $(X, d)$, if $T : X \to X$ is a Ćirić–Matkowski contraction with
bounded Picard orbits and either $T$ is $\tau_d$-continuous or $d$ is sequentially separately
continuous, then $T$ possesses a unique fixed point. -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p := by
  rcases hcont with hTcont | hdcont
  · exact hT.existsUnique_fixedPt_of_seqContinuous hd hc
      (fun y seq hseq ↦ (hd.continuous_inducedTopology_iff_seq.mp hTcont) seq y hseq) horb
  · exact hT.existsUnique_fixedPt_of_isSeqSeparatelyContinuous hd hc hdcont horb

/-- Canonical fixed point of a Ćirić–Matkowski contraction on a nonempty complete $b$-suprametric
space. -/
@[expose] noncomputable def IsCiricMatkowskiContraction.fixedPoint [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) : X :=
  (hT.existsUnique_fixedPt hd hc hcont horb).choose

/-- Definitional unfolding of `PaperLib.BMetric.IsCiricMatkowskiContraction.fixedPoint`. -/
lemma IsCiricMatkowskiContraction.fixedPoint_def [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) :
    hT.fixedPoint hd hc hcont horb = (hT.existsUnique_fixedPt hd hc hcont horb).choose := rfl

/-- The canonical fixed point is a fixed point of $T$. -/
theorem IsCiricMatkowskiContraction.isFixedPt_fixedPoint [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) :
    Function.IsFixedPt T (hT.fixedPoint hd hc hcont horb) :=
  (hT.existsUnique_fixedPt hd hc hcont horb).choose_spec.1

/-- Any fixed point equals the canonical fixed point. -/
theorem IsCiricMatkowskiContraction.eq_fixedPoint_of_isFixedPt [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) {q : X} (hq : Function.IsFixedPt T q) :
    q = hT.fixedPoint hd hc hcont horb :=
  (hT.existsUnique_fixedPt hd hc hcont horb).choose_spec.2 q hq

/-- Every Picard sequence $\{T^{[n]}(x)\}$ converges to the unique fixed point in $(X, d)$. -/
theorem IsCiricMatkowskiContraction.tendsto_iterate [Nonempty X] {s c : ℝ}
    {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBSuprametric s c d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) (x : X) :
    ConvergesTo d (fun n : ℕ ↦ (T^[n]) x) (hT.fixedPoint hd hc hcont horb) := by
  obtain ⟨p, hp⟩ := (isComplete_iff.mp hc) _ (hT.isCauchySeq_iterate hd (horb x))
  have hfp : Function.IsFixedPt T p := by
    rcases hcont with hTcont | hdcont
    · exact hT.isFixedPt_of_convergesTo_of_seqContinuous hd
        (fun y seq hseq ↦ (hd.continuous_inducedTopology_iff_seq.mp hTcont) seq y hseq) hp
    · exact hT.isFixedPt_of_convergesTo_of_isSeqSeparatelyContinuous hd hdcont hp
  rwa [hT.eq_fixedPoint_of_isFixedPt hd hc hcont horb hfp] at hp

/-- Specialization of the Ćirić–Matkowski fixed-point theorem to complete strong $b$-suprametric
spaces (no extra continuity hypothesis needed, as $d$ is automatically sequentially jointly
continuous). -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_isStrongBSuprametric [Nonempty X]
    {s c : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsStrongBSuprametric s c d)
    (hc : IsComplete d) (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt hd.isBSuprametric hc (Or.inr hd.isSeqSeparatelyContinuous) horb

/-- Specialization of the Ćirić–Matkowski fixed-point theorem to complete suprametric spaces. -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_isSuprametric [Nonempty X]
    {c : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsSuprametric c d)
    (hc : IsComplete d) (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt hd.isBSuprametric_one hc (Or.inr hd.isSeqSeparatelyContinuous) horb

/-- Specialization of the Ćirić–Matkowski fixed-point theorem to complete $b$-metric spaces. -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_isBMetric [Nonempty X]
    {s : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsBMetric s d) (hc : IsComplete d)
    (hcont : @Continuous X X (inducedTopology d) (inducedTopology d) T ∨
      IsSeqSeparatelyContinuous d)
    (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt (IsBMetric.isBSuprametric_zero hd) hc hcont horb

/-- Specialization of the Ćirić–Matkowski fixed-point theorem to complete non-negative
$(\alpha, c)$-interpolative metric spaces ($\alpha \in [0, 1)$, $c \ge 0$). -/
theorem IsCiricMatkowskiContraction.existsUnique_fixedPt_of_isNonnegInterpolativeMetric [Nonempty X]
    {α c : ℝ} {d : X → X → ℝ} {θ : ℝ → ℝ} {T : X → X}
    (hT : IsCiricMatkowskiContraction d θ T) (hd : IsNonnegInterpolativeMetric α c d)
    (hc : IsComplete d) (horb : HasBoundedOrbits d T) :
    ∃! p : X, Function.IsFixedPt T p :=
  hT.existsUnique_fixedPt_of_isBMetric hd.isBMetric hc
    (Or.inr hd.isSeqSeparatelyContinuous) horb

end CiricMatkowski

/-! ### Non-Vacuity and Separating Contraction Witnesses -/

section Witnesses

/-- On the complete exponential suprametric space $(\mathbb{R}, \mathrm{expSuprametric})$, the
scaling map $x \mapsto x / 2$ is a Matkowski contraction with comparison function
$t \mapsto t / 2$. -/
theorem isBSuprametricMatkowskiContraction_expSuprametric_half :
    IsBSuprametricMatkowskiContraction expSuprametric (fun t : ℝ ↦ (1 / 2) * t)
      (fun x : ℝ ↦ x / 2) := by
  refine isBSuprametricMatkowskiContraction_iff.mpr
    ⟨isComparisonFunction_const_mul (by norm_num) (by norm_num), fun x y ↦ ?_⟩
  simp only [expSuprametric_apply]
  have habs : |x / 2 - y / 2| = |x - y| / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  set u : ℝ := Real.exp (|x - y| / 2)
  have hu1 : 1 ≤ u := Real.one_le_exp (by positivity)
  have hsq : u ^ 2 = Real.exp |x - y| := by
    rw [sq, ← Real.exp_add, add_halves]
  nlinarith

/-- On $(\mathbb{R}, \mathrm{expSuprametric})$, the scaling map $x \mapsto x / 2$ is also a
Ćirić–Matkowski generalized contraction with comparison function $t \mapsto t / 2$. -/
theorem isCiricMatkowskiContraction_expSuprametric_half :
    IsCiricMatkowskiContraction expSuprametric (fun t : ℝ ↦ (1 / 2) * t)
      (fun x : ℝ ↦ x / 2) :=
  isBSuprametricMatkowskiContraction_expSuprametric_half.isCiricMatkowskiContraction
    isSuprametric_one_expSuprametric.isSemiMetric

/-- Separating non-vacuity witness: there exist a distance $d$ on $\mathbb{R}$, a comparison
function $\theta$, and a self-map $T : \mathbb{R} \to \mathbb{R}$ such that $(\mathbb{R}, d)$ is
a complete $1$-suprametric space, $d$ is not an $s$-$b$-metric for any $s \in \mathbb{R}$, $T$ is a
Matkowski contraction with unique fixed point $0$, and every Picard orbit converges to $0$. -/
theorem exists_complete_suprametric_not_isBMetric_contraction :
    ∃ (d : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) (T : ℝ → ℝ),
      IsSuprametric 1 d ∧ IsComplete d ∧ (∀ s : ℝ, ¬ IsBMetric s d) ∧
        IsBSuprametricMatkowskiContraction d θ T ∧
        (∃! p : ℝ, Function.IsFixedPt T p) ∧
        ∀ x : ℝ, ConvergesTo d (fun n : ℕ ↦ (T^[n]) x) 0 := by
  refine ⟨expSuprametric, fun t : ℝ ↦ (1 / 2) * t, fun x : ℝ ↦ x / 2,
    isSuprametric_one_expSuprametric, isComplete_expSuprametric,
    not_isBMetric_expSuprametric,
    isBSuprametricMatkowskiContraction_expSuprametric_half, ?_, ?_⟩
  · exact ⟨0, by simp [Function.IsFixedPt], fun q hq ↦ by
      have h0 : q / 2 = q := hq
      linarith⟩
  · intro x
    have hfp0 : (isBSuprametricMatkowskiContraction_expSuprametric_half.fixedPoint
        isSuprametric_one_expSuprametric.isBSuprametric_one isComplete_expSuprametric) = 0 := by
      symm
      exact isBSuprametricMatkowskiContraction_expSuprametric_half.eq_fixedPoint_of_isFixedPt
        isSuprametric_one_expSuprametric.isBSuprametric_one isComplete_expSuprametric
        (by simp [Function.IsFixedPt])
    simpa only [hfp0] using
      isBSuprametricMatkowskiContraction_expSuprametric_half.tendsto_iterate
        isSuprametric_one_expSuprametric.isBSuprametric_one isComplete_expSuprametric x

end Witnesses

end PaperLib.BMetric
