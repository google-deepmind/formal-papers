module

public import PaperLib.Analysis.PDE.NonlocalPropagation.Comparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Semicontinuous Envelopes, Half-Relaxed Limits, and Perron Stability

Upper and lower semicontinuous envelopes on $[0, T] \times \mathbb{R}$, Barles--Imbert half-relaxed
limits, half-relaxed limit stability, and Perron supremum and infimum stability for one-dimensional
nonlocal reaction-dispersal equations
$\partial_t u - \mathcal{D}_J[u] - \tilde{f}(u) = 0$
with symmetric nonnegative Lévy kernel $J$ and continuous reaction $f$ on $[0, 1]$.

## Main declarations

* `NonlocalPropagation.uscEnvelopeOn`, `NonlocalPropagation.lscEnvelopeOn`: upper and lower
  semicontinuous envelopes on $[0, T] \times \mathbb{R}$ and their order, uniform bound,
  semicontinuity, and continuity characterizations.
* `NonlocalPropagation.limsupStar`, `NonlocalPropagation.liminfStar`: upper and lower half-relaxed
  limits of uniformly bounded sequences on $[0, T] \times \mathbb{R}$ and their bound and
  semicontinuity properties.
* `NonlocalPropagation.isNonlocalViscositySubsol_limsupStar`,
  `NonlocalPropagation.isNonlocalViscositySupersol_liminfStar`: half-relaxed limit stability for
  uniformly bounded sequences of viscosity subsolutions and supersolutions.
* `NonlocalPropagation.isNonlocalViscositySubsol_uscEnvelopeOn_sSup`,
  `NonlocalPropagation.isNonlocalViscositySupersol_lscEnvelopeOn_sInf`: Perron supremum and
  infimum stability for nonempty uniformly bounded families of viscosity subsolutions and
  supersolutions.

## References

* Emeric Bouin, Jérôme Coville, Xi Zhang, *Acceleration or finite speed propagation in
  integro-differential equations with logarithmic Allee effect*, arXiv:2412.06505 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NonlocalPropagation

open Filter _root_.MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Semicontinuous envelopes on $[0, T] \times \mathbb{R}$ -/

/-- Upper semicontinuous envelope of a function $u$ on $[0, T] \times \mathbb{R}$:
$u^*(t, x) = \inf \{ s \in \mathbb{R} \mid \exists \varepsilon > 0,\ \forall t' \in [0, T],\
\forall x',\ |t' - t| < \varepsilon \to |x' - x| < \varepsilon \to u(t', x') \le s \}$. -/
def uscEnvelopeOn (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
    |t' - t| < ε → |x' - x| < ε → u t' x' ≤ s}

theorem uscEnvelopeOn_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    uscEnvelopeOn T u t x =
      sInf {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
        |t' - t| < ε → |x' - x| < ε → u t' x' ≤ s} := by rfl

@[simp, grind =] theorem uscEnvelopeOn_apply (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    uscEnvelopeOn T u t x =
      sInf {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
        |t' - t| < ε → |x' - x| < ε → u t' x' ≤ s} := by rfl

/-- Lower semicontinuous envelope of a function $u$ on $[0, T] \times \mathbb{R}$:
$u_*(t, x) = -(-u)^*(t, x)$. -/
def lscEnvelopeOn (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -uscEnvelopeOn T (fun t' x' ↦ -u t' x') t x

theorem lscEnvelopeOn_def (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    lscEnvelopeOn T u t x = -uscEnvelopeOn T (fun t' x' ↦ -u t' x') t x := by rfl

@[simp, grind =] theorem lscEnvelopeOn_apply (T : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    lscEnvelopeOn T u t x = -uscEnvelopeOn T (fun t' x' ↦ -u t' x') t x := by rfl

private lemma uscEnvelopeOn_nonempty {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) (t x : ℝ) :
    {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u t' x' ≤ s}.Nonempty :=
  ⟨M, 1, zero_lt_one, fun t' ht' x' _ _ ↦ (le_abs_self _).trans (hM t' ht' x')⟩

private lemma uscEnvelopeOn_bddBelow {T : ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    BddBelow {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u t' x' ≤ s} :=
  ⟨u t x, fun _ ⟨_, hε, hs⟩ ↦ hs t ht x (by simpa using hε) (by simpa using hε)⟩

/-- Pointwise dominance $u(t, x) \le u^*(t, x)$ on $[0, T] \times \mathbb{R}$. -/
theorem le_uscEnvelopeOn {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    u t x ≤ uscEnvelopeOn T u t x :=
  le_csInf (uscEnvelopeOn_nonempty hM t x) fun _ ⟨_, hε, hs⟩ ↦
    hs t ht x (by simpa using hε) (by simpa using hε)

/-- Uniform bound preservation $|u^*(t, x)| \le M$ on $[0, T] \times \mathbb{R}$. -/
theorem abs_uscEnvelopeOn_le {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |uscEnvelopeOn T u t x| ≤ M := by
  rw [abs_le]
  refine ⟨(neg_le_of_abs_le (hM t ht x)).trans (le_uscEnvelopeOn hM ht x), ?_⟩
  exact csInf_le (uscEnvelopeOn_bddBelow ht)
    ⟨1, zero_lt_one, fun t' ht' x' _ _ ↦ (le_abs_self _).trans (hM t' ht' x')⟩

/-- Monotonicity of `uscEnvelopeOn` in the function argument. -/
theorem uscEnvelopeOn_mono {T M : ℝ} {u v : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |v t' x'| ≤ M)
    (hle : ∀ t' ∈ Set.Icc 0 T, ∀ x', u t' x' ≤ v t' x')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    uscEnvelopeOn T u t x ≤ uscEnvelopeOn T v t x :=
  le_csInf (uscEnvelopeOn_nonempty hM t x) fun _ ⟨ε, hε, hs⟩ ↦
    csInf_le (uscEnvelopeOn_bddBelow ht)
      ⟨ε, hε, fun t' ht' x' h1 h2 ↦ (hle t' ht' x').trans (hs t' ht' x' h1 h2)⟩

/-- Minimality of `uscEnvelopeOn`: if $v$ is upper semicontinuous on $[0, T] \times \mathbb{R}$ and
$u \le v$ on $[0, T] \times \mathbb{R}$, then $u^* \le v$ on $[0, T] \times \mathbb{R}$. -/
theorem uscEnvelopeOn_le_of_usc {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hv : UpperSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hle : ∀ t' ∈ Set.Icc 0 T, ∀ x', u t' x' ≤ v t' x')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    uscEnvelopeOn T u t x ≤ v t x := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hev := hv (t, x) ⟨ht, trivial⟩ (v t x + δ) (show v t x < v t x + δ by linarith)
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine csInf_le (uscEnvelopeOn_bddBelow ht) ⟨ε, hε, fun t' ht' x' h1 h2 ↦ ?_⟩
  have hdist : dist (t', x') (t, x) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2
  exact (hle t' ht' x').trans (hball hdist ⟨ht', trivial⟩).le

/-- Upper semicontinuity of `uscEnvelopeOn T u` on $[0, T] \times \mathbb{R}$. -/
theorem upperSemicontinuousOn_uscEnvelopeOn {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) :
    UpperSemicontinuousOn (Function.uncurry (uscEnvelopeOn T u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  intro ⟨t, x⟩ ⟨ht, _⟩ y hy
  obtain ⟨s, ⟨ε, hε, hs⟩, hsy⟩ :=
    (csInf_lt_iff (uscEnvelopeOn_bddBelow ht) (uscEnvelopeOn_nonempty hM t x)).mp hy
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff]
  refine ⟨ε / 2, half_pos hε, fun ⟨t₁, x₁⟩ hdist ⟨ht₁, _⟩ ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdist
  have hmem : s ∈ {s' : ℝ | ∃ ε' > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t₁| < ε' → |x' - x₁| < ε' → u t' x' ≤ s'} :=
    ⟨ε / 2, half_pos hε, fun t' ht' x' h1 h2 ↦ hs t' ht' x'
      (by linarith [abs_sub_le t' t₁ t]) (by linarith [abs_sub_le x' x₁ x])⟩
  exact (csInf_le (uscEnvelopeOn_bddBelow ht₁) hmem).trans_lt hsy

/-- Pointwise bound $u_*(t, x) \le u(t, x)$ on $[0, T] \times \mathbb{R}$. -/
theorem lscEnvelopeOn_le {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    lscEnvelopeOn T u t x ≤ u t x := by
  have h := le_uscEnvelopeOn (u := fun t' x' ↦ -u t' x')
    (fun t' ht' x' ↦ by simpa using hM t' ht' x') ht x
  simp only [lscEnvelopeOn_apply]; linarith

/-- Uniform bound preservation $|u_*(t, x)| \le M$ on $[0, T] \times \mathbb{R}$. -/
theorem abs_lscEnvelopeOn_le {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |lscEnvelopeOn T u t x| ≤ M := by
  simpa [lscEnvelopeOn_apply] using
    abs_uscEnvelopeOn_le (u := fun t' x' ↦ -u t' x')
      (fun t' ht' x' ↦ by simpa using hM t' ht' x') ht x

/-- Maximality of `lscEnvelopeOn`: if $v$ is lower semicontinuous on $[0, T] \times \mathbb{R}$ and
$v \le u$ on $[0, T] \times \mathbb{R}$, then $v \le u_*$ on $[0, T] \times \mathbb{R}$. -/
theorem le_lscEnvelopeOn_of_lsc {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hv : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hle : ∀ t' ∈ Set.Icc 0 T, ∀ x', v t' x' ≤ u t' x')
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    v t x ≤ lscEnvelopeOn T u t x := by
  have hneg : UpperSemicontinuousOn (Function.uncurry fun t' x' ↦ -v t' x')
      (Set.Icc 0 T ×ˢ Set.univ) := hv.neg
  have h := uscEnvelopeOn_le_of_usc hneg (fun t' ht' x' ↦ neg_le_neg (hle t' ht' x')) ht x
  simp only [lscEnvelopeOn_apply]; linarith

/-- Lower semicontinuity of `lscEnvelopeOn T u` on $[0, T] \times \mathbb{R}$. -/
theorem lowerSemicontinuousOn_lscEnvelopeOn {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M) :
    LowerSemicontinuousOn (Function.uncurry (lscEnvelopeOn T u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have husc := upperSemicontinuousOn_uscEnvelopeOn (u := fun t' x' ↦ -u t' x')
    (fun t' ht' x' ↦ by simpa using hM t' ht' x')
  convert husc.neg using 1
  ext ⟨t, x⟩; rfl

/-- Coincidence of upper and lower semicontinuous envelopes implies joint continuity on
$[0, T] \times \mathbb{R}$. -/
theorem continuousOn_of_uscEnvelopeOn_eq_lscEnvelopeOn {T M : ℝ} {u : ℝ → ℝ → ℝ}
    (hM : ∀ t' ∈ Set.Icc 0 T, ∀ x', |u t' x'| ≤ M)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, uscEnvelopeOn T u t x = lscEnvelopeOn T u t x) :
    ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) := by
  have heq_u : ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set ℝ),
      Function.uncurry u p = Function.uncurry (uscEnvelopeOn T u) p := fun ⟨t, x⟩ ⟨ht, _⟩ ↦
    le_antisymm (le_uscEnvelopeOn hM ht x)
      ((heq t ht x).le.trans (lscEnvelopeOn_le hM ht x))
  have heq_l : ∀ p ∈ Set.Icc 0 T ×ˢ (Set.univ : Set ℝ),
      Function.uncurry u p = Function.uncurry (lscEnvelopeOn T u) p := fun ⟨t, x⟩ ⟨ht, _⟩ ↦
    (heq_u (t, x) ⟨ht, trivial⟩).trans (heq t ht x)
  have husc : UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) := by
    intro p hp y hy
    have hy' : Function.uncurry (uscEnvelopeOn T u) p < y := by rwa [← heq_u p hp]
    filter_upwards [upperSemicontinuousOn_uscEnvelopeOn hM p hp y hy', self_mem_nhdsWithin]
      with q hq hqS
    rwa [heq_u q hqS]
  have hlsc : LowerSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) := by
    intro p hp y hy
    have hy' : y < Function.uncurry (lscEnvelopeOn T u) p := by rwa [← heq_l p hp]
    filter_upwards [lowerSemicontinuousOn_lscEnvelopeOn hM p hp y hy', self_mem_nhdsWithin]
      with q hq hqS
    rwa [heq_l q hqS]
  exact continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hlsc, husc⟩

/-! ### Half-relaxed limits of uniformly bounded sequences -/

/-- Upper half-relaxed limit of a sequence $u_n$ on $[0, T] \times \mathbb{R}$:
$(\limsup^* u_n)(t, x) = \inf \{ s \in \mathbb{R} \mid \exists N \in \mathbb{N},\
\exists \varepsilon > 0,\ \forall n \ge N,\ \forall t' \in [0, T],\ \forall x',\
|t' - t| < \varepsilon \to |x' - x| < \varepsilon \to u_n(t', x') \le s \}$. -/
def limsupStar (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  sInf {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
    |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s}

theorem limsupStar_def (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) :
    limsupStar T u t x =
      sInf {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
        |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s} := by rfl

@[simp, grind =] theorem limsupStar_apply (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) :
    limsupStar T u t x =
      sInf {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
        |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s} := by rfl

/-- Lower half-relaxed limit of a sequence $u_n$ on $[0, T] \times \mathbb{R}$:
$(\liminf_* u_n)(t, x) = -(\limsup^* (-u_n))(t, x)$. -/
def liminfStar (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -limsupStar T (fun n t' x' ↦ -u n t' x') t x

theorem liminfStar_def (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) :
    liminfStar T u t x = -limsupStar T (fun n t' x' ↦ -u n t' x') t x := by rfl

@[simp, grind =] theorem liminfStar_apply (T : ℝ) (u : ℕ → ℝ → ℝ → ℝ) (t x : ℝ) :
    liminfStar T u t x = -limsupStar T (fun n t' x' ↦ -u n t' x') t x := by rfl

private lemma limsupStar_nonempty {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) (t x : ℝ) :
    {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s}.Nonempty :=
  ⟨M, 0, 1, zero_lt_one, fun n _ t' ht' x' _ _ ↦ (le_abs_self _).trans (hM n t' ht' x')⟩

private lemma limsupStar_bddBelow {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    BddBelow {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → u n t' x' ≤ s} :=
  ⟨-M, fun _ ⟨N, _, hε, hs⟩ ↦
    (neg_le_of_abs_le (hM N t ht x)).trans
      (hs N le_rfl t ht x (by simpa using hε) (by simpa using hε))⟩

/-- Uniform bound preservation $|\limsup^* u_n(t, x)| \le M$ on $[0, T] \times \mathbb{R}$. -/
theorem abs_limsupStar_le {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    |limsupStar T u t x| ≤ M := by
  rw [abs_le]
  refine ⟨le_csInf (limsupStar_nonempty hM t x) fun _ ⟨N, _, hε, hs⟩ ↦
      (neg_le_of_abs_le (hM N t ht x)).trans
        (hs N le_rfl t ht x (by simpa using hε) (by simpa using hε)),
    csInf_le (limsupStar_bddBelow hM ht x)
      ⟨0, 1, zero_lt_one, fun n _ t' ht' x' _ _ ↦ (le_abs_self _).trans (hM n t' ht' x')⟩⟩

/-- Upper semicontinuity of `limsupStar T u` on $[0, T] \times \mathbb{R}$. -/
theorem upperSemicontinuousOn_limsupStar {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) :
    UpperSemicontinuousOn (Function.uncurry (limsupStar T u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  intro ⟨t, x⟩ ⟨ht, _⟩ y hy
  obtain ⟨s, ⟨N, ε, hε, hs⟩, hsy⟩ :=
    (csInf_lt_iff (limsupStar_bddBelow hM ht x) (limsupStar_nonempty hM t x)).mp hy
  rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff]
  refine ⟨ε / 2, half_pos hε, fun ⟨t₁, x₁⟩ hdist ⟨ht₁, _⟩ ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hdist
  have hmem : s ∈ {s' : ℝ | ∃ N' : ℕ, ∃ ε' > 0, ∀ n ≥ N', ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t₁| < ε' → |x' - x₁| < ε' → u n t' x' ≤ s'} :=
    ⟨N, ε / 2, half_pos hε, fun n hn t' ht' x' h1 h2 ↦ hs n hn t' ht' x'
      (by linarith [abs_sub_le t' t₁ t]) (by linarith [abs_sub_le x' x₁ x])⟩
  exact (csInf_le (limsupStar_bddBelow hM ht₁ x₁) hmem).trans_lt hsy

/-- Lower semicontinuity of `liminfStar T u` on $[0, T] \times \mathbb{R}$. -/
theorem lowerSemicontinuousOn_liminfStar {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M) :
    LowerSemicontinuousOn (Function.uncurry (liminfStar T u)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have husc := upperSemicontinuousOn_limsupStar (u := fun n t' x' ↦ -u n t' x')
    (fun n t' ht' x' ↦ by simpa using hM n t' ht' x')
  convert husc.neg using 1
  ext ⟨t, x⟩; rfl

/-! ### Private analytic helpers for half-relaxed limit and Perron stability -/

private lemma measurableSet_le_abs (r : ℝ) : MeasurableSet {y : ℝ | r ≤ |y|} :=
  measurableSet_le measurable_const continuous_abs.measurable

private lemma isNonlocalViscositySubsolOn_congr {J f : ℝ → ℝ} {T : ℝ} {Ω : Set (ℝ × ℝ)}
    {u v : ℝ → ℝ → ℝ} (hΩ : Ω ⊆ Set.Ioc 0 T ×ˢ Set.univ)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x)
    (hu : IsNonlocalViscositySubsolOn J f T Ω u) :
    IsNonlocalViscositySubsolOn J f T Ω v := by
  obtain ⟨husc, ⟨M, hM⟩, hmeas, hvisc⟩ := isNonlocalViscositySubsolOn_iff.mp hu
  rw [isNonlocalViscositySubsolOn_iff]
  refine ⟨?_, ⟨M, fun t ht x ↦ by rw [← heq t ht x]; exact hM t ht x⟩,
    fun t ht ↦ by
      rw [show v t = u t from funext fun x ↦ (heq t (Set.Ioc_subset_Icc_self ht) x).symm]
      exact hmeas t ht,
    fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  · intro p hp y hy
    have hp1 : p.1 ∈ Set.Icc 0 T := hp.1
    have hy' : Function.uncurry u p < y := by simpa [Function.uncurry, heq p.1 hp1 p.2] using hy
    filter_upwards [husc p hp y hy', self_mem_nhdsWithin] with q hq hqS
    simpa [Function.uncurry, heq q.1 hqS.1 q.2] using hq
  · have ht₀ : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self (hΩ hmem).1
    have hmax' : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x - φ t x ≤ u t₀ x₀ - φ t₀ x₀ := fun t ht x ↦ by
      rw [heq t ht x, heq t₀ ht₀ x₀]; exact hmax t ht x
    have hineq := hvisc φ hφ t₀ x₀ hmem hmax' r hr
    rw [show v t₀ = u t₀ from funext fun x ↦ (heq t₀ ht₀ x).symm]
    exact hineq

private lemma aestronglyMeasurable_of_upperSemicontinuousOn {T : ℝ} {u : ℝ → ℝ → ℝ}
    (husc : UpperSemicontinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : AEStronglyMeasurable (u t) volume := by
  have husc_x : UpperSemicontinuous (u t) := by
    intro x y hy
    have hcont : Continuous (fun z : ℝ ↦ (t, z)) := continuous_const.prodMk continuous_id
    have hcomp := husc.comp hcont.continuousOn (t := Set.univ) fun z _ ↦ ⟨ht, trivial⟩
    simpa [upperSemicontinuousOn_univ_iff] using hcomp x trivial y hy
  refine (measurable_of_Iio fun a ↦ ?_).aestronglyMeasurable
  exact (husc_x.isOpen_preimage a).measurableSet

private lemma aestronglyMeasurable_of_lowerSemicontinuousOn {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : AEStronglyMeasurable (v t) volume := by
  have h := aestronglyMeasurable_of_upperSemicontinuousOn (u := fun s x ↦ -v s x) hlsc.neg ht
  have heq : v t = fun x ↦ -(-v t x) := by ext x; ring
  rw [heq]; exact h.neg

private lemma abs_secondDiff_le_on_Icc {g : ℝ → ℝ} {x r M₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hM₂ : ∀ z ∈ Set.Icc (x - r) (x + r), |deriv (deriv g) z| ≤ M₂)
    {y : ℝ} (hy : |y| ≤ r) :
    |g (x + y) + g (x - y) - 2 * g x| ≤ 2 * M₂ * y ^ 2 := by
  have hd1 : ∀ z, DifferentiableAt ℝ g z := fun z ↦ hg.differentiable (by norm_num) z
  have hd2 : ∀ z, DifferentiableAt ℝ (deriv g) z := fun z ↦
    ((hg.contDiffAt (x := z)).derivWithin
      (show (1 + 1 : WithTop ℕ∞) ≤ 2 by norm_num)).differentiableAt (by norm_num)
  by_cases hy0 : y = 0
  · subst hy0; simp [show g x + g x - 2 * g x = 0 by ring]
  · have hpos : 0 < |y| := abs_pos.mpr hy0
    have hev : g (x + y) + g (x - y) - 2 * g x =
        (g (x + |y|) - g x) - (g x - g (x - |y|)) := by
      rcases le_or_gt 0 y with hnn | hneg
      · rw [abs_of_nonneg hnn]; ring
      · rw [abs_of_neg hneg, sub_neg_eq_add, ← sub_eq_add_neg]; ring
    obtain ⟨ξ₁, hξ₁, hs₁⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x < x + |y|)
      hg.continuous.continuousOn fun z _ ↦ (hd1 z).hasDerivAt
    obtain ⟨ξ₂, hξ₂, hs₂⟩ := exists_hasDerivAt_eq_slope g (deriv g) (by linarith : x - |y| < x)
      hg.continuous.continuousOn fun z _ ↦ (hd1 z).hasDerivAt
    rw [eq_div_iff (by linarith : x + |y| - x ≠ 0)] at hs₁
    rw [eq_div_iff (by linarith : x - (x - |y|) ≠ 0)] at hs₂
    have hdiff_eq : g (x + y) + g (x - y) - 2 * g x = (deriv g ξ₁ - deriv g ξ₂) * |y| := by
      rw [hev]; linarith
    have hξ₂_mem : ξ₂ ∈ Set.Icc (x - r) (x + r) :=
      ⟨by linarith [hξ₂.1, hy, hpos], by linarith [hξ₂.2, hy, hpos]⟩
    have hξ₁_mem : ξ₁ ∈ Set.Icc (x - r) (x + r) :=
      ⟨by linarith [hξ₁.1, hy, hpos], by linarith [hξ₁.2, hy, hpos]⟩
    have hmv : ‖deriv g ξ₁ - deriv g ξ₂‖ ≤ M₂ * ‖ξ₁ - ξ₂‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (x - r) (x + r))
        (fun z _ ↦ hd2 z) (fun z hz ↦ by simpa [Real.norm_eq_abs] using hM₂ z hz)
        (convex_Icc _ _) hξ₂_mem hξ₁_mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x ⟨by linarith [hpos], by linarith [hpos]⟩)
    have hξ_dist : |ξ₁ - ξ₂| ≤ 2 * |y| := by
      rw [abs_le]; exact ⟨by linarith [hξ₁.1, hξ₂.2], by linarith [hξ₁.2, hξ₂.1]⟩
    rw [hdiff_eq, abs_mul, abs_abs]
    calc |deriv g ξ₁ - deriv g ξ₂| * |y|
      _ ≤ (M₂ * |ξ₁ - ξ₂|) * |y| := mul_le_mul_of_nonneg_right hmv (abs_nonneg y)
      _ ≤ (M₂ * (2 * |y|)) * |y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_dist hM₂_nn) (abs_nonneg y)
      _ = 2 * M₂ * y ^ 2 := by nlinarith [sq_abs y]

private lemma tendsto_nonlocalInnerOp_of_isViscosityTestFn {J : ℝ → ℝ} {T r t₀ x₀ : ℝ}
    {φ : ℝ → ℝ → ℝ} {tSeq xSeq : ℕ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hφ : IsViscosityTestFn T φ) (hr : 0 < r)
    (ht₀ : t₀ ∈ Set.Ioc 0 T) (htSeq : ∀ k, tSeq k ∈ Set.Ioc 0 T)
    (ht_tend : Tendsto tSeq atTop (𝓝 t₀)) (hx_tend : Tendsto xSeq atTop (𝓝 x₀)) :
    Tendsto (fun k ↦ nonlocalInnerOp J r (φ (tSeq k)) (xSeq k)) atTop
      (𝓝 (nonlocalInnerOp J r (φ t₀) x₀)) := by
  obtain ⟨hφ_cont, _, hφ_c2, _, hφ_d2⟩ := isViscosityTestFn_iff.mp hφ
  let K : Set (ℝ × ℝ) := Set.Icc (t₀ / 2) T ×ˢ Set.Icc (x₀ - r - 1) (x₀ + r + 1)
  have hK_sub : K ⊆ Set.Ioc 0 T ×ˢ Set.univ := fun ⟨t, _⟩ ⟨ht, _⟩ ↦
    ⟨⟨by linarith [ht.1, ht₀.1], ht.2⟩, trivial⟩
  obtain ⟨M₂_raw, hM₂_raw⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφ_d2.mono hK_sub)
  let M₂ : ℝ := max M₂_raw 0
  have hM₂ : ∀ p ∈ K, |deriv (deriv (φ p.1)) p.2| ≤ M₂ := fun p hp ↦
    (Real.norm_eq_abs _ ▸ hM₂_raw p hp).trans (le_max_left _ _)
  have hev_t : ∀ᶠ k in atTop, t₀ / 2 ≤ tSeq k := ht_tend (Ici_mem_nhds (by linarith [ht₀.1]))
  have hev_x : ∀ᶠ k in atTop, |xSeq k - x₀| ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hx_tend 1 zero_lt_one] with k hk
    simpa [Real.dist_eq] using hk.le
  simp only [nonlocalInnerOp_def]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (2 * M₂) * (y ^ 2 * J y)) ?_ ?_
    ((hJ.integrableOn_sq_Ioo hr).const_mul (2 * M₂)) ?_
  · refine Eventually.of_forall fun k ↦ ?_
    have hcont_k : Continuous (φ (tSeq k)) := (hφ_c2 (tSeq k) (htSeq k)).continuous
    exact ((((hcont_k.comp (continuous_const.add continuous_id)).add
      (hcont_k.comp (continuous_const.sub continuous_id))).sub
        continuous_const).measurable.mul hJ.measurable).aestronglyMeasurable.restrict
  · filter_upwards [hev_t, hev_x] with k htk hxk
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hJ.nonneg y)
    refine abs_secondDiff_le_on_Icc (hφ_c2 (tSeq k) (htSeq k)) (fun z hz ↦ ?_) (abs_lt.mpr hy).le
    have hx_le := abs_le.mp hxk
    exact hM₂ (tSeq k, z) ⟨⟨htk, (htSeq k).2⟩, ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun y _ ↦ ?_
    have hp_tend : ∀ c : ℝ, Tendsto (fun k ↦ (tSeq k, xSeq k + c)) atTop
        (𝓝[Set.Icc 0 T ×ˢ Set.univ] (t₀, x₀ + c)) := fun c ↦
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht_tend.prodMk_nhds (hx_tend.add tendsto_const_nhds))
        (Eventually.of_forall fun k ↦ ⟨Set.Ioc_subset_Icc_self (htSeq k), trivial⟩)
    have h1 := (hφ_cont (t₀, x₀ + y) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp
      (hp_tend y)
    have h2 := (hφ_cont (t₀, x₀ - y) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp
      (by simpa [sub_eq_add_neg] using hp_tend (-y))
    have h3 := (hφ_cont (t₀, x₀) ⟨Set.Ioc_subset_Icc_self ht₀, trivial⟩).tendsto.comp
      (by simpa using hp_tend 0)
    exact ((h1.add h2).sub (tendsto_const_nhds.mul h3)).mul_const (J y)

private lemma eventually_le_limsupStar_add {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    {nSeq : ℕ → ℕ} {tSeq xSeq : ℕ → ℝ} {t₀ x₀ δ : ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hδ : 0 < δ)
    (hn_tend : Tendsto nSeq atTop atTop) (ht_mem : ∀ k, tSeq k ∈ Set.Icc 0 T)
    (ht_tend : Tendsto tSeq atTop (𝓝 t₀)) (hx_tend : Tendsto xSeq atTop (𝓝 x₀)) :
    ∀ᶠ k in atTop, u (nSeq k) (tSeq k) (xSeq k) ≤ limsupStar T u t₀ x₀ + δ := by
  obtain ⟨s, ⟨N, ε, hε, hs⟩, hslt⟩ :=
    (csInf_lt_iff (limsupStar_bddBelow hM ht₀ x₀) (limsupStar_nonempty hM t₀ x₀)).mp
      (show limsupStar T u t₀ x₀ < limsupStar T u t₀ x₀ + δ by linarith)
  filter_upwards [hn_tend (eventually_ge_atTop N), Metric.tendsto_nhds.mp ht_tend ε hε,
    Metric.tendsto_nhds.mp hx_tend ε hε] with k hkn hkt hkx
  exact (hs (nSeq k) hkn (tSeq k) (ht_mem k) (xSeq k) (Real.dist_eq _ _ ▸ hkt)
    (Real.dist_eq _ _ ▸ hkx)).trans hslt.le

private lemma exists_seq_tendsto_limsupStar {T M : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (x₀ : ℝ) :
    ∃ (nSeq : ℕ → ℕ) (tSeq xSeq : ℕ → ℝ),
      StrictMono nSeq ∧ (∀ k, tSeq k ∈ Set.Icc 0 T) ∧
      Tendsto tSeq atTop (𝓝 t₀) ∧ Tendsto xSeq atTop (𝓝 x₀) ∧
      Tendsto (fun k ↦ u (nSeq k) (tSeq k) (xSeq k)) atTop (𝓝 (limsupStar T u t₀ x₀)) := by
  have hstep : ∀ (N k : ℕ), ∃ p : ℕ × ℝ × ℝ, N ≤ p.1 ∧ p.2.1 ∈ Set.Icc 0 T ∧
      |p.2.1 - t₀| < 1 / ((k : ℝ) + 1) ∧ |p.2.2 - x₀| < 1 / ((k : ℝ) + 1) ∧
      limsupStar T u t₀ x₀ - 1 / ((k : ℝ) + 1) < u p.1 p.2.1 p.2.2 := by
    intro N k
    by_contra hnot; push Not at hnot
    have hle : limsupStar T u t₀ x₀ ≤ limsupStar T u t₀ x₀ - 1 / ((k : ℝ) + 1) :=
      csInf_le (limsupStar_bddBelow hM ht₀ x₀)
        ⟨N, 1 / ((k : ℝ) + 1), by positivity, fun n hn t' ht' x' h1 h2 ↦
          hnot (n, t', x') hn ht' h1 h2⟩
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  let build : ℕ → ℕ × ℝ × ℝ :=
    Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (prev.1 + 1) (k + 1)).choose
  have hspec : ∀ k : ℕ, (build k).2.1 ∈ Set.Icc 0 T ∧
      |(build k).2.1 - t₀| < 1 / ((k : ℝ) + 1) ∧ |(build k).2.2 - x₀| < 1 / ((k : ℝ) + 1) ∧
      limsupStar T u t₀ x₀ - 1 / ((k : ℝ) + 1) <
        u (build k).1 (build k).2.1 (build k).2.2 := fun k ↦
    match k with
    | 0 => (hstep 0 0).choose_spec.2
    | k + 1 => (hstep ((build k).1 + 1) (k + 1)).choose_spec.2
  have hn_mono : StrictMono (fun k ↦ (build k).1) := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hstep ((build k).1 + 1) (k + 1)).choose_spec.1
  have hinv_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_tend : Tendsto (fun k ↦ (build k).2.1) atTop (𝓝 t₀) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hinv_zero ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
      exact (Real.dist_eq _ _).trans_lt ((hspec k).2.1.trans hk)
  have hx_tend : Tendsto (fun k ↦ (build k).2.2) atTop (𝓝 x₀) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hinv_zero ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk
      exact (Real.dist_eq _ _).trans_lt ((hspec k).2.2.1.trans hk)
  have hu_tend : Tendsto (fun k ↦ u (build k).1 (build k).2.1 (build k).2.2) atTop
      (𝓝 (limsupStar T u t₀ x₀)) :=
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [eventually_le_limsupStar_add hM ht₀ (half_pos hε) hn_mono.tendsto_atTop
        (fun k ↦ (hspec k).1) ht_tend hx_tend, Metric.tendsto_nhds.mp hinv_zero ε hε] with k hup hlo
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlo
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hspec k).2.2.2], by linarith⟩
  exact ⟨fun k ↦ (build k).1, fun k ↦ (build k).2.1, fun k ↦ (build k).2.2,
    hn_mono, fun k ↦ (hspec k).1, ht_tend, hx_tend, hu_tend⟩

private lemma eventually_integral_le_of_limsupStar {J : ℝ → ℝ} {T M r t₀ x₀ δ : ℝ}
    {u : ℕ → ℝ → ℝ → ℝ} {nSeq : ℕ → ℕ} {tSeq xSeq : ℕ → ℝ}
    (hJ : IsSymmetricLevyKernel J)
    (hM : ∀ n, ∀ t' ∈ Set.Icc 0 T, ∀ x', |u n t' x'| ≤ M)
    (hmeas : ∀ n, ∀ t' ∈ Set.Ioc 0 T, AEStronglyMeasurable (u n t') volume)
    (hr : 0 < r) (hδ : 0 < δ) (ht₀ : t₀ ∈ Set.Ioc 0 T)
    (hn_tend : Tendsto nSeq atTop atTop) (ht_mem : ∀ k, tSeq k ∈ Set.Ioc 0 T)
    (ht_tend : Tendsto tSeq atTop (𝓝 t₀)) (hx_tend : Tendsto xSeq atTop (𝓝 x₀)) :
    ∀ᶠ k in atTop,
      ∫ y in {y : ℝ | r ≤ |y|}, u (nSeq k) (tSeq k) (xSeq k - y) * J y ≤
        (∫ y in {y : ℝ | r ≤ |y|}, limsupStar T u t₀ (x₀ - y) * J y) + δ := by
  let μ : Measure ℝ := volume.restrict {y : ℝ | r ≤ |y|}
  let uBar := limsupStar T u
  have hJ_int : Integrable J μ := hJ.integrableOn_outer_of_pos hr
  have huBar_meas : AEStronglyMeasurable (uBar t₀) volume :=
    aestronglyMeasurable_of_upperSemicontinuousOn (upperSemicontinuousOn_limsupStar hM)
      (Set.Ioc_subset_Icc_self ht₀)
  let g : ℕ → ℝ → ℝ := fun k y ↦ (M - u (nSeq k) (tSeq k) (xSeq k - y)) * J y
  let gBar : ℝ → ℝ := fun y ↦ (M - uBar t₀ (x₀ - y)) * J y
  have hg_nn : ∀ k y, 0 ≤ g k y := fun k y ↦
    mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans
      (hM (nSeq k) (tSeq k) (Set.Ioc_subset_Icc_self (ht_mem k)) (xSeq k - y)))) (hJ.nonneg y)
  have hgBar_nn : ∀ y, 0 ≤ gBar y := fun y ↦
    mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans
      (abs_limsupStar_le hM (Set.Ioc_subset_Icc_self ht₀) (x₀ - y)))) (hJ.nonneg y)
  have hg_int : ∀ k, Integrable (g k) μ := fun k ↦
    (hJ_int.const_mul (2 * M)).mono'
      (((aestronglyMeasurable_const.sub ((hmeas (nSeq k) (tSeq k) (ht_mem k)).comp_measurePreserving
        (volume.measurePreserving_sub_left (xSeq k)))).mul hJ.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hg_nn k y)]
        exact mul_le_mul_of_nonneg_right
          (by linarith [neg_le_of_abs_le (hM (nSeq k) (tSeq k) (Set.Ioc_subset_Icc_self (ht_mem k))
            (xSeq k - y))]) (hJ.nonneg y))
  have hgBar_int : Integrable gBar μ :=
    (hJ_int.const_mul (2 * M)).mono'
      (((aestronglyMeasurable_const.sub (huBar_meas.comp_measurePreserving
        (volume.measurePreserving_sub_left x₀))).mul hJ.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hgBar_nn y)]
        exact mul_le_mul_of_nonneg_right
          (by linarith [neg_le_of_abs_le (abs_limsupStar_le hM (Set.Ioc_subset_Icc_self ht₀)
            (x₀ - y))]) (hJ.nonneg y))
  have hpt_liminf : ∀ y, ENNReal.ofReal (gBar y) ≤
      liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop := fun y ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ' : ℝ := (ε : ℝ) / (J y + 1)
    have hδ' : 0 < δ' := div_pos (NNReal.coe_pos.mpr hε) (by linarith [hJ.nonneg y])
    have hev := eventually_le_limsupStar_add hM (Set.Ioc_subset_Icc_self ht₀) hδ' hn_tend
      (fun k ↦ Set.Ioc_subset_Icc_self (ht_mem k)) ht_tend
      (hx_tend.sub (tendsto_const_nhds (x := y)))
    have hli : ENNReal.ofReal (gBar y - (ε : ℝ)) ≤
        liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault) (by
        filter_upwards [hev] with k hk
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul : δ' * J y ≤ (ε : ℝ) := by
          dsimp [δ']; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hJ.nonneg y])]
          nlinarith [NNReal.coe_nonneg ε, hJ.nonneg y]
        dsimp [g, gBar]; nlinarith [mul_le_mul_of_nonneg_right hk (hJ.nonneg y)])
    have hsplit : ENNReal.ofReal (gBar y) ≤ ENNReal.ofReal (gBar y - (ε : ℝ)) + (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
    exact hsplit.trans (add_le_add hli le_rfl)
  have hfatou : ENNReal.ofReal (∫ y, gBar y ∂μ) ≤
      liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hgBar_int (Eventually.of_forall hgBar_nn)]
    calc ∫⁻ y, ENNReal.ofReal (gBar y) ∂μ
      _ ≤ ∫⁻ y, liminf (fun k ↦ ENNReal.ofReal (g k y)) atTop ∂μ := lintegral_mono hpt_liminf
      _ ≤ liminf (fun k ↦ ∫⁻ y, ENNReal.ofReal (g k y) ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦ (hg_int k).aemeasurable.ennreal_ofReal
      _ = liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop := by
          congr 1; ext k
          exact (ofReal_integral_eq_lintegral_ofReal (hg_int k)
            (Eventually.of_forall (hg_nn k))).symm
  have hev_g : ∀ᶠ k in atTop, (∫ y, gBar y ∂μ) - δ ≤ ∫ y, g k y ∂μ := by
    by_cases hI : ∫ y, gBar y ∂μ ≤ δ
    · exact Eventually.of_forall fun k ↦ by
        linarith [MeasureTheory.integral_nonneg (μ := μ) (f := g k) (hg_nn k)]
    · push Not at hI
      have hlt : ENNReal.ofReal ((∫ y, gBar y ∂μ) - δ) <
          liminf (fun k ↦ ENNReal.ofReal (∫ y, g k y ∂μ)) atTop :=
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le hfatou
      filter_upwards [Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)] with k hk
      exact (lt_of_not_ge fun hge ↦ hk.not_ge (ENNReal.ofReal_le_ofReal hge)).le
  filter_upwards [hev_g] with k hgk
  have hsplit_k : (∫ y, u (nSeq k) (tSeq k) (xSeq k - y) * J y ∂μ) =
      M * (∫ y, J y ∂μ) - ∫ y, g k y ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hJ_int.const_mul M) (hg_int k)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [g]; ring)
  have hsplit_bar : (∫ y, uBar t₀ (x₀ - y) * J y ∂μ) =
      M * (∫ y, J y ∂μ) - ∫ y, gBar y ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hJ_int.const_mul M) hgBar_int]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [gBar]; ring)
  change (∫ y, u (nSeq k) (tSeq k) (xSeq k - y) * J y ∂μ) ≤
    (∫ y, uBar t₀ (x₀ - y) * J y ∂μ) + δ
  rw [hsplit_k, hsplit_bar]; linarith

private lemma sInf_image_one_add {S : Set ℝ} (hne : S.Nonempty) (hbb : BddBelow S) :
    sInf ((1 + ·) '' S) = 1 + sInf S :=
  ((OrderIso.addLeft (1 : ℝ)).map_csInf' hne hbb).symm

/-! ### Half-relaxed limit and Perron supremum/infimum stability -/

/-- Upper half-relaxed limit stability for sequences of whole-space viscosity subsolutions: if
$u_n$ is a uniformly bounded sequence of viscosity subsolutions on $(0, T] \times \mathbb{R}$, then
$\limsup^* u_n$ is a viscosity subsolution on $(0, T] \times \mathbb{R}$. -/
theorem isNonlocalViscositySubsol_limsupStar {J f : ℝ → ℝ} {T : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hbdd : ∃ M, ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ x, |u n t x| ≤ M)
    (hu : ∀ n, IsNonlocalViscositySubsol J f T (u n)) :
    IsNonlocalViscositySubsol J f T (limsupStar T u) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ x, |u n t x| ≤ M := fun n t ht x ↦
    (hM₀ n t ht x).trans (le_max_left _ _)
  let uBar := limsupStar T u
  have husc_bar : UpperSemicontinuousOn (Function.uncurry uBar) (Set.Icc 0 T ×ˢ Set.univ) :=
    upperSemicontinuousOn_limsupStar hM
  rw [isNonlocalViscositySubsol_iff, isNonlocalViscositySubsolOn_iff]
  refine ⟨husc_bar, ⟨M, fun t ht x ↦ abs_limsupStar_le hM ht x⟩,
    fun t ht ↦ aestronglyMeasurable_of_upperSemicontinuousOn husc_bar (Set.Ioc_subset_Icc_self ht),
    fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  obtain ⟨_, hφ_dt, hφ_c2, hφ_dtc, _⟩ := isViscosityTestFn_iff.mp hφ
  have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := hmem.1
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀_Ioc
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let I_sq : ℝ := ∫ y in Set.Ioo (-r) r, y ^ 2 * J y
  have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hJ.nonneg y)
  let ε : ℝ := η / (2 * (I_sq + 1))
  have hε : 0 < ε := div_pos hη (by linarith)
  let φε : ℝ → ℝ → ℝ := fun t x ↦ φ t x + ε * ((t - t₀) ^ 2 + (x - x₀) ^ 2)
  have hφε_test : IsViscosityTestFn T φε :=
    hφ.add (((isViscosityTestFn_of_time T ((contDiff_id.sub contDiff_const).pow 2)).add
      (isViscosityTestFn_of_space T ((contDiff_id.sub contDiff_const).pow 2))).const_mul ε)
  have hφε_cont := (isViscosityTestFn_iff.mp hφε_test).1
  obtain ⟨nSeq, sSeq, ySeq, hn_mono, hs_mem, hs_tend, hy_tend, hu_seq_tend⟩ :=
    exists_seq_tendsto_limsupStar hM ht₀_Icc x₀
  let R : ℝ := max 1 (√((4 * M + 2) / ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_sq : 4 * M + 2 ≤ ε * R ^ 2 := by
    have h1 : √((4 * M + 2) / ε) ≤ R := by linarith [le_max_right 1 (√((4 * M + 2) / ε) + 1)]
    have h2 : (4 * M + 2) / ε ≤ R ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity [le_max_right M₀ 0])] at hsq
    exact ((div_le_iff₀ hε).mp h2).trans_eq (mul_comm _ _)
  let K : Set (ℝ × ℝ) := Set.Icc 0 T ×ˢ Set.Icc (x₀ - R) (x₀ + R)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Icc 0 T ×ˢ Set.univ := Set.prod_mono subset_rfl (Set.subset_univ _)
  have hex_max : ∀ k : ℕ, ∃ p ∈ K,
      ∀ q ∈ K, u (nSeq k) q.1 q.2 - φε q.1 q.2 ≤ u (nSeq k) p.1 p.2 - φε p.1 p.2 := fun k ↦ by
    have husc_k : UpperSemicontinuousOn (fun p : ℝ × ℝ ↦ u (nSeq k) p.1 p.2 - φε p.1 p.2) K := by
      convert (((isNonlocalViscositySubsolOn_iff.mp
        (isNonlocalViscositySubsol_iff.mp (hu (nSeq k)))).1).mono hK_sub).add
        ((hφε_cont.mono hK_sub).neg.upperSemicontinuousOn) using 1
      ext p; simp [Function.uncurry, sub_eq_add_neg]
    have hK_ne : K.Nonempty := ⟨(t₀, x₀), ⟨ht₀_Icc, ⟨by linarith, by linarith⟩⟩⟩
    exact husc_k.exists_isMaxOn hK_ne hK_compact
  choose pSeq hp_mem hp_maxK using hex_max
  obtain ⟨pBar, hpBar_mem, sub, hsub_mono, hp_tend⟩ := hK_compact.tendsto_subseq hp_mem
  have hsy_in_K : ∀ᶠ k in atTop, (sSeq (sub k), ySeq (sub k)) ∈ K := by
    filter_upwards [Metric.tendsto_nhds.mp (hy_tend.comp hsub_mono.tendsto_atTop) R hR_pos] with
      k hk
    rw [Real.dist_eq] at hk; dsimp only [Function.comp_def] at hk
    exact ⟨hs_mem (sub k), ⟨by linarith [(abs_lt.mp hk).1], by linarith [(abs_lt.mp hk).2]⟩⟩
  have hφε_sy_tend : Tendsto (fun k ↦ φε (sSeq (sub k)) (ySeq (sub k))) atTop (𝓝 (φ t₀ x₀)) := by
    have h1 := (hφε_cont (t₀, x₀) ⟨ht₀_Icc, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hs_tend.comp hsub_mono.tendsto_atTop).prodMk_nhds (hy_tend.comp hsub_mono.tendsto_atTop))
        (Eventually.of_forall fun k ↦ ⟨hs_mem (sub k), trivial⟩))
    simpa [Function.comp_def, Function.uncurry, φε] using h1
  have hval_sy_tend := (hu_seq_tend.comp hsub_mono.tendsto_atTop).sub hφε_sy_tend
  have hp_global : ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (nSeq (sub k)) t x - φε t x ≤
        u (nSeq (sub k)) (pSeq (sub k)).1 (pSeq (sub k)).2 -
          φε (pSeq (sub k)).1 (pSeq (sub k)).2 := by
    filter_upwards [hsy_in_K, hval_sy_tend (Ioi_mem_nhds
      (show uBar t₀ x₀ - φ t₀ x₀ - 1 < uBar t₀ x₀ - φ t₀ x₀ by linarith))] with k hkK hge t ht x
    by_cases hmemK : (t, x) ∈ K
    · exact hp_maxK (sub k) (t, x) hmemK
    · have hgtR : R < |x - x₀| := by
        by_contra hle; push Not at hle
        exact hmemK ⟨ht, ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩⟩
      have hsq_gt : R ^ 2 < (x - x₀) ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hgtR
      have hmaxk := hp_maxK (sub k) _ hkK
      have h1 := (le_abs_self _).trans (hM (nSeq (sub k)) t ht x)
      have h2 := hmax t ht x
      have h3 := neg_le_of_abs_le (abs_limsupStar_le hM ht x)
      have h4 := abs_limsupStar_le hM ht₀_Icc x₀
      have h4_le := (le_abs_self _).trans h4
      have h4_ge := neg_le_of_abs_le h4
      simp only [Set.mem_preimage, Set.mem_Ioi, Function.comp_def] at hge
      dsimp only [Function.comp_def, uBar, φε] at hge hmaxk ⊢
      nlinarith [sq_nonneg (t - t₀), h1, h2, h3, h4_le, h4_ge, hR_sq, hsq_gt, hε]
  have hpBar_eq : pBar = (t₀, x₀) := by
    have hφε_p_tend : Tendsto (fun k ↦ φε (pSeq (sub k)).1 (pSeq (sub k)).2) atTop
        (𝓝 (φε pBar.1 pBar.2)) :=
      (hφε_cont pBar ⟨hpBar_mem.1, trivial⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
          (Eventually.of_forall fun k ↦ ⟨(hp_mem (sub k)).1, trivial⟩))
    have hgap : uBar t₀ x₀ - φ t₀ x₀ ≤ uBar pBar.1 pBar.2 - φε pBar.1 pBar.2 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hev1 := eventually_le_limsupStar_add hM hpBar_mem.1 (show 0 < δ / 3 by positivity)
        (hn_mono.comp hsub_mono).tendsto_atTop (fun k ↦ (hp_mem (sub k)).1)
        (continuous_fst.continuousAt.tendsto.comp hp_tend)
        (continuous_snd.continuousAt.tendsto.comp hp_tend)
      have hev2 : ∀ᶠ k in atTop, φε pBar.1 pBar.2 - δ / 3 < φε (pSeq (sub k)).1 (pSeq (sub k)).2 :=
        hφε_p_tend (Ioi_mem_nhds (by linarith))
      have hev3 : ∀ᶠ k in atTop, uBar t₀ x₀ - φ t₀ x₀ - δ / 3 <
          u (nSeq (sub k)) (sSeq (sub k)) (ySeq (sub k)) - φε (sSeq (sub k)) (ySeq (sub k)) :=
        hval_sy_tend (Ioi_mem_nhds (by linarith))
      obtain ⟨k, hk1, hk2, hk3, hkK⟩ := (hev1.and (hev2.and (hev3.and hsy_in_K))).exists
      have hmaxk := hp_maxK (sub k) _ hkK
      dsimp only [Function.comp_def, uBar] at hk1 hk2 hk3 hmaxk ⊢; linarith
    have hmax_bar := hmax pBar.1 hpBar_mem.1 pBar.2
    have hsq0 : (pBar.1 - t₀) ^ 2 + (pBar.2 - x₀) ^ 2 ≤ 0 := by dsimp [φε, uBar] at hgap; nlinarith
    have h10 : pBar.1 - t₀ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (pBar.1 - t₀), sq_nonneg (pBar.2 - x₀)])
    have h20 : pBar.2 - x₀ = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (pBar.1 - t₀), sq_nonneg (pBar.2 - x₀)])
    exact Prod.ext (by linarith) (by linarith)
  rw [hpBar_eq] at hp_tend
  have ht_p_tend := continuous_fst.continuousAt.tendsto.comp hp_tend
  have hx_p_tend := continuous_snd.continuousAt.tendsto.comp hp_tend
  have hφε_p0_tend :
      Tendsto (fun k ↦ φε (pSeq (sub k)).1 (pSeq (sub k)).2) atTop (𝓝 (φ t₀ x₀)) := by
    have h1 := (hφε_cont (t₀, x₀) ⟨ht₀_Icc, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_tend
        (Eventually.of_forall fun k ↦ ⟨(hp_mem (sub k)).1, trivial⟩))
    simpa [Function.comp_def, Function.uncurry, φε] using h1
  have hu_p_tend : Tendsto (fun k ↦ u (nSeq (sub k)) (pSeq (sub k)).1 (pSeq (sub k)).2) atTop
      (𝓝 (uBar t₀ x₀)) :=
    Metric.tendsto_nhds.mpr fun δ hδ ↦ by
      filter_upwards [eventually_le_limsupStar_add hM ht₀_Icc (half_pos hδ)
        (hn_mono.comp hsub_mono).tendsto_atTop (fun k ↦ (hp_mem (sub k)).1) ht_p_tend hx_p_tend,
        hval_sy_tend (Ioi_mem_nhds
          (show uBar t₀ x₀ - φ t₀ x₀ - δ / 2 < uBar t₀ x₀ - φ t₀ x₀ by linarith)),
        hφε_p0_tend (Ioi_mem_nhds (show φ t₀ x₀ - δ / 2 < φ t₀ x₀ by linarith)),
        hsy_in_K] with k hup hsy hφk hkK
      have hmaxk := hp_maxK (sub k) _ hkK
      simp only [Set.mem_preimage, Set.mem_Ioi, Function.comp_def] at hsy hφk
      dsimp only [Function.comp_def, uBar] at hup hsy hφk hmaxk ⊢
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (ht_p_tend (Ioi_mem_nhds ht₀_Ioc.1))
  let n' : ℕ → ℕ := fun k ↦ nSeq (sub (k + K₁))
  let t' : ℕ → ℝ := fun k ↦ (pSeq (sub (k + K₁))).1
  let x' : ℕ → ℝ := fun k ↦ (pSeq (sub (k + K₁))).2
  have hshift : Tendsto (fun k : ℕ ↦ k + K₁) atTop atTop := tendsto_add_atTop_nat K₁
  have hn'_tend : Tendsto n' atTop atTop := (hn_mono.comp hsub_mono).tendsto_atTop.comp hshift
  have ht'_tend : Tendsto t' atTop (𝓝 t₀) := ht_p_tend.comp hshift
  have hx'_tend : Tendsto x' atTop (𝓝 x₀) := hx_p_tend.comp hshift
  have hu'_tend : Tendsto (fun k ↦ u (n' k) (t' k) (x' k)) atTop (𝓝 (uBar t₀ x₀)) :=
    hu_p_tend.comp hshift
  have ht'_ioc : ∀ k, t' k ∈ Set.Ioc 0 T := fun k ↦
    ⟨hK₁ (k + K₁) (Nat.le_add_left K₁ k), (hp_mem (sub (k + K₁))).1.2⟩
  let δ : ℝ := η / 10
  have hδ : 0 < δ := by positivity
  have hdt_tend : Tendsto (fun k ↦ deriv (fun s ↦ φε s (x' k)) (t' k)) atTop
      (𝓝 (deriv (fun s ↦ φ s x₀) t₀)) := by
    have hdt_φ := (hφ_dtc (t₀, x₀) ⟨ht₀_Ioc, trivial⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht'_tend.prodMk_nhds hx'_tend)
        (Eventually.of_forall fun k ↦ ⟨ht'_ioc k, trivial⟩))
    have hdt_pen : Tendsto (fun k ↦ 2 * ε * (t' k - t₀)) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds (x := 2 * ε)).mul (ht'_tend.sub (tendsto_const_nhds (x := t₀)))
    have heq : ∀ k, deriv (fun s ↦ φε s (x' k)) (t' k) =
        deriv (fun s ↦ φ s (x' k)) (t' k) + 2 * ε * (t' k - t₀) := fun k ↦ by
      have hd1 := (hφ_dt (t' k) (ht'_ioc k) (x' k)).hasDerivAt
      have hsq : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2) (2 * (t' k - t₀)) (t' k) := by
        simpa using ((hasDerivAt_id (t' k)).sub_const t₀).fun_pow 2
      have hd2 : HasDerivAt (fun s ↦ ε * ((s - t₀) ^ 2 + (x' k - x₀) ^ 2))
          (2 * ε * (t' k - t₀)) (t' k) := by
        simpa only [mul_left_comm, mul_comm, mul_assoc] using
          (hsq.add_const ((x' k - x₀) ^ 2)).const_mul ε
      exact (hd1.add hd2).deriv
    simpa [heq] using hdt_φ.add hdt_pen
  have hin_tend : Tendsto (fun k ↦ nonlocalInnerOp J r (φε (t' k)) (x' k)) atTop
      (𝓝 (nonlocalInnerOp J r (φ t₀) x₀ + ε * I_sq)) := by
    have hin_φ := tendsto_nonlocalInnerOp_of_isViscosityTestFn hJ hφ hr ht₀_Ioc ht'_ioc
      ht'_tend hx'_tend
    have heq : ∀ k, nonlocalInnerOp J r (φε (t' k)) (x' k) =
        nonlocalInnerOp J r (φ (t' k)) (x' k) + ε * I_sq := fun k ↦ by
      rw [nonlocalInnerOp_def, nonlocalInnerOp_def]
      have h1 := hJ.integrableOn_inner_of_contDiffOn_Icc (x := x' k) hr
        (hφ_c2 (t' k) (ht'_ioc k)).contDiffOn
      have hcongr :
          (∫ y in Set.Ioo (-r) r, (φε (t' k) (x' k + y) + φε (t' k) (x' k - y) -
            2 * φε (t' k) (x' k)) * J y) =
          ∫ y in Set.Ioo (-r) r,
            ((φ (t' k) (x' k + y) + φ (t' k) (x' k - y) - 2 * φ (t' k) (x' k)) * J y +
              (2 * ε) * (y ^ 2 * J y)) :=
        setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by dsimp [φε]; ring
      rw [hcongr, integral_add h1 ((hJ.integrableOn_sq_Ioo hr).const_mul (2 * ε)),
        integral_const_mul]; dsimp [I_sq]; ring
    simpa [heq] using hin_φ.add tendsto_const_nhds
  have hev_out : ∀ᶠ k in atTop, nonlocalOuterOp J r (u (n' k) (t' k)) (x' k) ≤
      nonlocalOuterOp J r (uBar t₀) x₀ + 2 * δ := by
    have hS_int : IntegrableOn J {y : ℝ | r ≤ |y|} volume := hJ.integrableOn_outer_of_pos hr
    have hev1 := eventually_integral_le_of_limsupStar hJ hM
      (fun n t ht ↦ (isNonlocalViscositySubsolOn_iff.mp
        (isNonlocalViscositySubsol_iff.mp (hu n))).2.2.1 t ht)
      hr hδ ht₀_Ioc hn'_tend ht'_ioc ht'_tend hx'_tend
    have hev2 := (hu'_tend.mul_const (∫ y in {y : ℝ | r ≤ |y|}, J y))
      (Ioi_mem_nhds (show uBar t₀ x₀ * (∫ y in {y : ℝ | r ≤ |y|}, J y) - δ <
        uBar t₀ x₀ * (∫ y in {y : ℝ | r ≤ |y|}, J y) by linarith))
    filter_upwards [hev1, hev2] with k hk1 hk2
    have hmeas_k := (isNonlocalViscositySubsolOn_iff.mp
      (isNonlocalViscositySubsol_iff.mp (hu (n' k)))).2.2.1 (t' k) (ht'_ioc k)
    have hmeas_bar := aestronglyMeasurable_of_upperSemicontinuousOn husc_bar ht₀_Icc
    have hint_k : IntegrableOn (fun y ↦ u (n' k) (t' k) (x' k - y) * J y)
        {y : ℝ | r ≤ |y|} volume :=
      (hS_int.const_mul M).mono'
        (((hmeas_k.comp_measurePreserving (volume.measurePreserving_sub_left (x' k))).mul
          hJ.aestronglyMeasurable).restrict) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
            exact mul_le_mul_of_nonneg_right
              (hM (n' k) (t' k) (Set.Ioc_subset_Icc_self (ht'_ioc k)) _) (hJ.nonneg y))
    have hint_bar : IntegrableOn (fun y ↦ uBar t₀ (x₀ - y) * J y) {y : ℝ | r ≤ |y|} volume :=
      (hS_int.const_mul M).mono'
        (((hmeas_bar.comp_measurePreserving (volume.measurePreserving_sub_left x₀)).mul
          hJ.aestronglyMeasurable).restrict) (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg y)]
            exact mul_le_mul_of_nonneg_right (abs_limsupStar_le hM ht₀_Icc _) (hJ.nonneg y))
    have hsp_k : nonlocalOuterOp J r (u (n' k) (t' k)) (x' k) =
        (∫ y in {y : ℝ | r ≤ |y|}, u (n' k) (t' k) (x' k - y) * J y) -
          u (n' k) (t' k) (x' k) * ∫ y in {y : ℝ | r ≤ |y|}, J y := by
      rw [nonlocalOuterOp_def, ← integral_const_mul, ← integral_sub hint_k (hS_int.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    have hsp_bar : nonlocalOuterOp J r (uBar t₀) x₀ =
        (∫ y in {y : ℝ | r ≤ |y|}, uBar t₀ (x₀ - y) * J y) -
          uBar t₀ x₀ * ∫ y in {y : ℝ | r ≤ |y|}, J y := by
      rw [nonlocalOuterOp_def, ← integral_const_mul, ← integral_sub hint_bar (hS_int.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    simp only [Set.mem_preimage, Set.mem_Ioi] at hk2
    rw [hsp_k, hsp_bar]; dsimp only [uBar] at hk1 hk2 ⊢; linarith
  have hreac_tend := ((continuous_reactionExt hf).continuousAt.tendsto).comp hu'_tend
  have hev_dt : ∀ᶠ k in atTop,
      deriv (fun s ↦ φ s x₀) t₀ - δ < deriv (fun s ↦ φε s (x' k)) (t' k) :=
    hdt_tend (Ioi_mem_nhds (by linarith))
  have hev_in : ∀ᶠ k in atTop,
      nonlocalInnerOp J r (φε (t' k)) (x' k) < nonlocalInnerOp J r (φ t₀) x₀ + ε * I_sq + δ :=
    hin_tend (Iio_mem_nhds (by linarith))
  have hev_reac : ∀ᶠ k in atTop,
      reactionExt f (u (n' k) (t' k) (x' k)) < reactionExt f (uBar t₀ x₀) + δ :=
    hreac_tend (Iio_mem_nhds (by linarith))
  have hev_glob : ∀ᶠ k in atTop, ∀ t ∈ Set.Icc 0 T, ∀ x,
      u (n' k) t x - φε t x ≤ u (n' k) (t' k) (x' k) - φε (t' k) (x' k) :=
    hshift hp_global
  obtain ⟨k, hdtk, hink, houtk, hreack, hglobk⟩ :=
    (hev_dt.and (hev_in.and (hev_out.and (hev_reac.and hev_glob)))).exists
  have hineq := (isNonlocalViscositySubsolOn_iff.mp
    (isNonlocalViscositySubsol_iff.mp (hu (n' k)))).2.2.2 φε hφε_test (t' k) (x' k)
    ⟨ht'_ioc k, trivial⟩ hglobk r hr
  have hεI : ε * I_sq ≤ η / 2 := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  dsimp [δ] at hdtk hink houtk hreack; linarith

/-- Lower half-relaxed limit stability for sequences of whole-space viscosity supersolutions: if
$v_n$ is a uniformly bounded sequence of viscosity supersolutions on $(0, T] \times \mathbb{R}$,
then $\liminf_* v_n$ is a viscosity supersolution on $(0, T] \times \mathbb{R}$. -/
theorem isNonlocalViscositySupersol_liminfStar {J f : ℝ → ℝ} {T : ℝ} {v : ℕ → ℝ → ℝ → ℝ}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hbdd : ∃ M, ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ x, |v n t x| ≤ M)
    (hv : ∀ n, IsNonlocalViscositySupersol J f T (v n)) :
    IsNonlocalViscositySupersol J f T (liminfStar T v) := by
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff_subsol_one_sub]
  obtain ⟨M, hM⟩ := hbdd
  have hf' : ContinuousOn (fun s ↦ -f (1 - s)) (Set.Icc 0 1) :=
    (hf.comp (continuous_const.sub continuous_id).continuousOn
      fun s (hs : s ∈ Set.Icc 0 1) ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩).neg
  have hsub := isNonlocalViscositySubsol_iff.mp <|
    isNonlocalViscositySubsol_limsupStar (u := fun n t x ↦ 1 - v n t x) hJ hf'
      ⟨1 + M, fun n t ht x ↦ (abs_sub 1 (v n t x)).trans (by rw [abs_one]; linarith [hM n t ht x])⟩
      fun n ↦ isNonlocalViscositySubsol_iff.mpr
        (isNonlocalViscositySupersolOn_iff_subsol_one_sub.mp
          (isNonlocalViscositySupersol_iff.mp (hv n)))
  refine isNonlocalViscositySubsolOn_congr subset_rfl (fun t ht x ↦ ?_) hsub
  simp only [liminfStar_apply, sub_neg_eq_add, limsupStar_apply]
  have hS : {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → 1 - v n t' x' ≤ s} =
    (1 + ·) '' {s : ℝ | ∃ N : ℕ, ∃ ε > 0, ∀ n ≥ N, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → -v n t' x' ≤ s} := by
    ext s; exact ⟨fun ⟨N, ε, hε, hs⟩ ↦ ⟨s - 1, ⟨N, ε, hε, fun n hn t' ht' x' h1 h2 ↦ by
      linarith [hs n hn t' ht' x' h1 h2]⟩, by ring⟩,
      fun ⟨a, ⟨N, ε, hε, ha⟩, h⟩ ↦ h ▸ ⟨N, ε, hε, fun n hn t' ht' x' h1 h2 ↦ by
        linarith [ha n hn t' ht' x' h1 h2]⟩⟩
  rw [hS]
  exact sInf_image_one_add
    (limsupStar_nonempty (u := fun n t' x' ↦ -v n t' x')
      (fun n t' ht' x' ↦ by simpa using hM n t' ht' x') t x)
    (limsupStar_bddBelow (u := fun n t' x' ↦ -v n t' x')
      (fun n t' ht' x' ↦ by simpa using hM n t' ht' x') ht x)

/-- Perron supremum stability: the upper semicontinuous envelope of the pointwise supremum of any
nonempty uniformly bounded family of whole-space viscosity subsolutions is a viscosity subsolution
on $(0, T] \times \mathbb{R}$. -/
theorem isNonlocalViscositySubsol_uscEnvelopeOn_sSup {J f : ℝ → ℝ} {T : ℝ}
    {ℱ : Set (ℝ → ℝ → ℝ)}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hne : ℱ.Nonempty) (hbdd : ∃ M, ∀ v ∈ ℱ, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M)
    (hℱ : ∀ v ∈ ℱ, IsNonlocalViscositySubsol J f T v) :
    IsNonlocalViscositySubsol J f T
      (uscEnvelopeOn T (fun t x ↦ sSup ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' ℱ))) := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ v ∈ ℱ, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M := fun v hv t ht x ↦
    (hM₀ v hv t ht x).trans (le_max_left _ _)
  let W : ℝ → ℝ → ℝ := fun t x ↦ sSup ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' ℱ)
  have hba : ∀ t ∈ Set.Icc 0 T, ∀ x, BddAbove ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' ℱ) := fun t ht x ↦
    ⟨M, fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ (le_abs_self _).trans (hM v hv t ht x)⟩
  have hW_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |W t x| ≤ M := fun t ht x ↦ by
    have ⟨v₀, hv₀⟩ := hne
    exact abs_le.mpr ⟨(neg_le_of_abs_le (hM v₀ hv₀ t ht x)).trans
      (le_csSup (hba t ht x) ⟨v₀, hv₀, rfl⟩),
      csSup_le (hne.image _) fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ (le_abs_self _).trans (hM v hv t ht x)⟩
  let uBar := uscEnvelopeOn T W
  have husc_bar := upperSemicontinuousOn_uscEnvelopeOn hW_bd
  have huBar_bd : ∀ t ∈ Set.Icc 0 T, ∀ x, |uBar t x| ≤ M := fun t ht x ↦
    abs_uscEnvelopeOn_le hW_bd ht x
  have huBar_meas : ∀ t ∈ Set.Ioc 0 T, AEStronglyMeasurable (uBar t) volume := fun t ht ↦
    aestronglyMeasurable_of_upperSemicontinuousOn husc_bar (Set.Ioc_subset_Icc_self ht)
  rw [isNonlocalViscositySubsol_iff, isNonlocalViscositySubsolOn_iff]
  refine ⟨husc_bar, ⟨M, huBar_bd⟩, huBar_meas, fun φ hφ t₀ x₀ hmem hmax r hr ↦ ?_⟩
  have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := hmem.1
  have ht₀_Icc : t₀ ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht₀_Ioc
  have hstep : ∀ k : ℕ, ∃ v ∈ ℱ, ∃ t' ∈ Set.Icc 0 T, ∃ x',
      |t' - t₀| < 1 / ((k : ℝ) + 1) ∧ |x' - x₀| < 1 / ((k : ℝ) + 1) ∧
      uBar t₀ x₀ - 1 / ((k : ℝ) + 1) < v t' x' := fun k ↦ by
    have hW_near : ∃ t' ∈ Set.Icc 0 T, ∃ x',
        |t' - t₀| < 1 / ((k : ℝ) + 1) ∧ |x' - x₀| < 1 / ((k : ℝ) + 1) ∧
        uBar t₀ x₀ - 1 / ((k : ℝ) + 1) < W t' x' := by
      by_contra hnot; push Not at hnot
      have hle : uBar t₀ x₀ ≤ uBar t₀ x₀ - 1 / ((k : ℝ) + 1) :=
        csInf_le (uscEnvelopeOn_bddBelow ht₀_Icc) ⟨1 / ((k : ℝ) + 1), by positivity, hnot⟩
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨t', ht', x', h1, h2, hWlt⟩ := hW_near
    obtain ⟨_, ⟨v, hv, rfl⟩, hylt⟩ := (lt_csSup_iff (hba t' ht' x') (hne.image _)).mp hWlt
    exact ⟨v, hv, t', ht', x', h1, h2, hylt⟩
  choose vSeq hvSeq_mem tSeq htSeq_mem xSeq htSeq_lt hxSeq_lt hvSeq_gt using hstep
  let vBar := limsupStar T vSeq
  have hM_seq : ∀ k, ∀ t' ∈ Set.Icc 0 T, ∀ x', |vSeq k t' x'| ≤ M := fun k t' ht' x' ↦
    hM (vSeq k) (hvSeq_mem k) t' ht' x'
  have hvBar_sub := isNonlocalViscositySubsol_limsupStar hJ hf ⟨M, hM_seq⟩
    fun k ↦ hℱ (vSeq k) (hvSeq_mem k)
  have hvBar_le : ∀ t ∈ Set.Icc 0 T, ∀ x, vBar t x ≤ uBar t x := fun t ht x ↦ by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev := husc_bar (t, x) ⟨ht, trivial⟩ (uBar t x + δ)
      (show uBar t x < uBar t x + δ by linarith)
    rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    refine csInf_le (limsupStar_bddBelow hM_seq ht x) ⟨0, ε, hε, fun k _ t' ht' x' h1 h2 ↦ ?_⟩
    have hv_le : vSeq k t' x' ≤ uBar t' x' :=
      (le_csSup (hba t' ht' x') ⟨vSeq k, hvSeq_mem k, rfl⟩).trans (le_uscEnvelopeOn hW_bd ht' x')
    exact hv_le.trans ((hball (show dist (t', x') (t, x) < ε by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
      ⟨ht', trivial⟩).le)
  have hvBar_eq : vBar t₀ x₀ = uBar t₀ x₀ := by
    refine le_antisymm (hvBar_le t₀ ht₀_Icc x₀)
      (le_csInf (limsupStar_nonempty hM_seq t₀ x₀) fun s ⟨N, ε, hε, hs⟩ ↦
        le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (1 / ε) (1 / δ))
    let k : ℕ := max N k₀
    have hlt_inv : ∀ c > 0, 1 / c < (k : ℝ) + 1 → 1 / ((k : ℝ) + 1) < c := fun c hc h1 ↦ by
      rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hc).mp h1]
    have hk_ε := hlt_inv ε hε (by
      have : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
      linarith [le_max_left (1 / ε) (1 / δ)])
    have hk_δ := hlt_inv δ hδ (by
      have : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr (le_max_right _ _)
      linarith [le_max_right (1 / ε) (1 / δ)])
    have hle := hs k (le_max_left _ _) (tSeq k) (htSeq_mem k) (xSeq k)
      ((htSeq_lt k).trans hk_ε) ((hxSeq_lt k).trans hk_ε)
    linarith [hvSeq_gt k]
  have hineq := (isNonlocalViscositySubsolOn_iff.mp
    (isNonlocalViscositySubsol_iff.mp hvBar_sub)).2.2.2 φ hφ t₀ x₀ hmem
    (fun t ht x ↦ by
      change vBar t x - φ t x ≤ vBar t₀ x₀ - φ t₀ x₀
      rw [hvBar_eq]; linarith [hvBar_le t ht x, hmax t ht x]) r hr
  have hout := nonlocalOuterOp_mono_of_contact hJ.nonneg
    (hJ.integrableOn_outer_diff x₀ hr
      ((isNonlocalViscositySubsolOn_iff.mp (isNonlocalViscositySubsol_iff.mp hvBar_sub)).2.2.1
        t₀ ht₀_Ioc) ⟨M, fun x ↦ abs_limsupStar_le hM_seq ht₀_Icc x⟩)
    (hJ.integrableOn_outer_diff x₀ hr (huBar_meas t₀ ht₀_Ioc) ⟨M, huBar_bd t₀ ht₀_Icc⟩)
    (hvBar_le t₀ ht₀_Icc) hvBar_eq
  change deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
      nonlocalOuterOp J r (vBar t₀) x₀ - reactionExt f (vBar t₀ x₀) ≤ 0 at hineq
  rw [hvBar_eq] at hineq
  change deriv (fun s ↦ φ s x₀) t₀ - nonlocalInnerOp J r (φ t₀) x₀ -
      nonlocalOuterOp J r (uBar t₀) x₀ - reactionExt f (uBar t₀ x₀) ≤ 0
  linarith

/-- Perron infimum stability: the lower semicontinuous envelope of the pointwise infimum of any
nonempty uniformly bounded family of whole-space viscosity supersolutions is a viscosity
supersolution on $(0, T] \times \mathbb{R}$. -/
theorem isNonlocalViscositySupersol_lscEnvelopeOn_sInf {J f : ℝ → ℝ} {T : ℝ}
    {𝒢 : Set (ℝ → ℝ → ℝ)}
    (hJ : IsSymmetricLevyKernel J) (hf : ContinuousOn f (Set.Icc 0 1))
    (hne : 𝒢.Nonempty) (hbdd : ∃ M, ∀ v ∈ 𝒢, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M)
    (h𝒢 : ∀ v ∈ 𝒢, IsNonlocalViscositySupersol J f T v) :
    IsNonlocalViscositySupersol J f T
      (lscEnvelopeOn T (fun t x ↦ sInf ((fun v : ℝ → ℝ → ℝ ↦ v t x) '' 𝒢))) := by
  rw [isNonlocalViscositySupersol_iff, isNonlocalViscositySupersolOn_iff_subsol_one_sub]
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM : ∀ v ∈ 𝒢, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ M := fun v hv t ht x ↦
    (hM₀ v hv t ht x).trans (le_max_left _ _)
  let ℱ : Set (ℝ → ℝ → ℝ) := (fun v t x ↦ 1 - v t x) '' 𝒢
  have hf' : ContinuousOn (fun s ↦ -f (1 - s)) (Set.Icc 0 1) :=
    (hf.comp (continuous_const.sub continuous_id).continuousOn
      fun s (hs : s ∈ Set.Icc 0 1) ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩).neg
  have hsub := isNonlocalViscositySubsol_iff.mp <|
    isNonlocalViscositySubsol_uscEnvelopeOn_sSup (ℱ := ℱ) hJ hf' (hne.image _)
      ⟨1 + M, by
        rintro _ ⟨v, hv, rfl⟩ t ht x
        exact (abs_sub 1 (v t x)).trans (by rw [abs_one]; linarith [hM v hv t ht x])⟩
      (by
        rintro _ ⟨v, hv, rfl⟩
        exact isNonlocalViscositySubsol_iff.mpr
          (isNonlocalViscositySupersolOn_iff_subsol_one_sub.mp
            (isNonlocalViscositySupersol_iff.mp (h𝒢 v hv))))
  refine isNonlocalViscositySubsolOn_congr subset_rfl (fun t ht x ↦ ?_) hsub
  have hbb_G : ∀ t' ∈ Set.Icc 0 T, ∀ x', BddBelow ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢) :=
    fun t' ht' x' ↦ ⟨-M, fun _ ⟨v, hv, hvy⟩ ↦ hvy ▸ neg_le_of_abs_le (hM v hv t' ht' x')⟩
  have hV_bd : ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |sInf ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢)| ≤ M := fun t' ht' x' ↦ by
    have ⟨v₀, hv₀⟩ := hne
    exact abs_le.mpr ⟨le_csInf (hne.image _) fun _ ⟨v, hv, hvy⟩ ↦
      hvy ▸ neg_le_of_abs_le (hM v hv t' ht' x'),
      (csInf_le (hbb_G t' ht' x') ⟨v₀, hv₀, rfl⟩).trans
        ((le_abs_self _).trans (hM v₀ hv₀ t' ht' x'))⟩
  have hsSup_eq : ∀ t' ∈ Set.Icc 0 T, ∀ x',
      sSup ((fun w : ℝ → ℝ → ℝ ↦ w t' x') '' ℱ) =
        1 - sInf ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢) := fun t' ht' x' ↦ by
    have himg : (fun w : ℝ → ℝ → ℝ ↦ w t' x') '' ℱ =
        (fun y ↦ 1 - y) '' ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢) := by ext y; simp [ℱ]
    rw [himg]
    have hba : BddAbove ((fun y ↦ 1 - y) '' ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢)) :=
      ⟨1 + M, by rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; linarith [neg_le_of_abs_le (hM v hv t' ht' x')]⟩
    refine le_antisymm (csSup_le ((hne.image _).image _) fun _ ⟨y, hy, hy'⟩ ↦
        hy' ▸ sub_le_sub_left (csInf_le (hbb_G t' ht' x') hy) 1) ?_
    have h1 : 1 - sSup ((fun y ↦ 1 - y) '' ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢)) ≤
        sInf ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢) :=
      le_csInf (hne.image _) fun y hy ↦ by linarith [le_csSup hba ⟨y, hy, rfl⟩]
    linarith
  simp only [lscEnvelopeOn_apply, sub_neg_eq_add, uscEnvelopeOn_apply]
  have hS : {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → sSup ((fun w : ℝ → ℝ → ℝ ↦ w t' x') '' ℱ) ≤ s} =
    (1 + ·) '' {s : ℝ | ∃ ε > 0, ∀ t' ∈ Set.Icc 0 T, ∀ x',
      |t' - t| < ε → |x' - x| < ε → -sInf ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢) ≤ s} := by
    ext s; exact ⟨fun ⟨ε, hε, hs⟩ ↦ ⟨s - 1, ⟨ε, hε, fun t' ht' x' h1 h2 ↦ by
      have h := hs t' ht' x' h1 h2; rw [hsSup_eq t' ht' x'] at h; linarith⟩, by ring⟩,
      fun ⟨a, ⟨ε, hε, ha⟩, h⟩ ↦ h ▸ ⟨ε, hε, fun t' ht' x' h1 h2 ↦ by
        rw [hsSup_eq t' ht' x']; linarith [ha t' ht' x' h1 h2]⟩⟩
  rw [hS]
  exact sInf_image_one_add
    (uscEnvelopeOn_nonempty (u := fun t' x' ↦ -sInf ((fun v : ℝ → ℝ → ℝ ↦ v t' x') '' 𝒢))
      (fun t' ht' x' ↦ by simpa using hV_bd t' ht' x') t x)
    (uscEnvelopeOn_bddBelow ht)

end NonlocalPropagation
