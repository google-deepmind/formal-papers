module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# The Beraha–Kahane–Weiss Theorem on Root Limits of Exponential Sums

This module formalizes the Beraha–Kahane–Weiss (1975, 1978) theorem in both its global polynomial
characterization and its local analytic exponential-sum form.

For a sequence of complex polynomials `f : ℕ → ℂ[X]`, a point `z ∈ ℂ` belongs to the root limit
set `PaperLib.Polynomial.rootLimitSet f` if either `f n` vanishes at `z` for all sufficiently
large `n` or `z` is an accumulation point of the union `⋃ n, (f n).rootSet ℂ`. When
`f n = ∑ j : Fin k, α j * lam j ^ n` with `k ≥ 2`, nonzero `α j, lam j ∈ ℂ[X]`, and no distinct
pair `lam i, lam j` differing by a unimodular constant factor, `z` lies in `rootLimitSet f` if
and only if either at least two distinct moduli `‖(lam i).eval z‖ = ‖(lam j).eval z‖` attain the
maximum, or a unique index `j` strictly dominates all others and satisfies `(α j).IsRoot z`.

For analytic exponential sums `F n z = ∑ k, α k z * (lam k z) ^ n` on a connected open domain
`D ⊆ ℂ`, if two terms `i ≠ j` have non-identically-zero analytic coefficients `α i, α j`,
non-proportional analytic bases `lam i, lam j`, and strictly dominate all other bases at a point
`z₀ ∈ D` where `‖lam i z₀‖ = ‖lam j z₀‖`, then every neighborhood of `z₀` contains zeros of `F n`
for all sufficiently large `n`.

## Main definitions

- `PaperLib.Polynomial.rootLimitSet`: root limit set of a sequence of complex polynomials.

## Main results

- `PaperLib.Polynomial.rootLimitSet_add_right`,
  `PaperLib.Polynomial.rootLimitSet_eq_of_eventually_eq`,
  `PaperLib.Polynomial.isClosed_rootLimitSet`: shift invariance, eventual congruence, and
  closedness of `rootLimitSet`.
- `PaperLib.Polynomial.beraha_kahane_weiss`: complete characterization of the root limit set of
  `fun n ↦ ∑ j : Fin k, α j * lam j ^ n`.
- `PaperLib.Polynomial.rootLimitSet_one_add_X_pow`,
  `PaperLib.Polynomial.rootLimitSet_one_add_neg_one_pow`,
  `PaperLib.Polynomial.not_beraha_kahane_weiss_without_nondeg`,
  `PaperLib.Polynomial.rootLimitSet_X_pow`,
  `PaperLib.Polynomial.not_beraha_kahane_weiss_k_one`: benchmark evaluation and sharpness witnesses.
- `PaperLib.Complex.exists_zero_near_of_berahaKahaneWeiss`: eventually every neighborhood of an
  equimodular dominant point `z₀ ∈ D` contains a zero of `∑ k, α k z * (lam k z) ^ n`.
- `PaperLib.Complex.mem_closure_zeros_berahaKahaneWeiss`: `z₀` lies in the closure of the set of
  zeros of `∑ k, α k z * (lam k z) ^ n` (`n ≥ 1`) in `D`.
- `PaperLib.Complex.berahaKahaneWeiss_two_term`: explicit two-term specialization for
  `α₁ z * (lam₁ z) ^ n + α₂ z * (lam₂ z) ^ n`.
- `PaperLib.Complex.berahaKahaneWeiss_three_term_sub_one`: explicit three-term specialization for
  `a z * (Λ₁ z) ^ n + b z * (Λ₂ z) ^ n - 1` when `‖Λ₁ z₀‖ = ‖Λ₂ z₀‖ > 1`.

All results are proved under standard Lean axioms.

## References

- S. Beraha, J. Kahane, and N. J. Weiss, *Limits of zeroes of recursively defined polynomials*,
  Proc. Natl. Acad. Sci. USA **72** (1975), no. 11, 4209.
- S. Beraha, J. Kahane, and N. J. Weiss, *Limits of zeroes of recursively defined families of
  polynomials*, in *Studies in Foundations and Combinatorics*, Adv. Math. Suppl. Stud., Vol. 1,
  Academic Press, 1978, pp. 213–232.
* Bilal Ahmad Rather, *On roots of domination polynomials for friendship and book graphs*,
  arXiv:2604.08998 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial Filter Metric Set
open scoped Polynomial Topology

/-! ### Root limit set of a polynomial sequence -/

/-- The **limit set of roots** of a sequence of complex polynomials `f : ℕ → ℂ[X]`: a point
`z : ℂ` belongs to `rootLimitSet f` if either `z` is a root of `f n` for all sufficiently large `n`
or `z` is an accumulation point (limit point) of the union of the root sets `(f n).rootSet ℂ`. -/
@[expose] def rootLimitSet (f : ℕ → ℂ[X]) : Set ℂ :=
  {z : ℂ | (∀ᶠ n in Filter.atTop, (f n).IsRoot z) ∨
    AccPt z (Filter.principal (⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ)))}

/-- Definitional unfolding of `PaperLib.Polynomial.rootLimitSet`. -/
theorem rootLimitSet_def (f : ℕ → ℂ[X]) :
    rootLimitSet f =
      {z : ℂ | (∀ᶠ n in Filter.atTop, (f n).IsRoot z) ∨
        AccPt z (Filter.principal (⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ)))} :=
  rfl

/-- Membership characterization of `PaperLib.Polynomial.rootLimitSet`. -/
@[grind =]
theorem mem_rootLimitSet_iff {f : ℕ → ℂ[X]} {z : ℂ} :
    z ∈ rootLimitSet f ↔
      (∀ᶠ n in Filter.atTop, (f n).IsRoot z) ∨
        AccPt z (Filter.principal (⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ))) :=
  Iff.rfl

/-- Characterization of `PaperLib.Polynomial.rootLimitSet` via `ClusterPt` on the punctured union
of root sets. -/
theorem mem_rootLimitSet_iff_clusterPt_diff {f : ℕ → ℂ[X]} {z : ℂ} :
    z ∈ rootLimitSet f ↔
      (∀ᶠ n in Filter.atTop, (f n).IsRoot z) ∨
        ClusterPt z (Filter.principal ((⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ)) \ {z})) := by
  rw [mem_rootLimitSet_iff, accPt_principal_iff_clusterPt]

private lemma not_accPt_of_finite {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ¬ AccPt z (Filter.principal s) := by
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    (hs.subset sdiff_subset).isClosed.closure_eq]
  simp

/-- Shifting a polynomial sequence by any finite offset leaves its root limit set unchanged. -/
theorem rootLimitSet_add_right (f : ℕ → ℂ[X]) (N : ℕ) :
    rootLimitSet (fun n ↦ f (n + N)) = rootLimitSet f := by
  ext z
  simp only [mem_rootLimitSet_iff]
  have hev : (∀ᶠ n in Filter.atTop, (f (n + N)).IsRoot z) ↔
      ∀ᶠ n in Filter.atTop, (f n).IsRoot z := by
    simp only [Filter.eventually_atTop]
    exact ⟨fun ⟨M, hM⟩ ↦ ⟨M + N, fun n hn ↦ by
        simpa [Nat.sub_add_cancel (by omega : N ≤ n)] using hM (n - N) (by omega)⟩,
      fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ hM (n + N) (by omega)⟩⟩
  have hunion : (⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ)) =
      (⋃ n ∈ Finset.range N, ((f n).rootSet ℂ : Set ℂ)) ∪
        ⋃ m : ℕ, ((f (m + N)).rootSet ℂ : Set ℂ) := by
    ext w
    simp only [mem_iUnion, mem_union, Finset.mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ if hlt : n < N then Or.inl ⟨n, hlt, hn⟩ else
        Or.inr ⟨n - N, by simpa [Nat.sub_add_cancel (by omega : N ≤ n)] using hn⟩, ?_⟩
    rintro (⟨n, -, hn⟩ | ⟨m, hm⟩); exacts [⟨n, hn⟩, ⟨m + N, hm⟩]
  have hfin : (⋃ n ∈ Finset.range N, ((f n).rootSet ℂ : Set ℂ)).Finite :=
    (Finset.finite_toSet _).biUnion fun n _ ↦ (f n).rootSet_finite ℂ
  rw [hev, hunion, ← sup_principal, accPt_sup]
  exact or_congr_right ⟨Or.inr, fun h ↦ h.resolve_left (not_accPt_of_finite hfin z)⟩

/-- Two polynomial sequences that agree eventually have the same root limit set. -/
theorem rootLimitSet_eq_of_eventually_eq {f g : ℕ → ℂ[X]}
    (hfg : ∀ᶠ n in Filter.atTop, f n = g n) :
    rootLimitSet f = rootLimitSet g := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfg
  have hshift : (fun n ↦ f (n + N)) = fun n ↦ g (n + N) :=
    _root_.funext fun n ↦ hN (n + N) (Nat.le_add_left N n)
  rw [← rootLimitSet_add_right f N, hshift, rootLimitSet_add_right g N]

/-- The root limit set of any polynomial sequence is closed in `ℂ`. -/
theorem isClosed_rootLimitSet (f : ℕ → ℂ[X]) : IsClosed (rootLimitSet f) := by
  by_cases hzero : ∀ᶠ n in Filter.atTop, f n = 0
  · suffices rootLimitSet f = Set.univ from this ▸ isClosed_univ
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl (hzero.mono fun n hn ↦ by simp [hn])⟩
  · have hfreq : ∃ᶠ n in Filter.atTop, f n ≠ 0 := Filter.not_eventually.mp hzero
    rw [← closure_subset_iff_isClosed]
    intro z hzcl; by_contra hznot
    refine hznot (Or.inr (accPt_iff_nhds.mpr fun U hU ↦ ?_))
    obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨w, hwV, hwmem⟩ := mem_closure_iff.mp hzcl V hVopen hzV
    have hwz : w ≠ z := fun h ↦ hznot (h ▸ hwmem)
    rcases mem_rootLimitSet_iff.mp hwmem with hwev | hwacc
    · obtain ⟨n, hfn, hwroot⟩ := (hfreq.and_eventually hwev).exists
      exact ⟨w, ⟨hVU hwV, mem_iUnion.mpr ⟨n, (mem_rootSet_of_ne hfn).mpr (by simpa using hwroot)⟩⟩,
        hwz⟩
    · obtain ⟨y, ⟨⟨hyV, hyz⟩, hyS⟩, -⟩ := (accPt_iff_nhds.mp hwacc) (V \ {z})
        ((hVopen.sdiff isClosed_singleton).mem_nhds ⟨hwV, hwz⟩)
      exact ⟨y, ⟨hVU hyV, hyS⟩, hyz⟩

/-! ### Private analytic and topological helpers -/

private lemma continuous_fun_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {g : ι → ℂ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun w ↦ s.sup' hs fun i ↦ g i w := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun w ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ g i w) =
        fun w ↦ max (g a w) (t.sup' hne fun i ↦ g i w) from
      _root_.funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma eq_of_eval_eq_on_ball {p q : ℂ[X]} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ w ∈ Metric.ball c r, p.eval w = q.eval w) : p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let ι : ℕ → ℂ := fun n ↦ c + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) :=
      _root_.Complex.ofReal_injective (add_left_cancel hmn)
    have := (div_eq_div_iff (by positivity : ((m : ℝ) + 2) ≠ 0)
      (by positivity : ((n : ℝ) + 2) ≠ 0)).mp h2
    exact_mod_cast add_right_cancel (by nlinarith : (m : ℝ) + 2 = (n : ℝ) + 2)
  have hmem : Set.range ι ⊆ ((p - q).rootSet ℂ : Set ℂ) := by
    rintro _ ⟨n, rfl⟩
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    have hball : ι n ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, _root_.Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      exact div_lt_self hr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    rw [mem_rootSet_of_ne hne, coe_aeval_eq_eval, eval_sub, h (ι n) hball, sub_self]
  exact ((p - q).rootSet_finite ℂ).not_infinite ((Set.infinite_range_of_injective hinj).mono hmem)

private def MeetsBallsIn (U V : Set ℂ) : Prop :=
  IsOpen V ∧ ∀ c : ℂ, ∀ δ : ℝ, 0 < δ → Metric.ball c δ ⊆ U → (Metric.ball c δ ∩ V).Nonempty

private lemma meetsBallsIn_univ (U : Set ℂ) : MeetsBallsIn U Set.univ :=
  ⟨isOpen_univ, fun c δ hδ _ ↦ ⟨c, Metric.mem_ball_self (x := c) (ε := δ) hδ, trivial⟩⟩

private lemma MeetsBallsIn.inter {U V₁ V₂ : Set ℂ} (h₁ : MeetsBallsIn U V₁)
    (h₂ : MeetsBallsIn U V₂) : MeetsBallsIn U (V₁ ∩ V₂) := by
  refine ⟨h₁.1.inter h₂.1, fun c δ hδ hsub ↦ ?_⟩
  obtain ⟨x, hxball, hx₁⟩ := h₁.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.inter h₁.1) x ⟨hxball, hx₁⟩
  obtain ⟨y, hyball, hy₂⟩ := h₂.2 x δ' hδ' fun t ht ↦ hsub (hsub' ht).1
  exact ⟨y, (hsub' hyball).1, (hsub' hyball).2, hy₂⟩

private lemma meetsBallsIn_biInter {ι : Type*} (s : Finset ι) {U : Set ℂ} {V : ι → Set ℂ}
    (h : ∀ i ∈ s, MeetsBallsIn U (V i)) : MeetsBallsIn U (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using meetsBallsIn_univ U
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eqOn_of_meetsBallsIn {U V : Set ℂ} (hU : IsOpen U) (hV : MeetsBallsIn U V)
    {f₁ f₂ : ℂ → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (heq : ∀ w ∈ U ∩ V, f₁ w = f₂ w) : ∀ w ∈ U, f₁ w = f₂ w := by
  intro w hw; by_contra hne
  let ε : ℝ := dist (f₁ w) (f₂ w) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  have hev : ∀ᶠ y in 𝓝 w, y ∈ U ∧ dist (f₁ y) (f₁ w) < ε ∧ dist (f₂ y) (f₂ w) < ε :=
    Filter.Eventually.and (hU.mem_nhds hw)
      ((Metric.tendsto_nhds.mp (hf₁.continuousAt (hU.mem_nhds hw)) ε hε).and
        (Metric.tendsto_nhds.mp (hf₂.continuousAt (hU.mem_nhds hw)) ε hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨y, hyball, hyV⟩ := hV.2 w δ hδ fun t ht ↦ (hball (Metric.mem_ball.mp ht)).1
  obtain ⟨hyU, hd₁, hd₂⟩ := hball (Metric.mem_ball.mp hyball)
  have htri : dist (f₁ w) (f₂ w) ≤ dist (f₁ y) (f₁ w) + dist (f₂ y) (f₂ w) := by
    rw [dist_comm (f₁ y) (f₁ w), ← heq y ⟨hyU, hyV⟩]; exact dist_triangle _ _ _
  dsimp only [ε] at hd₁ hd₂; linarith

private lemma meetsBallsIn_eval_ne_zero (U : Set ℂ) {p : ℂ[X]} (hp : p ≠ 0) :
    MeetsBallsIn U {w : ℂ | p.eval w ≠ 0} := by
  refine ⟨isOpen_ne.preimage p.continuous, fun c δ hδ _ ↦ ?_⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine hp (eq_of_eval_eq_on_ball (c := c) (q := 0) hδ fun w hw ↦ by_contra fun hw0 ↦ ?_)
  have hmem : w ∈ Metric.ball c δ ∩ {w : ℂ | p.eval w ≠ 0} := ⟨hw, by simpa using hw0⟩
  rwa [hemp] at hmem

private lemma meetsBallsIn_norm_eval_ne (U : Set ℂ) {p q : ℂ[X]} (hq : q ≠ 0)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → p ≠ _root_.Polynomial.C ω * q) :
    MeetsBallsIn U {w : ℂ | ‖p.eval w‖ ≠ ‖q.eval w‖} := by
  refine ⟨isOpen_compl_iff.mpr (isClosed_eq p.continuous.norm q.continuous.norm), fun c δ hδ _ ↦ ?_⟩
  obtain ⟨c', hc'ball, hc'q⟩ :=
    (meetsBallsIn_eval_ne_zero (Metric.ball c δ) hq).2 c δ hδ Subset.rfl
  obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.inter (isOpen_ne.preimage q.continuous)) c' ⟨hc'ball, hc'q⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have heq_norm : ∀ w ∈ Metric.ball c' δ', ‖p.eval w‖ = ‖q.eval w‖ := fun w hw ↦ by
    by_contra h
    have hmem : w ∈ Metric.ball c δ ∩ {w : ℂ | ‖p.eval w‖ ≠ ‖q.eval w‖} := ⟨(hsub' hw).1, h⟩
    rwa [hemp] at hmem
  let F : ℂ → ℂ := fun w ↦ p.eval w / q.eval w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball c' δ') :=
    p.differentiable.differentiableOn.div q.differentiable.differentiableOn fun w hw ↦ (hsub' hw).2
  have hF_norm : ∀ w ∈ Metric.ball c' δ', ‖F w‖ = 1 := fun w hw ↦ by
    simp [F, heq_norm w hw, norm_ne_zero_iff.mpr (hsub' hw).2]
  have hc'_mem : c' ∈ Metric.ball c' δ' := Metric.mem_ball_self hδ'
  have hF_const : Set.EqOn F (Function.const ℂ (F c')) (Metric.ball c' δ') :=
    _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c' δ').isPreconnected
      Metric.isOpen_ball hF_diff hc'_mem fun w hw ↦ by
        simp [Function.comp_apply, hF_norm w hw, hF_norm c' hc'_mem]
  refine hnondeg (F c') (hF_norm c' hc'_mem)
    (eq_of_eval_eq_on_ball (c := c') (q := _root_.Polynomial.C (F c') * q) hδ' fun w hw ↦ ?_)
  have hFw : p.eval w / q.eval w = F c' := hF_const hw
  rw [← div_mul_cancel₀ (p.eval w) (hsub' hw).2, hFw, eval_mul, eval_C]

private lemma norm_limit_eq_of_unique_dominant {k : ℕ} (α lam : Fin k → ℂ[X]) (w : ℂ)
    {ν : ℕ → ℕ} (hν : Tendsto ν Filter.atTop Filter.atTop) {u : ℕ → ℂ} {L_lim : ℝ}
    (hu : Tendsto (fun m ↦ ‖u m‖) Filter.atTop (𝓝 L_lim))
    (hpow : ∀ m, u m ^ ν m = ∑ l : Fin k, (α l).eval w * ((lam l).eval w) ^ ν m)
    {jstar : Fin k} (hα_ne : (α jstar).eval w ≠ 0) (hlam_pos : 0 < ‖(lam jstar).eval w‖)
    (hdom : ∀ l : Fin k, l ≠ jstar → ‖(lam l).eval w‖ < ‖(lam jstar).eval w‖) :
    L_lim = ‖(lam jstar).eval w‖ := by
  classical
  let L : ℝ := ‖(lam jstar).eval w‖
  have hL_pos : 0 < L := hlam_pos
  have hL_lim_nonneg : 0 ≤ L_lim := ge_of_tendsto' hu fun m ↦ norm_nonneg _
  rcases lt_trichotomy L_lim L with hlt | heq | hgt
  · exfalso
    let μ : ℝ := (L_lim + L) / 2
    have hμ_gt : L_lim < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L := by dsimp [μ]; linarith
    have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
    have hu_le : ∀ᶠ m in Filter.atTop, ‖u m‖ ≤ μ :=
      (hu.eventually (gt_mem_nhds hμ_gt)).mono fun _ hm ↦ hm.le
    have htail_zero : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.univ.erase jstar, ‖(α l).eval w‖ * (‖(lam l).eval w‖ / L) ^ n)
        Filter.atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.erase jstar)]
      exact tendsto_finsetSum (Finset.univ.erase jstar) fun l hl ↦ by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg _) hL_pos.le)
          ((div_lt_one hL_pos).mpr (hdom l (Finset.ne_of_mem_erase hl)))).const_mul ‖(α l).eval w‖
    let a : ℝ := ‖(α jstar).eval w‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
    have htail_small := (htail_zero.comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    have hμL_small := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_nonneg hL_pos.le)
      ((div_lt_one hL_pos).mpr hμ_lt)).comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hu_le.and (htail_small.and hμL_small)).exists
    have hsplit : u m ^ ν m = (α jstar).eval w * ((lam jstar).eval w) ^ ν m +
        ∑ l ∈ Finset.univ.erase jstar, (α l).eval w * ((lam l).eval w) ^ ν m := by
      rw [hpow m, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hLpow_pos : 0 < L ^ ν m := pow_pos hL_pos (ν m)
    dsimp only [Function.comp_apply] at hm₂ hm₃
    have hrem_lt : ‖∑ l ∈ Finset.univ.erase jstar, (α l).eval w * ((lam l).eval w) ^ ν m‖ <
        (a / 2) * L ^ ν m := by
      refine ((norm_sum_le _ _).trans ?_).trans_lt (mul_lt_mul_of_pos_right hm₂ hLpow_pos)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ ↦ le_of_eq (by
        rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hL_pos.ne')])
    have hlow : (a / 2) * L ^ ν m ≤ ‖u m ^ ν m‖ := by
      have htri := norm_sub_norm_le ((α jstar).eval w * ((lam jstar).eval w) ^ ν m)
        (-∑ l ∈ Finset.univ.erase jstar, (α l).eval w * ((lam l).eval w) ^ ν m)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow] at htri
      dsimp [a, L]; linarith
    have hle : a / 2 ≤ (μ / L) ^ ν m := by
      rw [div_pow, le_div_iff₀ hLpow_pos]
      exact hlow.trans ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hm₁ (ν m)))
    dsimp [a, L] at hm₃ hle; linarith
  · exact heq
  · exfalso
    let μ : ℝ := (L + L_lim) / 2
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith
    have hu_ge := (hu.eventually (lt_mem_nhds (by dsimp [μ]; linarith : μ < L_lim))).mono
      fun _ hm ↦ hm.le
    let A : ℝ := 1 + ∑ l : Fin k, ‖(α l).eval w‖
    have hLμ_zero : Tendsto (fun m ↦ A * (L / μ) ^ ν m) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hL_pos.le hμ_pos.le)
        ((div_lt_one hμ_pos).mpr (by dsimp [μ]; linarith))).comp hν).const_mul A
    obtain ⟨m, hm₁, hm₂⟩ := (hu_ge.and (hLμ_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    have hlow : μ ^ ν m ≤ ‖u m ^ ν m‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ hμ_pos.le hm₁ (ν m)
    have hupp : ‖u m ^ ν m‖ ≤ A * L ^ ν m := by
      rw [hpow m]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun l ↦ ‖(α l).eval w‖ * L ^ ν m) fun l _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_pow]
        have hle_L : ‖(lam l).eval w‖ ≤ L :=
          if hlj : l = jstar then hlj ▸ le_rfl else (hdom l hlj).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_L _) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (pow_nonneg hL_pos.le _)
    have hge : 1 ≤ A * (L / μ) ^ ν m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hμ_pos (ν m)), one_mul]
      exact hlow.trans hupp
    linarith [show A * (L / μ) ^ ν m < 1 from hm₂]

/-! ### Forward and backward steps of Beraha–Kahane–Weiss -/

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : ∃ i : Fin k, i ≠ j :=
  if hj : j.val = 0 then
    ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  else ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩

private lemma exists_nhds_strict_dominant {k : ℕ} (hk : 2 ≤ k) (lam : Fin k → ℂ[X]) (z : ℂ)
    {jstar : Fin k} (hstrict : ∀ i : Fin k, i ≠ jstar → ‖(lam i).eval z‖ < ‖(lam jstar).eval z‖) :
    ∃ (θ : ℝ) (r : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < r ∧
      ∀ w ∈ Metric.ball z r, 0 < ‖(lam jstar).eval w‖ ∧
        ∀ i ∈ Finset.univ.erase jstar, ‖(lam i).eval w‖ < θ * ‖(lam jstar).eval w‖ := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_ne_fin hk jstar
  have hM_pos : 0 < ‖(lam jstar).eval z‖ := (norm_nonneg _).trans_lt (hstrict i₀ hi₀)
  have herase_ne : (Finset.univ.erase jstar).Nonempty :=
    ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩⟩
  let m₁ : ℝ := (Finset.univ.erase jstar).sup' herase_ne fun i ↦ ‖(lam i).eval z‖
  have hm₁_lt : m₁ < ‖(lam jstar).eval z‖ :=
    (Finset.sup'_lt_iff herase_ne).mpr fun i hi ↦ hstrict i (Finset.ne_of_mem_erase hi)
  have hm₁_nn : 0 ≤ m₁ := (norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖(lam i).eval z‖) (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩))
  let θ : ℝ := (m₁ / ‖(lam jstar).eval z‖ + 1) / 2
  have hdiv_lt : m₁ / ‖(lam jstar).eval z‖ < 1 := (div_lt_one hM_pos).mpr hm₁_lt
  have hdiv_nn : 0 ≤ m₁ / ‖(lam jstar).eval z‖ := div_nonneg hm₁_nn hM_pos.le
  have hev_lam0 : ∀ᶠ w in 𝓝 z, 0 < ‖(lam jstar).eval w‖ :=
    ((lam jstar).continuous.norm.continuousAt).eventually (lt_mem_nhds hM_pos)
  have hev_dom : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.univ.erase jstar,
      ‖(lam i).eval w‖ < θ * ‖(lam jstar).eval w‖ := by
    rw [Finset.eventually_all]; intro i hi
    have hz_lt : ‖(lam i).eval z‖ < θ * ‖(lam jstar).eval z‖ :=
      (Finset.le_sup' (fun l ↦ ‖(lam l).eval z‖) hi).trans_lt
        ((div_lt_iff₀ hM_pos).mp (by dsimp [θ]; linarith))
    exact (lam i).continuous.norm.continuousAt.eventually_lt
      (((lam jstar).continuous.norm.const_mul θ).continuousAt) hz_lt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hev_lam0.and hev_dom)
  exact ⟨θ, r, by dsimp [θ]; linarith, by dsimp [θ]; linarith, hr,
    fun w hw ↦ hball (Metric.mem_ball.mp hw)⟩

private lemma bkw_forward {k : ℕ} (hk : 2 ≤ k) (α lam : Fin k → ℂ[X]) (z : ℂ)
    (hnot : ¬ ((∃ i j : Fin k, i ≠ j ∧ ‖(lam i).eval z‖ = ‖(lam j).eval z‖ ∧
        ∀ l : Fin k, ‖(lam l).eval z‖ ≤ ‖(lam i).eval z‖) ∨
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖(lam i).eval z‖ < ‖(lam j).eval z‖) ∧
        (α j).IsRoot z))) :
    z ∉ rootLimitSet (fun n ↦ ∑ j : Fin k, α j * lam j ^ n) := by
  classical
  obtain ⟨jstar, -, hjmax⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin k ↦ ‖(lam l).eval z‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : ∀ i : Fin k, i ≠ jstar → ‖(lam i).eval z‖ < ‖(lam jstar).eval z‖ := fun i hij ↦
    (lt_or_eq_of_le (hjmax i (Finset.mem_univ i))).resolve_right fun heq ↦
      hnot (Or.inl ⟨i, jstar, hij, heq,
        fun l ↦ (hjmax l (Finset.mem_univ l)).trans_eq heq.symm⟩)
  have hα_ne : (α jstar).eval z ≠ 0 := fun hroot ↦ hnot (Or.inr ⟨jstar, hstrict, hroot⟩)
  obtain ⟨θ, r₁, hθ_pos, hθ_lt, hr₁, hdom_ball⟩ := exists_nhds_strict_dominant hk lam z hstrict
  let c : ℝ := ‖(α jstar).eval z‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hα_ne)
  let A : ℝ := 1 + ∑ i : Fin k, ‖(α i).eval z‖
  have hA_pos : 0 < A := by
    have : 0 ≤ ∑ i : Fin k, ‖(α i).eval z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [A]; linarith
  have hev_α0 : ∀ᶠ w in 𝓝 z, c < ‖(α jstar).eval w‖ :=
    ((α jstar).continuous.norm.continuousAt).eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hα_ne)))
  have hev_A : ∀ᶠ w in 𝓝 z, ∀ i : Fin k, ‖(α i).eval w‖ < A := by
    rw [eventually_all]; intro i
    have hle : ‖(α i).eval z‖ ≤ ∑ l : Fin k, ‖(α l).eval z‖ :=
      Finset.single_le_sum (f := fun l ↦ ‖(α l).eval z‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    exact ((α i).continuous.norm.continuousAt).eventually (gt_mem_nhds (by dsimp [A]; linarith))
  obtain ⟨r₂, hr₂, hα_ball⟩ := Metric.eventually_nhds_iff.mp (hev_α0.and hev_A)
  let r : ℝ := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hpow_zero : Tendsto (fun n : ℕ ↦ (k : ℝ) * A * θ ^ n) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).const_mul ((k : ℝ) * A)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hc_pos))
  let f : ℕ → ℂ[X] := fun n ↦ ∑ j : Fin k, α j * lam j ^ n
  have hne_zero : ∀ n ≥ N₀, ∀ w ∈ Metric.ball z r, (f n).eval w ≠ 0 := fun n hn w hw ↦ by
    obtain ⟨hlamw, hdomw⟩ := hdom_ball w (Metric.ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨hαw, hAw⟩ := hα_ball ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))
    have hsplit : (f n).eval w = (α jstar).eval w * ((lam jstar).eval w) ^ n +
        ∑ i ∈ Finset.univ.erase jstar, (α i).eval w * ((lam i).eval w) ^ n := by
      dsimp only [f]; rw [eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
      simp only [eval_mul, eval_pow]
    have hrem : ‖∑ i ∈ Finset.univ.erase jstar, (α i).eval w * ((lam i).eval w) ^ n‖ ≤
        (k : ℝ) * A * θ ^ n * ‖(lam jstar).eval w‖ ^ n := calc
      ‖∑ i ∈ Finset.univ.erase jstar, (α i).eval w * ((lam i).eval w) ^ n‖
          ≤ ∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w‖ * ‖(lam i).eval w‖ ^ n :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ _i ∈ Finset.univ.erase jstar, A * (θ * ‖(lam jstar).eval w‖) ^ n :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul (hAw i).le
              (pow_le_pow_left₀ (norm_nonneg _) (hdomw i hi).le n)
              (pow_nonneg (norm_nonneg _) n) hA_pos.le
      _ ≤ (k : ℝ) * (A * (θ * ‖(lam jstar).eval w‖) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase jstar)).trans_eq (Fintype.card_fin k)
      _ = (k : ℝ) * A * θ ^ n * ‖(lam jstar).eval w‖ ^ n := by rw [mul_pow]; ring
    have hpow_pos : 0 < ‖(lam jstar).eval w‖ ^ n := pow_pos hlamw n
    have hlt_main : ‖∑ i ∈ Finset.univ.erase jstar, (α i).eval w * ((lam i).eval w) ^ n‖ <
        ‖(α jstar).eval w * ((lam jstar).eval w) ^ n‖ :=
      hrem.trans_lt ((mul_lt_mul_of_pos_right (hN₀ n hn) hpow_pos).trans
        ((mul_lt_mul_of_pos_right hαw hpow_pos).trans_eq (by rw [norm_mul, norm_pow])))
    intro heval0; rw [hsplit] at heval0
    exact hlt_main.ne (by rw [eq_neg_of_add_eq_zero_left heval0, norm_neg])
  rw [← rootLimitSet_add_right f N₀, mem_rootLimitSet_iff]
  rintro (hev | hacc)
  · obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp hev
    exact hne_zero (m + N₀) (Nat.le_add_left N₀ m) z (Metric.mem_ball_self hr)
      (by simpa using hm m le_rfl)
  · obtain ⟨w, ⟨hwball, hwS⟩, -⟩ :=
      (accPt_iff_nhds.mp hacc) (Metric.ball z r) (Metric.ball_mem_nhds z hr)
    obtain ⟨m, hmroot⟩ := mem_iUnion.mp hwS
    exact hne_zero (m + N₀) (Nat.le_add_left N₀ m) w hwball
      (by simpa using aeval_eq_zero_of_mem_rootSet hmroot)

private lemma extract_zero_free_ball_of_not_mem_rootLimitSet {f : ℕ → ℂ[X]} {z : ℂ}
    (hz : z ∉ rootLimitSet f) :
    ∃ (ψ : ℕ → ℕ) (r₀ : ℝ), StrictMono ψ ∧ (∀ m, 1 ≤ ψ m) ∧ 0 < r₀ ∧
      ∀ m, ∀ w ∈ Metric.ball z r₀, (f (ψ m)).eval w ≠ 0 := by
  rw [mem_rootLimitSet_iff, not_or] at hz
  obtain ⟨hnot_ev, hnot_acc⟩ := hz
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_ne⟩ :=
    extraction_of_frequently_atTop (Filter.not_eventually.mp hnot_ev)
  let ψ : ℕ → ℕ := fun m ↦ ψ₀ (m + 1)
  have hnot_cl : z ∉ closure ((⋃ n : ℕ, ((f n).rootSet ℂ : Set ℂ)) \ {z}) := by
    rwa [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at hnot_acc
  obtain ⟨r₀, hr₀, hdisj⟩ :=
    Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hnot_cl)
  refine ⟨ψ, r₀, fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1),
    fun m ↦ (Nat.le_add_left 1 m).trans (hψ₀_mono.id_le (m + 1)), hr₀, fun m w hw hw0 ↦ ?_⟩
  have hψ_z : (f (ψ m)).eval z ≠ 0 := hψ₀_ne (m + 1)
  have hf_ne : f (ψ m) ≠ 0 := fun h0 ↦ hψ_z (by simp [h0])
  by_cases hwz : w = z
  · exact hψ_z (hwz ▸ hw0)
  · exact hdisj hw (subset_closure
      ⟨mem_iUnion.mpr ⟨ψ m, (mem_rootSet_of_ne hf_ne).mpr (by simpa using hw0)⟩, hwz⟩)

private lemma bkw_backward_case_two {k : ℕ} (hk : 2 ≤ k) (α lam : Fin k → ℂ[X])
    (hα : ∀ j, α j ≠ 0) (z : ℂ) {ψ : ℕ → ℕ} {r₀ : ℝ}
    (hψ_mono : StrictMono ψ) (hr₀ : 0 < r₀)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀,
      (∑ j : Fin k, α j * lam j ^ ψ m).eval w ≠ 0)
    {jstar : Fin k} (hstrict : ∀ i : Fin k, i ≠ jstar → ‖(lam i).eval z‖ < ‖(lam jstar).eval z‖)
    (hroot : (α jstar).IsRoot z) : False := by
  classical
  have hα_punct : ∀ᶠ w in 𝓝[≠] z, (α jstar).eval w ≠ 0 := by
    rcases ((α jstar).differentiable.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with
      hev0 | hpunct
    · exfalso
      obtain ⟨δ, hδ, hball0⟩ := Metric.eventually_nhds_iff.mp hev0
      exact hα jstar (eq_of_eval_eq_on_ball hδ fun w hw ↦ by
        simpa using hball0 (Metric.mem_ball.mp hw))
    · exact hpunct
  obtain ⟨r₁, hr₁, hα_ne_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hα_punct)
  obtain ⟨θ, r₂, hθ_pos, hθ_lt, hr₂, hdom_ball⟩ := exists_nhds_strict_dominant hk lam z hstrict
  let r : ℝ := min r₀ (min r₁ r₂) / 2
  have hmin_pos : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_lt₀ : r < r₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hr_lt₁ : r < r₁ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < r₂ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsphere_ne : (Metric.sphere z r).Nonempty := ⟨z + (r : ℂ), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, _root_.Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere z r).exists_isMinOn hsphere_ne
    (f := fun w ↦ ‖(α jstar).eval w‖) (α jstar).continuous.norm.continuousOn
  let δ : ℝ := ‖(α jstar).eval w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hα_ne_ball
    ((Metric.mem_sphere.mp hw_min_mem).trans_lt hr_lt₁) (ne_of_mem_sphere hw_min_mem hr_pos.ne'))
  obtain ⟨w_max, -, hw_max⟩ := (isCompact_sphere z r).exists_isMaxOn hsphere_ne
    (f := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w‖)
    (continuous_finsetSum (Finset.univ.erase jstar) fun i _ ↦ (α i).continuous.norm).continuousOn
  let A : ℝ := 1 + ∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w_max‖
  have hpow_zero : Tendsto (fun m ↦ A * θ ^ ψ m) Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp
      hψ_mono.tendsto_atTop).const_mul A
  obtain ⟨m, hm⟩ := (hpow_zero.eventually (gt_mem_nhds hδ_pos)).exists
  let F : ℂ → ℂ := fun w ↦ (α jstar).eval w
  let Gm : ℂ → ℂ := fun w ↦
    ∑ i ∈ Finset.univ.erase jstar, (α i).eval w * ((lam i).eval w / (lam jstar).eval w) ^ ψ m
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall z r) :=
    ((α jstar).differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hGm_an : AnalyticOnNhd ℂ Gm (Metric.closedBall z r) :=
    ((DifferentiableOn.fun_sum fun i _ ↦ (α i).differentiable.differentiableOn.mul
      (((lam i).differentiable.differentiableOn.div (lam jstar).differentiable.differentiableOn
        fun w hw ↦ norm_pos_iff.mp (hdom_ball w hw).1).pow (ψ m))).analyticOnNhd
      Metric.isOpen_ball).mono (Metric.closedBall_subset_ball hr_lt₂)
  have hsphere_lt : ∀ w ∈ Metric.sphere z r, ‖Gm w‖ < ‖F w‖ := fun w hw ↦ by
    obtain ⟨hlamw_pos, hdomw⟩ :=
      hdom_ball w (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hw).trans_lt hr_lt₂))
    have hsum_le : ∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w‖ ≤ A := by
      have := (hw_max hw).out; dsimp [A]; linarith
    calc ‖Gm w‖ ≤ ∑ i ∈ Finset.univ.erase jstar,
          ‖(α i).eval w‖ * ‖(lam i).eval w / (lam jstar).eval w‖ ^ ψ m :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w‖ * θ ^ ψ m :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (by rw [norm_div, div_le_iff₀ hlamw_pos]; exact (hdomw i hi).le) _)
              (norm_nonneg _)
      _ = (∑ i ∈ Finset.univ.erase jstar, ‖(α i).eval w‖) * θ ^ ψ m := (Finset.sum_mul _ _ _).symm
      _ ≤ A * θ ^ ψ m := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hθ_pos.le _)
      _ < δ := hm
      _ ≤ ‖F w‖ := hw_min hw
  obtain ⟨w, hw_ball, hw_add⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hF_an hGm_an hsphere_lt).mp
    ⟨z, Metric.mem_ball_self hr_pos, hroot⟩
  have hlamw_ne : (lam jstar).eval w ≠ 0 :=
    norm_pos_iff.mp (hdom_ball w (Metric.ball_subset_ball hr_lt₂.le hw_ball)).1
  have heval_eq : (∑ j : Fin k, α j * lam j ^ ψ m).eval w =
      (F w + Gm w) * ((lam jstar).eval w) ^ ψ m := by
    rw [eval_finsetSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    simp only [F, Gm, eval_mul, eval_pow]
    rw [add_mul, Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlamw_ne)]
  exact hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw_ball)
    (by rw [heval_eq, hw_add, zero_mul])

private lemma exists_montel_root_limit {k : ℕ} (α lam : Fin k → ℂ[X]) (z : ℂ) {r : ℝ}
    (hr_pos : 0 < r) {ψ : ℕ → ℕ} (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r, (∑ j : Fin k, α j * lam j ^ ψ m).eval w ≠ 0) :
    ∃ (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ) (g : ℂ → ℂ),
      (∀ m, Set.EqOn (fun w ↦ G m w ^ ψ m)
        (fun w ↦ (∑ j : Fin k, α j * lam j ^ ψ m).eval w) (Metric.ball z r)) ∧
      StrictMono φ ∧ DifferentiableOn ℂ g (Metric.ball z r) ∧
      TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g Filter.atTop (Metric.ball z r) := by
  let U : Set ℂ := Metric.ball z r
  let f : ℕ → ℂ[X] := fun n ↦ ∑ j : Fin k, α j * lam j ^ n
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U :=
      (convex_ball z r).contractibleSpace ⟨z, Metric.mem_ball_self hr_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have hroot_exists : ∀ m : ℕ, ∃ gm : ℂ → ℂ,
      DifferentiableOn ℂ gm U ∧ Set.EqOn (fun w ↦ gm w ^ ψ m) (fun w ↦ (f (ψ m)).eval w) U :=
    fun m ↦ TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball
      (f (ψ m)).differentiable.differentiableOn
      (fun ⟨w, hw, hw0⟩ ↦ hzero_free m w hw hw0) (by have := hψ_ge m; omega)
  choose G hG_diff hG_pow using hroot_exists
  obtain ⟨wα, -, hwα_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖(α l).eval w‖)
    (continuous_finsetSum Finset.univ fun l _ ↦ (α l).continuous.norm).continuousOn
  obtain ⟨wlam, -, hwlam_max⟩ := (isCompact_closedBall z r).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖(lam l).eval w‖)
    (continuous_finsetSum Finset.univ fun l _ ↦ (lam l).continuous.norm).continuousOn
  let Cα : ℝ := 1 + ∑ l : Fin k, ‖(α l).eval wα‖
  let Clam : ℝ := 1 + ∑ l : Fin k, ‖(lam l).eval wlam‖
  have hCα_ge : 1 ≤ Cα := by
    have : 0 ≤ ∑ l : Fin k, ‖(α l).eval wα‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Cα]; linarith
  have hClam_ge : 1 ≤ Clam := by
    have : 0 ≤ ∑ l : Fin k, ‖(lam l).eval wlam‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Clam]; linarith
  let B : ℝ := Cα * Clam
  have hB_nn : 0 ≤ B := mul_nonneg (zero_le_one.trans hCα_ge) (zero_le_one.trans hClam_ge)
  have hG_bound : ∀ m : ℕ, ∀ w ∈ U, ‖G m w‖ ≤ B := fun m w hw ↦ by
    have hw_cl : w ∈ Metric.closedBall z r := Metric.ball_subset_closedBall hw
    have hsum_α : ∑ l : Fin k, ‖(α l).eval w‖ ≤ Cα := by
      have := (hwα_max hw_cl).out; dsimp [Cα]; linarith
    have h_each_lam : ∀ l : Fin k, ‖(lam l).eval w‖ ≤ Clam := fun l ↦ by
      have h1 := Finset.single_le_sum (f := fun i ↦ ‖(lam i).eval w‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
      have h2 := (hwlam_max hw_cl).out; dsimp [Clam]; linarith
    have hClam_nn : 0 ≤ Clam := zero_le_one.trans hClam_ge
    have hpow_le : ‖G m w‖ ^ ψ m ≤ B ^ ψ m := by
      rw [← norm_pow, show G m w ^ ψ m = (f (ψ m)).eval w from hG_pow m hw]
      calc ‖(f (ψ m)).eval w‖ = ‖∑ l : Fin k, (α l).eval w * ((lam l).eval w) ^ ψ m‖ := by
            dsimp only [f]; rw [eval_finsetSum]; simp only [eval_mul, eval_pow]
        _ ≤ ∑ l : Fin k, ‖(α l).eval w‖ * ‖(lam l).eval w‖ ^ ψ m :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ l : Fin k, ‖(α l).eval w‖ * Clam ^ ψ m :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (h_each_lam l) _) (norm_nonneg _)
        _ = (∑ l : Fin k, ‖(α l).eval w‖) * Clam ^ ψ m := (Finset.sum_mul _ _ _).symm
        _ ≤ Cα * Clam ^ ψ m := mul_le_mul_of_nonneg_right hsum_α (pow_nonneg hClam_nn _)
        _ ≤ Cα ^ ψ m * Clam ^ ψ m := mul_le_mul_of_nonneg_right
            (by simpa using pow_le_pow_right₀ hCα_ge (hψ_ge m)) (pow_nonneg hClam_nn _)
        _ = B ^ ψ m := by rw [← mul_pow]
    exact le_of_pow_le_pow_left₀ (by have := hψ_ge m; omega) hB_nn hpow_le
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_conv⟩ := TauCeti.montel Metric.isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bound)
  exact ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩

private lemma bkw_backward_case_one {k : ℕ} (α lam : Fin k → ℂ[X])
    (hα : ∀ j, α j ≠ 0) (hlam : ∀ j, lam j ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → lam i ≠ _root_.Polynomial.C ω * lam j)
    (z : ℂ) {ψ : ℕ → ℕ} {r₀ : ℝ}
    (hψ_mono : StrictMono ψ) (hψ_ge : ∀ m, 1 ≤ ψ m) (hr₀ : 0 < r₀)
    (hzero_free : ∀ m, ∀ w ∈ Metric.ball z r₀,
      (∑ j : Fin k, α j * lam j ^ ψ m).eval w ≠ 0)
    {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀) (heq₀ : ‖(lam i₀).eval z‖ = ‖(lam j₀).eval z‖)
    (hmax₀ : ∀ l : Fin k, ‖(lam l).eval z‖ ≤ ‖(lam i₀).eval z‖) : False := by
  classical
  let M : ℝ := ‖(lam i₀).eval z‖
  rcases eq_or_lt_of_le (norm_nonneg ((lam i₀).eval z)) with hM0 | hM_pos
  · have hall0 : ∀ l : Fin k, (lam l).eval z = 0 := fun l ↦
      norm_eq_zero.mp (le_antisymm ((hmax₀ l).trans_eq hM0.symm) (norm_nonneg _))
    exact hzero_free 0 z (Metric.mem_ball_self hr₀)
      (by rw [eval_finsetSum]; simp [hall0, zero_pow (by have := hψ_ge 0; omega : ψ 0 ≠ 0)])
  · let S : Finset (Fin k) := Finset.univ.filter fun l ↦ ‖(lam l).eval z‖ = M
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₀.symm⟩
    have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let m_sub : ℝ :=
      Finset.univ.sup' huniv_ne fun l ↦ if l ∈ S then (0 : ℝ) else ‖(lam l).eval z‖
    have hm_sub_nn : 0 ≤ m_sub := by
      simpa [hi₀S] using Finset.le_sup'
        (fun l ↦ if l ∈ S then (0 : ℝ) else ‖(lam l).eval z‖) (Finset.mem_univ i₀)
    have hm_sub_lt : m_sub < M := (Finset.sup'_lt_iff huniv_ne).mpr fun l _ ↦ by
      by_cases hlS : l ∈ S
      · simp only [hlS, ↓reduceIte]; exact hM_pos
      · simp only [hlS, ↓reduceIte]
        exact lt_of_le_of_ne (hmax₀ l) fun h ↦ hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    let M' : ℝ := (m_sub + M) / 2
    let M₁ : ℝ := (M' + M) / 2
    have hM₁_gt : M' < M₁ := by dsimp [M₁, M']; linarith
    have hM₁_pos : 0 < M₁ := by dsimp [M₁, M']; linarith
    have hev_S : ∀ᶠ w in 𝓝 z, ∀ l ∈ S, M₁ < ‖(lam l).eval w‖ := by
      rw [Finset.eventually_all]
      intro l hl
      exact ((lam l).continuous.norm.continuousAt).eventually (lt_mem_nhds (by
        change M₁ < ‖(lam l).eval z‖; rw [(Finset.mem_filter.mp hl).2]; dsimp [M₁, M']; linarith))
    have hev_Sc : ∀ᶠ w in 𝓝 z, ∀ l ∉ S, ‖(lam l).eval w‖ < M' := by
      have : ∀ᶠ w in 𝓝 z, ∀ l ∈ Sᶜ, ‖(lam l).eval w‖ < M' := by
        rw [Finset.eventually_all]
        refine fun l hl ↦ ((lam l).continuous.norm.continuousAt).eventually (gt_mem_nhds ?_)
        have hle : ‖(lam l).eval z‖ ≤ m_sub := by
          simpa [Finset.mem_compl.mp hl] using Finset.le_sup'
            (fun i ↦ if i ∈ S then (0 : ℝ) else ‖(lam i).eval z‖) (Finset.mem_univ l)
        dsimp [M']; linarith
      exact this.mono fun w hw l hl ↦ hw l (Finset.mem_compl.mpr hl)
    obtain ⟨r₁, hr₁, hsep_ball⟩ := Metric.eventually_nhds_iff.mp (hev_S.and hev_Sc)
    let r : ℝ := min r₀ r₁ / 2
    have hr_pos : 0 < r := half_pos (lt_min hr₀ hr₁)
    have hr_lt₀ : r < r₀ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_left _ _)
    have hr_lt₁ : r < r₁ := (half_lt_self (lt_min hr₀ hr₁)).trans_le (min_le_right _ _)
    let U : Set ℂ := Metric.ball z r
    have hz_U : z ∈ U := Metric.mem_ball_self hr_pos
    have hS_lower : ∀ l ∈ S, ∀ w ∈ U, M₁ < ‖(lam l).eval w‖ := fun l hl w hw ↦
      (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).1 l hl
    have hSc_upper : ∀ l ∉ S, ∀ w ∈ U, ‖(lam l).eval w‖ < M' := fun l hl w hw ↦
      (hsep_ball ((Metric.mem_ball.mp hw).trans hr_lt₁)).2 l hl
    obtain ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩ := exists_montel_root_limit α lam z hr_pos
      hψ_ge fun m w hw ↦ hzero_free m w (Metric.ball_subset_ball hr_lt₀.le hw)
    let allPairs : Finset (Fin k × Fin k) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    let D : Set ℂ :=
      (⋂ l ∈ (Finset.univ : Finset (Fin k)), {w : ℂ | (α l).eval w ≠ 0}) ∩
        ⋂ p ∈ allPairs, {w : ℂ | ‖(lam p.1).eval w‖ ≠ ‖(lam p.2).eval w‖}
    have hD_meets : MeetsBallsIn U D :=
      (meetsBallsIn_biInter Finset.univ fun l _ ↦ meetsBallsIn_eval_ne_zero U (hα l)).inter
        (meetsBallsIn_biInter allPairs fun p hp ↦
          meetsBallsIn_norm_eval_ne U (hlam p.2) (hnondeg p.1 p.2 (Finset.mem_filter.mp hp).2))
    let Φ : ℂ → ℝ := fun w ↦ S.sup' hSne fun l ↦ ‖(lam l).eval w‖
    have hg_eq_on_D : ∀ w ∈ U ∩ D, ‖g w‖ = Φ w := by
      intro w ⟨hwU, hwD_α, hwD_pair⟩
      obtain ⟨jstar, hjstarS, hjstar_max⟩ :=
        Finset.exists_max_image S (fun l ↦ ‖(lam l).eval w‖) hSne
      have hΦw : Φ w = ‖(lam jstar).eval w‖ :=
        le_antisymm ((Finset.sup'_le_iff hSne _).mpr hjstar_max)
          (Finset.le_sup' (fun l ↦ ‖(lam l).eval w‖) hjstarS)
      rw [hΦw]
      have hdom_w : ∀ l : Fin k, l ≠ jstar → ‖(lam l).eval w‖ < ‖(lam jstar).eval w‖ := by
        intro l hlj
        by_cases hlS : l ∈ S
        · exact lt_of_le_of_ne (hjstar_max l hlS) ((mem_iInter₂.mp hwD_pair) (l, jstar)
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              hlj⟩))
        · exact (hSc_upper l hlS w hwU).trans (hM₁_gt.trans (hS_lower jstar hjstarS w hwU))
      have hpow_w : ∀ m, G (φ m) w ^ ψ (φ m) =
          ∑ l : Fin k, (α l).eval w * ((lam l).eval w) ^ ψ (φ m) := fun m ↦ by
        rw [show G (φ m) w ^ ψ (φ m) = (∑ j : Fin k, α j * lam j ^ ψ (φ m)).eval w from
          hG_pow (φ m) hwU, eval_finsetSum]; simp only [eval_mul, eval_pow]
      exact norm_limit_eq_of_unique_dominant α lam w (hψ_mono.comp hφ_mono).tendsto_atTop
        (hg_conv.tendsto_at hwU).norm hpow_w ((mem_iInter₂.mp hwD_α) jstar (Finset.mem_univ _))
        (hM₁_pos.trans (hS_lower jstar hjstarS w hwU)) hdom_w
    have hg_eq_Φ : ∀ w ∈ U, ‖g w‖ = Φ w :=
      eqOn_of_meetsBallsIn Metric.isOpen_ball hD_meets hg_diff.continuousOn.norm
        (continuous_fun_sup' hSne fun l _ ↦ (lam l).continuous.norm).continuousOn hg_eq_on_D
    have hg_ne_zero : ∀ w ∈ U, g w ≠ 0 := fun w hw ↦ norm_pos_iff.mp <| by
      rw [hg_eq_Φ w hw]
      exact (hM₁_pos.trans (hS_lower i₀ hi₀S w hw)).trans_le
        (Finset.le_sup' (fun l ↦ ‖(lam l).eval w‖) hi₀S)
    have hΦ_z : Φ z = M := le_antisymm
      ((Finset.sup'_le_iff hSne _).mpr fun l hl ↦ ((Finset.mem_filter.mp hl).2).le)
      ((Finset.le_sup' (fun l ↦ ‖(lam l).eval z‖) hi₀S).trans_eq' rfl)
    have hconst_of_mem : ∀ l ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w ∈ U, (lam l).eval w = c * g w := by
      intro l hlS
      let q : ℂ → ℂ := fun w ↦ (lam l).eval w / g w
      have hq_z : ‖q z‖ = 1 := by
        rw [norm_div, (Finset.mem_filter.mp hlS).2, hg_eq_Φ z hz_U, hΦ_z, div_self hM_pos.ne']
      have hq_eq : Set.EqOn q (Function.const ℂ (q z)) U :=
        _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z r).isPreconnected
          Metric.isOpen_ball ((lam l).differentiable.differentiableOn.div hg_diff hg_ne_zero)
          hz_U fun w hw ↦ by
            change ‖q w‖ ≤ ‖q z‖
            rw [hq_z, norm_div, div_le_one (norm_pos_iff.mpr (hg_ne_zero w hw)), hg_eq_Φ w hw]
            exact Finset.le_sup' (fun i ↦ ‖(lam i).eval w‖) hlS
      refine ⟨q z, hq_z, fun w hw ↦ ?_⟩
      rw [← div_mul_cancel₀ ((lam l).eval w) (hg_ne_zero w hw), ← show q w = q z from hq_eq hw]
    obtain ⟨c₁, hc₁_norm, hc₁_eq⟩ := hconst_of_mem i₀ hi₀S
    obtain ⟨c₂, hc₂_norm, hc₂_eq⟩ := hconst_of_mem j₀ hj₀S
    have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂_norm]; exact one_ne_zero)
    exact hnondeg i₀ j₀ hij₀ (c₁ / c₂) (by rw [norm_div, hc₁_norm, hc₂_norm, div_one])
      (eq_of_eval_eq_on_ball hr_pos fun w hw ↦ by
        rw [hc₁_eq w hw, eval_mul, eval_C, hc₂_eq w hw, ← mul_assoc, div_mul_cancel₀ _ hc₂_ne])

/-! ### Main polynomial theorem and sharpness witnesses -/

/-- **Beraha–Kahane–Weiss theorem.** Let `k ≥ 2`, let `α, lam : Fin k → ℂ[X]` be families of
non-zero complex polynomials, and suppose that no two distinct base polynomials `lam i` and `lam j`
are related by a unimodular constant factor (`lam i ≠ C ω * lam j` for all `i ≠ j` and `‖ω‖ = 1`).
Then a complex number `z` belongs to the root limit set of `fun n ↦ ∑ j, α j * lam j ^ n` if and
only if either:
1. at least two distinct indices `i ≠ j` attain the maximum modulus `‖(lam i).eval z‖ =
   ‖(lam j).eval z‖ = max_l ‖(lam l).eval z‖`, or
2. a unique index `j` strictly dominates all other moduli `‖(lam i).eval z‖ < ‖(lam j).eval z‖` and
   `(α j).IsRoot z`. -/
theorem beraha_kahane_weiss {k : ℕ} (hk : 2 ≤ k) (α lam : Fin k → ℂ[X])
    (hα : ∀ j, α j ≠ 0) (hlam : ∀ j, lam j ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → lam i ≠ _root_.Polynomial.C ω * lam j)
    (z : ℂ) :
    z ∈ rootLimitSet (fun n ↦ ∑ j : Fin k, α j * lam j ^ n) ↔
      (∃ i j : Fin k, i ≠ j ∧ ‖(lam i).eval z‖ = ‖(lam j).eval z‖ ∧
        ∀ l : Fin k, ‖(lam l).eval z‖ ≤ ‖(lam i).eval z‖) ∨
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖(lam i).eval z‖ < ‖(lam j).eval z‖) ∧
        (α j).IsRoot z) := by
  constructor
  · intro hz; by_contra hnot; exact bkw_forward hk α lam z hnot hz
  · intro hrhs; by_contra hznot
    obtain ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, hzero_free⟩ :=
      extract_zero_free_ball_of_not_mem_rootLimitSet hznot
    rcases hrhs with ⟨i₀, j₀, hij₀, heq₀, hmax₀⟩ | ⟨jstar, hstrict, hroot⟩
    · exact bkw_backward_case_one α lam hα hlam hnondeg z hψ_mono hψ_ge hr₀ hzero_free
        hij₀ heq₀ hmax₀
    · exact bkw_backward_case_two hk α lam hα z hψ_mono hr₀ hzero_free hstrict hroot

/-- The root limit set of `1 + X ^ n` is the unit circle `{z : ℂ | ‖z‖ = 1}`. -/
theorem rootLimitSet_one_add_X_pow :
    rootLimitSet (fun n ↦ 1 + (_root_.Polynomial.X : ℂ[X]) ^ n) = {z : ℂ | ‖z‖ = 1} := by
  let α : Fin 2 → ℂ[X] := ![1, 1]
  let lam : Fin 2 → ℂ[X] := ![1, _root_.Polynomial.X]
  have hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → lam i ≠ _root_.Polynomial.C ω * lam j := by
    intro i j hij ω hω heq
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    fin_cases i <;> fin_cases j <;> first
      | exact hij rfl
      | (have hdeg := congrArg _root_.Polynomial.natDegree heq
         simp [lam, _root_.Polynomial.natDegree_C_mul hω_ne] at hdeg)
  rw [show (fun n ↦ 1 + (_root_.Polynomial.X : ℂ[X]) ^ n) = fun n ↦ ∑ j : Fin 2, α j * lam j ^ n
      from _root_.funext fun _ ↦ by simp [Fin.sum_univ_two, α, lam]]
  ext z
  rw [beraha_kahane_weiss (by omega) α lam (fun j ↦ by fin_cases j <;> simp [α])
    (fun j ↦ by fin_cases j <;> simp [lam, _root_.Polynomial.X_ne_zero]) hnondeg z,
    Set.mem_ofPred_eq]
  refine ⟨?_, fun hz ↦
    Or.inl ⟨0, 1, by decide, by simp [lam, hz], fun l ↦ by fin_cases l <;> simp [lam, hz]⟩⟩
  rintro (⟨i, j, hij, heq, -⟩ | ⟨j, -, hroot⟩)
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simpa [lam] using heq.symm | simpa [lam] using heq
  · fin_cases j <;> simp [α] at hroot

/-- The alternating constant sequence `1 + (-1) ^ n` has empty root limit set. -/
theorem rootLimitSet_one_add_neg_one_pow :
    rootLimitSet (fun n ↦ 1 + (-1 : ℂ[X]) ^ n) = ∅ := by
  ext z
  simp only [mem_rootLimitSet_iff, mem_empty_iff_false, iff_false, not_or]
  refine ⟨fun hev ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have h := hN (2 * N) (by omega)
    simp [IsRoot.def, pow_mul] at h
  · have hunion : (⋃ n : ℕ, ((1 + (-1 : ℂ[X]) ^ n).rootSet ℂ : Set ℂ)) = ∅ := by
      ext w
      simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro n hmem
      have heval : (1 + (-1 : ℂ[X]) ^ n).eval w = 0 := by
        simpa using aeval_eq_zero_of_mem_rootSet hmem
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · simp [pow_mul] at heval
      · exact ne_zero_of_mem_rootSet hmem (by rw [pow_add, pow_mul]; ring)
    rw [hunion]
    exact not_accPt_of_finite Set.finite_empty z

/-- **Necessity of the non-degeneracy hypothesis in Beraha–Kahane–Weiss.** For `α = ![1, 1]` and
`lam = ![1, -1]`, both `α j` and `lam j` are non-zero and condition (i) holds at `z = 0` (`‖1‖ =
‖-1‖ = 1`), yet `rootLimitSet (fun n ↦ ∑ j, α j * lam j ^ n) = ∅` because `lam 0 = C (-1) * lam 1`.
-/
theorem not_beraha_kahane_weiss_without_nondeg :
    (∀ j : Fin 2, (![1, 1] : Fin 2 → ℂ[X]) j ≠ 0) ∧
      (∀ j : Fin 2, (![1, -1] : Fin 2 → ℂ[X]) j ≠ 0) ∧
      (∃ i j : Fin 2, i ≠ j ∧
        ‖(![1, -1] i : ℂ[X]).eval (0 : ℂ)‖ = ‖(![1, -1] j : ℂ[X]).eval (0 : ℂ)‖ ∧
        ∀ l : Fin 2,
          ‖(![1, -1] l : ℂ[X]).eval (0 : ℂ)‖ ≤ ‖(![1, -1] i : ℂ[X]).eval (0 : ℂ)‖) ∧
      rootLimitSet (fun n ↦ ∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ[X]) j *
        (![1, -1] : Fin 2 → ℂ[X]) j ^ n) = ∅ := by
  refine ⟨fun j ↦ by fin_cases j <;> simp, fun j ↦ by fin_cases j <;> simp,
    ⟨0, 1, by decide, by simp, fun l ↦ by fin_cases l <;> simp⟩, ?_⟩
  rw [show (fun n ↦ ∑ j : Fin 2, (![1, 1] : Fin 2 → ℂ[X]) j * (![1, -1] : Fin 2 → ℂ[X]) j ^ n) =
      fun n ↦ 1 + (-1 : ℂ[X]) ^ n from _root_.funext fun _ ↦ by simp [Fin.sum_univ_two],
    rootLimitSet_one_add_neg_one_pow]

/-- The root limit set of `X ^ n` is the singleton `{0}`. -/
theorem rootLimitSet_X_pow :
    rootLimitSet (fun n ↦ (_root_.Polynomial.X : ℂ[X]) ^ n) = {0} := by
  ext z
  simp only [mem_rootLimitSet_iff, mem_singleton_iff]
  have hsub : (⋃ n : ℕ, (((_root_.Polynomial.X : ℂ[X]) ^ n).rootSet ℂ : Set ℂ)) ⊆ {0} := by
    intro w hw; obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact by_contra fun hw0 ↦ pow_ne_zero n hw0 (by simpa using aeval_eq_zero_of_mem_rootSet hn)
  refine ⟨?_, fun h ↦ h ▸ Or.inl (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)⟩
  · rintro (hev | hacc)
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact by_contra fun hz0 ↦ pow_ne_zero (N + 1) hz0
        (by simpa [IsRoot.def] using hN (N + 1) (Nat.le_add_right N 1))
    · exact False.elim
        (not_accPt_of_finite (Set.Finite.subset (Set.finite_singleton 0) hsub) z hacc)
  · simp [IsRoot.def, zero_pow (by omega : n ≠ 0)]

/-- **Necessity of `2 ≤ k` in Beraha–Kahane–Weiss.** For `k = 1`, `α = ![1]`, and `lam = ![X]`,
the origin `0` belongs to `rootLimitSet (fun n ↦ X ^ n)` even though neither condition (i) nor
condition (ii) of `beraha_kahane_weiss` holds at `0`. -/
theorem not_beraha_kahane_weiss_k_one :
    (0 : ℂ) ∈ rootLimitSet (fun n ↦ (_root_.Polynomial.X : ℂ[X]) ^ n) ∧
      (0 : ℂ) ∈ rootLimitSet (fun n ↦ ∑ j : Fin 1, (![1] : Fin 1 → ℂ[X]) j *
        (![_root_.Polynomial.X] : Fin 1 → ℂ[X]) j ^ n) ∧
      ¬ ((∃ i j : Fin 1, i ≠ j ∧
          ‖(![_root_.Polynomial.X] i : ℂ[X]).eval (0 : ℂ)‖ =
            ‖(![_root_.Polynomial.X] j : ℂ[X]).eval (0 : ℂ)‖ ∧
          ∀ l : Fin 1, ‖(![_root_.Polynomial.X] l : ℂ[X]).eval (0 : ℂ)‖ ≤
            ‖(![_root_.Polynomial.X] i : ℂ[X]).eval (0 : ℂ)‖) ∨
        (∃ j : Fin 1,
          (∀ i : Fin 1, i ≠ j →
            ‖(![_root_.Polynomial.X] i : ℂ[X]).eval (0 : ℂ)‖ <
              ‖(![_root_.Polynomial.X] j : ℂ[X]).eval (0 : ℂ)‖) ∧
          (![1] j : ℂ[X]).IsRoot (0 : ℂ))) := by
  have h0 : (0 : ℂ) ∈ rootLimitSet (fun n ↦ (_root_.Polynomial.X : ℂ[X]) ^ n) := by
    rw [rootLimitSet_X_pow]; exact rfl
  have hsum : (fun n ↦ ∑ j : Fin 1, (![1] : Fin 1 → ℂ[X]) j *
      (![_root_.Polynomial.X] : Fin 1 → ℂ[X]) j ^ n) =
      fun n ↦ (_root_.Polynomial.X : ℂ[X]) ^ n :=
    _root_.funext fun _ ↦ by simp
  refine ⟨h0, hsum ▸ h0, ?_⟩
  rintro (⟨i, j, hij, -⟩ | ⟨j, -, hroot⟩)
  · exact hij (Subsingleton.elim i j)
  · fin_cases j; simp at hroot

end PaperLib.Polynomial

namespace PaperLib.Complex

open _root_.Complex
open scoped Topology BigOperators

/-! ### Analytic exponential-sum Beraha–Kahane–Weiss theorem -/

private lemma finite_zeros_on_compact {U K : Set ℂ} {f : ℂ → ℂ} (hU_conn : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hne : ∃ z ∈ U, f z ≠ 0) (hK : IsCompact K) (hKU : K ⊆ U) :
    ({z ∈ K | f z = 0}).Finite := by
  set Z : Set ℂ := {z ∈ K | f z = 0}
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hZ_compact : IsCompact Z := by
    rw [show Z = ((↑) : K → ℂ) '' {x : K | f x = 0} by ext z; simp [Z, and_comm]]
    exact (isClosed_singleton.preimage (hf.continuousOn.mono hKU).domRestrict).isCompact.image
      continuous_subtypeVal
  have : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_compact
  have : DiscreteTopology Z := by
    rw [discreteTopology_iff_singleton_mem_nhds]; rintro ⟨z, hzK, _⟩
    have hnot_freq : ¬ (∃ᶠ w in 𝓝[≠] z, f w = 0) := fun hfreq ↦ by
      rcases hne with ⟨w, hwU, hfw⟩
      exact hfw (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn (hKU hzK) hfreq hwU)
    rw [Filter.not_frequently, eventually_nhdsWithin_iff] at hnot_freq
    rw [nhds_induced, Filter.mem_comap]
    refine ⟨{w | w ≠ z → f w ≠ 0}, hnot_freq, fun ⟨w, _, hfw⟩ hw ↦ ?_⟩
    by_contra hne_wz; exact hw (fun h ↦ hne_wz (Subtype.ext h)) hfw
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp (isCompact_univ (X := Z)).finite_of_discrete)

private lemma infinite_unitCircle_inter_ball {w : ℂ} (hw : ‖w‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.sphere (0 : ℂ) 1 ∩ Metric.ball w δ).Infinite := by
  rcases Metric.eventually_nhds_iff.mp ((by fun_prop : ContinuousAt
    (fun t : ℝ ↦ w * exp ((t : ℂ) * I)) 0).eventually (show Metric.ball w δ ∈
      𝓝 (w * exp ((0 : ℝ) * I)) by simpa using Metric.ball_mem_nhds w hδ)) with ⟨η₀, hη₀_pos, hη₀⟩
  set η : ℝ := min η₀ (2 * Real.pi)
  have hinj : Set.InjOn (fun t : ℝ ↦ w * exp ((t : ℂ) * I)) (Set.Ioo (0 : ℝ) η) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rcases exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (fun h0 ↦ by rw [h0, norm_zero] at hw; norm_num at hw) heq) with ⟨m, hm⟩
    have hreal : (t₁ - t₂ : ℝ) = (m : ℝ) * (2 * Real.pi) :=
      ofReal_injective (mul_right_cancel₀ I_ne_zero (by push_cast; linear_combination hm))
    have hlt : |t₁ - t₂| < 2 * Real.pi := by
      have : η ≤ 2 * Real.pi := min_le_right _ _
      rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    have hm_zero : m = 0 := by
      by_contra hm_ne
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have : 2 * Real.pi ≤ |t₁ - t₂| := by
        rw [hreal, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    rw [hm_zero, Int.cast_zero, zero_mul] at hreal; linarith
  refine ((Set.Ioo_infinite (lt_min hη₀_pos (by positivity))).image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨by simp [hw, norm_exp_ofReal_mul_I], hη₀ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)

private lemma norm_one_add_pow_sub_one_ge {n : ℕ} (hn : 1 ≤ n) {u : ℂ}
    (hu : (n : ℝ) * ‖u‖ ≤ 1 / 3) : (3 / 4 : ℝ) * ((n : ℝ) * ‖u‖) ≤ ‖(1 + u) ^ n - 1‖ := by
  set t : ℝ := (n : ℝ) * ‖u‖
  have ht_nonneg : 0 ≤ t := by positivity
  have htail_eq : (1 + u) ^ n - 1 - (n : ℂ) * u =
      ∑ k ∈ Finset.Ico 2 (n + 1), (n.choose k : ℂ) * u ^ k := by
    have hbinom : (1 + u) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * u ^ k := by
      rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hbinom, hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.choose_one_right,
      pow_one]; ring
  have hterm_le : ∀ k ∈ Finset.Ico 2 (n + 1),
      ‖(n.choose k : ℂ) * u ^ k‖ ≤ (1 / 2 : ℝ) * t ^ k := fun k hk ↦ by
    have hchoose_nat : 2 * n.choose k ≤ n ^ k := calc
      2 * n.choose k ≤ k.factorial * n.choose k :=
        Nat.mul_le_mul_right _ (by simpa using Nat.factorial_le (Finset.mem_Ico.mp hk).1)
      _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      _ ≤ n ^ k := Nat.descFactorial_le_pow n k
    have hchoose_real : (n.choose k : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ k := by
      have : (2 : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hchoose_nat
      linarith
    calc ‖(n.choose k : ℂ) * u ^ k‖
        = (n.choose k : ℝ) * ‖u‖ ^ k := by rw [norm_mul, norm_natCast, norm_pow]
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ k) * ‖u‖ ^ k := by gcongr
      _ = (1 / 2 : ℝ) * t ^ k := by rw [mul_assoc, ← mul_pow]
  have hsum_shift : ∑ k ∈ Finset.Ico 2 (n + 1), (1 / 2 : ℝ) * t ^ k =
      (1 / 2 : ℝ) * t ^ 2 * ∑ j ∈ Finset.range (n - 1), t ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 2)
      (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 2, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega, by omega⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Ico] at hk; conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
        ring)
  have h1mt : 0 < 1 - t := by linarith
  have hgeom : ∑ j ∈ Finset.range (n - 1), t ^ j ≤ 1 / (1 - t) := by
    rw [geom_sum_eq (by linarith : t ≠ 1),
      show (t ^ (n - 1) - 1) / (t - 1) = (1 - t ^ (n - 1)) / (1 - t) by
        rw [← neg_sub 1 (t ^ (n - 1)), ← neg_sub 1 t, neg_div_neg_eq]]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ht_nonneg (n - 1)]) h1mt.le
  have htail_bound : ‖(1 + u) ^ n - 1 - (n : ℂ) * u‖ ≤ (1 / 4 : ℝ) * t := calc
    ‖(1 + u) ^ n - 1 - (n : ℂ) * u‖
      ≤ ∑ k ∈ Finset.Ico 2 (n + 1), (1 / 2 : ℝ) * t ^ k :=
        htail_eq ▸ (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
    _ = (1 / 2 : ℝ) * t ^ 2 * ∑ j ∈ Finset.range (n - 1), t ^ j := hsum_shift
    _ ≤ (1 / 2 : ℝ) * t ^ 2 * (1 / (1 - t)) := by gcongr
    _ ≤ (1 / 4 : ℝ) * t := by rw [mul_one_div, div_le_iff₀ h1mt]; nlinarith
  have htri := norm_add_le ((1 + u) ^ n - 1) (-((1 + u) ^ n - 1 - (n : ℂ) * u))
  have heq : ((1 + u) ^ n - 1) + -((1 + u) ^ n - 1 - (n : ℂ) * u) = (n : ℂ) * u := by ring
  rw [heq, norm_neg, norm_mul, norm_natCast] at htri; linarith

private lemma exists_nth_root_tendsto {c₀ w₀ : ℂ} (hc₀ : c₀ ≠ 0) (hw₀ : ‖w₀‖ = 1) :
    ∃ w : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → (w n) ^ n = c₀) ∧ Filter.Tendsto w Filter.atTop (𝓝 w₀) := by
  let k : ℕ → ℤ := fun n ↦ round (((n : ℝ) * w₀.arg - c₀.arg) / (2 * Real.pi))
  let a : ℕ → ℝ := fun n ↦ Real.log ‖c₀‖ / (n : ℝ)
  let θ : ℕ → ℝ := fun n ↦ (c₀.arg + 2 * Real.pi * (k n : ℝ)) / (n : ℝ)
  let w : ℕ → ℂ := fun n ↦ exp ((a n : ℂ) + (θ n : ℂ) * I)
  refine ⟨w, fun n hn ↦ ?_, ?_⟩
  · have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (exp ((a n : ℂ) + (θ n : ℂ) * I)) ^ n = c₀
    rw [← exp_natCast_mul, show (n : ℂ) * ((a n : ℂ) + (θ n : ℂ) * I) =
        ((Real.log ‖c₀‖ : ℂ) + (c₀.arg : ℂ) * I) + (k n : ℂ) * (2 * ↑Real.pi * I) by
      simp only [a, θ, ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat, ofReal_intCast,
        ofReal_natCast]; field_simp [hn_neC]; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add, ← ofReal_exp,
      Real.exp_log (norm_pos_iff.mpr hc₀), norm_mul_exp_arg_mul_I]
  · have hθ_lim : Filter.Tendsto θ Filter.atTop (𝓝 w₀.arg) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      rcases (Metric.tendsto_atTop.mp (tendsto_const_nhds.div_atTop
        tendsto_natCast_atTop_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (n : ℝ))
          Filter.atTop (𝓝 0))) ε hε with ⟨N, hN⟩
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := le_trans (le_max_right N 1) hn; positivity
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hmul : |((n : ℝ) * w₀.arg - c₀.arg) - 2 * Real.pi * (k n : ℝ)| ≤ Real.pi := by
        rw [← show (((n : ℝ) * w₀.arg - c₀.arg) / (2 * Real.pi) - (k n : ℝ)) *
            (2 * Real.pi) = ((n : ℝ) * w₀.arg - c₀.arg) - 2 * Real.pi * (k n : ℝ) by
          field_simp [hpi_pos.ne'], abs_mul, abs_of_pos hpi_pos]
        linarith [mul_le_mul_of_nonneg_right (abs_sub_round
          (((n : ℝ) * w₀.arg - c₀.arg) / (2 * Real.pi))) hpi_pos.le]
      have h1 : |θ n - w₀.arg| ≤ Real.pi / (n : ℝ) := by
        rw [show θ n - w₀.arg =
            -(((n : ℝ) * w₀.arg - c₀.arg) - 2 * Real.pi * (k n : ℝ)) / (n : ℝ) by
          simp only [θ]; field_simp [hn_pos.ne']; ring, abs_div, abs_neg, abs_of_pos hn_pos]
        exact div_le_div_of_nonneg_right hmul hn_pos.le
      have h2 := hN n (le_trans (le_max_left N 1) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      rw [Real.dist_eq]; linarith
    have hw_lim : Filter.Tendsto w Filter.atTop (𝓝 (exp ((0 : ℂ) + (w₀.arg : ℂ) * I))) :=
      continuous_exp.continuousAt.tendsto.comp (((continuous_ofReal.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Filter.Tendsto a Filter.atTop (𝓝 0))).add (((continuous_ofReal.tendsto w₀.arg).comp
            hθ_lim).mul (tendsto_const_nhds (x := I))))
    have hw₀_eq : exp ((0 : ℂ) + (w₀.arg : ℂ) * I) = w₀ := by
      have h := norm_mul_exp_arg_mul_I w₀
      rwa [hw₀, ofReal_one, one_mul, ← zero_add ((w₀.arg : ℂ) * I)] at h
    rwa [hw₀_eq] at hw_lim

private lemma exists_good_equimodular_point {ι : Type*} [Finite ι]
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {α lam : ι → ℂ → ℂ} (hα : ∀ k, AnalyticOnNhd ℂ (α k) D)
    (hlam : ∀ k, AnalyticOnNhd ℂ (lam k) D) {i j : ι}
    (hαi : ∃ z ∈ D, α i z ≠ 0) (hαj : ∃ z ∈ D, α j z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, lam i z ≠ c * lam j z) ∧ (∃ z ∈ D, lam j z ≠ c * lam i z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖lam i z₀‖ = ‖lam j z₀‖)
    (hdom : ∀ k, k ≠ i → k ≠ j → ‖lam k z₀‖ < ‖lam i z₀‖)
    (hli_ne : lam i z₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r ρ : ℝ) (z₁ : ℂ),
      0 < r ∧ 0 ≤ ρ ∧ ρ < 1 ∧ Metric.closedBall z₀ r ⊆ D ∧
      Metric.closedBall z₀ r ⊆ Metric.ball z₀ ε ∧
      (∀ z ∈ Metric.closedBall z₀ r, lam i z ≠ 0 ∧ lam j z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall z₀ r, ∀ k, k ≠ i → k ≠ j → ‖lam k z‖ ≤ ρ * ‖lam j z‖) ∧
      z₁ ∈ Metric.ball z₀ (r / 2) ∧ ‖lam i z₁ / lam j z₁‖ = 1 ∧
      α i z₁ ≠ 0 ∧ α j z₁ ≠ 0 ∧ deriv (fun z ↦ lam i z / lam j z) z₁ ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  have hlj_ne : lam j z₀ ≠ 0 := fun h0 ↦ hli_ne (norm_eq_zero.mp (by rw [heq, h0, norm_zero]))
  have hlj_pos : 0 < ‖lam j z₀‖ := norm_pos_iff.mpr hlj_ne
  set S : Finset ι := Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j)
  obtain ⟨ρ, hρ_nonneg, hρ_lt, hρ_dom⟩ :
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k ∈ S, ‖lam k z₀‖ / ‖lam j z₀‖ < ρ := by
    by_cases hS : S.Nonempty
    · set m : ℝ := S.sup' hS (fun k ↦ ‖lam k z₀‖ / ‖lam j z₀‖)
      have hm_nonneg : 0 ≤ m := by
        rcases hS with ⟨k₀, hk₀⟩
        exact le_trans (by positivity) (Finset.le_sup' (fun k ↦ ‖lam k z₀‖ / ‖lam j z₀‖) hk₀)
      have hm_lt : m < 1 := (Finset.sup'_lt_iff hS).mpr fun k hk ↦ by
        rw [div_lt_one hlj_pos, ← heq]
        exact hdom k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
      exact ⟨(m + 1) / 2, by linarith, by linarith, fun k hk ↦ by
        linarith [Finset.le_sup' (fun k ↦ ‖lam k z₀‖ / ‖lam j z₀‖) hk]⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      exact ⟨1 / 2, by norm_num, by norm_num, fun k hk ↦ by simp [hS] at hk⟩
  have hev_dom : ∀ᶠ z in 𝓝 z₀, z ∈ D ∧ z ∈ Metric.ball z₀ ε ∧ lam i z ≠ 0 ∧ lam j z ≠ 0 ∧
      ∀ k ∈ S, ‖lam k z‖ < ρ * ‖lam j z‖ := by
    have h5 : ∀ᶠ z in 𝓝 z₀, ∀ k ∈ S, ‖lam k z‖ < ρ * ‖lam j z‖ := by
      rw [Finset.eventually_all]; intro k hk
      have hlt0 : ‖lam k z₀‖ < ρ * ‖lam j z₀‖ := (div_lt_iff₀ hlj_pos).mp (hρ_dom k hk)
      have hcont : ContinuousAt (fun z ↦ ρ * ‖lam j z‖ - ‖lam k z‖) z₀ :=
        (continuousAt_const.mul (hlam j z₀ hz₀).continuousAt.norm).sub
          (hlam k z₀ hz₀).continuousAt.norm
      filter_upwards [hcont.eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith))] with z hz
      exact sub_pos.mp hz
    filter_upwards [hD_open.mem_nhds hz₀, Metric.ball_mem_nhds z₀ hε,
      (hlam i z₀ hz₀).continuousAt.eventually_ne hli_ne,
      (hlam j z₀ hz₀).continuousAt.eventually_ne hlj_ne, h5] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  rcases Metric.eventually_nhds_iff.mp hev_dom with ⟨δ, hδ_pos, hδ⟩
  let r : ℝ := δ / 2; have hr_pos : 0 < r := by positivity
  have hcb_δ : Metric.closedBall z₀ r ⊆ Metric.ball z₀ δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ_pos)
  have hcb_D : Metric.closedBall z₀ r ⊆ D := fun z hz ↦ (hδ (hcb_δ hz)).1
  have hcb_ne : ∀ z ∈ Metric.closedBall z₀ r, lam i z ≠ 0 ∧ lam j z ≠ 0 := fun z hz ↦
    ⟨(hδ (hcb_δ hz)).2.2.1, (hδ (hcb_δ hz)).2.2.2.1⟩
  set h : ℂ → ℂ := fun z ↦ lam i z / lam j z
  have hh_on : AnalyticOnNhd ℂ h (Metric.closedBall z₀ r) :=
    ((hlam i).mono hcb_D).div ((hlam j).mono hcb_D) (fun z hz ↦ (hcb_ne z hz).2)
  have hh_ball : AnalyticOnNhd ℂ h (Metric.ball z₀ r) := hh_on.mono Metric.ball_subset_closedBall
  have hh_not_const : ¬ (∀ᶠ z in 𝓝 z₀, h z = h z₀) := fun hconst ↦ by
    have heq_ev : lam i =ᶠ[𝓝 z₀] (fun z ↦ h z₀ * lam j z) := by
      filter_upwards [hconst, Metric.ball_mem_nhds z₀ hr_pos] with z hz hzB
      rw [← hz, div_mul_cancel₀ _ (hcb_ne z (Metric.ball_subset_closedBall hzB)).2]
    rcases (hnp (h z₀)).1 with ⟨z, hzD, hne⟩
    exact hne ((hlam i).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul (hlam j))
      hD_conn.isPreconnected hz₀ heq_ev hzD)
  have hderiv_ne_zero : ∃ z ∈ Metric.ball z₀ r, deriv h z ≠ 0 := by
    by_contra hall; push Not at hall; apply hh_not_const
    filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      hh_ball.differentiableOn hall hz (Metric.mem_ball_self hr_pos)
  have himg_nhds : h '' Metric.ball z₀ (r / 2) ∈ 𝓝 (h z₀) :=
    ((hh_on z₀ (Metric.mem_closedBall_self hr_pos.le)).eventually_constant_or_nhds_le_map_nhds
      |>.resolve_left hh_not_const) (Filter.mem_map.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds z₀ (by positivity : 0 < r / 2)) (Set.subset_preimage_image h _)))
  rcases Metric.mem_nhds_iff.mp himg_nhds with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  have hK_ball : Metric.closedBall z₀ (r / 2) ⊆ Metric.ball z₀ r :=
    Metric.closedBall_subset_ball (half_lt_self hr_pos)
  have hK_D : Metric.closedBall z₀ (r / 2) ⊆ D :=
    hK_ball.trans (Metric.ball_subset_closedBall.trans hcb_D)
  set Z : Set ℂ :=
    {z ∈ Metric.closedBall z₀ (r / 2) | α i z = 0 ∨ α j z = 0 ∨ deriv h z = 0}
  have hZ_fin : Z.Finite := by
    rw [show Z = {z ∈ Metric.closedBall z₀ (r / 2) | α i z = 0} ∪
        ({z ∈ Metric.closedBall z₀ (r / 2) | α j z = 0} ∪
         {z ∈ Metric.closedBall z₀ (r / 2) | deriv h z = 0}) by
      ext z; simp only [Z, Set.mem_union, Set.mem_ofPred_eq]; tauto]
    exact (finite_zeros_on_compact hD_conn.isPreconnected (hα i) hαi
      (isCompact_closedBall z₀ (r / 2)) hK_D).union
      ((finite_zeros_on_compact hD_conn.isPreconnected (hα j) hαj
        (isCompact_closedBall z₀ (r / 2)) hK_D).union
        (finite_zeros_on_compact (convex_ball z₀ r).isPreconnected hh_ball.deriv
          hderiv_ne_zero (isCompact_closedBall z₀ (r / 2)) hK_ball))
  rcases ((infinite_unitCircle_inter_ball (by simp only [h, norm_div, heq, div_self hlj_pos.ne'] :
    ‖h z₀‖ = 1) hδ₁_pos).sdiff (hZ_fin.image h)).nonempty with
    ⟨w₀, ⟨hw₀_sphere, hw₀_ball⟩, hw₀_not_img⟩
  rcases hδ₁_sub hw₀_ball with ⟨z₁, hz₁_ball, hz₁_eq⟩
  have hz₁_not_Z : z₁ ∉ Z := fun hz₁Z ↦ hw₀_not_img ⟨z₁, hz₁Z, hz₁_eq⟩
  have hz₁_cb : z₁ ∈ Metric.closedBall z₀ (r / 2) := Metric.ball_subset_closedBall hz₁_ball
  exact ⟨r, ρ, z₁, hr_pos, hρ_nonneg, hρ_lt, hcb_D, fun z hz ↦ (hδ (hcb_δ hz)).2.1, hcb_ne,
    fun z hz k hki hkj ↦ ((hδ (hcb_δ hz)).2.2.2.2 k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hkj⟩)).le,
    hz₁_ball, by change ‖h z₁‖ = 1; rw [hz₁_eq]; simpa [Metric.mem_sphere] using hw₀_sphere,
    fun h0 ↦ hz₁_not_Z ⟨hz₁_cb, Or.inl h0⟩, fun h0 ↦ hz₁_not_Z ⟨hz₁_cb, Or.inr (Or.inl h0)⟩,
    fun h0 ↦ hz₁_not_Z ⟨hz₁_cb, Or.inr (Or.inr h0)⟩⟩

/-- **Beraha–Kahane–Weiss theorem (local existence of zeros).** Let `D ⊆ ℂ` be a connected open
set and let `α k, lam k : ℂ → ℂ` (`k : ι`, `ι` finite) be analytic on `D`. Suppose `i ≠ j` have
non-identically-zero coefficients `α i, α j`, bases `lam i, lam j` that are not constant scalar
multiples of one another on `D`, and at `z₀ ∈ D` satisfy `‖lam i z₀‖ = ‖lam j z₀‖` while
`‖lam k z₀‖ < ‖lam i z₀‖` for all `k ∉ {i, j}`. Then for every `ε > 0`, for all sufficiently
large `n`, the exponential sum `∑ k, α k z * (lam k z) ^ n` vanishes at some point
`z ∈ D ∩ Metric.ball z₀ ε`. -/
theorem exists_zero_near_of_berahaKahaneWeiss {ι : Type*} [Fintype ι]
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {α lam : ι → ℂ → ℂ} (hα : ∀ k, AnalyticOnNhd ℂ (α k) D)
    (hlam : ∀ k, AnalyticOnNhd ℂ (lam k) D) {i j : ι} (hij : i ≠ j)
    (hαi : ∃ z ∈ D, α i z ≠ 0) (hαj : ∃ z ∈ D, α j z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, lam i z ≠ c * lam j z) ∧ (∃ z ∈ D, lam j z ≠ c * lam i z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖lam i z₀‖ = ‖lam j z₀‖)
    (hdom : ∀ k, k ≠ i → k ≠ j → ‖lam k z₀‖ < ‖lam i z₀‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ z ∈ D ∩ Metric.ball z₀ ε, ∑ k : ι, α k z * (lam k z) ^ n = 0 := by
  classical
  by_cases hli0 : lam i z₀ = 0
  · have hlj0 : lam j z₀ = 0 := norm_eq_zero.mp (by rw [← heq, hli0, norm_zero])
    have hall0 : ∀ k : ι, lam k z₀ = 0 := fun k ↦ by
      by_cases hki : k = i
      · exact hki ▸ hli0
      · by_cases hkj : k = j
        · exact hkj ▸ hlj0
        · exfalso; have hlt := hdom k hki hkj; rw [hli0, norm_zero] at hlt
          exact (norm_nonneg _).not_gt hlt
    exact Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ⟨z₀, ⟨hz₀, Metric.mem_ball_self hε⟩,
      Finset.sum_eq_zero fun k _ ↦ by rw [hall0 k, zero_pow (by omega), mul_zero]⟩⟩
  · obtain ⟨r, ρ, z₁, hr_pos, hρ_nonneg, hρ_lt, hcb_D, hcb_ε, hcb_ne, hcb_dom,
        hz₁_ball, hnorm_z₁, hαi_z₁, hαj_z₁, hderiv_z₁⟩ :=
      exists_good_equimodular_point hD_open hD_conn hα hlam hαi hαj hnp hz₀ heq hdom hli0 hε
    set h : ℂ → ℂ := fun z ↦ lam i z / lam j z
    set w₀ : ℂ := h z₁
    have hz₁_r : z₁ ∈ Metric.ball z₀ r := Metric.ball_subset_ball (half_lt_self hr_pos).le hz₁_ball
    have hz₁_cb : z₁ ∈ Metric.closedBall z₀ r := Metric.ball_subset_closedBall hz₁_r
    have hh_at : AnalyticAt ℂ h z₁ :=
      (((hlam i).mono hcb_D).div ((hlam j).mono hcb_D) (fun z hz ↦ (hcb_ne z hz).2)) z₁ hz₁_cb
    set φ : ℂ → ℂ := hh_at.hasStrictDerivAt.localInverse h (deriv h z₁) z₁ hderiv_z₁
    have hφ_at : AnalyticAt ℂ φ w₀ := hh_at.analyticAt_localInverse hderiv_z₁
    have hφ_w₀ : φ w₀ = z₁ :=
      (hh_at.hasStrictDerivAt.eventually_left_inverse hderiv_z₁).self_of_nhds
    have hφ_ev : ∀ᶠ w in 𝓝 w₀,
        AnalyticAt ℂ φ w ∧ φ w ∈ Metric.ball z₀ r ∧ h (φ w) = w ∧ α i (φ w) ≠ 0 := by
      have hαi_at : ContinuousAt (α i) (φ w₀) := by
        rw [hφ_w₀]; exact (hα i z₁ (hcb_D hz₁_cb)).continuousAt
      filter_upwards [hφ_at.eventually_analyticAt,
        hφ_at.continuousAt.eventually (by rw [hφ_w₀]; exact Metric.isOpen_ball.mem_nhds hz₁_r),
        hh_at.hasStrictDerivAt.eventually_right_inverse hderiv_z₁,
        (hαi_at.comp hφ_at.continuousAt).eventually_ne
          (by simp only [Function.comp_apply, hφ_w₀]; exact hαi_z₁)] with w h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    rcases Metric.eventually_nhds_iff.mp hφ_ev with ⟨η, hη_pos, hη⟩
    have hφ_cb : ∀ w ∈ Metric.ball w₀ η, φ w ∈ Metric.closedBall z₀ r := fun w hw ↦
      Metric.ball_subset_closedBall (hη hw).2.1
    set S : Finset ι := Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j)
    set c : ℂ → ℂ := fun w ↦ α j (φ w) / α i (φ w)
    set β : ι → ℂ → ℂ := fun k w ↦ α k (φ w) / α i (φ w)
    set ψ : ι → ℂ → ℂ := fun k w ↦ lam k (φ w) / lam j (φ w)
    have hα_comp : ∀ k, AnalyticOnNhd ℂ (fun w ↦ α k (φ w)) (Metric.ball w₀ η) := fun k w hw ↦
      (hα k (φ w) (hcb_D (hφ_cb w hw))).comp (hη hw).1
    have hc_on : AnalyticOnNhd ℂ c (Metric.ball w₀ η) :=
      (hα_comp j).div (hα_comp i) (fun w hw ↦ (hη hw).2.2.2)
    have hβ_on : ∀ k, AnalyticOnNhd ℂ (β k) (Metric.ball w₀ η) := fun k ↦
      (hα_comp k).div (hα_comp i) (fun w hw ↦ (hη hw).2.2.2)
    have hψ_on : ∀ k, AnalyticOnNhd ℂ (ψ k) (Metric.ball w₀ η) := fun k ↦
      AnalyticOnNhd.div (fun w hw ↦ (hlam k (φ w) (hcb_D (hφ_cb w hw))).comp (hη hw).1)
        (fun w hw ↦ (hlam j (φ w) (hcb_D (hφ_cb w hw))).comp (hη hw).1)
        (fun w hw ↦ (hcb_ne (φ w) (hφ_cb w hw)).2)
    let η₁ : ℝ := η / 2; have hη₁_pos : 0 < η₁ := by positivity
    have hcb₁_sub : Metric.closedBall w₀ η₁ ⊆ Metric.ball w₀ η :=
      Metric.closedBall_subset_ball (half_lt_self hη_pos)
    obtain ⟨B, hB_nonneg, hB_bound⟩ :
        ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ Metric.closedBall w₀ η₁, ∀ k ∈ S, ‖β k w‖ ≤ B := by
      have hbound_each : ∀ k : ι, ∃ Mk : ℝ, 0 ≤ Mk ∧
          ∀ w ∈ Metric.closedBall w₀ η₁, ‖β k w‖ ≤ Mk := fun k ↦ by
        obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall w₀ η₁).exists_isMaxOn
          (Metric.nonempty_closedBall.mpr hη₁_pos.le) ((hβ_on k).mono hcb₁_sub).continuousOn.norm
        exact ⟨‖β k wM‖, norm_nonneg _, fun w hw ↦ hwM hw⟩
      choose M hM_nonneg hM using hbound_each
      exact ⟨∑ k : ι, M k, Finset.sum_nonneg fun k _ ↦ hM_nonneg k, fun w hw k _ ↦
        (hM k w hw).trans (Finset.single_le_sum (fun m _ ↦ hM_nonneg m) (Finset.mem_univ k))⟩
    set c₀ : ℂ := -c w₀
    have hc₀_ne : c₀ ≠ 0 := by
      simp only [c₀, c, neg_ne_zero, hφ_w₀]; exact div_ne_zero hαj_z₁ hαi_z₁
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
    obtain ⟨wn, hwn_pow, hwn_lim⟩ := exists_nth_root_tendsto hc₀_ne hnorm_z₁
    have hev_c : ∀ᶠ w in 𝓝 w₀, ‖c w - c w₀‖ < (3 / 40 : ℝ) * ‖c₀‖ :=
      (((hc_on w₀ (Metric.mem_ball_self hη_pos)).continuousAt.sub
        continuousAt_const).norm).eventually (Iio_mem_nhds (by
          change ‖c w₀ - c w₀‖ < (3 / 40 : ℝ) * ‖c₀‖; rw [sub_self, norm_zero]; positivity))
    rcases Metric.eventually_nhds_iff.mp hev_c with ⟨δc₀, hδc₀_pos, hδc₀⟩
    set δc : ℝ := min δc₀ η₁
    have hδc_pos : 0 < δc := lt_min hδc₀_pos hη₁_pos
    set rn : ℕ → ℝ := fun n ↦ 1 / (4 * (n : ℝ))
    have htail_lim : Filter.Tendsto (fun n : ℕ ↦ (S.card : ℝ) * B * ρ ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul
        ((S.card : ℝ) * B)
    filter_upwards [Filter.eventually_ge_atTop 1,
      hwn_lim.eventually (Metric.ball_mem_nhds w₀ (half_pos hδc_pos)),
      (tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        tendsto_natCast_atTop_atTop) : Filter.Tendsto rn Filter.atTop (𝓝 0)).eventually
        (Iio_mem_nhds (half_pos hδc_pos)),
      (hnorm_z₁ ▸ hwn_lim.norm : Filter.Tendsto (fun n ↦ ‖wn n‖) Filter.atTop (𝓝 1)).eventually
        (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
      (hnorm_z₁ ▸ hwn_lim.norm : Filter.Tendsto (fun n ↦ ‖wn n‖) Filter.atTop (𝓝 1)).eventually
        (Iic_mem_nhds (by norm_num : (1 : ℝ) < 5 / 4)),
      htail_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (3 / 40 : ℝ) * ‖c₀‖))]
      with n hn1 hwn_dist hrn_lt hwn_lo hwn_hi htail_lt
    have hcbn_δc : Metric.closedBall (wn n) (rn n) ⊆ Metric.ball w₀ δc := fun w hw ↦ by
      rw [Metric.mem_closedBall] at hw; rw [Metric.mem_ball]
      linarith [dist_triangle w (wn n) w₀]
    have hcbn_η₁ : Metric.closedBall (wn n) (rn n) ⊆ Metric.closedBall w₀ η₁ := fun w hw ↦
      Metric.mem_closedBall.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp (hcbn_δc hw)) (min_le_right _ _)).le
    have hcbn_η : Metric.closedBall (wn n) (rn n) ⊆ Metric.ball w₀ η := hcbn_η₁.trans hcb₁_sub
    set fMain : ℂ → ℂ := fun w ↦ w ^ n + c w₀
    set pRem : ℂ → ℂ := fun w ↦ (c w - c w₀) + ∑ k ∈ S, β k w * (ψ k w) ^ n
    have hrouche_bound : ∀ w ∈ Metric.sphere (wn n) (rn n), ‖pRem w‖ < ‖fMain w‖ := by
      intro w hw
      have hw_cb := Metric.sphere_subset_closedBall hw
      have hw_η : w ∈ Metric.ball w₀ η := hcbn_η hw_cb
      have hwn_ne : wn n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hwn_lo; norm_num at hwn_lo
      set u : ℂ := (w - wn n) / wn n
      have hw_eq : w = wn n * (1 + u) := by simp only [u]; field_simp [hwn_ne]; ring
      have hnu_eq : (n : ℝ) * ‖u‖ = 1 / (4 * ‖wn n‖) := by
        have hu_norm : ‖u‖ = rn n / ‖wn n‖ := by
          simp only [u, norm_div]; rw [Metric.mem_sphere, dist_eq_norm] at hw; rw [hw]
        rw [hu_norm]; simp only [rn]
        field_simp [(by positivity : (n : ℝ) ≠ 0), (by linarith : ‖wn n‖ ≠ 0)]
      have hnu_le : (n : ℝ) * ‖u‖ ≤ 1 / 3 := by
        rw [hnu_eq, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hfMain_ge : (3 / 20 : ℝ) * ‖c₀‖ ≤ ‖fMain w‖ := by
        have hf_eq : fMain w = c₀ * ((1 + u) ^ n - 1) := by
          simp only [fMain, hw_eq, mul_pow, hwn_pow n hn1, c₀]; ring
        rw [hf_eq, norm_mul]
        have hnu_ge : (1 / 5 : ℝ) ≤ (n : ℝ) * ‖u‖ := by
          rw [hnu_eq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        nlinarith [norm_one_add_pow_sub_one_ge hn1 hnu_le, hc₀_pos]
      have hsum_le : ‖∑ k ∈ S, β k w * (ψ k w) ^ n‖ ≤ (S.card : ℝ) * B * ρ ^ n := calc
        ‖∑ k ∈ S, β k w * (ψ k w) ^ n‖
          ≤ ∑ k ∈ S, ‖β k w * (ψ k w) ^ n‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ S, B * ρ ^ n := Finset.sum_le_sum fun k hk ↦ by
            rw [norm_mul, norm_pow]
            have hψ_le : ‖ψ k w‖ ≤ ρ := by
              simp only [ψ, norm_div]
              rw [div_le_iff₀ (norm_pos_iff.mpr (hcb_ne (φ w) (hφ_cb w hw_η)).2)]
              exact hcb_dom (φ w) (hφ_cb w hw_η) k
                (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2
            exact mul_le_mul (hB_bound w (hcbn_η₁ hw_cb) k hk)
              (pow_le_pow_left₀ (norm_nonneg _) hψ_le n) (pow_nonneg (norm_nonneg _) n) hB_nonneg
        _ = (S.card : ℝ) * B * ρ ^ n := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hpRem_lt : ‖pRem w‖ < (3 / 20 : ℝ) * ‖c₀‖ := calc
        ‖pRem w‖ ≤ ‖c w - c w₀‖ + ‖∑ k ∈ S, β k w * (ψ k w) ^ n‖ := norm_add_le _ _
        _ < (3 / 40 : ℝ) * ‖c₀‖ + (3 / 40 : ℝ) * ‖c₀‖ := add_lt_add
            (hδc₀ (lt_of_lt_of_le (Metric.mem_ball.mp (hcbn_δc hw_cb)) (min_le_left _ _)))
            (lt_of_le_of_lt hsum_le htail_lt)
        _ = (3 / 20 : ℝ) * ‖c₀‖ := by ring
      exact lt_of_lt_of_le hpRem_lt hfMain_ge
    have hfMain_an : AnalyticOnNhd ℂ fMain (Metric.closedBall (wn n) (rn n)) :=
      (analyticOnNhd_id.pow n).add analyticOnNhd_const
    have hpRem_an : AnalyticOnNhd ℂ pRem (Metric.closedBall (wn n) (rn n)) :=
      ((hc_on.mono hcbn_η).sub analyticOnNhd_const).add
        (Finset.analyticOnNhd_fun_sum S fun k _ ↦
          ((hβ_on k).mono hcbn_η).mul (((hψ_on k).mono hcbn_η).pow n))
    rcases (TauCeti.rouche_add_exists_eq_zero_iff hfMain_an hpRem_an hrouche_bound).mp
      ⟨wn n, Metric.mem_ball_self (by simp only [rn]; positivity),
        by simp only [fMain, hwn_pow n hn1, c₀, neg_add_cancel]⟩ with ⟨w, hw_ball, hw_zero⟩
    have hw_η : w ∈ Metric.ball w₀ η := hcbn_η (Metric.ball_subset_closedBall hw_ball)
    have hφw_cb : φ w ∈ Metric.closedBall z₀ r := hφ_cb w hw_η
    refine ⟨φ w, ⟨hcb_D hφw_cb, hcb_ε hφw_cb⟩, ?_⟩
    have hαi_w : α i (φ w) ≠ 0 := (hη hw_η).2.2.2
    have hlj_w : lam j (φ w) ≠ 0 := (hcb_ne (φ w) hφw_cb).2
    have hli_eq : lam i (φ w) = w * lam j (φ w) := (div_eq_iff hlj_w).mp (hη hw_η).2.2.1
    have hdecomp : ∑ k : ι, α k (φ w) * (lam k (φ w)) ^ n =
        (fMain w + pRem w) * (α i (φ w) * (lam j (φ w)) ^ n) := by
      rw [show (Finset.univ : Finset ι) = insert i (insert j S) by
            ext k; simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_filter, true_and,
              true_iff]; tauto,
        Finset.sum_insert (by simp [S, hij]), Finset.sum_insert (by simp [S]),
        show fMain w + pRem w = w ^ n + c w + ∑ k ∈ S, β k w * (ψ k w) ^ n by
          simp only [fMain, pRem]; ring,
        add_mul, add_mul, Finset.sum_mul, add_assoc]
      congr 1
      · rw [hli_eq, mul_pow]; ring
      · congr 1
        · simp only [c]; field_simp [hαi_w]
        · exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [β, ψ, div_pow]
            field_simp [hαi_w, pow_ne_zero n hlj_w]
    rw [hdecomp, hw_zero, zero_mul]

/-- **Beraha–Kahane–Weiss theorem (limit-point formulation).** Under the hypotheses of
`exists_zero_near_of_berahaKahaneWeiss`, the point `z₀` belongs to the closure of the set of
zeros in `D` of the family `F n z = ∑ k, α k z * (lam k z) ^ n` (`n ≥ 1`). -/
theorem mem_closure_zeros_berahaKahaneWeiss {ι : Type*} [Fintype ι]
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {α lam : ι → ℂ → ℂ} (hα : ∀ k, AnalyticOnNhd ℂ (α k) D)
    (hlam : ∀ k, AnalyticOnNhd ℂ (lam k) D) {i j : ι} (hij : i ≠ j)
    (hαi : ∃ z ∈ D, α i z ≠ 0) (hαj : ∃ z ∈ D, α j z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, lam i z ≠ c * lam j z) ∧ (∃ z ∈ D, lam j z ≠ c * lam i z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖lam i z₀‖ = ‖lam j z₀‖)
    (hdom : ∀ k, k ≠ i → k ≠ j → ‖lam k z₀‖ < ‖lam i z₀‖) :
    z₀ ∈ closure {z ∈ D | ∃ n : ℕ, 1 ≤ n ∧ ∑ k : ι, α k z * (lam k z) ^ n = 0} := by
  rw [Metric.mem_closure_iff]; intro ε hε
  rcases Filter.eventually_atTop.mp (exists_zero_near_of_berahaKahaneWeiss hD_open hD_conn
    hα hlam hij hαi hαj hnp hz₀ heq hdom hε) with ⟨N, hN⟩
  rcases hN (max N 1) (le_max_left N 1) with ⟨z, ⟨hzD, hzball⟩, hzero⟩
  exact ⟨z, ⟨hzD, max N 1, le_max_right N 1, hzero⟩, dist_comm z₀ z ▸ Metric.mem_ball.mp hzball⟩

/-- **Two-term Beraha–Kahane–Weiss theorem.** If `α₁, α₂, lam₁, lam₂` are analytic on a connected
open set `D ⊆ ℂ`, neither `α₁` nor `α₂` vanishes identically on `D`, `lam₁` and `lam₂` are not
identically proportional on `D`, and `‖lam₁ z₀‖ = ‖lam₂ z₀‖` at `z₀ ∈ D`, then for every `ε > 0`
and all sufficiently large `n`, `α₁ z * (lam₁ z) ^ n + α₂ z * (lam₂ z) ^ n` has a zero in
`D ∩ Metric.ball z₀ ε`. -/
theorem berahaKahaneWeiss_two_term {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {α₁ α₂ lam₁ lam₂ : ℂ → ℂ} (hα₁ : AnalyticOnNhd ℂ α₁ D) (hα₂ : AnalyticOnNhd ℂ α₂ D)
    (hlam₁ : AnalyticOnNhd ℂ lam₁ D) (hlam₂ : AnalyticOnNhd ℂ lam₂ D)
    (hα₁_ne : ∃ z ∈ D, α₁ z ≠ 0) (hα₂_ne : ∃ z ∈ D, α₂ z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, lam₁ z ≠ c * lam₂ z) ∧ (∃ z ∈ D, lam₂ z ≠ c * lam₁ z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖lam₁ z₀‖ = ‖lam₂ z₀‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ z ∈ D ∩ Metric.ball z₀ ε, α₁ z * (lam₁ z) ^ n + α₂ z * (lam₂ z) ^ n = 0 := by
  have hev := exists_zero_near_of_berahaKahaneWeiss (α := ![α₁, α₂]) (lam := ![lam₁, lam₂])
    hD_open hD_conn (fun | 0 => hα₁ | 1 => hα₂) (fun | 0 => hlam₁ | 1 => hlam₂)
    (by decide : (0 : Fin 2) ≠ 1) hα₁_ne hα₂_ne hnp hz₀ heq
    (fun k hk0 hk1 ↦ match k with | 0 => (hk0 rfl).elim | 1 => (hk1 rfl).elim) hε
  filter_upwards [hev] with n ⟨z, hz, hsum⟩
  exact ⟨z, hz, by simpa [Fin.sum_univ_two] using hsum⟩

/-- **Three-term Beraha–Kahane–Weiss specialization for `a * Λ₁ ^ n + b * Λ₂ ^ n - 1`.** If
`a, b, Λ₁, Λ₂` are analytic on a connected open set `D ⊆ ℂ`, neither `a` nor `b` vanishes
identically on `D`, `Λ₁` and `Λ₂` are not identically proportional on `D`, and at `z₀ ∈ D` we
have `‖Λ₁ z₀‖ = ‖Λ₂ z₀‖` with `1 < ‖Λ₁ z₀‖`, then for every `ε > 0` and all sufficiently large
`n`, `a z * (Λ₁ z) ^ n + b z * (Λ₂ z) ^ n - 1` has a zero in `D ∩ Metric.ball z₀ ε`. -/
theorem berahaKahaneWeiss_three_term_sub_one {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsConnected D) {a b Λ₁ Λ₂ : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a D)
    (hb : AnalyticOnNhd ℂ b D) (hΛ₁ : AnalyticOnNhd ℂ Λ₁ D) (hΛ₂ : AnalyticOnNhd ℂ Λ₂ D)
    (ha_ne : ∃ z ∈ D, a z ≠ 0) (hb_ne : ∃ z ∈ D, b z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, Λ₁ z ≠ c * Λ₂ z) ∧ (∃ z ∈ D, Λ₂ z ≠ c * Λ₁ z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖Λ₁ z₀‖ = ‖Λ₂ z₀‖) (hgt : 1 < ‖Λ₁ z₀‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ z ∈ D ∩ Metric.ball z₀ ε, a z * (Λ₁ z) ^ n + b z * (Λ₂ z) ^ n - 1 = 0 := by
  have hev := exists_zero_near_of_berahaKahaneWeiss
    (α := ![a, b, fun _ ↦ (-1 : ℂ)]) (lam := ![Λ₁, Λ₂, fun _ ↦ (1 : ℂ)]) hD_open hD_conn
    (fun | 0 => ha | 1 => hb | 2 => analyticOnNhd_const)
    (fun | 0 => hΛ₁ | 1 => hΛ₂ | 2 => analyticOnNhd_const)
    (by decide : (0 : Fin 3) ≠ 1) ha_ne hb_ne hnp hz₀ heq
    (fun k hk0 hk1 ↦ match k with | 0 => (hk0 rfl).elim | 1 => (hk1 rfl).elim | 2 => by simpa) hε
  filter_upwards [hev] with n ⟨z, hz, hsum⟩
  exact ⟨z, hz, by simp [Fin.sum_univ_three] at hsum; linear_combination hsum⟩

end PaperLib.Complex
