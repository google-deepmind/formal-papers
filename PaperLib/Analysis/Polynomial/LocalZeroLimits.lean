module

public import PaperLib.Analysis.Polynomial.BerahaKahaneWeiss
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Local Analytic Beraha--Kahane--Weiss Root-Limit Theorem

For a sequence of complex polynomials $P_n \in \mathbb{C}[X]$, a complex number $x \in \mathbb{C}$
is a *limit of zeros* (`Polynomial.IsLimitOfZeros P x`) if there exists a sequence $z_n \to x$
with $P_n(z_n) = 0$ for all sufficiently large $n$. Every limit of zeros lies in
`PaperLib.Polynomial.rootLimitSet P`, and when $P_n$ admits a local analytic exponential-sum
decomposition $P_n(w) = \sum_{j=0}^{k-1} \alpha_j(w) \lambda_j(w)^n$ on an open disk $B(x, R)$
($R > 0$, $k \ge 2$) with non-identically-vanishing analytic coefficients and pairwise
non-proportional analytic characteristic-root branches,
`Polynomial.beraha_kahane_weiss_local_analytic` proves that $x$ is a limit of zeros
(equivalently, $x \in \mathrm{rootLimitSet}\,P$) if and only if either:
1. a unique strictly dominant branch $|\lambda_j(x)| > |\lambda_i(x)|$ ($i \ne j$) satisfies
   $\alpha_j(x) = 0$, or
2. at least two distinct branches tie for the maximum modulus
   $|\lambda_i(x)| = |\lambda_j(x)| = \max_l |\lambda_l(x)|$.

This extends `PaperLib.Polynomial.beraha_kahane_weiss` from global polynomial coefficients
$\alpha_j, \lambda_j \in \mathbb{C}[X]$ to locally analytic characteristic branches arising from
algebraic characteristic equations of linear recurrences (Beraha--Kahane--Weiss 1975, 1978).

## Main declarations

- `Polynomial.IsLimitOfZeros`, `Polynomial.isLimitOfZeros_def`, `Polynomial.isLimitOfZeros_iff`,
  `Polynomial.isLimitOfZeros_iff_forall_ge_one`,
  `Polynomial.isLimitOfZeros_iff_eventually_exists_isRoot_ball`,
  `Polynomial.mem_rootLimitSet_of_isLimitOfZeros`: sequence-limit predicate for zeros of a
  polynomial sequence and its inclusion in `PaperLib.Polynomial.rootLimitSet`.
- `Polynomial.beraha_kahane_weiss_local_analytic`,
  `Polynomial.isLimitOfZeros_iff_mem_rootLimitSet_of_local_analytic`: local analytic
  Beraha--Kahane--Weiss characterization on an open disk $B(x, R)$.
- `Polynomial.beraha_kahane_weiss_isLimitOfZeros`: global polynomial Beraha--Kahane--Weiss
  theorem specialized to `Polynomial.IsLimitOfZeros`.
- `Polynomial.isLimitOfZeros_one_add_X_pow_iff`,
  `Polynomial.not_isLimitOfZeros_one_add_neg_one_pow`, `Polynomial.isLimitOfZeros_X_pow_zero`:
  circle-locus evaluation and sharpness witnesses under standard Lean axioms.

## References

* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Polynomial Topology

namespace Polynomial

/-! ### Limit of zeros of a polynomial sequence -/

/-- A complex number `x : ℂ` is a limit of zeros of a polynomial sequence `P : ℕ → ℂ[X]` if
there exists a sequence `z : ℕ → ℂ` converging to `x` such that `(P n).IsRoot (z n)` holds for
all sufficiently large `n`. -/
@[expose] def IsLimitOfZeros (P : ℕ → ℂ[X]) (x : ℂ) : Prop :=
  ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 x) ∧ ∀ᶠ n in atTop, (P n).IsRoot (z n)

/-- Definitional unfolding of `Polynomial.IsLimitOfZeros`. -/
theorem isLimitOfZeros_def (P : ℕ → ℂ[X]) (x : ℂ) :
    IsLimitOfZeros P x = (∃ z : ℕ → ℂ,
      Tendsto z atTop (𝓝 x) ∧ ∀ᶠ n in atTop, (P n).IsRoot (z n)) := rfl

/-- Equivalence unfolding `Polynomial.IsLimitOfZeros`. -/
@[simp, grind =]
theorem isLimitOfZeros_iff {P : ℕ → ℂ[X]} {x : ℂ} :
    IsLimitOfZeros P x ↔ ∃ z : ℕ → ℂ,
      Tendsto z atTop (𝓝 x) ∧ ∀ᶠ n in atTop, (P n).IsRoot (z n) := Iff.rfl

/-- When `(P n).natDegree ≥ 1` for all `n ≥ 1`, `x` is a limit of zeros of `P` if and only if
there exists a sequence `z : ℕ → ℂ` converging to `x` such that `(P n).IsRoot (z n)` for every
`n ≥ 1`. -/
theorem isLimitOfZeros_iff_forall_ge_one {P : ℕ → ℂ[X]} {x : ℂ}
    (hdeg : ∀ n ≥ 1, 1 ≤ (P n).natDegree) :
    IsLimitOfZeros P x ↔
      ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝 x) ∧ ∀ n ≥ 1, (P n).IsRoot (z n) := by
  classical
  constructor
  · rintro ⟨z₀, hz₀_lim, hz₀_ev⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hz₀_ev
    have hex : ∀ n : ℕ, 1 ≤ n → ∃ w : ℂ, (P n).IsRoot w := fun n hn ↦
      Complex.exists_root (natDegree_pos_iff_degree_pos.mp (hdeg n hn))
    let z : ℕ → ℂ := fun n ↦
      if max N 1 ≤ n then z₀ n else if hn : 1 ≤ n then (hex n hn).choose else x
    refine ⟨z, hz₀_lim.congr' (eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩), fun n hn ↦ ?_⟩
    · dsimp only [z]; simp [hn]
    · dsimp only [z]; split_ifs with hmax
      · exact hN n ((le_max_left N 1).trans hmax)
      · exact (hex n hn).choose_spec
  · rintro ⟨z, hz_lim, hz_all⟩; exact ⟨z, hz_lim, eventually_atTop.mpr ⟨1, hz_all⟩⟩

/-- Neighborhood characterization of `Polynomial.IsLimitOfZeros`: `x` is a limit of zeros of `P`
if and only if every open disk around `x` contains a root of `P n` for all sufficiently large
`n`. -/
theorem isLimitOfZeros_iff_eventually_exists_isRoot_ball (P : ℕ → ℂ[X]) (x : ℂ) :
    IsLimitOfZeros P x ↔
      ∀ r > 0, ∀ᶠ n in atTop, ∃ w ∈ ball x r, (P n).IsRoot w := by
  classical
  constructor
  · rintro ⟨z, hz_lim, hz_root⟩ r hr
    exact ((hz_lim.eventually (ball_mem_nhds x hr)).and hz_root).mono
      fun n ⟨hball, hroot⟩ ↦ ⟨z n, hball, hroot⟩
  · intro h
    let rad : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ by dsimp [rad]; positivity
    have hrad_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → rad k₂ ≤ rad k₁ := fun hle ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    let B : ℕ → Finset ℕ := fun n ↦
      (Finset.range (n + 1)).filter fun k ↦ ∃ w ∈ ball x (rad k), (P n).IsRoot w
    have hB_mem : ∀ {n : ℕ} (hne : (B n).Nonempty),
        ∃ w ∈ ball x (rad ((B n).max' hne)), (P n).IsRoot w := fun hne ↦
      (Finset.mem_filter.mp ((B _).max'_mem hne)).2
    let z : ℕ → ℂ := fun n ↦ if hne : (B n).Nonempty then (hB_mem hne).choose else x
    have hK : ∀ K : ℕ, ∀ᶠ n in atTop,
        z n ∈ ball x (rad K) ∧ (P n).IsRoot (z n) := fun K ↦ by
      refine ((eventually_ge_atTop K).and (h (rad K) (hrad_pos K))).mono ?_
      rintro n ⟨hnK, hex⟩
      have hK_mem : K ∈ B n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hex⟩
      have hne : (B n).Nonempty := ⟨K, hK_mem⟩
      have hspec := (hB_mem hne).choose_spec
      dsimp only [z]; split_ifs
      exact ⟨ball_subset_ball (hrad_anti (Finset.le_max' (B n) K hK_mem)) hspec.1, hspec.2⟩
    refine ⟨z, tendsto_atTop.mpr fun ε hε ↦ ?_, (hK 0).mono fun _ hn ↦ hn.2⟩
    obtain ⟨K, hK_lt⟩ := exists_nat_one_div_lt hε
    exact eventually_atTop.mp ((hK K).mono fun _ hn ↦ (mem_ball.mp hn.1).trans hK_lt)

/-- Every limit of zeros of a polynomial sequence `P` belongs to
`PaperLib.Polynomial.rootLimitSet P`. -/
theorem mem_rootLimitSet_of_isLimitOfZeros {P : ℕ → ℂ[X]} {x : ℂ} (h : IsLimitOfZeros P x) :
    x ∈ PaperLib.Polynomial.rootLimitSet P := by
  rcases h with ⟨z, hz_lim, hz_root⟩
  by_cases hev : ∀ᶠ n in atTop, (P n).IsRoot x
  · exact Or.inl hev
  · refine Or.inr (accPt_iff_nhds.mpr fun U hU ↦ ?_)
    have hfreq : ∃ᶠ n in atTop, ¬ (P n).IsRoot x := not_eventually.mp hev
    obtain ⟨n, hnot_x, hroot_n, hU_n⟩ :=
      (hfreq.and_eventually (hz_root.and (hz_lim.eventually hU))).exists
    have hPn : P n ≠ 0 := fun h0 ↦ hnot_x (by simp [h0])
    exact ⟨z n, ⟨hU_n, mem_iUnion.mpr ⟨n, (mem_rootSet_of_ne hPn).mpr hroot_n⟩⟩,
      fun heq ↦ hnot_x (heq ▸ hroot_n)⟩

/-! ### Private analytic and topological helpers -/

private lemma continuousOn_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℝ} {U : Set ℂ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) U) : ContinuousOn (fun w ↦ ∑ i ∈ s, g i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_fun_sum {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {U : Set ℂ}
    (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun w ↦ ∑ i ∈ s, g i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, g i w) = fun w ↦ g a w + ∑ i ∈ s, g i w from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_fun_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {g : ι → ℂ → ℝ}
    {U : Set ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun w ↦ s.sup' hs fun i ↦ g i w) U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun w ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ g i w) =
        fun w ↦ max (g a w) (t.sup' hne fun i ↦ g i w) from
      _root_.funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).sup
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private def LocalMeetsBallsIn (U V : Set ℂ) : Prop :=
  IsOpen V ∧ ∀ c : ℂ, ∀ δ : ℝ, 0 < δ → ball c δ ⊆ U → (ball c δ ∩ V).Nonempty

private lemma localMeetsBallsIn_univ (U : Set ℂ) : LocalMeetsBallsIn U Set.univ :=
  ⟨isOpen_univ, fun c _ hδ _ ↦ ⟨c, mem_ball_self hδ, trivial⟩⟩

private lemma LocalMeetsBallsIn.inter {U V₁ V₂ : Set ℂ} (h₁ : LocalMeetsBallsIn U V₁)
    (h₂ : LocalMeetsBallsIn U V₂) : LocalMeetsBallsIn U (V₁ ∩ V₂) := by
  refine ⟨h₁.1.inter h₂.1, fun c δ hδ hsub ↦ ?_⟩
  obtain ⟨y, hyball, hy₁⟩ := h₁.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := isOpen_iff.mp (isOpen_ball.inter h₁.1) y ⟨hyball, hy₁⟩
  obtain ⟨w, hwball, hw₂⟩ := h₂.2 y δ' hδ' fun t ht ↦ hsub (hsub' ht).1
  exact ⟨w, (hsub' hwball).1, (hsub' hwball).2, hw₂⟩

private lemma localMeetsBallsIn_biInter {ι : Type*} (s : Finset ι) {U : Set ℂ} {V : ι → Set ℂ}
    (h : ∀ i ∈ s, LocalMeetsBallsIn U (V i)) : LocalMeetsBallsIn U (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localMeetsBallsIn_univ U
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eqOn_of_localMeetsBallsIn {U V : Set ℂ} (hU : IsOpen U) (hV : LocalMeetsBallsIn U V)
    {f₁ f₂ : ℂ → ℝ} (hf₁ : ContinuousOn f₁ U) (hf₂ : ContinuousOn f₂ U)
    (heq : ∀ w ∈ U ∩ V, f₁ w = f₂ w) : ∀ w ∈ U, f₁ w = f₂ w := by
  intro w hw; by_contra hne
  let ε : ℝ := dist (f₁ w) (f₂ w) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  have hc₁ : ContinuousAt f₁ w := hf₁.continuousAt (hU.mem_nhds hw)
  have hc₂ : ContinuousAt f₂ w := hf₂.continuousAt (hU.mem_nhds hw)
  have hev : ∀ᶠ y in 𝓝 w, y ∈ U ∧ dist (f₁ y) (f₁ w) < ε ∧ dist (f₂ y) (f₂ w) < ε :=
    Eventually.and (hU.mem_nhds hw)
      ((tendsto_nhds.mp hc₁ ε hε).and (tendsto_nhds.mp hc₂ ε hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨y, hyball, hyV⟩ := hV.2 w δ hδ fun t ht ↦ (hball (mem_ball.mp ht)).1
  obtain ⟨hyU, hd₁, hd₂⟩ := hball (mem_ball.mp hyball)
  have htri : dist (f₁ w) (f₂ w) ≤ dist (f₁ y) (f₁ w) + dist (f₂ y) (f₂ w) := by
    rw [dist_comm (f₁ y) (f₁ w), ← heq y ⟨hyU, hyV⟩]
    exact dist_triangle (f₁ w) (f₁ y) (f₂ w)
  dsimp [ε] at hd₁ hd₂; linarith

private lemma localMeetsBallsIn_analytic_ne_zero {x : ℂ} {R : ℝ} {U : Set ℂ}
    (hUR : U ⊆ ball x R) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (ball x R))
    (hne : ∃ w₀ ∈ ball x R, f w₀ ≠ 0) :
    LocalMeetsBallsIn U {w ∈ ball x R | f w ≠ 0} := by
  have hopen : IsOpen {w ∈ ball x R | f w ≠ 0} := by
    rw [isOpen_iff]; rintro w ⟨hwR, hfw⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Eventually.and (isOpen_ball.mem_nhds hwR) ((hf w hwR).continuousAt.eventually_ne hfw))
    exact ⟨δ, hδ, fun y hy ↦ hball (mem_ball.mp hy)⟩
  refine ⟨hopen, fun c δ hδ hsub ↦ ?_⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hcR : c ∈ ball x R := hUR (hsub (mem_ball_self hδ))
  have hev0 : f =ᶠ[𝓝 c] 0 :=
    Eventually.mp (ball_mem_nhds c hδ) (Eventually.of_forall fun w hw ↦
      by_contra fun hfw ↦ by
        have hmem : w ∈ ball c δ ∩ {w ∈ ball x R | f w ≠ 0} := ⟨hw, hUR (hsub hw), hfw⟩
        rwa [hemp] at hmem)
  rcases hne with ⟨w₀, hw₀R, hfw₀⟩
  exact hfw₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x R).isPreconnected hcR hev0 hw₀R)

private lemma localMeetsBallsIn_analytic_norm_ne {x : ℂ} {R : ℝ} {U : Set ℂ}
    (hUR : U ⊆ ball x R) {p q : ℂ → ℂ} (hp : AnalyticOnNhd ℂ p (ball x R))
    (hq : AnalyticOnNhd ℂ q (ball x R)) (hq_ne : ∃ w₀ ∈ ball x R, q w₀ ≠ 0)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ¬ EqOn p (fun w ↦ ω * q w) (ball x R)) :
    LocalMeetsBallsIn U {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} := by
  have hopen : IsOpen {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} := by
    rw [isOpen_iff]; rintro w ⟨hwR, hne⟩
    have hev : ∀ᶠ y in 𝓝 w, y ∈ ball x R ∧ ‖p y‖ ≠ ‖q y‖ :=
      (Eventually.and (isOpen_ball.mem_nhds hwR)
        (((hp w hwR).continuousAt.norm.sub (hq w hwR).continuousAt.norm).eventually_ne
          (sub_ne_zero.mpr hne))).mono fun y hy ↦ ⟨hy.1, sub_ne_zero.mp hy.2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ, hδ, fun y hy ↦ hball (mem_ball.mp hy)⟩
  refine ⟨hopen, fun c δ hδ hsub ↦ ?_⟩
  have hq_meets := localMeetsBallsIn_analytic_ne_zero hUR hq hq_ne
  obtain ⟨c', hc'ball, hc'R, hc'q⟩ := hq_meets.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := isOpen_iff.mp (isOpen_ball.inter hq_meets.1) c' ⟨hc'ball, hc'R, hc'q⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have heq_norm : ∀ w ∈ ball c' δ', ‖p w‖ = ‖q w‖ := fun w hw ↦ by_contra fun h ↦ by
    have hmem : w ∈ ball c δ ∩ {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} :=
      ⟨(hsub' hw).1, (hsub' hw).2.1, h⟩
    rwa [hemp] at hmem
  let F : ℂ → ℂ := fun w ↦ p w / q w
  have hF_diff : DifferentiableOn ℂ F (ball c' δ') :=
    (hp.differentiableOn.mono fun w hw ↦ (hsub' hw).2.1).div
      (hq.differentiableOn.mono fun w hw ↦ (hsub' hw).2.1) fun w hw ↦ (hsub' hw).2.2
  have hF_norm : ∀ w ∈ ball c' δ', ‖F w‖ = 1 := fun w hw ↦ by
    simp [F, heq_norm w hw, norm_ne_zero_iff.mpr (hsub' hw).2.2]
  have hc'_mem : c' ∈ ball c' δ' := mem_ball_self hδ'
  have hF_max : IsMaxOn (norm ∘ F) (ball c' δ') c' := fun w hw ↦ by
    simp [Function.comp_apply, hF_norm w hw, hF_norm c' hc'_mem]
  have hF_const : EqOn F (Function.const ℂ (F c')) (ball c' δ') :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c' δ').isPreconnected
      isOpen_ball hF_diff hc'_mem hF_max
  have hev_eq : p =ᶠ[𝓝 c'] fun w ↦ F c' * q w :=
    Eventually.mp (ball_mem_nhds c' hδ') (Eventually.of_forall fun w hw ↦ by
      have hFw : p w / q w = F c' := hF_const hw
      rw [← div_mul_cancel₀ (p w) (hsub' hw).2.2, hFw])
  exact hnondeg (F c') (hF_norm c' hc'_mem)
    (hp.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hq)
      (convex_ball x R).isPreconnected hc'R hev_eq)

private lemma local_norm_limit_eq_of_unique_dominant {k : ℕ} (α lam : Fin k → ℂ → ℂ) (w : ℂ)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {u : ℕ → ℂ} {L_lim : ℝ}
    (hu : Tendsto (fun m ↦ ‖u m‖) atTop (𝓝 L_lim))
    (hpow : ∀ m, u m ^ ν m = ∑ l : Fin k, α l w * (lam l w) ^ ν m)
    {jstar : Fin k} (hα_ne : α jstar w ≠ 0) (hlam_pos : 0 < ‖lam jstar w‖)
    (hdom : ∀ l : Fin k, l ≠ jstar → ‖lam l w‖ < ‖lam jstar w‖) :
    L_lim = ‖lam jstar w‖ := by
  classical
  let L : ℝ := ‖lam jstar w‖
  have hL_pos : 0 < L := hlam_pos
  have hL_lim_nonneg : 0 ≤ L_lim := ge_of_tendsto' hu fun m ↦ norm_nonneg _
  rcases lt_trichotomy L_lim L with hlt | heq | hgt
  · exfalso
    let μ : ℝ := (L_lim + L) / 2
    have hμ_gt : L_lim < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L := by dsimp [μ]; linarith
    have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
    have hu_le : ∀ᶠ m in atTop, ‖u m‖ ≤ μ :=
      (hu.eventually (gt_mem_nhds hμ_gt)).mono fun _ hm ↦ hm.le
    have htail_zero : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.univ.erase jstar, ‖α l w‖ * (‖lam l w‖ / L) ^ n)
        atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.erase jstar)]
      exact tendsto_finsetSum (Finset.univ.erase jstar) fun l hl ↦ by
        have hratio_lt : ‖lam l w‖ / L < 1 :=
          (div_lt_one hL_pos).mpr (hdom l (Finset.ne_of_mem_erase hl))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (norm_nonneg _) hL_pos.le) hratio_lt).const_mul ‖α l w‖
    let a : ℝ := ‖α jstar w‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
    have htail_small := (htail_zero.comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    have hμL_small := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_nonneg hL_pos.le)
      ((div_lt_one hL_pos).mpr hμ_lt)).comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hu_le.and (htail_small.and hμL_small)).exists
    have hsplit : u m ^ ν m = α jstar w * (lam jstar w) ^ ν m +
        ∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m := by
      rw [hpow m, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hLpow_pos : 0 < L ^ ν m := pow_pos hL_pos (ν m)
    dsimp only [Function.comp_apply] at hm₂ hm₃
    have hrem_lt : ‖∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m‖ <
        (a / 2) * L ^ ν m := by
      refine ((norm_sum_le _ _).trans ?_).trans_lt (mul_lt_mul_of_pos_right hm₂ hLpow_pos)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ le_of_eq ?_
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hL_pos.ne')]
    have hlow : (a / 2) * L ^ ν m ≤ ‖u m ^ ν m‖ := by
      have htri := norm_sub_norm_le (α jstar w * (lam jstar w) ^ ν m)
        (-∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow] at htri
      dsimp [a, L]; linarith
    have hle : a / 2 ≤ (μ / L) ^ ν m := by
      rw [div_pow, le_div_iff₀ hLpow_pos]
      exact hlow.trans ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hm₁ (ν m)))
    dsimp [a, L] at hm₃ hle; linarith
  · exact heq
  · exfalso
    let μ : ℝ := (L + L_lim) / 2
    have hμ_gt : L < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L_lim := by dsimp [μ]; linarith
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith
    have hu_ge := (hu.eventually (lt_mem_nhds hμ_lt)).mono fun _ hm ↦ hm.le
    let A : ℝ := 1 + ∑ l : Fin k, ‖α l w‖
    have hLμ_zero : Tendsto (fun m ↦ A * (L / μ) ^ ν m) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hL_pos.le hμ_pos.le)
        ((div_lt_one hμ_pos).mpr hμ_gt)).comp hν).const_mul A
    obtain ⟨m, hm₁, hm₂⟩ := (hu_ge.and (hLμ_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    have hμpow_pos : 0 < μ ^ ν m := pow_pos hμ_pos (ν m)
    have hlow : μ ^ ν m ≤ ‖u m ^ ν m‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ hμ_pos.le hm₁ (ν m)
    have hupp : ‖u m ^ ν m‖ ≤ A * L ^ ν m := by
      rw [hpow m]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun l ↦ ‖α l w‖ * L ^ ν m) fun l _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_pow]
        have hle_L : ‖lam l w‖ ≤ L := if hlj : l = jstar then hlj ▸ le_rfl else (hdom l hlj).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_L _) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (pow_nonneg hL_pos.le _)
    have hge : 1 ≤ A * (L / μ) ^ ν m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hμpow_pos, one_mul]; exact hlow.trans hupp
    have hm₂' : A * (L / μ) ^ ν m < 1 := hm₂; linarith

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : ∃ i : Fin k, i ≠ j := by
  by_cases hj : j.val = 0
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩; have hval : 1 = j.val := congrArg Fin.val h; omega
  · exact ⟨⟨0, by omega⟩, fun h ↦ hj (congrArg Fin.val h).symm⟩

private lemma local_exists_nhds_strict_dominant {k : ℕ} (hk : 2 ≤ k) {x : ℂ} {R : ℝ} (hR : 0 < R)
    (lam : Fin k → ℂ → ℂ) (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    {jstar : Fin k} (hstrict : ∀ i : Fin k, i ≠ jstar → ‖lam i x‖ < ‖lam jstar x‖) :
    ∃ (θ : ℝ) (r : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < r ∧ r ≤ R ∧
      ∀ w ∈ ball x r, 0 < ‖lam jstar w‖ ∧
        ∀ i ∈ Finset.univ.erase jstar, ‖lam i w‖ < θ * ‖lam jstar w‖ := by
  classical
  have hxR : x ∈ ball x R := mem_ball_self hR
  obtain ⟨i₀, hi₀⟩ := exists_ne_fin hk jstar
  have hM_pos : 0 < ‖lam jstar x‖ := (norm_nonneg _).trans_lt (hstrict i₀ hi₀)
  have herase_ne : (Finset.univ.erase jstar).Nonempty :=
    ⟨i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩⟩
  let m₁ : ℝ := (Finset.univ.erase jstar).sup' herase_ne fun i ↦ ‖lam i x‖
  have hm₁_lt : m₁ < ‖lam jstar x‖ :=
    (Finset.sup'_lt_iff herase_ne).mpr fun i hi ↦ hstrict i (Finset.ne_of_mem_erase hi)
  have hm₁_nn : 0 ≤ m₁ := (norm_nonneg _).trans
    (Finset.le_sup' (fun i ↦ ‖lam i x‖) (Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ i₀⟩))
  let θ : ℝ := (m₁ / ‖lam jstar x‖ + 1) / 2
  have hdiv_lt : m₁ / ‖lam jstar x‖ < 1 := (div_lt_one hM_pos).mpr hm₁_lt
  have hdiv_nn : 0 ≤ m₁ / ‖lam jstar x‖ := div_nonneg hm₁_nn hM_pos.le
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hev_lam0 : ∀ᶠ w in 𝓝 x, 0 < ‖lam jstar w‖ :=
    ((hlam_an jstar x hxR).continuousAt.norm).eventually (lt_mem_nhds hM_pos)
  have hev_dom : ∀ᶠ w in 𝓝 x, ∀ i ∈ Finset.univ.erase jstar, ‖lam i w‖ < θ * ‖lam jstar w‖ := by
    rw [Finset.eventually_all]; intro i hi
    have hi_le : ‖lam i x‖ ≤ m₁ := Finset.le_sup' (fun l ↦ ‖lam l x‖) hi
    have hz_lt : ‖lam i x‖ < θ * ‖lam jstar x‖ :=
      hi_le.trans_lt ((div_lt_iff₀ hM_pos).mp (by dsimp [θ]; linarith))
    exact (hlam_an i x hxR).continuousAt.norm.eventually_lt
      ((hlam_an jstar x hxR).continuousAt.norm.const_mul θ) hz_lt
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hev_lam0.and hev_dom)
  exact ⟨θ, min r₀ R, hθ_pos, hθ_lt, lt_min hr₀ hR, min_le_right _ _, fun w hw ↦
    hball ((mem_ball.mp hw).trans_le (min_le_left _ _))⟩

private lemma local_bkw_forward {k : ℕ} (hk : 2 ≤ k) {P : ℕ → ℂ[X]} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    (hnot : ¬ ((∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖lam i x‖ < ‖lam j x‖) ∧ α j x = 0) ∨
      (∃ i j : Fin k, i ≠ j ∧ ‖lam i x‖ = ‖lam j x‖ ∧ ∀ l : Fin k, ‖lam l x‖ ≤ ‖lam i x‖))) :
    x ∉ PaperLib.Polynomial.rootLimitSet P := by
  classical
  have hxR : x ∈ ball x R := mem_ball_self hR
  obtain ⟨jstar, -, hjmax⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin k ↦ ‖lam l x‖) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hstrict : ∀ i : Fin k, i ≠ jstar → ‖lam i x‖ < ‖lam jstar x‖ := fun i hij ↦
    (lt_or_eq_of_le (hjmax i (Finset.mem_univ i))).resolve_right fun heq ↦
      hnot (Or.inr ⟨i, jstar, hij, heq, fun l ↦ (hjmax l (Finset.mem_univ l)).trans_eq heq.symm⟩)
  have hα_ne : α jstar x ≠ 0 := fun hroot ↦ hnot (Or.inl ⟨jstar, hstrict, hroot⟩)
  obtain ⟨θ, r₁, hθ_pos, hθ_lt, hr₁, hr₁R, hdom_ball⟩ :=
    local_exists_nhds_strict_dominant hk hR lam hlam_an hstrict
  let c : ℝ := ‖α jstar x‖ / 2
  have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr hα_ne)
  let A : ℝ := 1 + ∑ i : Fin k, ‖α i x‖
  have hA_pos : 0 < A :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hev_α0 : ∀ᶠ w in 𝓝 x, c < ‖α jstar w‖ :=
    ((hα_an jstar x hxR).continuousAt.norm).eventually
      (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hα_ne)))
  have hev_A : ∀ᶠ w in 𝓝 x, ∀ i : Fin k, ‖α i w‖ < A := by
    rw [eventually_all]; intro i
    have hle : ‖α i x‖ ≤ ∑ l : Fin k, ‖α l x‖ :=
      Finset.single_le_sum (f := fun l ↦ ‖α l x‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    exact ((hα_an i x hxR).continuousAt.norm).eventually (gt_mem_nhds (by dsimp [A]; linarith))
  obtain ⟨r₂, hr₂, hα_ball⟩ := Metric.eventually_nhds_iff.mp (hev_α0.and hev_A)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hrR : r ≤ R := (min_le_left _ _).trans hr₁R
  have hpow_zero : Tendsto (fun n : ℕ ↦ (k : ℝ) * A * θ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).const_mul ((k : ℝ) * A)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow_zero.eventually (gt_mem_nhds hc_pos))
  have hne_zero : ∀ n ≥ N₀, ∀ w ∈ ball x r, (P n).eval w ≠ 0 := fun n hn w hw ↦ by
    obtain ⟨hlamw, hdomw⟩ := hdom_ball w (ball_subset_ball (min_le_left _ _) hw)
    obtain ⟨hαw, hAw⟩ := hα_ball ((mem_ball.mp hw).trans_le (min_le_right _ _))
    have hsplit : (P n).eval w = α jstar w * (lam jstar w) ^ n +
        ∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w) ^ n := by
      rw [heval n w (ball_subset_ball hrR hw), ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hrem : ‖∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w) ^ n‖ ≤
        (k : ℝ) * A * θ ^ n * ‖lam jstar w‖ ^ n := by
      calc
        ‖∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w) ^ n‖
            ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * ‖lam i w‖ ^ n :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ _i ∈ Finset.univ.erase jstar, A * (θ * ‖lam jstar w‖) ^ n :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul (hAw i).le
                (pow_le_pow_left₀ (norm_nonneg _) (hdomw i hi).le n)
                (pow_nonneg (norm_nonneg _) n) hA_pos.le
        _ ≤ (k : ℝ) * (A * (θ * ‖lam jstar w‖) ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast
                (Finset.card_le_univ (Finset.univ.erase jstar)).trans_eq (Fintype.card_fin k)
        _ = (k : ℝ) * A * θ ^ n * ‖lam jstar w‖ ^ n := by rw [mul_pow]; ring
    have hpow_pos : 0 < ‖lam jstar w‖ ^ n := pow_pos hlamw n
    have hlt_main : ‖∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w) ^ n‖ <
        ‖α jstar w * (lam jstar w) ^ n‖ :=
      hrem.trans_lt ((mul_lt_mul_of_pos_right (hN₀ n hn) hpow_pos).trans
        ((mul_lt_mul_of_pos_right hαw hpow_pos).trans_eq (by rw [norm_mul, norm_pow])))
    intro heval0; rw [hsplit] at heval0
    have hnorm_eq : ‖α jstar w * (lam jstar w) ^ n‖ =
        ‖∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w) ^ n‖ := by
      rw [eq_neg_of_add_eq_zero_left heval0, norm_neg]
    exact hlt_main.ne hnorm_eq.symm
  rw [← PaperLib.Polynomial.rootLimitSet_add_right P N₀,
    PaperLib.Polynomial.mem_rootLimitSet_iff]
  rintro (hev | hacc)
  · obtain ⟨m, hm⟩ := eventually_atTop.mp hev
    exact hne_zero (m + N₀) (Nat.le_add_left N₀ m) x (mem_ball_self hr)
      (by simpa using hm m le_rfl)
  · obtain ⟨w, ⟨hwball, hwS⟩, -⟩ := (accPt_iff_nhds.mp hacc) (ball x r) (ball_mem_nhds x hr)
    obtain ⟨m, hmroot⟩ := mem_iUnion.mp hwS
    exact hne_zero (m + N₀) (Nat.le_add_left N₀ m) w hwball
      (by simpa using aeval_eq_zero_of_mem_rootSet hmroot)

private lemma extract_zero_free_ball_of_not_isLimitOfZeros {P : ℕ → ℂ[X]} {x : ℂ}
    (hx : ¬ IsLimitOfZeros P x) :
    ∃ (ψ : ℕ → ℕ) (r₀ : ℝ), StrictMono ψ ∧ (∀ m, 1 ≤ ψ m) ∧ 0 < r₀ ∧
      ∀ m, ∀ w ∈ ball x r₀, (P (ψ m)).eval w ≠ 0 := by
  rw [isLimitOfZeros_iff_eventually_exists_isRoot_ball] at hx
  rcases not_forall.mp hx with ⟨r₀, hr₀_not⟩
  rcases not_imp.mp hr₀_not with ⟨hr₀, hnot_ev⟩
  have hfreq : ∃ᶠ n in atTop, ∀ w ∈ ball x r₀, (P n).eval w ≠ 0 :=
    (not_eventually.mp hnot_ev).mono fun _ hn w hw hroot ↦ hn ⟨w, hw, hroot⟩
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_ne⟩ := extraction_of_frequently_atTop hfreq
  let ψ : ℕ → ℕ := fun m ↦ ψ₀ (m + 1)
  have hψ_mono : StrictMono ψ := fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1)
  have hψ_ge : ∀ m, 1 ≤ ψ m := fun m ↦ (Nat.le_add_left 1 m).trans (hψ₀_mono.id_le (m + 1))
  exact ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, fun m w hw ↦ hψ₀_ne (m + 1) w hw⟩

private lemma local_bkw_backward_case_one {k : ℕ} (hk : 2 ≤ k) {P : ℕ → ℂ[X]} {x : ℂ} {R : ℝ}
    (hR : 0 < R) (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    (hα_ne : ∀ j, ∃ w ∈ ball x R, α j w ≠ 0)
    {ψ : ℕ → ℕ} {r₀ : ℝ} (hψ_mono : StrictMono ψ) (hr₀ : 0 < r₀)
    (hzero_free : ∀ m, ∀ w ∈ ball x r₀, (P (ψ m)).eval w ≠ 0)
    {jstar : Fin k} (hstrict : ∀ i : Fin k, i ≠ jstar → ‖lam i x‖ < ‖lam jstar x‖)
    (hroot : α jstar x = 0) : False := by
  classical
  have hxR : x ∈ ball x R := mem_ball_self hR
  have hα_punct : ∀ᶠ w in 𝓝[≠] x, α jstar w ≠ 0 := by
    rcases (hα_an jstar x hxR).eventually_eq_zero_or_eventually_ne_zero with hev0 | hpunct
    · exfalso
      rcases hα_ne jstar with ⟨w₀, hw₀R, hfw₀⟩
      exact hfw₀ ((hα_an jstar).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x R).isPreconnected hxR hev0 hw₀R)
    · exact hpunct
  obtain ⟨r₁, hr₁, hα_ne_ball⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hα_punct)
  obtain ⟨θ, r₂, hθ_pos, hθ_lt, hr₂, hr₂R, hdom_ball⟩ :=
    local_exists_nhds_strict_dominant hk hR lam hlam_an hstrict
  let r : ℝ := min r₀ (min r₁ r₂) / 2
  have hmin_pos : 0 < min r₀ (min r₁ r₂) := lt_min hr₀ (lt_min hr₁ hr₂)
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_lt₀ : r < r₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
  have hr_lt₁ : r < r₁ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₂ : r < r₂ :=
    (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr_ltR : r < R := hr_lt₂.trans_le hr₂R
  have hsphere_ne : (sphere x r).Nonempty := ⟨x + (r : ℂ), by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le]⟩
  have hcl_sub : closedBall x r ⊆ ball x R := closedBall_subset_ball hr_ltR
  have hsphere_sub : sphere x r ⊆ ball x R := sphere_subset_closedBall.trans hcl_sub
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := (isCompact_sphere x r).exists_isMinOn hsphere_ne
    (f := fun w ↦ ‖α jstar w‖) ((hα_an jstar).continuousOn.norm.mono hsphere_sub)
  let δ : ℝ := ‖α jstar w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hα_ne_ball
    ((mem_sphere.mp hw_min_mem).trans_lt hr_lt₁) (ne_of_mem_sphere hw_min_mem hr_pos.ne'))
  obtain ⟨w_max, -, hw_max⟩ := (isCompact_sphere x r).exists_isMaxOn hsphere_ne
    (f := fun w ↦ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖)
    ((continuousOn_fun_sum (Finset.univ.erase jstar) fun i _ ↦
      (hα_an i).continuousOn.norm).mono hsphere_sub)
  let A : ℝ := 1 + ∑ i ∈ Finset.univ.erase jstar, ‖α i w_max‖
  have hpow_zero : Tendsto (fun m ↦ A * θ ^ ψ m) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt).comp
      hψ_mono.tendsto_atTop).const_mul A
  obtain ⟨m, hm⟩ := (hpow_zero.eventually (gt_mem_nhds hδ_pos)).exists
  let F : ℂ → ℂ := α jstar
  let Gm : ℂ → ℂ := fun w ↦
    ∑ i ∈ Finset.univ.erase jstar, α i w * (lam i w / lam jstar w) ^ ψ m
  have hF_an : AnalyticOnNhd ℂ F (closedBall x r) := (hα_an jstar).mono hcl_sub
  have hr₂_sub : ball x r₂ ⊆ ball x R := ball_subset_ball hr₂R
  have hGm_diff : DifferentiableOn ℂ Gm (ball x r₂) :=
    differentiableOn_fun_sum (Finset.univ.erase jstar) fun i _ ↦
      ((hα_an i).differentiableOn.mono hr₂_sub).mul
        ((((hlam_an i).differentiableOn.mono hr₂_sub).div
          ((hlam_an jstar).differentiableOn.mono hr₂_sub)
          fun w hw ↦ norm_pos_iff.mp (hdom_ball w hw).1).pow (ψ m))
  have hGm_an : AnalyticOnNhd ℂ Gm (closedBall x r) :=
    (hGm_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr_lt₂)
  have hsphere_lt : ∀ w ∈ sphere x r, ‖Gm w‖ < ‖F w‖ := fun w hw ↦ by
    have hw_r₂ : w ∈ ball x r₂ := mem_ball.mpr ((mem_sphere.mp hw).trans_lt hr_lt₂)
    obtain ⟨hlamw_pos, hdomw⟩ := hdom_ball w hw_r₂
    have hsum_le : ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ ≤ A := by
      have hle := (hw_max hw).out; dsimp [A]; linarith
    calc
      ‖Gm w‖ ≤ ∑ i ∈ Finset.univ.erase jstar,
          ‖α i w‖ * ‖lam i w / lam jstar w‖ ^ ψ m :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ i ∈ Finset.univ.erase jstar, ‖α i w‖ * θ ^ ψ m :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (by rw [norm_div, div_le_iff₀ hlamw_pos]; exact (hdomw i hi).le) _)
              (norm_nonneg _)
      _ = (∑ i ∈ Finset.univ.erase jstar, ‖α i w‖) * θ ^ ψ m := (Finset.sum_mul _ _ _).symm
      _ ≤ A * θ ^ ψ m := mul_le_mul_of_nonneg_right hsum_le (pow_nonneg hθ_pos.le _)
      _ < δ := hm
      _ ≤ ‖F w‖ := hw_min hw
  obtain ⟨w, hw_ball, hw_add⟩ := (TauCeti.rouche_add_exists_eq_zero_iff hF_an hGm_an hsphere_lt).mp
    ⟨x, mem_ball_self hr_pos, hroot⟩
  have hlamw_ne : lam jstar w ≠ 0 :=
    norm_pos_iff.mp (hdom_ball w (ball_subset_ball hr_lt₂.le hw_ball)).1
  have heval_eq : (P (ψ m)).eval w = (F w + Gm w) * (lam jstar w) ^ ψ m := by
    rw [heval (ψ m) w (ball_subset_ball hr_ltR.le hw_ball),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    simp only [F, Gm]; rw [add_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlamw_ne)]
  exact hzero_free m w (ball_subset_ball hr_lt₀.le hw_ball)
    (by rw [heval_eq, hw_add, zero_mul])

private lemma local_exists_montel_root_limit {k : ℕ} {P : ℕ → ℂ[X]} {x : ℂ} {R : ℝ}
    (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    {r : ℝ} (hr_pos : 0 < r) (hr_ltR : r < R) {ψ : ℕ → ℕ} (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hzero_free : ∀ m, ∀ w ∈ ball x r, (P (ψ m)).eval w ≠ 0) :
    ∃ (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ) (g : ℂ → ℂ),
      (∀ m, EqOn (fun w ↦ G m w ^ ψ m) (fun w ↦ (P (ψ m)).eval w) (ball x r)) ∧
      StrictMono φ ∧ DifferentiableOn ℂ g (ball x r) ∧
      TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g atTop (ball x r) := by
  let U : Set ℂ := ball x r
  have hcl_sub : closedBall x r ⊆ ball x R := closedBall_subset_ball hr_ltR
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr_pos⟩
    exact SimplyConnectedSpace.ofContractible _
  have hroot_exists : ∀ m : ℕ, ∃ gm : ℂ → ℂ,
      DifferentiableOn ℂ gm U ∧ EqOn (fun w ↦ gm w ^ ψ m) (fun w ↦ (P (ψ m)).eval w) U :=
    fun m ↦ by
      have hfm_ne : (0 : ℂ) ∉ (fun w ↦ (P (ψ m)).eval w) '' U := by
        rintro ⟨w, hw, hw0⟩; exact hzero_free m w hw hw0
      have hψm_ne : ψ m ≠ 0 := by have := hψ_ge m; omega
      exact TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
        (P (ψ m)).differentiable.differentiableOn hfm_ne hψm_ne
  choose G hG_diff hG_pow using hroot_exists
  obtain ⟨wα, -, hwα_max⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖α l w‖)
    ((continuousOn_fun_sum Finset.univ fun l _ ↦ (hα_an l).continuousOn.norm).mono hcl_sub)
  obtain ⟨wlam, -, hwlam_max⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr_pos.le) (f := fun w ↦ ∑ l : Fin k, ‖lam l w‖)
    ((continuousOn_fun_sum Finset.univ fun l _ ↦ (hlam_an l).continuousOn.norm).mono hcl_sub)
  let Cα : ℝ := 1 + ∑ l : Fin k, ‖α l wα‖
  let Clam : ℝ := 1 + ∑ l : Fin k, ‖lam l wlam‖
  have hCα_ge : 1 ≤ Cα := by
    have : 0 ≤ ∑ l : Fin k, ‖α l wα‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Cα]; linarith
  have hClam_ge : 1 ≤ Clam := by
    have : 0 ≤ ∑ l : Fin k, ‖lam l wlam‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [Clam]; linarith
  let B : ℝ := Cα * Clam
  have hB_nn : 0 ≤ B := mul_nonneg (zero_le_one.trans hCα_ge) (zero_le_one.trans hClam_ge)
  have hG_bound : ∀ m : ℕ, ∀ w ∈ U, ‖G m w‖ ≤ B := fun m w hw ↦ by
    have hw_cl : w ∈ closedBall x r := ball_subset_closedBall hw
    have hsum_α : ∑ l : Fin k, ‖α l w‖ ≤ Cα := by
      have hle := (hwα_max hw_cl).out; dsimp [Cα]; linarith
    have h_each_lam : ∀ l : Fin k, ‖lam l w‖ ≤ Clam := fun l ↦ by
      have h1 := Finset.single_le_sum (f := fun i ↦ ‖lam i w‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
      have h2 := (hwlam_max hw_cl).out; dsimp [Clam]; linarith
    have hClam_nn : 0 ≤ Clam := zero_le_one.trans hClam_ge
    have hGw : G m w ^ ψ m = (P (ψ m)).eval w := hG_pow m hw
    have hpow_le : ‖G m w‖ ^ ψ m ≤ B ^ ψ m := by
      rw [← norm_pow, hGw, heval (ψ m) w (hcl_sub hw_cl)]
      calc
        ‖∑ l : Fin k, α l w * (lam l w) ^ ψ m‖
            ≤ ∑ l : Fin k, ‖α l w‖ * ‖lam l w‖ ^ ψ m :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ l : Fin k, ‖α l w‖ * Clam ^ ψ m :=
              Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (h_each_lam l) _) (norm_nonneg _)
        _ = (∑ l : Fin k, ‖α l w‖) * Clam ^ ψ m := (Finset.sum_mul _ _ _).symm
        _ ≤ Cα * Clam ^ ψ m := mul_le_mul_of_nonneg_right hsum_α (pow_nonneg hClam_nn _)
        _ ≤ Cα ^ ψ m * Clam ^ ψ m := mul_le_mul_of_nonneg_right
              (by simpa using pow_le_pow_right₀ hCα_ge (hψ_ge m)) (pow_nonneg hClam_nn _)
        _ = B ^ ψ m := by rw [← mul_pow]
    have hψm_ne : ψ m ≠ 0 := by have := hψ_ge m; omega
    exact le_of_pow_le_pow_left₀ hψm_ne hB_nn hpow_le
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_conv⟩ := TauCeti.montel isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bound)
  exact ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩

private lemma local_bkw_backward_case_two {k : ℕ} {P : ℕ → ℂ[X]} {x : ℂ} {R : ℝ} (hR : 0 < R)
    (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    (hα_ne : ∀ j, ∃ w ∈ ball x R, α j w ≠ 0)
    (hlam_ne : ∀ j, ∃ w ∈ ball x R, lam j w ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ¬ EqOn (lam i) (fun w ↦ ω * lam j w) (ball x R))
    {ψ : ℕ → ℕ} {r₀ : ℝ}
    (hψ_mono : StrictMono ψ) (hψ_ge : ∀ m, 1 ≤ ψ m) (hr₀ : 0 < r₀)
    (hzero_free : ∀ m, ∀ w ∈ ball x r₀, (P (ψ m)).eval w ≠ 0)
    {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀) (heq₀ : ‖lam i₀ x‖ = ‖lam j₀ x‖)
    (hmax₀ : ∀ l : Fin k, ‖lam l x‖ ≤ ‖lam i₀ x‖) : False := by
  classical
  have hxR : x ∈ ball x R := mem_ball_self hR
  let M : ℝ := ‖lam i₀ x‖
  rcases eq_or_lt_of_le (norm_nonneg (lam i₀ x)) with hM0 | hM_pos
  · have hall0 : ∀ l : Fin k, lam l x = 0 := fun l ↦
      norm_eq_zero.mp (le_antisymm ((hmax₀ l).trans_eq hM0.symm) (norm_nonneg _))
    have hψ0 : ψ 0 ≠ 0 := by have := hψ_ge 0; omega
    exact hzero_free 0 x (mem_ball_self hr₀)
      (by rw [heval (ψ 0) x hxR]; simp [hall0, zero_pow hψ0])
  · let S : Finset (Fin k) := Finset.univ.filter fun l ↦ ‖lam l x‖ = M
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq₀.symm⟩
    have hSne : S.Nonempty := ⟨i₀, hi₀S⟩
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    let m_sub : ℝ := Finset.univ.sup' huniv_ne fun l ↦ if l ∈ S then (0 : ℝ) else ‖lam l x‖
    have hm_sub_nn : 0 ≤ m_sub := by
      simpa [hi₀S] using Finset.le_sup'
        (fun l ↦ if l ∈ S then (0 : ℝ) else ‖lam l x‖) (Finset.mem_univ i₀)
    have hm_sub_lt : m_sub < M := by
      rw [Finset.sup'_lt_iff huniv_ne]; intro l _
      by_cases hlS : l ∈ S
      · simp only [hlS, ↓reduceIte]; exact hM_pos
      · simp only [hlS, ↓reduceIte]
        exact lt_of_le_of_ne (hmax₀ l) fun h ↦ hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
    let M' : ℝ := (m_sub + M) / 2
    have hM'_pos : 0 < M' := by dsimp [M']; linarith
    have hM'_lt : M' < M := by dsimp [M']; linarith
    have hSc_lt_M' : ∀ l ∉ S, ‖lam l x‖ < M' := fun l hl ↦ by
      have hle : ‖lam l x‖ ≤ m_sub := by
        simpa [hl] using Finset.le_sup'
          (fun i ↦ if i ∈ S then (0 : ℝ) else ‖lam i x‖) (Finset.mem_univ l)
      dsimp [M']; linarith
    let M₁ : ℝ := (M' + M) / 2
    have hM₁_gt : M' < M₁ := by dsimp [M₁]; linarith
    have hM₁_pos : 0 < M₁ := hM'_pos.trans hM₁_gt
    have hev_S : ∀ᶠ w in 𝓝 x, ∀ l ∈ S, M₁ < ‖lam l w‖ := by
      rw [Finset.eventually_all]; intro l hl
      have hlz : M₁ < ‖lam l x‖ := by rw [(Finset.mem_filter.mp hl).2]; dsimp [M₁]; linarith
      exact ((hlam_an l x hxR).continuousAt.norm).eventually (lt_mem_nhds hlz)
    have hev_Sc : ∀ᶠ w in 𝓝 x, ∀ l ∉ S, ‖lam l w‖ < M' := by
      have : ∀ᶠ w in 𝓝 x, ∀ l ∈ Sᶜ, ‖lam l w‖ < M' := by
        rw [Finset.eventually_all]
        exact fun l hl ↦ ((hlam_an l x hxR).continuousAt.norm).eventually
          (gt_mem_nhds (hSc_lt_M' l (Finset.mem_compl.mp hl)))
      exact this.mono fun w hw l hl ↦ hw l (Finset.mem_compl.mpr hl)
    obtain ⟨r₁, hr₁, hsep_ball⟩ := Metric.eventually_nhds_iff.mp (hev_S.and hev_Sc)
    let r : ℝ := min r₀ (min r₁ R) / 2
    have hmin_pos : 0 < min r₀ (min r₁ R) := lt_min hr₀ (lt_min hr₁ hR)
    have hr_pos : 0 < r := half_pos hmin_pos
    have hr_lt₀ : r < r₀ := (half_lt_self hmin_pos).trans_le (min_le_left _ _)
    have hr_lt₁ : r < r₁ :=
      (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_ltR : r < R :=
      (half_lt_self hmin_pos).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let U : Set ℂ := ball x r
    have hUR : U ⊆ ball x R := ball_subset_ball hr_ltR.le
    have hx_U : x ∈ U := mem_ball_self hr_pos
    have hS_lower : ∀ l ∈ S, ∀ w ∈ U, M₁ < ‖lam l w‖ := fun l hl w hw ↦
      (hsep_ball ((mem_ball.mp hw).trans hr_lt₁)).1 l hl
    have hSc_upper : ∀ l ∉ S, ∀ w ∈ U, ‖lam l w‖ < M' := fun l hl w hw ↦
      (hsep_ball ((mem_ball.mp hw).trans hr_lt₁)).2 l hl
    obtain ⟨G, φ, g, hG_pow, hφ_mono, hg_diff, hg_conv⟩ :=
      local_exists_montel_root_limit α lam hα_an hlam_an heval hr_pos hr_ltR hψ_ge fun m w hw ↦
        hzero_free m w (ball_subset_ball hr_lt₀.le hw)
    let allPairs : Finset (Fin k × Fin k) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    let D : Set ℂ :=
      (⋂ l ∈ (Finset.univ : Finset (Fin k)), {w ∈ ball x R | α l w ≠ 0}) ∩
        ⋂ p ∈ allPairs, {w ∈ ball x R | ‖lam p.1 w‖ ≠ ‖lam p.2 w‖}
    have hD_meets : LocalMeetsBallsIn U D :=
      (localMeetsBallsIn_biInter Finset.univ fun l _ ↦
        localMeetsBallsIn_analytic_ne_zero hUR (hα_an l) (hα_ne l)).inter
        (localMeetsBallsIn_biInter allPairs fun p hp ↦
          localMeetsBallsIn_analytic_norm_ne hUR (hlam_an p.1) (hlam_an p.2) (hlam_ne p.2)
            (hnondeg p.1 p.2 (Finset.mem_filter.mp hp).2))
    let Φ : ℂ → ℝ := fun w ↦ S.sup' hSne fun l ↦ ‖lam l w‖
    have hg_eq_on_D : ∀ w ∈ U ∩ D, ‖g w‖ = Φ w := by
      intro w ⟨hwU, hwD_α, hwD_pair⟩
      obtain ⟨jstar, hjstarS, hjstar_max⟩ := Finset.exists_max_image S (fun l ↦ ‖lam l w‖) hSne
      have hΦw : Φ w = ‖lam jstar w‖ :=
        le_antisymm ((Finset.sup'_le_iff hSne _).mpr hjstar_max)
          (Finset.le_sup' (fun l ↦ ‖lam l w‖) hjstarS)
      rw [hΦw]
      have hdom_w : ∀ l : Fin k, l ≠ jstar → ‖lam l w‖ < ‖lam jstar w‖ := fun l hlj ↦ by
        by_cases hlS : l ∈ S
        · have hp_mem : (l, jstar) ∈ allPairs := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlj⟩
          exact lt_of_le_of_ne (hjstar_max l hlS) (((mem_iInter₂.mp hwD_pair) (l, jstar) hp_mem).2)
        · exact (hSc_upper l hlS w hwU).trans (hM₁_gt.trans (hS_lower jstar hjstarS w hwU))
      have hpow_w : ∀ m, G (φ m) w ^ ψ (φ m) =
          ∑ l : Fin k, α l w * (lam l w) ^ ψ (φ m) := fun m ↦ by
        have hGm : G (φ m) w ^ ψ (φ m) = (P (ψ (φ m))).eval w := hG_pow (φ m) hwU
        rw [hGm, heval (ψ (φ m)) w (hUR hwU)]
      exact local_norm_limit_eq_of_unique_dominant α lam w (hψ_mono.comp hφ_mono).tendsto_atTop
        (hg_conv.tendsto_at hwU).norm hpow_w
        (((mem_iInter₂.mp hwD_α) jstar (Finset.mem_univ _)).2)
        (hM₁_pos.trans (hS_lower jstar hjstarS w hwU)) hdom_w
    have hg_eq_Φ : ∀ w ∈ U, ‖g w‖ = Φ w :=
      eqOn_of_localMeetsBallsIn isOpen_ball hD_meets hg_diff.continuousOn.norm
        ((continuousOn_fun_sup' hSne fun l _ ↦ (hlam_an l).continuousOn.norm).mono hUR) hg_eq_on_D
    have hg_ne_zero : ∀ w ∈ U, g w ≠ 0 := fun w hw ↦ norm_pos_iff.mp <| by
      rw [hg_eq_Φ w hw]
      exact (hM₁_pos.trans (hS_lower i₀ hi₀S w hw)).trans_le
        (Finset.le_sup' (fun l ↦ ‖lam l w‖) hi₀S)
    have hΦ_x : Φ x = M := le_antisymm
      ((Finset.sup'_le_iff hSne _).mpr fun l hl ↦ ((Finset.mem_filter.mp hl).2).le)
      ((Finset.le_sup' (fun l ↦ ‖lam l x‖) hi₀S).trans_eq' rfl)
    have hconst_of_mem : ∀ l ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ w ∈ U, lam l w = c * g w := fun l hlS ↦ by
      let q : ℂ → ℂ := fun w ↦ lam l w / g w
      have hq_diff : DifferentiableOn ℂ q U :=
        ((hlam_an l).differentiableOn.mono hUR).div hg_diff hg_ne_zero
      have hq_x : ‖q x‖ = 1 := by
        rw [norm_div, (Finset.mem_filter.mp hlS).2, hg_eq_Φ x hx_U, hΦ_x, div_self hM_pos.ne']
      have hq_max : IsMaxOn (norm ∘ q) U x := fun w hw ↦ by
        change ‖q w‖ ≤ ‖q x‖
        rw [hq_x, norm_div, div_le_one (norm_pos_iff.mpr (hg_ne_zero w hw)), hg_eq_Φ w hw]
        exact Finset.le_sup' (fun i ↦ ‖lam i w‖) hlS
      have hq_eq : EqOn q (Function.const ℂ (q x)) U :=
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball x r).isPreconnected
          isOpen_ball hq_diff hx_U hq_max
      refine ⟨q x, hq_x, fun w hw ↦ ?_⟩
      have hqw : q w = q x := hq_eq hw
      rw [← div_mul_cancel₀ (lam l w) (hg_ne_zero w hw), ← hqw]
    obtain ⟨c₁, hc₁_norm, hc₁_eq⟩ := hconst_of_mem i₀ hi₀S
    obtain ⟨c₂, hc₂_norm, hc₂_eq⟩ := hconst_of_mem j₀ hj₀S
    let ω : ℂ := c₁ / c₂
    have hω_norm : ‖ω‖ = 1 := by rw [norm_div, hc₁_norm, hc₂_norm, div_one]
    have hc₂_ne : c₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂_norm]; exact one_ne_zero)
    have hev_lam : lam i₀ =ᶠ[𝓝 x] fun w ↦ ω * lam j₀ w :=
      Eventually.mp (ball_mem_nhds x hr_pos) (Eventually.of_forall fun w hw ↦ by
        dsimp only; rw [hc₁_eq w hw, hc₂_eq w hw, ← mul_assoc, div_mul_cancel₀ _ hc₂_ne])
    exact hnondeg i₀ j₀ hij₀ ω hω_norm
      ((hlam_an i₀).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const.mul (hlam_an j₀)) (convex_ball x R).isPreconnected hxR hev_lam)

/-! ### Main local analytic BKW theorem and global specialization -/

/-- **Local Analytic Beraha--Kahane--Weiss Theorem.** Let `k ≥ 2`, let `P : ℕ → ℂ[X]` be a
sequence of complex polynomials, and suppose that on an open disk `Metric.ball x R` (`0 < R`)
there exist analytic functions `α, lam : Fin k → ℂ → ℂ` such that
`(P n).eval w = ∑ j, α j w * (lam j w) ^ n` for all `w ∈ Metric.ball x R`, none of `α j` or
`lam j` vanishes identically on `Metric.ball x R`, and no two distinct branches `lam i`, `lam j`
satisfy `lam i w = ω * lam j w` identically on `Metric.ball x R` for a unimodular constant
`‖ω‖ = 1`. Then `IsLimitOfZeros P x` holds if and only if either a strictly dominant branch
vanishes in `α j x = 0`, or at least two distinct branches tie for the maximum modulus at `x`. -/
theorem beraha_kahane_weiss_local_analytic {k : ℕ} (hk : 2 ≤ k) (P : ℕ → ℂ[X]) (x : ℂ)
    {R : ℝ} (hR : 0 < R) (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    (hα_ne : ∀ j, ∃ w ∈ ball x R, α j w ≠ 0)
    (hlam_ne : ∀ j, ∃ w ∈ ball x R, lam j w ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ¬ EqOn (lam i) (fun w ↦ ω * lam j w) (ball x R)) :
    IsLimitOfZeros P x ↔
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖lam i x‖ < ‖lam j x‖) ∧ α j x = 0) ∨
      (∃ i j : Fin k, i ≠ j ∧ ‖lam i x‖ = ‖lam j x‖ ∧ ∀ l : Fin k, ‖lam l x‖ ≤ ‖lam i x‖) := by
  constructor
  · intro hlim; by_contra hnot
    exact local_bkw_forward hk hR α lam hα_an hlam_an heval hnot
      (mem_rootLimitSet_of_isLimitOfZeros hlim)
  · intro hrhs; by_contra hnot_lim
    obtain ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, hzero_free⟩ :=
      extract_zero_free_ball_of_not_isLimitOfZeros hnot_lim
    rcases hrhs with ⟨jstar, hstrict, hroot⟩ | ⟨i₀, j₀, hij₀, heq₀, hmax₀⟩
    · exact local_bkw_backward_case_one hk hR α lam hα_an hlam_an heval hα_ne
        hψ_mono hr₀ hzero_free hstrict hroot
    · exact local_bkw_backward_case_two hR α lam hα_an hlam_an heval hα_ne hlam_ne hnondeg
        hψ_mono hψ_ge hr₀ hzero_free hij₀ heq₀ hmax₀

/-- Under the hypotheses of `Polynomial.beraha_kahane_weiss_local_analytic`,
`Polynomial.IsLimitOfZeros P x` and `x ∈ PaperLib.Polynomial.rootLimitSet P` are equivalent. -/
theorem isLimitOfZeros_iff_mem_rootLimitSet_of_local_analytic {k : ℕ} (hk : 2 ≤ k)
    (P : ℕ → ℂ[X]) (x : ℂ) {R : ℝ} (hR : 0 < R) (α lam : Fin k → ℂ → ℂ)
    (hα_an : ∀ j, AnalyticOnNhd ℂ (α j) (ball x R))
    (hlam_an : ∀ j, AnalyticOnNhd ℂ (lam j) (ball x R))
    (heval : ∀ n, ∀ w ∈ ball x R, (P n).eval w = ∑ j : Fin k, α j w * (lam j w) ^ n)
    (hα_ne : ∀ j, ∃ w ∈ ball x R, α j w ≠ 0)
    (hlam_ne : ∀ j, ∃ w ∈ ball x R, lam j w ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ¬ EqOn (lam i) (fun w ↦ ω * lam j w) (ball x R)) :
    IsLimitOfZeros P x ↔ x ∈ PaperLib.Polynomial.rootLimitSet P := by
  refine ⟨mem_rootLimitSet_of_isLimitOfZeros, fun hmem ↦ ?_⟩
  rw [beraha_kahane_weiss_local_analytic hk P x hR α lam hα_an hlam_an heval hα_ne hlam_ne hnondeg]
  by_contra hnot
  exact local_bkw_forward hk hR α lam hα_an hlam_an heval hnot hmem

private lemma exists_eval_ne_zero_on_ball_of_ne_zero {p : ℂ[X]} (hp : p ≠ 0) (x : ℂ) :
    ∃ w ∈ ball x 1, p.eval w ≠ 0 := by
  by_contra! hall
  let ι : ℕ → ℂ := fun n ↦ x + ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have h2 : (1 : ℝ) / ((m : ℝ) + 2) = 1 / ((n : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have := (div_eq_div_iff hm2.ne' hn2.ne').mp h2
    exact_mod_cast add_right_cancel (by linarith : (m : ℝ) + 2 = (n : ℝ) + 2)
  have hmem : range ι ⊆ (p.rootSet ℂ : Set ℂ) := by
    rintro _ ⟨n, rfl⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    have hball : ι n ∈ ball x 1 := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hpos.le]
      exact div_lt_self zero_lt_one hn2
    rw [mem_rootSet_of_ne hp, coe_aeval_eq_eval]
    exact hall (ι n) hball
  exact (p.rootSet_finite ℂ).not_infinite ((infinite_range_of_injective hinj).mono hmem)

/-- **Beraha--Kahane--Weiss Theorem (`Polynomial.IsLimitOfZeros` polynomial form).** Let `k ≥ 2`
and let `α, lam : Fin k → ℂ[X]` be families of nonzero polynomials with
`lam i ≠ Polynomial.C ω * lam j` for all `i ≠ j` and `‖ω‖ = 1`. Then `x` is a limit of zeros of
`fun n ↦ ∑ j, α j * lam j ^ n` if and only if either a strictly dominant index vanishes in
`(α j).IsRoot x`, or at least two distinct indices tie for the maximum modulus at `x`. -/
theorem beraha_kahane_weiss_isLimitOfZeros {k : ℕ} (hk : 2 ≤ k) (α lam : Fin k → ℂ[X])
    (hα : ∀ j, α j ≠ 0) (hlam : ∀ j, lam j ≠ 0)
    (hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → lam i ≠ Polynomial.C ω * lam j) (x : ℂ) :
    IsLimitOfZeros (fun n ↦ ∑ j : Fin k, α j * lam j ^ n) x ↔
      (∃ j : Fin k, (∀ i : Fin k, i ≠ j → ‖(lam i).eval x‖ < ‖(lam j).eval x‖) ∧
        (α j).IsRoot x) ∨
      (∃ i j : Fin k, i ≠ j ∧ ‖(lam i).eval x‖ = ‖(lam j).eval x‖ ∧
        ∀ l : Fin k, ‖(lam l).eval x‖ ≤ ‖(lam i).eval x‖) := by
  refine beraha_kahane_weiss_local_analytic hk (fun n ↦ ∑ j : Fin k, α j * lam j ^ n) x zero_lt_one
    (fun j w ↦ (α j).eval w) (fun j w ↦ (lam j).eval w)
    (fun j ↦ (α j).differentiable.differentiableOn.analyticOnNhd isOpen_ball)
    (fun j ↦ (lam j).differentiable.differentiableOn.analyticOnNhd isOpen_ball)
    (fun n w _ ↦ by simp [eval_finsetSum])
    (fun j ↦ exists_eval_ne_zero_on_ball_of_ne_zero (hα j) x)
    (fun j ↦ exists_eval_ne_zero_on_ball_of_ne_zero (hlam j) x)
    (fun i j hij ω hω heq ↦ ?_)
  obtain ⟨w, hw, hne⟩ :=
    exists_eval_ne_zero_on_ball_of_ne_zero (sub_ne_zero.mpr (hnondeg i j hij ω hω)) x
  apply hne; simp only [eval_sub, eval_mul, eval_C]
  exact sub_eq_zero.mpr (heq hw)

/-! ### Benchmark evaluation and sharpness witnesses -/

/-- The point `z : ℂ` is a limit of zeros of `fun n ↦ 1 + X ^ n` if and only if `‖z‖ = 1`. -/
theorem isLimitOfZeros_one_add_X_pow_iff (z : ℂ) :
    IsLimitOfZeros (fun n ↦ 1 + (Polynomial.X : ℂ[X]) ^ n) z ↔ ‖z‖ = 1 := by
  let α : Fin 2 → ℂ[X] := ![1, 1]
  let lam : Fin 2 → ℂ[X] := ![1, Polynomial.X]
  have hα : ∀ j, α j ≠ 0 := fun j ↦ by fin_cases j <;> simp [α]
  have hlam : ∀ j, lam j ≠ 0 := fun j ↦ by fin_cases j <;> simp [lam, X_ne_zero]
  have hnondeg : ∀ i j, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 → lam i ≠ Polynomial.C ω * lam j := by
    intro i j hij ω hω heq
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (have hdeg := congrArg natDegree heq
         simp [lam, natDegree_C_mul hω_ne] at hdeg)
  rw [show (fun n ↦ 1 + (Polynomial.X : ℂ[X]) ^ n) = fun n ↦ ∑ j : Fin 2, α j * lam j ^ n from
    _root_.funext fun _ ↦ by simp [Fin.sum_univ_two, α, lam]]
  rw [beraha_kahane_weiss_isLimitOfZeros (by omega) α lam hα hlam hnondeg z]
  refine ⟨?_, fun hz ↦
    Or.inr ⟨0, 1, by decide, by simp [lam, hz], fun l ↦ by fin_cases l <;> simp [lam, hz]⟩⟩
  rintro (⟨j, -, hroot⟩ | ⟨i, j, hij, heq, -⟩)
  · fin_cases j <;> simp [α] at hroot
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simpa [lam] using heq.symm | simpa [lam] using heq

/-- No complex number is a limit of zeros of the alternating constant sequence `1 + (-1) ^ n`,
witnessing the necessity of pairwise non-proportionality for `Polynomial.IsLimitOfZeros`. -/
theorem not_isLimitOfZeros_one_add_neg_one_pow (z : ℂ) :
    ¬ IsLimitOfZeros (fun n ↦ 1 + (-1 : ℂ[X]) ^ n) z := by
  intro h
  have hmem := mem_rootLimitSet_of_isLimitOfZeros h
  rw [PaperLib.Polynomial.rootLimitSet_one_add_neg_one_pow] at hmem
  exact hmem

/-- For the single-term sequence `X ^ n` (`k = 1`), `0` is a limit of zeros even though neither
branch-dominance condition holds. -/
theorem isLimitOfZeros_X_pow_zero :
    IsLimitOfZeros (fun n ↦ (Polynomial.X : ℂ[X]) ^ n) 0 := by
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simp [IsRoot.def, zero_pow (by omega : n ≠ 0)]

end Polynomial
