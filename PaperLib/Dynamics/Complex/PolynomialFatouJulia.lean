module

public import PaperLib.Dynamics.Complex.PolynomialConnectivity

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Covering.Proper

/-!
# General Polynomial Fatou–Julia Connectedness, Fatou Dust, and Cubic Sharpness

This module completes the general Fatou–Julia connectedness theory for complex polynomials of
degree $d \ge 2$ over `PaperLib.Dynamics.Complex.PolynomialConnectivity`,
`PaperLib.Dynamics.Complex.PolynomialLemniscate`, and
`PaperLib.SetTheory.Descriptive.CantorEngelking`:

1. **Iterate critical points & Fatou–Julia connectedness criterion**:
   The critical locus of $P^{[n]}$ equals $\bigcup_{k=0}^{n-1} (P^{[k]})^{-1}(\mathrm{Crit}(P))$
   (`Polynomial.mem_criticalPoints_polyIterate`, `Polynomial.criticalPoints_polyIterate`).
   Consequently, for $\mathrm{natDegree}(P) \ge 2$, $K(P)$ is connected if and only if
   $\mathcal{J}(P)$ is connected, if and only if every critical point $c \in \mathrm{Crit}(P)$
   belongs to $K(P)$ (`Polynomial.isConnected_filledJuliaSet_iff`,
   `Polynomial.isConnected_juliaSet_iff`), specializing to the unicritical Julia-set
   connectedness equivalence `Complex.isConnected_juliaSet_unicriticalPoly_iff`.
2. **General Fatou dust sufficiency**:
   When $\mathrm{Crit}(P) \cap K(P) = \emptyset$, uniform Schwarz–Pick contraction on the
   simply connected components of an escaping critical-value-free exhaustion $U_N$ shrinks every
   component diameter to $0$, while degree-$d$ unbranched pullbacks ensure perfection. Thus
   $K(P) = \mathcal{J}(P)$ is a Cantor set, totally disconnected, and homeomorphic to
   `ℕ → Bool` (`Polynomial.isCantorSet_filledJuliaSet_of_disjoint_criticalPoints`,
   `Polynomial.isCantorSet_juliaSet_of_disjoint_criticalPoints`,
   `Polynomial.isTotallyDisconnected_juliaSet_of_disjoint_criticalPoints`,
   `Polynomial.nonempty_homeomorph_cantorSpace_juliaSet_of_disjoint_criticalPoints`),
   specializing to `Complex.isCantorSet_juliaSet_unicriticalPoly_iff`.
3. **Degree-$3$ sharpness counterexample**:
   For $P(X) = X^3 - 300 X + 1980 \in \mathbb{C}[X]$, $\mathrm{Crit}(P) = \{10, -10\}$ with
   $10 \in K(P)$ and $-10 \notin K(P)$, yet $\mathcal{J}(P) = K(P)$ is a Cantor set and totally
   disconnected via semiconjugacy $P \circ S = S \circ G$ with $G(X) = X^3 - 30 X$ and
   $S(X) = X^2 - 20$
   (`Polynomial.isCantorSet_juliaSet_X_cube_sub_three_hundred_X_add_1980`,
   `Polynomial.exists_cubic_isTotallyDisconnected_juliaSet_and_mem_criticalPoints_filledJuliaSet`).

## Main declarations

- `Polynomial.mem_criticalPoints_polyIterate`, `Polynomial.criticalPoints_polyIterate`,
  `Polynomial.isConnected_filledJuliaSet_iff`, `Polynomial.isConnected_juliaSet_iff`,
  `Complex.isConnected_juliaSet_unicriticalPoly_iff`
- `Polynomial.interior_filledJuliaSet_eq_empty_of_isTotallyDisconnected`,
  `Polynomial.juliaSet_eval_eq_filledJuliaSet_of_isTotallyDisconnected`,
  `Polynomial.isCantorSet_filledJuliaSet_of_disjoint_criticalPoints`,
  `Polynomial.juliaSet_eval_eq_filledJuliaSet_of_disjoint_criticalPoints`,
  `Polynomial.isCantorSet_juliaSet_of_disjoint_criticalPoints`,
  `Polynomial.isTotallyDisconnected_juliaSet_of_disjoint_criticalPoints`,
  `Polynomial.nonempty_homeomorph_cantorSpace_juliaSet_of_disjoint_criticalPoints`,
  `Complex.isCantorSet_juliaSet_unicriticalPoly_iff`
- `Polynomial.isCantorSet_juliaSet_X_cube_sub_three_hundred_X_add_1980`,
  `Polynomial.exists_cubic_isTotallyDisconnected_juliaSet_and_mem_criticalPoints_filledJuliaSet`

## References

* Rui-Xi Wang, *$p$-adic alternated Julia sets*, arXiv:2507.02133 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Polynomial Set Topology
open scoped Polynomial Topology

namespace Polynomial

/-! ### Part 3: Iterate Critical Points and General Fatou–Julia Connectedness -/

section ConnectednessCharacterization

/-- A point $z \in \mathbb{C}$ is a critical point of $P^{[n]}$ if and only if $P^{[k]}(z) \in
\mathrm{Crit}(P)$ for some $0 \le k < n$. -/
theorem mem_criticalPoints_polyIterate {P : ℂ[X]} {n : ℕ} {z : ℂ} :
    z ∈ (P.polyIterate n).criticalPoints ↔ ∃ k < n, P.eval^[k] z ∈ P.criticalPoints := by
  induction n with
  | zero =>
    simp [mem_criticalPoints]
  | succ n ih =>
    have hstep : z ∈ (P.polyIterate (n + 1)).criticalPoints ↔
        (P.polyIterate n).eval z ∈ P.criticalPoints ∨ z ∈ (P.polyIterate n).criticalPoints := by
      rw [mem_criticalPoints, polyIterate_succ, derivative_comp, eval_mul, eval_comp,
        mul_eq_zero, ← mem_criticalPoints, ← mem_criticalPoints, or_comm]
    rw [hstep, ih, eval_polyIterate]
    constructor
    · intro h
      rcases h with h | h
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · obtain ⟨k, hk, hkc⟩ := h
        exact ⟨k, Nat.lt_succ_of_lt hk, hkc⟩
    · rintro ⟨k, hk, hkc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, hkc⟩
      · exact Or.inl hkc

/-- The critical locus of $P^{[n]}$ equals $\bigcup_{k < n} (P^{[k]})^{-1}(\mathrm{Crit}(P))$. -/
theorem criticalPoints_polyIterate (P : ℂ[X]) (n : ℕ) :
    (P.polyIterate n).criticalPoints = ⋃ k < n, (P.eval^[k]) ⁻¹' P.criticalPoints := by
  ext z
  simp only [mem_criticalPoints_polyIterate, mem_iUnion, mem_preimage, exists_prop]

private lemma not_isConnected_of_isCantorSet_aux {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : Descriptive.IsCantorSet C) : ¬ IsConnected C := fun hconn ↦ by
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨y, ⟨_, hyC⟩, hyx⟩ := accPt_iff_nhds.mp (hC.perfect.preperfect x hx) univ Filter.univ_mem
  exact hyx (hC.isTotallyDisconnected C Subset.rfl hconn.isPreconnected hyC hx)

private lemma closure_preimage_polyIterate_ball_subset {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (n : ℕ) :
    closure ((P.polyIterate (n + 1)).eval ⁻¹' ball (0 : ℂ) P.escapeRadius) ⊆
      (P.polyIterate n).eval ⁻¹' ball (0 : ℂ) P.escapeRadius := fun z hz ↦ by
  have hcl : z ∈ (P.polyIterate (n + 1)).eval ⁻¹' closedBall (0 : ℂ) P.escapeRadius :=
    closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage (P.polyIterate (n + 1)).continuous) hz
  have hle : ‖P.eval ((P.polyIterate n).eval z)‖ ≤ P.escapeRadius := by
    simpa only [mem_preimage, polyIterate_succ, eval_comp, mem_closedBall_zero_iff] using hcl
  by_contra hnot
  have hge : P.escapeRadius ≤ ‖(P.polyIterate n).eval z‖ :=
    not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
  linarith [P.two_mul_norm_le_norm_eval hd hge, P.escapeRadius_pos]

private lemma filledJuliaSet_eq_iInter_preimage_ball {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    P.filledJuliaSet = ⋂ n, (P.polyIterate n).eval ⁻¹' ball (0 : ℂ) P.escapeRadius := by
  ext z
  rw [mem_iInter, P.mem_filledJuliaSet_iff_forall_norm_iterate_le hd]
  constructor
  · intro h n
    have hsucc := h (n + 1)
    rw [mem_preimage, mem_ball_zero_iff, eval_polyIterate]
    by_contra hnot
    have hge : P.escapeRadius ≤ ‖P.eval^[n] z‖ := not_lt.mp hnot
    have h2 := P.two_mul_norm_le_norm_eval hd hge
    rw [Function.iterate_succ_apply' P.eval n z] at hsucc
    linarith [P.escapeRadius_pos]
  · intro h n
    exact (mem_ball_zero_iff.mp (by simpa [eval_polyIterate] using h n)).le

/-- **General Fatou–Julia connectedness theorem** (filled Julia set form): for any polynomial
$P \in \mathbb{C}[X]$ of degree $\mathrm{natDegree}(P) \ge 2$, $K(P)$ is connected if and only if
$\mathrm{Crit}(P) \subseteq K(P)$. -/
theorem isConnected_filledJuliaSet_iff {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsConnected P.filledJuliaSet ↔ P.criticalPoints ⊆ P.filledJuliaSet := by
  let U : ℕ → Set ℂ := fun n ↦ (P.polyIterate n).eval ⁻¹' ball (0 : ℂ) P.escapeRadius
  have hU_sub : ∀ n, closure (U (n + 1)) ⊆ U n :=
    closure_preimage_polyIterate_ball_subset hd
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hU_sub n)
  have hK_eq_U : P.filledJuliaSet = ⋂ n, U n := filledJuliaSet_eq_iInter_preimage_ball hd
  have hK_eq_cl : P.filledJuliaSet = ⋂ n, closure (U n) :=
    hK_eq_U.trans (Subset.antisymm (iInter_mono fun _ ↦ subset_closure)
      (subset_iInter fun n ↦ (iInter_subset _ (n + 1)).trans (hU_sub n)))
  have hU_bdd : ∀ n, IsBounded (U n) := fun n ↦
    isBounded_preimage_eval_of_isBounded
      (by rw [P.natDegree_polyIterate]; exact pow_pos (by omega) n) isBounded_ball
  constructor
  · intro hK_conn c hc
    by_contra hc_notK
    obtain ⟨m₀, hm₀⟩ := (P.mem_escapingSet_iff_exists_escapeRadius_lt hd).mp hc_notK
    let m : ℕ := m₀ + 1
    have hm1 : 1 ≤ m := by omega
    have hm_gt : P.escapeRadius < ‖(P.polyIterate m).eval c‖ := by
      rw [eval_polyIterate, show m = m₀ + 1 from rfl, Function.iterate_succ_apply']
      have h2 := P.two_mul_norm_le_norm_eval hd hm₀.le
      linarith [P.escapeRadius_pos]
    have hQm_deg : 1 ≤ (P.polyIterate m).natDegree := by
      rw [P.natDegree_polyIterate]; exact Nat.one_le_pow m P.natDegree (by omega)
    have hc_crit : c ∈ (P.polyIterate m).criticalPoints :=
      mem_criticalPoints_polyIterate.mpr ⟨0, hm1, by simpa using hc⟩
    have hUm_not_conn : ¬ IsConnected (U m) := fun hconn ↦ by
      have hcrit_ball :=
        (isConnected_preimage_ball_iff hQm_deg P.escapeRadius_pos).mp hconn c hc_crit
      linarith
    have hUm_ne : (U m).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := P.filledJuliaSet_nonempty hd
      exact ⟨y₀, (mem_iInter.mp (hK_eq_U ▸ hy₀)) m⟩
    have hUm_not_pre : ¬ IsPreconnected (U m) := fun hpre ↦ hUm_not_conn ⟨hUm_ne, hpre⟩
    have hK_iter : (P.polyIterate m).eval ⁻¹' P.filledJuliaSet = P.filledJuliaSet := by
      rw [← P.filledJuliaSet_polyIterate (m := m) hm1, (P.polyIterate m).preimage_filledJuliaSet]
    have hcomp_meets_K : ∀ w ∈ U m, (connectedComponentIn (U m) w ∩ P.filledJuliaSet).Nonempty :=
      fun w hw ↦ by
        obtain ⟨y₀, hy₀K⟩ := P.filledJuliaSet_nonempty hd
        have hy₀_ball : y₀ ∈ ball (0 : ℂ) P.escapeRadius := P.filledJuliaSet_subset_ball hd hy₀K
        have him : (P.polyIterate m).eval '' connectedComponentIn (U m) w =
            ball (0 : ℂ) P.escapeRadius :=
          image_connectedComponentIn_preimage_eval hQm_deg isOpen_ball
            ((convex_ball (0 : ℂ) P.escapeRadius).isConnected
              (nonempty_ball.mpr P.escapeRadius_pos))
            isBounded_ball hw
        obtain ⟨x, hx_comp, hxy⟩ := him.symm.subset hy₀_ball
        refine ⟨x, hx_comp, ?_⟩
        rw [← hK_iter, mem_preimage]
        simpa only [hxy] using hy₀K
    obtain ⟨w₀, hw₀⟩ := hUm_ne
    have hnot_sub : ¬ U m ⊆ connectedComponentIn (U m) w₀ := fun hsub ↦
      hUm_not_pre ((Subset.antisymm (connectedComponentIn_subset _ _) hsub).symm ▸
        isPreconnected_connectedComponentIn)
    obtain ⟨w₁, hw₁, hw₁_ncomp⟩ := not_subset.mp hnot_sub
    obtain ⟨x₀, hx₀_comp, hx₀K⟩ := hcomp_meets_K w₀ hw₀
    obtain ⟨x₁, hx₁_comp, hx₁K⟩ := hcomp_meets_K w₁ hw₁
    have hsub_K : P.filledJuliaSet ⊆ U m := fun z hz ↦ (mem_iInter.mp (hK_eq_U ▸ hz)) m
    have hx₀_U : connectedComponentIn (U m) x₀ = connectedComponentIn (U m) w₀ :=
      (connectedComponentIn_eq hx₀_comp).symm
    have hx₁_not : x₁ ∉ connectedComponentIn (U m) w₀ := fun hmem ↦
      hw₁_ncomp <| (connectedComponentIn_eq hmem).symm ▸ (connectedComponentIn_eq hx₁_comp).symm ▸
        mem_connectedComponentIn hw₁
    exact hx₁_not (hx₀_U ▸ hK_conn.isPreconnected.subset_connectedComponentIn hx₀K hsub_K hx₁K)
  · intro hcrit
    have hU_conn : ∀ n, IsConnected (U n) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simpa [U] using
          (convex_ball (0 : ℂ) P.escapeRadius).isConnected (nonempty_ball.mpr P.escapeRadius_pos)
      · refine (isConnected_preimage_ball_iff
          (by rw [P.natDegree_polyIterate]; exact Nat.one_le_pow n P.natDegree (by omega))
          P.escapeRadius_pos).mpr fun c' hc' ↦ ?_
        obtain ⟨k, hk, hkc⟩ := mem_criticalPoints_polyIterate.mp hc'
        have hk_K : P.eval^[k] c' ∈ P.filledJuliaSet := hcrit hkc
        have hn_K : P.eval^[n - k] (P.eval^[k] c') ∈ P.filledJuliaSet := by
          induction (n - k) with
          | zero => simpa using hk_K
          | succ j ih =>
            rw [Function.iterate_succ_apply']
            change P.eval^[j] (P.eval^[k] c') ∈ P.eval ⁻¹' P.filledJuliaSet
            rw [P.preimage_filledJuliaSet]
            exact ih
        have heq_it : P.eval^[n - k] (P.eval^[k] c') = P.eval^[n] c' := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
        rw [← P.eval_polyIterate n] at heq_it
        rw [← heq_it]
        exact mem_ball_zero_iff.mp (P.filledJuliaSet_subset_ball hd hn_K)
    rw [hK_eq_cl]
    exact Complex.isConnected_iInter_of_isCompact_antitone
      (antitone_nat_of_succ_le fun n ↦ closure_mono (subset_closure.trans (hU_sub n)))
      (fun n ↦ (hU_bdd n).isCompact_closure) fun n ↦ (hU_conn n).closure

/-- **General Fatou–Julia connectedness theorem** (Julia set form): for any polynomial
$P \in \mathbb{C}[X]$ of degree $\mathrm{natDegree}(P) \ge 2$, $\mathcal{J}(P)$ is connected if
and only if $\mathrm{Crit}(P) \subseteq K(P)$. -/
theorem isConnected_juliaSet_iff {P : ℂ[X]} (hd : 2 ≤ P.natDegree) :
    IsConnected (Dynamics.juliaSet P.eval) ↔ P.criticalPoints ⊆ P.filledJuliaSet :=
  (isConnected_filledJuliaSet_iff_isConnected_juliaSet hd).symm.trans
    (isConnected_filledJuliaSet_iff hd)

end ConnectednessCharacterization

end Polynomial

namespace Complex

/-- **Unicritical Julia-set connectedness equivalence**: for $d \ge 2$ and $a \ne 0$, the Julia set
$\mathcal{J}(a z^d + b)$ is connected if and only if $0 \in K(a z^d + b)$. -/
theorem isConnected_juliaSet_unicriticalPoly_iff {d : ℕ} (hd : 2 ≤ d) {a b : ℂ} (ha : a ≠ 0) :
    IsConnected (Dynamics.juliaSet (unicriticalPoly d a b).eval) ↔
      (0 : ℂ) ∈ (unicriticalPoly d a b).filledJuliaSet := by
  have hP2 : 2 ≤ (unicriticalPoly d a b).natDegree := by
    rw [natDegree_unicriticalPoly ha]; exact hd
  rw [Polynomial.isConnected_juliaSet_iff hP2,
    show (unicriticalPoly d a b).criticalPoints = {0} from by
      ext c
      rw [Polynomial.mem_criticalPoints, unicriticalPoly_def, derivative_add, derivative_mul,
        derivative_C, zero_mul, zero_add, derivative_C, add_zero, derivative_X_pow, eval_mul,
        eval_C, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero, mul_eq_zero,
        pow_eq_zero_iff (by omega), Set.mem_singleton_iff]
      simp [ha, Nat.cast_ne_zero.mpr (by omega : d ≠ 0)],
    singleton_subset_iff]

end Complex

namespace Polynomial

/-! ### Part 4: General Fatou Dust Theorem (Cantor Set Sufficiency) -/

section FatouDust

private noncomputable def diskMobiusFJ (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

private noncomputable def pseudoHypDistFJ (u v : ℂ) : ℝ := ‖diskMobiusFJ u v‖

private lemma one_sub_star_mul_ne_zero_fj {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - star a * z ≠ 0 := fun h ↦ by
  have h1 : ‖star a * z‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
  rw [norm_mul, norm_star] at h1; nlinarith [norm_nonneg a, norm_nonneg z]

private lemma norm_one_sub_star_mul_sq_sub_fj (a z : ℂ) :
    ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring

private lemma norm_diskMobiusFJ_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMobiusFJ a z‖ < 1 := by
  rw [diskMobiusFJ, norm_div, div_lt_one (norm_pos_iff.mpr (one_sub_star_mul_ne_zero_fj ha hz))]
  have hsq := norm_one_sub_star_mul_sq_sub_fj a z
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

private lemma diskMobiusFJ_neg_diskMobiusFJ {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskMobiusFJ (-a) (diskMobiusFJ a z) = z := by
  have h1 : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_fj ha hz
  have h2 : 1 - star (-a) * diskMobiusFJ a z ≠ 0 :=
    one_sub_star_mul_ne_zero_fj (by rwa [norm_neg]) (norm_diskMobiusFJ_lt_one ha hz)
  dsimp only [diskMobiusFJ] at h2 ⊢; rw [star_neg] at h2 ⊢; rw [div_eq_iff h2]
  apply mul_right_cancel₀ h1
  rw [sub_neg_eq_add, add_mul, div_mul_cancel₀ _ h1, mul_assoc, neg_mul, sub_neg_eq_add, add_mul,
    one_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring

private lemma differentiableOn_diskMobiusFJ {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (diskMobiusFJ a) (ball 0 1) := fun _ hz ↦
  ((differentiableAt_id.sub (differentiableAt_const a)).div
    ((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const (star a)).mul differentiableAt_id))
    (one_sub_star_mul_ne_zero_fj ha (mem_ball_zero_iff.mp hz))).differentiableWithinAt

private lemma pseudoHypDistFJ_le_mul_of_mapsTo_closedBall {h : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hmaps : MapsTo h (ball 0 1) (closedBall 0 r)) {u v : ℂ} (hu : u ∈ ball 0 1)
    (hv : v ∈ ball 0 1) :
    pseudoHypDistFJ (h u) (h v) ≤ (2 * r / (1 + r ^ 2)) * pseudoHypDistFJ u v := by
  have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hhu : ‖h u‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps hu)
  have hm : MapsTo (diskMobiusFJ (-u)) (ball 0 1) (ball 0 1) := fun _ hz ↦
    mem_ball_zero_iff.mpr (norm_diskMobiusFJ_lt_one (by rwa [norm_neg]) (mem_ball_zero_iff.mp hz))
  have hg_maps : MapsTo ((diskMobiusFJ (h u) ∘ h) ∘ diskMobiusFJ (-u)) (ball 0 1)
      (closedBall 0 (2 * r / (1 + r ^ 2))) := fun z hz ↦ by
    set a := h u; set b := h (diskMobiusFJ (-u) z)
    have hb : ‖b‖ ≤ r := mem_closedBall_zero_iff.mp (hmaps (hm hz))
    have hD : 0 < ‖1 - star a * b‖ :=
      norm_pos_iff.mpr (one_sub_star_mul_ne_zero_fj (hhu.trans_lt hr1) (hb.trans_lt hr1))
    have hDle : ‖1 - star a * b‖ ≤ 1 + r ^ 2 := (norm_sub_le _ _).trans <| by
      rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg a, norm_nonneg b]
    have hsq := norm_one_sub_star_mul_sq_sub_fj a b
    have h1 : (1 - r ^ 2) ^ 2 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
      nlinarith [show 1 - r ^ 2 ≤ 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a],
        show 1 - r ^ 2 ≤ 1 - ‖b‖ ^ 2 by nlinarith [norm_nonneg b],
        show (0 : ℝ) ≤ 1 - r ^ 2 by nlinarith]
    have hprod : ‖b - a‖ * (1 + r ^ 2) ≤ 2 * r * ‖1 - star a * b‖ := by
      have hsq_le : (‖b - a‖ * (1 + r ^ 2)) ^ 2 ≤ (2 * r * ‖1 - star a * b‖) ^ 2 := by
        nlinarith [show ‖1 - star a * b‖ ^ 2 ≤ (1 + r ^ 2) ^ 2 by nlinarith, sq_nonneg (1 - r ^ 2)]
      nlinarith [norm_nonneg (b - a), mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r) hD.le,
        show (0 : ℝ) < 1 + r ^ 2 by positivity]
    rw [mem_closedBall_zero_iff, Function.comp_apply, Function.comp_apply, diskMobiusFJ, norm_div,
      div_le_div_iff₀ hD (by positivity)]; linarith
  have h0 : ((diskMobiusFJ (h u) ∘ h) ∘ diskMobiusFJ (-u)) 0 = 0 := by simp [diskMobiusFJ]
  have hdist := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (((differentiableOn_diskMobiusFJ (hhu.trans_lt hr1)).comp hh
      (hmaps.mono_right (closedBall_subset_ball hr1))).comp
      (differentiableOn_diskMobiusFJ (by rwa [norm_neg])) hm)
    (by rwa [h0])
    (mem_ball_zero_iff.mpr (norm_diskMobiusFJ_lt_one hu' (mem_ball_zero_iff.mp hv)))
  rw [h0] at hdist
  simpa only [Function.comp_apply, diskMobiusFJ_neg_diskMobiusFJ hu' (mem_ball_zero_iff.mp hv),
    pseudoHypDistFJ, dist_zero_right, div_one] using hdist

private lemma norm_sub_le_two_mul_pseudoHypDistFJ {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖v - u‖ ≤ 2 * pseudoHypDistFJ u v := by
  have hden_le : ‖1 - star u * v‖ ≤ 2 := (norm_sub_le _ _).trans <| by
    rw [norm_one, norm_mul, norm_star]; nlinarith [norm_nonneg u, norm_nonneg v]
  rw [pseudoHypDistFJ, diskMobiusFJ, norm_div, mul_div_assoc',
    le_div_iff₀ (norm_pos_iff.mpr (one_sub_star_mul_ne_zero_fj hu hv))]
  linarith [mul_le_mul_of_nonneg_left hden_le (norm_nonneg (v - u))]

private lemma filledHull_eq_self_of_isBounded_of_isConnected_compl_fj {S : Set ℂ}
    (hS : IsBounded S) (hSc : IsConnected Sᶜ) : TauCeti.filledHull S = S :=
  TauCeti.filledHull_eq_self hSc.isPreconnected fun hbdd ↦
    NormedSpace.unbounded_univ ℝ ℂ ((union_compl_self S) ▸ hS.union hbdd)

private lemma isConnected_compl_ball_zero_fj {R : ℝ} (hR : 0 < R) :
    IsConnected (ball (0 : ℂ) R)ᶜ := by
  have hcb : IsConnected (closedBall (0 : ℂ) R)ᶜ := by
    simpa only [eval_X, preimage_id'] using
      isConnected_compl_preimage_closedBall (P := Polynomial.X) (by simp) R
  refine ⟨hcb.nonempty.mono (compl_subset_compl.mpr ball_subset_closedBall),
    hcb.isPreconnected.subset_closure (compl_subset_compl.mpr ball_subset_closedBall) fun z hz ↦ ?_⟩
  have hRle : R ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
  refine mem_closure_of_tendsto (f := fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z)
    (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const z)
    (Eventually.of_forall fun n ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), not_le]
      nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

private lemma finite_connectedComponents_preimage_ball {Q : ℂ[X]} (hQ : 1 ≤ Q.natDegree)
    {R : ℝ} (hR : 0 < R) : Finite (ConnectedComponents (Q.eval ⁻¹' ball (0 : ℂ) R)) := by
  classical
  let V : Set ℂ := Q.eval ⁻¹' ball (0 : ℂ) R
  have hV_open : IsOpen V := isOpen_ball.preimage Q.continuous
  let R0 : Finset ℂ := Q.roots.toFinset
  have h_all : ∀ z ∈ V, ∃ r ∈ R0, z ∈ connectedComponentIn V r := fun z hz ↦ by
    have him : Q.eval '' connectedComponentIn V z = ball (0 : ℂ) R :=
      image_connectedComponentIn_preimage_eval hQ isOpen_ball
        ((convex_ball (0 : ℂ) R).isConnected (nonempty_ball.mpr hR)) isBounded_ball hz
    obtain ⟨r, hr_comp, hr_eq⟩ := him.symm.subset (mem_ball_self hR)
    have hr_root : r ∈ R0 := Multiset.mem_toFinset.mpr ((mem_roots (by
      intro h0; simp [h0] at hQ)).mpr hr_eq)
    exact ⟨r, hr_root, ((connectedComponentIn_eq hr_comp).symm ▸ mem_connectedComponentIn hz)⟩
  let f : R0 → ConnectedComponents V := fun r ↦
    ConnectedComponents.mk ⟨r.val, by
      have hr : Q.eval r.val = 0 := (mem_roots (fun h0 ↦ by simp [h0] at hQ)).mp
        (Multiset.mem_toFinset.mp r.property)
      simp only [V, mem_preimage, hr, mem_ball_zero_iff, norm_zero, hR]⟩
  refine Finite.of_surjective f fun c ↦ ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨r, hr, hz_comp⟩ := h_all z hz
  refine ⟨⟨r, hr⟩, ?_⟩
  exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
    (by
      have hr0 : Q.eval r = 0 := (mem_roots (fun h0 ↦ by simp [h0] at hQ)).mp
        (Multiset.mem_toFinset.mp hr)
      simp only [mem_preimage, hr0, mem_ball_zero_iff, norm_zero, hR]) hz).mpr
    (connectedComponentIn_eq hz_comp)

/-- Holomorphic unbranched section / biholomorphic pullback over a simply connected domain `W`
avoiding all critical values of `P`. -/
private lemma exists_biholomorphic_component_inverse {P : ℂ[X]} (hd : 1 ≤ P.natDegree)
    {W : Set ℂ} (hW_open : IsOpen W) (hW_conn : IsConnected W) (hW_bdd : IsBounded W)
    (hW_compl : IsConnected Wᶜ) (hW_ncrit : ∀ c ∈ P.criticalPoints, P.eval c ∉ W)
    {z : ℂ} (hz : z ∈ P.eval ⁻¹' W) :
    let V := connectedComponentIn (P.eval ⁻¹' W) z
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s W ∧ MapsTo s W V ∧
      (∀ w ∈ W, P.eval (s w) = w) ∧ ∀ x ∈ V, s (P.eval x) = x := by
  classical
  intro V
  have hV_open : IsOpen V := (hW_open.preimage P.continuous).connectedComponentIn
  have hV_conn : IsConnected V := isConnected_connectedComponentIn_iff.mpr hz
  have hV_bdd : IsBounded V :=
    (isBounded_preimage_eval_of_isBounded hd hW_bdd).subset (connectedComponentIn_subset _ _)
  have hV_compl : IsConnected Vᶜ :=
    isConnected_compl_connectedComponentIn_preimage hd hW_open hW_bdd hW_compl z
  have hV_sc : IsSimplyConnected V :=
    TauCeti.isSimplyConnected_of_filledHull_subset hV_open hV_conn
      (filledHull_eq_self_of_isBounded_of_isConnected_compl_fj hV_bdd hV_compl).le
  have hW_sc : IsSimplyConnected W :=
    TauCeti.isSimplyConnected_of_filledHull_subset hW_open hW_conn
      (filledHull_eq_self_of_isBounded_of_isConnected_compl_fj hW_bdd hW_compl).le
  have hcov_W : IsCoveringMapOn P.eval W := by
    refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hW_open (fun x hx ↦ ?_)
      fun K _ hKcpt ↦ (P.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hd)).isCompact_preimage
        hKcpt
    have hx_ncrit : x ∉ P.criticalPoints := fun hc ↦ hW_ncrit x hc hx
    have hd_ne : deriv P.eval x ≠ 0 := by rw [P.deriv]; exact hx_ncrit
    have hstrict : HasStrictDerivAt P.eval (deriv P.eval x) x :=
      (P.differentiable.analyticAt x).hasStrictDerivAt
    refine ⟨(hstrict.hasStrictFDerivAt_equiv hd_ne).toOpenPartialHomeomorph P.eval,
      HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _,
      (HasStrictFDerivAt.toOpenPartialHomeomorph_coe _).symm⟩
  have : SimplyConnectedSpace W := hW_sc
  have : LocallyPathConnectedSpace W := hW_open.locallyPathConnectedSpace
  let incl : C(W, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨F, ⟨hFz, hPF⟩, _⟩ := hcov_W.existsUnique_continuousMap_lifts incl
    (a₀ := ⟨P.eval z, hz⟩) (e₀ := z) rfl (fun w ↦ w.property)
  let s : ℂ → ℂ := fun w ↦ if hw : w ∈ W then F ⟨w, hw⟩ else 0
  have hs_eq : ∀ w (hw : w ∈ W), s w = F ⟨w, hw⟩ := fun _ _ ↦ by
    dsimp only [s]; split_ifs; rfl
  have hs_maps : MapsTo s W V := fun w hw ↦ by
    have hF_conn : IsConnected (range F) :=
      have : ConnectedSpace W := isConnected_iff_connectedSpace.mp hW_conn
      isConnected_range F.continuous
    rw [hs_eq w hw]
    refine hF_conn.isPreconnected.subset_connectedComponentIn ?_ (by
      rintro _ ⟨u, rfl⟩
      change P.eval (F u) ∈ W
      have hu : P.eval (F u) = u.val := congrFun hPF u
      rw [hu]
      exact u.property) ⟨⟨w, hw⟩, rfl⟩
    exact ⟨⟨P.eval z, hz⟩, hFz⟩
  have hs_eval : ∀ w ∈ W, P.eval (s w) = w := fun w hw ↦ by
    rw [hs_eq w hw]
    exact congrFun hPF ⟨w, hw⟩
  have hs_left : ∀ x ∈ V, s (P.eval x) = x := fun x hx ↦ by
    have hV_pc : IsPathConnected V :=
      (hV_open.isConnected_iff_isPathConnected).mp hV_conn
    let j := hV_pc.joinedIn z (mem_connectedComponentIn hz) x hx
    let γ := j.somePath
    let γ_pre : C(unitInterval, P.eval ⁻¹' W) :=
      ⟨fun t ↦ ⟨γ t, connectedComponentIn_subset _ _ (j.somePath_mem t)⟩,
        (γ.continuous.subtype_mk _)⟩
    let δ : C(unitInterval, W) :=
      ⟨fun t ↦ ⟨P.eval (γ t),
          (connectedComponentIn_subset (P.eval ⁻¹' W) z (j.somePath_mem t))⟩,
        (P.continuous.comp γ.continuous).subtype_mk _⟩
    let Γ₁ : C(unitInterval, P.eval ⁻¹' W) := γ_pre
    let Γ₂ : C(unitInterval, P.eval ⁻¹' W) :=
      ⟨fun t ↦ ⟨F (δ t), connectedComponentIn_subset _ _ (by
        rw [← hs_eq (δ t).val (δ t).property]
        exact hs_maps (δ t).property)⟩,
        (F.continuous.comp δ.continuous).subtype_mk _⟩
    have hp := hcov_W.isCoveringMap_restrictPreimage
    have hlift1 : hp.liftPath δ ⟨z, hz⟩ (Subtype.ext (by simp [δ, γ.source])) = Γ₁ := by
      refine ((hp.eq_liftPath_iff' _).mpr ⟨?_, Subtype.ext γ.source⟩).symm
      ext t; rfl
    have hlift2 : hp.liftPath δ ⟨z, hz⟩ (Subtype.ext (by simp [δ, γ.source])) = Γ₂ := by
      refine ((hp.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩).symm
      · ext t
        exact congrFun hPF (δ t)
      · exact Subtype.ext (by simp [Γ₂, δ, γ.source, hFz])
    have h1 := congrArg (fun g : C(unitInterval, P.eval ⁻¹' W) ↦ (g 1).val)
      (hlift1.symm.trans hlift2)
    dsimp [γ_pre, Γ₁, Γ₂, δ] at h1
    have h1' : x = F ⟨P.eval x, connectedComponentIn_subset (P.eval ⁻¹' W) z hx⟩ := by
      have hx_sub : (⟨P.eval (γ 1),
          connectedComponentIn_subset (P.eval ⁻¹' W) z (j.somePath_mem 1)⟩ : W) =
          ⟨P.eval x, connectedComponentIn_subset (P.eval ⁻¹' W) z hx⟩ :=
        Subtype.ext (congrArg P.eval γ.target)
      calc x = γ 1 := γ.target.symm
        _ = F ⟨P.eval (γ 1), connectedComponentIn_subset (P.eval ⁻¹' W) z (j.somePath_mem 1)⟩ :=
            h1
        _ = F ⟨P.eval x, connectedComponentIn_subset (P.eval ⁻¹' W) z hx⟩ := congrArg F hx_sub
    rw [hs_eq (P.eval x) (connectedComponentIn_subset (P.eval ⁻¹' W) z hx)]
    exact h1'.symm
  have hs_diff : DifferentiableOn ℂ s W := fun w hw ↦ by
    let x := s w
    have hx_ncrit : x ∉ P.criticalPoints := fun hc ↦ hW_ncrit x hc (hs_eval w hw ▸ hw)
    have hd_ne : deriv P.eval x ≠ 0 := by rw [P.deriv]; exact hx_ncrit
    have hhas : HasDerivAt P.eval (deriv P.eval x) (s w) :=
      (P.differentiable x).hasDerivAt
    have hs_cont : ContinuousAt s w := by
      have hW_nhds : W ∈ 𝓝 w := hW_open.mem_nhds hw
      rw [ContinuousAt, _root_.tendsto_nhds]
      intro T hTo hsT
      obtain ⟨U, hUo, hU_sub⟩ := isOpen_induced_iff.mp (F.continuous.isOpen_preimage T hTo)
      have hwU : w ∈ U := by
        change (⟨w, hw⟩ : W) ∈ ((↑) : W → ℂ) ⁻¹' U
        rw [hU_sub, mem_preimage, ← hs_eq w hw]
        exact hsT
      exact Filter.mem_of_superset (Filter.inter_mem hW_nhds (hUo.mem_nhds hwU))
        fun u ⟨huW, huU⟩ ↦ by
          rw [mem_preimage, hs_eq u huW]
          exact hU_sub.subset (show (⟨u, huW⟩ : W) ∈ ((↑) : W → ℂ) ⁻¹' U from huU)
    have hev : ∀ᶠ u in 𝓝 w, P.eval (s u) = u :=
      Filter.eventually_of_mem (hW_open.mem_nhds hw) fun u hu ↦ hs_eval u hu
    exact (HasDerivAt.of_local_left_inverse hs_cont hhas hd_ne hev).differentiableAt
      |>.differentiableWithinAt
  exact ⟨s, hs_diff, hs_maps, hs_eval, hs_left⟩

/-- Uniform Riemann-mapping coordinate system on the components of `U N` with a strict radial
contraction bound `r < 1` on `U (N + 1)`. -/
private lemma exists_riemann_coords_with_strict_radius_fj {U : ℕ → Set ℂ} {N : ℕ}
    (hU_open : ∀ n, IsOpen (U n)) (hU_bdd : ∀ n, IsBounded (U n))
    (hU_compl : ∀ n, ∀ w ∈ U n, IsConnected (connectedComponentIn (U n) w)ᶜ)
    (hU_fin : Finite (ConnectedComponents (U N))) (hU_nest : closure (U (N + 1)) ⊆ U N)
    (hUN_ne : (U N).Nonempty) :
    let W : ConnectedComponents (U N) → Set ℂ :=
      fun c ↦ connectedComponentIn (U N) (Quotient.out c).val
    ∃ (φ ψ : ConnectedComponents (U N) → ℂ → ℂ) (r : ℝ),
      0 ≤ r ∧ r < 1 ∧ (∀ c, BijOn (φ c) (W c) (ball 0 1)) ∧
      (∀ c, DifferentiableOn ℂ (φ c) (W c)) ∧ (∀ c, DifferentiableOn ℂ (ψ c) (ball 0 1)) ∧
      (∀ c, LeftInvOn (ψ c) (φ c) (W c)) ∧ (∀ c, MapsTo (ψ c) (ball 0 1) (W c)) ∧
      (∀ c, ∀ z ∈ U (N + 1) ∩ W c, ‖φ c z‖ ≤ r) := by
  classical
  intro W
  choose φ hφ_bij hφ_diff hψ_diff hψφ _ using fun c : ConnectedComponents (U N) ↦
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn (hU_open N).connectedComponentIn
      (TauCeti.isSimplyConnected_of_filledHull_subset (hU_open N).connectedComponentIn
        (isConnected_connectedComponentIn_iff.mpr (Quotient.out c).property)
        (filledHull_eq_self_of_isBounded_of_isConnected_compl_fj
          ((hU_bdd N).subset (connectedComponentIn_subset _ _))
          (hU_compl N _ (Quotient.out c).property)).le)
      (fun heq ↦ NormedSpace.unbounded_univ ℝ ℂ
        (heq ▸ (hU_bdd N).subset (connectedComponentIn_subset _ _)))
  have hrc : ∀ c : ConnectedComponents (U N),
      ∃ rc : ℝ, 0 ≤ rc ∧ rc < 1 ∧ ∀ z ∈ closure (U (N + 1)) ∩ W c, ‖φ c z‖ ≤ rc := fun c ↦ by
    have hKc_cpt : IsCompact (closure (U (N + 1)) ∩ W c) :=
      (hU_bdd (N + 1)).isCompact_closure.of_isClosed_subset
        ((by ext z; exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h'.2 h.2⟩,
            fun h ↦ ⟨h.1, by_contra fun h' ↦ h.2 ⟨hU_nest h.1, h'⟩⟩⟩ :
          closure (U (N + 1)) ∩ W c = closure (U (N + 1)) \ (U N \ W c)) ▸
          isClosed_closure.sdiff (isOpen_iff_mem_nhds.mpr fun z hz ↦ mem_nhds_iff.mpr
            ⟨connectedComponentIn (U N) z, fun w hw ↦ ⟨connectedComponentIn_subset _ _ hw,
              fun hwW ↦ hz.2 <| show z ∈ connectedComponentIn (U N) (Quotient.out c).val from
                ((connectedComponentIn_eq hwW).trans (connectedComponentIn_eq hw).symm).symm ▸
                  mem_connectedComponentIn hz.1⟩,
              (hU_open N).connectedComponentIn, mem_connectedComponentIn hz.1⟩)) inter_subset_left
    by_cases hne : (closure (U (N + 1)) ∩ W c).Nonempty
    · obtain ⟨z₀, hz₀, hmax⟩ := hKc_cpt.exists_isMaxOn hne
        ((hφ_diff c).continuousOn.mono inter_subset_right).norm
      exact ⟨‖φ c z₀‖, norm_nonneg _, mem_ball_zero_iff.mp ((hφ_bij c).mapsTo hz₀.2),
        fun _ hz ↦ hmax hz⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun z hz ↦ (hne ⟨z, hz⟩).elim⟩
  choose rc hrc0 hrc1 hrc_le using hrc
  let _ : Fintype (ConnectedComponents (U N)) := Fintype.ofFinite _
  have hne : (Finset.univ : Finset (ConnectedComponents (U N))).Nonempty :=
    ⟨ConnectedComponents.mk ⟨hUN_ne.choose, hUN_ne.choose_spec⟩, Finset.mem_univ _⟩
  exact ⟨φ, fun c ↦ Function.invFunOn (φ c) (W c), Finset.univ.sup' hne rc,
    (hrc0 hne.choose).trans (Finset.le_sup' rc hne.choose_spec),
    (Finset.sup'_lt_iff hne).mpr fun c _ ↦ hrc1 c,
    hφ_bij, hφ_diff, hψ_diff, hψφ, fun c _ hu ↦ (hφ_bij c).surjOn.mapsTo_invFunOn hu,
    fun c z hz ↦ (hrc_le c z ⟨subset_closure hz.1, hz.2⟩).trans
      (Finset.le_sup' rc (Finset.mem_univ c))⟩

/-- When $\mathrm{Crit}(P) \cap K(P) = \emptyset$, the escape-disk exhaustion components around
points of $K(P)$ shrink to singletons via uniform pseudo-hyperbolic contraction. -/
private lemma exists_shrinking_exhaustion_of_disjoint_criticalPoints {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    let U : ℕ → Set ℂ := fun n ↦ (P.polyIterate n).eval ⁻¹' ball (0 : ℂ) P.escapeRadius
    ∃ N : ℕ, ∀ z₀ ∈ P.filledJuliaSet, ∀ ε > 0,
      ∃ k : ℕ, connectedComponentIn (U (N + k)) z₀ ⊆ ball z₀ ε := by
  classical
  intro U
  have hP1 : 1 ≤ P.natDegree := by omega
  have hP_pos : ∀ n : ℕ, 1 ≤ (P.polyIterate n).natDegree := fun n ↦ by
    rw [P.natDegree_polyIterate]; exact Nat.one_le_pow n P.natDegree hP1
  have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_ball.preimage (P.polyIterate n).continuous
  have hU_bdd : ∀ n, IsBounded (U n) := fun n ↦
    isBounded_preimage_eval_of_isBounded (hP_pos n) isBounded_ball
  have hU_compl : ∀ n, ∀ w ∈ U n, IsConnected (connectedComponentIn (U n) w)ᶜ := fun n w _ ↦
    isConnected_compl_connectedComponentIn_preimage (hP_pos n)
      isOpen_ball isBounded_ball (isConnected_compl_ball_zero_fj P.escapeRadius_pos) w
  have hU_fin : ∀ n, Finite (ConnectedComponents (U n)) := fun n ↦
    finite_connectedComponents_preimage_ball (hP_pos n) P.escapeRadius_pos
  have hU_nest : ∀ n, closure (U (n + 1)) ⊆ U n :=
    closure_preimage_polyIterate_ball_subset hd
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hU_nest n)
  have hstep : ∀ n, U (n + 1) = P.eval ⁻¹' U n := fun n ↦ by
    ext z; simp only [U, mem_preimage, eval_polyIterate, Function.iterate_succ_apply]
  have hstep_mem : ∀ {n z}, z ∈ U (n + 1) → P.eval z ∈ U n := fun {n _} hz ↦ by
    rwa [hstep n] at hz
  have hU_inter : (⋂ n, U n) = P.filledJuliaSet :=
    (filledJuliaSet_eq_iInter_preimage_ball hd).symm
  have hcrit_disj : ∀ c ∈ P.criticalPoints, ∃ N_c : ℕ, P.eval c ∉ U N_c := fun c hc ↦ by
    have hnotK : P.eval c ∉ P.filledJuliaSet := fun hcK ↦ by
      have hc_in : c ∈ P.filledJuliaSet := by rwa [← P.preimage_filledJuliaSet]
      exact disjoint_left.mp hdisj hc hc_in
    rwa [← hU_inter, mem_iInter, not_forall] at hnotK
  choose N_crit hN_crit using fun c : P.criticalPointsFinset ↦
    hcrit_disj c.val ((P.coe_criticalPointsFinset hP1) ▸ c.property)
  let N : ℕ := P.criticalPointsFinset.attach.sup N_crit
  have hN_ncrit : ∀ c ∈ P.criticalPoints, P.eval c ∉ U N := fun c hc ↦ by
    have hc_fin : c ∈ P.criticalPointsFinset :=
      (P.mem_criticalPointsFinset (derivative_ne_zero.mpr (by omega))).mpr hc
    have hle : N_crit ⟨c, hc_fin⟩ ≤ N :=
      Finset.le_sup (Finset.mem_attach P.criticalPointsFinset ⟨c, hc_fin⟩)
    exact fun hmem ↦ hN_crit ⟨c, hc_fin⟩ (hU_anti hle hmem)
  obtain ⟨y₀, hy₀⟩ := P.filledJuliaSet_nonempty hd
  obtain ⟨φ, ψ, r, hr0, hr1, hφ_bij, hφ_diff, hψ_diff, hψφ, hψ_maps, hr_bound⟩ :=
    exists_riemann_coords_with_strict_radius_fj hU_open hU_bdd hU_compl (hU_fin N) (hU_nest N)
      ⟨y₀, (mem_iInter.mp (hU_inter.symm ▸ hy₀)) N⟩
  let W : ConnectedComponents (U N) → Set ℂ :=
    fun c ↦ connectedComponentIn (U N) (Quotient.out c).val
  let lam : ℝ := 2 * r / (1 + r ^ 2)
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam < 1 := by dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith
  let comp : ∀ {z}, z ∈ U N → ConnectedComponents (U N) := fun hz ↦ ConnectedComponents.mk ⟨_, hz⟩
  have hW_eq : ∀ {z} (hz : z ∈ U N), W (comp hz) = connectedComponentIn (U N) z := fun hz ↦
    (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (F := U N)
      (Quotient.out (comp hz)).property hz).mp (Quotient.out_eq' (comp hz))
  have hmem_W : ∀ {z} (hz : z ∈ U N), z ∈ W (comp hz) := fun hz ↦
    hW_eq hz ▸ mem_connectedComponentIn hz
  have hcontract : ∀ {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U (N + 1)), z₂ ∈ connectedComponentIn (U (N + 1)) z₁ →
      pseudoHypDistFJ (φ (comp (hU_anti (Nat.le_succ N) hz₁)) z₁)
        (φ (comp (hU_anti (Nat.le_succ N) hz₁)) z₂) ≤
      lam * pseudoHypDistFJ (φ (comp (hstep_mem hz₁)) (P.eval z₁))
        (φ (comp (hstep_mem hz₁)) (P.eval z₂)) := fun {z₁ z₂} hz₁ hz₂ ↦ by
    set c' := comp (hU_anti (Nat.le_succ N) hz₁)
    set c := comp (hstep_mem hz₁)
    have hV_eq : connectedComponentIn (U (N + 1)) z₁ =
        connectedComponentIn (P.eval ⁻¹' W c) z₁ := by
      rw [hstep N, hW_eq (hstep_mem hz₁)]
      refine Subset.antisymm ?_ (connectedComponentIn_mono z₁ (preimage_mono
        (connectedComponentIn_subset _ _)))
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hstep_mem hz₁)) fun x hx ↦ ?_
      have him : IsPreconnected
          (P.eval '' connectedComponentIn (P.eval ⁻¹' U N) z₁) :=
        isPreconnected_connectedComponentIn.image P.eval P.continuous.continuousOn
      exact him.subset_connectedComponentIn ⟨z₁, mem_connectedComponentIn (hstep_mem hz₁), rfl⟩
        (image_subset_iff.mpr (connectedComponentIn_subset _ _)) ⟨x, hx, rfl⟩
    have hW_ncrit : ∀ cr ∈ P.criticalPoints, P.eval cr ∉ W c := fun cr hcr hw ↦
      hN_ncrit cr hcr (connectedComponentIn_subset _ _ hw)
    have hz₁_pre : z₁ ∈ P.eval ⁻¹' W c := hmem_W (hstep_mem hz₁)
    obtain ⟨s, hs_diff, hs_maps, _, hs_left⟩ :=
      exists_biholomorphic_component_inverse hP1 (hU_open N).connectedComponentIn
        (isConnected_connectedComponentIn_iff.mpr (Quotient.out c).property)
        ((hU_bdd N).subset (connectedComponentIn_subset _ _))
        (hU_compl N _ (Quotient.out c).property) hW_ncrit hz₁_pre
    set V := connectedComponentIn (P.eval ⁻¹' W c) z₁
    have hV_Wc' : V ⊆ W c' := hV_eq ▸ (hW_eq (hU_anti (Nat.le_succ N) hz₁)).symm ▸
      connectedComponentIn_mono z₁ (hU_anti (Nat.le_succ N))
    have hfg : ∀ z ∈ V, φ c' (s (ψ c (φ c (P.eval z)))) = φ c' z := fun z hz ↦ by
      have hz_pre : P.eval z ∈ W c := connectedComponentIn_subset (P.eval ⁻¹' W c) z₁ hz
      rw [hψφ c hz_pre, hs_left z hz]
    have hz₁_V : z₁ ∈ V := mem_connectedComponentIn hz₁_pre
    have hz₂_V : z₂ ∈ V := hV_eq ▸ hz₂
    have hz₂_pre : P.eval z₂ ∈ W c := connectedComponentIn_subset (P.eval ⁻¹' W c) z₁ hz₂_V
    have hsc := pseudoHypDistFJ_le_mul_of_mapsTo_closedBall hr0 hr1
      (((hφ_diff c').comp hs_diff (hs_maps.mono_right hV_Wc')).comp (hψ_diff c) (hψ_maps c))
      (fun u hu ↦ mem_closedBall_zero_iff.mpr (hr_bound c' _
        ⟨(hV_eq ▸ connectedComponentIn_subset _ _) (hs_maps (hψ_maps c hu)),
          hV_Wc' (hs_maps (hψ_maps c hu))⟩))
      ((hφ_bij c).mapsTo (hmem_W (hstep_mem hz₁)))
      ((hφ_bij c).mapsTo hz₂_pre)
    dsimp only [Function.comp_apply] at hsc
    rwa [hfg z₁ hz₁_V, hfg z₂ hz₂_V] at hsc
  have hdiam : ∀ k : ℕ, ∀ {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U (N + k)),
      z₂ ∈ connectedComponentIn (U (N + k)) z₁ →
      pseudoHypDistFJ (φ (comp (hU_anti (Nat.le_add_right N k) hz₁)) z₁)
        (φ (comp (hU_anti (Nat.le_add_right N k) hz₁)) z₂) ≤ lam ^ k := fun k ↦ by
    induction k with
    | zero => exact fun hz₁ hz₂ ↦ pow_zero lam ▸ (norm_diskMobiusFJ_lt_one
        (mem_ball_zero_iff.mp ((hφ_bij _).mapsTo (hmem_W hz₁)))
        (mem_ball_zero_iff.mp ((hφ_bij _).mapsTo (show _ ∈ W (comp hz₁) from
          hW_eq hz₁ ▸ hz₂)))).le
    | succ k ih =>
      intro z₁ z₂ hz₁ hz₂; rw [pow_succ']
      exact (hcontract (hU_anti (by omega) hz₁)
        (connectedComponentIn_mono z₁ (hU_anti (by omega)) hz₂)).trans
        (mul_le_mul_of_nonneg_left (ih (hstep_mem hz₁)
          ((isPreconnected_connectedComponentIn.image P.eval
            P.continuous.continuousOn).subset_connectedComponentIn
            (mem_image_of_mem P.eval (mem_connectedComponentIn hz₁))
            (by rintro _ ⟨w, hw, rfl⟩; exact hstep_mem (connectedComponentIn_subset _ _ hw))
            (mem_image_of_mem P.eval hz₂))) hlam0)
  refine ⟨N, fun z₀ hz₀ ε hε ↦ ?_⟩
  have hz₀N : z₀ ∈ U N := (mem_iInter.mp (hU_inter.symm ▸ hz₀)) N
  set c := comp hz₀N; have hu₀ : φ c z₀ ∈ ball 0 1 := (hφ_bij c).mapsTo (hmem_W hz₀N)
  obtain ⟨δ, hδ, hδ_maps⟩ := Metric.continuousAt_iff.mp
    ((hψ_diff c).continuousOn.continuousAt (isOpen_ball.mem_nhds hu₀)) ε hε
  obtain ⟨k, hk⟩ := ((by simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).const_mul 2 :
      Tendsto (fun k : ℕ ↦ 2 * lam ^ k) atTop (𝓝 0)).eventually (gt_mem_nhds hδ)).exists
  refine ⟨k, fun z hz ↦ ?_⟩
  have hzW : z ∈ W c :=
    hW_eq hz₀N ▸ connectedComponentIn_mono z₀ (hU_anti (Nat.le_add_right N k)) hz
  have hdist_z := hδ_maps <| show dist (φ c z) (φ c z₀) < δ from Complex.dist_eq _ _ ▸
    (norm_sub_le_two_mul_pseudoHypDistFJ (mem_ball_zero_iff.mp hu₀)
      (mem_ball_zero_iff.mp ((hφ_bij c).mapsTo hzW))).trans_lt
      ((mul_le_mul_of_nonneg_left (hdiam k ((mem_iInter.mp (hU_inter.symm ▸ hz₀)) (N + k)) hz)
        (by norm_num)).trans_lt hk)
  rwa [hψφ c hzW, hψφ c (hmem_W hz₀N)] at hdist_z

/-- Any totally disconnected compact subset of $\mathbb{C}$ has empty interior. -/
theorem interior_filledJuliaSet_eq_empty_of_isTotallyDisconnected {P : ℂ[X]}
    (htd : IsTotallyDisconnected P.filledJuliaSet) :
    interior P.filledJuliaSet = ∅ := by
  by_contra hne
  obtain ⟨z₀, hz₀⟩ := ne_empty_iff_nonempty.mp hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  have hconn : IsPreconnected (ball z₀ r) := (convex_ball z₀ r).isPreconnected
  have hsub : ball z₀ r ⊆ P.filledJuliaSet := hball.trans interior_subset
  let w : ℂ := z₀ + ((r / 2 : ℝ) : ℂ)
  have hw_ball : w ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm, show w - z₀ = ((r / 2 : ℝ) : ℂ) by ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw_ne : w ≠ z₀ := by
    intro h0; have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa [w] using sub_eq_zero.mpr h0
    have : r / 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  exact hw_ne (htd (ball z₀ r) hsub hconn hw_ball (mem_ball_self hr))

/-- When $K(P)$ is totally disconnected and $\mathrm{natDegree}(P) \ge 2$, $\mathcal{J}(P) = K(P)$.
-/
theorem juliaSet_eval_eq_filledJuliaSet_of_isTotallyDisconnected {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (htd : IsTotallyDisconnected P.filledJuliaSet) :
    Dynamics.juliaSet P.eval = P.filledJuliaSet := by
  rw [juliaSet_eval_eq_frontier_filledJuliaSet hd, frontier_eq_closure_inter_closure,
    (isClosed_filledJuliaSet hd).closure_eq]
  ext z
  simp only [mem_inter_iff, mem_closure_iff_nhds, and_iff_left_iff_imp]
  intro hz U hU
  by_contra hsub
  have hball : ∃ r > 0, ball z r ⊆ P.filledJuliaSet := by
    obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨r, hr, fun w hw ↦ by_contra fun hwK ↦ hsub ⟨w, hballU hw, hwK⟩⟩
  obtain ⟨r, hr, hsub_ball⟩ := hball
  have hint_ne : (interior P.filledJuliaSet).Nonempty :=
    ⟨z, interior_maximal hsub_ball isOpen_ball (mem_ball_self hr)⟩
  rw [interior_filledJuliaSet_eq_empty_of_isTotallyDisconnected htd] at hint_ne
  exact not_nonempty_empty hint_ne

/-- **General Fatou dust theorem** (filled Julia set form): for any complex polynomial
$P \in \mathbb{C}[X]$ of degree $\mathrm{natDegree}(P) \ge 2$ with $\mathrm{Crit}(P) \cap K(P) =
\emptyset$, the filled Julia set $K(P)$ is a Cantor set in the sense of
`Descriptive.IsCantorSet`. -/
theorem isCantorSet_filledJuliaSet_of_disjoint_criticalPoints {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    Descriptive.IsCantorSet P.filledJuliaSet := by
  classical
  let U : ℕ → Set ℂ := fun n ↦ (P.polyIterate n).eval ⁻¹' ball (0 : ℂ) P.escapeRadius
  have hU_sub : ∀ n, closure (U (n + 1)) ⊆ U n :=
    closure_preimage_polyIterate_ball_subset hd
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun n ↦ subset_closure.trans (hU_sub n)
  have hK_eq_U : P.filledJuliaSet = ⋂ n, U n := filledJuliaSet_eq_iInter_preimage_ball hd
  obtain ⟨N, hshrink⟩ := exists_shrinking_exhaustion_of_disjoint_criticalPoints hd hdisj
  refine ⟨P.filledJuliaSet_nonempty hd, P.isCompact_filledJuliaSet hd,
    ⟨P.isClosed_filledJuliaSet hd, fun z₀ hz₀ ↦ accPt_iff_nhds.mpr fun T hT ↦ ?_⟩,
    fun S hSK hSconn z₁ hz₁ z₂ hz₂ ↦ by_contra fun hne ↦ ?_⟩
  · obtain ⟨ε, hε, hball_T⟩ := Metric.mem_nhds_iff.mp hT
    obtain ⟨k, hk_sub⟩ := hshrink z₀ hz₀ ε hε
    let m : ℕ := N + k + 1
    have hVm_sub : connectedComponentIn (U m) z₀ ⊆ ball z₀ ε :=
      (connectedComponentIn_mono z₀ (hU_anti (Nat.le_succ _))).trans hk_sub
    obtain ⟨y, hyK⟩ := P.filledJuliaSet_nonempty hd
    have hP1 : 1 ≤ P.natDegree := by omega
    have hpre_card : (P.preimageFinset y).card = P.natDegree := by
      have hsum := P.sum_localDegree_preimage_eq_natDegree hP1 y
      have hloc : ∀ r ∈ P.preimageFinset y, P.localDegree r = 1 := fun r hr ↦ by
        rw [P.localDegree_eq_one_iff_notMem_criticalPoints hP1]
        intro hcr
        have hrK : r ∈ P.filledJuliaSet := by
          rw [← P.preimage_filledJuliaSet, mem_preimage, (P.mem_preimageFinset hP1).mp hr]
          exact hyK
        exact disjoint_left.mp hdisj hcr hrK
      rw [Finset.sum_congr rfl hloc, Finset.sum_const, smul_eq_mul, mul_one] at hsum
      exact hsum
    have h1_lt_card : 1 < (P.preimageFinset y).card := hpre_card ▸ hd
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp h1_lt_card
    have hy₁K : y₁ ∈ P.filledJuliaSet := by
      rw [← P.preimage_filledJuliaSet, mem_preimage, (P.mem_preimageFinset hP1).mp hy₁]; exact hyK
    have hy₂K : y₂ ∈ P.filledJuliaSet := by
      rw [← P.preimage_filledJuliaSet, mem_preimage, (P.mem_preimageFinset hP1).mp hy₂]; exact hyK
    have him_surj : (P.polyIterate m).eval '' connectedComponentIn (U m) z₀ =
        ball (0 : ℂ) P.escapeRadius :=
      image_connectedComponentIn_preimage_eval
        (by rw [P.natDegree_polyIterate]; exact pow_pos (by omega) m) isOpen_ball
        ((convex_ball (0 : ℂ) P.escapeRadius).isConnected (nonempty_ball.mpr P.escapeRadius_pos))
        isBounded_ball ((mem_iInter.mp (hK_eq_U ▸ hz₀)) m)
    obtain ⟨x₁, hx₁V, hx₁_eq⟩ := him_surj.symm.subset (P.filledJuliaSet_subset_ball hd hy₁K)
    obtain ⟨x₂, hx₂V, hx₂_eq⟩ := him_surj.symm.subset (P.filledJuliaSet_subset_ball hd hy₂K)
    have hK_iter : (P.polyIterate m).eval ⁻¹' P.filledJuliaSet = P.filledJuliaSet := by
      rw [← P.filledJuliaSet_polyIterate (m := m) (by omega),
        (P.polyIterate m).preimage_filledJuliaSet]
    have hx₁K : x₁ ∈ P.filledJuliaSet := hK_iter ▸ (show (P.polyIterate m).eval x₁ ∈ _ from
      hx₁_eq ▸ hy₁K)
    have hx₂K : x₂ ∈ P.filledJuliaSet := hK_iter ▸ (show (P.polyIterate m).eval x₂ ∈ _ from
      hx₂_eq ▸ hy₂K)
    by_cases hx₁_ne : x₁ = z₀
    · exact ⟨x₂, ⟨hball_T (hVm_sub hx₂V), hx₂K⟩, fun h ↦
        hy12 (hx₁_eq.symm.trans (by rw [hx₁_ne, ← h]; exact hx₂_eq))⟩
    · exact ⟨x₁, ⟨hball_T (hVm_sub hx₁V), hx₁K⟩, hx₁_ne⟩
  · obtain ⟨k, hk⟩ := hshrink z₁ (hSK hz₁) (dist z₂ z₁) (dist_pos.mpr (Ne.symm hne))
    exact lt_irrefl (dist z₂ z₁) <| mem_ball.mp <| hk <| hSconn.subset_connectedComponentIn hz₁
      (fun w hw ↦ (mem_iInter.mp (hK_eq_U ▸ hSK hw)) (N + k)) hz₂

/-- When $\mathrm{natDegree}(P) \ge 2$ and $\mathrm{Crit}(P) \cap K(P) = \emptyset$, the
Julia set equals the filled Julia set: $\mathcal{J}(P) = K(P)$. -/
theorem juliaSet_eval_eq_filledJuliaSet_of_disjoint_criticalPoints {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    Dynamics.juliaSet P.eval = P.filledJuliaSet :=
  juliaSet_eval_eq_filledJuliaSet_of_isTotallyDisconnected hd
    (isCantorSet_filledJuliaSet_of_disjoint_criticalPoints hd hdisj).isTotallyDisconnected

/-- **General Fatou dust theorem** (Julia set form): for any complex polynomial
$P \in \mathbb{C}[X]$ of degree $\mathrm{natDegree}(P) \ge 2$ with
$\mathrm{Crit}(P) \cap K(P) = \emptyset$, the Julia set $\mathcal{J}(P)$ is a Cantor set in the
sense of `Descriptive.IsCantorSet`. -/
theorem isCantorSet_juliaSet_of_disjoint_criticalPoints {P : ℂ[X]} (hd : 2 ≤ P.natDegree)
    (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    Descriptive.IsCantorSet (Dynamics.juliaSet P.eval) := by
  rw [juliaSet_eval_eq_filledJuliaSet_of_disjoint_criticalPoints hd hdisj]
  exact isCantorSet_filledJuliaSet_of_disjoint_criticalPoints hd hdisj

/-- When $\mathrm{natDegree}(P) \ge 2$ and $\mathrm{Crit}(P) \cap K(P) = \emptyset$, the
Julia set $\mathcal{J}(P)$ is totally disconnected. -/
theorem isTotallyDisconnected_juliaSet_of_disjoint_criticalPoints {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    IsTotallyDisconnected (Dynamics.juliaSet P.eval) :=
  (isCantorSet_juliaSet_of_disjoint_criticalPoints hd hdisj).isTotallyDisconnected

/-- **Brouwer homeomorphism corollary**: when $\mathrm{natDegree}(P) \ge 2$ and
$\mathrm{Crit}(P) \cap K(P) = \emptyset$, the Julia set $\mathcal{J}(P)$ is homeomorphic to
the Cantor space `ℕ → Bool`. -/
theorem nonempty_homeomorph_cantorSpace_juliaSet_of_disjoint_criticalPoints {P : ℂ[X]}
    (hd : 2 ≤ P.natDegree) (hdisj : Disjoint P.criticalPoints P.filledJuliaSet) :
    Nonempty ((Dynamics.juliaSet P.eval) ≃ₜ (ℕ → Bool)) :=
  Descriptive.IsCantorSet.nonempty_homeomorph_cantorSpace
    (isCantorSet_juliaSet_of_disjoint_criticalPoints hd hdisj)

end FatouDust

end Polynomial

namespace Complex

/-- **Unicritical Julia-set Cantor equivalence**: for $d \ge 2$ and $a \ne 0$, the Julia set
$\mathcal{J}(a z^d + b)$ is a Cantor set if and only if $0 \notin K(a z^d + b)$. -/
theorem isCantorSet_juliaSet_unicriticalPoly_iff {d : ℕ} (hd : 2 ≤ d) {a b : ℂ} (ha : a ≠ 0) :
    Descriptive.IsCantorSet (Dynamics.juliaSet (unicriticalPoly d a b).eval) ↔
      (0 : ℂ) ∉ (unicriticalPoly d a b).filledJuliaSet := by
  have hP2 : 2 ≤ (unicriticalPoly d a b).natDegree := by
    rw [natDegree_unicriticalPoly ha]; exact hd
  constructor
  · intro hc h0
    exact Polynomial.not_isConnected_of_isCantorSet_aux hc
      ((isConnected_juliaSet_unicriticalPoly_iff hd ha).mpr h0)
  · intro h0
    have hdisj : Disjoint (unicriticalPoly d a b).criticalPoints
        (unicriticalPoly d a b).filledJuliaSet := by
      rw [show (unicriticalPoly d a b).criticalPoints = {0} from by
        ext c
        rw [Polynomial.mem_criticalPoints, unicriticalPoly_def, derivative_add, derivative_mul,
          derivative_C, zero_mul, zero_add, derivative_C, add_zero, derivative_X_pow, eval_mul,
          eval_C, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero, mul_eq_zero,
          pow_eq_zero_iff (by omega), Set.mem_singleton_iff]
        simp [ha, Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]]
      exact disjoint_singleton_left.mpr h0
    exact Polynomial.isCantorSet_juliaSet_of_disjoint_criticalPoints hP2 hdisj

end Complex

namespace Polynomial

/-! ### Part 5: Degree-3 Sharpness Counterexample -/

section CubicSharpnessCounterexample

private noncomputable def cubicSharpnessP : ℂ[X] := X ^ 3 - C 300 * X + C 1980

private noncomputable def cubicSharpnessG : ℂ[X] := X ^ 3 - C 30 * X

private noncomputable def cubicSharpnessS : ℂ[X] := X ^ 2 - C 20

private lemma natDegree_cubicSharpnessP : cubicSharpnessP.natDegree = 3 := by
  dsimp [cubicSharpnessP]; compute_degree!

private lemma natDegree_cubicSharpnessG : cubicSharpnessG.natDegree = 3 := by
  dsimp [cubicSharpnessG]; compute_degree!

private lemma cubicSharpness_semiconj :
    cubicSharpnessP.comp cubicSharpnessS = cubicSharpnessS.comp cubicSharpnessG := by
  apply Polynomial.funext
  intro z
  simp only [cubicSharpnessP, cubicSharpnessG, cubicSharpnessS, eval_comp, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C]
  ring

private lemma cubicSharpness_eval_semiconj (z : ℂ) :
    cubicSharpnessP.eval (cubicSharpnessS.eval z) =
      cubicSharpnessS.eval (cubicSharpnessG.eval z) := by
  rw [← eval_comp, ← eval_comp, cubicSharpness_semiconj]

private lemma cubicSharpness_eval_iterate_semiconj (n : ℕ) (z : ℂ) :
    cubicSharpnessP.eval^[n] (cubicSharpnessS.eval z) =
      cubicSharpnessS.eval (cubicSharpnessG.eval^[n] z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cubicSharpness_eval_semiconj,
      ih]

private lemma cubicSharpness_filledJuliaSet_G_neg {z : ℂ}
    (hz : z ∈ cubicSharpnessG.filledJuliaSet) : -z ∈ cubicSharpnessG.filledJuliaSet := by
  have hodd : ∀ w : ℂ, cubicSharpnessG.eval (-w) = -cubicSharpnessG.eval w := fun w ↦ by
    simp [cubicSharpnessG]; ring
  have hiter : ∀ n : ℕ, cubicSharpnessG.eval^[n] (-z) = -(cubicSharpnessG.eval^[n] z) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hodd, Function.iterate_succ_apply']
  rw [mem_filledJuliaSet_iff] at hz ⊢
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hz
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun w hw ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hw
  dsimp only
  rw [hiter n, norm_neg]
  exact hC _ ⟨n, rfl⟩

private lemma cubicSharpness_filledJuliaSet_P_eq_image :
    cubicSharpnessP.filledJuliaSet = cubicSharpnessS.eval '' cubicSharpnessG.filledJuliaSet := by
  ext w
  constructor
  · intro hw
    have hdeg_pos : 0 < (X ^ 2 - C (w + 20) : ℂ[X]).degree := by
      rw [natDegree_pos_iff_degree_pos.symm, natDegree_sub_C, natDegree_X_pow]
      omega
    obtain ⟨z, hz_root⟩ := Complex.exists_root hdeg_pos
    have hSz : cubicSharpnessS.eval z = w := by
      have hz2 : z ^ 2 - (w + 20) = 0 := by simpa [IsRoot.def] using hz_root
      simp only [cubicSharpnessS, eval_sub, eval_pow, eval_X, eval_C]
      linear_combination hz2
    refine ⟨z, ?_, hSz⟩
    rw [mem_filledJuliaSet_iff] at hw ⊢
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (C + 20), fun y hy ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hy
    dsimp only
    have hbound : ‖cubicSharpnessS.eval (cubicSharpnessG.eval^[n] z)‖ ≤ C := by
      rw [← cubicSharpness_eval_iterate_semiconj, hSz]
      exact hC _ ⟨n, rfl⟩
    have hnorm_sq : ‖cubicSharpnessG.eval^[n] z‖ ^ 2 ≤ C + 20 := by
      have h1 : ‖(cubicSharpnessG.eval^[n] z) ^ 2 - 20‖ ≤ C := by
        simpa [cubicSharpnessS] using hbound
      have h2 := norm_sub_norm_le ((cubicSharpnessG.eval^[n] z) ^ 2) 20
      rw [norm_pow, show ‖(20 : ℂ)‖ = 20 by norm_num] at h2
      linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_sq
  · rintro ⟨z, hz, rfl⟩
    rw [mem_filledJuliaSet_iff] at hz ⊢
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hz
    refine isBounded_iff_forall_norm_le.mpr ⟨C ^ 2 + 20, fun y hy ↦ ?_⟩
    obtain ⟨n, rfl⟩ := hy
    dsimp only
    rw [cubicSharpness_eval_iterate_semiconj]
    have hgn : ‖cubicSharpnessG.eval^[n] z‖ ≤ C := hC _ ⟨n, rfl⟩
    have hsq_le : ‖cubicSharpnessG.eval^[n] z‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgn 2
    calc ‖cubicSharpnessS.eval (cubicSharpnessG.eval^[n] z)‖
        = ‖(cubicSharpnessG.eval^[n] z) ^ 2 - 20‖ := by simp [cubicSharpnessS]
      _ ≤ ‖(cubicSharpnessG.eval^[n] z) ^ 2‖ + ‖(20 : ℂ)‖ := norm_sub_le _ _
      _ = ‖cubicSharpnessG.eval^[n] z‖ ^ 2 + 20 := by rw [norm_pow]; norm_num
      _ ≤ C ^ 2 + 20 := by linarith

private lemma cubicSharpness_disjoint_criticalPoints_G :
    Disjoint cubicSharpnessG.criticalPoints cubicSharpnessG.filledJuliaSet := by
  rw [disjoint_left]
  intro c hc hcK
  have hc_sq : c ^ 2 = 10 := by
    have hev : (3 * c ^ 2 - 30 : ℂ) = 0 := by
      have hder : cubicSharpnessG.derivative = C 3 * X ^ 2 - C 30 := by
        dsimp [cubicSharpnessG]
        simp only [derivative_sub, derivative_pow, derivative_X, mul_one, derivative_mul,
          derivative_C, zero_mul, zero_add]
        push_cast; ring
      rw [mem_criticalPoints, hder] at hc
      simpa using hc
    linear_combination hev / 3
  have hGc_norm : ‖cubicSharpnessG.eval c‖ = 20 * Real.sqrt 10 := by
    have hev : cubicSharpnessG.eval c = -20 * c := by
      calc cubicSharpnessG.eval c = c * c ^ 2 - 30 * c := by simp [cubicSharpnessG]; ring
        _ = c * 10 - 30 * c := by rw [hc_sq]
        _ = -20 * c := by ring
    have hc_norm : ‖c‖ = Real.sqrt 10 := by
      have hsq : ‖c‖ ^ 2 = 10 := by
        rw [← norm_pow, hc_sq]; norm_num
      rw [← Real.sqrt_sq (norm_nonneg c), hsq]
    rw [hev, norm_mul, show ‖(-20 : ℂ)‖ = 20 by norm_num, hc_norm]
  have hG_esc : ∀ w : ℂ, 7 ≤ ‖w‖ → 2 * ‖w‖ ≤ ‖cubicSharpnessG.eval w‖ := fun w hw ↦ by
    have h1 : cubicSharpnessG.eval w = w ^ 3 - 30 * w := by simp [cubicSharpnessG]
    rw [h1]
    have htri := norm_sub_norm_le (w ^ 3) (30 * w)
    rw [norm_pow, norm_mul, show ‖(30 : ℂ)‖ = 30 by norm_num] at htri
    have hpow : 49 * ‖w‖ ≤ ‖w‖ ^ 3 := by
      have hsq : 49 ≤ ‖w‖ ^ 2 := by nlinarith
      calc 49 * ‖w‖ ≤ ‖w‖ ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg w)
        _ = ‖w‖ ^ 3 := by ring
    linarith
  have hGc_ge : 7 ≤ ‖cubicSharpnessG.eval c‖ := by
    rw [hGc_norm]
    have hsqrt : (3 : ℝ) ≤ Real.sqrt 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hG_grow : ∀ n : ℕ, 7 * (2 : ℝ) ^ n ≤ ‖cubicSharpnessG.eval^[n + 1] c‖ := fun n ↦ by
    induction n with
    | zero => simpa using hGc_ge
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk7 : 7 ≤ ‖cubicSharpnessG.eval^[k + 1] c‖ :=
        (show (7 : ℝ) ≤ 7 * 2 ^ k by
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          linarith).trans ih
      calc 7 * (2 : ℝ) ^ (k + 1) = 2 * (7 * 2 ^ k) := by ring
        _ ≤ 2 * ‖cubicSharpnessG.eval^[k + 1] c‖ := by linarith
        _ ≤ ‖cubicSharpnessG.eval (cubicSharpnessG.eval^[k + 1] c)‖ := hG_esc _ hk7
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (mem_filledJuliaSet_iff.mp hcK)
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 7)) (C + 1)).exists
  linarith [hC _ ⟨n + 1, rfl⟩, hG_grow n]

private lemma cubicSharpness_isTotallyDisconnected_K :
    IsTotallyDisconnected cubicSharpnessP.filledJuliaSet := by
  have hG2 : 2 ≤ cubicSharpnessG.natDegree := by rw [natDegree_cubicSharpnessG]; omega
  have hCG : Descriptive.IsCantorSet cubicSharpnessG.filledJuliaSet :=
    isCantorSet_filledJuliaSet_of_disjoint_criticalPoints hG2
      cubicSharpness_disjoint_criticalPoints_G
  have hKG_cpt : IsCompact cubicSharpnessG.filledJuliaSet := hCG.isCompact
  have hKG_td : IsTotallyDisconnected cubicSharpnessG.filledJuliaSet := hCG.isTotallyDisconnected
  intro T hTK hT_pre x hx y hy
  by_contra hne
  have hS_inj : ∀ a b : ℂ, cubicSharpnessS.eval a = cubicSharpnessS.eval b ↔ a = b ∨ a = -b := by
    intro a b
    simp only [cubicSharpnessS, eval_sub, eval_pow, eval_X, eval_C]
    constructor
    · intro h
      have hsq : (a - b) * (a + b) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hsq with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl) <;> ring
  have hx_im : x ∈ cubicSharpnessS.eval '' cubicSharpnessG.filledJuliaSet :=
    cubicSharpness_filledJuliaSet_P_eq_image ▸ hTK hx
  have hy_im : y ∈ cubicSharpnessS.eval '' cubicSharpnessG.filledJuliaSet :=
    cubicSharpness_filledJuliaSet_P_eq_image ▸ hTK hy
  obtain ⟨u, huG, rfl⟩ := hx_im
  obtain ⟨v, hvG, rfl⟩ := hy_im
  have huv_ne : u ≠ v := fun h ↦ hne (congrArg cubicSharpnessS.eval h)
  have hu_negv : u ≠ -v := fun h ↦ hne (by
    change cubicSharpnessS.eval u = cubicSharpnessS.eval v
    rw [h]
    exact (hS_inj (-v) v).mpr (Or.inr rfl))
  have hKG_sub_td : TotallyDisconnectedSpace cubicSharpnessG.filledJuliaSet :=
    ⟨fun s _ hs x₁ hx₁ x₂ hx₂ ↦
      Subtype.ext (hKG_td (Subtype.val '' s) (Subtype.coe_image_subset _ _)
        (hs.image _ continuous_subtypeVal.continuousOn) ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩)⟩
  have hKG_cpt_sp : CompactSpace cubicSharpnessG.filledJuliaSet :=
    isCompact_iff_compactSpace.mp hKG_cpt
  let u₀ : cubicSharpnessG.filledJuliaSet := ⟨u, huG⟩
  let v₀ : cubicSharpnessG.filledJuliaSet := ⟨v, hvG⟩
  let negv₀ : cubicSharpnessG.filledJuliaSet := ⟨-v, cubicSharpness_filledJuliaSet_G_neg hvG⟩
  have hu_ne_v : u₀ ≠ v₀ := fun h ↦ huv_ne (congrArg Subtype.val h)
  have hu_ne_negv : u₀ ≠ negv₀ := fun h ↦ hu_negv (congrArg Subtype.val h)
  have hv_ncc : v₀ ∉ connectedComponent u₀ := fun h ↦
    hu_ne_v (Eq.symm (by simpa [connectedComponent_eq_singleton] using h))
  have hnegv_ncc : negv₀ ∉ connectedComponent u₀ := fun h ↦
    hu_ne_negv (Eq.symm (by simpa [connectedComponent_eq_singleton] using h))
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter, not_forall] at hv_ncc hnegv_ncc
  obtain ⟨⟨A₁, hA₁_clopen, huA₁⟩, hvA₁⟩ := hv_ncc
  obtain ⟨⟨A₂, hA₂_clopen, huA₂⟩, hnegvA₂⟩ := hnegv_ncc
  let A : Set cubicSharpnessG.filledJuliaSet := A₁ ∩ A₂
  have hA_clopen : IsClopen A := hA₁_clopen.inter hA₂_clopen
  have huA : u₀ ∈ A := ⟨huA₁, huA₂⟩
  have hvA : v₀ ∉ A := fun h ↦ hvA₁ h.1
  have hnegvA : negv₀ ∉ A := fun h ↦ hnegvA₂ h.2
  let negK : cubicSharpnessG.filledJuliaSet → cubicSharpnessG.filledJuliaSet :=
    fun w ↦ ⟨-w.val, cubicSharpness_filledJuliaSet_G_neg w.property⟩
  have hnegK_cont : Continuous negK := continuous_subtypeVal.neg.subtype_mk _
  let B : Set cubicSharpnessG.filledJuliaSet := A ∪ negK ⁻¹' A
  have hB_clopen : IsClopen B := hA_clopen.union (hA_clopen.preimage hnegK_cont)
  have hB_symm : ∀ w : cubicSharpnessG.filledJuliaSet, w ∈ B ↔ negK w ∈ B := fun w ↦ by
    simp only [B, mem_union, mem_preimage, negK, neg_neg]
    exact or_comm
  have huB : u₀ ∈ B := Or.inl huA
  have hvB : v₀ ∉ B := by
    rintro (hv1 | hv2)
    · exact hvA hv1
    · exact hnegvA hv2
  let K₁ : Set ℂ := Subtype.val '' B
  let K₂ : Set ℂ := Subtype.val '' Bᶜ
  have hK₁_cpt : IsCompact K₁ := hB_clopen.isClosed.isCompact.image continuous_subtypeVal
  have hK₂_cpt : IsCompact K₂ := hB_clopen.compl.isClosed.isCompact.image continuous_subtypeVal
  let S₁ : Set ℂ := cubicSharpnessS.eval '' K₁
  let S₂ : Set ℂ := cubicSharpnessS.eval '' K₂
  have hS₁_closed : IsClosed S₁ := (hK₁_cpt.image cubicSharpnessS.continuous).isClosed
  have hS₂_closed : IsClosed S₂ := (hK₂_cpt.image cubicSharpnessS.continuous).isClosed
  have hS_disj : Disjoint S₁ S₂ := disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨w₁, ⟨⟨w₁', hw₁'B, rfl⟩, rfl⟩⟩ := hz₁
    obtain ⟨w₂, ⟨⟨w₂', hw₂'Bc, rfl⟩, heq⟩⟩ := hz₂
    rcases (hS_inj w₁'.val w₂'.val).mp heq.symm with h12 | h12
    · exact hw₂'Bc (Subtype.ext h12 ▸ hw₁'B)
    · have hneg_eq : negK w₁' = w₂' := Subtype.ext (by simp [negK, h12])
      exact hw₂'Bc (hneg_eq ▸ (hB_symm w₁').mp hw₁'B)
  have hcov : cubicSharpnessP.filledJuliaSet ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    rw [cubicSharpness_filledJuliaSet_P_eq_image] at hz
    obtain ⟨w, hwG, rfl⟩ := hz
    by_cases hwB : (⟨w, hwG⟩ : cubicSharpnessG.filledJuliaSet) ∈ B
    · exact Or.inl ⟨w, ⟨⟨w, hwG⟩, hwB, rfl⟩, rfl⟩
    · exact Or.inr ⟨w, ⟨⟨w, hwG⟩, hwB, rfl⟩, rfl⟩
  have hT_sub_union : T ⊆ S₁ ∪ S₂ := hTK.trans hcov
  have hTu : (T ∩ S₁).Nonempty :=
    ⟨cubicSharpnessS.eval u, hx, ⟨u, ⟨u₀, huB, rfl⟩, rfl⟩⟩
  have hTv : (T ∩ S₂).Nonempty :=
    ⟨cubicSharpnessS.eval v, hy, ⟨v, ⟨v₀, hvB, rfl⟩, rfl⟩⟩
  rcases hT_pre S₂ᶜ S₁ᶜ hS₂_closed.isOpen_compl hS₁_closed.isOpen_compl
    (fun z _ ↦ by
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      exact disjoint_left.mp hS_disj hnot.2 hnot.1)
    (let ⟨w, hwT, hwS₁⟩ := hTu; ⟨w, hwT, fun hwS₂ ↦ disjoint_left.mp hS_disj hwS₁ hwS₂⟩)
    (let ⟨w, hwT, hwS₂⟩ := hTv; ⟨w, hwT, fun hwS₁ ↦ disjoint_left.mp hS_disj hwS₁ hwS₂⟩) with
    ⟨w, hwT, hwS₂c, hwS₁c⟩
  rcases hT_sub_union hwT with hwS₁ | hwS₂
  · exact hwS₁c hwS₁
  · exact hwS₂c hwS₂

private lemma cubicSharpness_no_isolated_points :
    Preperfect cubicSharpnessP.filledJuliaSet := by
  have hG2 : 2 ≤ cubicSharpnessG.natDegree := by rw [natDegree_cubicSharpnessG]; omega
  have hCG : Descriptive.IsCantorSet cubicSharpnessG.filledJuliaSet :=
    isCantorSet_filledJuliaSet_of_disjoint_criticalPoints hG2
      cubicSharpness_disjoint_criticalPoints_G
  rw [preperfect_iff_nhds]
  intro w hw T hT
  rw [cubicSharpness_filledJuliaSet_P_eq_image] at hw
  obtain ⟨u, huG, rfl⟩ := hw
  have hT_pre : cubicSharpnessS.eval ⁻¹' T ∈ 𝓝 u :=
    cubicSharpnessS.continuous.continuousAt.preimage_mem_nhds hT
  by_cases hu0 : u = 0
  · subst hu0
    obtain ⟨v, ⟨hvT, hvG⟩, hvu⟩ := (preperfect_iff_nhds.mp hCG.preperfect) 0 huG _ hT_pre
    refine ⟨cubicSharpnessS.eval v, ⟨hvT, cubicSharpness_filledJuliaSet_P_eq_image ▸
      ⟨v, hvG, rfl⟩⟩, fun heq ↦ hvu ?_⟩
    simp only [cubicSharpnessS, eval_sub, eval_pow, eval_X, eval_C] at heq
    exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination heq)
  · have hV : cubicSharpnessS.eval ⁻¹' T \ {-u} ∈ 𝓝 u :=
      sdiff_mem hT_pre (isOpen_ne.mem_nhds (fun h ↦ hu0 (by linear_combination h / 2)))
    obtain ⟨v, ⟨⟨hvT, hv_neg⟩, hvG⟩, hvu⟩ := (preperfect_iff_nhds.mp hCG.preperfect) u huG _ hV
    refine ⟨cubicSharpnessS.eval v, ⟨hvT, cubicSharpness_filledJuliaSet_P_eq_image ▸
      ⟨v, hvG, rfl⟩⟩, fun heq ↦ ?_⟩
    have hsq : v ^ 2 = u ^ 2 := by
      have : cubicSharpnessS.eval v = cubicSharpnessS.eval u := heq
      simp only [cubicSharpnessS, eval_sub, eval_pow, eval_X, eval_C] at this
      linear_combination this
    have hfac : (v - u) * (v + u) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hvu (sub_eq_zero.mp h1)
    · exact hv_neg (mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h2))

/-- **Cubic sharpness counterexample (Cantor set form)**: the polynomial
$P(X) = X^3 - 300 X + 1980 \in \mathbb{C}[X]$ has $\mathcal{J}(P) = K(P)$ a Cantor set (hence
totally disconnected), even though $10 \in \mathrm{Crit}(P) \cap K(P)$. -/
theorem isCantorSet_juliaSet_X_cube_sub_three_hundred_X_add_1980 :
    let P : ℂ[X] := X ^ 3 - C 300 * X + C 1980
    Descriptive.IsCantorSet (Dynamics.juliaSet P.eval) ∧
      IsTotallyDisconnected (Dynamics.juliaSet P.eval) ∧
      P.criticalPoints = {10, -10} ∧
      (10 : ℂ) ∈ P.filledJuliaSet ∧
      (-10 : ℂ) ∉ P.filledJuliaSet := by
  intro P
  change Descriptive.IsCantorSet (Dynamics.juliaSet cubicSharpnessP.eval) ∧
    IsTotallyDisconnected (Dynamics.juliaSet cubicSharpnessP.eval) ∧
    cubicSharpnessP.criticalPoints = {10, -10} ∧
    (10 : ℂ) ∈ cubicSharpnessP.filledJuliaSet ∧
    (-10 : ℂ) ∉ cubicSharpnessP.filledJuliaSet
  have hP3 : cubicSharpnessP.natDegree = 3 := natDegree_cubicSharpnessP
  have hP2 : 2 ≤ cubicSharpnessP.natDegree := by omega
  have hK_td : IsTotallyDisconnected cubicSharpnessP.filledJuliaSet :=
    cubicSharpness_isTotallyDisconnected_K
  have hJK : Dynamics.juliaSet cubicSharpnessP.eval = cubicSharpnessP.filledJuliaSet :=
    juliaSet_eval_eq_filledJuliaSet_of_isTotallyDisconnected hP2 hK_td
  have hK_cantor : Descriptive.IsCantorSet cubicSharpnessP.filledJuliaSet :=
    ⟨cubicSharpnessP.filledJuliaSet_nonempty hP2, cubicSharpnessP.isCompact_filledJuliaSet hP2,
      ⟨cubicSharpnessP.isClosed_filledJuliaSet hP2, cubicSharpness_no_isolated_points⟩, hK_td⟩
  have hcrit : cubicSharpnessP.criticalPoints = {10, -10} := by
    ext c
    have hder : cubicSharpnessP.derivative = C 3 * X ^ 2 - C 300 := by
      dsimp [cubicSharpnessP]
      simp only [derivative_add, derivative_sub, derivative_pow, derivative_X, mul_one,
        derivative_mul, derivative_C, zero_mul, zero_add, add_zero]
      push_cast; ring
    rw [mem_criticalPoints, hder]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have hfac : (c - 10) * (c + 10) = 0 := by linear_combination h / 3
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl) <;> ring
  have h10 : (10 : ℂ) ∈ cubicSharpnessP.filledJuliaSet := by
    have hP10 : cubicSharpnessP.eval 10 = -20 := by dsimp [cubicSharpnessP]; norm_num
    have hPneg20 : cubicSharpnessP.eval (-20) = -20 := by dsimp [cubicSharpnessP]; norm_num
    have hiter : ∀ n : ℕ, cubicSharpnessP.eval^[n + 1] 10 = -20 := fun n ↦ by
      induction n with
      | zero => simpa using hP10
      | succ k ih => rw [Function.iterate_succ_apply', ih, hPneg20]
    refine mem_filledJuliaSet_iff.mpr ((isBounded_insert.mpr (isBounded_singleton (x := (-20 : ℂ)))
      : IsBounded ({10, -20} : Set ℂ)).subset ?_)
    rintro _ ⟨_ | n, rfl⟩
    · exact mem_insert 10 {-20}
    · dsimp only; rw [hiter n]; exact mem_insert_of_mem 10 (mem_singleton (-20))
  have hneg10 : (-10 : ℂ) ∉ cubicSharpnessP.filledJuliaSet := fun hmem ↦ by
    have hP_esc : ∀ w : ℂ, 30 ≤ ‖w‖ → 2 * ‖w‖ ≤ ‖cubicSharpnessP.eval w‖ := fun w hw ↦ by
      have h1 : cubicSharpnessP.eval w = w ^ 3 - 300 * w + 1980 := by
        dsimp [cubicSharpnessP]; simp
      rw [h1]
      have htri1 := norm_sub_norm_le (w ^ 3 - 300 * w) (-1980)
      have htri2 := norm_sub_norm_le (w ^ 3) (300 * w)
      rw [sub_neg_eq_add] at htri1
      rw [norm_neg, show ‖(1980 : ℂ)‖ = 1980 by norm_num] at htri1
      rw [norm_pow, norm_mul, show ‖(300 : ℂ)‖ = 300 by norm_num] at htri2
      have hpow : 900 * ‖w‖ ≤ ‖w‖ ^ 3 := by
        have hsq : 900 ≤ ‖w‖ ^ 2 := by nlinarith
        calc 900 * ‖w‖ ≤ ‖w‖ ^ 2 * ‖w‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg w)
          _ = ‖w‖ ^ 3 := by ring
      linarith
    have hP_neg10 : cubicSharpnessP.eval (-10) = 3980 := by dsimp [cubicSharpnessP]; norm_num
    have hgrow : ∀ n : ℕ, 30 * (2 : ℝ) ^ n ≤ ‖cubicSharpnessP.eval^[n + 1] (-10)‖ := fun n ↦ by
      induction n with
      | zero =>
        rw [Function.iterate_one, hP_neg10]
        norm_num
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have hk30 : 30 ≤ ‖cubicSharpnessP.eval^[k + 1] (-10)‖ :=
          (show (30 : ℝ) ≤ 30 * 2 ^ k by
            have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
            linarith).trans ih
        calc 30 * (2 : ℝ) ^ (k + 1) = 2 * (30 * 2 ^ k) := by ring
          _ ≤ 2 * ‖cubicSharpnessP.eval^[k + 1] (-10)‖ := by linarith
          _ ≤ ‖cubicSharpnessP.eval (cubicSharpnessP.eval^[k + 1] (-10))‖ := hP_esc _ hk30
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (mem_filledJuliaSet_iff.mp hmem)
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 30)) (C + 1)).exists
    linarith [hC _ ⟨n + 1, rfl⟩, hgrow n]
  exact ⟨hJK ▸ hK_cantor, hJK ▸ hK_td, hcrit, h10, hneg10⟩

/-- **Existence of a cubic Fatou dust with a bounded critical point**: there exists a complex
polynomial $P$ of degree $3$ whose Julia set $\mathcal{J}(P)$ is totally disconnected (indeed, a
Cantor set), while $P$ admits a critical point $c \in \mathrm{Crit}(P) \cap K(P)$ and another
critical point outside $K(P)$. -/
theorem exists_cubic_isTotallyDisconnected_juliaSet_and_mem_criticalPoints_filledJuliaSet :
    ∃ P : ℂ[X], P.natDegree = 3 ∧
      IsTotallyDisconnected (Dynamics.juliaSet P.eval) ∧
      Descriptive.IsCantorSet (Dynamics.juliaSet P.eval) ∧
      (∃ c₁ ∈ P.criticalPoints, c₁ ∈ P.filledJuliaSet) ∧
      ∃ c₂ ∈ P.criticalPoints, c₂ ∉ P.filledJuliaSet := by
  obtain ⟨hcantor, htd, hcrit, h10, hneg10⟩ :=
    isCantorSet_juliaSet_X_cube_sub_three_hundred_X_add_1980
  refine ⟨X ^ 3 - C 300 * X + C 1980, ?_, htd, hcantor,
    ⟨10, by rw [hcrit]; simp, h10⟩, ⟨-10, by rw [hcrit]; simp, hneg10⟩⟩
  compute_degree!

end CubicSharpnessCounterexample

end Polynomial
