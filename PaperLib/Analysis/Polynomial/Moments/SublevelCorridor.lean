module

public import PaperLib.Analysis.Polynomial.Moments.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Polynomial Sublevel Derivative Bounds and Logarithmic Corridor Lifting

Quantitative root-multiplicity derivative lower bounds on compact polynomial sublevel sets and
holomorphic root-and-logarithm branch lifting over star-shaped logarithmic slit corridors for
complex polynomials:

1. **Nonzero critical-or-endpoint values and sublevel derivative lower bounds**: for every complex
   polynomial `P : ℂ[X]` of degree $n \ge 1$, the set
   `PaperLib.Polynomial.criticalEndpointValues P 0 1 \ {0}` is nonempty, every sublevel set
   `{z : ℂ | ‖P.eval z‖ ≤ R}` is compact, and whenever
   $0 < r_0 < \min\{|s| : s \in \mathcal{S}_{0,1}(P) \setminus \{0\}\}$ there exists $c > 0$ such
   that $c |P(z)|^{n-1} \le |P'(z)|^n$ and $c |P(z)| \le |P'(z) z (z - 1)|$ throughout
   $\{z \in \mathbb{C} : |P(z)| \le r_0 / 2\}$.
2. **Star-shaped logarithmic corridor and holomorphic root/logarithm branches**: the corridor
   `PaperLib.Complex.logCorridor r₀ ε₀` is open, star-convex about $\log(r_0 / 2)$, connected, and
   simply connected; choosing a sector angle $\theta_0$ and half-width
   $\varepsilon_0 \in (0, \pi / 2)$ avoiding $\mathcal{S}_{0,1}(P) \setminus \{0\}$, the
   exponential map $\omega(u) = e^{u + i\theta_0}$ lifts along `P.eval` to $n$ pairwise distinct
   holomorphic root branches $z_j$ on the corridor accompanied by holomorphic logarithm branches
   $L_j$ of $1 - z_j^{-1}$ agreeing with the principal logarithm $\mathrm{Log}(1 - z_j^{-1})$ on
   the right half-strip $\{\mathrm{Re}\,u > \sigma_\infty,\; |\mathrm{Im}\,u| < \varepsilon_0\}$.

## Main definitions

- `PaperLib.Complex.logCorridor`

## Main results

- `PaperLib.Polynomial.criticalEndpointValues_diff_zero_nonempty`,
  `PaperLib.Polynomial.exists_pos_lt_norm_criticalEndpointValues`
- `PaperLib.Polynomial.isCompact_sublevel_eval`, `PaperLib.Polynomial.nonempty_sublevel_eval`,
  `PaperLib.Polynomial.exists_sublevel_derivative_lower_bounds`
- `PaperLib.Complex.logCorridor_def`, `PaperLib.Complex.mem_logCorridor`,
  `PaperLib.Complex.ofReal_log_half_mem_logCorridor`, `PaperLib.Complex.nonempty_logCorridor`,
  `PaperLib.Complex.isOpen_logCorridor`, `PaperLib.Complex.starConvex_logCorridor`,
  `PaperLib.Complex.isSimplyConnected_logCorridor`, `PaperLib.Complex.isConnected_logCorridor`,
  `PaperLib.Complex.exists_exp_add_mul_I_notMem_of_finite`
- `PaperLib.Polynomial.exists_holomorphic_root_and_log_branches_on_logCorridor`

## References

- M. Müger and L. Tuset, *On the moments of a polynomial in one variable*, Indag. Math. (N.S.) 31
  (2020), 147–151, DOI: 10.1016/j.indag.2019.11.003.
- F. Pakovich and M. Muzychuk, *Solution of the polynomial moment problem*, Proc. Lond. Math. Soc.
  (3) 99 (2009), 633–657, DOI: 10.1112/plms/pdp010.
- R. Wong, *Asymptotic Approximations of Integrals*, Classics Appl. Math. 34, SIAM, 2001,
  DOI: 10.1137/1.9780898719260.
- K. Schmüdgen, *The Moment Problem*, Grad. Texts in Math. 277, Springer, 2017,
  DOI: 10.1007/978-3-319-64546-9.
* Greg Markowsky, Dylan Phung, *Remarks on results by Müger and Tuset on the moments of
  polynomials*, arXiv:2011.06344 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped Polynomial Topology

/-! ### 1. Nonzero Critical-or-Endpoint Values and Compact Sublevel Sets -/

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- For any complex polynomial `P` of degree at least $1$, the critical-and-endpoint value set
`PaperLib.Polynomial.criticalEndpointValues P 0 1` contains at least one nonzero value. -/
theorem criticalEndpointValues_diff_zero_nonempty {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) :
    (criticalEndpointValues P 0 1 \ {0}).Nonempty := by
  rw [Set.sdiff_nonempty]
  intro hsub
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have heval0 : P.eval 0 = 0 := Set.mem_singleton_iff.mp <| hsub <| by simp
  have heval1 : P.eval 1 = 0 := Set.mem_singleton_iff.mp <| hsub <| by simp
  have h0_mem : (0 : ℂ) ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr heval0)
  have h1_mem : (1 : ℂ) ∈ P.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr heval1)
  have hcard_ge_two : 2 ≤ P.roots.toFinset.card := by
    have hpair : ({0, 1} : Finset ℂ) ⊆ P.roots.toFinset := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hz1]; exact h1_mem
    exact (by norm_num : ({0, 1} : Finset ℂ).card = 2) ▸ Finset.card_le_card hpair
  have hdeg2 : 2 ≤ P.natDegree := by
    calc 2 ≤ P.roots.toFinset.card := hcard_ge_two
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le P.roots
      _ = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hP'_ne : P.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hroots_sub : P.derivative.roots.toFinset ⊆ P.roots.toFinset := by
    intro z hz
    have hz_deriv : P.derivative.eval z = 0 :=
      (mem_roots hP'_ne).mp (Multiset.mem_toFinset.mp hz)
    have hz_eval : P.eval z = 0 :=
      Set.mem_singleton_iff.mp (hsub (mem_criticalEndpointValues.mpr (Or.inl ⟨z, hz_deriv, rfl⟩)))
    exact Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr hz_eval)
  have hsum_P : P.natDegree =
      (∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x - 1)) + P.roots.toFinset.card := by
    calc P.natDegree = Multiset.card P.roots := IsAlgClosed.card_roots_eq_natDegree.symm
      _ = ∑ x ∈ P.roots.toFinset, P.roots.count x := (Multiset.toFinset_sum_count_eq _).symm
      _ = ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x - 1 + 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hpos : 1 ≤ P.roots.count x :=
            Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))
          rw [← count_roots]; omega
      _ = (∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x - 1)) + P.roots.toFinset.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_P' : P.natDegree - 1 = ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x - 1) := by
    calc P.natDegree - 1 = P.derivative.natDegree := (natDegree_derivative P).symm
      _ = Multiset.card P.derivative.roots := IsAlgClosed.card_roots_eq_natDegree.symm
      _ = ∑ x ∈ P.derivative.roots.toFinset, P.derivative.roots.count x :=
          (Multiset.toFinset_sum_count_eq _).symm
      _ = ∑ x ∈ P.roots.toFinset, P.derivative.roots.count x := by
          refine Finset.sum_subset hroots_sub fun x _ hx_not ↦ ?_
          exact Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx_not)
      _ = ∑ x ∈ P.roots.toFinset, (P.rootMultiplicity x - 1) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [count_roots,
            derivative_rootMultiplicity_of_root ((mem_roots hP0).mp (Multiset.mem_toFinset.mp hx))]
  omega

/-- For any complex polynomial `P` of degree at least $1$, there exists $r_0 \in (0, 1)$ strictly
smaller than the modulus of every nonzero element of
`PaperLib.Polynomial.criticalEndpointValues P 0 1`. -/
theorem exists_pos_lt_norm_criticalEndpointValues {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) :
    ∃ r₀ > 0, r₀ < 1 ∧ ∀ s ∈ criticalEndpointValues P 0 1, s ≠ 0 → r₀ < ‖s‖ := by
  let S' : Set ℂ := criticalEndpointValues P 0 1 \ {0}
  have hS'_fin : S'.Finite := (criticalEndpointValues_finite P 0 1).sdiff
  have hS'_ne : S'.Nonempty := criticalEndpointValues_diff_zero_nonempty hdeg
  let N : Set ℝ := norm '' S'
  have hN_fin : N.Finite := hS'_fin.image norm
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hN_fin.isCompact.sInf_mem (hS'_ne.image norm)
  have hsInf_pos : 0 < sInf N := by
    rw [← hs₀_eq]
    exact norm_pos_iff.mpr hs₀.2
  let r₀ : ℝ := min (1 / 2) (sInf N / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (half_pos hsInf_pos)
  have hr₀_lt_one : r₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨r₀, hr₀_pos, hr₀_lt_one, fun s hs hs0 ↦ ?_⟩
  have hs_le : sInf N ≤ ‖s‖ :=
    csInf_le hN_fin.bddBelow (Set.mem_image_of_mem norm ⟨hs, hs0⟩)
  have hr₀_lt_sInf : r₀ < sInf N :=
    (min_le_right _ _).trans_lt (half_lt_self hsInf_pos)
  exact hr₀_lt_sInf.trans_le hs_le

/-- Every closed modulus sublevel set `{z : ℂ | ‖P.eval z‖ ≤ R}` of a nonconstant complex
polynomial `P` is compact. -/
theorem isCompact_sublevel_eval {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) (R : ℝ) :
    IsCompact {z : ℂ | ‖P.eval z‖ ≤ R} := by
  have hpre : {z : ℂ | ‖P.eval z‖ ≤ R} = P.eval ⁻¹' Metric.closedBall 0 R := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hpre]
  exact (P.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hdeg)).isCompact_preimage
    (isCompact_closedBall 0 R)

/-- Every closed modulus sublevel set `{z : ℂ | ‖P.eval z‖ ≤ R}` with $R \ge 0$ of a nonconstant
complex polynomial `P` is nonempty. -/
theorem nonempty_sublevel_eval {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) {R : ℝ} (hR : 0 ≤ R) :
    {z : ℂ | ‖P.eval z‖ ≤ R}.Nonempty := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  exact ⟨ζ, by simp [IsRoot.def.mp hζ, hR]⟩

/-! ### 2. Global Root-Multiplicity Identities and Sublevel Derivative Lower Bounds -/

private def rootLogDerivNumer (P : ℂ[X]) : ℂ[X] :=
  ∑ a ∈ P.roots.toFinset, C (P.rootMultiplicity a : ℂ) * ∏ b ∈ P.roots.toFinset.erase a, (X - C b)

private lemma eq_leadingCoeff_mul_prod_pow_rootMultiplicity (P : ℂ[X]) :
    P = C P.leadingCoeff * ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  rwa [prod_multiset_root_eq_finset_root] at hsplit

private lemma derivative_eq_leadingCoeff_mul_prod_pow_sub_one_mul (P : ℂ[X]) :
    P.derivative =
      C P.leadingCoeff *
        (∏ a ∈ P.roots.toFinset, (X - C a) ^ (P.rootMultiplicity a - 1)) *
        rootLogDerivNumer P := by
  let S := P.roots.toFinset
  let m : ℂ → ℕ := fun a ↦ P.rootMultiplicity a
  have hm_pos : ∀ a ∈ S, 1 ≤ m a := fun a ha ↦ by
    dsimp [m]
    rw [← count_roots]
    exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha))
  conv_lhs => rw [eq_leadingCoeff_mul_prod_pow_rootMultiplicity P]
  rw [derivative_C_mul, derivative_prod_finset]
  have hsum : (∑ a ∈ S, (∏ b ∈ S.erase a, (X - C b) ^ m b) *
        derivative ((X - C a) ^ m a)) =
      (∏ b ∈ S, (X - C b) ^ (m b - 1)) * rootLogDerivNumer P := by
    rw [rootLogDerivNumer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hderiv_a : derivative ((X - C a) ^ m a) =
        C (m a : ℂ) * (X - C a) ^ (m a - 1) := by
      rw [derivative_pow, derivative_X_sub_C, mul_one, C_eq_natCast]
    have herase_pow : ∏ b ∈ S.erase a, (X - C b) ^ m b =
        (∏ b ∈ S.erase a, (X - C b) ^ (m b - 1)) * ∏ b ∈ S.erase a, (X - C b) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb ↦ ?_
      have hb1 : 1 ≤ m b := hm_pos b (Finset.mem_of_mem_erase hb)
      rw [← pow_succ, Nat.sub_add_cancel hb1]
    have hprod_split : ∏ b ∈ S, (X - C b) ^ (m b - 1) =
        (X - C a) ^ (m a - 1) * ∏ b ∈ S.erase a, (X - C b) ^ (m b - 1) :=
      (Finset.mul_prod_erase S (fun b ↦ (X - C b) ^ (m b - 1)) ha).symm
    rw [hderiv_a, herase_pow, hprod_split]
    ring
  rw [hsum, mul_assoc]

private lemma eval_rootLogDerivNumer_ne_zero_of_mem_sublevel {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : ∀ s ∈ criticalEndpointValues P 0 1, s ≠ 0 → r₀ < ‖s‖)
    {z : ℂ} (hz : ‖P.eval z‖ ≤ r₀ / 2) :
    (rootLogDerivNumer P).eval z ≠ 0 := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  let S := P.roots.toFinset
  by_cases hzS : z ∈ S
  · rw [rootLogDerivNumer, eval_finsetSum]
    rw [Finset.sum_eq_single z]
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero ?_ ?_
      · exact Nat.cast_ne_zero.mpr
          (rootMultiplicity_pos hP0 |>.mpr ((mem_roots hP0).mp (Multiset.mem_toFinset.mp hzS))).ne'
      · rw [Finset.prod_ne_zero_iff]
        intro b hb
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
    · intro a _ haz
      rw [eval_mul, eval_C, eval_prod]
      refine mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haz.symm, hzS⟩) ?_)
      simp
    · intro hnot; exact absurd hzS hnot
  · intro hQ0
    have hPz_ne : P.eval z ≠ 0 := fun h0 ↦
      hzS (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr h0))
    have hP'z_zero : P.derivative.eval z = 0 := by
      rw [derivative_eq_leadingCoeff_mul_prod_pow_sub_one_mul P, eval_mul, hQ0, mul_zero]
    have hmem : P.eval z ∈ criticalEndpointValues P 0 1 :=
      mem_criticalEndpointValues.mpr (Or.inl ⟨z, hP'z_zero, rfl⟩)
    have hgt : r₀ < ‖P.eval z‖ := hS (P.eval z) hmem hPz_ne
    linarith

private lemma leadingCoeff_mul_eval_pow_sub_one_mul_pow_eq {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    (z : ℂ) :
    P.leadingCoeff * P.eval z ^ (P.natDegree - 1) * (rootLogDerivNumer P).eval z ^ P.natDegree =
      P.derivative.eval z ^ P.natDegree *
        ∏ a ∈ P.roots.toFinset, (z - a) ^ (P.natDegree - P.rootMultiplicity a) := by
  let S := P.roots.toFinset
  let n := P.natDegree
  let m : ℂ → ℕ := fun a ↦ P.rootMultiplicity a
  have hm_bounds : ∀ a ∈ S, 1 ≤ m a ∧ m a ≤ n := fun a ha ↦ by
    dsimp [m, n]
    rw [← count_roots, ← IsAlgClosed.card_roots_eq_natDegree]
    exact ⟨Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)),
      Multiset.count_le_card a P.roots⟩
  have hPz : P.eval z = P.leadingCoeff * ∏ a ∈ S, (z - a) ^ m a := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_pow_rootMultiplicity P]
    simp [S, m, eval_mul, eval_prod]
  have hP'z : P.derivative.eval z =
      P.leadingCoeff * (∏ a ∈ S, (z - a) ^ (m a - 1)) * (rootLogDerivNumer P).eval z := by
    conv_lhs => rw [derivative_eq_leadingCoeff_mul_prod_pow_sub_one_mul P]
    simp [S, m, eval_mul, eval_prod]
  have hlead_pow : P.leadingCoeff * P.leadingCoeff ^ (n - 1) = P.leadingCoeff ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hdeg]
  have hprod_id :
      (∏ a ∈ S, (z - a) ^ (m a - 1)) ^ n * (∏ a ∈ S, (z - a) ^ (n - m a)) =
        (∏ a ∈ S, (z - a) ^ m a) ^ (n - 1) := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rcases hm_bounds a ha with ⟨ha1, han⟩
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have hn1 : 1 ≤ n := hdeg
    zify [ha1, han, hn1]
    ring
  rw [hPz, hP'z, mul_pow, mul_pow, mul_pow]
  calc P.leadingCoeff * (P.leadingCoeff ^ (n - 1) * (∏ a ∈ S, (z - a) ^ m a) ^ (n - 1)) *
        (rootLogDerivNumer P).eval z ^ n
      = (P.leadingCoeff * P.leadingCoeff ^ (n - 1)) *
          (∏ a ∈ S, (z - a) ^ m a) ^ (n - 1) * (rootLogDerivNumer P).eval z ^ n := by ring
    _ = P.leadingCoeff ^ n *
          ((∏ a ∈ S, (z - a) ^ (m a - 1)) ^ n * ∏ a ∈ S, (z - a) ^ (n - m a)) *
          (rootLogDerivNumer P).eval z ^ n := by rw [hlead_pow, ← hprod_id]
    _ = P.leadingCoeff ^ n * (∏ a ∈ S, (z - a) ^ (m a - 1)) ^ n *
          (rootLogDerivNumer P).eval z ^ n * ∏ a ∈ S, (z - a) ^ (n - m a) := by ring

private lemma eval_mul_rootLogDerivNumer_mul_endpointCompl_eq (P : ℂ[X]) (z : ℂ) :
    P.eval z * (rootLogDerivNumer P).eval z *
        (∏ η ∈ ({0, 1} : Finset ℂ) \ P.roots.toFinset, (z - η)) =
      P.derivative.eval z * z * (z - 1) *
        (∏ a ∈ P.roots.toFinset \ ({0, 1} : Finset ℂ), (z - a)) := by
  let S := P.roots.toFinset
  let E₀ : Finset ℂ := {0, 1}
  let m : ℂ → ℕ := fun a ↦ P.rootMultiplicity a
  have hm_pos : ∀ a ∈ S, 1 ≤ m a := fun a ha ↦ by
    dsimp [m]; rw [← count_roots]
    exact Nat.succ_le_iff.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha))
  have hPz : P.eval z = P.leadingCoeff * ∏ a ∈ S, (z - a) ^ m a := by
    conv_lhs => rw [eq_leadingCoeff_mul_prod_pow_rootMultiplicity P]
    simp [S, m, eval_mul, eval_prod]
  have hP'z : P.derivative.eval z =
      P.leadingCoeff * (∏ a ∈ S, (z - a) ^ (m a - 1)) * (rootLogDerivNumer P).eval z := by
    conv_lhs => rw [derivative_eq_leadingCoeff_mul_prod_pow_sub_one_mul P]
    simp [S, m, eval_mul, eval_prod]
  have hE₀_prod : ∏ η ∈ E₀, (z - η) = z * (z - 1) := by
    simp [E₀]
  have hE₀_split : (∏ η ∈ E₀ ∩ S, (z - η)) * (∏ η ∈ E₀ \ S, (z - η)) = z * (z - 1) := by
    rw [Finset.prod_inter_mul_prod_sdiff, hE₀_prod]
  have hS_split : (∏ a ∈ E₀ ∩ S, (z - a)) * (∏ a ∈ S \ E₀, (z - a)) = ∏ a ∈ S, (z - a) := by
    rw [Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]
  have hpow_merge : (∏ a ∈ S, (z - a) ^ (m a - 1)) * (∏ a ∈ S, (z - a)) =
      ∏ a ∈ S, (z - a) ^ m a := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [← pow_succ, Nat.sub_add_cancel (hm_pos a ha)]
  rw [hPz, hP'z]
  calc P.leadingCoeff * (∏ a ∈ S, (z - a) ^ m a) * (rootLogDerivNumer P).eval z *
        (∏ η ∈ E₀ \ S, (z - η))
      = P.leadingCoeff * ((∏ a ∈ S, (z - a) ^ (m a - 1)) *
          ((∏ a ∈ E₀ ∩ S, (z - a)) * (∏ a ∈ S \ E₀, (z - a)))) *
          (rootLogDerivNumer P).eval z * (∏ η ∈ E₀ \ S, (z - η)) := by
          rw [hS_split, hpow_merge]
    _ = P.leadingCoeff * (∏ a ∈ S, (z - a) ^ (m a - 1)) * (rootLogDerivNumer P).eval z *
          ((∏ a ∈ E₀ ∩ S, (z - a)) * (∏ η ∈ E₀ \ S, (z - η))) *
          (∏ a ∈ S \ E₀, (z - a)) := by ring
    _ = P.leadingCoeff * (∏ a ∈ S, (z - a) ^ (m a - 1)) * (rootLogDerivNumer P).eval z *
          z * (z - 1) * (∏ a ∈ S \ E₀, (z - a)) := by
          rw [hE₀_split]; ring

private lemma exists_pos_ratio_bound_on_compact {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {φ ψ : ℂ → ℝ} (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ_pos : ∀ z ∈ K, 0 < φ z) (hψ_nn : ∀ z ∈ K, 0 ≤ ψ z) :
    ∃ c > 0, ∀ z ∈ K, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → φ z * x = y * ψ z → c * x ≤ y := by
  obtain ⟨z₁, hz₁, hz₁_min⟩ := hK.exists_isMinOn hne hφ_cont.continuousOn
  obtain ⟨z₂, hz₂, hz₂_max⟩ := hK.exists_isMaxOn hne hψ_cont.continuousOn
  let μ : ℝ := φ z₁
  let β : ℝ := ψ z₂
  have hμ_pos : 0 < μ := hφ_pos z₁ hz₁
  have hβ_nn : 0 ≤ β := hψ_nn z₂ hz₂
  have hden_pos : 0 < β + 1 := by linarith
  refine ⟨μ / (β + 1), div_pos hμ_pos hden_pos, fun z hz x y hx hy heq ↦ ?_⟩
  have hμ_le : μ ≤ φ z := hz₁_min hz
  have hψ_le : ψ z ≤ β + 1 := (hz₂_max hz).trans (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  calc μ * x ≤ φ z * x := mul_le_mul_of_nonneg_right hμ_le hx
    _ = y * ψ z := heq
    _ ≤ y * (β + 1) := mul_le_mul_of_nonneg_left hψ_le hy

/-- **Compact sublevel root-multiplicity derivative lower bounds**: for any complex polynomial `P`
of degree $n \ge 1$ and any $r_0 > 0$ strictly below every nonzero modulus in
`PaperLib.Polynomial.criticalEndpointValues P 0 1`, there exists $c > 0$ such that on
$\{z \in \mathbb{C} : |P(z)| \le r_0 / 2\}$ one has both $c |P(z)|^{n-1} \le |P'(z)|^n$ and
$c |P(z)| \le |P'(z) z (z - 1)|$. -/
theorem exists_sublevel_derivative_lower_bounds {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : ∀ s ∈ criticalEndpointValues P 0 1, s ≠ 0 → r₀ < ‖s‖) :
    ∃ c > 0, ∀ z : ℂ, ‖P.eval z‖ ≤ r₀ / 2 →
      c * ‖P.eval z‖ ^ (P.natDegree - 1) ≤ ‖P.derivative.eval z‖ ^ P.natDegree ∧
      c * ‖P.eval z‖ ≤ ‖P.derivative.eval z * z * (z - 1)‖ := by
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt hdeg
  let K : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ r₀ / 2}
  have hK_comp : IsCompact K := isCompact_sublevel_eval hdeg (r₀ / 2)
  have hK_ne : K.Nonempty := nonempty_sublevel_eval hdeg (half_pos hr₀).le
  let S := P.roots.toFinset
  let n := P.natDegree
  let φ₁ : ℂ → ℝ := fun z ↦ ‖P.leadingCoeff * (rootLogDerivNumer P).eval z ^ n‖
  let ψ₁ : ℂ → ℝ := fun z ↦ ‖∏ a ∈ S, (z - a) ^ (n - P.rootMultiplicity a)‖
  have hφ₁_cont : Continuous φ₁ := by
    dsimp [φ₁]
    exact (continuous_const.mul ((rootLogDerivNumer P).continuous.pow n)).norm
  have hψ₁_cont : Continuous ψ₁ := by
    dsimp [ψ₁]
    exact (continuous_finsetProd _ fun a _ ↦ (continuous_id.sub continuous_const).pow _).norm
  have hφ₁_pos : ∀ z ∈ K, 0 < φ₁ z := fun z hz ↦
    norm_pos_iff.mpr <| mul_ne_zero (leadingCoeff_ne_zero.mpr hP0) <|
      pow_ne_zero n (eval_rootLogDerivNumer_ne_zero_of_mem_sublevel hdeg hr₀ hS hz)
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_pos_ratio_bound_on_compact hK_comp hK_ne hφ₁_cont hψ₁_cont
    hφ₁_pos (fun z _ ↦ norm_nonneg _)
  let E₁ : Finset ℂ := ({0, 1} : Finset ℂ) \ S
  let φ₂ : ℂ → ℝ := fun z ↦ ‖(rootLogDerivNumer P).eval z * ∏ η ∈ E₁, (z - η)‖
  let ψ₂ : ℂ → ℝ := fun z ↦ ‖∏ a ∈ S \ ({0, 1} : Finset ℂ), (z - a)‖
  have hφ₂_cont : Continuous φ₂ := by
    dsimp [φ₂]
    exact ((rootLogDerivNumer P).continuous.mul
      (continuous_finsetProd _ fun η _ ↦ continuous_id.sub continuous_const)).norm
  have hψ₂_cont : Continuous ψ₂ := by
    dsimp [ψ₂]
    exact (continuous_finsetProd _ fun a _ ↦ continuous_id.sub continuous_const).norm
  have hφ₂_pos : ∀ z ∈ K, 0 < φ₂ z := by
    intro z hz
    refine norm_pos_iff.mpr (mul_ne_zero
      (eval_rootLogDerivNumer_ne_zero_of_mem_sublevel hdeg hr₀ hS hz) ?_)
    rw [Finset.prod_ne_zero_iff]
    intro η hη hsub
    have hη_eq : z = η := sub_eq_zero.mp hsub
    subst hη_eq
    rcases Finset.mem_sdiff.mp hη with ⟨hη01, hη_notS⟩
    have hPz_ne : P.eval z ≠ 0 := fun h0 ↦
      hη_notS (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr h0))
    have hmem : P.eval z ∈ criticalEndpointValues P 0 1 := by
      rcases Finset.mem_insert.mp hη01 with rfl | hz1
      · simp
      · rw [Finset.mem_singleton.mp hz1]
        simp
    have hgt : r₀ < ‖P.eval z‖ := hS (P.eval z) hmem hPz_ne
    have hle : ‖P.eval z‖ ≤ r₀ / 2 := hz
    linarith
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_pos_ratio_bound_on_compact hK_comp hK_ne hφ₂_cont hψ₂_cont
    hφ₂_pos (fun z _ ↦ norm_nonneg _)
  refine ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun z hz ↦ ⟨?_, ?_⟩⟩
  · have hid₁ := congrArg norm (leadingCoeff_mul_eval_pow_sub_one_mul_pow_eq hdeg z)
    have hnorm₁ : φ₁ z * ‖P.eval z‖ ^ (n - 1) = ‖P.derivative.eval z‖ ^ n * ψ₁ z := by
      dsimp [φ₁, ψ₁, S, n]
      calc ‖P.leadingCoeff * (rootLogDerivNumer P).eval z ^ P.natDegree‖ *
            ‖P.eval z‖ ^ (P.natDegree - 1)
          = ‖P.leadingCoeff * P.eval z ^ (P.natDegree - 1) *
              (rootLogDerivNumer P).eval z ^ P.natDegree‖ := by
              simp only [norm_mul, norm_pow]; ring
        _ = ‖P.derivative.eval z ^ P.natDegree *
              ∏ a ∈ P.roots.toFinset, (z - a) ^ (P.natDegree - P.rootMultiplicity a)‖ := hid₁
        _ = ‖P.derivative.eval z‖ ^ P.natDegree *
              ‖∏ a ∈ P.roots.toFinset, (z - a) ^ (P.natDegree - P.rootMultiplicity a)‖ := by
              rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (pow_nonneg (norm_nonneg _) _)).trans
      (hc₁ z hz _ _ (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _) hnorm₁)
  · have hid₂ := congrArg norm (eval_mul_rootLogDerivNumer_mul_endpointCompl_eq P z)
    have hnorm₂ : φ₂ z * ‖P.eval z‖ = ‖P.derivative.eval z * z * (z - 1)‖ * ψ₂ z := by
      dsimp [φ₂, ψ₂, E₁, S]
      calc ‖(rootLogDerivNumer P).eval z *
              ∏ η ∈ ({0, 1} : Finset ℂ) \ P.roots.toFinset, (z - η)‖ * ‖P.eval z‖
          = ‖P.eval z * (rootLogDerivNumer P).eval z *
              ∏ η ∈ ({0, 1} : Finset ℂ) \ P.roots.toFinset, (z - η)‖ := by
              simp only [norm_mul]; ring
        _ = ‖P.derivative.eval z * z * (z - 1) *
              ∏ a ∈ P.roots.toFinset \ ({0, 1} : Finset ℂ), (z - a)‖ := hid₂
        _ = ‖P.derivative.eval z * z * (z - 1)‖ *
              ‖∏ a ∈ P.roots.toFinset \ ({0, 1} : Finset ℂ), (z - a)‖ := norm_mul _ _
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (norm_nonneg _)).trans
      (hc₂ z hz _ _ (norm_nonneg _) (norm_nonneg _) hnorm₂)

end PaperLib.Polynomial

/-! ### 3. Star-Shaped Logarithmic Corridor and Sector Avoidance -/

namespace PaperLib.Complex

open _root_.Complex

/-- The star-shaped logarithmic slit corridor
$\{u \in \mathbb{C} : \mathrm{Re}\,u < \log r_0 \;\lor\; |\mathrm{Im}\,u| < \varepsilon_0\}$. -/
def logCorridor (r₀ ε₀ : ℝ) : Set ℂ :=
  {u : ℂ | u.re < Real.log r₀ ∨ |u.im| < ε₀}

theorem logCorridor_def (r₀ ε₀ : ℝ) :
    logCorridor r₀ ε₀ = {u : ℂ | u.re < Real.log r₀ ∨ |u.im| < ε₀} := by rfl

@[simp, grind =] theorem mem_logCorridor {r₀ ε₀ : ℝ} {u : ℂ} :
    u ∈ logCorridor r₀ ε₀ ↔ u.re < Real.log r₀ ∨ |u.im| < ε₀ := by rfl

/-- For $r_0 > 0$, the real basepoint $\log(r_0 / 2)$ lies in `PaperLib.Complex.logCorridor r₀ ε₀`.
-/
theorem ofReal_log_half_mem_logCorridor {r₀ : ℝ} (hr₀ : 0 < r₀) (ε₀ : ℝ) :
    ((Real.log (r₀ / 2) : ℝ) : ℂ) ∈ logCorridor r₀ ε₀ := by
  rw [mem_logCorridor, ofReal_re]
  exact Or.inl (Real.log_lt_log (half_pos hr₀) (half_lt_self hr₀))

/-- The logarithmic corridor `PaperLib.Complex.logCorridor r₀ ε₀` is always nonempty. -/
theorem nonempty_logCorridor (r₀ ε₀ : ℝ) : (logCorridor r₀ ε₀).Nonempty := by
  exact ⟨((Real.log r₀ - 1 : ℝ) : ℂ), mem_logCorridor.mpr (Or.inl (by simp))⟩

/-- The logarithmic corridor `PaperLib.Complex.logCorridor r₀ ε₀` is an open subset of `ℂ`. -/
theorem isOpen_logCorridor (r₀ ε₀ : ℝ) : IsOpen (logCorridor r₀ ε₀) := by
  have heq : logCorridor r₀ ε₀ =
      {u : ℂ | u.re < Real.log r₀} ∪ {u : ℂ | |u.im| < ε₀} := by
    rw [logCorridor_def]; rfl
  rw [heq]
  exact (isOpen_lt continuous_re continuous_const).union
    (isOpen_lt continuous_im.abs continuous_const)

/-- For $r_0 > 0$, `PaperLib.Complex.logCorridor r₀ ε₀` is star-convex with respect to the real
basepoint $\log(r_0 / 2)$. -/
theorem starConvex_logCorridor {r₀ : ℝ} (hr₀ : 0 < r₀) (ε₀ : ℝ) :
    StarConvex ℝ ((Real.log (r₀ / 2) : ℝ) : ℂ) (logCorridor r₀ ε₀) := by
  intro u hu a b ha hb hab
  have hx_re : (((Real.log (r₀ / 2) : ℝ) : ℂ)).re < Real.log r₀ := by
    rw [ofReal_re]
    exact Real.log_lt_log (half_pos hr₀) (half_lt_self hr₀)
  rcases mem_logCorridor.mp hu with hre | him
  · refine Or.inl ?_
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1 : a * Real.log (r₀ / 2) < a * Real.log r₀ :=
        mul_lt_mul_of_pos_left hx_re ha_pos
      have h2 : b * u.re ≤ b * Real.log r₀ :=
        mul_le_mul_of_nonneg_left hre.le hb
      linarith [show a * Real.log r₀ + b * Real.log r₀ = Real.log r₀ by
        rw [← add_mul, hab, one_mul]]
  · refine Or.inr ?_
    have him_eq : ((a • ((Real.log (r₀ / 2) : ℝ) : ℂ) + b • u)).im = b * u.im := by
      simp [real_smul]
    rw [him_eq, abs_mul, abs_of_nonneg hb]
    have hb_le : b ≤ 1 := by linarith
    calc b * |u.im| ≤ 1 * |u.im| := mul_le_mul_of_nonneg_right hb_le (abs_nonneg _)
      _ = |u.im| := one_mul _
      _ < ε₀ := him

/-- For $r_0 > 0$, `PaperLib.Complex.logCorridor r₀ ε₀` is simply connected. -/
theorem isSimplyConnected_logCorridor {r₀ : ℝ} (hr₀ : 0 < r₀) (ε₀ : ℝ) :
    IsSimplyConnected (logCorridor r₀ ε₀) :=
  (starConvex_logCorridor hr₀ ε₀).isSimplyConnected (nonempty_logCorridor r₀ ε₀)

/-- For $r_0 > 0$, `PaperLib.Complex.logCorridor r₀ ε₀` is connected. -/
theorem isConnected_logCorridor {r₀ : ℝ} (hr₀ : 0 < r₀) (ε₀ : ℝ) :
    IsConnected (logCorridor r₀ ε₀) :=
  (isSimplyConnected_logCorridor hr₀ ε₀).isPathConnected.isConnected

/-- **Sector avoidance for finite punctured sets**: for any finite set `S : Set ℂ`, there exist a
sector angle $\theta_0 \in \mathbb{R}$ and half-width $\varepsilon_0 \in (0, \pi / 2)$ such that
$\exp(u + i\theta_0) \notin S \setminus \{0\}$ whenever $|\mathrm{Im}\,u| < \varepsilon_0$. -/
theorem exists_exp_add_mul_I_notMem_of_finite {S : Set ℂ} (hS : S.Finite) :
    ∃ θ₀ : ℝ, ∃ ε₀ ∈ Set.Ioo 0 (Real.pi / 2),
      ∀ u : ℂ, |u.im| < ε₀ → _root_.Complex.exp (u + θ₀ * _root_.Complex.I) ∉ S \ {0} := by
  let U : Set ℂ := (fun s : ℂ ↦ s / (‖s‖ : ℂ)) '' (S \ {0})
  have hU_fin : U.Finite := hS.sdiff.image _
  let ψ : ℝ → ℂ := fun θ ↦ _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)
  have hψ_cont : Continuous ψ := by
    dsimp [ψ]; fun_prop
  have hψ_inj : Set.InjOn ψ (Set.Ioo 0 (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      simpa [ψ, exp_ofReal_mul_I_re] using congrArg re heq
    have hsub : Set.Ioo 0 (Real.pi / 2) ⊆ Set.Icc 0 Real.pi := fun θ hθ ↦
      ⟨hθ.1.le, hθ.2.le.trans (half_le_self Real.pi_pos.le)⟩
    exact Real.injOn_cos (hsub hθ₁) (hsub hθ₂) hcos
  have h_inf : (ψ '' Set.Ioo 0 (Real.pi / 2)).Infinite :=
    (Set.Ioo_infinite (half_pos Real.pi_pos)).image hψ_inj
  obtain ⟨_, ⟨⟨θ₀, _, rfl⟩, hθ₀_notU⟩⟩ := (h_inf.sdiff hU_fin).nonempty
  have hopen : IsOpen (ψ ⁻¹' Uᶜ) := hU_fin.isClosed.isOpen_compl.preimage hψ_cont
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen θ₀ hθ₀_notU
  let ε₀ : ℝ := min δ (Real.pi / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hδ_pos (by positivity)
  have hε₀_lt : ε₀ < Real.pi / 2 :=
    (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨θ₀, ε₀, ⟨hε₀_pos, hε₀_lt⟩, fun u hu hmem ↦ ?_⟩
  have hdist : dist (u.im + θ₀) θ₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_right]
    exact hu.trans_le (min_le_left _ _)
  have hnotU : ψ (u.im + θ₀) ∉ U := hδ_ball hdist
  apply hnotU
  refine ⟨_root_.Complex.exp (u + θ₀ * _root_.Complex.I), hmem, ?_⟩
  dsimp only
  have hdecomp : u + θ₀ * _root_.Complex.I =
      (u.re : ℂ) + ((u.im + θ₀ : ℝ) : ℂ) * _root_.Complex.I := by
    conv_lhs => rw [← re_add_im u]
    push_cast; ring
  have hnorm : ‖_root_.Complex.exp (u + θ₀ * _root_.Complex.I)‖ = Real.exp u.re := by
    rw [norm_exp]
    simp
  have hexp_ne : ((Real.exp u.re : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.exp_ne_zero u.re)
  rw [hnorm, hdecomp, exp_add, ← ofReal_exp, mul_div_cancel_left₀ _ hexp_ne]

end PaperLib.Complex

/-! ### 4. Holomorphic Root and Logarithm Branch Lifting on the Corridor -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma exists_distinct_roots_eval_eq {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree) {w₀ : ℂ}
    (hw₀ : w₀ ∉ criticalEndpointValues P 0 1) :
    ∃ α : Fin P.natDegree → ℂ, Function.Injective α ∧ ∀ j : Fin P.natDegree, P.eval (α j) = w₀ := by
  let Q : ℂ[X] := P - C w₀
  have hQ_deg : Q.natDegree = P.natDegree := by
    dsimp [Q]
    exact natDegree_sub_C
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hQ_deg
    omega
  have hQ_deriv : Q.derivative = P.derivative := by
    simp [Q]
  have hnodup : Q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_cases ha : a ∈ Q.roots
    · have ha_root : Q.IsRoot a := (mem_roots hQ_ne).mp ha
      have ha_eval : P.eval a = w₀ := by
        simpa [Q, sub_eq_zero] using ha_root.eq_zero
      have ha_P' : P.derivative.eval a ≠ 0 := fun h0 ↦
        hw₀ (mem_criticalEndpointValues.mpr (Or.inl ⟨a, h0, ha_eval⟩))
      have ha_Q' : ¬ Q.derivative.IsRoot a := by
        rw [hQ_deriv, IsRoot.def]; exact ha_P'
      have hmult0 : Q.derivative.rootMultiplicity a = 0 :=
        rootMultiplicity_eq_zero ha_Q'
      have hmult_sub : Q.derivative.rootMultiplicity a = Q.rootMultiplicity a - 1 :=
        derivative_rootMultiplicity_of_root ha_root
      rw [count_roots]; omega
    · rw [Multiset.count_eq_zero_of_notMem ha]; exact zero_le_one
  have hcard : Q.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, IsAlgClosed.card_roots_eq_natDegree, hQ_deg]
  let e := Q.roots.toFinset.equivFinOfCardEq hcard
  refine ⟨fun j ↦ (e.symm j : ℂ), Subtype.val_injective.comp e.symm.injective, fun j ↦ ?_⟩
  have hroot : Q.IsRoot (e.symm j : ℂ) :=
    (mem_roots hQ_ne).mp (Multiset.mem_toFinset.mp (e.symm j).property)
  simpa [Q, sub_eq_zero] using hroot.eq_zero

private lemma sub_C_eq_leadingCoeff_mul_prod_of_injective_eval {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {w : ℂ} {ζ : Fin P.natDegree → ℂ} (hinj : Function.Injective ζ)
    (heval : ∀ j : Fin P.natDegree, P.eval (ζ j) = w) :
    P - C w = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (ζ j)) := by
  let Q : ℂ[X] := P - C w
  have hP_deg_pos : 0 < P.degree := natDegree_pos_iff_degree_pos.mp hdeg
  have hCw_lt : (C w).degree < P.degree := degree_C_le.trans_lt hP_deg_pos
  have hQ_deg : Q.natDegree = P.natDegree := natDegree_sub_C
  have hQ_lead : Q.leadingCoeff = P.leadingCoeff := leadingCoeff_sub_of_degree_lt hCw_lt
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hQ_deg; omega
  let R : ℂ[X] := ∏ j : Fin P.natDegree, (X - C (ζ j))
  have hR_monic : R.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ζ j)
  have hR_deg : R.natDegree = P.natDegree := by
    dsimp [R]
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (ζ j)]
    simp
  have hR_dvd : R ∣ Q := by
    have himg : R = ∏ z ∈ Finset.univ.image ζ, (X - C z) := by
      rw [Finset.prod_image fun i _ j _ hij ↦ hinj hij]
    rw [himg]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C Function.injective_id hab)
      fun a ha ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    rw [dvd_iff_isRoot, IsRoot.def]
    simp [Q, heval j]
  obtain ⟨g, hg⟩ := hR_dvd
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hQ_ne)
  have hg_deg : g.natDegree = 0 := by
    have hsum := natDegree_mul hR_monic.ne_zero hg_ne
    rw [← hg, hQ_deg, hR_deg] at hsum
    omega
  rw [eq_C_of_natDegree_eq_zero hg_deg] at hg
  have hcoeff : g.coeff 0 = P.leadingCoeff := by
    have hlead := congrArg leadingCoeff hg
    rw [hQ_lead, leadingCoeff_mul, hR_monic.leadingCoeff, one_mul, leadingCoeff_C] at hlead
    exact hlead.symm
  change Q = C P.leadingCoeff * R
  rw [hg, hcoeff, mul_comm]

private lemma exists_holomorphic_root_branches_on_logCorridor {P : ℂ[X]} (hdeg : 1 ≤ P.natDegree)
    {r₀ ε₀ θ₀ : ℝ} (hr₀ : 0 < r₀)
    (hω : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀,
      Complex.exp (u + θ₀ * Complex.I) ∉ criticalEndpointValues P 0 1) :
    ∃ z : Fin P.natDegree → ℂ → ℂ,
      let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
      let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
      (∀ j : Fin P.natDegree, DifferentiableOn ℂ (z j) T) ∧
      (∀ u ∈ T, Function.Injective (fun j : Fin P.natDegree ↦ z j u)) ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        P.eval (z j u) = ω u ∧ z j u ≠ 0 ∧ z j u ≠ 1 ∧ P.derivative.eval (z j u) ≠ 0) ∧
      (∀ u ∈ T, P - C (ω u) = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (z j u))) ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        HasDerivAt (z j) (ω u / P.derivative.eval (z j u)) u) := by
  classical
  let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
  let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
  have hT_open : IsOpen T := PaperLib.Complex.isOpen_logCorridor r₀ ε₀
  have _ : SimplyConnectedSpace T :=
    (PaperLib.Complex.isSimplyConnected_logCorridor hr₀ ε₀).simplyConnectedSpace
  have _ : LocallyPathConnectedSpace T := hT_open.locallyPathConnectedSpace
  let u₀ : ℂ := ((Real.log (r₀ / 2) : ℝ) : ℂ)
  have hu₀ : u₀ ∈ T := PaperLib.Complex.ofReal_log_half_mem_logCorridor hr₀ ε₀
  obtain ⟨α, hα_inj, hα_eval⟩ := exists_distinct_roots_eval_eq hdeg (hω u₀ hu₀)
  let f : C(T, ℂ) := ⟨fun u : T ↦ ω u.val, by dsimp [ω]; fun_prop⟩
  have hf_reg : ∀ u : T, f u ∈ (P.eval '' {k : ℂ | P.derivative.eval k = 0})ᶜ := by
    rintro ⟨u, hu⟩ ⟨k, hk, hku⟩
    exact hω u hu (mem_criticalEndpointValues.mpr (Or.inl ⟨k, hk, hku⟩))
  have hex_lift : ∀ j : Fin P.natDegree,
      ∃! F : C(T, ℂ), F ⟨u₀, hu₀⟩ = α j ∧ P.eval ∘ F = f := fun j ↦
    P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts f (hα_eval j) hf_reg
  choose F hF_spec _ using hex_lift
  let z : Fin P.natDegree → ℂ → ℂ := fun j u ↦ if hu : u ∈ T then F j ⟨u, hu⟩ else 0
  have hz_eq_F : ∀ (j : Fin P.natDegree) (u : ℂ) (hu : u ∈ T), z j u = F j ⟨u, hu⟩ :=
    fun j u hu ↦ dite_eq_left hu
  have hz_cont : ∀ j : Fin P.natDegree, ContinuousOn (z j) T := by
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    have hrest : T.domRestrict (z j) = F j := by
      ext ⟨u, hu⟩; exact dite_eq_left hu
    rw [hrest]; exact (F j).continuous
  have hz_eval : ∀ u ∈ T, ∀ j : Fin P.natDegree, P.eval (z j u) = ω u := by
    intro u hu j
    rw [hz_eq_F j u hu]
    exact congr_fun (hF_spec j).2 ⟨u, hu⟩
  have hz_props : ∀ u ∈ T, ∀ j : Fin P.natDegree,
      P.eval (z j u) = ω u ∧ z j u ≠ 0 ∧ z j u ≠ 1 ∧ P.derivative.eval (z j u) ≠ 0 := by
    intro u hu j
    have hev := hz_eval u hu j
    refine ⟨hev, ?_, ?_, ?_⟩
    · intro hz0
      have hmem : ω u ∈ criticalEndpointValues P 0 1 := by
        rw [← hev, hz0]; simp
      exact hω u hu hmem
    · intro hz1
      have hmem : ω u ∈ criticalEndpointValues P 0 1 := by
        rw [← hev, hz1]; simp
      exact hω u hu hmem
    · intro hd0
      exact hω u hu (mem_criticalEndpointValues.mpr (Or.inl ⟨z j u, hd0, hev⟩))
  have hz_inj : ∀ u ∈ T, Function.Injective (fun j : Fin P.natDegree ↦ z j u) := by
    intro u hu j k hjk
    dsimp only at hjk
    rw [hz_eq_F j u hu, hz_eq_F k u hu] at hjk
    obtain ⟨G, -, hG_uniq⟩ :=
      P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts f
        (show P.eval (F j ⟨u, hu⟩) = f ⟨u, hu⟩ from congr_fun (hF_spec j).2 ⟨u, hu⟩) hf_reg
    have hFjG : F j = G := hG_uniq (F j) ⟨rfl, (hF_spec j).2⟩
    have hFkG : F k = G := hG_uniq (F k) ⟨hjk.symm, (hF_spec k).2⟩
    have hFjFk : F j ⟨u₀, hu₀⟩ = F k ⟨u₀, hu₀⟩ := by rw [hFjG, hFkG]
    rw [(hF_spec j).1, (hF_spec k).1] at hFjFk
    exact hα_inj hFjFk
  have hz_deriv : ∀ u ∈ T, ∀ j : Fin P.natDegree,
      HasDerivAt (z j) (ω u / P.derivative.eval (z j u)) u := by
    intro u hu j
    have hω_deriv : HasDerivAt ω (ω u) u := by
      simpa [ω] using ((hasDerivAt_id u).add_const ((θ₀ : ℂ) * Complex.I)).cexp
    have hev_eq : (fun w ↦ P.eval w) ∘ z j =ᶠ[𝓝 u] ω := by
      filter_upwards [hT_open.mem_nhds hu] with v hv
      exact hz_eval v hv j
    exact HasDerivAt.of_comp_left
      ((hz_cont j).continuousAt (hT_open.mem_nhds hu))
      (P.hasDerivAt (z j u))
      hω_deriv
      (hz_props u hu j).2.2.2
      hev_eq
  refine ⟨z, ?_, hz_inj, hz_props, ?_, hz_deriv⟩
  · exact fun j u hu ↦ (hz_deriv u hu j).differentiableAt.differentiableWithinAt
  · exact fun u hu ↦ sub_C_eq_leadingCoeff_mul_prod_of_injective_eval hdeg
      (hz_inj u hu) (hz_eval u hu)

private lemma one_sub_inv_mem_slitPlane_of_two_lt_norm {w : ℂ} (hw : 2 < ‖w‖) :
    1 - w⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  refine Or.inl ?_
  have hw_pos : 0 < ‖w‖ := by linarith
  have hinv_lt : ‖w⁻¹‖ < 1 / 2 := by
    rw [norm_inv, inv_lt_comm₀ hw_pos (by norm_num)]
    linarith
  have hre_le : (w⁻¹).re ≤ ‖w⁻¹‖ := Complex.re_le_norm w⁻¹
  rw [Complex.sub_re, Complex.one_re]
  linarith

private lemma exists_calibrated_log_branch_on_logCorridor {P : ℂ[X]}
    {r₀ ε₀ θ₀ σ_inf : ℝ} (hr₀ : 0 < r₀) (hε₀ : 0 < ε₀)
    {zj : ℂ → ℂ}
    (hz_props : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀,
      zj u ≠ 0 ∧ zj u ≠ 1 ∧ P.derivative.eval (zj u) ≠ 0)
    (hz_deriv : ∀ u ∈ PaperLib.Complex.logCorridor r₀ ε₀,
      HasDerivAt zj (Complex.exp (u + θ₀ * Complex.I) / P.derivative.eval (zj u)) u)
    (hz_large : ∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ → 2 < ‖zj u‖) :
    ∃ Lj : ℂ → ℂ,
      let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
      let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
      DifferentiableOn ℂ Lj T ∧
      (∀ u ∈ T,
        Complex.exp (Lj u) = 1 - (zj u)⁻¹ ∧
        HasDerivAt Lj (ω u / (P.derivative.eval (zj u) * zj u * (zj u - 1))) u) ∧
      (∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ → Lj u = Complex.log (1 - (zj u)⁻¹)) := by
  let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
  let T_plus : Set ℂ := {u : ℂ | σ_inf < u.re ∧ |u.im| < ε₀}
  let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
  let h : ℂ → ℂ := fun u ↦ 1 - (zj u)⁻¹
  let g : ℂ → ℂ := fun u ↦ ω u / (P.derivative.eval (zj u) * zj u * (zj u - 1))
  have hT_open : IsOpen T := PaperLib.Complex.isOpen_logCorridor r₀ ε₀
  have hT_preconn : IsPreconnected T :=
    (PaperLib.Complex.isConnected_logCorridor hr₀ ε₀).isPreconnected
  have hh_ne : ∀ u ∈ T, h u ≠ 0 := by
    intro u hu hh0
    have hinv1 : (zj u)⁻¹ = 1 := sub_eq_zero.mp hh0 |>.symm
    exact (hz_props u hu).2.1 (inv_eq_one.mp hinv1)
  have hh_deriv : ∀ u ∈ T,
      HasDerivAt h ((ω u / P.derivative.eval (zj u)) / zj u ^ 2) u := by
    intro u hu
    have hinv := (hz_deriv u hu).inv (hz_props u hu).1
    convert hinv.const_sub 1 using 1
    dsimp [ω]; ring
  have hg_diff : DifferentiableOn ℂ g T := by
    intro u hu
    rcases hz_props u hu with ⟨hz0, hz1, hd0⟩
    have hzj_at : DifferentiableAt ℂ zj u := (hz_deriv u hu).differentiableAt
    have hω_at : DifferentiableAt ℂ ω u := by dsimp [ω]; fun_prop
    have hd_at : DifferentiableAt ℂ (fun v ↦ P.derivative.eval (zj v)) u :=
      (P.derivative.hasDerivAt (zj u)).differentiableAt.comp u hzj_at
    have hden_at : DifferentiableAt ℂ
        (fun v ↦ P.derivative.eval (zj v) * zj v * (zj v - 1)) u :=
      (hd_at.mul hzj_at).mul (hzj_at.sub_const 1)
    have hden_ne : P.derivative.eval (zj u) * zj u * (zj u - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd0 hz0) (sub_ne_zero.mpr hz1)
    exact (hω_at.div hden_at hden_ne).differentiableWithinAt
  let u₁ : ℂ := ((σ_inf + 1 : ℝ) : ℂ)
  have hu₁_plus : u₁ ∈ T_plus := by
    simp [T_plus, u₁, hε₀]
  have hT_plus_sub : T_plus ⊆ T := fun u hu ↦ PaperLib.Complex.mem_logCorridor.mpr (Or.inr hu.2)
  have hu₁_T : u₁ ∈ T := hT_plus_sub hu₁_plus
  obtain ⟨Lj, hLj_u₁, hLj_deriv⟩ :=
    (TauCeti.Contour.isExactOn_of_starConvex hT_open
      (PaperLib.Complex.starConvex_logCorridor hr₀ ε₀) hg_diff).with_val_at u₁
      (Complex.log (h u₁))
  have hLj_diff : DifferentiableOn ℂ Lj T := fun u hu ↦
    (hLj_deriv u hu).differentiableAt.differentiableWithinAt
  -- Prove `exp (Lj u) = h u` across `T` by constancy of `u ↦ h u * exp (-Lj u)`.
  let k : ℂ → ℂ := fun u ↦ h u * Complex.exp (-Lj u)
  have hk_deriv : ∀ u ∈ T, HasDerivAt k 0 u := by
    intro u hu
    rcases hz_props u hu with ⟨hz0, hz1, hd0⟩
    have hz1_sub : zj u - 1 ≠ 0 := sub_ne_zero.mpr hz1
    convert (hh_deriv u hu).mul (hLj_deriv u hu).neg.cexp using 1
    dsimp [h, g]
    field_simp [hz0, hz1_sub, hd0]
    ring
  have hk_diff : DifferentiableOn ℂ k T := fun u hu ↦
    (hk_deriv u hu).differentiableAt.differentiableWithinAt
  have hk_const : ∀ u ∈ T, k u = k u₁ := fun u hu ↦
    hT_open.is_const_of_deriv_eq_zero hT_preconn hk_diff
      (fun v hv ↦ (hk_deriv v hv).deriv) hu hu₁_T
  have hk_u₁ : k u₁ = 1 := by
    dsimp [k]
    rw [hLj_u₁, Complex.exp_neg, Complex.exp_log (hh_ne u₁ hu₁_T),
      mul_inv_cancel₀ (hh_ne u₁ hu₁_T)]
  have hexp_Lj : ∀ u ∈ T, Complex.exp (Lj u) = h u := by
    intro u hu
    have hku : h u * Complex.exp (-Lj u) = 1 := (hk_const u hu).trans hk_u₁
    calc Complex.exp (Lj u) = 1 * Complex.exp (Lj u) := (one_mul _).symm
      _ = h u * Complex.exp (-Lj u) * Complex.exp (Lj u) := by rw [hku]
      _ = h u * Complex.exp (-Lj u + Lj u) := by rw [mul_assoc, ← Complex.exp_add]
      _ = h u := by simp
  -- Prove `Lj u = Complex.log (h u)` across the open convex half-strip `T_plus`.
  have hT_plus_open : IsOpen T_plus :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hT_plus_conv : Convex ℝ T_plus := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1
      · have h1 : a * σ_inf < a * x.re := mul_lt_mul_of_pos_left hx.1 ha_pos
        have h2 : b * σ_inf ≤ b * y.re := mul_le_mul_of_nonneg_left hy.1.le hb
        linarith [show a * σ_inf + b * σ_inf = σ_inf by rw [← add_mul, hab, one_mul]]
    · have him_eq : (a • x + b • y).im = a * x.im + b * y.im := by
        simp [Complex.real_smul]
      rw [him_eq]
      calc |a * x.im + b * y.im|
          ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
        _ = a * |x.im| + b * |y.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * ε₀ + b * ε₀ := by
            rcases ha.eq_or_lt with rfl | ha_pos
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy.2
            · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha_pos)
                (mul_le_mul_of_nonneg_left hy.2.le hb)
        _ = ε₀ := by rw [← add_mul, hab, one_mul]
  let m : ℂ → ℂ := fun u ↦ Lj u - Complex.log (h u)
  have hm_deriv : ∀ u ∈ T_plus, HasDerivAt m 0 u := by
    intro u hu
    have huT : u ∈ T := hT_plus_sub hu
    rcases hz_props u huT with ⟨hz0, hz1, hd0⟩
    have hz1_sub : zj u - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hslit : h u ∈ Complex.slitPlane :=
      one_sub_inv_mem_slitPlane_of_two_lt_norm (hz_large u hu.1 hu.2)
    have hlog_d : HasDerivAt (fun v ↦ Complex.log (h v)) (g u) u := by
      convert (hh_deriv u huT).clog hslit using 1
      dsimp [h, g]
      field_simp [hz0, hz1_sub, hd0]
    simpa only [sub_self] using (hLj_deriv u huT).fun_sub hlog_d
  have hm_diff : DifferentiableOn ℂ m T_plus := fun u hu ↦
    (hm_deriv u hu).differentiableAt.differentiableWithinAt
  have hm_const : ∀ u ∈ T_plus, m u = m u₁ := fun u hu ↦
    hT_plus_open.is_const_of_deriv_eq_zero hT_plus_conv.isPreconnected hm_diff
      (fun v hv ↦ (hm_deriv v hv).deriv) hu hu₁_plus
  refine ⟨Lj, hLj_diff, fun u hu ↦ ⟨hexp_Lj u hu, hLj_deriv u hu⟩, fun u hre him ↦ ?_⟩
  have hm0 : m u = 0 := by
    rw [hm_const u ⟨hre, him⟩]
    simp [m, hLj_u₁]
  exact sub_eq_zero.mp hm0

/-- **Holomorphic root and logarithm branch lifting on the star-shaped logarithmic corridor**:
for any complex polynomial `P` of degree $n \ge 1$ and any $r_0 > 0$ strictly below every nonzero
modulus in `PaperLib.Polynomial.criticalEndpointValues P 0 1`, there exist a sector angle
$\theta_0 \in \mathbb{R}$, a half-width $\varepsilon_0 \in (0, \pi / 2)$, a threshold
$\sigma_\infty > \max(0, \log r_0)$, and $n$ holomorphic root branches `z j` and logarithm branches
`L j` on `T = PaperLib.Complex.logCorridor r₀ ε₀` lifting $\omega(u) = \exp(u + i\theta_0)$ with
pairwise distinct simple roots, global factorization, exact derivative formulas, and
principal-logarithm calibration on the right half-strip
$\{\mathrm{Re}\,u > \sigma_\infty,\; |\mathrm{Im}\,u| < \varepsilon_0\}$. -/
theorem exists_holomorphic_root_and_log_branches_on_logCorridor {P : ℂ[X]}
    (hdeg : 1 ≤ P.natDegree) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS : ∀ s ∈ criticalEndpointValues P 0 1, s ≠ 0 → r₀ < ‖s‖) :
    ∃ (θ₀ ε₀ σ_inf : ℝ) (z L : Fin P.natDegree → ℂ → ℂ),
      let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
      let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
      (0 < ε₀ ∧ ε₀ < Real.pi / 2) ∧
      max 0 (Real.log r₀) < σ_inf ∧
      (∀ u ∈ T, ω u ∉ criticalEndpointValues P 0 1 ∧ ω u ≠ 0) ∧
      (∀ j : Fin P.natDegree, DifferentiableOn ℂ (z j) T) ∧
      (∀ j : Fin P.natDegree, DifferentiableOn ℂ (L j) T) ∧
      (∀ u ∈ T, Function.Injective (fun j : Fin P.natDegree ↦ z j u)) ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        P.eval (z j u) = ω u ∧ z j u ≠ 0 ∧ z j u ≠ 1 ∧ P.derivative.eval (z j u) ≠ 0) ∧
      (∀ u ∈ T, P - C (ω u) = C P.leadingCoeff * ∏ j : Fin P.natDegree, (X - C (z j u))) ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        HasDerivAt (z j) (ω u / P.derivative.eval (z j u)) u) ∧
      (∀ u ∈ T, ∀ j : Fin P.natDegree,
        Complex.exp (L j u) = 1 - (z j u)⁻¹ ∧
        HasDerivAt (L j) (ω u / (P.derivative.eval (z j u) * z j u * (z j u - 1))) u) ∧
      (∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
        Real.exp u.re > intervalSupNorm P 0 1 ∧
        ∀ j : Fin P.natDegree, 2 < ‖z j u‖ ∧ L j u = Complex.log (1 - (z j u)⁻¹)) := by
  obtain ⟨θ₀, ε₀, ⟨hε₀_pos, hε₀_lt⟩, hsector⟩ :=
    PaperLib.Complex.exists_exp_add_mul_I_notMem_of_finite (criticalEndpointValues_finite P 0 1)
  let T : Set ℂ := PaperLib.Complex.logCorridor r₀ ε₀
  let ω : ℂ → ℂ := fun u ↦ Complex.exp (u + θ₀ * Complex.I)
  have hω_avoid : ∀ u ∈ T, ω u ∉ criticalEndpointValues P 0 1 ∧ ω u ≠ 0 := by
    intro u hu
    have hne0 : ω u ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, hne0⟩
    intro hmem
    rcases PaperLib.Complex.mem_logCorridor.mp hu with hre | him
    · have hnorm : ‖ω u‖ = Real.exp u.re := by
        dsimp [ω]; rw [Complex.norm_exp]; simp
      have hlt : ‖ω u‖ < r₀ := by
        rw [hnorm, ← Real.exp_log hr₀]
        exact Real.exp_lt_exp.mpr hre
      have hgt : r₀ < ‖ω u‖ := hS (ω u) hmem hne0
      linarith
    · exact hsector u him ⟨hmem, hne0⟩
  obtain ⟨M_b, hM_b⟩ :=
    ((isCompact_closedBall (0 : ℂ) 2).image P.continuous.norm).bddAbove
  let M_P : ℝ := max 0 M_b
  have hM_P_nn : 0 ≤ M_P := le_max_left 0 M_b
  have hM_P_ball : ∀ w : ℂ, ‖w‖ ≤ 2 → ‖P.eval w‖ ≤ M_P := fun w hw ↦
    (hM_b (Set.mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hw))).trans
      (le_max_right 0 M_b)
  have hsup_le_MP : intervalSupNorm P 0 1 ≤ M_P := by
    rw [intervalSupNorm_le_iff P zero_le_one]
    intro x hx
    refine hM_P_ball (x : ℂ) ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    linarith [hx.2]
  let σ_inf : ℝ := max (max 0 (Real.log r₀)) (Real.log (M_P + 1)) + 1
  have hσ_inf_gt : max 0 (Real.log r₀) < σ_inf := by
    dsimp [σ_inf]; linarith [le_max_left (max 0 (Real.log r₀)) (Real.log (M_P + 1))]
  obtain ⟨z, hz_diff, hz_inj, hz_props, hP_fac, hz_deriv⟩ :=
    exists_holomorphic_root_branches_on_logCorridor hdeg hr₀
      (fun u hu ↦ (hω_avoid u hu).1)
  have hlarge : ∀ u : ℂ, σ_inf < u.re → |u.im| < ε₀ →
      Real.exp u.re > intervalSupNorm P 0 1 ∧ ∀ j : Fin P.natDegree, 2 < ‖z j u‖ := by
    intro u hre him
    have hlog_lt : Real.log (M_P + 1) < u.re := by
      have h1 : Real.log (M_P + 1) < σ_inf := by
        dsimp [σ_inf]; linarith [le_max_right (max 0 (Real.log r₀)) (Real.log (M_P + 1))]
      exact h1.trans hre
    have hexp_gt : M_P + 1 < Real.exp u.re := by
      have hpos : 0 < M_P + 1 := by linarith
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr hlog_lt
    refine ⟨by linarith, fun j ↦ ?_⟩
    by_contra! hle2
    have huT : u ∈ T := PaperLib.Complex.mem_logCorridor.mpr (Or.inr him)
    have hev := (hz_props u huT j).1
    have hnorm_ω : ‖ω u‖ = Real.exp u.re := by
      dsimp [ω]; rw [Complex.norm_exp]; simp
    have hle_MP : ‖P.eval (z j u)‖ ≤ M_P := hM_P_ball (z j u) hle2
    rw [hev, hnorm_ω] at hle_MP
    linarith
  choose L hL_diff hL_T hL_cal using fun j : Fin P.natDegree ↦
    exists_calibrated_log_branch_on_logCorridor hr₀ hε₀_pos
      (fun u hu ↦ (hz_props u hu j).2)
      (fun u hu ↦ hz_deriv u hu j)
      (fun u hre him ↦ (hlarge u hre him).2 j)
  refine ⟨θ₀, ε₀, σ_inf, z, L, ⟨hε₀_pos, hε₀_lt⟩, hσ_inf_gt, hω_avoid, hz_diff, hL_diff,
    hz_inj, hz_props, hP_fac, hz_deriv, fun u hu j ↦ hL_T j u hu,
    fun u hre him ↦ ⟨(hlarge u hre him).1,
      fun j ↦ ⟨(hlarge u hre him).2 j, hL_cal j u hre him⟩⟩⟩

end PaperLib.Polynomial
