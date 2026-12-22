module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
import PaperLib.Combinatorics.ExtremalGraphTheory.MaxDegreeTriangles
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Maximum Cliques in Graphs of Bounded Maximum Degree

This module proves the full Gan--Loh--Sudakov--Chase theorem for all clique sizes $k \ge 3$:
among all finite simple graphs on $n$ vertices with maximum degree at most $d$, the number of
$k$-cliques is maximized by the disjoint union of $\lfloor n / (d + 1) \rfloor$ copies of
$K_{d+1}$ and one copy of $K_{n \bmod (d+1)}$.

Following Gan--Loh--Sudakov (2015), the bound for $k \ge 4$ reduces to the $k = 3$ base case
(proved unconditionally by Chase, 2020) via Lovász's shadow theorem applied inside each vertex
neighborhood together with convexity of the real binomial function $x \mapsto \binom{x}{k-1}$
relative to $x \mapsto \binom{x}{2}$.

## Main results

- `PaperLib.SimpleGraph.card_cliqueFinset_le_of_degree_le`: the Gan--Loh--Sudakov--Chase upper bound
  on `#(G.cliqueFinset k)` for all `k ≥ 3` under `∀ v, G.degree v ≤ d`.
- `PaperLib.SimpleGraph.card_cliqueFinset_le_of_maxDegree_le`: corollary stated directly in terms of
  `G.maxDegree ≤ d`.
- `PaperLib.SimpleGraph.card_cliqueFinset_le_of_degree_le_eq`: explicit Euclidean-division form
  under `Fintype.card V = p * (d + 1) + q` with `q ≤ d`.
- `PaperLib.SimpleGraph.exists_maxDegree_four_cliqueFinset_four_eq`: non-degenerate attainment
  witness for `k = 4` (`K_5 ⊔ K_4` on `Fin 9` with maximum degree `4` and `6` copies of `K_4`).

All proofs use standard Lean axioms.

## References

- W. Gan, P.-S. Loh, and B. Sudakov, *Maximizing the number of independent sets of a fixed size*,
  Combinatorics, Probability and Computing 24 (2015), 521--527.
- Z. Chase, *The maximum number of triangles in a graph of given maximum degree*,
  Advances in Combinatorics 2020:10, 5 pp.
-/

open Finset _root_.SimpleGraph
open scoped FinsetFamily

public section

namespace PaperLib.SimpleGraph

section BinomialConvexity

private lemma choose_real_two_eq (t : ℝ) : Ring.choose t 2 = t * (t - 1) / 2 := by
  rw [Ring.choose_real_eq_prod]
  simp [Finset.prod_range_succ, Nat.factorial]

private lemma choose_real_eq_mul_two_mul_prod {r : ℕ} (hr : 2 ≤ r) (t : ℝ) :
    Ring.choose t r = (2 / (r.factorial : ℝ)) * Ring.choose t 2 *
      ∏ j ∈ Finset.Ico 2 r, (t - (j : ℝ)) := by
  rw [Ring.choose_real_eq_prod, choose_real_two_eq,
    ← Finset.prod_range_mul_prod_Ico (fun j ↦ t - (j : ℝ)) hr]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero,
    Nat.cast_one]
  have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  field_simp

private lemma hasDerivAt_prod_sub (s : Finset ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∏ j ∈ s, (x - (j : ℝ)))
      (∑ i ∈ s, ∏ j ∈ s.erase i, (t - (j : ℝ))) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have hfun : (fun x : ℝ ↦ ∏ j ∈ insert a s, (x - (j : ℝ))) =
        fun x : ℝ ↦ (x - (a : ℝ)) * ∏ j ∈ s, (x - (j : ℝ)) := by
      ext x
      exact Finset.prod_insert ha
    rw [hfun]
    have h1 : HasDerivAt (fun x : ℝ ↦ x - (a : ℝ)) 1 t := (hasDerivAt_id t).sub_const (a : ℝ)
    have hmul := h1.mul ih
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_erase.mp h).2)]

private lemma hasDerivAt_choose_real_two (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Ring.choose x 2) (t - 1 / 2) t := by
  have hfun : (fun x : ℝ ↦ Ring.choose x 2) = fun x : ℝ ↦ x * (x - 1) / 2 :=
    funext choose_real_two_eq
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
  have h2 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  convert (h1.mul h2).div_const (2 : ℝ) using 1
  ring

private lemma hasDerivAt_choose_real_of_two_le {r : ℕ} (hr : 2 ≤ r) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Ring.choose x r)
      ((2 / (r.factorial : ℝ)) *
        ((t - 1 / 2) * (∏ j ∈ Finset.Ico 2 r, (t - (j : ℝ))) +
          Ring.choose t 2 * (∑ i ∈ Finset.Ico 2 r, ∏ j ∈ (Finset.Ico 2 r).erase i,
            (t - (j : ℝ))))) t := by
  have hfun : (fun x : ℝ ↦ Ring.choose x r) =
      fun x : ℝ ↦ (2 / (r.factorial : ℝ)) *
        (Ring.choose x 2 * ∏ j ∈ Finset.Ico 2 r, (x - (j : ℝ))) := by
    ext x
    rw [choose_real_eq_mul_two_mul_prod hr, mul_assoc]
  rw [hfun]
  exact ((hasDerivAt_choose_real_two t).mul (hasDerivAt_prod_sub (Finset.Ico 2 r) t)).const_mul _

private lemma choose_real_secant_le {r : ℕ} (hr : 3 ≤ r) {a₀ x d : ℝ}
    (ha₀ : ((r - 1 : ℕ) : ℝ) ≤ a₀) (hax : a₀ ≤ x) (hxd : x ≤ d) :
    (Ring.choose d 2 - Ring.choose a₀ 2) * (Ring.choose x r - Ring.choose a₀ r) ≤
    (Ring.choose d r - Ring.choose a₀ r) * (Ring.choose x 2 - Ring.choose a₀ 2) := by
  rcases hax.eq_or_lt with rfl | haxlt
  · simp
  rcases hxd.eq_or_lt with rfl | hxdlt
  · ring_nf; exact le_rfl
  have hr2 : 2 ≤ r := by omega
  let f : ℝ → ℝ := fun t ↦ Ring.choose t r
  let g : ℝ → ℝ := fun t ↦ Ring.choose t 2
  have hdf : ∀ t : ℝ, DifferentiableAt ℝ f t := fun t ↦
    (hasDerivAt_choose_real_of_two_le hr2 t).differentiableAt
  have hdg : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦
    (hasDerivAt_choose_real_two t).differentiableAt
  have hcf : ContinuousOn f (Set.Icc a₀ x) := fun t _ ↦ (hdf t).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Set.Icc a₀ x) := fun t _ ↦ (hdg t).continuousAt.continuousWithinAt
  have hcf' : ContinuousOn f (Set.Icc x d) := fun t _ ↦ (hdf t).continuousAt.continuousWithinAt
  have hcg' : ContinuousOn g (Set.Icc x d) := fun t _ ↦ (hdg t).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hratio₁⟩ := exists_ratio_deriv_eq_ratio_slope f haxlt hcf
    (fun t _ ↦ (hdf t).differentiableWithinAt) g hcg (fun t _ ↦ (hdg t).differentiableWithinAt)
  obtain ⟨c₂, hc₂, hratio₂⟩ := exists_ratio_deriv_eq_ratio_slope f hxdlt hcf'
    (fun t _ ↦ (hdf t).differentiableWithinAt) g hcg' (fun t _ ↦ (hdg t).differentiableWithinAt)
  have hr1_ge : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - 1)
  have hc₁_ge : ((r - 1 : ℕ) : ℝ) ≤ c₁ := ha₀.trans hc₁.1.le
  have hc₁₂ : c₁ ≤ c₂ := hc₁.2.le.trans hc₂.1.le
  have hc₁_pos : 0 < c₁ - 1 / 2 := by linarith
  have hc₂_pos : 0 < c₂ - 1 / 2 := by linarith
  have hdg_eq : ∀ t : ℝ, deriv g t = t - 1 / 2 := fun t ↦ (hasDerivAt_choose_real_two t).deriv
  have hdf_eq : ∀ t : ℝ, deriv f t = (2 / (r.factorial : ℝ)) *
      ((t - 1 / 2) * (∏ j ∈ Finset.Ico 2 r, (t - (j : ℝ))) +
        g t * (∑ i ∈ Finset.Ico 2 r, ∏ j ∈ (Finset.Ico 2 r).erase i, (t - (j : ℝ)))) :=
    fun t ↦ (hasDerivAt_choose_real_of_two_le hr2 t).deriv
  have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico 2 r, (c₁ - (j : ℝ)) := by
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hjle : (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hj).2; omega : j ≤ r - 1)
    linarith
  have hP_le : ∏ j ∈ Finset.Ico 2 r, (c₁ - (j : ℝ)) ≤ ∏ j ∈ Finset.Ico 2 r, (c₂ - (j : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ by linarith)
    have hjle : (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hj).2; omega : j ≤ r - 1)
    linarith
  have hP'_nonneg : 0 ≤ ∑ i ∈ Finset.Ico 2 r,
      ∏ j ∈ (Finset.Ico 2 r).erase i, (c₁ - (j : ℝ)) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦ ?_
    have hjle : (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have :=
        (Finset.mem_Ico.mp (Finset.mem_erase.mp hj).2).2; omega : j ≤ r - 1)
    linarith
  have hP'_le : ∑ i ∈ Finset.Ico 2 r, ∏ j ∈ (Finset.Ico 2 r).erase i, (c₁ - (j : ℝ)) ≤
      ∑ i ∈ Finset.Ico 2 r, ∏ j ∈ (Finset.Ico 2 r).erase i, (c₂ - (j : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ by linarith)
    have hjle : (j : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have :=
        (Finset.mem_Ico.mp (Finset.mem_erase.mp hj).2).2; omega : j ≤ r - 1)
    linarith
  have hq_nonneg : 0 ≤ g c₁ / (c₁ - 1 / 2) := by
    have hg1 : 0 ≤ g c₁ := by
      rw [show g c₁ = c₁ * (c₁ - 1) / 2 from choose_real_two_eq c₁]
      nlinarith
    exact div_nonneg hg1 hc₁_pos.le
  have hq_le : g c₁ / (c₁ - 1 / 2) ≤ g c₂ / (c₂ - 1 / 2) := by
    rw [div_le_div_iff₀ hc₁_pos hc₂_pos]
    rw [show g c₁ = c₁ * (c₁ - 1) / 2 from choose_real_two_eq c₁,
      show g c₂ = c₂ * (c₂ - 1) / 2 from choose_real_two_eq c₂]
    have hdiff : c₂ * (c₂ - 1) / 2 * (c₁ - 1 / 2) - c₁ * (c₁ - 1) / 2 * (c₂ - 1 / 2) =
        (c₂ - c₁) * ((c₁ - 1) * c₂ + c₁ * (c₂ - 1) + 1) / 4 := by ring
    have hnonneg : 0 ≤ (c₂ - c₁) * ((c₁ - 1) * c₂ + c₁ * (c₂ - 1) + 1) / 4 := by
      have hc1_ge1 : (1 : ℝ) ≤ c₁ := by linarith
      have hc2_ge1 : (1 : ℝ) ≤ c₂ := by linarith
      have hfac : 0 ≤ (c₁ - 1) * c₂ + c₁ * (c₂ - 1) + 1 := by nlinarith
      nlinarith
    linarith
  have hderiv_le : deriv f c₁ / deriv g c₁ ≤ deriv f c₂ / deriv g c₂ := by
    have hrew : ∀ t : ℝ, 0 < t - 1 / 2 →
        deriv f t / deriv g t = (2 / (r.factorial : ℝ)) *
          ((∏ j ∈ Finset.Ico 2 r, (t - (j : ℝ))) +
            (g t / (t - 1 / 2)) *
              (∑ i ∈ Finset.Ico 2 r, ∏ j ∈ (Finset.Ico 2 r).erase i, (t - (j : ℝ)))) := by
      intro t ht
      rw [hdf_eq t, hdg_eq t]
      have htne : t - 1 / 2 ≠ 0 := ht.ne'
      have h2t : 2 * t - 1 ≠ 0 := by linarith
      field_simp
    rw [hrew c₁ hc₁_pos, hrew c₂ hc₂_pos]
    have hc_pos : 0 ≤ (2 / (r.factorial : ℝ)) := by positivity
    refine mul_le_mul_of_nonneg_left (add_le_add hP_le ?_) hc_pos
    exact mul_le_mul hq_le hP'_le hP'_nonneg (hq_nonneg.trans hq_le)
  have hg1_pos : 0 < g x - g a₀ := by
    have hmono := Ring.strictMonoOn_choose_real (r := 2) (by omega)
    have ha_mem : a₀ ∈ Set.Ici ((2 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (by norm_num; linarith)
    have hx_mem : x ∈ Set.Ici ((2 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (by norm_num; linarith)
    linarith [hmono ha_mem hx_mem haxlt]
  have hg2_pos : 0 < g d - g x := by
    have hmono := Ring.strictMonoOn_choose_real (r := 2) (by omega)
    have hx_mem : x ∈ Set.Ici ((2 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (by norm_num; linarith)
    have hd_mem : d ∈ Set.Ici ((2 - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (by norm_num; linarith)
    linarith [hmono hx_mem hd_mem hxdlt]
  have hdg1_pos : 0 < deriv g c₁ := by rw [hdg_eq]; exact hc₁_pos
  have hdg2_pos : 0 < deriv g c₂ := by rw [hdg_eq]; exact hc₂_pos
  have hslope₁ : (f x - f a₀) / (g x - g a₀) = deriv f c₁ / deriv g c₁ := by
    rw [div_eq_div_iff hg1_pos.ne' hdg1_pos.ne']
    linarith
  have hslope₂ : (f d - f x) / (g d - g x) = deriv f c₂ / deriv g c₂ := by
    rw [div_eq_div_iff hg2_pos.ne' hdg2_pos.ne']
    linarith
  have hslopes : (f x - f a₀) / (g x - g a₀) ≤ (f d - f x) / (g d - g x) := by
    rw [hslope₁, hslope₂]; exact hderiv_le
  rw [div_le_div_iff₀ hg1_pos hg2_pos] at hslopes
  dsimp only [f, g] at hslopes ⊢
  nlinarith

private lemma choose_real_secant_nat_le {r q d : ℕ} (hr : 3 ≤ r) (hrd : r ≤ d) (hq : 1 ≤ q)
    (hqd : q ≤ d) {x : ℝ} (hrx : (r : ℝ) ≤ x) (hxd : x ≤ (d : ℝ))
    (hxq : ((q - 1).choose r : ℝ) ≤ Ring.choose x r) :
    ((d.choose 2 : ℝ) - ((q - 1).choose 2 : ℝ)) *
        (Ring.choose x r - ((q - 1).choose r : ℝ)) ≤
    ((d.choose r : ℝ) - ((q - 1).choose r : ℝ)) *
        (Ring.choose x 2 - ((q - 1).choose 2 : ℝ)) := by
  set a₀ : ℕ := max (q - 1) (r - 1)
  have ha₀_r : ((r - 1 : ℕ) : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast le_max_right (q - 1) (r - 1)
  have ha₀_d : (a₀ : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (max_le (by omega) (by omega) : a₀ ≤ d)
  have ha₀_choose_r : Ring.choose (a₀ : ℝ) r = ((q - 1).choose r : ℝ) := by
    rw [Ring.choose_natCast]
    by_cases h : r - 1 ≤ q - 1
    · simp [a₀, max_eq_left h]
    · have hlt1 : q - 1 < r := by omega
      have hlt2 : r - 1 < r := by omega
      simp [a₀, max_eq_right (le_of_not_ge h), Nat.choose_eq_zero_of_lt hlt1,
        Nat.choose_eq_zero_of_lt hlt2]
  have ha₀_x : (a₀ : ℝ) ≤ x := by
    by_cases h : r - 1 ≤ q - 1
    · have ha_eq : a₀ = q - 1 := max_eq_left h
      rw [ha_eq]
      by_contra hlt
      push Not at hlt
      have hmono := Ring.strictMonoOn_choose_real (r := r) (by omega)
      have hx_mem : x ∈ Set.Ici ((r - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (by
        have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        exact this.trans hrx)
      have hq_mem : ((q - 1 : ℕ) : ℝ) ∈ Set.Ici ((r - 1 : ℕ) : ℝ) :=
        Set.mem_Ici.mpr (by exact_mod_cast h)
      have hlt' := hmono hx_mem hq_mem hlt
      dsimp only at hlt'
      rw [Ring.choose_natCast] at hlt'
      linarith
    · have ha_eq : a₀ = r - 1 := max_eq_right (le_of_not_ge h)
      rw [ha_eq]
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      exact this.trans hrx
  have hsec := choose_real_secant_le hr ha₀_r ha₀_x hxd
  rw [Ring.choose_natCast (d : ℕ) 2, Ring.choose_natCast (d : ℕ) r,
    Ring.choose_natCast a₀ 2, ha₀_choose_r] at hsec
  have hL : ((q - 1).choose 2 : ℝ) ≤ (a₀.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (le_max_left (q - 1) (r - 1))
  have hFxd : Ring.choose x r ≤ (d.choose r : ℝ) := by
    rw [← Ring.choose_natCast (d : ℕ) r]
    rcases hxd.eq_or_lt with rfl | hxdlt
    · exact le_rfl
    · have hmono := Ring.strictMonoOn_choose_real (r := r) (by omega)
      have hx_mem : x ∈ Set.Ici ((r - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (ha₀_r.trans ha₀_x)
      have hd_mem : (d : ℝ) ∈ Set.Ici ((r - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr (ha₀_r.trans ha₀_d)
      exact (hmono hx_mem hd_mem hxdlt).le
  nlinarith

private lemma nat_add_one_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  have hreal : (((n + 1) * n.choose k : ℕ) : ℝ) = (((n + 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) := by
    push_cast
    rw [← Ring.choose_natCast n k, ← Ring.choose_natCast (n + 1) (k + 1),
      Ring.choose_real_eq_prod, Ring.choose_real_eq_prod, Finset.prod_range_succ',
      Nat.factorial_succ]
    have hprod : ∏ i ∈ Finset.range k, (((n + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast; ring
    rw [hprod]
    push_cast
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  exact_mod_cast hreal

end BinomialConvexity

section LocalShadow

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_card_cliqueFinset_mem (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ v : V, #((G.cliqueFinset k).filter fun s ↦ v ∈ s) = k * #(G.cliqueFinset k) := by
  calc ∑ v : V, #((G.cliqueFinset k).filter fun s ↦ v ∈ s)
      = ∑ v : V, ∑ s ∈ G.cliqueFinset k, if v ∈ s then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ s ∈ G.cliqueFinset k, ∑ v : V, if v ∈ s then 1 else 0 := Finset.sum_comm
    _ = ∑ s ∈ G.cliqueFinset k, #s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp
    _ = ∑ _ ∈ G.cliqueFinset k, k := by
        refine Finset.sum_congr rfl fun s hs ↦ (mem_cliqueFinset_iff.mp hs).card_eq
    _ = k * #(G.cliqueFinset k) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_cliqueFinset_mem_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    #((G.cliqueFinset k).filter fun s ↦ v ∈ s) ≤ (G.degree v).choose (k - 1) := by
  have hcard : #((G.cliqueFinset k).filter fun s ↦ v ∈ s) ≤
      #((G.neighborFinset v).powersetCard (k - 1)) := by
    refine Finset.card_le_card_of_injOn (fun s ↦ s.erase v) ?_ ?_
    · intro s hs
      simp only [mem_coe, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hs
      rw [mem_coe, mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [mem_erase] at hw
        rw [mem_neighborFinset]
        exact hs.1.1 hs.2 hw.2 hw.1.symm
      · rw [card_erase_of_mem hs.2, hs.1.2]
    · intro s₁ hs₁ s₂ hs₂ heq
      dsimp only at heq
      simp only [mem_coe, mem_filter] at hs₁ hs₂
      rw [← insert_erase hs₁.2, ← insert_erase hs₂.2, heq]
  simpa [card_powersetCard, card_neighborFinset_eq_degree] using hcard

private lemma mem_shadow_iterate_exists {α : Type*} [DecidableEq α] {m : ℕ}
    {ℱ : Finset (Finset α)} {e : Finset α} (he : e ∈ ∂^[m] ℱ) :
    ∃ s ∈ ℱ, e ⊆ s ∧ #s = #e + m := by
  induction m generalizing e with
  | zero =>
    exact ⟨e, by simpa using he, Subset.rfl, by omega⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at he
    obtain ⟨t, ht, het, htcard⟩ := Finset.mem_shadow_iff_exists_mem_card_add_one.mp he
    obtain ⟨s, hs, hts, hscard⟩ := ih ht
    exact ⟨s, hs, het.trans hts, by omega⟩

private lemma choose_real_two_le_card_triangles_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 4 ≤ k) (v : V) {x : ℝ} (hx : ((k - 1 : ℕ) : ℝ) ≤ x)
    (hcx : Ring.choose x (k - 1) = (#((G.cliqueFinset k).filter fun s ↦ v ∈ s) : ℝ)) :
    Ring.choose x 2 ≤ (#((G.cliqueFinset 3).filter fun t ↦ v ∈ t) : ℝ) := by
  set S := (G.cliqueFinset k).filter fun s ↦ v ∈ s
  set ℱ := S.image fun s ↦ s.erase v
  have hinj : Set.InjOn (fun s : Finset V ↦ s.erase v) ↑S := by
    intro s₁ hs₁ s₂ hs₂ heq
    dsimp only at heq
    simp only [mem_coe, S, mem_filter] at hs₁ hs₂
    rw [← insert_erase hs₁.2, ← insert_erase hs₂.2, heq]
  have hℱcard : #ℱ = #S := Finset.card_image_of_injOn hinj
  have hℱsized : (ℱ : Set (Finset V)).Sized (k - 1) := by
    intro A hA
    rw [mem_coe, mem_image] at hA
    obtain ⟨s, hs, rfl⟩ := hA
    simp only [S, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hs
    rw [card_erase_of_mem hs.2, hs.1.2]
  have hsh := Finset.choose_sub_le_card_shadow_iterate (r := k - 1) (k := k - 3) (by omega)
    hx hℱsized (by rw [hℱcard, hcx])
  rw [show k - 1 - (k - 3) = 2 by omega] at hsh
  have hsh_le : #(∂^[k - 3] ℱ) ≤ #((G.cliqueFinset 3).filter fun t ↦ v ∈ t) := by
    refine Finset.card_le_card_of_injOn (fun e ↦ insert v e) ?_ ?_
    · intro e he
      rw [mem_coe] at he
      obtain ⟨A, hA, heA, hAcard⟩ := mem_shadow_iterate_exists he
      rw [mem_image] at hA
      obtain ⟨s, hs, rfl⟩ := hA
      simp only [S, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hs
      have hscard : #(s.erase v) = k - 1 := by rw [card_erase_of_mem hs.2, hs.1.2]
      have hecard : #e = 2 := by omega
      have hve : v ∉ e := fun h ↦ (mem_erase.mp (heA h)).1 rfl
      rw [mem_coe, mem_filter, mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨⟨?_, by rw [card_insert_of_notMem hve, hecard]⟩, mem_insert_self v e⟩
      intro a ha b hb hab
      have hsub : insert v e ⊆ s := insert_subset hs.2 (heA.trans (erase_subset v s))
      exact hs.1.1 (hsub ha) (hsub hb) hab
    · intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      rw [mem_coe] at he₁ he₂
      obtain ⟨A₁, hA₁, heA₁, _⟩ := mem_shadow_iterate_exists he₁
      obtain ⟨A₂, hA₂, heA₂, _⟩ := mem_shadow_iterate_exists he₂
      rw [mem_image] at hA₁ hA₂
      obtain ⟨s₁, _, rfl⟩ := hA₁
      obtain ⟨s₂, _, rfl⟩ := hA₂
      have hv₁ : v ∉ e₁ := fun h ↦ (mem_erase.mp (heA₁ h)).1 rfl
      have hv₂ : v ∉ e₂ := fun h ↦ (mem_erase.mp (heA₂ h)).1 rfl
      have := congrArg (fun t : Finset V ↦ t.erase v) heq
      simpa [erase_insert hv₁, erase_insert hv₂] using this
  exact hsh.trans (by exact_mod_cast hsh_le)

end LocalShadow

private lemma card_cliqueFinset_comap_equiv {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : W ≃ V) (k : ℕ) :
    #((G.comap e).cliqueFinset k) = #(G.cliqueFinset k) := by
  refine Finset.card_bij (fun t _ ↦ t.map e.toEmbedding) ?_ ?_ ?_
  · intro t ht
    rw [mem_cliqueFinset_iff, isNClique_iff] at ht ⊢
    refine ⟨?_, by rw [card_map, ht.2]⟩
    intro x hx y hy hxy
    simp only [coe_map, Set.mem_image] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ht.1 hu hw (fun h ↦ hxy (congrArg e h))
  · intro t₁ _ t₂ _ heq
    exact Finset.map_injective e.toEmbedding heq
  · intro t ht
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_cliqueFinset_iff, isNClique_iff] at ht ⊢
      refine ⟨?_, by rw [card_map, ht.2]⟩
      intro u hu w hw huw
      simp only [coe_map, Set.mem_image] at hu hw
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hw
      change G.Adj (e (e.symm x)) (e (e.symm y))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact ht.1 hx hy (fun h ↦ huw (congrArg e.symm h))
    · ext x
      simp

private lemma degree_comap_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : W ↪ V) (w : W) :
    (G.comap f).degree w ≤ G.degree (f w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have hsub : ((G.comap f).neighborFinset w).map f ⊆ G.neighborFinset (f w) := by
    intro v hv
    rw [mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact (mem_neighborFinset G (f w) (f u)).mpr ((mem_neighborFinset (G.comap f) w u).mp hu)
  exact (card_map f).symm.trans_le (Finset.card_le_card hsub)

private lemma card_cliqueFinset_ge_four_le_fin (n d k : ℕ) (hk : 4 ≤ k) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) →
      #(G.cliqueFinset k) ≤ n / (d + 1) * (d + 1).choose k + (n % (d + 1)).choose k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ hd
    by_cases hkd : d + 1 < k
    · have hzero : k * #(G.cliqueFinset k) = 0 := by
        rw [← sum_card_cliqueFinset_mem G k]
        refine Finset.sum_eq_zero fun v _ ↦ Nat.eq_zero_of_le_zero ?_
        have hle := (card_cliqueFinset_mem_le G k v).trans
          (Nat.choose_le_choose (k - 1) (hd v))
        rwa [Nat.choose_eq_zero_of_lt (by omega)] at hle
      have hkpos : 0 < k := by omega
      have hcard0 : #(G.cliqueFinset k) = 0 := by nlinarith
      rw [hcard0]
      exact Nat.zero_le _
    push Not at hkd
    set p := n / (d + 1)
    set q := n % (d + 1)
    have hq_lt : q < d + 1 := Nat.mod_lt n (Nat.succ_pos d)
    have hn_eq : n = p * (d + 1) + q := by
      have := (Nat.div_add_mod n (d + 1)).symm
      rw [mul_comm] at this
      exact this
    by_cases hq0 : q = 0
    · have hmul : k * #(G.cliqueFinset k) ≤ k * (p * (d + 1).choose k) := by
        rw [← sum_card_cliqueFinset_mem G k]
        have hsum : ∑ v : Fin n, #((G.cliqueFinset k).filter fun s ↦ v ∈ s) ≤
            ∑ _ : Fin n, d.choose (k - 1) :=
          Finset.sum_le_sum fun v _ ↦
            (card_cliqueFinset_mem_le G k v).trans (Nat.choose_le_choose (k - 1) (hd v))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        have habs : (d + 1) * d.choose (k - 1) = (d + 1).choose k * k := by
          have h := nat_add_one_mul_choose_eq d (k - 1)
          rwa [show k - 1 + 1 = k by omega] at h
        have hrew : n * d.choose (k - 1) = k * (p * (d + 1).choose k) := by
          rw [hn_eq, hq0, add_zero, mul_assoc, habs]
          ring
        linarith
      have hle : #(G.cliqueFinset k) ≤ p * (d + 1).choose k :=
        Nat.le_of_mul_le_mul_left hmul (by omega)
      exact hle.trans (Nat.le_add_right _ _)
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hn_pos : 1 ≤ n := by omega
    by_cases hlow : ∃ v : Fin n,
        #((G.cliqueFinset k).filter fun s ↦ v ∈ s) ≤ (q - 1).choose (k - 1)
    · obtain ⟨v, hv⟩ := hlow
      set T : Finset (Fin n) := Finset.univ.erase v
      have hTcard : #T = n - 1 := by
        rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      let eT : {x : Fin n // x ∈ T} ≃ Fin (n - 1) :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])
      let ι : Fin (n - 1) ↪ Fin n := eT.symm.toEmbedding.trans (Function.Embedding.subtype _)
      let H : SimpleGraph (Fin (n - 1)) := G.comap ι
      have hHdeg : ∀ u : Fin (n - 1), H.degree u ≤ d := fun u ↦
        (degree_comap_le G ι u).trans (hd (ι u))
      set A := (G.cliqueFinset k).filter fun s ↦ v ∈ s
      set B := (G.cliqueFinset k).filter fun s ↦ v ∉ s
      have hAB : #(G.cliqueFinset k) = #A + #B := by
        rw [← card_union_of_disjoint]
        · congr 1
          ext s
          simp only [A, B, mem_union, mem_filter]
          tauto
        · rw [disjoint_filter]
          intro s _ h1 h2; exact h2 h1
      have hB_le : #B ≤ #(H.cliqueFinset k) := by
        refine Finset.card_le_card_of_injOn
          (fun s ↦ Finset.univ.filter fun u : Fin (n - 1) ↦ ι u ∈ s) ?_ ?_
        · intro s hs
          simp only [mem_coe, B, mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hs
          have hsT : s ⊆ T := fun x hxs ↦
            mem_erase.mpr ⟨fun hxv ↦ hs.2 (hxv ▸ hxs), mem_univ x⟩
          rw [mem_coe, mem_cliqueFinset_iff, isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro u hu w hw huw
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hu hw
            exact hs.1.1 hu hw (fun h ↦ huw (ι.injective h))
          · have hmap : (Finset.univ.filter fun u : Fin (n - 1) ↦ ι u ∈ s).map ι = s := by
              ext x
              simp only [mem_map, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨u, hu, rfl⟩; exact hu
              · intro hxs
                refine ⟨eT ⟨x, hsT hxs⟩, ?_, ?_⟩
                · change (eT.symm (eT ⟨x, hsT hxs⟩)).val ∈ s
                  simpa using hxs
                · change (eT.symm (eT ⟨x, hsT hxs⟩)).val = x
                  simp
            rw [← card_map ι, hmap, hs.1.2]
        · intro s₁ hs₁ s₂ hs₂ heq
          dsimp only at heq
          simp only [mem_coe, B, mem_filter] at hs₁ hs₂
          ext x
          by_cases hxv : x = v
          · subst hxv
            exact iff_of_false hs₁.2 hs₂.2
          · have hxT : x ∈ T := mem_erase.mpr ⟨hxv, mem_univ x⟩
            have hmem : ∀ s : Finset (Fin n),
                (eT ⟨x, hxT⟩ ∈ Finset.univ.filter fun u : Fin (n - 1) ↦ ι u ∈ s) ↔ x ∈ s := by
              intro s
              simp only [mem_filter, mem_univ, true_and]
              change (eT.symm (eT ⟨x, hxT⟩)).val ∈ s ↔ x ∈ s
              simp
            rw [← hmem s₁, ← hmem s₂, heq]
      have hIH := ih (n - 1) (by omega) H hHdeg
      have hpred : n - 1 = (q - 1) + (d + 1) * p := by
        rw [hn_eq, mul_comm p (d + 1)]
        omega
      have hdiv : (n - 1) / (d + 1) = p := by
        rw [hpred, Nat.add_mul_div_left _ _ (Nat.succ_pos d),
          Nat.div_eq_of_lt (by omega : q - 1 < d + 1), zero_add]
      have hmod : (n - 1) % (d + 1) = q - 1 := by
        rw [hpred, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : q - 1 < d + 1)]
      rw [hdiv, hmod] at hIH
      have hpascal : (q - 1).choose (k - 1) + (q - 1).choose k = q.choose k := by
        have h := Nat.choose_succ_succ (q - 1) (k - 1)
        simp only [Nat.succ_eq_add_one] at h
        rw [show q - 1 + 1 = q by omega, show k - 1 + 1 = k by omega] at h
        omega
      omega
    · push Not at hlow
      set r := k - 1
      have hr3 : 3 ≤ r := by omega
      have hrd : r ≤ d := by omega
      have hqd : q ≤ d := by omega
      set M : ℝ := (d.choose 2 : ℝ)
      set L : ℝ := ((q - 1).choose 2 : ℝ)
      set Fd : ℝ := (d.choose r : ℝ)
      set F0 : ℝ := ((q - 1).choose r : ℝ)
      have hML_pos : 0 < M - L := by
        have hlt_nat : (q - 1).choose 2 < d.choose 2 := by
          have hstep : (d - 1).choose 2 + (d - 1).choose 1 = d.choose 2 := by
            have h := Nat.choose_succ_succ (d - 1) 1
            change ((d - 1) + 1).choose 2 = (d - 1).choose 1 + (d - 1).choose 2 at h
            rw [show d - 1 + 1 = d by omega] at h
            omega
          have hmono : (q - 1).choose 2 ≤ (d - 1).choose 2 :=
            Nat.choose_le_choose 2 (by omega)
          have hpos1 : 0 < (d - 1).choose 1 := by simp; omega
          omega
        have : L < M := by dsimp only [L, M]; exact_mod_cast hlt_nat
        linarith
      have hFd_ge : 0 ≤ Fd - F0 := by
        have : F0 ≤ Fd := by dsimp only [F0, Fd]; exact_mod_cast Nat.choose_le_choose r (by omega)
        linarith
      have hvertex : ∀ v : Fin n,
          (M - L) * ((#((G.cliqueFinset k).filter fun s ↦ v ∈ s) : ℝ) - F0) ≤
          (Fd - F0) * ((#((G.cliqueFinset 3).filter fun t ↦ v ∈ t) : ℝ) - L) := by
        intro v
        set cv := #((G.cliqueFinset k).filter fun s ↦ v ∈ s)
        have hcv_gt : (q - 1).choose r < cv := hlow v
        have hcv_pos : 1 ≤ cv := by omega
        have hcv_le : cv ≤ d.choose r :=
          (card_cliqueFinset_mem_le G k v).trans (Nat.choose_le_choose r (hd v))
        obtain ⟨x, hx_ge, hcx⟩ := Ring.exists_choose_real_eq (r := r) (by omega)
          (Nat.cast_nonneg cv)
        have hrx : (r : ℝ) ≤ x := by
          by_contra hlt
          push Not at hlt
          have hmono := Ring.strictMonoOn_choose_real (r := r) (by omega)
          have hx_mem : x ∈ Set.Ici ((r - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr hx_ge
          have hr_mem : (r : ℝ) ∈ Set.Ici ((r - 1 : ℕ) : ℝ) :=
            Set.mem_Ici.mpr (by exact_mod_cast Nat.sub_le r 1)
          have hlt' := hmono hx_mem hr_mem hlt
          dsimp only at hlt'
          rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one] at hlt'
          have : (1 : ℝ) ≤ (cv : ℝ) := by exact_mod_cast hcv_pos
          linarith
        have hxd : x ≤ (d : ℝ) := by
          by_contra hlt
          push Not at hlt
          have hmono := Ring.strictMonoOn_choose_real (r := r) (by omega)
          have hd_mem : (d : ℝ) ∈ Set.Ici ((r - 1 : ℕ) : ℝ) :=
            Set.mem_Ici.mpr (by exact_mod_cast (by omega : r - 1 ≤ d))
          have hx_mem : x ∈ Set.Ici ((r - 1 : ℕ) : ℝ) := Set.mem_Ici.mpr hx_ge
          have hlt' := hmono hd_mem hx_mem hlt
          dsimp only at hlt'
          rw [Ring.choose_natCast] at hlt'
          have : (cv : ℝ) ≤ (d.choose r : ℝ) := by exact_mod_cast hcv_le
          linarith
        have hxq : F0 ≤ Ring.choose x r := by
          rw [hcx]
          dsimp only [F0]
          exact_mod_cast hcv_gt.le
        have hsec := choose_real_secant_nat_le hr3 hrd hq_pos hqd hrx hxd hxq
        have hsh := choose_real_two_le_card_triangles_mem G hk v hrx hcx
        rw [hcx] at hsec
        nlinarith
      have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) ↦ hvertex v
      simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have hsum_k : ∑ v : Fin n, (#((G.cliqueFinset k).filter fun s ↦ v ∈ s) : ℝ) =
          (k : ℝ) * (#(G.cliqueFinset k) : ℝ) := by
        exact_mod_cast sum_card_cliqueFinset_mem G k
      have hsum_3 : ∑ v : Fin n, (#((G.cliqueFinset 3).filter fun t ↦ v ∈ t) : ℝ) =
          (3 : ℝ) * (#(G.cliqueFinset 3) : ℝ) := by
        exact_mod_cast sum_card_cliqueFinset_mem G 3
      have hchase : #(G.cliqueFinset 3) ≤ p * (d + 1).choose 3 + q.choose 3 := by
        have h3 := card_cliqueFinset_three_le_of_degree_le hd
        simpa only [Fintype.card_fin] using h3
      have h3_bound : (3 : ℝ) * (#(G.cliqueFinset 3) : ℝ) ≤
          (p : ℝ) * ((d + 1 : ℕ) : ℝ) * M + (q : ℝ) * L := by
        have h1 : (d + 1) * d.choose 2 = (d + 1).choose 3 * 3 :=
          nat_add_one_mul_choose_eq d 2
        have h2 : q * (q - 1).choose 2 = q.choose 3 * 3 := by
          have := nat_add_one_mul_choose_eq (q - 1) 2
          rwa [show q - 1 + 1 = q by omega] at this
        have hnat : 3 * #(G.cliqueFinset 3) ≤
            p * (d + 1) * d.choose 2 + q * (q - 1).choose 2 := by
          calc 3 * #(G.cliqueFinset 3)
              ≤ 3 * (p * (d + 1).choose 3 + q.choose 3) := Nat.mul_le_mul_left 3 hchase
            _ = p * ((d + 1).choose 3 * 3) + q.choose 3 * 3 := by ring
            _ = p * ((d + 1) * d.choose 2) + q * (q - 1).choose 2 := by rw [← h1, ← h2]
            _ = p * (d + 1) * d.choose 2 + q * (q - 1).choose 2 := by ring
        have hreal : ((3 * #(G.cliqueFinset 3) : ℕ) : ℝ) ≤
            ((p * (d + 1) * d.choose 2 + q * (q - 1).choose 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hreal
        simpa [M, L] using hreal
      have hn_real : (n : ℝ) = (p : ℝ) * ((d + 1 : ℕ) : ℝ) + (q : ℝ) := by
        exact_mod_cast hn_eq
      rw [hsum_k, hsum_3] at hsum
      have hrhs_le : (3 : ℝ) * (#(G.cliqueFinset 3) : ℝ) - (n : ℝ) * L ≤
          (p : ℝ) * ((d + 1 : ℕ) : ℝ) * (M - L) := by
        rw [hn_real]
        linarith
      have hcomb : (M - L) * ((k : ℝ) * (#(G.cliqueFinset k) : ℝ) - (n : ℝ) * F0) ≤
          (M - L) * ((p : ℝ) * ((d + 1 : ℕ) : ℝ) * (Fd - F0)) := by
        have := mul_le_mul_of_nonneg_left hrhs_le hFd_ge
        linarith
      have hcancel : (k : ℝ) * (#(G.cliqueFinset k) : ℝ) - (n : ℝ) * F0 ≤
          (p : ℝ) * ((d + 1 : ℕ) : ℝ) * (Fd - F0) :=
        le_of_mul_le_mul_left hcomb hML_pos
      have hfinal_real : (k : ℝ) * (#(G.cliqueFinset k) : ℝ) ≤
          (p : ℝ) * ((d + 1 : ℕ) : ℝ) * Fd + (q : ℝ) * F0 := by
        rw [hn_real] at hcancel
        linarith
      have h1k : (d + 1) * d.choose r = (d + 1).choose k * k := by
        have := nat_add_one_mul_choose_eq d r
        rwa [show r + 1 = k by omega] at this
      have h2k : q * (q - 1).choose r = q.choose k * k := by
        have := nat_add_one_mul_choose_eq (q - 1) r
        rwa [show q - 1 + 1 = q by omega, show r + 1 = k by omega] at this
      have hfinal_nat : k * #(G.cliqueFinset k) ≤ k * (p * (d + 1).choose k + q.choose k) := by
        have hstep : ((k * #(G.cliqueFinset k) : ℕ) : ℝ) ≤
            ((p * (d + 1) * d.choose r + q * (q - 1).choose r : ℕ) : ℝ) := by
          push_cast
          simpa [Fd, F0] using hfinal_real
        have hnat : k * #(G.cliqueFinset k) ≤ p * (d + 1) * d.choose r + q * (q - 1).choose r := by
          exact_mod_cast hstep
        calc k * #(G.cliqueFinset k)
            ≤ p * ((d + 1) * d.choose r) + q * (q - 1).choose r := by
              simpa [mul_assoc] using hnat
          _ = p * ((d + 1).choose k * k) + q.choose k * k := by rw [h1k, h2k]
          _ = k * (p * (d + 1).choose k + q.choose k) := by ring
      exact Nat.le_of_mul_le_mul_left hfinal_nat (by omega)

/-- **Gan--Loh--Sudakov--Chase theorem** (2015, 2020): for every `k ≥ 3`, if every vertex of a
finite simple graph `G` has degree at most `d`, then the number of `k`-cliques in `G` is at most
`(n / (d + 1)) * (d + 1).choose k + (n % (d + 1)).choose k`, where `n = Fintype.card V`. -/
theorem card_cliqueFinset_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} (hk : 3 ≤ k)
    (hd : ∀ v : V, G.degree v ≤ d) :
    #(G.cliqueFinset k) ≤
      Fintype.card V / (d + 1) * (d + 1).choose k + (Fintype.card V % (d + 1)).choose k := by
  rcases hk.eq_or_lt with rfl | hk4
  · exact card_cliqueFinset_three_le_of_degree_le hd
  · let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e
    have hHdeg : ∀ u, H.degree u ≤ d := fun u ↦
      (degree_comap_le G e.toEmbedding u).trans (hd (e u))
    have hcard : #(H.cliqueFinset k) = #(G.cliqueFinset k) :=
      card_cliqueFinset_comap_equiv G e k
    rw [← hcard]
    exact card_cliqueFinset_ge_four_le_fin (Fintype.card V) d k hk4 H hHdeg

/-- **Gan--Loh--Sudakov--Chase theorem** stated in terms of `SimpleGraph.maxDegree`: for every
`k ≥ 3`, if `G.maxDegree ≤ d`, then `#(G.cliqueFinset k)` is bounded by the `k`-clique count of
disjoint cliques of sizes `d + 1` and `Fintype.card V % (d + 1)`. -/
theorem card_cliqueFinset_le_of_maxDegree_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} (hk : 3 ≤ k) (hd : G.maxDegree ≤ d) :
    #(G.cliqueFinset k) ≤
      Fintype.card V / (d + 1) * (d + 1).choose k + (Fintype.card V % (d + 1)).choose k :=
  card_cliqueFinset_le_of_degree_le hk fun v ↦ (G.degree_le_maxDegree v).trans hd

/-- Explicit Euclidean-division formulation of the Gan--Loh--Sudakov--Chase bound: if
`Fintype.card V = p * (d + 1) + q` with `q ≤ d`, `3 ≤ k`, and every vertex has degree at most `d`,
then `#(G.cliqueFinset k) ≤ p * (d + 1).choose k + q.choose k`. -/
theorem card_cliqueFinset_le_of_degree_le_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q d k : ℕ}
    (hn : Fintype.card V = p * (d + 1) + q) (hq : q ≤ d) (hk : 3 ≤ k)
    (hd : ∀ v : V, G.degree v ≤ d) :
    #(G.cliqueFinset k) ≤ p * (d + 1).choose k + q.choose k := by
  have hbound := card_cliqueFinset_le_of_degree_le hk hd
  have hlt : q < d + 1 := Nat.lt_succ_of_le hq
  have hrew : Fintype.card V = q + (d + 1) * p := by rw [hn, mul_comm, add_comm]
  have hdiv : Fintype.card V / (d + 1) = p := by
    rw [hrew, Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.div_eq_of_lt hlt, zero_add]
  have hmod : Fintype.card V % (d + 1) = q := by
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  rwa [hdiv, hmod] at hbound

/-- Non-degenerate attainment witness for `k = 4`: the disjoint union `K_5 ⊔ K_4` on `Fin 9` has
maximum degree `4` and attains `9 / 5 * 5.choose 4 + (9 % 5).choose 4 = 6` copies of `K_4`. -/
theorem exists_maxDegree_four_cliqueFinset_four_eq :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj),
      G.maxDegree = 4 ∧
      #(G.cliqueFinset 4) =
        Fintype.card (Fin 9) / (4 + 1) * (4 + 1).choose 4 +
          (Fintype.card (Fin 9) % (4 + 1)).choose 4 := by
  let G : SimpleGraph (Fin 9) :=
    { Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨ (5 ≤ u.val ∧ 5 ≤ v.val))
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  refine ⟨G, inferInstance, ?_, ?_⟩
  · decide
  · set C₁ : Finset (Fin 9) := Finset.univ.filter fun u ↦ u.val < 5
    set C₂ : Finset (Fin 9) := Finset.univ.filter fun u ↦ 5 ≤ u.val
    have hcl : G.cliqueFinset 4 = C₁.powersetCard 4 ∪ C₂.powersetCard 4 := by
      ext s
      simp only [mem_cliqueFinset_iff, isNClique_iff, mem_union, mem_powersetCard]
      constructor
      · rintro ⟨hclique, hcard⟩
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #s)
        by_cases hu5 : u.val < 5
        · left
          refine ⟨fun w hw ↦ ?_, hcard⟩
          rw [mem_filter]
          refine ⟨mem_univ w, ?_⟩
          by_cases hwu : w = u
          · exact hwu ▸ hu5
          · have hadj : G.Adj u w := hclique hu hw (Ne.symm hwu)
            rcases hadj.2 with ⟨_, hw5⟩ | ⟨hu5', _⟩
            · exact hw5
            · omega
        · right
          refine ⟨fun w hw ↦ ?_, hcard⟩
          rw [mem_filter]
          refine ⟨mem_univ w, ?_⟩
          by_cases hwu : w = u
          · omega
          · have hadj : G.Adj u w := hclique hu hw (Ne.symm hwu)
            rcases hadj.2 with ⟨hu5', _⟩ | ⟨_, hw5⟩
            · omega
            · exact hw5
      · rintro (⟨hsub, hcard⟩ | ⟨hsub, hcard⟩)
        · refine ⟨fun u hu w hw huw ↦ ⟨huw, Or.inl ⟨?_, ?_⟩⟩, hcard⟩
          · exact (mem_filter.mp (hsub hu)).2
          · exact (mem_filter.mp (hsub hw)).2
        · refine ⟨fun u hu w hw huw ↦ ⟨huw, Or.inr ⟨?_, ?_⟩⟩, hcard⟩
          · exact (mem_filter.mp (hsub hu)).2
          · exact (mem_filter.mp (hsub hw)).2
    have hdisj : Disjoint (C₁.powersetCard 4) (C₂.powersetCard 4) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [mem_powersetCard] at hs1 hs2
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #s)
      have h1 := (mem_filter.mp (hs1.1 hu)).2
      have h2 := (mem_filter.mp (hs2.1 hu)).2
      omega
    have hC₁ : #C₁ = 5 := by decide
    have hC₂ : #C₂ = 4 := by decide
    rw [hcl, card_union_of_disjoint hdisj, card_powersetCard, card_powersetCard, hC₁, hC₂]
    decide

end PaperLib.SimpleGraph

end
