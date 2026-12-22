module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm
public import PaperLib.RingTheory.Polynomial.ModularResultant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Totally Positive Polynomials, Sign-Alternation Separation, and Smyth–Flammang Bounds

This module develops reusable theory for totally positive real and integer polynomials under
standard Lean axioms:

1. **Totally positive real polynomials (`Polynomial.IsTotallyPositive`)**: characterization via
   real splitting and root positivity, complex-root equivalence
   (`Polynomial.isTotallyPositive_iff_complex`), closure under multiplication, powers, and monic
   positive-degree divisors, linear characterizations, and positive/negative witnesses.
2. **Sign-alternation root separation**: intermediate-value root bracketing on strictly increasing
   nodes (`Polynomial.splits_and_root_mem_Ioo_of_alternatingSigns`), splitting at $4$
   (`Polynomial.isTotallyPositive_and_root_split_at_four_of_alternatingSigns`), and a computable
   homogenized integer evaluator and `Bool` verifier (`Polynomial.evalHomogZ`,
   `Polynomial.alternatingSignsBool`) with soundness theorems
   (`Polynomial.roots_of_alternatingSignsBool`,
   `Polynomial.roots_split_at_four_of_alternatingSignsBool`) compatible with `decide`.
3. **Smyth–Flammang auxiliary-function resultant inequality and root bounds
   (`Polynomial.auxLogFun`)**: nonvanishing at irreducible roots, resultant positivity
   `1 ≤ |(P.resultant Q : ℝ)|`, trace-sum inequality (`Polynomial.sum_auxLogFun_le_trace`),
   general root upper bound (`Polynomial.auxLogFun_root_upper_bound`), unconditional
   two-polynomial lower bound (`Polynomial.smythTwoPoly_lower_bound`,
   `Polynomial.auxLogFun_twoPoly_root_upper_bound`), and the conditional auxiliary-function
   hypothesis `Polynomial.FlammangAuxFunctionHypothesis` (after V. Flammang, Note, 2016,
   `hal-01346165`) with non-vacuity witness and root bound.

## Main declarations

- `Polynomial.IsTotallyPositive`, `Polynomial.isTotallyPositive_def`,
  `Polynomial.isTotallyPositive_iff`, `Polynomial.isTotallyPositive_iff_complex`,
  `Polynomial.IsTotallyPositive.mul`, `Polynomial.IsTotallyPositive.of_dvd`,
  `Polynomial.isTotallyPositive_X_sub_C_iff`.
- `Polynomial.splits_and_root_mem_Ioo_of_alternatingSigns`,
  `Polynomial.isTotallyPositive_and_root_split_at_four_of_alternatingSigns`.
- `Polynomial.evalHomogZ`, `Polynomial.alternatingSignsBool`,
  `Polynomial.splits_and_roots_of_alternatingSignsBool`,
  `Polynomial.roots_of_alternatingSignsBool`,
  `Polynomial.roots_split_at_four_of_alternatingSignsBool`.
- `Polynomial.auxLogFun`, `Polynomial.auxLogFun_def`, `Polynomial.auxLogFun_apply`,
  `Polynomial.aeval_ne_zero_of_irreducible_of_natDegree_lt`,
  `Polynomial.one_le_abs_resultant_of_irreducible_of_natDegree_lt`,
  `Polynomial.sum_auxLogFun_le_trace`, `Polynomial.auxLogFun_root_upper_bound`,
  `Polynomial.smythTwoPoly_lower_bound`, `Polynomial.auxLogFun_twoPoly_root_upper_bound`,
  `Polynomial.FlammangAuxFunctionHypothesis`, `Polynomial.flammangAuxFunctionHypothesis_iff`,
  `Polynomial.flammangAuxFunctionHypothesis_twoPoly`,
  `Polynomial.isTotallyPositive_roots_lt_of_flammang`.

## References

* Jean-Marc Sac-Épée, *Small degree Salem numbers with trace -3*, arXiv:2404.03288 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open scoped BigOperators

section TotallyPositivePredicate

/-- A real polynomial $Q \in \mathbb{R}[X]$ is *totally positive* if it is monic of positive
degree, splits over $\mathbb{R}$, and every root of $Q$ is strictly positive. -/
def IsTotallyPositive (Q : ℝ[X]) : Prop :=
  Q.Monic ∧ 0 < Q.natDegree ∧ Q.Splits ∧ ∀ r ∈ Q.roots, 0 < r

/-- Definitional unfolding of `Polynomial.IsTotallyPositive`. -/
theorem isTotallyPositive_def (Q : ℝ[X]) :
    Q.IsTotallyPositive = (Q.Monic ∧ 0 < Q.natDegree ∧ Q.Splits ∧ ∀ r ∈ Q.roots, 0 < r) := by
  rfl

/-- Characterization of `Polynomial.IsTotallyPositive`. -/
@[simp, grind =]
theorem isTotallyPositive_iff (Q : ℝ[X]) :
    Q.IsTotallyPositive ↔ Q.Monic ∧ 0 < Q.natDegree ∧ Q.Splits ∧ ∀ r ∈ Q.roots, 0 < r := by
  rfl

namespace IsTotallyPositive

variable {Q : ℝ[X]}

/-- A totally positive real polynomial is monic. -/
lemma monic (hQ : Q.IsTotallyPositive) : Q.Monic := hQ.1

/-- A totally positive real polynomial has strictly positive degree. -/
lemma natDegree_pos (hQ : Q.IsTotallyPositive) : 0 < Q.natDegree := hQ.2.1

/-- A totally positive real polynomial splits over `ℝ`. -/
lemma splits (hQ : Q.IsTotallyPositive) : Q.Splits := hQ.2.2.1

/-- A totally positive real polynomial is nonzero. -/
lemma ne_zero (hQ : Q.IsTotallyPositive) : Q ≠ 0 := hQ.monic.ne_zero

/-- Every root in `Q.roots` of a totally positive polynomial is strictly positive. -/
lemma pos_of_mem_roots (hQ : Q.IsTotallyPositive) {r : ℝ} (hr : r ∈ Q.roots) : 0 < r :=
  hQ.2.2.2 r hr

/-- Every real root of a totally positive polynomial is strictly positive. -/
lemma pos_of_isRoot (hQ : Q.IsTotallyPositive) {r : ℝ} (hr : Q.IsRoot r) : 0 < r :=
  hQ.pos_of_mem_roots ((mem_roots hQ.ne_zero).mpr hr)

/-- The number of roots (with multiplicity) of a totally positive polynomial equals its degree. -/
lemma card_roots_eq (hQ : Q.IsTotallyPositive) : Q.roots.card = Q.natDegree :=
  hQ.splits.natDegree_eq_card_roots.symm

/-- For a totally positive polynomial, counting roots in `(0, 4)` equals filtering by `· < 4`. -/
lemma countP_Ioo_zero_four_eq (hQ : Q.IsTotallyPositive)
    [DecidablePred (· ∈ Set.Ioo (0 : ℝ) 4)] [DecidablePred (· < (4 : ℝ))] :
    Q.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = (Q.roots.filter (· < 4)).card := by
  rw [← Multiset.countP_eq_card_filter]
  exact Multiset.countP_congr rfl fun r hr ↦ by
    simp [Set.mem_Ioo, hQ.pos_of_mem_roots hr]

end IsTotallyPositive

private lemma splits_real_iff_forall_aeval_complex_im_eq_zero {P : ℝ[X]} (hP : P ≠ 0) :
    P.Splits ↔ ∀ z : ℂ, aeval z P = 0 → z.im = 0 := by
  constructor
  · intro hsp z hz
    have hmap_ne : P.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
    have hroot : z ∈ (P.map (algebraMap ℝ ℂ)).roots :=
      (mem_roots hmap_ne).mpr (by rwa [IsRoot.def, eval_map_algebraMap])
    rw [hsp.roots_map_of_injective (algebraMap ℝ ℂ).injective, Multiset.mem_map] at hroot
    obtain ⟨x, _, rfl⟩ := hroot
    exact Complex.ofReal_im x
  · intro him
    refine Splits.of_splits_algebraMap (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))) fun z hz ↦ ?_
    have hz0 : aeval z P = 0 := (mem_rootSet_of_ne hP).mp hz
    exact ⟨z.re, Complex.ext rfl (him z hz0).symm⟩

/-- Complex-root characterization: $Q \in \mathbb{R}[X]$ is totally positive iff it is monic of
positive degree and every complex root $z \in \mathbb{C}$ of $Q$ is real and strictly positive. -/
theorem isTotallyPositive_iff_complex (Q : ℝ[X]) :
    Q.IsTotallyPositive ↔
      Q.Monic ∧ 0 < Q.natDegree ∧ ∀ z : ℂ, aeval z Q = 0 → z.im = 0 ∧ 0 < z.re := by
  refine and_congr_right fun hmon ↦ and_congr_right fun _ ↦ ?_
  have haeval_real : ∀ x : ℝ, aeval (x : ℂ) Q = ((Q.eval x : ℝ) : ℂ) := fun x ↦ by
    have hcoe : (x : ℂ) = algebraMap ℝ ℂ x := rfl
    rw [hcoe, aeval_algebraMap_apply, coe_aeval_eq_eval]; rfl
  constructor
  · rintro ⟨hsp, hpos⟩ z hz
    have him := (splits_real_iff_forall_aeval_complex_im_eq_zero hmon.ne_zero).mp hsp z hz
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hre_root : z.re ∈ Q.roots := by
      rw [mem_roots hmon.ne_zero, IsRoot.def]
      exact Complex.ofReal_eq_zero.mp (by rw [← haeval_real, hz_eq, hz])
    exact ⟨him, hpos z.re hre_root⟩
  · intro hroots
    have hsp : Q.Splits :=
      (splits_real_iff_forall_aeval_complex_im_eq_zero hmon.ne_zero).mpr fun z hz ↦
        (hroots z hz).1
    refine ⟨hsp, fun r hr ↦ ?_⟩
    have hr0 : aeval (r : ℂ) Q = 0 := by
      rw [haeval_real, (mem_roots hmon.ne_zero).mp hr, Complex.ofReal_zero]
    simpa using (hroots (r : ℂ) hr0).2

/-- Product equivalence: for monic real polynomials $P, Q$ of positive degree, $P Q$ is totally
positive iff both $P$ and $Q$ are totally positive. -/
theorem mul_isTotallyPositive_iff {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hdP : 0 < P.natDegree) (hdQ : 0 < Q.natDegree) :
    (P * Q).IsTotallyPositive ↔ P.IsTotallyPositive ∧ Q.IsTotallyPositive := by
  have hPQ0 : P * Q ≠ 0 := (hP.mul hQ).ne_zero
  constructor
  · intro hPQ
    refine ⟨⟨hP, hdP, Splits.of_dvd hPQ.splits hPQ0 (dvd_mul_right P Q), fun r hr ↦
        hPQ.pos_of_mem_roots (by rw [roots_mul hPQ0]; exact Multiset.mem_add.mpr (Or.inl hr))⟩,
      ⟨hQ, hdQ, Splits.of_dvd hPQ.splits hPQ0 (dvd_mul_left Q P), fun r hr ↦
        hPQ.pos_of_mem_roots (by rw [roots_mul hPQ0]; exact Multiset.mem_add.mpr (Or.inr hr))⟩⟩
  · rintro ⟨hPt, hQt⟩
    refine ⟨hP.mul hQ, by rw [hP.natDegree_mul hQ]; omega, hPt.splits.mul hQt.splits,
      fun r hr ↦ ?_⟩
    rw [roots_mul hPQ0, Multiset.mem_add] at hr
    exact hr.elim hPt.pos_of_mem_roots hQt.pos_of_mem_roots

/-- Product closure of `Polynomial.IsTotallyPositive`. -/
theorem IsTotallyPositive.mul {P Q : ℝ[X]} (hP : P.IsTotallyPositive)
    (hQ : Q.IsTotallyPositive) : (P * Q).IsTotallyPositive :=
  (mul_isTotallyPositive_iff hP.monic hQ.monic hP.natDegree_pos hQ.natDegree_pos).mpr ⟨hP, hQ⟩

/-- Positive-power closure of `Polynomial.IsTotallyPositive`. -/
theorem IsTotallyPositive.pow {Q : ℝ[X]} (hQ : Q.IsTotallyPositive) :
    ∀ {n : ℕ}, 0 < n → (Q ^ n).IsTotallyPositive
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hQ
  | n + 2, _ => by rw [pow_succ]; exact (hQ.pow (Nat.succ_pos n)).mul hQ

/-- Divisor closure: any monic positive-degree factor of a totally positive polynomial is totally
positive. -/
theorem IsTotallyPositive.of_dvd {P Q : ℝ[X]} (hQ : Q.IsTotallyPositive)
    (hPmon : P.Monic) (hPdeg : 0 < P.natDegree) (hdvd : P ∣ Q) : P.IsTotallyPositive := by
  refine ⟨hPmon, hPdeg, Splits.of_dvd hQ.splits hQ.ne_zero hdvd, fun r hr ↦ ?_⟩
  rcases hdvd with ⟨U, rfl⟩
  exact hQ.pos_of_isRoot (by rw [IsRoot, eval_mul, (mem_roots hPmon.ne_zero).mp hr, zero_mul])

/-- Linear characterization: $X - a \in \mathbb{R}[X]$ is totally positive iff $0 < a$. -/
theorem isTotallyPositive_X_sub_C_iff (a : ℝ) : (X - C a).IsTotallyPositive ↔ 0 < a := by
  simp [monic_X_sub_C, Splits.X_sub_C, roots_X_sub_C]

/-- Linear characterization: $X + a \in \mathbb{R}[X]$ is totally positive iff $a < 0$. -/
theorem isTotallyPositive_X_add_C_iff (a : ℝ) : (X + C a).IsTotallyPositive ↔ a < 0 := by
  have h : (X + C a : ℝ[X]) = X - C (-a) := by rw [map_neg, sub_neg_eq_add]
  rw [h, isTotallyPositive_X_sub_C_iff]; constructor <;> intro ha <;> linarith

/-- Non-vacuity witness: $X - 1 \in \mathbb{R}[X]$ is totally positive. -/
theorem isTotallyPositive_X_sub_one : (X - 1 : ℝ[X]).IsTotallyPositive := by
  simpa using (isTotallyPositive_X_sub_C_iff 1).mpr zero_lt_one

/-- Negative witness: $X + 1 \in \mathbb{R}[X]$ is not totally positive. -/
theorem not_isTotallyPositive_X_add_one : ¬ (X + 1 : ℝ[X]).IsTotallyPositive := by
  rw [show (X + 1 : ℝ[X]) = X + C 1 by simp, isTotallyPositive_X_add_C_iff]; norm_num

/-- Negative witness: $X^2 + 1 \in \mathbb{R}[X]$ is not totally positive. -/
theorem not_isTotallyPositive_X_sq_add_one : ¬ (X ^ 2 + 1 : ℝ[X]).IsTotallyPositive := by
  rw [isTotallyPositive_iff_complex]
  rintro ⟨_, _, hroots⟩
  have hI : aeval Complex.I (X ^ 2 + 1 : ℝ[X]) = 0 := by simp
  have him := (hroots Complex.I hI).1
  norm_num at him

end TotallyPositivePredicate

section SignAlternation

/-- **Sign-alternation root-separation theorem**: if $Q \in \mathbb{R}[X]$ has degree $d > 0$
and takes values of strictly alternating signs at strictly increasing nodes
$s_0 < s_1 < \dots < s_d$, then $Q$ splits over $\mathbb{R}$ into $d$ distinct simple roots, with
a unique root in each open interval $(s_i, s_{i+1})$. -/
theorem splits_and_root_mem_Ioo_of_alternatingSigns {d : ℕ} (hd : 0 < d) {Q : ℝ[X]}
    (hdeg : Q.natDegree = d) {s : Fin (d + 1) → ℝ} (hs : StrictMono s)
    (halt : ∀ i : Fin d, Q.eval (s i.castSucc) * Q.eval (s i.succ) < 0) :
    Q.Splits ∧ Q.roots.Nodup ∧ Q.roots.card = d ∧
      ∀ i : Fin d, ∃! r ∈ Q.roots, r ∈ Set.Ioo (s i.castSucc) (s i.succ) := by
  have hQ0 : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hex : ∀ i : Fin d, ∃ r ∈ Q.roots, r ∈ Set.Ioo (s i.castSucc) (s i.succ) := fun i ↦ by
    have hlt : s i.castSucc < s i.succ := hs (Fin.castSucc_lt_succ (i := i))
    rcases mul_neg_iff.mp (halt i) with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · obtain ⟨r, hrIoo, hr0⟩ :=
        intermediate_value_Ioo' hlt.le Q.continuous.continuousOn ⟨hneg, hpos⟩
      exact ⟨r, (mem_roots hQ0).mpr hr0, hrIoo⟩
    · obtain ⟨r, hrIoo, hr0⟩ :=
        intermediate_value_Ioo hlt.le Q.continuous.continuousOn ⟨hneg, hpos⟩
      exact ⟨r, (mem_roots hQ0).mpr hr0, hrIoo⟩
  let r : Fin d → ℝ := fun i ↦ Classical.choose (hex i)
  have hr_mem : ∀ i : Fin d, r i ∈ Q.roots := fun i ↦ (Classical.choose_spec (hex i)).1
  have hr_Ioo : ∀ i : Fin d, r i ∈ Set.Ioo (s i.castSucc) (s i.succ) := fun i ↦
    (Classical.choose_spec (hex i)).2
  have hdisj : ∀ {i j : Fin d} {x y : ℝ}, i ≠ j →
      x ∈ Set.Ioo (s i.castSucc) (s i.succ) →
      y ∈ Set.Ioo (s j.castSucc) (s j.succ) → x ≠ y := by
    intro i j x y hne hx hy heq
    rcases lt_or_gt_of_ne hne with hij | hij
    · have hle : s i.succ ≤ s j.castSucc := hs.monotone (by simp [Fin.le_def]; omega)
      linarith [hx.2, hy.1]
    · have hle : s j.succ ≤ s i.castSucc := hs.monotone (by simp [Fin.le_def]; omega)
      linarith [hy.2, hx.1]
  have hinj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    exact hdisj hne (hr_Ioo i) (hr_Ioo j) hij
  have hsub : Finset.univ.image r ⊆ Q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hr_mem i)
  have hcard_im : (Finset.univ.image r).card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hle1 : d ≤ Q.roots.toFinset.card := hcard_im ▸ Finset.card_le_card hsub
  have hle2 : Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
  have hle3 : Q.roots.card ≤ d := hdeg ▸ card_roots' Q
  have hcard : Q.roots.card = d := by omega
  have hnodup : Q.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have him_eq : Finset.univ.image r = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨splits_iff_card_roots.mpr (hcard.trans hdeg.symm), hnodup, hcard, fun i ↦ ?_⟩
  refine ⟨r i, ⟨hr_mem i, hr_Ioo i⟩, fun x ⟨hx_roots, hx_Ioo⟩ ↦ ?_⟩
  have hx_im : x ∈ Finset.univ.image r := him_eq ▸ Multiset.mem_toFinset.mpr hx_roots
  rcases Finset.mem_image.mp hx_im with ⟨j, _, rfl⟩
  by_cases hij : j = i
  · subst hij; rfl
  · exact absurd rfl (hdisj hij (hr_Ioo j) hx_Ioo)

/-- Signed evaluation variant of `Polynomial.splits_and_root_mem_Ioo_of_alternatingSigns`: if
$0 < (-1)^{d - i} Q(s_i)$ for all $i \le d$, then consecutive products $Q(s_i) Q(s_{i+1})$ are
strictly negative. -/
theorem splits_and_root_mem_Ioo_of_signed_eval {d : ℕ} (hd : 0 < d) {Q : ℝ[X]}
    (hdeg : Q.natDegree = d) {s : Fin (d + 1) → ℝ} (hs : StrictMono s)
    (hsgn : ∀ i : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - i.val) * Q.eval (s i)) :
    Q.Splits ∧ Q.roots.Nodup ∧ Q.roots.card = d ∧
      ∀ i : Fin d, ∃! r ∈ Q.roots, r ∈ Set.Ioo (s i.castSucc) (s i.succ) := by
  refine splits_and_root_mem_Ioo_of_alternatingSigns hd hdeg hs fun i ↦ ?_
  have h1 := hsgn i.castSucc
  have h2 := hsgn i.succ
  have hmul := mul_pos h1 h2
  have hexp : d - i.castSucc.val + (d - i.succ.val) = 2 * (d - i.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hneg : (-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val) = -1 := by
    rw [← pow_add, hexp, pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
  have hid : ((-1 : ℝ) ^ (d - i.castSucc.val) * Q.eval (s i.castSucc)) *
      ((-1 : ℝ) ^ (d - i.succ.val) * Q.eval (s i.succ)) =
      -(Q.eval (s i.castSucc) * Q.eval (s i.succ)) := by
    calc _ = ((-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val)) *
              (Q.eval (s i.castSucc) * Q.eval (s i.succ)) := by ring
      _ = -(Q.eval (s i.castSucc) * Q.eval (s i.succ)) := by rw [hneg, neg_one_mul]
  linarith

private lemma root_split_of_alternatingSigns
    {d : ℕ} (hd : 0 < d) {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = d)
    {s : Fin (d + 1) → ℝ} (hs : StrictMono s)
    (halt : ∀ i : Fin d, Q.eval (s i.castSucc) * Q.eval (s i.succ) < 0)
    (hs0 : 0 ≤ s 0) :
    Q.IsTotallyPositive ∧
      Q.roots.Nodup ∧
      Q.roots.card = d ∧
      (Q.roots.filter (· < s ⟨d - 1, by omega⟩)).card = d - 1 ∧
      (Q.roots.filter (s ⟨d - 1, by omega⟩ < ·)).card = 1 ∧
      (∀ r ∈ Q.roots, s 0 < r ∧ r < s ⟨d, Nat.lt_succ_self d⟩) ∧
      (∃! r ∈ Q.roots, s ⟨d - 1, by omega⟩ < r ∧ r < s ⟨d, Nat.lt_succ_self d⟩) := by
  obtain ⟨hsp, hnodup, hcard, huniq⟩ :=
    splits_and_root_mem_Ioo_of_alternatingSigns hd hdeg hs halt
  let r : Fin d → ℝ := fun i ↦ Classical.choose (huniq i).exists
  have hr_mem : ∀ i : Fin d, r i ∈ Q.roots := fun i ↦ (Classical.choose_spec (huniq i).exists).1
  have hr_Ioo : ∀ i : Fin d, r i ∈ Set.Ioo (s i.castSucc) (s i.succ) := fun i ↦
    (Classical.choose_spec (huniq i).exists).2
  have hinj : Function.Injective r := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : s i.succ ≤ s j.castSucc := hs.monotone (by simp [Fin.le_def]; omega)
      linarith [(hr_Ioo i).2, (hr_Ioo j).1, hij]
    · have hle : s j.succ ≤ s i.castSucc := hs.monotone (by simp [Fin.le_def]; omega)
      linarith [(hr_Ioo j).2, (hr_Ioo i).1, hij]
  have hsub : Finset.univ.image r ⊆ Q.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Multiset.mem_toFinset.mpr (hr_mem i)
  have hcard_im : (Finset.univ.image r).card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have him_eq : Finset.univ.image r = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Multiset.toFinset_card_of_nodup hnodup, hcard,
      hcard_im])
  have hroots_eq : Q.roots = (Finset.univ.image r).val := by
    rw [him_eq, Multiset.toFinset_val, hnodup.dedup]
  set mid : ℝ := s ⟨d - 1, by omega⟩
  set R : ℝ := s ⟨d, Nat.lt_succ_self d⟩
  have hbounds : ∀ x ∈ Q.roots, s 0 < x ∧ x < R := fun x hx ↦ by
    rw [hroots_eq] at hx
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
    have h0_le : s 0 ≤ s i.castSucc := hs.monotone (Fin.zero_le i.castSucc)
    have hle_R : s i.succ ≤ R := hs.monotone (by simp [Fin.le_def])
    exact ⟨lt_of_le_of_lt h0_le (hr_Ioo i).1, lt_of_lt_of_le (hr_Ioo i).2 hle_R⟩
  have htp : Q.IsTotallyPositive :=
    ⟨hmon, hdeg ▸ hd, hsp, fun x hx ↦ lt_of_le_of_lt hs0 (hbounds x hx).1⟩
  have hlt_iff : ∀ i : Fin d, r i < mid ↔ i.val < d - 1 := fun i ↦ by
    constructor
    · intro hlt
      by_contra hge
      have hi_eq : i.val = d - 1 := by omega
      have hcast_eq : i.castSucc = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
      have hgt_mid : mid < r i := by simpa [mid, hcast_eq] using (hr_Ioo i).1
      linarith
    · intro hi_lt
      have hsucc_le : s i.succ ≤ mid := hs.monotone (by simp [Fin.le_def]; omega)
      exact lt_of_lt_of_le (hr_Ioo i).2 hsucc_le
  have hgt_iff : ∀ i : Fin d, mid < r i ↔ i.val = d - 1 := fun i ↦ by
    constructor
    · intro hgt
      by_contra hne
      have hi_lt : i.val < d - 1 := by omega
      have hlt := (hlt_iff i).mpr hi_lt
      linarith
    · intro hi_eq
      have hcast_eq : i.castSucc = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
      simpa [mid, hcast_eq] using (hr_Ioo i).1
  have hcard_lt : (Q.roots.filter (· < mid)).card = d - 1 := by
    rw [hroots_eq, ← Finset.filter_val, Finset.card_val,
      Finset.filter_image, Finset.card_image_of_injective _ hinj,
      Finset.filter_congr fun i _ ↦ hlt_iff i]
    have hbij : Finset.univ.filter (fun i : Fin d ↦ i.val < d - 1) =
        (Finset.range (d - 1)).attach.image
          fun k ↦ ⟨k.val, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.property)
              (Nat.sub_le d 1)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hi; exact ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact Finset.mem_range.mp k.property
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Fin.mk.inj h)),
      Finset.card_attach, Finset.card_range]
  have hcard_gt : (Q.roots.filter (mid < ·)).card = 1 := by
    rw [hroots_eq, ← Finset.filter_val, Finset.card_val,
      Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have hfin_eq : Finset.univ.filter (fun i : Fin d ↦ mid < r i) =
        {⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      exact hgt_iff i
    rw [hfin_eq, Finset.card_singleton]
  have huniq_gt : ∃! x ∈ Q.roots, mid < x ∧ x < R := by
    let ilast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
    have hmem_last : r ilast ∈ Q.roots := by
      rw [hroots_eq]; exact Finset.mem_def.mpr (Finset.mem_image_of_mem r (Finset.mem_univ ilast))
    refine ⟨r ilast, ⟨hmem_last, (hgt_iff ilast).mpr rfl, (hbounds _ hmem_last).2⟩,
      fun x ⟨hx_mem, hx_gt, _⟩ ↦ ?_⟩
    rw [hroots_eq] at hx_mem
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx_mem) with ⟨i, _, rfl⟩
    have hi_eq : i = ilast := Fin.ext ((hgt_iff i).mp hx_gt)
    subst hi_eq; rfl
  exact ⟨htp, hnodup, hcard, hcard_lt, hcard_gt, hbounds, huniq_gt⟩

/-- Root-splitting corollary at $4$: if $Q \in \mathbb{R}[X]$ is monic of degree $d > 0$ with
alternating signs at $0 \le s_0 < \dots < s_{d-1} = 4 < s_d = R$, then $Q$ is totally positive
with $d - 1$ simple roots in $(0, 4)$ and a unique root in $(4, R)$. -/
theorem isTotallyPositive_and_root_split_at_four_of_alternatingSigns
    {d : ℕ} (hd : 0 < d) {Q : ℝ[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = d)
    {s : Fin (d + 1) → ℝ} (hs : StrictMono s)
    (halt : ∀ i : Fin d, Q.eval (s i.castSucc) * Q.eval (s i.succ) < 0)
    (hs0 : 0 ≤ s 0)
    (hs_four : s ⟨d - 1, by omega⟩ = 4)
    {R : ℝ} (hs_R : s ⟨d, Nat.lt_succ_self d⟩ = R) :
    Q.IsTotallyPositive ∧
      Q.roots.Nodup ∧
      Q.roots.card = d ∧
      (Q.roots.filter (· < 4)).card = d - 1 ∧
      (Q.roots.filter (4 < ·)).card = 1 ∧
      (∀ r ∈ Q.roots, 0 < r ∧ r < R) ∧
      (∃! r ∈ Q.roots, 4 < r ∧ r < R) := by
  obtain ⟨htp, hnodup, hcard, hlt, hgt, hbounds, huniq⟩ :=
    root_split_of_alternatingSigns hd hmon hdeg hs halt hs0
  rw [hs_four] at hlt hgt huniq
  rw [hs_R] at hbounds huniq
  exact ⟨htp, hnodup, hcard, hlt, hgt, fun r hr ↦
    ⟨lt_of_le_of_lt hs0 (hbounds r hr).1, (hbounds r hr).2⟩, huniq⟩

end SignAlternation

end Polynomial

end

@[expose] public section

namespace Polynomial

section ComputableSignAlternation

/-- Computable homogenized integer polynomial evaluation $\sum_{k=0}^d q_k a^k b^{d - k}$
($d = \mathrm{length}(q) - 1$) for a lowest-to-highest integer coefficient list `q : List ℤ` at
rational numerator/denominator `(a, b)`. -/
def evalHomogZ (q : List ℤ) (a b : ℤ) : ℤ :=
  (q.foldr (fun c acc ↦ (c * acc.2 + a * acc.1, b * acc.2)) (0, 1)).1

/-- Computable sign-alternation verifier for a monic integer polynomial `q : List ℤ` (listed
lowest-to-highest, `2 ≤ q.length`, leading coefficient `1`) at strictly increasing rational
separators `seps : List (ℤ × ℤ)` representing `n / d` with `0 < d`, alternating signs and ending
strictly positive at the last separator. -/
def alternatingSignsBool (q : List ℤ) (seps : List (ℤ × ℤ)) : Bool :=
  (q.getLast? == some 1) &&
  decide (2 ≤ q.length) &&
  (seps.length == q.length) &&
  seps.all (fun p ↦ decide (0 < p.2)) &&
  (seps.zip seps.tail).all (fun p ↦ decide (p.1.1 * p.2.2 < p.2.1 * p.1.2)) &&
  (seps.zipIdx 0).all (fun p ↦
    let v := evalHomogZ q p.1.1 p.1.2
    if (q.length - 1 - p.2) % 2 == 0 then decide (0 < v) else decide (v < 0))

end ComputableSignAlternation

end Polynomial

end

public section

namespace Polynomial

section HomogenizedCheckerSoundness

/-- Definitional unfolding of `Polynomial.evalHomogZ`. -/
theorem evalHomogZ_def (q : List ℤ) (a b : ℤ) :
    evalHomogZ q a b =
      (q.foldr (fun c acc ↦ (c * acc.2 + a * acc.1, b * acc.2)) (0, 1)).1 := by
  rfl

/-- Homogenized evaluation of the empty coefficient list is `0`. -/
@[simp, grind =]
lemma evalHomogZ_nil (a b : ℤ) : evalHomogZ [] a b = 0 := by
  rfl

/-- Definitional unfolding of `Polynomial.alternatingSignsBool`. -/
theorem alternatingSignsBool_def (q : List ℤ) (seps : List (ℤ × ℤ)) :
    alternatingSignsBool q seps =
      ((q.getLast? == some 1) &&
      decide (2 ≤ q.length) &&
      (seps.length == q.length) &&
      seps.all (fun p ↦ decide (0 < p.2)) &&
      (seps.zip seps.tail).all (fun p ↦ decide (p.1.1 * p.2.2 < p.2.1 * p.1.2)) &&
      (seps.zipIdx 0).all (fun p ↦
        let v := evalHomogZ q p.1.1 p.1.2
        if (q.length - 1 - p.2) % 2 == 0 then decide (0 < v) else decide (v < 0))) := by
  rfl

private def evalHomogPair (q : List ℤ) (a b : ℤ) : ℤ × ℤ :=
  q.foldr (fun c acc ↦ (c * acc.2 + a * acc.1, b * acc.2)) (0, 1)

private lemma evalHomogPair_snd (q : List ℤ) (a b : ℤ) :
    (evalHomogPair q a b).2 = b ^ q.length := by
  induction q with
  | nil => simp [evalHomogPair]
  | cons c t ih =>
    simp only [evalHomogPair, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, pow_succ']

private lemma evalHomogPair_fst_mul_eq (q : List ℤ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    ((evalHomogPair q a b).1 : ℝ) * (b : ℝ) =
      (b : ℝ) ^ q.length *
        ((intListToPoly q).map (algebraMap ℤ ℝ)).eval ((a : ℝ) / (b : ℝ)) := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  induction q with
  | nil => simp [evalHomogPair]
  | cons c t ih =>
    simp only [evalHomogPair] at ih ⊢
    change (((c * (evalHomogPair t a b).2 + a * (evalHomogPair t a b).1 : ℤ) : ℝ)) * (b : ℝ) = _
    rw [evalHomogPair_snd, intListToPoly_cons, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, eval_add, eval_C, eval_mul, eval_X, List.length_cons]
    push_cast
    calc ((c : ℝ) * (b : ℝ) ^ t.length + (a : ℝ) * ((evalHomogPair t a b).1 : ℝ)) * (b : ℝ)
        = (c : ℝ) * (b : ℝ) ^ (t.length + 1) +
            (a : ℝ) * (((evalHomogPair t a b).1 : ℝ) * (b : ℝ)) := by rw [pow_succ]; ring
      _ = (c : ℝ) * (b : ℝ) ^ (t.length + 1) +
            (a : ℝ) * ((b : ℝ) ^ t.length *
              ((intListToPoly t).map (algebraMap ℤ ℝ)).eval ((a : ℝ) / (b : ℝ))) := by
            rw [show ((evalHomogPair t a b).1 : ℝ) * (b : ℝ) = _ from ih]
      _ = (b : ℝ) ^ (t.length + 1) *
            ((c : ℝ) + (a : ℝ) / (b : ℝ) *
              ((intListToPoly t).map (algebraMap ℤ ℝ)).eval ((a : ℝ) / (b : ℝ))) := by
            rw [pow_succ]; field_simp

/-- Relation between `Polynomial.evalHomogZ` and real polynomial evaluation: for nonempty
`q : List ℤ` and nonzero `b : ℤ`, `evalHomogZ q a b = b^(q.length - 1) * Q(a/b)` in `ℝ`. -/
theorem evalHomogZ_eq_pow_mul_eval {q : List ℤ} (hq : q ≠ []) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    (evalHomogZ q a b : ℝ) =
      (b : ℝ) ^ (q.length - 1) *
        ((intListToPoly q).map (algebraMap ℤ ℝ)).eval ((a : ℝ) / (b : ℝ)) := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hlen : q.length = (q.length - 1) + 1 :=
    (Nat.sub_add_cancel (List.length_pos_iff.mpr hq)).symm
  have hmul := evalHomogPair_fst_mul_eq q a hb
  change ((evalHomogZ q a b : ℝ)) * (b : ℝ) = _ at hmul
  rw [hlen, pow_succ] at hmul
  exact mul_right_cancel₀ hbR (by linear_combination hmul)

private lemma intListToPoly_monic_and_natDegree {q : List ℤ}
    (hq_last : q.getLast? = some 1) (hq_pos : 0 < q.length) :
    (intListToPoly q).Monic ∧ (intListToPoly q).natDegree = q.length - 1 := by
  have hlast_idx : q[q.length - 1]? = some 1 := by
    rwa [← List.getLast?_eq_getElem?]
  have hcoeff_top : (intListToPoly q).coeff (q.length - 1) = 1 := by
    rw [coeff_intListToPoly, hlast_idx]; rfl
  have hdeg_le : (intListToPoly q).natDegree ≤ q.length - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_intListToPoly, List.getElem?_eq_none (by omega)]; rfl
  have hdeg_ge : q.length - 1 ≤ (intListToPoly q).natDegree :=
    le_natDegree_of_ne_zero (hcoeff_top.symm ▸ one_ne_zero)
  have hdeg : (intListToPoly q).natDegree = q.length - 1 := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff_top], hdeg⟩

private lemma getD_eq_getElem_of_lt {α : Type*} (l : List α) (a : α) {i : ℕ}
    (hi : i < l.length) : l.getD i a = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private lemma alternatingSignsBool_extract {q : List ℤ} {seps : List (ℤ × ℤ)}
    (hbool : alternatingSignsBool q seps = true) :
    let Q := (intListToPoly q).map (algebraMap ℤ ℝ)
    let d := q.length - 1
    let sFin : Fin (d + 1) → ℝ := fun i ↦
      ((seps.getD i.val (0, 1)).1 : ℝ) / ((seps.getD i.val (0, 1)).2 : ℝ)
    Q.Monic ∧ 0 < d ∧ Q.natDegree = d ∧ seps.length = d + 1 ∧
      (∀ p ∈ seps, 0 < p.2) ∧ StrictMono sFin ∧
      (∀ i : Fin d, Q.eval (sFin i.castSucc) * Q.eval (sFin i.succ) < 0) := by
  rw [alternatingSignsBool_def] at hbool
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbool
  rcases hbool with ⟨⟨⟨⟨⟨hlast, hlen2⟩, hseps_len⟩, hden⟩, hinc⟩, halt_z⟩
  have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hq_mon, hq_deg⟩ := intListToPoly_monic_and_natDegree hlast (by omega)
  set Q := (intListToPoly q).map (algebraMap ℤ ℝ)
  set d := q.length - 1
  have hd_pos : 0 < d := by omega
  have hQ_mon : Q.Monic := hq_mon.map (algebraMap ℤ ℝ)
  have hQ_deg : Q.natDegree = d := by rw [hq_mon.natDegree_map, hq_deg]
  let sFin : Fin (d + 1) → ℝ := fun i ↦
    ((seps.getD i.val (0, 1)).1 : ℝ) / ((seps.getD i.val (0, 1)).2 : ℝ)
  have hden_idx : ∀ i : Fin (d + 1), 0 < (seps.getD i.val (0, 1)).2 := fun i ↦ by
    have hi : i.val < seps.length := by omega
    rw [getD_eq_getElem_of_lt seps (0, 1) hi]
    exact hden _ (List.getElem_mem hi)
  have hinc_idx : ∀ i : Fin d,
      (seps.getD i.val (0, 1)).1 * (seps.getD (i.val + 1) (0, 1)).2 <
        (seps.getD (i.val + 1) (0, 1)).1 * (seps.getD i.val (0, 1)).2 := fun i ↦ by
    have hi0 : i.val < seps.length := by omega
    have hi1 : i.val + 1 < seps.length := by omega
    rw [getD_eq_getElem_of_lt seps (0, 1) hi0, getD_eq_getElem_of_lt seps (0, 1) hi1]
    have hmem : (seps[i.val], seps[i.val + 1]) ∈ seps.zip seps.tail := by
      rw [List.mem_iff_getElem]
      refine ⟨i.val, by rw [List.length_zip, List.length_tail]; omega, ?_⟩
      rw [List.getElem_zip, List.getElem_tail]
    exact hinc _ hmem
  have hs_strict : StrictMono sFin := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    dsimp only [sFin, Fin.val_castSucc, Fin.val_succ]
    have hb1 : (0 : ℝ) < (seps.getD i.val (0, 1)).2 := Int.cast_pos.mpr (hden_idx i.castSucc)
    have hb2 : (0 : ℝ) < (seps.getD (i.val + 1) (0, 1)).2 := Int.cast_pos.mpr (hden_idx i.succ)
    rw [div_lt_div_iff₀ hb1 hb2]
    exact_mod_cast hinc_idx i
  have hsgn : ∀ i : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - i.val) * Q.eval (sFin i) := fun i ↦ by
    have hi : i.val < seps.length := by omega
    have hmem : (seps[i.val], i.val) ∈ seps.zipIdx 0 := by
      rw [List.mem_iff_getElem]
      refine ⟨i.val, by rw [List.length_zipIdx]; omega, ?_⟩
      simp [List.getElem_zipIdx]
    have hzip := halt_z _ hmem
    dsimp only at hzip
    have hb_pos : 0 < seps[i.val].2 := hden _ (List.getElem_mem hi)
    have hev := evalHomogZ_eq_pow_mul_eval hq_ne seps[i.val].1 hb_pos.ne'
    have hs_eq : sFin i = (seps[i.val].1 : ℝ) / (seps[i.val].2 : ℝ) := by
      simp only [sFin]
      rw [getD_eq_getElem_of_lt seps (0, 1) hi]
    have hpow_pos : (0 : ℝ) < (seps[i.val].2 : ℝ) ^ d :=
      pow_pos (Int.cast_pos.mpr hb_pos) d
    rw [hs_eq]
    by_cases hev_par : (q.length - 1 - i.val) % 2 = 0
    · have hzip' : 0 < evalHomogZ q seps[i.val].1 seps[i.val].2 := by
        simpa [d, hev_par] using hzip
      have hQpos : 0 < Q.eval ((seps[i.val].1 : ℝ) / (seps[i.val].2 : ℝ)) := by
        have hposR : (0 : ℝ) < (evalHomogZ q seps[i.val].1 seps[i.val].2 : ℝ) :=
          Int.cast_pos.mpr hzip'
        rw [hev] at hposR
        exact pos_of_mul_pos_right hposR hpow_pos.le
      have hpar_d : (d - i.val) % 2 = 0 := hev_par
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hpar_d
      rw [hk, pow_mul, neg_one_sq, one_pow, one_mul]
      exact hQpos
    · have hzip' : evalHomogZ q seps[i.val].1 seps[i.val].2 < 0 := by
        simpa [d, hev_par] using hzip
      have hQneg : Q.eval ((seps[i.val].1 : ℝ) / (seps[i.val].2 : ℝ)) < 0 := by
        have hnegR : (evalHomogZ q seps[i.val].1 seps[i.val].2 : ℝ) < 0 :=
          Int.cast_lt_zero.mpr hzip'
        rw [hev] at hnegR
        exact neg_of_mul_neg_right hnegR hpow_pos.le
      have hpar_d : (d - i.val) % 2 ≠ 0 := hev_par
      have hodd : Odd (d - i.val) := Nat.not_even_iff_odd.mp (Nat.even_iff.not.mpr hpar_d)
      rw [hodd.neg_one_pow, neg_one_mul]
      linarith
  have halt : ∀ i : Fin d, Q.eval (sFin i.castSucc) * Q.eval (sFin i.succ) < 0 := fun i ↦ by
    have hmul := mul_pos (hsgn i.castSucc) (hsgn i.succ)
    have hexp : d - i.castSucc.val + (d - i.succ.val) = 2 * (d - i.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have hneg : (-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val) = -1 := by
      rw [← pow_add, hexp, pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
    have hid : ((-1 : ℝ) ^ (d - i.castSucc.val) * Q.eval (sFin i.castSucc)) *
        ((-1 : ℝ) ^ (d - i.succ.val) * Q.eval (sFin i.succ)) =
        -(Q.eval (sFin i.castSucc) * Q.eval (sFin i.succ)) := by
      calc _ = ((-1 : ℝ) ^ (d - i.castSucc.val) * (-1 : ℝ) ^ (d - i.succ.val)) *
                (Q.eval (sFin i.castSucc) * Q.eval (sFin i.succ)) := by ring
        _ = -(Q.eval (sFin i.castSucc) * Q.eval (sFin i.succ)) := by rw [hneg, neg_one_mul]
    linarith
  exact ⟨hQ_mon, hd_pos, hQ_deg, by omega, hden, hs_strict, halt⟩

/-- Soundness of `Polynomial.alternatingSignsBool`: when `alternatingSignsBool q seps = true`,
the real realization of `intListToPoly q` is monic of degree `d = q.length - 1 > 0`, splits over
`ℝ` into `d` simple roots, and has a unique root in each open interval `(s_i, s_{i+1})`. -/
theorem splits_and_roots_of_alternatingSignsBool {q : List ℤ} {seps : List (ℤ × ℤ)}
    (hbool : alternatingSignsBool q seps = true) :
    let Q := (intListToPoly q).map (algebraMap ℤ ℝ)
    let d := q.length - 1
    let s : ℕ → ℝ := fun i ↦ ((seps.getD i (0, 1)).1 : ℝ) / ((seps.getD i (0, 1)).2 : ℝ)
    Q.Monic ∧ 0 < d ∧ Q.natDegree = d ∧ Q.Splits ∧ Q.roots.Nodup ∧ Q.roots.card = d ∧
      ∀ i : ℕ, i < d → ∃! r ∈ Q.roots, r ∈ Set.Ioo (s i) (s (i + 1)) := by
  obtain ⟨hQ_mon, hd_pos, hQ_deg, _, _, hs_strict, halt⟩ := alternatingSignsBool_extract hbool
  obtain ⟨hsp, hnodup, hcard, huniq⟩ :=
    splits_and_root_mem_Ioo_of_alternatingSigns hd_pos hQ_deg hs_strict halt
  refine ⟨hQ_mon, hd_pos, hQ_deg, hsp, hnodup, hcard, fun i hi ↦ ?_⟩
  exact huniq ⟨i, hi⟩

/-- Total-positivity and root-counting soundness for `Polynomial.alternatingSignsBool`: when
`alternatingSignsBool q seps = true` and the initial separator numerator is nonnegative,
`intListToPoly q` is totally positive over `ℝ` with `d - 1` roots below `s (d - 1)` and a unique
root in `(s (d - 1), s d)`. -/
theorem roots_of_alternatingSignsBool {q : List ℤ} {seps : List (ℤ × ℤ)}
    (hbool : alternatingSignsBool q seps = true)
    (h0 : 0 ≤ (seps.getD 0 (0, 1)).1) :
    let Q := (intListToPoly q).map (algebraMap ℤ ℝ)
    let d := q.length - 1
    let s : ℕ → ℝ := fun i ↦ ((seps.getD i (0, 1)).1 : ℝ) / ((seps.getD i (0, 1)).2 : ℝ)
    Q.Monic ∧ 0 < d ∧ Q.natDegree = d ∧ Q.IsTotallyPositive ∧
      Q.roots.Nodup ∧ Q.roots.card = d ∧
      (Q.roots.filter (· < s (d - 1))).card = d - 1 ∧
      (Q.roots.filter (s (d - 1) < ·)).card = 1 ∧
      (∀ r ∈ Q.roots, s 0 < r ∧ r < s d) ∧
      (∃! r ∈ Q.roots, s (d - 1) < r ∧ r < s d) := by
  obtain ⟨hQ_mon, hd_pos, hQ_deg, hseps_len, hden, hs_strict, halt⟩ :=
    alternatingSignsBool_extract hbool
  have hs0_nonneg : 0 ≤ ((seps.getD 0 (0, 1)).1 : ℝ) / ((seps.getD 0 (0, 1)).2 : ℝ) := by
    have hi0 : 0 < seps.length := by omega
    have hden0 : 0 < (seps.getD 0 (0, 1)).2 := by
      rw [getD_eq_getElem_of_lt seps (0, 1) hi0]
      exact hden _ (List.getElem_mem hi0)
    exact div_nonneg (by exact_mod_cast h0) (by exact_mod_cast hden0.le)
  obtain ⟨htp, hnodup, hcard, hlt, hgt, hbounds, huniq⟩ :=
    root_split_of_alternatingSigns hd_pos hQ_mon hQ_deg hs_strict halt hs0_nonneg
  exact ⟨hQ_mon, hd_pos, hQ_deg, htp, hnodup, hcard, hlt, hgt, hbounds, huniq⟩

/-- Specialized soundness of `Polynomial.alternatingSignsBool` at `4`: when the penultimate
separator represents `4`, `intListToPoly q` is totally positive over `ℝ` with `d - 1` roots in
`(0, 4)` and a unique root in `(4, s d)`. -/
theorem roots_split_at_four_of_alternatingSignsBool {q : List ℤ} {seps : List (ℤ × ℤ)}
    (hbool : alternatingSignsBool q seps = true)
    (h0 : 0 ≤ (seps.getD 0 (0, 1)).1)
    (h4 : (seps.getD (q.length - 2) (0, 1)).1 =
      4 * (seps.getD (q.length - 2) (0, 1)).2) :
    let Q := (intListToPoly q).map (algebraMap ℤ ℝ)
    let d := q.length - 1
    let R := ((seps.getD d (0, 1)).1 : ℝ) / ((seps.getD d (0, 1)).2 : ℝ)
    Q.IsTotallyPositive ∧ Q.natDegree = d ∧ 0 < d ∧
      (Q.roots.filter (· < 4)).card = d - 1 ∧
      (Q.roots.filter (4 < ·)).card = 1 ∧
      Q.roots.countP (· ∈ Set.Ioo (0 : ℝ) 4) = d - 1 ∧
      Q.roots.countP (4 < ·) = 1 ∧
      (∀ r ∈ Q.roots, 0 < r ∧ r < R) ∧
      (∃! r ∈ Q.roots, 4 < r ∧ r < R) := by
  obtain ⟨_, hd_pos, hQ_deg, hseps_len, hden, _, _⟩ := alternatingSignsBool_extract hbool
  obtain ⟨_, _, _, htp, _, _, hlt, hgt, hbounds, huniq⟩ :=
    roots_of_alternatingSignsBool hbool h0
  dsimp only at hlt hgt hbounds huniq
  have hmid_idx : q.length - 1 - 1 = q.length - 2 := by omega
  have hden0 : 0 < (seps.getD 0 (0, 1)).2 := by
    have hi0 : 0 < seps.length := by omega
    rw [getD_eq_getElem_of_lt seps (0, 1) hi0]; exact hden _ (List.getElem_mem hi0)
  have hden4 : (seps.getD (q.length - 2) (0, 1)).2 ≠ 0 := by
    have hi4 : q.length - 2 < seps.length := by omega
    rw [getD_eq_getElem_of_lt seps (0, 1) hi4]; exact (hden _ (List.getElem_mem hi4)).ne'
  have hs0_nonneg : (0 : ℝ) ≤ ((seps.getD 0 (0, 1)).1 : ℝ) / ((seps.getD 0 (0, 1)).2 : ℝ) :=
    div_nonneg (by exact_mod_cast h0) (by exact_mod_cast hden0.le)
  have hs4_eq : ((seps.getD (q.length - 1 - 1) (0, 1)).1 : ℝ) /
      ((seps.getD (q.length - 1 - 1) (0, 1)).2 : ℝ) = 4 := by
    rw [hmid_idx]
    have h4R : ((seps.getD (q.length - 2) (0, 1)).1 : ℝ) =
        4 * ((seps.getD (q.length - 2) (0, 1)).2 : ℝ) := by exact_mod_cast h4
    have hne : ((seps.getD (q.length - 2) (0, 1)).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hden4
    rw [h4R, mul_div_cancel_right₀ 4 hne]
  simp_rw [hs4_eq] at hlt hgt huniq
  refine ⟨htp, hQ_deg, hd_pos, hlt, hgt, ?_, ?_, fun r hr ↦ ?_, huniq⟩
  · rw [htp.countP_Ioo_zero_four_eq, hlt]
  · rw [Multiset.countP_eq_card_filter, hgt]
  · exact ⟨lt_of_le_of_lt hs0_nonneg (hbounds r hr).1, (hbounds r hr).2⟩

/-- Concrete `decide` witness: $X^2 - 3 X + 1 \in \mathbb{R}[X]$ is totally positive. -/
theorem isTotallyPositive_X_sq_sub_three_mul_X_add_one :
    (X ^ 2 - 3 * X + 1 : ℝ[X]).IsTotallyPositive := by
  have hdec : alternatingSignsBool [1, -3, 1] [(0, 1), (1, 1), (3, 1)] = true := by decide
  have htp := (roots_of_alternatingSignsBool hdec (by decide)).2.2.2.1
  convert htp using 1
  simp only [intListToPoly_cons, intListToPoly_nil, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_zero]
  simp only [map_neg, map_one, map_ofNat]
  ring

/-- Concrete `decide` witness: $X^2 - 5 X + 1 \in \mathbb{R}[X]$ is totally positive with one root
in $(0, 4)$ and one root in $(4, 5)$. -/
theorem isTotallyPositive_X_sq_sub_five_mul_X_add_one_split_at_four :
    let Q : ℝ[X] := X ^ 2 - 5 * X + 1
    Q.IsTotallyPositive ∧ (Q.roots.filter (· < 4)).card = 1 ∧
      (Q.roots.filter (4 < ·)).card = 1 := by
  have hdec : alternatingSignsBool [1, -5, 1] [(0, 1), (4, 1), (5, 1)] = true := by decide
  obtain ⟨htp, _, _, hlt, hgt, _⟩ :=
    roots_split_at_four_of_alternatingSignsBool hdec (by decide) (by decide)
  have heq : (intListToPoly [1, -5, 1]).map (algebraMap ℤ ℝ) = X ^ 2 - 5 * X + 1 := by
    simp only [intListToPoly_cons, intListToPoly_nil, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_zero]
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [heq] at htp hlt hgt
  exact ⟨htp, hlt, hgt⟩

end HomogenizedCheckerSoundness

section SmythFlammangAux

/-- Smyth–Flammang logarithmic auxiliary function
$f(x) = x - \sum_{j < k} c_j \log |P_j(x)|$. -/
noncomputable def auxLogFun {k : ℕ} (P : Fin k → ℤ[X]) (c : Fin k → ℝ) (x : ℝ) : ℝ :=
  x - ∑ j : Fin k, c j * Real.log |aeval x (P j)|

/-- Unapplied definitional equality for `Polynomial.auxLogFun`. -/
theorem auxLogFun_def {k : ℕ} (P : Fin k → ℤ[X]) (c : Fin k → ℝ) :
    auxLogFun P c = fun x ↦ x - ∑ j : Fin k, c j * Real.log |aeval x (P j)| := by
  rfl

/-- Evaluation formula for `Polynomial.auxLogFun`. -/
@[simp, grind =]
theorem auxLogFun_apply {k : ℕ} (P : Fin k → ℤ[X]) (c : Fin k → ℝ) (x : ℝ) :
    auxLogFun P c x = x - ∑ j : Fin k, c j * Real.log |aeval x (P j)| := by
  rfl

/-- Over any field $K$ of characteristic zero, if $Q \in \mathbb{Z}[X]$ is irreducible over
$\mathbb{Q}$ and $P \in \mathbb{Z}[X]$ is nonzero of degree strictly smaller than $\deg Q$, then
$P$ does not vanish at any root $z \in K$ of $Q$. -/
theorem aeval_ne_zero_of_irreducible_of_natDegree_lt {K : Type*} [Field K] [CharZero K]
    {P Q : ℤ[X]} (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP0 : P ≠ 0) (hPdeg : P.natDegree < Q.natDegree) {z : K} (hz : aeval z Q = 0) :
    aeval z P ≠ 0 := by
  set φ : ℤ →+* ℚ := Int.castRingHom ℚ
  let PQ : ℚ[X] := P.map φ
  let QQ : ℚ[X] := Q.map φ
  have hinj : Function.Injective φ := Int.cast_injective
  have hPQ0 : PQ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP0
  have hPQdeg : PQ.natDegree < QQ.natDegree := by
    simpa [PQ, QQ, natDegree_map_eq_of_injective hinj] using hPdeg
  have halg : algebraMap ℤ K = (algebraMap ℚ K).comp φ := RingHom.ext_int _ _
  have hPQ_z : aeval z PQ = aeval z P := by
    change aeval z (P.map φ) = aeval z P
    rw [aeval_def, eval₂_map, ← halg]; rfl
  have hQQ_z : aeval z QQ = aeval z Q := by
    change aeval z (Q.map φ) = aeval z Q
    rw [aeval_def, eval₂_map, ← halg]; rfl
  intro hPz
  have hdvd : QQ ∣ PQ := (hQ_irr.dvd_iff_aeval_eq_zero (hQQ_z.trans hz)).mp (hPQ_z.trans hPz)
  have hle := natDegree_le_of_dvd hdvd hPQ0
  omega

/-- Nonvanishing of integer resultants: if $Q \in \mathbb{Z}[X]$ is irreducible over $\mathbb{Q}$
and $P \in \mathbb{Z}[X]$ is nonzero with $\deg P < \deg Q$, then `P.resultant Q ≠ 0`. -/
theorem resultant_ne_zero_of_irreducible_of_natDegree_lt {P Q : ℤ[X]}
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP0 : P ≠ 0) (hPdeg : P.natDegree < Q.natDegree) : P.resultant Q ≠ 0 := by
  set φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hinj : Function.Injective φ := Int.cast_injective
  have hres_eq : (P.map φ).resultant (Q.map φ) = φ (P.resultant Q) :=
    resultant_map_of_natDegree_eq φ (natDegree_map_eq_of_injective hinj P)
      (natDegree_map_eq_of_injective hinj Q)
  intro hres0
  have hresQ0 : (P.map φ).resultant (Q.map φ) = 0 := by rw [hres_eq, hres0, map_zero]
  have hPQ0 : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hP0
  obtain ⟨α, hPα, hQα⟩ :=
    (resultant_eq_zero_iff_exists_aeval_eq_zero (Or.inl hPQ0)).mp hresQ0
  have halg : algebraMap ℤ (AlgebraicClosure ℚ) = (algebraMap ℚ (AlgebraicClosure ℚ)).comp φ :=
    RingHom.ext_int _ _
  have hP_int : aeval α P = 0 := by rw [aeval_def, halg, ← eval₂_map]; exact hPα
  have hQ_int : aeval α Q = 0 := by rw [aeval_def, halg, ← eval₂_map]; exact hQα
  exact aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr hP0 hPdeg hQ_int hP_int

/-- Lower bound `1 ≤ |(P.resultant Q : ℝ)|` when $Q \in \mathbb{Z}[X]$ is $\mathbb{Q}$-irreducible
and $P \ne 0$ satisfies $\deg P < \deg Q$. -/
theorem one_le_abs_resultant_of_irreducible_of_natDegree_lt {P Q : ℤ[X]}
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP0 : P ≠ 0) (hPdeg : P.natDegree < Q.natDegree) : 1 ≤ |(P.resultant Q : ℝ)| := by
  have hne := resultant_ne_zero_of_irreducible_of_natDegree_lt hQ_irr hP0 hPdeg
  exact_mod_cast Int.one_le_abs hne

/-- Nonnegativity of the logarithmic root-product sum
$\sum_{Q(r) = 0} \log |P(r)| \ge 0$ via the complex Poisson resultant formula. -/
theorem sum_log_abs_aeval_nonneg_of_isTotallyPositive {P Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP0 : P ≠ 0) (hPdeg : P.natDegree < Q.natDegree) :
    0 ≤ ((Q.map (algebraMap ℤ ℝ)).roots.map fun r ↦ Real.log |aeval r P|).sum := by
  let QR : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have h1le := one_le_abs_resultant_of_irreducible_of_natDegree_lt hQ_irr hP0 hPdeg
  have hpois := abs_resultant_int_eq_prod_norm_eval (f := P) hQ_mon
  have hQC_eq : Q.map (Int.castRingHom ℂ) = QR.map (algebraMap ℝ ℂ) := by
    change Q.map (Int.castRingHom ℂ) = (Q.map (algebraMap ℤ ℝ)).map (algebraMap ℝ ℂ)
    rw [Polynomial.map_map]
    exact congrArg (Q.map ·) (RingHom.ext_int _ _)
  have hroots_map : (QR.map (algebraMap ℝ ℂ)).roots = QR.roots.map (algebraMap ℝ ℂ) :=
    hQ_tp.splits.roots_map_of_injective (algebraMap ℝ ℂ).injective
  have hprod_eq : |(P.resultant Q : ℝ)| = (QR.roots.map fun r ↦ |aeval r P|).prod := by
    rw [hpois, hQC_eq, hroots_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    change ‖(P.map (Int.castRingHom ℂ)).eval (algebraMap ℝ ℂ r)‖ = |aeval r P|
    have hP_eval : (P.map (Int.castRingHom ℂ)).eval (algebraMap ℝ ℂ r) =
        ((aeval r P : ℝ) : ℂ) := by
      have hcast : Int.castRingHom ℂ = algebraMap ℤ ℂ := RingHom.ext_int _ _
      have hcomp : algebraMap ℤ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) :=
        RingHom.ext_int _ _
      rw [hcast, eval_map, hcomp, aeval_def, ← hom_eval₂]; rfl
    rw [hP_eval, Complex.norm_real, Real.norm_eq_abs]
  have hlog_eq : Real.log |(P.resultant Q : ℝ)| =
      (QR.roots.map fun r ↦ Real.log |aeval r P|).sum := by
    rw [hprod_eq, Real.log_multiset_prod, Multiset.map_map]
    · rfl
    · intro x hx
      rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
      have hr_rt : aeval r Q = 0 := by
        rw [aeval_def, ← eval_map]; exact (mem_roots hQ_tp.ne_zero).mp hr
      exact abs_ne_zero.mpr (aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr hP0 hPdeg hr_rt)
  rw [← hlog_eq]
  exact Real.log_nonneg h1le

/-- **Smyth–Flammang trace-sum inequality**: for a monic $\mathbb{Q}$-irreducible integer
polynomial $Q$ of degree $d$ whose real realization is totally positive, and nonzero integer
polynomials $P_j$ of degree $< d$ with weights $c_j \ge 0$,
$\sum_{Q(r) = 0} f(r) \le -Q_{d - 1}$. -/
theorem sum_auxLogFun_le_trace {k d : ℕ} {P : Fin k → ℤ[X]} {c : Fin k → ℝ} {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP : ∀ j, P j ≠ 0 ∧ (P j).natDegree < d)
    (hc : ∀ j, 0 ≤ c j) :
    ((Q.map (algebraMap ℤ ℝ)).roots.map (auxLogFun P c)).sum ≤ -(Q.coeff (d - 1) : ℝ) := by
  let QR : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hd_pos : 1 ≤ d := by
    have h := hQ_tp.natDegree_pos
    change 0 < QR.natDegree at h
    rw [hQ_mon.natDegree_map, hQ_deg] at h
    exact h
  have hsum_roots : QR.roots.sum = -(Q.coeff (d - 1) : ℝ) := by
    have hpow := cast_newtonPowerSum_eq_sum_roots_map (K := ℝ) hQ_tp.splits hQ_mon hQ_deg 1
    simp only [pow_one, Multiset.map_id'] at hpow
    rw [← hpow, newtonPowerSum_one Q hd_pos, Int.cast_neg]
  have hsplit_sum : (QR.roots.map (auxLogFun P c)).sum =
      QR.roots.sum - ∑ j : Fin k, c j * (QR.roots.map fun r ↦ Real.log |aeval r (P j)|).sum := by
    have hfun : (QR.roots.map (auxLogFun P c)) =
        QR.roots.map fun r ↦ r - ∑ j : Fin k, c j * Real.log |aeval r (P j)| :=
      Multiset.map_congr rfl fun r _ ↦ auxLogFun_apply P c r
    rw [hfun]
    induction QR.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      have hdist : ∑ j : Fin k, c j * (Real.log |aeval a (P j)| +
          (s.map fun r ↦ Real.log |aeval r (P j)|).sum) =
          (∑ j : Fin k, c j * Real.log |aeval a (P j)|) +
            ∑ j : Fin k, c j * (s.map fun r ↦ Real.log |aeval r (P j)|).sum := by
        simp only [mul_add, Finset.sum_add_distrib]
      linarith
  have hlog_nonneg : 0 ≤ ∑ j : Fin k, c j * (QR.roots.map fun r ↦ Real.log |aeval r (P j)|).sum :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j)
      (sum_log_abs_aeval_nonneg_of_isTotallyPositive hQ_mon hQ_tp hQ_irr (hP j).1
        (hQ_deg.symm ▸ (hP j).2))
  linarith

/-- **General Smyth–Flammang root upper bound**: under the hypotheses of `sum_auxLogFun_le_trace`,
if $m \le f(x)$ on $(0, \infty) \setminus \bigcup_j Z(P_j)$ and
$T < (d - 1) m + f(x)$ for $x \ge B$ away from $\bigcup_j Z(P_j)$, and $-Q_{d-1} \le T$, then
every root $r$ of $Q$ satisfies $0 < r < B$. -/
theorem auxLogFun_root_upper_bound {k d : ℕ} {P : Fin k → ℤ[X]} {c : Fin k → ℝ} {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hP : ∀ j, P j ≠ 0 ∧ (P j).natDegree < d)
    (hc : ∀ j, 0 ≤ c j) {m T B : ℝ}
    (hm : ∀ x > 0, (∀ j, aeval x (P j) ≠ 0) → m ≤ auxLogFun P c x)
    (hB : ∀ x ≥ B, (∀ j, aeval x (P j) ≠ 0) → T < ((d : ℝ) - 1) * m + auxLogFun P c x)
    (hT : -(Q.coeff (d - 1) : ℝ) ≤ T) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < B := by
  intro r hr
  refine ⟨hQ_tp.pos_of_mem_roots hr, ?_⟩
  by_contra hge
  push Not at hge
  let QR : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hne_root : ∀ x ∈ QR.roots, ∀ j : Fin k, aeval x (P j) ≠ 0 := fun x hx j ↦
    aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr (hP j).1 (hQ_deg.symm ▸ (hP j).2)
      (by rw [aeval_def, ← eval_map]; exact (mem_roots hQ_tp.ne_zero).mp hx)
  have hsum_le := (sum_auxLogFun_le_trace hQ_mon hQ_deg hQ_tp hQ_irr hP hc).trans hT
  have hd_pos : 1 ≤ d := by
    have h := hQ_tp.natDegree_pos; rw [hQ_mon.natDegree_map, hQ_deg] at h; exact h
  have herase_card : (QR.roots.erase r).card = d - 1 := by
    rw [Multiset.card_erase_of_mem hr, hQ_tp.card_roots_eq, hQ_mon.natDegree_map, hQ_deg,
      Nat.pred_eq_sub_one]
  have herase_lb : ((d : ℝ) - 1) * m ≤ ((QR.roots.erase r).map (auxLogFun P c)).sum := by
    have hcard_cast : ((QR.roots.erase r).map (auxLogFun P c)).card = d - 1 := by
      rw [Multiset.card_map, herase_card]
    have hcast_r : (((QR.roots.erase r).map (auxLogFun P c)).card : ℝ) = (d : ℝ) - 1 := by
      rw [hcard_cast, Nat.cast_sub hd_pos, Nat.cast_one]
    rw [← hcast_r, ← nsmul_eq_mul]
    exact Multiset.card_nsmul_le_sum fun y hy ↦ by
      rcases Multiset.mem_map.mp hy with ⟨s, hs, rfl⟩
      have hs_mem := Multiset.mem_of_mem_erase hs
      exact hm s (hQ_tp.pos_of_mem_roots hs_mem) (hne_root s hs_mem)
  have hdecomp : (QR.roots.map (auxLogFun P c)).sum =
      auxLogFun P c r + ((QR.roots.erase r).map (auxLogFun P c)).sum := by
    conv_lhs => rw [← Multiset.cons_erase hr, Multiset.map_cons, Multiset.sum_cons]
  have hr_gt := hB r hge (hne_root r hr)
  linarith

/-- Unconditional strict lower bound for Smyth's two-polynomial auxiliary function
$f(x) = x - \frac{4}{5}\log|x| - \frac{1}{2}\log|x - 1| > \frac{5}{4}$ on
$(0, \infty) \setminus \{1\}$. -/
theorem smythTwoPoly_strict_lower_bound :
    ∀ x > 0, x ≠ 1 →
      (5 / 4 : ℝ) < auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] x := by
  intro x hx hne1
  have hval : auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] x =
      x - (4 / 5 : ℝ) * Real.log |x| - (1 / 2 : ℝ) * Real.log |x - 1| := by
    simp [auxLogFun_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_eq_add_neg]
    ring
  rw [hval]
  rcases lt_or_gt_of_ne hne1 with hx1 | hx1
  · have h1x : 0 < 1 - x := sub_pos.mpr hx1
    rw [abs_of_pos hx, abs_of_neg (sub_neg.mpr hx1), neg_sub]
    have hlog1 : Real.log x - Real.log (3 / 7 : ℝ) ≤ (7 / 3 : ℝ) * x - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 3 / 7))
      rw [Real.log_div hx.ne' (by norm_num)] at h
      linarith
    have hlog2 : Real.log (1 - x) - Real.log (4 / 7 : ℝ) ≤ (7 / 4 : ℝ) * (1 - x) - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos h1x (by norm_num : (0 : ℝ) < 4 / 7))
      rw [Real.log_div h1x.ne' (by norm_num)] at h
      linarith
    have hlb1 : (4 / 5 : ℝ) ≤ -Real.log (3 / 7 : ℝ) := by
      have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3)
      have h13 : (1 : ℝ) + 4 / 3 = (3 / 7 : ℝ)⁻¹ := by norm_num
      rw [h13, Real.log_inv] at h
      linarith
    have hlb2 : (6 / 11 : ℝ) ≤ -Real.log (4 / 7 : ℝ) := by
      have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h14 : (1 : ℝ) + 3 / 4 = (4 / 7 : ℝ)⁻¹ := by norm_num
      rw [h14, Real.log_inv] at h
      linarith
    linarith
  · have hx1_pos : 0 < x - 1 := sub_pos.mpr hx1
    rw [abs_of_pos hx, abs_of_pos hx1_pos]
    have hlog1 : Real.log x - Real.log (15 / 8 : ℝ) ≤ (8 / 15 : ℝ) * x - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 15 / 8))
      rw [Real.log_div hx.ne' (by norm_num)] at h
      linarith
    have hlog2 : Real.log (x - 1) - Real.log (7 / 8 : ℝ) ≤ (8 / 7 : ℝ) * (x - 1) - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx1_pos (by norm_num : (0 : ℝ) < 7 / 8))
      rw [Real.log_div hx1_pos.ne' (by norm_num)] at h
      linarith
    have hub1 : Real.log (15 / 8 : ℝ) ≤ (3 / 4 : ℝ) := by
      have hprod : (15 / 8 : ℝ) = (3 / 2 : ℝ) * (5 / 4 : ℝ) := by norm_num
      have h32 : Real.log (3 / 2 : ℝ) ≤ 1 / 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      have h54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      rw [hprod, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hub2 : Real.log (7 / 8 : ℝ) ≤ -(1 / 8 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]
    linarith

/-- Unconditional lower bound for Smyth's two-polynomial auxiliary function:
$\frac{5}{4} \le x - \frac{4}{5}\log|x| - \frac{1}{2}\log|x - 1|$ on
$(0, \infty) \setminus \{1\}$. -/
theorem smythTwoPoly_lower_bound :
    ∀ x > 0, x ≠ 1 →
      (5 / 4 : ℝ) ≤ auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] x :=
  fun x hx hne1 ↦ (smythTwoPoly_strict_lower_bound x hx hne1).le

/-- Linear growth lower bound for Smyth's two-polynomial auxiliary function:
$\frac{7}{20} x < x - \frac{4}{5}\log|x| - \frac{1}{2}\log|x - 1|$ for all $x > 0$, $x \ne 1$. -/
theorem smythTwoPoly_linear_lower_bound :
    ∀ x > 0, x ≠ 1 →
      (7 / 20 : ℝ) * x < auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] x := by
  intro x hx hne1
  rcases lt_or_gt_of_ne hne1 with hx1 | hx1
  · have hs := smythTwoPoly_strict_lower_bound x hx hne1
    linarith
  · have hval : auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] x =
        x - (4 / 5 : ℝ) * Real.log x - (1 / 2 : ℝ) * Real.log (x - 1) := by
      simp [auxLogFun_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_eq_add_neg]
      ring
    rw [hval]
    have hlog_sub : Real.log (x - 1) ≤ Real.log x :=
      Real.log_le_log (sub_pos.mpr hx1) (by linarith)
    have hlog_x : Real.log x ≤ x / 2 - 1 + Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hx (by norm_num : (0 : ℝ) < 2))
      rw [Real.log_div hx.ne' (by norm_num)] at h
      linarith
    have hlog2 : Real.log 2 ≤ (5 / 6 : ℝ) := by
      have h2 : (2 : ℝ) = (4 / 3 : ℝ) * (3 / 2 : ℝ) := by norm_num
      have h43 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [h2, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith

private lemma smythTwoPoly_root_aux_bound {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {T : ℝ} (hT : -(Q.coeff (d - 1) : ℝ) ≤ T) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots,
      0 < r ∧ r ≠ 1 ∧ auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] r < T - ((d : ℝ) - 1) * (5 / 4) := by
  let P : Fin 2 → ℤ[X] := ![X, X - 1]
  let c : Fin 2 → ℝ := ![4 / 5, 1 / 2]
  have hP : ∀ j : Fin 2, P j ≠ 0 ∧ (P j).natDegree < d := fun j ↦ by
    fin_cases j
    · exact ⟨X_ne_zero, by simp [P]; omega⟩
    · refine ⟨X_sub_C_ne_zero 1, ?_⟩
      simpa [P] using lt_of_eq_of_lt (natDegree_X_sub_C (1 : ℤ)) (by omega)
  have hc : ∀ j : Fin 2, 0 ≤ c j := fun j ↦ by fin_cases j <;> norm_num [c]
  let QR : ℝ[X] := Q.map (algebraMap ℤ ℝ)
  have hsum_le := (sum_auxLogFun_le_trace hQ_mon hQ_deg hQ_tp hQ_irr hP hc).trans hT
  intro r hr
  have hr_pos : 0 < r := hQ_tp.pos_of_mem_roots hr
  have hr_ne1 : r ≠ 1 := by
    have hrt : aeval r Q = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hQ_tp.ne_zero).mp hr
    have hne := aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr (hP 1).1
      (hQ_deg.symm ▸ (hP 1).2) hrt
    intro h1; apply hne; simp [P, h1]
  have herase_card : (QR.roots.erase r).card = d - 1 := by
    rw [Multiset.card_erase_of_mem hr, hQ_tp.card_roots_eq, hQ_mon.natDegree_map, hQ_deg,
      Nat.pred_eq_sub_one]
  have herase_pos : 0 < (QR.roots.erase r).card := by omega
  obtain ⟨s₀, hs₀⟩ := Multiset.card_pos_iff_exists_mem.mp herase_pos
  have hs₀_ne1 : s₀ ≠ 1 := by
    have hs₀_mem := Multiset.mem_of_mem_erase hs₀
    have hrt : aeval s₀ Q = 0 := by
      rw [aeval_def, ← eval_map]; exact (mem_roots hQ_tp.ne_zero).mp hs₀_mem
    have hne := aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr (hP 1).1
      (hQ_deg.symm ▸ (hP 1).2) hrt
    intro h1; apply hne; simp [P, h1]
  have hlt_s₀ : (5 / 4 : ℝ) < auxLogFun P c s₀ :=
    smythTwoPoly_strict_lower_bound s₀ (hQ_tp.pos_of_mem_roots (Multiset.mem_of_mem_erase hs₀))
      hs₀_ne1
  have herase_strict :
      ((d : ℝ) - 1) * (5 / 4) < ((QR.roots.erase r).map (auxLogFun P c)).sum := by
    let t := (QR.roots.erase r).erase s₀
    have ht_card : t.card = d - 2 := by
      rw [Multiset.card_erase_of_mem hs₀, herase_card, Nat.pred_eq_sub_one]
      omega
    have ht_lb : ((d : ℝ) - 2) * (5 / 4) ≤ (t.map (auxLogFun P c)).sum := by
      have hcard_map : (t.map (auxLogFun P c)).card = d - 2 := by rw [Multiset.card_map, ht_card]
      have hcard_cast : ((t.map (auxLogFun P c)).card : ℝ) = (d : ℝ) - 2 := by
        rw [hcard_map, Nat.cast_sub hd]; norm_num
      rw [← hcard_cast, ← nsmul_eq_mul]
      exact Multiset.card_nsmul_le_sum fun y hy ↦ by
        rcases Multiset.mem_map.mp hy with ⟨u, hu, rfl⟩
        have hu_mem := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hu)
        have hu_rt : aeval u Q = 0 := by
          rw [aeval_def, ← eval_map]; exact (mem_roots hQ_tp.ne_zero).mp hu_mem
        have hu_ne1 : u ≠ 1 := by
          have hne := aeval_ne_zero_of_irreducible_of_natDegree_lt hQ_irr (hP 1).1
            (hQ_deg.symm ▸ (hP 1).2) hu_rt
          intro h1; apply hne; simp [P, h1]
        exact smythTwoPoly_lower_bound u (hQ_tp.pos_of_mem_roots hu_mem) hu_ne1
    have hdecomp_s₀ : ((QR.roots.erase r).map (auxLogFun P c)).sum =
        auxLogFun P c s₀ + (t.map (auxLogFun P c)).sum := by
      conv_lhs => rw [← Multiset.cons_erase hs₀]
      simp [t, Multiset.map_cons, Multiset.sum_cons]
    linarith
  have hdecomp : (QR.roots.map (auxLogFun P c)).sum =
      auxLogFun P c r + ((QR.roots.erase r).map (auxLogFun P c)).sum := by
    conv_lhs => rw [← Multiset.cons_erase hr, Multiset.map_cons, Multiset.sum_cons]
  exact ⟨hr_pos, hr_ne1, by linarith⟩

/-- Explicit unconditional linear root upper bound from Smyth's two-polynomial auxiliary function:
for a monic $\mathbb{Q}$-irreducible totally positive polynomial $Q \in \mathbb{Z}[X]$ of degree
$d \ge 2$ and trace $-Q_{d-1} \le T$, every root $r$ satisfies
$0 < r < \frac{20}{7}\bigl(T - \frac{5}{4}(d - 1)\bigr)$. -/
theorem auxLogFun_twoPoly_root_upper_bound {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {T : ℝ} (hT : -(Q.coeff (d - 1) : ℝ) ≤ T) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots,
      0 < r ∧ r < (20 / 7 : ℝ) * (T - ((d : ℝ) - 1) * (5 / 4)) := by
  intro r hr
  obtain ⟨hr_pos, hr_ne1, haux⟩ :=
    smythTwoPoly_root_aux_bound hd hQ_mon hQ_deg hQ_tp hQ_irr hT r hr
  have hlin := smythTwoPoly_linear_lower_bound r hr_pos hr_ne1
  exact ⟨hr_pos, by linarith⟩

/-- Explicit unconditional logarithmic root upper bound from Smyth's two-polynomial auxiliary
function: under the hypotheses of `auxLogFun_twoPoly_root_upper_bound`, every root $r$ satisfies
$0 < r < T - \frac{5}{4}(d - 1) + \frac{4}{5}\log r + \frac{1}{2}\log |r - 1|$. -/
theorem auxLogFun_twoPoly_root_log_bound {d : ℕ} (hd : 2 ≤ d) {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    {T : ℝ} (hT : -(Q.coeff (d - 1) : ℝ) ≤ T) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots,
      0 < r ∧ r < T - ((d : ℝ) - 1) * (5 / 4) +
        (4 / 5 : ℝ) * Real.log r + (1 / 2 : ℝ) * Real.log |r - 1| := by
  intro r hr
  obtain ⟨hr_pos, _, haux⟩ := smythTwoPoly_root_aux_bound hd hQ_mon hQ_deg hQ_tp hQ_irr hT r hr
  have hval : auxLogFun ![X, X - 1] ![4 / 5, 1 / 2] r =
      r - (4 / 5 : ℝ) * Real.log r - (1 / 2 : ℝ) * Real.log |r - 1| := by
    simp [auxLogFun_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_eq_add_neg]
    ring
  rw [hval] at haux
  exact ⟨hr_pos, by linarith⟩

/-- **Flammang auxiliary-function hypothesis**: existence of an integer polynomial tuple
$P_0, \dots, P_{k-1} \in \mathbb{Z}[X]$ ($k > 0$, $P_j \ne 0$, $\deg P_j < d$) and nonnegative
real weights $c_j \ge 0$ such that the auxiliary function `Polynomial.auxLogFun P c` is bounded
below by $m$ on $(0, \infty) \setminus \bigcup_j Z(P_j)$ and satisfies
$T < (d - 1) m + \mathrm{auxLogFun}(P, c, x)$ for all $x \ge B$ away from $\bigcup_j Z(P_j)$.

Used to formulate conditional root bounds from V. Flammang,
*"Une nouvelle minoration pour la trace absolue des entiers algébriques totalement positifs"*,
Note (2016), `hal-01346165`. -/
def FlammangAuxFunctionHypothesis (d : ℕ) (T B : ℝ) : Prop :=
  ∃ (k : ℕ) (P : Fin k → ℤ[X]) (c : Fin k → ℝ) (m : ℝ),
    0 < k ∧
    (∀ j : Fin k, P j ≠ 0 ∧ (P j).natDegree < d) ∧
    (∀ j : Fin k, 0 ≤ c j) ∧
    (∀ x > 0, (∀ j : Fin k, aeval x (P j) ≠ 0) → m ≤ auxLogFun P c x) ∧
    (∀ x ≥ B, (∀ j : Fin k, aeval x (P j) ≠ 0) → T < ((d : ℝ) - 1) * m + auxLogFun P c x)

/-- Definitional unfolding of `Polynomial.FlammangAuxFunctionHypothesis`. -/
theorem flammangAuxFunctionHypothesis_def (d : ℕ) (T B : ℝ) :
    FlammangAuxFunctionHypothesis d T B =
      (∃ (k : ℕ) (P : Fin k → ℤ[X]) (c : Fin k → ℝ) (m : ℝ),
        0 < k ∧
        (∀ j : Fin k, P j ≠ 0 ∧ (P j).natDegree < d) ∧
        (∀ j : Fin k, 0 ≤ c j) ∧
        (∀ x > 0, (∀ j : Fin k, aeval x (P j) ≠ 0) → m ≤ auxLogFun P c x) ∧
        (∀ x ≥ B, (∀ j : Fin k, aeval x (P j) ≠ 0) →
          T < ((d : ℝ) - 1) * m + auxLogFun P c x)) := by
  rfl

/-- Characterization equivalence for `Polynomial.FlammangAuxFunctionHypothesis`. -/
@[simp, grind =]
theorem flammangAuxFunctionHypothesis_iff (d : ℕ) (T B : ℝ) :
    FlammangAuxFunctionHypothesis d T B ↔
      ∃ (k : ℕ) (P : Fin k → ℤ[X]) (c : Fin k → ℝ) (m : ℝ),
        0 < k ∧
        (∀ j : Fin k, P j ≠ 0 ∧ (P j).natDegree < d) ∧
        (∀ j : Fin k, 0 ≤ c j) ∧
        (∀ x > 0, (∀ j : Fin k, aeval x (P j) ≠ 0) → m ≤ auxLogFun P c x) ∧
        (∀ x ≥ B, (∀ j : Fin k, aeval x (P j) ≠ 0) →
          T < ((d : ℝ) - 1) * m + auxLogFun P c x) := by
  rfl

/-- Unconditional non-vacuity witness for `Polynomial.FlammangAuxFunctionHypothesis`: for any
degree $d \ge 2$ and trace threshold $T \in \mathbb{R}$, Smyth's two-polynomial auxiliary function
witnesses `FlammangAuxFunctionHypothesis d T (max 1 ((20 / 7) * (T - (d - 1) * (5 / 4))))`. -/
theorem flammangAuxFunctionHypothesis_twoPoly {d : ℕ} (hd : 2 ≤ d) (T : ℝ) :
    FlammangAuxFunctionHypothesis d T (max 1 ((20 / 7 : ℝ) * (T - ((d : ℝ) - 1) * (5 / 4)))) := by
  refine ⟨2, ![X, X - 1], ![4 / 5, 1 / 2], 5 / 4, by decide, fun j ↦ ?_, fun j ↦ ?_,
    fun x hx hne ↦ ?_, fun x hx hne ↦ ?_⟩
  · fin_cases j
    · exact ⟨X_ne_zero, by simp; omega⟩
    · exact ⟨X_sub_C_ne_zero 1,
        by simpa using lt_of_eq_of_lt (natDegree_X_sub_C (1 : ℤ)) (by omega)⟩
  · fin_cases j <;> norm_num
  · have hx1 : x ≠ 1 := fun h1 ↦ hne 1 (by simp [h1])
    exact smythTwoPoly_lower_bound x hx hx1
  · have hx1_ge : 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1_ge
    have hx_ne1 : x ≠ 1 := fun h1 ↦ hne 1 (by simp [h1])
    have hxB : (20 / 7 : ℝ) * (T - ((d : ℝ) - 1) * (5 / 4)) ≤ x :=
      le_trans (le_max_right _ _) hx
    have hlin := smythTwoPoly_linear_lower_bound x hx_pos hx_ne1
    linarith

/-- Root upper bound from `Polynomial.FlammangAuxFunctionHypothesis`: if $Q \in \mathbb{Z}[X]$
is monic, $\mathbb{Q}$-irreducible, degree $d$, totally positive, and has trace $-Q_{d-1} \le T$,
then `FlammangAuxFunctionHypothesis d T B` implies every root of $Q$ lies in $(0, B)$. -/
theorem isTotallyPositive_roots_lt_of_flammang {d : ℕ} {T B : ℝ}
    (hF : FlammangAuxFunctionHypothesis d T B) {Q : ℤ[X]}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = d)
    (hQ_tp : (Q.map (algebraMap ℤ ℝ)).IsTotallyPositive)
    (hQ_irr : Irreducible (Q.map (Int.castRingHom ℚ)))
    (hT : -(Q.coeff (d - 1) : ℝ) ≤ T) :
    ∀ r ∈ (Q.map (algebraMap ℤ ℝ)).roots, 0 < r ∧ r < B := by
  obtain ⟨k, P, c, m, _, hP, hc, hm, hB⟩ := (flammangAuxFunctionHypothesis_iff d T B).mp hF
  exact auxLogFun_root_upper_bound hQ_mon hQ_deg hQ_tp hQ_irr hP hc hm hB hT

end SmythFlammangAux

end Polynomial

end
