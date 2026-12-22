module

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Marginal-Bounded Random Subset Inequalities for Submodular Functions

This module develops Buchbinder–Feldman–Naor–Schwartz affine lower bounds on the expected value of a
(not necessarily monotone) submodular set function under an arbitrarily correlated random-subset
distribution via the Lovász extension and Jensen's inequality:

* **Telescoping level-set representation and hypercube lower bounds**: over any linearly ordered
  commutative ring `K`, `lovaszExtension_add_empty_eq_sum_chainPrefix` expresses
  `lovaszExtension f x + f ∅` as a nonincreasing convex combination of `f ∅`, interior prefix
  values, and `f Finset.univ`, yielding the two-sided bound
  `one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty` alongside the one-sided bounds
  `one_sub_mul_empty_le_lovaszExtension_add_empty` (requiring neither `q ≤ 1` nor submodularity) and
  `mul_univ_le_lovaszExtension_add_empty` (requiring neither `0 ≤ p` nor submodularity).
* **Inclusion marginal vectors and `PMF` bridges**: `ProbabilityTheory.setMarginal` and
  `PMF.setMarginal` record elementwise inclusion probabilities `∑ S with e ∈ S, μ S`, with standard
  unit-interval bounds (`ProbabilityTheory.IsProbDist.setMarginal_nonneg`,
  `ProbabilityTheory.IsProbDist.setMarginal_le_one`) and pushforward characterization via
  `PMF.toReal_map_mem_true`.
* **Lovász–Jensen inequality and BFNS random-subset bounds**: for any (possibly signed) submodular
  `f : Finset E → ℝ`, `TauCeti.IsSubmodular.lovaszExtension_setMarginal_add_empty_le_sum` lower
  bounds `∑ S, μ S * f S` by `lovaszExtension f (setMarginal μ) + f ∅`, yielding two-sided,
  upper-marginal, lower-marginal, and union-shifted (`TauCeti.IsSubmodular.union_left`,
  `TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union_of_notMem`,
  `TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union`) expectation inequalities for both
  `ProbabilityTheory.IsProbDist` and `PMF (Finset E)`.
* **Tightness and hypothesis-sharpness witnesses**: explicit `Fin 2` witnesses demonstrating exact
  equality under a correlated non-product distribution on a strictly decreasing nonnegative
  submodular function, together with counterexamples when either submodularity or global
  nonnegativity is dropped.

## Main declarations

* `lovaszExtension_add_empty_eq_sum_chainPrefix`,
  `one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty`,
  `one_sub_mul_empty_le_lovaszExtension_add_empty`, `mul_univ_le_lovaszExtension_add_empty`.
* `ProbabilityTheory.setMarginal`, `PMF.setMarginal`, `PMF.toReal_map_mem_true`,
  `ProbabilityTheory.IsProbDist.setMarginal_nonneg`,
  `ProbabilityTheory.IsProbDist.setMarginal_le_one`.
* `TauCeti.IsSubmodular.union_left`, `TauCeti.IsSubmodular.inter_left`,
  `TauCeti.IsSubmodular.lovaszExtension_setMarginal_add_empty_le_sum`,
  `TauCeti.IsSubmodular.lovaszExtension_setMarginal_add_empty_le_pmf_expect`.
* `TauCeti.IsSubmodular.one_sub_mul_empty_add_mul_univ_le_sum`,
  `TauCeti.IsSubmodular.one_sub_mul_empty_add_mul_univ_le_pmf_expect`,
  `TauCeti.IsSubmodular.one_sub_mul_empty_le_sum`,
  `TauCeti.IsSubmodular.one_sub_mul_empty_le_pmf_expect`,
  `TauCeti.IsSubmodular.mul_univ_le_sum`, `TauCeti.IsSubmodular.mul_univ_le_pmf_expect`,
  `TauCeti.IsSubmodular.one_sub_mul_le_sum_union_of_notMem`,
  `TauCeti.IsSubmodular.one_sub_mul_le_sum_union`,
  `TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union_of_notMem`,
  `TauCeti.IsSubmodular.one_sub_mul_le_pmf_expect_union`.
* `exists_correlated_tight_submodular_sampling_fin_two`,
  `exists_nonneg_not_isSubmodular_lt_one_sub_mul_empty_fin_two`,
  `exists_isSubmodular_pos_empty_lt_one_sub_mul_empty_fin_two`.

## References

* Paritosh Garg, Linus Jordan, Ola Svensson, *Semi-Streaming Algorithms for Submodular Matroid
  Intersection*, arXiv:2102.04348 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal

/-! ### Telescoping level-set identity and hypercube bounds for the Lovász extension -/

section LovaszMarginalBounds

variable {E K : Type*} [Fintype E] [CommRing K] [LinearOrder K]

/-- Subtracting an additive constant from a set function leaves `lovaszExtension` unchanged. -/
@[simp]
theorem lovaszExtension_sub_const_left (f : Finset E → K) (c : K) (w : E → K) :
    lovaszExtension (fun S ↦ f S - c) w = lovaszExtension f w := by
  have hsub : (fun S ↦ f S - c) = fun S ↦ f S + -c := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub, lovaszExtension_add_left, lovaszExtension_const_left, add_zero]

omit [LinearOrder K] in
private lemma sum_sub_add_last_eq_zero {d : ℕ} (u : Fin (d + 1) → K) :
    (∑ j : Fin d, (u j.castSucc - u j.succ)) + u (Fin.last d) = u 0 := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (m + 1) ↦ u i.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hmid : ∑ i : Fin m, (u i.castSucc.castSucc - u i.succ.castSucc) =
        ∑ i : Fin m, (u i.castSucc.castSucc - u i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
    calc
      (∑ i : Fin m, (u i.castSucc.castSucc - u i.succ.castSucc) +
          (u (Fin.last m).castSucc - u (Fin.last m).succ)) + u (Fin.last (m + 1)) =
        ((∑ i : Fin m, (u i.castSucc.castSucc - u i.castSucc.succ)) +
          u (Fin.last m).castSucc) + (u (Fin.last (m + 1)) - u (Fin.last m).succ) := by
        rw [hmid]; ring
      _ = ((∑ j : Fin m, (u j.castSucc.castSucc - u j.castSucc.succ)) +
          u (Fin.last m).castSucc) + 0 := by
        rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, sub_self]
      _ = u 0 := by
        have hsum : (∑ j : Fin m, (u j.castSucc.castSucc - u j.castSucc.succ)) +
            u (Fin.last m).castSucc = u 0 := by
          simpa [Function.comp] using hprev
        rw [hsum, add_zero]

/-- **Telescoping level-set identity**: for any enumeration `σ : Fin (d + 1) ≃ E` ordering
`x : E → K` nonincreasingly, `lovaszExtension f x + f ∅` decomposes as a weighted sum of `f ∅`,
the interior prefix values `f (chainPrefix σ j.castSucc.succ)`, and `f Finset.univ`. -/
theorem lovaszExtension_add_empty_eq_sum_chainPrefix (f : Finset E → K) {x : E → K} {d : ℕ}
    {σ : Fin (d + 1) ≃ E} (hxσ : Antitone (x ∘ σ)) :
    lovaszExtension f x + f ∅ =
      (1 - x (σ 0)) * f ∅ +
        (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ)) +
        x (σ (Fin.last d)) * f Finset.univ := by
  classical
  let f₀ : Finset E → K := fun S ↦ f S - f ∅
  have hf₀ : f₀ ∅ = 0 := sub_self _
  rw [← lovaszExtension_sub_const_left f (f ∅) x, lovaszExtension_eq_sum_greedyVec f₀ hxσ,
    sum_mul_eq_sum_sub_mul_chainPrefix σ x (greedyVec f₀ σ),
    sum_greedyVec_univ_of_map_empty hf₀ σ]
  have hpref : ∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) *
      ∑ e ∈ chainPrefix σ j.castSucc.succ, greedyVec f₀ σ e =
      (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ)) -
        (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ))) * f ∅ := by
    calc
      ∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) *
          ∑ e ∈ chainPrefix σ j.castSucc.succ, greedyVec f₀ σ e =
        ∑ j : Fin d, ((x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ) -
          (x (σ j.castSucc) - x (σ j.succ)) * f ∅) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_greedyVec_chainPrefix_of_map_empty hf₀]
          dsimp only [f₀]
          rw [mul_sub]
      _ = (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ)) -
          ∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f ∅ := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ)) * f (chainPrefix σ j.castSucc.succ)) -
          (∑ j : Fin d, (x (σ j.castSucc) - x (σ j.succ))) * f ∅ := by
          rw [← Finset.sum_mul]
  rw [hpref]
  have htel := sum_sub_add_last_eq_zero (fun i : Fin (d + 1) ↦ x (σ i))
  dsimp only [f₀]
  linear_combination -f ∅ * htel

variable [IsOrderedRing K]

/-- **Two-sided marginal lower bound on `lovaszExtension`**: if `f ≥ 0` on all subsets and
`p ≤ x e ≤ q` with `p ≤ q`, then
`(1 - q) * f ∅ + p * f Finset.univ ≤ lovaszExtension f x + f ∅` (without requiring `0 ≤ p` or
`q ≤ 1`). -/
theorem one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty {f : Finset E → K}
    (hf : ∀ S : Finset E, 0 ≤ f S) {x : E → K} {p q : K} (hpq : p ≤ q)
    (hpx : ∀ e : E, p ≤ x e) (hxq : ∀ e : E, x e ≤ q) :
    (1 - q) * f ∅ + p * f Finset.univ ≤ lovaszExtension f x + f ∅ := by
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  cases hcard : Fintype.card E with
  | zero =>
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have huniv : (Finset.univ : Finset E) = ∅ := Finset.univ_eq_empty
    have hlov : lovaszExtension f x = 0 := by classical simp [lovaszExtension_def]
    rw [huniv, hlov, zero_add, ← add_mul]
    have hcoef : 1 - q + p ≤ 1 := by
      have : 0 ≤ q - p := sub_nonneg.mpr hpq
      calc
        1 - q + p = 1 - (q - p) := by ring
        _ ≤ 1 - 0 := sub_le_sub_left this 1
        _ = 1 := sub_zero 1
    exact (mul_le_mul_of_nonneg_right hcoef (hf ∅)).trans_eq (one_mul _)
  | succ d =>
    let eCast : Fin (d + 1) ≃ Fin (Fintype.card E) := finCongr hcard.symm
    let σ' : Fin (d + 1) ≃ E := eCast.trans σ
    have hxσ' : Antitone (x ∘ σ') := fun i j hij ↦ hxσ (show eCast i ≤ eCast j from hij)
    rw [lovaszExtension_add_empty_eq_sum_chainPrefix f hxσ']
    have hfirst : (1 - q) * f ∅ ≤ (1 - x (σ' 0)) * f ∅ :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hxq (σ' 0)) 1) (hf ∅)
    have hmid : 0 ≤ ∑ j : Fin d,
        (x (σ' j.castSucc) - x (σ' j.succ)) * f (chainPrefix σ' j.castSucc.succ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (hxσ' (Fin.castSucc_le_succ j))) (hf _)
    have hlast : p * f Finset.univ ≤ x (σ' (Fin.last d)) * f Finset.univ :=
      mul_le_mul_of_nonneg_right (hpx (σ' (Fin.last d))) (hf Finset.univ)
    calc
      (1 - q) * f ∅ + p * f Finset.univ = (1 - q) * f ∅ + 0 + p * f Finset.univ := by ring
      _ ≤ (1 - x (σ' 0)) * f ∅ +
          (∑ j : Fin d, (x (σ' j.castSucc) - x (σ' j.succ)) *
            f (chainPrefix σ' j.castSucc.succ)) +
          x (σ' (Fin.last d)) * f Finset.univ :=
        add_le_add (add_le_add hfirst hmid) hlast

/-- **Upper-marginal lower bound on `lovaszExtension`**: if `f ≥ 0` on all subsets, `0 ≤ q`, and
`0 ≤ x e ≤ q` for every `e : E`, then `(1 - q) * f ∅ ≤ lovaszExtension f x + f ∅` (without
requiring `q ≤ 1`). -/
theorem one_sub_mul_empty_le_lovaszExtension_add_empty {f : Finset E → K}
    (hf : ∀ S : Finset E, 0 ≤ f S) {x : E → K} {q : K} (hq0 : 0 ≤ q) (hx0 : ∀ e : E, 0 ≤ x e)
    (hxq : ∀ e : E, x e ≤ q) :
    (1 - q) * f ∅ ≤ lovaszExtension f x + f ∅ := by
  simpa only [zero_mul, add_zero] using
    one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty hf hq0 hx0 hxq

/-- **Lower-marginal lower bound on `lovaszExtension`**: if `f ≥ 0` on all subsets, `p ≤ 1`, and
`p ≤ x e ≤ 1` for every `e : E`, then `p * f Finset.univ ≤ lovaszExtension f x + f ∅` (without
requiring `0 ≤ p`). -/
theorem mul_univ_le_lovaszExtension_add_empty {f : Finset E → K}
    (hf : ∀ S : Finset E, 0 ≤ f S) {x : E → K} {p : K} (hp1 : p ≤ 1) (hpx : ∀ e : E, p ≤ x e)
    (hx1 : ∀ e : E, x e ≤ 1) :
    p * f Finset.univ ≤ lovaszExtension f x + f ∅ := by
  simpa only [sub_self, zero_mul, zero_add] using
    one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty hf hp1 hpx hx1

end LovaszMarginalBounds

/-! ### Subset-distribution marginal vector and `PMF` specialization -/

namespace ProbabilityTheory

section SetMarginal

variable {E : Type*} [Fintype E]

/-- Elementwise inclusion marginal vector `(e ↦ ∑ S with e ∈ S, μ S)` of a real-valued weight
function `μ : Finset E → ℝ`. -/
noncomputable def setMarginal (μ : Finset E → ℝ) (e : E) : ℝ :=
  let _ := Classical.decEq E
  ∑ S : Finset E, if e ∈ S then μ S else 0

/-- Definitional formula for `ProbabilityTheory.setMarginal`. -/
theorem setMarginal_def [DecidableEq E] (μ : Finset E → ℝ) :
    setMarginal μ = fun e ↦ ∑ S : Finset E, if e ∈ S then μ S else 0 := by
  ext e
  dsimp only [setMarginal]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : e ∈ S
  · simp [h]
  · simp [h]

/-- Pointwise evaluation of `ProbabilityTheory.setMarginal`. -/
@[simp, grind =]
theorem setMarginal_apply [DecidableEq E] (μ : Finset E → ℝ) (e : E) :
    setMarginal μ e = ∑ S : Finset E, if e ∈ S then μ S else 0 := by
  rw [setMarginal_def]

/-- Filtered-sum characterization of `ProbabilityTheory.setMarginal`. -/
theorem setMarginal_eq_sum_filter [DecidableEq E] (μ : Finset E → ℝ) (e : E) :
    setMarginal μ e = ∑ S ∈ (Finset.univ : Finset (Finset E)).filter (fun S ↦ e ∈ S), μ S := by
  rw [setMarginal_apply, Finset.sum_filter]

/-- `ProbabilityTheory.setMarginal μ` equals the weighted sum `∑ S, μ S • 1_S` of subset indicator
vectors in `E → ℝ`. -/
theorem setMarginal_eq_sum_smul [DecidableEq E] (μ : Finset E → ℝ) :
    setMarginal μ = ∑ S : Finset E, μ S • fun e : E ↦ if e ∈ S then (1 : ℝ) else 0 := by
  ext e
  simp only [setMarginal_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]

/-- Every coordinate of `ProbabilityTheory.setMarginal μ` is nonnegative whenever `μ` is a
probability distribution. -/
theorem IsProbDist.setMarginal_nonneg {μ : Finset E → ℝ} (hμ : IsProbDist μ) (e : E) :
    0 ≤ setMarginal μ e := by
  classical
  rw [setMarginal_apply]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  split_ifs
  · exact hμ.nonneg S
  · exact le_rfl

/-- Every coordinate of `ProbabilityTheory.setMarginal μ` is at most `1` whenever `μ` is a
probability distribution. -/
theorem IsProbDist.setMarginal_le_one {μ : Finset E → ℝ} (hμ : IsProbDist μ) (e : E) :
    setMarginal μ e ≤ 1 := by
  classical
  rw [setMarginal_apply, ← hμ.sum_eq_one]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hμ.nonneg S

/-- Every coordinate of `ProbabilityTheory.setMarginal μ` lies in `[0, 1]` whenever `μ` is a
probability distribution. -/
theorem IsProbDist.setMarginal_mem_Icc {μ : Finset E → ℝ} (hμ : IsProbDist μ) (e : E) :
    setMarginal μ e ∈ Set.Icc 0 1 :=
  ⟨hμ.setMarginal_nonneg e, hμ.setMarginal_le_one e⟩

end SetMarginal

end ProbabilityTheory

namespace PMF

section SetMarginal

variable {E : Type*} [Fintype E]

/-- Elementwise inclusion marginal probability `e ↦ ∑ S with e ∈ S, (p S).toReal` of a
probability mass function `p : PMF (Finset E)`. -/
noncomputable def setMarginal (p : PMF (Finset E)) (e : E) : ℝ :=
  ProbabilityTheory.setMarginal p.toProbDist e

/-- Definitional formula for `PMF.setMarginal`. -/
theorem setMarginal_def (p : PMF (Finset E)) :
    p.setMarginal = ProbabilityTheory.setMarginal p.toProbDist := rfl

/-- Pointwise evaluation of `PMF.setMarginal`. -/
@[simp, grind =]
theorem setMarginal_apply [DecidableEq E] (p : PMF (Finset E)) (e : E) :
    p.setMarginal e = ∑ S : Finset E, if e ∈ S then (p S).toReal else 0 := by
  rw [setMarginal_def, ProbabilityTheory.setMarginal_apply]
  rfl

/-- Filtered-sum characterization of `PMF.setMarginal`. -/
theorem setMarginal_eq_sum_filter [DecidableEq E] (p : PMF (Finset E)) (e : E) :
    p.setMarginal e =
      ∑ S ∈ (Finset.univ : Finset (Finset E)).filter (fun S ↦ e ∈ S), (p S).toReal := by
  rw [setMarginal_def, ProbabilityTheory.setMarginal_eq_sum_filter]
  rfl

/-- Every inclusion marginal probability of a `PMF (Finset E)` is nonnegative. -/
theorem setMarginal_nonneg (p : PMF (Finset E)) (e : E) : 0 ≤ p.setMarginal e :=
  p.isProbDist_toProbDist.setMarginal_nonneg e

/-- Every inclusion marginal probability of a `PMF (Finset E)` is at most `1`. -/
theorem setMarginal_le_one (p : PMF (Finset E)) (e : E) : p.setMarginal e ≤ 1 :=
  p.isProbDist_toProbDist.setMarginal_le_one e

/-- Pushforward characterization: `p.setMarginal e` equals the real probability that
`(p.map fun S ↦ decide (e ∈ S))` assigns to `true`. -/
theorem toReal_map_mem_true [DecidableEq E] (p : PMF (Finset E)) (e : E) :
    ((p.map fun S ↦ decide (e ∈ S)) true).toReal = p.setMarginal e := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun S _ ↦ by
    split_ifs <;> simp [p.apply_ne_top S], setMarginal_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases he : e ∈ S
  · simp [he]
  · simp [he]

end SetMarginal

end PMF

/-! ### Lovász–Jensen inequality and BFNS random-subset bounds -/

namespace TauCeti.IsSubmodular

section ShiftClosure

variable {E K : Type*} [DecidableEq E] [Add K] [LE K]

/-- Precomposing a submodular function on `Finset E` with `T ↦ A ∪ T` preserves submodularity. -/
theorem union_left {f : Finset E → K} (hf : IsSubmodular f) (A : Finset E) :
    IsSubmodular (fun T ↦ f (A ∪ T)) := by
  rw [isSubmodular_def]
  intro S T
  change f (A ∪ (S ∪ T)) + f (A ∪ (S ∩ T)) ≤ f (A ∪ S) + f (A ∪ T)
  have hu : A ∪ (S ∪ T) = (A ∪ S) ∪ (A ∪ T) := by ext x; simp [or_left_comm]
  rw [hu, Finset.union_inter_distrib_left A S T]
  exact hf.apply (A ∪ S) (A ∪ T)

/-- Precomposing a submodular function on `Finset E` with `T ↦ A ∩ T` preserves submodularity. -/
theorem inter_left {f : Finset E → K} (hf : IsSubmodular f) (A : Finset E) :
    IsSubmodular (fun T ↦ f (A ∩ T)) := by
  rw [isSubmodular_def]
  intro S T
  change f (A ∩ (S ∪ T)) + f (A ∩ (S ∩ T)) ≤ f (A ∩ S) + f (A ∩ T)
  rw [Finset.inter_union_distrib_left A S T, Finset.inter_inter_distrib_left A S T]
  exact hf.apply (A ∩ S) (A ∩ T)

end ShiftClosure

section LovaszJensenAndBFNS

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] in
private lemma submodular_sub_const {f : Finset E → ℝ} (hf : IsSubmodular f) (c : ℝ) :
    IsSubmodular (fun S ↦ f S - c) := by
  rw [isSubmodular_def]
  intro S T
  linarith [hf.apply S T]

/-- **Lovász–Jensen lower bound**: for any (possibly signed) submodular function
`f : Finset E → ℝ` and any probability distribution `μ` on `Finset E`,
`lovaszExtension f (ProbabilityTheory.setMarginal μ) + f ∅ ≤ ∑ S, μ S * f S`. -/
theorem lovaszExtension_setMarginal_add_empty_le_sum {f : Finset E → ℝ} (hf : IsSubmodular f)
    {μ : Finset E → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    lovaszExtension f (ProbabilityTheory.setMarginal μ) + f ∅ ≤ ∑ S : Finset E, μ S * f S := by
  let f₀ : Finset E → ℝ := fun S ↦ f S - f ∅
  have hf₀_empty : f₀ ∅ = 0 := sub_self _
  have hf₀_sub : IsSubmodular f₀ := submodular_sub_const hf (f ∅)
  have hconv : ConvexOn ℝ Set.univ (lovaszExtension f₀) :=
    hf₀_sub.convexOn_lovaszExtension hf₀_empty
  have hjensen := hconv.map_sum_le (t := (Finset.univ : Finset (Finset E)))
    (w := μ) (p := fun S (e : E) ↦ if e ∈ S then (1 : ℝ) else 0)
    (fun S _ ↦ hμ.nonneg S) hμ.sum_eq_one (fun _ _ ↦ Set.mem_univ _)
  rw [← ProbabilityTheory.setMarginal_eq_sum_smul μ, lovaszExtension_sub_const_left] at hjensen
  have hrhs : (∑ S : Finset E, μ S • lovaszExtension f₀ (fun e ↦ if e ∈ S then 1 else 0)) =
      (∑ S : Finset E, μ S * f S) - f ∅ := by
    calc
      ∑ S : Finset E, μ S • lovaszExtension f₀ (fun e ↦ if e ∈ S then 1 else 0) =
          ∑ S : Finset E, μ S * (f S - f ∅) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [smul_eq_mul, lovaszExtension_indicator_of_map_empty hf₀_empty S]
      _ = (∑ S : Finset E, μ S * f S) - (∑ S : Finset E, μ S) * f ∅ := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = (∑ S : Finset E, μ S * f S) - f ∅ := by rw [hμ.sum_eq_one, one_mul]
  rw [hrhs] at hjensen
  linarith

/-- **`PMF` Lovász–Jensen lower bound**: for any (possibly signed) submodular function
`f : Finset E → ℝ` and any `p : PMF (Finset E)`,
`lovaszExtension f p.setMarginal + f ∅ ≤ ∑ S, (p S).toReal * f S`. -/
theorem lovaszExtension_setMarginal_add_empty_le_pmf_expect {f : Finset E → ℝ}
    (hf : IsSubmodular f) (p : PMF (Finset E)) :
    lovaszExtension f p.setMarginal + f ∅ ≤ ∑ S : Finset E, (p S).toReal * f S :=
  hf.lovaszExtension_setMarginal_add_empty_le_sum p.isProbDist_toProbDist

/-- **Two-sided Buchbinder–Feldman–Naor–Schwartz inequality** (`IsProbDist` form): for any
nonnegative submodular `f : Finset E → ℝ` and any subset probability distribution `μ` whose
inclusion marginals lie in `[p, q]` (`p ≤ q`),
`(1 - q) * f ∅ + p * f Finset.univ ≤ ∑ S, μ S * f S`. -/
theorem one_sub_mul_empty_add_mul_univ_le_sum {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {p q : ℝ} (hpq : p ≤ q)
    (hpm : ∀ e : E, p ≤ ProbabilityTheory.setMarginal μ e)
    (hmq : ∀ e : E, ProbabilityTheory.setMarginal μ e ≤ q) :
    (1 - q) * f ∅ + p * f Finset.univ ≤ ∑ S : Finset E, μ S * f S :=
  (one_sub_mul_empty_add_mul_univ_le_lovaszExtension_add_empty hf_nonneg hpq hpm hmq).trans
    (hf.lovaszExtension_setMarginal_add_empty_le_sum hμ)

/-- **Two-sided Buchbinder–Feldman–Naor–Schwartz inequality** (`PMF` form): for any nonnegative
submodular `f : Finset E → ℝ` and any `P : PMF (Finset E)` whose inclusion marginals lie in
`[p, q]` (`p ≤ q`), `(1 - q) * f ∅ + p * f Finset.univ ≤ ∑ S, (P S).toReal * f S`. -/
theorem one_sub_mul_empty_add_mul_univ_le_pmf_expect {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (P : PMF (Finset E)) {p q : ℝ} (hpq : p ≤ q)
    (hpm : ∀ e : E, p ≤ P.setMarginal e) (hmq : ∀ e : E, P.setMarginal e ≤ q) :
    (1 - q) * f ∅ + p * f Finset.univ ≤ ∑ S : Finset E, (P S).toReal * f S :=
  hf.one_sub_mul_empty_add_mul_univ_le_sum hf_nonneg P.isProbDist_toProbDist hpq hpm hmq

/-- **Upper-marginal BFNS inequality** (`IsProbDist` form): for nonnegative submodular `f`,
`0 ≤ q`, and `∀ e, ProbabilityTheory.setMarginal μ e ≤ q`, `(1 - q) * f ∅ ≤ ∑ S, μ S * f S`
(without requiring `q ≤ 1` or independence of `μ`). -/
theorem one_sub_mul_empty_le_sum {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {q : ℝ} (hq0 : 0 ≤ q)
    (hmq : ∀ e : E, ProbabilityTheory.setMarginal μ e ≤ q) :
    (1 - q) * f ∅ ≤ ∑ S : Finset E, μ S * f S :=
  (one_sub_mul_empty_le_lovaszExtension_add_empty hf_nonneg hq0 hμ.setMarginal_nonneg hmq).trans
    (hf.lovaszExtension_setMarginal_add_empty_le_sum hμ)

/-- **Upper-marginal BFNS inequality** (`PMF` form): for nonnegative submodular `f`, `0 ≤ q`, and
`∀ e, p.setMarginal e ≤ q`, `(1 - q) * f ∅ ≤ ∑ S, (p S).toReal * f S`. -/
theorem one_sub_mul_empty_le_pmf_expect {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (p : PMF (Finset E)) {q : ℝ} (hq0 : 0 ≤ q)
    (hmq : ∀ e : E, p.setMarginal e ≤ q) :
    (1 - q) * f ∅ ≤ ∑ S : Finset E, (p S).toReal * f S :=
  hf.one_sub_mul_empty_le_sum hf_nonneg p.isProbDist_toProbDist hq0 hmq

/-- **Lower-marginal BFNS inequality** (`IsProbDist` form): for nonnegative submodular `f`,
`p ≤ 1`, and `∀ e, p ≤ ProbabilityTheory.setMarginal μ e`,
`p * f Finset.univ ≤ ∑ S, μ S * f S`. -/
theorem mul_univ_le_sum {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {p : ℝ} (hp1 : p ≤ 1)
    (hpm : ∀ e : E, p ≤ ProbabilityTheory.setMarginal μ e) :
    p * f Finset.univ ≤ ∑ S : Finset E, μ S * f S :=
  (mul_univ_le_lovaszExtension_add_empty hf_nonneg hp1 hpm hμ.setMarginal_le_one).trans
    (hf.lovaszExtension_setMarginal_add_empty_le_sum hμ)

/-- **Lower-marginal BFNS inequality** (`PMF` form): for nonnegative submodular `f`, `p ≤ 1`, and
`∀ e, p ≤ P.setMarginal e`, `p * f Finset.univ ≤ ∑ S, (P S).toReal * f S`. -/
theorem mul_univ_le_pmf_expect {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (P : PMF (Finset E)) {p : ℝ} (hp1 : p ≤ 1)
    (hpm : ∀ e : E, p ≤ P.setMarginal e) :
    p * f Finset.univ ≤ ∑ S : Finset E, (P S).toReal * f S :=
  hf.mul_univ_le_sum hf_nonneg P.isProbDist_toProbDist hp1 hpm

/-- **Union-shifted BFNS inequality (outside-`A` marginal bound, `PMF` form)**: for nonnegative
submodular `f : Finset E → ℝ`, `A : Finset E`, `0 ≤ q`, and `p : PMF (Finset E)` satisfying
`p.setMarginal e ≤ q` for every `e ∉ A`, `(1 - q) * f A ≤ ∑ S, (p S).toReal * f (A ∪ S)`. -/
theorem one_sub_mul_le_pmf_expect_union_of_notMem {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (A : Finset E) (p : PMF (Finset E)) {q : ℝ}
    (hq0 : 0 ≤ q) (hmq : ∀ e, e ∉ A → p.setMarginal e ≤ q) :
    (1 - q) * f A ≤ ∑ S : Finset E, (p S).toReal * f (A ∪ S) := by
  let p' : PMF (Finset E) := p.map (· \ A)
  have hmap : ∀ T : Finset E, (p' T).toReal =
      ∑ S : Finset E, if T = S \ A then (p S).toReal else 0 := fun T ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun S _ ↦ by
      split_ifs <;> simp [p.apply_ne_top S]]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  have hp'_marg : ∀ e : E, p'.setMarginal e ≤ q := fun e ↦ by
    rw [PMF.setMarginal_apply]
    have hsum : ∑ T : Finset E, (if e ∈ T then (p' T).toReal else 0) =
        ∑ S : Finset E, if e ∈ S \ A then (p S).toReal else 0 := by
      simp_rw [hmap]
      calc
        ∑ T : Finset E, (if e ∈ T then
            ∑ S : Finset E, if T = S \ A then (p S).toReal else 0 else 0) =
            ∑ T : Finset E, ∑ S : Finset E,
              if T = S \ A then (if e ∈ S \ A then (p S).toReal else 0) else 0 := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          split_ifs with heT
          · rw [Finset.sum_congr rfl]
            intro S _
            split_ifs with hT heSA
            · rfl
            · exact absurd (hT ▸ heT) heSA
            · rfl
          · symm
            refine Finset.sum_eq_zero fun S _ ↦ ?_
            split_ifs with hT heSA
            · exact absurd (hT ▸ heSA) heT
            · rfl
            · rfl
        _ = ∑ S : Finset E, ∑ T : Finset E,
              if T = S \ A then (if e ∈ S \ A then (p S).toReal else 0) else 0 :=
          Finset.sum_comm
        _ = ∑ S : Finset E, if e ∈ S \ A then (p S).toReal else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ by simp
    rw [hsum]
    by_cases heA : e ∈ A
    · have hzero : (∑ S : Finset E, if e ∈ S \ A then (p S).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun S _ ↦ by
          rw [ite_eq_right_iff]
          intro hmem
          exact False.elim ((Finset.mem_sdiff.mp hmem).2 heA)
      rw [hzero]
      exact hq0
    · calc
        ∑ S : Finset E, (if e ∈ S \ A then (p S).toReal else 0) =
            ∑ S : Finset E, if e ∈ S then (p S).toReal else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by simp [Finset.mem_sdiff, heA]
        _ = p.setMarginal e := (PMF.setMarginal_apply p e).symm
        _ ≤ q := hmq e heA
  have hmain := one_sub_mul_empty_le_pmf_expect (hf.union_left A)
    (fun T ↦ hf_nonneg (A ∪ T)) p' hq0 hp'_marg
  rw [Finset.union_empty] at hmain
  have hexp : ∑ T : Finset E, (p' T).toReal * f (A ∪ T) =
      ∑ S : Finset E, (p S).toReal * f (A ∪ S) := by
    simp_rw [hmap, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    calc
      ∑ T : Finset E, (if T = S \ A then (p S).toReal else 0) * f (A ∪ T) =
          ∑ T : Finset E, if T = S \ A then (p S).toReal * f (A ∪ (S \ A)) else 0 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs with hT
        · rw [hT]
        · rw [zero_mul]
      _ = (p S).toReal * f (A ∪ (S \ A)) := by simp
      _ = (p S).toReal * f (A ∪ S) := by rw [Finset.union_sdiff_self_eq_union]
  exact hmain.trans_eq hexp

/-- **Union-shifted BFNS inequality (outside-`A` marginal bound, `IsProbDist` form)**: for
nonnegative submodular `f : Finset E → ℝ`, `A : Finset E`, `0 ≤ q`, and `μ` satisfying
`ProbabilityTheory.setMarginal μ e ≤ q` for every `e ∉ A`,
`(1 - q) * f A ≤ ∑ S, μ S * f (A ∪ S)`. -/
theorem one_sub_mul_le_sum_union_of_notMem {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (A : Finset E) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {q : ℝ} (hq0 : 0 ≤ q)
    (hmq : ∀ e, e ∉ A → ProbabilityTheory.setMarginal μ e ≤ q) :
    (1 - q) * f A ≤ ∑ S : Finset E, μ S * f (A ∪ S) := by
  have htoReal : ∀ S : Finset E, (hμ.toPMF S).toReal = μ S := hμ.toReal_toPMF_apply
  have h := hf.one_sub_mul_le_pmf_expect_union_of_notMem hf_nonneg A hμ.toPMF hq0 fun e he ↦ by
    rw [PMF.setMarginal_apply]
    simpa only [htoReal] using (ProbabilityTheory.setMarginal_apply μ e ▸ hmq e he)
  simpa only [htoReal] using h

/-- **Union-shifted BFNS inequality** (`PMF` form): for nonnegative submodular `f : Finset E → ℝ`,
`A : Finset E`, `0 ≤ q`, and `p : PMF (Finset E)` with `∀ e, p.setMarginal e ≤ q`,
`(1 - q) * f A ≤ ∑ S, (p S).toReal * f (A ∪ S)`. -/
theorem one_sub_mul_le_pmf_expect_union {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (A : Finset E) (p : PMF (Finset E)) {q : ℝ}
    (hq0 : 0 ≤ q) (hmq : ∀ e : E, p.setMarginal e ≤ q) :
    (1 - q) * f A ≤ ∑ S : Finset E, (p S).toReal * f (A ∪ S) :=
  hf.one_sub_mul_le_pmf_expect_union_of_notMem hf_nonneg A p hq0 fun e _ ↦ hmq e

/-- **Union-shifted BFNS inequality** (`IsProbDist` form): for nonnegative submodular
`f : Finset E → ℝ`, `A : Finset E`, `0 ≤ q`, and `μ` with
`∀ e, ProbabilityTheory.setMarginal μ e ≤ q`, `(1 - q) * f A ≤ ∑ S, μ S * f (A ∪ S)`. -/
theorem one_sub_mul_le_sum_union {f : Finset E → ℝ} (hf : IsSubmodular f)
    (hf_nonneg : ∀ S : Finset E, 0 ≤ f S) (A : Finset E) {μ : Finset E → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {q : ℝ} (hq0 : 0 ≤ q)
    (hmq : ∀ e : E, ProbabilityTheory.setMarginal μ e ≤ q) :
    (1 - q) * f A ≤ ∑ S : Finset E, μ S * f (A ∪ S) :=
  hf.one_sub_mul_le_sum_union_of_notMem hf_nonneg A hμ hq0 fun e _ ↦ hmq e

end LovaszJensenAndBFNS

end TauCeti.IsSubmodular

/-! ### Correlated tightness and hypothesis-sharpness witnesses on `Fin 2` -/

section Witnesses

private noncomputable def correlatedPairDistFinTwo (S : Finset (Fin 2)) : ℝ :=
  if S = ({0} : Finset (Fin 2)) ∨ S = ({1} : Finset (Fin 2)) then 1 / 2 else 0

private lemma isProbDist_correlatedPairDistFinTwo :
    ProbabilityTheory.IsProbDist correlatedPairDistFinTwo := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun S ↦ ?_, ?_⟩
  · dsimp only [correlatedPairDistFinTwo]
    split_ifs <;> norm_num
  · have hsub : ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) ⊆
        Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide)]
      norm_num [correlatedPairDistFinTwo]
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [correlatedPairDistFinTwo, hS.1, hS.2]

private lemma setMarginal_correlatedPairDistFinTwo (e : Fin 2) :
    ProbabilityTheory.setMarginal correlatedPairDistFinTwo e = 1 / 2 := by
  rw [ProbabilityTheory.setMarginal_apply]
  have hsub : ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) ⊆
      Finset.univ := Finset.subset_univ _
  have hsum : (∑ S : Finset (Fin 2), if e ∈ S then correlatedPairDistFinTwo S else 0) =
      (if e ∈ ({0} : Finset (Fin 2)) then correlatedPairDistFinTwo {0} else 0) +
        (if e ∈ ({1} : Finset (Fin 2)) then correlatedPairDistFinTwo {1} else 0) := by
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by decide)]
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      split_ifs <;> simp [correlatedPairDistFinTwo, hS.1, hS.2]
  rw [hsum]
  fin_cases e <;> norm_num [correlatedPairDistFinTwo]

/-- Positive tightness witness on `Fin 2`: there exist a strictly non-monotone nonnegative
submodular set function `f` (`f ∅ = 2`, `f {0} = f {1} = 1`, `f Finset.univ = 0`) and a correlated
non-product distribution `μ` with marginals `q = 1 / 2` achieving exact equality in the
upper-marginal BFNS bound `(1 - q) * f ∅ = ∑ S, μ S * f S`. -/
theorem exists_correlated_tight_submodular_sampling_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (μ : Finset (Fin 2) → ℝ) (q : ℝ),
      TauCeti.IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ ¬ Monotone f ∧
        ProbabilityTheory.IsProbDist μ ∧
        (μ ∅ * μ Finset.univ ≠ μ {0} * μ {1}) ∧
        0 ≤ q ∧ (∀ e, ProbabilityTheory.setMarginal μ e ≤ q) ∧
        (1 - q) * f ∅ = ∑ S : Finset (Fin 2), μ S * f S := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ 2 - (S.card : ℝ)
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    have hcard : (S ∪ T).card + (S ∩ T).card = S.card + T.card :=
      Finset.card_union_add_card_inter S T
    dsimp only [f]
    have hcardR : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hf_nonneg : ∀ S : Finset (Fin 2), 0 ≤ f S := fun S ↦ by
    dsimp only [f]
    have hle : S.card ≤ 2 := (Finset.card_le_univ S).trans_eq (by simp)
    have hleR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  have hf_not_mono : ¬ Monotone f := by
    intro hm
    have h := hm (Finset.empty_subset Finset.univ)
    dsimp only [f] at h
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, sub_self] at h
    norm_num at h
  have hcorr : correlatedPairDistFinTwo ∅ * correlatedPairDistFinTwo Finset.univ ≠
      correlatedPairDistFinTwo {0} * correlatedPairDistFinTwo {1} := by
    have hne1 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
    have hne2 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
    simp [correlatedPairDistFinTwo, hne1, hne2]
  refine ⟨f, correlatedPairDistFinTwo, 1 / 2, hf_sub, hf_nonneg, hf_not_mono,
    isProbDist_correlatedPairDistFinTwo, hcorr, by norm_num,
    fun e ↦ (setMarginal_correlatedPairDistFinTwo e).le, ?_⟩
  have hsum : (∑ S : Finset (Fin 2), correlatedPairDistFinTwo S * f S) =
      correlatedPairDistFinTwo {0} * f {0} + correlatedPairDistFinTwo {1} * f {1} := by
    rw [← Finset.sum_subset
      (Finset.subset_univ ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2))))]
    · rw [Finset.sum_pair (by decide)]
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [correlatedPairDistFinTwo, hS.1, hS.2]
  rw [hsum]
  norm_num [f, correlatedPairDistFinTwo]

/-- Hypothesis-sharpness witness 1 (necessity of `TauCeti.IsSubmodular`): on `Fin 2`, there exist a
nonnegative non-submodular function `f` and a probability distribution `μ` with marginals
`q = 1 / 2` violating `(1 - q) * f ∅ ≤ ∑ S, μ S * f S`. -/
theorem exists_nonneg_not_isSubmodular_lt_one_sub_mul_empty_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (μ : Finset (Fin 2) → ℝ) (q : ℝ),
      ¬ TauCeti.IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧
        ProbabilityTheory.IsProbDist μ ∧ 0 ≤ q ∧
        (∀ e, ProbabilityTheory.setMarginal μ e ≤ q) ∧
        ∑ S : Finset (Fin 2), μ S * f S < (1 - q) * f ∅ := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S = ∅ ∨ S = Finset.univ then 1 else 0
  have hf_not_sub : ¬ TauCeti.IsSubmodular f := by
    intro hf
    have hbad := hf.apply ({0} : Finset (Fin 2)) {1}
    have hu : ({0} : Finset (Fin 2)) ⊔ {1} = Finset.univ := by decide
    have hi : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    have h0 : ({0} : Finset (Fin 2)) ≠ ∅ ∧ ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have h1 : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    rw [hu, hi] at hbad
    dsimp only [f] at hbad
    simp [h0.1, h0.2, h1.1, h1.2] at hbad
    norm_num at hbad
  have hf_nonneg : ∀ S : Finset (Fin 2), 0 ≤ f S := fun S ↦ by
    dsimp only [f]; split_ifs <;> norm_num
  refine ⟨f, correlatedPairDistFinTwo, 1 / 2, hf_not_sub, hf_nonneg,
    isProbDist_correlatedPairDistFinTwo, by norm_num,
    fun e ↦ (setMarginal_correlatedPairDistFinTwo e).le, ?_⟩
  have hsum : (∑ S : Finset (Fin 2), correlatedPairDistFinTwo S * f S) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    dsimp only [correlatedPairDistFinTwo, f]
    by_cases hS : S = {0} ∨ S = {1}
    · rcases hS with rfl | rfl
      · have hne : ({0} : Finset (Fin 2)) ≠ ∅ ∧ ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
        simp [hne.1, hne.2]
      · have hne : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
        simp [hne.1, hne.2]
    · simp [hS]
  rw [hsum]
  norm_num [f]

/-- Hypothesis-sharpness witness 2 (necessity of global nonnegativity `∀ S, 0 ≤ f S`): on `Fin 2`,
there exist a submodular function `f` with `0 < f ∅` (failing global nonnegativity) and a
probability distribution `μ` with marginals `q = 1 / 2` violating
`(1 - q) * f ∅ ≤ ∑ S, μ S * f S`. -/
theorem exists_isSubmodular_pos_empty_lt_one_sub_mul_empty_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (μ : Finset (Fin 2) → ℝ) (q : ℝ),
      TauCeti.IsSubmodular f ∧ 0 < f ∅ ∧ ¬ (∀ S, 0 ≤ f S) ∧
        ProbabilityTheory.IsProbDist μ ∧ 0 ≤ q ∧ (∀ e, ProbabilityTheory.setMarginal μ e ≤ q) ∧
        ∑ S : Finset (Fin 2), μ S * f S < (1 - q) * f ∅ := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ 1 - 2 * (S.card : ℝ)
  have hf_sub : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    have hcardR : ((S ∪ T).card : ℝ) + ((S ∩ T).card : ℝ) = (S.card : ℝ) + (T.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter S T
    dsimp only [f]
    linarith
  have hf_not_nonneg : ¬ (∀ S : Finset (Fin 2), 0 ≤ f S) := by
    intro h
    have h1 := h {0}
    dsimp only [f] at h1
    norm_num at h1
  refine ⟨f, correlatedPairDistFinTwo, 1 / 2, hf_sub, by norm_num [f], hf_not_nonneg,
    isProbDist_correlatedPairDistFinTwo, by norm_num,
    fun e ↦ (setMarginal_correlatedPairDistFinTwo e).le, ?_⟩
  have hsum : (∑ S : Finset (Fin 2), correlatedPairDistFinTwo S * f S) =
      correlatedPairDistFinTwo {0} * f {0} + correlatedPairDistFinTwo {1} * f {1} := by
    rw [← Finset.sum_subset
      (Finset.subset_univ ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2))))]
    · rw [Finset.sum_pair (by decide)]
    · intro S _ hS
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
      simp [correlatedPairDistFinTwo, hS.1, hS.2]
  rw [hsum]
  norm_num [f, correlatedPairDistFinTwo]

end Witnesses

end

