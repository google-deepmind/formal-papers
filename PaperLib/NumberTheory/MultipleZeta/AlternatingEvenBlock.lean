module

public import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Shen--He Evaluation of Repeated Alternating Even-Weight Euler Sums

This module proves the Shen--He (2021, Theorem 2) closed-form evaluation of repeated alternating
even-weight Euler sums $\zeta(\{\overline{2s}\}_d)$ ($s \ge 1$, $d \ge 1$) completely in Lean under
standard Lean axioms:
$$\zeta(\{\overline{2s}\}_d) = c(s, d)\,\zeta(2sd),$$
where $c(s, d) \in \mathbb{Q}$ is given explicitly in terms of Bernoulli numbers $B_{2sd}$ and the
$4s$-th root of unity $\alpha_s = e^{\pi i / (2s)}$ by
$$c(s, d) = \frac{-2\,(2sd)!}{16^{sd}\,B_{2sd}}
  \sum_{\substack{n : \mathrm{Fin}\,s \to \mathbb{N} \\ \sum_j n_j = sd}}
  \left(\prod_{j : \mathrm{Fin}\,s}
    \frac{(1 + \alpha_s)^{2n_j + 1} + (1 - \alpha_s)^{2n_j + 1}}{2\,(2n_j + 1)!}\right)
  \exp\!\left(\frac{\pi i}{s} \sum_{j : \mathrm{Fin}\,s} (2j + 1)\,n_j\right).$$

We also establish rationality of `MultipleZeta.shenHeCoeff s d` via Newton's elementary-symmetric
power-sum recursion, and evaluate concrete base cases $(s, d) = (1, 1)$ and $(2, 1)$.

## Main declarations

- `MultipleZeta.shenHeCoeff`, `MultipleZeta.shenHeCoeff_def`: explicit complex Shen--He coefficient
  $c(s, d)$
- `MultipleZeta.sum_multipleHarmonic_replicate_neg_even`: finite generating polynomial
  $\sum_{d=0}^n H_n(\{\overline{2s}\}_d)\,z^{2sd} = \prod_{k=1}^n (1 + (-1)^k z^{2s}/k^{2s})$
- `MultipleZeta.eulerSum_replicate_neg_even`: Shen--He's theorem
  $(\zeta(\{\overline{2s}\}_d) : \mathbb{C}) = c(s, d)\,\zeta(2sd)$ for all $s \ge 1, d \ge 1$
- `MultipleZeta.exists_rat_eq_shenHeCoeff`: rationality $c(s, d) \in \mathbb{Q}$ for all
  $s \ge 1, d \ge 1$
- `MultipleZeta.shenHeCoeff_one_one`, `MultipleZeta.shenHeCoeff_two_one`: concrete evaluations
  $c(1, 1) = -1/2$ and $c(2, 1) = -7/8$

## References

* Ce Xu, Jianqiang Zhao, *On Some Unramified Families of Motivic Euler Sums*, arXiv:2309.06925
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

open Filter Finset
open scoped Nat Topology

section ShenHeDefinition

/-- The explicit Shen--He coefficient $c(s, d) \in \mathbb{C}$ (proved rational in
`MultipleZeta.exists_rat_eq_shenHeCoeff`) satisfying
$\zeta(\{\overline{2s}\}_d) = c(s, d)\,\zeta(2sd)$ for $s \ge 1, d \ge 1$. -/
noncomputable def shenHeCoeff (s d : ℕ) : ℂ :=
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (s : ℂ)))
  (-2 * ((2 * s * d)! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * s * d) : ℂ)) *
    ∑ n ∈ Finset.finAntidiagonal s (s * d),
      (∏ j : Fin s,
        ((1 + α) ^ (2 * n j + 1) + (1 - α) ^ (2 * n j + 1)) /
          (2 * ((2 * n j + 1)! : ℂ))) *
      Complex.exp ((Real.pi * Complex.I / (s : ℂ)) *
        ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * n j)

/-- Explicit formula for `MultipleZeta.shenHeCoeff`. -/
theorem shenHeCoeff_def (s d : ℕ) :
    shenHeCoeff s d =
      let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (s : ℂ)))
      (-2 * ((2 * s * d)! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * s * d) : ℂ)) *
        ∑ n ∈ Finset.finAntidiagonal s (s * d),
          (∏ j : Fin s,
            ((1 + α) ^ (2 * n j + 1) + (1 - α) ^ (2 * n j + 1)) /
              (2 * ((2 * n j + 1)! : ℂ))) *
          Complex.exp ((Real.pi * Complex.I / (s : ℂ)) *
            ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * n j) := rfl

end ShenHeDefinition

section GeneratingFunction

private lemma tendsto_finset_prod_local {ι α M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_local {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma multipleHarmonic_replicate_neg_succ (s : ℕ) (hs : 1 ≤ s) (n d : ℕ) :
    let x : SignedIndex := SignedIndex.neg ⟨2 * s, by omega⟩
    multipleHarmonic (n + 1) (List.replicate (d + 1) x) =
      multipleHarmonic n (List.replicate (d + 1) x) +
        ((-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) ^ (2 * s))) *
          multipleHarmonic n (List.replicate d x) := by
  intro x
  rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
  classical
  have hlen1 : (List.replicate (d + 1) x).length = d + 1 := List.length_replicate
  have hlen0 : (List.replicate d x).length = d := List.length_replicate
  let S := {k : Fin (List.replicate (d + 1) x).length → Fin (n + 1) // StrictAnti k}
  let idx0 : Fin (List.replicate (d + 1) x).length := ⟨0, by rw [hlen1]; omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : S ↦ k.val idx0 ≠ Fin.last n)]
  congr 1
  · let emb : {k : Fin (List.replicate (d + 1) x).length → Fin n // StrictAnti k} ↪ S :=
      ⟨fun k ↦ ⟨fun i ↦ (k.val i).castSucc,
          fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (k.property hij)⟩,
        fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ Fin.castSucc_injective n
          (congrFun (Subtype.mk.inj h) i))⟩
    have hmap :
        Finset.univ.filter (fun k : S ↦ k.val idx0 ≠ Fin.last n) = Finset.univ.map emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      constructor
      · intro hne
        have hlt : ∀ i : Fin (List.replicate (d + 1) x).length, (k.val i : ℕ) < n := by
          intro i
          have hle : k.val i ≤ k.val idx0 := by
            rcases eq_or_lt_of_le (Nat.zero_le i.val) with h0 | hpos
            · have hi : i = idx0 := Fin.ext h0.symm; rw [hi]
            · exact (k.property hpos).le
          have hlt0 : (k.val idx0 : ℕ) < n := by
            have := (k.val idx0).isLt
            have hne' : (k.val idx0 : ℕ) ≠ n := fun h ↦ hne (Fin.ext h)
            omega
          exact lt_of_le_of_lt hle hlt0
        refine ⟨⟨fun i ↦ ⟨(k.val i).val, hlt i⟩, fun _ _ hij ↦ k.property hij⟩, ?_⟩
        ext i; rfl
      · rintro ⟨k', rfl⟩
        exact Fin.castSucc_ne_last _
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rfl
  · let emb : {k : Fin (List.replicate d x).length → Fin n // StrictAnti k} ↪ S :=
      ⟨fun k ↦
        ⟨fun i ↦ if h : i.val = 0 then Fin.last n
          else (k.val ⟨i.val - 1, by
            have hi : i.val < d + 1 := by simpa [hlen1] using i.isLt
            rw [hlen0]; omega⟩).castSucc,
        fun i j hij ↦ by
          by_cases hi : i.val = 0
          · have hj : j.val ≠ 0 := by omega
            simp only [hi, ↓reduceDIte, hj]
            exact Fin.castSucc_lt_last _
          · have hj : j.val ≠ 0 := by omega
            simp only [hi, ↓reduceDIte, hj]
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (k.property (by change i.val - 1 < j.val - 1; omega))⟩,
        fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ by
          have hi := congrFun (Subtype.mk.inj h)
            ⟨i.val + 1, by
              have hii : i.val < d := by simpa [hlen0] using i.isLt
              rw [hlen1]; omega⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at hi
          exact Fin.castSucc_injective n hi)⟩
    have hmap :
        Finset.univ.filter (fun k : S ↦ ¬ k.val idx0 ≠ Fin.last n) = Finset.univ.map emb := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_map, emb]
      constructor
      · intro hlast
        have hlt : ∀ i : Fin (List.replicate d x).length,
            (k.val ⟨i.val + 1, by
              have hii : i.val < d := by simpa [hlen0] using i.isLt
              rw [hlen1]; omega⟩ : ℕ) < n := by
          intro i
          have hi1 : i.val + 1 < (List.replicate (d + 1) x).length := by
            have hii : i.val < d := by simpa [hlen0] using i.isLt
            rw [hlen1]; omega
          have h := k.property (show idx0 < ⟨i.val + 1, hi1⟩ from Nat.succ_pos i.val)
          rw [hlast] at h
          exact h
        refine ⟨⟨fun i ↦ ⟨(k.val ⟨i.val + 1, by
            have hii : i.val < d := by simpa [hlen0] using i.isLt
            rw [hlen1]; omega⟩).val, hlt i⟩,
            fun i j hij ↦ k.property (Nat.succ_lt_succ hij)⟩, ?_⟩
        ext i
        rcases eq_or_ne i.val 0 with hi | hi
        · have hv : (emb ⟨fun i ↦ ⟨(k.val ⟨i.val + 1, by
                have hii : i.val < d := by simpa [hlen0] using i.isLt
                rw [hlen1]; omega⟩).val, hlt i⟩,
              fun i j hij ↦ k.property (Nat.succ_lt_succ hij)⟩).val i = Fin.last n := by
            change (if h : i.val = 0 then Fin.last n else _) = Fin.last n
            split_ifs
            rfl
          rw [hv, show i = idx0 from Fin.ext hi, hlast]
        · have hv : (emb ⟨fun i ↦ ⟨(k.val ⟨i.val + 1, by
                have hii : i.val < d := by simpa [hlen0] using i.isLt
                rw [hlen1]; omega⟩).val, hlt i⟩,
              fun i j hij ↦ k.property (Nat.succ_lt_succ hij)⟩).val i =
              (⟨(k.val ⟨i.val - 1 + 1, by
                have hi_len := i.isLt
                omega⟩).val, hlt ⟨i.val - 1, by
                have : i.val < d + 1 := by simpa [hlen1] using i.isLt
                rw [hlen0]; omega⟩⟩ : Fin n).castSucc := by
            change (if h : i.val = 0 then Fin.last n else _) = _
            split_ifs with hzero
            · exact (hi hzero).elim
            · rfl
          rw [hv, Fin.val_castSucc]
          exact congrArg (fun j ↦ (k.val j).val) (Fin.ext (by dsimp; omega))
      · rintro ⟨k', rfl⟩; rfl
    rw [hmap, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hterm_eq1 :
        (∏ i : Fin (List.replicate (d + 1) x).length,
          (List.replicate (d + 1) x)[i].sgn ^ (((emb k).val i : ℕ) + 1) /
            ((((emb k).val i : ℕ) + 1 : ℝ) ^ (List.replicate (d + 1) x)[i].abs)) =
        ∏ i : Fin (d + 1),
          x.sgn ^ (((emb k).val (i.cast hlen1.symm) : ℕ) + 1) /
            ((((emb k).val (i.cast hlen1.symm) : ℕ) + 1 : ℝ) ^ x.abs) := by
      rw [← (finCongr hlen1.symm).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [finCongr]
    have hterm_eq0 :
        (∏ i : Fin (List.replicate d x).length,
          (List.replicate d x)[i].sgn ^ ((k.val i : ℕ) + 1) /
            (((k.val i : ℕ) + 1 : ℝ) ^ (List.replicate d x)[i].abs)) =
        ∏ i : Fin d,
          x.sgn ^ ((k.val (i.cast hlen0.symm) : ℕ) + 1) /
            (((k.val (i.cast hlen0.symm) : ℕ) + 1 : ℝ) ^ x.abs) := by
      rw [← (finCongr hlen0.symm).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [finCongr]
    rw [hterm_eq1, hterm_eq0, Fin.prod_univ_succ]
    congr 1
    have h0 : ((emb k).val ((0 : Fin (d + 1)).cast hlen1.symm) : ℕ) = n := rfl
    have hsgn : x.sgn = -1 := rfl
    have habs : x.abs = 2 * s := rfl
    rw [h0, hsgn, habs]; push_cast; rfl

/-- Finite alternating even-block generating polynomial:
$$\sum_{d=0}^n H_n(\{\overline{2s}\}_d)\,z^{2sd}
  = \prod_{k=1}^n \left(1 + \frac{(-1)^k z^{2s}}{k^{2s}}\right).$$ -/
theorem sum_multipleHarmonic_replicate_neg_even (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (z : ℂ) :
    let x : SignedIndex := SignedIndex.neg ⟨2 * s, by omega⟩
    (∑ d ∈ Finset.range (n + 1),
        (multipleHarmonic n (List.replicate d x) : ℂ) * z ^ (2 * s * d)) =
      ∏ k ∈ Finset.range n,
        (1 + (-1 : ℂ) ^ (k + 1) * z ^ (2 * s) / (((k + 1 : ℕ) : ℂ) ^ (2 * s))) := by
  intro x
  induction n with
  | zero => simp [multipleHarmonic_nil]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_mul]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (n + 1)]
    have h0 : (multipleHarmonic (n + 1) (List.replicate 0 x) : ℂ) * z ^ (2 * s * 0) = 1 := by
      simp [multipleHarmonic_nil]
    rw [h0]
    have hstep :
        (∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic (n + 1) (List.replicate (d + 1) x) : ℂ) * z ^ (2 * s * (d + 1))) =
        (∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate (d + 1) x) : ℂ) * z ^ (2 * s * (d + 1))) +
        ∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate d x) : ℂ) * z ^ (2 * s * d) *
            ((-1 : ℂ) ^ (n + 1) * z ^ (2 * s) / (((n + 1 : ℕ) : ℂ) ^ (2 * s))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hr := multipleHarmonic_replicate_neg_succ s hs n d
      dsimp only at hr
      rw [hr]
      push_cast
      rw [show 2 * s * (d + 1) = 2 * s * d + 2 * s by ring, pow_add]
      ring
    rw [hstep]
    have hshift :
        (∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate (d + 1) x) : ℂ) * z ^ (2 * s * (d + 1))) + 1 =
        ∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate d x) : ℂ) * z ^ (2 * s * d) * 1 := by
      simp only [mul_one]
      have hlast : multipleHarmonic n (List.replicate (n + 1) x) = 0 :=
        multipleHarmonic_of_lt_length (by simp)
      rw [Finset.sum_range_succ _ n, hlast, Complex.ofReal_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' _ n]
      simp [multipleHarmonic_nil]
    have hcomm :
        (∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate (d + 1) x) : ℂ) * z ^ (2 * s * (d + 1))) +
        (∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate d x) : ℂ) * z ^ (2 * s * d) *
            ((-1 : ℂ) ^ (n + 1) * z ^ (2 * s) / (((n + 1 : ℕ) : ℂ) ^ (2 * s)))) + 1 =
        ((∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate (d + 1) x) : ℂ) * z ^ (2 * s * (d + 1))) + 1) +
        ∑ d ∈ Finset.range (n + 1),
          (multipleHarmonic n (List.replicate d x) : ℂ) * z ^ (2 * s * d) *
            ((-1 : ℂ) ^ (n + 1) * z ^ (2 * s) / (((n + 1 : ℕ) : ℂ) ^ (2 * s))) := by ring
    rw [hcomm, hshift]

private lemma prod_X_sub_primitive_pow (s : ℕ) (hs : 1 ≤ s) :
    (∏ j : Fin s,
      (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ j.val))) =
      Polynomial.X ^ s - 1 := by
  have hs0 : s ≠ 0 := by omega
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hζ : IsPrimitiveRoot ζ s := Complex.isPrimitiveRoot_exp s hs0
  have hinj : Function.Injective (fun j : Fin s ↦ ζ ^ j.val) := fun i j h ↦ by
    apply Fin.ext
    exact hζ.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h
  have hset :
      Finset.image (fun j : Fin s ↦ ζ ^ j.val) Finset.univ =
        Polynomial.nthRootsFinset s (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Polynomial.mem_nthRootsFinset (by omega), ← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow]
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots s (1 : ℂ))
  have hprod_img :
      (∏ x ∈ Finset.image (fun j : Fin s ↦ ζ ^ j.val) Finset.univ,
          (Polynomial.X - Polynomial.C x)) =
        ∏ j : Fin s, (Polynomial.X - Polynomial.C (ζ ^ j.val)) :=
    Finset.prod_image (fun i _ j _ h ↦ hinj h)
  change (∏ j : Fin s, (Polynomial.X - Polynomial.C (ζ ^ j.val))) = Polynomial.X ^ s - 1
  rw [← hprod_img, hset]
  exact (Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < s) hζ).symm

private lemma prod_one_sub_exp_odd_eq_one_add_pow (s : ℕ) (hs : 1 ≤ s) (a : ℂ) :
    (∏ j : Fin s,
      (1 - a * Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)))) =
      1 + a ^ s := by
  have hs0 : s ≠ 0 := by omega
  have hpoly := prod_X_sub_primitive_pow s hs
  let b : ℂ := a * Complex.exp (Real.pi * Complex.I / (s : ℂ))
  have hbs : b ^ s = -(a ^ s) := by
    rw [mul_pow, ← Complex.exp_natCast_mul]
    have hsc : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs0
    have hexp : (s : ℂ) * (Real.pi * Complex.I / (s : ℂ)) = Real.pi * Complex.I := by
      field_simp [hsc]
    rw [hexp, Complex.exp_pi_mul_I]
    ring
  have hterm : ∀ j : Fin s,
      a * Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)) =
        b * Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ j.val := by
    intro j
    dsimp only [b]
    rw [← Complex.exp_natCast_mul]
    rw [mul_assoc a (Complex.exp (Real.pi * Complex.I / (s : ℂ))) _, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  by_cases hb : b = 0
  · have ha : a = 0 := by
      have hexp := Complex.exp_ne_zero (Real.pi * Complex.I / (s : ℂ))
      exact (mul_eq_zero.mp hb).resolve_right hexp
    simp [hb, ha, zero_pow hs0]
  · have hev := congrArg (Polynomial.eval b⁻¹) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] at hev
    have hmul := congrArg (b ^ s * ·) hev
    have hprod_eq :
        b ^ s * (∏ j : Fin s, (b⁻¹ - Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ j.val)) =
        ∏ j : Fin s, (1 - b * Complex.exp (2 * Real.pi * Complex.I / (s : ℂ)) ^ j.val) := by
      have hbs_prod : b ^ s = ∏ _j : Fin s, b := by simp
      rw [hbs_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hb]
    rw [hprod_eq, mul_sub, ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one, hbs, sub_neg_eq_add]
      at hmul
    exact hmul

private lemma prod_one_sub_exp_even_eq_one_sub_pow (s : ℕ) (hs : 1 ≤ s) (a : ℂ) :
    (∏ j : Fin s,
      (1 - a * Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) / (s : ℂ)))) =
      1 - a ^ s := by
  have hs0 : s ≠ 0 := by omega
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))) s :=
    Complex.isPrimitiveRoot_exp s hs0
  have hpoly := prod_X_sub_primitive_pow s hs
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (s : ℂ))
  have hterm : ∀ j : Fin s,
      Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) / (s : ℂ)) =
        ζ * ζ ^ j.val := by
    intro j
    rw [← pow_succ', ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  simp_rw [hterm, ← mul_assoc]
  let b : ℂ := a * ζ
  have hbs : b ^ s = a ^ s := by
    rw [mul_pow, hζ.pow_eq_one, mul_one]
  by_cases hb : b = 0
  · have ha : a = 0 := (mul_eq_zero.mp hb).resolve_right (Complex.exp_ne_zero _)
    simp [ha, zero_pow hs0]
  · have hev := congrArg (Polynomial.eval b⁻¹) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] at hev
    have hmul := congrArg (b ^ s * ·) hev
    have hprod_eq : b ^ s * (∏ j : Fin s, (b⁻¹ - ζ ^ j.val)) =
        ∏ j : Fin s, (1 - b * ζ ^ j.val) := by
      have hbs_prod : b ^ s = ∏ _j : Fin s, b := by simp
      rw [hbs_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_sub, mul_inv_cancel₀ hb]
    rw [hprod_eq, mul_sub, ← mul_pow, mul_inv_cancel₀ hb, one_pow, mul_one, hbs] at hmul
    exact hmul

private lemma tendsto_euler_cos_prod {z : ℂ} (hz : z ≠ 0) (hsin : Complex.sin (Real.pi * z) ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 - z ^ 2 / (((m : ℂ) + 1 / 2) ^ 2)))
      atTop (𝓝 (Complex.cos (Real.pi * z))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpiz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hpi hz
  have h2z : 2 * (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi) hz
  have hsin_even : Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 - z ^ 2 / ((m : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * z) / (Real.pi * z))) := by
    refine ((Complex.tendsto_euler_sin_prod z).div_const (Real.pi * z)).congr fun N ↦ ?_
    rw [mul_div_cancel_left₀ _ hpiz]
  have hsin_two : Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range (2 * N), (1 - (2 * z) ^ 2 / ((k : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (Real.pi * (2 * z)) / (Real.pi * (2 * z)))) := by
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hc := ((Complex.tendsto_euler_sin_prod (2 * z)).comp h2N).div_const (Real.pi * (2 * z))
    refine hc.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hne : (Real.pi : ℂ) * (2 * z) ≠ 0 := by
      have : (Real.pi : ℂ) * (2 * z) = 2 * Real.pi * z := by ring
      rw [this]; exact h2z
    rw [mul_div_cancel_left₀ _ hne]
  have hquot_eq : ∀ N : ℕ,
      (∏ k ∈ Finset.range (2 * N), (1 - (2 * z) ^ 2 / ((k : ℂ) + 1) ^ 2)) =
        (∏ m ∈ Finset.range N, (1 - z ^ 2 / ((m : ℂ) + 1) ^ 2)) *
        (∏ m ∈ Finset.range N, (1 - z ^ 2 / (((m : ℂ) + 1 / 2) ^ 2))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
      have hodd : (1 - (2 * z) ^ 2 / (((2 * N : ℕ) : ℂ) + 1) ^ 2) =
          (1 - z ^ 2 / (((N : ℂ) + 1 / 2) ^ 2)) := by
        push_cast
        have hden : (2 * (N : ℂ) + 1) = 2 * ((N : ℂ) + 1 / 2) := by ring
        rw [hden, mul_pow, mul_pow, mul_div_mul_left _ _ (by norm_num : ((2 : ℂ) ^ 2) ≠ 0)]
      have heven : (1 - (2 * z) ^ 2 / (((2 * N + 1 : ℕ) : ℂ) + 1) ^ 2) =
          (1 - z ^ 2 / ((N : ℂ) + 1) ^ 2) := by
        push_cast
        have hden : (2 * (N : ℂ) + 1 + 1) = 2 * ((N : ℂ) + 1) := by ring
        rw [hden, mul_pow, mul_pow, mul_div_mul_left _ _ (by norm_num : ((2 : ℂ) ^ 2) ≠ 0)]
      rw [hodd, heven]; ring
  have hlim_ne : Complex.sin (Real.pi * z) / (Real.pi * z) ≠ 0 := div_ne_zero hsin hpiz
  have hdiv := hsin_two.div hsin_even hlim_ne
  have hval : (Complex.sin (Real.pi * (2 * z)) / (Real.pi * (2 * z))) /
      (Complex.sin (Real.pi * z) / (Real.pi * z)) = Complex.cos (Real.pi * z) := by
    have h2 : Real.pi * (2 * z) = 2 * (Real.pi * z) := by ring
    rw [h2, Complex.sin_two_mul]; field_simp [hpiz, hsin]
  rw [hval] at hdiv
  have hev_ne : ∀ᶠ N in atTop,
      (∏ m ∈ Finset.range N, (1 - z ^ 2 / ((m : ℂ) + 1) ^ 2)) ≠ 0 :=
    hsin_even.eventually_ne hlim_ne
  refine hdiv.congr' (hev_ne.mono fun N hN ↦ ?_)
  change (∏ k ∈ Finset.range (2 * N), (1 - (2 * z) ^ 2 / ((k : ℂ) + 1) ^ 2)) /
      (∏ m ∈ Finset.range N, (1 - z ^ 2 / ((m : ℂ) + 1) ^ 2)) = _
  rw [hquot_eq N, mul_div_cancel_left₀ _ hN]

private lemma eq_of_hasSum_mul_pow_two_complex {a b : ℕ → ℂ} {g : ℝ → ℂ}
    (ha : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ a m * (q : ℂ) ^ (2 * m)) (g q))
    (hb : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ b m * (q : ℂ) ^ (2 * m)) (g q)) :
    ∀ m : ℕ, a m = b m := by
  have hre : ∀ m : ℕ, (a m).re = (b m).re := eq_of_hasSum_mul_pow_two_mul
    (g := fun q ↦ (g q).re)
    (fun hq0 hq1 ↦ (Complex.reCLM.hasSum (ha hq0 hq1)).congr_fun fun m ↦ by
      simp [← Complex.ofReal_pow])
    (fun hq0 hq1 ↦ (Complex.reCLM.hasSum (hb hq0 hq1)).congr_fun fun m ↦ by
      simp [← Complex.ofReal_pow])
  have him : ∀ m : ℕ, (a m).im = (b m).im := eq_of_hasSum_mul_pow_two_mul
    (g := fun q ↦ (g q).im)
    (fun hq0 hq1 ↦ (Complex.imCLM.hasSum (ha hq0 hq1)).congr_fun fun m ↦ by
      simp [← Complex.ofReal_pow])
    (fun hq0 hq1 ↦ (Complex.imCLM.hasSum (hb hq0 hq1)).congr_fun fun m ↦ by
      simp [← Complex.ofReal_pow])
  intro m; exact Complex.ext (hre m) (him m)

private lemma finAntidiagonal_succ_sum {s m : ℕ} (g : (Fin (s + 1) → ℕ) → ℂ) :
    (∑ n ∈ Finset.finAntidiagonal (s + 1) m, g n) =
      ∑ p ∈ Finset.antidiagonal m, ∑ t ∈ Finset.finAntidiagonal s p.2, g (Fin.cons p.1 t) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun n _ ↦ ⟨(n 0, ∑ j : Fin s, n j.succ), fun j ↦ n j.succ⟩)
    (fun n hn ↦ ?_) (fun n₁ _ n₂ _ h ↦ ?_) (fun b hb ↦ ?_) (fun n _ ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal]
    have hn' := Finset.mem_finAntidiagonal.mp hn
    rw [Fin.sum_univ_succ] at hn'; exact ⟨hn', trivial⟩
  · have h0 : n₁ 0 = n₂ 0 := congrArg (fun x ↦ x.1.1) h
    have htail : (fun j : Fin s ↦ n₁ j.succ) = (fun j : Fin s ↦ n₂ j.succ) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    funext i; exact Fin.cases h0 (fun j ↦ congrFun htail j) i
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hb
    refine ⟨Fin.cons b.1.1 b.2, ?_, ?_⟩
    · rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]; omega
    · refine Sigma.ext ?_ (heq_of_eq (funext fun j ↦ by simp))
      ext <;> [simp; simpa using hb.2]
  · congr 1; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Multi-factor Cauchy product (with absolute summability) for a `Fin s`-indexed product of
absolutely convergent complex power series in $q^2$. -/
private lemma hasSum_and_summable_norm_prod_fin_pow_two (s : ℕ) (f : Fin s → ℕ → ℂ) (q : ℝ)
    (hf : ∀ j : Fin s, Summable fun n : ℕ ↦ ‖f j n * (q : ℂ) ^ (2 * n)‖) :
    HasSum
        (fun m : ℕ ↦
          (∑ n ∈ Finset.finAntidiagonal s m, ∏ j : Fin s, f j (n j)) * (q : ℂ) ^ (2 * m))
        (∏ j : Fin s, ∑' n : ℕ, f j n * (q : ℂ) ^ (2 * n)) ∧
      Summable
        (fun m : ℕ ↦
          ‖(∑ n ∈ Finset.finAntidiagonal s m, ∏ j : Fin s, f j (n j)) * (q : ℂ) ^ (2 * m)‖) := by
  induction s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h0 :
        (fun m : ℕ ↦ (∑ n ∈ Finset.finAntidiagonal 0 m, (1 : ℂ)) * (q : ℂ) ^ (2 * m)) =
        fun m ↦ if m = 0 then 1 else 0 := by
      ext m
      cases m with
      | zero =>
        have hcard : (Finset.finAntidiagonal 0 0).card = 1 := by
          have : Finset.finAntidiagonal 0 0 = {Fin.elim0} := by
            ext n; rw [Finset.mem_finAntidiagonal, Finset.mem_singleton]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, true_iff]
            exact Subsingleton.elim _ _
          rw [this]; simp
        simp [hcard]
      | succ m =>
        have hempty : Finset.finAntidiagonal 0 (m + 1) = ∅ := by
          ext n; simp [Finset.mem_finAntidiagonal]
        simp [hempty]
    have hnorm :
        (fun m : ℕ ↦ ‖(∑ n ∈ Finset.finAntidiagonal 0 m, (1 : ℂ)) * (q : ℂ) ^ (2 * m)‖) =
        fun m ↦ if m = 0 then 1 else 0 := by
      ext m; rw [congrFun h0 m]; split_ifs <;> simp
    rw [h0, hnorm]
    exact ⟨hasSum_ite_eq 0 1, (hasSum_ite_eq 0 (1 : ℝ)).summable⟩
  | succ s ih =>
    obtain ⟨htail_sum, htail_norm⟩ := ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf 0) htail_norm
    have hsum_anti_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm (hf 0) htail_norm
    have hterm_eq : ∀ m : ℕ,
        (∑ p ∈ Finset.antidiagonal m,
          (f 0 p.1 * (q : ℂ) ^ (2 * p.1)) *
            ((∑ t ∈ Finset.finAntidiagonal s p.2, ∏ j : Fin s, f j.succ (t j)) *
              (q : ℂ) ^ (2 * p.2))) =
        (∑ n ∈ Finset.finAntidiagonal (s + 1) m, ∏ j : Fin (s + 1), f j (n j)) *
          (q : ℂ) ^ (2 * m) := by
      intro m
      rw [finAntidiagonal_succ_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      have hpow : (q : ℂ) ^ (2 * p.1) * (q : ℂ) ^ (2 * p.2) = (q : ℂ) ^ (2 * m) := by
        rw [← pow_add, show 2 * p.1 + 2 * p.2 = 2 * m by omega]
      calc (f 0 p.1 * (q : ℂ) ^ (2 * p.1)) *
              ((∏ j : Fin s, f j.succ (t j)) * (q : ℂ) ^ (2 * p.2))
          = f 0 p.1 * (∏ j : Fin s, f j.succ (t j)) *
              ((q : ℂ) ^ (2 * p.1) * (q : ℂ) ^ (2 * p.2)) := by ring
        _ = f 0 p.1 * (∏ j : Fin s, f j.succ (t j)) * (q : ℂ) ^ (2 * m) := by rw [hpow]
    have hsum_norm : Summable
        (fun m : ℕ ↦
          ‖(∑ n ∈ Finset.finAntidiagonal (s + 1) m, ∏ j : Fin (s + 1), f j (n j)) *
            (q : ℂ) ^ (2 * m)‖) :=
      hsum_anti_norm.congr fun m ↦ congrArg norm (hterm_eq m)
    refine ⟨?_, hsum_norm⟩
    rw [Fin.prod_univ_succ, ← htail_sum.tsum_eq, htsum_eq]
    have heq_t : (∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m,
          (f 0 p.1 * (q : ℂ) ^ (2 * p.1)) *
            ((∑ t ∈ Finset.finAntidiagonal s p.2, ∏ j : Fin s, f j.succ (t j)) *
              (q : ℂ) ^ (2 * p.2))) =
        ∑' m : ℕ,
          (∑ n ∈ Finset.finAntidiagonal (s + 1) m, ∏ j : Fin (s + 1), f j (n j)) *
            (q : ℂ) ^ (2 * m) :=
      tsum_congr hterm_eq
    rw [heq_t]
    exact hsum_norm.of_norm.hasSum

private lemma sin_mul_cos_div_series (A α : ℂ) (hA : A ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        ((-1 : ℂ) ^ n * (((1 + α) ^ (2 * n + 1) + (1 - α) ^ (2 * n + 1)) /
          (2 * ((2 * n + 1)! : ℂ)))) * A ^ (2 * n))
      (Complex.sin A / A * Complex.cos (α * A)) := by
  have htrig : Complex.sin A / A * Complex.cos (α * A) =
      (Complex.sin ((1 + α) * A) + Complex.sin ((1 - α) * A)) / (2 * A) := by
    rw [show (1 + α) * A = A + α * A by ring, show (1 - α) * A = A - α * A by ring,
      Complex.sin_add, Complex.sin_sub]
    field_simp [hA]
    ring
  rw [htrig]
  have h1 := Complex.hasSum_sin ((1 + α) * A)
  have h2 := Complex.hasSum_sin ((1 - α) * A)
  have hadd := (h1.add h2).div_const (2 * A)
  refine hadd.congr_fun fun n ↦ ?_
  rw [mul_pow, mul_pow, pow_succ]
  field_simp [hA]
  ring

/-- **Shen--He's theorem** (Shen--He 2021, Theorem 2):
for all integers $s \ge 1$ and $d \ge 1$,
$$\zeta(\{\overline{2s}\}_d) = c(s, d)\,\zeta(2sd)$$
where $c(s, d) = \mathrm{shenHeCoeff}\;s\;d$. -/
theorem eulerSum_replicate_neg_even {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (eulerSum (List.replicate d (SignedIndex.neg ⟨2 * s, by omega⟩)) : ℂ) =
      shenHeCoeff s d * riemannZeta ((2 * s * d : ℕ) : ℂ) := by
  let x : SignedIndex := SignedIndex.neg ⟨2 * s, by omega⟩
  let α : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (s : ℂ)))
  let ω : Fin s → ℂ := fun j ↦
    Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (2 * (s : ℂ)))
  let f : Fin s → ℕ → ℂ := fun j n ↦
    (-1 : ℂ) ^ n *
      (((1 + α) ^ (2 * n + 1) + (1 - α) ^ (2 * n + 1)) / (2 * ((2 * n + 1)! : ℂ))) *
      ((Real.pi : ℂ) / 2) ^ (2 * n) *
      Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)) ^ n
  let G : ℝ → ℂ := fun q ↦
    ∏ j : Fin s,
      Complex.sin (Real.pi * ((q : ℂ) / 2) * ω j) / (Real.pi * ((q : ℂ) / 2) * ω j) *
        Complex.cos (α * (Real.pi * ((q : ℂ) / 2) * ω j))
  -- Step 1: On `0 < q < 1`, the Euler-sum generating series equals `G q`.
  have ha : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasSum (fun m : ℕ ↦
        (if s ∣ m then (eulerSum (List.replicate (m / s) x) : ℂ) else 0) * (q : ℂ) ^ (2 * m))
        (G q) := by
    intro q hq0 hq1
    -- First show `HasSum (fun d ↦ eulerSum (replicate d x) * q^(2*s*d)) (G q)`.
    have hdom_le : ∀ (n k : ℕ),
        |multipleHarmonic n (List.replicate k x)| ≤ multipleZetaStar (List.replicate k 2) := by
      intro n k
      rw [multipleHarmonic_def]
      calc |∑ u : {u : Fin (List.replicate k x).length → Fin n // StrictAnti u},
              ∏ i : Fin (List.replicate k x).length,
                (List.replicate k x)[i].sgn ^ ((u.val i : ℕ) + 1) /
                  (((u.val i : ℕ) + 1 : ℝ) ^ (List.replicate k x)[i].abs)|
          ≤ ∑ u : {u : Fin (List.replicate k x).length → Fin n // StrictAnti u},
              |∏ i : Fin (List.replicate k x).length,
                (List.replicate k x)[i].sgn ^ ((u.val i : ℕ) + 1) /
                  (((u.val i : ℕ) + 1 : ℝ) ^ (List.replicate k x)[i].abs)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ unsignedHarmonicStar n (List.replicate k 2) := by
            rw [unsignedHarmonicStar_def]
            have hlen : (List.replicate k x).length = (List.replicate k 2).length := by simp
            let emb : {u : Fin (List.replicate k x).length → Fin n // StrictAnti u} ↪
                {u : Fin (List.replicate k 2).length → Fin n // Antitone u} :=
              ⟨fun u ↦ ⟨fun i ↦ u.val (i.cast hlen.symm), fun _ _ hij ↦ u.property.antitone hij⟩,
                fun u₁ u₂ h ↦ Subtype.ext (funext fun i ↦ by
                  simpa using congrFun (Subtype.mk.inj h) (i.cast hlen))⟩
            calc (∑ u : {u : Fin (List.replicate k x).length → Fin n // StrictAnti u}, _)
                ≤ ∑ u : {u : Fin (List.replicate k x).length → Fin n // StrictAnti u},
                    ∏ i : Fin (List.replicate k 2).length,
                      1 / (((u.val (i.cast hlen.symm) : ℕ) + 1 : ℝ) ^
                        (List.replicate k 2)[i]) := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  rw [Finset.abs_prod, ← (finCongr hlen).prod_comp]
                  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
                  have hle2 : 2 ≤ 2 * s := by omega
                  have hpos1 : (0 : ℝ) < ((u.val i : ℕ) : ℝ) + 1 := Nat.cast_add_one_pos _
                  have hge1 : (1 : ℝ) ≤ ((u.val i : ℕ) + 1 : ℝ) := by
                    linarith [Nat.cast_nonneg (α := ℝ) (u.val i : ℕ)]
                  have hpow :
                      (((u.val i : ℕ) + 1 : ℝ) ^ 2) ≤ (((u.val i : ℕ) + 1 : ℝ) ^ (2 * s)) :=
                    pow_le_pow_right₀ hge1 hle2
                  simp only [Fin.getElem_fin, List.getElem_replicate, abs_div, abs_pow]
                  have hsgn_abs : |x.sgn| = (1 : ℝ) := by
                    have : x.sgn = -1 := rfl; rw [this]; norm_num
                  have habs_x : x.abs = 2 * s := rfl
                  have hu_cast : ((u.val (Fin.cast hlen.symm ((finCongr hlen) i)) : ℕ) : ℝ) =
                      ((u.val i : ℕ) : ℝ) := by rfl
                  rw [hsgn_abs, one_pow, habs_x, hu_cast, abs_of_pos hpos1]
                  exact one_div_le_one_div_of_le (pow_pos hpos1 2) hpow
              _ = ∑ u ∈ Finset.univ.map emb,
                    ∏ i : Fin (List.replicate k 2).length,
                      1 / (((u.val i : ℕ) + 1 : ℝ) ^ (List.replicate k 2)[i]) := by
                  rw [Finset.sum_map]; rfl
              _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦
                  Finset.prod_nonneg fun _ _ ↦ by positivity
        _ ≤ multipleZetaStar (List.replicate k 2) :=
            unsignedHarmonicStar_le_multipleZetaStar
              (fun c hc ↦ by rw [List.eq_of_mem_replicate hc]; omega)
              (fun hne ↦ by cases k with | zero => exact (hne rfl).elim | succ _ => simp) n
    have hpt_lim : ∀ k : ℕ,
        Tendsto (fun n : ℕ ↦ (multipleHarmonic n (List.replicate k x) : ℂ))
          atTop (𝓝 (eulerSum (List.replicate k x) : ℂ)) := by
      intro k
      have hhead : ∀ hne : List.replicate k x ≠ [], 2 ≤ ((List.replicate k x).head hne).abs := by
        cases k with
        | zero => intro hne; exact (hne rfl).elim
        | succ _ =>
          intro _
          have hxabs : x.abs = 2 * s := rfl
          simp only [List.head_replicate, hxabs]
          omega
      have hlim := tendsto_multipleHarmonic hhead
      rw [← eulerSum_eq_tsum hhead] at hlim
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hlim
    have hq_pow_lt : q ^ s < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hq_pow_pos : 0 < q ^ s := pow_pos hq0 s
    have hdom_sum :
        Summable (fun k : ℕ ↦ multipleZetaStar (List.replicate k 2) * q ^ (2 * s * k)) := by
      have h := (hasSum_multipleZetaStar_replicate_two_real_sin hq_pow_pos hq_pow_lt).summable
      refine h.congr fun k ↦ ?_
      rw [← pow_mul, show s * (2 * k) = 2 * s * k by ring]
    have htannery : Tendsto
        (fun n : ℕ ↦
          ∑' k : ℕ, (multipleHarmonic n (List.replicate k x) : ℂ) * (q : ℂ) ^ (2 * s * k))
        atTop
        (𝓝 (∑' k : ℕ, (eulerSum (List.replicate k x) : ℂ) * (q : ℂ) ^ (2 * s * k))) := by
      refine tendsto_tsum_of_dominated_convergence hdom_sum
        (fun k ↦ (hpt_lim k).mul_const ((q : ℂ) ^ (2 * s * k))) ?_
      filter_upwards with n k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_right (hdom_le n k) (pow_nonneg hq0.le _)
    have htsum_eq_prod : ∀ n : ℕ,
        (∑' k : ℕ, (multipleHarmonic n (List.replicate k x) : ℂ) * (q : ℂ) ^ (2 * s * k)) =
          ∏ k ∈ Finset.range n,
            (1 + (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ (2 * s) / (((k + 1 : ℕ) : ℂ) ^ (2 * s))) := by
      intro n
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · exact sum_multipleHarmonic_replicate_neg_even s hs n q
      · intro k hk
        have hgt : n < k := Nat.lt_of_not_ge fun hle ↦ hk (Finset.mem_range.mpr (by omega))
        simp [multipleHarmonic_of_lt_length (by simpa using hgt : n < (List.replicate k x).length)]
    simp_rw [htsum_eq_prod] at htannery
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have htannery_2N := htannery.comp h2N
    have hprod_2N_eq : ∀ N : ℕ,
        (∏ k ∈ Finset.range (2 * N),
          (1 + (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ (2 * s) / (((k + 1 : ℕ) : ℂ) ^ (2 * s)))) =
        ∏ j : Fin s,
          ((∏ m ∈ Finset.range N, (1 - (((q : ℂ) / 2) * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2)) *
           (∏ m ∈ Finset.range N,
             (1 - (((q : ℂ) / 2) * (ω j * α)) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2)))) := by
      have heven_fac : ∀ m : ℕ,
          (∏ j : Fin s, (1 - (((q : ℂ) / 2) * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2)) =
            1 + (q : ℂ) ^ (2 * s) / (((2 * m + 1 : ℕ) : ℂ) + 1) ^ (2 * s) := by
        intro m
        have harg : ∀ j : Fin s,
            (((q : ℂ) / 2) * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2 =
              (((q : ℂ) / 2) ^ 2 / ((m : ℂ) + 1) ^ 2) *
                Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)) := by
          intro j
          rw [mul_pow, div_mul_eq_mul_div, ← Complex.exp_natCast_mul]
          congr 2
          have h2 :
              (2 : ℂ) * (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (2 * (s : ℂ))) =
              Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ) := by
            have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hs_ne]
          simpa [ω] using congrArg Complex.exp h2
        simp_rw [harg]
        rw [prod_one_sub_exp_odd_eq_one_add_pow s hs]
        congr 1
        rw [div_pow, ← pow_mul, ← pow_mul, div_pow]
        have hden : ((2 * m + 1 : ℕ) : ℂ) + 1 = 2 * ((m : ℂ) + 1) := by push_cast; ring
        rw [hden, mul_pow]
        field_simp
      have hodd_fac : ∀ m : ℕ,
          (∏ j : Fin s, (1 - (((q : ℂ) / 2) * (ω j * α)) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2))) =
            1 - (q : ℂ) ^ (2 * s) / (((2 * m : ℕ) : ℂ) + 1) ^ (2 * s) := by
        intro m
        have harg : ∀ j : Fin s,
            (((q : ℂ) / 2) * (ω j * α)) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2) =
              (((q : ℂ) / 2) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2)) *
                Complex.exp (2 * Real.pi * Complex.I * ((j.val + 1 : ℕ) : ℂ) / (s : ℂ)) := by
          intro j
          rw [mul_pow, div_mul_eq_mul_div]
          congr 2
          have hωα : ω j * α =
              Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) +
                Real.pi * Complex.I / (2 * (s : ℂ))) := by
            dsimp only [ω, α]
            rw [Complex.exp_add]
          rw [hωα, ← Complex.exp_natCast_mul]
          congr 1
          have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hs_ne]
          ring
        simp_rw [harg]
        rw [prod_one_sub_exp_even_eq_one_sub_pow s hs]
        congr 1
        rw [div_pow, ← pow_mul, ← pow_mul, div_pow]
        have hden : ((2 * m : ℕ) : ℂ) + 1 = 2 * ((m : ℂ) + 1 / 2) := by push_cast; ring
        rw [hden, mul_pow]
        field_simp
      intro N
      rw [Finset.prod_mul_distrib]
      have hcomm1 :
          (∏ j : Fin s, ∏ m ∈ Finset.range N, (1 - (((q : ℂ) / 2) * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2)) =
          ∏ m ∈ Finset.range N, ∏ j : Fin s, (1 - (((q : ℂ) / 2) * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2) :=
        Finset.prod_comm
      have hcomm2 :
          (∏ j : Fin s, ∏ m ∈ Finset.range N,
            (1 - (((q : ℂ) / 2) * (ω j * α)) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2))) =
          ∏ m ∈ Finset.range N, ∏ j : Fin s,
            (1 - (((q : ℂ) / 2) * (ω j * α)) ^ 2 / (((m : ℂ) + 1 / 2) ^ 2)) :=
        Finset.prod_comm
      rw [hcomm1, hcomm2]
      simp_rw [heven_fac, hodd_fac]
      clear hcomm1 hcomm2
      induction N with
      | zero => simp
      | succ N ihN =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.prod_range_succ,
          Finset.prod_range_succ, ihN, Finset.prod_range_succ, Finset.prod_range_succ]
        have hodd_sign : (-1 : ℂ) ^ (2 * N + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        have heven_sign : (-1 : ℂ) ^ (2 * N + 1 + 1) = 1 := by
          rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]; norm_num
        rw [hodd_sign, heven_sign]
        push_cast
        ring
    have hlim_G : Tendsto
        (fun N : ℕ ↦ ∏ k ∈ Finset.range (2 * N),
          (1 + (-1 : ℂ) ^ (k + 1) * (q : ℂ) ^ (2 * s) / (((k + 1 : ℕ) : ℂ) ^ (2 * s))))
        atTop (𝓝 (G q)) := by
      simp_rw [hprod_2N_eq]
      refine tendsto_finset_prod_local Finset.univ fun j _ ↦ ?_
      have hω_ne : ω j ≠ 0 := Complex.exp_ne_zero _
      have hα_ne : α ≠ 0 := Complex.exp_ne_zero _
      have hq_ne : (q : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') (by norm_num)
      have hz1_ne : (q : ℂ) / 2 * ω j ≠ 0 := mul_ne_zero hq_ne hω_ne
      have hz2_ne : (q : ℂ) / 2 * (ω j * α) ≠ 0 := mul_ne_zero hq_ne (mul_ne_zero hω_ne hα_ne)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hsin_ne : Complex.sin (Real.pi * ((q : ℂ) / 2 * (ω j * α))) ≠ 0 := by
        intro hzero
        rw [Complex.sin_eq_zero_iff] at hzero
        obtain ⟨k, hk⟩ := hzero
        have hnorm : ‖(k : ℂ) * Real.pi‖ = ‖Real.pi * ((q : ℂ) / 2 * (ω j * α))‖ :=
          congrArg norm hk.symm
        have hnorm_ω : ‖ω j‖ = 1 := by
          dsimp only [ω]
          have : Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (2 * (s : ℂ)) =
              (((Real.pi * (2 * j.val + 1 : ℕ) / (2 * s) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hnorm_α : ‖α‖ = 1 := by
          dsimp only [α]
          have : Real.pi * Complex.I / (2 * (s : ℂ)) =
              (((Real.pi / (2 * s) : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, hnorm_ω, hnorm_α, mul_one, mul_one,
          Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
          Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg hq0.le, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hnorm
        have hlt : |(k : ℝ)| < 1 := by
          have : |(k : ℝ)| * Real.pi = Real.pi * (q / 2) := hnorm
          nlinarith [Real.pi_pos]
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            exact_mod_cast Int.one_le_abs hk_ne
          linarith
        rw [hk0, Int.cast_zero, zero_mul] at hk
        exact mul_ne_zero hpi_ne hz2_ne hk
      have h1 : Tendsto
          (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 - ((q : ℂ) / 2 * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2))
          atTop (𝓝 (Complex.sin (Real.pi * ((q : ℂ) / 2) * ω j) /
            (Real.pi * ((q : ℂ) / 2) * ω j))) := by
        have hpz : Real.pi * ((q : ℂ) / 2 * ω j) ≠ 0 := mul_ne_zero hpi_ne hz1_ne
        have hlim := (Complex.tendsto_euler_sin_prod ((q : ℂ) / 2 * ω j)).div_const
          (Real.pi * ((q : ℂ) / 2 * ω j))
        have hcong : ∀ N : ℕ,
            (∏ m ∈ Finset.range N, (1 - ((q : ℂ) / 2 * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2)) =
              (Real.pi * ((q : ℂ) / 2 * ω j) *
                ∏ m ∈ Finset.range N, (1 - ((q : ℂ) / 2 * ω j) ^ 2 / ((m : ℂ) + 1) ^ 2)) /
              (Real.pi * ((q : ℂ) / 2 * ω j)) := fun N ↦ (mul_div_cancel_left₀ _ hpz).symm
        simpa only [mul_assoc] using hlim.congr fun N ↦ (hcong N).symm
      have h2 := tendsto_euler_cos_prod hz2_ne hsin_ne
      have hmul := h1.mul h2
      have harg_eq : Complex.cos (Real.pi * ((q : ℂ) / 2 * (ω j * α))) =
          Complex.cos (α * (Real.pi * ((q : ℂ) / 2) * ω j)) := by ring_nf
      rw [harg_eq] at hmul
      exact hmul.congr fun N ↦ by ring_nf
    have hval := tendsto_nhds_unique htannery_2N hlim_G
    have hsum_k :
        Summable (fun k : ℕ ↦ (eulerSum (List.replicate k x) : ℂ) * (q : ℂ) ^ (2 * s * k)) := by
      refine Summable.of_norm_bounded hdom_sum fun k ↦ ?_
      have hle_k : |eulerSum (List.replicate k x)| ≤ multipleZetaStar (List.replicate k 2) := by
        have hlim_abs : Tendsto (fun n : ℕ ↦ ‖(multipleHarmonic n (List.replicate k x) : ℂ)‖)
            atTop (𝓝 ‖(eulerSum (List.replicate k x) : ℂ)‖) :=
          continuous_norm.continuousAt.tendsto.comp (hpt_lim k)
        rw [Complex.norm_real, Real.norm_eq_abs] at hlim_abs
        refine le_of_tendsto' hlim_abs fun n ↦ ?_
        simpa [Complex.norm_real, Real.norm_eq_abs] using hdom_le n k
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le]
      exact mul_le_mul_of_nonneg_right hle_k (pow_nonneg hq0.le _)
    have hhas :
        HasSum (fun k : ℕ ↦ (eulerSum (List.replicate k x) : ℂ) * (q : ℂ) ^ (2 * s * k)) (G q) :=
      hval ▸ hsum_k.hasSum
    have hinj : Function.Injective (fun k : ℕ ↦ s * k) := mul_right_injective₀ (by omega : s ≠ 0)
    rw [← hinj.hasSum_iff (f := fun m : ℕ ↦
        (if s ∣ m then (eulerSum (List.replicate (m / s) x) : ℂ) else 0) * (q : ℂ) ^ (2 * m))]
    · refine hhas.congr_fun fun k ↦ ?_
      have hdiv : s * k / s = k := Nat.mul_div_cancel_left k (by omega)
      simp [dvd_mul_right, hdiv, mul_assoc]
    · intro m hm
      have hndvd : ¬ s ∣ m := fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
      simp [hndvd]
  -- Step 2: On `0 < q < 1`, the Cauchy product of the `s` trigonometric series equals `G q`.
  have hb : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasSum
        (fun m : ℕ ↦
          (∑ n ∈ Finset.finAntidiagonal s m, ∏ j : Fin s, f j (n j)) * (q : ℂ) ^ (2 * m))
        (G q) := by
    intro q hq0 hq1
    have hfactor : ∀ j : Fin s,
        HasSum (fun n : ℕ ↦ f j n * (q : ℂ) ^ (2 * n))
          (Complex.sin (Real.pi * ((q : ℂ) / 2) * ω j) / (Real.pi * ((q : ℂ) / 2) * ω j) *
            Complex.cos (α * (Real.pi * ((q : ℂ) / 2) * ω j))) := by
      intro j
      have hA : Real.pi * ((q : ℂ) / 2) * ω j ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (div_ne_zero (Complex.ofReal_ne_zero.mpr hq0.ne') (by norm_num))) (Complex.exp_ne_zero _)
      refine (sin_mul_cos_div_series (Real.pi * ((q : ℂ) / 2) * ω j) α hA).congr_fun fun n ↦ ?_
      have hω2 : (ω j) ^ (2 * n) =
          Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)) ^ n := by
        rw [pow_mul, ← Complex.exp_natCast_mul]
        congr 1
        show Complex.exp
          ((2 : ℕ) * (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (2 * (s : ℂ)))) = _
        congr 1; have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hs_ne]
      have hA2 : (Real.pi * ((q : ℂ) / 2) * ω j) ^ (2 * n) =
          ((Real.pi : ℂ) / 2) ^ (2 * n) * (q : ℂ) ^ (2 * n) * (ω j) ^ (2 * n) := by
        rw [show Real.pi * ((q : ℂ) / 2) * ω j = ((Real.pi : ℂ) / 2) * (q : ℂ) * ω j by ring,
          mul_pow, mul_pow]
      rw [hA2, hω2]; ring
    have hnorm_sum : ∀ j : Fin s, Summable fun n : ℕ ↦ ‖f j n * (q : ℂ) ^ (2 * n)‖ := by
      intro j
      have hexp_sum : Summable fun m : ℕ ↦ (2 * Real.pi) ^ m / (Nat.factorial m : ℝ) :=
        (NormedSpace.expSeries_div_hasSum_exp (2 * Real.pi)).summable
      have hnorm_α : ‖α‖ = 1 := by
        dsimp only [α]
        have : Real.pi * Complex.I / (2 * (s : ℂ)) =
            (((Real.pi / (2 * s) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hnorm_e :
          ‖Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ))‖ = 1 := by
        have : Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ) =
            (((Real.pi * (2 * j.val + 1 : ℕ) / s : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hodd_sum : Summable fun n : ℕ ↦ (2 * Real.pi) ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) :=
        hexp_sum.comp_injective (fun a b h ↦ by omega)
      refine hodd_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, hnorm_e, one_pow, mul_one,
        norm_div, norm_mul, Complex.norm_natCast, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
        norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have htri : ‖(1 + α) ^ (2 * n + 1) + (1 - α) ^ (2 * n + 1)‖ ≤ 2 * (2 : ℝ) ^ (2 * n + 1) := by
        have h1a : ‖1 + α‖ ≤ 2 := by
          calc ‖1 + α‖ ≤ ‖(1 : ℂ)‖ + ‖α‖ := norm_add_le _ _
            _ = 2 := by rw [norm_one, hnorm_α]; norm_num
        have h2a : ‖1 - α‖ ≤ 2 := by
          calc ‖1 - α‖ ≤ ‖(1 : ℂ)‖ + ‖α‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, hnorm_α]; norm_num
        calc ‖(1 + α) ^ (2 * n + 1) + (1 - α) ^ (2 * n + 1)‖
            ≤ ‖(1 + α) ^ (2 * n + 1)‖ + ‖(1 - α) ^ (2 * n + 1)‖ := norm_add_le _ _
          _ = ‖1 + α‖ ^ (2 * n + 1) + ‖1 - α‖ ^ (2 * n + 1) := by rw [norm_pow, norm_pow]
          _ ≤ 2 ^ (2 * n + 1) + 2 ^ (2 * n + 1) :=
                add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1a _)
                  (pow_le_pow_left₀ (norm_nonneg _) h2a _)
          _ = 2 * (2 : ℝ) ^ (2 * n + 1) := by ring
      have hq_le1 : q ^ (2 * n) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hpi_le : (Real.pi / 2) ^ (2 * n) ≤ Real.pi ^ (2 * n + 1) := by
        have h1 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
        have h2 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        calc (Real.pi / 2) ^ (2 * n) ≤ Real.pi ^ (2 * n) := pow_le_pow_left₀ (by positivity) h1 _
          _ ≤ Real.pi ^ (2 * n) * Real.pi := le_mul_of_one_le_right (by positivity) h2
          _ = Real.pi ^ (2 * n + 1) := by rw [pow_succ]
      calc ‖(1 + α) ^ (2 * n + 1) + (1 - α) ^ (2 * n + 1)‖ / (2 * ((2 * n + 1)! : ℝ)) *
              (Real.pi / 2) ^ (2 * n) * q ^ (2 * n)
          ≤ (2 * (2 : ℝ) ^ (2 * n + 1)) / (2 * ((2 * n + 1)! : ℝ)) *
              Real.pi ^ (2 * n + 1) * 1 := by gcongr
        _ = (2 * Real.pi) ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
            rw [mul_one, mul_pow]; field_simp
    have hprod := (hasSum_and_summable_norm_prod_fin_pow_two s f q hnorm_sum).1
    have htsum_eq : (∏ j : Fin s, ∑' n : ℕ, f j n * (q : ℂ) ^ (2 * n)) = G q :=
      Finset.prod_congr rfl fun j _ ↦ (hfactor j).tsum_eq
    rwa [htsum_eq] at hprod
  -- Step 3: Extract the `m = s * d` coefficient!
  have hcoeff := eq_of_hasSum_mul_pow_two_complex ha hb (s * d)
  have hdiv : s * d / s = d := Nat.mul_div_cancel_left d (by omega)
  simp only [dvd_mul_right, ↓reduceIte, hdiv] at hcoeff
  rw [hcoeff]
  -- Step 4: Simplify the product `∏ j, f j (n j)` and compare with `riemannZeta_two_mul_nat`.
  have hprod_f : ∀ n ∈ Finset.finAntidiagonal s (s * d),
      (∏ j : Fin s, f j (n j)) =
        (-1 : ℂ) ^ (s * d) * ((Real.pi : ℂ) / 2) ^ (2 * (s * d)) *
          ((∏ j : Fin s,
              ((1 + α) ^ (2 * n j + 1) + (1 - α) ^ (2 * n j + 1)) /
                (2 * ((2 * n j + 1)! : ℂ))) *
            Complex.exp ((Real.pi * Complex.I / (s : ℂ)) *
              ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * n j)) := by
    intro n hn
    have hsum_n : ∑ j : Fin s, n j = s * d := Finset.mem_finAntidiagonal.mp hn
    dsimp only [f]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hneg1 : (∏ j : Fin s, (-1 : ℂ) ^ n j) = (-1 : ℂ) ^ (s * d) := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_n]
    have hpi2 : (∏ j : Fin s, ((Real.pi : ℂ) / 2) ^ (2 * n j)) =
        ((Real.pi : ℂ) / 2) ^ (2 * (s * d)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_n]
    have hexp :
        (∏ j : Fin s,
          Complex.exp (Real.pi * Complex.I * ((2 * j.val + 1 : ℕ) : ℂ) / (s : ℂ)) ^ n j) =
        Complex.exp ((Real.pi * Complex.I / (s : ℂ)) *
          ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * n j) := by
      simp_rw [← Complex.exp_natCast_mul]
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hneg1, hpi2, hexp]; ring
  rw [Finset.sum_congr rfl hprod_f, ← Finset.mul_sum]
  rw [shenHeCoeff_def]
  have hsd_ne : s * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hzeta := riemannZeta_two_mul_nat hsd_ne
  rw [show ((2 * s * d : ℕ) : ℂ) = ((2 * (s * d) : ℕ) : ℂ) by rw [mul_assoc],
    show (2 * s * d)! = (2 * (s * d))! by rw [mul_assoc],
    show bernoulli (2 * s * d) = bernoulli (2 * (s * d)) by rw [mul_assoc]]
  have hzeta_cast : riemannZeta ((2 * (s * d) : ℕ) : ℂ) = riemannZeta (2 * ((s * d : ℕ) : ℂ)) := by
    push_cast; rfl
  rw [hzeta_cast, hzeta]
  have hzeta_ne : riemannZeta (2 * ((s * d : ℕ) : ℂ)) ≠ 0 := by
    have hgt : 2 ≤ 2 * (s * d) := by omega
    have hre : (riemannZeta ((2 * (s * d) : ℕ) : ℂ)).re = mzv [2 * (s * d)] :=
      (mzv_singleton_eq_riemannZeta_re hgt).symm
    have hpos : 0 < mzv [2 * (s * d)] := by
      rw [mzv_singleton]
      have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (s * d)))) := by
        have hk1 : (1 : ℝ) < ((2 * (s * d) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 < 2 * (s * d))
        have hnat := (Real.summable_nat_rpow_inv.mpr hk1).comp_injective Nat.succ_injective
        refine hnat.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_natCast, one_div]
      exact lt_of_lt_of_le (by positivity) (Summable.le_tsum hsum 0 fun _ _ ↦ by positivity)
    intro hz0; rw [hzeta_cast, hz0, Complex.zero_re] at hre; linarith
  have hB_ne : (bernoulli (2 * (s * d)) : ℂ) ≠ 0 := by
    intro hB0; have hzero : riemannZeta (2 * ((s * d : ℕ) : ℂ)) = 0 := by rw [hzeta, hB0]; simp
    exact hzeta_ne hzero
  have hfac_ne : (((2 * (s * d))! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow16 : (16 : ℂ) ^ (s * d) = (2 : ℂ) ^ (2 * (s * d)) * (2 : ℂ) ^ (2 * (s * d)) := by
    rw [show (16 : ℂ) = (2 : ℂ) ^ 4 by norm_num, ← pow_mul, ← pow_add,
      show 2 * (s * d) + 2 * (s * d) = 4 * (s * d) by ring]
  dsimp only
  have hpref :
      (-2 * ((2 * (s * d))! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * (s * d)) : ℂ)) *
        ((-1 : ℂ) ^ (s * d + 1) * 2 ^ (2 * (s * d) - 1) * (Real.pi : ℂ) ^ (2 * (s * d)) *
          (bernoulli (2 * (s * d)) : ℂ) / ((2 * (s * d))! : ℂ)) =
      (-1 : ℂ) ^ (s * d) * ((Real.pi : ℂ) / 2) ^ (2 * (s * d)) := by
    have h2sub : (2 : ℂ) * (2 : ℂ) ^ (2 * (s * d) - 1) = (2 : ℂ) ^ (2 * (s * d)) := by
      rw [← pow_succ', show 2 * (s * d) - 1 + 1 = 2 * (s * d) by omega]
    rw [pow_succ, div_pow, hpow16, show (-2 : ℂ) = -((2 : ℂ)) by ring]
    have h2pow_ne : (2 : ℂ) ^ (2 * (s * d)) ≠ 0 := pow_ne_zero _ (by norm_num)
    calc -(2 : ℂ) * ((2 * (s * d))! : ℂ) /
            (((2 : ℂ) ^ (2 * (s * d)) * (2 : ℂ) ^ (2 * (s * d))) * (bernoulli (2 * (s * d)) : ℂ)) *
          ((-1 : ℂ) ^ (s * d) * (-1) * (2 : ℂ) ^ (2 * (s * d) - 1) *
            (Real.pi : ℂ) ^ (2 * (s * d)) * (bernoulli (2 * (s * d)) : ℂ) /
            ((2 * (s * d))! : ℂ))
        = (2 * (2 : ℂ) ^ (2 * (s * d) - 1)) * (-1 : ℂ) ^ (s * d) *
            (Real.pi : ℂ) ^ (2 * (s * d)) * ((2 * (s * d))! : ℂ) * (bernoulli (2 * (s * d)) : ℂ) /
            (((2 : ℂ) ^ (2 * (s * d)) * (2 : ℂ) ^ (2 * (s * d))) *
              ((bernoulli (2 * (s * d)) : ℂ) * ((2 * (s * d))! : ℂ))) := by ring
      _ = (2 : ℂ) ^ (2 * (s * d)) * (-1 : ℂ) ^ (s * d) * (Real.pi : ℂ) ^ (2 * (s * d)) *
            ((2 * (s * d))! : ℂ) * (bernoulli (2 * (s * d)) : ℂ) /
            (((2 : ℂ) ^ (2 * (s * d)) * (2 : ℂ) ^ (2 * (s * d))) *
              ((bernoulli (2 * (s * d)) : ℂ) * ((2 * (s * d))! : ℂ))) := by rw [h2sub]
      _ = (-1 : ℂ) ^ (s * d) * ((Real.pi : ℂ) ^ (2 * (s * d)) / (2 : ℂ) ^ (2 * (s * d))) := by
            field_simp [hB_ne, hfac_ne, h2pow_ne]
  have hrhs_rew :
      (-2 * ((2 * (s * d))! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * (s * d)) : ℂ)) *
        (∑ x_1 ∈ Finset.finAntidiagonal s (s * d),
          (∏ j : Fin s, ((1 + α) ^ (2 * x_1 j + 1) + (1 - α) ^ (2 * x_1 j + 1)) /
            (2 * ((2 * x_1 j + 1)! : ℂ))) *
          Complex.exp (Real.pi * Complex.I / (s : ℂ) *
            ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * (x_1 j : ℂ))) *
        ((-1 : ℂ) ^ (s * d + 1) * 2 ^ (2 * (s * d) - 1) * (Real.pi : ℂ) ^ (2 * (s * d)) *
          (bernoulli (2 * (s * d)) : ℂ) / ((2 * (s * d))! : ℂ)) =
      ((-2 * ((2 * (s * d))! : ℂ)) / ((16 : ℂ) ^ (s * d) * (bernoulli (2 * (s * d)) : ℂ)) *
        ((-1 : ℂ) ^ (s * d + 1) * 2 ^ (2 * (s * d) - 1) * (Real.pi : ℂ) ^ (2 * (s * d)) *
          (bernoulli (2 * (s * d)) : ℂ) / ((2 * (s * d))! : ℂ))) *
        ∑ x_1 ∈ Finset.finAntidiagonal s (s * d),
          (∏ j : Fin s, ((1 + α) ^ (2 * x_1 j + 1) + (1 - α) ^ (2 * x_1 j + 1)) /
            (2 * ((2 * x_1 j + 1)! : ℂ))) *
          Complex.exp (Real.pi * Complex.I / (s : ℂ) *
            ∑ j : Fin s, ((2 * j.val + 1 : ℕ) : ℂ) * (x_1 j : ℂ)) := by ring
  rw [hrhs_rew, hpref]

end GeneratingFunction

section Rationality

private lemma riemannZeta_nat_ne_zero {k : ℕ} (hk : 2 ≤ k) : riemannZeta (k : ℂ) ≠ 0 := by
  intro hz0
  have hre : (riemannZeta (k : ℂ)).re = mzv [k] := (mzv_singleton_eq_riemannZeta_re hk).symm
  have hpos : 0 < mzv [k] := by
    rw [mzv_singleton]
    have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ k)) := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hnat := (Real.summable_nat_rpow_inv.mpr hk1).comp_injective Nat.succ_injective
      refine hnat.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_natCast, one_div]
    exact lt_of_lt_of_le (by positivity) (Summable.le_tsum hsum 0 fun _ _ ↦ by positivity)
  rw [hz0, Complex.zero_re] at hre; linarith

private lemma multipleHarmonic_newton_identity (s : ℕ) (hs : 1 ≤ s) (N d : ℕ) :
    let x : SignedIndex := SignedIndex.neg ⟨2 * s, by omega⟩
    ((d + 1 : ℕ) : ℝ) * multipleHarmonic N (List.replicate (d + 1) x) =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ k *
          (∑ m ∈ Finset.range N,
            (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
          multipleHarmonic N (List.replicate (d - k) x) := by
  intro x
  induction N generalizing d with
  | zero => simp [multipleHarmonic_zero_of_ne_nil]
  | succ N ih =>
    let a : ℝ := (-1 : ℝ) ^ (N + 1) / (((N + 1 : ℕ) : ℝ) ^ (2 * s))
    have hstep : ∀ j : ℕ,
        multipleHarmonic (N + 1) (List.replicate (j + 1) x) =
          multipleHarmonic N (List.replicate (j + 1) x) +
            a * multipleHarmonic N (List.replicate j x) :=
      fun j ↦ multipleHarmonic_replicate_neg_succ s hs N j
    rw [hstep d, mul_add]
    have hrhs_split :
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ k *
            (∑ m ∈ Finset.range (N + 1),
              (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
            multipleHarmonic (N + 1) (List.replicate (d - k) x)) =
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ k *
            (∑ m ∈ Finset.range N,
              (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
            multipleHarmonic (N + 1) (List.replicate (d - k) x)) +
        ∑ k ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ k * a ^ (k + 1) * multipleHarmonic (N + 1) (List.replicate (d - k) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_range_succ]; ring
    rw [hrhs_split]
    have hfirst :
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ k *
            (∑ m ∈ Finset.range N,
              (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
            multipleHarmonic (N + 1) (List.replicate (d - k) x)) =
        ((d + 1 : ℕ) : ℝ) * multipleHarmonic N (List.replicate (d + 1) x) +
          a * ((d : ℕ) : ℝ) * multipleHarmonic N (List.replicate d x) := by
      cases d with
      | zero =>
        have ih0 := ih 0
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] at ih0 ⊢
        simpa [multipleHarmonic_nil] using ih0.symm
      | succ d' =>
        rw [Finset.sum_range_succ, Nat.sub_self, List.replicate_zero, multipleHarmonic_nil]
        have hsplit_inner :
            (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k *
                (∑ m ∈ Finset.range N,
                  (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
                multipleHarmonic (N + 1) (List.replicate (d' + 1 - k) x)) =
            (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k *
                (∑ m ∈ Finset.range N,
                  (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
                multipleHarmonic N (List.replicate (d' + 1 - k) x)) +
            a * ∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k *
                (∑ m ∈ Finset.range N,
                  (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
                multipleHarmonic N (List.replicate (d' - k) x) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hklt : k < d' + 1 := Finset.mem_range.mp hk
          rw [show d' + 1 - k = (d' - k) + 1 by omega, hstep (d' - k)]; ring
        rw [hsplit_inner, ← ih d']
        have ih_succ := ih (d' + 1)
        rw [Finset.sum_range_succ, Nat.sub_self, List.replicate_zero,
          multipleHarmonic_nil] at ih_succ
        linarith
    have hsecond :
        (∑ k ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ k * a ^ (k + 1) * multipleHarmonic (N + 1) (List.replicate (d - k) x)) =
        a * multipleHarmonic N (List.replicate d x) := by
      cases d with
      | zero => simp [multipleHarmonic_nil]
      | succ d' =>
        rw [Finset.sum_range_succ, Nat.sub_self, List.replicate_zero, multipleHarmonic_nil]
        have hstep_sum :
            (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * a ^ (k + 1) *
                multipleHarmonic (N + 1) (List.replicate (d' + 1 - k) x)) =
            (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * a ^ (k + 1) *
                multipleHarmonic N (List.replicate (d' + 1 - k) x)) -
            ∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ (k + 1) * a ^ (k + 2) *
                multipleHarmonic N (List.replicate (d' - k) x) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hklt : k < d' + 1 := Finset.mem_range.mp hk
          rw [show d' + 1 - k = (d' - k) + 1 by omega, hstep (d' - k), pow_succ, pow_succ]; ring
        rw [hstep_sum]
        have hshift1 :
            (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * a ^ (k + 1) * multipleHarmonic N (List.replicate (d' + 1 - k) x)) =
            a * multipleHarmonic N (List.replicate (d' + 1) x) +
            ∑ k ∈ Finset.range d',
              (-1 : ℝ) ^ (k + 1) * a ^ (k + 2) *
                multipleHarmonic N (List.replicate (d' - k) x) := by
          rw [Finset.sum_range_succ' _ d']
          simp only [pow_zero, one_mul, zero_add, pow_one, Nat.sub_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show d' + 1 - (k + 1) = d' - k by omega, show 1 + (k + 1) = k + 2 by omega]
        rw [hshift1, Finset.sum_range_succ _ d', Nat.sub_self, List.replicate_zero,
          multipleHarmonic_nil]
        ring
    rw [hfirst, hsecond]; push_cast; ring

/-- **Rationality of the Shen--He coefficient**: for all $s \ge 1$ and $d \ge 1$, there exists a
rational number $c \in \mathbb{Q}$ such that `(c : ℂ) = shenHeCoeff s d` (and
`eulerSum (List.replicate d (.neg (2 * s))) = c * (riemannZeta (2 * s * d)).re`). -/
theorem exists_rat_eq_shenHeCoeff {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ c : ℚ, (c : ℂ) = shenHeCoeff s d := by
  let x : SignedIndex := SignedIndex.neg ⟨2 * s, by omega⟩
  have hpi_rat : ∀ k : ℕ, ∃ q : ℚ,
      eulerSum (List.replicate k x) = (q : ℝ) * Real.pi ^ (2 * s * k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact ⟨1, by simp⟩
      | succ d' =>
        have hhead : ∀ j : ℕ, ∀ hne : List.replicate j x ≠ [],
            2 ≤ ((List.replicate j x).head hne).abs := by
          intro j hne
          cases j with
          | zero => exact (hne rfl).elim
          | succ _ =>
            have hxabs : x.abs = 2 * s := rfl
            simp only [List.head_replicate, hxabs]; omega
        have hlim_H : ∀ j : ℕ, Tendsto (fun N : ℕ ↦ multipleHarmonic N (List.replicate j x))
            atTop (𝓝 (eulerSum (List.replicate j x))) := by
          intro j
          have h := tendsto_multipleHarmonic (hhead j)
          rwa [← eulerSum_eq_tsum (hhead j)] at h
        have hlim_P : ∀ j : ℕ,
            ∃ P : ℝ, (∃ r : ℚ, P = (r : ℝ) * Real.pi ^ (2 * s * (j + 1))) ∧
              Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
                (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (j + 1)))
                atTop (𝓝 P) := by
          intro j
          have h2sj : 2 ≤ 2 * s * (j + 1) := by nlinarith
          have h2sj_ne : s * (j + 1) ≠ 0 := by positivity
          have hz_pi : ∃ r₀ : ℚ, (riemannZeta ((2 * s * (j + 1) : ℕ) : ℂ)).re =
              (r₀ : ℝ) * Real.pi ^ (2 * s * (j + 1)) := by
            have h := riemannZeta_two_mul_nat h2sj_ne
            have heq_arg : (2 * ((s * (j + 1) : ℕ) : ℂ)) = ((2 * s * (j + 1) : ℕ) : ℂ) := by
              push_cast; ring
            rw [heq_arg] at h
            refine ⟨(-1 : ℚ) ^ (s * (j + 1) + 1) * (2 : ℚ) ^ (2 * (s * (j + 1)) - 1) *
              bernoulli (2 * (s * (j + 1))) / ((2 * (s * (j + 1)))! : ℚ), ?_⟩
            have hcast :
                ((-1 : ℂ) ^ (s * (j + 1) + 1) * 2 ^ (2 * (s * (j + 1)) - 1) *
                  (Real.pi : ℂ) ^ (2 * (s * (j + 1))) * (bernoulli (2 * (s * (j + 1))) : ℂ) /
                  ((2 * (s * (j + 1)))! : ℂ)) =
                ((((-1 : ℚ) ^ (s * (j + 1) + 1) * (2 : ℚ) ^ (2 * (s * (j + 1)) - 1) *
                    bernoulli (2 * (s * (j + 1))) / ((2 * (s * (j + 1)))! : ℚ) : ℚ) : ℝ) *
                  Real.pi ^ (2 * s * (j + 1)) : ℝ) := by
              push_cast
              rw [show 2 * s * (j + 1) = 2 * (s * (j + 1)) by ring]; ring
            rw [h, hcast, Complex.ofReal_re]
          obtain ⟨r₀, hr₀⟩ := hz_pi
          rcases Nat.even_or_odd (j + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine ⟨mzv [2 * s * (j + 1)],
                ⟨r₀, by rw [mzv_singleton_eq_riemannZeta_re h2sj, hr₀]⟩, ?_⟩
            have hsum_mzv : Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ (2 * s * (j + 1)))) := by
              have hk1 : (1 : ℝ) < ((2 * s * (j + 1) : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 1 < 2 * s * (j + 1))
              have hnat := (Real.summable_nat_rpow_inv.mpr hk1).comp_injective Nat.succ_injective
              refine hnat.congr fun m ↦ ?_
              simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_natCast, one_div]
            have hhas := hsum_mzv.hasSum.tendsto_sum_nat
            rw [← mzv_singleton] at hhas
            refine hhas.congr fun N ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [div_pow, ← pow_mul, ← pow_mul, ht,
              show 2 * s * (t + t) = (2 * s) * (t + t) by ring,
              show (m + 1) * (t + t) = 2 * ((m + 1) * t) by ring]
            have hneg_sq : ((-1 : ℝ) ^ (2 * ((m + 1) * t))) = 1 := by
              rw [pow_mul]; norm_num
            push_cast
            rw [hneg_sq, show ((m : ℝ) + 1) ^ (2 * s * (t + t)) =
                (((m : ℝ) + 1) ^ (2 * s)) ^ (t + t) by rw [← pow_mul]]
          · let y : SignedIndex := SignedIndex.neg ⟨2 * s * (j + 1), by omega⟩
            refine ⟨eulerSum [y], ?_, ?_⟩
            · have hneg := eulerSum_neg_eq_riemannZeta h2sj
              have hcast : ((2 : ℂ) ^ (1 - ((2 * s * (j + 1) : ℕ) : ℤ)) - 1) =
                  (((((2 : ℚ) ^ (1 - ((2 * s * (j + 1) : ℕ) : ℤ)) - 1 : ℚ) : ℝ) : ℂ)) := by
                push_cast; rfl
              rw [hcast] at hneg
              have hre := congrArg Complex.re hneg
              rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero] at hre
              have hre' : eulerSum [y] =
                  ((2 : ℚ) ^ (1 - ((2 * s * (j + 1) : ℕ) : ℤ)) - 1 : ℚ) *
                    (riemannZeta ((2 * s * (j + 1) : ℕ) : ℂ)).re := hre
              refine ⟨((2 : ℚ) ^ (1 - ((2 * s * (j + 1) : ℕ) : ℤ)) - 1) * r₀, ?_⟩
              rw [hre', hr₀]; push_cast; ring
            · have hlim_y :
                  Tendsto (fun N : ℕ ↦ multipleHarmonic N [y]) atTop (𝓝 (eulerSum [y])) := by
                have hy : ∀ hne : ([y] : List SignedIndex) ≠ [],
                    2 ≤ (([y] : List SignedIndex).head hne).abs := by
                  intro _
                  have hyabs : y.abs = 2 * s * (j + 1) := rfl
                  simp only [List.head_cons, hyabs]; omega
                have h := tendsto_multipleHarmonic hy
                rwa [← eulerSum_eq_tsum hy] at h
              refine hlim_y.congr fun N ↦ ?_
              rw [multipleHarmonic_singleton]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [div_pow, ← pow_mul, ← pow_mul]
              have hodd_pow : (-1 : ℝ) ^ ((m + 1) * (j + 1)) = (-1 : ℝ) ^ (m + 1) := by
                rw [ht, mul_add, pow_add, mul_one,
                  show (m + 1) * (2 * t) = 2 * ((m + 1) * t) by ring, pow_mul]
                norm_num
              have hysgn : y.sgn = -1 := rfl
              have hyabs : y.abs = 2 * s * (j + 1) := rfl
              rw [hysgn, hyabs, hodd_pow]; push_cast; rfl
        choose P hP_rat hP_lim using hlim_P
        have hlim_lhs : Tendsto
            (fun N : ℕ ↦ ((d' + 1 : ℕ) : ℝ) * multipleHarmonic N (List.replicate (d' + 1) x))
            atTop (𝓝 (((d' + 1 : ℕ) : ℝ) * eulerSum (List.replicate (d' + 1) x))) :=
          (hlim_H (d' + 1)).const_mul _
        have hlim_rhs : Tendsto
            (fun N : ℕ ↦ ∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k *
                (∑ m ∈ Finset.range N,
                  (((-1 : ℝ) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) ^ (2 * s))) ^ (k + 1))) *
                multipleHarmonic N (List.replicate (d' - k) x))
            atTop
            (𝓝 (∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * P k * eulerSum (List.replicate (d' - k) x))) :=
          tendsto_finset_sum_local _ fun k _ ↦
            ((hP_lim k).const_mul ((-1 : ℝ) ^ k)).mul (hlim_H (d' - k))
        have heq_lim : ((d' + 1 : ℕ) : ℝ) * eulerSum (List.replicate (d' + 1) x) =
            ∑ k ∈ Finset.range (d' + 1),
              (-1 : ℝ) ^ k * P k * eulerSum (List.replicate (d' - k) x) :=
          tendsto_nhds_unique
            (hlim_lhs.congr fun N ↦ multipleHarmonic_newton_identity s hs N d') hlim_rhs
        have hterm_rat : ∀ k ∈ Finset.range (d' + 1),
            ∃ c_k : ℚ, (-1 : ℝ) ^ k * P k * eulerSum (List.replicate (d' - k) x) =
              (c_k : ℝ) * Real.pi ^ (2 * s * (d' + 1)) := by
          intro k hk
          have hklt : d' - k < d' + 1 := by have := Finset.mem_range.mp hk; omega
          obtain ⟨r_k, hr_k⟩ := hP_rat k
          obtain ⟨q_k, hq_k⟩ := ih (d' - k) hklt
          refine ⟨(-1 : ℚ) ^ k * r_k * q_k, ?_⟩
          rw [hr_k, hq_k]
          have hexp : 2 * s * (k + 1) + 2 * s * (d' - k) = 2 * s * (d' + 1) := by
            have := Finset.mem_range.mp hk
            have hk_le : k ≤ d' := by omega
            zify [hk_le]; ring
          push_cast
          calc (-1 : ℝ) ^ k * ((r_k : ℝ) * Real.pi ^ (2 * s * (k + 1))) *
                ((q_k : ℝ) * Real.pi ^ (2 * s * (d' - k)))
              = ((-1 : ℝ) ^ k * (r_k : ℝ) * (q_k : ℝ)) *
                  (Real.pi ^ (2 * s * (k + 1)) * Real.pi ^ (2 * s * (d' - k))) := by ring
            _ = ((-1 : ℝ) ^ k * (r_k : ℝ) * (q_k : ℝ)) * Real.pi ^ (2 * s * (d' + 1)) := by
                  rw [← pow_add, hexp]
        choose c_k hc_k using hterm_rat
        refine ⟨(∑ k ∈ (Finset.range (d' + 1)).attach, c_k k.val k.property) / (d' + 1 : ℚ), ?_⟩
        have hsum_eq : (∑ k ∈ Finset.range (d' + 1),
            (-1 : ℝ) ^ k * P k * eulerSum (List.replicate (d' - k) x)) =
            ((∑ k ∈ (Finset.range (d' + 1)).attach, c_k k.val k.property : ℚ) : ℝ) *
              Real.pi ^ (2 * s * (d' + 1)) := by
          rw [← Finset.sum_attach (Finset.range (d' + 1)), Rat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ hc_k k.val k.property
        rw [hsum_eq] at heq_lim
        have hd1_ne : ((d' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d')
        rw [Rat.cast_div]; push_cast
        have hmul : (((d' : ℝ) + 1) * eulerSum (List.replicate (d' + 1) x)) =
            (∑ x_1 ∈ (Finset.range (d' + 1)).attach, (c_k x_1.val x_1.property : ℝ)) *
              Real.pi ^ (2 * s * (d' + 1)) := by simpa using heq_lim
        field_simp [hd1_ne]; linarith
  obtain ⟨q, hq⟩ := hpi_rat d
  have hsd_ne : s * d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hzeta := riemannZeta_two_mul_nat hsd_ne
  have hmain := eulerSum_replicate_neg_even hs hd
  let q_zeta : ℚ := (-1 : ℚ) ^ (s * d + 1) * (2 : ℚ) ^ (2 * (s * d) - 1) *
    bernoulli (2 * (s * d)) / ((2 * (s * d))! : ℚ)
  have hzeta_eq :
      riemannZeta ((2 * s * d : ℕ) : ℂ) = (q_zeta : ℂ) * (Real.pi : ℂ) ^ (2 * s * d) := by
    have heq_arg : ((2 * s * d : ℕ) : ℂ) = 2 * ((s * d : ℕ) : ℂ) := by push_cast; ring
    rw [heq_arg, hzeta]; dsimp only [q_zeta]; push_cast
    rw [show 2 * s * d = 2 * (s * d) by ring]; ring
  have hzeta_ne : riemannZeta ((2 * s * d : ℕ) : ℂ) ≠ 0 :=
    riemannZeta_nat_ne_zero (by nlinarith)
  have hq_zeta_ne : (q_zeta : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hzeta_eq; exact hzeta_ne hzeta_eq
  refine ⟨q / q_zeta, ?_⟩
  apply mul_right_cancel₀ hzeta_ne
  rw [← hmain]
  change (q / q_zeta : ℚ) * riemannZeta ((2 * s * d : ℕ) : ℂ) =
    (eulerSum (List.replicate d x) : ℂ)
  rw [hq, hzeta_eq, Rat.cast_div]; push_cast; field_simp [hq_zeta_ne]

/-- Concrete evaluation at $(s, d) = (1, 1)$: $c(1, 1) = -1 / 2$ (corresponding to
$\zeta(\overline{2}) = -\frac{1}{2}\zeta(2)$). -/
theorem shenHeCoeff_one_one : shenHeCoeff 1 1 = -(1 / 2 : ℂ) := by
  have hz := eulerSum_replicate_neg_even (s := 1) (d := 1) (by omega) (by omega)
  have hneg := eulerSum_neg_eq_riemannZeta (s := 2) (by omega)
  have h2 : (List.replicate 1 (SignedIndex.neg ⟨2 * 1, by omega⟩)) = [SignedIndex.neg 2] := rfl
  rw [h2] at hz
  have hzeta_ne : riemannZeta (2 : ℂ) ≠ 0 := by simpa using riemannZeta_nat_ne_zero (k := 2) le_rfl
  have heq : shenHeCoeff 1 1 * riemannZeta (2 : ℂ) = -(1 / 2 : ℂ) * riemannZeta (2 : ℂ) := by
    calc shenHeCoeff 1 1 * riemannZeta (2 : ℂ)
        = (eulerSum [SignedIndex.neg 2] : ℂ) := by simpa using hz.symm
      _ = ((2 : ℂ) ^ (1 - (2 : ℤ)) - 1) * riemannZeta (2 : ℂ) := hneg
      _ = -(1 / 2 : ℂ) * riemannZeta (2 : ℂ) := by congr 1; norm_num
  exact mul_right_cancel₀ hzeta_ne heq

/-- Concrete evaluation at $(s, d) = (2, 1)$: $c(2, 1) = -7 / 8$ (corresponding to
$\zeta(\overline{4}) = -\frac{7}{8}\zeta(4)$). -/
theorem shenHeCoeff_two_one : shenHeCoeff 2 1 = -(7 / 8 : ℂ) := by
  have hz := eulerSum_replicate_neg_even (s := 2) (d := 1) (by omega) (by omega)
  have hneg := eulerSum_neg_eq_riemannZeta (s := 4) (by omega)
  have h4 : (List.replicate 1 (SignedIndex.neg ⟨2 * 2, by omega⟩)) = [SignedIndex.neg 4] := rfl
  rw [h4] at hz
  have hzeta_ne : riemannZeta (4 : ℂ) ≠ 0 := by
    simpa using riemannZeta_nat_ne_zero (k := 4) (by omega)
  have heq : shenHeCoeff 2 1 * riemannZeta (4 : ℂ) = -(7 / 8 : ℂ) * riemannZeta (4 : ℂ) := by
    calc shenHeCoeff 2 1 * riemannZeta (4 : ℂ)
        = (eulerSum [SignedIndex.neg 4] : ℂ) := by simpa using hz.symm
      _ = ((2 : ℂ) ^ (1 - (4 : ℤ)) - 1) * riemannZeta (4 : ℂ) := hneg
      _ = -(7 / 8 : ℂ) * riemannZeta (4 : ℂ) := by congr 1; norm_num
  exact mul_right_cancel₀ hzeta_ne heq

end Rationality

end MultipleZeta
