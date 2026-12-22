module

public import PaperLib.Combinatorics.Discrepancy.BeckSpencer
public import PaperLib.Combinatorics.Discrepancy.SetSystem

import PaperLib.Combinatorics.Discrepancy.WeightedColoring

/-!
# Spencer Matrix Subset Coloring, Linear Discrepancy, and $p$-Weighted Discrepancy

Given a real matrix $A \in [-1, 1]^{n \times m}$ and a target point $z \in [0, 1]^m$ in the
continuous unit hypercube, the *linear discrepancy* problem of Lovász, Spencer, and Vesztergombi
(1986) asks for an integral binary vertex $x \in \{0, 1\}^m$ minimizing the $\ell_\infty$ rounding
error $\lVert A(z - x) \rVert_\infty$. Specializing to the constant target $z = p \cdot \mathbf{1}$
for $p \in [0, 1]$ yields the *$p$-weighted discrepancy* $\mathrm{wdisc}_p(A)$ of Doerr and
Srivastav (2003) and its $n$-row extremal supremum $\mathrm{exwdisc}_p(n) = \sup_m \sup_{A \in
[0, 1]^{n \times m}} \mathrm{wdisc}_p(A)$.

This module establishes the Lovász–Spencer–Vesztergombi $O(\sqrt{n})$ linear and $p$-weighted
discrepancy upper bounds under standard Lean axioms across five stages:

1. **Spencer real-matrix subset coloring
   (`Discrepancy.exists_isSignVectorOn_abs_sum_mul_le_spencer`,
   `Discrepancy.exists_isSignVector_abs_mulVec_le_spencer`)**: combining the bounded-weight entropy
   partial-coloring theorem `Discrepancy.exists_weighted_partial_coloring_on_finset_of_abs_le_one`
   at threshold $\Delta(r) = 4\sqrt{\sqrt{n}\sqrt{r}}$ with the geometric upgrading combinator
   `Discrepancy.exists_isSignVectorOn_of_weighted_partial_coloring` shows that every subset
   $Y \subseteq \mathrm{Fin}\,m$ of size $|Y| \le n$ admits a subset sign vector $\chi$ supported on
   $Y$ satisfying $\bigl|\sum_{j \in Y} A_{i,j} \chi_j\bigr| \le 160\sqrt{n}$ for all $i$.
2. **Rank–nullity floating-coordinate reduction
   (`Discrepancy.exists_mulVec_eq_card_floatingCoords_le`)**: reusing `Discrepancy.floatingCoords`,
   `Discrepancy.extendFromFinset`, and `Discrepancy.boundaryStep`, kernel perturbations along rows
   of $A$ preserve $A z' = A z$ while freezing strictly fractional coordinates into $\{0, 1\}$ until
   $|\mathrm{floatingCoords}(z')| \le n$.
3. **Dyadic bit-peeling and Lovász–Spencer–Vesztergombi linear discrepancy
   (`Discrepancy.exists_bitVec_abs_mulVec_sub_le_of_card_floatingCoords_le`,
   `Discrepancy.exists_bitVec_abs_mulVec_sub_le`,
   `Discrepancy.exists_bitVec_norm_mulVec_sub_le`)**: truncating floating coordinates to denominator
   $2^n$ incurs error at most $n 2^{-n} \le \sqrt{n}$, and inductively peeling the $n$ dyadic bits
   via Spencer subset colorings on the $\le n$ odd-numerator coordinates bounds the total binary
   rounding error by $161\sqrt{n}$ for arbitrary $m \in \mathbb{N}$.
4. **$p$-weighted matrix discrepancy and extremal $p$-weighted discrepancy
   (`Discrepancy.weightedMatrixDiscrepancy`, `Discrepancy.maxWeightedDiscrepancy`,
   `Discrepancy.maxWeightedDiscrepancy_le_lsvConst_mul_sqrt`,
   `Discrepancy.exists_ge_one_maxWeightedDiscrepancy_le`)**: finite-choice infimum attainment,
   $p \leftrightarrow 1 - p$ complement symmetry, row-count monotonicity, and the uniform
   $O(\sqrt{n})$ upper bound $\mathrm{exwdisc}_p(n) \le 161\sqrt{n}$ for all $p \in [0, 1]$.
5. **Non-vacuity and sharpness witnesses**: exact evaluations $\mathrm{wdisc}_{1/2}([1]) = 1/2$,
   $\mathrm{wdisc}_{1/3}([1, 1]) = 1/3$, $\mathrm{exwdisc}_{1/2}(1) \ge 1/2$, and concrete subset
   and linear discrepancy witnesses on $2 \times 3$ fractional matrices.

## Main declarations

- `Discrepancy.exists_isSignVectorOn_abs_sum_mul_le_spencer`,
  `Discrepancy.exists_isSignVector_abs_mulVec_le_spencer`: Spencer $160\sqrt{n}$ real-matrix subset
  and global sign-vector balancing when $|Y| \le n$ (respectively $m \le n$).
- `Discrepancy.exists_mulVec_eq_card_floatingCoords_le`: rank–nullity hypercube reduction to at
  most $n$ floating coordinates with $A z' = A z$.
- `Discrepancy.exists_bitVec_abs_mulVec_sub_le_of_card_floatingCoords_le`,
  `Discrepancy.exists_bitVec_abs_mulVec_sub_le`,
  `Discrepancy.exists_bitVec_norm_mulVec_sub_le`: Lovász–Spencer–Vesztergombi $161\sqrt{n}$ linear
  discrepancy upper bound over $[0, 1]^m$.
- `Discrepancy.weightedMatrixDiscrepancy`, `Discrepancy.exists_weightedMatrixDiscrepancy_eq`,
  `Discrepancy.weightedMatrixDiscrepancy_one_sub`,
  `Discrepancy.weightedMatrixDiscrepancy_le_of_abs_le_one`: $p$-weighted matrix discrepancy
  $\mathrm{wdisc}_p(A)$, attainment, complement symmetry, and $161\sqrt{n}$ bound.
- `Discrepancy.maxWeightedDiscrepancy`, `Discrepancy.bddAbove_weightedMatrixDiscrepancy_set`,
  `Discrepancy.maxWeightedDiscrepancy_mono`, `Discrepancy.maxWeightedDiscrepancy_one_sub`,
  `Discrepancy.maxWeightedDiscrepancy_le_lsvConst_mul_sqrt`,
  `Discrepancy.exists_ge_one_maxWeightedDiscrepancy_le`: extremal $p$-weighted discrepancy
  $\mathrm{exwdisc}_p(n)$ and its uniform $O(\sqrt{n})$ upper bound.

## References

* Pasin Manurangsi, Raghu Meka, *Tight Lower Bound for Multicolor Discrepancy*, arXiv:2504.18489
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Discrepancy

open scoped Matrix

/-! ### Section 1: Spencer Real-Matrix Subset Coloring (`≤ 160 * √n`) -/

section SpencerSubsetColoring

private lemma fifty_lt_exp_four : (50 : ℝ) < Real.exp 4 := by
  have h1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; exact hsum
  have hpow : (65 / 24 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
  have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  linarith [show (50 : ℝ) < (65 / 24 : ℝ) ^ 4 by norm_num]

private lemma fifty_mul_sq_le_exp_four_mul {u : ℝ} (hu : 1 ≤ u) :
    50 * u ^ 2 ≤ Real.exp (4 * u) := by
  set x : ℝ := 4 * (u - 1)
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hquad : u ^ 2 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    dsimp [x] at hsum
    nlinarith
  calc
    50 * u ^ 2 ≤ Real.exp 4 * Real.exp x :=
      mul_le_mul fifty_lt_exp_four.le hquad (sq_nonneg u) (Real.exp_pos 4).le
    _ = Real.exp (4 + x) := (Real.exp_add 4 x).symm
    _ = Real.exp (4 * u) := by congr 1; dsimp [x]; ring

private lemma nine_tenths_le_pow_four : (9 / 10 : ℝ) ≤ (39 / 40 : ℝ) ^ 4 := by norm_num

private lemma sum_pow_thirty_nine_fortieths_le :
    ∀ k : ℕ, (∑ j ∈ Finset.range k, (39 / 40 : ℝ) ^ j) ≤ 40
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ']
    have hmul : (∑ j ∈ Finset.range k, (39 / 40 : ℝ) ^ (j + 1)) =
        (39 / 40 : ℝ) * ∑ j ∈ Finset.range k, (39 / 40 : ℝ) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hmul, pow_zero]; linarith [sum_pow_thirty_nine_fortieths_le k]

private lemma sum_four_mul_sqrt_sqrt_le_spencer (n k : ℕ) (m : Fin k → ℕ)
    (hm0 : ∀ h0 : 0 < k, m ⟨0, h0⟩ ≤ n)
    (hm_geom : ∀ j : ℕ, ∀ hj : j + 1 < k,
      (m ⟨j + 1, hj⟩ : ℝ) ≤ (9 / 10 : ℝ) * (m ⟨j, Nat.lt_of_succ_lt hj⟩ : ℝ)) :
    (∑ i : Fin k, 4 * √(√(n : ℝ) * √(m i : ℝ))) ≤ 160 * √(n : ℝ) := by
  have hm_pow : ∀ (j : ℕ) (hj : j < k), (m ⟨j, hj⟩ : ℝ) ≤ (39 / 40 : ℝ) ^ (4 * j) * (n : ℝ) := by
    intro j; induction j with
    | zero => intro hj; simpa using (Nat.cast_le (α := ℝ)).mpr (hm0 hj)
    | succ j ih =>
      intro hj
      have hj' : j < k := Nat.lt_of_succ_lt hj
      calc
        (m ⟨j + 1, hj⟩ : ℝ) ≤ (9 / 10 : ℝ) * (m ⟨j, hj'⟩ : ℝ) := hm_geom j hj
        _ ≤ (39 / 40 : ℝ) ^ 4 * ((39 / 40 : ℝ) ^ (4 * j) * (n : ℝ)) :=
          mul_le_mul nine_tenths_le_pow_four (ih hj') (Nat.cast_nonneg _) (by positivity)
        _ = (39 / 40 : ℝ) ^ (4 * (j + 1)) * (n : ℝ) := by
          rw [← mul_assoc, ← pow_add]; congr 2; ring
  have hterm : ∀ i : Fin k,
      4 * √(√(n : ℝ) * √(m i : ℝ)) ≤ (4 * √(n : ℝ)) * (39 / 40 : ℝ) ^ i.val := by
    intro i
    have h1 : √(m i : ℝ) ≤ (39 / 40 : ℝ) ^ (2 * i.val) * √(n : ℝ) := by
      have hsq : (m i : ℝ) ≤ ((39 / 40 : ℝ) ^ (2 * i.val) * √(n : ℝ)) ^ 2 := by
        calc
          (m i : ℝ) ≤ (39 / 40 : ℝ) ^ (4 * i.val) * (n : ℝ) := hm_pow i.val i.isLt
          _ = ((39 / 40 : ℝ) ^ (2 * i.val)) ^ 2 * (√(n : ℝ)) ^ 2 := by
            rw [← pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]; congr 2; ring
          _ = ((39 / 40 : ℝ) ^ (2 * i.val) * √(n : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have h2 : √(√(n : ℝ) * √(m i : ℝ)) ≤ (39 / 40 : ℝ) ^ i.val * √(n : ℝ) := by
      have hsq2 : √(n : ℝ) * √(m i : ℝ) ≤ ((39 / 40 : ℝ) ^ i.val * √(n : ℝ)) ^ 2 := by
        calc
          √(n : ℝ) * √(m i : ℝ) ≤ √(n : ℝ) * ((39 / 40 : ℝ) ^ (2 * i.val) * √(n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = (39 / 40 : ℝ) ^ (2 * i.val) * (√(n : ℝ) ^ 2) := by ring
          _ = ((39 / 40 : ℝ) ^ i.val) ^ 2 * (√(n : ℝ)) ^ 2 := by rw [← pow_mul]; congr 2; ring
          _ = ((39 / 40 : ℝ) ^ i.val * √(n : ℝ)) ^ 2 := (mul_pow _ _ 2).symm
      exact (Real.sqrt_le_sqrt hsq2).trans_eq (Real.sqrt_sq (by positivity))
    linarith
  calc
    (∑ i : Fin k, 4 * √(√(n : ℝ) * √(m i : ℝ)))
      ≤ ∑ i : Fin k, (4 * √(n : ℝ)) * (39 / 40 : ℝ) ^ i.val := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (4 * √(n : ℝ)) * ∑ i : Fin k, (39 / 40 : ℝ) ^ i.val := (Finset.mul_sum _ _ _).symm
    _ = (4 * √(n : ℝ)) * ∑ j ∈ Finset.range k, (39 / 40 : ℝ) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ (39 / 40 : ℝ) ^ j) k]
    _ ≤ (4 * √(n : ℝ)) * 40 :=
      mul_le_mul_of_nonneg_left (sum_pow_thirty_nine_fortieths_le k) (by positivity)
    _ = 160 * √(n : ℝ) := by ring

/-- **Spencer's real-matrix subset coloring theorem**: for any real matrix
$A \in [-1, 1]^{n \times m}$ (`∀ i j, |A i j| ≤ 1`) and any subset $Y \subseteq \mathrm{Fin}\,m$ of
cardinality $|Y| \le n$, there exists a subset-supported sign vector
$\chi : \mathrm{Fin}\,m \to \mathbb{R}$ (`IsSignVectorOn (Y : Set (Fin m)) χ`) such that
$\bigl|\sum_{j \in Y} A_{i,j} \chi_j\bigr| \le 160\sqrt{n}$ for every row $i \in \mathrm{Fin}\,n$.
-/
theorem exists_isSignVectorOn_abs_sum_mul_le_spencer {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (Y : Finset (Fin m)) (hY : Y.card ≤ n) :
    ∃ χ : Fin m → ℝ, IsSignVectorOn (Y : Set (Fin m)) χ ∧
      ∀ i : Fin n, |∑ j ∈ Y, A i j * χ j| ≤ 160 * √(n : ℝ) := by
  let δ : ℕ → ℝ := fun r ↦ 4 * √(√(n : ℝ) * √(r : ℝ))
  have hstep : ∀ S : Finset (Fin m), S ⊆ Y → S.Nonempty →
      ∃ χ : Fin m → ℝ, IsPartialSignVector χ ∧ (∀ v ∉ S, χ v = 0) ∧
        (1 / 10 : ℝ) * (S.card : ℝ) ≤ ∑ v ∈ S, |χ v| ∧
        ∀ i ∈ (Set.univ : Set (Fin n)), |weightedSum S (fun j ↦ A i j) χ| ≤ δ S.card := by
    intro S hSY hSne
    set r : ℕ := S.card
    have hr_le_n : r ≤ n := (Finset.card_le_card hSY).trans hY
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := hr_pos.trans_le ((Nat.cast_le (α := ℝ)).mpr hr_le_n)
    have hsqrtr_pos : 0 < √(r : ℝ) := Real.sqrt_pos.mpr hr_pos
    have hsqrtr_le : √(r : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).mpr hr_le_n)
    have hΔ_ge : ∀ _i ∈ (Finset.univ : Finset (Fin n)), 2 * √(r : ℝ) ≤ δ r := by
      intro _ _
      have hprod : √(r : ℝ) * √(r : ℝ) ≤ √(n : ℝ) * √(r : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrtr_le hsqrtr_pos.le
      have hroot : √(r : ℝ) ≤ √(√(n : ℝ) * √(r : ℝ)) := by
        simpa only [Real.sqrt_mul_self hsqrtr_pos.le] using Real.sqrt_le_sqrt hprod
      dsimp [δ]; linarith [Real.sqrt_nonneg (√(n : ℝ) * √(r : ℝ))]
    have hsum :
        (∑ _i ∈ (Finset.univ : Finset (Fin n)), Real.exp (-(δ r) ^ 2 / (4 * (r : ℝ)))) ≤
          (r : ℝ) / 50 := by
      set u : ℝ := √(n : ℝ) / √(r : ℝ)
      have hu_ge : 1 ≤ u := (one_le_div hsqrtr_pos).mpr hsqrtr_le
      have hexp_arg : -(δ r) ^ 2 / (4 * (r : ℝ)) = -(4 * u) := by
        refine (div_eq_iff (by positivity : (4 * (r : ℝ)) ≠ 0)).mpr ?_
        dsimp [δ, u]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        have hr_eq : (r : ℝ) = √(r : ℝ) * √(r : ℝ) := (Real.mul_self_sqrt hr_pos.le).symm
        conv_rhs => rw [hr_eq]
        field_simp [hsqrtr_pos.ne']
        rw [Real.sqrt_sq hsqrtr_pos.le]
      have hu2 : u ^ 2 = (n : ℝ) / (r : ℝ) := by
        dsimp [u]; rw [div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hr_pos.le]
      have hexp_bound : Real.exp (-(4 * u)) * (50 * ((n : ℝ) / (r : ℝ))) ≤ 1 := by
        have h50 := fifty_mul_sq_le_exp_four_mul hu_ge
        rw [hu2] at h50
        calc
          Real.exp (-(4 * u)) * (50 * ((n : ℝ) / (r : ℝ)))
            ≤ Real.exp (-(4 * u)) * Real.exp (4 * u) :=
              mul_le_mul_of_nonneg_left h50 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_arg]
      calc
        (n : ℝ) * Real.exp (-(4 * u))
          = (Real.exp (-(4 * u)) * (50 * ((n : ℝ) / (r : ℝ)))) * ((r : ℝ) / 50) := by
            field_simp [hr_pos.ne']
        _ ≤ 1 * ((r : ℝ) / 50) := mul_le_mul_of_nonneg_right hexp_bound (by positivity)
        _ = (r : ℝ) / 50 := one_mul _
    obtain ⟨χ, hχ, hsupp, hmass, hdisc⟩ :=
      exists_weighted_partial_coloring_on_finset_of_abs_le_one S (Finset.univ : Finset (Fin n))
        (fun i j ↦ A i j) (fun _ ↦ δ r) (fun i _ v _ ↦ hA i v) hΔ_ge hsum
    exact ⟨χ, hχ, hsupp, by linarith, fun i _ ↦ hdisc i (Finset.mem_univ i)⟩
  obtain ⟨k, mSeq, χ, _hm_bounds, hm0, hm_geom, hχ, hdisc⟩ :=
    exists_isSignVectorOn_of_weighted_partial_coloring (X := Y) (I := (Set.univ : Set (Fin n)))
      (w := fun i j ↦ A i j) (γ := 1 / 10) (by norm_num) (δ := δ) hstep
  have h910 : (1 - (1 / 10 : ℝ)) = 9 / 10 := by norm_num
  have hsum_le : (∑ j : Fin k, δ (mSeq j)) ≤ 160 * √(n : ℝ) :=
    sum_four_mul_sqrt_sqrt_le_spencer n k mSeq (fun h0 ↦ (hm0 h0).le.trans hY)
      (fun j hj ↦ by simpa only [h910] using hm_geom j hj)
  refine ⟨χ, hχ, fun i ↦ ?_⟩
  have hi := hdisc i (Set.mem_univ i)
  rw [weightedSum_apply] at hi
  exact hi.trans hsum_le

/-- **Spencer's real-matrix balancing theorem** (`m ≤ n`): for any real matrix
$A \in [-1, 1]^{n \times m}$ with $m \le n$, there exists a global sign vector
$\chi : \mathrm{Fin}\,m \to \mathbb{R}$ (`IsSignVector χ`) such that $|(A \chi)_i| \le 160\sqrt{n}$
for every $i \in \mathrm{Fin}\,n$. -/
theorem exists_isSignVector_abs_mulVec_le_spencer {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) (hmn : m ≤ n) :
    ∃ χ : Fin m → ℝ, IsSignVector χ ∧ ∀ i : Fin n, |(A *ᵥ χ) i| ≤ 160 * √(n : ℝ) := by
  obtain ⟨χ, hχ, hdisc⟩ :=
    exists_isSignVectorOn_abs_sum_mul_le_spencer A hA Finset.univ (by simpa using hmn)
  rw [Finset.coe_univ, isSignVectorOn_univ_iff] at hχ
  exact ⟨χ, hχ, fun i ↦ by simpa [Matrix.mulVec, dotProduct] using hdisc i⟩

end SpencerSubsetColoring

/-! ### Section 2: Rank–Nullity Floating-Coordinate Reduction -/

section FloatingCoordReduction

private lemma exists_mulVec_eq_floatingCoords_ssubset {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {z : Fin m → ℝ} (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1)
    (hn : n < (floatingCoords z).card) :
    ∃ z' : Fin m → ℝ, z' ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧
      floatingCoords z' ⊂ floatingCoords z ∧ A *ᵥ z' = A *ᵥ z := by
  classical
  let F : Finset (Fin m) := floatingCoords z
  let L : (F → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun d i ↦ ∑ j : F, A i j.val * d j
      map_add' := fun d₁ d₂ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c d ↦ by ext i; simp [Finset.mul_sum, mul_left_comm] }
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (F → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hn
  obtain ⟨d, hd_ker, hd_ne⟩ :=
    (Submodule.ne_bot_iff (LinearMap.ker L)).mp (LinearMap.ker_ne_bot_of_finrank_lt hfinrank)
  rw [LinearMap.mem_ker] at hd_ker
  let dExt : Fin m → ℝ := extendFromFinset F d
  have hexists_supp : ∃ j ∈ F, dExt j ≠ 0 := by
    by_contra! hall; apply hd_ne; ext ⟨j, hj⟩
    simpa [dExt, extendFromFinset_of_mem d hj] using hall j hj
  let S : Finset (Fin m) := F.filter fun j ↦ dExt j ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hjF, hdj⟩ := hexists_supp; exact ⟨j, Finset.mem_filter.mpr ⟨hjF, hdj⟩⟩
  let tStar : ℝ := S.inf' hS_ne fun j ↦ boundaryStep (z j) (dExt j)
  have htStar_pos : 0 < tStar := by
    rw [Finset.lt_inf'_iff]; intro j hjS
    obtain ⟨hjF, hdj⟩ := Finset.mem_filter.mp hjS
    obtain ⟨hz0, hz1⟩ := mem_floatingCoords_iff.mp hjF
    exact boundaryStep_pos hz0 hz1 hdj
  let z' : Fin m → ℝ := fun j ↦ z j + tStar * dExt j
  have hz'_mem_at : ∀ j : Fin m, z' j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    by_cases hjS : j ∈ S
    · exact mem_Icc_of_le_boundaryStep ⟨hz.1 j, hz.2 j⟩ htStar_pos.le
        (Finset.inf'_le (fun k ↦ boundaryStep (z k) (dExt k)) hjS)
    · have hdj : dExt j = 0 := by
        by_cases hjF : j ∈ F
        · exact not_not.mp fun hne ↦ hjS (Finset.mem_filter.mpr ⟨hjF, hne⟩)
        · exact extendFromFinset_of_notMem d hjF
      simpa [z', hdj] using ⟨hz.1 j, hz.2 j⟩
  have hz'_cube : z' ∈ Set.Icc (0 : Fin m → ℝ) 1 :=
    ⟨fun j ↦ (hz'_mem_at j).1, fun j ↦ (hz'_mem_at j).2⟩
  have hz'_sub : floatingCoords z' ⊆ F := by
    intro j hj'; by_contra hjF
    have hfixed : z' j = z j := by simp [z', dExt, extendFromFinset_of_notMem d hjF]
    rw [mem_floatingCoords_iff, hfixed] at hj'
    exact hjF (mem_floatingCoords_iff.mpr hj')
  obtain ⟨jStar, hjStarS, hjStar_eq⟩ :=
    Finset.exists_mem_eq_inf' hS_ne fun j ↦ boundaryStep (z j) (dExt j)
  have hjStarF : jStar ∈ F := (Finset.mem_filter.mp hjStarS).1
  have hjStar_ne : dExt jStar ≠ 0 := (Finset.mem_filter.mp hjStarS).2
  have hjStar_notMem : jStar ∉ floatingCoords z' := by
    rw [mem_floatingCoords_iff]
    have hbd := eq_zero_or_eq_one_of_eq_boundaryStep (z jStar) hjStar_ne
    have hz'j : z' jStar = z jStar + boundaryStep (z jStar) (dExt jStar) * dExt jStar := by
      dsimp [z', tStar]; rw [hjStar_eq]
    rcases hbd with h0 | h1 <;> rw [hz'j]
    · rw [h0]; simp
    · rw [h1]; simp
  have hz'_ssub : floatingCoords z' ⊂ F :=
    Finset.ssubset_iff_of_subset hz'_sub |>.mpr ⟨jStar, hjStarF, hjStar_notMem⟩
  have hmul : A *ᵥ z' = A *ᵥ z := by
    ext i; simp only [Matrix.mulVec, dotProduct, z']
    have hsplit : (∑ j : Fin m, A i j * (z j + tStar * dExt j)) =
        (∑ j : Fin m, A i j * z j) + tStar * ∑ j : Fin m, A i j * dExt j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hker_i : (∑ j : F, A i j.val * d j) = 0 := congr_fun hd_ker i
    rw [hsplit, sum_mul_extendFromFinset F (A i) d, hker_i, mul_zero, add_zero]
  exact ⟨z', hz'_cube, hz'_ssub, hmul⟩

/-- **Rank–nullity floating-coordinate reduction**: for any matrix
$A \in M_{n \times m}(\mathbb{R})$ and any point $z \in [0, 1]^m$, there exists $z' \in [0, 1]^m$
with $|\mathrm{floatingCoords}(z')| \le n$ and $A z' = A z$. -/
theorem exists_mulVec_eq_card_floatingCoords_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {z : Fin m → ℝ} (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    ∃ z' : Fin m → ℝ, z' ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧
      (floatingCoords z').card ≤ n ∧ A *ᵥ z' = A *ᵥ z := by
  have hmain : ∀ k : ℕ, ∀ {w : Fin m → ℝ}, w ∈ Set.Icc (0 : Fin m → ℝ) 1 →
      (floatingCoords w).card = k →
      ∃ z' : Fin m → ℝ, z' ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧
        (floatingCoords z').card ≤ n ∧ A *ᵥ z' = A *ᵥ w := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hw hcard
      by_cases hle : (floatingCoords w).card ≤ n
      · exact ⟨w, hw, hle, rfl⟩
      · obtain ⟨w₁, hw₁, hssub, hmul₁⟩ :=
          exists_mulVec_eq_floatingCoords_ssubset A hw (lt_of_not_ge hle)
        obtain ⟨z', hz', hz'_card, hmul₂⟩ :=
          ih (floatingCoords w₁).card (hcard ▸ Finset.card_lt_card hssub) hw₁ rfl
        exact ⟨z', hz', hz'_card, hmul₂.trans hmul₁⟩
  exact hmain (floatingCoords z).card hz rfl

end FloatingCoordReduction

/-! ### Section 3: Lovász–Spencer–Vesztergombi Linear Discrepancy (`≤ 161 * √n`) -/

section LinearDiscrepancy

private lemma exists_bitVec_abs_sum_mul_dyadic_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) :
    ∀ (t : ℕ) {u : Fin m → ℝ},
      u ∈ Set.Icc (0 : Fin m → ℝ) 1 →
      (∀ j : Fin m, ∃ k : ℤ, u j = (k : ℝ) / (2 ^ t : ℝ)) →
      (floatingCoords u).card ≤ n →
      ∃ x : Fin m → Fin 2, ∀ i : Fin n,
        |∑ j : Fin m, A i j * (u j - bitToReal (x j))| ≤
          (1 - 1 / (2 ^ t : ℝ)) * (160 * √(n : ℝ))
  | 0, u, hu_mem, hu_dyadic, _ => by
    have hnot_float : ∀ j : Fin m, j ∉ floatingCoords u := by
      intro j
      obtain ⟨k, hk⟩ := hu_dyadic j
      have hk_eq : u j = (k : ℝ) := by simpa using hk
      have hu0 : (0 : ℝ) ≤ (k : ℝ) := by simpa [hk_eq] using hu_mem.1 j
      have hu1 : (k : ℝ) ≤ 1 := by simpa [hk_eq] using hu_mem.2 j
      have hk0 : 0 ≤ k := by exact_mod_cast hu0
      have hk1 : k ≤ 1 := by exact_mod_cast hu1
      have h01 : k = 0 ∨ k = 1 := by omega
      rw [mem_floatingCoords_iff, hk_eq]
      rcases h01 with rfl | rfl <;> simp
    refine ⟨roundToBit u, fun i ↦ ?_⟩
    have hzero : ∀ j : Fin m, u j - bitToReal (roundToBit u j) = 0 := fun j ↦ by
      rw [bitToReal_roundToBit_of_notMem_floatingCoords hu_mem (hnot_float j), sub_self]
    simp [hzero]
  | t + 1, u, hu_mem, hu_dyadic, hu_card => by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
    let k : Fin m → ℤ := fun j ↦ ⌊(2 ^ (t + 1) : ℝ) * u j⌋
    have hk_eq : ∀ j : Fin m, u j = (k j : ℝ) / (2 ^ (t + 1) : ℝ) := by
      intro j
      obtain ⟨k₀, hk₀⟩ := hu_dyadic j
      have hmul : (2 ^ (t + 1) : ℝ) * u j = (k₀ : ℝ) := by
        rw [hk₀, mul_div_cancel₀ _ hpow_pos.ne']
      have hfl : k j = k₀ := by dsimp [k]; rw [hmul, Int.floor_intCast]
      rw [hfl, hk₀]
    have hk_bounds : ∀ j : Fin m, 0 ≤ k j ∧ k j ≤ (2 : ℤ) ^ (t + 1) := by
      intro j
      have h0 : (0 : ℝ) ≤ (k j : ℝ) := by
        have := mul_nonneg hpow_pos.le (hu_mem.1 j)
        rwa [hk_eq j, mul_div_cancel₀ _ hpow_pos.ne'] at this
      have h1 : (k j : ℝ) ≤ ((2 : ℤ) ^ (t + 1) : ℝ) := by
        have := (div_le_one hpow_pos).mp (hk_eq j ▸ hu_mem.2 j)
        simpa using this
      exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ k j % 2 ≠ 0
    have hS_sub : S ⊆ floatingCoords u := by
      intro j hjS
      have hodd : k j % 2 ≠ 0 := (Finset.mem_filter.mp hjS).2
      obtain ⟨hk0, hk1⟩ := hk_bounds j
      have heven_top : ((2 : ℤ) ^ (t + 1)) % 2 = 0 := by rw [pow_succ]; omega
      have hk_gt : 0 < k j := by omega
      have hk_lt : k j < (2 : ℤ) ^ (t + 1) := by omega
      rw [mem_floatingCoords_iff, hk_eq j]
      refine ⟨div_pos (by exact_mod_cast hk_gt) hpow_pos, (div_lt_one hpow_pos).mpr ?_⟩
      exact_mod_cast hk_lt
    have hS_card : S.card ≤ n := (Finset.card_le_card hS_sub).trans hu_card
    obtain ⟨χ, hχ, hχ_disc⟩ := exists_isSignVectorOn_abs_sum_mul_le_spencer A hA S hS_card
    have hχ_out : ∀ j ∉ S, χ j = 0 := fun j hjS ↦
      (isSignVectorOn_iff.mp hχ).2 j (by simpa using hjS)
    have hχ_in : ∀ j ∈ S, χ j = 1 ∨ χ j = -1 := fun j hjS ↦
      (isSignVectorOn_iff.mp hχ).1 j (Finset.mem_coe.mpr hjS)
    let u' : Fin m → ℝ := fun j ↦ u j + χ j / (2 ^ (t + 1) : ℝ)
    have hu'_props :
        u' ∈ Set.Icc (0 : Fin m → ℝ) 1 ∧
        (∀ j : Fin m, ∃ q : ℤ, u' j = (q : ℝ) / (2 ^ t : ℝ)) ∧
        floatingCoords u' ⊆ floatingCoords u := by
      refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_, fun j hj' ↦ ?_⟩
      · by_cases hjS : j ∈ S
        · have hodd : k j % 2 ≠ 0 := (Finset.mem_filter.mp hjS).2
          have hk0 := (hk_bounds j).1
          have hk_ge1 : (1 : ℝ) ≤ (k j : ℝ) := by exact_mod_cast (show 1 ≤ k j by omega)
          have hχ_ge : -1 ≤ χ j := by rcases hχ_in j hjS with h | h <;> linarith
          dsimp [u']; rw [hk_eq j, ← add_div]; exact div_nonneg (by linarith) hpow_pos.le
        · dsimp [u']; rw [hχ_out j hjS, zero_div, add_zero]; exact hu_mem.1 j
      · by_cases hjS : j ∈ S
        · have hodd : k j % 2 ≠ 0 := (Finset.mem_filter.mp hjS).2
          have hk1 := (hk_bounds j).2
          have heven_top : ((2 : ℤ) ^ (t + 1)) % 2 = 0 := by rw [pow_succ]; omega
          have hk_le_pred : k j ≤ (2 : ℤ) ^ (t + 1) - 1 := by omega
          have hk_le_real : (k j : ℝ) ≤ (2 ^ (t + 1) : ℝ) - 1 := by exact_mod_cast hk_le_pred
          have hχ_le : χ j ≤ 1 := by rcases hχ_in j hjS with h | h <;> linarith
          dsimp [u']; rw [hk_eq j, ← add_div]; exact (div_le_one hpow_pos).mpr (by linarith)
        · dsimp [u']; rw [hχ_out j hjS, zero_div, add_zero]; exact hu_mem.2 j
      · by_cases hjS : j ∈ S
        · have hodd : k j % 2 ≠ 0 := (Finset.mem_filter.mp hjS).2
          let s : ℤ := if χ j = 1 then 1 else -1
          have hs_real : (s : ℝ) = χ j := by
            rcases hχ_in j hjS with h | h <;> norm_num [s, h]
          have hs_even : (k j + s) % 2 = 0 := by dsimp [s]; split_ifs <;> omega
          let q : ℤ := (k j + s) / 2
          have h2q : k j + s = 2 * q := by dsimp [q]; omega
          refine ⟨q, ?_⟩
          dsimp [u']
          rw [hk_eq j, ← hs_real, ← add_div, ← Int.cast_add, h2q]
          push_cast; rw [pow_succ, mul_comm (2 : ℝ) (q : ℝ)]
          exact mul_div_mul_right (q : ℝ) ((2 : ℝ) ^ t) two_ne_zero
        · have heven : k j % 2 = 0 :=
            not_not.mp fun hne ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          let q : ℤ := k j / 2
          have h2q : k j = 2 * q := by dsimp [q]; omega
          refine ⟨q, ?_⟩
          dsimp [u']
          rw [hχ_out j hjS, zero_div, add_zero, hk_eq j, h2q]
          push_cast; rw [pow_succ, mul_comm (2 : ℝ) (q : ℝ)]
          exact mul_div_mul_right (q : ℝ) ((2 : ℝ) ^ t) two_ne_zero
      · by_cases hjS : j ∈ S
        · exact hS_sub hjS
        · have heq : u' j = u j := by dsimp [u']; rw [hχ_out j hjS, zero_div, add_zero]
          rw [mem_floatingCoords_iff, heq] at hj'
          exact mem_floatingCoords_iff.mpr hj'
    obtain ⟨x, hx⟩ := exists_bitVec_abs_sum_mul_dyadic_le A hA t hu'_props.1 hu'_props.2.1
      ((Finset.card_le_card hu'_props.2.2).trans hu_card)
    refine ⟨x, fun i ↦ ?_⟩
    have hsum_S : (∑ j : Fin m, A i j * χ j) = ∑ j ∈ S, A i j * χ j :=
      (Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ by
        rw [hχ_out j hjS, mul_zero]).symm
    have hdecomp :
        (∑ j : Fin m, A i j * (u j - bitToReal (x j))) =
          (∑ j : Fin m, A i j * (u' j - bitToReal (x j))) -
            (1 / (2 ^ (t + 1) : ℝ)) * ∑ j ∈ S, A i j * χ j := by
      rw [← hsum_S, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [u']; ring
    calc
      |∑ j : Fin m, A i j * (u j - bitToReal (x j))|
        = |(∑ j : Fin m, A i j * (u' j - bitToReal (x j))) -
            (1 / (2 ^ (t + 1) : ℝ)) * ∑ j ∈ S, A i j * χ j| := by rw [hdecomp]
      _ ≤ |∑ j : Fin m, A i j * (u' j - bitToReal (x j))| +
            |(1 / (2 ^ (t + 1) : ℝ)) * ∑ j ∈ S, A i j * χ j| := abs_sub _ _
      _ = |∑ j : Fin m, A i j * (u' j - bitToReal (x j))| +
            (1 / (2 ^ (t + 1) : ℝ)) * |∑ j ∈ S, A i j * χ j| := by
        rw [abs_mul, abs_of_pos (div_pos zero_lt_one hpow_pos)]
      _ ≤ (1 - 1 / (2 ^ t : ℝ)) * (160 * √(n : ℝ)) +
            (1 / (2 ^ (t + 1) : ℝ)) * (160 * √(n : ℝ)) :=
        add_le_add (hx i)
          (mul_le_mul_of_nonneg_left (hχ_disc i) (div_nonneg zero_le_one hpow_pos.le))
      _ = (1 - 1 / (2 ^ (t + 1) : ℝ)) * (160 * √(n : ℝ)) := by rw [pow_succ]; ring

/-- **Dyadic bit-peeling rounding on bounded floating coordinates**: for any matrix
$A \in [-1, 1]^{n \times m}$ and any point $z \in [0, 1]^m$ satisfying
$|\mathrm{floatingCoords}(z)| \le n$, there exists $x \in \{0, 1\}^m$ (`Fin m → Fin 2`) such that
$\bigl|\sum_{j} A_{i,j} (z_j - \mathrm{bitToReal}(x_j))\bigr| \le 161\sqrt{n}$ for all
$i \in \mathrm{Fin}\,n$. -/
theorem exists_bitVec_abs_mulVec_sub_le_of_card_floatingCoords_le {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (hA : ∀ i j, |A i j| ≤ 1) {z : Fin m → ℝ}
    (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1) (hcard : (floatingCoords z).card ≤ n) :
    ∃ x : Fin m → Fin 2,
      ∀ i : Fin n, |∑ j : Fin m, A i j * (z j - bitToReal (x j))| ≤ 161 * √(n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨fun _ ↦ 0, fun i ↦ i.elim0⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    let F : Finset (Fin m) := floatingCoords z
    let q : Fin m → ℝ := fun j ↦ (⌊z j * (2 ^ n : ℝ)⌋ : ℝ) / (2 ^ n : ℝ)
    have hq_le_z : ∀ j : Fin m, q j ≤ z j := fun j ↦
      (div_le_iff₀ hpow_pos).mpr (Int.floor_le (z j * (2 ^ n : ℝ)))
    have hz_sub_q_nonneg : ∀ j : Fin m, 0 ≤ z j - q j := fun j ↦ sub_nonneg.mpr (hq_le_z j)
    have hz_sub_q_le : ∀ j : Fin m, z j - q j ≤ 1 / (2 ^ n : ℝ) := by
      intro j
      have hdiv : z j < q j + 1 / (2 ^ n : ℝ) := by
        dsimp [q]; rw [← add_div]
        exact (lt_div_iff₀ hpow_pos).mpr (Int.lt_floor_add_one (z j * (2 ^ n : ℝ)))
      linarith
    have hq_nonneg : ∀ j : Fin m, 0 ≤ q j := fun j ↦ by
      have hfl0 : (0 : ℤ) ≤ ⌊z j * (2 ^ n : ℝ)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (hz.1 j) hpow_pos.le)
      exact div_nonneg (by exact_mod_cast hfl0) hpow_pos.le
    have hq_fixed : ∀ j ∉ F, q j = z j := by
      intro j hjF
      rcases eq_zero_or_eq_one_of_notMem_floatingCoords hz hjF with h0 | h1
      · dsimp [q]; rw [h0]; simp
      · have hfl : ⌊(1 : ℝ) * (2 ^ n : ℝ)⌋ = (2 : ℤ) ^ n := by
          rw [one_mul]; exact_mod_cast Int.floor_intCast ((2 : ℤ) ^ n)
        dsimp [q]; rw [h1, hfl]; push_cast; exact div_self hpow_pos.ne'
    have hq_mem : q ∈ Set.Icc (0 : Fin m → ℝ) 1 :=
      ⟨hq_nonneg, fun j ↦ (hq_le_z j).trans (hz.2 j)⟩
    have hq_dyadic : ∀ j : Fin m, ∃ k : ℤ, q j = (k : ℝ) / (2 ^ n : ℝ) :=
      fun j ↦ ⟨⌊z j * (2 ^ n : ℝ)⌋, rfl⟩
    have hq_float_sub : floatingCoords q ⊆ F := by
      intro j hj'; by_contra hjF
      rw [mem_floatingCoords_iff, hq_fixed j hjF] at hj'
      exact hjF (mem_floatingCoords_iff.mpr hj')
    obtain ⟨x, hx⟩ := exists_bitVec_abs_sum_mul_dyadic_le A hA n hq_mem hq_dyadic
      ((Finset.card_le_card hq_float_sub).trans hcard)
    have htrunc_le : ∀ i : Fin n, |∑ j : Fin m, A i j * (z j - q j)| ≤ √(n : ℝ) := by
      intro i
      have hsub_F : (∑ j : Fin m, A i j * (z j - q j)) = ∑ j ∈ F, A i j * (z j - q j) :=
        (Finset.sum_subset (Finset.subset_univ F) fun j _ hjF ↦ by
          rw [hq_fixed j hjF, sub_self, mul_zero]).symm
      have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have hone_le_sqrt : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
      calc
        |∑ j : Fin m, A i j * (z j - q j)|
          = |∑ j ∈ F, A i j * (z j - q j)| := by rw [hsub_F]
        _ ≤ ∑ j ∈ F, |A i j * (z j - q j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ F, (1 / (2 ^ n : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hz_sub_q_nonneg j)]
          exact (mul_le_mul (hA i j) (hz_sub_q_le j) (hz_sub_q_nonneg j) zero_le_one).trans_eq
            (one_mul _)
        _ = (F.card : ℝ) / (2 ^ n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (n : ℝ) / (2 ^ n : ℝ) :=
          div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard) hpow_pos.le
        _ ≤ 1 := (div_le_one hpow_pos).mpr hn_le_pow
        _ ≤ √(n : ℝ) := hone_le_sqrt
    refine ⟨x, fun i ↦ ?_⟩
    have hsplit : (∑ j : Fin m, A i j * (z j - bitToReal (x j))) =
        (∑ j : Fin m, A i j * (z j - q j)) + ∑ j : Fin m, A i j * (q j - bitToReal (x j)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hdyadic_le : (1 - 1 / (2 ^ n : ℝ)) * (160 * √(n : ℝ)) ≤ 160 * √(n : ℝ) :=
      mul_le_of_le_one_left (by positivity) (by linarith [div_pos zero_lt_one hpow_pos])
    calc
      |∑ j : Fin m, A i j * (z j - bitToReal (x j))|
        ≤ |∑ j : Fin m, A i j * (z j - q j)| +
            |∑ j : Fin m, A i j * (q j - bitToReal (x j))| := by rw [hsplit]; exact abs_add_le _ _
      _ ≤ √(n : ℝ) + 160 * √(n : ℝ) := add_le_add (htrunc_le i) ((hx i).trans hdyadic_le)
      _ = 161 * √(n : ℝ) := by ring

/-- **Lovász–Spencer–Vesztergombi linear discrepancy theorem**: for every $n, m \in \mathbb{N}$,
every real matrix $A \in [-1, 1]^{n \times m}$ (`∀ i j, |A i j| ≤ 1`), and every target vector
$z \in [0, 1]^m$, there exists a binary vector $x \in \{0, 1\}^m$ (`Fin m → Fin 2`) such that
$\bigl|\sum_{j} A_{i,j} (z_j - \mathrm{bitToReal}(x_j))\bigr| \le 161\sqrt{n}$ for every row
$i \in \mathrm{Fin}\,n$. -/
theorem exists_bitVec_abs_mulVec_sub_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {z : Fin m → ℝ} (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    ∃ x : Fin m → Fin 2,
      ∀ i : Fin n, |∑ j : Fin m, A i j * (z j - bitToReal (x j))| ≤ 161 * √(n : ℝ) := by
  obtain ⟨z', hz', hcard, hmul⟩ := exists_mulVec_eq_card_floatingCoords_le A hz
  obtain ⟨x, hx⟩ := exists_bitVec_abs_mulVec_sub_le_of_card_floatingCoords_le A hA hz' hcard
  refine ⟨x, fun i ↦ ?_⟩
  have hmul_i : (∑ j : Fin m, A i j * z' j) = ∑ j : Fin m, A i j * z j := by
    simpa only [Matrix.mulVec, dotProduct] using congr_fun hmul i
  have heq : (∑ j : Fin m, A i j * (z j - bitToReal (x j))) =
      ∑ j : Fin m, A i j * (z' j - bitToReal (x j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hmul_i]
  rw [heq]; exact hx i

/-- Supremum-norm formulation of the Lovász–Spencer–Vesztergombi linear discrepancy theorem:
for every $A \in [-1, 1]^{n \times m}$ and $z \in [0, 1]^m$, there exists $x : \mathrm{Fin}\,m \to
\mathrm{Fin}\,2$ with $\lVert A(z - \mathrm{bitToReal} \circ x)\rVert_\infty \le 161\sqrt{n}$. -/
theorem exists_bitVec_norm_mulVec_sub_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, |A i j| ≤ 1) {z : Fin m → ℝ} (hz : z ∈ Set.Icc (0 : Fin m → ℝ) 1) :
    ∃ x : Fin m → Fin 2, ‖A *ᵥ fun j ↦ z j - bitToReal (x j)‖ ≤ 161 * √(n : ℝ) := by
  obtain ⟨x, hx⟩ := exists_bitVec_abs_mulVec_sub_le A hA hz
  refine ⟨x, (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
  simpa only [Real.norm_eq_abs, Matrix.mulVec, dotProduct] using hx i

end LinearDiscrepancy

/-! ### Section 4: $p$-Weighted Matrix Discrepancy, Extremal Discrepancy, and $O(\sqrt{n})$ Bound -/

section WeightedDiscrepancy

/-- The **$p$-weighted discrepancy** $\mathrm{wdisc}_p(A) = \min_{x \in \{0, 1\}^m}
\lVert A(p \cdot \mathbf{1} - x) \rVert_\infty$ of a matrix $A \in M_{n \times m}(\mathbb{R})$ at
target weight $p \in \mathbb{R}$. -/
noncomputable def weightedMatrixDiscrepancy {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ℝ :=
  sInf (Set.range fun x : Fin m → Fin 2 ↦ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖)

/-- Definitional characterization of `Discrepancy.weightedMatrixDiscrepancy`. -/
theorem weightedMatrixDiscrepancy_def {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    weightedMatrixDiscrepancy p A =
      sInf (Set.range fun x : Fin m → Fin 2 ↦ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖) :=
  rfl

/-- Every binary vector $x : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$ upper-bounds
`weightedMatrixDiscrepancy p A`. -/
theorem weightedMatrixDiscrepancy_le {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → Fin 2) :
    weightedMatrixDiscrepancy p A ≤ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨x, rfl⟩

/-- Finite-domain infimum attainment for `weightedMatrixDiscrepancy`: there exists a binary vector
$x : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$ achieving $\mathrm{wdisc}_p(A)$. -/
theorem exists_weightedMatrixDiscrepancy_eq {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ x : Fin m → Fin 2,
      ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ = weightedMatrixDiscrepancy p A := by
  let f : (Fin m → Fin 2) → ℝ := fun x ↦ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨x₀, le_antisymm ?_ (weightedMatrixDiscrepancy_le p A x₀)⟩
  refine le_csInf (Set.range_nonempty f) ?_
  rintro _ ⟨y, rfl⟩; exact hx₀ y (Finset.mem_univ y)

/-- `weightedMatrixDiscrepancy p A` is always nonnegative. -/
theorem weightedMatrixDiscrepancy_nonneg {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ weightedMatrixDiscrepancy p A := by
  obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A
  rw [← hx]; exact norm_nonneg _

/-- Characterization of upper bounds on `weightedMatrixDiscrepancy p A` by binary witnesses. -/
theorem weightedMatrixDiscrepancy_le_iff {n m : ℕ} {p : ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ} :
    weightedMatrixDiscrepancy p A ≤ C ↔
      ∃ x : Fin m → Fin 2, ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ ≤ C :=
  ⟨fun h ↦ let ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A; ⟨x, hx.le.trans h⟩,
    fun ⟨x, hx⟩ ↦ (weightedMatrixDiscrepancy_le p A x).trans hx⟩

/-- Coordinatewise characterization of upper bounds on `weightedMatrixDiscrepancy p A` for
$C \ge 0$. -/
theorem weightedMatrixDiscrepancy_le_iff_forall_abs_le {n m : ℕ} {p : ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {C : ℝ} (hC : 0 ≤ C) :
    weightedMatrixDiscrepancy p A ≤ C ↔
      ∃ x : Fin m → Fin 2,
        ∀ i : Fin n, |∑ j : Fin m, A i j * (p - bitToReal (x j))| ≤ C := by
  rw [weightedMatrixDiscrepancy_le_iff]
  refine exists_congr fun x ↦ ?_
  rw [pi_norm_le_iff_of_nonneg hC]
  simp only [Real.norm_eq_abs, Matrix.mulVec, dotProduct]

/-- Characterization of lower bounds on `weightedMatrixDiscrepancy p A` universally across all
binary vectors $x : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$. -/
theorem le_weightedMatrixDiscrepancy_iff {n m : ℕ} {p : ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ} :
    C ≤ weightedMatrixDiscrepancy p A ↔
      ∀ x : Fin m → Fin 2, C ≤ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ :=
  ⟨fun h x ↦ h.trans (weightedMatrixDiscrepancy_le p A x),
    fun h ↦ let ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A; hx ▸ h x⟩

/-- Complement symmetry $\mathrm{wdisc}_{1 - p}(A) = \mathrm{wdisc}_p(A)$ induced by bit flipping
$x_j \mapsto 1 - x_j$. -/
theorem weightedMatrixDiscrepancy_one_sub {n m : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin m) ℝ) :
    weightedMatrixDiscrepancy (1 - p) A = weightedMatrixDiscrepancy p A := by
  let flip : Fin 2 → Fin 2 := fun b ↦ if b = 0 then 1 else 0
  have hflip_bit : ∀ b : Fin 2, bitToReal (flip b) = 1 - bitToReal b := by
    intro b; fin_cases b <;> simp [flip]
  have hnorm_flip : ∀ x : Fin m → Fin 2,
      ‖A *ᵥ fun j ↦ (1 - p) - bitToReal (flip (x j))‖ =
        ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ := by
    intro x
    have hvec : (fun j : Fin m ↦ (1 - p) - bitToReal (flip (x j))) =
        -(fun j : Fin m ↦ p - bitToReal (x j)) := by
      ext j; rw [Pi.neg_apply, hflip_bit (x j)]; ring
    rw [hvec, Matrix.mulVec_neg, norm_neg]
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A
    calc
      weightedMatrixDiscrepancy (1 - p) A
        ≤ ‖A *ᵥ fun j ↦ (1 - p) - bitToReal (flip (x j))‖ :=
          weightedMatrixDiscrepancy_le (1 - p) A (fun j ↦ flip (x j))
      _ = ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ := hnorm_flip x
      _ = weightedMatrixDiscrepancy p A := hx
  · obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq (1 - p) A
    have hflip_inv : ∀ b : Fin 2, flip (flip b) = b := by intro b; fin_cases b <;> rfl
    calc
      weightedMatrixDiscrepancy p A
        ≤ ‖A *ᵥ fun j ↦ p - bitToReal (flip (x j))‖ :=
          weightedMatrixDiscrepancy_le p A (fun j ↦ flip (x j))
      _ = ‖A *ᵥ fun j ↦ (1 - p) - bitToReal (flip (flip (x j)))‖ := (hnorm_flip _).symm
      _ = ‖A *ᵥ fun j ↦ (1 - p) - bitToReal (x j)‖ := by simp only [hflip_inv]
      _ = weightedMatrixDiscrepancy (1 - p) A := hx

/-- Any matrix with $0$ rows has $p$-weighted discrepancy $0$. -/
@[simp]
theorem weightedMatrixDiscrepancy_zero_rows {m : ℕ} (p : ℝ) (A : Matrix (Fin 0) (Fin m) ℝ) :
    weightedMatrixDiscrepancy p A = 0 := by
  refine le_antisymm ?_ (weightedMatrixDiscrepancy_nonneg p A)
  refine (weightedMatrixDiscrepancy_le p A (fun _ ↦ 0)).trans ?_
  rw [Subsingleton.elim (A *ᵥ fun j ↦ p - bitToReal (0 : Fin 2)) 0, norm_zero]

/-- Any matrix with $0$ columns has $p$-weighted discrepancy $0$. -/
@[simp]
theorem weightedMatrixDiscrepancy_zero_cols {n : ℕ} (p : ℝ) (A : Matrix (Fin n) (Fin 0) ℝ) :
    weightedMatrixDiscrepancy p A = 0 := by
  refine le_antisymm ?_ (weightedMatrixDiscrepancy_nonneg p A)
  refine (weightedMatrixDiscrepancy_le p A Fin.elim0).trans ?_
  have hzero : (A *ᵥ fun j : Fin 0 ↦ p - bitToReal (Fin.elim0 j)) = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hzero, norm_zero]

/-- The zero $n \times m$ matrix has $p$-weighted discrepancy $0$. -/
@[simp]
theorem weightedMatrixDiscrepancy_zero_matrix {n m : ℕ} (p : ℝ) :
    weightedMatrixDiscrepancy p (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  refine le_antisymm ?_ (weightedMatrixDiscrepancy_nonneg p 0)
  simpa using weightedMatrixDiscrepancy_le p (0 : Matrix (Fin n) (Fin m) ℝ) (fun _ ↦ 0)

/-- **Lovász–Spencer–Vesztergombi upper bound for `weightedMatrixDiscrepancy`**: for every
$p \in [0, 1]$ and every matrix $A \in [-1, 1]^{n \times m}$,
$\mathrm{wdisc}_p(A) \le 161\sqrt{n}$. -/
theorem weightedMatrixDiscrepancy_le_of_abs_le_one {n m : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {A : Matrix (Fin n) (Fin m) ℝ} (hA : ∀ i j, |A i j| ≤ 1) :
    weightedMatrixDiscrepancy p A ≤ 161 * √(n : ℝ) := by
  have hz : (fun _ : Fin m ↦ p) ∈ Set.Icc (0 : Fin m → ℝ) 1 := ⟨fun _ ↦ hp.1, fun _ ↦ hp.2⟩
  obtain ⟨x, hx⟩ := exists_bitVec_norm_mulVec_sub_le A hA hz
  exact (weightedMatrixDiscrepancy_le p A x).trans hx

/-- The **extremal $n$-row $p$-weighted discrepancy**
$\mathrm{exwdisc}_p(n) = \sup_{m \in \mathbb{N}} \sup_{A \in [0, 1]^{n \times m}}
\mathrm{wdisc}_p(A)$. -/
noncomputable def maxWeightedDiscrepancy (p : ℝ) (n : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
    (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = weightedMatrixDiscrepancy p A}

/-- Definitional characterization of `Discrepancy.maxWeightedDiscrepancy`. -/
theorem maxWeightedDiscrepancy_def (p : ℝ) (n : ℕ) :
    maxWeightedDiscrepancy p n =
      sSup {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
        (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = weightedMatrixDiscrepancy p A} :=
  rfl

/-- The defining set of $n$-row $[0, 1]$-matrix $p$-weighted discrepancies is always nonempty
(witnessed at $m = 0$). -/
theorem nonempty_weightedMatrixDiscrepancy_set (p : ℝ) (n : ℕ) :
    {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = weightedMatrixDiscrepancy p A}.Nonempty :=
  ⟨0, 0, 0, fun _ j ↦ j.elim0, (weightedMatrixDiscrepancy_zero_cols p 0).symm⟩

/-- For every $p \in [0, 1]$ and $n \in \mathbb{N}$, the set of $[0, 1]^{n \times m}$ $p$-weighted
discrepancies across all $m \in \mathbb{N}$ is bounded above (by $161\sqrt{n}$). -/
theorem bddAbove_weightedMatrixDiscrepancy_set {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    BddAbove {d : ℝ | ∃ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) ∧ d = weightedMatrixDiscrepancy p A} := by
  refine ⟨161 * √(n : ℝ), ?_⟩
  rintro _ ⟨m, A, hA, rfl⟩
  exact weightedMatrixDiscrepancy_le_of_abs_le_one hp fun i j ↦
    abs_le.mpr ⟨by linarith [(hA i j).1], (hA i j).2⟩

/-- Every matrix $A \in [0, 1]^{n \times m}$ has $p$-weighted discrepancy at most
`maxWeightedDiscrepancy p n` whenever $p \in [0, 1]$. -/
theorem weightedMatrixDiscrepancy_le_maxWeightedDiscrepancy {n m : ℕ} {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) :
    weightedMatrixDiscrepancy p A ≤ maxWeightedDiscrepancy p n :=
  le_csSup (bddAbove_weightedMatrixDiscrepancy_set hp n) ⟨m, A, hA, rfl⟩

/-- Supremum characterization of upper bounds on `maxWeightedDiscrepancy p n` for $p \in [0, 1]$. -/
theorem maxWeightedDiscrepancy_le_iff {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} {C : ℝ} :
    maxWeightedDiscrepancy p n ≤ C ↔
      ∀ (m : ℕ) (A : Matrix (Fin n) (Fin m) ℝ),
        (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) → weightedMatrixDiscrepancy p A ≤ C := by
  rw [maxWeightedDiscrepancy_def,
    csSup_le_iff (bddAbove_weightedMatrixDiscrepancy_set hp n)
      (nonempty_weightedMatrixDiscrepancy_set p n)]
  exact ⟨fun h m A hA ↦ h (weightedMatrixDiscrepancy p A) ⟨m, A, hA, rfl⟩,
    fun h _ ⟨m, A, hA, hd⟩ ↦ hd ▸ h m A hA⟩

/-- `maxWeightedDiscrepancy p n` is always nonnegative. -/
theorem maxWeightedDiscrepancy_nonneg (p : ℝ) (n : ℕ) : 0 ≤ maxWeightedDiscrepancy p n := by
  rw [maxWeightedDiscrepancy_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨m, A, _, rfl⟩; exact weightedMatrixDiscrepancy_nonneg p A

/-- At $n = 0$ rows, `maxWeightedDiscrepancy p 0` vanishes identically. -/
@[simp]
theorem maxWeightedDiscrepancy_zero (p : ℝ) : maxWeightedDiscrepancy p 0 = 0 := by
  refine le_antisymm ?_ (maxWeightedDiscrepancy_nonneg p 0)
  rw [maxWeightedDiscrepancy_def]
  refine csSup_le (nonempty_weightedMatrixDiscrepancy_set p 0) ?_
  rintro _ ⟨m, A, _, rfl⟩; rw [weightedMatrixDiscrepancy_zero_rows]

/-- Complement symmetry $\mathrm{exwdisc}_{1 - p}(n) = \mathrm{exwdisc}_p(n)$. -/
theorem maxWeightedDiscrepancy_one_sub (p : ℝ) (n : ℕ) :
    maxWeightedDiscrepancy (1 - p) n = maxWeightedDiscrepancy p n := by
  simp only [maxWeightedDiscrepancy_def, weightedMatrixDiscrepancy_one_sub]

/-- Row-count monotonicity: $\mathrm{exwdisc}_p(n_1) \le \mathrm{exwdisc}_p(n_2)$ whenever
$n_1 \le n_2$ and $p \in [0, 1]$, proved by padding with $n_2 - n_1$ zero rows. -/
theorem maxWeightedDiscrepancy_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    maxWeightedDiscrepancy p n₁ ≤ maxWeightedDiscrepancy p n₂ := by
  rw [maxWeightedDiscrepancy_le_iff hp]
  intro m A hA
  let A' : Matrix (Fin n₂) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if hi : i.val < n₁ then A ⟨i.val, hi⟩ j else 0
  have hA' : ∀ i j, A' i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
    dsimp [A']; split_ifs with hi
    · exact hA ⟨i.val, hi⟩ j
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨x, hx⟩ := exists_weightedMatrixDiscrepancy_eq p A'
  have hnorm_le :
      ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ ≤ ‖A' *ᵥ fun j ↦ p - bitToReal (x j)‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    let i' : Fin n₂ := ⟨i.val, i.isLt.trans_le hn⟩
    have hrow :
        (A *ᵥ fun j ↦ p - bitToReal (x j)) i = (A' *ᵥ fun j ↦ p - bitToReal (x j)) i' := by
      simp [Matrix.mulVec, dotProduct, A', i', i.isLt]
    rw [hrow]; exact norm_le_pi_norm (A' *ᵥ fun j ↦ p - bitToReal (x j)) i'
  calc
    weightedMatrixDiscrepancy p A
      ≤ ‖A *ᵥ fun j ↦ p - bitToReal (x j)‖ := weightedMatrixDiscrepancy_le p A x
    _ ≤ ‖A' *ᵥ fun j ↦ p - bitToReal (x j)‖ := hnorm_le
    _ = weightedMatrixDiscrepancy p A' := hx
    _ ≤ maxWeightedDiscrepancy p n₂ := weightedMatrixDiscrepancy_le_maxWeightedDiscrepancy hp hA'

/-- **Explicit Lovász–Spencer–Vesztergombi extremal $p$-weighted discrepancy bound**: for all
$p \in [0, 1]$ and $n \in \mathbb{N}$, $\mathrm{exwdisc}_p(n) \le 161\sqrt{n}$. -/
theorem maxWeightedDiscrepancy_le_lsvConst_mul_sqrt {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) :
    maxWeightedDiscrepancy p n ≤ 161 * √(n : ℝ) :=
  (maxWeightedDiscrepancy_le_iff hp).mpr fun _ A hA ↦
    weightedMatrixDiscrepancy_le_of_abs_le_one hp fun i j ↦
      abs_le.mpr ⟨by linarith [(hA i j).1], (hA i j).2⟩

/-- **Extremal $p$-weighted discrepancy $O(\sqrt{n})$ upper bound** (Lovász–Spencer–Vesztergombi
1986): there exists a universal constant $\gamma \ge 1$ such that
$\mathrm{exwdisc}_p(n) \le \gamma \sqrt{n}$ for all $n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem exists_ge_one_maxWeightedDiscrepancy_le :
    ∃ γ : ℝ, 1 ≤ γ ∧
      ∀ (n : ℕ) (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 → maxWeightedDiscrepancy p n ≤ γ * √(n : ℝ) :=
  ⟨161, by norm_num, fun n p hp ↦ maxWeightedDiscrepancy_le_lsvConst_mul_sqrt hp n⟩

end WeightedDiscrepancy

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma pi_fin_one_norm (v : Fin 1 → ℝ) : ‖v‖ = |v 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ ?_) ?_
  · fin_cases i; simp
  · simpa using norm_le_pi_norm v 0

/-- Exact evaluation on the $1 \times 1$ unit matrix at $p = 1 / 2$:
$\mathrm{wdisc}_{1/2}([1]) = 1 / 2$. -/
theorem weightedMatrixDiscrepancy_half_ones_one_by_one :
    weightedMatrixDiscrepancy (1 / 2) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) = 1 / 2 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have heval : ∀ x : Fin 1 → Fin 2, ‖A *ᵥ fun j ↦ (1 / 2 : ℝ) - bitToReal (x j)‖ = 1 / 2 := by
    intro x
    rw [pi_fin_one_norm]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, A, Matrix.of_apply, one_mul]
    rcases bitToReal_eq_zero_or_one (x 0) with h | h <;> rw [h] <;> norm_num
  refine le_antisymm ?_ ?_
  · exact (weightedMatrixDiscrepancy_le (1 / 2) A (fun _ ↦ 0)).trans_eq (heval _)
  · exact le_weightedMatrixDiscrepancy_iff.mpr fun x ↦ (heval x).ge

/-- Exact evaluation on the $1 \times 2$ all-ones matrix at $p = 1 / 3$:
$\mathrm{wdisc}_{1/3}([1, 1]) = 1 / 3$, attained at $x = (0, 1)$ where $|2/3 - 1| = 1/3$. -/
theorem weightedMatrixDiscrepancy_third_ones_one_by_two :
    weightedMatrixDiscrepancy (1 / 3) (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) =
      1 / 3 := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have heval : ∀ x : Fin 2 → Fin 2,
      ‖A *ᵥ fun j ↦ (1 / 3 : ℝ) - bitToReal (x j)‖ =
        |(2 / 3 : ℝ) - bitToReal (x 0) - bitToReal (x 1)| := by
    intro x
    rw [pi_fin_one_norm]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply, one_mul]
    congr 1; ring
  refine le_antisymm ?_ ?_
  · let x₀ : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    refine (weightedMatrixDiscrepancy_le (1 / 3) A x₀).trans ?_
    rw [heval x₀]
    have hx0 : x₀ 0 = 0 := rfl
    have hx1 : x₀ 1 = 1 := rfl
    rw [hx0, hx1, bitToReal_zero, bitToReal_one]; norm_num
  · refine le_weightedMatrixDiscrepancy_iff.mpr fun x ↦ ?_
    rw [heval x]
    rcases bitToReal_eq_zero_or_one (x 0) with h0 | h0 <;>
      rcases bitToReal_eq_zero_or_one (x 1) with h1 | h1 <;> rw [h0, h1] <;> norm_num

/-- Non-triviality lower bound for extremal $p$-weighted discrepancy at $n = 1$, $p = 1 / 2$:
$1 / 2 \le \mathrm{exwdisc}_{1/2}(1)$. -/
theorem one_half_le_maxWeightedDiscrepancy_one :
    (1 / 2 : ℝ) ≤ maxWeightedDiscrepancy (1 / 2) 1 :=
  calc
    (1 / 2 : ℝ)
      = weightedMatrixDiscrepancy (1 / 2) (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) :=
        weightedMatrixDiscrepancy_half_ones_one_by_one.symm
    _ ≤ maxWeightedDiscrepancy (1 / 2) 1 :=
        weightedMatrixDiscrepancy_le_maxWeightedDiscrepancy (by norm_num)
          fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Concrete $2 \times 3$ fractional witness for
`exists_isSignVectorOn_abs_sum_mul_le_spencer` on the 2-column subset $\{0, 1\} \subseteq
\mathrm{Fin}\,3$. -/
theorem exists_isSignVectorOn_spencer_two_by_three_witness :
    ∃ χ : Fin 3 → ℝ,
      IsSignVectorOn (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) χ ∧
      ∀ i : Fin 2,
        |∑ j ∈ ({0, 1} : Finset (Fin 3)),
          (Matrix.of fun (r : Fin 2) (c : Fin 3) ↦
            if r.val = c.val then (1 / 2 : ℝ) else -1 / 3) i j * χ j| ≤ 160 * √(2 : ℝ) := by
  refine exists_isSignVectorOn_abs_sum_mul_le_spencer
    (Matrix.of fun (r : Fin 2) (c : Fin 3) ↦ if r.val = c.val then (1 / 2 : ℝ) else -1 / 3)
    (fun i j ↦ ?_) ({0, 1} : Finset (Fin 3)) (by decide)
  simp only [Matrix.of_apply]; split_ifs <;> norm_num

/-- Concrete $2 \times 3$ fractional witness for `exists_bitVec_abs_mulVec_sub_le` at target
$z = (1/3, 1/3, 1/3) \in [0, 1]^3$ (where $|\mathrm{floatingCoords}(z)| = 3 > 2 = n$, exercising
both rank–nullity floating-coordinate reduction and dyadic bit-peeling). -/
theorem exists_bitVec_lsv_two_by_three_witness :
    ∃ x : Fin 3 → Fin 2,
      ∀ i : Fin 2,
        |∑ j : Fin 3,
          (Matrix.of fun (r : Fin 2) (c : Fin 3) ↦
            if r.val = c.val then (3 / 4 : ℝ) else -2 / 5) i j *
            ((1 / 3 : ℝ) - bitToReal (x j))| ≤ 161 * √(2 : ℝ) := by
  refine exists_bitVec_abs_mulVec_sub_le
    (Matrix.of fun (r : Fin 2) (c : Fin 3) ↦ if r.val = c.val then (3 / 4 : ℝ) else -2 / 5)
    (fun i j ↦ ?_) (z := fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  simp only [Matrix.of_apply]; split_ifs <;> norm_num

end Witnesses

end Discrepancy
