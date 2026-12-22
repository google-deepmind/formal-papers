module

public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.NumericalAnalysis.ScatteredData.TrigBernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Lagrange

/-!
# Subcube Polynomial Norming on Symmetric Hypercubes

Explicit polynomial subcube norming bounds on $[-1, 1]^d \subset \mathbb{R}^d$ for scattered point
sets intersecting every uniform subcube of side length $2 / q$ (Madych and Nelson 1992):
1. **Coordinate slices & cosine pullbacks**: univariate coordinate slices
   `RadialBasis.exists_polynomial_coord_slice_of_mem_euclideanPolySubspace`, 1D representation
   `RadialBasis.exists_polynomial_of_mem_euclideanPolySubspace_one`, and cosine pullbacks
   `RadialBasis.isTrigPolyDegLe_comp_cos_of_mem_euclideanPolySubspace`.
2. **Univariate subcube norming**: `RadialBasis.supNormOn_symmetricCube_le_of_subcube_one` via
   Lagrange interpolation ($q \ge 2(\ell + 1)$, constant $12^\ell (\ell + 1)$).
3. **Bivariate & multivariate subcube norming**: damped-polynomial interior confinement on
   $[-1, 1]^2$ (`RadialBasis.supNormOn_symmetricCube_le_of_subcube_two`, $q \ge 12(\ell + 1)$,
   constant $60 \cdot 49^\ell$) and $[-1, 1]^d$ for $d \ge 3$
   (`RadialBasis.supNormOn_symmetricCube_le_of_subcube_ge_three`, $q \ge 26 d(\ell + 1)$, constant
   $\frac{5}{2} \cdot 6^{d \ell}$).

## Main declarations

* `RadialBasis.exists_polynomial_coord_slice_of_mem_euclideanPolySubspace`,
  `RadialBasis.exists_polynomial_of_mem_euclideanPolySubspace_one`,
  `RadialBasis.isTrigPolyDegLe_comp_cos_of_mem_euclideanPolySubspace`.
* `RadialBasis.supNormOn_symmetricCube_le_of_subcube_one`,
  `RadialBasis.supNormOn_symmetricCube_le_of_subcube_two`,
  `RadialBasis.supNormOn_symmetricCube_le_of_subcube_ge_three`.

## References

* Chris. J. Oates, Toni Karvonen, Aretha L. Teckentrup, Marina Strocchi, Steven A. Niederer,
  *Probabilistic Richardson Extrapolation*, arXiv:2401.07562 (2024) (source licensed under CC BY
  4.0).
-/

public section

open Set Function Filter

namespace RadialBasis

/-! ### 1. Coordinate Slices and Angular Cosine Pullbacks -/

/-- Every coordinate slice `s ↦ p (update u i s)` of `p ∈ euclideanPolySubspace d ℓ` is given by
a univariate polynomial `P : Polynomial ℝ` with `P.natDegree ≤ ℓ`. -/
theorem exists_polynomial_coord_slice_of_mem_euclideanPolySubspace {d ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ ℓ ∧
      ∀ s : ℝ, p (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s)) = P.eval s := by
  classical
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α, rfl⟩ := hq
    let c₀ : ℝ := ∏ j ∈ Finset.univ.erase i, (u j) ^ (α.val j)
    refine ⟨Polynomial.C c₀ * Polynomial.X ^ (α.val i), (Polynomial.natDegree_C_mul_X_pow_le c₀
      (α.val i)).trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      α.property), fun s ↦ ?_⟩
    change euclideanMonomial d α.val (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s)) = _
    rw [euclideanMonomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        (WithLp.toLp 2 (Function.update (WithLp.ofLp u) i s) j) ^ (α.val j)) = c₀ :=
      Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    rw [hrest, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_comm]; simp
  | zero => exact ⟨0, Nat.zero_le _, fun _ ↦ by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨P₁, hd₁, he₁⟩ := h₁; obtain ⟨P₂, hd₂, he₂⟩ := h₂
    exact ⟨P₁ + P₂, (Polynomial.natDegree_add_le _ _).trans (max_le hd₁ hd₂),
      fun s ↦ by simp [he₁ s, he₂ s]⟩
  | smul c _ _ hq =>
    obtain ⟨P, hd, he⟩ := hq
    exact ⟨Polynomial.C c * P, (Polynomial.natDegree_C_mul_le c P).trans hd, fun s ↦ by simp [he s]⟩

/-- Every `p ∈ euclideanPolySubspace 1 ℓ` has the form `y ↦ P.eval (y 0)` with
`P.natDegree ≤ ℓ`. -/
theorem exists_polynomial_of_mem_euclideanPolySubspace_one {ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} (hp : p ∈ euclideanPolySubspace 1 ℓ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ ℓ ∧ ∀ y : EuclideanSpace ℝ (Fin 1), p y = P.eval (y 0) := by
  obtain ⟨P, hd, he⟩ := exists_polynomial_coord_slice_of_mem_euclideanPolySubspace hp 0 0
  refine ⟨P, hd, fun y ↦ ?_⟩
  rw [← he (y 0)]; congr 1; ext j; fin_cases j; simp

private lemma isTrigPolyDegLe_finset_prod {ι : Type*} (s : Finset ι) {deg : ι → ℕ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, IsTrigPolyDegLe (deg i) (F i)) :
    IsTrigPolyDegLe (∑ i ∈ s, deg i) (fun φ ↦ ∏ i ∈ s, F i φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTrigPolyDegLe_const 1
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Pulling back `p ∈ euclideanPolySubspace d ℓ` along `s ↦ (cos (φ₀_i + σ_i * s))_i` with
`|σ_i| ≤ 1` yields a trigonometric polynomial of degree at most `ℓ`. -/
theorem isTrigPolyDegLe_comp_cos_of_mem_euclideanPolySubspace {d ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    (φ₀ : Fin d → ℝ) (σ : Fin d → ℤ) (hσ : ∀ i : Fin d, (σ i).natAbs ≤ 1) :
    IsTrigPolyDegLe ℓ
      (fun s ↦ p (WithLp.toLp 2 fun i : Fin d ↦ Real.cos (φ₀ i + (σ i : ℝ) * s))) := by
  have hcoord : ∀ i, IsTrigPolyDegLe 1 (fun s ↦ Real.cos (φ₀ i + (σ i : ℝ) * s)) := fun i ↦ by
    rcases (by have := hσ i; omega : σ i = 0 ∨ σ i = 1 ∨ σ i = -1) with h0 | h1 | hm1
    · simp_rw [h0, Int.cast_zero, zero_mul, add_zero]
      exact (isTrigPolyDegLe_const (Real.cos (φ₀ i))).mono (by omega)
    · rw [show (fun s ↦ Real.cos (φ₀ i + (σ i : ℝ) * s)) = fun s ↦ Real.cos (s + φ₀ i) from
        funext fun s ↦ by rw [h1]; push_cast; ring_nf]
      exact isTrigPolyDegLe_cos.comp_add_right (φ₀ i)
    · rw [show (fun s ↦ Real.cos (φ₀ i + (σ i : ℝ) * s)) = fun s ↦ Real.cos (-s + φ₀ i) from
        funext fun s ↦ by rw [hm1]; push_cast; ring_nf]
      exact (isTrigPolyDegLe_cos.comp_add_right (φ₀ i)).comp_neg
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨α, rfl⟩ := hq
    rw [show (fun s ↦ euclideanMonomial d α.val
          (WithLp.toLp 2 fun i : Fin d ↦ Real.cos (φ₀ i + (σ i : ℝ) * s))) =
        fun s ↦ ∏ i : Fin d, (Real.cos (φ₀ i + (σ i : ℝ) * s)) ^ (α.val i) from
      funext fun s ↦ by simp [euclideanMonomial_def]]
    exact (isTrigPolyDegLe_finset_prod Finset.univ fun i _ ↦ by
      simpa [Nat.mul_one] using (hcoord i).pow (α.val i)).mono α.property
  | zero => simpa using (isTrigPolyDegLe_const 0).mono (Nat.zero_le ℓ)
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h₁ => exact h₁.const_mul c

/-! ### 2. Symmetric Hypercube Geometry and Univariate Subcube Norming -/

private def symCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1}

private lemma isCompact_symCube (d : ℕ) : IsCompact (symCube d) := by
  have hclosed : IsClosed (symCube d) := by
    rw [show symCube d = ⋂ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1 : ℝ) 1 by
      ext u; simp [symCube]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt d, fun u hu ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖u i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
    rw [Real.norm_eq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hu i)) 2
  exact Real.sqrt_le_sqrt (hsum.trans_eq (by simp))

private lemma zero_mem_symCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ symCube d :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma exists_subcube_index_symCube {d q : ℕ} (hq : 1 ≤ q)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ symCube d) :
    ∃ k : Fin d → Fin q, ∀ i : Fin d,
      u i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))) := by
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set δ := 2 / (q : ℝ); have hδ_pos : 0 < δ := div_pos zero_lt_two hq_real_pos
  refine ⟨fun i ↦ ⟨min (Nat.floor ((u i + 1) / δ)) (q - 1),
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hq Nat.one_pos)⟩, fun i ↦ ?_⟩
  have hui := hu i
  have hle_q : (u i + 1) / δ ≤ (q : ℝ) := (div_le_iff₀ hδ_pos).mpr
    (by have : (q : ℝ) * δ = 2 := mul_div_cancel₀ 2 hq_real_pos.ne'; linarith [hui.2])
  set n := Nat.floor ((u i + 1) / δ)
  have hn_le : (n : ℝ) ≤ (u i + 1) / δ := Nat.floor_le (div_nonneg (by linarith [hui.1]) hδ_pos.le)
  have hlt_n1 : (u i + 1) / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hn_le_q : n ≤ q := by exact_mod_cast hn_le.trans hle_q
  change -1 + ((min n (q - 1) : ℕ) : ℝ) * δ ≤ u i ∧ u i ≤ -1 + (((min n (q - 1) : ℕ) : ℝ) + 1) * δ
  rcases le_or_gt n (q - 1) with hle | hgt
  · rw [Nat.min_eq_left hle]
    exact ⟨by linarith [(le_div_iff₀ hδ_pos).mp hn_le],
      by linarith [((div_lt_iff₀ hδ_pos).mp hlt_n1).le]⟩
  · have hnq : (n : ℝ) = (q : ℝ) := by exact_mod_cast (by omega : n = q)
    rw [Nat.min_eq_right hgt.le, Nat.cast_sub hq, Nat.cast_one]
    have hueq := (div_eq_iff hδ_pos.ne').mp (le_antisymm hle_q (hnq ▸ hn_le))
    exact ⟨by linarith, by linarith⟩

private def natDist (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private lemma cast_natDist_eq_abs_sub (a b : ℕ) :
    ((natDist a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  dsimp [natDist]; split_ifs with h
  · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub (by omega), abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega)))]

private lemma prod_bij_nat {s t : Finset ℕ} (e d : ℕ → ℕ) (he : ∀ x ∈ s, e x ∈ t)
    (hd : ∀ y ∈ t, d y ∈ s) (hde : ∀ x ∈ s, d (e x) = x) (hed : ∀ y ∈ t, e (d y) = y)
    (f : ℕ → ℕ) : (∏ x ∈ s, f x) = ∏ y ∈ t, f (d y) :=
  Finset.prod_bij (fun x _ ↦ e x) he (fun x₁ hx₁ x₂ hx₂ h ↦ by rw [← hde x₁ hx₁, ← hde x₂ hx₂, h])
    (fun y hy ↦ ⟨d y, hd y hy, hed y hy⟩) (fun x hx ↦ by rw [hde x hx])

private lemma prod_range_add_one_eq_fac : ∀ n : ℕ, (∏ j ∈ Finset.range n, (j + 1)) = n.factorial
  | 0 => by simp
  | n + 1 => by rw [Finset.prod_range_succ, prod_range_add_one_eq_fac n, Nat.factorial_succ]; ring

private lemma prod_range_sub_eq_fac (n : ℕ) : (∏ j ∈ Finset.range n, (n - j)) = n.factorial := by
  rw [← prod_range_add_one_eq_fac n, ← Finset.prod_range_reflect]
  exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega

private lemma choose_succ_le_two_pow (m : ℕ) : ∀ k : ℕ, (m + 1).choose k ≤ 2 ^ m := by
  induction m with
  | zero => rintro (_ | _ | k) <;> [simp; simp; (rw [Nat.choose_eq_zero_of_lt (by omega)]; omega)]
  | succ m ih =>
    rintro (_ | k)
    · exact Nat.one_le_two_pow
    · rw [Nat.choose_succ_succ, pow_succ, mul_two]; exact Nat.add_le_add (ih k) (ih (k + 1))

private lemma prod_erase_add_one_le_two_pow (m k : ℕ) (hkm : k ≤ m) :
    (∏ s ∈ (Finset.range (m + 1)).erase k, (s + 1)) ≤
      2 ^ m * ∏ s ∈ (Finset.range (m + 1)).erase k, natDist k s := by
  have hrhs : (∏ s ∈ (Finset.range (m + 1)).erase k, natDist k s) =
      k.factorial * (m - k).factorial := by
    rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (m + 1)).erase k) (· ≤ k)]
    have hf1 : ((Finset.range (m + 1)).erase k).filter (· ≤ k) = Finset.range k := by
      ext s; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
    have hp1 : (∏ s ∈ Finset.range k, natDist k s) = k.factorial := by
      rw [← prod_range_sub_eq_fac k]
      exact Finset.prod_congr rfl fun s hs ↦ by
        have := Finset.mem_range.mp hs; dsimp [natDist]; split_ifs <;> omega
    have hp2 : (∏ s ∈ ((Finset.range (m + 1)).erase k).filter (¬ · ≤ k), natDist k s) =
        (m - k).factorial := by
      rw [prod_bij_nat (t := Finset.range (m - k)) (· - (k + 1)) (k + 1 + ·)
        (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
        (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
        (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
        (fun _ _ ↦ by omega), ← prod_range_add_one_eq_fac (m - k)]
      exact Finset.prod_congr rfl fun _ _ ↦ by dsimp [natDist]; split_ifs <;> omega
    rw [hf1, hp1, hp2]
  have hlhs_mul : (k + 1) * ∏ s ∈ (Finset.range (m + 1)).erase k, (s + 1) =
      (k + 1) * ((m + 1).choose (k + 1) * (k.factorial * (m - k).factorial)) := by
    rw [Finset.mul_prod_erase (Finset.range (m + 1)) (fun s ↦ s + 1)
      (Finset.mem_range.mpr (by omega)), prod_range_add_one_eq_fac]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
    rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ] at hch; linarith
  rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) hlhs_mul, hrhs]
  exact Nat.mul_le_mul_right _ (choose_succ_le_two_pow m (k + 1))

private lemma prod_erase_natDist_succ_le_of_le {ℓ r i : ℕ} (hri : r ≤ i) (hi : i ≤ ℓ) :
    (∏ j ∈ (Finset.range (ℓ + 1)).erase i, (natDist r j + 1)) ≤
      2 ^ ℓ * ∏ j ∈ (Finset.range (ℓ + 1)).erase i, natDist i j := by
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (ℓ + 1)).erase i) (· < r),
    ← Finset.prod_filter_mul_prod_filter_not ((Finset.range (ℓ + 1)).erase i) (· < r)]
  have hf_lt : ((Finset.range (ℓ + 1)).erase i).filter (· < r) = Finset.range r := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega
  have hleft : (∏ j ∈ Finset.range r, (natDist r j + 1)) ≤
      2 ^ r * ∏ j ∈ Finset.range r, natDist i j := by
    have hshift : ∀ n : ℕ, (∏ t ∈ Finset.range n, (t + 2)) = (n + 1).factorial := fun n ↦ by
      induction n with | zero => simp | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1), mul_comm]
    have hc : (∏ j ∈ Finset.range r, (natDist r j + 1)) = ∏ x ∈ Finset.range r, (r - 1 - x + 2) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj; dsimp [natDist]; split_ifs <;> omega
    rw [hc, Finset.prod_range_reflect (fun t ↦ t + 2) r, hshift r, Nat.factorial_succ]
    refine Nat.mul_le_mul (by simpa using choose_succ_le_two_pow r 1) ?_
    rw [← prod_range_sub_eq_fac r]
    exact Finset.prod_le_prod fun j hj ↦ by
      have := Finset.mem_range.mp hj; dsimp [natDist]; split_ifs <;> omega
  have hb_shift : ∀ f : ℕ → ℕ,
      (∏ j ∈ ((Finset.range (ℓ + 1)).erase i).filter (¬ · < r), f j) =
      ∏ s ∈ (Finset.range (ℓ - r + 1)).erase (i - r), f (r + s) :=
    prod_bij_nat (· - r) (r + ·)
      (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
      (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
      (fun _ h ↦ by simp_all only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]; omega)
      (fun _ _ ↦ by omega)
  have hright : (∏ j ∈ ((Finset.range (ℓ + 1)).erase i).filter (¬ · < r), (natDist r j + 1)) ≤
      2 ^ (ℓ - r) * ∏ j ∈ ((Finset.range (ℓ + 1)).erase i).filter (¬ · < r), natDist i j := by
    have hc1 : (∏ s ∈ (Finset.range (ℓ - r + 1)).erase (i - r), (natDist r (r + s) + 1)) =
        ∏ s ∈ (Finset.range (ℓ - r + 1)).erase (i - r), (s + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ by dsimp [natDist]; split_ifs <;> omega
    have hc2 : (∏ s ∈ (Finset.range (ℓ - r + 1)).erase (i - r), natDist i (r + s)) =
        ∏ s ∈ (Finset.range (ℓ - r + 1)).erase (i - r), natDist (i - r) s :=
      Finset.prod_congr rfl fun _ _ ↦ by dsimp [natDist]; split_ifs <;> omega
    rw [hb_shift (fun j ↦ natDist r j + 1), hb_shift (fun j ↦ natDist i j), hc1, hc2]
    exact prod_erase_add_one_le_two_pow (ℓ - r) (i - r) (by omega)
  rw [hf_lt]
  set P₁ := ∏ j ∈ Finset.range r, natDist i j
  set P₂ := ∏ j ∈ ((Finset.range (ℓ + 1)).erase i).filter (¬ · < r), natDist i j
  exact (Nat.mul_le_mul hleft hright).trans_eq <| by
    rw [show (2 ^ r * P₁) * (2 ^ (ℓ - r) * P₂) = (2 ^ r * 2 ^ (ℓ - r)) * (P₁ * P₂) by ring,
      ← pow_add, Nat.add_sub_cancel' (hri.trans hi)]

private lemma prod_fin_erase_natDist_succ_le {ℓ : ℕ} (r i : Fin (ℓ + 1)) :
    (∏ j ∈ Finset.univ.erase i, (natDist r.val j.val + 1)) ≤
      2 ^ ℓ * ∏ j ∈ Finset.univ.erase i, natDist i.val j.val := by
  have hb1 : ∀ f : ℕ → ℕ, (∏ j ∈ Finset.univ.erase i, f j.val) =
      ∏ s ∈ (Finset.range (ℓ + 1)).erase i.val, f s := fun f ↦
    Finset.prod_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_erase.mpr
        ⟨Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1, Finset.mem_range.mpr j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun s hs ↦ ⟨⟨s, Finset.mem_range.mp (Finset.mem_erase.mp hs).2⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hs).1 (congrArg Fin.val h),
          Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hb1 (fun s ↦ natDist r.val s + 1), hb1 (fun s ↦ natDist i.val s)]
  rcases le_or_gt r.val i.val with hle | hgt
  · exact prod_erase_natDist_succ_le_of_le hle (Nat.lt_succ_iff.mp i.isLt)
  · have hrefl : ∀ f : ℕ → ℕ, (∏ s ∈ (Finset.range (ℓ + 1)).erase i.val, f s) =
        ∏ t ∈ (Finset.range (ℓ + 1)).erase (ℓ - i.val), f (ℓ - t) :=
      prod_bij_nat (ℓ - ·) (ℓ - ·)
        (fun _ hs ↦ by simp only [Finset.mem_erase, Finset.mem_range] at hs ⊢; omega)
        (fun _ ht ↦ by simp only [Finset.mem_erase, Finset.mem_range] at ht ⊢; omega)
        (fun _ hs ↦ by simp only [Finset.mem_erase, Finset.mem_range] at hs; omega)
        (fun _ ht ↦ by simp only [Finset.mem_erase, Finset.mem_range] at ht; omega)
    have hc1 : (∏ t ∈ (Finset.range (ℓ + 1)).erase (ℓ - i.val), (natDist r.val (ℓ - t) + 1)) =
        ∏ t ∈ (Finset.range (ℓ + 1)).erase (ℓ - i.val), (natDist (ℓ - r.val) t + 1) :=
      Finset.prod_congr rfl fun _ ht ↦ by
        have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; have := r.isLt
        dsimp [natDist]; split_ifs <;> omega
    have hc2 : (∏ t ∈ (Finset.range (ℓ + 1)).erase (ℓ - i.val), natDist i.val (ℓ - t)) =
        ∏ t ∈ (Finset.range (ℓ + 1)).erase (ℓ - i.val), natDist (ℓ - i.val) t :=
      Finset.prod_congr rfl fun _ ht ↦ by
        have := Finset.mem_range.mp (Finset.mem_erase.mp ht).2; have := i.isLt
        dsimp [natDist]; split_ifs <;> omega
    rw [hrefl (fun s ↦ natDist r.val s + 1), hrefl (fun s ↦ natDist i.val s), hc1, hc2]
    exact prod_erase_natDist_succ_le_of_le (by omega) (by omega)

private lemma subcube_nodes_spacing_and_window {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 2 * (ℓ + 1) ≤ q)
    {v : Fin (ℓ + 1) → ℝ}
    (hv : ∀ j : Fin (ℓ + 1),
      v j ∈ Set.Icc (-1 + (((j.val * q) / (ℓ + 1) : ℕ) : ℝ) * (2 / (q : ℝ)))
        (-1 + ((((j.val * q) / (ℓ + 1) : ℕ) : ℝ) + 1) * (2 / (q : ℝ)))) :
    (∀ {i j : Fin (ℓ + 1)}, i ≠ j →
      2 * ((natDist i.val j.val : ℕ) : ℝ) / (3 * ((ℓ : ℝ) + 1)) ≤ |v i - v j|) ∧
    (∀ (r j : Fin (ℓ + 1)) {y₀ : ℝ},
      y₀ ∈ Set.Icc (-1 + 2 * (r.val : ℝ) / ((ℓ : ℝ) + 1))
        (-1 + 2 * ((r.val : ℝ) + 1) / ((ℓ : ℝ) + 1)) →
      |y₀ - v j| ≤ 4 * (((natDist r.val j.val : ℕ) : ℝ) + 1) / ((ℓ : ℝ) + 1)) := by
  set L : ℝ := (ℓ : ℝ) + 1; have hL_pos : 0 < L := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_real : 2 * L ≤ (q : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hq; push_cast at this; dsimp [L]; linarith
  let kNat : Fin (ℓ + 1) → ℕ := fun j ↦ (j.val * q) / (ℓ + 1)
  have hv_gap_lt : ∀ {i j : Fin (ℓ + 1)}, i.val < j.val →
      2 * ((j.val : ℝ) - (i.val : ℝ)) / (3 * L) ≤ v j - v i := by
    intro i j hij
    set m := j.val - i.val; set d := (m * q) / (ℓ + 1)
    have hdiv_d : (ℓ + 1) * d + (m * q) % (ℓ + 1) = m * q := Nat.div_add_mod (m * q) (ℓ + 1)
    have hmod_d := Nat.mod_lt (m * q) (by omega : 0 < ℓ + 1); have hm1 : 1 ≤ m := by omega
    have hd2 : 2 ≤ d := by
      by_contra! hlt; nlinarith [Nat.mul_le_mul_left (ℓ + 1) (show d ≤ 1 by omega)]
    have hd_3 : m * q < 3 * (d - 1) * (ℓ + 1) := by
      rcases Nat.eq_or_lt_of_le hd2 with hd_eq | hd3
      · rw [← hd_eq] at hdiv_d ⊢; omega
      · nlinarith [Nat.mul_le_mul_right (ℓ + 1) (show d + 1 ≤ 3 * (d - 1) by omega)]
    have hdiv_i := Nat.div_add_mod (i.val * q) (ℓ + 1)
    have hdiv_j := Nat.div_add_mod (j.val * q) (ℓ + 1)
    have hmod_j := Nat.mod_lt (j.val * q) (by omega : 0 < ℓ + 1)
    have hsum_ij : i.val * q + m * q = j.val * q := by nlinarith [show i.val + m = j.val by omega]
    have hkd_le : kNat i + d ≤ kNat j := by
      by_contra! hlt
      have hm := Nat.mul_le_mul_left (ℓ + 1) (show kNat j + 1 ≤ kNat i + d by omega)
      rw [mul_add, mul_add, mul_one] at hm; dsimp [kNat] at hm; omega
    have hkd_real : ((d - 1 : ℕ) : ℝ) ≤ (kNat j : ℝ) - (kNat i : ℝ) - 1 := by
      have h1 : ((kNat i + d : ℕ) : ℝ) ≤ (kNat j : ℝ) := by exact_mod_cast hkd_le
      have h2 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      push_cast at h1; linarith
    have hd3_real : (m : ℝ) * (q : ℝ) ≤ 3 * ((d - 1 : ℕ) : ℝ) * L := by
      have := (Nat.cast_le (α := ℝ)).mpr hd_3.le; push_cast at this; dsimp [L]; linarith
    have hfrac : 2 * (m : ℝ) / (3 * L) ≤ ((d - 1 : ℕ) : ℝ) * (2 / (q : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hq_pos]; nlinarith
    rw [show (j.val : ℝ) - (i.val : ℝ) = (m : ℝ) by
      change _ = ((j.val - i.val : ℕ) : ℝ); rw [Nat.cast_sub hij.le]]
    exact hfrac.trans ((mul_le_mul_of_nonneg_right hkd_real (by positivity)).trans
      (by linarith [(hv i).2, (hv j).1]))
  refine ⟨fun {i j} hij ↦ ?_, fun r j {y₀} hy_sub ↦ ?_⟩
  · rw [cast_natDist_eq_abs_sub]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hr : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hlt
      rw [abs_sub_comm (i.val : ℝ), abs_of_pos (sub_pos.mpr hr), abs_sub_comm (v i)]
      exact (hv_gap_lt hlt).trans (le_abs_self _)
    · have hr : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (sub_pos.mpr hr)]; exact (hv_gap_lt hgt).trans (le_abs_self _)
  · have hy_l : 2 * (r.val : ℝ) ≤ (y₀ + 1) * L := by
      have h := mul_le_mul_of_nonneg_right hy_sub.1 hL_pos.le
      rw [add_mul, div_mul_cancel₀ _ hL_pos.ne'] at h; linarith
    have hy_u : (y₀ + 1) * L ≤ 2 * ((r.val : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_right hy_sub.2 hL_pos.le
      rw [add_mul, div_mul_cancel₀ _ hL_pos.ne'] at h; linarith
    have hvq_l : 2 * (kNat j : ℝ) ≤ (v j + 1) * (q : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (hv j).1 hq_pos.le
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hq_pos.ne'] at h; linarith
    have hvq_u : (v j + 1) * (q : ℝ) ≤ 2 * ((kNat j : ℝ) + 1) := by
      have h := mul_le_mul_of_nonneg_right (hv j).2 hq_pos.le
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hq_pos.ne'] at h; linarith
    have hdiv_j := Nat.div_add_mod (j.val * q) (ℓ + 1)
    have hmod_j := Nat.mod_lt (j.val * q) (by omega : 0 < ℓ + 1)
    have hkj_le : L * (kNat j : ℝ) ≤ (j.val : ℝ) * (q : ℝ) := by
      have h := (Nat.cast_le (α :=
          ℝ)).mpr (show (ℓ + 1) * kNat j ≤ j.val * q by dsimp [kNat]; omega)
      push_cast at h; dsimp [L]; linarith
    have hkj_gt : (j.val : ℝ) * (q : ℝ) ≤ L * (kNat j : ℝ) + L := by
      have h := (Nat.cast_le (α := ℝ)).mpr
        (show j.val * q ≤ (ℓ + 1) * kNat j + (ℓ + 1) by dsimp [kNat]; omega)
      push_cast at h; dsimp [L]; linarith
    have hv_l : 2 * (j.val : ℝ) - 1 ≤ (v j + 1) * L := le_of_mul_le_mul_right (by nlinarith) hq_pos
    have hv_u : (v j + 1) * L ≤ 2 * (j.val : ℝ) + 1 := le_of_mul_le_mul_right (by nlinarith) hq_pos
    rw [cast_natDist_eq_abs_sub, le_div_iff₀ hL_pos, ← abs_of_pos hL_pos, ← abs_mul, abs_le]
    constructor <;> linarith [le_abs_self ((r.val : ℝ) - (j.val : ℝ)),
      neg_le_abs ((r.val : ℝ) - (j.val : ℝ))]

/-- **Subcube Polynomial Norming Bound on `[-1, 1]^1`** (Madych and Nelson 1992): if `1 ≤ ℓ`,
`2 * (ℓ + 1) ≤ q`, and `Y ⊆ [-1, 1]^1` meets every uniform subcube of side `2 / q`, then
`supNormOn [-1, 1]^1 p ≤ 12 ^ ℓ * (ℓ + 1) * supNormOn Y p`. -/
theorem supNormOn_symmetricCube_le_of_subcube_one {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 2 * (ℓ + 1) ≤ q)
    {Y : Set (EuclideanSpace ℝ (Fin 1))}
    (hY_sub : Y ⊆ {u | ∀ i : Fin 1, u i ∈ Set.Icc (-1 : ℝ) 1})
    (hY_subcube : ∀ k : Fin 1 → Fin q, ∃ x ∈ Y, ∀ i : Fin 1,
      x i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))))
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} (hp : p ∈ euclideanPolySubspace 1 ℓ) :
    Shepard.supNormOn {u | ∀ i : Fin 1, u i ∈ Set.Icc (-1 : ℝ) 1} p ≤
      ((12 : ℝ) ^ ℓ * ((ℓ : ℝ) + 1)) * Shepard.supNormOn Y p := by
  classical
  change Shepard.supNormOn (symCube 1) p ≤ _
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_polynomial_of_mem_euclideanPolySubspace_one hp
  have hL_pos : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
  let kNat : Fin (ℓ + 1) → ℕ := fun j ↦ (j.val * q) / (ℓ + 1)
  have hk_lt : ∀ j : Fin (ℓ + 1), kNat j < q := fun j ↦ by
    by_contra! hge
    have hm := Nat.mul_le_mul_left (ℓ + 1) hge
    have hdiv := Nat.div_add_mod (j.val * q) (ℓ + 1)
    have hlt := Nat.mul_lt_mul_of_pos_right j.isLt (by omega : 0 < q)
    dsimp [kNat] at hm; omega
  choose x hxY hxk using fun j : Fin (ℓ + 1) ↦ hY_subcube (fun _ ↦ ⟨kNat j, hk_lt j⟩)
  let v : Fin (ℓ + 1) → ℝ := fun j ↦ x j 0
  obtain ⟨hv_gap, hy_num⟩ := subcube_nodes_spacing_and_window hℓ hq (v := v) fun j ↦ hxk j 0
  have hv_inj : Set.InjOn v (Finset.univ : Finset (Fin (ℓ + 1))) := fun i _ j _ heq ↦ by
    by_contra hij
    have hpos : (0 : ℝ) < natDist i.val j.val := by
      have hne := Fin.val_ne_of_ne hij
      exact_mod_cast (by dsimp [natDist]; split_ifs <;> omega : 0 < natDist i.val j.val)
    have hle := hv_gap hij; rw [heq, sub_self, abs_zero] at hle
    linarith [div_pos (mul_pos zero_lt_two hpos) (by positivity : 0 < 3 * ((ℓ : ℝ) + 1))]
  have hP_interp : P = Lagrange.interpolate Finset.univ v (fun i ↦ P.eval (v i)) :=
    Lagrange.eq_interpolate hv_inj <| by
      rw [Finset.card_univ, Fintype.card_fin]
      exact (Polynomial.degree_le_of_natDegree_le hP_deg).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self ℓ))
  have hbdd_Y : BddAbove ((fun u ↦ |p u|) '' Y) :=
    ((isCompact_symCube 1).image (continuous_of_mem_euclideanPolySubspace hp).abs).bddAbove.mono
      (Set.image_mono hY_sub)
  rw [Shepard.supNormOn_def]
  refine csSup_le (Set.Nonempty.image (fun u ↦ |p u|) ⟨0, zero_mem_symCube 1⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r_vec, hr_vec⟩ := exists_subcube_index_symCube (q := ℓ + 1) (by omega) hy
  set r : Fin (ℓ + 1) := r_vec 0
  have hy_sub : y 0 ∈ Set.Icc (-1 + 2 * (r.val : ℝ) / ((ℓ : ℝ) + 1))
      (-1 + 2 * ((r.val : ℝ) + 1) / ((ℓ : ℝ) + 1)) := by
    have hr0 := hr_vec 0
    rw [show (((ℓ + 1 : ℕ) : ℝ)) = (ℓ : ℝ) + 1 by push_cast; ring] at hr0
    exact ⟨(by ring : -1 + 2 * (r.val : ℝ) / ((ℓ : ℝ) + 1) =
        -1 + (r.val : ℝ) * (2 / ((ℓ : ℝ) + 1))).trans_le hr0.1, hr0.2.trans_eq (by ring)⟩
  have hbasis_le : ∀ i : Fin (ℓ + 1),
      |(Lagrange.basis Finset.univ v i).eval (y 0)| ≤ (12 : ℝ) ^ ℓ := fun i ↦ by
    rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        |(Lagrange.basisDivisor (v i) (v j)).eval (y 0)| ≤
          6 * (((natDist r.val j.val : ℕ) : ℝ) + 1) / ((natDist i.val j.val : ℕ) : ℝ) :=
              fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hd_pos : (0 : ℝ) < ((natDist i.val j.val : ℕ) : ℝ) := by
        have hne := Fin.val_ne_of_ne hij
        exact_mod_cast (by dsimp [natDist]; split_ifs <;> omega : 0 < natDist i.val j.val)
      simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, inv_mul_eq_div, abs_div]
      change |y 0 - v j| / |v i - v j| ≤ _
      calc |y 0 - v j| / |v i - v j|
          ≤ (4 * (((natDist r.val j.val : ℕ) : ℝ) + 1) / ((ℓ : ℝ) + 1)) /
              (2 * ((natDist i.val j.val : ℕ) : ℝ) / (3 * ((ℓ : ℝ) + 1))) :=
            div_le_div₀ (by positivity) (hy_num r j hy_sub) (by positivity) (hv_gap hij)
        _ = 6 * (((natDist r.val j.val : ℕ) : ℝ) + 1) / ((natDist i.val j.val : ℕ) : ℝ) := by
            field_simp [hL_pos.ne', hd_pos.ne']; ring
    have hcard_erase : (Finset.univ.erase i).card = ℓ := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    have hprod_den_pos : (0 : ℝ) < ∏ j ∈ Finset.univ.erase i, ((natDist i.val j.val : ℕ) : ℝ) :=
      Finset.prod_pos fun j hj ↦ by
        have hne := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1.symm
        exact_mod_cast (by dsimp [natDist]; split_ifs <;> omega : 0 < natDist i.val j.val)
    have hcomb_real : (∏ j ∈ Finset.univ.erase i, (((natDist r.val j.val : ℕ) : ℝ) + 1)) ≤
        (2 : ℝ) ^ ℓ * ∏ j ∈ Finset.univ.erase i, ((natDist i.val j.val : ℕ) : ℝ) := by
      simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr (prod_fin_erase_natDist_succ_le r i)
    calc ∏ j ∈ Finset.univ.erase i, |(Lagrange.basisDivisor (v i) (v j)).eval (y 0)|
        ≤ ∏ j ∈ Finset.univ.erase i,
            (6 * (((natDist r.val j.val : ℕ) : ℝ) + 1) / ((natDist i.val j.val : ℕ) : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm
      _ = ((6 : ℝ) ^ ℓ * ∏ j ∈ Finset.univ.erase i, (((natDist r.val j.val : ℕ) : ℝ) + 1)) /
            (∏ j ∈ Finset.univ.erase i, ((natDist i.val j.val : ℕ) : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, hcard_erase]
      _ ≤ (6 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
          rw [div_le_iff₀ hprod_den_pos, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcomb_real (by positivity)
      _ = (12 : ℝ) ^ ℓ := by rw [← mul_pow]; norm_num
  have hpy_eq : p y = ∑ i : Fin (ℓ + 1), p (x i) * (Lagrange.basis Finset.univ v i).eval (y 0) := by
    rw [hP_eval y]; conv_lhs => rw [hP_interp]
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C, hP_eval]
  dsimp only; rw [hpy_eq]
  calc |∑ i : Fin (ℓ + 1), p (x i) * (Lagrange.basis Finset.univ v i).eval (y 0)|
      ≤ ∑ i : Fin (ℓ + 1), |p (x i) * (Lagrange.basis Finset.univ v i).eval (y 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (ℓ + 1), Shepard.supNormOn Y p * (12 : ℝ) ^ ℓ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (Shepard.abs_le_supNormOn hbdd_Y (hxY i)) (hbasis_le i)
          (abs_nonneg _) (Shepard.supNormOn_nonneg Y p)
    _ = ((12 : ℝ) ^ ℓ * ((ℓ : ℝ) + 1)) * Shepard.supNormOn Y p := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

/-! ### 3. Damped-Polynomial Interior Confinement and Multivariate Subcube Norming -/

private lemma abs_le_chebyshev_pow_of_subbox {d ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    {θ B : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) (hB0 : 0 ≤ B)
    (hB : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, |u i| ≤ θ) → |p u| ≤ B)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ symCube d) :
    |p u| ≤ ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ)) ^ d * B := by
  set Tval := (Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ)
  have h1θ : 1 ≤ 1 / θ := (one_le_div hθ_pos).mpr hθ_le
  have h1T : 1 ≤ Tval := Polynomial.Chebyshev.one_le_eval_T_real ℓ h1θ
  have hT0 : 0 ≤ Tval := zero_le_one.trans h1T
  suffices hstep : ∀ k : ℕ, k ≤ d → ∀ v ∈ symCube d,
      (∀ i : Fin d, k ≤ i.val → |v i| ≤ θ) → |p v| ≤ Tval ^ k * B from
    hstep d le_rfl u hu (fun i hi ↦ absurd i.isLt (not_lt_of_ge hi))
  intro k; induction k with
  | zero => intro _ v _ hvθ; simpa using hB v (fun i ↦ hvθ i (Nat.zero_le _))
  | succ k ih =>
    intro hkd v hv hvθ; let i₀ : Fin d := ⟨k, hkd⟩
    obtain ⟨P, hP_deg, hP_eval⟩ :=
      exists_polynomial_coord_slice_of_mem_euclideanPolySubspace hp v i₀
    have hP_sub : ∀ s ∈ Set.Icc (-θ) θ, |P.eval s| ≤ Tval ^ k * B := fun s hs ↦ by
      let vs := WithLp.toLp 2 (Function.update (WithLp.ofLp v) i₀ s)
      have hs_abs : |s| ≤ θ := abs_le.mpr hs
      rw [← hP_eval s]
      refine ih (Nat.le_of_succ_le hkd) vs (fun j ↦ ?_) (fun j hj_ge ↦ ?_)
      · by_cases hj : j = i₀
        · subst hj; simpa [vs] using abs_le.mp (hs_abs.trans hθ_le)
        · simpa [vs, hj] using hv j
      · rcases eq_or_lt_of_le hj_ge with hjeq | hj_gt
        · subst i₀; have hj0 : j = ⟨k, hkd⟩ := Fin.ext hjeq.symm; subst hj0; simpa [vs] using hs_abs
        · simpa [vs, show j ≠ i₀ from fun h ↦ by subst h; simp [i₀] at hj_gt] using hvθ j hj_gt
    rw [show p v = P.eval (v i₀) by
      rw [← hP_eval (v i₀)]; congr 1; ext j; by_cases hj : j = i₀ <;> simp [hj]]
    rcases le_or_gt (|v i₀|) θ with hle | hgt
    · rw [pow_succ', mul_assoc]
      exact (hP_sub (v i₀) (abs_le.mp hle)).trans
        (le_mul_of_one_le_left (mul_nonneg (pow_nonneg hT0 k) hB0) h1T)
    · have hT_mono := Polynomial.Chebyshev.monotoneOn_eval_T_real_Ici_one ℓ
        ((one_le_div hθ_pos).mpr hgt.le) h1θ
        (div_le_div_of_nonneg_right (abs_le.mpr (hv i₀)) hθ_pos.le)
      rw [pow_succ', mul_assoc]
      exact (Polynomial.Chebyshev.abs_eval_le_eval_T_real_div hP_deg hθ_pos hgt.le hP_sub).trans
        (mul_le_mul_of_nonneg_right hT_mono (mul_nonneg (pow_nonneg hT0 k) hB0))

private def dampedWeight (d m : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (1 - u i ^ 2) ^ m

private lemma one_sub_sq_nonneg_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : 0 ≤ 1 - x ^ 2 := by
  have : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith

private lemma dampedWeight_mem_Icc {d m : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ symCube d) :
    dampedWeight d m u ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ i, 0 ≤ 1 - u i ^ 2 := fun i ↦ one_sub_sq_nonneg_of_abs_le_one (abs_le.mpr (hu i))
  refine ⟨Finset.prod_nonneg fun i _ ↦ pow_nonneg (h1 i) m,
    (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (h1 i) m) fun i _ ↦
      pow_le_one₀ (h1 i) (by nlinarith [sq_nonneg (u i)])).trans_eq (by simp)⟩

private lemma dampedWeight_mem_euclideanPolySubspace (d m : ℕ) :
    dampedWeight d m ∈ euclideanPolySubspace d (2 * d * m) := by
  have h1 : ∀ i : Fin d, (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 - u i ^ 2)) ∈
      euclideanPolySubspace d 2 := fun i ↦ by
    have hxi : (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) ∈ euclideanPolySubspace d 1 := by
      rw [show (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) = euclideanMonomial d (Pi.single i 1) from
        funext fun u ↦ (euclideanMonomial_single_one d i u).symm]
      exact euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply])
    have hsq : (fun u : EuclideanSpace ℝ (Fin d) ↦ u i ^ 2) ∈ euclideanPolySubspace d 2 := by
      convert mul_mem_euclideanPolySubspace hxi hxi using 1; ext u; simp [sq]
    exact (euclideanPolySubspace d 2).sub_mem (const_mem_euclideanPolySubspace d 2 1) hsq
  have hpow : ∀ (i : Fin d) (k : ℕ), (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 - u i ^ 2) ^ k) ∈
      euclideanPolySubspace d (2 * k) := fun i k ↦ by
    induction k with
    | zero => simpa using const_mem_euclideanPolySubspace d 0 1
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      convert mul_mem_euclideanPolySubspace ih (h1 i) using 1; ext u; simp [pow_succ]
  have hprod : ∀ s : Finset (Fin d),
      (fun u : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (1 - u i ^ 2) ^ m) ∈
        euclideanPolySubspace d (s.card * (2 * m)) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using const_mem_euclideanPolySubspace d 0 1
    | insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      convert mul_mem_euclideanPolySubspace (hpow i m) ih using 1
      ext u; simp [Finset.prod_insert hi]
  rw [show 2 * d * m = (Finset.univ : Finset (Fin d)).card * (2 * m) by rw [Finset.card_fin]; ring]
  exact hprod Finset.univ

private lemma antitoneOn_damped_chebyshev {ℓ m : ℕ} (hm : 1 ≤ m) {θ τ : ℝ}
    (hθ_pos : 0 < θ) (hθτ : θ < τ) (hτ1 : τ ≤ 1)
    (hslope : (ℓ : ℝ) ^ 2 * (1 - τ ^ 2) ^ 2 ≤ 4 * (m : ℝ) ^ 2 * τ ^ 2 * (τ ^ 2 - θ ^ 2)) :
    AntitoneOn (fun x : ℝ ↦ (1 - x ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (x / θ))
      (Set.Icc τ 1) := by
  have hd_fn : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ (1 - y ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (y / θ))
      (((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x)) * (Polynomial.Chebyshev.T ℝ ℓ).eval (x / θ) +
        (1 - x ^ 2) ^ m * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval (x / θ) *
          θ⁻¹)) x := fun x ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ m)
        ((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x)) x :=
      (by convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring :
        HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x).pow m
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / θ) θ⁻¹ x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const θ⁻¹
    exact hd1.mul (by simpa only [Function.comp_def] using
      ((Polynomial.Chebyshev.T ℝ ℓ).hasDerivAt (x / θ)).comp x hdiv)
  refine antitoneOn_of_deriv_nonpos (convex_Icc τ 1)
    (fun x _ ↦ (hd_fn x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd_fn x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hd_fn x).deriv]
  have hx_gt_θ : θ < x := hθτ.trans hx.1; have hx_pos : 0 < x := hθ_pos.trans hx_gt_θ
  set z := x / θ; have hz_gt1 : 1 < z := (one_lt_div hθ_pos).mpr hx_gt_θ
  have hsqrt_pos : 0 < Real.sqrt (z ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hTz_pos : 0 < (Polynomial.Chebyshev.T ℝ ℓ).eval z :=
    lt_of_lt_of_le zero_lt_one (Polynomial.Chebyshev.one_le_eval_T_real ℓ hz_gt1.le)
  have hsqrt_x : θ * Real.sqrt (z ^ 2 - 1) = Real.sqrt (x ^ 2 - θ ^ 2) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq hθ_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg θ)]; congr 1; dsimp [z]; field_simp [hθ_pos.ne']
  have hkey : (ℓ : ℝ) * (1 - x ^ 2) ≤ 2 * (m : ℝ) * x * Real.sqrt (x ^ 2 - θ ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hsq_sub : Real.sqrt (x ^ 2 - θ ^ 2) ^ 2 = x ^ 2 - θ ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [show (2 * (m : ℝ) * x * Real.sqrt (x ^ 2 - θ ^ 2)) ^ 2 =
        4 * (m : ℝ) ^ 2 * x ^ 2 * (x ^ 2 - θ ^ 2) by
      linear_combination 4 * (m : ℝ) ^ 2 * x ^ 2 * hsq_sub]
    have hlhs : ((ℓ : ℝ) * (1 - x ^ 2)) ^ 2 ≤ (ℓ : ℝ) ^ 2 * (1 - τ ^ 2) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by nlinarith [hx.2])
        (by nlinarith [hx.1] : 1 - x ^ 2 ≤ 1 - τ ^ 2) 2]
    exact hlhs.trans (hslope.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hθ_pos.trans hθτ).le hx.1.le 2) (by positivity))
      (by nlinarith [hx.1, hθ_pos]) (by nlinarith) (by positivity)))
  have hterm_le :
      (1 - x ^ 2) * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval z * θ⁻¹) ≤
        2 * (m : ℝ) * x * (Polynomial.Chebyshev.T ℝ ℓ).eval z := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hθ_pos hsqrt_pos)
    calc (1 - x ^ 2) * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval z * θ⁻¹) *
          (θ * Real.sqrt (z ^ 2 - 1))
        = (1 - x ^ 2) * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval z *
            Real.sqrt (z ^ 2 - 1)) := by field_simp [hθ_pos.ne']
      _ ≤ (1 - x ^ 2) * ((ℓ : ℝ) * (Polynomial.Chebyshev.T ℝ ℓ).eval z) :=
          mul_le_mul_of_nonneg_left
            (Polynomial.Chebyshev.eval_derivative_T_real_mul_sqrt_le ℓ hz_gt1) (by nlinarith [hx.2])
      _ = ((ℓ : ℝ) * (1 - x ^ 2)) * (Polynomial.Chebyshev.T ℝ ℓ).eval z := by ring
      _ ≤ (2 * (m : ℝ) * x * Real.sqrt (x ^ 2 - θ ^ 2)) *
            (Polynomial.Chebyshev.T ℝ ℓ).eval z := mul_le_mul_of_nonneg_right hkey hTz_pos.le
      _ = 2 * (m : ℝ) * x * (Polynomial.Chebyshev.T ℝ ℓ).eval z *
            (θ * Real.sqrt (z ^ 2 - 1)) := by rw [hsqrt_x]; ring
  have h1xm : (1 - x ^ 2) ^ (m - 1) * (1 - x ^ 2) = (1 - x ^ 2) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [show (m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x) * (Polynomial.Chebyshev.T ℝ ℓ).eval z +
        (1 - x ^ 2) ^ m * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval z * θ⁻¹) =
      (1 - x ^ 2) ^ (m - 1) *
        ((1 - x ^ 2) * ((Polynomial.derivative (Polynomial.Chebyshev.T ℝ ℓ)).eval z * θ⁻¹) -
          2 * (m : ℝ) * x * (Polynomial.Chebyshev.T ℝ ℓ).eval z) by rw [← h1xm]; ring]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by nlinarith [hx.2]) _)
    (sub_nonpos.mpr hterm_le)

private lemma coord_le_of_damped_max {d ℓ m : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    {uStar : EuclideanSpace ℝ (Fin d)} (huStar : uStar ∈ symCube d)
    {M θ τ : ℝ} (hM_pos : 0 < M) (hM_eq : |dampedWeight d m uStar * p uStar| = M)
    (hM_max : ∀ u ∈ symCube d, |dampedWeight d m u * p u| ≤ M)
    (hθ_pos : 0 < θ) (hθτ : θ < τ) (hτ1 : τ ≤ 1)
    (hanti : AntitoneOn (fun x : ℝ ↦ (1 - x ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (x / θ))
      (Set.Icc τ 1))
    (hconf : ((1 - τ ^ 2) / (1 - θ ^ 2)) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (τ / θ) < 1)
    (i : Fin d) : |uStar i| ≤ τ := by
  classical
  by_contra! hgt
  set C_other := ∏ j ∈ Finset.univ.erase i, (1 - uStar j ^ 2) ^ m
  have hw_split : ∀ (v : EuclideanSpace ℝ (Fin d)),
      (∀ j ≠ i, v j = uStar j) → dampedWeight d m v = C_other * (1 - v i ^ 2) ^ m := fun v hv ↦ by
    rw [dampedWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Finset.prod_congr rfl fun j hj ↦ by rw [hv j (Finset.ne_of_mem_erase hj)], mul_comm]
  have h1θ_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have h1ui : 0 ≤ 1 - uStar i ^ 2 := one_sub_sq_nonneg_of_abs_le_one (abs_le.mpr (huStar i))
  have hC_pos : 0 < C_other :=
    (Finset.prod_nonneg fun j _ ↦ pow_nonneg
      (one_sub_sq_nonneg_of_abs_le_one (abs_le.mpr (huStar j))) m).lt_of_ne' fun h0 ↦ by
        have hw0 : dampedWeight d m uStar = 0 := by
          rw [hw_split uStar (fun _ _ ↦ rfl)]; change C_other = 0 at h0; rw [h0, zero_mul]
        rw [hw0, zero_mul, abs_zero] at hM_eq; linarith
  obtain ⟨P, hP_deg, hP_eval⟩ :=
    exists_polynomial_coord_slice_of_mem_euclideanPolySubspace hp uStar i
  have hP_sub : ∀ s ∈ Set.Icc (-θ) θ, |P.eval s| ≤ M / (C_other * (1 - θ ^ 2) ^ m) := fun s hs ↦ by
    let vs := WithLp.toLp 2 (Function.update (WithLp.ofLp uStar) i s)
    have hs_abs : |s| ≤ θ := abs_le.mpr hs
    have h1s_le : 1 - θ ^ 2 ≤ 1 - s ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    have hmax_s := hM_max vs (fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [vs] using abs_le.mp (hs_abs.trans (hθτ.le.trans hτ1))
      · simpa [vs, hj] using huStar j)
    rw [show dampedWeight d m vs = C_other * (1 - s ^ 2) ^ m by
        simpa [vs] using hw_split vs (fun j hj ↦ by simp [vs, hj]),
      hP_eval s, abs_mul, abs_mul, abs_of_pos hC_pos,
      abs_of_nonneg (pow_nonneg (h1θ_pos.le.trans h1s_le) m)] at hmax_s
    rw [le_div_iff₀ (by positivity)]
    exact ((by ring : |P.eval s| * (C_other * (1 - θ ^ 2) ^ m) =
        C_other * (1 - θ ^ 2) ^ m * |P.eval s|).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ h1θ_pos.le h1s_le m) hC_pos.le) (abs_nonneg _))).trans hmax_s
  have hP_uStar : p uStar = P.eval (uStar i) := by
    rw [← hP_eval (uStar i)]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  have hP_bound := Polynomial.Chebyshev.abs_eval_le_eval_T_real_div hP_deg hθ_pos
    (hθτ.trans hgt).le hP_sub
  have hanti_step : (1 - uStar i ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (|uStar i| / θ) ≤
      (1 - τ ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (τ / θ) := by
    simpa only [sq_abs] using hanti ⟨le_rfl, hτ1⟩ ⟨hgt.le, abs_le.mpr (huStar i)⟩ hgt.le
  have hM_le : M ≤ (((1 - τ ^ 2) / (1 - θ ^ 2)) ^ m *
      (Polynomial.Chebyshev.T ℝ ℓ).eval (τ / θ)) * M := by
    calc M = C_other * (1 - uStar i ^ 2) ^ m * |P.eval (uStar i)| := by
          rw [← hM_eq, hw_split uStar (fun _ _ ↦ rfl), hP_uStar, abs_mul, abs_mul,
            abs_of_pos hC_pos, abs_of_nonneg (pow_nonneg h1ui m)]
      _ ≤ ((1 - uStar i ^ 2) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (|uStar i| / θ)) *
            (M / (1 - θ ^ 2) ^ m) :=
          (mul_le_mul_of_nonneg_left hP_bound
            (mul_nonneg hC_pos.le (pow_nonneg h1ui m))).trans_eq (by field_simp [hC_pos.ne'])
      _ ≤ (((1 - τ ^ 2) / (1 - θ ^ 2)) ^ m * (Polynomial.Chebyshev.T ℝ ℓ).eval (τ / θ)) * M :=
          (mul_le_mul_of_nonneg_right hanti_step (by positivity)).trans_eq
            (by rw [div_pow]; field_simp [h1θ_pos.ne'])
  nlinarith

private lemma abs_arccos_sub_le {x₁ x₂ uMax : ℝ} (huMax0 : 0 ≤ uMax) (huMax1 : uMax < 1)
    (hx₁ : |x₁| ≤ uMax) (hx₂ : |x₂| ≤ uMax) :
    |Real.arccos x₁ - Real.arccos x₂| ≤ |x₁ - x₂| / Real.sqrt (1 - uMax ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (1 - uMax ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hx₁_Icc : x₁ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx₁.trans huMax1.le)
  have hx₂_Icc : x₂ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hx₂.trans huMax1.le)
  set φ₁ := Real.arccos x₁; set φ₂ := Real.arccos x₂
  rcases eq_or_ne φ₁ φ₂ with heq | hne
  · rw [heq, sub_self, abs_zero]; positivity
  have hab : min φ₁ φ₂ < max φ₁ φ₂ := min_lt_max.mpr hne
  obtain ⟨ξ, hξ, hξ_sl⟩ := exists_hasDerivAt_eq_slope Real.cos (fun ψ ↦ -Real.sin ψ) hab
    Real.continuous_cos.continuousOn (fun ψ _ ↦ Real.hasDerivAt_cos ψ)
  have hmin_ge : Real.arccos uMax ≤ min φ₁ φ₂ :=
    le_min (Real.arccos_le_arccos (abs_le.mp hx₁).2) (Real.arccos_le_arccos (abs_le.mp hx₂).2)
  have hmax_le : max φ₁ φ₂ ≤ Real.arccos (-uMax) :=
    max_le (Real.arccos_le_arccos (abs_le.mp hx₁).1) (Real.arccos_le_arccos (abs_le.mp hx₂).1)
  have hξ_gt0 : 0 < ξ := lt_of_le_of_lt (Real.arccos_nonneg uMax) (hmin_ge.trans_lt hξ.1)
  have hξ_lt_pi : ξ < Real.pi :=
    lt_trans (lt_of_lt_of_le hξ.2 hmax_le) (Real.arccos_lt_pi.mpr (by linarith))
  have hcos_abs : |Real.cos ξ| ≤ uMax := abs_le.mpr
    ⟨by rw [← Real.cos_arccos (by linarith : -1 ≤ -uMax) (by linarith : -uMax ≤ 1)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hξ_gt0.le (Real.arccos_le_pi _)
          (hξ.2.le.trans hmax_le),
     by rw [← Real.cos_arccos (by linarith : -1 ≤ uMax) huMax1.le]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg uMax) hξ_lt_pi.le
          (hmin_ge.trans hξ.1.le)⟩
  have hsin_ge : Real.sqrt (1 - uMax ^ 2) ≤ Real.sin ξ := by
    rw [Real.sin_eq_sqrt_one_sub_cos_sq hξ_gt0.le hξ_lt_pi.le]
    exact Real.sqrt_le_sqrt
      (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2, sq_abs (Real.cos ξ)])
  have hcos_diff : |Real.cos (max φ₁ φ₂) - Real.cos (min φ₁ φ₂)| = |x₁ - x₂| := by
    rcases le_total φ₁ φ₂ with hle | hge
    · rw [min_eq_left hle, max_eq_right hle, Real.cos_arccos hx₁_Icc.1 hx₁_Icc.2,
        Real.cos_arccos hx₂_Icc.1 hx₂_Icc.2, abs_sub_comm]
    · rw [min_eq_right hge, max_eq_left hge, Real.cos_arccos hx₁_Icc.1 hx₁_Icc.2,
        Real.cos_arccos hx₂_Icc.1 hx₂_Icc.2]
  have hφ_diff : max φ₁ φ₂ - min φ₁ φ₂ = |φ₁ - φ₂| := by
    rcases le_total φ₁ φ₂ with hle | hge
    · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [min_eq_right hge, max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]
  rw [le_div_iff₀ hsqrt_pos, mul_comm, ← hcos_diff, ((eq_div_iff (sub_pos.mpr hab).ne').mp
    hξ_sl).symm, hφ_diff, abs_mul, abs_neg, abs_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne))]
  exact mul_le_mul_of_nonneg_right (hsin_ge.trans (le_abs_self _)) (abs_nonneg _)

private lemma supNormOn_symCube_le_of_damped_ratio {d ℓ m : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} {θ c₀ M : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hc₀_pos : 0 < c₀) (hM_nonneg : 0 ≤ M)
    (hM_max : ∀ u ∈ symCube d, |dampedWeight d m u * p u| ≤ M)
    (hY_lb : c₀ * M ≤ Shepard.supNormOn Y p) :
    Shepard.supNormOn (symCube d) p ≤
      (c₀⁻¹ * ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ) / (1 - θ ^ 2) ^ m) ^ d) *
        Shepard.supNormOn Y p := by
  have h1θ_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ) := lt_of_lt_of_le zero_lt_one
    (Polynomial.Chebyshev.one_le_eval_T_real ℓ ((one_le_div hθ_pos).mpr hθ_lt.le))
  have hp_sub : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i : Fin d, |u i| ≤ θ) →
      |p u| ≤ M / ((1 - θ ^ 2) ^ m) ^ d := fun u hu ↦ by
    have hu_cube : u ∈ symCube d := fun i ↦ abs_le.mp ((hu i).trans hθ_lt.le)
    have hw_ge : ((1 - θ ^ 2) ^ m) ^ d ≤ dampedWeight d m u := by
      calc ((1 - θ ^ 2) ^ m) ^ d
          = ∏ _i : Fin d, (1 - θ ^ 2) ^ m := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ dampedWeight d m u := Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg h1θ_pos.le m)
            fun i _ ↦ by
              have hsq : u i ^ 2 ≤ θ ^ 2 := by
                rw [← sq_abs (u i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hu i) 2
              exact pow_le_pow_left₀ h1θ_pos.le (by linarith) m
    have hmax := hM_max u hu_cube
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hw_ge)] at hmax
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hw_ge (abs_nonneg _)).trans (by linarith)
  rw [Shepard.supNormOn_def]
  refine csSup_le (Set.Nonempty.image (fun u ↦ |p u|) ⟨0, zero_mem_symCube d⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  have h1 := abs_le_chebyshev_pow_of_subbox hp hθ_pos hθ_lt.le (by positivity) hp_sub hu
  have hM_le : M ≤ c₀⁻¹ * Shepard.supNormOn Y p := (le_inv_mul_iff₀ hc₀_pos).mpr hY_lb
  calc |p u|
      ≤ ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ) / (1 - θ ^ 2) ^ m) ^ d * M :=
        h1.trans_eq (by rw [div_pow]; field_simp [pow_ne_zero _ (pow_ne_zero _ h1θ_pos.ne')])
    _ ≤ (c₀⁻¹ * ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / θ) / (1 - θ ^ 2) ^ m) ^ d) *
          Shepard.supNormOn Y p :=
        (mul_le_mul_of_nonneg_left hM_le (pow_nonneg (div_nonneg hT_pos.le (by positivity))
          d)).trans_eq (by ring)

private lemma damped_trig_deg_coord {d ℓ m : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d ℓ) (φ : Fin d → ℝ) (i : Fin d) :
    IsTrigPolyDegLe (ℓ + 2 * m) (fun ψ ↦
      dampedWeight d m (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ))) *
      p (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ)))) := by
  classical
  set c_other := ∏ j ∈ Finset.univ.erase i, (1 - Real.cos (φ j) ^ 2) ^ m
  let σ : Fin d → ℤ := Pi.single i (1 : ℤ)
  have hupd_cos : ∀ ψ : ℝ,
      WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ)) =
      WithLp.toLp 2 (fun j : Fin d ↦ Real.cos ((Function.update φ i 0) j + (σ j : ℝ) * ψ)) :=
    fun ψ ↦ by ext j; by_cases hj : j = i <;> simp [hj, σ]
  have hp_trig : IsTrigPolyDegLe ℓ
      (fun ψ ↦ p (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ)))) := by
    simp_rw [hupd_cos]
    exact isTrigPolyDegLe_comp_cos_of_mem_euclideanPolySubspace hp (Function.update φ i 0)
      σ (fun j ↦ by by_cases hj : j = i <;> simp [hj, σ])
  have hw_trig : IsTrigPolyDegLe (2 * m) (fun ψ ↦ c_other * (1 - Real.cos ψ ^ 2) ^ m) := by
    have hsin2 : IsTrigPolyDegLe 2 (fun ψ ↦ 1 - Real.cos ψ ^ 2) := by
      rw [show (fun ψ ↦ 1 - Real.cos ψ ^ 2) = fun ψ ↦ Real.sin ψ * Real.sin ψ from
        funext fun ψ ↦ by linarith [Real.sin_sq_add_cos_sq ψ]]
      exact isTrigPolyDegLe_sin.mul isTrigPolyDegLe_sin
    simpa [Nat.mul_comm] using (hsin2.pow m).const_mul c_other
  have heq : (fun ψ ↦ dampedWeight d m
        (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ))) *
        p (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ)))) =
      fun ψ ↦ p (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ))) *
        (c_other * (1 - Real.cos ψ ^ 2) ^ m) := by
    ext ψ; rw [mul_comm]; congr 1
    rw [dampedWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i, (1 -
          (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φ j)) i (Real.cos ψ)) j) ^ 2) ^ m) =
        c_other := Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
    simp [hrest, mul_comm]
  rw [heq]; exact hp_trig.mul hw_trig

private lemma damped_max_le_supNormOn_of_point {d ℓ m : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_sub : Y ⊆ symCube d)
    {x : EuclideanSpace ℝ (Fin d)} (hxY : x ∈ Y) {c : ℝ}
    (hc : c ≤ |dampedWeight d m x * p x|) : c ≤ Shepard.supNormOn Y p := by
  have hbdd_Y : BddAbove ((fun u ↦ |p u|) '' Y) := ((isCompact_symCube d).image
    (continuous_of_mem_euclideanPolySubspace hp).abs).bddAbove.mono (Set.image_mono hY_sub)
  have hm := dampedWeight_mem_Icc (m := m) (hY_sub hxY)
  have hw_le1 : |dampedWeight d m x| ≤ 1 := by rw [abs_of_nonneg hm.1]; exact hm.2
  exact (hc.trans_eq (abs_mul _ _)).trans
    (((mul_le_mul_of_nonneg_right hw_le1 (abs_nonneg _)).trans_eq (one_mul _)).trans
      (Shepard.abs_le_supNormOn hbdd_Y hxY))

private lemma coord_path_lipschitz_bound {d ℓ : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ)
    {M dφ : ℝ} (hM_pos : 0 < M) (hM_max : ∀ u ∈ symCube d, |dampedWeight d ℓ u * p u| ≤ M)
    {φStar φX : Fin d → ℝ} (hdφ : ∀ i : Fin d, |φX i - φStar i| ≤ dφ) :
    |dampedWeight d ℓ (WithLp.toLp 2 fun i ↦ Real.cos (φX i)) *
        p (WithLp.toLp 2 fun i ↦ Real.cos (φX i)) -
      dampedWeight d ℓ (WithLp.toLp 2 fun i ↦ Real.cos (φStar i)) *
        p (WithLp.toLp 2 fun i ↦ Real.cos (φStar i))| ≤ (d : ℝ) * (3 * (ℓ : ℝ) * M * dφ) := by
  classical
  let P_damp : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ dampedWeight d ℓ u * p u
  let path : ℕ → Fin d → ℝ := fun m i ↦ if i.val < m then φX i else φStar i
  let pt : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ WithLp.toLp 2 fun i ↦ Real.cos (path m i)
  suffices hstep : ∀ k : ℕ, k ≤ d →
      |P_damp (pt k) - P_damp (pt 0)| ≤ (k : ℝ) * (3 * (ℓ : ℝ) * M * dφ) by
    have h0 : pt 0 = WithLp.toLp 2 fun i ↦ Real.cos (φStar i) := by ext i; simp [pt, path]
    have hd : pt d = WithLp.toLp 2 fun i ↦ Real.cos (φX i) := by ext i; simp [pt, path, i.isLt]
    simpa [P_damp, h0, hd] using hstep d le_rfl
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkd; let i₀ : Fin d := ⟨k, hkd⟩
    let g : ℝ → ℝ := fun ψ ↦
      P_damp (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (path k j)) i₀ (Real.cos ψ)))
    have hg_trig : IsTrigPolyDegLe (ℓ + 2 * ℓ) g := damped_trig_deg_coord hp (path k) i₀
    have hg_bnd : ∀ ψ : ℝ, |g ψ| ≤ M := fun ψ ↦ hM_max _ (fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa using Set.mem_Icc.mpr ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩
      · simpa [hj] using Set.mem_Icc.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
    have hpt_k : g (φStar i₀) = P_damp (pt k) := by
      dsimp [g]; congr 1; ext j; by_cases hj : j = i₀ <;> simp [pt, path, i₀, hj]
    have hpt_succ : g (φX i₀) = P_damp (pt (k + 1)) := by
      dsimp [g]; congr 1; ext j; by_cases hj : j = i₀
      · subst hj; simp [pt, path, i₀]
      · have hlt : j.val < k + 1 ↔ j.val < k := by
          have : j.val ≠ k := Fin.val_ne_of_ne hj; omega
        simp [pt, path, hj, hlt]
    have hdiff_step : |P_damp (pt (k + 1)) - P_damp (pt k)| ≤ 3 * (ℓ : ℝ) * M * dφ := by
      rw [← hpt_succ, ← hpt_k]
      refine (hg_trig.abs_sub_le hg_bnd (φX i₀) (φStar i₀)).trans ?_
      rw [show ((ℓ + 2 * ℓ : ℕ) : ℝ) = 3 * (ℓ : ℝ) by push_cast; ring]
      exact mul_le_mul_of_nonneg_left (hdφ i₀) (by positivity)
    have htri := abs_add_le (P_damp (pt (k + 1)) - P_damp (pt k)) (P_damp (pt k) - P_damp (pt 0))
    rw [sub_add_sub_cancel] at htri
    exact (htri.trans (add_le_add hdiff_step (ih (Nat.le_of_succ_le hkd)))).trans_eq
      (by push_cast; ring)

/-- **Subcube Polynomial Norming Bound on `[-1, 1]^d` for `d ≥ 3`** (Madych and Nelson 1992):
if `3 ≤ d`, `1 ≤ ℓ`, `26 * d * (ℓ + 1) ≤ q`, and `Y ⊆ [-1, 1]^d` meets every uniform subcube of
side `2 / q`, then `supNormOn [-1, 1]^d p ≤ (5 / 2) * 6 ^ (d * ℓ) * supNormOn Y p`. -/
theorem supNormOn_symmetricCube_le_of_subcube_ge_three {d ℓ q : ℕ} (hd : 3 ≤ d) (hℓ : 1 ≤ ℓ)
    (hq : 26 * d * (ℓ + 1) ≤ q) {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY_sub : Y ⊆ {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1})
    (hY_subcube : ∀ k : Fin d → Fin q, ∃ x ∈ Y, ∀ i : Fin d,
      x i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d ℓ) :
    Shepard.supNormOn {u | ∀ i : Fin d, u i ∈ Set.Icc (-1 : ℝ) 1} p ≤
      ((5 / 2 : ℝ) * (6 : ℝ) ^ (d * ℓ)) * Shepard.supNormOn Y p := by
  classical
  change Shepard.supNormOn (symCube d) p ≤ _
  let P_damp : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ dampedWeight d ℓ u * p u
  have hP_mem := mul_mem_euclideanPolySubspace (dampedWeight_mem_euclideanPolySubspace d ℓ) hp
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := (isCompact_symCube d).exists_isMaxOn
    ⟨0, zero_mem_symCube d⟩ (continuous_of_mem_euclideanPolySubspace hP_mem).abs.continuousOn
  set M := |P_damp uStar|
  have hM_max : ∀ u ∈ symCube d, |P_damp u| ≤ M := fun u hu ↦ isMaxOn_iff.mp huStar_max u hu
  have hY_lb : (2 / 5 : ℝ) * M ≤ Shepard.supNormOn Y p := by
    rcases (abs_nonneg (P_damp uStar)).eq_or_lt with hM0 | hM_pos
    · rw [show M = 0 from hM0.symm, mul_zero]; exact Shepard.supNormOn_nonneg Y p
    have hconf : ((1 - (9 / 10 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2)) ^ ℓ *
        (Polynomial.Chebyshev.T ℝ ℓ).eval ((9 / 10 : ℝ) / (1 / 2 : ℝ)) < 1 := by
      rw [show (9 / 10 : ℝ) / (1 / 2 : ℝ) = 9 / 5 by norm_num,
        show (1 - (9 / 10 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) = 19 / 75 by norm_num]
      refine (mul_le_mul_of_nonneg_left
        (Polynomial.Chebyshev.eval_T_real_le_two_mul_pow ℓ (by norm_num))
        (pow_nonneg (by norm_num) ℓ)).trans_lt ?_
      rw [← mul_pow]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have huStar_tau : ∀ i : Fin d, |uStar i| ≤ 9 / 10 :=
      coord_le_of_damped_max hp huStar_mem hM_pos rfl hM_max (by norm_num) (by norm_num)
        (by norm_num) (antitoneOn_damped_chebyshev hℓ (by norm_num) (by norm_num) (by norm_num)
          (by nlinarith)) hconf
    have hq156 : 156 ≤ q := by nlinarith
    obtain ⟨k, hk⟩ := exists_subcube_index_symCube (by omega : 1 ≤ q) huStar_mem
    obtain ⟨x, hxY, hxk⟩ := hY_subcube k
    have hq_real : 26 * (d : ℝ) * ((ℓ : ℝ) + 1) ≤ (q : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hq; push_cast at this; linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hdiff_x : ∀ i : Fin d, |x i - uStar i| ≤ 2 / (q : ℝ) := fun i ↦
      abs_le.mpr ⟨by linarith [(hxk i).1, (hk i).2], by linarith [(hxk i).2, (hk i).1]⟩
    have hx_bound : ∀ i : Fin d, |x i| ≤ 92 / 100 := fun i ↦ by
      have h100 : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 100 ≤ q)
      have h2 := abs_add_le (x i - uStar i) (uStar i); rw [sub_add_cancel] at h2
      linarith [hdiff_x i, huStar_tau i, div_le_div_of_nonneg_left zero_le_two (by norm_num) h100]
    have hsqrt_lb : (39 / 100 : ℝ) ≤ Real.sqrt (1 - (92 / 100 : ℝ) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hdφ : ∀ i : Fin d,
        |Real.arccos (x i) - Real.arccos (uStar i)| ≤ (2 / (q : ℝ)) / (39 / 100 : ℝ) := fun i ↦
      (abs_arccos_sub_le (by norm_num) (by norm_num) (hx_bound i)
        ((huStar_tau i).trans (by norm_num))).trans
        (div_le_div₀ (by positivity) (hdiff_x i) (by norm_num) hsqrt_lb)
    have hdiff_all := coord_path_lipschitz_bound hp hM_pos hM_max hdφ
    rw [show (WithLp.toLp 2 fun i ↦ Real.cos (Real.arccos (x i))) = x by
          ext i; exact Real.cos_arccos (hY_sub hxY i).1 (hY_sub hxY i).2,
        show (WithLp.toLp 2 fun i ↦ Real.cos (Real.arccos (uStar i))) = uStar by
          ext i; exact Real.cos_arccos (huStar_mem i).1 (huStar_mem i).2] at hdiff_all
    have hcoeff : (d : ℝ) * (3 * (ℓ : ℝ) * ((2 / (q : ℝ)) / (39 / 100))) ≤ 3 / 5 := by
      rw [show (d : ℝ) * (3 * (ℓ : ℝ) * ((2 / (q : ℝ)) / (39 / 100))) =
        600 * (d : ℝ) * (ℓ : ℝ) / (39 * (q : ℝ)) by field_simp [hq_pos.ne']; ring,
        div_le_iff₀ (by positivity)]; nlinarith [hq_real]
    have hdiff_le : |P_damp x - P_damp uStar| ≤ (3 / 5 : ℝ) * M := hdiff_all.trans <| by
      rw [show (d : ℝ) * (3 * (ℓ : ℝ) * M * ((2 / (q : ℝ)) / (39 / 100))) =
        ((d : ℝ) * (3 * (ℓ : ℝ) * ((2 / (q : ℝ)) / (39 / 100)))) * M by ring]
      exact mul_le_mul_of_nonneg_right hcoeff hM_pos.le
    have hrev := abs_sub_abs_le_abs_sub (P_damp uStar) (P_damp x); rw [abs_sub_comm] at hrev
    exact damped_max_le_supNormOn_of_point (m := ℓ) hp hY_sub hxY
      (by dsimp [P_damp, M] at hdiff_le hrev ⊢; linarith)
  have hbase := supNormOn_symCube_le_of_damped_ratio hp (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) (by norm_num : (0 : ℝ) < 2 / 5) (abs_nonneg _) hM_max hY_lb
  have hconst_le : ((2 / 5 : ℝ)⁻¹ *
      ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ) ^ 2) ^ ℓ) ^ d) ≤
      (5 / 2 : ℝ) * (6 : ℝ) ^ (d * ℓ) := by
    rw [show (2 / 5 : ℝ)⁻¹ = 5 / 2 by norm_num, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
      show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, mul_comm d ℓ, pow_mul]
    have hT2_nonneg : 0 ≤ (Polynomial.Chebyshev.T ℝ ℓ).eval (2 : ℝ) :=
      zero_le_one.trans (Polynomial.Chebyshev.one_le_eval_T_real ℓ (by norm_num))
    refine mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hT2_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) ℓ))
        ?_ d) (by norm_num)
    exact (div_le_div_of_nonneg_right
        (Polynomial.Chebyshev.eval_T_real_le_two_mul_pow ℓ (by norm_num))
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) ℓ)).trans
      (by rw [← div_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ)
  exact hbase.trans (mul_le_mul_of_nonneg_right hconst_le (Shepard.supNormOn_nonneg Y p))

private lemma cos_chord_lower_bound {t Y Z : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 31 / 20) (hZ : Z ≤ 49 / 50) :
    (1 / 60 : ℝ) ≤ Real.cos (t * Y) - (1 - t) * Z := by
  have hpi2_gt : (31415 / 20000 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d4]
  have hconc := strictConcaveOn_cos_Icc.concaveOn.2
    (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
      (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    ⟨by linarith [Real.pi_pos], hY.trans (by linarith)⟩ (sub_nonneg.mpr ht1) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.cos_zero, mul_one] at hconc
  have hcos_Y : (1 / 60 : ℝ) ≤ Real.cos Y := by
    have hcos_mono := Real.cos_le_cos_of_nonneg_of_le_pi hY0 (by linarith) hY
    set u := Real.pi / 2 - 31 / 20
    have hu_gt : (2075 / 100000 : ℝ) < u := by dsimp [u]; linarith
    have hu_lt : u < 1 / 10 := by dsimp [u]; linarith [Real.pi_lt_d2]
    rw [show Real.cos (31 / 20 : ℝ) = Real.sin u by dsimp [u]; rw [Real.sin_pi_div_two_sub]]
      at hcos_mono
    linarith [Real.sin_gt_sub_cube (lt_trans (by norm_num) hu_gt),
      pow_le_pow_left₀ (by linarith) hu_lt.le 3]
  nlinarith

private lemma dim_two_confinement_params (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    let m := if ℓ = 1 then 1 else (7 * ℓ + 2) / 10
    let τ : ℝ := if ℓ ≤ 4 then 87 / 100 else 91 / 100
    1 ≤ m ∧ m ≤ ℓ ∧
      (ℓ : ℝ) ^ 2 * (1 - τ ^ 2) ^ 2 ≤ 4 * (m : ℝ) ^ 2 * τ ^ 2 * (τ ^ 2 - (3 / 4 : ℝ) ^ 2) ∧
      ((1 - τ ^ 2) / (1 - (3 / 4 : ℝ) ^ 2)) ^ m *
        (Polynomial.Chebyshev.T ℝ ℓ).eval (τ / (3 / 4 : ℝ)) < 1 := by
  dsimp only
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_⟩
  · by_cases h4 : ℓ ≤ 4
    · simp only [h4, ↓reduceIte]
      have : (ℓ : ℝ) ≤ 2 * ((if ℓ = 1 then 1 else (7 * ℓ + 2) / 10 : ℕ) : ℝ) := by
        exact_mod_cast (by split_ifs <;> omega : ℓ ≤ 2 * if ℓ = 1 then 1 else (7 * ℓ + 2) / 10)
      nlinarith
    · simp only [h4, ↓reduceIte]
      have : 3 * (ℓ : ℝ) ≤ 5 * ((if ℓ = 1 then 1 else (7 * ℓ + 2) / 10 : ℕ) : ℝ) := by
        exact_mod_cast (by split_ifs <;> omega : 3 * ℓ ≤ 5 * if ℓ = 1 then 1 else (7 * ℓ + 2) / 10)
      nlinarith
  · by_cases h4 : ℓ ≤ 4
    · open Polynomial.Chebyshev in
      interval_cases ℓ
      · norm_num
      · rw [show ((2 : ℕ) : ℤ) = 2 by rfl, T_two]; norm_num
      · rw [show ((3 : ℕ) : ℤ) = 1 + 2 by rfl, T_add_two, show (1 : ℤ) + 1 = 2 by rfl, T_two,
          T_one]; norm_num
      · rw [show ((4 : ℕ) : ℤ) = 2 + 2 by rfl, T_add_two, show (2 : ℤ) + 1 = 1 + 2 by rfl,
          T_add_two, show (1 : ℤ) + 1 = 2 by rfl, T_two, T_one]; norm_num
    · have hne1 : ¬ℓ = 1 := by omega
      simp only [h4, hne1, ↓reduceIte]; set m := (7 * ℓ + 2) / 10
      rw [show (91 / 100 : ℝ) / (3 / 4 : ℝ) = 91 / 75 by norm_num,
        show (1 - (91 / 100 : ℝ) ^ 2) / (1 - (3 / 4 : ℝ) ^ 2) = 1719 / 4375 by norm_num]
      set r : ℝ := 1719 / 4375; set W : ℝ := 1901 / 1000
      have hT_le : (Polynomial.Chebyshev.T ℝ ℓ).eval (91 / 75 : ℝ) ≤ (W ^ ℓ + 1) / 2 := by
        rw [Polynomial.Chebyshev.eval_T_real_eq_half_pow_add_pow ℓ (by norm_num)]
        have hsqrt_le : Real.sqrt ((91 / 75 : ℝ) ^ 2 - 1) ≤ W - 91 / 75 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num [W]
        have hsqrt_ge : (21 / 75 : ℝ) ≤ Real.sqrt ((91 / 75 : ℝ) ^ 2 - 1) := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hsub0 : 0 ≤ 91 / 75 - Real.sqrt ((91 / 75 : ℝ) ^ 2 - 1) := by
          rw [sub_nonneg, Real.sqrt_le_left (by norm_num)]; norm_num
        linarith [pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg ((91 / 75 : ℝ) ^ 2 - 1)])
            (by linarith : 91 / 75 + Real.sqrt ((91 / 75 : ℝ) ^ 2 - 1) ≤ W) ℓ,
          pow_le_one₀ hsub0 (by linarith : 91 / 75 - Real.sqrt ((91 / 75 : ℝ) ^ 2 - 1) ≤ 1)
            (n := ℓ)]
      have hrm_le : r ^ m ≤ 1 / 15 :=
        (pow_le_pow_of_le_one (by norm_num [r]) (by norm_num [r]) (by omega : 3 ≤ m)).trans
          (by norm_num [r])
      have hbase_le1 : r ^ 7 * W ^ 10 ≤ 9 / 10 := by norm_num [r, W]
      have hrem_bound : r ^ m * W ^ ℓ ≤ 19 / 10 := by
        set k := ℓ / 10; set s := ℓ % 10
        have hm_split : m = 7 * k + (7 * s + 2) / 10 := by dsimp [m]; omega
        rw [hm_split, (Nat.div_add_mod ℓ 10).symm, pow_add, pow_add, pow_mul, pow_mul,
          show (r ^ 7) ^ k * r ^ ((7 * s + 2) / 10) * ((W ^ 10) ^ k * W ^ s) =
            (r ^ 7 * W ^ 10) ^ k * (r ^ ((7 * s + 2) / 10) * W ^ s) by rw [mul_pow]; ring]
        have hs_lt : s < 10 := Nat.mod_lt ℓ (by decide)
        rcases eq_or_ne k 0 with hk0 | hk_ne
        · have : 5 ≤ s := by omega
          rw [hk0, pow_zero, one_mul]; interval_cases s <;> norm_num [r, W]
        · have hbase_k : (r ^ 7 * W ^ 10) ^ k ≤ 9 / 10 :=
            (pow_le_pow_of_le_one (by positivity) (hbase_le1.trans (by norm_num))
              (Nat.one_le_iff_ne_zero.mpr hk_ne)).trans (by simpa using hbase_le1)
          have hrem_s2 : r ^ ((7 * s + 2) / 10) * W ^ s ≤ 2 := by
            interval_cases s <;> norm_num [r, W]
          exact (mul_le_mul hbase_k hrem_s2 (by positivity) (by norm_num)).trans (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hT_le (pow_nonneg (by norm_num [r] : (0 : ℝ) ≤ r) m)]

private lemma dim_two_angle_bounds (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {q : ℕ} (hq : 12 * (ℓ + 1) ≤ q) :
    let m := if ℓ = 1 then 1 else (7 * ℓ + 2) / 10
    let τ : ℝ := if ℓ ≤ 4 then 87 / 100 else 91 / 100
    let uMax := τ + 2 / (q : ℝ)
    uMax < 1 ∧
      ((ℓ + 4 * m : ℕ) : ℝ) * ((2 / (q : ℝ)) / Real.sqrt (1 - uMax ^ 2)) ≤ 31 / 20 ∧
      ((ℓ + 2 * m : ℕ) : ℝ) * ((2 / (q : ℝ)) / Real.sqrt (1 - uMax ^ 2)) ≤ 49 / 50 := by
  dsimp only
  have hq_ge : 12 * ((ℓ : ℝ) + 1) ≤ (q : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).mpr hq; push_cast at this; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h2q_le : 2 / (q : ℝ) ≤ 1 / (6 * ((ℓ : ℝ) + 1)) := by
    rw [div_le_div_iff₀ hq_pos (by positivity)]; linarith
  have huMax_lt1 : (if ℓ ≤ 4 then (87 / 100 : ℝ) else 91 / 100) + 2 / (q : ℝ) < 1 := by
    by_cases h4 : ℓ ≤ 4
    · simp only [h4, ↓reduceIte]; have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      linarith [(div_le_iff₀ hq_pos).mpr (by linarith : (2 : ℝ) ≤ (1 / 12 : ℝ) * (q : ℝ))]
    · simp only [h4, ↓reduceIte]; have h5 : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega)
      linarith [(div_le_iff₀ hq_pos).mpr (by linarith : (2 : ℝ) ≤ (1 / 36 : ℝ) * (q : ℝ))]
  have hsq_step : ∀ (D : ℕ) (C : ℝ), 0 ≤ C →
      ((D : ℝ) * (1 / (6 * ((ℓ : ℝ) + 1)))) ^ 2 ≤
        C ^ 2 * (1 - ((if ℓ ≤ 4 then (87 / 100 : ℝ) else 91 / 100) +
          1 / (6 * ((ℓ : ℝ) + 1))) ^ 2) →
      (D : ℝ) * ((2 / (q : ℝ)) /
        Real.sqrt (1 - ((if ℓ ≤ 4 then (87 / 100 : ℝ) else 91 / 100) + 2 / (q : ℝ)) ^ 2)) ≤ C := by
    intro D C hC hsq
    set τ : ℝ := if ℓ ≤ 4 then 87 / 100 else 91 / 100; set uMax := τ + 2 / (q : ℝ)
    have hτ_pos : 0 ≤ τ := by dsimp [τ]; split_ifs <;> norm_num
    have hu0 : 0 ≤ uMax := by linarith [div_pos zero_lt_two hq_pos]
    have hsqrt_pos : 0 < Real.sqrt (1 - uMax ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [mul_div_assoc', div_le_iff₀ hsqrt_pos]
    refine le_of_sq_le_sq ?_ (mul_nonneg hC hsqrt_pos.le)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), ← mul_pow]
    have h1 : ((D : ℝ) * (2 / (q : ℝ))) ^ 2 ≤ ((D : ℝ) * (1 / (6 * ((ℓ : ℝ) + 1)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2q_le (Nat.cast_nonneg D)) 2
    have h2 : 1 - (τ + 1 / (6 * ((ℓ : ℝ) + 1))) ^ 2 ≤ 1 - uMax ^ 2 := by
      nlinarith [pow_le_pow_left₀ hu0 (by linarith : uMax ≤ τ + 1 / (6 * ((ℓ : ℝ) + 1))) 2]
    exact h1.trans (hsq.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg C)))
  have hge10_step : ∀ (_h10 : ¬ℓ ≤ 9) (D : ℕ) (A B C : ℝ),
      (D : ℝ) ≤ (A * ((ℓ : ℝ) + 1) - B) / 10 →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 11 →
        (A / 60 - B / 60 * t) ^ 2 ≤ C ^ 2 * (1 - (91 / 100 + t / 6) ^ 2)) →
      ((D : ℝ) * (1 / (6 * ((ℓ : ℝ) + 1)))) ^ 2 ≤
        C ^ 2 * (1 - ((if ℓ ≤ 4 then (87 / 100 : ℝ) else 91 / 100) +
          1 / (6 * ((ℓ : ℝ) + 1))) ^ 2) := by
    intro h10 D A B C hD hquad
    simp only [show ¬ℓ ≤ 4 by omega, ↓reduceIte]
    set t : ℝ := 1 / ((ℓ : ℝ) + 1); have hpos_L : (0 : ℝ) < (ℓ : ℝ) + 1 := by positivity
    have ht_le : t ≤ 1 / 11 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by exact_mod_cast (show 11 ≤ ℓ + 1 by omega))
    have hfrac_le : (D : ℝ) * (1 / (6 * ((ℓ : ℝ) + 1))) ≤ A / 60 - B / 60 * t :=
      (mul_le_mul_of_nonneg_right hD (by positivity)).trans_eq
        (by dsimp [t]; field_simp [hpos_L.ne']; ring)
    have ht6 : 1 / (6 * ((ℓ : ℝ) + 1)) = t / 6 := by dsimp [t]; field_simp [hpos_L.ne']
    have hsq1 := pow_le_pow_left₀ (by positivity) hfrac_le 2
    rw [ht6] at hsq1 ⊢; exact hsq1.trans (hquad t (div_pos zero_lt_one hpos_L) ht_le)
  refine ⟨huMax_lt1, hsq_step _ (31 / 20) (by norm_num) ?_,
    hsq_step _ (49 / 50) (by norm_num) ?_⟩
  · by_cases h10 : ℓ ≤ 9
    · interval_cases ℓ <;> norm_num
    · have hne1 : ¬ℓ = 1 := by omega
      have h7 : 10 * (((7 * ℓ + 2) / 10 : ℕ) : ℝ) ≤ 7 * (ℓ : ℝ) + 2 := by exact_mod_cast (by omega)
      exact hge10_step h10 _ 38 30 (31 / 20) (by simp only [hne1, ↓reduceIte]; push_cast; linarith)
        fun t ht0 ht11 ↦ by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht11)]
  · by_cases h10 : ℓ ≤ 9
    · interval_cases ℓ <;> norm_num
    · have hne1 : ¬ℓ = 1 := by omega
      have h7 : 10 * (((7 * ℓ + 2) / 10 : ℕ) : ℝ) ≤ 7 * (ℓ : ℝ) + 2 := by exact_mod_cast (by omega)
      exact hge10_step h10 _ 24 20 (49 / 50) (by simp only [hne1, ↓reduceIte]; push_cast; linarith)
        fun t ht0 ht11 ↦ by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht11)]

private lemma dim_two_diag_coord_step {ℓ m : ℕ} (hm1 : 1 ≤ m)
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ euclideanPolySubspace 2 ℓ)
    {uStar x : EuclideanSpace ℝ (Fin 2)} (huStar : uStar ∈ symCube 2) (hx : x ∈ symCube 2)
    {M dφ : ℝ} (hM_pos : 0 < M) (hdφ_pos : 0 < dφ)
    (hM_eq : |dampedWeight 2 m uStar * p uStar| = M)
    (hM_max : ∀ u ∈ symCube 2, |dampedWeight 2 m u * p u| ≤ M)
    (hdφ_le : ∀ i : Fin 2, |Real.arccos (x i) - Real.arccos (uStar i)| ≤ dφ)
    (hD1_bnd : ((ℓ + 4 * m : ℕ) : ℝ) * dφ ≤ 31 / 20)
    (hD2_bnd : ((ℓ + 2 * m : ℕ) : ℝ) * dφ ≤ 49 / 50) :
    (1 / 60 : ℝ) * M ≤ |dampedWeight 2 m x * p x| := by
  classical
  let P_damp : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ dampedWeight 2 m u * p u
  have hP_mem : P_damp ∈ euclideanPolySubspace 2 (2 * 2 * m + ℓ) :=
    mul_mem_euclideanPolySubspace (dampedWeight_mem_euclideanPolySubspace 2 m) hp
  let φStar : Fin 2 → ℝ := fun i ↦ Real.arccos (uStar i)
  let φX : Fin 2 → ℝ := fun i ↦ Real.arccos (x i)
  have hcos_star : ∀ i : Fin 2, Real.cos (φStar i) = uStar i :=
    fun i ↦ Real.cos_arccos (huStar i).1 (huStar i).2
  have hcos_x : ∀ i : Fin 2, Real.cos (φX i) = x i := fun i ↦ Real.cos_arccos (hx i).1 (hx i).2
  set sgn : ℝ := if 0 ≤ P_damp uStar then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_eq : sgn * P_damp uStar = M := by
    rw [← hM_eq]; dsimp [sgn, P_damp]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
  let σ : Fin 2 → ℤ := fun i ↦ if φStar i ≤ φX i then 1 else -1
  have hσ_abs : ∀ i : Fin 2, (σ i).natAbs ≤ 1 := fun i ↦ by dsimp [σ]; split_ifs <;> decide
  set a := min (|φX 0 - φStar 0|) (|φX 1 - φStar 1|)
  have ha_nonneg : 0 ≤ a := le_min (abs_nonneg _) (abs_nonneg _)
  have ha_le : a ≤ dφ := (min_le_left _ _).trans (hdφ_le 0)
  let gDiag : ℝ → ℝ := fun s ↦
    sgn * P_damp (WithLp.toLp 2 fun i : Fin 2 ↦ Real.cos (φStar i + (σ i : ℝ) * s))
  have hgDiag_trig : IsTrigPolyDegLe (ℓ + 4 * m) gDiag := by
    rw [show ℓ + 4 * m = 2 * 2 * m + ℓ by ring]
    exact (isTrigPolyDegLe_comp_cos_of_mem_euclideanPolySubspace hP_mem φStar σ hσ_abs).const_mul _
  have hgDiag_bnd : ∀ s : ℝ, |gDiag s| ≤ M := fun s ↦ by
    dsimp [gDiag]; rw [abs_mul, hsgn_abs, one_mul]
    exact hM_max _ (fun i ↦ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hgDiag_0 : gDiag 0 = M := by
    dsimp [gDiag]; rw [show (WithLp.toLp 2 fun i : Fin 2 ↦ Real.cos (φStar i + (σ i : ℝ) * 0)) =
      uStar by ext i; simp [hcos_star], hsgn_eq]
  have hD1_pos : (0 : ℝ) < ((ℓ + 4 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ℓ + 4 * m)
  have ha_pi : |a| ≤ Real.pi / ((ℓ + 4 * m : ℕ) : ℝ) := by
    rw [abs_of_nonneg ha_nonneg, le_div_iff₀ hD1_pos]
    exact (show a * ((ℓ + 4 * m : ℕ) : ℝ) ≤ ((ℓ + 4 * m : ℕ) : ℝ) * dφ by nlinarith).trans
      (hD1_bnd.trans (by linarith [Real.pi_gt_three]))
  have hdiag_lb : M * Real.cos (((ℓ + 4 * m : ℕ) : ℝ) * a) ≤ gDiag a := by
    simpa using hgDiag_trig.cos_mul_le_of_eq_max (by omega) hgDiag_bnd hgDiag_0 ha_pi
  let φDiag : Fin 2 → ℝ := fun i ↦ φStar i + (σ i : ℝ) * a
  have hφDiag_diff : ∀ i : Fin 2, |φX i - φDiag i| = |φX i - φStar i| - a := fun i ↦ by
    dsimp [φDiag, σ]
    have hai : a ≤ |φX i - φStar i| := by
      fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
    split_ifs with hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hai ⊢
      rw [show φX i - (φStar i + ((1 : ℤ) : ℝ) * a) = (φX i - φStar i) - a by push_cast; ring,
        abs_of_nonneg (by linarith)]
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))] at hai ⊢
      rw [show φX i - (φStar i + ((-1 : ℤ) : ℝ) * a) = -((-(φX i - φStar i)) - a) by
            push_cast; ring, abs_neg, abs_of_nonneg (by linarith)]
  obtain ⟨i₀, hi₀_other, hi₀_diff⟩ : ∃ i₀ : Fin 2, φDiag (1 - i₀) = φX (1 - i₀) ∧
      |φX i₀ - φDiag i₀| ≤ dφ - a := by
    rcases le_total (|φX 0 - φStar 0|) (|φX 1 - φStar 1|) with hle | hge
    · refine ⟨1, ?_, by rw [hφDiag_diff 1]; linarith [hdφ_le 1]⟩
      have h0 : |φX 0 - φDiag 0| = 0 := by
        rw [hφDiag_diff 0, show a = |φX 0 - φStar 0| from min_eq_left hle, sub_self]
      simpa using (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
    · refine ⟨0, ?_, by rw [hφDiag_diff 0]; linarith [hdφ_le 0]⟩
      have h1 : |φX 1 - φDiag 1| = 0 := by
        rw [hφDiag_diff 1, show a = |φX 1 - φStar 1| from min_eq_right hge, sub_self]
      simpa using (sub_eq_zero.mp (abs_eq_zero.mp h1)).symm
  let gCoord : ℝ → ℝ := fun ψ ↦ sgn * (dampedWeight 2 m
    (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φDiag j)) i₀ (Real.cos ψ))) *
    p (WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φDiag j)) i₀ (Real.cos ψ))))
  have hgCoord_trig : IsTrigPolyDegLe (ℓ + 2 * m) gCoord :=
    (damped_trig_deg_coord hp φDiag i₀).const_mul sgn
  have hgCoord_bnd : ∀ ψ : ℝ, |gCoord ψ| ≤ M := fun ψ ↦ by
    dsimp [gCoord]; rw [abs_mul, hsgn_abs, one_mul]
    exact hM_max _ (fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa using Set.mem_Icc.mpr ⟨Real.neg_one_le_cos ψ, Real.cos_le_one ψ⟩
      · simpa [hj] using Set.mem_Icc.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  have hpt_diag :
      WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φDiag j)) i₀ (Real.cos (φDiag i₀))) =
      WithLp.toLp 2 (fun i : Fin 2 ↦ Real.cos (φStar i + (σ i : ℝ) * a)) := by
    ext j; by_cases hj : j = i₀ <;> simp [hj, φDiag]
  have hpt_x :
      WithLp.toLp 2 (Function.update (fun j ↦ Real.cos (φDiag j)) i₀ (Real.cos (φX i₀))) = x := by
    ext j; by_cases hj : j = i₀
    · subst hj; simp [hcos_x]
    · have hj_eq : j = 1 - i₀ := by fin_cases i₀ <;> fin_cases j <;> simp_all
      change Function.update (fun j ↦ Real.cos (φDiag j)) i₀ (Real.cos (φX i₀)) j = x j
      rw [Function.update_of_ne hj, hj_eq, hi₀_other, hcos_x]
  have hstep_lips : |sgn * P_damp x - gDiag a| ≤ ((ℓ + 2 * m : ℕ) : ℝ) * M * (dφ - a) := by
    rw [show sgn * P_damp x = gCoord (φX i₀) by dsimp [gCoord, P_damp]; rw [hpt_x],
      show gDiag a = gCoord (φDiag i₀) by dsimp [gCoord, gDiag, P_damp]; rw [hpt_diag]]
    exact (hgCoord_trig.abs_sub_le hgCoord_bnd (φX i₀) (φDiag i₀)).trans
      (mul_le_mul_of_nonneg_left hi₀_diff (by positivity))
  set t := a / dφ
  have hchord := cos_chord_lower_bound (div_nonneg ha_nonneg hdφ_pos.le)
    ((div_le_one hdφ_pos).mpr ha_le) (by positivity) hD1_bnd hD2_bnd
  rw [show t * (((ℓ + 4 * m : ℕ) : ℝ) * dφ) = ((ℓ + 4 * m : ℕ) : ℝ) * a by
        dsimp [t]; field_simp [hdφ_pos.ne'],
      show (1 - t) * (((ℓ + 2 * m : ℕ) : ℝ) * dφ) = ((ℓ + 2 * m : ℕ) : ℝ) * (dφ - a) by
        dsimp [t]; field_simp [hdφ_pos.ne']] at hchord
  have hsgnPx_ge : (1 / 60 : ℝ) * M ≤ sgn * P_damp x := by
    linarith [mul_le_mul_of_nonneg_left hchord hM_pos.le, (abs_le.mp hstep_lips).1]
  exact (hsgnPx_ge.trans (le_abs_self _)).trans_eq
    (by dsimp [P_damp]; rw [abs_mul, hsgn_abs, one_mul])

/-- **Subcube Polynomial Norming Bound on `[-1, 1]^2`** (Madych and Nelson 1992): if `1 ≤ ℓ`,
`12 * (ℓ + 1) ≤ q`, and `Y ⊆ [-1, 1]^2` meets every uniform subcube of side `2 / q`, then
`supNormOn [-1, 1]^2 p ≤ 60 * 49 ^ ℓ * supNormOn Y p`. -/
theorem supNormOn_symmetricCube_le_of_subcube_two {ℓ q : ℕ} (hℓ : 1 ≤ ℓ) (hq : 12 * (ℓ + 1) ≤ q)
    {Y : Set (EuclideanSpace ℝ (Fin 2))}
    (hY_sub : Y ⊆ {u | ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1})
    (hY_subcube : ∀ k : Fin 2 → Fin q, ∃ x ∈ Y, ∀ i : Fin 2,
      x i ∈ Set.Icc (-1 + (k i : ℝ) * (2 / (q : ℝ))) (-1 + ((k i : ℝ) + 1) * (2 / (q : ℝ))))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : p ∈ euclideanPolySubspace 2 ℓ) :
    Shepard.supNormOn {u | ∀ i : Fin 2, u i ∈ Set.Icc (-1 : ℝ) 1} p ≤
      ((60 : ℝ) * (49 : ℝ) ^ ℓ) * Shepard.supNormOn Y p := by
  classical
  change Shepard.supNormOn (symCube 2) p ≤ _
  set m := if ℓ = 1 then 1 else (7 * ℓ + 2) / 10
  set τ : ℝ := if ℓ ≤ 4 then 87 / 100 else 91 / 100
  obtain ⟨hm1, hmℓ, hslope, hconf⟩ := dim_two_confinement_params ℓ hℓ
  obtain ⟨huMax_lt1, hD1_bnd, hD2_bnd⟩ := dim_two_angle_bounds ℓ hℓ hq
  let P_damp : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ dampedWeight 2 m u * p u
  have hP_mem : P_damp ∈ euclideanPolySubspace 2 (2 * 2 * m + ℓ) :=
    mul_mem_euclideanPolySubspace (dampedWeight_mem_euclideanPolySubspace 2 m) hp
  obtain ⟨uStar, huStar_mem, huStar_max⟩ := (isCompact_symCube 2).exists_isMaxOn
    ⟨0, zero_mem_symCube 2⟩ (continuous_of_mem_euclideanPolySubspace hP_mem).abs.continuousOn
  set M := |P_damp uStar|
  have hM_max : ∀ u ∈ symCube 2, |P_damp u| ≤ M := fun u hu ↦ isMaxOn_iff.mp huStar_max u hu
  have hY_lb : (1 / 60 : ℝ) * M ≤ Shepard.supNormOn Y p := by
    rcases (abs_nonneg (P_damp uStar)).eq_or_lt with hM0 | hM_pos
    · rw [show M = 0 from hM0.symm, mul_zero]; exact Shepard.supNormOn_nonneg Y p
    have hτ_gt : (3 / 4 : ℝ) < τ := by dsimp [τ]; split_ifs <;> norm_num
    have hτ_le1 : τ ≤ 1 := by dsimp [τ]; split_ifs <;> norm_num
    have huStar_tau : ∀ i : Fin 2, |uStar i| ≤ τ :=
      coord_le_of_damped_max hp huStar_mem hM_pos rfl hM_max (by norm_num) hτ_gt hτ_le1
        (antitoneOn_damped_chebyshev hm1 (by norm_num) hτ_gt hτ_le1 hslope) hconf
    obtain ⟨k, hk⟩ := exists_subcube_index_symCube (by omega : 1 ≤ q) huStar_mem
    obtain ⟨x, hxY, hxk⟩ := hY_subcube k
    set uMax := τ + 2 / (q : ℝ)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hdiff_x : ∀ i : Fin 2, |x i - uStar i| ≤ 2 / (q : ℝ) := fun i ↦
      abs_le.mpr ⟨by linarith [(hxk i).1, (hk i).2], by linarith [(hxk i).2, (hk i).1]⟩
    have hx_le_uMax : ∀ i : Fin 2, |x i| ≤ uMax := fun i ↦ by
      have htri := abs_add_le (x i - uStar i) (uStar i); rw [sub_add_cancel] at htri
      linarith [hdiff_x i, huStar_tau i]
    set dφ := (2 / (q : ℝ)) / Real.sqrt (1 - uMax ^ 2)
    have huMax0 : 0 ≤ uMax := by dsimp [uMax, τ]; split_ifs <;> positivity
    have hdφ_pos : 0 < dφ := div_pos (div_pos zero_lt_two hq_pos) (Real.sqrt_pos.mpr (by nlinarith))
    have hdφ_le : ∀ i : Fin 2, |Real.arccos (x i) - Real.arccos (uStar i)| ≤ dφ := fun i ↦
      (abs_arccos_sub_le huMax0 huMax_lt1 (hx_le_uMax i)
        ((huStar_tau i).trans (by dsimp [uMax]; linarith [div_pos zero_lt_two hq_pos]))).trans
        (div_le_div_of_nonneg_right (hdiff_x i) (Real.sqrt_nonneg _))
    exact damped_max_le_supNormOn_of_point (m := m) hp hY_sub hxY <|
      dim_two_diag_coord_step hm1 hp huStar_mem (hY_sub hxY) hM_pos hdφ_pos rfl hM_max hdφ_le
        hD1_bnd hD2_bnd
  have hbase := supNormOn_symCube_le_of_damped_ratio hp (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 60) (abs_nonneg _) hM_max hY_lb
  have hconst_le : ((1 / 60 : ℝ)⁻¹ *
      ((Polynomial.Chebyshev.T ℝ ℓ).eval (1 / (3 / 4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ 2) ^ m) ^ 2) ≤
      (60 : ℝ) * (49 : ℝ) ^ ℓ := by
    rw [show (1 / 60 : ℝ)⁻¹ = 60 by norm_num, show (1 : ℝ) / (3 / 4 : ℝ) = 4 / 3 by norm_num,
      show (1 - (3 / 4 : ℝ) ^ 2) = 7 / 16 by norm_num,
      show (49 : ℝ) ^ ℓ = ((7 : ℝ) ^ ℓ) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    have hT43 : 0 ≤ (Polynomial.Chebyshev.T ℝ ℓ).eval (4 / 3 : ℝ) :=
      zero_le_one.trans (Polynomial.Chebyshev.one_le_eval_T_real ℓ (by norm_num))
    refine mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hT43 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 16) m)) ?_ 2)
      (by norm_num)
    exact (div_le_div₀ (pow_nonneg (by norm_num) ℓ)
        (Polynomial.Chebyshev.eval_T_real_le_two_mul_pow ℓ (by norm_num))
        (pow_pos (by norm_num : (0 : ℝ) < 7 / 16) ℓ)
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmℓ)).trans
      (by rw [← div_pow]; exact (pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ))
  exact hbase.trans (mul_le_mul_of_nonneg_right hconst_le (Shepard.supNormOn_nonneg Y p))

end RadialBasis
