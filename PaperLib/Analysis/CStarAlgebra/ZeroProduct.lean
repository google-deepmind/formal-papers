module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Zero-Product Preserving Operators and Jordan Homomorphisms on $C^*$-Algebras

This module establishes the weighted multiplicativity theorem of Alaminos, Brešar, Extremera, and
Villena for bounded zero-product preserving linear maps on unital complex $C^*$-algebras, its
multiplicativity consequence for Jordan homomorphisms, and concrete $2 \times 2$ matrix witnesses
demonstrating the sharpness of both hypotheses:

1. **Piecewise-linear tent partitions of unity and functional-calculus bounds:**
   On any compact interval $[-R, R]$ ($R > 0$) subdivided into $N \ge 1$ equal subintervals of
   mesh $\delta = 2 R / N$, the continuous piecewise-linear tent functions
   $f_k(s) = \max(0, 1 - |s - t_k| / \delta)$ ($0 \le k \le N$) sum to $1$ on $[-R, R]$ and satisfy
   $f_j f_k = 0$ whenever $|j - k| \ge 2$. Grouping grid indices modulo $3$ separates distinct
   elements within each residue class by at least $3$ steps, allowing the isometric real continuous
   functional calculus of any self-adjoint element $h = h^* \in A$ to bound shifted sums by $1$ and
   centered first-moment sums by $2 \delta$.
2. **Weighted multiplicativity of bounded zero-product preserving maps:**
   For any unital complex $C^*$-algebra `A`, any complex normed algebra `B` (not assumed unital),
   and any continuous $\mathbb{C}$-linear map `T : A →L[ℂ] B` preserving zero products
   (`∀ a b : A, a * b = 0 → T a * T b = 0`), one has
   `T 1 * T (x * y) = T x * T y`, `T 1 * T x = T x * T 1`, and `T (x * y) * T 1 = T x * T y`
   for all `x y : A` (`CStarAlgebra.map_one_mul_map_mul_of_mul_eq_zero`,
   `CStarAlgebra.map_one_comm_of_mul_eq_zero`, `CStarAlgebra.map_mul_mul_map_one_of_mul_eq_zero`),
   deduced from the seminormed identity `‖T 1 * T (x * y) - T x * T y‖ = 0`
   (`CStarAlgebra.norm_map_one_mul_map_mul_sub_eq_zero_of_mul_eq_zero`).
3. **Multiplicativity of Jordan zero-product preserving maps:**
   If `J : A →L[ℂ] B` preserves both squares (`∀ a : A, J (a * a) = J a * J a`) and zero products,
   polarizing at `1 + a` yields `J 1 * J a = J a = J a * J 1` and hence `J (x * y) = J x * J y`
   for all `x y : A` (`CStarAlgebra.map_mul_of_jordan_of_mul_eq_zero`, bundled as
   `CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd : A →ₙₐ[ℂ] B`).
4. **Sharpness counterexamples on $M_2(\mathbb{C})$:**
   On `Matrix (Fin 2) (Fin 2) ℂ` equipped with its $C^*$-algebra operator norm, scalar dilation
   `X ↦ (2 : ℂ) • X` preserves zero products and satisfies `T 1 * T (X * Y) = T X * T Y` yet fails
   `T (1 * 1) = T 1 * T 1` (`CStarAlgebra.two_smul_id_matrix_fin2_sharpness`), while matrix
   transposition (`CStarAlgebra.matrixTransposeCLM`) is a unital bounded Jordan homomorphism that
   fails both zero-product preservation and multiplicativity
   (`CStarAlgebra.not_mul_eq_zero_matrixTransposeCLM_fin2`,
   `CStarAlgebra.not_map_mul_matrixTransposeCLM_fin2`).

## Main declarations

* `CStarAlgebra.norm_map_one_mul_map_mul_sub_eq_zero_of_mul_eq_zero`,
  `CStarAlgebra.map_one_mul_map_mul_of_mul_eq_zero`,
  `CStarAlgebra.map_one_comm_of_mul_eq_zero`,
  `CStarAlgebra.map_mul_mul_map_one_of_mul_eq_zero`:
  weighted multiplicativity and centralizer identities for bounded zero-product preserving maps on
  unital $C^*$-algebras.
* `CStarAlgebra.map_one_mul_of_jordan_of_mul_eq_zero`,
  `CStarAlgebra.mul_map_one_of_jordan_of_mul_eq_zero`,
  `CStarAlgebra.map_mul_of_jordan_of_mul_eq_zero`,
  `CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd`,
  `CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd_def`,
  `CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd_apply`:
  multiplicativity and bundled non-unital algebra homomorphism for bounded Jordan maps preserving
  zero products.
* `CStarAlgebra.two_smul_id_matrix_fin2_sharpness`,
  `CStarAlgebra.matrixTransposeCLM`,
  `CStarAlgebra.matrixTransposeCLM_def`,
  `CStarAlgebra.matrixTransposeCLM_apply`,
  `CStarAlgebra.matrixTransposeCLM_one`,
  `CStarAlgebra.matrixTransposeCLM_map_sq`,
  `CStarAlgebra.not_mul_eq_zero_matrixTransposeCLM_fin2`,
  `CStarAlgebra.not_map_mul_matrixTransposeCLM_fin2`:
  concrete $2 \times 2$ matrix sharpness witnesses for the Jordan and zero-product hypotheses.

## References

* Antonio M. Peralta, *A note on 2-local representations of C$^*$-algebras*, arXiv:1312.6850
  (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open ComplexStarModule Matrix

namespace CStarAlgebra

/-! ### 1. Piecewise-Linear Tent Partitions of Unity on `[-R, R]` -/

section TentPartition

private noncomputable def gridNode (R : ℝ) (N k : ℕ) : ℝ :=
  -R + (k : ℝ) * (2 * R / (N : ℝ))

private noncomputable def tentFun (R : ℝ) (N k : ℕ) (s : ℝ) : ℝ :=
  max 0 (1 - |s - gridNode R N k| / (2 * R / (N : ℝ)))

private lemma continuous_tentFun (R : ℝ) (N k : ℕ) : Continuous (tentFun R N k) := by
  unfold tentFun
  fun_prop

private lemma tentFun_nonneg (R : ℝ) (N k : ℕ) (s : ℝ) : 0 ≤ tentFun R N k s :=
  le_max_left 0 _

private lemma tentFun_le_one {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (s : ℝ) :
    tentFun R N k s ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hδ : 0 < 2 * R / (N : ℝ) := div_pos (by linarith) hNpos
  have hdiv : 0 ≤ |s - gridNode R N k| / (2 * R / (N : ℝ)) :=
    div_nonneg (abs_nonneg _) hδ.le
  exact max_le zero_le_one (by linarith)

private lemma abs_tentFun_le_one {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (s : ℝ) :
    |tentFun R N k s| ≤ 1 := by
  rw [abs_of_nonneg (tentFun_nonneg R N k s)]
  exact tentFun_le_one hR hN k s

private lemma tentFun_eq_zero_of_le_abs {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {k : ℕ} {s : ℝ}
    (hs : 2 * R / (N : ℝ) ≤ |s - gridNode R N k|) : tentFun R N k s = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hδ : 0 < 2 * R / (N : ℝ) := div_pos (by linarith) hNpos
  have h1 : 1 ≤ |s - gridNode R N k| / (2 * R / (N : ℝ)) := (one_le_div hδ).mpr hs
  exact max_eq_left (by linarith)

private lemma tentFun_mul_eq_zero_of_dist {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {j k : ℕ}
    (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) (s : ℝ) :
    tentFun R N j s * tentFun R N k s = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := 2 * R / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hNpos
  have hsep : 2 * δ ≤ |gridNode R N j - gridNode R N k| := by
    rcases hjk with hle | hle
    · have hcast : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hle
      have hdiff : gridNode R N k - gridNode R N j = ((k : ℝ) - (j : ℝ)) * δ := by
        simp only [gridNode, δ]; ring
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith), hdiff]
      nlinarith
    · have hcast : (k : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hle
      have hdiff : gridNode R N j - gridNode R N k = ((j : ℝ) - (k : ℝ)) * δ := by
        simp only [gridNode, δ]; ring
      rw [abs_of_nonneg (by nlinarith), hdiff]
      nlinarith
  have htri : |gridNode R N j - gridNode R N k| ≤ |s - gridNode R N j| + |s - gridNode R N k| := by
    calc |gridNode R N j - gridNode R N k|
        = |(gridNode R N j - s) + (s - gridNode R N k)| := by ring_nf
      _ ≤ |gridNode R N j - s| + |s - gridNode R N k| := abs_add_le _ _
      _ = |s - gridNode R N j| + |s - gridNode R N k| := by rw [abs_sub_comm]
  rcases le_total δ |s - gridNode R N j| with hj | hj
  · rw [tentFun_eq_zero_of_le_abs hR hN hj, zero_mul]
  · have hk : δ ≤ |s - gridNode R N k| := by linarith
    rw [tentFun_eq_zero_of_le_abs hR hN hk, mul_zero]

private lemma exists_grid_cell (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℝ}, a ≤ s → s ≤ a + (n : ℝ) * δ →
      ∃ m < n, a + (m : ℝ) * δ ≤ s ∧ s ≤ a + ((m + 1 : ℕ) : ℝ) * δ
  | 0, hn, _, _, _ => absurd hn (by decide)
  | 1, _, s, hs₁, hs₂ => by
    refine ⟨0, Nat.zero_lt_one, ?_, ?_⟩
    · simpa using hs₁
    · simpa using hs₂
  | n + 2, _, s, hs₁, hs₂ => by
    rcases le_total s (a + ((n + 1 : ℕ) : ℝ) * δ) with hmid | hmid
    · obtain ⟨m, hm, h1, h2⟩ := exists_grid_cell a hδ (Nat.le_add_left 1 n) hs₁ hmid
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩
    · refine ⟨n + 1, Nat.lt_succ_self (n + 1), hmid, ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hs₂

private lemma sum_tentFun_eq_one {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs₁ : -R ≤ s) (hs₂ : s ≤ R) :
    ∑ k ∈ Finset.range (N + 1), tentFun R N k s = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := 2 * R / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hNpos
  have hNδ : -R + (N : ℝ) * δ = R := by
    dsimp [δ]
    field_simp [hNpos.ne']
    ring
  obtain ⟨m, hmN, hm₁, hm₂⟩ := exists_grid_cell (-R) hδ hN hs₁ (hNδ.symm ▸ hs₂)
  have hm₂' : s ≤ -R + (m : ℝ) * δ + δ := by
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using hm₂
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hm1_mem : m + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have hpair_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hm_mem
    · rw [Finset.mem_singleton.mp hk']
      exact hm1_mem
  rw [← Finset.sum_subset hpair_sub]
  · rw [Finset.sum_pair (by omega)]
    have hgm : gridNode R N m = -R + (m : ℝ) * δ := rfl
    have hgm1 : gridNode R N (m + 1) = -R + (m : ℝ) * δ + δ := by
      simp only [gridNode, δ, Nat.cast_add, Nat.cast_one]; ring
    have hsm_nonneg : 0 ≤ s - gridNode R N m := by linarith
    have hsm_le : s - gridNode R N m ≤ δ := by linarith
    have hsm1_nonneg : 0 ≤ gridNode R N (m + 1) - s := by linarith
    have hsm1_le : gridNode R N (m + 1) - s ≤ δ := by linarith
    have hfm : tentFun R N m s = 1 - (s - gridNode R N m) / δ := by
      have habs : |s - gridNode R N m| = s - gridNode R N m := abs_of_nonneg hsm_nonneg
      have hle : (s - gridNode R N m) / δ ≤ 1 := (div_le_one hδ).mpr hsm_le
      change max 0 (1 - |s - gridNode R N m| / δ) = 1 - (s - gridNode R N m) / δ
      rw [habs]
      exact max_eq_right (by linarith)
    have hfm1 : tentFun R N (m + 1) s = 1 - (gridNode R N (m + 1) - s) / δ := by
      have habs : |s - gridNode R N (m + 1)| = gridNode R N (m + 1) - s := by
        rw [abs_sub_comm]
        exact abs_of_nonneg hsm1_nonneg
      have hle : (gridNode R N (m + 1) - s) / δ ≤ 1 := (div_le_one hδ).mpr hsm1_le
      change max 0 (1 - |s - gridNode R N (m + 1)| / δ) = 1 - (gridNode R N (m + 1) - s) / δ
      rw [habs]
      exact max_eq_right (by linarith)
    rw [hfm, hfm1, hgm1, hgm]
    field_simp [hδ.ne']
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    apply tentFun_eq_zero_of_le_abs hR hN
    change δ ≤ |s - gridNode R N k|
    have hk_cases : k + 1 ≤ m ∨ m + 2 ≤ k := by omega
    rcases hk_cases with hleft | hright
    · have hcast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hleft
      have hge : δ ≤ s - gridNode R N k := by
        simp only [gridNode, δ] at hm₁ ⊢
        nlinarith
      exact hge.trans (le_abs_self _)
    · have hcast : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hright
      have hge : δ ≤ gridNode R N k - s := by
        simp only [gridNode, Nat.cast_add, Nat.cast_one, δ] at hm₂ ⊢
        nlinarith
      rw [abs_sub_comm]
      exact hge.trans (le_abs_self _)

private lemma abs_sum_le_of_mul_eq_zero {ι : Type*} (S : Finset ι) (g : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → g i * g j = 0)
    (hbdd : ∀ i ∈ S, |g i| ≤ C) :
    |∑ i ∈ S, g i| ≤ C := by
  by_cases hex : ∃ i ∈ S, g i ≠ 0
  · obtain ⟨i₀, hi₀, hgi₀⟩ := hex
    have hsingle : ∑ i ∈ S, g i = g i₀ := by
      refine Finset.sum_eq_single i₀ (fun j hj hji ↦ ?_) (fun hni ↦ absurd hi₀ hni)
      rcases mul_eq_zero.mp (horth i₀ hi₀ j hj hji.symm) with h0 | h0
      · exact absurd h0 hgi₀
      · exact h0
    rw [hsingle]
    exact hbdd i₀ hi₀
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    exact hC

private lemma mod_three_shift_dist {m m' a b r : ℕ} (ha : a ≤ 1) (hb : b ≤ 1)
    (hm : m % 3 = r) (hm' : m' % 3 = r) (hne : m ≠ m') :
    (m + a) + 2 ≤ m' + b ∨ (m' + b) + 2 ≤ m + a := by
  omega

private lemma abs_sum_tentFun_mod_three_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (M r : ℕ) {c : ℕ} (hc : c ≤ 1) (s : ℝ) :
    |∑ m ∈ (Finset.range M).filter (· % 3 = r), tentFun R N (m + c) s| ≤ 1 := by
  refine abs_sum_le_of_mul_eq_zero _ _ zero_le_one (fun m hm m' hm' hne ↦ ?_) (fun m _ ↦ ?_)
  · simp only [Finset.mem_filter] at hm hm'
    exact tentFun_mul_eq_zero_of_dist hR hN (mod_three_shift_dist hc hc hm.2 hm'.2 hne) s
  · exact abs_tentFun_le_one hR hN (m + c) s

private lemma abs_sub_gridNode_mul_tentFun_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (m : ℕ) {c : ℕ} (hc : c ≤ 1) (s : ℝ) :
    |(s - gridNode R N m) * tentFun R N (m + c) s| ≤ 2 * (2 * R / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := 2 * R / (N : ℝ)
  have hδ : 0 < δ := div_pos (by linarith) hNpos
  rcases le_total δ |s - gridNode R N (m + c)| with hfar | hnear
  · rw [tentFun_eq_zero_of_le_abs hR hN hfar, mul_zero, abs_zero]
    linarith
  · have hc_real : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    have hshift : |gridNode R N (m + c) - gridNode R N m| ≤ δ := by
      have hdiff : gridNode R N (m + c) - gridNode R N m = (c : ℝ) * δ := by
        simp only [gridNode, δ, Nat.cast_add]; ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      nlinarith
    have hdist : |s - gridNode R N m| ≤ 2 * δ := by
      calc |s - gridNode R N m|
          = |(s - gridNode R N (m + c)) + (gridNode R N (m + c) - gridNode R N m)| := by ring_nf
        _ ≤ |s - gridNode R N (m + c)| + |gridNode R N (m + c) - gridNode R N m| :=
            abs_add_le _ _
        _ ≤ δ + δ := add_le_add hnear hshift
        _ = 2 * δ := by ring
    rw [abs_mul]
    calc |s - gridNode R N m| * |tentFun R N (m + c) s|
        ≤ (2 * δ) * 1 := mul_le_mul hdist (abs_tentFun_le_one hR hN (m + c) s)
          (abs_nonneg _) (by linarith)
      _ = 2 * δ := mul_one _

private lemma abs_sum_centered_tentFun_mod_three_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (M r : ℕ) {c : ℕ} (hc : c ≤ 1) (s : ℝ) :
    |∑ m ∈ (Finset.range M).filter (· % 3 = r),
      (s - gridNode R N m) * tentFun R N (m + c) s| ≤ 2 * (2 * R / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2δ : 0 ≤ 2 * (2 * R / (N : ℝ)) := by positivity
  refine abs_sum_le_of_mul_eq_zero _ _ h2δ (fun m hm m' hm' hne ↦ ?_) (fun m _ ↦ ?_)
  · simp only [Finset.mem_filter] at hm hm'
    have h0 := tentFun_mul_eq_zero_of_dist hR hN (mod_three_shift_dist hc hc hm.2 hm'.2 hne) s
    calc ((s - gridNode R N m) * tentFun R N (m + c) s) *
            ((s - gridNode R N m') * tentFun R N (m' + c) s)
        = (s - gridNode R N m) * (s - gridNode R N m') *
            (tentFun R N (m + c) s * tentFun R N (m' + c) s) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · exact abs_sub_gridNode_mul_tentFun_le hR hN m hc s

end TentPartition

/-! ### 2. Combinatorial Sum Reductions (Tridiagonal and Residue Modulo 3) -/

section CombinatorialReductions

private lemma tridiagonal_sum_eq {β : Type*} [AddCommMonoid β] (D : ℕ → ℕ → β)
    (hD : ∀ j k : ℕ, (j + 2 ≤ k ∨ k + 2 ≤ j) → D j k = 0) :
    ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), D j k =
      (∑ m ∈ Finset.range (N + 1), D m m) +
        (∑ m ∈ Finset.range N, D m (m + 1)) +
        (∑ m ∈ Finset.range N, D (m + 1) m)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ]
    have hinner : ∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 2), D x k =
        (∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), D x k) +
          ∑ x ∈ Finset.range (N + 1), D x (N + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_range_succ (D x) (N + 1)
    rw [hinner, tridiagonal_sum_eq D hD N]
    rw [Finset.sum_range_succ (fun x ↦ D x (N + 1)) N]
    rw [Finset.sum_range_succ (D (N + 1)) (N + 1)]
    rw [Finset.sum_range_succ (D (N + 1)) N]
    have hzero₁ : ∑ x ∈ Finset.range N, D x (N + 1) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hD x (N + 1) (Or.inl (by grind))
    have hzero₂ : ∑ k ∈ Finset.range N, D (N + 1) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hD (N + 1) k (Or.inr (by grind))
    rw [hzero₁, hzero₂, zero_add, zero_add]
    rw [Finset.sum_range_succ (fun m ↦ D m m) (N + 1)]
    rw [Finset.sum_range_succ (fun m ↦ D m (m + 1)) N]
    rw [Finset.sum_range_succ (fun m ↦ D (m + 1) m) N]
    ac_rfl

private lemma sum_range_mod_three {β : Type*} [AddCommMonoid β] (f : ℕ → β) (M : ℕ) :
    ∑ m ∈ Finset.range M, f m =
      (∑ m ∈ (Finset.range M).filter (· % 3 = 0), f m) +
        (∑ m ∈ (Finset.range M).filter (· % 3 = 1), f m) +
        (∑ m ∈ (Finset.range M).filter (· % 3 = 2), f m) := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · simp [h0]
  · simp [h1]
  · simp [h2]

private lemma sum_mul_sum_eq_diag {ι B : Type*} [NonUnitalSemiring B] (S : Finset ι)
    (F G : ι → B) (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → F i * G j = 0) :
    (∑ i ∈ S, F i) * (∑ j ∈ S, G j) = ∑ i ∈ S, F i * G i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
    (fun hni ↦ absurd hi hni)

end CombinatorialReductions

/-! ### 3. Weighted Multiplicativity of Bounded Zero-Product Preserving Maps -/

section WeightedMultiplicativity

private lemma cfc_tentFun_sum_eq_one {A : Type*} [CStarAlgebra A] {h : A} (hh : IsSelfAdjoint h)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (N + 1), cfc (tentFun (‖h‖ + 1) N k) h = 1 := by
  let R : ℝ := ‖h‖ + 1
  have hR : 0 < R := by positivity
  have hcont : ∀ k ∈ Finset.range (N + 1), ContinuousOn (tentFun R N k) (spectrum ℝ h) :=
    fun k _ ↦ (continuous_tentFun R N k).continuousOn
  rw [← cfc_sum (tentFun R N) h (Finset.range (N + 1)) hcont]
  have heq : (spectrum ℝ h).EqOn (∑ k ∈ Finset.range (N + 1), tentFun R N k) (fun _ : ℝ ↦ 1) := by
    intro s hs
    have hnorm : |s| ≤ ‖h‖ := by
      simpa only [Real.norm_eq_abs] using
        IsometricContinuousFunctionalCalculus.norm_spectrum_le h hs hh
    have hbounds := abs_le.mp hnorm
    rw [Finset.sum_apply]
    exact sum_tentFun_eq_one hR hN (by linarith) (by linarith)
  rw [cfc_congr heq]
  exact cfc_const_one ℝ h hh

private lemma cfc_tentFun_mul_eq_zero {A : Type*} [CStarAlgebra A] {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 1 ≤ N) (h : A) {j k : ℕ} (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) :
    cfc (tentFun R N j) h * cfc (tentFun R N k) h = 0 := by
  rw [← cfc_mul (tentFun R N j) (tentFun R N k) h
    (continuous_tentFun R N j).continuousOn (continuous_tentFun R N k).continuousOn]
  have hzero : (fun s ↦ tentFun R N j s * tentFun R N k s) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext s
    exact tentFun_mul_eq_zero_of_dist hR hN hjk s
  rw [hzero, cfc_const_zero]

private lemma cfc_tentFun_comm_self {A : Type*} [CStarAlgebra A] {h : A} (hh : IsSelfAdjoint h)
    (R : ℝ) (N k : ℕ) :
    h * cfc (tentFun R N k) h = cfc (tentFun R N k) h * h := by
  have hid : cfc (fun s : ℝ ↦ s) h = h := cfc_id' ℝ h hh
  calc h * cfc (tentFun R N k) h
      = cfc (fun s : ℝ ↦ s) h * cfc (tentFun R N k) h := by rw [hid]
    _ = cfc (fun s : ℝ ↦ s * tentFun R N k s) h :=
        (cfc_mul _ _ h continuousOn_id (continuous_tentFun R N k).continuousOn).symm
    _ = cfc (fun s : ℝ ↦ tentFun R N k s * s) h :=
        congrArg (cfc · h) (funext fun s ↦ mul_comm s _)
    _ = cfc (tentFun R N k) h * cfc (fun s : ℝ ↦ s) h :=
        cfc_mul _ _ h (continuous_tentFun R N k).continuousOn continuousOn_id
    _ = cfc (tentFun R N k) h * h := by rw [hid]

private lemma cfc_centered_tentFun_eq {A : Type*} [CStarAlgebra A] {h : A} (hh : IsSelfAdjoint h)
    (R : ℝ) (N m k : ℕ) :
    cfc (fun s : ℝ ↦ (s - gridNode R N m) * tentFun R N k s) h =
      (h - (gridNode R N m : ℂ) • (1 : A)) * cfc (tentFun R N k) h := by
  have hcont₁ : ContinuousOn (fun s : ℝ ↦ s - gridNode R N m) (spectrum ℝ h) := by fun_prop
  have hcont₂ : ContinuousOn (tentFun R N k) (spectrum ℝ h) :=
    (continuous_tentFun R N k).continuousOn
  have hsmul : (gridNode R N m : ℝ) • (1 : A) = (gridNode R N m : ℂ) • (1 : A) := by
    rw [← algebraMap_smul ℂ (gridNode R N m) (1 : A)]
    rfl
  rw [cfc_mul _ _ h hcont₁ hcont₂,
    cfc_sub (f := fun s : ℝ ↦ s) (g := fun _ : ℝ ↦ gridNode R N m) (a := h)
      continuousOn_id continuousOn_const,
    cfc_id' ℝ h hh, cfc_const (gridNode R N m) h hh, Algebra.algebraMap_eq_smul_one, hsmul]

private lemma norm_sum_cfc_tentFun_le {A : Type*} [CStarAlgebra A] (h : A) {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 1 ≤ N) (M r : ℕ) {c : ℕ} (hc : c ≤ 1) :
    ‖∑ m ∈ (Finset.range M).filter (· % 3 = r), cfc (tentFun R N (m + c)) h‖ ≤ 1 := by
  let S := (Finset.range M).filter (· % 3 = r)
  have hcont : ∀ m ∈ S, ContinuousOn (tentFun R N (m + c)) (spectrum ℝ h) :=
    fun m _ ↦ (continuous_tentFun R N (m + c)).continuousOn
  rw [← cfc_sum (fun m ↦ tentFun R N (m + c)) h S hcont]
  refine norm_cfc_le zero_le_one fun s _ ↦ ?_
  rw [Finset.sum_apply, Real.norm_eq_abs]
  exact abs_sum_tentFun_mod_three_le hR hN M r hc s

private lemma norm_sum_centered_cfc_tentFun_le {A : Type*} [CStarAlgebra A] {h : A}
    (hh : IsSelfAdjoint h) {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (M r : ℕ) {c : ℕ} (hc : c ≤ 1) :
    ‖∑ m ∈ (Finset.range M).filter (· % 3 = r),
      (h - (gridNode R N m : ℂ) • (1 : A)) * cfc (tentFun R N (m + c)) h‖ ≤
      2 * (2 * R / (N : ℝ)) := by
  let S := (Finset.range M).filter (· % 3 = r)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2δ : 0 ≤ 2 * (2 * R / (N : ℝ)) := by positivity
  have heq : ∑ m ∈ S, (h - (gridNode R N m : ℂ) • (1 : A)) * cfc (tentFun R N (m + c)) h =
      ∑ m ∈ S, cfc (fun s : ℝ ↦ (s - gridNode R N m) * tentFun R N (m + c) s) h :=
    Finset.sum_congr rfl fun m _ ↦ (cfc_centered_tentFun_eq hh R N m (m + c)).symm
  have hcont : ∀ m ∈ S,
      ContinuousOn (fun s : ℝ ↦ (s - gridNode R N m) * tentFun R N (m + c) s) (spectrum ℝ h) := by
    intro m _
    have hc2 := continuous_tentFun R N (m + c)
    fun_prop
  rw [heq, ← cfc_sum (fun m s ↦ (s - gridNode R N m) * tentFun R N (m + c) s) h S hcont]
  refine norm_cfc_le h2δ fun s _ ↦ ?_
  rw [Finset.sum_apply, Real.norm_eq_abs]
  exact abs_sum_centered_tentFun_mod_three_le hR hN M r hc s

private lemma defect_centered_eq {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalSeminormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (h y u₁ u₂ : A) (c : ℂ) :
    T u₁ * T (h * u₂ * y) - T (h * u₁) * T (u₂ * y) =
      T u₁ * T ((h - c • (1 : A)) * u₂ * y) - T ((h - c • (1 : A)) * u₁) * T (u₂ * y) := by
  have hh : h = (h - c • (1 : A)) + c • (1 : A) := (sub_add_cancel h _).symm
  conv_lhs =>
    rw [hh]
  simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, mul_add, mul_smul_comm]
  abel

private lemma norm_shifted_diag_defect_le {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalSeminormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ p q : A, p * q = 0 → T p * T q = 0)
    {h : A} (hh : IsSelfAdjoint h) (y : A) {N : ℕ} (hN : 1 ≤ N)
    (M : ℕ) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    let R : ℝ := ‖h‖ + 1
    let u : ℕ → A := fun k ↦ cfc (tentFun R N k) h
    ‖∑ m ∈ Finset.range M, (T (u (m + a)) * T (h * u (m + b) * y) -
        T (h * u (m + a)) * T (u (m + b) * y))‖ ≤
      12 * ‖T‖ ^ 2 * ‖y‖ * (2 * (‖h‖ + 1) / (N : ℝ)) := by
  intro R u
  have hR : 0 < R := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let δ : ℝ := 2 * R / (N : ℝ)
  have hδ : 0 ≤ δ := by positivity
  let D : ℕ → B := fun m ↦
    T (u (m + a)) * T (h * u (m + b) * y) - T (h * u (m + a)) * T (u (m + b) * y)
  have hmod_bound : ∀ r : ℕ,
      ‖∑ m ∈ (Finset.range M).filter (· % 3 = r), D m‖ ≤ 4 * ‖T‖ ^ 2 * ‖y‖ * δ := by
    intro r
    let S := (Finset.range M).filter (· % 3 = r)
    let hc_m : ℕ → A := fun m ↦ h - (gridNode R N m : ℂ) • (1 : A)
    have hD_eq : ∑ m ∈ S, D m =
        (∑ m ∈ S, T (u (m + a)) * T (hc_m m * u (m + b) * y)) -
          (∑ m ∈ S, T (hc_m m * u (m + a)) * T (u (m + b) * y)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦
        defect_centered_eq T h y (u (m + a)) (u (m + b)) (gridNode R N m : ℂ)
    have hcomm_hc : ∀ m k : ℕ, hc_m m * u k = u k * hc_m m := by
      intro m k
      have hcomm_u : h * u k = u k * h := cfc_tentFun_comm_self hh R N k
      simp only [hc_m, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm_u]
    have horth₁ : ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' →
        T (u (m + a)) * T (hc_m m' * u (m' + b) * y) = 0 := by
      intro m hm m' hm' hne
      simp only [S, Finset.mem_filter] at hm hm'
      apply hz
      have hu0 : u (m + a) * u (m' + b) = 0 :=
        cfc_tentFun_mul_eq_zero hR hN h (mod_three_shift_dist ha hb hm.2 hm'.2 hne)
      calc u (m + a) * (hc_m m' * u (m' + b) * y)
          = u (m + a) * (u (m' + b) * hc_m m' * y) := by rw [hcomm_hc m' (m' + b)]
        _ = (u (m + a) * u (m' + b)) * (hc_m m' * y) := by simp only [mul_assoc]
        _ = 0 := by rw [hu0, zero_mul]
    have horth₂ : ∀ m ∈ S, ∀ m' ∈ S, m ≠ m' →
        T (hc_m m * u (m + a)) * T (u (m' + b) * y) = 0 := by
      intro m hm m' hm' hne
      simp only [S, Finset.mem_filter] at hm hm'
      apply hz
      have hu0 : u (m + a) * u (m' + b) = 0 :=
        cfc_tentFun_mul_eq_zero hR hN h (mod_three_shift_dist ha hb hm.2 hm'.2 hne)
      calc (hc_m m * u (m + a)) * (u (m' + b) * y)
          = hc_m m * (u (m + a) * u (m' + b)) * y := by simp only [mul_assoc]
        _ = 0 := by rw [hu0, mul_zero, zero_mul]
    let Ua : A := ∑ m ∈ S, u (m + a)
    let Ub : A := ∑ m ∈ S, u (m + b)
    let Va : A := ∑ m ∈ S, hc_m m * u (m + a)
    let Vb : A := ∑ m ∈ S, hc_m m * u (m + b)
    have hfac₁ : ∑ m ∈ S, T (u (m + a)) * T (hc_m m * u (m + b) * y) =
        T Ua * T (Vb * y) := by
      rw [← sum_mul_sum_eq_diag S _ _ horth₁]
      simp only [Ua, Vb, Finset.sum_mul, map_sum]
    have hfac₂ : ∑ m ∈ S, T (hc_m m * u (m + a)) * T (u (m + b) * y) =
        T Va * T (Ub * y) := by
      rw [← sum_mul_sum_eq_diag S _ _ horth₂]
      simp only [Va, Ub, Finset.sum_mul, map_sum]
    have hUa : ‖Ua‖ ≤ 1 := norm_sum_cfc_tentFun_le h hR hN M r ha
    have hUb : ‖Ub‖ ≤ 1 := norm_sum_cfc_tentFun_le h hR hN M r hb
    have hVa : ‖Va‖ ≤ 2 * δ := norm_sum_centered_cfc_tentFun_le hh hR hN M r ha
    have hVb : ‖Vb‖ ≤ 2 * δ := norm_sum_centered_cfc_tentFun_le hh hR hN M r hb
    have hterm₁ : ‖T Ua * T (Vb * y)‖ ≤ 2 * ‖T‖ ^ 2 * ‖y‖ * δ := by
      calc ‖T Ua * T (Vb * y)‖
          ≤ ‖T Ua‖ * ‖T (Vb * y)‖ := norm_mul_le _ _
        _ ≤ (‖T‖ * ‖Ua‖) * (‖T‖ * ‖Vb * y‖) :=
            mul_le_mul (T.le_opNorm Ua) (T.le_opNorm (Vb * y)) (norm_nonneg _) (by positivity)
        _ ≤ (‖T‖ * 1) * (‖T‖ * (‖Vb‖ * ‖y‖)) := by
            gcongr
            exact norm_mul_le Vb y
        _ ≤ (‖T‖ * 1) * (‖T‖ * ((2 * δ) * ‖y‖)) := by gcongr
        _ = 2 * ‖T‖ ^ 2 * ‖y‖ * δ := by ring
    have hterm₂ : ‖T Va * T (Ub * y)‖ ≤ 2 * ‖T‖ ^ 2 * ‖y‖ * δ := by
      calc ‖T Va * T (Ub * y)‖
          ≤ ‖T Va‖ * ‖T (Ub * y)‖ := norm_mul_le _ _
        _ ≤ (‖T‖ * ‖Va‖) * (‖T‖ * ‖Ub * y‖) :=
            mul_le_mul (T.le_opNorm Va) (T.le_opNorm (Ub * y)) (norm_nonneg _) (by positivity)
        _ ≤ (‖T‖ * (2 * δ)) * (‖T‖ * (‖Ub‖ * ‖y‖)) := by
            gcongr
            exact norm_mul_le Ub y
        _ ≤ (‖T‖ * (2 * δ)) * (‖T‖ * (1 * ‖y‖)) := by gcongr
        _ = 2 * ‖T‖ ^ 2 * ‖y‖ * δ := by ring
    rw [hD_eq, hfac₁, hfac₂]
    calc ‖T Ua * T (Vb * y) - T Va * T (Ub * y)‖
        ≤ ‖T Ua * T (Vb * y)‖ + ‖T Va * T (Ub * y)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖T‖ ^ 2 * ‖y‖ * δ + 2 * ‖T‖ ^ 2 * ‖y‖ * δ := add_le_add hterm₁ hterm₂
      _ = 4 * ‖T‖ ^ 2 * ‖y‖ * δ := by ring
  rw [sum_range_mod_three D M]
  calc ‖(∑ m ∈ (Finset.range M).filter (· % 3 = 0), D m) +
          (∑ m ∈ (Finset.range M).filter (· % 3 = 1), D m) +
          (∑ m ∈ (Finset.range M).filter (· % 3 = 2), D m)‖
      ≤ ‖(∑ m ∈ (Finset.range M).filter (· % 3 = 0), D m) +
          (∑ m ∈ (Finset.range M).filter (· % 3 = 1), D m)‖ +
          ‖∑ m ∈ (Finset.range M).filter (· % 3 = 2), D m‖ := norm_add_le _ _
    _ ≤ ‖∑ m ∈ (Finset.range M).filter (· % 3 = 0), D m‖ +
          ‖∑ m ∈ (Finset.range M).filter (· % 3 = 1), D m‖ +
          ‖∑ m ∈ (Finset.range M).filter (· % 3 = 2), D m‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 4 * ‖T‖ ^ 2 * ‖y‖ * δ + 4 * ‖T‖ ^ 2 * ‖y‖ * δ + 4 * ‖T‖ ^ 2 * ‖y‖ * δ :=
        add_le_add (add_le_add (hmod_bound 0) (hmod_bound 1)) (hmod_bound 2)
    _ = 12 * ‖T‖ ^ 2 * ‖y‖ * δ := by ring

private lemma norm_map_one_mul_map_mul_sub_eq_zero_of_isSelfAdjoint
    {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalSeminormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ a b : A, a * b = 0 → T a * T b = 0)
    {h : A} (hh : IsSelfAdjoint h) (y : A) :
    ‖T 1 * T (h * y) - T h * T y‖ = 0 := by
  let R : ℝ := ‖h‖ + 1
  have hR : 0 < R := by positivity
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖T 1 * T (h * y) - T h * T y‖ ≤ 72 * R * ‖T‖ ^ 2 * ‖y‖ / (N : ℝ) := by
    intro N hN
    let u : ℕ → A := fun k ↦ cfc (tentFun R N k) h
    let D : ℕ → ℕ → B := fun j k ↦ T (u j) * T (h * u k * y) - T (h * u j) * T (u k * y)
    have hsum1 : ∑ k ∈ Finset.range (N + 1), u k = 1 := cfc_tentFun_sum_eq_one hh hN
    have hexpand : T 1 * T (h * y) - T h * T y =
        ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), D j k := by
      have h1 : T 1 * T (h * y) =
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            T (u j) * T (h * u k * y) := by
        have hhy : h * y = ∑ k ∈ Finset.range (N + 1), h * u k * y := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
        rw [← hsum1, hhy, map_sum, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      have h2 : T h * T y =
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            T (h * u j) * T (u k * y) := by
        have hTh : T h = ∑ j ∈ Finset.range (N + 1), T (h * u j) := by
          rw [← map_sum, ← Finset.mul_sum, hsum1, mul_one]
        have hTy : T y = ∑ k ∈ Finset.range (N + 1), T (u k * y) := by
          rw [← map_sum, ← Finset.sum_mul, hsum1, one_mul]
        rw [hTh, hTy, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_sub_distrib _ _).symm
    have hD_far : ∀ j k : ℕ, (j + 2 ≤ k ∨ k + 2 ≤ j) → D j k = 0 := by
      intro j k hjk
      have hu0 : u j * u k = 0 := cfc_tentFun_mul_eq_zero hR hN h hjk
      have hz₁ : T (u j) * T (h * u k * y) = 0 := by
        apply hz
        calc u j * (h * u k * y)
            = u j * (u k * h * y) := by rw [cfc_tentFun_comm_self hh R N k]
          _ = (u j * u k) * (h * y) := by simp only [mul_assoc]
          _ = 0 := by rw [hu0, zero_mul]
      have hz₂ : T (h * u j) * T (u k * y) = 0 := by
        apply hz
        calc (h * u j) * (u k * y)
            = h * (u j * u k) * y := by simp only [mul_assoc]
          _ = 0 := by rw [hu0, mul_zero, zero_mul]
      simp only [D, hz₁, hz₂, sub_zero]
    rw [hexpand, tridiagonal_sum_eq D hD_far N]
    have hd00 := norm_shifted_diag_defect_le T hz hh y hN (N + 1) (a := 0) (b := 0)
      (Nat.zero_le 1) (Nat.zero_le 1)
    have hd01 := norm_shifted_diag_defect_le T hz hh y hN N (a := 0) (b := 1)
      (Nat.zero_le 1) le_rfl
    have hd10 := norm_shifted_diag_defect_le T hz hh y hN N (a := 1) (b := 0)
      le_rfl (Nat.zero_le 1)
    simp only [Nat.add_zero] at hd00 hd01 hd10
    calc ‖(∑ m ∈ Finset.range (N + 1), D m m) +
            (∑ m ∈ Finset.range N, D m (m + 1)) +
            (∑ m ∈ Finset.range N, D (m + 1) m)‖
        ≤ ‖(∑ m ∈ Finset.range (N + 1), D m m) +
            (∑ m ∈ Finset.range N, D m (m + 1))‖ +
            ‖∑ m ∈ Finset.range N, D (m + 1) m‖ := norm_add_le _ _
      _ ≤ ‖∑ m ∈ Finset.range (N + 1), D m m‖ +
            ‖∑ m ∈ Finset.range N, D m (m + 1)‖ +
            ‖∑ m ∈ Finset.range N, D (m + 1) m‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 12 * ‖T‖ ^ 2 * ‖y‖ * (2 * R / (N : ℝ)) +
            12 * ‖T‖ ^ 2 * ‖y‖ * (2 * R / (N : ℝ)) +
            12 * ‖T‖ ^ 2 * ‖y‖ * (2 * R / (N : ℝ)) :=
          add_le_add (add_le_add hd00 hd01) hd10
      _ = 72 * R * ‖T‖ ^ 2 * ‖y‖ / (N : ℝ) := by ring
  by_contra hne
  have hpos : 0 < ‖T 1 * T (h * y) - T h * T y‖ :=
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  let K : ℝ := 72 * R * ‖T‖ ^ 2 * ‖y‖
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / ‖T 1 * T (h * y) - T h * T y‖)
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 N₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hgt : K / ‖T 1 * T (h * y) - T h * T y‖ < (N : ℝ) := by
    calc K / ‖T 1 * T (h * y) - T h * T y‖ < (N₀ : ℝ) := hN₀
      _ < (N₀ : ℝ) + 1 := lt_add_one _
      _ = (N : ℝ) := by simp [N]
  have hlt : K / (N : ℝ) < ‖T 1 * T (h * y) - T h * T y‖ := by
    rw [div_lt_iff₀ hNpos]
    have hmul := (div_lt_iff₀ hpos).mp hgt
    linarith
  exact not_lt_of_ge (hbound N hN1) hlt

/-- For any unital complex $C^*$-algebra `A`, any complex seminormed algebra `B` (not assumed
unital), and any continuous $\mathbb{C}$-linear map `T : A →L[ℂ] B` preserving zero products, the
seminorm of `T 1 * T (x * y) - T x * T y` vanishes for all `x y : A`. -/
theorem norm_map_one_mul_map_mul_sub_eq_zero_of_mul_eq_zero
    {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalSeminormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ a b : A, a * b = 0 → T a * T b = 0) (x y : A) :
    ‖T 1 * T (x * y) - T x * T y‖ = 0 := by
  let h₁ : A := (ℜ x : A)
  let h₂ : A := (ℑ x : A)
  have hx : x = h₁ + Complex.I • h₂ := (realPart_add_I_smul_imaginaryPart x).symm
  have hdecomp : T 1 * T (x * y) - T x * T y =
      (T 1 * T (h₁ * y) - T h₁ * T y) +
        Complex.I • (T 1 * T (h₂ * y) - T h₂ * T y) := by
    rw [hx]
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, mul_add, mul_smul_comm, smul_sub]
    abel
  have hn₁ := norm_map_one_mul_map_mul_sub_eq_zero_of_isSelfAdjoint T hz (ℜ x).prop y
  have hn₂ := norm_map_one_mul_map_mul_sub_eq_zero_of_isSelfAdjoint T hz (ℑ x).prop y
  apply le_antisymm _ (norm_nonneg _)
  rw [hdecomp]
  calc ‖(T 1 * T (h₁ * y) - T h₁ * T y) + Complex.I • (T 1 * T (h₂ * y) - T h₂ * T y)‖
      ≤ ‖T 1 * T (h₁ * y) - T h₁ * T y‖ +
          ‖Complex.I • (T 1 * T (h₂ * y) - T h₂ * T y)‖ := norm_add_le _ _
    _ = ‖T 1 * T (h₁ * y) - T h₁ * T y‖ +
          ‖Complex.I‖ * ‖T 1 * T (h₂ * y) - T h₂ * T y‖ := by rw [norm_smul]
    _ = 0 := by rw [hn₁, hn₂, mul_zero, add_zero]

/-- Every continuous $\mathbb{C}$-linear zero-product preserving map `T : A →L[ℂ] B` from a unital
complex $C^*$-algebra `A` into a complex normed algebra `B` satisfies the left-weighted
multiplicativity identity `T 1 * T (x * y) = T x * T y` for all `x y : A`. -/
theorem map_one_mul_map_mul_of_mul_eq_zero
    {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ a b : A, a * b = 0 → T a * T b = 0) (x y : A) :
    T 1 * T (x * y) = T x * T y :=
  sub_eq_zero.mp (norm_eq_zero.mp (norm_map_one_mul_map_mul_sub_eq_zero_of_mul_eq_zero T hz x y))

/-- For any continuous $\mathbb{C}$-linear zero-product preserving map `T : A →L[ℂ] B` from a
unital complex $C^*$-algebra `A` into a complex normed algebra `B`, `T 1` commutes with `T x` for
every `x : A`. -/
theorem map_one_comm_of_mul_eq_zero
    {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ a b : A, a * b = 0 → T a * T b = 0) (x : A) :
    T 1 * T x = T x * T 1 := by
  simpa only [mul_one] using map_one_mul_map_mul_of_mul_eq_zero T hz x 1

/-- Every continuous $\mathbb{C}$-linear zero-product preserving map `T : A →L[ℂ] B` from a unital
complex $C^*$-algebra `A` into a complex normed algebra `B` satisfies the right-weighted
multiplicativity identity `T (x * y) * T 1 = T x * T y` for all `x y : A`. -/
theorem map_mul_mul_map_one_of_mul_eq_zero
    {A : Type*} [CStarAlgebra A]
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : A →L[ℂ] B) (hz : ∀ a b : A, a * b = 0 → T a * T b = 0) (x y : A) :
    T (x * y) * T 1 = T x * T y := by
  rw [← map_one_comm_of_mul_eq_zero T hz (x * y)]
  exact map_one_mul_map_mul_of_mul_eq_zero T hz x y

end WeightedMultiplicativity

/-! ### 4. Jordan Homomorphisms Preserving Zero Products -/

section JordanZeroProduct

variable {A : Type*} [CStarAlgebra A]
  {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

/-- If a continuous $\mathbb{C}$-linear map `J : A →L[ℂ] B` from a unital complex $C^*$-algebra
into a complex normed algebra preserves squares and zero products, then `J 1` acts as a left
identity on the range of `J`. -/
theorem map_one_mul_of_jordan_of_mul_eq_zero
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) (a : A) :
    J 1 * J a = J a := by
  have h1 : J 1 * J 1 = J 1 := by simpa only [one_mul] using (hJ 1).symm
  have hcomm : J a * J 1 = J 1 * J a := (map_one_comm_of_mul_eq_zero J hz a).symm
  have hpol := hJ (1 + a)
  have hlhs : J ((1 + a) * (1 + a)) = (J 1 + J a * J a) + (2 : ℂ) • J a := by
    have hexp : (1 + a) * (1 + a) = 1 + (2 : ℂ) • a + a * a := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, two_smul]
      abel
    rw [hexp, map_add, map_add, map_smul, hJ a]
    abel
  have hrhs : J (1 + a) * J (1 + a) = (J 1 + J a * J a) + (2 : ℂ) • (J 1 * J a) := by
    rw [map_add, add_mul, mul_add, mul_add, h1, hcomm, two_smul]
    abel
  rw [hlhs, hrhs] at hpol
  have htwo : (2 : ℂ) • J a = (2 : ℂ) • (J 1 * J a) := add_left_cancel hpol
  have hhalf := congrArg ((2 : ℂ)⁻¹ • ·) htwo
  simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul] using hhalf.symm

/-- If a continuous $\mathbb{C}$-linear map `J : A →L[ℂ] B` from a unital complex $C^*$-algebra
into a complex normed algebra preserves squares and zero products, then `J 1` acts as a right
identity on the range of `J`. -/
theorem mul_map_one_of_jordan_of_mul_eq_zero
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) (a : A) :
    J a * J 1 = J a := by
  rw [← map_one_comm_of_mul_eq_zero J hz a]
  exact map_one_mul_of_jordan_of_mul_eq_zero J hJ hz a

/-- Every continuous $\mathbb{C}$-linear Jordan homomorphism (`∀ a, J (a * a) = J a * J a`) from a
unital complex $C^*$-algebra `A` into a complex normed algebra `B` that preserves zero products is
multiplicative (`J (x * y) = J x * J y`). -/
theorem map_mul_of_jordan_of_mul_eq_zero
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) (x y : A) :
    J (x * y) = J x * J y := by
  rw [← map_one_mul_of_jordan_of_mul_eq_zero J hJ hz (x * y)]
  exact map_one_mul_map_mul_of_mul_eq_zero J hz x y

/-- Bundled non-unital $\mathbb{C}$-algebra homomorphism `A →ₙₐ[ℂ] B` associated to a continuous
$\mathbb{C}$-linear map `J : A →L[ℂ] B` preserving both squares and zero products on a unital
complex $C^*$-algebra `A`. -/
def toNonUnitalAlgHomOfJordanZeroProd
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) : A →ₙₐ[ℂ] B where
  toFun := J
  map_zero' := map_zero J
  map_add' := map_add J
  map_smul' := map_smul J
  map_mul' := map_mul_of_jordan_of_mul_eq_zero J hJ hz

/-- Definitional unfolding of `CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd`. -/
theorem toNonUnitalAlgHomOfJordanZeroProd_def
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) (x : A) :
    toNonUnitalAlgHomOfJordanZeroProd J hJ hz x = J x := rfl

@[simp, grind =]
theorem toNonUnitalAlgHomOfJordanZeroProd_apply
    (J : A →L[ℂ] B) (hJ : ∀ a : A, J (a * a) = J a * J a)
    (hz : ∀ a b : A, a * b = 0 → J a * J b = 0) (x : A) :
    toNonUnitalAlgHomOfJordanZeroProd J hJ hz x = J x := rfl

end JordanZeroProduct

/-! ### 5. Sharpness Counterexamples on $M_2(\mathbb{C})$ -/

section MatrixSharpness

open scoped Matrix.Norms.L2Operator

/-- Sharpness of the Jordan hypothesis on `Matrix (Fin 2) (Fin 2) ℂ`: the bounded
$\mathbb{C}$-linear scaling operator
`T := (2 : ℂ) • ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)` preserves zero products and
satisfies `T 1 * T (X * Y) = T X * T Y` for all `X Y`, yet fails `T (1 * 1) = T 1 * T 1`. -/
theorem two_smul_id_matrix_fin2_sharpness :
    let T : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
      (2 : ℂ) • ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y = 0 → T X * T Y = 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, T 1 * T (X * Y) = T X * T Y) ∧
      T (1 * 1) ≠ T 1 * T 1 := by
  dsimp only
  let T : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℂ) • ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  have hz : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y = 0 → T X * T Y = 0 := by
    intro X Y hXY
    simp [T, hXY]
  refine ⟨hz, map_one_mul_map_mul_of_mul_eq_zero T hz, ?_⟩
  intro hsq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hsq
  simp at h00

/-- Matrix transposition `M ↦ Mᵀ` on `Matrix n n ℂ` bundled as a continuous $\mathbb{C}$-linear
map. -/
noncomputable def matrixTransposeCLM (n : Type*) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap
  cont := continuous_id.matrix_transpose

/-- Definitional unfolding of `CStarAlgebra.matrixTransposeCLM`. -/
theorem matrixTransposeCLM_def (n : Type*) (M : Matrix n n ℂ) :
    matrixTransposeCLM n M = Mᵀ := rfl

@[simp, grind =]
theorem matrixTransposeCLM_apply {n : Type*} (M : Matrix n n ℂ) :
    matrixTransposeCLM n M = Mᵀ := rfl

/-- Matrix transposition `CStarAlgebra.matrixTransposeCLM` fixes the identity matrix. -/
theorem matrixTransposeCLM_one (n : Type*) [DecidableEq n] :
    matrixTransposeCLM n 1 = 1 :=
  Matrix.transpose_one

/-- Matrix transposition `CStarAlgebra.matrixTransposeCLM` is a Jordan homomorphism: it preserves
squares of all matrices `M : Matrix n n ℂ`. -/
theorem matrixTransposeCLM_map_sq {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    matrixTransposeCLM n (M * M) = matrixTransposeCLM n M * matrixTransposeCLM n M :=
  Matrix.transpose_mul M M

/-- Sharpness of zero-product preservation on `Matrix (Fin 2) (Fin 2) ℂ`: the bounded unital Jordan
homomorphism `CStarAlgebra.matrixTransposeCLM (Fin 2)` fails to preserve zero products. -/
theorem not_mul_eq_zero_matrixTransposeCLM_fin2 :
    ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X * Y = 0 → matrixTransposeCLM (Fin 2) X * matrixTransposeCLM (Fin 2) Y = 0 := by
  intro hz
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hXY : X * Y = 0 := by simp [X, Y]
  have hT := hz X Y hXY
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hT
  simp [X, Y, Matrix.transpose_single] at h01

/-- Sharpness of zero-product preservation on `Matrix (Fin 2) (Fin 2) ℂ`: the bounded unital Jordan
homomorphism `CStarAlgebra.matrixTransposeCLM (Fin 2)` is not multiplicative. -/
theorem not_map_mul_matrixTransposeCLM_fin2 :
    ¬ ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      matrixTransposeCLM (Fin 2) (X * Y) =
        matrixTransposeCLM (Fin 2) X * matrixTransposeCLM (Fin 2) Y := by
  intro hmul
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
  have hXY : X * Y = 0 := by simp [X, Y]
  have hT := hmul X Y
  rw [hXY, map_zero] at hT
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hT.symm
  simp [X, Y, Matrix.transpose_single] at h01

end MatrixSharpness

end CStarAlgebra
