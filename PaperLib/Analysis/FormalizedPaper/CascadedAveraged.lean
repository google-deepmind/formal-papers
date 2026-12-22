module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Data.Finset.Sort

/-!
# Heterogeneous Cascades of Linear and Firmly Nonexpansive Operators

Stability, Lipschitz constants, Combettes–Pesquet subset-sum expansion, slice-norm bounds, and
relaxed $\alpha$-averagedness criteria for heterogeneous cascades of the form
$S_m = Q_m \circ U_m \circ \cdots \circ Q_1 \circ U_1$, where each linear map
$U_n : \mathcal{H}_{n-1} \to \mathcal{H}_n$ is bounded and each nonlinear activation
$Q_n : \mathcal{H}_n \to \mathcal{H}_n$ is firmly nonexpansive on a real inner product space.

## Main declarations

- **Linear slices and cascade composition**: `linSlice`, `linSlice_def_zero`, `linSlice_def_succ`,
  `linSlice_self`, `linSlice_step`, `linSlice_succ`, `linSlice_comp`, `norm_linSlice_le_prod`,
  `cascadedLayer`, `cascadedLayer_zero`, `cascadedLayer_succ`.
- **Recursive Lipschitz complexity parameter $\theta_m$**: `cascadeRecTheta`,
  `cascadeRecTheta_zero`, `cascadeRecTheta_succ`, `cascadeRecTheta_nonneg`,
  `cascadeRecTheta_congr`, `cascadeRecTheta_mono`, `cascadeTheta`, `cascadeTheta_def`,
  `cascadeTheta_zero`, `cascadeTheta_succ`, `cascadeTheta_nonneg`, `cascadeThetaWith`,
  `cascadeThetaWith_id`.
- **Combettes–Pesquet subset-sum formula & upper/lower bounds**: `cascadeChainProd`,
  `cascadeTheta_eq_sum_powerset`, `cascadeTheta_eq_norm_add_sum_card`,
  `norm_linSlice_le_cascadeTheta_div`, `cascadeTheta_div_le_prod_norm`.
- **Lipschitz stability & $\alpha$-averagedness**: `lipschitzWith_cascadedLayer`,
  `norm_cascadedLayer_sub_le`, `CascadedRelaxedAveraged`, `cascadedRelaxedAveraged_of_norm_le`,
  `isAveraged_cascadedLayer_of_norm_le`, `lipschitzWith_one_cascadedLayer_of_norm_le`.
- **Concrete nontrivial witnesses**: `reluScalar_isFirmlyNonexpansive`,
  `cascadedLayer_scalar_averaged_witness`, `cascadedLayer_fin2_tighter_than_prod_witness`,
  `cascadedLayer_sharpness_two_smul_id`.

## References

* Emilie Chouzenoux, Cecile Della Valle, Jean-Christophe Pesquet, *Stability Bounds for the
  Unfolded Forward-Backward Algorithm*, arXiv:2412.17888 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace NNReal

section SliceCalculus

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℝ (H n)]

/-- Linear composite slice $U_j \circ \cdots \circ U_{i+1} : \mathcal{H}_i \to \mathcal{H}_j$
defined for a chain of bounded linear operators $U_k : \mathcal{H}_k \to \mathcal{H}_{k+1}$
(returning the identity when $i = j$ and $0$ when $j < i$). -/
noncomputable def linSlice (U : ∀ n, H n →L[ℝ] H (n + 1)) (i : ℕ) : (j : ℕ) → H i →L[ℝ] H j
  | 0 => if h : i = 0 then h ▸ ContinuousLinearMap.id ℝ (H 0) else 0
  | j + 1 =>
      if h : i = j + 1 then h ▸ ContinuousLinearMap.id ℝ (H (j + 1))
      else (U j).comp (linSlice U i j)

/-- Definitional equation for `linSlice` at $j = 0$. -/
theorem linSlice_def_zero (U : ∀ n, H n →L[ℝ] H (n + 1)) (i : ℕ) :
    linSlice U i 0 = if h : i = 0 then h ▸ ContinuousLinearMap.id ℝ (H 0) else 0 := rfl

/-- Definitional equation for `linSlice` at $j + 1$. -/
theorem linSlice_def_succ (U : ∀ n, H n →L[ℝ] H (n + 1)) (i j : ℕ) :
    linSlice U i (j + 1) =
      if h : i = j + 1 then h ▸ ContinuousLinearMap.id ℝ (H (j + 1))
      else (U j).comp (linSlice U i j) := rfl

/-- On equal indices $i = j$, `linSlice` reduces to the identity operator. -/
@[simp, grind =]
theorem linSlice_self (U : ∀ n, H n →L[ℝ] H (n + 1)) (i : ℕ) :
    linSlice U i i = ContinuousLinearMap.id ℝ (H i) := by
  cases i with
  | zero => simp [linSlice_def_zero]
  | succ k => simp [linSlice_def_succ]

/-- Extending a slice `linSlice U i j` by one layer on the left whenever $i \le j$. -/
theorem linSlice_succ (U : ∀ n, H n →L[ℝ] H (n + 1)) {i j : ℕ} (hij : i ≤ j) :
    linSlice U i (j + 1) = (U j).comp (linSlice U i j) := by
  rw [linSlice_def_succ]
  split_ifs with h
  · omega
  · rfl

/-- A single-step slice `linSlice U i (i + 1)` equals `U i`. -/
@[simp, grind =]
theorem linSlice_step (U : ∀ n, H n →L[ℝ] H (n + 1)) (i : ℕ) :
    linSlice U i (i + 1) = U i := by
  rw [linSlice_succ U (le_refl i), linSlice_self, ContinuousLinearMap.comp_id]

/-- Multiplicativity of linear slices: `linSlice U j k ∘ linSlice U i j = linSlice U i k`
for all $i \le j \le k$. -/
theorem linSlice_comp (U : ∀ n, H n →L[ℝ] H (n + 1)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (linSlice U j k).comp (linSlice U i j) = linSlice U i k := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    have hi : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hj.le)
    subst hi; subst hj; simp
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [linSlice_self, ContinuousLinearMap.id_comp]
    · have hjk' : j ≤ k := Nat.lt_succ_iff.mp hlt
      rw [linSlice_succ U hjk', linSlice_succ U (hij.trans hjk'), ContinuousLinearMap.comp_assoc,
        ih hjk']

/-- Submultiplicative upper bound on the operator norm of a linear slice $U_j \circ \cdots \circ
U_{i+1}$ in terms of the product $\prod_{k=i}^{j-1} \|U_k\|$. -/
theorem norm_linSlice_le_prod (U : ∀ n, H n →L[ℝ] H (n + 1)) {i j : ℕ} (hij : i ≤ j) :
    ‖linSlice U i j‖ ≤ ∏ k ∈ Finset.Ico i j, ‖U k‖ := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi; simp [ContinuousLinearMap.norm_id_le]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [linSlice_self, Finset.Ico_self, Finset.prod_empty]
      exact ContinuousLinearMap.norm_id_le
    · have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      rw [linSlice_succ U hij', Finset.prod_Ico_succ_top hij', mul_comm]
      exact (ContinuousLinearMap.opNorm_comp_le (U j) (linSlice U i j)).trans
        (mul_le_mul_of_nonneg_left (ih hij') (norm_nonneg (U j)))

end SliceCalculus

section CascadeRecurrence

/-- Generic dynamic-programming recurrence $\theta_0 = 1$,
$\theta_n = \sum_{i=0}^{n-1} \theta_i \, r(i, n)$ driven by a two-index array $r : \mathbb{N} \to
\mathbb{N} \to \mathbb{R}$. -/
def cascadeRecTheta (r : ℕ → ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ i : Fin (n + 1), cascadeRecTheta r i.val * r i.val (n + 1)
  decreasing_by exact i.isLt

/-- Definitional unfolding of `cascadeRecTheta` at `0`. -/
@[simp, grind =]
theorem cascadeRecTheta_zero (r : ℕ → ℕ → ℝ) : cascadeRecTheta r 0 = 1 := by
  rw [cascadeRecTheta]

/-- Definitional unfolding of `cascadeRecTheta` at `n + 1`. -/
@[simp, grind =]
theorem cascadeRecTheta_succ (r : ℕ → ℕ → ℝ) (n : ℕ) :
    cascadeRecTheta r (n + 1) = ∑ i ∈ Finset.range (n + 1), cascadeRecTheta r i * r i (n + 1) := by
  rw [cascadeRecTheta]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ cascadeRecTheta r i * r i (n + 1)) (n + 1)

/-- Nonnegativity of `cascadeRecTheta r n` whenever active table entries $r(i, j)$ ($i < j \le m$)
are nonnegative. -/
theorem cascadeRecTheta_nonneg {r : ℕ → ℕ → ℝ} {m : ℕ}
    (hr : ∀ i j, i < j → j ≤ m → 0 ≤ r i j) :
    ∀ n ≤ m, 0 ≤ cascadeRecTheta r n := by
  intro n hnm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [cascadeRecTheta_succ]
      refine Finset.sum_nonneg fun i hi ↦ mul_nonneg
        (ih i (Finset.mem_range.mp hi) (le_trans (Finset.mem_range.mp hi).le hnm))
        (hr i (k + 1) (Finset.mem_range.mp hi) hnm)

/-- Congruence of `cascadeRecTheta` under table equality on active indices $i < j \le m$. -/
theorem cascadeRecTheta_congr {r₁ r₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ i j, i < j → j ≤ m → r₁ i j = r₂ i j) :
    ∀ n ≤ m, cascadeRecTheta r₁ n = cascadeRecTheta r₂ n := by
  intro n hnm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [cascadeRecTheta_succ, cascadeRecTheta_succ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [ih i hik (hik.le.trans hnm), h i (k + 1) hik hnm]

/-- Monotonicity of `cascadeRecTheta` under pointwise dominance $0 \le r_1(i, j) \le r_2(i, j)$
on active indices $i < j \le m$. -/
theorem cascadeRecTheta_mono {r₁ r₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (hr₁ : ∀ i j, i < j → j ≤ m → 0 ≤ r₁ i j)
    (hle : ∀ i j, i < j → j ≤ m → r₁ i j ≤ r₂ i j) :
    ∀ n ≤ m, cascadeRecTheta r₁ n ≤ cascadeRecTheta r₂ n := by
  intro n hnm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [cascadeRecTheta_succ, cascadeRecTheta_succ]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have hnonneg := cascadeRecTheta_nonneg hr₁ i (hik.le.trans hnm)
      exact mul_le_mul (ih i hik (hik.le.trans hnm)) (hle i (k + 1) hik hnm)
        (hr₁ i (k + 1) hik hnm) (hnonneg.trans (ih i hik (hik.le.trans hnm)))

end CascadeRecurrence

section CascadeOperators

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℝ (H n)]

/-- Combettes–Pesquet complexity coefficient $\theta_n$ associated with a chain of bounded linear
maps $U_k : \mathcal{H}_k \to \mathcal{H}_{k+1}$, defined recursively by $\theta_0 = 1$ and
$\theta_n = \sum_{i=0}^{n-1} \theta_i \|U_n \circ \cdots \circ U_{i+1}\|$. -/
noncomputable def cascadeTheta (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) : ℝ :=
  cascadeRecTheta (fun i j ↦ ‖linSlice U i j‖) n

/-- Definitional equality for `cascadeTheta`. -/
theorem cascadeTheta_def (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) :
    cascadeTheta U n = cascadeRecTheta (fun i j ↦ ‖linSlice U i j‖) n := rfl

@[simp, grind =]
theorem cascadeTheta_zero (U : ∀ n, H n →L[ℝ] H (n + 1)) : cascadeTheta U 0 = 1 :=
  cascadeRecTheta_zero _

@[simp, grind =]
theorem cascadeTheta_succ (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) :
    cascadeTheta U (n + 1) =
      ∑ i ∈ Finset.range (n + 1), cascadeTheta U i * ‖linSlice U i (n + 1)‖ :=
  cascadeRecTheta_succ _ n

/-- `cascadeTheta U n` is always nonnegative. -/
theorem cascadeTheta_nonneg (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) : 0 ≤ cascadeTheta U n :=
  cascadeRecTheta_nonneg (m := n) (fun _ _ _ _ ↦ norm_nonneg _) n (le_refl n)

/-- Trailing-weighted complexity coefficient $\sum_{i=0}^{n-1} \theta_i \|V \circ U_n \circ \cdots
\circ U_{i+1}\|$ for an arbitrary bounded linear map $V : \mathcal{H}_n \to G$. -/
noncomputable def cascadeThetaWith {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) (V : H n →L[ℝ] G) : ℝ :=
  ∑ i ∈ Finset.range n, cascadeTheta U i * ‖V.comp (linSlice U i n)‖

/-- Definitional unfolding of `cascadeThetaWith`. -/
theorem cascadeThetaWith_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) (V : H n →L[ℝ] G) :
    cascadeThetaWith U n V = ∑ i ∈ Finset.range n, cascadeTheta U i * ‖V.comp (linSlice U i n)‖ :=
  rfl

/-- For $n \ge 1$ and $V = \mathrm{id}$, `cascadeThetaWith U n id = cascadeTheta U n`. -/
@[simp, grind =]
theorem cascadeThetaWith_id (U : ∀ n, H n →L[ℝ] H (n + 1)) {n : ℕ} (hn : 1 ≤ n) :
    cascadeThetaWith U n (ContinuousLinearMap.id ℝ (H n)) = cascadeTheta U n := by
  cases n with
  | zero => omega
  | succ k => simp [cascadeThetaWith_def]

/-- Trailing composition identity: extending $V$ by $U_n$ shifts `cascadeThetaWith` to level
$n + 1$. -/
theorem cascadeThetaWith_comp_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (n : ℕ) (V : H (n + 1) →L[ℝ] G) :
    cascadeThetaWith U n (V.comp (U n)) + cascadeTheta U n * ‖V.comp (U n)‖ =
      cascadeThetaWith U (n + 1) V := by
  rw [cascadeThetaWith_def, cascadeThetaWith_def, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_range.mp hi).le
    rw [ContinuousLinearMap.comp_assoc, ← linSlice_succ U hin]
  · rw [linSlice_step]

/-- Product of operator norms of slices along an ordered list of cut points
$a < j_1 < \cdots < j_k < b$. -/
noncomputable def cascadeChainProd (U : ∀ n, H n →L[ℝ] H (n + 1)) (a b : ℕ) : List ℕ → ℝ
  | [] => ‖linSlice U a b‖
  | j :: js => ‖linSlice U a j‖ * cascadeChainProd U j b js

/-- Definitional equation for `cascadeChainProd` on the empty cut list. -/
@[simp, grind =]
theorem cascadeChainProd_nil (U : ∀ n, H n →L[ℝ] H (n + 1)) (a b : ℕ) :
    cascadeChainProd U a b [] = ‖linSlice U a b‖ := rfl

/-- Definitional equation for `cascadeChainProd` on a nonempty cut list. -/
@[simp, grind =]
theorem cascadeChainProd_cons (U : ∀ n, H n →L[ℝ] H (n + 1)) (a b j : ℕ) (js : List ℕ) :
    cascadeChainProd U a b (j :: js) = ‖linSlice U a j‖ * cascadeChainProd U j b js := rfl

private lemma cascadeChainProd_append_singleton (U : ∀ n, H n →L[ℝ] H (n + 1)) (a b i : ℕ)
    (l : List ℕ) :
    cascadeChainProd U a b (l ++ [i]) = cascadeChainProd U a i l * ‖linSlice U i b‖ := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih x, mul_assoc]

private lemma sort_insert_max {J : Finset ℕ} {i : ℕ} (hmax : ∀ j ∈ J, j < i) :
    (insert i J).sort (· ≤ ·) = J.sort (· ≤ ·) ++ [i] := by
  have hiJ : i ∉ J := fun h ↦ (hmax i h).false
  have hsorted : (J.sort (· ≤ ·) ++ [i]).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨J.pairwise_sort (· ≤ ·), List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmax x ((Finset.mem_sort (· ≤ ·)).mp hx)).le
  have hperm1 : List.Perm ((insert i J).sort (· ≤ ·)) (i :: J.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Finset.sort_eq, ← Finset.cons_eq_insert i J hiJ, Finset.cons_val]
    exact congrArg (i ::ₘ ·) (Finset.sort_eq J (· ≤ ·)).symm
  have hperm : List.Perm ((insert i J).sort (· ≤ ·)) (J.sort (· ≤ ·) ++ [i]) :=
    hperm1.trans (List.perm_append_singleton i _).symm
  exact hperm.eq_of_pairwise' ((insert i J).pairwise_sort (· ≤ ·)) hsorted

/-- **Combettes–Pesquet subset-sum expansion** (Combettes–Pesquet 2019, Lemma 3.3):
for every $m \ge 1$, the recursive complexity coefficient $\theta_m$ equals the sum over all
cut-point subsets $J \subseteq \{1, \dots, m - 1\}$ of the sliced norm product along $J$. -/
theorem cascadeTheta_eq_sum_powerset (U : ∀ n, H n →L[ℝ] H (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    cascadeTheta U m =
      ∑ J ∈ (Finset.Ico 1 m).powerset, cascadeChainProd U 0 m (J.sort (· ≤ ·)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | k
    · omega
    · rw [cascadeTheta_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
      simp only [cascadeTheta_zero, one_mul]
      have hsplit : (Finset.Ico 1 (k + 1)).powerset =
          insert ∅ ((Finset.Ico 1 (k + 1)).biUnion fun i ↦
            ((Finset.Ico 1 i).powerset).image (insert i)) := by
        ext J
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_Ico]
        constructor
        · intro hJ
          by_cases hne : J.Nonempty
          · right
            refine ⟨J.max' hne, ⟨?_, ?_⟩, J.erase (J.max' hne), fun x hx ↦ ?_, ?_⟩
            · exact (Finset.mem_Ico.mp (hJ (Finset.max'_mem J hne))).1
            · exact (Finset.mem_Ico.mp (hJ (Finset.max'_mem J hne))).2
            · rw [Finset.mem_Ico]
              have hx' := Finset.mem_Ico.mp (hJ (Finset.mem_of_mem_erase hx))
              refine ⟨hx'.1, lt_of_le_of_ne (Finset.le_max' J x (Finset.mem_of_mem_erase hx)) ?_⟩
              exact (Finset.mem_erase.mp hx).1
            · exact Finset.insert_erase (Finset.max'_mem J hne)
          · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
        · rintro (rfl | ⟨i, ⟨hi1, hik⟩, K, hK, rfl⟩)
          · exact Finset.empty_subset _
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxK
            · exact Finset.mem_Ico.mpr ⟨hi1, hik⟩
            · have hx' := Finset.mem_Ico.mp (hK hxK)
              exact Finset.mem_Ico.mpr ⟨hx'.1, hx'.2.trans hik⟩
      have hnotmem : (∅ : Finset ℕ) ∉ (Finset.Ico 1 (k + 1)).biUnion fun i ↦
          ((Finset.Ico 1 i).powerset).image (insert i) := by
        simp only [Finset.mem_biUnion, Finset.mem_image, not_exists, not_and]
        intro i _ K _ hins
        exact (Finset.insert_nonempty i K).ne_empty hins
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (k + 1)) : Set ℕ) fun i ↦
          ((Finset.Ico 1 i).powerset).image (insert i) := by
        intro i hi j hj hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro S hSi hSj
        rw [Finset.mem_image] at hSi hSj
        obtain ⟨K₁, hK₁, rfl⟩ := hSi
        obtain ⟨K₂, hK₂, hEq⟩ := hSj
        rw [Finset.mem_powerset] at hK₁ hK₂
        have hi_mem : i ∈ insert j K₂ := hEq ▸ Finset.mem_insert_self i K₁
        have hj_mem : j ∈ insert i K₁ := hEq.symm ▸ Finset.mem_insert_self j K₂
        rcases Finset.mem_insert.mp hi_mem with rfl | hiK₂
        · exact hij rfl
        rcases Finset.mem_insert.mp hj_mem with rfl | hjK₁
        · exact hij rfl
        have hij1 : i < j := (Finset.mem_Ico.mp (hK₂ hiK₂)).2
        have hji1 : j < i := (Finset.mem_Ico.mp (hK₁ hjK₁)).2
        omega
      rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_biUnion hdisj]
      simp only [Finset.sort_empty, cascadeChainProd_nil]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Ico.mp hi
      have hinj : ∀ K ∈ (Finset.Ico 1 i).powerset, ∀ L ∈ (Finset.Ico 1 i).powerset,
          insert i K = insert i L → K = L := by
        intro K hK L hL hEq
        rw [Finset.mem_powerset] at hK hL
        have hiK : i ∉ K := fun h ↦ (Finset.mem_Ico.mp (hK h)).2.false
        have hiL : i ∉ L := fun h ↦ (Finset.mem_Ico.mp (hL h)).2.false
        simpa [hiK, hiL] using congrArg (Finset.erase · i) hEq
      rw [Finset.sum_image hinj, ih i hi_mem.2 hi_mem.1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hmaxK : ∀ j ∈ K, j < i := fun j hj ↦
        (Finset.mem_Ico.mp (Finset.mem_powerset.mp hK hj)).2
      rw [sort_insert_max hmaxK, cascadeChainProd_append_singleton]

/-- Explicit size-stratified form of `cascadeTheta_eq_sum_powerset` matching
$\theta_m = \|U_{0,m}\| + \sum_{k=1}^{m-1} \sum_{\substack{J \subseteq \{1,\dots,m-1\} \\
|J|=k}} \prod \cdots$. -/
theorem cascadeTheta_eq_norm_add_sum_card (U : ∀ n, H n →L[ℝ] H (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    cascadeTheta U m = ‖linSlice U 0 m‖ +
      ∑ k ∈ Finset.Ico 1 m, ∑ J ∈ (Finset.Ico 1 m).powerset.filter (fun s ↦ s.card = k),
        cascadeChainProd U 0 m (J.sort (· ≤ ·)) := by
  rw [cascadeTheta_eq_sum_powerset U hm]
  have hpart : (Finset.Ico 1 m).powerset = insert ∅
      ((Finset.Ico 1 m).powerset.filter (fun s ↦ 1 ≤ s.card)) := by
    ext J
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro hJ
      by_cases h0 : J = ∅
      · left; exact h0
      · right; exact ⟨hJ, Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp h0)⟩
    · rintro (rfl | ⟨hJ, _⟩)
      · exact Finset.empty_subset _
      · exact hJ
  have hnot : (∅ : Finset ℕ) ∉ (Finset.Ico 1 m).powerset.filter (fun s ↦ 1 ≤ s.card) := by
    simp
  conv_lhs => rw [hpart, Finset.sum_insert hnot]
  simp only [Finset.sort_empty, cascadeChainProd_nil]
  congr 1
  have hcard : (Finset.Ico 1 m).powerset.filter (fun s ↦ 1 ≤ s.card) =
      (Finset.Ico 1 m).biUnion fun k ↦
        (Finset.Ico 1 m).powerset.filter (fun s ↦ s.card = k) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨hJ, hc⟩
      refine ⟨J.card, ⟨hc, ?_⟩, hJ, rfl⟩
      calc J.card ≤ (Finset.Ico 1 m).card := Finset.card_le_card hJ
        _ = m - 1 := by simp
        _ < m := Nat.sub_lt hm zero_lt_one
    · rintro ⟨k, ⟨hk1, _⟩, hJ, rfl⟩
      exact ⟨hJ, hk1⟩
  have hdisj : (Finset.Ico 1 m : Set ℕ).PairwiseDisjoint fun k ↦
      (Finset.Ico 1 m).powerset.filter (fun s ↦ s.card = k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  rw [hcard, Finset.sum_biUnion hdisj]

private lemma one_add_sum_pow_two_sub_one (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) + ∑ i ∈ Finset.Ico 1 n, (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k' + 1)]
      have ih' := ih (by omega)
      rw [← add_assoc, ih', Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
      ring

/-- **Combettes–Pesquet (2020) lower bound**: $\|U_m \circ \cdots \circ U_1\| \le
\theta_m / 2^{m-1}$ for every $m \ge 1$. -/
theorem norm_linSlice_le_cascadeTheta_div (U : ∀ n, H n →L[ℝ] H (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    ‖linSlice U 0 m‖ ≤ cascadeTheta U m / (2 : ℝ) ^ (m - 1) := by
  rw [le_div_iff₀ (by positivity)]
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ k =>
      rw [cascadeTheta_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
      simp only [cascadeTheta_zero, one_mul]
      have hterm : ∀ i ∈ Finset.Ico 1 (k + 1),
          (2 : ℝ) ^ (i - 1) * ‖linSlice U 0 (k + 1)‖ ≤
            cascadeTheta U i * ‖linSlice U i (k + 1)‖ := by
        intro i hi
        have him := Finset.mem_Ico.mp hi
        have hcomp := linSlice_comp U (i := 0) (j := i) (k := k + 1) (Nat.zero_le i) him.2.le
        have hnorm : ‖linSlice U 0 (k + 1)‖ ≤ ‖linSlice U i (k + 1)‖ * ‖linSlice U 0 i‖ := by
          rw [← hcomp]
          exact ContinuousLinearMap.opNorm_comp_le _ _
        have hih := ih i him.2 him.1
        calc (2 : ℝ) ^ (i - 1) * ‖linSlice U 0 (k + 1)‖
            ≤ (2 : ℝ) ^ (i - 1) * (‖linSlice U i (k + 1)‖ * ‖linSlice U 0 i‖) :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (‖linSlice U 0 i‖ * (2 : ℝ) ^ (i - 1)) * ‖linSlice U i (k + 1)‖ := by ring
          _ ≤ cascadeTheta U i * ‖linSlice U i (k + 1)‖ :=
              mul_le_mul_of_nonneg_right hih (norm_nonneg _)
      calc ‖linSlice U 0 (k + 1)‖ * (2 : ℝ) ^ ((k + 1) - 1)
          = (1 + ∑ i ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ (i - 1)) * ‖linSlice U 0 (k + 1)‖ := by
            rw [one_add_sum_pow_two_sub_one (k + 1) (Nat.succ_pos k), mul_comm]
        _ = ‖linSlice U 0 (k + 1)‖ +
              ∑ i ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ (i - 1) * ‖linSlice U 0 (k + 1)‖ := by
            rw [add_mul, one_mul, Finset.sum_mul]
        _ ≤ ‖linSlice U 0 (k + 1)‖ +
              ∑ i ∈ Finset.Ico 1 (k + 1), cascadeTheta U i * ‖linSlice U i (k + 1)‖ :=
            add_le_add le_rfl (Finset.sum_le_sum hterm)

/-- **Combettes–Pesquet (2020) upper bound**: $\theta_m / 2^{m-1} \le \prod_{k=0}^{m-1} \|U_k\|$
for every $m \ge 1$. -/
theorem cascadeTheta_div_le_prod_norm (U : ∀ n, H n →L[ℝ] H (n + 1)) {m : ℕ} (hm : 1 ≤ m) :
    cascadeTheta U m / (2 : ℝ) ^ (m - 1) ≤ ∏ k ∈ Finset.range m, ‖U k‖ := by
  rw [div_le_iff₀ (by positivity)]
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ k =>
      rw [cascadeTheta_succ, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
      simp only [cascadeTheta_zero, one_mul]
      have hhead : ‖linSlice U 0 (k + 1)‖ ≤ ∏ j ∈ Finset.range (k + 1), ‖U j‖ := by
        simpa [Nat.Ico_zero_eq_range] using norm_linSlice_le_prod U (Nat.zero_le (k + 1))
      have hterm : ∀ i ∈ Finset.Ico 1 (k + 1),
          cascadeTheta U i * ‖linSlice U i (k + 1)‖ ≤
            (2 : ℝ) ^ (i - 1) * ∏ j ∈ Finset.range (k + 1), ‖U j‖ := by
        intro i hi
        have him := Finset.mem_Ico.mp hi
        have hsplit : (∏ j ∈ Finset.range i, ‖U j‖) * (∏ j ∈ Finset.Ico i (k + 1), ‖U j‖) =
            ∏ j ∈ Finset.range (k + 1), ‖U j‖ := by
          rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
          exact Finset.prod_Ico_consecutive (fun j ↦ ‖U j‖) (Nat.zero_le i) him.2.le
        have hih := ih i him.2 him.1
        have hslice := norm_linSlice_le_prod U him.2.le
        calc cascadeTheta U i * ‖linSlice U i (k + 1)‖
            ≤ ((∏ j ∈ Finset.range i, ‖U j‖) * (2 : ℝ) ^ (i - 1)) *
                (∏ j ∈ Finset.Ico i (k + 1), ‖U j‖) :=
              mul_le_mul hih hslice (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (i - 1) *
                ((∏ j ∈ Finset.range i, ‖U j‖) * (∏ j ∈ Finset.Ico i (k + 1), ‖U j‖)) := by ring
          _ = (2 : ℝ) ^ (i - 1) * ∏ j ∈ Finset.range (k + 1), ‖U j‖ := by rw [hsplit]
      calc ‖linSlice U 0 (k + 1)‖ +
              ∑ i ∈ Finset.Ico 1 (k + 1), cascadeTheta U i * ‖linSlice U i (k + 1)‖
          ≤ (∏ j ∈ Finset.range (k + 1), ‖U j‖) +
              ∑ i ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ (i - 1) * ∏ j ∈ Finset.range (k + 1), ‖U j‖ :=
            add_le_add hhead (Finset.sum_le_sum hterm)
        _ = (1 + ∑ i ∈ Finset.Ico 1 (k + 1), (2 : ℝ) ^ (i - 1)) *
              ∏ j ∈ Finset.range (k + 1), ‖U j‖ := by
            rw [add_mul, one_mul, Finset.sum_mul]
        _ = (∏ j ∈ Finset.range (k + 1), ‖U j‖) * (2 : ℝ) ^ ((k + 1) - 1) := by
            rw [one_add_sum_pow_two_sub_one (k + 1) (Nat.succ_pos k), mul_comm]

end CascadeOperators

section CascadeComposition

universe u
variable {H : ℕ → Type u} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]

/-- Cascaded nonlinear network $S_n = Q_n \circ U_n \circ \cdots \circ Q_1 \circ U_1 :
\mathcal{H}_0 \to \mathcal{H}_n$, where layer index $k \in \{0, \dots, n-1\}$ applies $Q_k \circ
U_k$. -/
def cascadedLayer (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) :
    (n : ℕ) → H 0 → H n
  | 0, x => x
  | n + 1, x => Q n (U n (cascadedLayer U Q n x))

/-- Definitional unfolding of `cascadedLayer` at `0`. -/
@[simp, grind =]
theorem cascadedLayer_zero (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1))
    (x : H 0) : cascadedLayer U Q 0 x = x := rfl

/-- Definitional unfolding of `cascadedLayer` at `n + 1`. -/
@[simp, grind =]
theorem cascadedLayer_succ (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1))
    (n : ℕ) (x : H 0) :
    cascadedLayer U Q (n + 1) x = Q n (U n (cascadedLayer U Q n x)) := rfl

private lemma norm_cascadedLayer_sub_of_approx {n : ℕ}
    {U : ∀ k, H k →L[ℝ] H (k + 1)} {Q : ∀ k, H (k + 1) → H (k + 1)}
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (V : H n →L[ℝ] G) (x y : H 0)
    (happrox : ‖(2 : ℝ) ^ n • (V (cascadedLayer U Q n x) - V (cascadedLayer U Q n y)) -
        (V.comp (linSlice U 0 n)) (x - y)‖ ≤
      (cascadeThetaWith U n V - ‖V.comp (linSlice U 0 n)‖ + ‖V‖ * cascadeTheta U n) * ‖x - y‖) :
    ‖(2 : ℝ) ^ n • (V (cascadedLayer U Q n x) - V (cascadedLayer U Q n y))‖ ≤
      (cascadeThetaWith U n V + ‖V‖ * cascadeTheta U n) * ‖x - y‖ := by
  have htri := norm_le_norm_sub_add
    ((2 : ℝ) ^ n • (V (cascadedLayer U Q n x) - V (cascadedLayer U Q n y)))
    ((V.comp (linSlice U 0 n)) (x - y))
  have hlin := (V.comp (linSlice U 0 n)).le_opNorm (x - y)
  linarith

private theorem norm_pow_two_smul_sub_linSlice_le {m : ℕ}
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1))
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ m →
      ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (V : H n →L[ℝ] G) (x y : H 0),
        ‖(2 : ℝ) ^ n • (V (cascadedLayer U Q n x) - V (cascadedLayer U Q n y)) -
            (V.comp (linSlice U 0 n)) (x - y)‖ ≤
          (cascadeThetaWith U n V - ‖V.comp (linSlice U 0 n)‖ +
            ‖V‖ * cascadeTheta U n) * ‖x - y‖ := by
  intro n hn1 hnm
  induction n with
  | zero => omega
  | succ k ih =>
    intro G _ _ V x y
    rcases eq_or_lt_of_le hn1 with hk0 | hlt
    · have hk : k = 0 := by omega
      subst hk
      have hN := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hQ 0 hnm)
      have hN_le : ‖((2 : ℝ) • Q 0 (U 0 x) - U 0 x) - ((2 : ℝ) • Q 0 (U 0 y) - U 0 y)‖ ≤
          ‖U 0 x - U 0 y‖ := by
        simpa [dist_eq_norm] using hN.dist_le_mul (U 0 x) (U 0 y)
      have hid : (2 : ℝ) ^ 1 • (V (cascadedLayer U Q 1 x) - V (cascadedLayer U Q 1 y)) -
            (V.comp (linSlice U 0 1)) (x - y) =
          V (((2 : ℝ) • Q 0 (U 0 x) - U 0 x) - ((2 : ℝ) • Q 0 (U 0 y) - U 0 y)) := by
        simp [linSlice_step, pow_one, two_smul]
        abel
      have hθ : cascadeThetaWith U 1 V - ‖V.comp (linSlice U 0 1)‖ + ‖V‖ * cascadeTheta U 1 =
          ‖V‖ * ‖U 0‖ := by
        simp [cascadeThetaWith_def, linSlice_step]
      rw [hid, hθ]
      calc ‖V (((2 : ℝ) • Q 0 (U 0 x) - U 0 x) - ((2 : ℝ) • Q 0 (U 0 y) - U 0 y))‖
          ≤ ‖V‖ * ‖((2 : ℝ) • Q 0 (U 0 x) - U 0 x) - ((2 : ℝ) • Q 0 (U 0 y) - U 0 y)‖ :=
            V.le_opNorm _
        _ ≤ ‖V‖ * ‖U 0 x - U 0 y‖ := mul_le_mul_of_nonneg_left hN_le (norm_nonneg V)
        _ = ‖V‖ * ‖U 0 (x - y)‖ := by rw [← map_sub]
        _ ≤ ‖V‖ * (‖U 0‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left ((U 0).le_opNorm (x - y)) (norm_nonneg V)
        _ = ‖V‖ * ‖U 0‖ * ‖x - y‖ := by ring
    · have hk1 : 1 ≤ k := Nat.lt_succ_iff.mp hlt
      have hkm : k ≤ m := Nat.le_of_succ_le hnm
      have hN := isFirmlyNonexpansive_iff_lipschitzWith_two_smul_sub_id.mp (hQ k hnm)
      set sx := cascadedLayer U Q k x
      set sy := cascadedLayer U Q k y
      set N : H (k + 1) → H (k + 1) := fun z ↦ (2 : ℝ) • Q k z - z
      have hN_le : ‖N (U k sx) - N (U k sy)‖ ≤ ‖U k sx - U k sy‖ := by
        simpa [N, dist_eq_norm] using hN.dist_le_mul (U k sx) (U k sy)
      have hsplit : (2 : ℝ) ^ (k + 1) • (V (cascadedLayer U Q (k + 1) x) -
            V (cascadedLayer U Q (k + 1) y)) - (V.comp (linSlice U 0 (k + 1))) (x - y) =
          ((2 : ℝ) ^ k • ((V.comp (U k)) sx - (V.comp (U k)) sy) -
            ((V.comp (U k)).comp (linSlice U 0 k)) (x - y)) +
          (2 : ℝ) ^ k • V (N (U k sx) - N (U k sy)) := by
        simp only [cascadedLayer_succ, ContinuousLinearMap.comp_apply, map_sub,
          linSlice_succ U (Nat.zero_le k), sx, sy, N]
        rw [pow_succ', mul_smul]
        simp only [two_smul, map_add, smul_add, smul_sub]
        abel
      have hih1 := ih hk1 hkm (G := G) (V.comp (U k)) x y
      have hih2 := norm_cascadedLayer_sub_of_approx (U k) x y
        (ih hk1 hkm (G := H (k + 1)) (U k) x y)
      have hθ1 : cascadeThetaWith U k (V.comp (U k)) -
            ‖(V.comp (U k)).comp (linSlice U 0 k)‖ + ‖V.comp (U k)‖ * cascadeTheta U k =
          cascadeThetaWith U (k + 1) V - ‖V.comp (linSlice U 0 (k + 1))‖ := by
        rw [ContinuousLinearMap.comp_assoc, ← linSlice_succ U (Nat.zero_le k),
          ← cascadeThetaWith_comp_right U k V]
        ring
      have hθ2 : cascadeThetaWith U k (U k) + ‖U k‖ * cascadeTheta U k =
          cascadeTheta U (k + 1) := by
        have hcomp := cascadeThetaWith_comp_right U k (ContinuousLinearMap.id ℝ (H (k + 1)))
        simpa [cascadeThetaWith_id U (Nat.succ_pos k), mul_comm] using hcomp
      have hterm2 : ‖(2 : ℝ) ^ k • V (N (U k sx) - N (U k sy))‖ ≤
          (‖V‖ * cascadeTheta U (k + 1)) * ‖x - y‖ := by
        calc ‖(2 : ℝ) ^ k • V (N (U k sx) - N (U k sy))‖
            = (2 : ℝ) ^ k * ‖V (N (U k sx) - N (U k sy))‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          _ ≤ (2 : ℝ) ^ k * (‖V‖ * ‖N (U k sx) - N (U k sy)‖) :=
              mul_le_mul_of_nonneg_left (V.le_opNorm _) (by positivity)
          _ ≤ (2 : ℝ) ^ k * (‖V‖ * ‖U k sx - U k sy‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le (norm_nonneg V))
                (by positivity)
          _ = ‖V‖ * ‖(2 : ℝ) ^ k • (U k sx - U k sy)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
          _ ≤ ‖V‖ * ((cascadeThetaWith U k (U k) + ‖U k‖ * cascadeTheta U k) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left hih2 (norm_nonneg V)
          _ = (‖V‖ * cascadeTheta U (k + 1)) * ‖x - y‖ := by rw [hθ2]; ring
      rw [hsplit]
      calc ‖((2 : ℝ) ^ k • ((V.comp (U k)) sx - (V.comp (U k)) sy) -
              ((V.comp (U k)).comp (linSlice U 0 k)) (x - y)) +
            (2 : ℝ) ^ k • V (N (U k sx) - N (U k sy))‖
          ≤ ‖(2 : ℝ) ^ k • ((V.comp (U k)) sx - (V.comp (U k)) sy) -
              ((V.comp (U k)).comp (linSlice U 0 k)) (x - y)‖ +
            ‖(2 : ℝ) ^ k • V (N (U k sx) - N (U k sy))‖ := norm_add_le _ _
        _ ≤ (cascadeThetaWith U (k + 1) V - ‖V.comp (linSlice U 0 (k + 1))‖) * ‖x - y‖ +
              (‖V‖ * cascadeTheta U (k + 1)) * ‖x - y‖ := by
            rw [← hθ1]
            exact add_le_add hih1 hterm2
        _ = (cascadeThetaWith U (k + 1) V - ‖V.comp (linSlice U 0 (k + 1))‖ +
              ‖V‖ * cascadeTheta U (k + 1)) * ‖x - y‖ := by ring

/-- Residual approximation bound for the linear part of a firmly nonexpansive cascade
(Combettes–Pesquet 2020, proof of Theorem 4.2): for every $m \ge 1$,
$\|2^m(S_m x - S_m y) - U_{0,m}(x - y)\| \le (2\theta_m - \|U_{0,m}\|) \|x - y\|$. -/
theorem norm_pow_two_smul_cascadedLayer_sub_linSlice_le
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (x y : H 0) :
    ‖(2 : ℝ) ^ m • (cascadedLayer U Q m x - cascadedLayer U Q m y) - linSlice U 0 m (x - y)‖ ≤
      (2 * cascadeTheta U m - ‖linSlice U 0 m‖) * ‖x - y‖ := by
  have h := norm_pow_two_smul_sub_linSlice_le U Q hQ m hm (le_refl m)
    (G := H m) (ContinuousLinearMap.id ℝ (H m)) x y
  simp only [ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.id_comp,
    cascadeThetaWith_id U hm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hid : ‖ContinuousLinearMap.id ℝ (H m)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hθ := cascadeTheta_nonneg U m
  nlinarith

/-- **Lipschitz norm bound for cascaded firmly nonexpansive operators**
(Combettes–Pesquet 2019, Proposition 3.6(iii)): for $m \ge 1$,
$\|S_m x - S_m y\| \le (\theta_m / 2^{m-1}) \|x - y\|$. -/
theorem norm_cascadedLayer_sub_le
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (x y : H 0) :
    ‖cascadedLayer U Q m x - cascadedLayer U Q m y‖ ≤
      (cascadeTheta U m / (2 : ℝ) ^ (m - 1)) * ‖x - y‖ := by
  have h1 := norm_pow_two_smul_cascadedLayer_sub_linSlice_le U Q hm hQ x y
  have htri := norm_le_norm_sub_add
    ((2 : ℝ) ^ m • (cascadedLayer U Q m x - cascadedLayer U Q m y)) (linSlice U 0 m (x - y))
  have hlin := (linSlice U 0 m).le_opNorm (x - y)
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rw [Nat.add_sub_cancel, pow_succ']
  have hscaled : 2 * ((2 : ℝ) ^ (m - 1) * ‖cascadedLayer U Q m x - cascadedLayer U Q m y‖) ≤
      2 * (cascadeTheta U m * ‖x - y‖) := by
    have hnorm : ‖(2 : ℝ) ^ m • (cascadedLayer U Q m x - cascadedLayer U Q m y)‖ =
        2 * ((2 : ℝ) ^ (m - 1) * ‖cascadedLayer U Q m x - cascadedLayer U Q m y‖) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hpow, mul_assoc]
    linarith
  have hdiv := le_of_mul_le_mul_left hscaled two_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- `LipschitzWith` formulation of `norm_cascadedLayer_sub_le` with constant
`Real.toNNReal (cascadeTheta U m / 2 ^ (m - 1))`. -/
theorem lipschitzWith_cascadedLayer
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) :
    LipschitzWith (Real.toNNReal (cascadeTheta U m / (2 : ℝ) ^ (m - 1)))
      (cascadedLayer U Q m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hnonneg : 0 ≤ cascadeTheta U m / (2 : ℝ) ^ (m - 1) :=
    div_nonneg (cascadeTheta_nonneg U m) (by positivity)
  rw [Real.coe_toNNReal _ hnonneg, dist_eq_norm, dist_eq_norm]
  exact norm_cascadedLayer_sub_le U Q hm hQ x y

/-- Generalized $\alpha$-averagedness on $\alpha \in [1/2, 1]$ (including nonexpansiveness at the
endpoint $\alpha = 1$), defined as $S(x) = (1 - \alpha) x + \alpha N(x)$ for a $1$-Lipschitz map
$N : E \to E$. -/
def CascadedRelaxedAveraged {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (S : E → E) : Prop :=
  α ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, S x = (1 - α) • x + α • N x

/-- Definitional unfolding of `CascadedRelaxedAveraged`. -/
theorem cascadedRelaxedAveraged_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (S : E → E) :
    CascadedRelaxedAveraged α S = (α ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, S x = (1 - α) • x + α • N x) := rfl

/-- Logical equivalence characterizing `CascadedRelaxedAveraged`. -/
@[simp, grind =]
theorem cascadedRelaxedAveraged_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {S : E → E} :
    CascadedRelaxedAveraged α S ↔ α ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      ∃ N : E → E, LipschitzWith 1 N ∧ ∀ x : E, S x = (1 - α) • x + α • N x := Iff.rfl

/-- For $\alpha \in [1/2, 1)$, `CascadedRelaxedAveraged α S` implies `IsAveraged α S`. -/
theorem CascadedRelaxedAveraged.isAveraged {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} {S : E → E} (hS : CascadedRelaxedAveraged α S)
    (hα : α < 1) : IsAveraged α S :=
  ⟨⟨lt_of_lt_of_le (by norm_num) hS.1.1, hα⟩, hS.2⟩

/-- At every $\alpha \in [1/2, 1]$ (and in particular at the endpoint $\alpha = 1$),
`CascadedRelaxedAveraged α S` implies $1$-Lipschitz continuity (nonexpansiveness) of $S$. -/
theorem CascadedRelaxedAveraged.lipschitzWith_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} {S : E → E} (hS : CascadedRelaxedAveraged α S) :
    LipschitzWith 1 S := by
  obtain ⟨⟨hlo, hhi⟩, N, hN, hrep⟩ := hS
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hrep x, hrep y]
  have h1m : 0 ≤ 1 - α := sub_nonneg.mpr hhi
  have hα0 : 0 ≤ α := le_trans (by norm_num) hlo
  have hNxy : ‖N x - N y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hN.dist_le_mul x y
  calc ‖((1 - α) • x + α • N x) - ((1 - α) • y + α • N y)‖
      = ‖(1 - α) • (x - y) + α • (N x - N y)‖ := by congr 1; module
    _ ≤ ‖(1 - α) • (x - y)‖ + ‖α • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - α) * ‖x - y‖ + α * ‖N x - N y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hα0]
    _ ≤ (1 - α) * ‖x - y‖ + α * ‖x - y‖ := by gcongr
    _ = ‖x - y‖ := by ring

/-- **Combettes–Pesquet (2020) Theorem 4.2 criterion for relaxed $\alpha$-averagedness**:
given an isometric identification $e : \mathcal{H}_m \simeq_{\mathrm{li}} \mathcal{H}_0$ and
$\alpha \in [1/2, 1]$, if
$$\|e \circ U_{0,m} - 2^m(1-\alpha)\mathrm{id}\| - \|U_{0,m}\| + 2\theta_m \le 2^m \alpha,$$
then $e \circ S_m$ satisfies `CascadedRelaxedAveraged α`. -/
theorem cascadedRelaxedAveraged_of_norm_le
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (e : H m ≃ₗᵢ[ℝ] H 0) {α : ℝ}
    (hα : α ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hcond : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
        ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (H 0)‖ -
        ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m * α) :
    CascadedRelaxedAveraged α (fun x ↦ e (cascadedLayer U Q m x)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα.1
  have hc_pos : 0 < (2 : ℝ) ^ m * α := mul_pos (by positivity) hα_pos
  set L : H 0 →L[ℝ] H 0 :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
      ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (H 0)
  let N : H 0 → H 0 := fun x ↦
    ((2 : ℝ) ^ m * α)⁻¹ • ((2 : ℝ) ^ m • e (cascadedLayer U Q m x) - ((2 : ℝ) ^ m * (1 - α)) • x)
  refine ⟨hα, N, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have hrem : ‖(2 : ℝ) ^ m • (e (cascadedLayer U Q m x) - e (cascadedLayer U Q m y)) -
          e (linSlice U 0 m (x - y))‖ ≤
        (2 * cascadeTheta U m - ‖linSlice U 0 m‖) * ‖x - y‖ := by
      have hid : (2 : ℝ) ^ m • (e (cascadedLayer U Q m x) - e (cascadedLayer U Q m y)) -
            e (linSlice U 0 m (x - y)) =
          e ((2 : ℝ) ^ m • (cascadedLayer U Q m x - cascadedLayer U Q m y) -
            linSlice U 0 m (x - y)) := by
        simp [map_sub, map_smul]
      rw [hid, e.norm_map]
      exact norm_pow_two_smul_cascadedLayer_sub_linSlice_le U Q hm hQ x y
    have hNx : N x - N y = ((2 : ℝ) ^ m * α)⁻¹ •
        (((2 : ℝ) ^ m • (e (cascadedLayer U Q m x) - e (cascadedLayer U Q m y)) -
          e (linSlice U 0 m (x - y))) + L (x - y)) := by
      dsimp only [N, L]
      have he_apply : ∀ z : H m, e.toContinuousLinearEquiv.toContinuousLinearMap z = e z :=
        fun _ ↦ rfl
      simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_id',
        id_eq, he_apply]
      module
    rw [hNx, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le)]
    calc ((2 : ℝ) ^ m * α)⁻¹ * ‖((2 : ℝ) ^ m • (e (cascadedLayer U Q m x) -
            e (cascadedLayer U Q m y)) - e (linSlice U 0 m (x - y))) + L (x - y)‖
        ≤ ((2 : ℝ) ^ m * α)⁻¹ * (‖(2 : ℝ) ^ m • (e (cascadedLayer U Q m x) -
              e (cascadedLayer U Q m y)) - e (linSlice U 0 m (x - y))‖ + ‖L (x - y)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 hc_pos.le)
      _ ≤ ((2 : ℝ) ^ m * α)⁻¹ * ((2 * cascadeTheta U m - ‖linSlice U 0 m‖) * ‖x - y‖ +
            ‖L‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hrem (L.le_opNorm (x - y))) (inv_nonneg.2 hc_pos.le)
      _ = ((‖L‖ - ‖linSlice U 0 m‖ + 2 * cascadeTheta U m) / ((2 : ℝ) ^ m * α)) * ‖x - y‖ := by
          ring
      _ ≤ 1 * ‖x - y‖ := by
          gcongr
          rwa [div_le_one hc_pos]
      _ = ‖x - y‖ := one_mul _
  · dsimp only [N]
    rw [smul_smul]
    have hcoef : α * ((2 : ℝ) ^ m * α)⁻¹ = ((2 : ℝ) ^ m)⁻¹ := by
      field_simp [hα_pos.ne']
    have hmul_inv : ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (1 - α)) = 1 - α := by
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    rw [hcoef, smul_sub, smul_smul, smul_smul,
      inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0), one_smul, hmul_inv]
    module

/-- Specialization of `cascadedRelaxedAveraged_of_norm_le` to $\alpha \in [1/2, 1)$, yielding
`IsAveraged α`. -/
theorem isAveraged_cascadedLayer_of_norm_le
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (e : H m ≃ₗᵢ[ℝ] H 0) {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hcond : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
        ((2 : ℝ) ^ m * (1 - α)) • ContinuousLinearMap.id ℝ (H 0)‖ -
        ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m * α) :
    IsAveraged α (fun x ↦ e (cascadedLayer U Q m x)) :=
  (cascadedRelaxedAveraged_of_norm_le U Q hm hQ e ⟨hα.1, hα.2.le⟩ hcond).isAveraged hα.2

/-- At $\alpha = 1$, the condition $\|U_{0,m}\| - \|U_{0,m}\| + 2\theta_m \le 2^m$ (i.e.
$\theta_m / 2^{m-1} \le 1$) gives nonexpansiveness of the cascade. -/
theorem lipschitzWith_one_cascadedLayer_of_norm_le
    (U : ∀ n, H n →L[ℝ] H (n + 1)) (Q : ∀ n, H (n + 1) → H (n + 1)) {m : ℕ} (hm : 1 ≤ m)
    (hQ : ∀ k < m, IsFirmlyNonexpansive (Q k)) (e : H m ≃ₗᵢ[ℝ] H 0)
    (hcond : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m)‖ -
        ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m) :
    LipschitzWith 1 (fun x ↦ e (cascadedLayer U Q m x)) := by
  have h := cascadedRelaxedAveraged_of_norm_le U Q hm hQ e ⟨by norm_num, le_rfl⟩
  have h' : ‖e.toContinuousLinearEquiv.toContinuousLinearMap.comp (linSlice U 0 m) -
      ((2 : ℝ) ^ m * (1 - (1 : ℝ))) • ContinuousLinearMap.id ℝ (H 0)‖ -
      ‖linSlice U 0 m‖ + 2 * cascadeTheta U m ≤ (2 : ℝ) ^ m * 1 := by
    simpa only [sub_self, mul_zero, zero_smul, sub_zero, mul_one] using hcond
  exact (h h').lipschitzWith_one

end CascadeComposition

section Witnesses

/-- Scalar ReLU activation $x \mapsto \max(0, x)$ is firmly nonexpansive on $\mathbb{R}$. -/
theorem reluScalar_isFirmlyNonexpansive : IsFirmlyNonexpansive (fun x : ℝ ↦ max 0 x) := by
  intro x y
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [hx, hy]
  · simp [hx, hy]; nlinarith
  · simp [hx, hy]; nlinarith
  · simp [hx, hy]

/-- Positive non-vacuity witness: a 2-layer scalar ReLU–identity cascade on $\mathbb{R}$
satisfies `cascadeTheta U 2 = 2`, the Combettes–Pesquet $(3/4)$-averagedness inequality holds with
equality $3 \le 3$, and the cascade is `IsAveraged (3 / 4)`. -/
theorem cascadedLayer_scalar_averaged_witness :
    let H : ℕ → Type := fun _ ↦ ℝ
    let U : ∀ n, H n →L[ℝ] H (n + 1) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let Q : ∀ n, H (n + 1) → H (n + 1) := fun _ x ↦ max 0 x
    cascadeTheta U 2 = 2 ∧
      IsAveraged (3 / 4 : ℝ) (cascadedLayer U Q 2) ∧
      LipschitzWith 1 (cascadedLayer U Q 2) := by
  intro H U Q
  have hQ : ∀ k < 2, IsFirmlyNonexpansive (Q k) := fun _ _ ↦ reluScalar_isFirmlyNonexpansive
  have hU01 : linSlice U 0 1 = ContinuousLinearMap.id ℝ ℝ := linSlice_step U 0
  have hU12 : linSlice U 1 2 = ContinuousLinearMap.id ℝ ℝ := linSlice_step U 1
  have hU02 : linSlice U 0 2 = ContinuousLinearMap.id ℝ ℝ := by
    rw [linSlice_succ U (Nat.zero_le 1), hU01, ContinuousLinearMap.comp_id]
  have hθ1 : cascadeTheta U 1 = 1 := by
    rw [cascadeTheta_succ, Finset.sum_range_one, cascadeTheta_zero, one_mul, hU01,
      ContinuousLinearMap.norm_id]
  have hθ2 : cascadeTheta U 2 = 2 := by
    rw [cascadeTheta_succ, Finset.sum_range_succ, Finset.sum_range_one, cascadeTheta_zero,
      one_mul, hθ1, one_mul, hU02, hU12, ContinuousLinearMap.norm_id]
    norm_num
  have hcond : ‖(LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (linSlice U 0 2) - ((2 : ℝ) ^ 2 * (1 - (3 / 4 : ℝ))) • ContinuousLinearMap.id ℝ ℝ‖ -
      ‖linSlice U 0 2‖ + 2 * cascadeTheta U 2 ≤ (2 : ℝ) ^ 2 * (3 / 4 : ℝ) := by
    have hrefl : (LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ ℝ := by
      ext; rfl
    rw [hθ2, hU02, hrefl, ContinuousLinearMap.id_comp]
    have hcoeff : ((2 : ℝ) ^ 2 * (1 - (3 / 4 : ℝ))) = 1 := by norm_num
    rw [hcoeff, one_smul, sub_self, norm_zero, ContinuousLinearMap.norm_id]
    norm_num
  have havg := isAveraged_cascadedLayer_of_norm_le U Q (by norm_num : 1 ≤ 2) hQ
    (LinearIsometryEquiv.refl ℝ ℝ) ⟨by norm_num, by norm_num⟩ hcond
  exact ⟨hθ2, havg, havg.lipschitzWith_one⟩

/-- Separation witness on $\mathbb{R}^2$: orthogonal coordinate projections $P_1, P_2$ have
$\|P_1\| = \|P_2\| = 1$ and $P_2 \circ P_1 = 0$, so the Combettes–Pesquet bound gives
$\theta_2 / 2 = 1/2 < 1 = \|P_2\| \cdot \|P_1\|$. -/
theorem cascadedLayer_fin2_tighter_than_prod_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let P1 : E →L[ℝ] E :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single 0 (1 : ℝ))
    let P2 : E →L[ℝ] E :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single 1 (1 : ℝ))
    let U : ℕ → E →L[ℝ] E := fun n ↦ if n = 0 then P1 else P2
    cascadeTheta U 2 / (2 : ℝ) ^ (2 - 1) < ∏ k ∈ Finset.range 2, ‖U k‖ := by
  intro E P1 P2 U
  have hsingle0 : ‖EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hsingle1 : ‖EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hnorm_P1 : ‖P1‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · change ‖x 0 • EuclideanSpace.single 0 (1 : ℝ)‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_smul, hsingle0, mul_one]
      exact PiLp.norm_apply_le x 0
    · have h1 := P1.le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
      have hv : P1 (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
        change (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ) 0) •
          EuclideanSpace.single 0 (1 : ℝ) = EuclideanSpace.single 0 (1 : ℝ)
        simp [EuclideanSpace.single]
      rw [hv, hsingle0, mul_one] at h1
      exact h1
  have hnorm_P2 : ‖P2‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
    · change ‖x 1 • EuclideanSpace.single 1 (1 : ℝ)‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_smul, hsingle1, mul_one]
      exact PiLp.norm_apply_le x 1
    · have h1 := P2.le_opNorm (EuclideanSpace.single 1 (1 : ℝ))
      have hv : P2 (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by
        change (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ) 1) •
          EuclideanSpace.single 1 (1 : ℝ) = EuclideanSpace.single 1 (1 : ℝ)
        simp [EuclideanSpace.single]
      rw [hv, hsingle1, mul_one] at h1
      exact h1
  have hcomp0 : linSlice U 0 2 = 0 := by
    rw [linSlice_succ U (Nat.zero_le 1), linSlice_step]
    ext x
    change (P2 (P1 x)).ofLp _ = 0
    have hP1x : (P1 x) 1 = 0 := by
      change (x 0 • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ)) 1 = 0
      simp [EuclideanSpace.single]
    have hP2P1 : P2 (P1 x) = 0 := by
      change ((P1 x) 1) • EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ) = 0
      rw [hP1x, zero_smul]
    rw [hP2P1]
    rfl
  have hU0 : U 0 = P1 := rfl
  have hU1 : U 1 = P2 := rfl
  rw [cascadeTheta_succ, Finset.sum_range_succ, Finset.sum_range_one, cascadeTheta_succ,
    Finset.sum_range_one, cascadeTheta_zero, one_mul, linSlice_step, linSlice_step, hcomp0,
    norm_zero, Finset.prod_range_succ, Finset.prod_range_one, hU0, hU1, hnorm_P1, hnorm_P2]
  norm_num

/-- Sharpness witness: dropping firm nonexpansiveness of $Q_0$ invalidates the bound $\theta_1 =
\|U_0\|$: taking $U_0 = \mathrm{id}$ and $Q_0(x) = 2x$ on $\mathbb{R}$ gives $\neg
\mathrm{IsFirmlyNonexpansive}(Q_0)$ and $\|Q_0(U_0(1)) - Q_0(U_0(0))\| = 2 > 1 = \theta_1 |1 - 0|$.
-/
theorem cascadedLayer_sharpness_two_smul_id :
    let H : ℕ → Type := fun _ ↦ ℝ
    let U : ∀ n, H n →L[ℝ] H (n + 1) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let Q : ∀ n, H (n + 1) → H (n + 1) := fun _ x ↦ (2 : ℝ) * x
    ¬ IsFirmlyNonexpansive (Q 0) ∧
      (cascadeTheta U 1 / (2 : ℝ) ^ (1 - 1)) * ‖(1 : ℝ) - 0‖ <
        ‖cascadedLayer U Q 1 1 - cascadedLayer U Q 1 0‖ := by
  intro H U Q
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h01 := h 1 0
    simp only [Q, sub_zero, mul_one, mul_zero, norm_one, one_pow] at h01
    norm_num at h01
  · rw [cascadeTheta_succ, Finset.sum_range_one, cascadeTheta_zero, one_mul, linSlice_step]
    change (‖ContinuousLinearMap.id ℝ ℝ‖ / (2 : ℝ) ^ (1 - 1)) * ‖(1 : ℝ) - 0‖ <
      ‖(2 : ℝ) * (1 : ℝ) - (2 : ℝ) * (0 : ℝ)‖
    rw [ContinuousLinearMap.norm_id]
    norm_num

end Witnesses

end
