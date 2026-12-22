module

public import PaperLib.Probability.EmpiricalProcess.Chaining
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maurey Sparsification, Empirical Covering Numbers, and Discrete Dudley Entropy Bounds

Dimension-free Hilbert-space Maurey empirical sparsification on finite grids, sample-restricted
empirical $L^\infty$ and vector $L^2(\hat{P}_x)$ covering numbers over general finite sample
index types $\kappa$ and seminormed spaces $E$, logarithmic covering-number bounds for
$\ell_1$-hulls via Maurey sparsification and Hoeffding's inequality, discrete dyadic Dudley entropy
sum bounds for empirical Rademacher complexity, and sharpness results.

## Main declarations

- `ProbabilityTheory.maureyGrid`, `ProbabilityTheory.maureyGrid_def`,
  `ProbabilityTheory.maureyGrid_nonempty`, `ProbabilityTheory.zero_mem_maureyGrid`,
  `ProbabilityTheory.maureyGrid_card_le`, `ProbabilityTheory.mem_maureyGrid_iff`,
  `ProbabilityTheory.maurey_sparsification`, `ProbabilityTheory.maurey_sparsification_le_div`:
  $t$-step Maurey empirical grid and Hilbert-space sparsification theorem.
- `ProbabilityTheory.empSupCoveringNumber`, `ProbabilityTheory.empSupCoveringNumber_real_eq`,
  `ProbabilityTheory.empInternalSupCoveringNumber`,
  `ProbabilityTheory.empInternalSupCoveringNumber_real_eq`,
  `ProbabilityTheory.empVecL2CoveringNumber`: external/internal empirical $L^\infty$ covering
  numbers (bridged to `ProbabilityTheory.evalSet` for real classes) and empirical vector
  $L^2(\hat{P}_x)$ covering numbers with net characterizations, monotonicity, Lipschitz image
  transfer, and comparison inequalities.
- `ProbabilityTheory.log_empVecL2CoveringNumber_l1Hull_le`,
  `ProbabilityTheory.log_empSupCoveringNumber_l1Hull_le`: logarithmic empirical $L^2$ and $L^\infty$
  covering-number bounds for $\ell_1$-hulls.
- `ProbabilityTheory.empiricalRademacherComplexity_le_dyadic_sum`: discrete dyadic Dudley entropy
  sum bound for empirical Rademacher complexity.
- `ProbabilityTheory.maurey_sparsification_orthonormal_sharpness`,
  `ProbabilityTheory.dyadic_dudley_witness_fin2`: sharpness bound and concrete `Fin 2` example.

## References

* Lan V. Truong, *On Generalisation Error Bounds for Transformers*, arXiv:2410.11500 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Hilbert-Space Maurey Sparsification -/

section MaureyGrid

/-- The $t$-step Maurey empirical grid formed by all $t$-term unweighted averages of
$\{0\} \cup \{g_j : j \in s\}$. -/
def maureyGrid {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) : Finset H :=
  let _ : DecidableEq H := Classical.decEq H
  (Finset.univ : Finset (Fin t → Option s)).image
    (fun φ ↦ (t : ℝ)⁻¹ • ∑ r : Fin t, Option.elim (φ r) 0 (fun j ↦ g j.val))

/-- Definitional expansion of `maureyGrid`. -/
lemma maureyGrid_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) :
    maureyGrid s g t =
      let _ : DecidableEq H := Classical.decEq H
      (Finset.univ : Finset (Fin t → Option s)).image
        (fun φ ↦ (t : ℝ)⁻¹ • ∑ r : Fin t, Option.elim (φ r) 0 (fun j ↦ g j.val)) := by rfl

/-- The origin `0` always belongs to `maureyGrid s g t`. -/
@[simp] theorem zero_mem_maureyGrid {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) : (0 : H) ∈ maureyGrid s g t := by
  classical
  rw [maureyGrid_def]
  dsimp only
  exact Finset.mem_image.mpr ⟨fun _ ↦ none, Finset.mem_univ _, by simp⟩

/-- `maureyGrid s g t` is always nonempty. -/
@[simp] theorem maureyGrid_nonempty {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) : (maureyGrid s g t).Nonempty :=
  ⟨0, zero_mem_maureyGrid s g t⟩

/-- Cardinality bound $|G_t(s, g)| \le (|s| + 1)^t$ for the $t$-step Maurey grid. -/
theorem maureyGrid_card_le {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) :
    (maureyGrid s g t).card ≤ (s.card + 1) ^ t := by
  classical
  rw [maureyGrid_def]
  dsimp only
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_coe, Fintype.card_fin]

private lemma list_flatMap_replicate_sum {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {ι : Type*} {s : Finset ι} (g : ι → H) (k : ι → ℕ) (l : List s) :
    ((l.flatMap fun j : s ↦ List.replicate (k j.val) (some j)).map
      (fun o : Option s ↦ Option.elim o 0 (fun j ↦ g j.val))).sum =
      (l.map fun j : s ↦ (k j.val : ℝ) • g j.val).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih, Nat.cast_smul_eq_nsmul]

private lemma list_replicate_none_sum {H : Type*} [AddCommMonoid H] {α : Type*}
    (g : Option α → H) (hg : g none = 0) (m : ℕ) :
    ((List.replicate m (none : Option α)).map g).sum = 0 := by
  induction m with
  | zero => simp
  | succ m _ => simp [List.replicate_succ, hg]

/-- Membership characterization of `maureyGrid s g t` via nonnegative integer weights summing to
at most `t`. -/
theorem mem_maureyGrid_iff {H : Type*} [AddCommMonoid H] [Module ℝ H] {ι : Type*}
    (s : Finset ι) (g : ι → H) (t : ℕ) (y : H) :
    y ∈ maureyGrid s g t ↔
      ∃ k : ι → ℕ, ∑ j ∈ s, k j ≤ t ∧ y = (t : ℝ)⁻¹ • ∑ j ∈ s, (k j : ℝ) • g j := by
  classical
  rw [maureyGrid_def]
  dsimp only
  rw [Finset.mem_image]
  constructor
  · rintro ⟨φ, _, rfl⟩
    let fib : s → Finset (Fin t) := fun j ↦ Finset.univ.filter (fun r : Fin t ↦ φ r = some j)
    let k : ι → ℕ := fun i ↦ if hi : i ∈ s then (fib ⟨i, hi⟩).card else 0
    have hdisj : (s.attach : Set s).PairwiseDisjoint fib := by
      intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
      have h1 : φ r = some j₁ := (Finset.mem_filter.mp hr₁).2
      have h2 : φ r = some j₂ := (Finset.mem_filter.mp hr₂).2
      exact Option.some.inj (h1.symm.trans h2)
    have hsum_k : ∑ j ∈ s, k j ≤ t := by
      have heq : ∑ j ∈ s, k j = ∑ j ∈ s.attach, (fib j).card := by
        rw [← Finset.sum_attach s k]
        exact Finset.sum_congr rfl fun j _ ↦ dite_eq_left j.property
      rw [heq, ← Finset.card_biUnion hdisj]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin t)
    have hsum_g : (∑ r : Fin t, Option.elim (φ r) 0 (fun j ↦ g j.val)) =
        ∑ j ∈ s, (k j : ℝ) • g j := by
      have hpt : ∀ r : Fin t, Option.elim (φ r) 0 (fun j ↦ g j.val) =
          ∑ j ∈ s.attach, if φ r = some j then g j.val else 0 := fun r ↦ by
        cases hφ : φ r with
        | none => simp
        | some j₀ =>
          simp only [Option.elim_some, Option.some.injEq]
          rw [Finset.sum_ite_eq]
          exact (ite_eq_left (Finset.mem_attach s j₀)).symm
      simp_rw [hpt]
      rw [Finset.sum_comm, ← Finset.sum_attach s (fun j ↦ (k j : ℝ) • g j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [fib, k, j.property, Finset.sum_ite, Nat.cast_smul_eq_nsmul]
    exact ⟨k, hsum_k, by rw [hsum_g]⟩
  · rintro ⟨k, hk_sum, rfl⟩
    let L₁ : List (Option s) :=
      s.attach.toList.flatMap (fun j : s ↦ List.replicate (k j.val) (some j))
    have hL₁_len : L₁.length = ∑ j ∈ s, k j := by
      rw [List.length_flatMap]
      have hmap : (s.attach.toList.map (fun j : s ↦ (List.replicate (k j.val) (some j)).length)) =
          s.attach.toList.map (fun j : s ↦ k j.val) := by simp
      rw [hmap, Finset.sum_map_toList, Finset.sum_attach s k]
    let L : List (Option s) := L₁ ++ List.replicate (t - ∑ j ∈ s, k j) none
    have hL_len : L.length = t := by
      dsimp only [L]
      rw [List.length_append, hL₁_len, List.length_replicate]
      omega
    let φ : Fin t → Option s := fun r ↦ L[r.val]'(by rw [hL_len]; exact r.isLt)
    refine ⟨φ, Finset.mem_univ φ, ?_⟩
    congr 1
    let f : Option s → H := fun o ↦ Option.elim o 0 (fun j ↦ g j.val)
    have hofFn : List.ofFn (fun r : Fin t ↦ f (φ r)) = L.map f := by
      refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, hL_len]) fun idx h1 h2 ↦ ?_
      simp [φ, f]
    rw [← List.sum_ofFn, hofFn]
    have hL₁_sum : (L₁.map f).sum = ∑ j ∈ s, (k j : ℝ) • g j := by
      rw [list_flatMap_replicate_sum, Finset.sum_map_toList]
      exact Finset.sum_attach s (fun j ↦ (k j : ℝ) • g j)
    have hL₂_sum : ((List.replicate (t - ∑ j ∈ s, k j) (none : Option s)).map f).sum = 0 :=
      list_replicate_none_sum f rfl (t - ∑ j ∈ s, k j)
    rw [List.map_append, List.sum_append, hL₁_sum, hL₂_sum, add_zero]

private lemma exists_le_of_prob_weights {ι : Type*} [Fintype ι] {p c : ι → ℝ} {M : ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hsum : ∑ i, p i * c i ≤ M) : ∃ i, c i ≤ M := by
  by_contra h
  push Not at h
  have hpos : ∃ i₀, 0 < p i₀ := by
    by_contra h0
    push Not at h0
    have hzero : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (hp₀ i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hpos
  have hlt := Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h i).le (hp₀ i))
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (h i₀) hi₀⟩
  linarith [show ∑ i, p i * M = M by rw [← Finset.sum_mul, hp₁, one_mul]]

private lemma weighted_norm_sq_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} [Fintype ι] {p : ι → ℝ} {z : ι → H} {f u : H} {V : ℝ}
    (hp₁ : ∑ i, p i = 1) (hf : ∑ i, p i • z i = f) (hvar : ∑ i, p i * ‖z i‖ ^ 2 ≤ V) :
    ∑ i, p i * ‖u + (f - z i)‖ ^ 2 ≤ ‖u‖ ^ 2 + (V - ‖f‖ ^ 2) := by
  have hexp : ∀ i, ‖u + (f - z i)‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, f - z i⟫ + (‖z i‖ ^ 2 - 2 * ⟪z i, f⟫ + ‖f‖ ^ 2) := fun i ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm f (z i)]
    ring
  have hmean : ∑ i, p i • (f - z i) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp₁, one_smul, hf, sub_self]
  have hcross1 : ∑ i, p i * ⟪u, f - z i⟫ = 0 := by
    rw [show ∑ i, p i * ⟪u, f - z i⟫ = ⟪u, ∑ i, p i • (f - z i)⟫ by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_right _ _ _).symm,
      hmean, inner_zero_right]
  have hcross2 : ∑ i, p i * ⟪z i, f⟫ = ‖f‖ ^ 2 := by
    rw [show ∑ i, p i * ⟪z i, f⟫ = ⟪∑ i, p i • z i, f⟫ by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm,
      hf, real_inner_self_eq_norm_sq]
  have hsplit : ∑ i, p i * ‖u + (f - z i)‖ ^ 2 =
      (∑ i, p i) * ‖u‖ ^ 2 + 2 * (∑ i, p i * ⟪u, f - z i⟫) + (∑ i, p i * ‖z i‖ ^ 2) -
        2 * (∑ i, p i * ⟪z i, f⟫) + (∑ i, p i) * ‖f‖ ^ 2 := by
    simp_rw [hexp]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, hp₁, hcross1, hcross2]
  linarith

/-- **Hilbert-space Maurey sparsification theorem**: any sub-convex combination
$\sum_{j \in s} w_j g_j$ ($w_j \ge 0$, $\sum_{j \in s} w_j \le 1$, $\|g_j\| \le b$) in a real
inner product space $H$ is approximated by a $t$-step Maurey grid point
$y = t^{-1} \sum_{j \in s} k_j g_j \in G_t(s, g)$ ($\sum_{j \in s} k_j \le t$) within squared
distance $\bigl((\sum_{j \in s} w_j) b^2 - \|\sum_{j \in s} w_j g_j\|^2\bigr) / t$. -/
theorem maurey_sparsification {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (s : Finset ι) (g : ι → H) (w : ι → ℝ) (b : ℝ) (t : ℕ)
    (ht : 1 ≤ t) (hb : 0 ≤ b) (hw_nonneg : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hg_norm : ∀ j ∈ s, ‖g j‖ ≤ b) :
    ∃ y ∈ maureyGrid s g t, ∃ k : ι → ℕ,
      ∑ j ∈ s, k j ≤ t ∧
      y = (t : ℝ)⁻¹ • ∑ j ∈ s, (k j : ℝ) • g j ∧
      ‖(∑ j ∈ s, w j • g j) - y‖ ^ 2 ≤
        ((∑ j ∈ s, w j) * b ^ 2 - ‖∑ j ∈ s, w j • g j‖ ^ 2) / (t : ℝ) := by
  let W : ℝ := ∑ j ∈ s, w j
  let f : H := ∑ j ∈ s, w j • g j
  let p : Option s → ℝ := fun q ↦ Option.elim q (1 - W) (fun j ↦ w j.val)
  let z : Option s → H := fun q ↦ Option.elim q 0 (fun j ↦ g j.val)
  have hp₀ : ∀ q : Option s, 0 ≤ p q := fun q ↦ by
    cases q with
    | none => simpa [p, W] using hw_sum
    | some j => exact hw_nonneg j.val j.property
  have hp₁ : ∑ q : Option s, p q = 1 := by
    rw [Fintype.sum_option, Finset.univ_eq_attach]
    simp only [p, Option.elim_none, Option.elim_some]
    rw [Finset.sum_attach s w]
    ring
  have hf_eq : ∑ q : Option s, p q • z q = f := by
    rw [Fintype.sum_option]
    simp only [p, z, Option.elim_none, smul_zero, zero_add, Option.elim_some,
      Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun j ↦ w j • g j)
  have hvar : ∑ q : Option s, p q * ‖z q‖ ^ 2 ≤ W * b ^ 2 := by
    rw [Fintype.sum_option]
    simp only [p, z, Option.elim_none, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add, Option.elim_some]
    calc ∑ j : s, w j.val * ‖g j.val‖ ^ 2
        ≤ ∑ j : s, w j.val * b ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hg2 : ‖g j.val‖ ^ 2 ≤ b ^ 2 := by
            rw [sq, sq]
            exact mul_le_mul (hg_norm j.val j.property) (hg_norm j.val j.property)
                (norm_nonneg _) hb
          exact mul_le_mul_of_nonneg_left hg2 (hw_nonneg j.val j.property)
      _ = (∑ j : s, w j.val) * b ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = W * b ^ 2 := by rw [Finset.univ_eq_attach, Finset.sum_attach s w]
  have hind : ∀ m : ℕ, ∃ φ : Fin m → Option s,
      ‖(m : ℝ) • f - ∑ r : Fin m, z (φ r)‖ ^ 2 ≤ (m : ℝ) * (W * b ^ 2 - ‖f‖ ^ 2) := by
    intro m
    induction m with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ m ih =>
      obtain ⟨φ, hφ⟩ := ih
      set u : H := (m : ℝ) • f - ∑ r : Fin m, z (φ r)
      obtain ⟨q₀, hq₀⟩ := exists_le_of_prob_weights hp₀ hp₁
        (weighted_norm_sq_step (u := u) hp₁ hf_eq hvar)
      refine ⟨Fin.snoc (α := fun _ ↦ Option s) φ q₀, ?_⟩
      have hstep_vec : ((m + 1 : ℕ) : ℝ) • f -
          ∑ r : Fin (m + 1), z (Fin.snoc (α := fun _ ↦ Option s) φ q₀ r) = u + (f - z q₀) := by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_succ, add_smul, one_smul, u]
        abel
      rw [hstep_vec]
      push_cast
      linarith
  obtain ⟨φ, hφ⟩ := hind t
  let y : H := (t : ℝ)⁻¹ • ∑ r : Fin t, Option.elim (φ r) 0 (fun j ↦ g j.val)
  have hy_mem : y ∈ maureyGrid s g t := by
    classical
    rw [maureyGrid_def]
    dsimp only
    exact Finset.mem_image.mpr ⟨φ, Finset.mem_univ φ, rfl⟩
  obtain ⟨k, hk_sum, hy_eq⟩ := (mem_maureyGrid_iff s g t y).mp hy_mem
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine ⟨y, hy_mem, k, hk_sum, hy_eq, ?_⟩
  rw [show f - y = (t : ℝ)⁻¹ • ((t : ℝ) • f - ∑ r : Fin t, z (φ r)) by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), mul_pow, inv_pow]
  refine (mul_le_mul_of_nonneg_left hφ (by positivity)).trans_eq ?_
  dsimp only [W, f]
  field_simp [ht_pos.ne']

/-- Simplified $b^2 / t$ Maurey sparsification bound in real inner product spaces. -/
theorem maurey_sparsification_le_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ι : Type*} (s : Finset ι) (g : ι → H)
    (w : ι → ℝ) (b : ℝ) (t : ℕ) (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hw_nonneg : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hg_norm : ∀ j ∈ s, ‖g j‖ ≤ b) :
    ∃ y ∈ maureyGrid s g t, ∃ k : ι → ℕ,
      ∑ j ∈ s, k j ≤ t ∧
      y = (t : ℝ)⁻¹ • ∑ j ∈ s, (k j : ℝ) • g j ∧
      ‖(∑ j ∈ s, w j • g j) - y‖ ^ 2 ≤ b ^ 2 / (t : ℝ) := by
  obtain ⟨y, hy, k, hk_sum, hy_eq, hsq⟩ :=
    maurey_sparsification s g w b t ht hb hw_nonneg hw_sum hg_norm
  refine ⟨y, hy, k, hk_sum, hy_eq, hsq.trans ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t)
  nlinarith [sq_nonneg b, sq_nonneg ‖∑ j ∈ s, w j • g j‖]

end MaureyGrid

/-! ### 2. Empirical $L_\infty$ and Empirical Vector $L^2(\hat{P}_x)$ Covering Numbers -/

section EmpiricalCovering

/-- External empirical $L^\infty(\hat{P}_x)$ covering number of $\mathcal{F}$ at scale
$\varepsilon$, defined via `Metric.externalCoveringNumber` on `(fun f i ↦ f (x i)) '' ℱ`. -/
def empSupCoveringNumber {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) : ℕ∞ :=
  Metric.externalCoveringNumber (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ)

/-- Definitional expansion of `empSupCoveringNumber`. -/
lemma empSupCoveringNumber_def {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ ε x =
      Metric.externalCoveringNumber (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ) := by rfl

/-- Subtype-constructor form of `empSupCoveringNumber`. -/
lemma empSupCoveringNumber_eq_mk {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ ε x =
      Metric.externalCoveringNumber ⟨max ε 0, le_max_right ε 0⟩
        ((fun f i ↦ f (x i)) '' ℱ) := by rfl

/-- Bridge expressing `empSupCoveringNumber` on real-valued classes in terms of
`ProbabilityTheory.evalSet`. -/
theorem empSupCoveringNumber_real_eq {α κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ ε x =
      Metric.externalCoveringNumber (Real.toNNReal ε) (evalSet ℱ x) := by
  simp only [empSupCoveringNumber_def, evalSet_def]

/-- Internal empirical $L^\infty(\hat{P}_x)$ covering number of $\mathcal{F}$ at scale
$\varepsilon$, defined via `Metric.coveringNumber` on `(fun f i ↦ f (x i)) '' ℱ`. -/
def empInternalSupCoveringNumber {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) : ℕ∞ :=
  Metric.coveringNumber (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ)

/-- Definitional expansion of `empInternalSupCoveringNumber`. -/
lemma empInternalSupCoveringNumber_def {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empInternalSupCoveringNumber ℱ ε x =
      Metric.coveringNumber (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ) := by rfl

/-- Subtype-constructor form of `empInternalSupCoveringNumber`. -/
lemma empInternalSupCoveringNumber_eq_mk {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empInternalSupCoveringNumber ℱ ε x =
      Metric.coveringNumber ⟨max ε 0, le_max_right ε 0⟩ ((fun f i ↦ f (x i)) '' ℱ) := by rfl

/-- Bridge expressing `empInternalSupCoveringNumber` on real-valued classes in terms of
`ProbabilityTheory.evalSet`. -/
theorem empInternalSupCoveringNumber_real_eq {α κ : Type*} [Fintype κ]
    (ℱ : Set (α → ℝ)) (ε : ℝ) (x : κ → α) :
    empInternalSupCoveringNumber ℱ ε x =
      Metric.coveringNumber (Real.toNNReal ε) (evalSet ℱ x) := by
  simp only [empInternalSupCoveringNumber_def, evalSet_def]

/-- Real-part identity relating `(empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal` and `.toNat`. -/
@[simp] theorem empSupCoveringNumber_toReal_eq_toNat {α E κ : Type*}
    [SeminormedAddCommGroup E] [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    (empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal = ((empSupCoveringNumber ℱ ε x).toNat : ℝ) := by
  cases h : empSupCoveringNumber ℱ ε x <;> simp

/-- The external empirical $L^\infty$ covering number of the empty class is `0`. -/
@[simp] theorem empSupCoveringNumber_empty {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ε : ℝ) (x : κ → α) : empSupCoveringNumber (∅ : Set (α → E)) ε x = 0 := by
  rw [empSupCoveringNumber_def, Set.image_empty, Metric.externalCoveringNumber_empty]

/-- The internal empirical $L^\infty$ covering number of the empty class is `0`. -/
@[simp] theorem empInternalSupCoveringNumber_empty {α E κ : Type*} [SeminormedAddCommGroup E]
    [Fintype κ] (ε : ℝ) (x : κ → α) :
    empInternalSupCoveringNumber (∅ : Set (α → E)) ε x = 0 := by
  rw [empInternalSupCoveringNumber_def, Set.image_empty, Metric.coveringNumber_empty]

/-- `empSupCoveringNumber ℱ ε x = 0` if and only if `ℱ = ∅`. -/
@[simp] theorem empSupCoveringNumber_eq_zero {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ ε x = 0 ↔ ℱ = ∅ := by
  rw [empSupCoveringNumber_def, Metric.externalCoveringNumber_eq_zero, Set.image_eq_empty]

/-- `0 < empSupCoveringNumber ℱ ε x` if and only if `ℱ.Nonempty`. -/
@[simp] theorem empSupCoveringNumber_pos_iff {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    0 < empSupCoveringNumber ℱ ε x ↔ ℱ.Nonempty := by
  rw [empSupCoveringNumber_def, Metric.externalCoveringNumber_pos_iff, Set.image_nonempty]

private lemma coe_toNNReal_eq_max (ε : ℝ) : (Real.toNNReal ε : ℝ) = max ε 0 := by
  rcases le_total ε 0 with hε | hε
  · rw [Real.toNNReal_of_nonpos hε, NNReal.coe_zero, max_eq_right hε]
  · rw [Real.coe_toNNReal ε hε, max_eq_left hε]

private lemma isCover_eval_iff {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) (C : Set (κ → E)) :
    Metric.IsCover (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ) C ↔
      ∀ f ∈ ℱ, ∃ c ∈ C, ∀ i : κ, ‖f (x i) - c i‖ ≤ max ε 0 := by
  constructor
  · intro hC f hf
    obtain ⟨c, hc, hdist⟩ := hC (Set.mem_image_of_mem (fun f i ↦ f (x i)) hf)
    change edist (fun i ↦ f (x i)) c ≤ (Real.toNNReal ε : ℝ≥0∞) at hdist
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), coe_toNNReal_eq_max] at hdist
    refine ⟨c, hc, fun i ↦ ?_⟩
    simpa [dist_eq_norm] using (dist_le_pi_dist (fun i ↦ f (x i)) c i).trans hdist
  · rintro hC _ ⟨f, hf, rfl⟩
    obtain ⟨c, hc, hpt⟩ := hC f hf
    refine ⟨c, hc, ?_⟩
    have hle : dist (fun i ↦ f (x i)) c ≤ max ε 0 :=
      (dist_pi_le_iff (le_max_right ε 0)).mpr fun i ↦ by simpa [dist_eq_norm] using hpt i
    change edist (fun i ↦ f (x i)) c ≤ (Real.toNNReal ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), coe_toNNReal_eq_max]
    exact hle

/-- Upper bound on `empSupCoveringNumber` from any finite sample-space `max ε 0`-net. -/
theorem empSupCoveringNumber_le_of_net {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    {ℱ : Set (α → E)} {ε : ℝ} {x : κ → α} (C : Finset (κ → E))
    (hC : ∀ f ∈ ℱ, ∃ c ∈ C, ∀ i : κ, ‖f (x i) - c i‖ ≤ max ε 0) :
    empSupCoveringNumber ℱ ε x ≤ C.card := by
  rw [empSupCoveringNumber_def]
  have hcov : Metric.IsCover (Real.toNNReal ε) ((fun f i ↦ f (x i)) '' ℱ) (C : Set (κ → E)) :=
    (isCover_eval_iff ℱ ε x (C : Set (κ → E))).mpr fun f hf ↦ by
      obtain ⟨c, hc, hpt⟩ := hC f hf
      exact ⟨c, Finset.mem_coe.mpr hc, hpt⟩
  exact hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard C)

/-- Finite-net characterization of `empSupCoveringNumber ℱ ε x ≤ m` for `m : ℕ`. -/
theorem empSupCoveringNumber_le_iff {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) (m : ℕ) :
    empSupCoveringNumber ℱ ε x ≤ m ↔
      ∃ C : Finset (κ → E), C.card ≤ m ∧
        ∀ f ∈ ℱ, ∃ c ∈ C, ∀ i : κ, ‖f (x i) - c i‖ ≤ max ε 0 := by
  classical
  constructor
  · intro hle
    let r : ℝ≥0 := Real.toNNReal ε
    let A : Set (κ → E) := (fun f i ↦ f (x i)) '' ℱ
    have hlt : Metric.externalCoveringNumber r A < ⊤ :=
      lt_of_le_of_lt hle (ENat.natCast_lt_top m)
    have hex : ∃ C : Set (κ → E), Metric.IsCover r A C ∧ C.encard < ⊤ := by
      by_contra hnone; push Not at hnone
      exact hlt.ne (iInf_eq_top.mpr fun C ↦ iInf_eq_top.mpr fun hC ↦ top_le_iff.mp (hnone C hC))
    obtain ⟨C', hC'_cov, _⟩ := hex
    have : Nonempty {C : Set (κ → E) // Metric.IsCover r A C} := ⟨⟨C', hC'_cov⟩⟩
    obtain ⟨⟨C₀, hC₀_cov⟩, hmin⟩ :=
      ENat.exists_eq_iInf (fun C : {C : Set (κ → E) // Metric.IsCover r A C} ↦ C.val.encard)
    have heq : C₀.encard = empSupCoveringNumber ℱ ε x := by
      rw [hmin, empSupCoveringNumber_def]
      unfold Metric.externalCoveringNumber
      exact iInf_subtype
    have hC₀_lt : C₀.encard < ⊤ := heq.trans_lt hlt
    let C : Finset (κ → E) := (Set.encard_lt_top_iff.mp hC₀_lt).toFinset
    have hC_coe : (C : Set (κ → E)) = C₀ := Set.Finite.coe_toFinset _
    refine ⟨C, ?_, ?_⟩
    · have hcard : (C.card : ℕ∞) ≤ m := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hC_coe, heq]
        exact hle
      exact ENat.natCast_le_natCast.mp hcard
    · intro f hf
      obtain ⟨c, hc, hpt⟩ := (isCover_eval_iff ℱ ε x C₀).mp hC₀_cov f hf
      exact ⟨c, Finset.mem_coe.mp (hC_coe ▸ hc), hpt⟩
  · rintro ⟨C, hcard, hnet⟩
    exact (empSupCoveringNumber_le_of_net C hnet).trans (ENat.natCast_le_natCast.mpr hcard)

/-- Antitonicity of `empSupCoveringNumber` in the radius $\varepsilon$. -/
theorem empSupCoveringNumber_anti {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (x : κ → α) :
    empSupCoveringNumber ℱ ε₂ x ≤ empSupCoveringNumber ℱ ε₁ x :=
  Metric.externalCoveringNumber_anti (Real.toNNReal_mono hle)

/-- Monotonicity of `empSupCoveringNumber` in the function class $\mathcal{F}$. -/
theorem empSupCoveringNumber_mono_set {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    {ℱ₁ ℱ₂ : Set (α → E)} (hsub : ℱ₁ ⊆ ℱ₂) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ₁ ε x ≤ empSupCoveringNumber ℱ₂ ε x :=
  Metric.externalCoveringNumber_mono_set (Set.image_mono hsub)

/-- Postcomposing $\mathcal{F}$ with an $L$-Lipschitz map $\varphi : E \to F$ satisfies
$N_\infty^{\mathrm{ext}}(\varphi \circ \mathcal{F}, L \varepsilon, x) \le
N_\infty^{\mathrm{ext}}(\mathcal{F}, \varepsilon, x)$. -/
theorem empSupCoveringNumber_image_le_of_lipschitz {α E F κ : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Fintype κ]
    {φ : E → F} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ((φ ∘ ·) '' ℱ) ((L : ℝ) * ε) x ≤ empSupCoveringNumber ℱ ε x := by
  let Φ : (κ → E) → (κ → F) := fun u i ↦ φ (u i)
  have hΦ : LipschitzWith L Φ := LipschitzWith.of_dist_le_mul fun u v ↦ by
    refine (dist_pi_le_iff (mul_nonneg L.coe_nonneg dist_nonneg)).mpr fun i ↦ ?_
    exact (hφ.dist_le_mul (u i) (v i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) L.coe_nonneg)
  have himg : (fun f i ↦ f (x i)) '' ((φ ∘ ·) '' ℱ) = Φ '' ((fun f i ↦ f (x i)) '' ℱ) := by
    ext v
    simp only [Set.mem_image, exists_exists_and_eq_and]
    rfl
  have hrad : Real.toNNReal ((L : ℝ) * ε) = L * Real.toNNReal ε := by
    ext
    rw [coe_toNNReal_eq_max, NNReal.coe_mul, coe_toNNReal_eq_max]
    rcases le_total ε 0 with hε | hε
    · rw [max_eq_right hε, mul_zero,
        max_eq_right (mul_nonpos_of_nonneg_of_nonpos L.coe_nonneg hε)]
    · rw [max_eq_left hε, max_eq_left (mul_nonneg L.coe_nonneg hε)]
  rw [empSupCoveringNumber_def, empSupCoveringNumber_def, himg, hrad]
  unfold Metric.externalCoveringNumber
  refine le_iInf₂ fun C hC ↦ ?_
  exact (hC.image_lipschitz hΦ).externalCoveringNumber_le_encard.trans (Set.encard_image_le Φ C)

/-- External empirical $L^\infty$ covering numbers are bounded above by internal empirical
$L^\infty$ covering numbers. -/
theorem empSupCoveringNumber_le_empInternalSupCoveringNumber {α E κ : Type*}
    [SeminormedAddCommGroup E] [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empSupCoveringNumber ℱ ε x ≤ empInternalSupCoveringNumber ℱ ε x := by
  rw [empSupCoveringNumber_def, empInternalSupCoveringNumber_def]
  exact Metric.externalCoveringNumber_le_coveringNumber _ _

/-- For real-valued function classes and $\varepsilon \ge 0$, the empirical $L^\infty$ covering
number on $x : \kappa \to \alpha$ is at most the $\Omega$-uniform covering number whenever every
$x_i$ lies in $\Omega$. -/
theorem empSupCoveringNumber_le_supCoveringNumber {α κ : Type*} [Fintype κ] {Ω : Set α}
    {x : κ → α} (hx : ∀ i, x i ∈ Ω) {ε : ℝ} (hε : 0 ≤ ε) (ℱ : Set (α → ℝ)) :
    empSupCoveringNumber ℱ ε x ≤ supCoveringNumber Ω ε ℱ := by
  classical
  rw [supCoveringNumber_def]
  refine le_iInf₂ fun 𝒩 h𝒩 ↦ ?_
  refine (empSupCoveringNumber_le_of_net (𝒩.image (fun g i ↦ g (x i))) fun f hf ↦ ?_).trans
    (ENat.natCast_le_natCast.mpr Finset.card_image_le)
  obtain ⟨g, hg, hbd⟩ := h𝒩 f hf
  exact ⟨fun i ↦ g (x i), Finset.mem_image_of_mem _ hg, fun i ↦ by
    simpa [Real.norm_eq_abs, max_eq_left hε] using hbd (x i) (hx i)⟩

/-- Empirical vector $L^2(\hat{P}_x)$ covering number of $\mathcal{F} \subseteq (\alpha \to E)$
at scale $\varepsilon$, defined as the minimal cardinality of a finite net
$C \subseteq (\kappa \to E)$ achieving average squared norm error at most $\max(\varepsilon, 0)^2$.
-/
def empVecL2CoveringNumber {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) : ℕ∞ :=
  ⨅ (C : Finset (κ → E))
    (_ : ∀ f ∈ ℱ, ∃ c ∈ C,
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2 ≤ (max ε 0) ^ 2),
    (C.card : ℕ∞)

/-- Definitional expansion of `empVecL2CoveringNumber`. -/
lemma empVecL2CoveringNumber_def {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empVecL2CoveringNumber ℱ ε x =
      ⨅ (C : Finset (κ → E))
        (_ : ∀ f ∈ ℱ, ∃ c ∈ C,
          (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2 ≤ (max ε 0) ^ 2),
        (C.card : ℕ∞) := by rfl

/-- Real-part identity relating `(empVecL2CoveringNumber ℱ ε x : ℝ≥0∞).toReal` and `.toNat`. -/
@[simp] theorem empVecL2CoveringNumber_toReal_eq_toNat {α E κ : Type*}
    [SeminormedAddCommGroup E] [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    (empVecL2CoveringNumber ℱ ε x : ℝ≥0∞).toReal =
      ((empVecL2CoveringNumber ℱ ε x).toNat : ℝ) := by
  cases h : empVecL2CoveringNumber ℱ ε x <;> simp

/-- The empirical vector $L^2$ covering number of the empty class is `0`. -/
@[simp] theorem empVecL2CoveringNumber_empty {α E κ : Type*} [SeminormedAddCommGroup E]
    [Fintype κ] (ε : ℝ) (x : κ → α) :
    empVecL2CoveringNumber (∅ : Set (α → E)) ε x = 0 :=
  le_antisymm ((iInf₂_le (∅ : Finset _) fun _ hf ↦ False.elim hf).trans (by simp))
    (OrderBot.bot_le _)

/-- Upper bound on `empVecL2CoveringNumber` from any finite empirical vector $L^2$ net. -/
theorem empVecL2CoveringNumber_le_of_net {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    {ℱ : Set (α → E)} {ε : ℝ} {x : κ → α} (C : Finset (κ → E))
    (hC : ∀ f ∈ ℱ, ∃ c ∈ C,
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2 ≤ (max ε 0) ^ 2) :
    empVecL2CoveringNumber ℱ ε x ≤ C.card :=
  iInf₂_le C hC

/-- `empVecL2CoveringNumber ℱ ε x = 0` if and only if `ℱ = ∅`. -/
@[simp] theorem empVecL2CoveringNumber_eq_zero {α E κ : Type*} [SeminormedAddCommGroup E]
    [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empVecL2CoveringNumber ℱ ε x = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ empVecL2CoveringNumber_empty ε x⟩
  by_contra hne
  obtain ⟨f, hf⟩ := Set.ne_empty_iff_nonempty.mp hne
  have h1 : (1 : ℕ∞) ≤ empVecL2CoveringNumber ℱ ε x := le_iInf₂ fun C hC ↦ by
    obtain ⟨c, hc, _⟩ := hC f hf
    exact_mod_cast Finset.card_pos.mpr ⟨c, hc⟩
  rw [h] at h1
  exact not_lt_of_ge h1 (by decide)

/-- `0 < empVecL2CoveringNumber ℱ ε x` if and only if `ℱ.Nonempty`. -/
@[simp] theorem empVecL2CoveringNumber_pos_iff {α E κ : Type*} [SeminormedAddCommGroup E]
    [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    0 < empVecL2CoveringNumber ℱ ε x ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, empVecL2CoveringNumber_eq_zero, ← ne_eq,
    Set.ne_empty_iff_nonempty]

/-- Finite-net characterization of `empVecL2CoveringNumber ℱ ε x ≤ m` for `m : ℕ`. -/
theorem empVecL2CoveringNumber_le_iff {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) (m : ℕ) :
    empVecL2CoveringNumber ℱ ε x ≤ m ↔
      ∃ C : Finset (κ → E), C.card ≤ m ∧
        ∀ f ∈ ℱ, ∃ c ∈ C,
          (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2 ≤ (max ε 0) ^ 2 := by
  constructor
  · intro hle
    let P : Finset (κ → E) → Prop := fun C ↦
      ∀ f ∈ ℱ, ∃ c ∈ C,
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2 ≤ (max ε 0) ^ 2
    have hlt : empVecL2CoveringNumber ℱ ε x < ⊤ := hle.trans_lt (ENat.natCast_lt_top m)
    have hex : ∃ C, P C := by
      by_contra hnone
      push Not at hnone
      exact hlt.ne (iInf_eq_top.mpr fun C ↦ iInf_eq_top.mpr fun hC ↦ False.elim (hnone C hC))
    have : Nonempty {C // P C} := ⟨⟨hex.choose, hex.choose_spec⟩⟩
    obtain ⟨⟨C₀, hC₀⟩, hmin⟩ := ENat.exists_eq_iInf (fun C : {C // P C} ↦ (C.val.card : ℕ∞))
    have heq : (C₀.card : ℕ∞) = empVecL2CoveringNumber ℱ ε x := by
      rw [hmin, empVecL2CoveringNumber_def, iInf_subtype]
    exact ⟨C₀, ENat.natCast_le_natCast.mp (heq.trans_le hle), hC₀⟩
  · rintro ⟨C, hcard, hnet⟩
    exact (empVecL2CoveringNumber_le_of_net C hnet).trans (ENat.natCast_le_natCast.mpr hcard)

/-- Antitonicity of `empVecL2CoveringNumber` in the radius $\varepsilon$. -/
theorem empVecL2CoveringNumber_anti {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    (ℱ : Set (α → E)) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) (x : κ → α) :
    empVecL2CoveringNumber ℱ ε₂ x ≤ empVecL2CoveringNumber ℱ ε₁ x := by
  refine le_iInf₂ fun C hC ↦ empVecL2CoveringNumber_le_of_net C fun f hf ↦ ?_
  obtain ⟨c, hc, hbd⟩ := hC f hf
  exact ⟨c, hc, hbd.trans (pow_le_pow_left₀ (le_max_right ε₁ 0) (max_le_max_right 0 hle) 2)⟩

/-- Monotonicity of `empVecL2CoveringNumber` in the function class $\mathcal{F}$. -/
theorem empVecL2CoveringNumber_mono_set {α E κ : Type*} [SeminormedAddCommGroup E] [Fintype κ]
    {ℱ₁ ℱ₂ : Set (α → E)} (hsub : ℱ₁ ⊆ ℱ₂) (ε : ℝ) (x : κ → α) :
    empVecL2CoveringNumber ℱ₁ ε x ≤ empVecL2CoveringNumber ℱ₂ ε x :=
  le_iInf₂ fun C hC ↦ empVecL2CoveringNumber_le_of_net C fun f hf ↦ hC f (hsub hf)

/-- The empirical vector $L^2(\hat{P}_x)$ covering number is always bounded above by the external
empirical $L^\infty(\hat{P}_x)$ covering number. -/
theorem empVecL2CoveringNumber_le_empSupCoveringNumber {α E κ : Type*} [SeminormedAddCommGroup E]
    [Fintype κ] (ℱ : Set (α → E)) (ε : ℝ) (x : κ → α) :
    empVecL2CoveringNumber ℱ ε x ≤ empSupCoveringNumber ℱ ε x := by
  classical
  rw [empSupCoveringNumber_def]
  unfold Metric.externalCoveringNumber
  refine le_iInf₂ fun C hC ↦ ?_
  by_cases hfin : C.Finite
  · let C_fin : Finset (κ → E) := hfin.toFinset
    have hC_coe : (C_fin : Set _) = C := Set.Finite.coe_toFinset hfin
    refine (empVecL2CoveringNumber_le_of_net C_fin fun f hf ↦ ?_).trans_eq ?_
    · obtain ⟨c, hc, hpt⟩ := (isCover_eval_iff ℱ ε x C).mp hC f hf
      refine ⟨c, Finset.mem_coe.mp (hC_coe ▸ hc), ?_⟩
      rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | hκ
      · have _ : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
        simp
      · have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
        calc (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - c i‖ ^ 2
            ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, (max ε 0) ^ 2 := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2)
              (inv_nonneg.mpr hκ_pos.le)
          _ = (max ε 0) ^ 2 := by simp [hκ_pos.ne']
    · rw [← Set.encard_coe_eq_coe_finsetCard, hC_coe]
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

end EmpiricalCovering

/-! ### 3. Logarithmic Empirical Covering Bounds for $\ell_1$-Hulls -/

section L1HullCovering

private lemma log_toReal_le_mul_log_of_le_pow {N : ℕ∞} {m t : ℕ}
    (hle : N ≤ (((m + 1) ^ t : ℕ) : ℕ∞)) :
    Real.log (N : ℝ≥0∞).toReal ≤ (t : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg hm_ge1
  rcases eq_or_lt_of_le (bot_le : (0 : ℕ∞) ≤ N) with hzero | hpos
  · rw [← hzero]
    simp only [bot_eq_zero', ENat.toENNReal_zero, ENNReal.toReal_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg t) hlog_nn
  · have hN_ge1 : (1 : ℕ∞) ≤ N := Order.one_le_iff_pos.mpr hpos
    have hN_ne_top : N ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have hreal_ge1 : (1 : ℝ) ≤ (N : ℝ≥0∞).toReal := by
      have h1 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hN_ne_top)
        (ENat.toENNReal_mono hN_ge1)
      rwa [ENat.toENNReal_one, ENNReal.toReal_one] at h1
    have hreal_le : (N : ℝ≥0∞).toReal ≤ ((m : ℝ) + 1) ^ t := by
      have h2 := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr (ENat.natCast_ne_top ((m + 1) ^ t)))
        (ENat.toENNReal_mono hle)
      rwa [ENat.toENNReal_coe ((m + 1) ^ t), ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one] at h2
    calc Real.log (N : ℝ≥0∞).toReal
        ≤ Real.log (((m : ℝ) + 1) ^ t) := Real.log_le_log (zero_lt_one.trans_le hreal_ge1) hreal_le
      _ = (t : ℝ) * Real.log ((m : ℝ) + 1) := Real.log_pow ((m : ℝ) + 1) t

/-- Logarithmic empirical vector $L^2(\hat{P}_x)$ covering bound for samplewise sub-convex
$\ell_1$-hulls of $L^2(\hat{P}_x)$-bounded Hilbert-space-valued atoms over a nonempty finite
sample index type `κ`. -/
theorem log_empVecL2CoveringNumber_l1Hull_le {α ι E κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype κ] (hκ : 0 < Fintype.card κ)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (s : Finset ι)
    (Φ : ι → α → E) (x : κ → α)
    (hΦ : ∀ j ∈ s, (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖Φ j (x i)‖ ^ 2 ≤ B ^ 2)
    {ℱ : Set (α → E)}
    (hℱ : ℱ ⊆ {f | ∃ w : ι → ℝ, (∀ j ∈ s, 0 ≤ w j) ∧ (∑ j ∈ s, w j ≤ 1) ∧
      ∀ i : κ, f (x i) = ∑ j ∈ s, w j • Φ j (x i)}) :
    Real.log (empVecL2CoveringNumber ℱ ε x : ℝ≥0∞).toReal ≤
      (Nat.ceil (B ^ 2 / ε ^ 2) : ℝ) * Real.log (s.card + 1) := by
  classical
  let H := PiLp 2 (fun _ : κ ↦ E)
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
  have hsqrt_pos : 0 < √(Fintype.card κ : ℝ) := Real.sqrt_pos.mpr hκ_pos
  let g : ι → H := fun j ↦ WithLp.toLp 2 (fun i : κ ↦ (√(Fintype.card κ : ℝ))⁻¹ • Φ j (x i))
  have hg_norm : ∀ j ∈ s, ‖g j‖ ≤ B := fun j hj ↦ by
    refine le_of_sq_le_sq ?_ hB.le
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ i : κ, ‖g j i‖ ^ 2 =
        (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖Φ j (x i)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(√(Fintype.card κ : ℝ))⁻¹ • Φ j (x i)‖ ^ 2 =
        (Fintype.card κ : ℝ)⁻¹ * ‖Φ j (x i)‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow,
        Real.sq_sqrt hκ_pos.le]
    rw [hsum]
    exact hΦ j hj
  let t : ℕ := Nat.ceil (B ^ 2 / ε ^ 2)
  have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr (by positivity)
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have hB_div_t : B ^ 2 / (t : ℝ) ≤ ε ^ 2 := by
    have hceil : B ^ 2 / ε ^ 2 ≤ (t : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ ht_real]
    rw [div_le_iff₀ (sq_pos_of_pos hε)] at hceil
    linarith
  let unscale : H → (κ → E) := fun u i ↦ √(Fintype.card κ : ℝ) • u i
  let C : Finset (κ → E) := (maureyGrid s g t).image unscale
  have hC_card : C.card ≤ (s.card + 1) ^ t :=
    Finset.card_image_le.trans (maureyGrid_card_le s g t)
  have hcov : empVecL2CoveringNumber ℱ ε x ≤ (((s.card + 1) ^ t : ℕ) : ℕ∞) := by
    refine (empVecL2CoveringNumber_le_of_net C fun f hf ↦ ?_).trans
      (ENat.natCast_le_natCast.mpr hC_card)
    obtain ⟨w, hw_nn, hw_sum, hf_eq⟩ := hℱ hf
    obtain ⟨y, hy_mem, _, _, _, hsq⟩ :=
      maurey_sparsification_le_div s g w B t ht_pos hB.le hw_nn hw_sum hg_norm
    refine ⟨unscale y, Finset.mem_image_of_mem unscale hy_mem, ?_⟩
    have hcoord : ∀ i : κ, (∑ j ∈ s, w j • g j) i - y i =
        (√(Fintype.card κ : ℝ))⁻¹ • (f (x i) - unscale y i) := fun i ↦ by
      have hsum_i : (∑ j ∈ s, w j • g j) i = (√(Fintype.card κ : ℝ))⁻¹ • f (x i) := by
        rw [hf_eq i, Finset.smul_sum, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [WithLp.ofLp_smul, Pi.smul_apply]
        dsimp only [g]
        exact smul_comm _ _ _
      rw [hsum_i, smul_sub, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne', one_smul]
    have hnorm_eq : (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ‖f (x i) - unscale y i‖ ^ 2 =
        ‖(∑ j ∈ s, w j • g j) - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (Fintype.card κ : ℝ)⁻¹ * ‖f (x i) - unscale y i‖ ^ 2 =
        ‖(∑ j ∈ s, w j • g j) i - y i‖ ^ 2
      rw [hcoord i, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow,
        inv_pow, Real.sq_sqrt hκ_pos.le]
    rw [hnorm_eq, max_eq_left hε.le]
    exact hsq.trans hB_div_t
  exact log_toReal_le_mul_log_of_le_pow hcov

/-- Logarithmic empirical $L^\infty(\hat{P}_x)$ covering bound for samplewise sub-convex
$\ell_1$-hulls of uniformly bounded scalar atoms over a nonempty finite sample index type `κ`,
proved via Hoeffding's inequality and a union bound over sample coordinates. -/
theorem log_empSupCoveringNumber_l1Hull_le {α ι κ : Type*} [Fintype κ]
    (hκ : 0 < Fintype.card κ) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) (s : Finset ι)
    (Φ : ι → α → ℝ) (x : κ → α)
    (hΦ : ∀ j ∈ s, ∀ i : κ, |Φ j (x i)| ≤ B)
    {ℱ : Set (α → ℝ)}
    (hℱ : ℱ ⊆ {f | ∃ w : ι → ℝ, (∀ j ∈ s, 0 ≤ w j) ∧ (∑ j ∈ s, w j ≤ 1) ∧
      ∀ i : κ, f (x i) = ∑ j ∈ s, w j * Φ j (x i)}) :
    Real.log (empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal ≤
      ((Nat.floor (2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) / ε ^ 2) + 1 : ℕ) : ℝ) *
        Real.log (s.card + 1) := by
  classical
  let t : ℕ := Nat.floor (2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) / ε ^ 2) + 1
  have ht_pos : 1 ≤ t := Nat.le_add_left 1 _
  have ht_real : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  have h2κ_pos : 0 < 2 * (Fintype.card κ : ℝ) := by positivity
  have hfloor_lt : 2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) / ε ^ 2 < (t : ℝ) := by
    simpa [t, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) / ε ^ 2)
  let g : ι → (κ → ℝ) := fun j i ↦ Φ j (x i)
  let G : Finset (κ → ℝ) := maureyGrid s g t
  have hG_card : G.card ≤ (s.card + 1) ^ t := maureyGrid_card_le s g t
  let e : Fin s.card ≃ s := s.equivFin.symm
  let toOpt : Fin (s.card + 1) → Option s := Fin.cases none (fun k ↦ some (e k))
  have hnet : ∀ f ∈ ℱ, ∃ y ∈ G, ∀ i : κ, ‖f (x i) - y i‖ ≤ max ε 0 := by
    intro f hf
    obtain ⟨w, hw_nn, hw_sum, hf_eq⟩ := hℱ hf
    let W : ℝ := ∑ j ∈ s, w j
    let p : Fin (s.card + 1) → ℝ := Fin.cases (1 - W) (fun k ↦ w (e k).val)
    have hp₀ : ∀ q : Fin (s.card + 1), 0 ≤ p q := fun q ↦ by
      refine Fin.cases ?_ (fun k ↦ hw_nn (e k).val (e k).property) q
      simpa [p, W] using hw_sum
    have hp₁ : ∑ q : Fin (s.card + 1), p q = 1 := by
      rw [Fin.sum_univ_succ]
      simp only [p, Fin.cases_zero, Fin.cases_succ]
      rw [Equiv.sum_comp e (fun j : s ↦ w j.val), Finset.univ_eq_attach, Finset.sum_attach s w]
      ring
    let μ : Measure (Fin (s.card + 1)) :=
      ∑ q : Fin (s.card + 1), ENNReal.ofReal (p q) • Measure.dirac q
    have hprob_μ : IsProbabilityMeasure μ := ⟨by
      suffices ∑ q : Fin (s.card + 1), ENNReal.ofReal (p q) = 1 by simpa [μ]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ hp₀ q), hp₁, ENNReal.ofReal_one]⟩
    have hint_μ : ∀ h : Fin (s.card + 1) → ℝ, ∫ q, h q ∂μ = ∑ q : Fin (s.card + 1), p q * h q :=
      fun h ↦ by
        rw [integral_finsetSum_measure (fun q _ ↦
          (integrable_dirac (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top)]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hp₀ q)]
    let Ω := Fin t → Fin (s.card + 1)
    let P_pi : Measure Ω := Measure.pi (fun _ : Fin t ↦ μ)
    let Y : Ω → (κ → ℝ) :=
      fun φ ↦ (t : ℝ)⁻¹ • ∑ r : Fin t, Option.elim (toOpt (φ r)) 0 (fun j ↦ g j.val)
    have hcoord_tail : ∀ i : κ,
        P_pi.real {φ : Ω | ε ≤ |Y φ i - f (x i)|} ≤
          2 * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
      intro i
      let atom : Fin (s.card + 1) → ℝ := Fin.cases 0 (fun k ↦ Φ (e k).val (x i))
      let Z : Fin t → Ω → ℝ := fun r φ ↦ atom (φ r)
      have hindep : iIndepFun Z P_pi :=
        (iIndepFun_pi (μ := fun _ : Fin t ↦ μ) (fun _ ↦ aemeasurable_id)).comp
          (fun _ ↦ atom) (fun _ ↦ measurable_of_countable atom)
      have hmeas : ∀ r : Fin t, Measurable (Z r) := fun r ↦
        (measurable_of_countable atom).comp (measurable_pi_apply r)
      have hbdd : ∀ r : Fin t, ∀ᵐ φ ∂P_pi, Z r φ ∈ Icc (-B) B := fun r ↦
        ae_of_all P_pi fun φ ↦ by
          dsimp only [Z, atom]
          refine Fin.cases ?_ (fun k ↦ ?_) (φ r)
          · simp only [Fin.cases_zero]; exact ⟨by linarith, hB.le⟩
          · simp only [Fin.cases_succ]; exact abs_le.mp (hΦ (e k).val (e k).property i)
      have hsum_eq : ∑ _r : Fin t, (B - (-B)) ^ 2 = 4 * (t : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsum_pos : 0 < ∑ _r : Fin t, (B - (-B)) ^ 2 := by rw [hsum_eq]; positivity
      have hZ_int : ∀ r : Fin t, ∫ φ', Z r φ' ∂P_pi = f (x i) := fun r ↦ by
        have hmap : Measure.map (Function.eval r) P_pi = μ :=
          (measurePreserving_eval (fun _ : Fin t ↦ μ) r).map_eq
        have heval : ∫ φ', Z r φ' ∂P_pi = ∫ q, atom q ∂μ := by
          symm
          rw [← hmap, integral_map (measurable_pi_apply r).aemeasurable
            (measurable_of_countable atom).aestronglyMeasurable]
        rw [heval, hint_μ, Fin.sum_univ_succ]
        simp only [p, atom, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
        rw [Equiv.sum_comp e (fun j : s ↦ w j.val * Φ j.val (x i)), Finset.univ_eq_attach,
          Finset.sum_attach s (fun j ↦ w j * Φ j (x i)), hf_eq i]
      have hhoef := measureReal_abs_mean_sub_mean_integral_ge_le_hoeffding ht_pos hindep hmeas
        hbdd hsum_pos hε.le
      have heq_set : {φ : Ω | ε ≤ |Y φ i - f (x i)|} =
          {φ : Ω | ε ≤ |((t : ℝ)⁻¹ * ∑ r, Z r φ) - ((t : ℝ)⁻¹ * ∑ r, ∫ φ', Z r φ' ∂P_pi)|} := by
        ext φ
        have hmean_eq : (t : ℝ)⁻¹ * ∑ r : Fin t, ∫ φ', Z r φ' ∂P_pi = f (x i) := by
          simp_rw [hZ_int]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ ht_real.ne']
        have hY_eq : Y φ i = (t : ℝ)⁻¹ * ∑ r : Fin t, Z r φ := by
          dsimp only [Y, Z]
          rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
          refine Fin.cases (by simp [toOpt, atom]) (fun k ↦ ?_) (φ r)
          simp [toOpt, atom, g]
        change ε ≤ |Y φ i - f (x i)| ↔
          ε ≤ |((t : ℝ)⁻¹ * ∑ r, Z r φ) - ((t : ℝ)⁻¹ * ∑ r, ∫ φ', Z r φ' ∂P_pi)|
        rw [hmean_eq, hY_eq]
      rw [heq_set]
      refine hhoef.trans_eq ?_
      congr 2
      have hB_ne : B ≠ 0 := hB.ne'
      rw [hsum_eq]; field_simp; ring
    let bad : Set Ω := ⋃ i : κ, {φ : Ω | ε ≤ |Y φ i - f (x i)|}
    have hbad_le : P_pi.real bad ≤
        2 * (Fintype.card κ : ℝ) * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
      have hunion : P_pi.real (⋃ i ∈ (Finset.univ : Finset κ), {φ : Ω | ε ≤ |Y φ i - f (x i)|}) ≤
          ∑ i : κ, P_pi.real {φ : Ω | ε ≤ |Y φ i - f (x i)|} :=
        (measureReal_biUnion_finset_le Finset.univ _).trans_eq rfl
      rw [show bad = ⋃ i ∈ (Finset.univ : Finset κ), {φ : Ω | ε ≤ |Y φ i - f (x i)|} by
        simp [bad]]
      calc P_pi.real (⋃ i ∈ (Finset.univ : Finset κ), {φ : Ω | ε ≤ |Y φ i - f (x i)|})
          ≤ ∑ i : κ, P_pi.real {φ : Ω | ε ≤ |Y φ i - f (x i)|} := hunion
        _ ≤ ∑ _i : κ, 2 * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ hcoord_tail i
        _ = 2 * (Fintype.card κ : ℝ) * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hexp_lt : 2 * (Fintype.card κ : ℝ) * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2)) < 1 := by
      have harg_lt : -(t : ℝ) * ε ^ 2 / (2 * B ^ 2) < -Real.log (2 * (Fintype.card κ : ℝ)) := by
        have hmul : 2 * B ^ 2 * Real.log (2 * (Fintype.card κ : ℝ)) < (t : ℝ) * ε ^ 2 :=
          (div_lt_iff₀ (sq_pos_of_pos hε)).mp hfloor_lt
        have hdiv : Real.log (2 * (Fintype.card κ : ℝ)) < (t : ℝ) * ε ^ 2 / (2 * B ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        rw [neg_mul, neg_div]; exact neg_lt_neg hdiv
      calc 2 * (Fintype.card κ : ℝ) * Real.exp (-(t : ℝ) * ε ^ 2 / (2 * B ^ 2))
          < 2 * (Fintype.card κ : ℝ) * Real.exp (-Real.log (2 * (Fintype.card κ : ℝ))) :=
            mul_lt_mul_of_pos_left (Real.exp_strictMono harg_lt) h2κ_pos
        _ = 2 * (Fintype.card κ : ℝ) * (2 * (Fintype.card κ : ℝ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log h2κ_pos]
        _ = 1 := mul_inv_cancel₀ h2κ_pos.ne'
    have hbad_lt_one : P_pi.real bad < 1 := hbad_le.trans_lt hexp_lt
    have hex_good : ∃ φ₀ : Ω, φ₀ ∉ bad := by
      by_contra hall; push Not at hall
      have h1 : P_pi.real Set.univ < 1 := Set.eq_univ_iff_forall.mpr hall ▸ hbad_lt_one
      rw [probReal_univ] at h1; exact lt_irrefl 1 h1
    obtain ⟨φ₀, hφ₀⟩ := hex_good
    refine ⟨Y φ₀, ?_, fun i ↦ ?_⟩
    · dsimp only [G]
      rw [maureyGrid_def]
      dsimp only
      let _ : DecidableEq (κ → ℝ) := Classical.decEq (κ → ℝ)
      exact Finset.mem_image.mpr ⟨fun r ↦ toOpt (φ₀ r), Finset.mem_univ _, rfl⟩
    · rw [Real.norm_eq_abs, max_eq_left hε.le, abs_sub_comm]
      exact (lt_of_not_ge fun hle ↦ hφ₀ (Set.mem_iUnion.mpr ⟨i, hle⟩)).le
  have hcov : empSupCoveringNumber ℱ ε x ≤ (((s.card + 1) ^ t : ℕ) : ℕ∞) :=
    (empSupCoveringNumber_le_of_net G hnet).trans (ENat.natCast_le_natCast.mpr hG_card)
  exact log_toReal_le_mul_log_of_le_pow hcov

end L1HullCovering

/-! ### 4. Discrete Dyadic Dudley Entropy Sum Bound -/

section DiscreteDudley

private lemma empSupCoveringNumber_lt_top_of_bdd {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)}
    {x : κ → α} {c_x : ℝ} (hc : 0 < c_x) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ c_x)
    {ε : ℝ} (hε : 0 < ε) : empSupCoveringNumber ℱ ε x < ⊤ := by
  have hr_ne : Real.toNNReal ε ≠ 0 := by
    intro h0
    have hmax : max ε 0 = 0 := by
      simpa [coe_toNNReal_eq_max] using congrArg NNReal.toReal h0
    rw [max_eq_left hε.le] at hmax
    linarith
  have hsub : (fun f i ↦ f (x i)) '' ℱ ⊆ Metric.closedBall (0 : κ → ℝ) c_x := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hc.le).mpr fun i ↦ ?_
    simpa [Real.norm_eq_abs] using hbdd f hf i
  have htb : TotallyBounded ((fun f i ↦ f (x i)) '' ℱ) :=
    (isCompact_closedBall (0 : κ → ℝ) c_x).totallyBounded.subset hsub
  obtain ⟨N, _, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr_ne htb
  rw [empSupCoveringNumber_def]
  exact hN_cov.externalCoveringNumber_le_encard.trans_lt (Set.encard_lt_top_iff.mpr hN_fin)

private lemma exists_empSupNet_exact {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    {x : κ → α} {c_x : ℝ} (hc : 0 < c_x) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ c_x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (κ → ℝ),
      (C.card : ℝ) = (empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal ∧
      1 ≤ C.card ∧
      ∀ v ∈ evalSet ℱ x, ∃ c ∈ C, ∀ i : κ, |v i - c i| ≤ ε := by
  classical
  have hlt : empSupCoveringNumber ℱ ε x < ⊤ := empSupCoveringNumber_lt_top_of_bdd hc hbdd hε
  have hpos : 0 < empSupCoveringNumber ℱ ε x := (empSupCoveringNumber_pos_iff ℱ ε x).mpr hne
  let N : ℕ := (empSupCoveringNumber ℱ ε x).toNat
  have hN_coe : (N : ℕ∞) = empSupCoveringNumber ℱ ε x := ENat.natCast_toNat hlt.ne
  have hN_pos : 1 ≤ N := by
    by_contra h0; have hz : N = 0 := by omega
    rw [hz, Nat.cast_zero] at hN_coe; exact hpos.ne hN_coe
  obtain ⟨C, hC_card, hC_net⟩ := (empSupCoveringNumber_le_iff ℱ ε x N).mp hN_coe.ge
  have hC_eq : C.card = N := le_antisymm hC_card
    (ENat.natCast_le_natCast.mp (hN_coe.trans_le (empSupCoveringNumber_le_of_net C hC_net)))
  have hreal : (C.card : ℝ) = (empSupCoveringNumber ℱ ε x : ℝ≥0∞).toReal := by
    rw [hC_eq, ← hN_coe, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  refine ⟨C, hreal, hC_eq ▸ hN_pos, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨c, hc, hpt⟩ := hC_net f hf
  exact ⟨c, hc, fun i ↦ by simpa [Real.norm_eq_abs, max_eq_left hε.le] using hpt i⟩

private lemma rademacherComplexity_finset_dyadic_le {α κ : Type*} [Fintype κ]
    (hκ : 0 < Fintype.card κ) {c_x : ℝ} (hc : 0 < c_x) {ℱ : Set (α → ℝ)} (hne : ℱ.Nonempty)
    (x : κ → α) (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ c_x) {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (κ → ℝ)} (hS : S.Nonempty) (hS_sub : (S : Set (κ → ℝ)) ⊆ evalSet ℱ x) :
    rademacherComplexity (S : Set (κ → ℝ)) ≤
      2 * (c_x / (2 : ℝ) ^ (m + 1)) +
        (12 / √(Fintype.card κ : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
            √(Real.log (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
  let rad : (κ → ℤˣ) → (κ → ℝ) → ℝ :=
    fun ε v ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * v i
  have hex_chain : ∃ (π_m : (κ → ℝ) → (κ → ℝ)) (P : ℕ → Finset (κ → ℝ))
      (hP_ne : ∀ j : ℕ, (P j).Nonempty),
      (∀ v ∈ S, ∀ i : κ, |v i - π_m v i| ≤ c_x / (2 : ℝ) ^ m) ∧
      (∀ v ∈ S, ∀ ε : κ → ℤˣ, rad ε v ≤ rad ε (v - π_m v) +
        ∑ j ∈ Finset.Icc 1 m, (P j).sup' (hP_ne j) (rad ε)) ∧
      (∀ j ∈ Finset.Icc 1 m, rademacherComplexity (P j : Set (κ → ℝ)) ≤
        (12 / √(Fintype.card κ : ℝ)) * (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
          √(Real.log (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal)) := by
    classical
    let T : Set (κ → ℝ) := evalSet ℱ x
    let eps : ℕ → ℝ := fun j ↦ c_x / (2 : ℝ) ^ j
    have heps_pos : ∀ j : ℕ, 0 < eps j := fun j ↦ by dsimp [eps]; positivity
    choose C_pos hC_real hC_ge1 hC_net using
      fun k : ℕ ↦ exists_empSupNet_exact hne hc hbdd (heps_pos (k + 1))
    have hex_pi : ∀ k : ℕ, ∃ π_k : (κ → ℝ) → (κ → ℝ),
        ∀ v ∈ T, π_k v ∈ C_pos k ∧ ∀ i : κ, |v i - π_k v i| ≤ eps (k + 1) := by
      intro k
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (hC_ge1 k)
      refine ⟨fun v ↦ if hv : v ∈ T then (hC_net k v hv).choose else c₀, fun v hv ↦ ?_⟩
      dsimp only; rw [dite_eq_left hv]; exact (hC_net k v hv).choose_spec
    choose π_pos hπ_pos using hex_pi
    let C : ℕ → Finset (κ → ℝ) := fun j ↦ Nat.casesOn j {0} C_pos
    let π : ℕ → (κ → ℝ) → (κ → ℝ) := fun j ↦ Nat.casesOn j (fun _ ↦ 0) π_pos
    have hπ_mem_dist : ∀ j : ℕ, ∀ v ∈ T, π j v ∈ C j ∧ ∀ i : κ, |v i - π j v i| ≤ eps j := by
      intro j v hv; cases j with
      | zero =>
        refine ⟨Finset.mem_singleton_self 0, fun i ↦ ?_⟩
        obtain ⟨f, hf, rfl⟩ := hv; simpa [π, eps] using hbdd f hf i
      | succ k => exact hπ_pos k v hv
    have hC_prev_le : ∀ j ∈ Finset.Icc 1 m, (C (j - 1)).card ≤ (C j).card := by
      intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      cases j with
      | zero => omega
      | succ k => cases k with
        | zero => simpa [C] using hC_ge1 0
        | succ l =>
          have hlt_top := empSupCoveringNumber_lt_top_of_bdd hc hbdd (heps_pos (l + 2))
          have hanti := empSupCoveringNumber_anti ℱ
            (div_le_div_of_nonneg_left hc.le (by positivity)
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ (l + 1)))) x
          have hreal_le := ENNReal.toReal_mono (ENat.toENNReal_ne_top.mpr hlt_top.ne)
            (ENat.toENNReal_mono hanti)
          have hcast : ((C (l + 1)).card : ℝ) ≤ ((C (l + 2)).card : ℝ) := by
            dsimp only [C]
            rw [hC_real l, hC_real (l + 1)]
            exact hreal_le
          exact Nat.cast_le.mp hcast
    let P : ℕ → Finset (κ → ℝ) := fun j ↦ S.image (fun v ↦ π j v - π (j - 1) v)
    have hP_ne : ∀ j : ℕ, (P j).Nonempty := fun j ↦ hS.image _
    have hP_card : ∀ j ∈ Finset.Icc 1 m,
        ((P j).card : ℝ) ≤ (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal ^ 2 := by
      intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hP_sub : P j ⊆ (C j ×ˢ C (j - 1)).image (fun p ↦ p.1 - p.2) := by
        intro d hd; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
        exact Finset.mem_image.mpr ⟨(π j v, π (j - 1) v),
          Finset.mem_product.mpr ⟨(hπ_mem_dist j v (hS_sub hv)).1,
            (hπ_mem_dist (j - 1) v (hS_sub hv)).1⟩, rfl⟩
      have hcard_nat : (P j).card ≤ (C j).card ^ 2 :=
        (Finset.card_le_card hP_sub).trans (Finset.card_image_le.trans
          ((Finset.card_product _ _).trans_le
            ((Nat.mul_le_mul_left _ (hC_prev_le j hj)).trans_eq (sq _).symm)))
      have hCj_real : ((C j).card : ℝ) = (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal := by
        cases j with | zero => omega | succ k => exact hC_real k
      exact (Nat.cast_le.mpr hcard_nat).trans_eq (by rw [Nat.cast_pow, hCj_real])
    have hstep_le : ∀ j ∈ Finset.Icc 1 m,
        rademacherComplexity (P j : Set (κ → ℝ)) ≤
          (12 / √(Fintype.card κ : ℝ)) * (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
            √(Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal) := by
      intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hR : ∀ d ∈ P j, √(∑ i : κ, (d i) ^ 2) ≤ (3 * eps j * √(Fintype.card κ : ℝ)) := by
        intro d hd; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
        have hscale : eps (j - 1) = 2 * eps j := by
          dsimp [eps]; conv_rhs => rw [(Nat.sub_add_cancel hj1).symm, pow_succ]
          field_simp
        have hpt : ∀ i : κ, |(π j v - π (j - 1) v) i| ≤ 3 * eps j := fun i ↦ by
          rw [Pi.sub_apply]
          have h1 := (hπ_mem_dist j v (hS_sub hv)).2 i
          have h2 := (hπ_mem_dist (j - 1) v (hS_sub hv)).2 i
          calc |π j v i - π (j - 1) v i|
              ≤ |π j v i - v i| + |v i - π (j - 1) v i| := abs_sub_le _ _ _
            _ = |v i - π j v i| + |v i - π (j - 1) v i| := by rw [abs_sub_comm]
            _ ≤ eps j + eps (j - 1) := add_le_add h1 h2
            _ = 3 * eps j := by linarith
        have hsum : ∑ i : κ, ((π j v - π (j - 1) v) i) ^ 2 ≤
            (Fintype.card κ : ℝ) * (3 * eps j) ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ (sq_abs _).symm.trans_le
            (pow_le_pow_left₀ (abs_nonneg _) (hpt i) 2)).trans_eq (by simp)
        exact (Real.sqrt_le_sqrt hsum).trans_eq
          (by rw [Real.sqrt_mul hκ_pos.le, Real.sqrt_sq (by positivity), mul_comm])
      have hmass := rademacherComplexity_finset_le (P j) (hP_ne j) (by positivity) hR
      have hlog : Real.log ((P j).card : ℝ) ≤
          2 * Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal :=
        (Real.log_le_log (Nat.cast_pos.mpr (hP_ne j).card_pos) (hP_card j hj)).trans_eq
          (Real.log_pow _ 2)
      have hwidth : 3 * eps j = 6 * (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) := by
        dsimp [eps]; rw [pow_succ]; ring
      have hsqrt_κ : √(Fintype.card κ : ℝ) / (Fintype.card κ : ℝ) =
          (√(Fintype.card κ : ℝ))⁻¹ := by
        field_simp; exact Real.sq_sqrt hκ_pos.le
      calc rademacherComplexity (P j : Set (κ → ℝ))
          ≤ 3 * eps j * √(Fintype.card κ : ℝ) *
              √(2 * Real.log ((P j).card : ℝ)) / (Fintype.card κ : ℝ) := hmass
        _ ≤ 3 * eps j * √(Fintype.card κ : ℝ) *
              √(2 * (2 * Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal)) /
                (Fintype.card κ : ℝ) := by gcongr
        _ = (3 * eps j * 2) * (√(Fintype.card κ : ℝ) / (Fintype.card κ : ℝ)) *
              √(Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal) := by
            rw [show 2 * (2 * Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal) =
                2 ^ 2 * Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal by ring,
              Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
            ring
        _ = (12 / √(Fintype.card κ : ℝ)) * (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
              √(Real.log (empSupCoveringNumber ℱ (eps j) x : ℝ≥0∞).toReal) := by
            rw [hwidth, hsqrt_κ]; ring
    refine ⟨π m, P, hP_ne, fun v hv i ↦ (hπ_mem_dist m v (hS_sub hv)).2 i, ?_, hstep_le⟩
    intro v hvS ε
    have htel : rad ε v =
        rad ε (v - π m v) + ∑ j ∈ Finset.Icc 1 m, rad ε (π j v - π (j - 1) v) := by
      have hsum_j : (∑ j ∈ Finset.Icc 1 m, rad ε (π j v - π (j - 1) v)) =
          ∑ k ∈ Finset.range m, (rad ε (π (k + 1) v) - rad ε (π k v)) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega)
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
            by omega⟩)
          (fun j hj ↦ ?_)
        rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
        simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hsum_j, Finset.sum_range_sub (fun k ↦ rad ε (π k v)) m,
        show rad ε (π 0 v) = 0 by simp [rad, π]]
      simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [htel]
    refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
    exact Finset.le_sup' (s := P j) (rad ε) (Finset.mem_image_of_mem _ hvS)
  obtain ⟨π_m, P, hP_ne, hrem_dist, hchain_le, hstep_le⟩ := hex_chain
  have hrem_le : ∀ v ∈ S, ∀ ε : κ → ℤˣ, rad ε (v - π_m v) ≤ 2 * (c_x / (2 : ℝ) ^ (m + 1)) := by
    intro v hv ε
    have hpt : ∀ i : κ, |((ε i : ℤ) : ℝ) * (v i - π_m v i)| ≤ c_x / (2 : ℝ) ^ m := fun i ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h
      · simpa [h] using hrem_dist v hv i
      · simpa [h, abs_sub_comm] using hrem_dist v hv i
    have hbound : rad ε (v - π_m v) ≤ c_x / (2 : ℝ) ^ m := by
      calc rad ε (v - π_m v)
          ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * (v i - π_m v i)| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_abs_self _)
              (inv_nonneg.mpr hκ_pos.le)
        _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, c_x / (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr hκ_pos.le)
        _ = c_x / (2 : ℝ) ^ m := by simp [hκ_pos.ne']
    exact hbound.trans_eq (by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ, pow_succ]
      ring)
  let _ := Classical.decEq κ
  rw [rademacherComplexity_coe_finset S hS]
  have hsup_pt : ∀ ε : κ → ℤˣ, S.sup' hS (rad ε) ≤
      2 * (c_x / (2 : ℝ) ^ (m + 1)) + ∑ j ∈ Finset.Icc 1 m, (P j).sup' (hP_ne j) (rad ε) := by
    intro ε; refine Finset.sup'_le hS _ fun v hv ↦ ?_
    exact (hchain_le v hv ε).trans (add_le_add_left (hrem_le v hv ε) _)
  calc (𝔼 ε : κ → ℤˣ, S.sup' hS (rad ε))
      ≤ 𝔼 ε : κ → ℤˣ, (2 * (c_x / (2 : ℝ) ^ (m + 1)) +
          ∑ j ∈ Finset.Icc 1 m, (P j).sup' (hP_ne j) (rad ε)) :=
        Finset.expect_le_expect fun ε _ ↦ hsup_pt ε
    _ = 2 * (c_x / (2 : ℝ) ^ (m + 1)) +
          ∑ j ∈ Finset.Icc 1 m, rademacherComplexity (P j : Set (κ → ℝ)) := by
        rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
          Finset.expect_sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
          (rademacherComplexity_coe_finset (P j) (hP_ne j)).symm)
    _ ≤ 2 * (c_x / (2 : ℝ) ^ (m + 1)) +
          (12 / √(Fintype.card κ : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
            (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
              √(Real.log (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
        rw [Finset.mul_sum]
        gcongr with j hj
        exact (hstep_le j hj).trans_eq (by ring)

/-- **Discrete dyadic Dudley entropy sum bound** (Shalev-Shwartz & Ben-David, Lemma 27.4):
for any class $\mathcal{F} \subseteq (\alpha \to \mathbb{R})$ bounded by $c_x > 0$ on a sample
$x : \kappa \to \alpha$ ($|\kappa| \ge 1$) and any dyadic depth $m \ge 1$,
$\widehat{\mathfrak{R}}_x(\mathcal{F})$ is bounded by the terminal resolution $2 c_x / 2^{m+1}$
plus $(12 / \sqrt{|\kappa|}) \sum_{j=1}^m (c_x / 2^j - c_x / 2^{j+1})
\sqrt{\log N_\infty^{\mathrm{ext}}(\mathcal{F}, c_x / 2^j, x)}$. -/
theorem empiricalRademacherComplexity_le_dyadic_sum {α κ : Type*} [Fintype κ]
    (hκ : 0 < Fintype.card κ) {c_x : ℝ} (hc : 0 < c_x) (ℱ : Set (α → ℝ)) (x : κ → α)
    (hbdd : ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ c_x) {m : ℕ} (hm : 1 ≤ m) :
    empiricalRademacherComplexity ℱ x ≤
      2 * (c_x / (2 : ℝ) ^ (m + 1)) +
        (12 / Real.sqrt (Fintype.card κ : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
          (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
            Real.sqrt (Real.log
              (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
  have hterm_nn : ∀ j ∈ Finset.Icc 1 m,
      0 ≤ (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
        √(Real.log (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
    intro j _
    refine mul_nonneg ?_ (Real.sqrt_nonneg _)
    have hle : c_x / (2 : ℝ) ^ (j + 1) ≤ c_x / (2 : ℝ) ^ j :=
      div_le_div_of_nonneg_left hc.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ j))
    linarith
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · rw [empiricalRademacherComplexity_empty]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nn))
  · let T : Set (κ → ℝ) := evalSet ℱ x
    have hT_ne : T.Nonempty := evalSet_nonempty_iff.mpr hne
    obtain ⟨D, hD_cnt, hD_sub, hT_clos⟩ := TopologicalSpace.exists_countable_dense_subset T
    have hD_ne : D.Nonempty := by
      by_contra hD_empty
      rw [Set.not_nonempty_iff_eq_empty] at hD_empty
      subst hD_empty
      rw [closure_empty, Set.subset_empty_iff] at hT_clos
      exact hT_ne.ne_empty hT_clos
    let _ := Classical.decEq κ
    let rad : (κ → ℤˣ) → (κ → ℝ) → ℝ :=
      fun ε v ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * v i
    have hrad_bd : ∀ v ∈ T, ∀ ε : κ → ℤˣ, |rad ε v| ≤ c_x := by
      rintro _ ⟨f, hf, rfl⟩ ε
      calc |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)|
          ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * f (x i)| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hκ_pos)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hκ_pos.le)
        _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, c_x := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h, hbdd f hf i])
            (inv_nonneg.mpr hκ_pos.le)
        _ = c_x := by simp [hκ_pos.ne']
    have hrad_eq_D : rademacherComplexity T = rademacherComplexity D := by
      rw [rademacherComplexity_def, rademacherComplexity_def]
      refine Finset.expect_congr rfl fun ε _ ↦ ?_
      refine le_antisymm ?_ ?_
      · refine csSup_le (hT_ne.image (rad ε)) ?_
        rintro _ ⟨v, hv, rfl⟩
        obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hT_clos hv)
        have hsum_cont : ∀ U : Finset κ,
            Continuous (fun w : κ → ℝ ↦ ∑ i ∈ U, ((ε i : ℤ) : ℝ) * w i) := fun U ↦ by
          induction U using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a U ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_const.mul (continuous_apply a)).add ih
        have hcont : Continuous (rad ε) := continuous_const.mul (hsum_cont Finset.univ)
        have hbdd_D : BddAbove (rad ε '' D) :=
          ⟨c_x, fun _ ⟨w, hw, h⟩ ↦ h ▸ (le_abs_self _).trans (hrad_bd w (hD_sub hw) ε)⟩
        exact le_of_tendsto (hcont.continuousAt.tendsto.comp hu_lim)
          (Eventually.of_forall fun k ↦ le_csSup hbdd_D (Set.mem_image_of_mem _ (hu_mem k)))
      · exact csSup_le_csSup
          ⟨c_x, fun _ ⟨w, hw, h⟩ ↦ h ▸ (le_abs_self _).trans (hrad_bd w hw ε)⟩
          (hD_ne.image (rad ε)) (Set.image_mono hD_sub)
    obtain ⟨g, hg_eq⟩ := hD_cnt.exists_eq_range hD_ne
    let S : ℕ → Finset (κ → ℝ) := fun M ↦ (Finset.range (M + 1)).image g
    have hS_ne : ∀ M, (S M).Nonempty :=
      fun _ ↦ Finset.Nonempty.image Finset.nonempty_range_add_one g
    have hS_sub : ∀ M, (S M : Set (κ → ℝ)) ⊆ T := fun M v hv ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
      exact hD_sub (hg_eq ▸ Set.mem_range_self k)
    have hsup_eq : ∀ (M : ℕ) (ε : κ → ℤˣ),
        (S M).sup' (hS_ne M) (rad ε) =
          (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun k ↦ rad ε (g k) :=
      fun M ε ↦ by simp [S, Finset.sup'_image]
    have hstep : ∀ M : ℕ, rademacherComplexity (S M : Set (κ → ℝ)) ≤
        2 * (c_x / (2 : ℝ) ^ (m + 1)) +
          (12 / √(Fintype.card κ : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
            (c_x / (2 : ℝ) ^ j - c_x / (2 : ℝ) ^ (j + 1)) *
              √(Real.log (empSupCoveringNumber ℱ (c_x / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) :=
      fun M ↦ rademacherComplexity_finset_dyadic_le hκ hc hne x hbdd hm (hS_ne M) (hS_sub M)
    have htend_ε : ∀ ε : κ → ℤˣ,
        Tendsto (fun M ↦ (S M).sup' (hS_ne M) (rad ε)) atTop (𝓝 (sSup (rad ε '' D))) := by
      intro ε
      have himg_eq : rad ε '' D = Set.range fun k ↦ rad ε (g k) := by
        rw [hg_eq, ← Set.range_comp]; rfl
      simp_rw [hsup_eq]
      rw [himg_eq]
      have hbdd_range : BddAbove (Set.range fun k ↦ rad ε (g k)) :=
        ⟨c_x, fun _ ⟨k, hk⟩ ↦ hk ▸ (le_abs_self _).trans
          (hrad_bd (g k) (hD_sub (hg_eq ▸ Set.mem_range_self k)) ε)⟩
      exact tendsto_atTop_isLUB
        (fun _ _ hMN ↦ Finset.sup'_mono (fun k ↦ rad ε (g k))
          (Finset.range_mono (Nat.add_le_add_right hMN 1)) Finset.nonempty_range_add_one)
        ⟨by
          rintro _ ⟨M, rfl⟩
          exact (Finset.sup'_le_iff _ _).mpr fun k _ ↦ le_csSup hbdd_range ⟨k, rfl⟩,
         fun _ hb ↦ csSup_le (Set.range_nonempty _) fun _ ⟨k, h⟩ ↦ h ▸
           (Finset.le_sup' (fun m ↦ rad ε (g m)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
             (hb ⟨k, rfl⟩)⟩
    have htend : Tendsto (fun M ↦ rademacherComplexity (S M : Set (κ → ℝ))) atTop
        (𝓝 (rademacherComplexity D)) := by
      simp_rw [rademacherComplexity_coe_finset _ (hS_ne _)]
      rw [rademacherComplexity_def]
      simp_rw [Fintype.expect_eq_sum_div_card]
      exact (tendsto_finsetSum Finset.univ fun ε _ ↦ htend_ε ε).div_const _
    rw [empiricalRademacherComplexity_eq_rademacherComplexity]
    change rademacherComplexity T ≤ _
    rw [hrad_eq_D]
    exact le_of_tendsto htend (Eventually.of_forall hstep)

end DiscreteDudley

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity and exact sharpness witness for `maurey_sparsification`**: on
`EuclideanSpace ℝ (Fin 2)` with standard orthonormal basis vectors $e_0, e_1$, uniform weights
$w = (1/2, 1/2)$, $b = 1$, and $t = 1$, the barycenter $f = (1/2, 1/2)$ satisfies
$\|f\|^2 = 1/2$, every grid vector $y \in G_1(\mathrm{univ}, e)$ satisfies $\|f - y\|^2 \ge 1/2$,
and `maurey_sparsification` attains exact equality
$\|f - y\|^2 = ((w_0 + w_1) b^2 - \|f\|^2)/1 = 1/2$. -/
theorem maurey_sparsification_orthonormal_sharpness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
      let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
      let f : EuclideanSpace ℝ (Fin 2) := ∑ j : Fin 2, w j • e j
      (∀ j : Fin 2, ‖e j‖ ≤ (1 : ℝ)) ∧
        (∑ j : Fin 2, w j ≤ 1) ∧
        ‖f‖ ^ 2 = (1 / 2 : ℝ) ∧
        (∀ y ∈ maureyGrid (Finset.univ : Finset (Fin 2)) e 1, (1 / 2 : ℝ) ≤ ‖f - y‖ ^ 2) ∧
        (∃ y ∈ maureyGrid (Finset.univ : Finset (Fin 2)) e 1,
          ‖f - y‖ ^ 2 = ((∑ j : Fin 2, w j) * (1 : ℝ) ^ 2 - ‖f‖ ^ 2) / (1 : ℝ) ∧
          ‖f - y‖ ^ 2 = (1 / 2 : ℝ)) := by
  classical
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  let w : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) := ∑ j : Fin 2, w j • e j
  have he_norm : ∀ j : Fin 2, ‖e j‖ ≤ (1 : ℝ) := fun j ↦ by
    fin_cases j <;> simp [e]
  have hw_eq1 : ∑ j : Fin 2, w j = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [w]
  have hw_sum : ∑ j : Fin 2, w j ≤ 1 := hw_eq1.le
  have hf_coord : f 0 = 1 / 2 ∧ f 1 = 1 / 2 := by
    simp [f, w, e, Fin.sum_univ_two]
  have hf_sq : ‖f‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hf_coord.1, hf_coord.2]
    norm_num
  have hlower : ∀ y ∈ maureyGrid (Finset.univ : Finset (Fin 2)) e 1, (1 / 2 : ℝ) ≤ ‖f - y‖ ^ 2 := by
    intro y hy
    obtain ⟨k, hk_sum, rfl⟩ := (mem_maureyGrid_iff Finset.univ e 1 y).mp hy
    rw [Fin.sum_univ_two] at hk_sum
    have hk0 : k 0 = 0 ∨ k 0 = 1 := by omega
    have hk1 : k 1 = 0 ∨ k 1 = 1 := by omega
    rw [Nat.cast_one, inv_one, one_smul, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rcases hk0 with h0 | h0 <;> rcases hk1 with h1 | h1
    · simp [h0, h1, hf_coord.1, hf_coord.2]; norm_num
    · simp [h0, h1, e, hf_coord.1, hf_coord.2]; norm_num
    · simp [h0, h1, e, hf_coord.1, hf_coord.2]; norm_num
    · omega
  obtain ⟨y, hy_mem, _, _, _, hupper⟩ := maurey_sparsification
    (Finset.univ : Finset (Fin 2)) e w 1 1 le_rfl zero_le_one
    (fun _ _ ↦ by norm_num) hw_sum (fun j _ ↦ he_norm j)
  rw [Nat.cast_one] at hupper
  have hrhs_eq : ((∑ j : Fin 2, w j) * (1 : ℝ) ^ 2 - ‖f‖ ^ 2) / (1 : ℝ) = (1 / 2 : ℝ) := by
    rw [hf_sq, hw_eq1]
    norm_num
  have hupper' : ‖f - y‖ ^ 2 ≤ ((∑ j : Fin 2, w j) * (1 : ℝ) ^ 2 - ‖f‖ ^ 2) / (1 : ℝ) := by
    dsimp only [f]
    exact hupper
  have hy_eq : ‖f - y‖ ^ 2 = (1 / 2 : ℝ) :=
    le_antisymm (hupper'.trans_eq hrhs_eq) (hlower y hy_mem)
  exact ⟨inferInstance, he_norm, hw_sum, hf_sq, hlower,
    ⟨y, hy_mem, hy_eq.trans hrhs_eq.symm, hy_eq⟩⟩

/-- **Non-vacuity and active two-point witness for `empiricalRademacherComplexity_le_dyadic_sum`**:
on `Fin 2` with sample `id`, $c_x = 1$, $m = 1$, and $\mathcal{F} = \{![1, -1], ![-1, 1]\}$,
$\widehat{\mathfrak{R}}_{\mathrm{id}}(\mathcal{F}) = 1/2 > 0$,
$N_\infty^{\mathrm{ext}}(\mathcal{F}, 1/2, \mathrm{id}) = 2$, and the discrete dyadic Dudley entropy
bound holds with explicit positive slack $(3 / \sqrt{2})\sqrt{\log 2}$. -/
theorem dyadic_dudley_witness_fin2 :
    let f₀ : Fin 2 → ℝ := ![1, -1]
    let f₁ : Fin 2 → ℝ := ![-1, 1]
    let ℱ : Set (Fin 2 → ℝ) := {f₀, f₁}
    let x : Fin 2 → Fin 2 := id
    (∀ f ∈ ℱ, ∀ i : Fin 2, |f (x i)| ≤ (1 : ℝ)) ∧
      empiricalRademacherComplexity ℱ x = (1 / 2 : ℝ) ∧
      empSupCoveringNumber ℱ (1 / 2 : ℝ) x = 2 ∧
      empiricalRademacherComplexity ℱ x ≤
        2 * ((1 : ℝ) / (2 : ℝ) ^ (1 + 1)) +
          (12 / Real.sqrt (2 : ℝ)) * ∑ j ∈ Finset.Icc 1 1,
            ((1 : ℝ) / (2 : ℝ) ^ j - (1 : ℝ) / (2 : ℝ) ^ (j + 1)) *
              Real.sqrt (Real.log
                (empSupCoveringNumber ℱ ((1 : ℝ) / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal) := by
  let f₀ : Fin 2 → ℝ := ![1, -1]
  let f₁ : Fin 2 → ℝ := ![-1, 1]
  let ℱ : Set (Fin 2 → ℝ) := {f₀, f₁}
  let x : Fin 2 → Fin 2 := id
  have hbdd : ∀ f ∈ ℱ, ∀ i : Fin 2, |f (x i)| ≤ (1 : ℝ) := by
    rintro f (rfl | rfl) i <;> fin_cases i <;> simp [f₀, f₁, x]
  have hrad : empiricalRademacherComplexity ℱ x = (1 / 2 : ℝ) := by
    let _ : DecidableEq (Fin 2 → ℝ) := Classical.decEq (Fin 2 → ℝ)
    let ℱ_fin : Finset (Fin 2 → ℝ) := {f₀, f₁}
    have hℱ_ne : ℱ_fin.Nonempty := ⟨f₀, Finset.mem_insert_self _ _⟩
    have hℱ_coe : (ℱ_fin : Set (Fin 2 → ℝ)) = ℱ := by
      ext f; simp [ℱ_fin, ℱ]
    have hsup2 : ∀ g : (Fin 2 → ℝ) → ℝ, ℱ_fin.sup' hℱ_ne g = max (g f₀) (g f₁) :=
      fun g ↦ by simp [ℱ_fin, Finset.sup'_insert]
    have huniv_eq : @Finset.univ (Fin 2 → ℤˣ)
        (@Pi.instFintype (Fin 2) (fun _ ↦ ℤˣ) (Classical.decEq (Fin 2)) _ _) = Finset.univ := by
      ext; simp
    rw [← hℱ_coe, empiricalRademacherComplexity_def, huniv_eq]
    simp_rw [← Finset.sup'_eq_csSup_image ℱ_fin hℱ_ne, Fintype.card_fin]
    let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun ε ↦ (ε 0, ε 1)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ε ↦ by ext i; fin_cases i <;> rfl }
    rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), Fintype.expect_eq_sum_div_card]
    have huniv2 : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    have hcard : (Fintype.card (ℤˣ × ℤˣ) : ℝ) = 4 := by norm_num
    have hval : ∀ u v : ℤˣ,
        ℱ_fin.sup' hℱ_ne (fun f ↦
          ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, ((e (u, v) i : ℤ) : ℝ) * f (x i)) =
          max (((u : ℤ) : ℝ) - ((v : ℤ) : ℝ)) (((v : ℤ) : ℝ) - ((u : ℤ) : ℝ)) / 2 := by
      intro u v
      rw [hsup2, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [e, f₀, f₁, x]
      simp only [Equiv.coe_fn_mk, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> norm_num
    rw [hcard, Fintype.sum_prod_type, huniv2, Finset.sum_pair hne]
    simp_rw [Finset.sum_pair hne, hval]
    norm_num
  have hcov : empSupCoveringNumber ℱ (1 / 2 : ℝ) x = 2 := by
    refine le_antisymm ?_ ?_
    · have hex_C : ∃ C : Finset (Fin 2 → ℝ), C.card ≤ 2 ∧
          ∀ f ∈ ℱ, ∃ c ∈ C, ∀ i : Fin 2, ‖f (x i) - c i‖ ≤ max (1 / 2 : ℝ) 0 := by
        classical
        let C : Finset (Fin 2 → ℝ) := {f₀, f₁}
        refine ⟨C, Finset.card_le_two, ?_⟩
        rintro f (rfl | rfl)
        · exact ⟨f₀, Finset.mem_insert_self _ _, fun i ↦ by simp [x]⟩
        · exact ⟨f₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun i ↦ by simp [x]⟩
      obtain ⟨C, hC_card, hC_net⟩ := hex_C
      exact (empSupCoveringNumber_le_of_net C hC_net).trans (ENat.natCast_le_natCast.mpr hC_card)
    · by_contra hlt
      push Not at hlt
      have hle1 : empSupCoveringNumber ℱ (1 / 2 : ℝ) x ≤ 1 := Order.le_of_lt_add_one hlt
      obtain ⟨C, hC_card, hC_net⟩ := (empSupCoveringNumber_le_iff ℱ (1 / 2 : ℝ) x 1).mp hle1
      obtain ⟨c₀, hc₀, hd₀⟩ := hC_net f₀ (Or.inl rfl)
      obtain ⟨c₁, hc₁, hd₁⟩ := hC_net f₁ (Or.inr rfl)
      have hc_eq : c₀ = c₁ := Finset.card_le_one.mp hC_card c₀ hc₀ c₁ hc₁
      subst hc_eq
      have h0 : |1 - c₀ 0| ≤ 1 / 2 := by
        simpa [f₀, x, Real.norm_eq_abs] using hd₀ 0
      have h1 : |-1 - c₀ 0| ≤ 1 / 2 := by
        simpa [f₁, x, Real.norm_eq_abs] using hd₁ 0
      have htri : (2 : ℝ) ≤ |1 - c₀ 0| + |-1 - c₀ 0| := by
        have hsub := abs_sub_le (1 : ℝ) (c₀ 0) (-1)
        rw [abs_sub_comm (c₀ 0) (-1)] at hsub
        norm_num at hsub
        linarith
      linarith
  have hdud := empiricalRademacherComplexity_le_dyadic_sum (by decide : 0 < Fintype.card (Fin 2))
    zero_lt_one ℱ x hbdd (by decide : 1 ≤ 1)
  simpa only [Fintype.card_fin] using (⟨hbdd, hrad, hcov, hdud⟩ :
    (∀ f ∈ ℱ, ∀ i : Fin 2, |f (x i)| ≤ (1 : ℝ)) ∧
      empiricalRademacherComplexity ℱ x = (1 / 2 : ℝ) ∧
      empSupCoveringNumber ℱ (1 / 2 : ℝ) x = 2 ∧
      empiricalRademacherComplexity ℱ x ≤
        2 * ((1 : ℝ) / (2 : ℝ) ^ (1 + 1)) +
          (12 / Real.sqrt (2 : ℝ)) * ∑ j ∈ Finset.Icc 1 1,
            ((1 : ℝ) / (2 : ℝ) ^ j - (1 : ℝ) / (2 : ℝ) ^ (j + 1)) *
              Real.sqrt (Real.log
                (empSupCoveringNumber ℱ ((1 : ℝ) / (2 : ℝ) ^ j) x : ℝ≥0∞).toReal))

end Witnesses

end ProbabilityTheory
