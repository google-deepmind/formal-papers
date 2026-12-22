module

public import PaperLib.Statistics.Asymptotic.UStatistic

import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Empirical Increasing-Tuple $U$-Statistics, Sparse Variance, and Fourth Central Moments

Finite-sample moment and concentration inequalities for empirical increasing-tuple $U$-statistics
$U_{n, d}(h; x) = \binom{n}{d}^{-1} \sum_{e: \mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n}
h(x \circ e)$: incidence counts on `Fin d ↪o Fin n`, equivalence with `orderedUStatistic` for
symmetric kernels (`IsSymmetricKernel`), sparse graphical-model variance bounds over overlapping
order embeddings, graph-theoretic four-tuple overlap counting yielding exact $O(n^{-2})$ fourth
central moment bounds for all $1 \le d \le n$, Markov tail and maximal deviation union bounds
across $p$ coordinates, and explicit Rademacher non-vacuity, tightness, and sharpness witnesses.

## Main declarations

- Sec. 1: `card_orderEmbedding_fin`,
  `card_orderEmbedding_mem_range`, `empiricalUStat`, `empiricalUStat_eq_orderedUStatistic`,
  `measurable_empiricalUStat`, `memLp_empiricalUStat`, `integrable_empiricalUStat`,
  `integral_empiricalUStat_eq`.
- Sec. 2: `overlappingOrderEmbPairs`,
  `card_overlappingOrderEmbPairs_le_pow`, `variance_sum_orderEmbedding_le_mul_choose_sq`,
  `variance_sum_orderEmbedding_le_pow_mul`, `variance_sum_orderEmbedding_le_two_mul_pow_mul`,
  `variance_sum_orderEmbedding_le_of_indepFun`, `integral_sq_sum_orderEmbedding_le_pow_mul`,
  `variance_avg_orderEmbedding_le`, `variance_empiricalUStat_le`.
- Sec. 3: `HasNonIsolatedOverlap`,
  `nonIsolatedFourTuples`, `card_nonIsolatedFourTuples_le_nat`,
  `card_nonIsolatedFourTuples_le_real`, `card_nonIsolatedFourTuples_div_le`,
  `card_nonIsolatedFourTuples_div_le_seven`.
- Sec. 4:
  `integral_pow_four_sum_orderEmbedding_le_card`, `integral_pow_four_avg_orderEmbedding_le`,
  `integral_prod_fin4_eq_zero_of_not_hasNonIsolatedOverlap`, `integral_sub_pow_four_le_sixteen_mul`,
  `integral_empiricalUStat_sub_pow_four_le`, `integral_empiricalUStat_sub_pow_four_le_seven`,
  `integral_empiricalUStat_sub_pow_four_le_of_uncentered`,
  `integral_empiricalUStat_sub_pow_four_pi_le`, `measureReal_abs_empiricalUStat_sub_ge_le`,
  `measureReal_abs_empiricalUStat_sub_ge_le_seven`,
  `measureReal_exists_abs_empiricalUStat_sub_ge_le`.
- Sec. 5:
  `exists_empiricalUStat_fourth_moment_witness`, `exists_variance_sum_orderEmbedding_tight_witness`,
  `empiricalUStat_const_lt_witness`, `empiricalUStat_ne_orderedUStatistic_of_not_symmetric`.

## References

* Jakob R. Juergens, *Jackknife Variance Estimation for Hájek-Dominated Generalized
  U-Statistics*, arXiv:2509.12356 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Order-Embedding Combinatorics and `empiricalUStat` -/

section OrderEmbeddingCombinatorics

private lemma card_image_inj {d n : ℕ} {f : Fin d → Fin n} (hf : Function.Injective f) :
    (Finset.univ.image f).card = d := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma image_orderEmbOfFin {d n : ℕ} {s : Finset (Fin n)} (hs : s.card = d) :
    Finset.univ.image (s.orderEmbOfFin hs) = s := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

private lemma disjoint_image_univ_iff_range {d n : ℕ} (e₁ e₂ : Fin d ↪o Fin n) :
    Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂) ↔
      Disjoint (Set.range e₁) (Set.range e₂) := by
  rw [← Finset.disjoint_coe]; simp [Finset.coe_image]

private lemma mul_choose_eq_mul_choose_pred {d n : ℕ} (hd : 1 ≤ d) :
    d * n.choose d = n * (n - 1).choose (d - 1) := by
  cases n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
  | succ m => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
              simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private lemma choose_pred_eq_real {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((n - 1).choose (d - 1) : ℝ) = (d : ℝ) * (n.choose d : ℝ) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) = (d : ℝ) * (n.choose d : ℝ) := by
    exact_mod_cast (mul_choose_eq_mul_choose_pred hd).symm
  field_simp [hn_ne]; linarith

private lemma mul_choose_pred_sq_le_pow {d n : ℕ} (hd : 1 ≤ d) :
    n * (n - 1).choose (d - 1) ^ 2 ≤ n ^ (2 * d - 1) := by
  have hf := Nat.factorial_pos (d - 1)
  have hch : (n - 1).choose (d - 1) ≤ n ^ (d - 1) :=
    (Nat.le_of_mul_le_mul_left (((Nat.descFactorial_eq_factorial_mul_choose (n - 1) (d - 1)).symm ▸
      Nat.descFactorial_le_pow (n - 1) (d - 1)).trans (Nat.le_mul_of_pos_left _ hf)) hf).trans
      (Nat.pow_le_pow_left (Nat.sub_le n 1) _)
  exact (Nat.mul_le_mul_left n (Nat.pow_le_pow_left hch 2)).trans_eq <| by
    rw [← pow_mul, mul_comm (d - 1) 2, ← pow_succ', ← show 2 * (d - 1) + 1 = 2 * d - 1 by omega]

private def orderEmbFinEquivPowersetCard (d n : ℕ) : (Fin d ↪o Fin n) ≃
    {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard d} where
  toFun e := ⟨Finset.univ.image e,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_image_inj e.injective⟩⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv e := (Finset.orderEmbOfFin_unique' (card_image_inj e.injective) fun i ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm
  right_inv s := Subtype.ext (image_orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2)

/-- The cardinality of $\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n$ is $\binom{n}{d}$. -/
@[simp, grind =] theorem card_orderEmbedding_fin (d n : ℕ) :
    Fintype.card (Fin d ↪o Fin n) = n.choose d := by
  rw [Fintype.card_congr (orderEmbFinEquivPowersetCard d n), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact incidence count: for $d \ge 1$ and $x \in \mathrm{Fin}\,n$, precisely
$\binom{n - 1}{d - 1}$ strictly increasing $d$-tuples contain $x$. -/
theorem card_orderEmbedding_mem_range {d n : ℕ} (hd : 1 ≤ d) (x : Fin n) :
    (Finset.univ.filter fun e : Fin d ↪o Fin n ↦ x ∈ Finset.univ.image e).card =
      (n - 1).choose (d - 1) := by
  rw [← show (Finset.univ.erase x : Finset (Fin n)).card = n - 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin],
    ← Finset.card_powersetCard]
  refine Finset.card_nbij (fun e ↦ (Finset.univ.image e).erase x) (fun e he ↦ ?_)
    (fun e₁ he₁ e₂ he₂ hEq ↦ (orderEmbFinEquivPowersetCard d n).injective <| Subtype.ext <| by
      dsimp only at hEq; change Finset.univ.image e₁ = Finset.univ.image e₂
      rw [← Finset.insert_erase (Finset.mem_filter.mp he₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp he₂).2, hEq]) (fun t ht ↦ ?_)
  · exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase x (Finset.subset_univ _), by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, card_image_inj e.injective]⟩)
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at ht
    have hx_not : x ∉ t := fun hm ↦ (Finset.mem_erase.mp (ht.1 hm)).1 rfl
    have hc : (insert x t).card = d := by rw [Finset.card_insert_of_notMem hx_not, ht.2]; omega
    exact ⟨(insert x t).orderEmbOfFin hc, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [image_orderEmbOfFin hc]; exact Finset.mem_insert_self x t⟩),
      by dsimp only; rw [image_orderEmbOfFin hc, Finset.erase_insert hx_not]⟩

/-- Empirical increasing-tuple $U$-statistic of degree $d$ ($0$ when $n < d$):
$U_{n, d}(h; x) = \binom{n}{d}^{-1} \sum_{e : \mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n}
h(x \circ e)$. -/
noncomputable def empiricalUStat {S : Type*} (d : ℕ) {n : ℕ} (h : (Fin d → S) → ℝ)
    (x : Fin n → S) : ℝ :=
  ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, h (x ∘ e)

lemma empiricalUStat_def {S : Type*} (d : ℕ) {n : ℕ} (h : (Fin d → S) → ℝ) (x : Fin n → S) :
    empiricalUStat d h x = ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, h (x ∘ e) := rfl

section AlgebraicAPI
variable {S : Type*} {d n : ℕ}
@[simp, grind =] theorem empiricalUStat_of_lt (hdn : n < d) (h : (Fin d → S) → ℝ)
    (x : Fin n → S) : empiricalUStat d h x = 0 := by
  rw [empiricalUStat_def, Nat.choose_eq_zero_of_lt hdn, Nat.cast_zero, inv_zero, zero_mul]

@[simp] theorem empiricalUStat_zero (h : (Fin 0 → S) → ℝ) (x : Fin n → S) :
    empiricalUStat 0 h x = h Fin.elim0 := by
  rw [empiricalUStat_def, Nat.choose_zero_right, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single (Fin.castLEOrderEmb (Nat.zero_le n))
      (fun _ _ hne ↦ absurd (DFunLike.ext _ _ fun i ↦ Fin.elim0 i) hne) (by simp)]
  exact congrArg h (funext fun i ↦ Fin.elim0 i)

@[simp] theorem empiricalUStat_const (hdn : d ≤ n) (c : ℝ) (x : Fin n → S) :
    empiricalUStat d (fun _ : Fin d → S ↦ c) x = c := by
  rw [empiricalUStat_def, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'), one_mul]

/-- Additivity of `empiricalUStat` in the kernel. -/
theorem empiricalUStat_add (d : ℕ) (h₁ h₂ : (Fin d → S) → ℝ) (x : Fin n → S) :
    empiricalUStat d (fun y ↦ h₁ y + h₂ y) x = empiricalUStat d h₁ x + empiricalUStat d h₂ x := by
  simp only [empiricalUStat_def, Finset.sum_add_distrib, mul_add]

/-- Subtraction of `empiricalUStat` in the kernel. -/
theorem empiricalUStat_sub (d : ℕ) (h₁ h₂ : (Fin d → S) → ℝ) (x : Fin n → S) :
    empiricalUStat d (fun y ↦ h₁ y - h₂ y) x = empiricalUStat d h₁ x - empiricalUStat d h₂ x := by
  simp only [empiricalUStat_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `empiricalUStat` in the kernel. -/
theorem empiricalUStat_smul (d : ℕ) (a : ℝ) (h : (Fin d → S) → ℝ) (x : Fin n → S) :
    empiricalUStat d (fun y ↦ a * h y) x = a * empiricalUStat d h x := by
  rw [empiricalUStat_def, empiricalUStat_def, ← Finset.mul_sum, mul_left_comm]

/-- For $d \le n$, subtracting a constant shifts `empiricalUStat` by $-c$. -/
theorem empiricalUStat_sub_const (hdn : d ≤ n) (h : (Fin d → S) → ℝ) (c : ℝ) (x : Fin n → S) :
    empiricalUStat d (fun y ↦ h y - c) x = empiricalUStat d h x - c := by
  rw [empiricalUStat_sub, empiricalUStat_const hdn]
end AlgebraicAPI

private noncomputable def embEquivOrderEmbProdPerm (d n : ℕ) :
    (Fin d ↪ Fin n) ≃ (Fin d ↪o Fin n) × Equiv.Perm (Fin d) where
  toFun e := let s := Finset.univ.image e; let hs := card_image_inj e.injective
    (s.orderEmbOfFin hs, (Equiv.ofBijective (fun i : Fin d ↦ (⟨e i, Finset.mem_image_of_mem _
      (Finset.mem_univ i)⟩ : s)) ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦
      by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩).trans
        (s.orderIsoOfFin hs).toEquiv.symm)
  invFun p := p.2.toEmbedding.trans p.1.toEmbedding
  left_inv e := DFunLike.ext _ _ fun i ↦ congrArg Subtype.val <|
    ((Finset.univ.image e).orderIsoOfFin (card_image_inj e.injective)).apply_symm_apply
      ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  right_inv p := by
    rcases p with ⟨e₀, π⟩; let e := π.toEmbedding.trans e₀.toEmbedding
    have himg : Finset.univ.image e = Finset.univ.image e₀ := by
      ext y; simp only [e, Finset.mem_image, Finset.mem_univ, true_and,
        Function.Embedding.trans_apply, Equiv.toEmbedding_apply, RelEmbedding.coe_toEmbedding]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨π.symm j, by simpa using hj⟩⟩
    have hs : (Finset.univ.image e).card = d := himg ▸ card_image_inj e₀.injective
    have he₀ : (Finset.univ.image e).orderEmbOfFin hs = e₀ := (Finset.orderEmbOfFin_unique' hs
      fun i ↦ by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)).symm
    refine Prod.ext he₀ (Equiv.ext fun i ↦ e₀.injective ?_)
    have hco (k : Fin d) : (((Finset.univ.image e).orderIsoOfFin hs) k).val = e₀ k := by
      change (Finset.univ.image e).orderEmbOfFin hs k = e₀ k; rw [he₀]
    exact (hco _).symm.trans <| congrArg Subtype.val <| ((Finset.univ.image e).orderIsoOfFin
      hs).apply_symm_apply ⟨e₀ (π i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

/-- Bridge to Hoeffding's `orderedUStatistic`: for every symmetric kernel $h$ and $d, n \in
\mathbb{N}$ (including $n < d$ and $d = 0$), `empiricalUStat d h x = orderedUStatistic h x`. -/
theorem empiricalUStat_eq_orderedUStatistic {S : Type*} {d n : ℕ} {h : (Fin d → S) → ℝ}
    (hh : IsSymmetricKernel h) (x : Fin n → S) : empiricalUStat d h x = orderedUStatistic h x := by
  by_cases hdn : d ≤ n
  · let Φ := embEquivOrderEmbProdPerm d n
    have hsum : ∑ e : Fin d ↪ Fin n, h (x ∘ e) =
        (d.factorial : ℝ) * ∑ e₀ : Fin d ↪o Fin n, h (x ∘ e₀) := by
      rw [Fintype.sum_equiv Φ (fun e ↦ h (x ∘ e))
          (fun p ↦ h (x ∘ (p.2.toEmbedding.trans p.1.toEmbedding))) (fun e ↦ by
            congr 1; exact congrArg (x ∘ ·) (congrArg DFunLike.coe (Φ.left_inv e).symm)),
        Fintype.sum_prod_type]
      simp_rw [show ∀ (e₀ : Fin d ↪o Fin n) (π : Equiv.Perm (Fin d)),
          h (x ∘ (π.toEmbedding.trans e₀.toEmbedding)) = h (x ∘ e₀) from fun e₀ π ↦ hh π (x ∘ e₀),
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [empiricalUStat_def, orderedUStatistic_def, smul_eq_mul, Fintype.card_congr Φ,
      Fintype.card_prod, card_orderEmbedding_fin, Fintype.card_perm, Fintype.card_fin, hsum]
    push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d),
      Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne']
  · have : IsEmpty (Fin d ↪ Fin n) := ⟨fun e ↦ by
      have := Fintype.card_le_of_injective e e.injective; simp at this; omega⟩
    rw [empiricalUStat_of_lt (Nat.lt_of_not_ge hdn), orderedUStatistic_of_isEmpty]

/-- Measurability of `empiricalUStat` under measurable kernel and coordinate maps. -/
theorem measurable_empiricalUStat {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {d n : ℕ} {h : (Fin d → S) → ℝ} (hh : Measurable h) {X : Fin n → Ω → S}
    (hX : ∀ i : Fin n, Measurable (X i)) :
    Measurable (fun ω ↦ empiricalUStat d h (fun i ↦ X i ω)) :=
  measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
    hh.comp (measurable_pi_iff.mpr fun i ↦ hX (e i)))

section Regularity
variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d n : ℕ}
  {h : (Fin d → S) → ℝ} {X : Fin n → Ω → S}
/-- If every tuple evaluation lies in $L^p(P)$, then so does `empiricalUStat`. -/
theorem memLp_empiricalUStat {p : ℝ≥0∞}
    (hmem : ∀ e : Fin d ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ X (e i) ω)) p P) :
    MemLp (fun ω ↦ empiricalUStat d h (fun i ↦ X i ω)) p P := by
  simpa only [empiricalUStat_def, Function.comp_def] using
    (memLp_finsetSum Finset.univ fun e _ ↦ hmem e).const_mul ((n.choose d : ℝ)⁻¹)

/-- Integrability of `empiricalUStat` when each tuple evaluation is integrable. -/
theorem integrable_empiricalUStat
    (hint : ∀ e : Fin d ↪o Fin n, Integrable (fun ω ↦ h (fun i ↦ X (e i) ω)) P) :
    Integrable (fun ω ↦ empiricalUStat d h (fun i ↦ X i ω)) P := by
  simpa only [empiricalUStat_def, Function.comp_def] using
    (integrable_finsetSum Finset.univ fun e _ ↦ hint e).const_mul ((n.choose d : ℝ)⁻¹)

/-- Expectation of `empiricalUStat` ($d \le n$) under common mean $\mu$. -/
theorem integral_empiricalUStat_eq (hdn : d ≤ n) {μ : ℝ}
    (hint : ∀ e : Fin d ↪o Fin n, Integrable (fun ω ↦ h (fun i ↦ X (e i) ω)) P)
    (hmean : ∀ e : Fin d ↪o Fin n, ∫ ω, h (fun i ↦ X (e i) ω) ∂P = μ) :
    ∫ ω, empiricalUStat d h (fun i ↦ X i ω) ∂P = μ := by
  have hne : (n.choose d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne'
  simp only [empiricalUStat_def, Function.comp_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun e _ ↦ hint e]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
end Regularity
end OrderEmbeddingCombinatorics

/-! ### 2. Sparse Graphical-Model Variance Bound over `Fin d ↪o Fin n` -/

section SparseVariance

/-- Ordered overlapping pairs of strictly increasing maps $\mathrm{Fin}\,d \hookrightarrow_o
\mathrm{Fin}\,n$. -/
noncomputable def overlappingOrderEmbPairs (d n : ℕ) :
    Finset ((Fin d ↪o Fin n) × (Fin d ↪o Fin n)) :=
  Finset.univ.filter fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)

lemma overlappingOrderEmbPairs_def (d n : ℕ) : overlappingOrderEmbPairs d n =
    Finset.univ.filter fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2) := rfl

@[simp, grind =] lemma mem_overlappingOrderEmbPairs_iff {d n : ℕ}
    {p : (Fin d ↪o Fin n) × (Fin d ↪o Fin n)} :
    p ∈ overlappingOrderEmbPairs d n ↔ ¬ Disjoint (Set.range p.1) (Set.range p.2) := by
  simp [overlappingOrderEmbPairs_def, disjoint_image_univ_iff_range]

/-- For $d \ge 1$ and fixed $e_1$, at most $d \binom{n - 1}{d - 1}$ tuples overlap $e_1$. -/
theorem card_orderEmbedding_overlapping_le {d n : ℕ} (hd : 1 ≤ d) (e₁ : Fin d ↪o Fin n) :
    (Finset.univ.filter fun e₂ : Fin d ↪o Fin n ↦
        ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card ≤
      d * (n - 1).choose (d - 1) := by
  classical
  have hsub : (Finset.univ.filter fun e₂ : Fin d ↪o Fin n ↦
      ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) ⊆ Finset.univ.biUnion
        (fun r : Fin d ↦ Finset.univ.filter fun e₂ ↦ e₁ r ∈ Finset.univ.image e₂) := fun e₂ he ↦ by
    obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv1
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩⟩
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans_eq <|
    (Finset.sum_congr rfl fun r _ ↦ card_orderEmbedding_mem_range hd (e₁ r)).trans
      (by simp [Finset.sum_const])

/-- Overlapping-pair count: $\le d \binom{n}{d} \binom{n - 1}{d - 1}$. -/
theorem card_overlappingOrderEmbPairs_le_mul_choose {d n : ℕ} (hd : 1 ≤ d) :
    (overlappingOrderEmbPairs d n).card ≤ d * n.choose d * (n - 1).choose (d - 1) := by
  rw [show (overlappingOrderEmbPairs d n).card = ∑ e₁ : Fin d ↪o Fin n, (Finset.univ.filter
      fun e₂ : Fin d ↪o Fin n ↦ ¬ Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)).card by
    rw [← Finset.card_sigma]
    exact Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by simp_all [overlappingOrderEmbPairs])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨e₁, e₂⟩ hm ↦ ⟨(e₁, e₂), by simp_all [overlappingOrderEmbPairs], rfl⟩)]
  exact (Finset.sum_le_sum fun e₁ _ ↦ card_orderEmbedding_overlapping_le hd e₁).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, smul_eq_mul]; ring

/-- Equivalent count: $\le n \binom{n - 1}{d - 1}^2$. -/
theorem card_overlappingOrderEmbPairs_le_mul_choose_sq {d n : ℕ} (hd : 1 ≤ d) :
    (overlappingOrderEmbPairs d n).card ≤ n * (n - 1).choose (d - 1) ^ 2 :=
  (card_overlappingOrderEmbPairs_le_mul_choose hd).trans_eq <| by
    rw [mul_choose_eq_mul_choose_pred hd]; ring

/-- Sharp power bound with constant $1$: $\le n^{2d - 1}$. -/
theorem card_overlappingOrderEmbPairs_le_pow {d n : ℕ} (hd : 1 ≤ d) :
    (overlappingOrderEmbPairs d n).card ≤ n ^ (2 * d - 1) :=
  (card_overlappingOrderEmbPairs_le_mul_choose_sq hd).trans (mul_choose_pred_sq_le_pow hd)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d n : ℕ}
  {Y : (Fin d ↪o Fin n) → Ω → ℝ} {V : ℝ}

section CovarianceBounds
variable [IsFiniteMeasure P] (hd : 1 ≤ d) (hY : ∀ e, MemLp (Y e) 2 P)
  (hcov : ∀ e f : Fin d ↪o Fin n, Disjoint (Set.range e) (Set.range f) → cov[Y e, Y f; P] = 0)
  (hV0 : 0 ≤ V) (hV : ∀ e, Var[Y e; P] ≤ V)
include hd hY hcov hV0 hV

/-- Sparse graphical-model variance bound: $\mathrm{Var}(\sum_e Y_e) \le
n \binom{n - 1}{d - 1}^2 V$. -/
theorem variance_sum_orderEmbedding_le_mul_choose_sq :
    Var[fun ω ↦ ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤
      (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) ^ 2 * V := by
  let q : (Fin d ↪o Fin n) × (Fin d ↪o Fin n) → Prop :=
    fun p ↦ ¬ Disjoint (Finset.univ.image p.1) (Finset.univ.image p.2)
  rw [variance_fun_sum hY, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ q]
  have hzero : (∑ p ∈ Finset.univ.filter (fun p ↦ ¬ q p), cov[Y p.1, Y p.2; P]) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ hcov p.1 p.2 <| (disjoint_image_univ_iff_range p.1 p.2).mp
      (not_not.mp (Finset.mem_filter.mp hp).2)
  rw [hzero, add_zero]
  have hcard : ((overlappingOrderEmbPairs d n).card : ℝ) ≤
      (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) ^ 2 := by
    exact_mod_cast card_overlappingOrderEmbPairs_le_mul_choose_sq (d := d) (n := n) hd
  change ∑ p ∈ overlappingOrderEmbPairs d n, cov[Y p.1, Y p.2; P] ≤ _
  refine (Finset.sum_le_sum (g := fun _ ↦ V) fun p _ ↦ ?_).trans
    (by simpa [Finset.sum_const] using mul_le_mul_of_nonneg_right hcard hV0)
  have h0 := variance_nonneg (Y p.1 - Y p.2) P
  rw [variance_sub (hY p.1) (hY p.2)] at h0; linarith [hV p.1, hV p.2]

/-- Tight sparse variance bound with constant $1$: $\mathrm{Var}(\sum_e Y_e) \le n^{2d - 1} V$. -/
theorem variance_sum_orderEmbedding_le_pow_mul :
    Var[fun ω ↦ ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤ (n : ℝ) ^ (2 * d - 1) * V :=
  (variance_sum_orderEmbedding_le_mul_choose_sq hd hY hcov hV0 hV).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast mul_choose_pred_sq_le_pow (d := d) (n := n) hd)
      hV0

/-- Sparse variance bound with constant $2$: $\mathrm{Var}(\sum_e Y_e) \le 2 n^{2d - 1} V$. -/
theorem variance_sum_orderEmbedding_le_two_mul_pow_mul :
    Var[fun ω ↦ ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤ 2 * (n : ℝ) ^ (2 * d - 1) * V := by
  linarith [variance_sum_orderEmbedding_le_pow_mul hd hY hcov hV0 hV,
    mul_nonneg (pow_nonneg (Nat.cast_nonneg n) (2 * d - 1)) hV0]
end CovarianceBounds

/-- Pairwise-independence (`IndepFun`) specialization of the sparse variance bound. -/
theorem variance_sum_orderEmbedding_le_of_indepFun [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (hY : ∀ e, MemLp (Y e) 2 P)
    (hind : ∀ e f : Fin d ↪o Fin n, Disjoint (Set.range e) (Set.range f) → Y e ⟂ᵢ[P] Y f)
    (hV0 : 0 ≤ V) (hV : ∀ e, Var[Y e; P] ≤ V) :
    Var[fun ω ↦ ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤ (n : ℝ) ^ (2 * d - 1) * V :=
  variance_sum_orderEmbedding_le_pow_mul hd hY
    (fun e f hdisj ↦ (hind e f hdisj).covariance_eq_zero (hY e) (hY f)) hV0 hV

/-- Zero-mean $L^2$ specialization: $\int (\sum_e Y_e)^2\,\mathrm{d}P \le n^{2d - 1} V$. -/
theorem integral_sq_sum_orderEmbedding_le_pow_mul [IsProbabilityMeasure P] (hd : 1 ≤ d)
    (hY : ∀ e, MemLp (Y e) 2 P) (hmean : ∀ e, ∫ ω, Y e ω ∂P = 0)
    (hcov : ∀ e f : Fin d ↪o Fin n, Disjoint (Set.range e) (Set.range f) → cov[Y e, Y f; P] = 0)
    (hV0 : 0 ≤ V) (hV : ∀ e, ∫ ω, (Y e ω) ^ 2 ∂P ≤ V) :
    ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 2 ∂P ≤ (n : ℝ) ^ (2 * d - 1) * V := by
  have hsum_mean : ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun e _ ↦ (hY e).integrable one_le_two]
    exact Finset.sum_eq_zero fun e _ ↦ hmean e
  rw [show ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 2 ∂P = Var[fun ω ↦ ∑ e, Y e ω; P] by
    rw [variance_eq_integral (memLp_finsetSum Finset.univ fun e _ ↦ hY e).aemeasurable,
      hsum_mean]; simp]
  exact variance_sum_orderEmbedding_le_pow_mul hd hY hcov hV0 fun e ↦ by
    rw [variance_eq_integral (hY e).aemeasurable, hmean e]; simpa using hV e

/-- Exact $O(d^2 / n)$ variance bound for the $\binom{n}{d}^{-1}$-averaged sum ($1 \le d \le n$). -/
theorem variance_avg_orderEmbedding_le [IsFiniteMeasure P] (hd : 1 ≤ d) (hdn : d ≤ n)
    (hY : ∀ e, MemLp (Y e) 2 P)
    (hcov : ∀ e f : Fin d ↪o Fin n, Disjoint (Set.range e) (Set.range f) → cov[Y e, Y f; P] = 0)
    (hV : ∀ e, Var[Y e; P] ≤ V) :
    Var[fun ω ↦ ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, Y e ω; P] ≤
      ((d : ℝ) ^ 2 / (n : ℝ)) * V := by
  have hV0 : 0 ≤ V := (variance_nonneg (Y (Fin.castLEOrderEmb hdn)) P).trans (hV _)
  rw [variance_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (variance_sum_orderEmbedding_le_mul_choose_sq hd hY hcov hV0 hV) (sq_nonneg _)).trans_eq ?_
  rw [choose_pred_eq_real hd (le_trans hd hdn)]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.choose_pos hdn).ne']

/-- Exact $O(d^2 / n)$ variance bound for `empiricalUStat` under `iIndepFun` observations. -/
theorem variance_empiricalUStat_le {S : Type*} [MeasurableSpace S] [IsProbabilityMeasure P]
    (hd : 1 ≤ d) (hdn : d ≤ n) {X : Fin n → Ω → S} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) {h : (Fin d → S) → ℝ} (hh_meas : Measurable h)
    (hmem : ∀ e : Fin d ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ X (e i) ω)) 2 P)
    (hV : ∀ e : Fin d ↪o Fin n, Var[fun ω ↦ h (fun i ↦ X (e i) ω); P] ≤ V) :
    Var[fun ω ↦ empiricalUStat d h (fun i ↦ X i ω); P] ≤ ((d : ℝ) ^ 2 / (n : ℝ)) * V := by
  let φ (g : Fin d ↪o Fin n) : (Finset.univ.image g → S) → ℝ :=
    fun u ↦ h fun i ↦ u ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hφ (g) : Measurable (φ g) :=
    hh_meas.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  simpa only [empiricalUStat_def, Function.comp_def] using
    variance_avg_orderEmbedding_le hd hdn hmem
      (fun e f hd' ↦ ((hX_indep.indepFun_finset _ _ ((disjoint_image_univ_iff_range e f).mpr hd')
        hX_meas).comp (hφ e) (hφ f) : (fun ω ↦ φ e (fun s ↦ X s.val ω)) ⟂ᵢ[P]
          (fun ω ↦ φ f (fun s ↦ X s.val ω))).covariance_eq_zero (hmem e) (hmem f)) hV

end SparseVariance

/-! ### 3. Four-Tuple Overlap Counting (`nonIsolatedFourTuples`) -/

section FourTupleCounting

/-- A $4$-tuple $t : \mathrm{Fin}\,4 \to (\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n)$ has
no isolated entry if every $t_i$ overlaps some $t_j$ ($j \ne i$). -/
def HasNonIsolatedOverlap {d n : ℕ} (t : Fin 4 → (Fin d ↪o Fin n)) : Prop :=
  ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ¬ Disjoint (Set.range (t i)) (Set.range (t j))

@[simp, grind =] lemma hasNonIsolatedOverlap_iff {d n : ℕ} {t : Fin 4 → (Fin d ↪o Fin n)} :
    HasNonIsolatedOverlap t ↔
      ∀ i, ∃ j, j ≠ i ∧ ¬ Disjoint (Set.range (t i)) (Set.range (t j)) := Iff.rfl

/-- Finite set of $4$-tuples with no isolated entry. -/
noncomputable def nonIsolatedFourTuples (d n : ℕ) : Finset (Fin 4 → (Fin d ↪o Fin n)) :=
  Finset.univ.filter fun t ↦
    ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j))

lemma nonIsolatedFourTuples_def (d n : ℕ) : nonIsolatedFourTuples d n =
    Finset.univ.filter fun t ↦ ∀ i, ∃ j, j ≠ i ∧
      ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j)) := rfl

@[simp, grind =] lemma mem_nonIsolatedFourTuples_iff {d n : ℕ} {t : Fin 4 → (Fin d ↪o Fin n)} :
    t ∈ nonIsolatedFourTuples d n ↔ HasNonIsolatedOverlap t := by
  simp [nonIsolatedFourTuples_def, hasNonIsolatedOverlap_iff, disjoint_image_univ_iff_range]

private lemma fin4_bool_matching_or_star : ∀ a01 a02 a03 a12 a13 a23 : Bool,
    (a01 || a02 || a03) → (a01 || a12 || a13) → (a02 || a12 || a23) → (a03 || a13 || a23) →
    (a01 && a23) || (a02 && a13) || (a03 && a12) || (a01 && a02 && a03) ||
      (a01 && a12 && a13) || (a02 && a12 && a23) || (a03 && a13 && a23) := by decide

private lemma fin4_no_isolated_imp_matching_or_star (R : Fin 4 → Fin 4 → Prop)
    (hsym : ∀ a b, R a b → R b a) (hdeg : ∀ i : Fin 4, ∃ j, j ≠ i ∧ R i j) :
    (R 0 1 ∧ R 2 3) ∨ (R 0 2 ∧ R 1 3) ∨ (R 0 3 ∧ R 1 2) ∨ ∃ c : Fin 4, ∀ j, j ≠ c → R c j := by
  classical
  have h := fin4_bool_matching_or_star (decide (R 0 1)) (decide (R 0 2)) (decide (R 0 3))
    (decide (R 1 2)) (decide (R 1 3)) (decide (R 2 3))
    (by obtain ⟨j, _, _⟩ := hdeg 0; fin_cases j <;> simp_all)
    (by obtain ⟨j, _, _⟩ := hdeg 1; fin_cases j <;> simp_all [hsym 1 0])
    (by obtain ⟨j, _, _⟩ := hdeg 2; fin_cases j <;> simp_all [hsym 2 0, hsym 2 1])
    (by obtain ⟨j, _, _⟩ := hdeg 3; fin_cases j <;> simp_all [hsym 3 0, hsym 3 1, hsym 3 2])
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (((((h | h) | h) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨0, fun j _ ↦ by fin_cases j <;> simp_all⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨1, fun j _ ↦ by fin_cases j <;> simp_all [hsym 0 1]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, fun j _ ↦ by fin_cases j <;> simp_all [hsym 0 2, hsym 1 2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨3, fun j _ ↦ by
      fin_cases j <;> simp_all [hsym 0 3, hsym 1 3, hsym 2 3]⟩))

private lemma card_matching_fourTuples_le {d n : ℕ} (hd : 1 ≤ d) (a b c k : Fin 4)
    (hperm : Function.Injective ![a, b, c, k]) :
    (Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
        ¬ Disjoint (Finset.univ.image (t a)) (Finset.univ.image (t b)) ∧
        ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t k))).card ≤
      (d * n.choose d * (n - 1).choose (d - 1)) ^ 2 := by
  let O := overlappingOrderEmbPairs d n
  have hbij := (Fintype.bijective_iff_injective_and_card ![a, b, c, k]).mpr ⟨hperm, by simp⟩
  refine (Finset.card_le_card_of_injOn (t := O ×ˢ O) (fun t ↦ ((t a, t b), (t c, t k)))
    (fun t ht ↦ by
      have := (Finset.mem_filter.mp ht).2; simp [O, overlappingOrderEmbPairs_def, this])
    (fun _ _ _ _ hEq ↦ funext fun i ↦ by
      obtain ⟨m, rfl⟩ := hbij.2 i; fin_cases m <;> [exact congrArg (·.1.1) hEq;
        exact congrArg (·.1.2) hEq; exact congrArg (·.2.1) hEq; exact congrArg (·.2.2) hEq])).trans
    <| by
      rw [Finset.card_product, ← sq]
      exact Nat.pow_le_pow_left (card_overlappingOrderEmbPairs_le_mul_choose hd) 2

private lemma card_star_fourTuples_le {d n : ℕ} (hd : 1 ≤ d) (c : Fin 4) :
    (Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦ ∀ j, j ≠ c →
        ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))).card ≤
      n.choose d * (d * (n - 1).choose (d - 1)) ^ 3 := by
  classical
  let E := Fin d ↪o Fin n; let J : Finset (Fin 4) := Finset.univ.erase c
  let nbr (e : E) := Finset.univ.filter fun e' : E ↦
    ¬ Disjoint (Finset.univ.image e) (Finset.univ.image e')
  have hJ : J.card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ c)]; decide
  let S : Finset (Fin 4 → E) := Finset.univ.filter fun t ↦
    ∀ j, j ≠ c → ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t : Fin 4 → E ↦ t c) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine (Finset.sum_le_sum fun e _ ↦ ((Finset.card_le_card_of_injOn (s := S.filter fun t ↦ t c = e)
    (t := Fintype.piFinset fun _ : J ↦ nbr e) (fun t (j : J) ↦ t j.val)
    (fun t ht ↦ by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, nbr, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro ⟨j, hj⟩; rw [← (Finset.mem_filter.mp ht).2]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2 j (Finset.mem_erase.mp hj).1)
    (fun t₁ ht₁ t₂ ht₂ hEq ↦ funext fun j ↦ by
      by_cases hjc : j = c
      · rw [hjc, (Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2]
      · exact congrFun hEq ⟨j, Finset.mem_erase.mpr ⟨hjc, Finset.mem_univ j⟩⟩)).trans_eq <| by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hJ]).trans
    (Nat.pow_le_pow_left (card_orderEmbedding_overlapping_le hd e) 3)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, smul_eq_mul]

/-- Exact natural-number upper bound on `nonIsolatedFourTuples d n` for all $d \ge 1$. -/
theorem card_nonIsolatedFourTuples_le_nat {d n : ℕ} (hd : 1 ≤ d) :
    (nonIsolatedFourTuples d n).card ≤ 3 * (d * n.choose d * (n - 1).choose (d - 1)) ^ 2 +
      4 * n.choose d * (d * (n - 1).choose (d - 1)) ^ 3 := by
  classical
  let M (a b c k : Fin 4) := Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
    ¬ Disjoint (Finset.univ.image (t a)) (Finset.univ.image (t b)) ∧
    ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t k))
  let St (c : Fin 4) := Finset.univ.filter fun t : Fin 4 → (Fin d ↪o Fin n) ↦
    ∀ j, j ≠ c → ¬ Disjoint (Finset.univ.image (t c)) (Finset.univ.image (t j))
  have hsub : nonIsolatedFourTuples d n ⊆
      ((M 0 1 2 3 ∪ M 0 2 1 3) ∪ M 0 3 1 2) ∪ Finset.univ.biUnion St := fun t ht ↦ by
    simpa [M, St, or_assoc] using fin4_no_isolated_imp_matching_or_star _
      (fun _ _ h h' ↦ h h'.symm) (Finset.mem_filter.mp ht).2
  have hSt : (Finset.univ.biUnion St).card ≤ 4 * (n.choose d * (d * (n - 1).choose (d - 1)) ^ 3) :=
    (Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun c _ ↦ card_star_fourTuples_le hd c).trans
      (by simp [Finset.sum_const])
  linarith [Finset.card_le_card hsub,
    card_matching_fourTuples_le (n := n) hd 0 1 2 3 (by decide),
    card_matching_fourTuples_le (n := n) hd 0 2 1 3 (by decide),
    card_matching_fourTuples_le (n := n) hd 0 3 1 2 (by decide),
    Finset.card_union_le ((M 0 1 2 3 ∪ M 0 2 1 3) ∪ M 0 3 1 2) (Finset.univ.biUnion St),
    Finset.card_union_le (M 0 1 2 3 ∪ M 0 2 1 3) (M 0 3 1 2),
    Finset.card_union_le (M 0 1 2 3) (M 0 2 1 3)]

private lemma coeff_three_four_le_seven {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3 ≤
      7 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2 := by
  have hd46 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hd) (by decide)
  have h1 : 3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 ≤ 3 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2 := by gcongr
  have h2 : 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3 ≤ 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hn) (by decide))
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Sharp real-valued bound on `nonIsolatedFourTuples d n` for all $d \ge 1, n \ge 1$. -/
theorem card_nonIsolatedFourTuples_le_real {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ((nonIsolatedFourTuples d n).card : ℝ) ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) * (n.choose d : ℝ) ^ 4 := by
  refine (Nat.cast_le (α := ℝ).mpr (card_nonIsolatedFourTuples_le_nat (n := n) hd)).trans_eq ?_
  push_cast; rw [choose_pred_eq_real hd hn]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

/-- Normalized ratio bound for $1 \le d \le n$: $3 d^4 / n^2 + 4 d^6 / n^3$. -/
theorem card_nonIsolatedFourTuples_div_le {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((nonIsolatedFourTuples d n).card : ℝ) / (n.choose d : ℝ) ^ 4 ≤
      3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3 :=
  (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos hdn)) 4)).mpr
    (card_nonIsolatedFourTuples_le_real hd (le_trans hd hdn))

/-- Single-term normalized ratio bound for $1 \le d \le n$: $7 d^6 / n^2$. -/
theorem card_nonIsolatedFourTuples_div_le_seven {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    ((nonIsolatedFourTuples d n).card : ℝ) / (n.choose d : ℝ) ^ 4 ≤
      7 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2 :=
  (card_nonIsolatedFourTuples_div_le hd hdn).trans (coeff_three_four_le_seven hd (le_trans hd hdn))

end FourTupleCounting

/-! ### 4. Fourth Central Moment Bounds and Tail Inequalities -/

section FourthMoment

private lemma abs_mul_four_le_avg_pow_four (a b c d : ℝ) :
    |a * b * c * d| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  have h1 : 2 * (a ^ 2 * b ^ 2) ≤ a ^ 4 + b ^ 4 := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  have h2 : 2 * (c ^ 2 * d ^ 2) ≤ c ^ 4 + d ^ 4 := by nlinarith [sq_nonneg (c ^ 2 - d ^ 2)]
  have h3 : 2 * |a * b| * |c * d| ≤ (a * b) ^ 2 + (c * d) ^ 2 := by
    nlinarith [sq_nonneg (|a * b| - |c * d|), sq_abs (a * b), sq_abs (c * d)]
  rw [show |a * b * c * d| = |a * b| * |c * d| by rw [mul_assoc (a * b), abs_mul]]; linarith

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {d n : ℕ}

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integrable_pow_four {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ (f ω) ^ 4) P := by
  simpa [Real.norm_eq_abs, abs_pow_four] using hf.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)

private lemma integrable_prod_fin4 {f : Fin 4 → Ω → ℝ} (hf : ∀ k, MemLp (f k) 4 P) :
    Integrable (fun ω ↦ ∏ k : Fin 4, f k ω) P :=
  ((integrable_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hf k)).div_const 4).mono'
    (Finset.aestronglyMeasurable_fun_prod _ fun k _ ↦ (hf k).aestronglyMeasurable)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, Fin.prod_univ_four, Fin.sum_univ_four]
      simpa only [mul_assoc] using abs_mul_four_le_avg_pow_four (f 0 ω) (f 1 ω) (f 2 ω) (f 3 ω))

private lemma integral_prod_fin4_le {f : Fin 4 → Ω → ℝ} (hf : ∀ k, MemLp (f k) 4 P) {M : ℝ}
    (hM : ∀ k, ∫ ω, (f k ω) ^ 4 ∂P ≤ M) : ∫ ω, (∏ k : Fin 4, f k ω) ∂P ≤ M := by
  refine (integral_mono (integrable_prod_fin4 hf)
    ((integrable_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hf k)).div_const 4)
    fun ω ↦ (le_abs_self _).trans <| by
      rw [Fin.prod_univ_four, Fin.sum_univ_four]
      simpa only [mul_assoc] using
        abs_mul_four_le_avg_pow_four (f 0 ω) (f 1 ω) (f 2 ω) (f 3 ω)).trans ?_
  rw [integral_div, integral_finsetSum Finset.univ fun k _ ↦ integrable_pow_four (hf k)]
  exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hM k) (by norm_num)).trans_eq
    (by simp [Finset.sum_const])

private lemma markov_pow_four_le [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P)
    {ε : ℝ} (hε : 0 < ε) : P.real {ω | ε ≤ |f ω|} ≤ (∫ ω, (f ω) ^ 4 ∂P) / ε ^ 4 := by
  have hsub : {ω | ε ≤ |f ω|} ⊆ {ω | ε ^ 4 ≤ (f ω) ^ 4} := fun ω hω ↦ by
    change ε ^ 4 ≤ (f ω) ^ 4; rw [← abs_pow_four (f ω)]; exact pow_le_pow_left₀ hε.le hω 4
  rw [le_div_iff₀ (pow_pos hε 4), mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans <|
    mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ by positivity)
      (integrable_pow_four hf) (ε ^ 4)

/-- Abstract fourth-moment sum bound over $\mathrm{Fin}\,d \hookrightarrow_o \mathrm{Fin}\,n$:
$\int (\sum_e Y_e)^4\,\mathrm{d}P \le |\mathcal{N}_{d, n}| \cdot M$. -/
theorem integral_pow_four_sum_orderEmbedding_le_card {Y : (Fin d ↪o Fin n) → Ω → ℝ}
    (hY : ∀ e, MemLp (Y e) 4 P)
    (hiso : ∀ t : Fin 4 → (Fin d ↪o Fin n), ¬ HasNonIsolatedOverlap t →
      ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P = 0)
    {M : ℝ} (hM : ∀ e, ∫ ω, (Y e ω) ^ 4 ∂P ≤ M) :
    ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 ∂P ≤ ((nonIsolatedFourTuples d n).card : ℝ) * M := by
  let Q : (Fin 4 → (Fin d ↪o Fin n)) → Prop := fun t ↦ ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
    ¬ Disjoint (Finset.univ.image (t i)) (Finset.univ.image (t j))
  simp_rw [show ∀ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 =
      ∑ t : Fin 4 → (Fin d ↪o Fin n), ∏ k : Fin 4, Y (t k) ω from fun ω ↦ by
    rw [Finset.sum_pow' (s := Finset.univ) (f := fun e ↦ Y e ω) 4]
    exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl]
  rw [integral_finsetSum Finset.univ fun t _ ↦ integrable_prod_fin4 (fun k ↦ hY (t k)),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
  have hzero : (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ Q t),
      ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ hiso t <| by
      simpa [Q, hasNonIsolatedOverlap_iff, disjoint_image_univ_iff_range] using
        (Finset.mem_filter.mp ht).2
  rw [hzero, add_zero]
  change ∑ t ∈ nonIsolatedFourTuples d n, ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P ≤ _
  exact (Finset.sum_le_sum fun t _ ↦ integral_prod_fin4_le (fun k ↦ hY (t k))
    (fun k ↦ hM (t k))).trans_eq (by simp [Finset.sum_const])

/-- Abstract averaged fourth-moment bound for $1 \le d \le n$. -/
theorem integral_pow_four_avg_orderEmbedding_le (hd : 1 ≤ d) (hdn : d ≤ n)
    {Y : (Fin d ↪o Fin n) → Ω → ℝ} (hY : ∀ e, MemLp (Y e) 4 P)
    (hiso : ∀ t : Fin 4 → (Fin d ↪o Fin n), ¬ HasNonIsolatedOverlap t →
      ∫ ω, (∏ k : Fin 4, Y (t k) ω) ∂P = 0)
    {M : ℝ} (hM : ∀ e, ∫ ω, (Y e ω) ^ 4 ∂P ≤ M) :
    ∫ ω, (((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 ∂P ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) * M := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ by positivity).trans (hM (Fin.castLEOrderEmb hdn))
  simp_rw [mul_pow, integral_const_mul]
  calc ((n.choose d : ℝ)⁻¹) ^ 4 * ∫ ω, (∑ e : Fin d ↪o Fin n, Y e ω) ^ 4 ∂P
      ≤ ((n.choose d : ℝ)⁻¹) ^ 4 * (((nonIsolatedFourTuples d n).card : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (integral_pow_four_sum_orderEmbedding_le_card hY hiso hM)
          (by positivity)
    _ = ((nonIsolatedFourTuples d n).card : ℝ) / (n.choose d : ℝ) ^ 4 * M := by rw [inv_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_nonIsolatedFourTuples_div_le hd hdn) hM0

/-- Independence vanishing for isolated $4$-tuples under `iIndepFun`. -/
theorem integral_prod_fin4_eq_zero_of_not_hasNonIsolatedOverlap
    {X : Fin n → Ω → S} (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    {g : (Fin d ↪o Fin n) → (Fin d → S) → ℝ} (hg_meas : ∀ e, Measurable (g e))
    (hmean : ∀ e, ∫ ω, g e (fun i ↦ X (e i) ω) ∂P = 0)
    {t : Fin 4 → (Fin d ↪o Fin n)} (hiso : ¬ HasNonIsolatedOverlap t) :
    ∫ ω, (∏ k : Fin 4, g (t k) (fun i ↦ X (t k i) ω)) ∂P = 0 := by
  rw [hasNonIsolatedOverlap_iff] at hiso; push Not at hiso; obtain ⟨k₀, hk₀⟩ := hiso
  let S₁ := Finset.univ.image (t k₀)
  let S₂ := (Finset.univ.erase k₀).biUnion fun j ↦ Finset.univ.image (t j)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
    exact Finset.disjoint_left.mp ((disjoint_image_univ_iff_range (t k₀) (t j)).mpr
      (hk₀ j (Finset.mem_erase.mp hj).1)) hx1 hxj
  let F₁ : (S₁ → S) → ℝ := fun u ↦
    g (t k₀) (fun i ↦ u ⟨t k₀ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  let F₂ : (S₂ → S) → ℝ := fun u ↦ ∏ j ∈ (Finset.univ.erase k₀).attach,
    g (t j.val) (fun i ↦ u ⟨t j.val i, Finset.mem_biUnion.mpr
      ⟨j.val, j.property, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩)
  have hF₁ : Measurable F₁ := (hg_meas _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hF₂ : Measurable F₂ := Finset.measurable_fun_prod _ fun j _ ↦
    (hg_meas (t j.val)).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hind : (fun ω ↦ F₁ (fun s : S₁ ↦ X s.val ω)) ⟂ᵢ[P] (fun ω ↦ F₂ (fun s : S₂ ↦ X s.val ω)) :=
    (hX_indep.indepFun_finset S₁ S₂ hdisj hX_meas).comp hF₁ hF₂
  simp_rw [show ∀ ω, ∏ k : Fin 4, g (t k) (fun i ↦ X (t k i) ω) =
      F₁ (fun s : S₁ ↦ X s.val ω) * F₂ (fun s : S₂ ↦ X s.val ω) from fun ω ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    exact congrArg _ (Finset.prod_attach _ fun j ↦ g (t j) (fun i ↦ X (t j i) ω)).symm]
  rw [hind.integral_fun_mul_eq_mul_integral
      (hF₁.comp (measurable_pi_iff.mpr fun s ↦ hX_meas s.val)).aestronglyMeasurable
      (hF₂.comp (measurable_pi_iff.mpr fun s ↦ hX_meas s.val)).aestronglyMeasurable,
    show ∫ ω, F₁ (fun s : S₁ ↦ X s.val ω) ∂P = 0 from hmean (t k₀), zero_mul]

/-- Centering inequality for fourth moments on a probability space:
$\int (f - \int f\,\mathrm{d}P)^4\,\mathrm{d}P \le 16 \int f^4\,\mathrm{d}P$. -/
theorem integral_sub_pow_four_le_sixteen_mul [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 4 P) : ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 4 ∂P ≤ 16 * ∫ ω, (f ω) ^ 4 ∂P := by
  let μ : ℝ := ∫ ω', f ω' ∂P
  have hf_sq2 : MemLp (fun ω ↦ (f ω) ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr <| by
      simpa only [Pi.pow_apply, ← pow_mul] using integrable_pow_four hf
  have hμ_sq : μ ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    have hv := variance_nonneg f P; rw [variance_eq_sub (hf.mono_exponent (by norm_num))] at hv
    simpa [μ, Pi.pow_apply, sub_nonneg] using hv
  have hsq_sq : (∫ ω, (f ω) ^ 2 ∂P) ^ 2 ≤ ∫ ω, (f ω) ^ 4 ∂P := by
    have hv := variance_nonneg (fun ω ↦ (f ω) ^ 2) P; rw [variance_eq_sub hf_sq2] at hv
    simpa [Pi.pow_apply, show ∀ ω, ((f ω) ^ 2) ^ 2 = (f ω) ^ 4 from fun _ ↦ by ring, sub_nonneg]
      using hv
  have hμ4 : μ ^ 4 ≤ ∫ ω, (f ω) ^ 4 ∂P :=
    (show μ ^ 4 = (μ ^ 2) ^ 2 by ring) ▸ (pow_le_pow_left₀ (sq_nonneg μ) hμ_sq 2).trans hsq_sq
  have hint_rhs : Integrable (fun ω ↦ 8 * ((f ω) ^ 4 + μ ^ 4)) P :=
    ((integrable_pow_four hf).add (integrable_const (μ ^ 4))).const_mul 8
  refine (integral_mono (integrable_pow_four (hf.sub (memLp_const μ))) hint_rhs fun ω ↦ by
    change (f ω - μ) ^ 4 ≤ 8 * ((f ω) ^ 4 + μ ^ 4)
    have : (f ω - μ) ^ 2 ≤ 2 * ((f ω) ^ 2 + μ ^ 2) := by nlinarith [sq_nonneg (f ω + μ)]
    nlinarith [sq_nonneg (f ω - μ), sq_nonneg ((f ω) ^ 2 - μ ^ 2)]).trans ?_
  rw [integral_const_mul, integral_add (integrable_pow_four hf) (integrable_const _),
    integral_const, probReal_univ, one_smul]; linarith

section EmpiricalBounds
variable [IsProbabilityMeasure P] (hd : 1 ≤ d) (hdn : d ≤ n) {X : Fin n → Ω → S}
  (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P) {h : (Fin d → S) → ℝ}
  (hh_meas : Measurable h) {μ M₄ : ℝ}
  (hmem : ∀ e : Fin d ↪o Fin n, MemLp (fun ω ↦ h (fun i ↦ X (e i) ω)) 4 P)
  (hmean : ∀ e : Fin d ↪o Fin n, ∫ ω, h (fun i ↦ X (e i) ω) ∂P = μ)
include hd hdn hX_meas hX_indep hh_meas hmem hmean
/-- Sharp fourth central moment bound ($1 \le d \le n$):
$(3 d^4 / n^2 + 4 d^6 / n^3) M_4$. -/
theorem integral_empiricalUStat_sub_pow_four_le
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ^ 4 ∂P ≤ M₄) :
    ∫ ω, (empiricalUStat d h (fun i ↦ X i ω) - μ) ^ 4 ∂P ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) * M₄ := by
  have hY_mean (e : Fin d ↪o Fin n) : ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ∂P = 0 := by
    rw [integral_sub ((hmem e).integrable (by norm_num)) (integrable_const μ),
      hmean e, integral_const, probReal_univ, one_smul, sub_self]
  simp_rw [show ∀ ω, empiricalUStat d h (fun i ↦ X i ω) - μ =
      ((n.choose d : ℝ)⁻¹) * ∑ e : Fin d ↪o Fin n, (h (fun i ↦ X (e i) ω) - μ) from fun ω ↦ by
    rw [← empiricalUStat_sub_const hdn h μ (fun i ↦ X i ω), empiricalUStat_def]; rfl]
  exact integral_pow_four_avg_orderEmbedding_le hd hdn (fun e ↦ (hmem e).sub (memLp_const μ))
    (fun _ ht ↦ integral_prod_fin4_eq_zero_of_not_hasNonIsolatedOverlap hX_meas hX_indep
      (g := fun _ y ↦ h y - μ) (fun _ ↦ hh_meas.sub measurable_const) hY_mean ht) hM₄

/-- Clean single-term $O(n^{-2})$ fourth central moment bound: $(7 d^6 / n^2) M_4$. -/
theorem integral_empiricalUStat_sub_pow_four_le_seven
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ^ 4 ∂P ≤ M₄) :
    ∫ ω, (empiricalUStat d h (fun i ↦ X i ω) - μ) ^ 4 ∂P ≤
      (7 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2) * M₄ :=
  (integral_empiricalUStat_sub_pow_four_le hd hdn hX_meas hX_indep hh_meas hmem hmean hM₄).trans <|
    mul_le_mul_of_nonneg_right (coeff_three_four_le_seven hd (le_trans hd hdn))
      ((integral_nonneg fun _ ↦ by positivity).trans (hM₄ (Fin.castLEOrderEmb hdn)))

/-- Uncentered fourth central moment bound: $112 (d^6 / n^2) M_4$. -/
theorem integral_empiricalUStat_sub_pow_four_le_of_uncentered
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω)) ^ 4 ∂P ≤ M₄) :
    ∫ ω, (empiricalUStat d h (fun i ↦ X i ω) - μ) ^ 4 ∂P ≤
      (112 * (d : ℝ) ^ 6 / (n : ℝ) ^ 2) * M₄ :=
  (integral_empiricalUStat_sub_pow_four_le_seven hd hdn hX_meas hX_indep hh_meas hmem hmean
    (M₄ := 16 * M₄) (fun e ↦ by
      rw [← hmean e]; exact (integral_sub_pow_four_le_sixteen_mul (hmem e)).trans
        (mul_le_mul_of_nonneg_left (hM₄ e) (by norm_num)))).trans_eq (by ring)

/-- Sharp Markov fourth-moment tail inequality for `empiricalUStat`. -/
theorem measureReal_abs_empiricalUStat_sub_ge_le {ε : ℝ} (hε : 0 < ε)
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ^ 4 ∂P ≤ M₄) :
    P.real {ω | ε ≤ |empiricalUStat d h (fun i ↦ X i ω) - μ|} ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) * M₄ / ε ^ 4 :=
  (markov_pow_four_le ((memLp_empiricalUStat hmem).sub (memLp_const μ)) hε).trans <|
    div_le_div_of_nonneg_right (integral_empiricalUStat_sub_pow_four_le hd hdn hX_meas hX_indep
      hh_meas hmem hmean hM₄) (by positivity)

/-- Clean single-term Markov fourth-moment tail inequality: $7 d^6 M_4 / (n^2 \varepsilon^4)$. -/
theorem measureReal_abs_empiricalUStat_sub_ge_le_seven {ε : ℝ} (hε : 0 < ε)
    (hM₄ : ∀ e : Fin d ↪o Fin n, ∫ ω, (h (fun i ↦ X (e i) ω) - μ) ^ 4 ∂P ≤ M₄) :
    P.real {ω | ε ≤ |empiricalUStat d h (fun i ↦ X i ω) - μ|} ≤
      (7 * (d : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) :=
  ((markov_pow_four_le ((memLp_empiricalUStat hmem).sub (memLp_const μ)) hε).trans <|
    div_le_div_of_nonneg_right (integral_empiricalUStat_sub_pow_four_le_seven hd hdn hX_meas
      hX_indep hh_meas hmem hmean hM₄) (by positivity)).trans_eq (by ring)
end EmpiricalBounds

/-- Product-measure (`Measure.pi`) specialization of `integral_empiricalUStat_sub_pow_four_le`. -/
theorem integral_empiricalUStat_sub_pow_four_pi_le (ν : Measure S) [IsProbabilityMeasure ν]
    (hd : 1 ≤ d) (hdn : d ≤ n) {h : (Fin d → S) → ℝ} (hh_meas : Measurable h)
    (hh4 : MemLp h 4 (Measure.pi fun _ : Fin d ↦ ν)) :
    let μ := ∫ y, h y ∂(Measure.pi fun _ : Fin d ↦ ν)
    ∫ x, (empiricalUStat d h x - μ) ^ 4 ∂(Measure.pi fun _ : Fin n ↦ ν) ≤
      (3 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 + 4 * (d : ℝ) ^ 6 / (n : ℝ) ^ 3) *
        ∫ y, (h y - μ) ^ 4 ∂(Measure.pi fun _ : Fin d ↦ ν) := by
  intro μ
  have hmp (e : Fin d ↪o Fin n) :=
    TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ ν) e.toEmbedding
  have hint {g : (Fin d → S) → ℝ} (e : Fin d ↪o Fin n)
      (hg : AEStronglyMeasurable g (Measure.pi fun _ : Fin d ↦ ν)) :
      ∫ x, g (fun i ↦ x (e i)) ∂(Measure.pi fun _ : Fin n ↦ ν) =
        ∫ y, g y ∂(Measure.pi fun _ : Fin d ↦ ν) := by
    rw [← (hmp e).map_eq,
      integral_map (hmp e).measurable.aemeasurable ((hmp e).map_eq.symm ▸ hg)]
    rfl
  exact integral_empiricalUStat_sub_pow_four_le hd hdn measurable_pi_apply
    (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ (a : S) ↦ a) (fun _ ↦ aemeasurable_id))
    hh_meas (fun e ↦ hh4.comp_measurePreserving (hmp e))
    (fun e ↦ hint e hh_meas.aestronglyMeasurable)
    (fun e ↦ (hint e ((hh_meas.sub measurable_const).pow_const 4).aestronglyMeasurable).le)

/-- Maximal deviation union bound across $p$ coordinates (allowing distinct means $\mu_k$ and
arbitrary dependence across $k \in \mathrm{Fin}\,p$). -/
theorem measureReal_exists_abs_empiricalUStat_sub_ge_le [IsProbabilityMeasure P] {p : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) {X : Ω → Fin n → Fin p → S}
    (hX_meas : ∀ (k : Fin p) (i : Fin n), Measurable (fun ω ↦ X ω i k))
    (hX_indep : ∀ k : Fin p, iIndepFun (fun i ω ↦ X ω i k) P) {h : (Fin d → S) → ℝ}
    (hh_meas : Measurable h) {μ : Fin p → ℝ} {M₄ ε : ℝ} (hε : 0 < ε)
    (hmem : ∀ (k : Fin p) (e : Fin d ↪o Fin n), MemLp (fun ω ↦ h (fun i ↦ X ω (e i) k)) 4 P)
    (hmean : ∀ (k : Fin p) (e : Fin d ↪o Fin n), ∫ ω, h (fun i ↦ X ω (e i) k) ∂P = μ k)
    (hM₄ : ∀ (k : Fin p) (e : Fin d ↪o Fin n), ∫ ω, (h (fun i ↦ X ω (e i) k) - μ k) ^ 4 ∂P ≤ M₄) :
    P.real {ω | ∃ k : Fin p, ε ≤ |empiricalUStat d h (fun i ↦ X ω i k) - μ k|} ≤
      (p : ℝ) * (7 * (d : ℝ) ^ 6 * M₄) / ((n : ℝ) ^ 2 * ε ^ 4) := by
  rw [show {ω | ∃ k : Fin p, ε ≤ |empiricalUStat d h (fun i ↦ X ω i k) - μ k|} =
      ⋃ k : Fin p, {ω | ε ≤ |empiricalUStat d h (fun i ↦ X ω i k) - μ k|} by ext ω; simp]
  exact ((measureReal_iUnion_fintype_le _).trans <| Finset.sum_le_sum fun k _ ↦
    measureReal_abs_empiricalUStat_sub_ge_le_seven hd hdn (hX_meas k) (hX_indep k)
      hh_meas (hmem k) (hmean k) hε (hM₄ k)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FourthMoment

/-! ### 5. Non-Vacuity, Tightness, and Sharpness Witnesses -/

section Witnesses

private lemma fin2_eq (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private noncomputable def rademacherMeasure : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ))

private lemma isProb_rademacher : IsProbabilityMeasure rademacherMeasure := ⟨by
  simp only [rademacherMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← two_mul]; exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)⟩

private lemma ae_rademacher : ∀ᵐ t ∂rademacherMeasure, t = 1 ∨ t = -1 := by
  rw [ae_iff]; simp [rademacherMeasure, Measure.dirac_apply]

private lemma integral_rademacher (f : ℝ → ℝ) :
    ∫ t, f t ∂rademacherMeasure = (f 1 + f (-1)) / 2 := by
  rw [rademacherMeasure, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring

private lemma empiricalUStat_two_two {S : Type*} (h : (Fin 2 → S) → ℝ) (x : Fin 2 → S) :
    empiricalUStat 2 h x = h x := by
  rw [empiricalUStat_def, Nat.choose_self, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single (Fin.castLEOrderEmb le_rfl) (fun e _ hne ↦ absurd (DFunLike.ext _ _ fun i ↦
      by have := e.strictMono (by decide : (0 : Fin 2) < 1); have := (e 0).isLt; have := (e 1).isLt
         fin_cases i <;> exact Fin.ext (by simp; omega)) hne) (by simp)]; rfl

/-- Positive non-vacuity witness ($d = 2, n = 2$, Rademacher product law): $h(y) = y(0) y(1)$ has
mean $0$, symmetric measurable $L^4$ kernel, and exact fourth central moment $1 > 0$. -/
theorem exists_empiricalUStat_fourth_moment_witness :
    Nontrivial ℝ ∧ ∃ (ν : Measure ℝ) (h : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure ν ∧ IsSymmetricKernel h ∧ Measurable h ∧
      MemLp h 4 (Measure.pi fun _ : Fin 2 ↦ ν) ∧
      (∀ x : Fin 2 → ℝ, empiricalUStat 2 h x = x 0 * x 1) ∧
      ∫ y, h y ∂(Measure.pi fun _ : Fin 2 ↦ ν) = 0 ∧
      ∫ x, (empiricalUStat 2 h x) ^ 4 ∂(Measure.pi fun _ : Fin 2 ↦ ν) = 1 := by
  have := isProb_rademacher; let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 * y 1
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  have hae (i : Fin 2) : ∀ᵐ y ∂π2, y i = 1 ∨ y i = -1 :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).quasiMeasurePreserving.ae
      ae_rademacher
  have hm : Measurable h := (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  refine ⟨inferInstance, rademacherMeasure, h, isProb_rademacher, fun e y ↦ by
    have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
    rcases fin2_eq (e 0) with h0 | h0 <;> rcases fin2_eq (e 1) with h1 | h1 <;>
      simp_all [h, mul_comm], hm,
    memLp_of_bounded (a := (-1 : ℝ)) (b := 1) (by
      filter_upwards [hae 0, hae 1] with y h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [h, h0, h1])
      hm.aestronglyMeasurable 4, empiricalUStat_two_two h, ?_, ?_⟩
  · simp_rw [show ∀ y : Fin 2 → ℝ, h y =
      (fun p : ℝ × ℝ ↦ p.1 * p.2) (MeasurableEquiv.finTwoArrow y) from fun _ ↦ rfl]
    rw [(measurePreserving_finTwoArrow rademacherMeasure).integral_comp'
        (g := fun p : ℝ × ℝ ↦ p.1 * p.2),
      integral_prod_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t), integral_rademacher]; norm_num
  · simp_rw [empiricalUStat_two_two]
    rw [integral_congr_ae (show ∀ᵐ x ∂π2, (x 0 * x 1) ^ 4 = 1 by
      filter_upwards [hae 0, hae 1] with x h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> norm_num),
      integral_const, probReal_univ, one_smul]

/-- Tightness witness for the sparse variance bound ($d = 1, n = 2$, Rademacher product law):
$\mathrm{Var}(\sum_e Y_e) = 2 = 2^{2 \cdot 1 - 1} \cdot 1$. -/
theorem exists_variance_sum_orderEmbedding_tight_witness :
    Nontrivial ℝ ∧ ∃ (P : Measure (Fin 2 → ℝ)) (Y : (Fin 1 ↪o Fin 2) → (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ (∀ e, MemLp (Y e) 2 P) ∧
      (∀ (e f : Fin 1 ↪o Fin 2), Disjoint (Set.range e) (Set.range f) → cov[Y e, Y f; P] = 0) ∧
      (∀ e, Var[Y e; P] = 1) ∧
      Var[fun x ↦ ∑ e : Fin 1 ↪o Fin 2, Y e x; P] = (2 : ℝ) ^ (2 * 1 - 1) * 1 := by
  have := isProb_rademacher
  let π2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  let Y : (Fin 1 ↪o Fin 2) → (Fin 2 → ℝ) → ℝ := fun e x ↦ x (e 0)
  let Φ : (Fin 1 ↪o Fin 2) ≃ Fin 2 := ⟨fun e ↦ e 0, fun i ↦ ⟨⟨fun _ ↦ i, fun _ _ _ ↦
    Subsingleton.elim _ _⟩, fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩,
    fun e ↦ DFunLike.ext _ _ fun a ↦ by rw [Subsingleton.elim a 0]; rfl, fun _ ↦ rfl⟩
  have hrad : MemLp (id : ℝ → ℝ) 2 rademacherMeasure := memLp_of_bounded (a := (-1 : ℝ)) (b := 1)
    (by filter_upwards [ae_rademacher] with t ht; rcases ht with rfl | rfl <;> simp)
    aestronglyMeasurable_id 2
  have hY_mem (e : Fin 1 ↪o Fin 2) : MemLp (Y e) 2 π2 :=
    hrad.comp_measurePreserving (measurePreserving_eval _ (e 0))
  have hvr : Var[(id : ℝ → ℝ); rademacherMeasure] = 1 := by
    rw [variance_eq_integral aemeasurable_id, show ∫ t : ℝ, id t ∂rademacherMeasure = 0 by
      rw [integral_rademacher]; norm_num]
    simp only [id_eq, sub_zero]; rw [integral_rademacher]; norm_num
  refine ⟨inferInstance, π2, Y, inferInstance, hY_mem, fun e f hd ↦
    ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ rademacherMeasure) (X := fun _ (a : ℝ) ↦ a)
      (fun _ ↦ aemeasurable_id)).indepFun fun hEq ↦ Set.disjoint_left.mp hd
        (Set.mem_range_self 0) ⟨0, hEq.symm⟩).covariance_eq_zero (hY_mem e) (hY_mem f),
    fun e ↦ ?_, ?_⟩
  · have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) (e 0)
    rw [show Y e = id ∘ Function.eval (e 0) from rfl,
      ← variance_map aemeasurable_id hmp.measurable.aemeasurable, hmp.map_eq, hvr]
  · rw [show (fun x : Fin 2 → ℝ ↦ ∑ e : Fin 1 ↪o Fin 2, Y e x) =
        ∑ i : Fin 2, fun x : Fin 2 → ℝ ↦ id (x i) from funext fun x ↦ by
      rw [Finset.sum_apply]; exact Fintype.sum_equiv Φ (fun e ↦ Y e x) (fun i ↦ x i) fun _ ↦ rfl,
      variance_sum_pi (fun _ : Fin 2 ↦ hrad)]
    simp_rw [hvr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-- Boundary witness ($n = 1 < d = 2$): `empiricalUStat 2 (fun _ ↦ 1) ![0] = 0 ≠ 1`. -/
theorem empiricalUStat_const_lt_witness :
    empiricalUStat 2 (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) (![0] : Fin 1 → ℝ) = 0 ∧
      empiricalUStat 2 (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) (![0] : Fin 1 → ℝ) ≠ 1 := by
  have h0 := empiricalUStat_of_lt (by decide : 1 < 2) (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) ![0]
  exact ⟨h0, by rw [h0]; norm_num⟩

/-- Sharpness witness for `empiricalUStat_eq_orderedUStatistic`: on $d = 2, n = 2$, $h(y) = y(0)$
at $x = ![0, 1]$ satisfies `empiricalUStat 2 h x = 0 ≠ 1 / 2 = orderedUStatistic h x`. -/
theorem empiricalUStat_ne_orderedUStatistic_of_not_symmetric :
    let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0; let x : Fin 2 → ℝ := ![0, 1]
    ¬ IsSymmetricKernel h ∧ empiricalUStat 2 h x = 0 ∧ orderedUStatistic h x = 1 / 2 ∧
      empiricalUStat 2 h x ≠ orderedUStatistic h x := by
  let h : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0; let x : Fin 2 → ℝ := ![0, 1]
  have hemp : empiricalUStat 2 h x = 0 := by rw [empiricalUStat_two_two]; simp [h, x]
  have hord : orderedUStatistic h x = 1 / 2 := by
    let eId : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
    let eSw : Fin 2 ↪ Fin 2 := (Equiv.swap (0 : Fin 2) 1).toEmbedding
    have huniv : (Finset.univ : Finset (Fin 2 ↪ Fin 2)) = {eId, eSw} := by
      ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
      rcases fin2_eq (e 0) with h0 | h0 <;> rcases fin2_eq (e 1) with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · exact Or.inl (DFunLike.ext _ _ fun i ↦ by fin_cases i <;> simp [eId, h0, h1])
      · exact Or.inr (DFunLike.ext _ _ fun i ↦ by fin_cases i <;> simp [eSw, h0, h1])
      · exact absurd (h0.trans h1.symm) h01
    rw [orderedUStatistic_def, smul_eq_mul, show Fintype.card (Fin 2 ↪ Fin 2) = 2 by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]; decide, huniv, Finset.sum_pair
      (fun hEq ↦ by have := DFunLike.congr_fun hEq 0; simp [eId, eSw] at this)]
    simp [h, x, eId, eSw]
  exact ⟨not_isSymmetricKernel_eval_zero_fin_two.2, hemp, hord, by rw [hemp, hord]; norm_num⟩

end Witnesses

end ProbabilityTheory
