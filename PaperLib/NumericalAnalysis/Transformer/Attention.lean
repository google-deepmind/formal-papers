module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs

/-!
# Scaled Dot-Product and Multi-Head Attention

This module formalizes scaled dot-product attention, masked softmax attention weights, convex-hull
and Euclidean norm-preservation invariants, causal masking, and smooth multi-head attention modules:

1. **Scaled dot-product scores (`NeuralNetwork.attentionScore`)**: normalized inner product
   $\langle q, k \rangle / \sqrt{d_k}$ on `Fin d_k → ℝ`, linearity, symmetry, positivity and scaling
   identities guarded by `0 < d_k`, Cauchy–Schwarz bound on `EuclideanSpace ℝ (Fin d_k)`, and
   `ContDiff ℝ r` smoothness.
2. **Masked softmax attention weights (`NeuralNetwork.attentionWeights`)**: row-wise masked
   `Finset.softmax` probabilities over allowed key indices `allowed i : Finset (Fin n)`,
   vanishing outside the mask, probability-simplex membership on nonempty masks, congruence, and
   `ContDiff ℝ r` smoothness.
3. **Scaled dot-product attention (`NeuralNetwork.scaledDotProductAttention`)**: mask-restricted
   weighted average of value vectors, convex-hull containment in the allowed values, Euclidean `ℓ²`
   norm bound via `WithLp.toLp 2`, mask congruence, and joint `ContDiff ℝ r` smoothness in
   `(Q, K, V)`.
4. **Causal and full masks (`NeuralNetwork.causalMask`, `NeuralNetwork.fullMask`)**:
   lower-triangular autoregressive mask `{j | j.val ≤ i.val}` and full bipartite mask
   `Finset.univ`, nonemptiness lemmas, and exact causal invariance
   `scaledDotProductAttention_causalMask_congr` showing row `i` is unaltered by changes at future
   indices `j > i`.
5. **Single-head and multi-head attention (`NeuralNetwork.AttentionHead`,
   `NeuralNetwork.MultiHeadAttention`)**: affine query/key/value projections (`AffineLayer`),
   multi-head concatenation via `finProdFinEquiv`, output projection `wo`, `ContDiff ℝ r` smoothness
   on nonempty masks, and exact causal invariance.
6. **Non-vacuity and causal-vs-full separation witness**: an explicit nontrivial
   `MultiHeadAttention 2 2 2 2` on `m = 2` tokens exhibiting causal invariance at row `0` alongside
   strict sensitivity of `fullMask` row `0` to perturbations of token `1`.

## Main declarations

- `NeuralNetwork.attentionScore`, `NeuralNetwork.attentionScore_def`,
  `NeuralNetwork.sqrt_mul_attentionScore`, `NeuralNetwork.attentionScore_pos_iff`,
  `NeuralNetwork.attentionScore_self_pos`, `NeuralNetwork.abs_attentionScore_le`,
  `NeuralNetwork.contDiff_attentionScore`: scaled dot-product similarity score and smoothness.
- `NeuralNetwork.attentionWeights`, `NeuralNetwork.attentionWeights_def`,
  `NeuralNetwork.attentionWeights_of_mem`, `NeuralNetwork.attentionWeights_of_notMem`,
  `NeuralNetwork.attentionWeights_nonneg`, `NeuralNetwork.attentionWeights_pos`,
  `NeuralNetwork.attentionWeights_le_one`, `NeuralNetwork.sum_attentionWeights_eq_one`,
  `NeuralNetwork.sum_univ_attentionWeights_eq_one`,
  `NeuralNetwork.isSimplexWeightOn_attentionWeights`, `NeuralNetwork.contDiff_attentionWeights`:
  masked softmax weights, simplex bounds, and smoothness.
- `NeuralNetwork.scaledDotProductAttention`, `NeuralNetwork.scaledDotProductAttention_def`,
  `NeuralNetwork.scaledDotProductAttention_apply`,
  `NeuralNetwork.scaledDotProductAttention_mem_convexHull`,
  `NeuralNetwork.norm_toLp_scaledDotProductAttention_le`,
  `NeuralNetwork.scaledDotProductAttention_congr`,
  `NeuralNetwork.contDiff_scaledDotProductAttention`: masked scaled dot-product attention, convex
  hull containment, `ℓ²` norm bound, and smoothness.
- `NeuralNetwork.causalMask`, `NeuralNetwork.fullMask`, `NeuralNetwork.mem_causalMask_iff`,
  `NeuralNetwork.mem_fullMask`, `NeuralNetwork.self_mem_causalMask`,
  `NeuralNetwork.causalMask_nonempty`, `NeuralNetwork.fullMask_nonempty`,
  `NeuralNetwork.scaledDotProductAttention_causalMask_congr`: autoregressive causal and full masks.
- `NeuralNetwork.AttentionHead`, `NeuralNetwork.AttentionHead.eval`,
  `NeuralNetwork.AttentionHead.contDiff_eval`, `NeuralNetwork.AttentionHead.causalMask_congr`:
  single attention head with affine projections.
- `NeuralNetwork.MultiHeadAttention`, `NeuralNetwork.MultiHeadAttention.concatHeads`,
  `NeuralNetwork.MultiHeadAttention.eval`, `NeuralNetwork.MultiHeadAttention.contDiff_eval`,
  `NeuralNetwork.MultiHeadAttention.causalMask_congr`: multi-head attention module.
- `NeuralNetwork.exists_multiHeadAttention_causalMask_invariant_and_fullMask_sensitive`:
  nontrivial `h = 2, d_model = 2, d_k = 2, d_v = 2, m = 2` causal invariance vs full-attention
  sensitivity witness.

## References

* Gage MacLin, Venanzio Cichella, Andrew Patterson, Irene Gregory, *Real-Time Optimal Control
  via Transformer Networks and Bernstein Polynomials*, arXiv:2511.15588 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Scaled Dot-Product Scores -/

section AttentionScore

/-- Scaled dot-product similarity score $\langle q, k \rangle / \sqrt{d_k}$ between query `q`
and key `k` in `Fin d_k → ℝ`. On `d_k = 0`, division by `Real.sqrt 0 = 0` yields `0`; positivity
and scaling identities are guarded by `0 < d_k`. -/
noncomputable def attentionScore (d_k : ℕ) (q k : Fin d_k → ℝ) : ℝ :=
  (∑ j : Fin d_k, q j * k j) / Real.sqrt (d_k : ℝ)

/-- Definitional expansion of `NeuralNetwork.attentionScore`. -/
lemma attentionScore_def (d_k : ℕ) (q k : Fin d_k → ℝ) :
    attentionScore d_k q k = (∑ j : Fin d_k, q j * k j) / Real.sqrt (d_k : ℝ) := rfl

@[simp, grind =]
lemma attentionScore_zero (q k : Fin 0 → ℝ) : attentionScore 0 q k = 0 := by
  simp [attentionScore_def]

@[simp, grind =]
lemma attentionScore_zero_left (d_k : ℕ) (k : Fin d_k → ℝ) : attentionScore d_k 0 k = 0 := by
  simp [attentionScore_def]

@[simp, grind =]
lemma attentionScore_zero_right (d_k : ℕ) (q : Fin d_k → ℝ) : attentionScore d_k q 0 = 0 := by
  simp [attentionScore_def]

/-- Symmetry of `attentionScore` in query and key arguments. -/
theorem attentionScore_comm (d_k : ℕ) (q k : Fin d_k → ℝ) :
    attentionScore d_k q k = attentionScore d_k k q := by
  simp only [attentionScore_def, mul_comm]

/-- Left additivity of `attentionScore`. -/
theorem attentionScore_add_left (d_k : ℕ) (q₁ q₂ k : Fin d_k → ℝ) :
    attentionScore d_k (q₁ + q₂) k = attentionScore d_k q₁ k + attentionScore d_k q₂ k := by
  simp only [attentionScore_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]

/-- Right additivity of `attentionScore`. -/
theorem attentionScore_add_right (d_k : ℕ) (q k₁ k₂ : Fin d_k → ℝ) :
    attentionScore d_k q (k₁ + k₂) = attentionScore d_k q k₁ + attentionScore d_k q k₂ := by
  simp only [attentionScore_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

/-- Left scalar homogeneity of `attentionScore`. -/
theorem attentionScore_smul_left (d_k : ℕ) (c : ℝ) (q k : Fin d_k → ℝ) :
    attentionScore d_k (c • q) k = c * attentionScore d_k q k := by
  simp only [attentionScore_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    mul_div_assoc]

/-- Right scalar homogeneity of `attentionScore`. -/
theorem attentionScore_smul_right (d_k : ℕ) (c : ℝ) (q k : Fin d_k → ℝ) :
    attentionScore d_k q (c • k) = c * attentionScore d_k q k := by
  rw [attentionScore_comm, attentionScore_smul_left, attentionScore_comm]

/-- Self-similarity score `attentionScore d_k q q` is always nonnegative. -/
theorem attentionScore_self_nonneg (d_k : ℕ) (q : Fin d_k → ℝ) :
    0 ≤ attentionScore d_k q q := by
  rw [attentionScore_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (q j)) (Real.sqrt_nonneg _)

/-- Express `attentionScore` via the inner product on `EuclideanSpace ℝ (Fin d_k)`. -/
theorem attentionScore_eq_inner_div_sqrt (d_k : ℕ) (q k : Fin d_k → ℝ) :
    attentionScore d_k q k =
      @inner ℝ (EuclideanSpace ℝ (Fin d_k)) _ (WithLp.toLp 2 q) (WithLp.toLp 2 k) /
        Real.sqrt (d_k : ℝ) := by
  rw [attentionScore_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Scaling recovery identity for `0 < d_k`: multiplying `attentionScore` by `√d_k` recovers the
unnormalized Euclidean dot product. -/
theorem sqrt_mul_attentionScore {d_k : ℕ} (hd : 0 < d_k) (q k : Fin d_k → ℝ) :
    Real.sqrt (d_k : ℝ) * attentionScore d_k q k = ∑ j : Fin d_k, q j * k j := by
  have hsqrt : Real.sqrt (d_k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  rw [attentionScore_def, mul_div_cancel₀ _ hsqrt]

/-- For `0 < d_k`, positivity of `attentionScore` is equivalent to positivity of the dot
product. -/
theorem attentionScore_pos_iff {d_k : ℕ} (hd : 0 < d_k) (q k : Fin d_k → ℝ) :
    0 < attentionScore d_k q k ↔ 0 < ∑ j : Fin d_k, q j * k j := by
  have hsqrt : 0 < Real.sqrt (d_k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [attentionScore_def, div_pos_iff_of_pos_right hsqrt]

/-- For `0 < d_k` and nonzero `q`, the self-score `attentionScore d_k q q` is strictly
positive. -/
theorem attentionScore_self_pos {d_k : ℕ} (hd : 0 < d_k) {q : Fin d_k → ℝ} (hq : q ≠ 0) :
    0 < attentionScore d_k q q := by
  rw [attentionScore_pos_iff hd]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d_k, q j ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (funext h)
  refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (q j)) ?_
  exact ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

/-- For `0 < d_k`, strictly positive query and key vectors have strictly positive attention
score. -/
theorem attentionScore_pos_of_pos {d_k : ℕ} (hd : 0 < d_k) {q k : Fin d_k → ℝ}
    (hq : ∀ j, 0 < q j) (hk : ∀ j, 0 < k j) : 0 < attentionScore d_k q k := by
  rw [attentionScore_pos_iff hd]
  have : Nonempty (Fin d_k) := ⟨⟨0, hd⟩⟩
  exact Finset.sum_pos (fun j _ ↦ mul_pos (hq j) (hk j)) Finset.univ_nonempty

/-- For `0 < d_k`, `attentionScore` of constant vectors `a` and `b` equals `√d_k * (a * b)`. -/
theorem attentionScore_const {d_k : ℕ} (hd : 0 < d_k) (a b : ℝ) :
    attentionScore d_k (fun _ ↦ a) (fun _ ↦ b) = Real.sqrt (d_k : ℝ) * (a * b) := by
  have hsqrt_pos : 0 < Real.sqrt (d_k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [attentionScore_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    div_eq_iff hsqrt_pos.ne']
  calc
    (d_k : ℝ) * (a * b)
      = (Real.sqrt (d_k : ℝ) * Real.sqrt (d_k : ℝ)) * (a * b) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg d_k)]
    _ = Real.sqrt (d_k : ℝ) * (a * b) * Real.sqrt (d_k : ℝ) := by ring

/-- Cauchy–Schwarz bound for `attentionScore` in the `EuclideanSpace ℝ (Fin d_k)` norm when
`0 < d_k`. -/
theorem abs_attentionScore_le {d_k : ℕ} (hd : 0 < d_k) (q k : Fin d_k → ℝ) :
    |attentionScore d_k q k| ≤
      ‖WithLp.toLp 2 q‖ * ‖WithLp.toLp 2 k‖ / Real.sqrt (d_k : ℝ) := by
  have hsqrt : 0 < Real.sqrt (d_k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [attentionScore_eq_inner_div_sqrt, abs_div, abs_of_pos hsqrt]
  exact div_le_div_of_nonneg_right (abs_real_inner_le_norm (WithLp.toLp 2 q) (WithLp.toLp 2 k))
    hsqrt.le

private lemma contDiff_attentionScore_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d_k : ℕ) {q k : E → Fin d_k → ℝ} {r : WithTop ℕ∞}
    (hq : ContDiff ℝ r q) (hk : ContDiff ℝ r k) :
    ContDiff ℝ r (fun x ↦ attentionScore d_k (q x) (k x)) := by
  change ContDiff ℝ r (fun x ↦ (∑ j : Fin d_k, q x j * k x j) / Real.sqrt (d_k : ℝ))
  refine ContDiff.div_const ?_ _
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((contDiff_apply ℝ (fun _ : Fin d_k ↦ ℝ) j).comp hq).mul
    ((contDiff_apply ℝ (fun _ : Fin d_k ↦ ℝ) j).comp hk)

/-- `attentionScore d_k` is `ContDiff ℝ r` jointly in `(q, k) : (Fin d_k → ℝ) × (Fin d_k → ℝ)`
for every regularity order `r : WithTop ℕ∞`. -/
theorem contDiff_attentionScore (d_k : ℕ) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin d_k → ℝ) × (Fin d_k → ℝ) ↦ attentionScore d_k p.1 p.2) :=
  contDiff_attentionScore_comp d_k contDiff_fst contDiff_snd

end AttentionScore

/-! ### Masked Softmax Attention Weights -/

section AttentionWeights

/-- Row-wise masked softmax attention weights over allowed key indices `allowed i : Finset (Fin n)`,
returning `0` when `j ∉ allowed i`. -/
noncomputable def attentionWeights {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) (j : Fin n) : ℝ :=
  if j ∈ allowed i then (allowed i).softmax (fun r ↦ attentionScore d_k (Q i) (K r)) j else 0

/-- Definitional expansion of `NeuralNetwork.attentionWeights`. -/
lemma attentionWeights_def {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) (j : Fin n) :
    attentionWeights allowed Q K i j =
      if j ∈ allowed i then (allowed i).softmax (fun r ↦ attentionScore d_k (Q i) (K r)) j
      else 0 := rfl

@[grind =]
lemma attentionWeights_of_mem {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) {j : Fin n}
    (hj : j ∈ allowed i) :
    attentionWeights allowed Q K i j =
      (allowed i).softmax (fun r ↦ attentionScore d_k (Q i) (K r)) j := by
  simp [attentionWeights_def, hj]

@[simp, grind =]
lemma attentionWeights_of_notMem {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) {j : Fin n}
    (hj : j ∉ allowed i) :
    attentionWeights allowed Q K i j = 0 := by
  simp [attentionWeights_def, hj]

/-- Masked attention weights are always nonnegative. -/
theorem attentionWeights_nonneg {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) (j : Fin n) :
    0 ≤ attentionWeights allowed Q K i j := by
  by_cases hj : j ∈ allowed i
  · rw [attentionWeights_of_mem allowed Q K i hj]
    exact Finset.softmax_nonneg _ _ _
  · rw [attentionWeights_of_notMem allowed Q K i hj]

/-- On a nonempty allowed set `allowed i`, every allowed attention weight is strictly positive. -/
theorem attentionWeights_pos {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) {i : Fin m}
    (hi : (allowed i).Nonempty) {j : Fin n} (hj : j ∈ allowed i) :
    0 < attentionWeights allowed Q K i j := by
  rw [attentionWeights_of_mem allowed Q K i hj]
  exact Finset.softmax_pos hi _ _

/-- Every masked attention weight is at most `1`. -/
theorem attentionWeights_le_one {m n d_k : ℕ} (allowed : Fin m → Finset (Fin n))
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) (i : Fin m) (j : Fin n) :
    attentionWeights allowed Q K i j ≤ 1 := by
  by_cases hj : j ∈ allowed i
  · rw [attentionWeights_of_mem allowed Q K i hj]
    exact Finset.softmax_le_one _ hj
  · rw [attentionWeights_of_notMem allowed Q K i hj]
    norm_num

/-- On a nonempty allowed set `allowed i`, the masked attention weights sum to `1` over
`allowed i`. -/
@[simp, grind =]
theorem sum_attentionWeights_eq_one {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) {i : Fin m}
    (hi : (allowed i).Nonempty) :
    ∑ j ∈ allowed i, attentionWeights allowed Q K i j = 1 := by
  calc
    ∑ j ∈ allowed i, attentionWeights allowed Q K i j
      = ∑ j ∈ allowed i, (allowed i).softmax (fun r ↦ attentionScore d_k (Q i) (K r)) j :=
        Finset.sum_congr rfl fun j hj ↦ attentionWeights_of_mem allowed Q K i hj
    _ = 1 := Finset.sum_softmax hi _

/-- On a nonempty allowed set `allowed i`, the masked attention weights sum to `1` over all
key indices `Fin n`. -/
theorem sum_univ_attentionWeights_eq_one {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) {i : Fin m}
    (hi : (allowed i).Nonempty) :
    ∑ j : Fin n, attentionWeights allowed Q K i j = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (allowed i))
    fun j _ hj ↦ attentionWeights_of_notMem allowed Q K i hj]
  exact sum_attentionWeights_eq_one Q K hi

/-- On a nonempty allowed set `allowed i`, row `i` of `attentionWeights` is a probability simplex
weight on `allowed i`. -/
theorem isSimplexWeightOn_attentionWeights {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    (Q : Fin m → Fin d_k → ℝ) (K : Fin n → Fin d_k → ℝ) {i : Fin m}
    (hi : (allowed i).Nonempty) :
    (allowed i).IsSimplexWeightOn (attentionWeights allowed Q K i) :=
  ⟨fun j _ ↦ attentionWeights_nonneg allowed Q K i j, sum_attentionWeights_eq_one Q K hi⟩

/-- Row `i` of `attentionWeights` depends only on `Q i` and the keys `K r` at `r ∈ allowed i`. -/
theorem attentionWeights_congr {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    {Q Q' : Fin m → Fin d_k → ℝ} {K K' : Fin n → Fin d_k → ℝ} {i : Fin m}
    (hQ : Q i = Q' i) (hK : ∀ r ∈ allowed i, K r = K' r) :
    attentionWeights allowed Q K i = attentionWeights allowed Q' K' i := by
  ext j
  by_cases hj : j ∈ allowed i
  · rw [attentionWeights_of_mem allowed Q K i hj, attentionWeights_of_mem allowed Q' K' i hj]
    simp only [Finset.softmax_apply, hQ, hK j hj]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hK r hr]
  · rw [attentionWeights_of_notMem allowed Q K i hj, attentionWeights_of_notMem allowed Q' K' i hj]

private lemma contDiff_attentionWeights_apply_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)} {i : Fin m}
    (hi : (allowed i).Nonempty) {Q : E → Fin m → Fin d_k → ℝ} {K : E → Fin n → Fin d_k → ℝ}
    {r : WithTop ℕ∞} (hQ : ContDiff ℝ r (fun x ↦ Q x i))
    (hK : ∀ k ∈ allowed i, ContDiff ℝ r (fun x ↦ K x k)) (j : Fin n) :
    ContDiff ℝ r (fun x ↦ attentionWeights allowed (Q x) (K x) i j) := by
  by_cases hj : j ∈ allowed i
  · have hfun : (fun x ↦ attentionWeights allowed (Q x) (K x) i j) =
        fun x ↦ Real.exp (attentionScore d_k (Q x i) (K x j)) /
          ∑ k ∈ allowed i, Real.exp (attentionScore d_k (Q x i) (K x k)) := by
      ext x
      rw [attentionWeights_of_mem allowed (Q x) (K x) i hj, Finset.softmax_apply]
    rw [hfun]
    have hscore : ∀ k ∈ allowed i,
        ContDiff ℝ r (fun x ↦ attentionScore d_k (Q x i) (K x k)) := fun k hk ↦
      contDiff_attentionScore_comp d_k hQ (hK k hk)
    refine ContDiff.div (Real.contDiff_exp.comp (hscore j hj))
      (ContDiff.sum fun k hk ↦ Real.contDiff_exp.comp (hscore k hk)) ?_
    intro x
    exact (Finset.sum_exp_pos (allowed i) hi _).ne'
  · have hfun : (fun x ↦ attentionWeights allowed (Q x) (K x) i j) = fun _ ↦ (0 : ℝ) := by
      ext x
      exact attentionWeights_of_notMem allowed (Q x) (K x) i hj
    rw [hfun]
    exact contDiff_const

/-- Entry `(i, j)` of `attentionWeights` is `ContDiff ℝ r` jointly in `(Q, K)` whenever
`(allowed i).Nonempty`. -/
theorem contDiff_attentionWeights_apply {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    {i : Fin m} (hi : (allowed i).Nonempty) (j : Fin n) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_k → ℝ) × (Fin n → Fin d_k → ℝ) ↦
      attentionWeights allowed p.1 p.2 i j) :=
  contDiff_attentionWeights_apply_comp hi
    ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_k → ℝ) i).comp contDiff_fst)
    (fun k _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_k → ℝ) k).comp contDiff_snd)
    j

/-- Row `i` of `attentionWeights` is `ContDiff ℝ r` jointly in `(Q, K)` whenever
`(allowed i).Nonempty`. -/
theorem contDiff_attentionWeights {m n d_k : ℕ} {allowed : Fin m → Finset (Fin n)}
    {i : Fin m} (hi : (allowed i).Nonempty) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_k → ℝ) × (Fin n → Fin d_k → ℝ) ↦
      attentionWeights allowed p.1 p.2 i) :=
  contDiff_pi.mpr fun j ↦ contDiff_attentionWeights_apply hi j

end AttentionWeights

/-! ### Scaled Dot-Product Attention -/

section ScaledDotProductAttention

/-- Masked scaled dot-product attention output for query row `i : Fin m` and output coordinate
`a : Fin d_v`. -/
noncomputable def scaledDotProductAttention {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) (a : Fin d_v) : ℝ :=
  ∑ j ∈ allowed i, attentionWeights allowed Q K i j * V j a

/-- Vector-valued definitional expansion of `NeuralNetwork.scaledDotProductAttention`. -/
lemma scaledDotProductAttention_def {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) :
    scaledDotProductAttention allowed Q K V i =
      fun a ↦ ∑ j ∈ allowed i, attentionWeights allowed Q K i j * V j a := rfl

@[simp, grind =]
lemma scaledDotProductAttention_apply {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) (a : Fin d_v) :
    scaledDotProductAttention allowed Q K V i a =
      ∑ j ∈ allowed i, attentionWeights allowed Q K i j * V j a := rfl

/-- Vector-sum expansion of `scaledDotProductAttention allowed Q K V i` as a linear combination of
the value rows `V j`. -/
theorem scaledDotProductAttention_eq_sum_smul {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) :
    scaledDotProductAttention allowed Q K V i =
      ∑ j ∈ allowed i, attentionWeights allowed Q K i j • V j := by
  ext a
  simp only [scaledDotProductAttention_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Full-sum expansion of `scaledDotProductAttention` over all key/value indices `Fin n`. -/
theorem scaledDotProductAttention_eq_sum_univ {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) (a : Fin d_v) :
    scaledDotProductAttention allowed Q K V i a =
      ∑ j : Fin n, attentionWeights allowed Q K i j * V j a := by
  rw [scaledDotProductAttention_apply]
  refine Finset.sum_subset (Finset.subset_univ (allowed i)) fun j _ hj ↦ ?_
  rw [attentionWeights_of_notMem allowed Q K i hj, zero_mul]

/-- When `(allowed i).Nonempty`, `scaledDotProductAttention allowed Q K V i` lies in the convex
hull of the allowed value vectors `{V j | j ∈ allowed i}`. -/
theorem scaledDotProductAttention_mem_convexHull {m n d_k d_v : ℕ}
    {allowed : Fin m → Finset (Fin n)} (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) {i : Fin m}
    (hi : (allowed i).Nonempty) :
    scaledDotProductAttention allowed Q K V i ∈
      convexHull ℝ ((fun j ↦ V j) '' (allowed i : Set (Fin n))) := by
  rw [scaledDotProductAttention_eq_sum_smul]
  refine (convex_convexHull ℝ _).sum_mem
    (fun j _ ↦ attentionWeights_nonneg allowed Q K i j)
    (sum_attentionWeights_eq_one Q K hi) ?_
  intro j hj
  exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- `WithLp.toLp 2` commutes with the convex combination defining
`scaledDotProductAttention`. -/
theorem toLp_scaledDotProductAttention {m n d_k d_v : ℕ}
    (allowed : Fin m → Finset (Fin n)) (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) (V : Fin n → Fin d_v → ℝ) (i : Fin m) :
    WithLp.toLp 2 (scaledDotProductAttention allowed Q K V i) =
      ∑ j ∈ allowed i, attentionWeights allowed Q K i j • WithLp.toLp 2 (V j) := by
  rw [scaledDotProductAttention_eq_sum_smul, WithLp.toLp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact WithLp.toLp_smul 2 (attentionWeights allowed Q K i j) (V j)

/-- Euclidean `ℓ²` norm bound: if `(allowed i).Nonempty` and every allowed value vector has
`EuclideanSpace ℝ (Fin d_v)` norm at most `M`, then the attention output also has norm at most
`M`. -/
theorem norm_toLp_scaledDotProductAttention_le {m n d_k d_v : ℕ}
    {allowed : Fin m → Finset (Fin n)} (Q : Fin m → Fin d_k → ℝ)
    (K : Fin n → Fin d_k → ℝ) {V : Fin n → Fin d_v → ℝ} {i : Fin m}
    (hi : (allowed i).Nonempty) {M : ℝ}
    (hV : ∀ j ∈ allowed i, ‖WithLp.toLp 2 (V j)‖ ≤ M) :
    ‖WithLp.toLp 2 (scaledDotProductAttention allowed Q K V i)‖ ≤ M := by
  rw [toLp_scaledDotProductAttention]
  calc
    ‖∑ j ∈ allowed i, attentionWeights allowed Q K i j • WithLp.toLp 2 (V j)‖
      ≤ ∑ j ∈ allowed i, ‖attentionWeights allowed Q K i j • WithLp.toLp 2 (V j)‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ allowed i, attentionWeights allowed Q K i j * ‖WithLp.toLp 2 (V j)‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (attentionWeights_nonneg allowed Q K i j)]
    _ ≤ ∑ j ∈ allowed i, attentionWeights allowed Q K i j * M :=
        Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hV j hj) (attentionWeights_nonneg allowed Q K i j)
    _ = (∑ j ∈ allowed i, attentionWeights allowed Q K i j) * M := by rw [← Finset.sum_mul]
    _ = M := by rw [sum_attentionWeights_eq_one Q K hi, one_mul]

/-- Row `i` of `scaledDotProductAttention` depends only on `Q i` and on `K j, V j` for
`j ∈ allowed i`. -/
theorem scaledDotProductAttention_congr {m n d_k d_v : ℕ}
    {allowed : Fin m → Finset (Fin n)}
    {Q Q' : Fin m → Fin d_k → ℝ} {K K' : Fin n → Fin d_k → ℝ} {V V' : Fin n → Fin d_v → ℝ}
    {i : Fin m} (hQ : Q i = Q' i)
    (hK : ∀ j ∈ allowed i, K j = K' j)
    (hV : ∀ j ∈ allowed i, V j = V' j) :
    scaledDotProductAttention allowed Q K V i =
      scaledDotProductAttention allowed Q' K' V' i := by
  have hw := attentionWeights_congr (allowed := allowed) hQ hK
  ext a
  simp only [scaledDotProductAttention_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [congrFun hw j, hV j hj]

private lemma contDiff_scaledDotProductAttention_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m n d_k d_v : ℕ} {allowed : Fin m → Finset (Fin n)} {i : Fin m}
    (hi : (allowed i).Nonempty)
    {Q : E → Fin m → Fin d_k → ℝ} {K : E → Fin n → Fin d_k → ℝ} {V : E → Fin n → Fin d_v → ℝ}
    {r : WithTop ℕ∞}
    (hQ : ContDiff ℝ r (fun x ↦ Q x i))
    (hK : ∀ j ∈ allowed i, ContDiff ℝ r (fun x ↦ K x j))
    (hV : ∀ j ∈ allowed i, ContDiff ℝ r (fun x ↦ V x j)) :
    ContDiff ℝ r (fun x ↦ scaledDotProductAttention allowed (Q x) (K x) (V x) i) := by
  refine contDiff_pi.mpr fun a ↦ ?_
  change ContDiff ℝ r
    (fun x ↦ ∑ j ∈ allowed i, attentionWeights allowed (Q x) (K x) i j * V x j a)
  refine ContDiff.sum fun j hj ↦ ?_
  exact (contDiff_attentionWeights_apply_comp hi hQ hK j).mul
    ((contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) a).comp (hV j hj))

/-- Row `i` of `scaledDotProductAttention` is `ContDiff ℝ r` jointly in `(Q, K, V)` whenever
`(allowed i).Nonempty`. -/
theorem contDiff_scaledDotProductAttention {m n d_k d_v : ℕ}
    {allowed : Fin m → Finset (Fin n)} {i : Fin m} (hi : (allowed i).Nonempty)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_k → ℝ) × (Fin n → Fin d_k → ℝ) ×
        (Fin n → Fin d_v → ℝ) ↦
      scaledDotProductAttention allowed p.1 p.2.1 p.2.2 i) :=
  contDiff_scaledDotProductAttention_comp hi
    ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_k → ℝ) i).comp contDiff_fst)
    (fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_k → ℝ) j).comp
      (contDiff_fst.comp contDiff_snd))
    (fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_v → ℝ) j).comp
      (contDiff_snd.comp contDiff_snd))

end ScaledDotProductAttention

/-! ### Causal and Full Attention Masks -/

section Masks

/-- Autoregressive causal self-attention mask permitting token `i` to attend only to keys `j`
with `j.val ≤ i.val`. -/
def causalMask (m : ℕ) (i : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ j.val ≤ i.val)

/-- Full (unmasked) attention mask permitting every query `i : Fin m` to attend to all keys
`Finset.univ : Finset (Fin n)`. -/
def fullMask (m n : ℕ) (_ : Fin m) : Finset (Fin n) :=
  Finset.univ

/-- Definitional expansion of `NeuralNetwork.causalMask`. -/
lemma causalMask_def (m : ℕ) (i : Fin m) :
    causalMask m i = Finset.univ.filter (fun j ↦ j.val ≤ i.val) := rfl

/-- Definitional expansion of `NeuralNetwork.fullMask`. -/
lemma fullMask_def (m n : ℕ) (i : Fin m) : fullMask m n i = Finset.univ := rfl

@[simp, grind =]
lemma mem_causalMask_iff {m : ℕ} {i j : Fin m} : j ∈ causalMask m i ↔ j.val ≤ i.val := by
  simp [causalMask_def]

@[simp]
lemma mem_fullMask {m n : ℕ} (i : Fin m) (j : Fin n) : j ∈ fullMask m n i := by
  simp [fullMask_def]

/-- Every token `i` is allowed to attend to itself under `causalMask m`. -/
theorem self_mem_causalMask {m : ℕ} (i : Fin m) : i ∈ causalMask m i :=
  mem_causalMask_iff.mpr le_rfl

/-- Every row of `causalMask m` is nonempty (since `i ∈ causalMask m i`). -/
theorem causalMask_nonempty {m : ℕ} (i : Fin m) : (causalMask m i).Nonempty :=
  ⟨i, self_mem_causalMask i⟩

/-- For `0 < n`, every row of `fullMask m n` is nonempty. -/
theorem fullMask_nonempty {m n : ℕ} (hn : 0 < n) (i : Fin m) : (fullMask m n i).Nonempty :=
  ⟨⟨0, hn⟩, mem_fullMask i ⟨0, hn⟩⟩

/-- Exact causal invariance of `scaledDotProductAttention` under `causalMask m`: perturbing `Q` at
indices `≠ i` or perturbing `K, V` at future indices `j > i` does not alter row `i`. -/
theorem scaledDotProductAttention_causalMask_congr {m d_k d_v : ℕ}
    {Q Q' : Fin m → Fin d_k → ℝ} {K K' : Fin m → Fin d_k → ℝ} {V V' : Fin m → Fin d_v → ℝ}
    {i : Fin m} (hQ : Q i = Q' i)
    (hK : ∀ j : Fin m, j.val ≤ i.val → K j = K' j)
    (hV : ∀ j : Fin m, j.val ≤ i.val → V j = V' j) :
    scaledDotProductAttention (causalMask m) Q K V i =
      scaledDotProductAttention (causalMask m) Q' K' V' i :=
  scaledDotProductAttention_congr hQ
    (fun j hj ↦ hK j (mem_causalMask_iff.mp hj))
    (fun j hj ↦ hV j (mem_causalMask_iff.mp hj))

end Masks

/-! ### Single-Head and Multi-Head Attention -/

section AttentionModules

private lemma contDiff_affineLayer_eval_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (L : AffineLayer m n) {f : E → Fin m → ℝ} {r : WithTop ℕ∞}
    (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun x ↦ L.eval (f x)) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  change ContDiff ℝ r fun x ↦ (∑ j : Fin m, L.weight i j * f x j) + L.bias i
  exact (ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp hf)).add contDiff_const

/-- A single scaled dot-product attention head with affine query, key, and value projections from
`ℝ^{d_model}` into `ℝ^{d_k}`, `ℝ^{d_k}`, and `ℝ^{d_v}`. -/
@[ext]
structure AttentionHead (d_model d_k d_v : ℕ) where
  /-- Affine query projection `W_Q : ℝ^{d_model} → ℝ^{d_k}`. -/
  wq : AffineLayer d_model d_k
  /-- Affine key projection `W_K : ℝ^{d_model} → ℝ^{d_k}`. -/
  wk : AffineLayer d_model d_k
  /-- Affine value projection `W_V : ℝ^{d_model} → ℝ^{d_v}`. -/
  wv : AffineLayer d_model d_v

namespace AttentionHead

/-- Evaluate an `AttentionHead` on query token sequence `Xq : Fin m → Fin d_model → ℝ` and
key/value token sequence `Xkv : Fin n → Fin d_model → ℝ` under mask `allowed`. Self-attention is
obtained at `n = m` with `Xq = Xkv = X`. -/
noncomputable def eval {d_model d_k d_v : ℕ} (H : AttentionHead d_model d_k d_v)
    {m n : ℕ} (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    Fin m → Fin d_v → ℝ :=
  scaledDotProductAttention allowed
    (fun i ↦ H.wq.eval (Xq i))
    (fun j ↦ H.wk.eval (Xkv j))
    (fun j ↦ H.wv.eval (Xkv j))

/-- Definitional expansion of `AttentionHead.eval`. -/
lemma eval_def {d_model d_k d_v : ℕ} (H : AttentionHead d_model d_k d_v)
    {m n : ℕ} (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    H.eval allowed Xq Xkv =
      scaledDotProductAttention allowed
        (fun i ↦ H.wq.eval (Xq i))
        (fun j ↦ H.wk.eval (Xkv j))
        (fun j ↦ H.wv.eval (Xkv j)) := rfl

@[simp, grind =]
lemma eval_apply {d_model d_k d_v : ℕ} (H : AttentionHead d_model d_k d_v)
    {m n : ℕ} (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ)
    (i : Fin m) (a : Fin d_v) :
    H.eval allowed Xq Xkv i a =
      scaledDotProductAttention allowed
        (fun r ↦ H.wq.eval (Xq r))
        (fun j ↦ H.wk.eval (Xkv j))
        (fun j ↦ H.wv.eval (Xkv j)) i a := rfl

private lemma contDiff_eval_row_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d_model d_k d_v m n : ℕ} (H : AttentionHead d_model d_k d_v)
    {allowed : Fin m → Finset (Fin n)} {i : Fin m} (hi : (allowed i).Nonempty)
    {Xq : E → Fin m → Fin d_model → ℝ} {Xkv : E → Fin n → Fin d_model → ℝ}
    {r : WithTop ℕ∞}
    (hXq : ContDiff ℝ r (fun x ↦ Xq x i))
    (hXkv : ∀ j ∈ allowed i, ContDiff ℝ r (fun x ↦ Xkv x j)) :
    ContDiff ℝ r (fun x ↦ H.eval allowed (Xq x) (Xkv x) i) :=
  contDiff_scaledDotProductAttention_comp hi
    (contDiff_affineLayer_eval_comp H.wq hXq)
    (fun j hj ↦ contDiff_affineLayer_eval_comp H.wk (hXkv j hj))
    (fun j hj ↦ contDiff_affineLayer_eval_comp H.wv (hXkv j hj))

/-- Row `i` of `H.eval allowed p.1 p.2` is `ContDiff ℝ r` jointly in `(Xq, Xkv)` whenever
`(allowed i).Nonempty`. -/
theorem contDiff_eval_row {d_model d_k d_v m n : ℕ} (H : AttentionHead d_model d_k d_v)
    {allowed : Fin m → Finset (Fin n)} {i : Fin m} (hi : (allowed i).Nonempty)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_model → ℝ) ↦
      H.eval allowed p.1 p.2 i) :=
  H.contDiff_eval_row_comp hi
    ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp contDiff_fst)
    (fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) j).comp contDiff_snd)

/-- Full sequence evaluation `H.eval allowed p.1 p.2` is `ContDiff ℝ r` jointly in `(Xq, Xkv)`
whenever every mask row `allowed i` is nonempty. -/
theorem contDiff_eval {d_model d_k d_v m n : ℕ} (H : AttentionHead d_model d_k d_v)
    {allowed : Fin m → Finset (Fin n)} (hallowed : ∀ i, (allowed i).Nonempty)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_model → ℝ) ↦
      H.eval allowed p.1 p.2) :=
  contDiff_pi.mpr fun i ↦ H.contDiff_eval_row (hallowed i)

/-- Self-attention evaluation `X ↦ H.eval allowed X X` is `ContDiff ℝ r` whenever every mask row
`allowed i` is nonempty. -/
theorem contDiff_eval_self {d_model d_k d_v m : ℕ} (H : AttentionHead d_model d_k d_v)
    {allowed : Fin m → Finset (Fin m)} (hallowed : ∀ i, (allowed i).Nonempty)
    {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun X : Fin m → Fin d_model → ℝ ↦ H.eval allowed X X) :=
  contDiff_pi.mpr fun i ↦ H.contDiff_eval_row_comp (hallowed i)
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i)
    (fun j _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) j)

/-- Exact causal invariance for a single `AttentionHead` under `causalMask m`. -/
theorem causalMask_congr {d_model d_k d_v m : ℕ} (H : AttentionHead d_model d_k d_v)
    {Xq Xq' Xkv Xkv' : Fin m → Fin d_model → ℝ} {i : Fin m}
    (hq : Xq i = Xq' i) (hkv : ∀ j : Fin m, j.val ≤ i.val → Xkv j = Xkv' j) :
    H.eval (causalMask m) Xq Xkv i = H.eval (causalMask m) Xq' Xkv' i :=
  scaledDotProductAttention_causalMask_congr
    (by rw [hq])
    (fun j hj ↦ by rw [hkv j hj])
    (fun j hj ↦ by rw [hkv j hj])

/-- Self-attention causal invariance for `AttentionHead.eval (causalMask m) X X`. -/
theorem causalMask_congr_self {d_model d_k d_v m : ℕ} (H : AttentionHead d_model d_k d_v)
    {X X' : Fin m → Fin d_model → ℝ} {i : Fin m}
    (hX : ∀ j : Fin m, j.val ≤ i.val → X j = X' j) :
    H.eval (causalMask m) X X i = H.eval (causalMask m) X' X' i :=
  H.causalMask_congr (hX i le_rfl) hX

end AttentionHead

/-- Multi-head attention layer with `h` parallel `AttentionHead` modules and an affine output
projection `wo : ℝ^{h * d_v} → ℝ^{d_model}`. -/
@[ext]
structure MultiHeadAttention (h d_model d_k d_v : ℕ) where
  /-- Family of `h` parallel attention heads. -/
  heads : Fin h → AttentionHead d_model d_k d_v
  /-- Output affine projection combining concatenated head outputs. -/
  wo : AffineLayer (h * d_v) d_model

namespace MultiHeadAttention

/-- Concatenation of all `h` attention head outputs at query row `i` into `Fin (h * d_v) → ℝ`
via `finProdFinEquiv.symm`. -/
noncomputable def concatHeads {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ)
    (i : Fin m) (r : Fin (h * d_v)) : ℝ :=
  (M.heads (finProdFinEquiv.symm r).1).eval allowed Xq Xkv i (finProdFinEquiv.symm r).2

/-- Definitional expansion of `MultiHeadAttention.concatHeads`. -/
lemma concatHeads_def {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) (i : Fin m) :
    M.concatHeads allowed Xq Xkv i = fun r ↦
      (M.heads (finProdFinEquiv.symm r).1).eval allowed Xq Xkv i (finProdFinEquiv.symm r).2 := rfl

@[grind =]
lemma concatHeads_apply {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ)
    (i : Fin m) (r : Fin (h * d_v)) :
    M.concatHeads allowed Xq Xkv i r =
      (M.heads (finProdFinEquiv.symm r).1).eval allowed Xq Xkv i (finProdFinEquiv.symm r).2 := rfl

@[simp, grind =]
lemma concatHeads_finProdFinEquiv {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ)
    (i : Fin m) (k : Fin h) (a : Fin d_v) :
    M.concatHeads allowed Xq Xkv i (finProdFinEquiv (k, a)) =
      (M.heads k).eval allowed Xq Xkv i a := by
  rw [concatHeads_apply, Equiv.symm_apply_apply]

/-- Evaluate a `MultiHeadAttention` module on query sequence `Xq` and key/value sequence `Xkv`
under mask `allowed`. -/
noncomputable def eval {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  fun i ↦ M.wo.eval (M.concatHeads allowed Xq Xkv i)

/-- Definitional expansion of `MultiHeadAttention.eval`. -/
lemma eval_def {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ) :
    M.eval allowed Xq Xkv = fun i ↦ M.wo.eval (M.concatHeads allowed Xq Xkv i) := rfl

@[simp, grind =]
lemma eval_apply {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) (allowed : Fin m → Finset (Fin n))
    (Xq : Fin m → Fin d_model → ℝ) (Xkv : Fin n → Fin d_model → ℝ)
    (i : Fin m) (a : Fin d_model) :
    M.eval allowed Xq Xkv i a = M.wo.eval (M.concatHeads allowed Xq Xkv i) a := rfl

private lemma contDiff_eval_row_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h d_model d_k d_v m n : ℕ} (M : MultiHeadAttention h d_model d_k d_v)
    {allowed : Fin m → Finset (Fin n)} {i : Fin m} (hi : (allowed i).Nonempty)
    {Xq : E → Fin m → Fin d_model → ℝ} {Xkv : E → Fin n → Fin d_model → ℝ}
    {r : WithTop ℕ∞}
    (hXq : ContDiff ℝ r (fun x ↦ Xq x i))
    (hXkv : ∀ j ∈ allowed i, ContDiff ℝ r (fun x ↦ Xkv x j)) :
    ContDiff ℝ r (fun x ↦ M.eval allowed (Xq x) (Xkv x) i) := by
  have hcat : ContDiff ℝ r (fun x ↦ M.concatHeads allowed (Xq x) (Xkv x) i) := by
    refine contDiff_pi.mpr fun s ↦ ?_
    exact (contDiff_apply ℝ (fun _ : Fin d_v ↦ ℝ) (finProdFinEquiv.symm s).2).comp
      ((M.heads (finProdFinEquiv.symm s).1).contDiff_eval_row_comp hi hXq hXkv)
  exact contDiff_affineLayer_eval_comp M.wo hcat

/-- Row `i` of `M.eval allowed p.1 p.2` is `ContDiff ℝ r` jointly in `(Xq, Xkv)` whenever
`(allowed i).Nonempty`. -/
theorem contDiff_eval_row {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {allowed : Fin m → Finset (Fin n)}
    {i : Fin m} (hi : (allowed i).Nonempty) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_model → ℝ) ↦
      M.eval allowed p.1 p.2 i) :=
  M.contDiff_eval_row_comp hi
    ((contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i).comp contDiff_fst)
    (fun j _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ Fin d_model → ℝ) j).comp contDiff_snd)

/-- Full sequence evaluation `M.eval allowed p.1 p.2` is `ContDiff ℝ r` jointly in `(Xq, Xkv)`
whenever every mask row `allowed i` is nonempty. -/
theorem contDiff_eval {h d_model d_k d_v m n : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {allowed : Fin m → Finset (Fin n)}
    (hallowed : ∀ i, (allowed i).Nonempty) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun p : (Fin m → Fin d_model → ℝ) × (Fin n → Fin d_model → ℝ) ↦
      M.eval allowed p.1 p.2) :=
  contDiff_pi.mpr fun i ↦ M.contDiff_eval_row (hallowed i)

/-- Self-attention evaluation `X ↦ M.eval allowed X X` is `ContDiff ℝ r` whenever every mask row
`allowed i` is nonempty. -/
theorem contDiff_eval_self {h d_model d_k d_v m : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {allowed : Fin m → Finset (Fin m)}
    (hallowed : ∀ i, (allowed i).Nonempty) {r : WithTop ℕ∞} :
    ContDiff ℝ r (fun X : Fin m → Fin d_model → ℝ ↦ M.eval allowed X X) :=
  contDiff_pi.mpr fun i ↦ M.contDiff_eval_row_comp (hallowed i)
    (contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) i)
    (fun j _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ Fin d_model → ℝ) j)

/-- Exact causal invariance for `MultiHeadAttention` under `causalMask m`. -/
theorem causalMask_congr {h d_model d_k d_v m : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {Xq Xq' Xkv Xkv' : Fin m → Fin d_model → ℝ}
    {i : Fin m} (hq : Xq i = Xq' i) (hkv : ∀ j : Fin m, j.val ≤ i.val → Xkv j = Xkv' j) :
    M.eval (causalMask m) Xq Xkv i = M.eval (causalMask m) Xq' Xkv' i := by
  rw [eval_def, eval_def]
  dsimp only
  congr 1
  ext r
  rw [concatHeads_apply, concatHeads_apply,
    (M.heads (finProdFinEquiv.symm r).1).causalMask_congr hq hkv]

/-- Self-attention causal invariance for `MultiHeadAttention.eval (causalMask m) X X`. -/
theorem causalMask_congr_self {h d_model d_k d_v m : ℕ}
    (M : MultiHeadAttention h d_model d_k d_v) {X X' : Fin m → Fin d_model → ℝ}
    {i : Fin m} (hX : ∀ j : Fin m, j.val ≤ i.val → X j = X' j) :
    M.eval (causalMask m) X X i = M.eval (causalMask m) X' X' i :=
  M.causalMask_congr (hX i le_rfl) hX

end MultiHeadAttention

end AttentionModules

/-! ### Non-Vacuity and Causal-vs-Full Separation Witness -/

section Witnesses

private def witnessIdLayer : AffineLayer 2 2 where
  weight := 1
  bias := 0

private def witnessScaleLayer (c : ℝ) : AffineLayer 2 2 where
  weight := c • 1
  bias := 0

private def witnessHead0 : AttentionHead 2 2 2 where
  wq := witnessIdLayer
  wk := witnessIdLayer
  wv := witnessIdLayer

private def witnessHead1 : AttentionHead 2 2 2 where
  wq := witnessIdLayer
  wk := witnessScaleLayer 2
  wv := witnessIdLayer

private def witnessOutLayer : AffineLayer (2 * 2) 2 where
  weight := Matrix.of fun i r ↦ if r.val % 2 = i.val then 1 else 0
  bias := 0

private def witnessMHA : MultiHeadAttention 2 2 2 2 where
  heads := fun k ↦ if k = 0 then witnessHead0 else witnessHead1
  wo := witnessOutLayer

private def witnessSeqA : Fin 2 → Fin 2 → ℝ :=
  fun _ a ↦ if a = 0 then 1 else 0

private def witnessSeqB : Fin 2 → Fin 2 → ℝ :=
  fun j a ↦ if j = 0 then (if a = 0 then 1 else 0) else (if a = 1 then 1 else 0)

private lemma witnessMHA_eval_one (allowed : Fin 2 → Finset (Fin 2)) (X : Fin 2 → Fin 2 → ℝ) :
    witnessMHA.eval allowed X X 0 1 =
      (witnessMHA.heads 0).eval allowed X X 0 1 +
        (witnessMHA.heads 1).eval allowed X X 0 1 := by
  rw [MultiHeadAttention.eval_apply, AffineLayer.eval_apply]
  have hbias : witnessMHA.wo.bias 1 = 0 := rfl
  rw [hbias, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hw0 : witnessMHA.wo.weight 1 0 = 0 := by simp [witnessMHA, witnessOutLayer]
  have hw1 : witnessMHA.wo.weight 1 1 = 1 := by simp [witnessMHA, witnessOutLayer]
  have hw2 : witnessMHA.wo.weight 1 2 = 0 := by simp [witnessMHA, witnessOutLayer]
  have hw3 : witnessMHA.wo.weight 1 3 = 1 := by simp [witnessMHA, witnessOutLayer]
  have hr1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = (0, 1) := by decide
  have hr3 : finProdFinEquiv.symm (3 : Fin (2 * 2)) = (1, 1) := by decide
  rw [hw0, hw1, hw2, hw3, zero_mul, zero_add, one_mul, zero_mul, add_zero, one_mul,
    MultiHeadAttention.concatHeads_apply, MultiHeadAttention.concatHeads_apply, hr1, hr3]

/-- Nontrivial witness on `h = 2, d_model = 2, d_k = 2, d_v = 2, m = 2`: two token sequences
agreeing at index `0` and differing at index `1` produce identical row-`0` outputs under
`causalMask 2`, whereas `fullMask 2 2` is strictly sensitive at row `0` to the change at token `1`.
-/
theorem exists_multiHeadAttention_causalMask_invariant_and_fullMask_sensitive :
    ∃ (M : MultiHeadAttention 2 2 2 2) (X X' : Fin 2 → Fin 2 → ℝ),
      X 0 = X' 0 ∧
      X 1 ≠ X' 1 ∧
      M.eval (causalMask 2) X X 0 = M.eval (causalMask 2) X' X' 0 ∧
      M.eval (fullMask 2 2) X X 0 ≠ M.eval (fullMask 2 2) X' X' 0 := by
  refine ⟨witnessMHA, witnessSeqA, witnessSeqB, ?_, ?_, ?_, ?_⟩
  · ext a
    simp [witnessSeqA, witnessSeqB]
  · intro h
    have h0 := congrFun h 0
    simp [witnessSeqA, witnessSeqB] at h0
  · refine witnessMHA.causalMask_congr_self fun j hj ↦ ?_
    have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
    subst hj0
    ext a
    simp [witnessSeqA, witnessSeqB]
  · intro h
    have hcoord := congrFun h 1
    have hA_head (k : Fin 2) :
        (witnessMHA.heads k).eval (fullMask 2 2) witnessSeqA witnessSeqA 0 1 = 0 := by
      have hwv : ∀ j : Fin 2, (witnessMHA.heads k).wv.eval (witnessSeqA j) 1 = 0 := by
        intro j
        fin_cases k <;> fin_cases j <;>
          simp [witnessMHA, witnessHead0, witnessHead1, witnessIdLayer,
            witnessSeqA, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      rw [AttentionHead.eval_apply, scaledDotProductAttention_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hwv j, mul_zero]
    have hA_val : witnessMHA.eval (fullMask 2 2) witnessSeqA witnessSeqA 0 1 = 0 := by
      rw [witnessMHA_eval_one, hA_head 0, hA_head 1, add_zero]
    have hB_head_pos (k : Fin 2) :
        0 < (witnessMHA.heads k).eval (fullMask 2 2) witnessSeqB witnessSeqB 0 1 := by
      have hwv0 : (witnessMHA.heads k).wv.eval (witnessSeqB 0) 1 = 0 := by
        fin_cases k <;> simp [witnessMHA, witnessHead0, witnessHead1, witnessIdLayer,
          witnessSeqB, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      have hwv1 : (witnessMHA.heads k).wv.eval (witnessSeqB 1) 1 = 1 := by
        fin_cases k <;> simp [witnessMHA, witnessHead0, witnessHead1, witnessIdLayer,
          witnessSeqB, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
      have hw1 : 0 < attentionWeights (fullMask 2 2)
          (fun r ↦ (witnessMHA.heads k).wq.eval (witnessSeqB r))
          (fun j ↦ (witnessMHA.heads k).wk.eval (witnessSeqB j)) 0 1 :=
        attentionWeights_pos _ _ (fullMask_nonempty (by norm_num) 0) (mem_fullMask 0 1)
      rw [AttentionHead.eval_apply, scaledDotProductAttention_apply, fullMask_def,
        Fin.sum_univ_two, hwv0, hwv1, mul_zero, zero_add, mul_one]
      exact hw1
    have hB_pos : 0 < witnessMHA.eval (fullMask 2 2) witnessSeqB witnessSeqB 0 1 := by
      rw [witnessMHA_eval_one]
      exact add_pos (hB_head_pos 0) (hB_head_pos 1)
    linarith [hcoord, hA_val, hB_pos]

end Witnesses

end NeuralNetwork
