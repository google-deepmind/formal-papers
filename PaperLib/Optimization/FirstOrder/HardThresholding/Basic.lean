module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Lexicographic Hard Thresholding, Tight Golden-Ratio Approximation, and Subblock $\ell_2$ Bounds

This module develops deterministic vector hard thresholding on finite linearly ordered index types,
the tight golden-ratio relative perturbation inequality for top-$K$ magnitude selection, and
entrywise-bounded matrix and subblock $\ell_2 \to \ell_2$ operator norm bounds under standard Lean
axioms:

1. **Lexicographic top-$K$ magnitude support and vector hard thresholding**: the total order
   `Matrix.magLexLe` sorting coordinates by descending magnitude $|x_i|$ with ascending-index tie
   breaking, the canonical top-$K$ support `Matrix.topMagSupport`, order-isomorphism transport
   (`Matrix.topMagSupport_comp_orderIso`), and the hard-thresholding operator
   `Matrix.vecHardThreshold` with sparsity, fixed-point, Euclidean best-$K$-term optimality, and
   explicit tie-breaking witnesses on `Fin 2`.
2. **Tight golden-ratio relative error bound and sharpness**: using `Real.goldenRatio`
   ($\omega = \frac{1+\sqrt{5}}{2}$), the general top-magnitude inequality
   `Matrix.vecL2Norm_sub_vecRestrict_le_goldenRatio` bounding $\|x - z_S\|_2$ by
   $\omega \|(x - z)_{\mathrm{supp}(x) \cup \mathrm{supp}(z_S)}\|_2$ for every $K$-sparse $x$,
   specialized `Matrix.vecHardThreshold` corollaries, comparison with the classical factor-$2$
   bound (`Matrix.vecL2Norm_sub_vecHardThreshold_le_two_mul`), and exact radical-chain attainment
   on `Fin 2` (`Matrix.vecL2Norm_sub_vecHardThreshold_goldenRatio_fin2`).
3. **Entry-bounded matrix and subblock $\ell_2 \to \ell_2$ bounds**: geometric-mean
   ($\sqrt{|I|\,|J|}\,\gamma$) and arithmetic-mean ($\frac{|I|+|J|}{2}\,\gamma$) Euclidean operator
   bounds for full matrices and coordinate-restricted subblocks, together with universal
   $\gamma > 0$ attainment on `Fin 2` (`Matrix.vecL2Norm_mulVec_const_fin2_eq`).

## Main declarations

- `Matrix.magLexLe`, `Matrix.topMagSupport`, `Matrix.card_topMagSupport`,
  `Matrix.abs_lt_or_eq_and_lt_of_mem_topMagSupport`, `Matrix.abs_le_of_mem_topMagSupport`,
  `Matrix.isTopMagnitudeSupport_topMagSupport`,
  `Matrix.sparseSupport_subset_topMagSupport_of_isSparseVec`, `Matrix.topMagSupport_comp_orderIso`.
- `Matrix.vecHardThreshold`, `Matrix.isSparseVec_vecHardThreshold`,
  `Matrix.vecHardThreshold_eq_self_iff`, `Matrix.vecL2Norm_sub_vecRestrict_le`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_le`, `Matrix.topMagSupport_one_ones_fin2`,
  `Matrix.vecHardThreshold_one_ones_fin2`.
- `Matrix.vecL2Norm_sub_vecRestrict_le_goldenRatio`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio_topMagSupport`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio_all`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_le_two_mul`,
  `Matrix.vecL2Norm_sub_vecHardThreshold_goldenRatio_fin2`,
  `Matrix.exists_vecL2Norm_sub_vecHardThreshold_eq_goldenRatio`.
- `Matrix.vecL2Norm_mulVec_le_sqrt_card_mul`, `Matrix.vecL2Norm_mulVec_le_avg_card_mul`,
  `Matrix.vecL2Norm_vecRestrict_mulVec_le_sqrt_card_mul`,
  `Matrix.vecL2Norm_vecRestrict_mulVec_le_avg_card_mul`,
  `Matrix.vecL2Norm_vecRestrict_mulVec_vecRestrict_le_sqrt_card_mul`,
  `Matrix.vecL2Norm_vecRestrict_mulVec_vecRestrict_le_avg_card_mul`,
  `Matrix.vecL2Norm_mulVec_const_fin2_eq`,
  `Matrix.exists_vecL2Norm_mulVec_eq_avg_card_mul_fin2`.

## References

* Yun-Bin Zhao, Zhong-Feng Sun, *Splitting Alternating Algorithms for Sparse Solutions of Linear
  Systems with Concatenated Orthogonal Matrices*, arXiv:2509.24558 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Lexicographic top-$K$ magnitude support and vector hard thresholding -/

section MagLexOrder

/-- Descending-magnitude, ascending-index lexicographic order on coordinates of
$x \in \mathbb{R}^n$: index $i$ precedes or equals $j$ iff $|x_j| < |x_i|$, or
$|x_i| = |x_j|$ and $i \le j$. -/
def magLexLe {n : Type*} [LE n] (x : n → ℝ) (i j : n) : Prop :=
  |x j| < |x i| ∨ (|x i| = |x j| ∧ i ≤ j)

/-- Definitional unfolding of `Matrix.magLexLe`. -/
theorem magLexLe_def {n : Type*} [LE n] (x : n → ℝ) (i j : n) :
    magLexLe x i j = (|x j| < |x i| ∨ (|x i| = |x j| ∧ i ≤ j)) := by rfl

/-- Equivalence characterization of `Matrix.magLexLe`. -/
@[simp, grind =]
theorem magLexLe_iff {n : Type*} [LE n] {x : n → ℝ} {i j : n} :
    magLexLe x i j ↔ |x j| < |x i| ∨ (|x i| = |x j| ∧ i ≤ j) := Iff.rfl

/-- Classical decidability of `Matrix.magLexLe`. -/
noncomputable instance instDecidableRelMagLexLe {n : Type*} [LE n] (x : n → ℝ) :
    DecidableRel (magLexLe x) :=
  Classical.decRel _

/-- Transitivity of `Matrix.magLexLe` when `n` carries a preorder. -/
instance instIsTransMagLexLe {n : Type*} [Preorder n] (x : n → ℝ) :
    IsTrans n (magLexLe x) where
  trans i j k hij hjk := by
    rcases hij with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases hjk with hlt₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (hlt₂.trans hlt₁)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁ ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, hle₁.trans hle₂⟩

/-- Antisymmetry of `Matrix.magLexLe` when `n` carries a partial order. -/
instance instAntisymmMagLexLe {n : Type*} [PartialOrder n] (x : n → ℝ) :
    Std.Antisymm (magLexLe x) where
  antisymm i j hij hji := by
    rcases hij with hlt₁ | ⟨_, hle₁⟩ <;> rcases hji with hlt₂ | ⟨heq₂, hle₂⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm hle₁ hle₂

/-- Totality of `Matrix.magLexLe` when `n` carries a linear order. -/
instance instTotalMagLexLe {n : Type*} [LinearOrder n] (x : n → ℝ) :
    Std.Total (magLexLe x) where
  total i j := by
    rcases lt_trichotomy |x i| |x j| with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq, hij⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
    · exact Or.inl (Or.inl hgt)

/-- Positive and negative tie-breaking witnesses for `Matrix.magLexLe` on `Fin 2`. -/
theorem exists_magLexLe_and_not_fin2 :
    (∃ i j : Fin 2, i ≠ j ∧ magLexLe (![1, 1] : Fin 2 → ℝ) i j) ∧
      (∃ i j : Fin 2, ¬ magLexLe (![1, 1] : Fin 2 → ℝ) i j) :=
  ⟨⟨0, 1, by decide, Or.inr ⟨by simp, Fin.zero_le 1⟩⟩, ⟨1, 0, by simp⟩⟩

end MagLexOrder

section LexHardThresholding

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- Canonical lexicographic top-$K$ magnitude support of $x \in \mathbb{R}^n$, obtained by sorting
all indices in descending order of $|x_i|$ (breaking magnitude ties by ascending index in `n`) and
retaining the first $K$ indices. -/
noncomputable def topMagSupport (K : ℕ) (x : n → ℝ) : Finset n :=
  ((Finset.univ.sort (magLexLe x)).take K).toFinset

/-- Definitional unfolding of `Matrix.topMagSupport`. -/
theorem topMagSupport_def (K : ℕ) (x : n → ℝ) :
    topMagSupport K x = ((Finset.univ.sort (magLexLe x)).take K).toFinset := by rfl

/-- The lexicographic top-$K$ support of $x \in \mathbb{R}^n$ has cardinality $\min(K, |n|)$. -/
@[simp, grind =]
theorem card_topMagSupport (K : ℕ) (x : n → ℝ) :
    (topMagSupport K x).card = min K (Fintype.card n) := by
  rw [topMagSupport_def, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).take),
    List.length_take, Finset.length_sort, Finset.card_univ]

/-- The lexicographic top-$K$ support of any vector has cardinality at most $K$. -/
theorem card_topMagSupport_le (K : ℕ) (x : n → ℝ) :
    (topMagSupport K x).card ≤ K := by
  rw [card_topMagSupport]; exact min_le_left _ _

/-- At sparsity level $0$, `Matrix.topMagSupport` is empty. -/
@[simp, grind =]
theorem topMagSupport_zero_left (x : n → ℝ) : topMagSupport 0 x = ∅ := by
  simp [topMagSupport_def]

/-- When the ambient dimension is at most $K$, `Matrix.topMagSupport` selects all coordinates. -/
theorem topMagSupport_of_card_le {K : ℕ} (hK : Fintype.card n ≤ K) (x : n → ℝ) :
    topMagSupport K x = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [card_topMagSupport, min_eq_right hK])

/-- Every index $i$ inside `Matrix.topMagSupport` strictly dominates every excluded index $j$ in
magnitude, or ties in magnitude with $i < j$. -/
theorem abs_lt_or_eq_and_lt_of_mem_topMagSupport {K : ℕ} {x : n → ℝ} {i j : n}
    (hi : i ∈ topMagSupport K x) (hj : j ∉ topMagSupport K x) :
    |x j| < |x i| ∨ (|x i| = |x j| ∧ i < j) := by
  have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
  rw [topMagSupport_def, List.mem_toFinset] at hi hj
  have hj_mem : j ∈ Finset.univ.sort (magLexLe x) :=
    (Finset.mem_sort (magLexLe x)).mpr (Finset.mem_univ j)
  rw [← List.take_append_drop K (Finset.univ.sort (magLexLe x)), List.mem_append] at hj_mem
  have hj_drop : j ∈ (Finset.univ.sort (magLexLe x)).drop K := hj_mem.resolve_left hj
  have hpw := Finset.pairwise_sort (Finset.univ : Finset n) (magLexLe x)
  rw [← List.take_append_drop K (Finset.univ.sort (magLexLe x)), List.pairwise_append] at hpw
  rcases hpw.2.2 i hi j hj_drop with hlt | ⟨heq, hle⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, lt_of_le_of_ne hle hne⟩

/-- Every index in `Matrix.topMagSupport` has magnitude at least that of any excluded index. -/
theorem abs_le_of_mem_topMagSupport {K : ℕ} {x : n → ℝ} {i j : n}
    (hi : i ∈ topMagSupport K x) (hj : j ∉ topMagSupport K x) :
    |x j| ≤ |x i| := by
  rcases abs_lt_or_eq_and_lt_of_mem_topMagSupport hi hj with hlt | ⟨heq, -⟩
  · exact hlt.le
  · exact heq.symm.le

/-- The lexicographic top-$K$ support satisfies `Matrix.IsTopMagnitudeSupport`. -/
theorem isTopMagnitudeSupport_topMagSupport (K : ℕ) (x : n → ℝ) :
    IsTopMagnitudeSupport K x (topMagSupport K x) := by
  rw [isTopMagnitudeSupport_iff]
  exact ⟨card_topMagSupport K x, fun _ hi _ hj ↦ abs_le_of_mem_topMagSupport hi hj⟩

/-- The nonzero support of any $K$-sparse vector is contained in `Matrix.topMagSupport K x`. -/
theorem sparseSupport_subset_topMagSupport_of_isSparseVec {K : ℕ} {x : n → ℝ}
    (hx : IsSparseVec K x) : sparseSupport x ⊆ topMagSupport K x := by
  intro j hj
  by_contra hj_not
  have hj0 : 0 < |x j| := abs_pos.mpr (mem_sparseSupport_iff.mp hj)
  have hsub : insert j (topMagSupport K x) ⊆ sparseSupport x :=
    Finset.insert_subset_iff.mpr ⟨hj, fun i hi ↦
      mem_sparseSupport_iff.mpr (abs_pos.mp (hj0.trans_le (abs_le_of_mem_topMagSupport hi hj_not)))⟩
  have hle₁ : (insert j (topMagSupport K x)).card ≤ K :=
    (Finset.card_le_card hsub).trans (isSparseVec_iff_card_sparseSupport_le.mp hx)
  have hle₂ : (insert j (topMagSupport K x)).card ≤ Fintype.card n := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hj_not, card_topMagSupport] at hle₁ hle₂
  omega

/-- Lexicographic vector hard-thresholding operator $\mathcal{H}_K(x)$, keeping the top-$K$
entries of $x \in \mathbb{R}^n$ in magnitude (breaking ties by smallest coordinate index) and
setting all remaining entries to zero. -/
noncomputable def vecHardThreshold (K : ℕ) (x : n → ℝ) : n → ℝ :=
  vecRestrict (topMagSupport K x) x

/-- Definitional unfolding of `Matrix.vecHardThreshold`. -/
theorem vecHardThreshold_def (K : ℕ) (x : n → ℝ) :
    vecHardThreshold K x = vecRestrict (topMagSupport K x) x := by rfl

/-- Coordinate evaluation of `Matrix.vecHardThreshold`. -/
@[simp, grind =]
theorem vecHardThreshold_apply (K : ℕ) (x : n → ℝ) (i : n) :
    vecHardThreshold K x i = if i ∈ topMagSupport K x then x i else 0 := by
  rw [vecHardThreshold_def, vecRestrict_apply]

/-- Hard thresholding at sparsity level $0$ maps every vector to $0$. -/
@[simp, grind =]
theorem vecHardThreshold_zero_left (x : n → ℝ) : vecHardThreshold 0 x = 0 := by
  rw [vecHardThreshold_def, topMagSupport_zero_left, vecRestrict_empty]

/-- Hard thresholding preserves the zero vector at every sparsity level $K$. -/
@[simp, grind =]
theorem vecHardThreshold_zero_right (K : ℕ) : vecHardThreshold K (0 : n → ℝ) = 0 := by
  rw [vecHardThreshold_def, vecRestrict_zero]

/-- When the ambient dimension is at most $K$, `Matrix.vecHardThreshold` is the identity map. -/
theorem vecHardThreshold_of_card_le {K : ℕ} (hK : Fintype.card n ≤ K) (x : n → ℝ) :
    vecHardThreshold K x = x := by
  rw [vecHardThreshold_def, topMagSupport_of_card_le hK]; ext i; simp

/-- The nonzero support of `Matrix.vecHardThreshold K x` lies inside `Matrix.topMagSupport K x`. -/
theorem sparseSupport_vecHardThreshold_subset (K : ℕ) (x : n → ℝ) :
    sparseSupport (vecHardThreshold K x) ⊆ topMagSupport K x := by
  intro i hi; by_contra hnot; simp [hnot] at hi

/-- For every $K$ and $x$, `Matrix.vecHardThreshold K x` is $K$-sparse. -/
theorem isSparseVec_vecHardThreshold (K : ℕ) (x : n → ℝ) :
    IsSparseVec K (vecHardThreshold K x) :=
  (isSparseVec_vecRestrict (topMagSupport K x) x).mono (card_topMagSupport_le K x)

/-- Fixed-point characterization: `Matrix.vecHardThreshold K x = x` iff `x` is $K$-sparse. -/
@[simp]
theorem vecHardThreshold_eq_self_iff {K : ℕ} {x : n → ℝ} :
    vecHardThreshold K x = x ↔ IsSparseVec K x := by
  refine ⟨fun h ↦ h ▸ isSparseVec_vecHardThreshold K x, fun hx ↦ ?_⟩
  rw [vecHardThreshold_def]
  refine vecRestrict_eq_self_of_support_subset fun j hj ↦ ?_
  by_contra hne
  exact hj (sparseSupport_subset_topMagSupport_of_isSparseVec hx (mem_sparseSupport_iff.mpr hne))

end LexHardThresholding

/-- Transport of `Matrix.topMagSupport` along an order isomorphism $e : m \simeq_o n$. -/
theorem topMagSupport_comp_orderIso {m n : Type*} [Fintype m] [LinearOrder m]
    [Fintype n] [LinearOrder n] (e : m ≃o n) (K : ℕ) (x : n → ℝ) :
    topMagSupport K (x ∘ e) = (topMagSupport K x).map e.symm.toEmbedding := by
  have huniv : (Finset.univ : Finset n).map e.symm.toEmbedding = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦
      Finset.mem_map.mpr ⟨e i, Finset.mem_univ _, e.symm_apply_apply i⟩
  have hsort : ((Finset.univ : Finset n).sort (magLexLe x)).map e.symm.toEmbedding =
      (Finset.univ : Finset m).sort (magLexLe (x ∘ e)) := by
    rw [Finset.map_sort e.symm.toEmbedding Finset.univ (magLexLe x) (magLexLe (x ∘ e)), huniv]
    intro a _ b _
    change magLexLe x a b ↔ magLexLe (x ∘ e) (e.symm a) (e.symm b)
    simp only [magLexLe_iff, Function.comp_apply, e.apply_symm_apply, e.symm.le_iff_le]
  rw [topMagSupport_def, topMagSupport_def, ← hsort, ← List.map_take]
  ext i
  simp only [List.mem_toFinset, Finset.mem_map, List.mem_map]

section BestSparseOptimality

private lemma sum_sdiff_sq_le_of_isTopMagnitudeSupport {m : Type*} [Fintype m] [DecidableEq m]
    {K : ℕ} {z : m → ℝ} {S T : Finset m} (hS : IsTopMagnitudeSupport K z S) (hT : T.card ≤ K) :
    (∑ j ∈ T \ S, z j ^ 2) ≤ ∑ i ∈ S \ T, z i ^ 2 := by
  rw [isTopMagnitudeSupport_iff] at hS
  have hT_le_S : T.card ≤ S.card := hS.1 ▸ le_min hT (Finset.card_le_univ T)
  have hcard_sdiff : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm S T] at h2; omega
  by_cases hemp : T \ S = ∅
  · rw [hemp, Finset.sum_empty]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (T \ S) (fun j ↦ z j ^ 2)
      (Finset.nonempty_of_ne_empty hemp)
    exact ((Finset.sum_le_card_nsmul _ _ _ hmax).trans
      (nsmul_le_nsmul_left (sq_nonneg (z j₀)) hcard_sdiff)).trans <|
      Finset.card_nsmul_le_sum (S \ T) (fun i ↦ z i ^ 2) (z j₀ ^ 2) fun i hi ↦ by
        rw [← sq_abs (z j₀), ← sq_abs (z i)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hS.2 i (Finset.mem_sdiff.mp hi).1 j₀ (Finset.mem_sdiff.mp hj₀).2) 2

/-- Any top-$K$ magnitude support restriction minimizes the Euclidean distance to $z$ over all
$K$-sparse vectors $y \in \mathbb{R}^m$. -/
theorem vecL2Norm_sub_vecRestrict_le {m : Type*} [Fintype m] [DecidableEq m]
    {K : ℕ} {z y : m → ℝ} {S : Finset m} (hS : IsTopMagnitudeSupport K z S)
    (hy : IsSparseVec K y) :
    vecL2Norm (z - vecRestrict S z) ≤ vecL2Norm (z - y) := by
  obtain ⟨T, hT_card, hyT⟩ := isSparseVec_iff.mp hy
  refine Real.sqrt_le_sqrt ?_
  have hsum_ge : (∑ i ∈ T, z i ^ 2) ≤ ∑ i ∈ S, z i ^ 2 := by
    have h1 := (Finset.sum_union (Finset.disjoint_sdiff_inter T S) (f := fun i ↦ z i ^ 2)).symm
    have h2 := (Finset.sum_union (Finset.disjoint_sdiff_inter S T) (f := fun i ↦ z i ^ 2)).symm
    rw [Finset.sdiff_union_inter] at h1 h2; rw [Finset.inter_comm S T] at h2
    linarith [sum_sdiff_sq_le_of_isTopMagnitudeSupport hS hT_card]
  have hLHS : vecL2NormSq (z - vecRestrict S z) = (∑ i, z i ^ 2) - ∑ i ∈ S, z i ^ 2 := by
    have hsub : z - vecRestrict S z = vecRestrict Sᶜ z := by
      rw [sub_eq_iff_eq_add, add_comm, vecRestrict_add_compl]
    rw [hsub, vecL2NormSq_vecRestrict, ← Finset.sum_add_sum_compl S (fun i ↦ z i ^ 2)]; ring
  have hRHS : (∑ i, z i ^ 2) - (∑ i ∈ T, z i ^ 2) + (∑ i ∈ T, (z i - y i) ^ 2) =
      vecL2NormSq (z - y) := by
    rw [← vecL2NormSq_vecRestrict_add_compl T (z - y), vecL2NormSq_vecRestrict,
      vecL2NormSq_vecRestrict]
    simp only [Pi.sub_apply]
    have hcompl : (∑ i ∈ Tᶜ, (z i - y i) ^ 2) = ∑ i ∈ Tᶜ, z i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hyT i (Finset.mem_compl.mp hi), sub_zero]
    rw [hcompl, ← Finset.sum_add_sum_compl T (fun i ↦ z i ^ 2)]; ring
  linarith [Finset.sum_nonneg (s := T) fun i _ ↦ sq_nonneg (z i - y i)]

/-- `Matrix.vecHardThreshold K z` is a best $K$-term Euclidean approximation to $z$. -/
theorem vecL2Norm_sub_vecHardThreshold_le {n : Type*} [Fintype n] [LinearOrder n]
    {K : ℕ} (z : n → ℝ) {y : n → ℝ} (hy : IsSparseVec K y) :
    vecL2Norm (z - vecHardThreshold K z) ≤ vecL2Norm (z - y) :=
  vecL2Norm_sub_vecRestrict_le (isTopMagnitudeSupport_topMagSupport K z) hy

/-- Explicit tie-breaking witness on `Fin 2`: among equal entries `![1, 1]`,
`Matrix.topMagSupport 1` selects coordinate `0`. -/
theorem topMagSupport_one_ones_fin2 : topMagSupport 1 (![1, 1] : Fin 2 → ℝ) = {0} := by
  set S := topMagSupport 1 (![1, 1] : Fin 2 → ℝ)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show S.card = 1 by simp [S])
  fin_cases i
  · exact hi
  · exfalso
    have hdom := abs_lt_or_eq_and_lt_of_mem_topMagSupport
      (hi ▸ Finset.mem_singleton_self (1 : Fin 2)) (by simp [hi] : (0 : Fin 2) ∉ S)
    norm_num at hdom

/-- Explicit tie-breaking witness on `Fin 2`: `Matrix.vecHardThreshold 1 ![1, 1] = ![1, 0]`. -/
theorem vecHardThreshold_one_ones_fin2 :
    vecHardThreshold 1 (![1, 1] : Fin 2 → ℝ) = ![1, 0] := by
  ext i; fin_cases i <;> simp [topMagSupport_one_ones_fin2]

end BestSparseOptimality

/-! ### 2. Tight golden-ratio hard-thresholding bound and sharpness -/

section GoldenRatio

private lemma vecL2Norm_vecRestrict_mono {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Finset m} (hAB : A ⊆ B) (v : m → ℝ) :
    vecL2Norm (vecRestrict A v) ≤ vecL2Norm (vecRestrict B v) := by
  rw [vecL2Norm_def, vecL2Norm_def, vecL2NormSq_vecRestrict, vecL2NormSq_vecRestrict]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ ↦ sq_nonneg _)

/-- Tight golden-ratio relative perturbation bound for any top-$K$ magnitude support $S$ of
$z \in \mathbb{R}^m$ and any $K$-sparse vector $x \in \mathbb{R}^m$:
$\|x - z_S\|_2 \le \frac{1+\sqrt{5}}{2}\,\|(x - z)_{\mathrm{supp}(x) \cup \mathrm{supp}(z_S)}\|_2$.
-/
theorem vecL2Norm_sub_vecRestrict_le_goldenRatio {m : Type*} [Fintype m] [DecidableEq m]
    {K : ℕ} {z x : m → ℝ} {S : Finset m} (hS : IsTopMagnitudeSupport K z S)
    (hx : IsSparseVec K x) :
    vecL2Norm (x - vecRestrict S z) ≤
      Real.goldenRatio *
        vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecRestrict S z)) (x - z)) := by
  set U := sparseSupport x ∪ sparseSupport (vecRestrict S z)
  by_cases hzero : ∃ i ∈ S, z i = 0
  · obtain ⟨i₀, hi₀, hzi₀⟩ := hzero
    have hz_eq : vecRestrict S z = z := by
      ext j
      by_cases hj : j ∈ S
      · simp [hj]
      · have hle := (isTopMagnitudeSupport_iff.mp hS).2 i₀ hi₀ j hj
        rw [hzi₀, abs_zero] at hle
        simp [hj, abs_nonpos_iff.mp hle]
    have hU_self : vecRestrict U (x - z) = x - z := by
      refine vecRestrict_eq_self_of_support_subset fun j hj ↦ ?_
      have hjx : x j = 0 := by
        by_contra hne; exact hj (Finset.mem_union_left _ (mem_sparseSupport_iff.mpr hne))
      have hjz : z j = 0 := by
        by_contra hne
        exact hj (Finset.mem_union_right _ (hz_eq.symm ▸ mem_sparseSupport_iff.mpr hne))
      simp [hjx, hjz]
    rw [hz_eq, hU_self]
    exact le_mul_of_one_le_left (vecL2Norm_nonneg (x - z)) Real.one_lt_goldenRatio.le
  · push Not at hzero
    have hsupp_S : sparseSupport (vecRestrict S z) = S := by
      ext j; by_cases hj : j ∈ S <;> simp [hj, hzero j]
    set T := sparseSupport x
    have hT_card : T.card ≤ K := isSparseVec_iff_card_sparseSupport_le.mp hx
    have hx_out : ∀ j, j ∉ T → x j = 0 := fun j hj ↦ by
      by_contra hne; exact hj (mem_sparseSupport_iff.mpr hne)
    set S₁ := S \ T; set S₂ := S ∩ T; set S₃ := T \ S
    have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_sdiff_inter S T
    have hunion₁₂ : S₁ ∪ S₂ = S := Finset.sdiff_union_inter S T
    have hdisjS₃ : Disjoint S S₃ :=
      Finset.disjoint_right.mpr fun _ hj ↦ (Finset.mem_sdiff.mp hj).2
    have hU_eq : U = (S₁ ∪ S₂) ∪ S₃ := by
      rw [hunion₁₂, Finset.union_sdiff_self_eq_union, Finset.union_comm]
      simp [U, T, hsupp_S]
    have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := hunion₁₂.symm ▸ hdisjS₃
    have hsub_out : ∀ j, j ∉ U → (x - vecRestrict S z) j = 0 := fun j hj ↦ by
      rw [hU_eq, hunion₁₂, Finset.union_sdiff_self_eq_union, Finset.mem_union, not_or] at hj
      simp [hx_out j hj.2, hj.1]
    set dSq : ℝ := ∑ j ∈ S₁, z j ^ 2
    set eSq : ℝ := ∑ j ∈ S₂, (x j - z j) ^ 2
    set a : ℝ := vecL2Norm (vecRestrict S₃ z)
    set b : ℝ := vecL2Norm (vecRestrict S₃ (x - z))
    have ha_sq : a ^ 2 = ∑ j ∈ S₃, z j ^ 2 := by rw [sq_vecL2Norm, vecL2NormSq_vecRestrict]
    have hb_sq : b ^ 2 = ∑ j ∈ S₃, (x j - z j) ^ 2 := by
      simp only [b, sq_vecL2Norm, vecL2NormSq_vecRestrict, Pi.sub_apply]
    have ha_le_d : a ^ 2 ≤ dSq := ha_sq ▸ sum_sdiff_sq_le_of_isTopMagnitudeSupport hS hT_card
    have hx_S₃_le : (∑ j ∈ S₃, x j ^ 2) ≤ (a + b) ^ 2 := by
      have hsplit : vecRestrict S₃ x = vecRestrict S₃ z + vecRestrict S₃ (x - z) := by
        rw [← vecRestrict_add]; congr 1; ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring
      have htri : vecL2Norm (vecRestrict S₃ x) ≤ a + b := hsplit ▸ vecL2Norm_add_le _ _
      simpa only [sq_vecL2Norm, vecL2NormSq_vecRestrict] using
        pow_le_pow_left₀ (vecL2Norm_nonneg _) htri 2
    have hLHS_eq : vecL2NormSq (x - vecRestrict S z) = dSq + eSq + ∑ j ∈ S₃, x j ^ 2 := by
      rw [← vecRestrict_eq_self_of_support_subset hsub_out, vecL2NormSq_vecRestrict, hU_eq,
        Finset.sum_union hdisj₁₂₃, Finset.sum_union hdisj₁₂]
      simp only [Pi.sub_apply]
      have h₁ : (∑ j ∈ S₁, (x j - vecRestrict S z j) ^ 2) = dSq :=
        Finset.sum_congr rfl fun j hj ↦ by
          obtain ⟨hjS, hjT⟩ := Finset.mem_sdiff.mp hj; simp [hjS, hx_out j hjT]
      have h₂ : (∑ j ∈ S₂, (x j - vecRestrict S z j) ^ 2) = eSq :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_inter.mp hj).1]
      have h₃ : (∑ j ∈ S₃, (x j - vecRestrict S z j) ^ 2) = ∑ j ∈ S₃, x j ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
      rw [h₁, h₂, h₃]
    have hRHS_eq : vecL2NormSq (vecRestrict U (x - z)) = dSq + eSq + b ^ 2 := by
      rw [vecL2NormSq_vecRestrict, hU_eq, Finset.sum_union hdisj₁₂₃, Finset.sum_union hdisj₁₂,
        hb_sq]
      simp only [Pi.sub_apply]
      have h₁ : (∑ j ∈ S₁, (x j - z j) ^ 2) = dSq :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hx_out j (Finset.mem_sdiff.mp hj).2]
      rw [h₁]
    refine (sq_le_sq₀ (vecL2Norm_nonneg _)
      (mul_nonneg Real.goldenRatio_pos.le (vecL2Norm_nonneg _))).mp ?_
    rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm, hLHS_eq, hRHS_eq]
    have he_nonneg : 0 ≤ eSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hω_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hω_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    have hquad : 0 ≤ Real.goldenRatio *
        (Real.goldenRatio ^ 2 * (dSq + eSq + b ^ 2) - (dSq + eSq + (a + b) ^ 2)) := by
      have hid : Real.goldenRatio *
          (Real.goldenRatio ^ 2 * (dSq + eSq + b ^ 2) - (dSq + eSq + (a + b) ^ 2)) =
          Real.goldenRatio ^ 2 * eSq + Real.goldenRatio ^ 2 * (dSq - a ^ 2) +
            (a - Real.goldenRatio * b) ^ 2 := by
        linear_combination (Real.goldenRatio * (dSq + eSq + b ^ 2) + a ^ 2) * hω_sq
      rw [hid]; positivity [sub_nonneg.mpr ha_le_d]
    linarith [nonneg_of_mul_nonneg_right hquad hω_pos]

/-- Tight golden-ratio relative perturbation bound for `Matrix.vecHardThreshold`: for every
$K$-sparse $x \in \mathbb{R}^n$ and arbitrary $z \in \mathbb{R}^n$,
$\|x - \mathcal{H}_K(z)\|_2 \le \frac{1+\sqrt{5}}{2}\,\|(x - z)_{\mathrm{supp}(x) \cup
\mathrm{supp}(\mathcal{H}_K(z))}\|_2$. -/
theorem vecL2Norm_sub_vecHardThreshold_le_goldenRatio {n : Type*} [Fintype n] [LinearOrder n]
    {K : ℕ} {z x : n → ℝ} (hx : IsSparseVec K x) :
    vecL2Norm (x - vecHardThreshold K z) ≤
      Real.goldenRatio *
        vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold K z)) (x - z)) :=
  vecL2Norm_sub_vecRestrict_le_goldenRatio (isTopMagnitudeSupport_topMagSupport K z) hx

/-- Golden-ratio perturbation bound for `Matrix.vecHardThreshold` over the union with
`Matrix.topMagSupport K z`. -/
theorem vecL2Norm_sub_vecHardThreshold_le_goldenRatio_topMagSupport
    {n : Type*} [Fintype n] [LinearOrder n] {K : ℕ} {z x : n → ℝ} (hx : IsSparseVec K x) :
    vecL2Norm (x - vecHardThreshold K z) ≤
      Real.goldenRatio * vecL2Norm (vecRestrict (sparseSupport x ∪ topMagSupport K z) (x - z)) :=
  (vecL2Norm_sub_vecHardThreshold_le_goldenRatio hx).trans <|
    mul_le_mul_of_nonneg_left
      (vecL2Norm_vecRestrict_mono
        (Finset.union_subset_union_right (sparseSupport_vecHardThreshold_subset K z)) (x - z))
      Real.goldenRatio_pos.le

/-- Global golden-ratio perturbation bound $\|x - \mathcal{H}_K(z)\|_2 \le \frac{1+\sqrt{5}}{2}
\|x - z\|_2$ for every $K$-sparse $x \in \mathbb{R}^n$. -/
theorem vecL2Norm_sub_vecHardThreshold_le_goldenRatio_all
    {n : Type*} [Fintype n] [LinearOrder n] {K : ℕ} {z x : n → ℝ} (hx : IsSparseVec K x) :
    vecL2Norm (x - vecHardThreshold K z) ≤ Real.goldenRatio * vecL2Norm (x - z) :=
  (vecL2Norm_sub_vecHardThreshold_le_goldenRatio hx).trans
    (mul_le_mul_of_nonneg_left (vecL2Norm_vecRestrict_le _ _) Real.goldenRatio_pos.le)

/-- Classical factor-$2$ relative perturbation bound
$\|x - \mathcal{H}_K(z)\|_2 \le 2\,\|(x - z)_{\mathrm{supp}(x) \cup
\mathrm{supp}(\mathcal{H}_K(z))}\|_2$ for every $K$-sparse $x \in \mathbb{R}^n$, strictly improved
by `Real.goldenRatio < 2` in `Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio`. -/
theorem vecL2Norm_sub_vecHardThreshold_le_two_mul
    {n : Type*} [Fintype n] [LinearOrder n] {K : ℕ} {z x : n → ℝ} (hx : IsSparseVec K x) :
    vecL2Norm (x - vecHardThreshold K z) ≤
      2 * vecL2Norm
        (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold K z)) (x - z)) :=
  (vecL2Norm_sub_vecHardThreshold_le_goldenRatio hx).trans
    (mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (vecL2Norm_nonneg _))

/-- Exact attainment of the golden-ratio constant on `Fin 2`: for $x = (0, \omega)$ and
$z = (1, 1)$ with $K = 1$, $\|x\|_0 = 1$, $\mathcal{L}_1(z) = \{0\}$, $\mathcal{H}_1(z) = (1, 0)$,
and $\|x - \mathcal{H}_1(z)\|_2 = \sqrt{1 + \omega^2} = \omega\sqrt{1 + (\omega - 1)^2} =
\omega\|(x - z)_{\mathrm{supp}(x) \cup \mathrm{supp}(\mathcal{H}_1(z))}\|_2 =
\omega\|(x - z)_{\mathrm{supp}(x) \cup \mathcal{L}_1(z)}\|_2 > 0$. -/
theorem vecL2Norm_sub_vecHardThreshold_goldenRatio_fin2 :
    let x : Fin 2 → ℝ := ![0, Real.goldenRatio]
    let z : Fin 2 → ℝ := ![1, 1]
    (sparseSupport x).card = 1 ∧
      IsSparseVec 1 x ∧
      topMagSupport 1 z = {0} ∧
      vecHardThreshold 1 z = ![1, 0] ∧
      0 < vecL2Norm (x - vecHardThreshold 1 z) ∧
      vecL2Norm (x - vecHardThreshold 1 z) = Real.sqrt (1 + Real.goldenRatio ^ 2) ∧
      Real.sqrt (1 + Real.goldenRatio ^ 2) =
        Real.goldenRatio * Real.sqrt (1 + (Real.goldenRatio - 1) ^ 2) ∧
      Real.goldenRatio * Real.sqrt (1 + (Real.goldenRatio - 1) ^ 2) =
        Real.goldenRatio *
          vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold 1 z))
            (x - z)) ∧
      vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold 1 z)) (x - z)) =
        vecL2Norm (vecRestrict (sparseSupport x ∪ topMagSupport 1 z) (x - z)) := by
  intro x z
  have hne : (1 : ℝ) + Real.sqrt 5 ≠ 0 := by positivity
  have hsup_x : sparseSupport x = {1} := by ext i; fin_cases i <;> simp [x, hne]
  have hx_card : (sparseSupport x).card = 1 := by rw [hsup_x]; rfl
  have hx : IsSparseVec 1 x := isSparseVec_iff_card_sparseSupport_le.mpr hx_card.le
  have hLz : topMagSupport 1 z = {0} := topMagSupport_one_ones_fin2
  have hHz : vecHardThreshold 1 z = ![1, 0] := vecHardThreshold_one_ones_fin2
  have huniv₁ : sparseSupport x ∪ sparseSupport (vecHardThreshold 1 z) = Finset.univ := by
    ext i; fin_cases i <;> simp [x, hHz, hne]
  have huniv₂ : sparseSupport x ∪ topMagSupport 1 z = Finset.univ := by
    rw [hsup_x, hLz]; ext i; fin_cases i <;> simp
  have hLHS_sq : vecL2NormSq (x - vecHardThreshold 1 z) = 1 + Real.goldenRatio ^ 2 := by
    rw [hHz, vecL2NormSq_def, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, x]
    ring
  have hLHS : vecL2Norm (x - vecHardThreshold 1 z) = Real.sqrt (1 + Real.goldenRatio ^ 2) := by
    rw [vecL2Norm_def, hLHS_sq]
  have hpos : 0 < vecL2Norm (x - vecHardThreshold 1 z) :=
    hLHS ▸ Real.sqrt_pos.mpr (by positivity)
  have hrad : Real.sqrt (1 + Real.goldenRatio ^ 2) =
      Real.goldenRatio * Real.sqrt (1 + (Real.goldenRatio - 1) ^ 2) := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg Real.goldenRatio_pos.le (Real.sqrt_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hmul : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
      nlinarith [Real.goldenRatio_sq]
    calc
      1 + Real.goldenRatio ^ 2
        = Real.goldenRatio ^ 2 + (Real.goldenRatio * (Real.goldenRatio - 1)) ^ 2 := by
          rw [hmul]; ring
      _ = Real.goldenRatio ^ 2 * (1 + (Real.goldenRatio - 1) ^ 2) := by ring
  have hxz_norm : vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold 1 z))
      (x - z)) = Real.sqrt (1 + (Real.goldenRatio - 1) ^ 2) := by
    rw [huniv₁, vecRestrict_eq_self_of_support_subset fun _ hj ↦ (hj (Finset.mem_univ _)).elim,
      vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      x, z]
    congr 1; ring
  exact ⟨hx_card, hx, hLz, hHz, hpos, hLHS, hrad, by rw [hxz_norm], by rw [huniv₁, huniv₂]⟩

/-- Existential sharpness witness on `Fin 2`: there exist $1$-sparse $x$ and $z$ with
$\|x - \mathcal{H}_1(z)\|_2 > 0$ attaining equality in both
`Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio` and
`Matrix.vecL2Norm_sub_vecHardThreshold_le_goldenRatio_topMagSupport`. -/
theorem exists_vecL2Norm_sub_vecHardThreshold_eq_goldenRatio :
    ∃ x z : Fin 2 → ℝ, IsSparseVec 1 x ∧ 0 < vecL2Norm (x - vecHardThreshold 1 z) ∧
      vecL2Norm (x - vecHardThreshold 1 z) =
        Real.goldenRatio *
          vecL2Norm (vecRestrict (sparseSupport x ∪ sparseSupport (vecHardThreshold 1 z))
            (x - z)) ∧
      vecL2Norm (x - vecHardThreshold 1 z) =
        Real.goldenRatio *
          vecL2Norm (vecRestrict (sparseSupport x ∪ topMagSupport 1 z) (x - z)) := by
  obtain ⟨_, hx, _, _, hpos, h1, h2, h3, h4⟩ := vecL2Norm_sub_vecHardThreshold_goldenRatio_fin2
  exact ⟨![0, Real.goldenRatio], ![1, 1], hx, hpos, (h1.trans h2).trans h3,
    ((h1.trans h2).trans h3).trans (congrArg (Real.goldenRatio * ·) h4)⟩

end GoldenRatio

/-! ### 3. Entry-bounded matrix and subblock $\ell_2 \to \ell_2$ bounds -/

section EntryBoundedMatrixL2

private lemma sum_mulVec_sq_le_card_mul {I J : Type*} [Fintype J]
    (M : Matrix I J ℝ) (S : Finset I) (T : Finset J) {γ : ℝ}
    (hM : ∀ i ∈ S, ∀ j ∈ T, |M i j| ≤ γ) {u : J → ℝ} (hu : ∀ j, j ∉ T → u j = 0) :
    (∑ i ∈ S, (M *ᵥ u) i ^ 2) ≤ (S.card : ℝ) * (T.card : ℝ) * γ ^ 2 * vecL2NormSq u := by
  have hcs : (∑ j ∈ T, |u j|) ^ 2 ≤ (T.card : ℝ) * vecL2NormSq u := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) (fun j ↦ |u j|)
    have h2 : (∑ j ∈ T, |u j| ^ 2) ≤ vecL2NormSq u := by
      rw [vecL2NormSq_def]
      simpa only [sq_abs] using Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (u j)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hrow : ∀ i ∈ S, (M *ᵥ u) i ^ 2 ≤ (T.card : ℝ) * γ ^ 2 * vecL2NormSq u := fun i hi ↦ by
    have hsum_eq : (M *ᵥ u) i = ∑ j ∈ T, M i j * u j :=
      (Finset.sum_subset (Finset.subset_univ T) fun j _ hjT ↦ by rw [hu j hjT, mul_zero]).symm
    have habs : |(M *ᵥ u) i| ≤ γ * ∑ j ∈ T, |u j| := by
      rw [hsum_eq, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM i hi j hj) (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg γ)).trans_eq (by ring))
  simpa only [nsmul_eq_mul, mul_assoc] using Finset.sum_le_card_nsmul S _ _ hrow

/-- Entrywise-bounded subblock $\ell_2 \to \ell_2$ bound (geometric-mean form): if $|M_{ij}| \le
\gamma$ on $S \times T$ and $u$ vanishes outside $T$, then
$\|(M u)_S\|_2 \le \sqrt{|S|\,|T|}\,\gamma\,\|u\|_2$. -/
theorem vecL2Norm_vecRestrict_mulVec_le_sqrt_card_mul {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J ℝ) (S : Finset I) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |M i j| ≤ γ) {u : J → ℝ} (hu : ∀ j, j ∉ T → u j = 0) :
    vecL2Norm (vecRestrict S (M *ᵥ u)) ≤
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * γ * vecL2Norm u := by
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (by positivity [vecL2Norm_nonneg u])).mp ?_
  rw [sq_vecL2Norm, vecL2NormSq_vecRestrict, mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), sq_vecL2Norm]
  exact sum_mulVec_sq_le_card_mul M S T hM hu

/-- Entrywise-bounded subblock $\ell_2 \to \ell_2$ bound (arithmetic-mean form): if $|M_{ij}| \le
\gamma$ on $S \times T$ and $u$ vanishes outside $T$, then
$\|(M u)_S\|_2 \le \frac{|S| + |T|}{2}\,\gamma\,\|u\|_2$. -/
theorem vecL2Norm_vecRestrict_mulVec_le_avg_card_mul {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (M : Matrix I J ℝ) (S : Finset I) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |M i j| ≤ γ) {u : J → ℝ} (hu : ∀ j, j ∉ T → u j = 0) :
    vecL2Norm (vecRestrict S (M *ᵥ u)) ≤
      ((S.card : ℝ) + (T.card : ℝ)) / 2 * γ * vecL2Norm u := by
  have hamgm : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ ((S.card : ℝ) + (T.card : ℝ)) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]⟩
  exact (vecL2Norm_vecRestrict_mulVec_le_sqrt_card_mul M S T hγ hM hu).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hamgm hγ) (vecL2Norm_nonneg u)

/-- Subblock $\ell_2 \to \ell_2$ geometric-mean bound applied directly to `vecRestrict T u`. -/
theorem vecL2Norm_vecRestrict_mulVec_vecRestrict_le_sqrt_card_mul
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J ℝ) (S : Finset I) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |M i j| ≤ γ) (u : J → ℝ) :
    vecL2Norm (vecRestrict S (M *ᵥ vecRestrict T u)) ≤
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) * γ * vecL2Norm (vecRestrict T u) :=
  vecL2Norm_vecRestrict_mulVec_le_sqrt_card_mul M S T hγ hM fun j hj ↦ by simp [hj]

/-- Subblock $\ell_2 \to \ell_2$ arithmetic-mean bound applied directly to `vecRestrict T u`. -/
theorem vecL2Norm_vecRestrict_mulVec_vecRestrict_le_avg_card_mul
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J ℝ) (S : Finset I) (T : Finset J) {γ : ℝ} (hγ : 0 ≤ γ)
    (hM : ∀ i ∈ S, ∀ j ∈ T, |M i j| ≤ γ) (u : J → ℝ) :
    vecL2Norm (vecRestrict S (M *ᵥ vecRestrict T u)) ≤
      ((S.card : ℝ) + (T.card : ℝ)) / 2 * γ * vecL2Norm (vecRestrict T u) :=
  vecL2Norm_vecRestrict_mulVec_le_avg_card_mul M S T hγ hM fun j hj ↦ by simp [hj]

/-- Entrywise-bounded full matrix $\ell_2 \to \ell_2$ bound (geometric-mean form): if
$|M_{ij}| \le \gamma$ for all $(i, j) \in I \times J$, then
$\|M u\|_2 \le \sqrt{|I|\,|J|}\,\gamma\,\|u\|_2$. -/
theorem vecL2Norm_mulVec_le_sqrt_card_mul {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hM : ∀ i j, |M i j| ≤ γ) (u : J → ℝ) :
    vecL2Norm (M *ᵥ u) ≤
      Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * γ * vecL2Norm u := by
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (by positivity [vecL2Norm_nonneg u])).mp ?_
  rw [sq_vecL2Norm, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_vecL2Norm, vecL2NormSq_def]
  simpa only [Finset.card_univ] using
    sum_mulVec_sq_le_card_mul M Finset.univ Finset.univ (fun i _ j _ ↦ hM i j)
      (fun _ hj ↦ (hj (Finset.mem_univ _)).elim)

/-- Entrywise-bounded full matrix $\ell_2 \to \ell_2$ bound (arithmetic-mean form): if
$|M_{ij}| \le \gamma$ for all $(i, j) \in I \times J$, then
$\|M u\|_2 \le \frac{|I| + |J|}{2}\,\gamma\,\|u\|_2$. -/
theorem vecL2Norm_mulVec_le_avg_card_mul {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hM : ∀ i j, |M i j| ≤ γ) (u : J → ℝ) :
    vecL2Norm (M *ᵥ u) ≤
      ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) / 2 * γ * vecL2Norm u := by
  have hamgm : Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) ≤
      ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) / 2 :=
    Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [sq_nonneg ((Fintype.card I : ℝ) - (Fintype.card J : ℝ))]⟩
  exact (vecL2Norm_mulVec_le_sqrt_card_mul M hγ hM u).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hamgm hγ) (vecL2Norm_nonneg u)

/-- Universal sharpness of entry-bounded matrix norm estimates on `Fin 2`: for every $\gamma > 0$,
the constant matrix $M_{ij} = \gamma$ and $u = (1, 1)$ satisfy $|M_{ij}| \le \gamma$,
$\|u\|_2 = \sqrt{2}$, and $\|M u\|_2 = 2\sqrt{2}\,\gamma = \sqrt{|I|\,|J|}\,\gamma\,\|u\|_2 =
\frac{|I| + |J|}{2}\,\gamma\,\|u\|_2 > 0$. -/
theorem vecL2Norm_mulVec_const_fin2_eq {γ : ℝ} (hγ : 0 < γ) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ γ
    let u : Fin 2 → ℝ := ![1, 1]
    (∀ i j : Fin 2, |M i j| ≤ γ) ∧
      vecL2Norm u = Real.sqrt 2 ∧
      0 < 2 * Real.sqrt 2 * γ ∧
      vecL2Norm (M *ᵥ u) = 2 * Real.sqrt 2 * γ ∧
      2 * Real.sqrt 2 * γ =
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) * γ * vecL2Norm u ∧
      Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) * γ * vecL2Norm u =
        ((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ)) / 2 * γ * vecL2Norm u := by
  intro M u
  have hMu : M *ᵥ u = (2 * γ) • u := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [M, u, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring
  have hu : vecL2Norm u = Real.sqrt 2 := by
    rw [vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hcard_sqrt : Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 := by
    rw [show ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  refine ⟨fun _ _ ↦ (abs_of_pos hγ).le, hu, by positivity, ?_, ?_, ?_⟩
  · rw [hMu, vecL2Norm_smul, abs_of_pos (by positivity), hu]; ring
  · rw [hcard_sqrt, hu]; ring
  · rw [hcard_sqrt]; norm_num

/-- Existential sharpness witness on `Fin 2`: there exist $M$, $\gamma > 0$, and $u \ne 0$
achieving exact equality in `Matrix.vecL2Norm_mulVec_le_avg_card_mul`. -/
theorem exists_vecL2Norm_mulVec_eq_avg_card_mul_fin2 :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (u : Fin 2 → ℝ),
      0 < γ ∧ (∀ i j, |M i j| ≤ γ) ∧ 0 < vecL2Norm u ∧
        vecL2Norm (M *ᵥ u) =
          ((Fintype.card (Fin 2) : ℝ) + (Fintype.card (Fin 2) : ℝ)) / 2 * γ * vecL2Norm u := by
  obtain ⟨hM, hu, _, h1, h2, h3⟩ := vecL2Norm_mulVec_const_fin2_eq zero_lt_one
  exact ⟨Matrix.of fun _ _ ↦ 1, 1, ![1, 1], zero_lt_one, hM,
    hu ▸ Real.sqrt_pos.mpr zero_lt_two, (h1.trans h2).trans h3⟩

end EntryBoundedMatrixL2

end Matrix
