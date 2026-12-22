module

public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import PaperLib.LinearAlgebra.TraceNorm.RegularBlock
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Weighted Hoffman Ratio Bound and Equality-Case Eigenspace Characterization

This module proves the weighted Hoffman ratio bound for the independence number of a finite simple
graph with respect to constant-row-sum (`Matrix.HasConstRowSum`) real symmetric weighted adjacency
matrices, together with the Rayleigh quotient equality characterization of tight independent sets
via balanced characteristic vectors, under standard Lean axioms.

## Main declarations
* `Matrix.HasConstRowSum.mulVec_const`,
  `SimpleGraph.hasConstRowSum_adjMatrix_of_isRegularOfDegree`, `SimpleGraph.charVec`,
  `SimpleGraph.balancedCharVec`, `SimpleGraph.sum_balancedCharVec`,
  `SimpleGraph.balancedCharVec_dotProduct_self`, `SimpleGraph.charVec_dotProduct_mulVec_eq_zero`,
  `SimpleGraph.balancedCharVec_dotProduct_mulVec`.
* `SimpleGraph.weightedMinEigenvalue`, `SimpleGraph.le_weightedMinEigenvalue_iff`,
  `SimpleGraph.weightedMinEigenvalue_nonpos`, `SimpleGraph.weightedMinEigenvalue_le_rowSum`,
  `SimpleGraph.weightedMinEigenvalue_lt_zero_of_pos_rowSum`.
* `SimpleGraph.mulVec_eq_smul_of_dotProduct_eq_weightedMinEigenvalue`,
  `SimpleGraph.IsIndepSet.mul_card_le_weighted_hoffman`,
  `SimpleGraph.IsIndepSet.card_le_weighted_hoffman_ratio`,
  `SimpleGraph.indepNum_le_weighted_hoffman_ratio`,
  `SimpleGraph.indepNum_le_weighted_hoffman_ratio_of_pos`,
  `SimpleGraph.mulVec_balancedCharVec_of_weighted_hoffman_eq`,
  `SimpleGraph.mem_eigenspace_of_weighted_hoffman_eq`,
  `SimpleGraph.weighted_hoffman_eq_iff_mulVec_balancedCharVec`.
* `SimpleGraph.exists_unequal_weighted_hoffman_eq_cycleGraph_four`,
  `SimpleGraph.exists_weightedAdjSet_minEigenvalue_eq_rowSum_top_fin_three`.

## References

* Anirban Banerjee, Abisek Dewan, Rajiv Mishra, *Even-Intersecting Families of Permutations*,
  arXiv:2609.21645 (2026) (source licensed under CC BY 4.0).
-/

public section
open scoped Finset Matrix

/-! ### 1. Constant-Row-Sum Matrices and Balanced Characteristic Vectors -/

namespace Matrix
/-- Action of a constant-row-sum matrix on an arbitrary constant vector. -/
theorem HasConstRowSum.mulVec_const {ι κ R : Type*} [Fintype κ] [Semiring R] {W : Matrix ι κ R}
    {d : R} (hd : W.HasConstRowSum d) (c : R) :
    W *ᵥ Function.const κ c = Function.const ι (d * c) := by
  ext u
  rw [Matrix.hasConstRowSum_iff] at hd
  simp [Matrix.mulVec, dotProduct, Function.const_apply, ← Finset.sum_mul, hd u]
end Matrix

namespace SimpleGraph
section ConstRowSumAndCharVec
variable {V : Type*}

/-- The real adjacency matrix of a `k`-regular finite simple graph has constant row sum `k`. -/
theorem hasConstRowSum_adjMatrix_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (G.adjMatrix ℝ).HasConstRowSum (k : ℝ) := by
  rw [Matrix.hasConstRowSum_iff]; intro u
  simpa [Matrix.mulVec, dotProduct, Function.const_apply] using
    G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := u)

/-- The `{0, 1}`-valued **characteristic vector** `1_I : V → ℝ` of a finite vertex subset `I`. -/
def charVec [DecidableEq V] (I : Finset V) (u : V) : ℝ := if u ∈ I then 1 else 0

theorem charVec_def [DecidableEq V] (I : Finset V) :
    charVec I = fun u ↦ if u ∈ I then 1 else 0 := by rfl

@[simp, grind =] theorem charVec_apply [DecidableEq V] (I : Finset V) (u : V) :
    charVec I u = if u ∈ I then 1 else 0 := by rfl

theorem sum_charVec [Fintype V] [DecidableEq V] (I : Finset V) :
    ∑ u : V, charVec I u = (#I : ℝ) := by simp [charVec_apply]

@[simp] theorem charVec_dotProduct_self [Fintype V] [DecidableEq V] (I : Finset V) :
    charVec I ⬝ᵥ charVec I = (#I : ℝ) := by
  rw [← sum_charVec]; exact Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ I <;> simp [hu]

/-- The **balanced characteristic vector** `1_I - (#I / |V|) • 1` of a vertex subset `I`. -/
noncomputable def balancedCharVec [Fintype V] [DecidableEq V] (I : Finset V) (u : V) : ℝ :=
  charVec I u - (#I : ℝ) / (Fintype.card V : ℝ)

theorem balancedCharVec_def [Fintype V] [DecidableEq V] (I : Finset V) :
    balancedCharVec I = fun u ↦ charVec I u - (#I : ℝ) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =] theorem balancedCharVec_apply [Fintype V] [DecidableEq V] (I : Finset V)
    (u : V) : balancedCharVec I u = charVec I u - (#I : ℝ) / (Fintype.card V : ℝ) := by rfl

/-- On a nonempty finite vertex set, the coordinates of `balancedCharVec I` sum to `0`. -/
theorem sum_balancedCharVec [Fintype V] [DecidableEq V] [Nonempty V] (I : Finset V) :
    ∑ u : V, balancedCharVec I u = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [balancedCharVec_apply, Finset.sum_sub_distrib, sum_charVec, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]; field_simp [hn]; ring

/-- Squared Euclidean norm of `balancedCharVec I`: `#I * (1 - #I / |V|)`. -/
theorem balancedCharVec_dotProduct_self [Fintype V] [DecidableEq V] [Nonempty V] (I : Finset V) :
    balancedCharVec I ⬝ᵥ balancedCharVec I =
      (#I : ℝ) * (1 - (#I : ℝ) / (Fintype.card V : ℝ)) := by
  let n : ℝ := Fintype.card V; let s : ℝ := #I
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show balancedCharVec I ⬝ᵥ balancedCharVec I =
      ∑ u : V, (charVec I u - 2 * (s / n) * charVec I u + (s / n) ^ 2) from
    Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : u ∈ I <;>
        simp only [balancedCharVec_apply, charVec_apply, hu, ↓reduceIte, s, n] <;> ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sum_charVec, s, n]; field_simp [hn]; ring

/-- On an independent set `I`, `charVec I ⬝ᵥ (W *ᵥ charVec I) = 0` for `W ∈ G.weightedAdjSet`. -/
theorem charVec_dotProduct_mulVec_eq_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : charVec I ⬝ᵥ (W *ᵥ charVec I) = 0 := by
  rcases mem_weightedAdjSet_iff.mp hW with ⟨_, hd, hoff⟩; refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hu : u ∈ I
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero fun v _ ↦ ?_, mul_zero]
    by_cases hv : v ∈ I
    · by_cases huv : u = v
      · subst huv; simp [hd u]
      · simp [hoff u v huv (hI hu hv huv)]
    · simp [hv]
  · simp [hu]

/-- Quadratic form `balancedCharVec I ⬝ᵥ (W *ᵥ balancedCharVec I) = -d * (#I)^2 / |V|`. -/
theorem balancedCharVec_dotProduct_mulVec [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {d : ℝ}
    (hd : Matrix.HasConstRowSum W d) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    balancedCharVec I ⬝ᵥ (W *ᵥ balancedCharVec I) =
      -d * (#I : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V; let s : ℝ := #I; let c : ℝ := s / n
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hbal : balancedCharVec I = charVec I - Function.const V c := by
    ext u; simp [balancedCharVec_apply, c, s, n]
  have hsymm :
      Function.const V c ⬝ᵥ (W *ᵥ charVec I) = charVec I ⬝ᵥ (W *ᵥ Function.const V c) := by
    simpa using (mem_weightedAdjSet_iff.mp hW).1.isHermitian.star_dotProduct_mulVec_comm
      (Function.const V c) (charVec I)
  rw [hbal, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymm,
    hd.mulVec_const c, charVec_dotProduct_mulVec_eq_zero hW hI]
  simp only [dotProduct, Function.const_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, sum_charVec, c, s, n]; field_simp [hn]; ring
end ConstRowSumAndCharVec

/-! ### 2. Least Eigenvalue Variational Characterization and Row-Sum Bounds -/
section MinEigenvalueBounds
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
/-- The **least eigenvalue** $\lambda_{|V|}(W)$ of a real symmetric matrix `W` on `V`. -/
noncomputable def weightedMinEigenvalue {W : Matrix V V ℝ} (hW : W.IsSymm) : ℝ :=
  hW.isHermitian.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem weightedMinEigenvalue_def {W : Matrix V V ℝ} (hW : W.IsSymm) :
    weightedMinEigenvalue hW = hW.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by rfl

/-- **Variational characterization**: `c ≤ weightedMinEigenvalue hS` iff
`∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x)`. -/
theorem le_weightedMinEigenvalue_iff {W : Matrix V V ℝ} (hS : W.IsSymm) {c : ℝ} :
    c ≤ weightedMinEigenvalue hS ↔ ∀ x : V → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x) := by
  refine ⟨fun hc x ↦ (mul_le_mul_of_nonneg_right hc
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans
    (eigenvalues₀_last_le_dotProduct_mulVec hS x), fun h ↦ ?_⟩
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let u : V → ℝ := (hS.isHermitian.eigenvectorBasis (e last)).ofLp
  have hsq := congrArg (· ^ 2) (hS.isHermitian.eigenvectorBasis.norm_eq_one (e last))
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    one_pow] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
  have hu_norm : u ⬝ᵥ u = 1 := by simpa only [u, dotProduct, sq] using hsq
  have hu_eig : W *ᵥ u = weightedMinEigenvalue hS • u := by
    have he := hS.isHermitian.mulVec_eigenvectorBasis (e last)
    rwa [hS.isHermitian.eigenvalues_apply_equivOfCardEq, ← weightedMinEigenvalue_def] at he
  have hu := h u; rwa [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one, mul_one] at hu

/-- Every `W ∈ G.weightedAdjSet` satisfies `weightedMinEigenvalue hW.1 ≤ 0`. -/
theorem weightedMinEigenvalue_nonpos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) : weightedMinEigenvalue hW.1 ≤ 0 := by
  rcases mem_weightedAdjSet_iff.mp hW with ⟨hS, hdiag, _⟩
  have htr : W.trace = 0 := Finset.sum_eq_zero fun u _ ↦ hdiag u
  have hsum : (∑ u : V, hS.isHermitian.eigenvalues u) = 0 := by
    simpa [htr] using hS.isHermitian.trace_eq_sum_eigenvalues.symm
  have hnsmul : (Fintype.card V : ℝ) * weightedMinEigenvalue hS ≤ 0 := by
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum] using
      Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ (by
        rw [weightedMinEigenvalue_def]
        exact hS.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _)) :
          weightedMinEigenvalue hS ≤ hS.isHermitian.eigenvalues u)
  exact nonpos_of_mul_nonpos_right hnsmul (Nat.cast_pos.mpr Fintype.card_pos)

/-- If a symmetric matrix `W` has constant row sum `d`, then `weightedMinEigenvalue hS ≤ d`. -/
theorem weightedMinEigenvalue_le_rowSum {W : Matrix V V ℝ} (hS : W.IsSymm) {d : ℝ}
    (hd : Matrix.HasConstRowSum W d) : weightedMinEigenvalue hS ≤ d := by
  have hray := (le_weightedMinEigenvalue_iff hS).mp le_rfl (Function.const V (1 : ℝ))
  rw [hd.mulVec_const 1, mul_one] at hray
  simp only [dotProduct, Function.const_apply, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hray
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Any `W ∈ G.weightedAdjSet` with row sum `d > 0` has `weightedMinEigenvalue hW.1 < 0`. -/
theorem weightedMinEigenvalue_lt_zero_of_pos_rowSum {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d) (hd_pos : 0 < d) :
    weightedMinEigenvalue hW.1 < 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›; refine eigenvalues₀_last_lt_zero_of_trace_eq_zero hW.1
    (Finset.sum_eq_zero fun u _ ↦ (mem_weightedAdjSet_iff.mp hW).2.1 u) fun h0 ↦ ?_
  have hu := hd u₀; simp [h0] at hu; linarith

/-- Any `W ∈ G.weightedAdjSet` with row sum `d > 0` has `weightedMinEigenvalue hW.1 < d`. -/
theorem weightedMinEigenvalue_lt_rowSum_of_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d) (hd_pos : 0 < d) :
    weightedMinEigenvalue hW.1 < d :=
  (weightedMinEigenvalue_lt_zero_of_pos_rowSum hW hd hd_pos).trans hd_pos
end MinEigenvalueBounds

/-! ### 3. Weighted Hoffman Ratio Bound and Equality-Case Eigenspace Characterization -/

section WeightedHoffmanBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Rayleigh quotient equality**: if `x ⬝ᵥ (W *ᵥ x) = weightedMinEigenvalue hS * (x ⬝ᵥ x)`, then
`W *ᵥ x = weightedMinEigenvalue hS • x`. -/
theorem mulVec_eq_smul_of_dotProduct_eq_weightedMinEigenvalue {W : Matrix V V ℝ} (hS : W.IsSymm)
    {x : V → ℝ} (heq : x ⬝ᵥ (W *ᵥ x) = weightedMinEigenvalue hS * (x ⬝ᵥ x)) :
    W *ᵥ x = weightedMinEigenvalue hS • x := by
  let μ : ℝ := weightedMinEigenvalue hS
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  let hn := finrank_euclideanSpace (𝕜 := ℝ) (ι := V)
  let b := hT.eigenvectorBasis hn; let xL : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hxW : x ⬝ᵥ (W *ᵥ x) =
      ∑ i : Fin (Fintype.card V), hT.eigenvalues hn i * ‖b.repr xL i‖ ^ 2 :=
    (show RCLike.re (inner ℝ (Matrix.toEuclideanLin W xL) xL) = x ⬝ᵥ (W *ᵥ x) by
      simp [xL, PiLp.inner_apply, dotProduct]).symm.trans
      (hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn xL)
  have hxx : (∑ i : Fin (Fintype.card V), ‖b.repr xL i‖ ^ 2) = x ⬝ᵥ x := by
    have hb := b.sum_sq_norm_inner_right xL; simp only [← b.repr_apply_apply] at hb
    rw [hb, PiLp.norm_sq_eq_of_L2]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
  have hdiff : ∑ i : Fin (Fintype.card V), (hT.eigenvalues hn i - μ) * ‖b.repr xL i‖ ^ 2 = 0 := by
    have hsub : (∑ i : Fin (Fintype.card V), hT.eigenvalues hn i * ‖b.repr xL i‖ ^ 2) -
        μ * (∑ i : Fin (Fintype.card V), ‖b.repr xL i‖ ^ 2) = 0 := by
      rw [← hxW, hxx, heq]; dsimp [μ]; ring
    simpa [Finset.mul_sum, sub_mul, Finset.sum_sub_distrib] using hsub
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (sub_nonneg.mpr (by
      dsimp [μ]; rw [weightedMinEigenvalue_def]
      exact hS.isHermitian.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt)))
      (sq_nonneg _)).mp hdiff
  have hLp : Matrix.toEuclideanLin W xL = μ • xL := by
    apply b.repr.injective; ext i
    rw [hT.eigenvectorBasis_apply_self_apply hn xL i, map_smul, PiLp.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hlam | hnorm
    · simp [b, sub_eq_zero.mp hlam]
    · simp [b, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)]
  simpa [xL, μ] using congrArg WithLp.ofLp hLp

private lemma rayleigh_deficit_balancedCharVec {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    (balancedCharVec I ⬝ᵥ (W *ᵥ balancedCharVec I) -
        weightedMinEigenvalue hW.1 * (balancedCharVec I ⬝ᵥ balancedCharVec I)) *
      (Fintype.card V : ℝ) =
      -(#I : ℝ) * ((d - weightedMinEigenvalue hW.1) * (#I : ℝ) -
        (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1)) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [balancedCharVec_dotProduct_mulVec hW hd hI, balancedCharVec_dotProduct_self]
  field_simp [hn]; ring

/-- **Weighted Hoffman bound (multiplicative form)**: `(d - μ) * #I ≤ |V| * (-μ)`. -/
theorem IsIndepSet.mul_card_le_weighted_hoffman {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {d : ℝ}
    (hd : Matrix.HasConstRowSum W d) : (d - weightedMinEigenvalue hW.1) * (#I : ℝ) ≤
      (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) := by
  rcases Nat.eq_zero_or_pos #I with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (weightedMinEigenvalue_nonpos hW))
  · have hray := mul_nonneg (sub_nonneg.mpr
      ((le_weightedMinEigenvalue_iff hW.1).mp le_rfl (balancedCharVec I)))
      (Nat.cast_nonneg (Fintype.card V))
    rw [rayleigh_deficit_balancedCharVec hW hd hI] at hray
    nlinarith [(Nat.cast_pos.mpr hpos : (0 : ℝ) < (#I : ℝ))]

/-- **Weighted Hoffman's ratio bound for independent sets**: `#I ≤ |V| * (-μ) / (d - μ)`. -/
theorem IsIndepSet.card_le_weighted_hoffman_ratio {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {d : ℝ}
    (hd : Matrix.HasConstRowSum W d) (hμd : weightedMinEigenvalue hW.1 < d) :
    (#I : ℝ) ≤ (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) /
      (d - weightedMinEigenvalue hW.1) := by
  rw [le_div_iff₀ (sub_pos.mpr hμd), mul_comm]; exact hI.mul_card_le_weighted_hoffman hW hd

/-- **Weighted Hoffman's ratio bound**: `(G.indepNum : ℝ) ≤ |V| * (-μ) / (d - μ)`. -/
theorem indepNum_le_weighted_hoffman_ratio {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d)
    (hμd : weightedMinEigenvalue hW.1 < d) :
    (G.indepNum : ℝ) ≤ (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) /
      (d - weightedMinEigenvalue hW.1) := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  exact hI.card_eq ▸ hI.isIndepSet.card_le_weighted_hoffman_ratio hW hd hμd

/-- **Weighted Hoffman's ratio bound for `d > 0`**: `(G.indepNum : ℝ) ≤ |V| * (-μ) / (d - μ)`. -/
theorem indepNum_le_weighted_hoffman_ratio_of_pos {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d) (hd_pos : 0 < d) :
    (G.indepNum : ℝ) ≤
      (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) / (d - weightedMinEigenvalue hW.1) :=
  indepNum_le_weighted_hoffman_ratio hW hd (weightedMinEigenvalue_lt_rowSum_of_pos hW hd hd_pos)

/-- **Multiplicative equality-case eigenspace theorem**: if `(d - μ) * #I = |V| * (-μ)`, then
`W *ᵥ balancedCharVec I = μ • balancedCharVec I`. -/
theorem mulVec_balancedCharVec_of_mul_card_eq_weighted_hoffman {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (heq : (d - weightedMinEigenvalue hW.1) * (#I : ℝ) =
      (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1)) :
    W *ᵥ balancedCharVec I = weightedMinEigenvalue hW.1 • balancedCharVec I := by
  apply mulVec_eq_smul_of_dotProduct_eq_weightedMinEigenvalue hW.1
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdef := rayleigh_deficit_balancedCharVec hW hd hI; rw [heq, sub_self, mul_zero] at hdef
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdef).resolve_right hn)

/-- **Equality-case eigenspace theorem**: if `μ < d` and `#I = |V| * (-μ) / (d - μ)`, then
`W *ᵥ balancedCharVec I = μ • balancedCharVec I`. -/
theorem mulVec_balancedCharVec_of_weighted_hoffman_eq {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d)
    (hμd : weightedMinEigenvalue hW.1 < d) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (heq : (#I : ℝ) = (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) /
      (d - weightedMinEigenvalue hW.1)) :
    W *ᵥ balancedCharVec I = weightedMinEigenvalue hW.1 • balancedCharVec I :=
  mulVec_balancedCharVec_of_mul_card_eq_weighted_hoffman hW hd hI
    (by rw [heq, mul_div_cancel₀ _ (sub_pos.mpr hμd).ne'])

/-- **Eigenspace membership in the equality case** of the weighted Hoffman bound. -/
theorem mem_eigenspace_of_weighted_hoffman_eq {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d)
    (hμd : weightedMinEigenvalue hW.1 < d) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (heq : (#I : ℝ) = (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) /
      (d - weightedMinEigenvalue hW.1)) :
    balancedCharVec I ∈ Module.End.eigenspace (Matrix.toLin' W) (weightedMinEigenvalue hW.1) := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  exact mulVec_balancedCharVec_of_weighted_hoffman_eq hW hd hμd hI heq

/-- **Full equality characterization**: under `μ < d`, a nonempty independent set `I` satisfies
`#I = |V| * (-μ) / (d - μ)` iff `W *ᵥ balancedCharVec I = μ • balancedCharVec I`. -/
theorem weighted_hoffman_eq_iff_mulVec_balancedCharVec {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {d : ℝ} (hd : Matrix.HasConstRowSum W d)
    (hμd : weightedMinEigenvalue hW.1 < d) {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hIne : I.Nonempty) : (#I : ℝ) = (Fintype.card V : ℝ) * (-weightedMinEigenvalue hW.1) /
      (d - weightedMinEigenvalue hW.1) ↔
      W *ᵥ balancedCharVec I = weightedMinEigenvalue hW.1 • balancedCharVec I := by
  refine ⟨mulVec_balancedCharVec_of_weighted_hoffman_eq hW hd hμd hI, fun heig ↦ ?_⟩
  have hdef := rayleigh_deficit_balancedCharVec hW hd hI
  rw [heig, dotProduct_smul, smul_eq_mul, sub_self, zero_mul] at hdef
  have hs_ne : -(#I : ℝ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hIne.card_pos.ne')
  have hmul := sub_eq_zero.mp ((mul_eq_zero.mp hdef.symm).resolve_left hs_ne)
  exact eq_div_of_mul_eq (sub_pos.mpr hμd).ne' (by linarith)
end WeightedHoffmanBound

/-! ### 4. Concrete Non-Degenerate Weighted Cycle and Sharpness Benchmarks -/

section Benchmarks
private def cycleFourWeights : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun u v ↦
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 2
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) then 1 else 0

/-- **Non-degenerate unequal-weight equality benchmark on `cycleGraph 4`**: `cycleFourWeights`
has unequal positive edge weights (`2` and `1`), row sum `3`, and least eigenvalue `-3`; `{0, 2}`
attains `#I = indepNum = 2` with nonzero `balancedCharVec I` in the `-3`-eigenspace. -/
theorem exists_unequal_weighted_hoffman_eq_cycleGraph_four :
    let I : Finset (Fin 4) := {0, 2}
    ∃ (W : Matrix (Fin 4) (Fin 4) ℝ) (hW : W ∈ (cycleGraph 4).weightedAdjSet),
      (W 0 1 = 2 ∧ W 1 2 = 1) ∧ Matrix.HasConstRowSum W 3 ∧ weightedMinEigenvalue hW.1 = -3 ∧
        (cycleGraph 4).IsIndepSet (I : Set (Fin 4)) ∧ (cycleGraph 4).indepNum = 2 ∧
        (#I : ℝ) = (Fintype.card (Fin 4) : ℝ) * (-weightedMinEigenvalue hW.1) /
          (3 - weightedMinEigenvalue hW.1) ∧
        balancedCharVec I ≠ 0 ∧
        balancedCharVec I ∈ Module.End.eigenspace (Matrix.toLin' W) (-3) := by
  intro I
  have hW : cycleFourWeights ∈ (cycleGraph 4).weightedAdjSet :=
    ⟨Matrix.IsSymm.ext fun u v ↦ by fin_cases u <;> fin_cases v <;> norm_num [cycleFourWeights],
      fun u ↦ by fin_cases u <;> norm_num [cycleFourWeights], fun u v huv hna ↦ by
        fin_cases u <;> fin_cases v <;> first
          | exact (huv rfl).elim | exact (hna (by decide)).elim | norm_num [cycleFourWeights]⟩
  have hd : Matrix.HasConstRowSum cycleFourWeights 3 := fun u ↦ by
    fin_cases u <;> norm_num [cycleFourWeights, Fin.sum_univ_four]
  have hμ : weightedMinEigenvalue hW.1 = -3 := by
    refine le_antisymm ?_ ((le_weightedMinEigenvalue_iff hW.1).mpr fun y ↦ ?_)
    · have hray := (le_weightedMinEigenvalue_iff hW.1).mp le_rfl ![1, -1, 1, -1]
      have h1 : (![1, -1, 1, -1] ⬝ᵥ (![1, -1, 1, -1] : Fin 4 → ℝ)) = 4 := by
        norm_num [dotProduct, Fin.sum_univ_four]
      have h2 : (![1, -1, 1, -1] ⬝ᵥ (cycleFourWeights *ᵥ ![1, -1, 1, -1])) = -12 := by
        norm_num [cycleFourWeights, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      rw [h1, h2] at hray; linarith
    · have hsos : y ⬝ᵥ (cycleFourWeights *ᵥ y) - (-3 : ℝ) * (y ⬝ᵥ y) =
          2 * (y 0 + y 1) ^ 2 + (y 1 + y 2) ^ 2 + 2 * (y 2 + y 3) ^ 2 + (y 3 + y 0) ^ 2 := by
        simp only [cycleFourWeights, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
          Matrix.of_apply]; norm_num; ring
      nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 1 + y 2), sq_nonneg (y 2 + y 3),
        sq_nonneg (y 3 + y 0)]
  have hI : (cycleGraph 4).IsIndepSet (I : Set (Fin 4)) := fun u hu v hv huv ↦ by
    simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide
  have hcardI : #I = 2 := by decide
  have hratio : (#I : ℝ) = (Fintype.card (Fin 4) : ℝ) * (-weightedMinEigenvalue hW.1) /
      (3 - weightedMinEigenvalue hW.1) := by rw [hcardI, hμ, Fintype.card_fin]; norm_num
  have hindep : (cycleGraph 4).indepNum = 2 := by
    refine le_antisymm ?_ (hcardI ▸ hI.card_le_indepNum)
    have hb := indepNum_le_weighted_hoffman_ratio_of_pos hW hd (by norm_num : (0 : ℝ) < 3)
    rw [hμ, Fintype.card_fin] at hb; norm_num at hb; exact hb
  have hbal_ne : balancedCharVec I ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun h0 0; simp [I, Fintype.card_fin, hcardI] at h00; norm_num at h00
  have heig : balancedCharVec I ∈
      Module.End.eigenspace (Matrix.toLin' cycleFourWeights) (-3) := by
    simpa [hμ] using mem_eigenspace_of_weighted_hoffman_eq hW hd (by rw [hμ]; norm_num) hI hratio
  exact ⟨cycleFourWeights, hW, ⟨by norm_num [cycleFourWeights], by norm_num [cycleFourWeights]⟩,
    hd, hμ, hI, hindep, hratio, hbal_ne, heig⟩

/-- **Sharpness of `μ < d` under negative weights (`-A_{K_3}`)**: on `⊤ : SimpleGraph (Fin 3)`,
`W = -(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ` belongs to `weightedAdjSet`, is nonzero, and
satisfies `Matrix.HasConstRowSum W (-2)` and `weightedMinEigenvalue hW.1 = -2`
(with `indepNum = 1`). -/
theorem exists_weightedAdjSet_minEigenvalue_eq_rowSum_top_fin_three :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W ∈ (⊤ : SimpleGraph (Fin 3)).weightedAdjSet),
      W ≠ 0 ∧ Matrix.HasConstRowSum W (-2) ∧ weightedMinEigenvalue hW.1 = -2 ∧
        (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
  let W : Matrix (Fin 3) (Fin 3) ℝ := -(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
  have hW : W ∈ (⊤ : SimpleGraph (Fin 3)).weightedAdjSet :=
    ⟨(⊤ : SimpleGraph (Fin 3)).isSymm_adjMatrix.neg, fun u ↦ by simp [W],
      fun u v huv hna ↦ (hna (by simp [huv])).elim⟩
  have hWne : W ≠ 0 := fun h0 ↦ by have h01 := congr_fun (congr_fun h0 0) 1; simp [W] at h01
  have hd : Matrix.HasConstRowSum W (-2) := fun u ↦ by
    fin_cases u <;> simp [W, Fin.sum_univ_three] <;> norm_num
  have hμ : weightedMinEigenvalue hW.1 = -2 := by
    refine le_antisymm ?_ ((le_weightedMinEigenvalue_iff hW.1).mpr fun y ↦ ?_)
    · have hray := (le_weightedMinEigenvalue_iff hW.1).mp le_rfl ![1, 1, 1]
      have h1 : (![1, 1, 1] ⬝ᵥ (![1, 1, 1] : Fin 3 → ℝ)) = 3 := by
        norm_num [dotProduct, Fin.sum_univ_three]
      have h2 : (![1, 1, 1] ⬝ᵥ (W *ᵥ ![1, 1, 1])) = -6 := by
        simp [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
      rw [h1, h2] at hray; linarith
    · have hsos : y ⬝ᵥ (W *ᵥ y) - (-2 : ℝ) * (y ⬝ᵥ y) =
          (y 0 - y 1) ^ 2 + (y 1 - y 2) ^ 2 + (y 2 - y 0) ^ 2 := by
        simp only [W, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.neg_apply,
          adjMatrix_apply, top_adj, ne_eq]; norm_num; ring
      nlinarith [sq_nonneg (y 0 - y 1), sq_nonneg (y 1 - y 2), sq_nonneg (y 2 - y 0)]
  have hindep : (⊤ : SimpleGraph (Fin 3)).indepNum = 1 := by
    refine le_antisymm ?_ (by
      have h0 : (⊤ : SimpleGraph (Fin 3)).IsIndepSet (({0} : Finset (Fin 3)) : Set (Fin 3)) := by
        simp
      simpa using h0.card_le_indepNum)
    obtain ⟨I, hI⟩ := (⊤ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
    rw [← hI.card_eq]; refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    by_contra huv; exact hI.isIndepSet hu hv huv (by simp [huv])
  exact ⟨W, hW, hWne, hd, hμ, hindep⟩
end Benchmarks
end SimpleGraph
