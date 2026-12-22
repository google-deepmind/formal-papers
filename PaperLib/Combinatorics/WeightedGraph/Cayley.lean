/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.HeatKernel

/-!
# Weighted Cayley Graphs, Group-Homomorphism Coverings, and Character Eigenfunctions

This module develops generator-indexed weighted Cayley graphs `WeightedGraph.cayleyWeight`
(supporting multiedges and self-loops on arbitrary additive commutative groups) and subset-indexed
weighted Cayley graphs `WeightedGraph.setCayleyWeight`, unconditional weighted degree formulas and
regularity characterizations, simplified matrix coefficients for regular normalized Laplacians,
Chung–Yau coverings induced by surjective group homomorphisms (allowing multiedges and infinite
fibers), and exact eigenfunction formulas on $\ell^2(G; \mathbb{C})$ for additive characters
`AddChar G ℂ`, together with nontrivial covering, asymmetry, and eigenvalue witnesses on
$\mathbb{Z}$ and $\mathbb{Z}/m\mathbb{Z}$.

## Main declarations

- **Regularity matrix coefficients**:
  `WeightedGraph.opMatrixCoeff_normLaplacian_of_isRegularWeight`,
  `WeightedGraph.opMatrixCoeff_normLaplacian_of_isRegularWeight_one`.
- **Generator-indexed weighted Cayley graphs**: `WeightedGraph.cayleyWeight`,
  `WeightedGraph.cayleyWeight_eq_sum_filter`, `WeightedGraph.cayleyWeight_nonneg`,
  `WeightedGraph.cayleyWeight_translate`, `WeightedGraph.cayleyWeight_add_right`,
  `WeightedGraph.cayleyWeight_zero_right`, `WeightedGraph.cayleyWeight_symm_of_perm`,
  `WeightedGraph.summable_cayleyWeight`, `WeightedGraph.isSymmWeight_cayleyWeight_of_perm`,
  `WeightedGraph.isSymmWeight_cayleyWeight_iff`, `WeightedGraph.weightedDegree_cayleyWeight`,
  `WeightedGraph.isRegularWeight_cayleyWeight`,
  `WeightedGraph.isRegularWeight_cayleyWeight_of_perm`,
  `WeightedGraph.normAdjOp_apply_cayleyWeight`, `WeightedGraph.normLaplacian_apply_cayleyWeight`.
- **Group-homomorphism coverings**:
  `WeightedGraph.isCoveringWith_cayleyWeight_addMonoidHom`,
  `WeightedGraph.isCovering_cayleyWeight_addMonoidHom`.
- **Subset-indexed weighted Cayley graphs**: `WeightedGraph.setCayleyWeight`,
  `WeightedGraph.setCayleyWeight_eq_cayleyWeight`, `WeightedGraph.summable_setCayleyWeight`,
  `WeightedGraph.weightedDegree_setCayleyWeight`, `WeightedGraph.isSymmWeight_setCayleyWeight`,
  `WeightedGraph.isRegularWeight_setCayleyWeight`.
- **Adjacency action and character eigenfunctions**: `WeightedGraph.cayleyAdjFun`,
  `WeightedGraph.cayleyAdjFun_eq_tsum`, `WeightedGraph.cayleyAdjFun_addChar`,
  `WeightedGraph.cayleyAdjFun_addChar_of_perm`,
  `WeightedGraph.sum_mul_addChar_neg_eq_of_isSymmWeight`, `WeightedGraph.cayleyLpOfFun`,
  `WeightedGraph.normAdjOp_cayleyLpOfFun_addChar`,
  `WeightedGraph.normAdjOp_cayleyLpOfFun_addChar_symm`,
  `WeightedGraph.normLaplacian_cayleyLpOfFun_addChar`.
- **Witnesses**: `WeightedGraph.isCoveringWith_cayleyWeight_int_zmod2`,
  `WeightedGraph.not_isSymmWeight_cayleyWeight_zmod3`,
  `WeightedGraph.exists_addChar_eigenvalue_normLaplacian_zmod3`.

## References

* Jay Jorgenson, Anders Karlsson, Lejla Smajlović, *The resolvent kernel on the discrete circle
  and twisted cosecant sums*, arXiv:2305.00202 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Matrix Coefficients of Regular Normalized Laplacians -/

section Regularity

variable {V : Type*}

/-- On a $k$-regular weighted graph with $k > 0$, the matrix coefficients of the normalized
Laplacian simplify to $\mathcal{L}_w(u, v) = \delta_{u, v} - w(u, v) / k$. -/
theorem opMatrixCoeff_normLaplacian_of_isRegularWeight [DecidableEq V] {w : V → V → ℝ}
    {k : ℝ} (hr : IsRegularWeight w k) (hk : 0 < k) (u v : V) :
    opMatrixCoeff (normLaplacian w hr.isSymmWeight) u v =
      (if u = v then 1 else 0) - ((w u v / k : ℝ) : ℂ) := by
  rw [opMatrixCoeff_normLaplacian, hr.weightedDegree_eq u, hr.weightedDegree_eq v,
    Real.sqrt_mul_self hk.le]

/-- On a $1$-regular (probability-normalized) weighted graph, the matrix coefficients of the
normalized Laplacian simplify to $\mathcal{L}_w(u, v) = \delta_{u, v} - w(u, v)$. -/
theorem opMatrixCoeff_normLaplacian_of_isRegularWeight_one [DecidableEq V] {w : V → V → ℝ}
    (hr : IsRegularWeight w 1) (u v : V) :
    opMatrixCoeff (normLaplacian w hr.isSymmWeight) u v =
      (if u = v then 1 else 0) - (w u v : ℂ) := by
  simpa [div_one] using opMatrixCoeff_normLaplacian_of_isRegularWeight hr zero_lt_one u v

end Regularity

/-! ### Generator-Indexed Weighted Cayley Graphs -/

section GeneratorCayley

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- The generator-indexed weighted Cayley weight on an additive commutative group $G$, given by
$\sum_{i \in \iota} \mathbf{1}_{x - y = g(i)}\,\alpha(i)$, allowing multiedges and self-loops. -/
noncomputable def cayleyWeight (g : ι → G) (α : ι → ℝ) (x y : G) : ℝ :=
  ∑ i : ι, by classical exact if x - y = g i then α i else 0

lemma cayleyWeight_def (g : ι → G) (α : ι → ℝ) (x y : G) :
    cayleyWeight g α x y = ∑ i : ι, by classical exact if x - y = g i then α i else 0 :=
  rfl

@[simp, grind =] lemma cayleyWeight_apply [DecidableEq G] (g : ι → G) (α : ι → ℝ) (x y : G) :
    cayleyWeight g α x y = ∑ i : ι, if x - y = g i then α i else 0 := by
  classical
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> rfl

/-- Filter-sum expression for `cayleyWeight` over matching generators $g(i) = x - y$. -/
lemma cayleyWeight_eq_sum_filter [DecidableEq G] (g : ι → G) (α : ι → ℝ) (x y : G) :
    cayleyWeight g α x y = ∑ i ∈ Finset.univ.filter (fun i ↦ x - y = g i), α i := by
  rw [cayleyWeight_apply, Finset.sum_filter]

/-- Nonnegativity of `cayleyWeight g α` when all generator weights $\alpha(i)$ are nonnegative.
-/
theorem cayleyWeight_nonneg (g : ι → G) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (x y : G) :
    0 ≤ cayleyWeight g α x y := by
  classical
  rw [cayleyWeight_apply]
  exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> simp [hα i]

/-- Translation invariance of `cayleyWeight` under simultaneous right addition. -/
lemma cayleyWeight_translate (g : ι → G) (α : ι → ℝ) (x y z : G) :
    cayleyWeight g α (x + z) (y + z) = cayleyWeight g α x y := by
  classical simp only [cayleyWeight_apply, add_sub_add_right_eq_sub]

/-- Shifting an additive summand out of the right argument of `cayleyWeight`. -/
lemma cayleyWeight_add_right (g : ι → G) (α : ι → ℝ) (x y z : G) :
    cayleyWeight g α x (y + z) = cayleyWeight g α (x - z) y := by
  classical simp only [cayleyWeight_apply, sub_add_eq_sub_sub, sub_right_comm]

/-- Evaluation of `cayleyWeight` at $(x, 0)$ as the sum over generators equal to $x$. -/
lemma cayleyWeight_zero_right [DecidableEq G] (g : ι → G) (α : ι → ℝ) (x : G) :
    cayleyWeight g α x 0 = ∑ i : ι, if x = g i then α i else 0 := by
  simp only [cayleyWeight_apply, sub_zero]

lemma cayleyWeight_sub_zero (g : ι → G) (α : ι → ℝ) (x y : G) :
    cayleyWeight g α (x - y) 0 = cayleyWeight g α x y := by
  classical simp only [cayleyWeight_apply, sub_zero]

private lemma cayleyWeight_eq_zero_of_notMem_image [DecidableEq G] (g : ι → G) (α : ι → ℝ)
    {x y : G} (hy : y ∉ Finset.univ.image (fun i ↦ x - g i)) : cayleyWeight g α x y = 0 := by
  rw [cayleyWeight_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hxy ↦ False.elim <| hy ?_
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  rw [← hxy, sub_sub_cancel]

/-- If a permutation $\sigma$ of the generator index set $\iota$ satisfies $g(\sigma(i)) = -g(i)$
and $\alpha(\sigma(i)) = \alpha(i)$ for all $i \in \iota$, then `cayleyWeight g α` is symmetric. -/
theorem cayleyWeight_symm_of_perm {g : ι → G} {α : ι → ℝ} (σ : Equiv.Perm ι)
    (hσ : ∀ i, g (σ i) = -g i ∧ α (σ i) = α i) (x y : G) :
    cayleyWeight g α x y = cayleyWeight g α y x := by
  classical
  rw [cayleyWeight_apply, cayleyWeight_apply]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  have hgi : x - y = g i ↔ y - x = g (σ i) := by
    rw [(hσ i).1, ← neg_sub x y, neg_inj, eq_comm]
  simp only [(hσ i).2, hgi]

/-- Every vertex slice of `cayleyWeight g α` has finite support (contained in
$\{x - g(i) : i \in \iota\}$) and is therefore summable. -/
theorem summable_cayleyWeight (g : ι → G) (α : ι → ℝ) (x : G) :
    Summable (cayleyWeight g α x) := by
  classical
  exact summable_of_ne_finset_zero (s := Finset.univ.image (fun i ↦ x - g i))
    fun _ hy ↦ cayleyWeight_eq_zero_of_notMem_image g α hy

/-- A nonnegative generator-indexed Cayley weight invariant under an inverting permutation of
generators satisfies `IsSymmWeight`. -/
theorem isSymmWeight_cayleyWeight_of_perm {g : ι → G} {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (σ : Equiv.Perm ι) (hσ : ∀ i, g (σ i) = -g i ∧ α (σ i) = α i) :
    IsSymmWeight (cayleyWeight g α) :=
  ⟨cayleyWeight_nonneg g hα, cayleyWeight_symm_of_perm σ hσ, summable_cayleyWeight g α⟩

/-- Characterization of `IsSymmWeight (cayleyWeight g α)`: nonnegativity of all weights together
with inversion invariance $w(d, 0) = w(-d, 0)$ for every $d \in G$. -/
theorem isSymmWeight_cayleyWeight_iff (g : ι → G) (α : ι → ℝ) :
    IsSymmWeight (cayleyWeight g α) ↔
      (∀ x y, 0 ≤ cayleyWeight g α x y) ∧
        ∀ d, cayleyWeight g α d 0 = cayleyWeight g α (-d) 0 := by
  refine ⟨fun hw ↦ ⟨hw.nonneg, fun d ↦ ?_⟩, fun ⟨hnn, hsym⟩ ↦ ?_⟩
  · rw [hw.symm d 0, ← cayleyWeight_translate g α 0 d (-d), zero_add, add_neg_cancel]
  · refine ⟨hnn, fun x y ↦ ?_, summable_cayleyWeight g α⟩
    rw [← cayleyWeight_sub_zero g α x y, hsym (x - y), neg_sub, cayleyWeight_sub_zero]

private lemma tsum_cayleyWeight_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    [TopologicalSpace M] (g : ι → G) (α : ι → ℝ) (f : G → M) (x : G) :
    (∑' y : G, cayleyWeight g α x y • f y) = ∑ i : ι, α i • f (x - g i) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.image (fun i ↦ x - g i))]
  · simp_rw [cayleyWeight_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (x - g i)]
    · simp
    · intro y _ hy
      have hxy : x - y ≠ g i := fun h ↦ hy (by rw [← h, sub_sub_cancel])
      simp [hxy]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · intro y hy
    rw [cayleyWeight_eq_zero_of_notMem_image g α hy, zero_smul]

/-- Unconditional weighted degree formula: every vertex of `cayleyWeight g α` has weighted degree
$\sum_{i \in \iota} \alpha(i)$ (without assuming nonnegativity or symmetry). -/
@[simp, grind =] theorem weightedDegree_cayleyWeight (g : ι → G) (α : ι → ℝ) (x : G) :
    weightedDegree (cayleyWeight g α) x = ∑ i : ι, α i := by
  rw [weightedDegree_def]
  simpa using tsum_cayleyWeight_smul g α (fun _ ↦ (1 : ℝ)) x

/-- Any symmetric generator-indexed Cayley weight is $(\sum_{i \in \iota} \alpha(i))$-regular. -/
theorem isRegularWeight_cayleyWeight {g : ι → G} {α : ι → ℝ}
    (hw : IsSymmWeight (cayleyWeight g α)) :
    IsRegularWeight (cayleyWeight g α) (∑ i : ι, α i) :=
  ⟨hw, weightedDegree_cayleyWeight g α⟩

/-- A nonnegative generator-indexed Cayley weight invariant under an inverting generator
permutation is $(\sum_{i \in \iota} \alpha(i))$-regular. -/
theorem isRegularWeight_cayleyWeight_of_perm {g : ι → G} {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i)
    (σ : Equiv.Perm ι) (hσ : ∀ i, g (σ i) = -g i ∧ α (σ i) = α i) :
    IsRegularWeight (cayleyWeight g α) (∑ i : ι, α i) :=
  isRegularWeight_cayleyWeight (isSymmWeight_cayleyWeight_of_perm hα σ hσ)

/-- Pointwise evaluation of the normalized adjacency operator of a symmetric Cayley weight with
positive total weight $\sum_{i \in \iota} \alpha(i) > 0$. -/
theorem normAdjOp_apply_cayleyWeight (g : ι → G) (α : ι → ℝ)
    (hw : IsSymmWeight (cayleyWeight g α)) (hdeg : 0 < ∑ i : ι, α i)
    (f : lp (fun _ : G ↦ ℂ) 2) (x : G) :
    normAdjOp (cayleyWeight g α) hw f x =
      (∑ i : ι, (α i : ℂ) * f (x - g i)) / (∑ i : ι, α i : ℂ) := by
  rw [normAdjOp_apply]
  have hterm : (fun y : G ↦ ((cayleyWeight g α x y / Real.sqrt
      (weightedDegree (cayleyWeight g α) x *
        weightedDegree (cayleyWeight g α) y) : ℝ) : ℂ) * f y) =
      fun y : G ↦ (cayleyWeight g α x y • f y) / (∑ i : ι, α i : ℂ) := by
    ext y
    rw [weightedDegree_cayleyWeight, weightedDegree_cayleyWeight, Real.sqrt_mul_self hdeg.le,
      Complex.ofReal_div, Complex.real_smul, div_mul_eq_mul_div, Complex.ofReal_sum]
  rw [hterm, tsum_div_const, tsum_cayleyWeight_smul]
  simp only [Complex.real_smul]

/-- Pointwise evaluation of the normalized Laplacian of a symmetric Cayley weight with positive
total weight $\sum_{i \in \iota} \alpha(i) > 0$. -/
theorem normLaplacian_apply_cayleyWeight (g : ι → G) (α : ι → ℝ)
    (hw : IsSymmWeight (cayleyWeight g α)) (hdeg : 0 < ∑ i : ι, α i)
    (f : lp (fun _ : G ↦ ℂ) 2) (x : G) :
    normLaplacian (cayleyWeight g α) hw f x =
      f x - (∑ i : ι, (α i : ℂ) * f (x - g i)) / (∑ i : ι, α i : ℂ) := by
  rw [normLaplacian_apply, ← normAdjOp_apply (cayleyWeight g α) hw f x,
    normAdjOp_apply_cayleyWeight g α hw hdeg f x]

end GeneratorCayley

/-! ### Covering Projections Along Group Homomorphisms -/

section HomomorphismCovering

variable {G H ι : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype ι]

/-- **Cayley covering along a surjective homomorphism**: for any surjective additive group
homomorphism $\varphi : G \to+ H$, `cayleyWeight g α` on $G$ covers the pushed-forward Cayley
weight `cayleyWeight (φ ∘ g) α` on $H$ with constant scaling function $\lambda \equiv 1$
(allowing multiedges and infinite fibers). -/
theorem isCoveringWith_cayleyWeight_addMonoidHom (g : ι → G) (α : ι → ℝ) (φ : G →+ H)
    (hφ : Function.Surjective φ) :
    IsCoveringWith (cayleyWeight g α) (cayleyWeight (φ ∘ g) α) φ (fun _ ↦ 1) := by
  classical
  refine ⟨hφ, fun _ ↦ zero_lt_one, fun u y ↦ ?_⟩
  let s : Finset (φ ⁻¹' {u}) :=
    (Finset.univ.image (fun i : ι ↦ y + g i)).subtype (fun x ↦ x ∈ φ ⁻¹' {u})
  have hzero : ∀ x : φ ⁻¹' {u}, x ∉ s → cayleyWeight g α x y = 0 := by
    intro x hx
    rw [cayleyWeight_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hxy ↦ False.elim <| hx ?_
    rw [Finset.mem_subtype]
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [← hxy]
    abel
  rw [one_mul, tsum_eq_sum hzero]
  simp_rw [cayleyWeight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ x ∈ s, if (x : G) - y = g i then α i else 0) =
    if u - φ y = φ (g i) then α i else 0
  by_cases hi : u - φ y = φ (g i)
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    have hx₀ : y + g i ∈ φ ⁻¹' {u} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add, ← hi]
      abel
    have hmem : (⟨y + g i, hx₀⟩ : φ ⁻¹' {u}) ∈ s := by
      rw [Finset.mem_subtype]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [Finset.sum_eq_single ⟨y + g i, hx₀⟩]
    · simp
    · intro x _ hx
      refine ite_eq_right_iff.mpr fun hxy ↦ False.elim <| hx ?_
      ext
      change (x : G) = y + g i
      rw [← hxy]
      abel
    · intro hnot
      exact (hnot hmem).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun hxy ↦ False.elim <| hi ?_
    have hφx : φ (x : G) = u := x.property
    rw [← hxy, map_sub, hφx]

/-- Any surjective additive group homomorphism $\varphi : G \to+ H$ induces a Chung–Yau covering
from `(G, cayleyWeight g α)` to `(H, cayleyWeight (φ ∘ g) α)`. -/
theorem isCovering_cayleyWeight_addMonoidHom (g : ι → G) (α : ι → ℝ) (φ : G →+ H)
    (hφ : Function.Surjective φ) :
    IsCovering (cayleyWeight g α) (cayleyWeight (φ ∘ g) α) φ :=
  (isCoveringWith_cayleyWeight_addMonoidHom g α φ hφ).isCovering

end HomomorphismCovering

/-! ### Subset-Indexed Weighted Cayley Graphs -/

section SetCayley

variable {G : Type*} [AddCommGroup G]

/-- The subset-indexed weighted Cayley weight on an additive commutative group $G$, assigning
weight $\alpha(x - y)$ when $x - y \in S$ and $0$ otherwise. -/
noncomputable def setCayleyWeight (S : Finset G) (α : G → ℝ) (x y : G) : ℝ := by
  classical exact if x - y ∈ S then α (x - y) else 0

lemma setCayleyWeight_def (S : Finset G) (α : G → ℝ) (x y : G) :
    setCayleyWeight S α x y = by classical exact if x - y ∈ S then α (x - y) else 0 :=
  rfl

@[simp, grind =] lemma setCayleyWeight_apply [DecidableEq G] (S : Finset G) (α : G → ℝ)
    (x y : G) :
    setCayleyWeight S α x y = if x - y ∈ S then α (x - y) else 0 := by
  classical rw [setCayleyWeight_def]; split_ifs <;> rfl

lemma setCayleyWeight_of_mem {S : Finset G} {α : G → ℝ} {x y : G} (h : x - y ∈ S) :
    setCayleyWeight S α x y = α (x - y) := by
  classical simp [h]

lemma setCayleyWeight_of_notMem {S : Finset G} {α : G → ℝ} {x y : G} (h : x - y ∉ S) :
    setCayleyWeight S α x y = 0 := by
  classical simp [h]

/-- Every subset-indexed Cayley weight coincides with the generator-indexed Cayley weight over the
subtype `S`. -/
theorem setCayleyWeight_eq_cayleyWeight (S : Finset G) (α : G → ℝ) (x y : G) :
    setCayleyWeight S α x y = cayleyWeight (Subtype.val : S → G) (fun s ↦ α s.val) x y := by
  classical
  rw [setCayleyWeight_apply, cayleyWeight_apply]
  by_cases h : x - y ∈ S
  · rw [ite_eq_left_iff.mpr fun h' ↦ (h' h).elim, Finset.sum_eq_single ⟨x - y, h⟩]
    · simp
    · intro s _ hs
      exact ite_eq_right_iff.mpr fun hEq ↦ False.elim <| hs (Subtype.ext hEq.symm)
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hEq ↦ False.elim <| h ?_
    rw [hEq]
    exact s.property

/-- Every vertex slice of `setCayleyWeight S α` has finite support and is therefore summable. -/
theorem summable_setCayleyWeight (S : Finset G) (α : G → ℝ) (x : G) :
    Summable (setCayleyWeight S α x) := by
  simpa only [funext (setCayleyWeight_eq_cayleyWeight S α x)] using
    summable_cayleyWeight (Subtype.val : S → G) (fun s ↦ α s.val) x

/-- Unconditional weighted degree of `setCayleyWeight S α`: every vertex has weighted degree
$\sum_{s \in S} \alpha(s)$. -/
@[simp, grind =] theorem weightedDegree_setCayleyWeight (S : Finset G) (α : G → ℝ) (x : G) :
    weightedDegree (setCayleyWeight S α) x = ∑ s ∈ S, α s := by
  have hslice : setCayleyWeight S α x =
      cayleyWeight (Subtype.val : S → G) (fun s ↦ α s.val) x :=
    funext (setCayleyWeight_eq_cayleyWeight S α x)
  rw [weightedDegree_def, hslice, ← weightedDegree_def, weightedDegree_cayleyWeight,
    Finset.sum_coe_sort]

/-- If $S$ is symmetric ($-s \in S$ for all $s \in S$) and $\alpha$ is nonnegative and symmetric on
$S$, then `setCayleyWeight S α` satisfies `IsSymmWeight`. -/
theorem isSymmWeight_setCayleyWeight (S : Finset G) (α : G → ℝ)
    (hS : ∀ s ∈ S, -s ∈ S ∧ 0 ≤ α s ∧ α (-s) = α s) :
    IsSymmWeight (setCayleyWeight S α) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, summable_setCayleyWeight S α⟩
  · rw [setCayleyWeight_apply]
    split_ifs with h
    · exact (hS (x - y) h).2.1
    · exact le_rfl
  · rw [setCayleyWeight_apply, setCayleyWeight_apply]
    by_cases h : x - y ∈ S
    · rw [← neg_sub x y]
      simp only [h, ite_true, (hS (x - y) h).1, (hS (x - y) h).2.2]
    · have hneg : y - x ∉ S := fun hy ↦ h <| by
        rw [← neg_sub y x]
        exact (hS (y - x) hy).1
      simp only [h, hneg, ite_false]

/-- Under symmetric nonnegative weights on a symmetric finite generating set $S$,
`setCayleyWeight S α` is $(\sum_{s \in S} \alpha(s))$-regular. -/
theorem isRegularWeight_setCayleyWeight (S : Finset G) (α : G → ℝ)
    (hS : ∀ s ∈ S, -s ∈ S ∧ 0 ≤ α s ∧ α (-s) = α s) :
    IsRegularWeight (setCayleyWeight S α) (∑ s ∈ S, α s) :=
  ⟨isSymmWeight_setCayleyWeight S α hS, weightedDegree_setCayleyWeight S α⟩

end SetCayley

/-! ### Adjacency Action and Character Eigenfunctions -/

section CharacterEigenfunctions

section AdjFun

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- The unnormalized Cayley adjacency action on $G \to \mathbb{C}$, defined by
$(A_{g, \alpha} f)(x) = \sum_{i \in \iota} \alpha(i)\,f(x - g(i))$. -/
noncomputable def cayleyAdjFun (g : ι → G) (α : ι → ℝ) (f : G → ℂ) (x : G) : ℂ :=
  ∑ i : ι, (α i : ℂ) * f (x - g i)

lemma cayleyAdjFun_def (g : ι → G) (α : ι → ℝ) (f : G → ℂ) (x : G) :
    cayleyAdjFun g α f x = ∑ i : ι, (α i : ℂ) * f (x - g i) :=
  rfl

@[simp, grind =] lemma cayleyAdjFun_apply (g : ι → G) (α : ι → ℝ) (f : G → ℂ) (x : G) :
    cayleyAdjFun g α f x = ∑ i : ι, (α i : ℂ) * f (x - g i) :=
  rfl

/-- Series representation of `cayleyAdjFun` in terms of `cayleyWeight`:
$(A_{g, \alpha} f)(x) = \sum_{y \in G} w_{g, \alpha}(x, y)\,f(y)$. -/
theorem cayleyAdjFun_eq_tsum (g : ι → G) (α : ι → ℝ) (f : G → ℂ) (x : G) :
    cayleyAdjFun g α f x = ∑' y : G, (cayleyWeight g α x y : ℂ) * f y := by
  rw [cayleyAdjFun_apply]
  simp_rw [← Complex.real_smul]
  exact (tsum_cayleyWeight_smul g α f x).symm

/-- Any additive character $\chi : G \to \mathbb{C}$ is an eigenfunction of `cayleyAdjFun` with
eigenvalue $\sum_{i \in \iota} \alpha(i)\,\chi(-g(i))$. -/
theorem cayleyAdjFun_addChar (g : ι → G) (α : ι → ℝ) (χ : AddChar G ℂ) (x : G) :
    cayleyAdjFun g α (fun y ↦ χ y) x = (∑ i : ι, (α i : ℂ) * χ (-g i)) * χ x := by
  rw [cayleyAdjFun_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sub_eq_neg_add, χ.map_add_eq_mul, mul_assoc]

/-- Under an inverting generator permutation $\sigma$, any additive character $\chi$ has
`cayleyAdjFun` eigenvalue $\sum_{i \in \iota} \alpha(i)\,\chi(g(i))$. -/
theorem cayleyAdjFun_addChar_of_perm {g : ι → G} {α : ι → ℝ} (σ : Equiv.Perm ι)
    (hσ : ∀ i, g (σ i) = -g i ∧ α (σ i) = α i) (χ : AddChar G ℂ) (x : G) :
    cayleyAdjFun g α (fun y ↦ χ y) x = (∑ i : ι, (α i : ℂ) * χ (g i)) * χ x := by
  rw [cayleyAdjFun_addChar]
  congr 1
  exact Fintype.sum_equiv σ (fun i ↦ (α i : ℂ) * χ (-g i)) (fun i ↦ (α i : ℂ) * χ (g i))
    fun i ↦ by rw [(hσ i).1, (hσ i).2]

/-- For any symmetric Cayley weight `IsSymmWeight (cayleyWeight g α)` and any additive character
$\chi : G \to \mathbb{C}$,
$\sum_{i \in \iota} \alpha(i)\,\chi(-g(i)) = \sum_{i \in \iota} \alpha(i)\,\chi(g(i))$. -/
theorem sum_mul_addChar_neg_eq_of_isSymmWeight {g : ι → G} {α : ι → ℝ}
    (hw : IsSymmWeight (cayleyWeight g α)) (χ : AddChar G ℂ) :
    (∑ i : ι, (α i : ℂ) * χ (-g i)) = ∑ i : ι, (α i : ℂ) * χ (g i) := by
  have h1 : (∑ i : ι, (α i : ℂ) * χ (-g i)) =
      ∑' y : G, (cayleyWeight g α 0 y : ℂ) * χ y := by
    simpa [cayleyAdjFun_apply, zero_sub] using cayleyAdjFun_eq_tsum g α (fun y ↦ χ y) 0
  have h2 : (∑' y : G, (cayleyWeight g α 0 y : ℂ) * χ y) =
      ∑' y : G, (cayleyWeight g α 0 (-y) : ℂ) * χ y := by
    refine tsum_congr fun y ↦ ?_
    rw [hw.symm 0 y, ← cayleyWeight_translate g α y 0 (-y), add_neg_cancel, zero_add]
  have h3 : (∑' y : G, (cayleyWeight g α 0 (-y) : ℂ) * χ y) =
      ∑' z : G, (cayleyWeight g α 0 z : ℂ) * χ (-z) := by
    simpa [Equiv.neg_apply, neg_neg] using
      (Equiv.neg G).tsum_eq (fun z : G ↦ (cayleyWeight g α 0 z : ℂ) * χ (-z))
  have h4 : (∑' z : G, (cayleyWeight g α 0 z : ℂ) * χ (-z)) =
      ∑ i : ι, (α i : ℂ) * χ (g i) := by
    have h := (cayleyAdjFun_eq_tsum g α (fun z ↦ χ (-z)) 0).symm
    simpa [cayleyAdjFun_apply, zero_sub, neg_neg] using h
  exact h1.trans (h2.trans (h3.trans h4))

end AdjFun

section FiniteLp

variable {G : Type*} [Fintype G]

/-- Embed a function $f : G \to \mathbb{C}$ on a finite type $G$ into $\ell^2(G; \mathbb{C})$. -/
def cayleyLpOfFun (f : G → ℂ) : lp (fun _ : G ↦ ℂ) 2 :=
  ⟨f, Memℓp.all f⟩

lemma cayleyLpOfFun_def (f : G → ℂ) : cayleyLpOfFun f = ⟨f, Memℓp.all f⟩ :=
  rfl

@[simp, grind =] lemma cayleyLpOfFun_apply (f : G → ℂ) (x : G) : cayleyLpOfFun f x = f x :=
  rfl

@[simp, grind =] lemma cayleyLpOfFun_zero : cayleyLpOfFun (0 : G → ℂ) = 0 :=
  rfl

@[simp, grind =] lemma cayleyLpOfFun_add (f₁ f₂ : G → ℂ) :
    cayleyLpOfFun (f₁ + f₂) = cayleyLpOfFun f₁ + cayleyLpOfFun f₂ :=
  rfl

@[simp, grind =] lemma cayleyLpOfFun_smul (c : ℂ) (f : G → ℂ) :
    cayleyLpOfFun (c • f) = c • cayleyLpOfFun f :=
  rfl

lemma cayleyLpOfFun_ne_zero_of_ne_zero {f : G → ℂ} {x : G} (hx : f x ≠ 0) :
    cayleyLpOfFun f ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg (fun u : lp (fun _ : G ↦ ℂ) 2 ↦ u x) h)

end FiniteLp

section CharacterSpectrum

variable {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]

/-- Every additive character $\chi : G \to \mathbb{C}$ on a finite additive commutative group $G$
yields an eigenvector of `normAdjOp (cayleyWeight g α) hw` with eigenvalue
$(\sum_{i \in \iota} \alpha(i)\,\chi(-g(i))) / \sum_{i \in \iota} \alpha(i)$. -/
theorem normAdjOp_cayleyLpOfFun_addChar (g : ι → G) (α : ι → ℝ)
    (hw : IsSymmWeight (cayleyWeight g α)) (hdeg : 0 < ∑ i : ι, α i) (χ : AddChar G ℂ) :
    normAdjOp (cayleyWeight g α) hw (cayleyLpOfFun fun x ↦ χ x) =
      ((∑ i : ι, (α i : ℂ) * χ (-g i)) / (∑ i : ι, α i : ℂ)) •
        cayleyLpOfFun (fun x ↦ χ x) := by
  ext x
  rw [normAdjOp_apply_cayleyWeight g α hw hdeg, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    cayleyLpOfFun_apply, div_mul_eq_mul_div]
  simp only [cayleyLpOfFun_apply]
  rw [← cayleyAdjFun_apply g α (fun y ↦ χ y) x, cayleyAdjFun_addChar]

/-- Symmetric form of `normAdjOp_cayleyLpOfFun_addChar`, expressing the character eigenvalue of
`normAdjOp (cayleyWeight g α) hw` as
$(\sum_{i \in \iota} \alpha(i)\,\chi(g(i))) / \sum_{i \in \iota} \alpha(i)$. -/
theorem normAdjOp_cayleyLpOfFun_addChar_symm (g : ι → G) (α : ι → ℝ)
    (hw : IsSymmWeight (cayleyWeight g α)) (hdeg : 0 < ∑ i : ι, α i) (χ : AddChar G ℂ) :
    normAdjOp (cayleyWeight g α) hw (cayleyLpOfFun fun x ↦ χ x) =
      ((∑ i : ι, (α i : ℂ) * χ (g i)) / (∑ i : ι, α i : ℂ)) •
        cayleyLpOfFun (fun x ↦ χ x) := by
  rw [normAdjOp_cayleyLpOfFun_addChar g α hw hdeg χ, sum_mul_addChar_neg_eq_of_isSymmWeight hw χ]

/-- Every additive character $\chi : G \to \mathbb{C}$ on a finite additive commutative group $G$
yields an eigenvector of `normLaplacian (cayleyWeight g α) hw` with eigenvalue
$1 - (\sum_{i \in \iota} \alpha(i)\,\chi(g(i))) / \sum_{i \in \iota} \alpha(i)$. -/
theorem normLaplacian_cayleyLpOfFun_addChar (g : ι → G) (α : ι → ℝ)
    (hw : IsSymmWeight (cayleyWeight g α)) (hdeg : 0 < ∑ i : ι, α i) (χ : AddChar G ℂ) :
    normLaplacian (cayleyWeight g α) hw (cayleyLpOfFun fun x ↦ χ x) =
      (1 - (∑ i : ι, (α i : ℂ) * χ (g i)) / (∑ i : ι, α i : ℂ)) •
        cayleyLpOfFun (fun x ↦ χ x) := by
  rw [normLaplacian_def, sub_apply, ContinuousLinearMap.id_apply,
    normAdjOp_cayleyLpOfFun_addChar_symm g α hw hdeg χ, sub_smul, one_smul]

end CharacterSpectrum

end CharacterEigenfunctions

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Nontrivial positive multiedge and covering witness on $\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$:
the standard symmetric walk weight on $\mathbb{Z}$ with generators $1, -1$ and weights $1/2, 1/2$
covers its pushed-forward multiedge weight on $\mathbb{Z}/2\mathbb{Z}$ along
`Int.castAddHom (ZMod 2)`, where both graphs are $1$-regular and the collapsed edge weight at
$(0, 1) \in (\mathbb{Z}/2\mathbb{Z})^2$ equals $1$. -/
theorem isCoveringWith_cayleyWeight_int_zmod2 :
    IsRegularWeight
        (cayleyWeight (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) (fun _ ↦ (1 / 2 : ℝ))) 1 ∧
      IsRegularWeight
        (cayleyWeight (Int.castAddHom (ZMod 2) ∘
          fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) (fun _ ↦ (1 / 2 : ℝ))) 1 ∧
      cayleyWeight (Int.castAddHom (ZMod 2) ∘
        fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) (fun _ ↦ (1 / 2 : ℝ))
        (0 : ZMod 2) 1 = 1 ∧
      IsCoveringWith
        (cayleyWeight (fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) (fun _ ↦ (1 / 2 : ℝ)))
        (cayleyWeight (Int.castAddHom (ZMod 2) ∘
          fun i : Fin 2 ↦ if i = 0 then (1 : ℤ) else -1) (fun _ ↦ (1 / 2 : ℝ)))
        (Int.castAddHom (ZMod 2)) (fun _ ↦ 1) := by
  let g : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else -1
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let π : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ by norm_num [α]
  have hsum : ∑ i : Fin 2, α i = 1 := by norm_num [α]
  have hσg : ∀ i : Fin 2, g (Equiv.swap 0 1 i) = -g i ∧ α (Equiv.swap 0 1 i) = α i := by
    intro i; fin_cases i <;> simp [g, α]
  have hσπ : ∀ i : Fin 2,
      (π ∘ g) (Equiv.swap 0 1 i) = -(π ∘ g) i ∧ α (Equiv.swap 0 1 i) = α i := by
    intro i
    refine ⟨?_, (hσg i).2⟩
    change π (g (Equiv.swap 0 1 i)) = -π (g i)
    rw [(hσg i).1, map_neg]
  have hr1 : IsRegularWeight (cayleyWeight g α) 1 := by
    simpa [hsum] using isRegularWeight_cayleyWeight_of_perm hα (Equiv.swap 0 1) hσg
  have hr2 : IsRegularWeight (cayleyWeight (π ∘ g) α) 1 := by
    simpa [hsum] using isRegularWeight_cayleyWeight_of_perm hα (Equiv.swap 0 1) hσπ
  have hw01 : cayleyWeight (π ∘ g) α (0 : ZMod 2) 1 = 1 := by
    have heq : (0 : ZMod 2) - 1 = 1 := by decide
    have h0 : (π ∘ g) 0 = 1 := by decide
    have h1 : (π ∘ g) 1 = 1 := by decide
    rw [cayleyWeight_apply, Fin.sum_univ_two, heq, h0, h1]
    norm_num [α]
  exact ⟨hr1, hr2, hw01,
    isCoveringWith_cayleyWeight_addMonoidHom g α π ZMod.intCast_surjective⟩

/-- Nontrivial negative witness on $\mathbb{Z}/3\mathbb{Z}$: an asymmetric single-generator Cayley
weight ($\iota = \mathrm{Fin}\,1$, $g(0) = 1$, $\alpha(0) = 1$) fails `IsSymmWeight`. -/
theorem not_isSymmWeight_cayleyWeight_zmod3 :
    ¬ IsSymmWeight (cayleyWeight (fun _ : Fin 1 ↦ (1 : ZMod 3)) (fun _ ↦ 1)) := by
  intro hw
  have h := hw.symm (1 : ZMod 3) 0
  rw [cayleyWeight_apply, cayleyWeight_apply] at h
  norm_num [show (1 : ZMod 3) - 0 = 1 by decide,
    show (0 : ZMod 3) - 1 ≠ 1 by decide] at h
  exact absurd h (by decide)

/-- Nontrivial character eigenvalue witness on $\mathbb{Z}/3\mathbb{Z}$: an explicit primitive
additive character $\chi : \mathbb{Z}/3\mathbb{Z} \to \mathbb{C}$ produces a nonzero
eigenfunction of the normalized Cayley Laplacian with nonzero eigenvalue $3 / 2$. -/
theorem exists_addChar_eigenvalue_normLaplacian_zmod3 :
    ∃ (g : Fin 2 → ZMod 3) (α : Fin 2 → ℝ) (hw : IsSymmWeight (cayleyWeight g α))
      (χ : AddChar (ZMod 3) ℂ),
      cayleyLpOfFun (fun x ↦ χ x) ≠ 0 ∧
        normLaplacian (cayleyWeight g α) hw (cayleyLpOfFun fun x ↦ χ x) =
          (3 / 2 : ℂ) • cayleyLpOfFun (fun x ↦ χ x) ∧
        (3 / 2 : ℂ) ≠ 0 := by
  let ζ : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hζ3 : ζ ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_three, ζ, Complex.mul_re, Complex.mul_im, Complex.one_re]
      ring_nf; linarith [hsq]
    · simp only [pow_three, ζ, Complex.mul_re, Complex.mul_im, Complex.one_im]
      ring_nf
      rw [show Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 by ring, hsq]
      ring
  have hpow : ∀ n : ℕ, ζ ^ n = ζ ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hζ3, one_pow, one_mul]
  let χ : AddChar (ZMod 3) ℂ :=
    { toFun := fun a ↦ ζ ^ a.val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by
        rw [ZMod.val_add, ← hpow (a.val + b.val), pow_add] }
  let g : Fin 2 → ZMod 3 := fun i ↦ if i = 0 then 1 else -1
  let α : Fin 2 → ℝ := fun _ ↦ 1
  have hα : ∀ i : Fin 2, 0 ≤ α i := fun _ ↦ zero_le_one
  have hσ : ∀ i : Fin 2, g (Equiv.swap 0 1 i) = -g i ∧ α (Equiv.swap 0 1 i) = α i := by
    intro i; fin_cases i <;> simp [g, α]
  have hw : IsSymmWeight (cayleyWeight g α) :=
    isSymmWeight_cayleyWeight_of_perm hα (Equiv.swap 0 1) hσ
  have hdeg : 0 < ∑ i : Fin 2, α i := by norm_num [α]
  have heig := normLaplacian_cayleyLpOfFun_addChar g α hw hdeg χ
  have hval : 1 - (∑ i : Fin 2, (α i : ℂ) * χ (g i)) / (∑ i : Fin 2, α i : ℂ) = 3 / 2 := by
    have hsum_num : ∑ i : Fin 2, (α i : ℂ) * χ (g i) = -1 := by
      rw [Fin.sum_univ_two]
      simp only [α, g, ite_true, Complex.ofReal_one, one_mul]
      change ζ ^ (1 : ZMod 3).val + ζ ^ (-1 : ZMod 3).val = -1
      have hv1 : (1 : ZMod 3).val = 1 := by decide
      have hv2 : (-1 : ZMod 3).val = 2 := by decide
      rw [hv1, hv2, pow_one, pow_two]
      apply Complex.ext
      · simp [ζ]
        ring_nf
        linarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      · simp [ζ]; ring
    have hsum_den : (∑ i : Fin 2, α i : ℂ) = 2 := by norm_num [Fin.sum_univ_two, α]
    rw [hsum_num, hsum_den]
    norm_num
  rw [hval] at heig
  refine ⟨g, α, hw, χ, cayleyLpOfFun_ne_zero_of_ne_zero (x := 0) (by simp), heig, by norm_num⟩

end Witnesses

end WeightedGraph
