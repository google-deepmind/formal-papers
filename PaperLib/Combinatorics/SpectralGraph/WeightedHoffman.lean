module

public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Hoffman Ratio Bound for Cross-Independent Vertex Sets

This module develops the general weighted Hoffman ratio bound for cross-independent vertex subsets
`S₁, S₂ : Finset V` of a finite simple graph `G` with respect to any real symmetric zero-diagonal
weighted adjacency matrix `W ∈ G.weightedAdjSet` (allowing negative off-diagonal edge weights)
having constant row sum `r`:

1. **Constant row sums, orthogonal polarization, and root-erase Rayleigh bridge**:
   `mulVec_one_eq_smul_iff_forall_sum_eq`, invariance of `1^⊥` under symmetric constant-row-sum
   matrices (`mulVec_dotProduct_one_eq_mul`, `mulVec_dotProduct_one_eq_zero`), the elementary
   bilinear polarization bound `abs_dotProduct_mulVec_le_of_dotProduct_one_eq_zero` on `1^⊥`, and
   the characteristic-polynomial root-erase Rayleigh bridges
   `abs_dotProduct_mulVec_le_of_roots_charpoly_erase` and
   `abs_dotProduct_mulVec_le_of_charpoly_roots_eq_cons`.
2. **Weighted Hoffman bounds for cross-independent vertex sets**:
   multiplicative (`0 ≤ r`) and ratio (`0 < r`) cross-independent bounds in Rayleigh-on-`1^⊥` form
   (`weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero`,
   `weighted_hoffman_cross_le_of_dotProduct_one_eq_zero`), characteristic-polynomial root-erase
   form (`weighted_hoffman_cross_mul_le_of_roots_charpoly_erase`,
   `weighted_hoffman_cross_le_of_roots_charpoly_erase`), and descending-modulus eigenvalue form
   when `θ 0 = r` (`weighted_hoffman_cross_le_of_antitone_abs_roots`).
3. **Single-set specializations, singleton non-degeneracy, and equality rigidity**:
   singleton non-degeneracy (`card_ge_two_and_rowSum_le_mul_of_weightedAdjSet`), single independent
   set corollaries (`weighted_hoffman_indep_le_of_dotProduct_one_eq_zero`,
   `weighted_hoffman_indep_le_of_roots_charpoly_erase`,
   `weighted_hoffman_indep_le_of_antitone_abs_roots`), and exact equality characterization together
   with weighted degree regularity (`weighted_hoffman_cross_eq_iff`,
   `sum_eq_ite_of_weighted_hoffman_cross_eq`).
4. **Sharpness and sign-indefinite counterexample witnesses**:
   exact attainment on `K₃` (`weighted_hoffman_sharp_top_fin_three`) and a concrete six-vertex
   sign-indefinite counterexample on `K₄ ⊔ K₂`
   (`exists_weightedAdjSet_mulVec_one_and_lt_sqrt_fin_six`) showing that `θ 0 = r` cannot be
   omitted even when `r > 0` and the largest-modulus eigenvalue `θ 0 > 0` is simple.

## Main declarations

* `SimpleGraph.mulVec_one_eq_smul_iff_forall_sum_eq`,
  `SimpleGraph.mulVec_dotProduct_one_eq_mul`,
  `SimpleGraph.mulVec_dotProduct_one_eq_zero`,
  `SimpleGraph.abs_dotProduct_mulVec_le_of_dotProduct_one_eq_zero`,
  `SimpleGraph.abs_dotProduct_mulVec_le_of_roots_charpoly_erase`,
  `SimpleGraph.abs_dotProduct_mulVec_le_of_charpoly_roots_eq_cons`.
* `SimpleGraph.weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero`,
  `SimpleGraph.weighted_hoffman_cross_le_of_dotProduct_one_eq_zero`,
  `SimpleGraph.weighted_hoffman_cross_mul_le_of_roots_charpoly_erase`,
  `SimpleGraph.weighted_hoffman_cross_le_of_roots_charpoly_erase`,
  `SimpleGraph.weighted_hoffman_cross_le_of_antitone_abs_roots`.
* `SimpleGraph.card_ge_two_and_rowSum_le_mul_of_weightedAdjSet`,
  `SimpleGraph.weighted_hoffman_indep_le_of_dotProduct_one_eq_zero`,
  `SimpleGraph.weighted_hoffman_indep_le_of_roots_charpoly_erase`,
  `SimpleGraph.weighted_hoffman_indep_le_of_antitone_abs_roots`,
  `SimpleGraph.weighted_hoffman_cross_eq_iff`,
  `SimpleGraph.sum_eq_ite_of_weighted_hoffman_cross_eq`.
* `SimpleGraph.weighted_hoffman_sharp_top_fin_three`,
  `SimpleGraph.exists_weightedAdjSet_mulVec_one_and_lt_sqrt_fin_six`.

## References

* Jiaqi Liao, Guiying Yan, *An Erdős-Ko-Rado result for some principal series representations*,
  arXiv:2604.01953 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Constant Row Sums, Orthogonal Polarization on `1^⊥`, and Root-Erase Bridge -/

section RowSumAndPolarization

variable {V : Type*} [Fintype V]

/-- A real matrix `W` on a finite vertex set `V` satisfies `W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)` if
and only if every row of `W` sums to `r`. -/
theorem mulVec_one_eq_smul_iff_forall_sum_eq {W : Matrix V V ℝ} {r : ℝ} :
    W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1) ↔ ∀ u : V, ∑ v : V, W u v = r := by
  simp [funext_iff, Matrix.mulVec, dotProduct]

/-- If `W` is real symmetric and `W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)`, then
`(W *ᵥ x) ⬝ᵥ (fun _ ↦ 1) = r * (x ⬝ᵥ fun _ ↦ 1)` for every `x : V → ℝ`. -/
theorem mulVec_dotProduct_one_eq_mul {W : Matrix V V ℝ} (hW : W.IsSymm) {r : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (x : V → ℝ) :
    (W *ᵥ x) ⬝ᵥ (fun _ ↦ 1) = r * (x ⬝ᵥ fun _ ↦ 1) := by
  calc (W *ᵥ x) ⬝ᵥ (fun _ ↦ 1)
      = (fun _ ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ x) := dotProduct_comm _ _
    _ = ((fun _ ↦ (1 : ℝ)) ᵥ* W) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
    _ = (W *ᵥ fun _ ↦ (1 : ℝ)) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose, hW.eq]
    _ = r * (x ⬝ᵥ fun _ ↦ 1) := by rw [hrow, smul_dotProduct, smul_eq_mul, dotProduct_comm]

/-- Any real symmetric matrix with constant row sum preserves the hyperplane orthogonal to the
all-ones vector. -/
theorem mulVec_dotProduct_one_eq_zero {W : Matrix V V ℝ} (hW : W.IsSymm) {r : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) {x : V → ℝ} (hx : (x ⬝ᵥ fun _ ↦ 1) = 0) :
    (W *ᵥ x) ⬝ᵥ (fun _ ↦ 1) = 0 := by
  rw [mulVec_dotProduct_one_eq_mul hW hrow, hx, mul_zero]

private lemma eq_zero_of_dotProduct_self_eq_zero {x : V → ℝ} (hx : x ⬝ᵥ x = 0) : x = 0 := by
  funext u
  have h0 : x u * x u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_self_nonneg (x v)).mp hx u (Finset.mem_univ u)
  exact mul_self_eq_zero.mp h0

private lemma dotProduct_mulVec_symm {W : Matrix V V ℝ} (hW : W.IsSymm) (x y : V → ℝ) :
    y ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ (W *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW.eq, dotProduct_comm]

/-- **Orthogonal bilinear polarization bound**: if a real symmetric matrix `W` satisfies
`|z ⬝ᵥ (W *ᵥ z)| ≤ M * (z ⬝ᵥ z)` for all `z` orthogonal to `fun _ ↦ 1`, then
`|x ⬝ᵥ (W *ᵥ y)| ≤ M * √((x ⬝ᵥ x) * (y ⬝ᵥ y))` for all `x, y` orthogonal to `fun _ ↦ 1`. -/
theorem abs_dotProduct_mulVec_le_of_dotProduct_one_eq_zero {W : Matrix V V ℝ} (hW : W.IsSymm)
    {M : ℝ} (hRay : ∀ z : V → ℝ, (z ⬝ᵥ fun _ ↦ 1) = 0 → |z ⬝ᵥ (W *ᵥ z)| ≤ M * (z ⬝ᵥ z))
    {x y : V → ℝ} (hx : (x ⬝ᵥ fun _ ↦ 1) = 0) (hy : (y ⬝ᵥ fun _ ↦ 1) = 0) :
    |x ⬝ᵥ (W *ᵥ y)| ≤ M * Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (x u)
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (y u)
  rcases hxx.eq_or_lt with hx0 | hx_pos
  · rw [eq_zero_of_dotProduct_self_eq_zero hx0.symm]; simp
  · rcases hyy.eq_or_lt with hy0 | hy_pos
    · rw [eq_zero_of_dotProduct_self_eq_zero hy0.symm]; simp
    · let s : ℝ := Real.sqrt (x ⬝ᵥ x)
      let t : ℝ := Real.sqrt (y ⬝ᵥ y)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hy_pos
      let zP : V → ℝ := t • x + s • y
      let zM : V → ℝ := t • x - s • y
      have hzP : (zP ⬝ᵥ fun _ ↦ 1) = 0 := by
        simp [zP, add_dotProduct, smul_dotProduct, hx, hy]
      have hzM : (zM ⬝ᵥ fun _ ↦ 1) = 0 := by
        simp [zM, sub_dotProduct, smul_dotProduct, hx, hy]
      have hpol : 4 * s * t * (x ⬝ᵥ (W *ᵥ y)) = zP ⬝ᵥ (W *ᵥ zP) - zM ⬝ᵥ (W *ᵥ zM) := by
        simp only [zP, zM, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
          add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm hW x y]
        ring
      have hpar : zP ⬝ᵥ zP + zM ⬝ᵥ zM = 4 * s ^ 2 * t ^ 2 := by
        have hs2 : s ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hxx
        have ht2 : t ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy
        simp only [zP, zM, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm y x, ← hs2, ← ht2]
        ring
      have h4pos : 0 < 4 * s * t := by positivity
      have habs : 4 * s * t * |x ⬝ᵥ (W *ᵥ y)| ≤ 4 * s * t * (M * (s * t)) := by
        calc 4 * s * t * |x ⬝ᵥ (W *ᵥ y)|
            = |4 * s * t * (x ⬝ᵥ (W *ᵥ y))| := by rw [abs_mul, abs_of_pos h4pos]
          _ = |zP ⬝ᵥ (W *ᵥ zP) - zM ⬝ᵥ (W *ᵥ zM)| := by rw [hpol]
          _ ≤ |zP ⬝ᵥ (W *ᵥ zP)| + |zM ⬝ᵥ (W *ᵥ zM)| := abs_sub _ _
          _ ≤ M * (zP ⬝ᵥ zP) + M * (zM ⬝ᵥ zM) := add_le_add (hRay zP hzP) (hRay zM hzM)
          _ = M * (zP ⬝ᵥ zP + zM ⬝ᵥ zM) := (mul_add _ _ _).symm
          _ = 4 * s * t * (M * (s * t)) := by rw [hpar]; ring
      have hle := le_of_mul_le_mul_left habs h4pos
      rwa [show s * t = Real.sqrt ((x ⬝ᵥ x) * (y ⬝ᵥ y)) from (Real.sqrt_mul hxx _).symm] at hle

end RowSumAndPolarization

section RootEraseRayleigh

private lemma toEuclideanLin_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) :
    (Matrix.toEuclideanLin W).charpoly = W.charpoly := by
  let b := (EuclideanSpace.basisFun V ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (Matrix.toEuclideanLin W) = W := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [← LinearMap.charpoly_toMatrix (Matrix.toEuclideanLin W) b, hmat]

private lemma charpoly_smul_id_of_finrank_eq_one {U : Type*} [AddCommGroup U] [Module ℝ U]
    [Module.Free ℝ U] [Module.Finite ℝ U] (hfin : Module.finrank ℝ U = 1) (r : ℝ) :
    (r • (LinearMap.id : U →ₗ[ℝ] U)).charpoly = Polynomial.X - Polynomial.C r := by
  classical
  let b := Module.Free.chooseBasis ℝ U
  have hmat : LinearMap.toMatrix b b (r • (LinearMap.id : U →ₗ[ℝ] U)) =
      Matrix.diagonal (fun _ ↦ r) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, LinearMap.toMatrix_apply]
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℝ U) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hfin]
  rw [← LinearMap.charpoly_toMatrix _ b, hmat, Matrix.charpoly_diagonal]
  simp [hcard]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Characteristic-polynomial root-erase Rayleigh bound**: if `W` is real symmetric on a nonempty
finite type `V` with `W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)` and `|μ| ≤ M` for every root
`μ ∈ W.charpoly.roots.erase r`, then `|y ⬝ᵥ (W *ᵥ y)| ≤ M * (y ⬝ᵥ y)` for every `y : V → ℝ`
orthogonal to `fun _ ↦ 1`. -/
theorem abs_dotProduct_mulVec_le_of_roots_charpoly_erase {W : Matrix V V ℝ} (hW : W.IsSymm)
    {r M : ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1))
    (hroots : ∀ μ ∈ W.charpoly.roots.erase r, |μ| ≤ M) {y : V → ℝ}
    (hy : (y ⬝ᵥ fun _ ↦ 1) = 0) :
    |y ⬝ᵥ (W *ᵥ y)| ≤ M * (y ⬝ᵥ y) := by
  set T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin W
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hW.isHermitian
  let oneE : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hone_ne : oneE ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro h0
    have hv := congr_fun (congrArg WithLp.ofLp h0) v₀
    norm_num [oneE] at hv
  have hTone : T oneE = r • oneE :=
    WithLp.ofLp_injective 2 (by
      simpa [T, oneE, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hrow)
  let U : Submodule ℝ (EuclideanSpace ℝ V) := ℝ ∙ oneE
  let K : Submodule ℝ (EuclideanSpace ℝ V) := Uᗮ
  have hU_inv : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, hTone, smul_smul]
    exact Submodule.smul_mem U _ (Submodule.mem_span_singleton_self oneE)
  have hK_inv : ∀ z ∈ K, T z ∈ K := by
    intro z hz u hu
    rw [← hT u z]
    exact hz (T u) (hU_inv u hu)
  let TU : Module.End ℝ U := T.restrict hU_inv
  let TK : Module.End ℝ K := T.restrict hK_inv
  have hTU_eq : TU = r • LinearMap.id := by
    ext ⟨u, hu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [TU, hTone, smul_smul, mul_comm]
  have hcompl : IsCompl U K := Submodule.isCompl_orthogonal U
  let e : (U × K) ≃ₗ[ℝ] EuclideanSpace ℝ V := Submodule.prodEquivOfIsCompl U K hcompl
  have he_conj : e.conj (TU.prodMap TK) = T :=
    LinearMap.ext fun x ↦ by
      obtain ⟨⟨u, z⟩, rfl⟩ := e.surjective x
      simp [e, TU, TK, LinearEquiv.conj_apply]
  have hchar : W.charpoly = (Polynomial.X - Polynomial.C r) * TK.charpoly := by
    rw [← toEuclideanLin_charpoly_eq W, show (Matrix.toEuclideanLin W).charpoly = T.charpoly from
      rfl, ← he_conj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, hTU_eq,
      charpoly_smul_id_of_finrank_eq_one (finrank_span_singleton hone_ne) r]
  have hTK_roots : TK.charpoly.roots = W.charpoly.roots.erase r := by
    have hmul : W.charpoly.roots = r ::ₘ TK.charpoly.roots := by
      rw [hchar, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (LinearMap.charpoly_monic TK).ne_zero),
        Polynomial.roots_X_sub_C, Multiset.singleton_add]
    rw [hmul, Multiset.erase_cons_head]
  have hTK_symm : TK.IsSymmetric := hT.restrict_invariant hK_inv
  let bK := hTK_symm.eigenvectorBasis rfl
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hyK : yE ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, PiLp.inner_apply]
    simpa [oneE, yE, dotProduct] using hy
  let yK : K := ⟨yE, hyK⟩
  have hquad : y ⬝ᵥ (W *ᵥ y) =
      ∑ i : Fin (Module.finrank ℝ K), hTK_symm.eigenvalues rfl i * ‖bK.repr yK i‖ ^ 2 := by
    have h1 : RCLike.re ⟪TK yK, yK⟫_ℝ = y ⬝ᵥ (W *ᵥ y) := by
      rw [Submodule.coe_inner]
      simp [TK, T, yK, yE, PiLp.inner_apply, dotProduct]
    exact h1.symm.trans (hTK_symm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl yK)
  have hnorm : ∑ i : Fin (Module.finrank ℝ K), ‖bK.repr yK i‖ ^ 2 = y ⬝ᵥ y := by
    have hb := bK.sum_sq_norm_inner_right yK
    simp only [← bK.repr_apply_apply] at hb
    change (∑ i : Fin (Module.finrank ℝ K), ‖bK.repr yK i‖ ^ 2) = ‖yE‖ ^ 2 at hb
    rw [hb, PiLp.norm_sq_eq_of_L2]
    simp [yE, dotProduct, Real.norm_eq_abs, sq]
  have heig_le : ∀ i : Fin (Module.finrank ℝ K), |hTK_symm.eigenvalues rfl i| ≤ M := fun i ↦ by
    apply hroots
    rw [← hTK_roots, hTK_symm.roots_charpoly_eq_eigenvalues rfl]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [hquad, ← hnorm, Finset.mul_sum]
  calc |∑ i : Fin (Module.finrank ℝ K), hTK_symm.eigenvalues rfl i * ‖bK.repr yK i‖ ^ 2|
      ≤ ∑ i : Fin (Module.finrank ℝ K), |hTK_symm.eigenvalues rfl i * ‖bK.repr yK i‖ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (Module.finrank ℝ K), |hTK_symm.eigenvalues rfl i| * ‖bK.repr yK i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [abs_mul, abs_pow, abs_norm]
    _ ≤ ∑ i : Fin (Module.finrank ℝ K), M * ‖bK.repr yK i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_le i) (sq_nonneg _)

/-- Specialization of `abs_dotProduct_mulVec_le_of_roots_charpoly_erase` when `W.charpoly.roots`
decomposes explicitly as `r ::ₘ s` (e.g. separating the trivial representation from the nontrivial
representations in a normal Cayley graph). -/
theorem abs_dotProduct_mulVec_le_of_charpoly_roots_eq_cons {W : Matrix V V ℝ} (hW : W.IsSymm)
    {r M : ℝ} {s : Multiset ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1))
    (hs : W.charpoly.roots = r ::ₘ s) (hbound : ∀ μ ∈ s, |μ| ≤ M) {y : V → ℝ}
    (hy : (y ⬝ᵥ fun _ ↦ 1) = 0) :
    |y ⬝ᵥ (W *ᵥ y)| ≤ M * (y ⬝ᵥ y) :=
  abs_dotProduct_mulVec_le_of_roots_charpoly_erase hW hrow
    (by rwa [hs, Multiset.erase_cons_head]) hy

end RootEraseRayleigh

/-! ### 2. Weighted Hoffman Ratio Bounds for Cross-Independent Vertex Sets -/

section CrossWeightedHoffmanRayleigh

private lemma sqrt_sub_mul_sub_le_sub_sqrt {n p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpn : p ≤ n) (hqn : q ≤ n) :
    Real.sqrt ((n - p) * (n - q)) ≤ n - Real.sqrt (p * q) := by
  have hn : 0 ≤ n := hp.trans hpn
  have hsqrt_le : Real.sqrt (p * q) ≤ n := by
    rw [← Real.sqrt_sq hn]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hsqrt_le, ?_⟩
  have hdiff : (n - Real.sqrt (p * q)) ^ 2 - (n - p) * (n - q) =
      n * (Real.sqrt p - Real.sqrt q) ^ 2 := by
    have h1 : (Real.sqrt (p * q)) ^ 2 = p * q := Real.sq_sqrt (mul_nonneg hp hq)
    have h2 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp
    have h3 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq
    have h4 : Real.sqrt p * Real.sqrt q = Real.sqrt (p * q) := (Real.sqrt_mul hp q).symm
    nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q)]
  nlinarith [sq_nonneg (Real.sqrt p - Real.sqrt q)]

section CenteredIndHelpers

private lemma sum_ite_mem_eq_card {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (∑ u : V, if u ∈ S then (1 : ℝ) else 0) = S.card := by
  simp

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

private noncomputable def centeredIndVec (S : Finset V) (u : V) : ℝ :=
  (if u ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V

private lemma centeredIndVec_dotProduct_one (S : Finset V) :
    (centeredIndVec S ⬝ᵥ fun _ ↦ 1) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredIndVec, dotProduct, mul_one, Finset.sum_sub_distrib, sum_ite_mem_eq_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn, sub_self]

private lemma centeredIndVec_dotProduct_self (S : Finset V) :
    centeredIndVec S ⬝ᵥ centeredIndVec S =
      (S.card : ℝ) * ((Fintype.card V : ℝ) - S.card) / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsq : ∀ u : V, (if u ∈ S then (1 : ℝ) else 0) * (if u ∈ S then (1 : ℝ) else 0) =
      if u ∈ S then (1 : ℝ) else 0 := fun u ↦ by split_ifs <;> ring
  have hexp : centeredIndVec S ⬝ᵥ centeredIndVec S =
      (∑ u : V, if u ∈ S then (1 : ℝ) else 0) -
        2 * ((S.card : ℝ) / Fintype.card V) * (∑ u : V, if u ∈ S then (1 : ℝ) else 0) +
        (Fintype.card V : ℝ) * ((S.card : ℝ) / Fintype.card V) ^ 2 := by
    simp only [centeredIndVec, dotProduct]
    have hterm : ∀ u : V,
        ((if u ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V) *
          ((if u ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / Fintype.card V) =
        (if u ∈ S then (1 : ℝ) else 0) -
          2 * ((S.card : ℝ) / Fintype.card V) * (if u ∈ S then (1 : ℝ) else 0) +
          ((S.card : ℝ) / Fintype.card V) ^ 2 := fun u ↦ by
      linear_combination hsq u
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, sum_ite_mem_eq_card]
  field_simp [hn]
  ring

private lemma centeredIndVec_dotProduct_mulVec_of_cross {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r : ℝ} (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    centeredIndVec S₁ ⬝ᵥ (W *ᵥ centeredIndVec S₂) =
      -(r * (S₁.card : ℝ) * S₂.card / Fintype.card V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ind₁ : V → ℝ := fun u ↦ if u ∈ S₁ then 1 else 0
  let ind₂ : V → ℝ := fun v ↦ if v ∈ S₂ then 1 else 0
  have hind_zero : ind₁ ⬝ᵥ (W *ᵥ ind₂) = 0 := by
    simp only [ind₁, ind₂, dotProduct, Matrix.mulVec]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u ∈ S₁
    · simp only [hu, ↓reduceIte, one_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv : v ∈ S₂
      · simp only [hv, ↓reduceIte, mul_one]
        by_cases huv : u = v
        · exact huv ▸ hW.2.1 u
        · exact hW.2.2 u v huv (hcross u hu v hv)
      · simp [hv]
    · simp [hu]
  have h1_def :
      centeredIndVec S₁ = ind₁ - ((S₁.card : ℝ) / Fintype.card V) • fun _ : V ↦ (1 : ℝ) := by
    ext u; simp [centeredIndVec, ind₁]
  have h2_def :
      centeredIndVec S₂ = ind₂ - ((S₂.card : ℝ) / Fintype.card V) • fun _ : V ↦ (1 : ℝ) := by
    ext u; simp [centeredIndVec, ind₂]
  have hind₁_one : (ind₁ ⬝ᵥ fun _ : V ↦ (1 : ℝ)) = S₁.card := by
    simp [ind₁, dotProduct]
  have hone_ind₂ : ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (W *ᵥ ind₂)) = r * S₂.card := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW.1.eq, hrow, smul_dotProduct,
      smul_eq_mul]
    simp [ind₂, dotProduct]
  have hone_one : ((fun _ : V ↦ (1 : ℝ)) ⬝ᵥ fun _ : V ↦ (1 : ℝ)) = Fintype.card V := by
    simp [dotProduct]
  rw [h1_def, h2_def, Matrix.mulVec_sub, Matrix.mulVec_smul, hrow, smul_smul, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hind_zero, hind₁_one,
    hone_ind₂, hone_one]
  field_simp [hn]
  ring

end CenteredIndHelpers

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Weighted Hoffman multiplicative bound for cross-independent sets (Rayleigh form)**:
for `W ∈ G.weightedAdjSet` with `W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)`, `0 ≤ r`, `0 ≤ M`, and
`|x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x)` on `1^⊥`, any cross-independent `S₁, S₂ : Finset V` satisfy
`(r + M) * √(|S₁| * |S₂|) ≤ M * |V|`. -/
theorem weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    (r + M) * Real.sqrt ((S₁.card : ℝ) * S₂.card) ≤ M * Fintype.card V := by
  classical
  let n : ℝ := Fintype.card V
  let p : ℝ := S₁.card
  let q : ℝ := S₂.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hp_nn : 0 ≤ p := Nat.cast_nonneg _
  have hq_nn : 0 ≤ q := Nat.cast_nonneg _
  have hpn : p ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S₁)
  have hqn : q ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S₂)
  rcases (mul_nonneg hp_nn hq_nn).eq_or_lt with hpq0 | hpq_pos
  · rw [← hpq0, Real.sqrt_zero, mul_zero]
    exact mul_nonneg hM hn_pos.le
  · have hpol := abs_dotProduct_mulVec_le_of_dotProduct_one_eq_zero hW.1 hRay
      (centeredIndVec_dotProduct_one S₁) (centeredIndVec_dotProduct_one S₂)
    rw [centeredIndVec_dotProduct_mulVec_of_cross hW hrow hcross, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hr hp_nn) hq_nn) hn_pos.le),
      centeredIndVec_dotProduct_self, centeredIndVec_dotProduct_self] at hpol
    have hprod_eq : (p * (n - p) / n) * (q * (n - q) / n) =
        ((p * q) * ((n - p) * (n - q))) / n ^ 2 := by ring
    rw [hprod_eq, Real.sqrt_div (mul_nonneg (mul_nonneg hp_nn hq_nn)
      (mul_nonneg (sub_nonneg.mpr hpn) (sub_nonneg.mpr hqn))), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul (mul_nonneg hp_nn hq_nn)] at hpol
    have hmul_n : r * (p * q) ≤ M * Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) := by
      have h1 := mul_le_mul_of_nonneg_right hpol hn_pos.le
      have hcancel : r * p * q / n * n = r * (p * q) := by field_simp [hn_pos.ne']
      have hcancel2 : M * (Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) / n) * n =
          M * Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) := by field_simp [hn_pos.ne']
      linarith
    have hamgm : M * Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) ≤
        M * Real.sqrt (p * q) * (n - Real.sqrt (p * q)) :=
      mul_le_mul_of_nonneg_left (sqrt_sub_mul_sub_le_sub_sqrt hp_nn hq_nn hpn hqn)
        (mul_nonneg hM (Real.sqrt_nonneg _))
    have hchain : Real.sqrt (p * q) * (r * Real.sqrt (p * q)) ≤
        Real.sqrt (p * q) * (M * (n - Real.sqrt (p * q))) := by
      have hsq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q := Real.mul_self_sqrt hpq_pos.le
      nlinarith [hmul_n.trans hamgm]
    have hdiv := le_of_mul_le_mul_left hchain (Real.sqrt_pos.mpr hpq_pos)
    linarith

/-- **Weighted Hoffman ratio bound for cross-independent sets (Rayleigh form)**:
for `W ∈ G.weightedAdjSet` with positive constant row sum `r > 0`, `0 ≤ M`, and
`|x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x)` on `1^⊥`, any cross-independent `S₁, S₂ : Finset V` satisfy
`√((|S₁| / |V|) * (|S₂| / |V|)) ≤ M / (r + M)`. -/
theorem weighted_hoffman_cross_le_of_dotProduct_one_eq_zero {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) ≤
      M / (r + M) := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrM : 0 < r + M := add_pos_of_pos_of_nonneg hr hM
  have hsqrt : Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) =
      Real.sqrt ((S₁.card : ℝ) * S₂.card) / Fintype.card V := by
    rw [div_mul_div_comm, ← sq,
      Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), Real.sqrt_sq hn.le]
  rw [hsqrt, div_le_div_iff₀ hn hrM, mul_comm _ (r + M)]
  exact weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero hW hrow hr.le hM hRay hcross

end CrossWeightedHoffmanRayleigh

section CrossWeightedHoffmanCharpoly

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Weighted Hoffman multiplicative bound (characteristic-polynomial root-erase form)**:
if `0 ≤ r`, `0 ≤ M`, and `|μ| ≤ M` for every `μ ∈ W.charpoly.roots.erase r`, then any
cross-independent `S₁, S₂ : Finset V` satisfy `(r + M) * √(|S₁| * |S₂|) ≤ M * |V|`. -/
theorem weighted_hoffman_cross_mul_le_of_roots_charpoly_erase {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hroots : ∀ μ ∈ W.charpoly.roots.erase r, |μ| ≤ M)
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    (r + M) * Real.sqrt ((S₁.card : ℝ) * S₂.card) ≤ M * Fintype.card V :=
  weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero hW hrow hr hM
    (fun _ hx ↦ abs_dotProduct_mulVec_le_of_roots_charpoly_erase hW.1 hrow hroots hx) hcross

/-- **Weighted Hoffman ratio bound (characteristic-polynomial root-erase form)**:
if `0 < r`, `0 ≤ M`, and `|μ| ≤ M` for every `μ ∈ W.charpoly.roots.erase r`, then any
cross-independent `S₁, S₂ : Finset V` satisfy `√((|S₁| / |V|) * (|S₂| / |V|)) ≤ M / (r + M)`. -/
theorem weighted_hoffman_cross_le_of_roots_charpoly_erase {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hroots : ∀ μ ∈ W.charpoly.roots.erase r, |μ| ≤ M)
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) ≤
      M / (r + M) :=
  weighted_hoffman_cross_le_of_dotProduct_one_eq_zero hW hrow hr hM
    (fun _ hx ↦ abs_dotProduct_mulVec_le_of_roots_charpoly_erase hW.1 hrow hroots hx) hcross

end CrossWeightedHoffmanCharpoly

section AntitoneAbsRoots

private lemma abs_le_of_mem_roots_erase_of_antitone_abs {n : ℕ} [NeZero n] {θ : Fin n → ℝ}
    {s : Multiset ℝ} {r : ℝ} (hcard : 2 ≤ n) (hθ_roots : (List.ofFn θ : Multiset ℝ) = s)
    (hθ_anti : ∀ i j : Fin n, i ≤ j → |θ j| ≤ |θ i|) (hθ0 : θ 0 = r) :
    ∀ μ ∈ s.erase r, |μ| ≤ |θ 1| := by
  have huniv : Finset.univ.val = (0 : Fin n) ::ₘ (Finset.univ.erase (0 : Fin n)).val := by
    rw [Finset.erase_val]
    exact (Multiset.cons_erase (Finset.mem_univ (0 : Fin n))).symm
  have hs_eq : s = r ::ₘ Multiset.map θ (Finset.univ.erase (0 : Fin n)).val := by
    rw [← hθ_roots, ← Fin.univ_val_map, huniv, Multiset.map_cons, hθ0]
  rw [hs_eq, Multiset.erase_cons_head]
  intro μ hμ
  obtain ⟨j, hj_mem, rfl⟩ := Multiset.mem_map.mp hμ
  have hj_ne : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_def.mpr hj_mem)).1
  have h0_val : (0 : Fin n).val = 0 := Fin.val_zero n
  have h1_val : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hcard)
  have hj_ge : (1 : Fin n) ≤ j := by
    rw [Fin.le_iff_val_le_val, h1_val]
    have hj_pos : 0 < j.val :=
      Nat.pos_of_ne_zero fun hv ↦ hj_ne (Fin.ext (hv.trans h0_val.symm))
    omega
  exact hθ_anti 1 j hj_ge

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Weighted Hoffman ratio bound (descending-modulus eigenvalue form)**:
if `2 ≤ Fintype.card V`, `θ : Fin (Fintype.card V) → ℝ` enumerates `W.charpoly.roots` in
descending order of absolute value (`∀ i j, i ≤ j → |θ j| ≤ |θ i|`), and `θ 0 = r` for the
positive constant row sum `r > 0` of `W ∈ G.weightedAdjSet`, then any cross-independent
`S₁, S₂ : Finset V` satisfy `√((|S₁| / |V|) * (|S₂| / |V|)) ≤ |θ 1| / (θ 0 + |θ 1|)`. -/
theorem weighted_hoffman_cross_le_of_antitone_abs_roots {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) (hcard : 2 ≤ Fintype.card V)
    {θ : Fin (Fintype.card V) → ℝ} (hθ_roots : (List.ofFn θ : Multiset ℝ) = W.charpoly.roots)
    (hθ_anti : ∀ i j : Fin (Fintype.card V), i ≤ j → |θ j| ≤ |θ i|) {r : ℝ}
    (hθ0 : θ 0 = r) (hr : 0 < r) (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) ≤
      |θ 1| / (θ 0 + |θ 1|) := by
  rw [hθ0]
  exact weighted_hoffman_cross_le_of_roots_charpoly_erase hW hrow hr (abs_nonneg _)
    (abs_le_of_mem_roots_erase_of_antitone_abs hcard hθ_roots hθ_anti hθ0) hcross

end AntitoneAbsRoots

/-! ### 3. Single-Set Corollaries, Non-Degeneracy, and Equality Rigidity -/

section SingleSetAndEqualityRayleigh

private lemma forall_not_adj_of_isIndepSet {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  intro u hu v hv
  by_cases huv : u = v
  · exact huv ▸ G.loopless.irrefl u
  · exact hS hu hv huv

private lemma mulVec_eq_zero_of_psd_on_perp_one {V : Type*} [Fintype V] {B : Matrix V V ℝ}
    (hB : B.IsSymm)
    (hinv : ∀ z : V → ℝ, (z ⬝ᵥ fun _ ↦ 1) = 0 → (B *ᵥ z) ⬝ᵥ (fun _ ↦ 1) = 0)
    (hpsd : ∀ u : V → ℝ, (u ⬝ᵥ fun _ ↦ 1) = 0 → 0 ≤ u ⬝ᵥ (B *ᵥ u))
    {z : V → ℝ} (hz : (z ⬝ᵥ fun _ ↦ 1) = 0) (hz0 : z ⬝ᵥ (B *ᵥ z) = 0) :
    B *ᵥ z = 0 := by
  let w : V → ℝ := B *ᵥ z
  have hw_orth : (w ⬝ᵥ fun _ ↦ 1) = 0 := hinv z hz
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (B *ᵥ w)) := fun t ↦ by
    have hzt : ((z + t • w) ⬝ᵥ fun _ ↦ 1) = 0 := by
      simp [add_dotProduct, smul_dotProduct, hz, hw_orth]
    have hnn := hpsd (z + t • w) hzt
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_symm hB z w, hz0] at hnn
    have hzw : z ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ w := by
      simpa [w] using (dotProduct_mulVec_symm hB z w).symm
    have hident : 0 + t * (z ⬝ᵥ (B *ᵥ w)) + t * (z ⬝ᵥ (B *ᵥ w) + t * (w ⬝ᵥ (B *ᵥ w))) =
        2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (B *ᵥ w)) := by
      rw [hzw]; ring
    rwa [hident] at hnn
  have hwBw_nn : 0 ≤ w ⬝ᵥ (B *ᵥ w) := hpsd w hw_orth
  have hww_eq : w ⬝ᵥ w = 0 := by
    rcases hwBw_nn.eq_or_lt with hc0 | hc_pos
    · have hww_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (w u)
      have hneg1 := hquad (-1)
      rw [← hc0] at hneg1
      linarith
    · have ht := hquad (-(w ⬝ᵥ w) / (w ⬝ᵥ (B *ᵥ w)))
      have hsimpl : 2 * (-(w ⬝ᵥ w) / (w ⬝ᵥ (B *ᵥ w))) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / (w ⬝ᵥ (B *ᵥ w))) ^ 2 * (w ⬝ᵥ (B *ᵥ w)) =
          -((w ⬝ᵥ w) ^ 2 / (w ⬝ᵥ (B *ᵥ w))) := by
        field_simp [hc_pos.ne']
        ring
      rw [hsimpl] at ht
      have hsq_le : (w ⬝ᵥ w) ^ 2 ≤ 0 := by
        have hdiv_le : (w ⬝ᵥ w) ^ 2 / (w ⬝ᵥ (B *ᵥ w)) ≤ 0 := by linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg hdiv_le hc_pos.le
        rwa [div_mul_cancel₀ _ hc_pos.ne'] at hmul
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  exact eq_zero_of_dotProduct_self_eq_zero hww_eq

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Singleton non-degeneracy for positive-row-sum weighted adjacency matrices**:
if `W ∈ G.weightedAdjSet` has constant row sum `r > 0` and `|x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x)` on
`1^⊥` with `0 ≤ M`, then `2 ≤ Fintype.card V`, `0 < M`, `r ≤ M * (Fintype.card V - 1)`, and
`1 / Fintype.card V ≤ M / (r + M)`. -/
theorem card_ge_two_and_rowSum_le_mul_of_weightedAdjSet {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x)) :
    2 ≤ Fintype.card V ∧ 0 < M ∧ r ≤ M * ((Fintype.card V : ℝ) - 1) ∧
      (Fintype.card V : ℝ)⁻¹ ≤ M / (r + M) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hcross : ∀ u ∈ ({u₀} : Finset V), ∀ v ∈ ({u₀} : Finset V), ¬ G.Adj u v := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact G.loopless.irrefl u₀
  have h1 := weighted_hoffman_cross_mul_le_of_dotProduct_one_eq_zero hW hrow hr.le hM hRay hcross
  simp only [Finset.card_singleton, Nat.cast_one, mul_one, Real.sqrt_one] at h1
  have hr_le : r ≤ M * ((Fintype.card V : ℝ) - 1) := by linarith
  have hcard2 : 2 ≤ Fintype.card V := by
    by_contra hlt
    have hn1 : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    rw [hn1, Nat.cast_one, sub_self, mul_zero] at hr_le
    linarith
  have hM_pos : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM
    rw [hMeq, zero_mul] at hr_le
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hrM_pos : 0 < r + M := add_pos hr hM_pos
  have hinv : (Fintype.card V : ℝ)⁻¹ ≤ M / (r + M) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hn_pos hrM_pos, one_mul]
    exact h1
  exact ⟨hcard2, hM_pos, hr_le, hinv⟩

/-- **Single-set weighted Hoffman bound (Rayleigh form)**: every independent set `S : Finset V`
of `G` satisfies `|S| / |V| ≤ M / (r + M)`. -/
theorem weighted_hoffman_indep_le_of_dotProduct_one_eq_zero {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x))
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) / Fintype.card V ≤ M / (r + M) := by
  have h := weighted_hoffman_cross_le_of_dotProduct_one_eq_zero hW hrow hr hM hRay
    (forall_not_adj_of_isIndepSet hS)
  rwa [Real.sqrt_mul_self (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at h

/-- **Equality characterization in the cross-independent weighted Hoffman bound**:
under `0 < r` and `0 ≤ M`, equality `√((|S₁| / |V|) * (|S₂| / |V|)) = M / (r + M)` holds if and
only if `S₁.card = S₂.card` and `(S₁.card : ℝ) / Fintype.card V = M / (r + M)`. -/
theorem weighted_hoffman_cross_eq_iff {G : SimpleGraph V} {W : Matrix V V ℝ}
    (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) =
        M / (r + M) ↔
      S₁.card = S₂.card ∧ (S₁.card : ℝ) / Fintype.card V = M / (r + M) := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨hcard_eq, hval⟩ ↦ ?_⟩
  · obtain ⟨_, hM_pos, _, _⟩ :=
      card_ge_two_and_rowSum_le_mul_of_weightedAdjSet hW hrow hr hM hRay
    let n : ℝ := Fintype.card V
    let p : ℝ := S₁.card
    let q : ℝ := S₂.card
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hrM_pos : 0 < r + M := add_pos hr hM_pos
    have hp_nn : 0 ≤ p := Nat.cast_nonneg _
    have hq_nn : 0 ≤ q := Nat.cast_nonneg _
    have hpn : p ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S₁)
    have hqn : q ≤ n := Nat.cast_le.mpr (Finset.card_le_univ S₂)
    have hsqrt_div : Real.sqrt ((p / n) * (q / n)) = Real.sqrt (p * q) / n := by
      rw [div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg hp_nn hq_nn), Real.sqrt_sq hn_pos.le]
    have hmul_eq : (r + M) * Real.sqrt (p * q) = M * n := by
      have h1 : Real.sqrt (p * q) / n = M / (r + M) := hsqrt_div.symm.trans heq
      rw [div_eq_div_iff hn_pos.ne' hrM_pos.ne'] at h1
      linarith
    have hsqrt_pos : 0 < Real.sqrt (p * q) := by
      by_contra hnp
      have h0 : Real.sqrt (p * q) = 0 := le_antisymm (not_lt.mp hnp) (Real.sqrt_nonneg _)
      rw [h0, mul_zero] at hmul_eq
      linarith [mul_pos hM_pos hn_pos]
    have hpq_pos : 0 < p * q := by
      by_contra hnp
      have h0 : p * q = 0 := le_antisymm (not_lt.mp hnp) (mul_nonneg hp_nn hq_nn)
      rw [h0, Real.sqrt_zero] at hsqrt_pos
      exact lt_irrefl 0 hsqrt_pos
    have hpol := abs_dotProduct_mulVec_le_of_dotProduct_one_eq_zero hW.1 hRay
      (centeredIndVec_dotProduct_one S₁) (centeredIndVec_dotProduct_one S₂)
    rw [centeredIndVec_dotProduct_mulVec_of_cross hW hrow hcross, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hr.le hp_nn) hq_nn) hn_pos.le),
      centeredIndVec_dotProduct_self, centeredIndVec_dotProduct_self] at hpol
    have hprod_eq : (p * (n - p) / n) * (q * (n - q) / n) =
        ((p * q) * ((n - p) * (n - q))) / n ^ 2 := by ring
    rw [hprod_eq, Real.sqrt_div (mul_nonneg hpq_pos.le
      (mul_nonneg (sub_nonneg.mpr hpn) (sub_nonneg.mpr hqn))), Real.sqrt_sq hn_pos.le,
      Real.sqrt_mul hpq_pos.le] at hpol
    have hmul_n : r * (p * q) ≤ M * Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) := by
      have h1 := mul_le_mul_of_nonneg_right hpol hn_pos.le
      have hcancel : r * p * q / n * n = r * (p * q) := by field_simp [hn_pos.ne']
      have hcancel2 : M * (Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) / n) * n =
          M * Real.sqrt (p * q) * Real.sqrt ((n - p) * (n - q)) := by field_simp [hn_pos.ne']
      linarith
    have hamgm : Real.sqrt ((n - p) * (n - q)) ≤ n - Real.sqrt (p * q) :=
      sqrt_sub_mul_sub_le_sub_sqrt hp_nn hq_nn hpn hqn
    have hrhs_eq : M * Real.sqrt (p * q) * (n - Real.sqrt (p * q)) = r * (p * q) := by
      have hsq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q := Real.mul_self_sqrt hpq_pos.le
      nlinarith [hmul_eq]
    have hMsqrt_pos : 0 < M * Real.sqrt (p * q) := mul_pos hM_pos hsqrt_pos
    have hamgm_eq : Real.sqrt ((n - p) * (n - q)) = n - Real.sqrt (p * q) :=
      le_antisymm hamgm (le_of_mul_le_mul_left (hrhs_eq ▸ hmul_n) hMsqrt_pos)
    have hsq_both := congrArg (· ^ 2) hamgm_eq
    rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hpn) (sub_nonneg.mpr hqn))] at hsq_both
    have hdiff_zero : n * (Real.sqrt p - Real.sqrt q) ^ 2 = 0 := by
      have h1 : (Real.sqrt (p * q)) ^ 2 = p * q := Real.sq_sqrt hpq_pos.le
      have h2 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_nn
      have h3 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq_nn
      have h4 : Real.sqrt p * Real.sqrt q = Real.sqrt (p * q) := (Real.sqrt_mul hp_nn q).symm
      nlinarith [hsq_both]
    have hsqrt_pq_eq : Real.sqrt p = Real.sqrt q :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hdiff_zero).resolve_left hn_pos.ne'))
    have hp_eq_q : p = q := by
      rw [← Real.sq_sqrt hp_nn, ← Real.sq_sqrt hq_nn, hsqrt_pq_eq]
    have hcard_eq : S₁.card = S₂.card := Nat.cast_injective (R := ℝ) hp_eq_q
    refine ⟨hcard_eq, ?_⟩
    rw [← hcard_eq, Real.sqrt_mul_self (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at heq
    exact heq
  · rw [← hcard_eq, Real.sqrt_mul_self (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hval]

/-- **Weighted degree regularity at equality**: whenever cross-independent subsets `S₁, S₂` attain
`√((|S₁| / |V|) * (|S₂| / |V|)) = M / (r + M)` for `W ∈ G.weightedAdjSet` with `r > 0`, every
vertex `v ∈ S₂` has weighted degree `0` into `S₁` and every vertex `v ∉ S₂` has weighted degree
`M` into `S₁`. -/
theorem sum_eq_ite_of_weighted_hoffman_cross_eq [DecidableEq V] {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hRay : ∀ x : V → ℝ, (x ⬝ᵥ fun _ ↦ 1) = 0 → |x ⬝ᵥ (W *ᵥ x)| ≤ M * (x ⬝ᵥ x))
    {S₁ S₂ : Finset V} (hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v)
    (heq : Real.sqrt (((S₁.card : ℝ) / Fintype.card V) * ((S₂.card : ℝ) / Fintype.card V)) =
      M / (r + M))
    (v : V) :
    (∑ u ∈ S₁, W v u) = if v ∈ S₂ then 0 else M := by
  obtain ⟨hcard_eq, hdens⟩ :=
    (weighted_hoffman_cross_eq_iff hW hrow hr hM hRay hcross).mp heq
  let n : ℝ := Fintype.card V
  let p : ℝ := S₁.card
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hrM_pos : 0 < r + M := add_pos_of_pos_of_nonneg hr hM
  let y₁ := centeredIndVec S₁
  let y₂ := centeredIndVec S₂
  have hy₁_orth : (y₁ ⬝ᵥ fun _ ↦ 1) = 0 := centeredIndVec_dotProduct_one S₁
  have hy₂_orth : (y₂ ⬝ᵥ fun _ ↦ 1) = 0 := centeredIndVec_dotProduct_one S₂
  have hy₁_norm : y₁ ⬝ᵥ y₁ = p * (n - p) / n := centeredIndVec_dotProduct_self S₁
  have hy₂_norm : y₂ ⬝ᵥ y₂ = p * (n - p) / n := by
    simpa [y₂, p, hcard_eq] using centeredIndVec_dotProduct_self S₂
  have hrp_eq : r * p = M * (n - p) := by
    have h1 : p * (r + M) = M * n := (div_eq_div_iff hn_pos.ne' hrM_pos.ne').mp hdens
    linarith
  have hy₁Wy₂ : y₁ ⬝ᵥ (W *ᵥ y₂) = -M * (y₁ ⬝ᵥ y₁) := by
    rw [centeredIndVec_dotProduct_mulVec_of_cross hW hrow hcross, ← hcard_eq, hy₁_norm]
    change -(r * p * p / n) = -M * (p * (n - p) / n)
    rw [hrp_eq]
    ring
  let zP : V → ℝ := y₁ + y₂
  let zM : V → ℝ := y₁ - y₂
  have hzP_orth : (zP ⬝ᵥ fun _ ↦ 1) = 0 := by simp [zP, add_dotProduct, hy₁_orth, hy₂_orth]
  have hzM_orth : (zM ⬝ᵥ fun _ ↦ 1) = 0 := by simp [zM, sub_dotProduct, hy₁_orth, hy₂_orth]
  have hzP_Ray : -M * (zP ⬝ᵥ zP) ≤ zP ⬝ᵥ (W *ᵥ zP) := by
    have h := (abs_le.mp (hRay zP hzP_orth)).1; linarith
  have hzM_Ray : zM ⬝ᵥ (W *ᵥ zM) ≤ M * (zM ⬝ᵥ zM) := (abs_le.mp (hRay zM hzM_orth)).2
  have hpol_id : zP ⬝ᵥ (W *ᵥ zP) - zM ⬝ᵥ (W *ᵥ zM) = 4 * (y₁ ⬝ᵥ (W *ᵥ y₂)) := by
    simp only [zP, zM, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, dotProduct_mulVec_symm hW.1 y₁ y₂]
    ring
  have hpar_id : zP ⬝ᵥ zP + zM ⬝ᵥ zM = 4 * (y₁ ⬝ᵥ y₁) := by
    simp only [zP, zM, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      dotProduct_comm y₂ y₁, hy₂_norm, ← hy₁_norm]
    ring
  have hMpar : M * (zP ⬝ᵥ zP) + M * (zM ⬝ᵥ zM) = 4 * (M * (y₁ ⬝ᵥ y₁)) := by
    linear_combination M * hpar_id
  let BP : Matrix V V ℝ := W + M • (1 : Matrix V V ℝ)
  let BM : Matrix V V ℝ := M • (1 : Matrix V V ℝ) - W
  have hBP_zero : zP ⬝ᵥ (BP *ᵥ zP) = 0 := by
    simp only [BP, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [hpol_id, hMpar, hy₁Wy₂, hzP_Ray, hzM_Ray]
  have hBM_zero : zM ⬝ᵥ (BM *ᵥ zM) = 0 := by
    simp only [BM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    linarith [hpol_id, hMpar, hy₁Wy₂, hzP_Ray, hzM_Ray]
  have hBP_zP : BP *ᵥ zP = 0 := by
    refine mulVec_eq_zero_of_psd_on_perp_one
      (hW.1.add (Matrix.isSymm_one.smul M))
      (fun z hz ↦ by
        simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_dotProduct,
          smul_dotProduct, mulVec_dotProduct_one_eq_zero hW.1 hrow hz, hz])
      (fun u hu ↦ by
        have h := (abs_le.mp (hRay u hu)).1
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        linarith)
      hzP_orth hBP_zero
  have hBM_zM : BM *ᵥ zM = 0 := by
    refine mulVec_eq_zero_of_psd_on_perp_one
      ((Matrix.isSymm_one.smul M).sub hW.1)
      (fun z hz ↦ by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_dotProduct,
          smul_dotProduct, mulVec_dotProduct_one_eq_zero hW.1 hrow hz, hz])
      (fun u hu ↦ by
        have h := (abs_le.mp (hRay u hu)).2
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        linarith)
      hzM_orth hBM_zero
  have hWy₁ : (W *ᵥ y₁) v = -M * y₂ v := by
    have h1 := congr_fun hBP_zP v
    have h2 := congr_fun hBM_zM v
    simp only [BP, BM, zP, zM, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2
    linarith
  have hrow_v : (W *ᵥ fun _ ↦ (1 : ℝ)) v = r := by
    simpa using congr_fun hrow v
  have hsum_v : ∑ u ∈ S₁, W v u = (W *ᵥ fun u ↦ if u ∈ S₁ then (1 : ℝ) else 0) v := by
    simp [Matrix.mulVec, dotProduct]
  have hexp_v : (W *ᵥ y₁) v = (∑ u ∈ S₁, W v u) - (p / n) * r := by
    have hy₁_eq : y₁ = (fun u ↦ if u ∈ S₁ then (1 : ℝ) else 0) - (p / n) • fun _ ↦ 1 := by
      ext u; simp [y₁, centeredIndVec, p, n]
    rw [hy₁_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hsum_v, hrow_v]
  have hy₂_v : y₂ v = (if v ∈ S₂ then (1 : ℝ) else 0) - p / n := by
    simp [y₂, centeredIndVec, n, p, hcard_eq]
  have hp_div : p / n = M / (r + M) := hdens
  rw [hexp_v, hy₂_v, hp_div] at hWy₁
  split_ifs at hWy₁ ⊢
  · field_simp [hrM_pos.ne'] at hWy₁
    have hlin : (∑ u ∈ S₁, W v u) * (r + M) = 0 := by linear_combination hWy₁
    exact (mul_eq_zero.mp hlin).resolve_right hrM_pos.ne'
  · field_simp [hrM_pos.ne'] at hWy₁
    have hlin : ((∑ u ∈ S₁, W v u) - M) * (r + M) = 0 := by linear_combination hWy₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right hrM_pos.ne')

end SingleSetAndEqualityRayleigh

section SingleSetCharpoly

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Single-set weighted Hoffman bound (characteristic-polynomial root-erase form)**: every
independent set `S : Finset V` of `G` satisfies `|S| / |V| ≤ M / (r + M)`. -/
theorem weighted_hoffman_indep_le_of_roots_charpoly_erase {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) {r M : ℝ}
    (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1)) (hr : 0 < r) (hM : 0 ≤ M)
    (hroots : ∀ μ ∈ W.charpoly.roots.erase r, |μ| ≤ M)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) / Fintype.card V ≤ M / (r + M) :=
  weighted_hoffman_indep_le_of_dotProduct_one_eq_zero hW hrow hr hM
    (fun _ hx ↦ abs_dotProduct_mulVec_le_of_roots_charpoly_erase hW.1 hrow hroots hx) hS

/-- **Single-set weighted Hoffman bound (descending-modulus eigenvalue form)**: when `θ 0 = r > 0`,
every independent set `S : Finset V` of `G` satisfies `|S| / |V| ≤ |θ 1| / (θ 0 + |θ 1|)`. -/
theorem weighted_hoffman_indep_le_of_antitone_abs_roots {G : SimpleGraph V}
    {W : Matrix V V ℝ} (hW : W ∈ G.weightedAdjSet) (hcard : 2 ≤ Fintype.card V)
    {θ : Fin (Fintype.card V) → ℝ} (hθ_roots : (List.ofFn θ : Multiset ℝ) = W.charpoly.roots)
    (hθ_anti : ∀ i j : Fin (Fintype.card V), i ≤ j → |θ j| ≤ |θ i|) {r : ℝ}
    (hθ0 : θ 0 = r) (hr : 0 < r) (hrow : W *ᵥ (fun _ ↦ 1) = r • (fun _ ↦ 1))
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (S.card : ℝ) / Fintype.card V ≤ |θ 1| / (θ 0 + |θ 1|) := by
  have h := weighted_hoffman_cross_le_of_antitone_abs_roots hW hcard hθ_roots hθ_anti hθ0 hr hrow
    (forall_not_adj_of_isIndepSet hS)
  rwa [Real.sqrt_mul_self (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at h

end SingleSetCharpoly

/-! ### 4. Sharpness and Sign-Indefinite Counterexample Witnesses -/

section Witnesses

private lemma roots_charpoly_eq_of_orthogonal_eigenvectors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → Fin n → ℝ) (θ : Fin n → ℝ)
    (hpos : ∀ i : Fin n, 0 < v i ⬝ᵥ v i)
    (horth : ∀ i j : Fin n, i ≠ j → v i ⬝ᵥ v j = 0)
    (heig : ∀ i : Fin n, A *ᵥ v i = θ i • v i) :
    (List.ofFn θ : Multiset ℝ) = A.charpoly.roots := by
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : (∑ k : Fin n, c k • v k) ⬝ᵥ v i = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct, Finset.sum_eq_single i] at hdot
    · rw [smul_dotProduct, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (hpos i).ne'
    · intro k _ hki
      rw [smul_dotProduct, smul_eq_mul, horth k i hki, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hli (by simp)
  have hb_apply : ∀ i : Fin n, (b i : Fin n → ℝ) = v i := by
    intro i; simp [b]
  have hmat : LinearMap.toMatrix b b A.mulVecLin = Matrix.diagonal θ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, hb_apply j, heig j, ← hb_apply j,
      map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hij]
  have hchar : A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (θ i)) := by
    rw [← Matrix.charpoly_mulVecLin, ← LinearMap.charpoly_toMatrix A.mulVecLin b, hmat,
      Matrix.charpoly_diagonal]
  rw [hchar, Polynomial.roots_prod _ _ (by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
  simp [← Fin.univ_val_map]

/-- **Sharpness witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`)**:
`(⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ` has constant row sum `2` and descending-modulus root tuple
`![2, -1, -1]`, giving `√((|S₁| / 3) * (|S₂| / 3)) ≤ 1 / 3` and `|S₁| * |S₂| ≤ 1` for all
cross-independent `S₁, S₂ : Finset (Fin 3)`, attained at `S₁ = S₂ = {0}`. -/
theorem weighted_hoffman_sharp_top_fin_three :
    let G := (⊤ : SimpleGraph (Fin 3))
    let W := G.adjMatrix ℝ
    let θ : Fin 3 → ℝ := ![2, -1, -1]
    W ∈ G.weightedAdjSet ∧
      W *ᵥ (fun _ ↦ 1) = (2 : ℝ) • (fun _ ↦ 1) ∧
      (List.ofFn θ : Multiset ℝ) = W.charpoly.roots ∧
      (∀ S₁ S₂ : Finset (Fin 3), (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) →
        Real.sqrt (((S₁.card : ℝ) / Fintype.card (Fin 3)) *
          ((S₂.card : ℝ) / Fintype.card (Fin 3))) ≤ 1 / 3 ∧
        S₁.card * S₂.card ≤ 1) ∧
      (∀ u ∈ ({0} : Finset (Fin 3)), ∀ v ∈ ({0} : Finset (Fin 3)), ¬ G.Adj u v) ∧
      ({0} : Finset (Fin 3)).card * ({0} : Finset (Fin 3)).card = 1 := by
  intro G W θ
  have hW : W ∈ G.weightedAdjSet := G.adjMatrix_mem_weightedAdjSet
  have hrow : W *ᵥ (fun _ ↦ 1) = (2 : ℝ) • (fun _ ↦ 1) := by
    rw [mulVec_one_eq_smul_iff_forall_sum_eq]
    intro u; fin_cases u <;> norm_num [W, G, Fin.sum_univ_three]
  let v : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, 0], ![1, 1, -2]]
  have hroots : (List.ofFn θ : Multiset ℝ) = W.charpoly.roots := by
    refine roots_charpoly_eq_of_orthogonal_eigenvectors W v θ
      (fun i ↦ by fin_cases i <;> norm_num [v, dotProduct, Fin.sum_univ_three])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;>
          norm_num [v, dotProduct, Fin.sum_univ_three])
      (fun i ↦ by
        ext k; fin_cases i <;> fin_cases k <;>
          norm_num [W, G, v, θ, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hanti : ∀ i j : Fin 3, i ≤ j → |θ j| ≤ |θ i| := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢
  refine ⟨hW, hrow, hroots, fun S₁ S₂ hcross ↦ ?_, ?_, by norm_num⟩
  · have hbound := weighted_hoffman_cross_le_of_antitone_abs_roots hW (by decide) hroots hanti
      (r := 2) (by simp [θ]) (by norm_num) hrow hcross
    have h13 : |θ 1| / (θ 0 + |θ 1|) = (1 / 3 : ℝ) := by norm_num [θ]
    have hle13 : Real.sqrt (((S₁.card : ℝ) / Fintype.card (Fin 3)) *
        ((S₂.card : ℝ) / Fintype.card (Fin 3))) ≤ 1 / 3 := hbound.trans_eq h13
    refine ⟨hle13, ?_⟩
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle13
    rw [Real.mul_self_sqrt (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      (div_nonneg (Nat.cast_nonneg _) (by norm_num))), Fintype.card_fin] at hsq
    have hprod : ((S₁.card : ℝ) * S₂.card) ≤ 1 := by linarith
    exact_mod_cast hprod
  · intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact G.loopless.irrefl 0

private def kFourDisjointKTwo : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun h1 ↦ ⟨h1.2, h1.1⟩) (fun h2 ↦ ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable def signIndefWitnessMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun u v ↦
    if u = v then 0
    else if (u.val < 2 ∧ v.val < 2) ∨ (2 ≤ u.val ∧ u.val < 4 ∧ 2 ≤ v.val ∧ v.val < 4) then 2
    else if u.val < 4 ∧ v.val < 4 then -(1 / 2)
    else if 4 ≤ u.val ∧ 4 ≤ v.val then 1
    else 0

/-- **Sharpness of the `θ 0 = r` hypothesis for sign-indefinite weighted adjacency matrices**:
there exist a simple graph `G : SimpleGraph (Fin 6)`, a weighted adjacency matrix
`A ∈ G.weightedAdjSet` with positive constant row sum `r = 1 > 0`, an enumeration `θ : Fin 6 → ℝ`
of `A.charpoly.roots` ordered by descending absolute value whose largest-modulus eigenvalue
`θ 0 = 3` is strictly positive and simple (`|θ 1| = 2 < θ 0`), and cross-independent subsets
`S₁ S₂ : Finset (Fin 6)` such that
`|θ 1| / (θ 0 + |θ 1|) < √((|S₁| / |V|) * (|S₂| / |V|))`. -/
theorem exists_weightedAdjSet_mulVec_one_and_lt_sqrt_fin_six :
    ∃ (G : SimpleGraph (Fin 6)) (A : Matrix (Fin 6) (Fin 6) ℝ) (θ : Fin 6 → ℝ)
      (S₁ S₂ : Finset (Fin 6)),
      A ∈ G.weightedAdjSet ∧
      A *ᵥ (fun _ ↦ 1) = (1 : ℝ) • (fun _ ↦ 1) ∧
      (List.ofFn θ : Multiset ℝ) = A.charpoly.roots ∧
      (∀ i j : Fin 6, i ≤ j → |θ j| ≤ |θ i|) ∧
      0 < θ 0 ∧
      |θ 1| < θ 0 ∧
      (∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) ∧
      |θ 1| / (θ 0 + |θ 1|) <
        Real.sqrt (((S₁.card : ℝ) / Fintype.card (Fin 6)) *
          ((S₂.card : ℝ) / Fintype.card (Fin 6))) := by
  let G := kFourDisjointKTwo
  let A := signIndefWitnessMatrix
  let θ : Fin 6 → ℝ := ![3, -2, -2, 1, 1, -1]
  let S₁ : Finset (Fin 6) := {0, 1, 2, 3}
  let S₂ : Finset (Fin 6) := {4, 5}
  have hA_mem : A ∈ G.weightedAdjSet := by
    refine ⟨Matrix.IsSymm.ext fun u v ↦ ?_, fun u ↦ by simp [A, signIndefWitnessMatrix],
      fun u v huv hna ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [A, signIndefWitnessMatrix]
    · fin_cases u <;> fin_cases v <;>
        simp [G, kFourDisjointKTwo, A, signIndefWitnessMatrix] at huv hna ⊢
  have hA_row : A *ᵥ (fun _ ↦ 1) = (1 : ℝ) • (fun _ ↦ 1) := by
    rw [mulVec_one_eq_smul_iff_forall_sum_eq]
    intro u
    fin_cases u <;> norm_num [A, signIndefWitnessMatrix, Fin.sum_univ_six]
  let v : Fin 6 → Fin 6 → ℝ :=
    ![![1, 1, -1, -1, 0, 0],
      ![1, -1, 0, 0, 0, 0],
      ![0, 0, 1, -1, 0, 0],
      ![1, 1, 1, 1, 0, 0],
      ![0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 1, -1]]
  have hroots : (List.ofFn θ : Multiset ℝ) = A.charpoly.roots := by
    refine roots_charpoly_eq_of_orthogonal_eigenvectors A v θ
      (fun i ↦ by fin_cases i <;> norm_num [v, dotProduct, Fin.sum_univ_six])
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          (try exact (hij rfl).elim) <;>
          norm_num [v, dotProduct, Fin.sum_univ_six])
      (fun i ↦ by
        ext k; fin_cases i <;> fin_cases k <;>
          norm_num [A, signIndefWitnessMatrix, v, θ, Matrix.mulVec, dotProduct, Fin.sum_univ_six])
  have hanti : ∀ i j : Fin 6, i ≤ j → |θ j| ≤ |θ i| := by
    intro i j hij
    (fin_cases i <;> fin_cases j <;> simp [θ] at hij ⊢) <;> norm_num
  have hcross : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
    intro u hu v hv
    fin_cases u <;> fin_cases v <;> simp [S₁, S₂, G, kFourDisjointKTwo] at hu hv ⊢
  have hlt : |θ 1| / (θ 0 + |θ 1|) <
      Real.sqrt (((S₁.card : ℝ) / Fintype.card (Fin 6)) *
        ((S₂.card : ℝ) / Fintype.card (Fin 6))) := by
    have hcard₁ : S₁.card = 4 := by decide
    have hcard₂ : S₂.card = 2 := by decide
    rw [hcard₁, hcard₂, Fintype.card_fin]
    have hlhs : |θ 1| / (θ 0 + |θ 1|) = (2 / 5 : ℝ) := by norm_num [θ]
    rw [hlhs]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨G, A, θ, S₁, S₂, hA_mem, hA_row, hroots, hanti, by simp [θ],
    by norm_num [θ], hcross, hlt⟩

end Witnesses

end SimpleGraph
