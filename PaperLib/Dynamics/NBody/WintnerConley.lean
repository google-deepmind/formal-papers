module

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Wintner–Conley and Shifted Wintner–Conley Matrices

Coordinate-free theory of configuration dimension, the Wintner–Conley matrix $W(m, q)$ and shifted
Wintner–Conley matrix $Z(m, q, \lambda)$, the rank–dimension inequality
$\mathrm{rank}\, Z + d \le N - 1$, Conley's collinear rank equality and positive-semidefiniteness
theorem, the Albouy–Moeckel trace identity and equilateral simplex characterization, the
perpendicular-bisector collinearity obstruction, and upper semicontinuity of matrix rank over
$\mathbb{R}$.

## Main declarations

- `Matrix.rank_le_of_tendsto`: upper semicontinuity of matrix rank along a convergent filter.
- `Dynamics.configDim`, `Dynamics.configDim_le_card_sub_one`, `Dynamics.configDim_add_const`,
  `Dynamics.configDim_comp_equiv`, `Dynamics.configDim_smul_ne_zero`,
  `Dynamics.configDim_eq_zero_iff`, `Dynamics.configDim_le_one_iff`,
  `Dynamics.configDim_comp_linearIsometry`, `Dynamics.eventually_le_configDim_of_tendsto`,
  `Dynamics.configDim_le_of_tendsto`: configuration dimension, symmetries, and semicontinuity.
- `Dynamics.wintnerConleyMatrix`, `Dynamics.barycentricProjMatrix`,
  `Dynamics.shiftedWintnerConley`, `Dynamics.isSymm_shiftedWintnerConley_mul_diagonal`,
  `Dynamics.dotProduct_vecMul_shiftedWintnerConley_mul`: Wintner–Conley matrices, symmetry of
  $Z \, \mathrm{diag}(m)$, and the discrete Dirichlet bilinear form.
- `Dynamics.isCentralConfigWith_iff_vecMul_shiftedWintnerConley`,
  `Dynamics.rank_shiftedWintnerConley_add_configDim_le`,
  `Dynamics.exists_nontrivial_leftKer_iff`: left-kernel characterization and rank–dimension bound.
- `Dynamics.shiftedWintnerConley_diag_add_sub_offdiag_nonneg`,
  `Dynamics.shiftedWintnerConley_diag_add_sub_offdiag_eq_zero_iff`,
  `Dynamics.trace_shiftedWintnerConley_nonneg`, `Dynamics.trace_shiftedWintnerConley_eq_zero_iff`,
  `Dynamics.shiftedWintnerConley_eq_zero_iff_equilateral`,
  `Dynamics.affineIndependent_of_equilateral`, `Dynamics.configDim_eq_of_equilateral`:
  Albouy–Moeckel trace positivity, equilateral characterization, and full-dimensionality.
- `Dynamics.not_exists_nontrivial_leftKer_of_collinear`,
  `Dynamics.rank_shiftedWintnerConley_of_collinear`,
  `Dynamics.posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear`: Conley's collinear
  rigidity, rank equality, and unconditional positive semidefiniteness of $Z \, \mathrm{diag}(m)$.
- `Dynamics.not_subconfig_collinear_of_noncollinear_centralConfig`: perpendicular-bisector
  obstruction preventing $(N - 1)$ collinear bodies in a non-collinear central configuration.
- `Dynamics.exists_equilateral_shiftedWintnerConley_eq_zero`,
  `Dynamics.exists_collinear_nonCentralConfig`,
  `Dynamics.exists_collinear_posSemidef_shiftedWintnerConley_ne_zero`,
  `Dynamics.exists_not_posSemidef_shiftedWintnerConley_mul_diagonal`: positive and negative
  witnesses across nontrivial real inner-product spaces.

## References

* Alain Albouy, Antonio Carlos Fernandes, *A limit of nonplanar 5-body central configurations is
  nonplanar*, arXiv:2308.12901 (2023) (source licensed under CC BY 4.0).
-/

public section

section MatrixRankSemicontinuity

/-- Upper semicontinuity of matrix rank over $\mathbb{R}$: if $A_\kappa \to A_0$ along a
nontrivial filter $l$ and $\mathrm{rank}(A_\kappa) \le r$ eventually along $l$, then
$\mathrm{rank}(A_0) \le r$. -/
theorem _root_.Matrix.rank_le_of_tendsto {ι : Type*} {l : Filter ι} {m n : Type*}
    [Finite m] [Finite n] [Filter.NeBot l] {A : ι → Matrix m n ℝ} {A₀ : Matrix m n ℝ}
    {r : ℕ} (hA : Filter.Tendsto A l (nhds A₀)) (hle : ∀ᶠ κ in l, (A κ).rank ≤ r) :
    A₀.rank ≤ r := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  let L : Matrix m n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (m → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  have hrank_eq : ∀ B : Matrix m n ℝ,
      ((L B : (n → ℝ) →L[ℝ] (m → ℝ)) : (n → ℝ) →ₗ[ℝ] (m → ℝ)).rank =
        (B.rank : Cardinal) := by
    intro B; change (B.mulVecLin : (n → ℝ) →ₗ[ℝ] (m → ℝ)).rank = (B.rank : Cardinal)
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.rank, Submodule.finrank_eq_rank]
  have hopen : IsOpen { B : Matrix m n ℝ | A₀.rank ≤ B.rank } := by
    rw [show { B : Matrix m n ℝ | A₀.rank ≤ B.rank } =
        L ⁻¹' { f : (n → ℝ) →L[ℝ] (m → ℝ) |
          (A₀.rank : Cardinal) ≤ (f : (n → ℝ) →ₗ[ℝ] (m → ℝ)).rank } by
      ext B; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hrank_eq, Nat.cast_le]]
    exact (isOpen_setOfPred_nat_le_rank A₀.rank).preimage L.continuous_of_finiteDimensional
  obtain ⟨κ, hκ₁, hκ₂⟩ :=
    ((hA.eventually (hopen.mem_nhds (le_refl A₀.rank))).and hle).exists
  exact hκ₁.trans hκ₂

end MatrixRankSemicontinuity

namespace Dynamics

open scoped InnerProductSpace Matrix Pointwise

section ConfigDim

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine configuration dimension $\dim \mathrm{aff}(q) = \mathrm{finrank}_{\mathbb{R}}
(\mathrm{vectorSpan}_{\mathbb{R}}(\mathrm{range}\, q))$ of an $N$-body configuration
$q : \mathrm{Fin}\, N \to E$. -/
noncomputable def configDim (q : Fin N → E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range q))

lemma configDim_def (q : Fin N → E) :
    configDim q = Module.finrank ℝ (vectorSpan ℝ (Set.range q)) := by rfl

/-- The affine dimension of an $N$-body configuration is at most $N - 1$. -/
lemma configDim_le_card_sub_one (q : Fin N → E) : configDim q ≤ N - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [configDim_def, Set.range_eq_empty q]
  · exact finrank_vectorSpan_range_le ℝ q (by rw [Fintype.card_fin]; omega)

/-- Translating all bodies by a constant vector preserves `Dynamics.configDim`. -/
lemma configDim_add_const (q : Fin N → E) (c : E) :
    configDim (fun j ↦ q j + c) = configDim q := by
  have hr : Set.range (fun j ↦ q j + c) = c +ᵥ Set.range q := by
    ext x; simp [Set.mem_vadd_set, add_comm]
  rw [configDim_def, configDim_def, hr, vectorSpan_vadd]

/-- Permuting body labels preserves `Dynamics.configDim`. -/
lemma configDim_comp_equiv (σ : Fin N ≃ Fin N) (q : Fin N → E) :
    configDim (q ∘ σ) = configDim q := by
  rw [configDim_def, configDim_def, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

/-- Scaling a configuration by a nonzero scalar preserves `Dynamics.configDim`. -/
lemma configDim_smul_ne_zero {r : ℝ} (hr : r ≠ 0) (q : Fin N → E) :
    configDim (r • q) = configDim q := by
  let f : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr
  have hrng : Set.range (r • q) = f.toAffineMap '' Set.range q := by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ ⟨q y, ⟨y, rfl⟩, hy⟩,
      fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y, hy⟩⟩
  have hmap : Submodule.map f.toLinearMap (vectorSpan ℝ (Set.range q)) =
      vectorSpan ℝ (Set.range (r • q)) := by
    rw [hrng, ← AffineMap.map_vectorSpan f.toAffineMap]; rfl
  rw [configDim_def, configDim_def, ← hmap, LinearEquiv.finrank_map_eq]

@[simp, grind =]
lemma configDim_eq_zero_iff {q : Fin N → E} : configDim q = 0 ↔ ∀ i j, q i = q j := by
  rw [configDim_def, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton]
  exact ⟨fun h i j ↦ h ⟨i, rfl⟩ ⟨j, rfl⟩,
    fun h _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ hi ▸ hj ▸ h i j⟩

@[simp, grind =]
lemma configDim_le_one_iff {q : Fin N → E} :
    configDim q ≤ 1 ↔ Collinear ℝ (Set.range q) := by
  rw [configDim_def, collinear_iff_finrank_le_one]

end ConfigDim

section ConfigDimLinearIsometry

variable {N : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
lemma configDim_comp_linearIsometry (ι : F →ₗᵢ[ℝ] E) (q : Fin N → F) :
    configDim (ι ∘ q) = configDim q := by
  have hrng : Set.range (ι ∘ q) = ι.toLinearMap.toAffineMap '' Set.range q := by
    ext x; simp [Set.mem_image]
  have hmap : Submodule.map ι.toLinearMap (vectorSpan ℝ (Set.range q)) =
      vectorSpan ℝ (Set.range (ι ∘ q)) := by
    rw [hrng, ← AffineMap.map_vectorSpan ι.toLinearMap.toAffineMap]; rfl
  rw [configDim_def, configDim_def, ← hmap,
    (Submodule.equivMapOfInjective ι.toLinearMap ι.injective _).finrank_eq.symm]

end ConfigDimLinearIsometry

section Semicontinuity

/-- Lower semicontinuity of `Dynamics.configDim`: if $q_\kappa \to q_0$ along a filter $l$,
then eventually $\dim \mathrm{aff}(q_0) \le \dim \mathrm{aff}(q_\kappa)$. -/
theorem eventually_le_configDim_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ι → Fin N → E} {q₀ : Fin N → E} (hq : Filter.Tendsto q l (nhds q₀)) :
    ∀ᶠ κ in l, configDim q₀ ≤ configDim (q κ) := by
  rcases isEmpty_or_nonempty (Fin N) with hE | hNE
  · exact Filter.Eventually.of_forall fun κ ↦ by
      rw [configDim_def, configDim_def, Set.range_eq_empty q₀, Set.range_eq_empty (q κ)]
  · obtain ⟨s, hs_sub, _, hs_indep, hs_card⟩ :=
      exists_affineIndependent_of_finiteDimensional ℝ E (Set.range q₀)
    have hfin : s.Finite := (Set.finite_range q₀).subset hs_sub
    classical
    choose g hg using fun x : hfin.toFinset ↦ hs_sub (hfin.mem_toFinset.mp x.property)
    have ht_card : hfin.toFinset.card = configDim q₀ + 1 := by
      have h1 : (hfin.toFinset.card : ℕ) = s.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      rw [h1, hs_card, AffineSubspace.finDim_eq_finrank
        (mt (affineSpan_eq_bot ℝ).mp (Set.range_nonempty q₀).ne_empty),
        direction_affineSpan, configDim_def]; rfl
    have ht_indep : AffineIndependent ℝ (fun x : hfin.toFinset ↦ q₀ (g x)) := by
      rw [show (fun x : hfin.toFinset ↦ q₀ (g x)) = fun x : hfin.toFinset ↦ x.val
        from funext hg]
      exact hs_indep.comp_embedding ⟨fun x ↦ ⟨x.val, hfin.mem_toFinset.mp x.property⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hcont : Continuous (fun (p : Fin N → E) (x : hfin.toFinset) ↦ p (g x)) :=
      continuous_pi fun x ↦ continuous_apply (g x)
    have hev : ∀ᶠ κ in l, AffineIndependent ℝ (fun x : hfin.toFinset ↦ q κ (g x)) :=
      (hcont.continuousAt.tendsto.comp hq).eventually
        ((isOpen_setOfPred_affineIndependent (𝕜 := ℝ) (E := E) (ι := hfin.toFinset)).mem_nhds
          ht_indep)
    refine hev.mono fun κ hκ ↦ ?_
    have hdim := hκ.finrank_vectorSpan (by rw [Fintype.card_coe, ht_card])
    rw [← hdim, configDim_def]
    exact Submodule.finrank_mono
      (vectorSpan_mono ℝ (by rintro _ ⟨x, rfl⟩; exact ⟨g x, rfl⟩))

/-- If $q_\kappa \to q_0$ along a nontrivial filter $l$ and eventually
$\dim \mathrm{aff}(q_\kappa) \le r$, then $\dim \mathrm{aff}(q_0) \le r$. -/
theorem configDim_le_of_tendsto {ι : Type*} {l : Filter ι} {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Filter.NeBot l]
    {q : ι → Fin N → E} {q₀ : Fin N → E} {r : ℕ}
    (hq : Filter.Tendsto q l (nhds q₀)) (hle : ∀ᶠ κ in l, configDim (q κ) ≤ r) :
    configDim q₀ ≤ r := by
  obtain ⟨κ, hκ₁, hκ₂⟩ := ((eventually_le_configDim_of_tendsto hq).and hle).exists
  exact hκ₁.trans hκ₂

end Semicontinuity

section WintnerConleyMatrices

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- The $N \times N$ Wintner–Conley matrix $W(m, q)$ with off-diagonal entries
$-m_i \|q_i - q_j\|^{-3}$ and diagonal entries $\sum_{k \ne i} m_k \|q_i - q_k\|^{-3}$. -/
noncomputable def wintnerConleyMatrix (m : Fin N → ℝ) (q : Fin N → E) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ Finset.univ.erase i, m k / ‖q i - q k‖ ^ 3
    else -(m i / ‖q i - q j‖ ^ 3)

lemma wintnerConleyMatrix_def (m : Fin N → ℝ) (q : Fin N → E) :
    wintnerConleyMatrix m q = Matrix.of fun i j ↦
      if i = j then ∑ k ∈ Finset.univ.erase i, m k / ‖q i - q k‖ ^ 3
      else -(m i / ‖q i - q j‖ ^ 3) := by rfl

@[simp, grind =]
lemma wintnerConleyMatrix_apply_self (m : Fin N → ℝ) (q : Fin N → E) (i : Fin N) :
    wintnerConleyMatrix m q i i = ∑ k ∈ Finset.univ.erase i, m k / ‖q i - q k‖ ^ 3 := by
  simp [wintnerConleyMatrix_def]

@[simp, grind =]
lemma wintnerConleyMatrix_apply_ne (m : Fin N → ℝ) (q : Fin N → E) {i j : Fin N}
    (hij : i ≠ j) :
    wintnerConleyMatrix m q i j = -(m i / ‖q i - q j‖ ^ 3) := by
  simp [wintnerConleyMatrix_def, hij]

/-- The $N \times N$ barycentric projection matrix $P(m)$ with entries
$\delta_{ij} - m_i / M$, where $M = \sum_k m_k$. -/
noncomputable def barycentricProjMatrix (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - m i / totalMass m

lemma barycentricProjMatrix_def (m : Fin N → ℝ) :
    barycentricProjMatrix m =
      Matrix.of fun i j ↦ (if i = j then (1 : ℝ) else 0) - m i / totalMass m := by rfl

@[simp, grind =]
lemma barycentricProjMatrix_apply_self (m : Fin N → ℝ) (i : Fin N) :
    barycentricProjMatrix m i i = 1 - m i / totalMass m := by simp [barycentricProjMatrix_def]

@[simp, grind =]
lemma barycentricProjMatrix_apply_ne (m : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    barycentricProjMatrix m i j = -(m i / totalMass m) := by simp [barycentricProjMatrix_def, hij]

/-- The shifted Wintner–Conley matrix $Z(m, q, \lambda) = W(m, q) - \lambda P(m)$, whose
off-diagonal $(i, j)$ entry is $-m_i (\|q_i - q_j\|^{-3} - \lambda / M)$. -/
noncomputable def shiftedWintnerConley (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  wintnerConleyMatrix m q - lam • barycentricProjMatrix m

lemma shiftedWintnerConley_def (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) :
    shiftedWintnerConley m q lam = wintnerConleyMatrix m q - lam • barycentricProjMatrix m := by
  rfl

@[simp, grind =]
lemma shiftedWintnerConley_apply_self (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ)
    (i : Fin N) :
    shiftedWintnerConley m q lam i i =
      (∑ k ∈ Finset.univ.erase i, m k / ‖q i - q k‖ ^ 3) -
        lam * (1 - m i / totalMass m) := by
  simp [shiftedWintnerConley_def]

@[simp, grind =]
lemma shiftedWintnerConley_apply_ne (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    shiftedWintnerConley m q lam i j = -m i * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) := by
  simp only [shiftedWintnerConley_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    wintnerConleyMatrix_apply_ne m q hij, barycentricProjMatrix_apply_ne m hij]; ring

@[simp]
lemma ones_vecMul_wintnerConleyMatrix (m : Fin N → ℝ) (q : Fin N → E) :
    (fun _ : Fin N ↦ (1 : ℝ)) ᵥ* wintnerConleyMatrix m q = 0 := by
  ext j; simp only [Matrix.vecMul_apply, dotProduct, one_mul, Pi.zero_apply, Matrix.col_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), wintnerConleyMatrix_apply_self]
  have hsum : (∑ i ∈ Finset.univ.erase j, wintnerConleyMatrix m q i j) =
      -(∑ i ∈ Finset.univ.erase j, m i / ‖q j - q i‖ ^ 3) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [wintnerConleyMatrix_apply_ne m q (Finset.mem_erase.mp hi).1, norm_sub_rev]
  rw [hsum, add_neg_cancel]

@[simp]
lemma ones_vecMul_barycentricProjMatrix {m : Fin N → ℝ} (hm : totalMass m ≠ 0) :
    (fun _ : Fin N ↦ (1 : ℝ)) ᵥ* barycentricProjMatrix m = 0 := by
  ext j
  simp only [Matrix.vecMul_apply, dotProduct, one_mul, Pi.zero_apply, Matrix.col_apply,
    barycentricProjMatrix_def, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← totalMass_def, div_self hm, sub_self]

@[simp]
lemma ones_vecMul_shiftedWintnerConley {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) :
    (fun _ : Fin N ↦ (1 : ℝ)) ᵥ* shiftedWintnerConley m q lam = 0 := by
  rw [shiftedWintnerConley_def, Matrix.vecMul_sub, Matrix.vecMul_smul,
    ones_vecMul_wintnerConleyMatrix, ones_vecMul_barycentricProjMatrix hm, smul_zero, sub_zero]

/-- Explicit column-wise formula for left-multiplication $u^T Z(m, q, \lambda)$ when the total
mass is nonzero. -/
lemma vecMul_shiftedWintnerConley_apply {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    (u ᵥ* shiftedWintnerConley m q lam) j =
      ∑ i ∈ Finset.univ.erase j,
        m i * (1 / ‖q j - q i‖ ^ 3 - lam / totalMass m) * (u j - u i) := by
  have hj_diag : shiftedWintnerConley m q lam j j =
      ∑ i ∈ Finset.univ.erase j, m i * (1 / ‖q j - q i‖ ^ 3 - lam / totalMass m) := by
    have h0 := congr_fun (ones_vecMul_shiftedWintnerConley hm q lam) j
    simp only [Matrix.vecMul_apply, dotProduct, one_mul, Pi.zero_apply, Matrix.col_apply] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h0
    rw [eq_neg_of_add_eq_zero_left h0, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [shiftedWintnerConley_apply_ne m q lam (Finset.mem_erase.mp hi).1, norm_sub_rev]; ring
  simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj_diag,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [shiftedWintnerConley_apply_ne m q lam (Finset.mem_erase.mp hi).1, norm_sub_rev]; ring

/-- Diagonal entries of $Z(m, q, \lambda)$ expressed as $\sum_{i \ne j} m_i S_{ji}$ when the
total mass is nonzero. -/
lemma shiftedWintnerConley_apply_self_eq_sum {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) (j : Fin N) :
    shiftedWintnerConley m q lam j j =
      ∑ i ∈ Finset.univ.erase j, m i * (1 / ‖q j - q i‖ ^ 3 - lam / totalMass m) := by
  have h := vecMul_shiftedWintnerConley_apply hm q lam (Pi.single j 1) j
  simp only [Matrix.vecMul_apply, dotProduct, Matrix.col_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]; exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]

/-- The matrix product $Z(m, q, \lambda) \, \mathrm{diag}(m)$ is symmetric for every mass vector,
configuration, and scalar shift $\lambda$. -/
theorem isSymm_shiftedWintnerConley_mul_diagonal (m : Fin N → ℝ) (q : Fin N → E) (lam : ℝ) :
    (shiftedWintnerConley m q lam * Matrix.diagonal m).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Matrix.mul_diagonal]
    rw [shiftedWintnerConley_apply_ne m q lam hij,
      shiftedWintnerConley_apply_ne m q lam (Ne.symm hij), norm_sub_rev]; ring

/-- Discrete Dirichlet bilinear form identity for $Z(m, q, \lambda) \, \mathrm{diag}(m)$ when
the total mass is nonzero. -/
theorem dotProduct_vecMul_shiftedWintnerConley_mul {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) (u v : Fin N → ℝ) :
    ∑ j, m j * (u ᵥ* shiftedWintnerConley m q lam) j * v j =
      2⁻¹ * ∑ i, ∑ j, m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) *
        (u i - u j) * (v i - v j) := by
  let c : Fin N → Fin N → ℝ :=
    fun i j ↦ m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m)
  have hc : ∀ i j, c i j = c j i := fun i j ↦ by dsimp [c]; rw [norm_sub_rev]; ring
  have hlhs : ∑ j, m j * (u ᵥ* shiftedWintnerConley m q lam) j * v j =
      ∑ j, ∑ i, c i j * (u j - u i) * v j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecMul_shiftedWintnerConley_apply hm, Finset.mul_sum, Finset.sum_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [c]; rw [norm_sub_rev]; ring
  have hsplit : ∑ i, ∑ j, c i j * (u i - u j) * (v i - v j) =
      (∑ i, ∑ j, c i j * (u i - u j) * v i) - (∑ i, ∑ j, c i j * (u i - u j) * v j) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 : ∑ i, ∑ j, c i j * (u i - u j) * v i = ∑ j, ∑ i, c i j * (u j - u i) * v j :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hc j i]
  have h2 : ∑ i, ∑ j, c i j * (u i - u j) * v j =
      -(∑ j, ∑ i, c i j * (u j - u i) * v j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hsplit, h1, h2]; ring

end WintnerConleyMatrices

section CentralConfigChar

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-kernel characterization of central configurations: when total mass is nonzero, $q$ is a
central configuration with multiplier $\lambda$ if and only if $q$ is collision-free and every
linear functional $\varphi \in E^*$ evaluates to a left-kernel vector of $Z(m, q, \lambda)$. -/
theorem isCentralConfigWith_iff_vecMul_shiftedWintnerConley {m : Fin N → ℝ}
    (hm : totalMass m ≠ 0) {q : Fin N → E} {lam : ℝ} :
    IsCentralConfigWith m q lam ↔
      IsCollisionFree q ∧
        ∀ φ : E →ₗ[ℝ] ℝ, (fun i ↦ φ (q i)) ᵥ* shiftedWintnerConley m q lam = 0 := by
  rw [isCentralConfigWith_iff_pairwise hm]
  refine and_congr_right fun _ ↦ ?_
  have heq : ∀ (φ : E →ₗ[ℝ] ℝ) (j : Fin N),
      ((fun i ↦ φ (q i)) ᵥ* shiftedWintnerConley m q lam) j =
        -φ (∑ i ∈ Finset.univ.erase j,
          (m i * (1 / ‖q j - q i‖ ^ 3 - lam / totalMass m)) • (q i - q j)) := by
    intro φ j
    rw [vecMul_shiftedWintnerConley_apply hm, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, map_sub]; ring
  constructor
  · intro h φ; ext j; rw [heq φ j, h j, map_zero, neg_zero, Pi.zero_apply]
  · intro h k; rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
    intro φ; have hφ := congr_fun (h φ) k; rw [heq φ k, Pi.zero_apply] at hφ; linarith

private noncomputable def affineFunctionalSubspace (q : Fin N → E) :
    Submodule ℝ (Fin N → ℝ) where
  carrier := { ζ | ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (q i) }
  zero_mem' := ⟨0, 0, by ext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, φ₁, rfl⟩ ⟨c₂, φ₂, rfl⟩
    exact ⟨c₁ + c₂, φ₁ + φ₂, by ext i; simp; ring⟩
  smul_mem' := by rintro r _ ⟨c, φ, rfl⟩; exact ⟨r * c, r • φ, by ext i; simp; ring⟩

private lemma finrank_affineFunctionalSubspace (hN : 1 ≤ N) (q : Fin N → E) :
    Module.finrank ℝ (affineFunctionalSubspace q) = configDim q + 1 := by
  let i₀ : Fin N := ⟨0, by omega⟩; let V := vectorSpan ℝ (Set.range q)
  have hfin_V : Module.Finite ℝ V := Module.Finite.iff_fg.mpr <| by
    change (vectorSpan ℝ (Set.range q)).FG
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ q i₀]
    exact Submodule.fg_span (Set.finite_range _)
  let ev : (ℝ × Module.Dual ℝ V) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun p i ↦ p.1 + p.2 ⟨q i - q i₀, vsub_mem_vectorSpan ℝ
        (Set.mem_range_self i) (Set.mem_range_self i₀)⟩
      map_add' := fun _ _ ↦ by ext; simp; ring
      map_smul' := fun _ _ ↦ by ext; simp; ring }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨c, ψ⟩ hker
    have hc : c = 0 := by
      have h0 := congr_fun hker i₀; dsimp [ev] at h0
      rw [show (⟨q i₀ - q i₀, vsub_mem_vectorSpan ℝ (Set.mem_range_self i₀)
          (Set.mem_range_self i₀)⟩ : V) = 0 from Subtype.ext (sub_self _),
        map_zero, add_zero] at h0; exact h0
    have hψ : ψ = 0 := by
      let gen : Fin N → V := fun i ↦ ⟨q i - q i₀,
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀)⟩
      have hsub_le : Submodule.span ℝ (Set.range gen) = ⊤ := by
        rw [eq_top_iff]; rintro ⟨v, hv⟩ _
        have hv' : v ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ q i -ᵥ q i₀) := by
          rwa [← vectorSpan_range_eq_span_range_vsub_right ℝ q i₀]
        have hmap : Submodule.map V.subtype (Submodule.span ℝ (Set.range gen)) =
            Submodule.span ℝ (Set.range fun i : Fin N ↦ q i -ᵥ q i₀) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
        rw [← hmap, Submodule.mem_map] at hv'; obtain ⟨⟨w, _⟩, hmem_w, hweq⟩ := hv'
        change w = v at hweq; subst hweq; exact hmem_w
      ext x; change ψ x = 0
      have hx_span : x ∈ Submodule.span ℝ (Set.range gen) := hsub_le ▸ Submodule.mem_top
      induction hx_span using Submodule.span_induction with
      | mem _ h => obtain ⟨i, rfl⟩ := h; simpa [ev, hc, gen] using congr_fun hker i
      | zero => exact map_zero ψ
      | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul _ _ _ hx => rw [map_smul, hx, smul_zero]
    ext <;> simp [hc, hψ]
  have hev_range : LinearMap.range ev = affineFunctionalSubspace q := by
    apply Submodule.ext; intro ζ; rw [LinearMap.mem_range]; constructor
    · rintro ⟨⟨c, ψ⟩, rfl⟩; obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl V
      let φ : E →ₗ[ℝ] ℝ := ψ.comp (Submodule.projectionOnto V Q hQ)
      refine ⟨c - φ (q i₀), φ, funext fun i ↦ ?_⟩
      have hmem : q i - q i₀ ∈ V :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self i₀)
      have hφ : φ (q i) - φ (q i₀) = ψ ⟨q i - q i₀, hmem⟩ := by
        rw [← map_sub]; exact congr_arg ψ (Submodule.projectionOnto_apply_left hQ ⟨_, hmem⟩)
      dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk]; linarith
    · rintro ⟨c, φ, rfl⟩
      exact ⟨⟨c + φ (q i₀), φ.comp V.subtype⟩, funext fun i ↦ by simp [ev, map_sub]⟩
  rw [← hev_range, LinearMap.finrank_range_of_inj hev_inj, Module.finrank_prod,
    Module.finrank_self, Subspace.dual_finrank_eq, configDim_def, add_comm]

private lemma affineFunctionalSubspace_le_ker {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    affineFunctionalSubspace q ≤ LinearMap.ker (shiftedWintnerConley m q lam).vecMulLinear := by
  rintro ζ ⟨c, φ, rfl⟩; rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
  have hsplit : (fun i ↦ c + φ (q i)) =
      c • (fun _ : Fin N ↦ (1 : ℝ)) + (fun i ↦ φ (q i)) := by ext i; simp
  rw [hsplit, Matrix.add_vecMul, Matrix.smul_vecMul, ones_vecMul_shiftedWintnerConley hm,
    smul_zero, zero_add]
  exact ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hm).mp hq).2 φ

private lemma rank_add_finrank_vecMul_ker (A : Matrix (Fin N) (Fin N) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.vecMulLinear) = N := by
  have h := A.vecMulLinear.finrank_range_add_finrank_ker
  have hrank : A.rank = Module.finrank ℝ (LinearMap.range A.vecMulLinear) := by
    rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_transpose]
  rw [← hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; exact h

/-- **Rank–dimension inequality**: for any positive-mass central configuration with $N \ge 1$,
$\mathrm{rank}\, Z(m, q, \lambda) + \dim \mathrm{aff}(q) \le N - 1$. -/
theorem rank_shiftedWintnerConley_add_configDim_le {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 1 ≤ N) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    (shiftedWintnerConley m q lam).rank + configDim q ≤ N - 1 := by
  have hM := totalMass_ne_zero (by omega) hm
  have hfin : configDim q + 1 ≤
      Module.finrank ℝ (LinearMap.ker (shiftedWintnerConley m q lam).vecMulLinear) := by
    rw [← finrank_affineFunctionalSubspace hN q]
    exact Submodule.finrank_mono (affineFunctionalSubspace_le_ker hM hq)
  have hrn := rank_add_finrank_vecMul_ker (shiftedWintnerConley m q lam); omega

/-- For any positive-mass central configuration with $N \ge 2$, $Z(m, q, \lambda)$ admits a
non-affine left-kernel vector if and only if $\mathrm{rank}\, Z + \dim \mathrm{aff}(q) \le N - 2$.
-/
theorem exists_nontrivial_leftKer_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (hN : 2 ≤ N)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    (∃ ζ : Fin N → ℝ, ζ ᵥ* shiftedWintnerConley m q lam = 0 ∧
        ¬ ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (q i)) ↔
      (shiftedWintnerConley m q lam).rank + configDim q ≤ N - 2 := by
  have hM := totalMass_ne_zero (by omega) hm
  have hsub := affineFunctionalSubspace_le_ker hM hq
  have hrn := rank_add_finrank_vecMul_ker (shiftedWintnerConley m q lam)
  have hdim_aff := finrank_affineFunctionalSubspace (by omega) q
  constructor
  · rintro ⟨ζ, hζ_ker, hζ_not⟩
    have hlt_sub : affineFunctionalSubspace q <
        LinearMap.ker (shiftedWintnerConley m q lam).vecMulLinear :=
      lt_of_le_of_ne hsub fun heq ↦ hζ_not (by
        change ζ ∈ affineFunctionalSubspace q
        rw [heq, LinearMap.mem_ker, Matrix.vecMulLinear_apply]; exact hζ_ker)
    have hlt_dim := Submodule.finrank_lt_finrank_of_lt hlt_sub; rw [hdim_aff] at hlt_dim; omega
  · intro hle
    have hlt_dim : Module.finrank ℝ (affineFunctionalSubspace q) <
        Module.finrank ℝ (LinearMap.ker (shiftedWintnerConley m q lam).vecMulLinear) := by
      rw [hdim_aff]; omega
    have hnot_le : ¬ LinearMap.ker (shiftedWintnerConley m q lam).vecMulLinear ≤
        affineFunctionalSubspace q := fun hle' ↦ by
      rw [le_antisymm hsub hle'] at hlt_dim; exact lt_irrefl _ hlt_dim
    obtain ⟨ζ, hζ_ker, hζ_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hζ_ker; exact ⟨ζ, hζ_ker, hζ_not⟩

end CentralConfigChar

section AlbouyMoeckel

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma albouy_moeckel_pair_identity {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) {i j : Fin N} (hij : i ≠ j) :
    shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
        shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i =
      (1 / ‖q i - q j‖ ^ 2) * ∑ k ∈ (Finset.univ.erase i).erase j,
        m k * ((1 / ‖q i - q k‖ ^ 3 - 1 / ‖q j - q k‖ ^ 3) *
          (‖q j - q k‖ ^ 2 - ‖q i - q k‖ ^ 2)) := by
  have hnorm_sq_pos : 0 < ‖q i - q j‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hij)))
  have hpw := (isCentralConfigWith_iff_pairwise hm).mp hq
  let S : Fin N → Fin N → ℝ := fun a b ↦ 1 / ‖q a - q b‖ ^ 3 - lam / totalMass m
  have hinner_diff : ⟪q i - q j, ∑ k ∈ Finset.univ.erase i, (m k * S i k) • (q k - q i) -
      ∑ k ∈ Finset.univ.erase j, (m k * S j k) • (q k - q j)⟫_ℝ = 0 := by
    rw [hpw.2 i, hpw.2 j, sub_zero, inner_zero_right]
  rw [(Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm,
    (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm]
    at hinner_diff
  have hinner_expand : (m j * S i j + m i * S j i) * ‖q i - q j‖ ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, (m k * S i k * ⟪q i - q j, q k - q i⟫_ℝ -
        m k * S j k * ⟪q i - q j, q k - q j⟫_ℝ) := by
    rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, show ⟪q i - q j, q j - q i⟫_ℝ = -‖q i - q j‖ ^ 2 by
        rw [← neg_sub (q i) (q j), inner_neg_right, real_inner_self_eq_norm_sq],
      real_inner_self_eq_norm_sq, inner_sum, inner_sum,
      Finset.erase_right_comm (s := (Finset.univ : Finset (Fin N))) (a := j) (b := i),
      add_sub_add_comm, ← Finset.sum_sub_distrib] at hinner_diff
    simp_rw [real_inner_smul_right] at hinner_diff; linarith
  have hdiag_i : shiftedWintnerConley m q lam i i =
      m j * S i j + ∑ k ∈ (Finset.univ.erase i).erase j, m k * S i k := by
    rw [shiftedWintnerConley_apply_self_eq_sum hm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  have hdiag_j : shiftedWintnerConley m q lam j j =
      m i * S j i + ∑ k ∈ (Finset.univ.erase i).erase j, m k * S j k := by
    rw [shiftedWintnerConley_apply_self_eq_sum hm, Finset.erase_right_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm
  have hZ_sum : shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
      shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i =
      2 * (m j * S i j + m i * S j i) +
        ∑ k ∈ (Finset.univ.erase i).erase j, (m k * S i k + m k * S j k) := by
    rw [hdiag_i, hdiag_j, shiftedWintnerConley_apply_ne m q lam hij,
      shiftedWintnerConley_apply_ne m q lam hij.symm, add_add_add_comm, ← Finset.sum_add_distrib]
    dsimp [S]; rw [norm_sub_rev (q j) (q i)]; ring
  have hZ_comb : (shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
      shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i) * ‖q i - q j‖ ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j,
        m k * ((1 / ‖q i - q k‖ ^ 3 - 1 / ‖q j - q k‖ ^ 3) *
          (‖q j - q k‖ ^ 2 - ‖q i - q k‖ ^ 2)) := by
    rw [hZ_sum, add_mul, mul_assoc, hinner_expand, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hik_geom : 2 * ⟪q i - q j, q k - q i⟫_ℝ + ‖q i - q j‖ ^ 2 =
        ‖q j - q k‖ ^ 2 - ‖q i - q k‖ ^ 2 := by
      have hsq := norm_sub_sq_real (q i - q k) (q i - q j)
      have h1 : (q i - q k) - (q i - q j) = q j - q k := by abel
      have h2 : ⟪q i - q k, q i - q j⟫_ℝ = -⟪q i - q j, q k - q i⟫_ℝ := by
        rw [real_inner_comm, ← neg_sub (q k) (q i), inner_neg_right]
      rw [h1, h2] at hsq; linarith
    have hjk_geom : -2 * ⟪q i - q j, q k - q j⟫_ℝ + ‖q i - q j‖ ^ 2 =
        ‖q i - q k‖ ^ 2 - ‖q j - q k‖ ^ 2 := by
      have hsq := norm_add_sq_real (q j - q k) (q i - q j)
      have h1 : (q j - q k) + (q i - q j) = q i - q k := by abel
      have h2 : ⟪q j - q k, q i - q j⟫_ℝ = -⟪q i - q j, q k - q j⟫_ℝ := by
        rw [real_inner_comm, ← neg_sub (q k) (q j), inner_neg_right]
      rw [h1, h2] at hsq; linarith
    calc 2 * (m k * S i k * ⟪q i - q j, q k - q i⟫_ℝ -
            m k * S j k * ⟪q i - q j, q k - q j⟫_ℝ) +
          (m k * S i k + m k * S j k) * ‖q i - q j‖ ^ 2
        = m k * S i k * (2 * ⟪q i - q j, q k - q i⟫_ℝ + ‖q i - q j‖ ^ 2) +
            m k * S j k * (-2 * ⟪q i - q j, q k - q j⟫_ℝ + ‖q i - q j‖ ^ 2) := by ring
      _ = m k * ((S i k - S j k) * (‖q j - q k‖ ^ 2 - ‖q i - q k‖ ^ 2)) := by
            rw [hik_geom, hjk_geom]; ring
      _ = m k * ((1 / ‖q i - q k‖ ^ 3 - 1 / ‖q j - q k‖ ^ 3) *
            (‖q j - q k‖ ^ 2 - ‖q i - q k‖ ^ 2)) := by dsimp [S]; ring_nf
  rw [← hZ_comb]; exact (eq_div_iff hnorm_sq_pos.ne').mp rfl |>.symm.trans (by ring)

private lemma inv_cube_diff_mul_sq_diff_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (1 / a ^ 3 - 1 / b ^ 3) * (b ^ 2 - a ^ 2) := by
  rw [show (1 / a ^ 3 - 1 / b ^ 3) * (b ^ 2 - a ^ 2) = (b - a) ^ 2 *
    (b ^ 2 + a * b + a ^ 2) * (a + b) / (a ^ 3 * b ^ 3) by field_simp [ha.ne', hb.ne']; ring]
  positivity

private lemma inv_cube_diff_mul_sq_diff_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / a ^ 3 - 1 / b ^ 3) * (b ^ 2 - a ^ 2) = 0 ↔ a = b := by
  rw [show (1 / a ^ 3 - 1 / b ^ 3) * (b ^ 2 - a ^ 2) = (b - a) ^ 2 *
      (b ^ 2 + a * b + a ^ 2) * (a + b) / (a ^ 3 * b ^ 3) by field_simp [ha.ne', hb.ne']; ring,
    div_eq_zero_iff]
  have hden : a ^ 3 * b ^ 3 ≠ 0 := by positivity
  have hpos1 : 0 < b ^ 2 + a * b + a ^ 2 := by positivity
  have hpos2 : 0 < a + b := by positivity
  simp [hden, hpos1.ne', hpos2.ne', sub_eq_zero, eq_comm]

/-- **Albouy–Moeckel pair positivity**: for any positive-mass central configuration on a real
inner-product space and distinct indices $i \ne j$,
$Z_{ii} + Z_{jj} - Z_{ij} - Z_{ji} \ge 0$. -/
theorem shiftedWintnerConley_diag_add_sub_offdiag_nonneg {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) {i j : Fin N} (hij : i ≠ j) :
    0 ≤ shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
      shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i := by
  rw [albouy_moeckel_pair_identity (totalMass_ne_zero (Fin.pos i) hm) hq hij]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hm k).le
    (inv_cube_diff_mul_sq_diff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne
        (Finset.mem_erase.mp hk).1.symm)))))

/-- Equality characterization in Albouy–Moeckel pair positivity: for $i \ne j$,
$Z_{ii} + Z_{jj} - Z_{ij} - Z_{ji} = 0$ if and only if every remaining body $k \notin \{i, j\}$
lies equidistant from $q_i$ and $q_j$. -/
theorem shiftedWintnerConley_diag_add_sub_offdiag_eq_zero_iff {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    {i j : Fin N} (hij : i ≠ j) :
    shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
        shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i = 0 ↔
      ∀ k, k ≠ i → k ≠ j → ‖q i - q k‖ = ‖q j - q k‖ := by
  have hij_pos : 0 < 1 / ‖q i - q j‖ ^ 2 := by
    have : 0 < ‖q i - q j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hij))
    positivity
  rw [albouy_moeckel_pair_identity (totalMass_ne_zero (Fin.pos i) hm) hq hij, mul_eq_zero,
    or_iff_right hij_pos.ne', Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ mul_nonneg (hm k).le
      (inv_cube_diff_mul_sq_diff_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm)))
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne
          (Finset.mem_erase.mp hk).1.symm))))]
  refine ⟨fun h k hki hkj ↦ ?_, fun h k hk ↦ by
    rw [h k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1,
      sub_self, zero_mul, mul_zero]⟩
  have h0 := h k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
  rw [mul_eq_zero, or_iff_right (hm k).ne'] at h0
  exact (inv_cube_diff_mul_sq_diff_eq_zero_iff
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hki.symm)))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hkj.symm)))).mp h0

end AlbouyMoeckel

section TraceAndEquilateral

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]

private lemma trace_shiftedWintnerConley_eq_sum_pairs {m : Fin N → ℝ} (hm : totalMass m ≠ 0)
    (q : Fin N → E) (lam : ℝ) :
    2 * (N : ℝ) * (shiftedWintnerConley m q lam).trace =
      ∑ i, ∑ j, (shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
        shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i) := by
  let Z := shiftedWintnerConley m q lam
  have hcol : ∀ j, ∑ i, Z i j = 0 := fun j ↦ by
    simpa [Matrix.vecMul_apply, dotProduct, Matrix.col_apply] using
      congr_fun (ones_vecMul_shiftedWintnerConley hm q lam) j
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, (Z i i + Z j j - Z i j - Z j i) =
      (∑ i : Fin N, ∑ _j : Fin N, Z i i) + (∑ _i : Fin N, ∑ j : Fin N, Z j j) -
        (∑ i : Fin N, ∑ j : Fin N, Z i j) - (∑ i : Fin N, ∑ j : Fin N, Z j i) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change 2 * (N : ℝ) * Z.trace = _
  rw [hsplit, show ∑ i : Fin N, ∑ _j : Fin N, Z i i = (N : ℝ) * Z.trace by
      simp [← Finset.mul_sum, Matrix.trace, Matrix.diag],
    show ∑ _i : Fin N, ∑ j : Fin N, Z j j = (N : ℝ) * Z.trace by
      rw [Finset.sum_comm]; simp [← Finset.mul_sum, Matrix.trace, Matrix.diag],
    show ∑ i : Fin N, ∑ j : Fin N, Z i j = 0 by
      rw [Finset.sum_comm (f := fun i j ↦ Z i j)]; exact Finset.sum_eq_zero fun j _ ↦ hcol j,
    Finset.sum_eq_zero fun i _ ↦ hcol i]; ring

section InnerProductTrace

variable [InnerProductSpace ℝ E]

/-- **Nonnegativity of trace**: for any positive-mass central configuration on a real inner-product
space, $\mathrm{tr}\, Z(m, q, \lambda) \ge 0$. -/
theorem trace_shiftedWintnerConley_nonneg {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    0 ≤ (shiftedWintnerConley m q lam).trace := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Matrix.trace]
  · have hsum := trace_shiftedWintnerConley_eq_sum_pairs (totalMass_ne_zero hN hm) q lam
    have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N,
        (shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
          shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; ring_nf; rfl
        · exact shiftedWintnerConley_diag_add_sub_offdiag_nonneg hm hq hij
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    nlinarith

/-- For a positive-mass central configuration on a real inner-product space,
$\mathrm{tr}\, Z(m, q, \lambda) = 0$ if and only if $q$ is a regular (equilateral) simplex. -/
theorem trace_shiftedWintnerConley_eq_zero_iff {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    (shiftedWintnerConley m q lam).trace = 0 ↔
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ by simp [Matrix.trace]⟩
  · have hM := totalMass_ne_zero hN hm
    have h2N : (2 : ℝ) * (N : ℝ) ≠ 0 := by positivity
    have hpair_nonneg : ∀ i j : Fin N,
        0 ≤ shiftedWintnerConley m q lam i i + shiftedWintnerConley m q lam j j -
          shiftedWintnerConley m q lam i j - shiftedWintnerConley m q lam j i := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; ring_nf; rfl
      · exact shiftedWintnerConley_diag_add_sub_offdiag_nonneg hm hq hij
    have htr_iff : (shiftedWintnerConley m q lam).trace = 0 ↔
        ∀ i j : Fin N, i ≠ j → ∀ r : Fin N,
          r ≠ i → r ≠ j → ‖q i - q r‖ = ‖q j - q r‖ := by
      rw [← mul_eq_zero_iff_right h2N, mul_comm _ (2 * (N : ℝ)),
        trace_shiftedWintnerConley_eq_sum_pairs hM q lam,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hpair_nonneg i j]
      refine ⟨fun h i j hij ↦
        (shiftedWintnerConley_diag_add_sub_offdiag_eq_zero_iff hm hq hij).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hpair_nonneg i j).mp
            (h i (Finset.mem_univ i)) j (Finset.mem_univ j)), fun h i _ ↦ ?_⟩
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; ring
      · exact (shiftedWintnerConley_diag_add_sub_offdiag_eq_zero_iff hm hq hij).mpr (h i j hij)
    rw [htr_iff]
    refine ⟨fun heq i j k l hij hkl ↦ ?_,
      fun heq i j _ r hri hrj ↦ heq i r j r hri.symm hrj.symm⟩
    have h3 : ∀ a b c : Fin N, a ≠ b → c ≠ b → ‖q a - q b‖ = ‖q c - q b‖ :=
      fun a b c hab hcb ↦ by
        by_cases hac : a = c
        · subst hac; rfl
        · exact heq a c hac b hab.symm hcb.symm
    by_cases hjl : j = l
    · subst hjl; exact h3 i j k hij hkl
    · exact (h3 i j l hij (Ne.symm hjl)).trans ((norm_sub_rev _ _).trans (h3 j l k hjl hkl))

/-- For a positive-mass central configuration on a real inner-product space, $Z(m, q, \lambda) = 0$
if and only if $q$ is a regular (equilateral) simplex. -/
theorem shiftedWintnerConley_eq_zero_iff_equilateral {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam) :
    shiftedWintnerConley m q lam = 0 ↔
      ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖ := by
  constructor
  · intro hZ; rw [← trace_shiftedWintnerConley_eq_zero_iff hm hq, hZ, Matrix.trace_zero]
  · intro heq
    rcases Nat.lt_or_ge N 2 with hN2 | hN2
    · ext i j; have hij : i = j := by omega
      subst hij; rw [Matrix.zero_apply,
        shiftedWintnerConley_apply_self_eq_sum (totalMass_ne_zero (Fin.pos i) hm)]
      simp [show Finset.univ.erase i = ∅ by ext k; simp; omega]
    · have hM := totalMass_ne_zero (by omega) hm
      let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
      have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
      let d := ‖q i₀ - q i₁‖
      have hdist : ∀ a b : Fin N, a ≠ b → ‖q a - q b‖ = d :=
        fun a b hab ↦ heq a b i₀ i₁ hab h01
      let α : ℝ := 1 / d ^ 3 - lam / totalMass m
      have hpw := (isCentralConfigWith_iff_pairwise hM).mp hq
      have hsum_bary : ∀ a : Fin N, ∑ k ∈ Finset.univ.erase a, m k • (q k - q a) =
          totalMass m • (barycenter m q - q a) := fun a ↦ by
        have her := Finset.add_sum_erase Finset.univ
          (fun k ↦ m k • (q k - q a)) (Finset.mem_univ a)
        rw [sub_self, smul_zero, zero_add] at her; rw [her]
        rw [show ∑ k : Fin N, m k • (q k - q a) =
            ∑ k : Fin N, m k • (q k - barycenter m q) +
              ∑ k : Fin N, m k • (barycenter m q - q a) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, sub_add_sub_cancel],
          ← Finset.sum_smul, totalMass_def, sum_smul_sub_barycenter hM, zero_add]
      have h_bary_zero : ∀ a : Fin N, (α * totalMass m) • (barycenter m q - q a) = 0 :=
        fun a ↦ by
          rw [← smul_smul, ← hsum_bary a, ← hpw.2 a, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hdist a k (Finset.mem_erase.mp hk).1.symm, smul_smul]; congr 1; dsimp [α]; ring
      have hdiff : (α * totalMass m) • (q i₁ - q i₀) = 0 := by
        have hsub := congr_arg₂ (· - ·) (h_bary_zero i₀) (h_bary_zero i₁)
        rw [sub_zero, ← smul_sub, sub_sub_sub_cancel_left] at hsub; exact hsub
      rw [smul_eq_zero, mul_eq_zero] at hdiff
      have hα : α = 0 := (hdiff.resolve_right
        (sub_ne_zero.mpr (hq.isCollisionFree.ne h01.symm))).resolve_right hM
      ext i j
      by_cases hij : i = j
      · subst hij; rw [shiftedWintnerConley_apply_self_eq_sum hM, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [hdist i k (Finset.mem_erase.mp hk).1.symm]; change _ * α = 0; rw [hα, mul_zero]
      · rw [shiftedWintnerConley_apply_ne m q lam hij, Matrix.zero_apply, hdist i j hij]
        change _ * α = 0; rw [hα, mul_zero]

/-- Any collision-free equilateral configuration $q : \mathrm{Fin}\, N \to E$ in a real
inner-product space is affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_of_equilateral {q : Fin N → E} (hq : IsCollisionFree q)
    (heq : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖) :
    AffineIndependent ℝ q := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact affineIndependent_of_subsingleton ℝ q
  · let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
    let d : ℝ := ‖q i₀ - q i₁‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.ne h01))
    have hdist : ∀ a b : Fin N, a ≠ b → ‖q a - q b‖ = d :=
      fun a b hab ↦ heq a b i₀ i₁ hab h01
    rw [affineIndependent_iff_linearIndependent_vsub ℝ q i₀, Fintype.linearIndependent_iff]
    intro c hc
    have hinner_jk : ∀ j k : { j : Fin N // j ≠ i₀ },
        ⟪q j.val - q i₀, q k.val - q i₀⟫_ℝ = if j = k then d ^ 2 else d ^ 2 / 2 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk; simp [hdist j.val i₀ j.property]
      · have hne : j.val ≠ k.val := fun h ↦ hjk (Subtype.ext h)
        have hsq := norm_sub_sq_real (q j.val - q i₀) (q k.val - q i₀)
        rw [show (q j.val - q i₀) - (q k.val - q i₀) = q j.val - q k.val by abel,
          hdist j.val k.val hne, hdist j.val i₀ j.property, hdist k.val i₀ k.property] at hsq
        simp [hjk]; linarith
    have h0 : ⟪∑ j : { j : Fin N // j ≠ i₀ }, c j • (q j.val -ᵥ q i₀),
        ∑ k : { j : Fin N // j ≠ i₀ }, c k • (q k.val -ᵥ q i₀)⟫_ℝ = 0 := by
      rw [hc, inner_zero_left]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      vsub_eq_sub, hinner_jk] at h0
    have hcomb : ∑ j : { j : Fin N // j ≠ i₀ }, ∑ k : { j : Fin N // j ≠ i₀ },
        c j * (c k * if k = j then d ^ 2 else d ^ 2 / 2) =
        (d ^ 2 / 2) * ((∑ j, c j ^ 2) + (∑ j, c j) ^ 2) := by
      have hsplit : ∀ j k : { j : Fin N // j ≠ i₀ },
          c j * (c k * if k = j then d ^ 2 else d ^ 2 / 2) =
            (if k = j then c j ^ 2 * (d ^ 2 / 2) else 0) + c j * (c k * (d ^ 2 / 2)) :=
        fun j k ↦ by by_cases h : k = j <;> [simp [h]; simp [h]]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hcomb, mul_eq_zero] at h0
    have hsq0 : (∑ j, c j ^ 2) + (∑ j, c j) ^ 2 = 0 := h0.resolve_left (by positivity)
    have hsum0 : ∑ j : { j : Fin N // j ≠ i₀ }, c j ^ 2 = 0 := by
      nlinarith [Finset.sum_nonneg (s := Finset.univ)
        fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg (c j),
        sq_nonneg (∑ j : { j : Fin N // j ≠ i₀ }, c j)]
    intro j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).mp
      hsum0 j (Finset.mem_univ j))

/-- Any collision-free equilateral configuration $q : \mathrm{Fin}\, N \to E$ in a real
inner-product space has affine configuration dimension $N - 1$. -/
theorem configDim_eq_of_equilateral {q : Fin N → E} (hq : IsCollisionFree q)
    (heq : ∀ i j k l : Fin N, i ≠ j → k ≠ l → ‖q i - q j‖ = ‖q k - q l‖) :
    configDim q = N - 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [configDim_def, Set.range_eq_empty q]
  · rw [configDim_def]
    exact (affineIndependent_of_equilateral hq heq).finrank_vectorSpan
      (by rw [Fintype.card_fin]; omega)

end InnerProductTrace

end TraceAndEquilateral

section ConleyCollinear

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_collinear_coord (hN : 2 ≤ N) {q : Fin N → E} (hcf : IsCollisionFree q)
    (hcol : configDim q ≤ 1) :
    ∃ (v : E) (φ : E →ₗ[ℝ] ℝ), 0 < ‖v‖ ∧
      (∀ a b : Fin N, ‖q a - q b‖ = |φ (q a) - φ (q b)| * ‖v‖) ∧
      Function.Injective (fun i ↦ φ (q i)) := by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let v : E := q i₁ - q i₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (hcf.ne h01.symm)
  have hspan_le : Submodule.span ℝ {v} ≤ vectorSpan ℝ (Set.range q) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i₁) (Set.mem_range_self i₀)))
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv_ne
  have hdim_ge : 1 ≤ configDim q := by
    rw [configDim_def, ← hfin_span]; exact Submodule.finrank_mono hspan_le
  have hfin_V : Module.Finite ℝ (vectorSpan ℝ (Set.range q)) := Module.Finite.iff_fg.mpr <| by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ q i₀]
    exact Submodule.fg_span (Set.finite_range _)
  have hspan_eq : Submodule.span ℝ {v} = vectorSpan ℝ (Set.range q) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_span, ← configDim_def]; omega)
  obtain ⟨f, hf⟩ : ∃ f : E →ₗ[ℝ] ℝ, f v ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hv_ne ((Module.forall_dual_apply_eq_zero_iff ℝ v).mp hnone)
  let φ : E →ₗ[ℝ] ℝ := (f v)⁻¹ • f
  have hφv : φ v = 1 := by simp [φ, smul_eq_mul, inv_mul_cancel₀ hf]
  have hnorm_q : ∀ a b : Fin N, ‖q a - q b‖ = |φ (q a) - φ (q b)| * ‖v‖ :=
    fun a b ↦ by
      have hmem : q a - q b ∈ vectorSpan ℝ (Set.range q) :=
        vsub_mem_vectorSpan ℝ (Set.mem_range_self a) (Set.mem_range_self b)
      rw [← hspan_eq, Submodule.mem_span_singleton] at hmem; obtain ⟨r, hr⟩ := hmem
      have hrx : r = φ (q a) - φ (q b) := by
        simpa [map_smul, smul_eq_mul, hφv, map_sub] using congr_arg φ hr
      rw [← hr, hrx, norm_smul, Real.norm_eq_abs]
  refine ⟨v, φ, norm_pos_iff.mpr hv_ne, hnorm_q, fun a b hab ↦ ?_⟩
  by_contra hne
  have h0 : ‖q a - q b‖ = 0 := by
    rw [hnorm_q]; dsimp only at hab; rw [hab, sub_self, abs_zero, zero_mul]
  rw [norm_eq_zero, sub_eq_zero] at h0; exact hcf.ne hne h0

omit [NormedSpace ℝ E] in
private lemma exists_collinear_slope_witness (hN : 2 ≤ N) {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} (lam : ℝ) {v : E} (hv_pos : 0 < ‖v‖)
    {x : Fin N → ℝ} (hnorm_q : ∀ a b : Fin N, ‖q a - q b‖ = |x a - x b| * ‖v‖)
    (hx_inj : Function.Injective x) (ζ : Fin N → ℝ) :
    ∃ p r : Fin N, x p < x r ∧
      (let M := (ζ r - ζ p) / (x r - x p)
      let η := fun i ↦ ζ i - M * x i
      let S := fun a b ↦ 1 / ‖q a - q b‖ ^ 3 - lam / totalMass m
      η r = η p ∧ (∀ a b : Fin N, x a ≤ x b → η b ≤ η a) ∧
      (∀ i : Fin N, 0 ≤ m i * S r i * (η p - η i) - m i * S p i * (η p - η i) ∧
        (m i * S r i * (η p - η i) - m i * S p i * (η p - η i) = 0 → η i = η p))) := by
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let P : Finset (Fin N × Fin N) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ x p.1 < x p.2
  have hP_ne : P.Nonempty := by
    rcases lt_trichotomy (x i₀) (x i₁) with hlt | heq | hgt
    · exact ⟨(i₀, i₁), by simp [P, hlt]⟩
    · exact absurd (hx_inj heq) h01
    · exact ⟨(i₁, i₀), by simp [P, hgt]⟩
  let s : Fin N × Fin N → ℝ := fun p ↦ (ζ p.2 - ζ p.1) / (x p.2 - x p.1)
  obtain ⟨⟨p, r⟩, hpr_mem, hpr_max⟩ := Finset.exists_max_image P s hP_ne
  have hpr_lt : x p < x r := (Finset.mem_filter.mp hpr_mem).2
  let M : ℝ := s (p, r); let η : Fin N → ℝ := fun i ↦ ζ i - M * x i
  have hη_anti : ∀ a b : Fin N, x a ≤ x b → η b ≤ η a := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with heq | hlt
    · rw [hx_inj heq]
    · have hmul : ζ b - ζ a ≤ M * (x b - x a) :=
        (div_le_iff₀ (sub_pos.mpr hlt)).mp (hpr_max (a, b) (by simp [P, hlt]))
      dsimp [η]; linarith
  have hc_r : η r = η p := by
    have hmul : M * (x r - x p) = ζ r - ζ p := div_mul_cancel₀ _ (sub_pos.mpr hpr_lt).ne'
    dsimp [η]; linarith
  let S : Fin N → Fin N → ℝ := fun a b ↦ 1 / ‖q a - q b‖ ^ 3 - lam / totalMass m
  have hS_lt_left : ∀ i, x i < x p → S r i < S p i := fun i hlt_p ↦ by
    have hdist_lt : ‖q p - q i‖ < ‖q r - q i‖ := by
      rw [hnorm_q p i, hnorm_q r i]
      refine mul_lt_mul_of_pos_right ?_ hv_pos
      rw [abs_of_pos (sub_pos.mpr hlt_p), abs_of_pos (sub_pos.mpr (hlt_p.trans hpr_lt))]; linarith
    have hpos_pi : 0 < ‖q p - q i‖ := by
      rw [hnorm_q p i]; exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hlt_p.ne')) hv_pos
    have hpow : ‖q p - q i‖ ^ 3 < ‖q r - q i‖ ^ 3 := by gcongr
    dsimp [S]; linarith [one_div_lt_one_div_of_lt (pow_pos hpos_pi 3) hpow]
  have hS_lt_right : ∀ i, x r < x i → S p i < S r i := fun i hgt_r ↦ by
    have hdist_lt : ‖q r - q i‖ < ‖q p - q i‖ := by
      rw [hnorm_q r i, hnorm_q p i]
      refine mul_lt_mul_of_pos_right ?_ hv_pos
      rw [abs_of_neg (sub_neg.mpr hgt_r), abs_of_neg (sub_neg.mpr (hpr_lt.trans hgt_r))]; linarith
    have hpos_ri : 0 < ‖q r - q i‖ := by
      rw [hnorm_q r i]; exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hgt_r.ne)) hv_pos
    have hpow : ‖q r - q i‖ ^ 3 < ‖q p - q i‖ ^ 3 := by gcongr
    dsimp [S]; linarith [one_div_lt_one_div_of_lt (pow_pos hpos_ri 3) hpow]
  refine ⟨p, r, hpr_lt, hc_r, hη_anti, fun i ↦ ?_⟩
  change 0 ≤ m i * S r i * (η p - η i) - m i * S p i * (η p - η i) ∧
    (m i * S r i * (η p - η i) - m i * S p i * (η p - η i) = 0 → η i = η p)
  rcases lt_or_ge (x i) (x p) with hlt_p | hge_p
  · have hS_lt := hS_lt_left i hlt_p
    rw [show m i * S r i * (η p - η i) - m i * S p i * (η p - η i) =
        m i * (S p i - S r i) * (η i - η p) by ring]
    refine ⟨mul_nonneg (mul_nonneg (hm i).le (sub_nonneg.mpr hS_lt.le))
      (sub_nonneg.mpr (hη_anti i p hlt_p.le)), fun hi0 ↦ ?_⟩
    rw [mul_eq_zero] at hi0
    linarith [hi0.resolve_left (mul_ne_zero (hm i).ne' (sub_ne_zero.mpr hS_lt.ne'))]
  · rcases le_or_gt (x i) (x r) with hle_r | hgt_r
    · have hη_eq : η i = η p :=
        le_antisymm (hη_anti p i hge_p) (by rw [← hc_r]; exact hη_anti i r hle_r)
      rw [hη_eq, sub_self, mul_zero, mul_zero, sub_self]; exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have hS_lt := hS_lt_right i hgt_r
      rw [show m i * S r i * (η p - η i) - m i * S p i * (η p - η i) =
          m i * (S r i - S p i) * (η p - η i) by ring]
      refine ⟨mul_nonneg (mul_nonneg (hm i).le (sub_nonneg.mpr hS_lt.le))
        (sub_nonneg.mpr (by rw [← hc_r]; exact hη_anti r i hgt_r.le)), fun hi0 ↦ ?_⟩
      rw [mul_eq_zero] at hi0
      linarith [hi0.resolve_left (mul_ne_zero (hm i).ne' (sub_ne_zero.mpr hS_lt.ne'))]

omit [NormedSpace ℝ E] in
private lemma sum_mass_mul_S_mul_sub_eq_vecMul
    {m : Fin N → ℝ} (hm : totalMass m ≠ 0) (q : Fin N → E) (lam : ℝ)
    (η : Fin N → ℝ) {a : Fin N} {c : ℝ} (ha : η a = c) :
    ∑ i : Fin N, m i * (1 / ‖q a - q i‖ ^ 3 - lam / totalMass m) * (c - η i) =
      (η ᵥ* shiftedWintnerConley m q lam) a := by
  rw [vecMul_shiftedWintnerConley_apply hm, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  simp only [ha, sub_self, mul_zero, zero_add]

/-- **Conley's collinear left-kernel rigidity**: for any collinear positive-mass central
configuration ($N \ge 1$), every left-kernel vector of $Z(m, q, \lambda)$ is an affine
functional of the positions. -/
theorem not_exists_nontrivial_leftKer_of_collinear {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 1 ≤ N) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hcol : configDim q ≤ 1) :
    ∀ ζ : Fin N → ℝ, ζ ᵥ* shiftedWintnerConley m q lam = 0 →
      ∃ (c : ℝ) (φ : E →ₗ[ℝ] ℝ), ζ = fun i ↦ c + φ (q i) := by
  intro ζ hζ
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    exact ⟨ζ 0, 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩
  · have hM := totalMass_ne_zero (by omega) hm
    obtain ⟨v, φ, hv_pos, hnorm_q, hx_inj⟩ :=
      exists_collinear_coord hN2 hq.isCollisionFree hcol
    let x : Fin N → ℝ := fun i ↦ φ (q i)
    obtain ⟨p, r, _, hc_r, _, hterm⟩ :=
      exists_collinear_slope_witness hN2 hm lam hv_pos hnorm_q hx_inj ζ
    let M : ℝ := (ζ r - ζ p) / (x r - x p); let η : Fin N → ℝ := fun i ↦ ζ i - M * x i
    have hη_ker : η ᵥ* shiftedWintnerConley m q lam = 0 := by
      have hx_ker := ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hq).2 φ
      have hsplit : η = ζ - M • x := by ext i; simp [η]
      rw [hsplit, Matrix.sub_vecMul, Matrix.smul_vecMul, hζ, hx_ker, smul_zero, sub_zero]
    have hdiff_sum : ∑ i : Fin N,
        (m i * (1 / ‖q r - q i‖ ^ 3 - lam / totalMass m) * (η p - η i) -
          m i * (1 / ‖q p - q i‖ ^ 3 - lam / totalMass m) * (η p - η i)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_mass_mul_S_mul_sub_eq_vecMul hM q lam η hc_r,
        sum_mass_mul_S_mul_sub_eq_vecMul hM q lam η rfl, hη_ker]; simp
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hterm i).1] at hdiff_sum
    refine ⟨η p, M • φ, funext fun i ↦ ?_⟩
    have hi := (hterm i).2 (hdiff_sum i (Finset.mem_univ i)); dsimp [η] at hi; simp; linarith

/-- **Conley's collinear rank equality**: for any collinear positive-mass central configuration
($N \ge 1$), $\mathrm{rank}\, Z(m, q, \lambda) + \dim \mathrm{aff}(q) = N - 1$. -/
theorem rank_shiftedWintnerConley_of_collinear {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (hN : 1 ≤ N) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hcol : configDim q ≤ 1) :
    (shiftedWintnerConley m q lam).rank + configDim q = N - 1 := by
  have hle := rank_shiftedWintnerConley_add_configDim_le hm hN hq
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · omega
  · by_contra hne
    have hle2 : (shiftedWintnerConley m q lam).rank + configDim q ≤ N - 2 := by omega
    obtain ⟨ζ, hζ_ker, hζ_not⟩ := (exists_nontrivial_leftKer_iff hm hN2 hq).mpr hle2
    exact hζ_not (not_exists_nontrivial_leftKer_of_collinear hm hN hq hcol ζ hζ_ker)

private lemma pos_slope_of_antitone_orth (hN : 2 ≤ N) {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {x ζ : Fin N → ℝ} (hζ_ne : ζ ≠ 0) (hsum_ζ : ∑ j, m j * ζ j = 0)
    (hsum_xζ : ∑ j, m j * x j * ζ j = 0)
    (hanti : ∀ a b, x a ≤ x b → ζ b ≤ ζ a) : False := by
  let S_pos := Finset.univ.filter fun i : Fin N ↦ 0 ≤ ζ i
  have hS_pos_ne : S_pos.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hlt0 : ∀ i : Fin N, m i * ζ i < 0 := fun i ↦ mul_neg_of_pos_of_neg (hm i) (by
      by_contra hge; push Not at hge
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
        (hempty ▸ Finset.notMem_empty i))
    have := Finset.sum_neg (fun i _ ↦ hlt0 i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩; linarith
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image S_pos x hS_pos_ne
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin N, ζ j₁ < 0 := by
    by_contra hnone; push Not at hnone
    have hall0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hm i).le (hnone i)).mp hsum_ζ
    exact hζ_ne (funext fun i ↦
      (mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hm i).ne')
  have hterm_nonpos : ∀ i : Fin N, m i * (x i - x k₀) * ζ i ≤ 0 := fun i ↦ by
    by_cases hi : 0 ≤ ζ i
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hm i).le
        (sub_nonpos.mpr (hk₀_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)))) hi
    · push Not at hi
      have hx_lt : x k₀ < x i := by
        by_contra hle; push Not at hle
        have := hanti i k₀ hle
        have hk₀_nonneg : 0 ≤ ζ k₀ := (Finset.mem_filter.mp hk₀_mem).2; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hm i).le (sub_pos.mpr hx_lt).le) hi.le
  have hj₁_lt : m j₁ * (x j₁ - x k₀) * ζ j₁ < 0 := by
    have hx_lt : x k₀ < x j₁ := by
      by_contra hle; push Not at hle
      have := hanti j₁ k₀ hle
      have hk₀_nonneg : 0 ≤ ζ k₀ := (Finset.mem_filter.mp hk₀_mem).2; linarith
    exact mul_neg_of_pos_of_neg (mul_pos (hm j₁) (sub_pos.mpr hx_lt)) hj₁
  have hsum_neg := (Finset.sum_lt_sum (fun i _ ↦ hterm_nonpos i)
    ⟨j₁, Finset.mem_univ j₁, hj₁_lt⟩).trans_eq Finset.sum_const_zero
  have hsum_zero : ∑ i : Fin N, m i * (x i - x k₀) * ζ i = 0 := by
    rw [show ∑ i : Fin N, m i * (x i - x k₀) * ζ i =
        (∑ i : Fin N, m i * x i * ζ i) - x k₀ * ∑ i : Fin N, m i * ζ i by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring, hsum_xζ, hsum_ζ, mul_zero, sub_zero]
  linarith

/-- **Conley's collinear positive-semidefiniteness theorem**: for any collinear positive-mass
central configuration, $Z(m, q, \lambda) \, \mathrm{diag}(m)$ is positive semidefinite. -/
theorem posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) {q : Fin N → E} {lam : ℝ} (hq : IsCentralConfigWith m q lam)
    (hcol : configDim q ≤ 1) :
    (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef := by
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl
    · rw [show shiftedWintnerConley m q lam * Matrix.diagonal m = 0 from
        Matrix.ext fun i ↦ Fin.elim0 i]; exact Matrix.PosSemidef.zero
    · have hZ0 : shiftedWintnerConley m q lam = 0 := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.zero_apply,
          shiftedWintnerConley_apply_self_eq_sum (totalMass_ne_zero (by omega) hm)]; simp
      rw [hZ0, Matrix.zero_mul]; exact Matrix.PosSemidef.zero
  · have hM := totalMass_ne_zero (by omega) hm
    let Z := shiftedWintnerConley m q lam; let A := Z * Matrix.diagonal m
    have hA_symm : A.IsSymm := isSymm_shiftedWintnerConley_mul_diagonal m q lam
    let Dsqrt : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun k ↦ Real.sqrt (m k))
    let Dinv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun k ↦ (Real.sqrt (m k))⁻¹)
    let B : Matrix (Fin N) (Fin N) ℝ := Dinv * A * Dinv
    have hD_mul : Dsqrt * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext k
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hm k)).ne'
    have hDs : Dsqrtᴴ = Dsqrt := by simp [Dsqrt]
    have hA_eq : A = Dsqrtᴴ * B * Dsqrt := by
      have hD_mul' : Dinv * Dsqrt = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext k
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hm k)).ne'
      rw [hDs]; dsimp [B]
      calc A = (Dsqrt * Dinv) * A * (Dinv * Dsqrt) := by
            rw [hD_mul, hD_mul', Matrix.one_mul, Matrix.mul_one]
        _ = Dsqrt * (Dinv * A * Dinv) * Dsqrt := by simp only [Matrix.mul_assoc]
    have hB_herm : B.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; change Bᵀ = B; dsimp [B]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, hA_symm.eq,
        ← Matrix.mul_assoc]
    suffices hB_psd : B.PosSemidef by
      change A.PosSemidef; rw [hA_eq]; exact hB_psd.conjTranspose_mul_mul_same Dsqrt
    by_contra hnot_psd
    rw [hB_herm.posSemidef_iff_eigenvalues_nonneg, Pi.le_def] at hnot_psd
    push Not at hnot_psd; obtain ⟨j₀, hν⟩ := hnot_psd
    change hB_herm.eigenvalues j₀ < 0 at hν
    let ν := hB_herm.eigenvalues j₀; let y : Fin N → ℝ := ⇑(hB_herm.eigenvectorBasis j₀)
    have hy_ne : y ≠ 0 := fun hy0 ↦ by
      have h1 : ‖hB_herm.eigenvectorBasis j₀‖ = 1 :=
        hB_herm.eigenvectorBasis.orthonormal.1 j₀
      rw [show hB_herm.eigenvectorBasis j₀ = 0 from by ext k; exact congr_fun hy0 k,
        norm_zero] at h1
      norm_num at h1
    let ζ : Fin N → ℝ := Dinv *ᵥ y
    have hDζ : Dsqrt *ᵥ ζ = y := by
      dsimp [ζ]; rw [Matrix.mulVec_mulVec, hD_mul, Matrix.one_mulVec]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ hy_ne (by rw [← hDζ, h0, Matrix.mulVec_zero])
    have hAζ : A *ᵥ ζ = ν • (Dsqrt *ᵥ y) := by
      rw [hA_eq, hDs, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hDζ, hB_herm.mulVec_eigenvectorBasis j₀, Matrix.mulVec_smul]
    have hζ_eig : ζ ᵥ* shiftedWintnerConley m q lam = ν • ζ := by
      ext k
      have hlhs : (A *ᵥ ζ) k = m k * (ζ ᵥ* shiftedWintnerConley m q lam) k := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMul_apply, Matrix.col_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hA_symm.apply j k]; simp only [A, Z, Matrix.mul_diagonal]; ring
      have hrhs : (ν • (Dsqrt *ᵥ y)) k = m k * (ν * ζ k) := by
        simp only [Pi.smul_apply, smul_eq_mul, Dsqrt, ζ, Dinv, Matrix.mulVec_diagonal]
        have hpos := (Real.sqrt_pos.mpr (hm k)).ne'
        calc ν * (Real.sqrt (m k) * y k)
            = (Real.sqrt (m k) * Real.sqrt (m k)) * (ν * ((Real.sqrt (m k))⁻¹ * y k)) := by
              field_simp [hpos]
          _ = m k * (ν * ((Real.sqrt (m k))⁻¹ * y k)) := by rw [Real.mul_self_sqrt (hm k).le]
      exact mul_left_cancel₀ (hm k).ne' (hlhs.symm.trans ((congr_fun hAζ k).trans hrhs))
    obtain ⟨v, φ, hv_pos, hnorm_q, hx_inj⟩ :=
      exists_collinear_coord hN2 hq.isCollisionFree hcol
    let x : Fin N → ℝ := fun i ↦ φ (q i)
    have hsum_ζ : ∑ j, m j * ζ j = 0 := by
      have hdot := dotProduct_vecMul_shiftedWintnerConley_mul hM q lam ζ (fun _ ↦ 1)
      simp only [hζ_eig, Pi.smul_apply, smul_eq_mul, mul_one, sub_self, mul_zero,
        Finset.sum_const_zero] at hdot
      have hmul : ν * ∑ j, m j * ζ j = 0 := by
        rw [Finset.mul_sum]; convert hdot using 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact (mul_eq_zero.mp hmul).resolve_left hν.ne
    have hsum_xζ : ∑ j, m j * x j * ζ j = 0 := by
      have hx_ker := ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hq).2 φ
      have hdot1 := dotProduct_vecMul_shiftedWintnerConley_mul hM q lam x ζ
      have hdot2 := dotProduct_vecMul_shiftedWintnerConley_mul hM q lam ζ x
      simp only [show (fun i ↦ φ (q i)) = x from rfl] at hx_ker
      simp only [hx_ker, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero] at hdot1
      have hsym : ∑ i, ∑ j, m i * m j * (1 / ‖q i - q j‖ ^ 3 - lam / totalMass m) *
          (ζ i - ζ j) * (x i - x j) = 0 := by
        rw [← (mul_eq_zero.mp hdot1.symm).resolve_left (by norm_num)]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsym, mul_zero] at hdot2
      have hmul : ν * ∑ j, m j * x j * ζ j = 0 := by
        rw [Finset.mul_sum]; convert hdot2 using 1
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hζ_eig]; simp; ring
      exact (mul_eq_zero.mp hmul).resolve_left hν.ne
    obtain ⟨p, r, hpr_lt, hc_r, hη_anti, hterm⟩ :=
      exists_collinear_slope_witness hN2 hm lam hv_pos hnorm_q hx_inj ζ
    let M : ℝ := (ζ r - ζ p) / (x r - x p); let η : Fin N → ℝ := fun i ↦ ζ i - M * x i
    have hM_pos : 0 < M := by
      by_contra hM_le; push Not at hM_le
      exact pos_slope_of_antitone_orth hN2 hm hζ_ne hsum_ζ hsum_xζ fun a b hab ↦ by
        have h1 : η b ≤ η a := hη_anti a b hab
        have h2 : M * (x b - x a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM_le (sub_nonneg.mpr hab)
        dsimp [η] at h1; linarith
    have hη_eig : η ᵥ* shiftedWintnerConley m q lam = ν • ζ := by
      have hx_ker := ((isCentralConfigWith_iff_vecMul_shiftedWintnerConley hM).mp hq).2 φ
      have hsplit : η = ζ - M • x := by ext i; simp [η]
      rw [hsplit, Matrix.sub_vecMul, Matrix.smul_vecMul, hζ_eig, hx_ker, smul_zero, sub_zero]
    have hdiff_nonneg := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hterm i).1
    have hdiff_neg :
        ∑ i : Fin N, (m i * (1 / ‖q r - q i‖ ^ 3 - lam / totalMass m) * (η p - η i) -
          m i * (1 / ‖q p - q i‖ ^ 3 - lam / totalMass m) * (η p - η i)) < 0 := by
      have hM_eq : ζ r - ζ p = M * (x r - x p) :=
        (div_mul_cancel₀ _ (sub_pos.mpr hpr_lt).ne').symm
      rw [Finset.sum_sub_distrib, sum_mass_mul_S_mul_sub_eq_vecMul hM q lam η hc_r,
        sum_mass_mul_S_mul_sub_eq_vecMul hM q lam η rfl, hη_eig, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_sub, hM_eq]
      exact mul_neg_of_neg_of_pos hν (mul_pos hM_pos (sub_pos.mpr hpr_lt))
    linarith

end ConleyCollinear

section PerpendicularBisector

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Perpendicular-bisector collinearity obstruction**: in a non-collinear positive-mass central
configuration with $N \ge 4$, no $(N - 1)$ bodies can be collinear. -/
theorem not_subconfig_collinear_of_noncollinear_centralConfig {m : Fin N → ℝ}
    (hm : ∀ k, 0 < m k) (hN : 4 ≤ N) {q : Fin N → E} {lam : ℝ}
    (hq : IsCentralConfigWith m q lam) (hdim : 2 ≤ configDim q) (i₀ : Fin N) :
    ¬ (Collinear ℝ (Set.range (fun j : { j : Fin N // j ≠ i₀ } ↦ q j.val))) := by
  intro hcol; have hM := totalMass_ne_zero (by omega) hm
  let s₁ := Finset.univ.erase i₀
  have hs₁_card : s₁.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < s₁.card)
  have hs₂_card : (s₁.erase j₁).card = N - 2 := by
    rw [Finset.card_erase_of_mem hj₁, hs₁_card]; omega
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (by omega : 0 < (s₁.erase j₁).card)
  have hs₃_card : ((s₁.erase j₁).erase j₂).card = N - 3 := by
    rw [Finset.card_erase_of_mem hj₂, hs₂_card]; omega
  obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp
    (by omega : 0 < ((s₁.erase j₁).erase j₂).card)
  have hj₁_ne : j₁ ≠ i₀ := (Finset.mem_erase.mp hj₁).1
  have hj₂_ne1 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
  have hj₂_ne0 : j₂ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
  have hj₃_ne2 : j₃ ≠ j₂ := (Finset.mem_erase.mp hj₃).1
  have hj₃_ne1 : j₃ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃).2).1
  have hj₃_ne0 : j₃ ≠ i₀ :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃).2).2).1
  let v : E := q j₂ - q j₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (hq.isCollisionFree.ne hj₂_ne1)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let qsub : { j : Fin N // j ≠ i₀ } → E := fun j ↦ q j.val
  let V₀ := vectorSpan ℝ (Set.range qsub)
  have hspan_le : Submodule.span ℝ {v} ≤ V₀ := Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ
      (Set.mem_range_self (⟨j₂, hj₂_ne0⟩ : { j : Fin N // j ≠ i₀ }))
      (Set.mem_range_self (⟨j₁, hj₁_ne⟩ : { j : Fin N // j ≠ i₀ }))))
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv_ne
  have hfin_V₀ : Module.Finite ℝ V₀ := Module.Finite.iff_fg.mpr <| by
    change (vectorSpan ℝ (Set.range qsub)).FG
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ qsub ⟨j₁, hj₁_ne⟩]
    exact Submodule.fg_span (Set.finite_range _)
  have hspan_eq : Submodule.span ℝ {v} = V₀ := Submodule.eq_of_le_of_finrank_eq hspan_le
    (by rw [hfin_span]; exact (le_antisymm (collinear_iff_finrank_le_one.mp hcol)
      (by rw [← hfin_span]; exact Submodule.finrank_mono hspan_le)).symm)
  have hk_span : ∀ k : Fin N, k ≠ i₀ → ∃ r : ℝ, q k - q j₁ = r • v :=
    fun k hk ↦ by
      have hmem : q k - q j₁ ∈ V₀ := vsub_mem_vectorSpan ℝ
        (Set.mem_range_self (⟨k, hk⟩ : { j : Fin N // j ≠ i₀ }))
        (Set.mem_range_self (⟨j₁, hj₁_ne⟩ : { j : Fin N // j ≠ i₀ }))
      rw [← hspan_eq, Submodule.mem_span_singleton] at hmem
      exact ⟨hmem.choose, hmem.choose_spec.symm⟩
  have hi₀_not_span : q i₀ - q j₁ ∉ Submodule.span ℝ {v} := fun hi₀_mem ↦ by
    have hall : vectorSpan ℝ (Set.range q) ≤ Submodule.span ℝ {v} := by
      rw [vectorSpan_range_eq_span_range_vsub_right ℝ q j₁, Submodule.span_le]
      rintro _ ⟨k, rfl⟩; by_cases hk : k = i₀
      · subst hk; exact hi₀_mem
      · obtain ⟨r, hr⟩ := hk_span k hk; change q k - q j₁ ∈ Submodule.span ℝ {v}
        rw [hr]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton v))
    have hle1 : configDim q ≤ 1 := by
      rw [configDim_def, ← hfin_span]; exact Submodule.finrank_mono hall
    omega
  let c₀ : ℝ := ⟪q i₀ - q j₁, v⟫_ℝ / ‖v‖ ^ 2
  let n : E := (q i₀ - q j₁) - c₀ • v
  have hn_ne : n ≠ 0 := fun hn0 ↦ hi₀_not_span <| by
    rw [sub_eq_zero.mp hn0]
    exact Submodule.smul_mem _ c₀ (Submodule.subset_span (Set.mem_singleton v))
  have hn_sq_pos : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn_ne)
  have hvn : ⟪v, n⟫_ℝ = 0 := by
    dsimp [n, c₀]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm]; field_simp [hv_sq_pos.ne']; ring
  have hin : ⟪q i₀ - q j₁, n⟫_ℝ = ‖n‖ ^ 2 := by
    rw [show q i₀ - q j₁ = n + c₀ • v by simp [n], inner_add_left, real_inner_smul_left,
      hvn, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hpair_orth : ∀ k j : Fin N, k ≠ i₀ → j ≠ i₀ → ⟪q k - q j, n⟫_ℝ = 0 :=
    fun k j hk hj ↦ by
      obtain ⟨rk, hrk⟩ := hk_span k hk; obtain ⟨rj, hrj⟩ := hk_span j hj
      rw [show q k - q j = (rk - rj) • v by
        rw [show q k - q j = (q k - q j₁) - (q j - q j₁) by abel, hrk, hrj, sub_smul],
        real_inner_smul_left, hvn, mul_zero]
  have hdist_eq : ∀ j : Fin N, j ≠ i₀ → 1 / ‖q j - q i₀‖ ^ 3 = lam / totalMass m :=
    fun j hj ↦ by
      have h0 := congr_arg (fun w : E ↦ ⟪w, n⟫_ℝ)
        (((isCentralConfigWith_iff_pairwise hM).mp hq).2 j)
      rw [inner_zero_left, sum_inner,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)] at h0
      have hrest : ∑ k ∈ (Finset.univ.erase j).erase i₀,
          ⟪(m k * (1 / ‖q j - q k‖ ^ 3 - lam / totalMass m)) • (q k - q j), n⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [real_inner_smul_left, hpair_orth k j (Finset.mem_erase.mp hk).1 hj, mul_zero]
      rw [hrest, add_zero, real_inner_smul_left] at h0
      have hji_in : ⟪q i₀ - q j, n⟫_ℝ = ‖n‖ ^ 2 := by
        obtain ⟨rj, hrj⟩ := hk_span j hj
        rw [show q i₀ - q j = (q i₀ - q j₁) - rj • v by rw [← hrj]; abel, inner_sub_left,
          real_inner_smul_left, hvn, mul_zero, sub_zero, hin]
      rw [hji_in, mul_eq_zero, mul_eq_zero] at h0
      linarith [(h0.resolve_right hn_sq_pos.ne').resolve_left (hm i₀).ne']
  have hnorm_sq_eq : ∀ j : Fin N, j ≠ i₀ →
      ‖q j - q i₀‖ ^ 2 = ‖q j₁ - q i₀‖ ^ 2 := fun j hj ↦ by
    have hp1 : 0 < ‖q j - q i₀‖ ^ 3 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hj))) 3
    have hp2 : 0 < ‖q j₁ - q i₀‖ ^ 3 :=
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq.isCollisionFree.ne hj₁_ne))) 3
    have hcube : ‖q j - q i₀‖ ^ 3 = ‖q j₁ - q i₀‖ ^ 3 := by
      simpa [one_mul] using ((div_eq_div_iff hp1.ne' hp2.ne').mp
        ((hdist_eq j hj).trans (hdist_eq j₁ hj₁_ne).symm)).symm
    rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hcube]
  obtain ⟨r₂, hr₂⟩ := hk_span j₂ hj₂_ne0
  obtain ⟨r₃, hr₃⟩ := hk_span j₃ hj₃_ne0
  have hr₂_ne : r₂ ≠ 0 :=
    fun hr0 ↦ hq.isCollisionFree.ne hj₂_ne1 (sub_eq_zero.mp (by rw [hr₂, hr0, zero_smul]))
  have hr₃_ne : r₃ ≠ 0 :=
    fun hr0 ↦ hq.isCollisionFree.ne hj₃_ne1 (sub_eq_zero.mp (by rw [hr₃, hr0, zero_smul]))
  have hr₂₃_ne : r₂ ≠ r₃ :=
    fun heq ↦ hq.isCollisionFree.ne hj₃_ne2 <| sub_eq_zero.mp <| by
      rw [show q j₃ - q j₂ = (q j₃ - q j₁) - (q j₂ - q j₁) by abel, hr₃, hr₂, heq,
        sub_self]
  have hquad : ∀ r : ℝ, ‖(q j₁ - q i₀) + r • v‖ ^ 2 = ‖q j₁ - q i₀‖ ^ 2 →
      r = 0 ∨ 2 * ⟪q j₁ - q i₀, v⟫_ℝ + ‖v‖ ^ 2 * r = 0 := fun r hr ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      at hr
    exact mul_eq_zero.mp (by linarith)
  have h2 := (hquad r₂ <| by
    rw [show q j₁ - q i₀ + r₂ • v = q j₂ - q i₀ by rw [← hr₂]; abel]
    exact hnorm_sq_eq j₂ hj₂_ne0).resolve_left hr₂_ne
  have h3 := (hquad r₃ <| by
    rw [show q j₁ - q i₀ + r₃ • v = q j₃ - q i₀ by rw [← hr₃]; abel]
    exact hnorm_sq_eq j₃ hj₃_ne0).resolve_left hr₃_ne
  exact absurd ((mul_eq_zero.mp (by linarith : ‖v‖ ^ 2 * (r₂ - r₃) = 0)).resolve_left
    hv_sq_pos.ne') (sub_ne_zero.mpr hr₂₃_ne)

end PerpendicularBisector

section GeneralWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_unit_vec_wc [Nontrivial E] : ∃ v : E, ‖v‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

/-- Positive witness for equilateral vanishing: every nontrivial real inner-product space admits
a positive-mass two-body central configuration with $Z(m, q, \lambda) = 0$. -/
theorem exists_equilateral_shiftedWintnerConley_eq_zero [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E) (lam : ℝ),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ shiftedWintnerConley m q lam = 0 := by
  obtain ⟨v, hv⟩ := exists_unit_vec_wc (E := E)
  refine ⟨fun _ ↦ 1, ![-v, v], 1 / 4, fun _ ↦ zero_lt_one,
    isCentralConfigWith_pair_neg_self hv, ?_⟩
  rw [shiftedWintnerConley_eq_zero_iff_equilateral (fun _ ↦ zero_lt_one)
    (isCentralConfigWith_pair_neg_self hv)]
  intro i j k l _ _; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [norm_sub_rev]

/-- Negative witness for centrality: every nontrivial real inner-product space admits a
collision-free collinear positive-mass three-body configuration that is not a central
configuration. -/
theorem exists_collinear_nonCentralConfig [Nontrivial E] :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → E),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧ configDim q ≤ 1 ∧ ¬ IsCentralConfig m q := by
  obtain ⟨v, hv⟩ := exists_unit_vec_wc (E := E)
  refine ⟨fun _ ↦ 1, ![0, v, (4 : ℝ) • v], fun _ ↦ zero_lt_one,
    isCollisionFree_triple_zero_one_four hv, ?_, not_isCentralConfig_triple_zero_one_four hv⟩
  rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨0, v, ?_⟩; rintro _ ⟨i, rfl⟩
  fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨4, by simp⟩]

/-- Positive witness for `Dynamics.posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear`
with nonzero shifted Wintner–Conley matrix: symmetric collinear three-body Euler configuration
$![-v, 0, v]$ with unit masses and multiplier $\lambda = 5 / 4$. -/
theorem exists_collinear_posSemidef_shiftedWintnerConley_ne_zero [Nontrivial E] :
    ∃ (m : Fin 3 → ℝ) (q : Fin 3 → E) (lam : ℝ),
      (∀ k, 0 < m k) ∧ IsCentralConfigWith m q lam ∧ configDim q ≤ 1 ∧
        shiftedWintnerConley m q lam ≠ 0 ∧
        (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef := by
  obtain ⟨v, hv⟩ := exists_unit_vec_wc (E := E)
  let m : Fin 3 → ℝ := fun _ ↦ 1; let q : Fin 3 → E := ![-v, 0, v]
  have h01 : ‖q 0 - q 1‖ = 1 := by simp [q, hv]
  have h12 : ‖q 1 - q 2‖ = 1 := by simp [q, hv]
  have h02 : ‖q 0 - q 2‖ = 2 := by
    rw [show q 0 - q 2 = -((2 : ℝ) • v) by simp [q]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have h10 : ‖q 1 - q 0‖ = 1 := (norm_sub_rev _ _).trans h01
  have h21 : ‖q 2 - q 1‖ = 1 := (norm_sub_rev _ _).trans h12
  have h20 : ‖q 2 - q 0‖ = 2 := (norm_sub_rev _ _).trans h02
  have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun a b hab h ↦ by
    have h0 : ‖q a - q b‖ = 0 := by rw [h, sub_self, norm_zero]
    fin_cases a <;> fin_cases b <;> simp_all [norm_sub_rev]
  have hcc : IsCentralConfigWith m q (5 / 4) := isCentralConfigWith_iff.mpr ⟨hcf, fun k ↦ by
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_three,
      show barycenter m q = 0 by rw [barycenter_def, Fin.sum_univ_three]; simp [m, q], sub_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      [rw [h01, h02]; rw [h10, h12]; rw [h20, h21]] <;> simp [m, q] <;> norm_num <;> module⟩
  have hcol : configDim q ≤ 1 := by
    rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v, ?_⟩; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨-1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
    · exact ⟨1, by simp [q]⟩
  have hne0 : shiftedWintnerConley m q (5 / 4) ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_fun h0 0) 1
    rw [shiftedWintnerConley_apply_ne m q (5 / 4) (by decide), Matrix.zero_apply, h01,
      show totalMass m = 3 by simp [m, totalMass_def]] at h; norm_num [m] at h
  exact ⟨m, q, 5 / 4, fun _ ↦ zero_lt_one, hcc, hcol, hne0,
    posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear (fun _ ↦ zero_lt_one) hcc hcol⟩

/-- Negative witness showing centrality cannot be dropped in
`Dynamics.posSemidef_shiftedWintnerConley_mul_diagonal_of_collinear`: for a collision-free
collinear pair with $\lambda = 1$, $Z(m, q, 1) \, \mathrm{diag}(m)$ is not positive semidefinite.
-/
theorem exists_not_posSemidef_shiftedWintnerConley_mul_diagonal [Nontrivial E] :
    ∃ (m : Fin 2 → ℝ) (q : Fin 2 → E) (lam : ℝ),
      (∀ k, 0 < m k) ∧ IsCollisionFree q ∧ configDim q ≤ 1 ∧
        ¬ (shiftedWintnerConley m q lam * Matrix.diagonal m).PosSemidef := by
  obtain ⟨v, hv⟩ := exists_unit_vec_wc (E := E)
  let m : Fin 2 → ℝ := fun _ ↦ 1; let q : Fin 2 → E := ![-v, v]
  have hcc := isCentralConfigWith_pair_neg_self hv
  have hcol : configDim q ≤ 1 := by
    rw [configDim_le_one_iff, collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, v, ?_⟩; rintro _ ⟨i, rfl⟩
    fin_cases i <;> [exact ⟨-1, by simp [q]⟩; exact ⟨1, by simp [q]⟩]
  refine ⟨m, q, 1, fun _ ↦ zero_lt_one, hcc.isCollisionFree, hcol, fun hpsd ↦ ?_⟩
  have hnn := hpsd.dotProduct_mulVec_nonneg ![1, -1]
  have h01 : ‖q 0 - q 1‖ = 2 := by
    rw [show q 0 - q 1 = -((2 : ℝ) • v) by simp [q]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg zero_le_two, hv, mul_one]
  have hM : totalMass m = 2 := by simp [m, totalMass_def]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Fin.sum_univ_two,
    shiftedWintnerConley_apply_self,
    shiftedWintnerConley_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    shiftedWintnerConley_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    he0, he1, Finset.sum_singleton, h01, norm_sub_rev, hM, m] at hnn
  norm_num at hnn

end GeneralWitnesses

end Dynamics
