module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Krylov–Bogoliubov Bounds, Subspace Spectral Gaps, and Localization

For Hermitian matrices over `[RCLike 𝕜]` and real symmetric matrices over `ℝ`, this module
establishes:

1. **Krylov–Bogoliubov residual eigenvalue inclusion bounds** for `hA.eigenvaluesInc` at arbitrary
   shifts `μ₀ : ℝ` and at the real Rayleigh quotient `RCLike.re ⟪A.toEuclideanLin v, v⟫_𝕜 / ‖v‖ ^ 2`
   (together with real-matrix `Matrix.rayleighQuotient` bridge).
2. **Subspace spectral-gap eigenvalue counting and Courant–Fischer bracket bounds**: bounding the
   number of eigenvalues within radius `r` of `μ₀` when the residual operator is coercive on a
   subspace of small codimension, counting eigenvalues below/above thresholds from quadratic-form
   bounds on subspaces, and combining two separated subspaces into a two-sided bulk-gap bracket.
3. **Eigenvector spatial localization**: bounding the orthogonal component `‖w‖` of an eigenvector
   decomposition `z = u + w` (`u ∈ U`, `w ∈ Uᗮ`) when `U` has small residual and `Uᗮ` has a
   spectral gap away from `μ₀`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `Matrix.IsHermitian.exists_eigenvalue_dist_le_residual`
* `Matrix.IsHermitian.exists_eigenvalue_sub_rayleigh_le`
* `Matrix.IsHermitian.exists_eigenvalue_sub_rayleighQuotient_le`
* `Matrix.IsHermitian.exists_eigenvalue_mem_Icc_of_residual_le`
* `Matrix.IsHermitian.card_eigenvaluesInc_abs_sub_lt_le_of_subspace_gap`
* `Matrix.IsHermitian.card_eigenvaluesInc_lt_ge_of_subspace_le`
* `Matrix.IsHermitian.card_eigenvaluesInc_ge_of_subspace_ge`
* `Matrix.IsHermitian.eigenvaluesInc_in_gap_of_two_subspaces`
* `Matrix.IsHermitian.norm_proj_perp_le_of_gap`
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix.IsHermitian

section ResidualInclusion

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma sum_eigenvectorBasis_repr_sq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (y : EuclideanSpace 𝕜 n) : ∑ j : n, ‖hA.eigenvectorBasis.repr y j‖ ^ 2 = ‖y‖ ^ 2 := by
  simpa only [hA.eigenvectorBasis.repr_apply_apply] using
    hA.eigenvectorBasis.sum_sq_norm_inner_right y

private lemma repr_sub_smul_apply {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (μ₀ : ℝ) (y : EuclideanSpace 𝕜 n) (j : n) :
    hA.eigenvectorBasis.repr (A.toEuclideanLin y - (μ₀ : 𝕜) • y) j =
      ((hA.eigenvalues j - μ₀ : ℝ) : 𝕜) * hA.eigenvectorBasis.repr y j := by
  classical
  let b := hA.eigenvectorBasis
  have hlin : ∀ v : EuclideanSpace 𝕜 n,
      A.toEuclideanLin v = ∑ k : n, ((b.repr v k) * (hA.eigenvalues k : 𝕜)) • b k := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hA.toEuclideanLin_eigenvectorBasis, smul_smul]
  have hrepr : ∀ (c : n → 𝕜) (k : n), b.repr (∑ m : n, c m • b m) k = c k := by
    intro c k
    rw [map_sum]
    simp [map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
  have hA_repr : b.repr (A.toEuclideanLin y) j = (hA.eigenvalues j : 𝕜) * b.repr y j := by
    conv_lhs => rw [hlin y]
    rw [hrepr]
    ring
  rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hA_repr]
  push_cast
  ring

private lemma norm_toEuclideanLin_sub_smul_sq {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (μ₀ : ℝ) (y : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin y - (μ₀ : 𝕜) • y‖ ^ 2 =
      ∑ j : n, (hA.eigenvalues j - μ₀) ^ 2 * ‖hA.eigenvectorBasis.repr y j‖ ^ 2 := by
  rw [← sum_eigenvectorBasis_repr_sq hA (A.toEuclideanLin y - (μ₀ : 𝕜) • y)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repr_sub_smul_apply hA μ₀ y j, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

private lemma eigenvalues_eq_eigenvaluesInc_index {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (j : n) :
    hA.eigenvalues j =
      hA.eigenvaluesInc
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j).rev := by
  rw [IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
  rfl

private lemma eigenvaluesInc_eq_eigenvalues_index {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i =
      hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) := by
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
  simp only [Equiv.symm_apply_apply]

/-- **Krylov–Bogoliubov residual eigenvalue bound**: for any Hermitian matrix `A`, nonzero vector
`v : EuclideanSpace 𝕜 n`, and real shift `μ₀`, there exists an ascending eigenvalue
`hA.eigenvaluesInc i` satisfying
`|hA.eigenvaluesInc i - μ₀| * ‖v‖ ≤ ‖A.toEuclideanLin v - (μ₀ : 𝕜) • v‖`. -/
theorem exists_eigenvalue_dist_le_residual {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) (μ₀ : ℝ) :
    ∃ i : Fin (Fintype.card n),
      |hA.eigenvaluesInc i - μ₀| * ‖v‖ ≤ ‖A.toEuclideanLin v - (μ₀ : 𝕜) • v‖ := by
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv (Subsingleton.elim v 0)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ
    (fun j : n ↦ |hA.eigenvalues j - μ₀|) Finset.univ_nonempty
  set i : Fin (Fintype.card n) :=
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j₀).rev
  refine ⟨i, le_of_sq_le_sq ?_ (norm_nonneg _)⟩
  have hle : |hA.eigenvaluesInc i - μ₀| = |hA.eigenvalues j₀ - μ₀| := by
    rw [← eigenvalues_eq_eigenvaluesInc_index hA j₀]
  rw [hle, mul_pow, ← sum_eigenvectorBasis_repr_sq hA v, Finset.mul_sum,
    norm_toEuclideanLin_sub_smul_sq hA μ₀ v]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← sq_abs (hA.eigenvalues j - μ₀)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 2

/-- **Krylov–Bogoliubov bound centered at the Rayleigh quotient** over `[RCLike 𝕜]`: there exists
an ascending eigenvalue within `‖A v - μ₀ v‖ / ‖v‖` of
`μ₀ = RCLike.re ⟪A.toEuclideanLin v, v⟫_𝕜 / ‖v‖ ^ 2`. -/
theorem exists_eigenvalue_sub_rayleigh_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) :
    ∃ i : Fin (Fintype.card n),
      |hA.eigenvaluesInc i - RCLike.re ⟪A.toEuclideanLin v, v⟫_𝕜 / ‖v‖ ^ 2| * ‖v‖ ≤
        ‖A.toEuclideanLin v -
          ((RCLike.re ⟪A.toEuclideanLin v, v⟫_𝕜 / ‖v‖ ^ 2 : ℝ) : 𝕜) • v‖ :=
  hA.exists_eigenvalue_dist_le_residual hv _

/-- **Real Krylov–Bogoliubov bound centered at `Matrix.rayleighQuotient`**: for a real symmetric
matrix `A` and nonzero `v : EuclideanSpace ℝ n`, some eigenvalue lies within `‖A v - μ₀ v‖ / ‖v‖`
of `μ₀ = Matrix.rayleighQuotient A v.ofLp`. -/
theorem exists_eigenvalue_sub_rayleighQuotient_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {v : EuclideanSpace ℝ n} (hv : v ≠ 0) :
    ∃ i : Fin (Fintype.card n),
      |hA.eigenvaluesInc i - Matrix.rayleighQuotient A v.ofLp| * ‖v‖ ≤
        ‖A.toEuclideanLin v - Matrix.rayleighQuotient A v.ofLp • v‖ := by
  have h := hA.exists_eigenvalue_sub_rayleigh_le hv
  simpa only [Matrix.rayleighQuotient_eq_re_inner_div_sq_norm, RCLike.ofReal_real_eq_id,
    id_eq] using h

/-- **Interval Krylov–Bogoliubov inclusion**: if `0 < ‖v‖` and
`‖A.toEuclideanLin v - (μ₀ : 𝕜) • v‖ ≤ ε * ‖v‖`, then some ascending eigenvalue
`hA.eigenvaluesInc i` lies in `Set.Icc (μ₀ - ε) (μ₀ + ε)`. -/
theorem exists_eigenvalue_mem_Icc_of_residual_le {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {v : EuclideanSpace 𝕜 n} (hv_pos : 0 < ‖v‖) (μ₀ ε : ℝ)
    (hres : ‖A.toEuclideanLin v - (μ₀ : 𝕜) • v‖ ≤ ε * ‖v‖) :
    ∃ i : Fin (Fintype.card n), hA.eigenvaluesInc i ∈ Set.Icc (μ₀ - ε) (μ₀ + ε) := by
  have hv : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
  obtain ⟨i, hi⟩ := hA.exists_eigenvalue_dist_le_residual hv μ₀
  have hmul : |hA.eigenvaluesInc i - μ₀| * ‖v‖ ≤ ε * ‖v‖ := hi.trans hres
  have habs : |hA.eigenvaluesInc i - μ₀| ≤ ε := le_of_mul_le_mul_right hmul hv_pos
  have hpair := abs_le.mp habs
  exact ⟨i, by constructor <;> linarith⟩

end ResidualInclusion

section SubspaceGap

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma finrank_span_orthonormalBasis_range
    (b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (e : Fin (Fintype.card n) ≃ n)
    (S : Finset (Fin (Fintype.card n))) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range fun s : S ↦ b (e s.val))) = S.card := by
  have hli : LinearIndependent 𝕜 (fun s : S ↦ b (e s.val)) :=
    b.orthonormal.linearIndependent.comp (fun s : S ↦ e s.val)
      (fun _ _ h ↦ Subtype.ext (e.injective h))
  rw [finrank_span_eq_card hli, Fintype.card_coe]

omit [DecidableEq n] in
private lemma finrank_add_finrank_le_card_of_disjoint
    {V W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (hdisj : Disjoint V W) :
    Module.finrank 𝕜 V + Module.finrank 𝕜 W ≤ Fintype.card n := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsum
  calc Module.finrank 𝕜 V + Module.finrank 𝕜 W
      = Module.finrank 𝕜 (V ⊔ W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) := hsum.symm
    _ ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := Submodule.finrank_le _
    _ = Fintype.card n := finrank_euclideanSpace

/-- **Subspace spectral-gap eigenvalue counting bound**: if `(A - μ₀ I)` satisfies
`r * ‖z‖ ≤ ‖A.toEuclideanLin z - (μ₀ : 𝕜) • z‖` (`0 < r`) on a subspace `W` with
`Fintype.card n ≤ Module.finrank 𝕜 W + k`, then at most `k` ascending eigenvalues lie strictly
inside `(μ₀ - r, μ₀ + r)`. -/
theorem card_eigenvaluesInc_abs_sub_lt_le_of_subspace_gap {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) (k : ℕ)
    (hdim : Fintype.card n ≤ Module.finrank 𝕜 W + k) (μ₀ r : ℝ) (hr : 0 < r)
    (hgap : ∀ z ∈ W, r * ‖z‖ ≤ ‖A.toEuclideanLin z - (μ₀ : 𝕜) • z‖) :
    (Finset.univ.filter fun i : Fin (Fintype.card n) ↦
      |hA.eigenvaluesInc i - μ₀| < r).card ≤ k := by
  classical
  set e : Fin (Fintype.card n) ≃ n :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) with he_def
  set S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦ |hA.eigenvaluesInc i - μ₀| < r with hS_def
  let b := hA.eigenvectorBasis
  set V : Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
    Submodule.span 𝕜 (Set.range fun s : S ↦ b (e s.val)) with hV_def
  have hV_dim : Module.finrank 𝕜 V = S.card :=
    finrank_span_orthonormalBasis_range b e S
  have heig_eq : ∀ j : n, hA.eigenvaluesInc (e.symm j) = hA.eigenvalues j := by
    intro j
    rw [eigenvaluesInc_eq_eigenvalues_index hA (e.symm j)]
    congr 1
    simp only [he_def, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_rev,
      Equiv.apply_symm_apply]
  have hdisj : Disjoint V W := by
    refine Submodule.disjoint_def.mpr fun z hzV hzW ↦ ?_
    by_contra hz0
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hres_low : r ^ 2 * ‖z‖ ^ 2 ≤ ‖A.toEuclideanLin z - (μ₀ : 𝕜) • z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg z)) (hgap z hzW) 2
    have hcoord_zero : ∀ j : n, e.symm j ∉ S → b.repr z j = 0 := by
      intro j hj
      rw [b.repr_apply_apply]
      rw [hV_def] at hzV
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
        rw [inner_add_right, hx, hy, add_zero])
        (fun a _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hzV
      rintro _ ⟨s, rfl⟩
      exact b.inner_eq_zero fun h_eq ↦ hj (by
        have hs : e.symm (e s.val) = s.val := e.symm_apply_apply s.val
        rw [← h_eq] at hs
        exact hs ▸ s.property)
    have hres_high : ‖A.toEuclideanLin z - (μ₀ : 𝕜) • z‖ ^ 2 < r ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_toEuclideanLin_sub_smul_sq hA μ₀ z, ← sum_eigenvectorBasis_repr_sq hA z,
        Finset.mul_sum]
      have hterm_le : ∀ j ∈ (Finset.univ : Finset n),
          (hA.eigenvalues j - μ₀) ^ 2 * ‖b.repr z j‖ ^ 2 ≤ r ^ 2 * ‖b.repr z j‖ ^ 2 := by
        intro j _
        by_cases hj : e.symm j ∈ S
        · have hj_lt : |hA.eigenvalues j - μ₀| < r := by
            simpa only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and, heig_eq j] using hj
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg _) hj_lt.le 2)
        · simp only [hcoord_zero j hj, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, le_refl]
      have hex_lt : ∃ j ∈ (Finset.univ : Finset n),
          (hA.eigenvalues j - μ₀) ^ 2 * ‖b.repr z j‖ ^ 2 < r ^ 2 * ‖b.repr z j‖ ^ 2 := by
        have hsum_pos : 0 < ∑ j : n, ‖b.repr z j‖ ^ 2 := by
          rw [sum_eigenvectorBasis_repr_sq hA z]
          exact sq_pos_of_pos hz_pos
        by_contra! hall
        have hzero_all : ∀ j : n, b.repr z j = 0 := by
          intro j
          by_cases hj : e.symm j ∈ S
          · have hj_lt : |hA.eigenvalues j - μ₀| < r := by
              simpa only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and, heig_eq j] using hj
            by_contra hnz
            have hc_pos : 0 < ‖b.repr z j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
            have hsq_lt : (hA.eigenvalues j - μ₀) ^ 2 < r ^ 2 := by
              rw [← sq_abs]
              exact pow_lt_pow_left₀ hj_lt (abs_nonneg _) (by norm_num)
            have hstrict := mul_lt_mul_of_pos_right hsq_lt hc_pos
            exact not_le_of_gt hstrict (hall j (Finset.mem_univ j))
          · exact hcoord_zero j hj
        have hsum_zero : ∑ j : n, ‖b.repr z j‖ ^ 2 = 0 := by
          simp [hzero_all]
        exact absurd hsum_pos (by simp [hsum_zero])
      exact Finset.sum_lt_sum hterm_le hex_lt
    exact (not_lt_of_ge hres_low hres_high).elim
  have hsum_le := finrank_add_finrank_le_card_of_disjoint hdisj
  rw [hV_dim] at hsum_le
  omega

omit [DecidableEq n] in
private lemma bddBelow_rayleigh_top {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    BddBelow {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ A.rayleighQuotient x = r} := by
  obtain ⟨c, hc⟩ := hA.bddBelow_rayleighQuotient ⊤
  exact ⟨c, fun _ ⟨x, hx0, hr⟩ ↦ hr ▸ hc ⟨x, trivial, hx0, rfl⟩⟩

omit [DecidableEq n] in
private lemma minMaxSubspaceFunctional_rayleigh_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {W : Submodule ℝ (n → ℝ)} {k m : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hW : Module.finrank ℝ W = m) {M : ℝ} (hbound : ∀ x ∈ W, x ⬝ᵥ A *ᵥ x ≤ M * (x ⬝ᵥ x)) :
    Matrix.minMaxSubspaceFunctional A.rayleighQuotient W k ≤ M := by
  have hkW : k ≤ Module.finrank ℝ W := hW ▸ hkm
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hkW
  have hv' := hv.map' W.subtype (Submodule.ker_subtype _)
  let F : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range (W.subtype ∘ v))
  have hFW : F ≤ W := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).property)
  have hFk : Module.finrank ℝ F = k := by
    rw [finrank_span_eq_card hv', Fintype.card_fin]
  have hmem_F_ne : ∃ x ∈ F, x ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
      rw [hbot, finrank_bot] at hFk; omega
  obtain ⟨x₀, hx₀F, hx₀0⟩ := hmem_F_ne
  have hsup_le : Matrix.subspaceSupNonZero A.rayleighQuotient F ≤ M := by
    rw [Matrix.subspaceSupNonZero_def]
    refine csSup_le ⟨_, x₀, hx₀F, hx₀0, rfl⟩ fun _ ⟨x, hxF, hx0, hr⟩ ↦ ?_
    rw [← hr, Matrix.rayleighQuotient_le_iff hx0]
    exact hbound x (hFW hxF)
  obtain ⟨cA, hcA⟩ := hA.bddBelow_rayleighQuotient W
  have hbdd_min : BddBelow {r : ℝ | ∃ F' : Submodule ℝ (n → ℝ),
      F' ≤ W ∧ Module.finrank ℝ F' = k ∧ Matrix.subspaceSupNonZero A.rayleighQuotient F' = r} := by
    refine ⟨cA, fun _ ⟨F', hF'W, hF'k, hr⟩ ↦ hr ▸ ?_⟩
    have hF'ne : F' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF'k; omega
    obtain ⟨y, hyF', hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF'ne
    have hbF' := hA.bddAbove_rayleighQuotient F'
    exact (hcA ⟨y, hF'W hyF', hy0, rfl⟩).trans (le_csSup hbF' ⟨y, hyF', hy0, rfl⟩)
  rw [Matrix.minMaxSubspaceFunctional_def]
  exact (csInf_le hbdd_min ⟨F, hFW, hFk, rfl⟩).trans hsup_le

/-- **Subspace Rayleigh upper-bound eigenvalue counting**: for real symmetric `A`, if `W` has
dimension `m` (`1 ≤ m`, `m ≤ card n`) and `x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x)` on `W`, then the first `m`
ascending eigenvalues satisfy `hA.eigenvaluesInc ⟨i.1, _⟩ ≤ M`, and at most `card n - m` eigenvalues
exceed `M`. -/
theorem card_eigenvaluesInc_lt_ge_of_subspace_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card n)
    (hW : Module.finrank ℝ W = m) {M : ℝ}
    (hbound : ∀ x ∈ W, x ⬝ᵥ (A *ᵥ x) ≤ M * (x ⬝ᵥ x)) :
    (∀ i : Fin m, hA.eigenvaluesInc ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ≤ M) ∧
      (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ M < hA.eigenvaluesInc i).card ≤
        Fintype.card n - m := by
  have hfirst : ∀ i : Fin m, hA.eigenvaluesInc ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ ≤ M := by
    intro i
    have hi_le : i.val + 1 ≤ m := Nat.succ_le_of_lt i.isLt
    calc hA.eigenvaluesInc ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
        = Matrix.minMaxFunctional A.rayleighQuotient (i.val + 1) :=
          hA.eigenvaluesInc_eq_minMaxFunctional ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
      _ ≤ Matrix.minMaxSubspaceFunctional A.rayleighQuotient W (i.val + 1) :=
          Matrix.minMaxFunctional_le_minMaxSubspaceFunctional W (Nat.succ_pos _)
            (hW ▸ hi_le) (bddBelow_rayleigh_top hA)
      _ ≤ M := minMaxSubspaceFunctional_rayleigh_le hA (Nat.succ_pos _) hi_le hW hbound
  refine ⟨hfirst, ?_⟩
  classical
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦ M < hA.eigenvaluesInc i
  have hsub : S ⊆ (Finset.Ico m (Fintype.card n)).attach.map
      ⟨fun j ↦ ⟨j.val, (Finset.mem_Ico.mp j.property).2⟩, fun a b h ↦ by
        ext; simpa using congrArg Fin.val h⟩ := by
    intro i hi
    have hi_gt : M < hA.eigenvaluesInc i := (Finset.mem_filter.mp hi).2
    have him : m ≤ i.val := by
      by_contra hlt
      have hlt' : i.val < m := lt_of_not_ge hlt
      exact (not_le_of_gt hi_gt) (hfirst ⟨i.val, hlt'⟩)
    exact Finset.mem_map.mpr ⟨⟨i.val, Finset.mem_Ico.mpr ⟨him, i.isLt⟩⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩
  calc S.card
      ≤ ((Finset.Ico m (Fintype.card n)).attach.map _).card := Finset.card_le_card hsub
    _ = (Finset.Ico m (Fintype.card n)).card := by rw [Finset.card_map, Finset.card_attach]
    _ = Fintype.card n - m := Nat.card_Ico m (Fintype.card n)

/-- **Subspace Rayleigh lower-bound eigenvalue counting**: for real symmetric `A`, if `W` has
dimension `m` (`1 ≤ m`, `m ≤ card n`) and `L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` on `W`, then the top `m`
ascending eigenvalues satisfy `L ≤ hA.eigenvaluesInc ⟨card n - m + i.1, _⟩`, and at most
`card n - m` eigenvalues are strictly below `L`. -/
theorem card_eigenvaluesInc_ge_of_subspace_ge {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (W : Submodule ℝ (n → ℝ)) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card n)
    (hW : Module.finrank ℝ W = m) {L : ℝ}
    (hbound : ∀ x ∈ W, L * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    (∀ i : Fin m, L ≤ hA.eigenvaluesInc ⟨Fintype.card n - m + i.val, by omega⟩) ∧
      (Finset.univ.filter fun i : Fin (Fintype.card n) ↦ hA.eigenvaluesInc i < L).card ≤
        Fintype.card n - m := by
  have hneg_bound : ∀ x ∈ W, x ⬝ᵥ ((-A) *ᵥ x) ≤ (-L) * (x ⬝ᵥ x) := by
    intro x hx
    simp only [Matrix.neg_mulVec, dotProduct_neg, neg_mul]
    linarith [hbound x hx]
  obtain ⟨hneg_first, _⟩ :=
    hA.neg.card_eigenvaluesInc_lt_ge_of_subspace_le W hm1 hmn hW hneg_bound
  have hlast : ∀ i : Fin m, L ≤ hA.eigenvaluesInc ⟨Fintype.card n - m + i.val, by omega⟩ := by
    intro i
    let irev : Fin m := ⟨m - 1 - i.val, by omega⟩
    have hneg_i := hneg_first irev
    rw [hA.eigenvaluesInc_neg] at hneg_i
    have hrev_eq : (⟨irev.val, Nat.lt_of_lt_of_le irev.isLt hmn⟩ : Fin (Fintype.card n)).rev =
        ⟨Fintype.card n - m + i.val, by omega⟩ := by
      ext
      simp only [Fin.val_rev, irev]
      omega
    rw [hrev_eq] at hneg_i
    linarith
  refine ⟨hlast, ?_⟩
  classical
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦ hA.eigenvaluesInc i < L
  have hsub : S ⊆ (Finset.range (Fintype.card n - m)).attach.map
      ⟨fun j ↦ ⟨j.val, by have := Finset.mem_range.mp j.property; omega⟩, fun a b h ↦ by
        ext; simpa using congrArg Fin.val h⟩ := by
    intro i hi
    have hi_lt : hA.eigenvaluesInc i < L := (Finset.mem_filter.mp hi).2
    have hlt : i.val < Fintype.card n - m := by
      by_contra hge
      have hge' : Fintype.card n - m ≤ i.val := le_of_not_gt hge
      have hdiff : i.val - (Fintype.card n - m) < m := by omega
      have hle := hlast ⟨i.val - (Fintype.card n - m), hdiff⟩
      have hval : Fintype.card n - m + (i.val - (Fintype.card n - m)) = i.val := by omega
      have heq : (⟨Fintype.card n - m + (i.val - (Fintype.card n - m)), by omega⟩ :
          Fin (Fintype.card n)) = i := Fin.ext hval
      rw [heq] at hle
      exact (not_le_of_gt hi_lt) hle
    exact Finset.mem_map.mpr ⟨⟨i.val, Finset.mem_range.mpr hlt⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩
  calc S.card
      ≤ ((Finset.range (Fintype.card n - m)).attach.map _).card := Finset.card_le_card hsub
    _ = (Finset.range (Fintype.card n - m)).card := by rw [Finset.card_map, Finset.card_attach]
    _ = Fintype.card n - m := Finset.card_range (Fintype.card n - m)

/-- **Combined two-sided bulk-gap bracket theorem**: if real symmetric `A` satisfies
`x ⬝ᵥ (A *ᵥ x) ≤ M_lo * (x ⬝ᵥ x)` on an `m_lo`-dimensional subspace `W_lo` and
`L_hi * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)` on an `m_hi`-dimensional subspace `W_hi`, with
`m_lo + m_hi + g = Fintype.card n`, then:
1. every eigenvalue with index `< m_lo` is `≤ M_lo`,
2. every eigenvalue with index `≥ m_lo + g` is `≥ L_hi`, and
3. every eigenvalue strictly inside `(M_lo, L_hi)` has index `m_lo ≤ i.1 < m_lo + g` (so at most
   `g` eigenvalues lie strictly inside the spectral gap `(M_lo, L_hi)`). -/
theorem eigenvaluesInc_in_gap_of_two_subspaces {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (W_lo W_hi : Submodule ℝ (n → ℝ)) {m_lo m_hi g : ℕ}
    (hm_lo : 1 ≤ m_lo) (hm_hi : 1 ≤ m_hi)
    (hW_lo : Module.finrank ℝ W_lo = m_lo) (hW_hi : Module.finrank ℝ W_hi = m_hi)
    (hN : m_lo + m_hi + g = Fintype.card n) {M_lo L_hi : ℝ}
    (hbound_lo : ∀ x ∈ W_lo, x ⬝ᵥ (A *ᵥ x) ≤ M_lo * (x ⬝ᵥ x))
    (hbound_hi : ∀ x ∈ W_hi, L_hi * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    (∀ i : Fin (Fintype.card n), i.val < m_lo → hA.eigenvaluesInc i ≤ M_lo) ∧
    (∀ i : Fin (Fintype.card n), m_lo + g ≤ i.val → L_hi ≤ hA.eigenvaluesInc i) ∧
    (∀ i : Fin (Fintype.card n),
      M_lo < hA.eigenvaluesInc i → hA.eigenvaluesInc i < L_hi →
        m_lo ≤ i.val ∧ i.val < m_lo + g) ∧
    (Finset.univ.filter fun i : Fin (Fintype.card n) ↦
      M_lo < hA.eigenvaluesInc i ∧ hA.eigenvaluesInc i < L_hi).card ≤ g := by
  have hm_lo_le : m_lo ≤ Fintype.card n := by omega
  have hm_hi_le : m_hi ≤ Fintype.card n := by omega
  obtain ⟨hlo_first, _⟩ :=
    hA.card_eigenvaluesInc_lt_ge_of_subspace_le W_lo hm_lo hm_lo_le hW_lo hbound_lo
  obtain ⟨hhi_last, _⟩ :=
    hA.card_eigenvaluesInc_ge_of_subspace_ge W_hi hm_hi hm_hi_le hW_hi hbound_hi
  have h1 : ∀ i : Fin (Fintype.card n), i.val < m_lo → hA.eigenvaluesInc i ≤ M_lo := fun i hi ↦ by
    have := hlo_first ⟨i.val, hi⟩
    simpa only [Fin.eta] using this
  have h2 : ∀ i : Fin (Fintype.card n), m_lo + g ≤ i.val → L_hi ≤ hA.eigenvaluesInc i := by
    intro i hi
    have hidx : i.val - (m_lo + g) < m_hi := by omega
    have hhi_i := hhi_last ⟨i.val - (m_lo + g), hidx⟩
    have hval : Fintype.card n - m_hi + (i.val - (m_lo + g)) = i.val := by omega
    have heq : (⟨Fintype.card n - m_hi + (i.val - (m_lo + g)), by omega⟩ :
        Fin (Fintype.card n)) = i := Fin.ext hval
    rwa [heq] at hhi_i
  have h3 : ∀ i : Fin (Fintype.card n),
      M_lo < hA.eigenvaluesInc i → hA.eigenvaluesInc i < L_hi →
        m_lo ≤ i.val ∧ i.val < m_lo + g := fun i hM hL ↦ by
    constructor
    · by_contra hlt
      exact (not_le_of_gt hM) (h1 i (lt_of_not_ge hlt))
    · by_contra hge
      exact (not_le_of_gt hL) (h2 i (le_of_not_gt hge))
  refine ⟨h1, h2, h3, ?_⟩
  classical
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦
      M_lo < hA.eigenvaluesInc i ∧ hA.eigenvaluesInc i < L_hi
  have hsub : S ⊆ (Finset.Ico m_lo (m_lo + g)).attach.map
      ⟨fun j ↦ ⟨j.val, by have := (Finset.mem_Ico.mp j.property).2; omega⟩, fun a b h ↦ by
        ext; simpa using congrArg Fin.val h⟩ := by
    intro i hi
    obtain ⟨hM, hL⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hlo_i, hhi_i⟩ := h3 i hM hL
    exact Finset.mem_map.mpr ⟨⟨i.val, Finset.mem_Ico.mpr ⟨hlo_i, hhi_i⟩⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩
  calc S.card
      ≤ ((Finset.Ico m_lo (m_lo + g)).attach.map _).card := Finset.card_le_card hsub
    _ = (Finset.Ico m_lo (m_lo + g)).card := by rw [Finset.card_map, Finset.card_attach]
    _ = g := by rw [Nat.card_Ico]; omega

end SubspaceGap

section Localization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Eigenvector spatial localization bound**: suppose `z` is an eigenvector of `A.toEuclideanLin`
with eigenvalue `μ : ℝ`, `‖A.toEuclideanLin u - (μ₀ : 𝕜) • u‖ ≤ ε * ‖u‖` on a subspace `U`, and
`r * ‖w‖ ≤ ‖A.toEuclideanLin w - (μ₀ : 𝕜) • w‖` on `Uᗮ`. Then for the orthogonal decomposition
`z = u + w` (`u ∈ U`, `w ∈ Uᗮ`), one has `r * ‖w‖ ≤ |μ - μ₀| * ‖z‖ + ε * ‖u‖` and, when
`0 ≤ ε`, `r * ‖w‖ ≤ (|μ - μ₀| + ε) * ‖z‖`. -/
theorem norm_proj_perp_le_of_gap {A : Matrix n n 𝕜}
    {z : EuclideanSpace 𝕜 n} {μ μ₀ ε r : ℝ}
    (hz : A.toEuclideanLin z = (μ : 𝕜) • z)
    (U : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hU : ∀ u ∈ U, ‖A.toEuclideanLin u - (μ₀ : 𝕜) • u‖ ≤ ε * ‖u‖)
    (hUperp : ∀ w ∈ Uᗮ, r * ‖w‖ ≤ ‖A.toEuclideanLin w - (μ₀ : 𝕜) • w‖)
    {u w : EuclideanSpace 𝕜 n} (hu : u ∈ U) (hw : w ∈ Uᗮ) (hzw : z = u + w) :
    r * ‖w‖ ≤ |μ - μ₀| * ‖z‖ + ε * ‖u‖ ∧
      (0 ≤ ε → r * ‖w‖ ≤ (|μ - μ₀| + ε) * ‖z‖) := by
  have hu_le_z : ‖u‖ ≤ ‖z‖ := by
    have hinner : ⟪u, w⟫_𝕜 = 0 := (Submodule.mem_orthogonal U w).mp hw u hu
    have hpyth : ‖z‖ * ‖z‖ = ‖u‖ * ‖u‖ + ‖w‖ * ‖w‖ := by
      rw [hzw]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w hinner
    have hsq : ‖u‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [sq, sq, hpyth]
      exact le_add_of_nonneg_right (mul_self_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg z)).mp hsq
  have hid : A.toEuclideanLin w - (μ₀ : 𝕜) • w =
      ((μ - μ₀ : ℝ) : 𝕜) • z - (A.toEuclideanLin u - (μ₀ : 𝕜) • u) := by
    have hadd : A.toEuclideanLin u + A.toEuclideanLin w = (μ : 𝕜) • z := by
      rw [← map_add, ← hzw, hz]
    have hsmul : (μ₀ : 𝕜) • u + (μ₀ : 𝕜) • w = (μ₀ : 𝕜) • z := by
      rw [← smul_add, ← hzw]
    have hw_eq : A.toEuclideanLin w = (μ : 𝕜) • z - A.toEuclideanLin u := eq_sub_of_add_eq' hadd
    have hmu_eq : (μ₀ : 𝕜) • w = (μ₀ : 𝕜) • z - (μ₀ : 𝕜) • u := eq_sub_of_add_eq' hsmul
    rw [hw_eq, hmu_eq]
    push_cast
    rw [sub_smul]
    abel
  have hnorm_w : ‖A.toEuclideanLin w - (μ₀ : 𝕜) • w‖ ≤ |μ - μ₀| * ‖z‖ + ε * ‖u‖ := by
    calc ‖A.toEuclideanLin w - (μ₀ : 𝕜) • w‖
        = ‖((μ - μ₀ : ℝ) : 𝕜) • z - (A.toEuclideanLin u - (μ₀ : 𝕜) • u)‖ := by rw [hid]
      _ ≤ ‖((μ - μ₀ : ℝ) : 𝕜) • z‖ + ‖A.toEuclideanLin u - (μ₀ : 𝕜) • u‖ := norm_sub_le _ _
      _ = |μ - μ₀| * ‖z‖ + ‖A.toEuclideanLin u - (μ₀ : 𝕜) • u‖ := by
          rw [norm_smul, RCLike.norm_ofReal]
      _ ≤ |μ - μ₀| * ‖z‖ + ε * ‖u‖ := add_le_add_right (hU u hu) _
  have h1 : r * ‖w‖ ≤ |μ - μ₀| * ‖z‖ + ε * ‖u‖ := (hUperp w hw).trans hnorm_w
  refine ⟨h1, fun hε ↦ h1.trans ?_⟩
  have hεu : ε * ‖u‖ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_left hu_le_z hε
  linarith

end Localization

end Matrix.IsHermitian
