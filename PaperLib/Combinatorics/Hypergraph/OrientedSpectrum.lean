/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.OrientedMatrix

/-!
# Oriented Hypergraph Laplacian Spectra, Multiplicity Duality, and Eigenvalue Bounds

Spectral theory of the normalized Laplacian `L(Γ)` / `ℒ(Γ)` and edge Laplacian `L¹(Γ)` of finite
oriented hypergraphs `OrientedHypergraph V`: ascending spectra and multiplicities
(`lapEigenvaluesInc`, `smallestLapEig`, `largestLapEig`, `edgeLapEigenvaluesInc`,
`smallestEdgeLapEig`, `largestEdgeLapEig`, `lapMultiplicity`, `edgeLapMultiplicity`), Rayleigh
characterizations, trace sums, vertex-edge duality (`X ^ |E| * charpoly ℒ = X ^ |V| * charpoly L¹`)
and eigenvector lifting, `A = 0` `TFAE`, bipartite isospectrality with `Γ.underlying`,
component-wise factorization via `componentFinset`, Mulas's (2021) bound `λ_N ≤ max_{e ∈ E} |e|`
and sharpness, unoriented `c`-uniform `λ_N = c` eigenspace and multiplicity `componentCount`, and
non-vacuity/sharpness witnesses.

## Main declarations

- `OrientedHypergraph.lapEigenvaluesInc`, `OrientedHypergraph.smallestLapEig`,
  `OrientedHypergraph.largestLapEig`, `OrientedHypergraph.edgeLapEigenvaluesInc`,
  `OrientedHypergraph.smallestEdgeLapEig`, `OrientedHypergraph.largestEdgeLapEig`,
  `OrientedHypergraph.lapMultiplicity`, `OrientedHypergraph.edgeLapMultiplicity`.
- `OrientedHypergraph.smallestLapEig_le_rayleighQuotient`,
  `OrientedHypergraph.rayleighQuotient_le_largestLapEig`,
  `OrientedHypergraph.sum_lapEigenvaluesInc_eq_card`,
  `OrientedHypergraph.sum_edgeLapEigenvaluesInc_eq_card`,
  `OrientedHypergraph.smallestEdgeLapEig_le_div`, `OrientedHypergraph.div_le_largestEdgeLapEig`.
- `OrientedHypergraph.pow_card_edge_mul_charpoly_symNormLapMatrix`,
  `OrientedHypergraph.lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero`,
  `OrientedHypergraph.lapMultiplicity_zero_sub_edgeLapMultiplicity_zero`,
  `OrientedHypergraph.smallestEdgeLapEig_eq_zero_of_card_lt`,
  `OrientedHypergraph.linearIndependent_normLapMatrix_of_edgeLapMatrix`.
- `OrientedHypergraph.adjMatrix_eq_zero_tfae`, `OrientedHypergraph.componentFinset`,
  `OrientedHypergraph.charpoly_symNormLapMatrix_eq_prod_components`,
  `OrientedHypergraph.IsBipartite.lapEigenvaluesInc_eq_underlying`,
  `OrientedHypergraph.IsBipartite.edgeLapEigenvaluesInc_eq_underlying`,
  `OrientedHypergraph.IsConnected.largestLapEig_le_maxCard`,
  `OrientedHypergraph.IsConnected.largestLapEig_eq_maxCard_iff`,
  `OrientedHypergraph.IsUnoriented.IsUniform.largestLapEig_eq`,
  `OrientedHypergraph.IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff`,
  `OrientedHypergraph.IsUnoriented.IsUniform.lapMultiplicity_eq_componentCount`.

## References

* Lies Beers, Raffaella Mulas, *Coloring outside the lines: Spectral bounds for generalized
  hypergraph colorings*, arXiv:2506.17659 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace OrientedHypergraph

/-! ### Private Matrix Eigenvalue, Multiplicity, and Cauchy-Schwarz Helpers -/

section Helpers

private lemma charpoly_eq_prod_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : A.charpoly =
      ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (hA.eigenvaluesInc i)) := by
  rw [hA.charpoly_eq]
  refine Fintype.prod_equiv
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.trans Fin.revPerm)
    _ _ fun x ↦ ?_
  change Polynomial.X - Polynomial.C (hA.eigenvalues x) =
    Polynomial.X - Polynomial.C (hA.eigenvaluesInc _)
  rw [Matrix.IsHermitian.eigenvaluesInc_def]; congr 2; simp [Matrix.IsHermitian.eigenvalues]

private lemma roots_charpoly_eq_map_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.charpoly.roots = Multiset.map hA.eigenvaluesInc Finset.univ.val := by
  rw [charpoly_eq_prod_eigenvaluesInc hA, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]; simp

private lemma card_filter_eigenvaluesInc_eq_roots_count {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    #(Finset.univ.filter fun i ↦ hA.eigenvaluesInc i = μ) = A.charpoly.roots.count μ := by
  classical rw [roots_charpoly_eq_map_eigenvaluesInc hA, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, ← Finset.card_val, Finset.filter_val]
  congr 2; ext i; exact eq_comm

private lemma card_filter_eigenvaluesInc_eq_finrank_ker_toEuclideanLin {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    #(Finset.univ.filter fun i ↦ hA.eigenvaluesInc i = μ) =
      Module.finrank ℝ (LinearMap.ker (A.toEuclideanLin - μ • LinearMap.id)) := by
  classical have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hcard := hT.card_filter_eigenvalues_eq finrank_euclideanSpace μ
  rw [Module.End.eigenspace_def] at hcard
  change #(Finset.univ.filter fun i ↦ hT.eigenvalues finrank_euclideanSpace i = μ) =
    Module.finrank ℝ (LinearMap.ker (A.toEuclideanLin - μ • LinearMap.id)) at hcard
  rw [← hcard]; refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply]; rfl

private lemma eigenvaluesInc_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hchar : A.charpoly = B.charpoly) : hA.eigenvaluesInc = hB.eigenvaluesInc := by
  have h0 : hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  ext i; rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def, h0]

private lemma charpoly_congr_inst {n : Type*} (D₁ D₂ : DecidableEq n) (F₁ F₂ : Fintype n)
    (A : Matrix n n ℝ) : @Matrix.charpoly ℝ _ n D₁ F₁ A = @Matrix.charpoly ℝ _ n D₂ F₂ A := by
  cases Subsingleton.elim F₁ F₂; cases Subsingleton.elim D₁ D₂; rfl

private lemma eigenvaluesInc_heq_inst {n : Type*} (F₁ F₂ : Fintype n) (D₁ D₂ : DecidableEq n)
    (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    HEq (@Matrix.IsHermitian.eigenvaluesInc ℝ n _ F₁ D₁ A hA)
      (@Matrix.IsHermitian.eigenvaluesInc ℝ n _ F₂ D₂ A hA) := by
  cases Subsingleton.elim F₁ F₂; cases Subsingleton.elim D₁ D₂; exact HEq.rfl

private lemma sum_eigenvaluesInc_eq_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ i : Fin (Fintype.card n), hA.eigenvaluesInc i = A.trace := by
  rw [hA.trace_eq_sum_eigenvalues]
  refine (Fintype.sum_equiv
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.trans Fin.revPerm)
    _ _ fun x ↦ ?_).symm
  rw [Matrix.IsHermitian.eigenvaluesInc_def]; simp [Matrix.IsHermitian.eigenvalues]

private lemma finrank_eq_of_equiv {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M ≃ₗ[ℝ] N) {S : Submodule ℝ M} {T : Submodule ℝ N}
    (h : ∀ x : M, x ∈ S ↔ e x ∈ T) : Module.finrank ℝ S = Module.finrank ℝ T := by
  rw [show S = T.comap e.toLinearMap from by ext x; exact h x]
  exact LinearEquiv.finrank_eq (e.ofSubmodule' T)

private lemma finrank_ker_toEuclideanLin_eq_mulVecLin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (A.toEuclideanLin - μ • LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (A.mulVecLin - μ • LinearMap.id)) := by
  let e : EuclideanSpace ℝ n ≃ₗ[ℝ] (n → ℝ) := WithLp.linearEquiv 2 ℝ (n → ℝ)
  refine finrank_eq_of_equiv e fun x ↦ ?_
  have hL : e (A.toEuclideanLin x - μ • x) = A.mulVecLin (e x) - μ • (e x) := by
    ext i; simp [e, Matrix.toLpLin_apply]
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← hL]; exact ⟨fun h ↦ h ▸ map_zero e, fun h ↦ e.injective (h.trans (map_zero e).symm)⟩

private lemma card_le_card_filter_eigenvaluesInc {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {A : Matrix n n ℝ} (hA : A.IsHermitian) {μ : ℝ} {x : ι → n → ℝ}
    (hli : LinearIndependent ℝ x) (heig : ∀ i, A *ᵥ x i = μ • x i) :
    Fintype.card ι ≤ #(Finset.univ.filter fun i ↦ hA.eigenvaluesInc i = μ) := by
  rw [card_filter_eigenvaluesInc_eq_finrank_ker_toEuclideanLin hA μ,
    finrank_ker_toEuclideanLin_eq_mulVecLin]
  have hle : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker (A.mulVecLin - μ • LinearMap.id) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.mulVecLin_apply, heig i, sub_self]
  exact (finrank_span_eq_card hli).symm.trans_le (Submodule.finrank_mono hle)

private lemma mulVec_eq_eigenvaluesInc_zero_of_rayleighQuotient {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : n → ℝ}
    (hx : x ≠ 0) (hrq : Matrix.rayleighQuotient A x = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩) :
    A *ᵥ x = hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩ • x := by
  set xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnorm : ‖xe‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hx (by simpa only [xe, WithLp.toLp_eq_zero] using h)
  set u : EuclideanSpace ℝ n := ‖xe‖⁻¹ • xe
  have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  set lam : ℝ := hA.eigenvaluesInc ⟨0, Fintype.card_pos⟩
  have hray : ⟪A.toEuclideanLin u, u⟫_ℝ = lam := by
    rw [← Matrix.rayleighQuotient_eq_inner_of_norm_eq_one A hu,
      show u.ofLp = ‖xe‖⁻¹ • x from rfl, Matrix.rayleighQuotient_smul A (inv_ne_zero hnorm) x, hrq]
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum_sq : ∑ i : Fin (Fintype.card n), ‖b.repr u i‖ ^ 2 = 1 := by
    have hsq := b.sum_sq_norm_inner_right u; simp_rw [← b.repr_apply_apply] at hsq
    rw [hsq, hu, one_pow]
  have hinner_sum : ⟪A.toEuclideanLin u, u⟫_ℝ =
      ∑ i : Fin (Fintype.card n), hA.eigenvalues₀ i * ‖b.repr u i‖ ^ 2 := by
    rw [← b.repr.inner_map_map (A.toEuclideanLin u) u, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial,
      hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace u i, Real.norm_eq_abs, sq_abs]
    change b.repr u i * (hA.eigenvalues₀ i * b.repr u i) = hA.eigenvalues₀ i * (b.repr u i) ^ 2
    ring
  have hdiff_sum :
      ∑ i : Fin (Fintype.card n), (hA.eigenvalues₀ i - lam) * ‖b.repr u i‖ ^ 2 = 0 := by
    have h2 : lam = ∑ i : Fin (Fintype.card n), lam * ‖b.repr u i‖ ^ 2 := by
      rw [← Finset.mul_sum, hsum_sq, mul_one]
    simp only [sub_mul, Finset.sum_sub_distrib]; linarith
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (sub_nonneg.mpr (hA.eigenvalues₀_antitone (by
      rw [Fin.le_def, Fin.val_rev]; have := i.isLt; dsimp; omega))) (sq_nonneg _)).mp hdiff_sum
  have hAu : A.toEuclideanLin u = lam • u := by
    apply b.repr.injective; apply PiLp.ext fun i ↦ ?_
    rw [b.repr.map_smul, PiLp.smul_apply, smul_eq_mul,
      hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace u i]
    rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hsub | hsq
    · change hA.eigenvalues₀ i * b.repr u i = lam * b.repr u i
      rw [show hA.eigenvalues₀ i = lam from sub_eq_zero.mp hsub]
    · have hz : b.repr u i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      change hA.eigenvalues₀ i * b.repr u i = lam * b.repr u i; rw [hz, mul_zero, mul_zero]
  have hs := congrArg (‖xe‖ • ·) hAu
  simp only [u, map_smul, smul_smul, mul_inv_cancel₀ hnorm, one_smul] at hs
  exact congrArg WithLp.ofLp (by simpa [smul_smul, mul_left_comm, mul_inv_cancel₀ hnorm] using hs)

private lemma mulVec_eq_eigenvaluesInc_last_of_rayleighQuotient {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : n → ℝ}
    (hx : x ≠ 0) (hrq : Matrix.rayleighQuotient A x =
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    A *ᵥ x =
      hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x := by
  have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := Fin.ext (by simp)
  have hneg := mulVec_eq_eigenvaluesInc_zero_of_rayleighQuotient hA.neg hx (by
    rw [Matrix.rayleighQuotient_neg_matrix, hA.eigenvaluesInc_neg, hrev, hrq])
  rw [Matrix.neg_mulVec, hA.eigenvaluesInc_neg, hrev, neg_smul] at hneg; exact neg_inj.mp hneg

private lemma exists_eigenvector_eigenvaluesInc_last {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ x : n → ℝ, x ≠ 0 ∧ A *ᵥ x =
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x ∧
      Matrix.rayleighQuotient A x =
        hA.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩
  let x : n → ℝ := ⇑(hA.eigenvectorBasis i₀)
  have hxne : x ≠ 0 := fun h0 ↦ hA.eigenvectorBasis.orthonormal.ne_zero i₀
    (WithLp.ofLp_injective 2 (by simpa [x] using h0))
  have hval : hA.eigenvalues i₀ = hA.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    simp only [i₀, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    congr 1; exact Fin.ext (by simp; omega)
  have heig : A *ᵥ x = hA.eigenvaluesInc
      ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ • x := by
    simpa only [hval] using hA.mulVec_eigenvectorBasis i₀
  have hxx : x ⬝ᵥ x ≠ 0 := fun h0 ↦ hxne (funext fun i ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j))).mp
      (by simpa [dotProduct, sq] using h0) i (Finset.mem_univ i)))
  exact ⟨x, hxne, heig, by rw [Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hxx]⟩

private lemma two_mul_card_mul_sum_sq_sub_sq_sum {α : Type*} (s : Finset α) (a : α → ℝ) :
    2 * ((#s : ℝ) * ∑ v ∈ s, a v ^ 2 - (∑ v ∈ s, a v) ^ 2) =
      ∑ u ∈ s, ∑ v ∈ s, (a u - a v) ^ 2 := by
  have hsub : ∀ u v : α, (a u - a v) ^ 2 = a u ^ 2 + a v ^ 2 - 2 * (a u * a v) := fun u v ↦ by ring
  simp only [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]; ring

private lemma sq_sum_le_card_mul_sum_sq' {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ v ∈ s, a v) ^ 2 ≤ (#s : ℝ) * ∑ v ∈ s, a v ^ 2 := by
  linarith [two_mul_card_mul_sum_sq_sub_sq_sum s a, show 0 ≤ ∑ u ∈ s, ∑ v ∈ s, (a u - a v) ^ 2
    from Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

private lemma eq_of_card_mul_sum_sq_eq_sq_sum {α : Type*} {s : Finset α} {a : α → ℝ}
    (heq : (#s : ℝ) * ∑ v ∈ s, a v ^ 2 = (∑ v ∈ s, a v) ^ 2) : ∀ u ∈ s, ∀ v ∈ s, a u = a v := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
    (by linarith [two_mul_card_mul_sum_sq_sub_sq_sum s a] : ∑ u ∈ s, ∑ v ∈ s, (a u - a v) ^ 2 = 0)
  intro u hu v hv; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (h1 u hu) v hv))

private lemma finset_val_bind_eq_sum {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    s.val.bind f = ∑ a ∈ s, f a := by
  classical induction s using Finset.induction with
  | empty => simp | @insert a s ha ih => simp [ha, ih]

end Helpers

/-! ### Ascending Vertex and Edge Laplacian Spectra, Multiplicities, and Rayleigh Quotients -/

section Spectra
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ascending eigenvalues `λ₁ ≤ ... ≤ λ_N` of `Γ.symNormLapMatrix`. -/
noncomputable def lapEigenvaluesInc (Γ : OrientedHypergraph V) : Fin (Fintype.card V) → ℝ :=
  Γ.isHermitian_symNormLapMatrix.eigenvaluesInc

lemma lapEigenvaluesInc_def (Γ : OrientedHypergraph V) :
    Γ.lapEigenvaluesInc = Γ.isHermitian_symNormLapMatrix.eigenvaluesInc := rfl

theorem lapEigenvaluesInc_mono (Γ : OrientedHypergraph V) : Monotone Γ.lapEigenvaluesInc :=
  Γ.isHermitian_symNormLapMatrix.eigenvaluesInc_mono

theorem lapEigenvaluesInc_nonneg (Γ : OrientedHypergraph V) (i : Fin (Fintype.card V)) :
    0 ≤ Γ.lapEigenvaluesInc i := Γ.posSemidef_symNormLapMatrix.eigenvaluesInc_nonneg i

@[simp] theorem negOrient_lapEigenvaluesInc (Γ : OrientedHypergraph V) :
    Γ.negOrient.lapEigenvaluesInc = Γ.lapEigenvaluesInc :=
  Matrix.IsHermitian.eigenvaluesInc_congr Γ.negOrient_symNormLapMatrix _ _

theorem charpoly_symNormLapMatrix (Γ : OrientedHypergraph V) : Γ.symNormLapMatrix.charpoly =
    ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (Γ.lapEigenvaluesInc i)) :=
  charpoly_eq_prod_eigenvaluesInc Γ.isHermitian_symNormLapMatrix

theorem roots_charpoly_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix.charpoly.roots = Multiset.map Γ.lapEigenvaluesInc Finset.univ.val :=
  roots_charpoly_eq_map_eigenvaluesInc Γ.isHermitian_symNormLapMatrix

/-- The smallest normalized Laplacian eigenvalue `λ₁(Γ)`. -/
noncomputable def smallestLapEig (Γ : OrientedHypergraph V) [Nonempty V] : ℝ :=
  Γ.lapEigenvaluesInc ⟨0, Fintype.card_pos⟩

lemma smallestLapEig_def (Γ : OrientedHypergraph V) [Nonempty V] :
    Γ.smallestLapEig = Γ.lapEigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl

theorem smallestLapEig_nonneg (Γ : OrientedHypergraph V) [Nonempty V] :
    0 ≤ Γ.smallestLapEig := Γ.lapEigenvaluesInc_nonneg _

theorem smallestLapEig_le_lapEigenvaluesInc (Γ : OrientedHypergraph V) [Nonempty V]
    (i : Fin (Fintype.card V)) : Γ.smallestLapEig ≤ Γ.lapEigenvaluesInc i :=
  Γ.lapEigenvaluesInc_mono (Fin.zero_le i)

@[simp] theorem negOrient_smallestLapEig (Γ : OrientedHypergraph V) [Nonempty V] :
    Γ.negOrient.smallestLapEig = Γ.smallestLapEig := by
  rw [smallestLapEig_def, smallestLapEig_def, negOrient_lapEigenvaluesInc]

/-- The largest normalized Laplacian eigenvalue `λ_N(Γ)`. -/
noncomputable def largestLapEig (Γ : OrientedHypergraph V) [Nonempty V] : ℝ :=
  Γ.lapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

lemma largestLapEig_def (Γ : OrientedHypergraph V) [Nonempty V] : Γ.largestLapEig =
    Γ.lapEigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

theorem largestLapEig_nonneg (Γ : OrientedHypergraph V) [Nonempty V] :
    0 ≤ Γ.largestLapEig := Γ.lapEigenvaluesInc_nonneg _

theorem lapEigenvaluesInc_le_largestLapEig (Γ : OrientedHypergraph V) [Nonempty V]
    (i : Fin (Fintype.card V)) : Γ.lapEigenvaluesInc i ≤ Γ.largestLapEig :=
  Γ.lapEigenvaluesInc_mono (by simpa [Fin.le_def] using Nat.le_sub_one_of_lt i.isLt)

theorem smallestLapEig_le_largestLapEig (Γ : OrientedHypergraph V) [Nonempty V] :
    Γ.smallestLapEig ≤ Γ.largestLapEig := Γ.smallestLapEig_le_lapEigenvaluesInc _

@[simp] theorem negOrient_largestLapEig (Γ : OrientedHypergraph V) [Nonempty V] :
    Γ.negOrient.largestLapEig = Γ.largestLapEig := by
  rw [largestLapEig_def, largestLapEig_def, negOrient_lapEigenvaluesInc]

/-- Ascending eigenvalues `μ₁ ≤ ... ≤ μ_M` of the edge Laplacian `Γ.edgeLapMatrix`. -/
noncomputable def edgeLapEigenvaluesInc (Γ : OrientedHypergraph V) :
    Fin (Fintype.card Γ.Edge) → ℝ := Γ.isHermitian_edgeLapMatrix.eigenvaluesInc

lemma edgeLapEigenvaluesInc_def (Γ : OrientedHypergraph V) :
    Γ.edgeLapEigenvaluesInc = Γ.isHermitian_edgeLapMatrix.eigenvaluesInc := rfl

theorem edgeLapEigenvaluesInc_mono (Γ : OrientedHypergraph V) : Monotone Γ.edgeLapEigenvaluesInc :=
  Γ.isHermitian_edgeLapMatrix.eigenvaluesInc_mono

theorem edgeLapEigenvaluesInc_nonneg (Γ : OrientedHypergraph V) (i : Fin (Fintype.card Γ.Edge)) :
    0 ≤ Γ.edgeLapEigenvaluesInc i := Γ.posSemidef_edgeLapMatrix.eigenvaluesInc_nonneg i

@[simp] theorem negOrient_edgeLapEigenvaluesInc (Γ : OrientedHypergraph V) :
    Γ.negOrient.edgeLapEigenvaluesInc = Γ.edgeLapEigenvaluesInc :=
  Matrix.IsHermitian.eigenvaluesInc_congr Γ.negOrient_edgeLapMatrix _ _

theorem charpoly_edgeLapMatrix (Γ : OrientedHypergraph V) : Γ.edgeLapMatrix.charpoly =
    ∏ i : Fin (Fintype.card Γ.Edge), (Polynomial.X - Polynomial.C (Γ.edgeLapEigenvaluesInc i)) :=
  charpoly_eq_prod_eigenvaluesInc Γ.isHermitian_edgeLapMatrix

theorem roots_charpoly_edgeLapMatrix (Γ : OrientedHypergraph V) :
    Γ.edgeLapMatrix.charpoly.roots = Multiset.map Γ.edgeLapEigenvaluesInc Finset.univ.val :=
  roots_charpoly_eq_map_eigenvaluesInc Γ.isHermitian_edgeLapMatrix

/-- The smallest edge Laplacian eigenvalue `μ₁(Γ)`. -/
noncomputable def smallestEdgeLapEig (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] : ℝ :=
  Γ.edgeLapEigenvaluesInc ⟨0, Fintype.card_pos⟩

lemma smallestEdgeLapEig_def (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    Γ.smallestEdgeLapEig = Γ.edgeLapEigenvaluesInc ⟨0, Fintype.card_pos⟩ := rfl

theorem smallestEdgeLapEig_nonneg (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    0 ≤ Γ.smallestEdgeLapEig := Γ.edgeLapEigenvaluesInc_nonneg _

theorem smallestEdgeLapEig_le_edgeLapEigenvaluesInc (Γ : OrientedHypergraph V) [Nonempty Γ.Edge]
    (i : Fin (Fintype.card Γ.Edge)) : Γ.smallestEdgeLapEig ≤ Γ.edgeLapEigenvaluesInc i :=
  Γ.edgeLapEigenvaluesInc_mono (Fin.zero_le i)

/-- The largest edge Laplacian eigenvalue `μ_M(Γ)`. -/
noncomputable def largestEdgeLapEig (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] : ℝ :=
  Γ.edgeLapEigenvaluesInc ⟨Fintype.card Γ.Edge - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

lemma largestEdgeLapEig_def (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    Γ.largestEdgeLapEig = Γ.edgeLapEigenvaluesInc
      ⟨Fintype.card Γ.Edge - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := rfl

theorem largestEdgeLapEig_nonneg (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    0 ≤ Γ.largestEdgeLapEig := Γ.edgeLapEigenvaluesInc_nonneg _

theorem edgeLapEigenvaluesInc_le_largestEdgeLapEig (Γ : OrientedHypergraph V) [Nonempty Γ.Edge]
    (i : Fin (Fintype.card Γ.Edge)) : Γ.edgeLapEigenvaluesInc i ≤ Γ.largestEdgeLapEig :=
  Γ.edgeLapEigenvaluesInc_mono (by simpa [Fin.le_def] using Nat.le_sub_one_of_lt i.isLt)

theorem smallestEdgeLapEig_le_largestEdgeLapEig (Γ : OrientedHypergraph V) [Nonempty Γ.Edge] :
    Γ.smallestEdgeLapEig ≤ Γ.largestEdgeLapEig := Γ.smallestEdgeLapEig_le_edgeLapEigenvaluesInc _

/-- Multiplicity `m_Γ(μ)` of `μ` as an eigenvalue of `Γ.symNormLapMatrix`. -/
noncomputable def lapMultiplicity (Γ : OrientedHypergraph V) (μ : ℝ) : ℕ := by
  classical exact #(Finset.univ.filter fun i ↦ Γ.lapEigenvaluesInc i = μ)

lemma lapMultiplicity_def (Γ : OrientedHypergraph V) (μ : ℝ) : Γ.lapMultiplicity μ =
    by classical exact #(Finset.univ.filter fun i ↦ Γ.lapEigenvaluesInc i = μ) := rfl

@[simp] theorem negOrient_lapMultiplicity (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.negOrient.lapMultiplicity μ = Γ.lapMultiplicity μ := by
  classical simp only [lapMultiplicity_def, negOrient_lapEigenvaluesInc]

/-- Multiplicity `m_Γ¹(μ)` of `μ` as an eigenvalue of `Γ.edgeLapMatrix`. -/
noncomputable def edgeLapMultiplicity (Γ : OrientedHypergraph V) (μ : ℝ) : ℕ := by
  classical exact #(Finset.univ.filter fun i ↦ Γ.edgeLapEigenvaluesInc i = μ)

lemma edgeLapMultiplicity_def (Γ : OrientedHypergraph V) (μ : ℝ) : Γ.edgeLapMultiplicity μ =
    by classical exact #(Finset.univ.filter fun i ↦ Γ.edgeLapEigenvaluesInc i = μ) := rfl

/-- `Γ.lapMultiplicity μ` equals the root multiplicity of `μ` in `Γ.symNormLapMatrix.charpoly`. -/
theorem lapMultiplicity_eq_roots_count (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.lapMultiplicity μ = Γ.symNormLapMatrix.charpoly.roots.count μ := by
  classical rw [lapMultiplicity_def]
  exact card_filter_eigenvaluesInc_eq_roots_count Γ.isHermitian_symNormLapMatrix μ

/-- `Γ.edgeLapMultiplicity μ` equals the root multiplicity of `μ` in `Γ.edgeLapMatrix.charpoly`. -/
theorem edgeLapMultiplicity_eq_roots_count (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.edgeLapMultiplicity μ = Γ.edgeLapMatrix.charpoly.roots.count μ := by
  classical rw [edgeLapMultiplicity_def]
  exact card_filter_eigenvaluesInc_eq_roots_count Γ.isHermitian_edgeLapMatrix μ

@[simp] theorem negOrient_edgeLapMultiplicity (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.negOrient.edgeLapMultiplicity μ = Γ.edgeLapMultiplicity μ := by
  rw [edgeLapMultiplicity_eq_roots_count, edgeLapMultiplicity_eq_roots_count]; congr 2
  have h1 : @Matrix.charpoly ℝ _ Γ.Edge inferInstance inferInstance Γ.negOrient.edgeLapMatrix =
      Γ.edgeLapMatrix.charpoly := by rw [negOrient_edgeLapMatrix]
  exact (charpoly_congr_inst _ _ _ _ Γ.negOrient.edgeLapMatrix).trans h1

/-- `Γ.lapMultiplicity μ` equals the dimension of `ker (ℒ(Γ).toEuclideanLin - μ • id)`. -/
theorem lapMultiplicity_eq_finrank_ker_symNormLapMatrix (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.lapMultiplicity μ = Module.finrank ℝ
      (LinearMap.ker (Γ.symNormLapMatrix.toEuclideanLin - μ • LinearMap.id)) := by
  classical rw [lapMultiplicity_def]
  exact card_filter_eigenvaluesInc_eq_finrank_ker_toEuclideanLin Γ.isHermitian_symNormLapMatrix μ

/-- Under positive vertex degrees, `Γ.lapMultiplicity μ` equals the dimension of the
`μ`-eigenspace `ker (L(Γ).mulVecLin - μ • id)` of `Γ.normLapMatrix`. -/
theorem lapMultiplicity_eq_finrank_ker_normLapMatrix {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (μ : ℝ) : Γ.lapMultiplicity μ =
      Module.finrank ℝ (LinearMap.ker (Γ.normLapMatrix.mulVecLin - μ • LinearMap.id)) := by
  rw [lapMultiplicity_eq_finrank_ker_symNormLapMatrix, finrank_ker_toEuclideanLin_eq_mulVecLin]
  let e : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
    { toFun := Γ.sqrtDegMatrix.mulVecLin, invFun := Γ.invSqrtDegMatrix.mulVecLin
      left_inv := fun _ ↦ by
        simp [Matrix.mulVec_mulVec, invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg]
      right_inv := fun _ ↦ by
        simp [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg]
      map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun _ _ ↦ map_smul _ _ _ }
  refine (finrank_eq_of_equiv e fun f ↦ ?_).symm
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.mulVecLin_apply, sub_eq_zero, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  exact (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg f μ).symm

/-- Any `k` linearly independent `μ`-eigenvectors of `Γ.normLapMatrix` satisfy
`k ≤ Γ.lapMultiplicity μ` when every vertex has positive degree. -/
theorem finrank_le_lapMultiplicity_of_linearIndependent {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {k : ℕ} {μ : ℝ} {f : Fin k → V → ℝ}
    (hli : LinearIndependent ℝ f) (heig : ∀ i, Γ.normLapMatrix *ᵥ f i = μ • f i) :
    k ≤ Γ.lapMultiplicity μ := by
  have hli' : LinearIndependent ℝ (fun i ↦ Γ.sqrtDegMatrix *ᵥ f i) := hli.map'
    Γ.sqrtDegMatrix.mulVecLin (LinearMap.ker_eq_bot.mpr (sqrtDegMatrix_mulVec_injective hdeg))
  have heig' : ∀ i, Γ.symNormLapMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ f i) =
      μ • (Γ.sqrtDegMatrix *ᵥ f i) := fun i ↦
    (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg (f i) μ).mpr (heig i)
  classical rw [lapMultiplicity_def, lapEigenvaluesInc_def]
  convert card_le_card_filter_eigenvaluesInc Γ.isHermitian_symNormLapMatrix hli' heig'
  exact (Fintype.card_fin k).symm

/-- `Γ.edgeLapMultiplicity μ` equals the dimension of `ker (L¹(Γ).toEuclideanLin - μ • id)`. -/
theorem edgeLapMultiplicity_eq_finrank_ker (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.edgeLapMultiplicity μ =
      Module.finrank ℝ (LinearMap.ker (Γ.edgeLapMatrix.toEuclideanLin - μ • LinearMap.id)) := by
  classical rw [edgeLapMultiplicity_def, edgeLapEigenvaluesInc_def]
  convert card_filter_eigenvaluesInc_eq_finrank_ker_toEuclideanLin Γ.isHermitian_edgeLapMatrix μ

/-- Any `k` linearly independent `μ`-eigenvectors of `Γ.edgeLapMatrix` satisfy
`k ≤ Γ.edgeLapMultiplicity μ`. -/
theorem finrank_le_edgeLapMultiplicity_of_linearIndependent {Γ : OrientedHypergraph V}
    {k : ℕ} {μ : ℝ} {γ : Fin k → Γ.Edge → ℝ} (hli : LinearIndependent ℝ γ)
    (heig : ∀ i, Γ.edgeLapMatrix *ᵥ γ i = μ • γ i) : k ≤ Γ.edgeLapMultiplicity μ := by
  classical rw [edgeLapMultiplicity_def, edgeLapEigenvaluesInc_def]
  convert card_le_card_filter_eigenvaluesInc Γ.isHermitian_edgeLapMatrix hli heig
  exact (Fintype.card_fin k).symm

private lemma sqrtDegMatrix_mulVec_ne_zero {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    {f : V → ℝ} (hf : f ≠ 0) : Γ.sqrtDegMatrix *ᵥ f ≠ 0 :=
  fun h0 ↦ hf (sqrtDegMatrix_mulVec_injective hdeg (by simpa only [Matrix.mulVec_zero] using h0))

/-- Under positive vertex degrees, `Γ.smallestLapEig ≤ Γ.rayleighQuotient f` for `f ≠ 0`. -/
theorem smallestLapEig_le_rayleighQuotient [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0) :
    Γ.smallestLapEig ≤ Γ.rayleighQuotient f := by
  rw [smallestLapEig_def, lapEigenvaluesInc_def, rayleighQuotient_eq_matrix_rayleighQuotient]
  exact Γ.isHermitian_symNormLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient
    (sqrtDegMatrix_mulVec_ne_zero hdeg hf)

/-- Under positive vertex degrees, `Γ.rayleighQuotient f ≤ Γ.largestLapEig` for `f ≠ 0`. -/
theorem rayleighQuotient_le_largestLapEig [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0) :
    Γ.rayleighQuotient f ≤ Γ.largestLapEig := by
  rw [largestLapEig_def, lapEigenvaluesInc_def, rayleighQuotient_eq_matrix_rayleighQuotient]
  exact Γ.isHermitian_symNormLapMatrix.rayleighQuotient_le_eigenvaluesInc_last
    (sqrtDegMatrix_mulVec_ne_zero hdeg hf)

/-- Every nonzero `γ : Γ.Edge → ℝ` satisfies `Γ.smallestEdgeLapEig ≤ Γ.edgeRayleighQuotient γ`. -/
theorem smallestEdgeLapEig_le_edgeRayleighQuotient {Γ : OrientedHypergraph V} [Nonempty Γ.Edge]
    {γ : Γ.Edge → ℝ} (hγ : γ ≠ 0) : Γ.smallestEdgeLapEig ≤ Γ.edgeRayleighQuotient γ :=
  (smallestEdgeLapEig_def Γ ▸ edgeLapEigenvaluesInc_def Γ ▸ edgeRayleighQuotient_def Γ γ ▸
    Γ.isHermitian_edgeLapMatrix.eigenvaluesInc_zero_le_rayleighQuotient hγ)

/-- Every nonzero `γ : Γ.Edge → ℝ` satisfies `Γ.edgeRayleighQuotient γ ≤ Γ.largestEdgeLapEig`. -/
theorem edgeRayleighQuotient_le_largestEdgeLapEig {Γ : OrientedHypergraph V} [Nonempty Γ.Edge]
    {γ : Γ.Edge → ℝ} (hγ : γ ≠ 0) : Γ.edgeRayleighQuotient γ ≤ Γ.largestEdgeLapEig :=
  (largestEdgeLapEig_def Γ ▸ edgeLapEigenvaluesInc_def Γ ▸ edgeRayleighQuotient_def Γ γ ▸
    Γ.isHermitian_edgeLapMatrix.rayleighQuotient_le_eigenvaluesInc_last hγ)

/-- Rayleigh-quotient equality at `λ₁`: if `Γ.rayleighQuotient f = Γ.smallestLapEig` for nonzero
`f` under positive vertex degrees, then `Γ.normLapMatrix *ᵥ f = Γ.smallestLapEig • f`. -/
theorem normLapMatrix_mulVec_eq_smallestLapEig_of_rayleighQuotient [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0)
    (hrq : Γ.rayleighQuotient f = Γ.smallestLapEig) :
    Γ.normLapMatrix *ᵥ f = Γ.smallestLapEig • f := by
  rw [rayleighQuotient_eq_matrix_rayleighQuotient, smallestLapEig_def, lapEigenvaluesInc_def] at hrq
  exact (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg f Γ.smallestLapEig).mp
    (mulVec_eq_eigenvaluesInc_zero_of_rayleighQuotient Γ.isHermitian_symNormLapMatrix
      (sqrtDegMatrix_mulVec_ne_zero hdeg hf) hrq)

/-- Rayleigh-quotient equality at `λ_N`: if `Γ.rayleighQuotient f = Γ.largestLapEig` for nonzero
`f` under positive vertex degrees, then `Γ.normLapMatrix *ᵥ f = Γ.largestLapEig • f`. -/
theorem normLapMatrix_mulVec_eq_largestLapEig_of_rayleighQuotient [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0)
    (hrq : Γ.rayleighQuotient f = Γ.largestLapEig) :
    Γ.normLapMatrix *ᵥ f = Γ.largestLapEig • f := by
  rw [rayleighQuotient_eq_matrix_rayleighQuotient, largestLapEig_def, lapEigenvaluesInc_def] at hrq
  exact (symNormLapMatrix_mulVec_sqrtDeg_iff hdeg f Γ.largestLapEig).mp
    (mulVec_eq_eigenvaluesInc_last_of_rayleighQuotient Γ.isHermitian_symNormLapMatrix
      (sqrtDegMatrix_mulVec_ne_zero hdeg hf) hrq)

/-- Rayleigh-quotient equality at `μ₁`: if `Γ.edgeRayleighQuotient γ = Γ.smallestEdgeLapEig` for
nonzero `γ`, then `Γ.edgeLapMatrix *ᵥ γ = Γ.smallestEdgeLapEig • γ`. -/
theorem edgeLapMatrix_mulVec_eq_smallestEdgeLapEig_of_rayleighQuotient {Γ : OrientedHypergraph V}
    [Nonempty Γ.Edge] {γ : Γ.Edge → ℝ} (hγ : γ ≠ 0)
    (hrq : Γ.edgeRayleighQuotient γ = Γ.smallestEdgeLapEig) :
    Γ.edgeLapMatrix *ᵥ γ = Γ.smallestEdgeLapEig • γ :=
  mulVec_eq_eigenvaluesInc_zero_of_rayleighQuotient Γ.isHermitian_edgeLapMatrix hγ
    (by rwa [edgeRayleighQuotient_def, smallestEdgeLapEig_def, edgeLapEigenvaluesInc_def] at hrq)

/-- Rayleigh-quotient equality at `μ_M`: if `Γ.edgeRayleighQuotient γ = Γ.largestEdgeLapEig` for
nonzero `γ`, then `Γ.edgeLapMatrix *ᵥ γ = Γ.largestEdgeLapEig • γ`. -/
theorem edgeLapMatrix_mulVec_eq_largestEdgeLapEig_of_rayleighQuotient {Γ : OrientedHypergraph V}
    [Nonempty Γ.Edge] {γ : Γ.Edge → ℝ} (hγ : γ ≠ 0)
    (hrq : Γ.edgeRayleighQuotient γ = Γ.largestEdgeLapEig) :
    Γ.edgeLapMatrix *ᵥ γ = Γ.largestEdgeLapEig • γ :=
  mulVec_eq_eigenvaluesInc_last_of_rayleighQuotient Γ.isHermitian_edgeLapMatrix hγ
    (by rwa [edgeRayleighQuotient_def, largestEdgeLapEig_def, edgeLapEigenvaluesInc_def] at hrq)

/-- Under positive vertex degrees, any nonzero `μ`-eigenvector of `Γ.normLapMatrix` has Rayleigh
quotient `μ`. -/
theorem rayleighQuotient_eq_of_normLapMatrix_mulVec {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {f : V → ℝ} (hf : f ≠ 0) {μ : ℝ}
    (heig : Γ.normLapMatrix *ᵥ f = μ • f) : Γ.rayleighQuotient f = μ := by
  rw [rayleighQuotient_eq_degInner_div hdeg, heig, degInner_smul_right,
    mul_div_cancel_right₀ _ ((degInner_self_pos_iff hdeg f).mpr hf).ne']

/-- Under positive vertex degrees, the sum of all vertex Laplacian eigenvalues equals `|V|`. -/
theorem sum_lapEigenvaluesInc_eq_card {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    ∑ i : Fin (Fintype.card V), Γ.lapEigenvaluesInc i = (Fintype.card V : ℝ) :=
  (Γ.trace_symNormLapMatrix_eq_card hdeg) ▸
    sum_eigenvaluesInc_eq_trace Γ.isHermitian_symNormLapMatrix

/-- Under positive vertex degrees, the sum of all edge Laplacian eigenvalues equals `|V|`. -/
theorem sum_edgeLapEigenvaluesInc_eq_card {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    ∑ i : Fin (Fintype.card Γ.Edge), Γ.edgeLapEigenvaluesInc i = (Fintype.card V : ℝ) :=
  (Γ.trace_edgeLapMatrix_eq_trace_symNormLapMatrix.trans (Γ.trace_symNormLapMatrix_eq_card hdeg)) ▸
    sum_eigenvaluesInc_eq_trace Γ.isHermitian_edgeLapMatrix

/-- Under positive vertex degrees on a hypergraph with at least one edge, `μ₁ ≤ |V| / |E|`. -/
theorem smallestEdgeLapEig_le_div {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    [Nonempty Γ.Edge] :
    Γ.smallestEdgeLapEig ≤ (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), ← sum_edgeLapEigenvaluesInc_eq_card hdeg]
  exact (show Γ.smallestEdgeLapEig * (Fintype.card Γ.Edge : ℝ) =
    ∑ _ : Fin (Fintype.card Γ.Edge), Γ.smallestEdgeLapEig by simp [mul_comm]).trans_le
    (Finset.sum_le_sum fun i _ ↦ Γ.smallestEdgeLapEig_le_edgeLapEigenvaluesInc i)

/-- Under positive vertex degrees on a hypergraph with at least one edge, `|V| / |E| ≤ μ_M`. -/
theorem div_le_largestEdgeLapEig {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    [Nonempty Γ.Edge] :
    (Fintype.card V : ℝ) / (Fintype.card Γ.Edge : ℝ) ≤ Γ.largestEdgeLapEig := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), ← sum_edgeLapEigenvaluesInc_eq_card hdeg]
  exact (Finset.sum_le_sum fun i _ ↦ Γ.edgeLapEigenvaluesInc_le_largestEdgeLapEig i).trans_eq
    (by simp [mul_comm])

end Spectra

/-! ### Nonzero Spectrum Equivalence Between `L` and `L¹` -/

section EdgeDuality
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Characteristic-polynomial duality: `X ^ |E| * charpoly ℒ(Γ) = X ^ |V| * charpoly L¹(Γ)`. -/
theorem pow_card_edge_mul_charpoly_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Polynomial.X ^ Fintype.card Γ.Edge * Γ.symNormLapMatrix.charpoly =
      Polynomial.X ^ Fintype.card V * Γ.edgeLapMatrix.charpoly := by
  rw [symNormLapMatrix_eq_mul_transpose, edgeLapMatrix_eq_transpose_mul]
  exact Matrix.charpoly_mul_comm' _ _

private lemma roots_count_charpoly_duality (Γ : OrientedHypergraph V) (μ : ℝ) :
    (Fintype.card Γ.Edge * if μ = 0 then 1 else 0) + Γ.lapMultiplicity μ =
      (Fintype.card V * if μ = 0 then 1 else 0) + Γ.edgeLapMultiplicity μ := by
  rw [lapMultiplicity_eq_roots_count, edgeLapMultiplicity_eq_roots_count]
  have hroots := congrArg (fun p : Polynomial ℝ ↦ p.roots.count μ)
    (pow_card_edge_mul_charpoly_symNormLapMatrix Γ)
  rwa [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      Γ.symNormLapMatrix.charpoly_monic.ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      Γ.edgeLapMatrix.charpoly_monic.ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow, Multiset.count_add, Multiset.count_add,
    Multiset.count_nsmul, Multiset.count_nsmul, Multiset.count_singleton] at hroots

/-- For every nonzero `μ ≠ 0`, `Γ.lapMultiplicity μ = Γ.edgeLapMultiplicity μ`. -/
theorem lapMultiplicity_eq_edgeLapMultiplicity_of_ne_zero (Γ : OrientedHypergraph V) {μ : ℝ}
    (hμ : μ ≠ 0) : Γ.lapMultiplicity μ = Γ.edgeLapMultiplicity μ := by
  simpa [hμ] using roots_count_charpoly_duality Γ μ

/-- Zero-eigenvalue multiplicity relation in `ℕ`: `m_V(0) + |E| = |V| + m_E(0)`. -/
theorem lapMultiplicity_zero_add_card_edge (Γ : OrientedHypergraph V) :
    Γ.lapMultiplicity 0 + Fintype.card Γ.Edge = Fintype.card V + Γ.edgeLapMultiplicity 0 := by
  have h := roots_count_charpoly_duality Γ 0; simp only [↓reduceIte, mul_one] at h; omega

/-- Zero-eigenvalue multiplicity difference: `m_V(0) - m_E(0) = |V| - |E|` in `ℤ`. -/
theorem lapMultiplicity_zero_sub_edgeLapMultiplicity_zero (Γ : OrientedHypergraph V) :
    (Γ.lapMultiplicity 0 : ℤ) - (Γ.edgeLapMultiplicity 0 : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card Γ.Edge : ℤ) := by
  have h := Γ.lapMultiplicity_zero_add_card_edge; omega

/-- Whenever `|V| < |E|`, the smallest edge Laplacian eigenvalue vanishes (`μ₁ = 0`). -/
theorem smallestEdgeLapEig_eq_zero_of_card_lt {Γ : OrientedHypergraph V} [Nonempty Γ.Edge]
    (hcard : Fintype.card V < Fintype.card Γ.Edge) : Γ.smallestEdgeLapEig = 0 := by
  classical
  have hmult : 0 < Γ.edgeLapMultiplicity 0 := by
    have h := Γ.lapMultiplicity_zero_add_card_edge; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (edgeLapMultiplicity_def Γ 0 ▸ hmult)
  exact le_antisymm ((Γ.smallestEdgeLapEig_le_edgeLapEigenvaluesInc i).trans
    (Finset.mem_filter.mp hi).2.le) Γ.smallestEdgeLapEig_nonneg

/-- Algebraic intertwining: `L(Γ) (D(Γ)⁻¹ I(Γ) γ) = D(Γ)⁻¹ I(Γ) (L¹(Γ) γ)` unconditionally. -/
theorem normLapMatrix_mulVec_invDeg_incMatrix (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    Γ.normLapMatrix *ᵥ (Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ)) =
      Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ (Γ.edgeLapMatrix *ᵥ γ)) := by
  rw [normLapMatrix_def, kirchhoffMatrix_def, edgeLapMatrix_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Lifting a nonzero `μ`-eigenvector `γ` of `Γ.edgeLapMatrix` (`μ ≠ 0`) to a nonzero
`μ`-eigenvector `D(Γ)⁻¹ I(Γ) γ` of `Γ.normLapMatrix`. -/
theorem eigenvector_normLapMatrix_of_edgeLapMatrix {Γ : OrientedHypergraph V} {μ : ℝ}
    {γ : Γ.Edge → ℝ} (hμ : μ ≠ 0) (hγ : γ ≠ 0) (heig : Γ.edgeLapMatrix *ᵥ γ = μ • γ) :
    Γ.normLapMatrix *ᵥ (Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ)) =
        μ • (Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ)) ∧ Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ) ≠ 0 := by
  refine ⟨by rw [normLapMatrix_mulVec_invDeg_incMatrix, heig, Matrix.mulVec_smul,
    Matrix.mulVec_smul], fun h0 ↦ hγ ?_⟩
  have h1 := congrArg (Γ.incMatrixᵀ *ᵥ ·) h0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← edgeLapMatrix_def, heig,
    smul_eq_zero] at h1
  exact h1.resolve_left hμ

/-- Lifting any linearly independent family of `μ`-eigenvectors (`μ ≠ 0`) of `Γ.edgeLapMatrix`
via `γ ↦ D(Γ)⁻¹ I(Γ) γ` yields linearly independent `μ`-eigenvectors of `Γ.normLapMatrix`. -/
theorem linearIndependent_normLapMatrix_of_edgeLapMatrix {Γ : OrientedHypergraph V} {μ : ℝ}
    (hμ : μ ≠ 0) {ι : Type*} {γ : ι → Γ.Edge → ℝ} (hli : LinearIndependent ℝ γ)
    (heig : ∀ i, Γ.edgeLapMatrix *ᵥ γ i = μ • γ i) :
    LinearIndependent ℝ (fun i ↦ Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ i)) ∧
      ∀ i, Γ.normLapMatrix *ᵥ (Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ i)) =
        μ • (Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ γ i)) := by
  refine ⟨linearIndependent_iff'.mpr fun s c hc ↦ ?_, fun i ↦ by
    rw [normLapMatrix_mulVec_invDeg_incMatrix, heig i, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩
  have hL1 := congrArg (Γ.incMatrixᵀ *ᵥ ·) (by simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    using hc : Γ.invDegMatrix *ᵥ (Γ.incMatrix *ᵥ ∑ i ∈ s, c i • γ i) = 0)
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← edgeLapMatrix_def,
    Matrix.mulVec_sum] at hL1
  have hcomb : μ • ∑ i ∈ s, c i • γ i = 0 := by
    rw [Finset.smul_sum]; simp_rw [smul_comm μ, ← heig, ← Matrix.mulVec_smul]; exact hL1
  exact linearIndependent_iff'.mp hli s c ((smul_eq_zero.mp hcomb).resolve_left hμ)

end EdgeDuality

/-! ### Zero-Adjacency Dichotomy, Bipartite Isospectrality, and Component Decomposition -/

section StructuralSpectra
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under positive vertex degrees on nonempty `V`, vanishing of `Γ.adjMatrix` is equivalent to
`L(Γ) = I`, to every eigenvalue equalling `1`, to `λ₁ = 1`, and to `λ_N = 1`. -/
theorem adjMatrix_eq_zero_tfae [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) :
    List.TFAE [Γ.adjMatrix = 0, Γ.normLapMatrix = 1, ∀ i, Γ.lapEigenvaluesInc i = 1,
      Γ.smallestLapEig = 1, Γ.largestLapEig = 1] := by
  tfae_have 1 ↔ 2 := (Γ.normLapMatrix_eq_one_iff_adjMatrix_eq_zero hdeg).symm
  tfae_have 1 → 3 := fun hA i ↦ by
    have h1 := (Γ.symNormLapMatrix_eq_one_iff_adjMatrix_eq_zero hdeg).mpr hA
    have hmem : Γ.lapEigenvaluesInc i ∈ Γ.symNormLapMatrix.charpoly.roots :=
      roots_charpoly_symNormLapMatrix Γ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [h1, Matrix.charpoly_one, Polynomial.roots_pow, ← Polynomial.C_1,
      Polynomial.roots_X_sub_C, Multiset.mem_nsmul] at hmem
    exact Multiset.mem_singleton.mp hmem.2
  tfae_have 3 → 4 := fun h ↦ h _
  tfae_have 3 → 5 := fun h ↦ h _
  tfae_have 4 → 3 := fun h1 i ↦ sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (h1 ▸ Γ.smallestLapEig_le_lapEigenvaluesInc j)).mp
      (by simp [Γ.sum_lapEigenvaluesInc_eq_card hdeg]) i (Finset.mem_univ i))
  tfae_have 5 → 3 := fun hN i ↦ (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr ((Γ.lapEigenvaluesInc_le_largestLapEig j).trans hN.le)).mp
      (by simp [Γ.sum_lapEigenvaluesInc_eq_card hdeg]) i (Finset.mem_univ i))).symm
  tfae_have 3 → 1 := fun h ↦ by
    have heig : ∀ v : V, Γ.isHermitian_symNormLapMatrix.eigenvalues v = 1 := fun v ↦ by
      let i := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v).rev
      simpa [lapEigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Matrix.IsHermitian.eigenvalues, i, Fin.rev_rev] using h i
    have hspec := Γ.isHermitian_symNormLapMatrix.spectral_theorem
    rw [show (RCLike.ofReal ∘ Γ.isHermitian_symNormLapMatrix.eigenvalues : V → ℝ) = fun _ ↦ 1 from
      funext fun v ↦ by simp [heig v], Matrix.diagonal_one, map_one] at hspec
    exact (Γ.symNormLapMatrix_eq_one_iff_adjMatrix_eq_zero hdeg).mp hspec
  tfae_finish

/-- If `Γ.adjMatrix ≠ 0` under positive vertex degrees on nonempty `V`, then `λ₁ < 1 < λ_N`. -/
theorem smallestLapEig_lt_one_and_one_lt_largestLapEig_of_adjMatrix_ne_zero [Nonempty V]
    {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) (hA : Γ.adjMatrix ≠ 0) :
    Γ.smallestLapEig < 1 ∧ 1 < Γ.largestLapEig := by
  have htfae := adjMatrix_eq_zero_tfae hdeg
  have hne1 : Γ.smallestLapEig ≠ 1 := fun h ↦ hA ((htfae.out 4 1).mp h)
  have hneN : Γ.largestLapEig ≠ 1 := fun h ↦ hA ((htfae.out 5 1).mp h)
  constructor
  · by_contra! hge; have hgt : 1 < Γ.smallestLapEig := lt_of_le_of_ne hge hne1.symm
    linarith [Γ.sum_lapEigenvaluesInc_eq_card hdeg,
      ((show (Fintype.card V : ℝ) = ∑ _ : Fin (Fintype.card V), (1 : ℝ) by simp).trans_lt
        (Finset.sum_lt_sum (fun _ _ ↦ hgt.le)
          ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _, hgt⟩)).trans_le
        (Finset.sum_le_sum fun i _ ↦ Γ.smallestLapEig_le_lapEigenvaluesInc i)]
  · by_contra! hle; have hlt : Γ.largestLapEig < 1 := lt_of_le_of_ne hle hneN
    linarith [Γ.sum_lapEigenvaluesInc_eq_card hdeg,
      (Finset.sum_le_sum fun i _ ↦ Γ.lapEigenvaluesInc_le_largestLapEig i).trans_lt
        ((Finset.sum_lt_sum (fun _ _ ↦ hlt.le)
          ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _, hlt⟩).trans_eq
          (show ∑ _ : Fin (Fintype.card V), (1 : ℝ) = Fintype.card V by simp))]

/-- Every bipartite oriented hypergraph has the same vertex normalized Laplacian spectrum as its
underlying hypergraph `Γ.underlying`. -/
theorem IsBipartite.lapEigenvaluesInc_eq_underlying {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) : Γ.lapEigenvaluesInc = Γ.underlying.lapEigenvaluesInc := by
  obtain ⟨S, _, _, _, hSS, _, _, _, _, hLsym, _⟩ := hbip.exists_diagonal_conj_matrices
  have hchar : Γ.symNormLapMatrix.charpoly = Γ.underlying.symNormLapMatrix.charpoly := by
    rw [← hLsym, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
  exact eigenvaluesInc_eq_of_charpoly_eq
    Γ.isHermitian_symNormLapMatrix Γ.underlying.isHermitian_symNormLapMatrix hchar

/-- Every bipartite oriented hypergraph has the same edge Laplacian spectrum as its underlying
hypergraph `Γ.underlying`. -/
theorem IsBipartite.edgeLapEigenvaluesInc_eq_underlying {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) : Γ.edgeLapEigenvaluesInc = Γ.underlying.edgeLapEigenvaluesInc := by
  obtain ⟨_, T, _, _, _, hTT, _, _, _, _, hE⟩ := hbip.exists_diagonal_conj_matrices
  let M : Matrix Γ.Edge Γ.Edge ℝ := Γ.underlying.edgeLapMatrix
  have hM : M.IsHermitian := Γ.underlying.isHermitian_edgeLapMatrix
  have hchar : Γ.edgeLapMatrix.charpoly = M.charpoly := by
    have hE' : T * Γ.edgeLapMatrix * T = M := hE
    rw [← hE', Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTT, Matrix.one_mul]
  rw [edgeLapEigenvaluesInc_def, edgeLapEigenvaluesInc_def]
  exact eq_of_heq
    ((heq_of_eq (eigenvaluesInc_eq_of_charpoly_eq Γ.isHermitian_edgeLapMatrix hM hchar)).trans
      (eigenvaluesInc_heq_inst _ _ _ _ M hM))

theorem IsBipartite.smallestLapEig_eq_underlying [Nonempty V] {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) : Γ.smallestLapEig = Γ.underlying.smallestLapEig := by
  rw [smallestLapEig_def, smallestLapEig_def, hbip.lapEigenvaluesInc_eq_underlying]

theorem IsBipartite.largestLapEig_eq_underlying [Nonempty V] {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) : Γ.largestLapEig = Γ.underlying.largestLapEig := by
  rw [largestLapEig_def, largestLapEig_def, hbip.lapEigenvaluesInc_eq_underlying]

theorem IsBipartite.lapMultiplicity_eq_underlying {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) (μ : ℝ) : Γ.lapMultiplicity μ = Γ.underlying.lapMultiplicity μ := by
  classical simp only [lapMultiplicity_def, hbip.lapEigenvaluesInc_eq_underlying]

/-- On finite `V`, the finset of connected components `C : Finset V` of `Γ`. -/
noncomputable def componentFinset (Γ : OrientedHypergraph V) : Finset (Finset V) := by
  classical exact Finset.univ.image fun v : V ↦ Finset.univ.filter fun w : V ↦ Γ.VertReachable v w

lemma componentFinset_def (Γ : OrientedHypergraph V) : Γ.componentFinset = by
  classical exact Finset.univ.image fun v : V ↦
    Finset.univ.filter fun w : V ↦ Γ.VertReachable v w := rfl

omit [DecidableEq V] in
private lemma coe_filter_vertReachable_eq_componentOf (Γ : OrientedHypergraph V) (v : V)
    [DecidablePred fun w : V ↦ Γ.VertReachable v w] :
    ((Finset.univ.filter fun w : V ↦ Γ.VertReachable v w : Finset V) : Set V) =
      Γ.componentOf v := by
  ext w; simp [mem_componentOf_iff]

@[simp, grind =] theorem mem_componentFinset {Γ : OrientedHypergraph V} {C : Finset V} :
    C ∈ Γ.componentFinset ↔ (C : Set V) ∈ Γ.components := by
  classical
  simp only [componentFinset_def, Finset.mem_image, Finset.mem_univ, true_and, mem_components_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (coe_filter_vertReachable_eq_componentOf Γ v).symm.trans (by rw [hv])⟩,
    fun ⟨v, hv⟩ ↦
      ⟨v, Finset.coe_injective ((coe_filter_vertReachable_eq_componentOf Γ v).trans hv)⟩⟩

theorem card_componentFinset (Γ : OrientedHypergraph V) :
    #Γ.componentFinset = Γ.componentCount := by
  rw [componentCount_def, Hypergraph.componentCount_def, ← components_def]
  have himg : (Finset.image (fun C : Finset V ↦ (C : Set V)) Γ.componentFinset : Set (Set V)) =
      Γ.components := by
    ext C; simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_componentFinset]
    exact ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ hS, fun hC ↦ by
      obtain ⟨v, hv⟩ := mem_components_iff.mp hC; classical
      refine ⟨Finset.univ.filter fun w : V ↦ Γ.VertReachable v w, ?_,
        (coe_filter_vertReachable_eq_componentOf Γ v).trans hv⟩
      rw [coe_filter_vertReachable_eq_componentOf]; exact mem_components_iff.mpr ⟨v, rfl⟩⟩
  rw [← himg, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective]

theorem nonempty_of_mem_componentFinset {Γ : OrientedHypergraph V} {C : Finset V}
    (hC : C ∈ Γ.componentFinset) : C.Nonempty := by
  obtain ⟨v, hv⟩ := mem_components_iff.mp (mem_componentFinset.mp hC)
  exact ⟨v, Finset.mem_coe.mp (hv ▸ mem_componentOf_iff.mpr (VertReachable.refl Γ v))⟩

/-- Vertices in different connected components have zero entry in `Γ.symNormLapMatrix`. -/
theorem symNormLapMatrix_apply_eq_zero_of_not_vertReachable {Γ : OrientedHypergraph V} {u v : V}
    (h : ¬ Γ.VertReachable u v) : Γ.symNormLapMatrix u v = 0 := by
  rw [symNormLapMatrix_apply, (by
    rw [kirchhoffMatrix_apply]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hu : u ∈ (e.val : Set V)
    · rw [Γ.orient_eq_zero_of_notMem fun hv' ↦
        h (VertReachable.of_mem_edges (mem_edgeFinset.mp e.property) hu hv')]; simp
    · rw [Γ.orient_eq_zero_of_notMem hu]; simp : Γ.kirchhoffMatrix u v = 0), mul_zero, zero_mul]

/-- **Component-wise spectrum decomposition (`rmk:spectrumconcomp`)**: the characteristic polynomial
of `Γ.symNormLapMatrix` factors as the product of the characteristic polynomials of its
connected-component principal submatrices. -/
theorem charpoly_symNormLapMatrix_eq_prod_components (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix.charpoly = ∏ C ∈ Γ.componentFinset,
      (Γ.symNormLapMatrix.submatrix (Subtype.val : ↥C → V) (Subtype.val : ↥C → V)).charpoly := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let comp (v : V) : Finset V := Finset.univ.filter fun w ↦ Γ.VertReachable v w
  let rep (v : V) : Fin (Fintype.card V) :=
    ((comp v).image eV).min' ⟨eV v, Finset.mem_image_of_mem _ (by simp [comp])⟩
  have hrep_mem : ∀ v : V, eV.symm (rep v) ∈ comp v := fun v ↦ by
    have hmin : rep v ∈ (comp v).image eV := Finset.min'_mem ((comp v).image eV) _
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmin; rw [eV.symm_apply_eq.mpr hxe.symm]; exact hx
  have hcomp_eq : ∀ u v : V, Γ.VertReachable u v ↔ comp u = comp v := fun u v ↦
    ⟨fun huv ↦ by ext w; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]; exact
      ⟨fun h ↦ huv.symm.trans h, fun h ↦ huv.trans h⟩,
      fun heq ↦ (Finset.mem_filter.mp (heq ▸ (by simp [comp] : v ∈ comp v))).2⟩
  have hrep_eq : ∀ u v : V, Γ.VertReachable u v ↔ rep u = rep v := fun u v ↦
    ⟨fun huv ↦ by simp only [rep, (hcomp_eq u v).mp huv], fun heq ↦
      (Finset.mem_filter.mp (hrep_mem u)).2.trans (Finset.mem_filter.mp (heq ▸ hrep_mem v)).2.symm⟩
  have hbt : Γ.symNormLapMatrix.BlockTriangular rep := fun u v huv ↦
    symNormLapMatrix_apply_eq_zero_of_not_vertReachable fun hr ↦
      (ne_of_lt huv).symm ((hrep_eq u v).mp hr)
  rw [hbt.charpoly_eq]
  refine Finset.prod_bij (fun r _ ↦ comp (eV.symm r))
    (fun r hr ↦ by obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hr; rw [mem_componentFinset,
      coe_filter_vertReachable_eq_componentOf]; exact mem_components_iff.mpr ⟨_, rfl⟩)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hr₁; obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp hr₂
      have hv1 : eV.symm (rep v₁) ∈ comp (eV.symm (rep v₂)) := by rw [← heq]; simp [comp]
      exact (hrep_eq v₁ v₂).mp (((Finset.mem_filter.mp (hrep_mem v₁)).2.trans
        (Finset.mem_filter.mp hv1).2.symm).trans (Finset.mem_filter.mp (hrep_mem v₂)).2.symm))
    (fun C hC ↦ by
      obtain ⟨v₀, hv₀⟩ := mem_components_iff.mp (mem_componentFinset.mp hC)
      refine ⟨rep v₀, Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.coe_injective ?_⟩
      rw [coe_filter_vertReachable_eq_componentOf, ← hv₀, componentOf_def, componentOf_def]
      exact (Hypergraph.componentOf_eq_componentOf_iff (Set.mem_univ _)).mpr
        (Finset.mem_filter.mp (hrep_mem v₀)).2.symm)
    (fun r hr ↦ by
      obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.mp hr
      have hrv : Γ.VertReachable v₀ (eV.symm (rep v₀)) := (Finset.mem_filter.mp (hrep_mem v₀)).2
      have heqv : ∀ u : V, rep u = rep v₀ ↔ u ∈ comp (eV.symm (rep v₀)) := fun u ↦ by
        rw [← hrep_eq u v₀]; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun huv ↦ hrv.symm.trans huv.symm, fun hru ↦ hru.symm.trans hrv.symm⟩
      rw [← Matrix.charpoly_reindex (Equiv.subtypeEquivRight heqv)]; rfl)

/-- Multiset decomposition of `Γ.lapEigenvaluesInc` across `Γ.componentFinset`. -/
theorem map_lapEigenvaluesInc_eq_sum_components (Γ : OrientedHypergraph V) :
    Multiset.map Γ.lapEigenvaluesInc Finset.univ.val = ∑ C ∈ Γ.componentFinset, Multiset.map
      (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V)).eigenvaluesInc
      Finset.univ.val := by
  rw [← roots_charpoly_symNormLapMatrix, Γ.charpoly_symNormLapMatrix_eq_prod_components,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      fun C _ ↦ Matrix.charpoly_monic _ |>.ne_zero), finset_val_bind_eq_sum]
  exact Finset.sum_congr rfl fun C _ ↦ roots_charpoly_eq_map_eigenvaluesInc
    (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V))

/-- Component-wise additivity of eigenvalue multiplicities `Γ.lapMultiplicity μ`. -/
theorem lapMultiplicity_eq_sum_components (Γ : OrientedHypergraph V) (μ : ℝ) :
    Γ.lapMultiplicity μ = ∑ C ∈ Γ.componentFinset, by classical exact #(Finset.univ.filter fun i ↦
      (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V)).eigenvaluesInc i = μ) := by
  classical
  rw [lapMultiplicity_eq_roots_count, Γ.charpoly_symNormLapMatrix_eq_prod_components,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr
      fun C _ ↦ Matrix.charpoly_monic _ |>.ne_zero), finset_val_bind_eq_sum]
  have hcount : ∀ s : Finset (Finset V), (∑ C ∈ s, (Γ.symNormLapMatrix.submatrix
      (Subtype.val : ↥C → V) (Subtype.val : ↥C → V)).charpoly.roots).count μ =
      ∑ C ∈ s, (Γ.symNormLapMatrix.submatrix (Subtype.val : ↥C → V)
        (Subtype.val : ↥C → V)).charpoly.roots.count μ := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
  rw [hcount]; exact Finset.sum_congr rfl fun C _ ↦ (card_filter_eigenvaluesInc_eq_roots_count
    (Γ.isHermitian_symNormLapMatrix.submatrix (Subtype.val : ↥C → V)) μ).symm

end StructuralSpectra

/-! ### Mulas (2021) Largest-Eigenvalue Bound and Unoriented Uniform Multiplicity -/

section MulasBounds
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sum_edge_sum_sq_eq_degInner (Γ : OrientedHypergraph V) (f : V → ℝ) :
    (∑ e ∈ Γ.edgeFinset, ∑ v ∈ e, f v ^ 2) = Γ.degInner f f := by
  classical
  rw [Finset.sum_congr rfl (fun e _ ↦ by rw [← Finset.sum_filter]; congr 1; ext v; simp :
    ∀ e ∈ Γ.edgeFinset, ∑ v ∈ e, f v ^ 2 = ∑ v : V, if v ∈ e then f v ^ 2 else 0),
    Finset.sum_comm, degInner_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcard : #(Γ.edgeFinset.filter fun e ↦ v ∈ e) = Γ.degree v := by
    rw [← Γ.card_incEdgeFinset v, incEdgeFinset_def]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]; ring

omit [DecidableEq V] in
private lemma edge_sq_sum_le_card_mul_sum_sq (Γ : OrientedHypergraph V) (f : V → ℝ)
    {e : Finset V} (he : e ∈ Γ.edgeFinset) :
    (∑ v ∈ e, ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v) ^ 2 ≤ (#e : ℝ) * ∑ v ∈ e, f v ^ 2 := by
  refine (sq_sum_le_card_mul_sum_sq' e _).trans_eq ?_
  congr 1; refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [mul_pow, ← Γ.incMatrix_apply v ⟨e, he⟩, Γ.incMatrix_apply_sq_of_mem hv, one_mul]

omit [DecidableEq V] in
private lemma eq_of_rayleighQuotient_eq_maxCard {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) {M : ℕ} (hM : ∀ e ∈ Γ.edgeFinset, #e ≤ M)
    {f : V → ℝ} (hf : f ≠ 0) (hrq : Γ.rayleighQuotient f = (M : ℝ)) :
    (∀ e ∈ Γ.edgeFinset, #e = M ∨ ∑ v ∈ e, f v ^ 2 = 0) ∧ (∀ e ∈ Γ.edgeFinset, ∀ u ∈ e, ∀ v ∈ e,
      ((Γ.orient u (e : Set V) : ℤ) : ℝ) * f u = ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v) := by
  have hnum_eq : (∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2) =
      (M : ℝ) * Γ.degInner f f := by
    rw [rayleighQuotient_def, div_eq_iff ((degInner_self_pos_iff hdeg f).mpr hf).ne'] at hrq
    exact hrq
  rw [Finset.sum_coe_sort Γ.edgeFinset (fun e ↦ (∑ v ∈ e,
    ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v) ^ 2), ← sum_edge_sum_sq_eq_degInner,
    Finset.mul_sum] at hnum_eq
  have hle1 : ∀ e ∈ Γ.edgeFinset, (∑ v ∈ e, ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v) ^ 2 ≤
      (#e : ℝ) * ∑ v ∈ e, f v ^ 2 := fun e he ↦ edge_sq_sum_le_card_mul_sum_sq Γ f he
  have hle2 : ∀ e ∈ Γ.edgeFinset, (#e : ℝ) * ∑ v ∈ e, f v ^ 2 ≤ (M : ℝ) * ∑ v ∈ e, f v ^ 2 :=
    fun e he ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM e he))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdiff_eq := (Finset.sum_eq_zero_iff_of_nonneg fun e he ↦
    sub_nonneg.mpr ((hle1 e he).trans (hle2 e he))).mp (by
      rw [Finset.sum_sub_distrib, hnum_eq, sub_self])
  refine ⟨fun e he ↦ ?_, fun e he u hu v hv ↦ ?_⟩
  · have hmul0 : ((M : ℝ) - #e) * ∑ v ∈ e, f v ^ 2 = 0 := by
      have := sub_eq_zero.mp (hdiff_eq e he); have := hle1 e he; have := hle2 e he; linarith
    exact (mul_eq_zero.mp hmul0).elim
      (fun h ↦ Or.inl (Nat.cast_injective (sub_eq_zero.mp h).symm)) Or.inr
  · have hsum_sq : ∑ w ∈ e, (((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w) ^ 2 = ∑ w ∈ e, f w ^ 2 :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [mul_pow, ← Γ.incMatrix_apply w ⟨e, he⟩, Γ.incMatrix_apply_sq_of_mem hw, one_mul]
    have hcs_eq : (#e : ℝ) * ∑ w ∈ e, (((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w) ^ 2 =
        (∑ w ∈ e, ((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w) ^ 2 := by
      rw [hsum_sq]; have := sub_eq_zero.mp (hdiff_eq e he); have := hle1 e he
      have := hle2 e he; linarith
    exact eq_of_card_mul_sum_sq_eq_sq_sum hcs_eq u hu v hv

omit [DecidableEq V] in
/-- Under positive vertex degrees on a hypergraph with at least one edge, every nonzero function's
Rayleigh quotient is bounded above by the maximum edge cardinality. -/
theorem rayleighQuotient_le_maxCard {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    (hne : Γ.edgeFinset.Nonempty) {f : V → ℝ} (hf : f ≠ 0) :
    Γ.rayleighQuotient f ≤ ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
  rw [rayleighQuotient_def, div_le_iff₀ ((degInner_self_pos_iff hdeg f).mpr hf),
    Finset.sum_coe_sort Γ.edgeFinset (fun e ↦
      (∑ v ∈ e, ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v) ^ 2),
    ← sum_edge_sum_sq_eq_degInner, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ (edge_sq_sum_le_card_mul_sum_sq Γ f he).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup' Finset.card he))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma exists_rayleighQuotient_eq_largestLapEig [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) :
    ∃ f : V → ℝ, f ≠ 0 ∧ Γ.rayleighQuotient f = Γ.largestLapEig := by
  obtain ⟨g₀, hg₀, _, hrq₀⟩ := exists_eigenvector_eigenvaluesInc_last Γ.isHermitian_symNormLapMatrix
  let f : V → ℝ := Γ.invSqrtDegMatrix *ᵥ g₀
  have hsqrt : Γ.sqrtDegMatrix *ᵥ f = g₀ := by
    dsimp [f]; rw [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg,
      Matrix.one_mulVec]
  exact ⟨f, fun h0 ↦ hg₀ (by rw [← hsqrt, h0, Matrix.mulVec_zero]), by
    rw [rayleighQuotient_eq_matrix_rayleighQuotient, hsqrt, hrq₀, largestLapEig_def,
      lapEigenvaluesInc_def]⟩

/-- Under positive vertex degrees on a hypergraph with at least one edge,
`Γ.largestLapEig ≤ max_{e ∈ E} |e|`. -/
theorem largestLapEig_le_maxCard_of_forall_degree_pos [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hne : Γ.edgeFinset.Nonempty) :
    Γ.largestLapEig ≤ ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
  obtain ⟨f, hf, hray⟩ := exists_rayleighQuotient_eq_largestLapEig hdeg
  exact hray ▸ rayleighQuotient_le_maxCard hdeg hne hf

/-- **Mulas (2021) largest-eigenvalue upper bound (`prop:eigenvalues`)**: for every connected
oriented hypergraph with at least one edge and nonempty edges, `λ_N ≤ max_{e ∈ E} |e|`. -/
theorem IsConnected.largestLapEig_le_maxCard [Nonempty V] {Γ : OrientedHypergraph V}
    (hconn : Γ.IsConnected) (hne : Γ.edgeFinset.Nonempty) (hnon : Γ.HasNonemptyEdges) :
    Γ.largestLapEig ≤ ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hne
  exact largestLapEig_le_maxCard_of_forall_degree_pos
    (hconn.forall_degree_pos ⟨(e₀ : Set V), mem_edgeFinset.mp he₀⟩ hnon) ⟨e₀, he₀⟩

omit [DecidableEq V] in
private lemma abs_eq_of_vertReachable_of_orient_mul_eq {Γ : OrientedHypergraph V} {f : V → ℝ}
    (heq : ∀ e ∈ Γ.edgeFinset, ∀ u ∈ e, ∀ v ∈ e,
      ((Γ.orient u (e : Set V) : ℤ) : ℝ) * f u =
        ((Γ.orient v (e : Set V) : ℤ) : ℝ) * f v)
    {u v : V} (huv : Γ.VertReachable u v) : |f u| = |f v| := by
  obtain ⟨-, -, hrel⟩ := (vertReachable_def Γ u v).mp huv; clear huv
  induction hrel with
  | refl => rfl
  | @tail x y _ hadj ih =>
    obtain ⟨-, e, he, hx, hy⟩ := hadj
    let ef : Finset V := (Set.toFinite e).toFinset
    have h1 : (((Γ.orient x (e : Set V) : ℤ) : ℝ) * f x) ^ 2 =
        (((Γ.orient y (e : Set V) : ℤ) : ℝ) * f y) ^ 2 := by
      simpa [ef] using congrArg (· ^ 2) (heq ef (mem_edgeFinset.mpr (by simpa [ef] using he))
        x (by simpa [ef] using hx) y (by simpa [ef] using hy))
    rw [mul_pow, mul_pow, ← Int.cast_pow, ← Int.cast_pow, ← SignType.coe_pow, ← SignType.coe_pow,
      Γ.orient_sq_eq_one_of_mem he hx, Γ.orient_sq_eq_one_of_mem he hy] at h1
    simp only [SignType.coe_one, Int.cast_one, one_mul] at h1
    exact ih.trans (by simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt h1)

/-- In an unoriented `c`-uniform hypergraph on nonempty `V` with positive vertex degrees,
`λ_N = c`. -/
theorem IsUnoriented.IsUniform.largestLapEig_eq [Nonempty V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    Γ.largestLapEig = (c : ℝ) := by
  have h1 : (1 : V → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 (Classical.arbitrary V))
  have hge : (c : ℝ) ≤ Γ.largestLapEig := (rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg h1
    (Γ.normLapMatrix_mulVec_one_of_isUnoriented_isUniform hdeg hu hc)) ▸
    Γ.rayleighQuotient_le_largestLapEig hdeg h1
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp ((Γ.card_incEdgeFinset (Classical.arbitrary V)).symm ▸
    hdeg (Classical.arbitrary V))
  have he₀E : e₀ ∈ Γ.edgeFinset := mem_edgeFinset.mpr (mem_incEdgeFinset.mp he₀).1
  have hsup : Γ.edgeFinset.sup' ⟨e₀, he₀E⟩ Finset.card = c :=
    le_antisymm (Finset.sup'_le _ _ fun e he ↦ (hc.card_eq_of_mem_edgeFinset he).le)
      ((hc.card_eq_of_mem_edgeFinset he₀E).symm.trans_le (Finset.le_sup' Finset.card he₀E))
  exact le_antisymm
    (by simpa only [hsup] using largestLapEig_le_maxCard_of_forall_degree_pos hdeg ⟨e₀, he₀E⟩) hge

/-- **Mulas (2021) sharpness characterization (`prop:eigenvalues`)**: for a connected oriented
hypergraph with at least one edge and nonempty edges, `λ_N = max_{e ∈ E} |e|` holds if and only if
`Γ` is bipartite and `c`-uniform for some `c` (necessarily `1 ≤ c`). -/
theorem IsConnected.largestLapEig_eq_maxCard_iff [Nonempty V] {Γ : OrientedHypergraph V}
    (hconn : Γ.IsConnected) (hne : Γ.edgeFinset.Nonempty) (hnon : Γ.HasNonemptyEdges) :
    Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) ↔
      Γ.IsBipartite ∧ ∃ c, Γ.IsUniform c := by
  obtain ⟨e₀, he₀⟩ := hne
  have hdeg : ∀ v, 0 < Γ.degree v :=
    hconn.forall_degree_pos ⟨(e₀ : Set V), mem_edgeFinset.mp he₀⟩ hnon
  let M : ℕ := Γ.edgeFinset.sup' ⟨e₀, he₀⟩ Finset.card
  constructor
  · intro hmax
    obtain ⟨f, hf, hray₀⟩ := exists_rayleighQuotient_eq_largestLapEig hdeg
    have hray : Γ.rayleighQuotient f = (M : ℝ) := hray₀.trans hmax
    obtain ⟨hedge_eq, heq_orient⟩ :=
      eq_of_rayleighQuotient_eq_maxCard hdeg (fun e he ↦ Finset.le_sup' Finset.card he) hf hray
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf; simp only [Pi.zero_apply] at hv₀
    have habs : ∀ v : V, |f v| = |f v₀| := fun v ↦
      (abs_eq_of_vertReachable_of_orient_mul_eq heq_orient ((isConnected_iff.mp hconn).2 v₀ v)).symm
    have hfv_ne : ∀ v : V, f v ≠ 0 := fun v h0 ↦ hv₀ (abs_eq_zero.mp ((habs v₀).trans
      ((habs v).symm.trans (by rw [h0, abs_zero]))))
    have hunif : Γ.IsUniform M := by
      rw [isUniform_iff]; intro e he
      let ef : Finset V := (Set.toFinite e).toFinset
      obtain ⟨w, hw⟩ := (hasNonemptyEdges_iff.mp hnon) e he
      have hsum_pos : 0 < ∑ v ∈ ef, f v ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨w, by simpa [ef] using hw, sq_pos_of_ne_zero (hfv_ne w)⟩
      exact (hedge_eq ef (mem_edgeFinset.mpr (by simpa [ef] using he))).elim
        (fun hcard ↦ ⟨Set.toFinite e, by rw [← hcard, ← Set.ncard_coe_finset]; simp [ef]⟩)
        (fun hzero ↦ absurd hzero hsum_pos.ne')
    have hbip : Γ.IsBipartite := by
      rw [isBipartite_iff_exists_signVec]; classical
      let σ : V → SignType := fun v ↦ if 0 < f v then 1 else -1
      have hσ : ∀ v, σ v = 1 ∨ σ v = -1 := fun v ↦ by dsimp [σ]; split_ifs <;> simp
      have hfactor : ∀ v : V, f v = ((σ v : ℤ) : ℝ) * |f v₀| := fun v ↦ by
        rw [← habs v]; dsimp [σ]; split_ifs with hp
        · simp [abs_of_pos hp]
        · simp [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) (hfv_ne v))]
      refine ⟨σ, hσ, fun e he ↦ ?_⟩
      let ef : Finset V := (Set.toFinite e).toFinset
      obtain ⟨w₀, hw₀⟩ := (hasNonemptyEdges_iff.mp hnon) e he
      have hconst : ∀ v ∈ e, σ v * Γ.orient v e = σ w₀ * Γ.orient w₀ e := fun v hv ↦ by
        have heq_vw := heq_orient ef (mem_edgeFinset.mpr (by simpa [ef] using he))
          v (by simpa [ef] using hv) w₀ (by simpa [ef] using hw₀)
        rw [(by simp [ef] : ((ef : Finset V) : Set V) = e), hfactor v, hfactor w₀] at heq_vw
        have heq_mul : (((σ v * Γ.orient v e : SignType) : ℤ) : ℝ) =
            (((σ w₀ * Γ.orient w₀ e : SignType) : ℤ) : ℝ) := by
          have h1 : (((Γ.orient v e : ℤ) : ℝ) * ((σ v : ℤ) : ℝ)) * |f v₀| =
              (((Γ.orient w₀ e : ℤ) : ℝ) * ((σ w₀ : ℤ) : ℝ)) * |f v₀| := by linarith
          simpa only [SignType.coe_mul, Int.cast_mul] using
            (by linarith [mul_right_cancel₀ (abs_ne_zero.mpr hv₀) h1] :
              ((σ v : ℤ) : ℝ) * ((Γ.orient v e : ℤ) : ℝ) =
                ((σ w₀ : ℤ) : ℝ) * ((Γ.orient w₀ e : ℤ) : ℝ))
        generalize σ v * Γ.orient v e = sx at heq_mul ⊢
        generalize σ w₀ * Γ.orient w₀ e = sy at heq_mul ⊢
        cases sx <;> cases sy <;> simp only [SignType.zero_eq_zero, SignType.neg_eq_neg_one,
          SignType.pos_eq_one, SignType.coe_zero, SignType.coe_one, SignType.coe_neg, Int.cast_zero,
          Int.cast_one, Int.cast_neg] at heq_mul <;> first | rfl | norm_num at heq_mul
      have hne0 : σ w₀ * Γ.orient w₀ e ≠ 0 := by
        have ho := Γ.orient_ne_zero_of_mem he hw₀; rcases hσ w₀ with h | h <;> simp [h, ho]
      rcases SignType.trichotomy (σ w₀ * Γ.orient w₀ e) with h | h | h <;>
        first | exact Or.inl fun v hv ↦ (hconst v hv).trans h
              | exact Or.inr fun v hv ↦ (hconst v hv).trans h | exact absurd h hne0
    exact ⟨hbip, M, hunif⟩
  · rintro ⟨hbip, c, hc⟩
    have hsup : Γ.edgeFinset.sup' ⟨e₀, he₀⟩ Finset.card = c :=
      le_antisymm (Finset.sup'_le _ _ fun e he ↦ (hc.card_eq_of_mem_edgeFinset he).le)
        ((hc.card_eq_of_mem_edgeFinset he₀).symm.trans_le (Finset.le_sup' Finset.card he₀))
    rw [hsup, hbip.largestLapEig_eq_underlying]
    exact IsUnoriented.IsUniform.largestLapEig_eq (by simpa using hdeg)
      Γ.underlying_isUnoriented (isUniform_iff.mpr (isUniform_iff.mp hc))

/-- **Eigenspace characterization for `λ_N = c` (`rmk:lambdaN=c`)**: in an unoriented `c`-uniform
hypergraph with positive vertex degrees, `L(Γ) f = c f` if and only if `f` is constant on every
connected component. -/
theorem IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) (f : V → ℝ) :
    Γ.normLapMatrix *ᵥ f = (c : ℝ) • f ↔ ∀ u v : V, Γ.VertReachable u v → f u = f v := by
  constructor
  · intro heig u v huv
    by_cases hf : f = 0
    · subst hf; rfl
    · have heq_orient := (eq_of_rayleighQuotient_eq_maxCard hdeg
        (fun e he ↦ (hc.card_eq_of_mem_edgeFinset he).le) hf
        (rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg hf heig)).2
      have hedge_eq : ∀ {e : Set V}, e ∈ Γ.edges → ∀ x ∈ e, ∀ y ∈ e, f x = f y := by
        intro e he x hx y hy; let ef : Finset V := (Set.toFinite e).toFinset
        have hxy : ((Γ.orient x e : ℤ) : ℝ) * f x = ((Γ.orient y e : ℤ) : ℝ) * f y := by
          simpa [ef] using heq_orient ef (mem_edgeFinset.mpr (by simpa [ef] using he))
            x (by simpa [ef] using hx) y (by simpa [ef] using hy)
        rcases hu with hin | hout
        · rw [isInput_iff.mp (isAllInput_iff_forall_mem.mp hin e he x hx),
            isInput_iff.mp (isAllInput_iff_forall_mem.mp hin e he y hy)] at hxy; simpa using hxy
        · rw [isOutput_iff.mp (isAllOutput_iff_forall_mem.mp hout e he x hx),
            isOutput_iff.mp (isAllOutput_iff_forall_mem.mp hout e he y hy)] at hxy; simpa using hxy
      obtain ⟨-, -, hrel⟩ := (vertReachable_def Γ u v).mp huv; clear huv
      induction hrel with
      | refl => rfl
      | @tail _ _ _ hadj ih =>
        obtain ⟨-, e, he, ha, hb⟩ := hadj; exact ih.trans (hedge_eq he _ ha _ hb)
  · intro hconst; ext v
    have hK : (Γ.kirchhoffMatrix *ᵥ f) v = (Γ.degree v : ℝ) * ((c : ℝ) * f v) := by
      simp only [Matrix.mulVec, dotProduct, kirchhoffMatrix_apply]; simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_coe_sort Γ.edgeFinset fun e ↦ ∑ w : V,
        ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w]
      have hterm : ∀ e ∈ Γ.edgeFinset, (∑ w : V, ((Γ.orient v (e : Set V) : ℤ) : ℝ) *
          ((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w) = if v ∈ e then (c : ℝ) * f v else 0 := by
        intro e he; split_ifs with hv
        · rw [← Finset.sum_subset (Finset.subset_univ e)]
          · have hfw : ∀ w ∈ e, ((Γ.orient v (e : Set V) : ℤ) : ℝ) *
                ((Γ.orient w (e : Set V) : ℤ) : ℝ) * f w = f v := fun w hw ↦ by
              have heE : (e : Set V) ∈ Γ.edges := mem_edgeFinset.mp he
              rw [← hconst v w (VertReachable.of_mem_edges heE hv hw)]
              rcases hu with hin | hout
              · simp [isInput_iff.mp (isAllInput_iff_forall_mem.mp hin _ heE v hv),
                  isInput_iff.mp (isAllInput_iff_forall_mem.mp hin _ heE w hw)]
              · simp [isOutput_iff.mp (isAllOutput_iff_forall_mem.mp hout _ heE v hv),
                  isOutput_iff.mp (isAllOutput_iff_forall_mem.mp hout _ heE w hw)]
            rw [Finset.sum_congr rfl hfw, Finset.sum_const, nsmul_eq_mul,
              hc.card_eq_of_mem_edgeFinset he]
          · intro w _ hw; rw [Γ.orient_eq_zero_of_notMem (v := w) (by simpa using hw)]; simp
        · rw [Γ.orient_eq_zero_of_notMem (by simpa using hv)]; simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const,
        show #(Γ.edgeFinset.filter fun e ↦ v ∈ e) = Γ.degree v by
          rw [← Γ.card_incEdgeFinset v, incEdgeFinset_def]; convert rfl, nsmul_eq_mul]
    rw [normLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply, hK,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (hdeg v).ne'), Pi.smul_apply, smul_eq_mul]

/-- In a connected unoriented `c`-uniform hypergraph with positive vertex degrees, the
`c`-eigenspace of `Γ.normLapMatrix` consists precisely of constant functions. -/
theorem IsConnected.normLapMatrix_mulVec_eq_smul_iff_const {Γ : OrientedHypergraph V}
    (hconn : Γ.IsConnected) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) (f : V → ℝ) :
    Γ.normLapMatrix *ᵥ f = (c : ℝ) • f ↔ ∃ a : ℝ, f = Function.const V a := by
  have hne : Nonempty V := (isConnected_iff.mp hconn).1
  rw [IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff hdeg hu hc f]
  exact ⟨fun h ↦ ⟨f (Classical.arbitrary V), funext fun v ↦
    (h _ _ ((isConnected_iff.mp hconn).2 _ _)).symm⟩, fun ⟨a, ha⟩ u v _ ↦ ha ▸ rfl⟩

/-- **Component multiplicity (`rmk:lambdaN=c`)**: in an unoriented `c`-uniform hypergraph with
positive vertex degrees, the multiplicity of `λ_N = c` equals `Γ.componentCount`. -/
theorem IsUnoriented.IsUniform.lapMultiplicity_eq_componentCount {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    Γ.lapMultiplicity (c : ℝ) = Γ.componentCount := by
  rw [lapMultiplicity_eq_finrank_ker_normLapMatrix hdeg, ← Γ.card_componentFinset]; classical
  let K := LinearMap.ker (Γ.normLapMatrix.mulVecLin - (c : ℝ) • LinearMap.id)
  have hK : ∀ f : V → ℝ, f ∈ K ↔ ∀ u v : V, Γ.VertReachable u v → f u = f v := fun f ↦ by
    simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero]
    exact IsUnoriented.IsUniform.normLapMatrix_mulVec_eq_smul_iff hdeg hu hc f
  let compOf (v : V) : ↥Γ.componentFinset :=
    ⟨Finset.univ.filter fun w : V ↦ Γ.VertReachable v w, by
      rw [mem_componentFinset, coe_filter_vertReachable_eq_componentOf]
      exact mem_components_iff.mpr ⟨v, rfl⟩⟩
  have hcomp_eq : ∀ (v : V) (C : ↥Γ.componentFinset), v ∈ C.val → compOf v = C := fun v C hvC ↦ by
    apply Subtype.ext; obtain ⟨w, hw⟩ := mem_components_iff.mp (mem_componentFinset.mp C.property)
    have hvw : Γ.VertReachable w v := mem_componentOf_iff.mp (hw.symm ▸ Finset.mem_coe.mpr hvC)
    apply Finset.coe_injective; rw [coe_filter_vertReachable_eq_componentOf, ← hw]
    ext x; simp only [mem_componentOf_iff]; exact ⟨fun h ↦ hvw.trans h, fun h ↦ hvw.symm.trans h⟩
  let eqv : K ≃ₗ[ℝ] (↥Γ.componentFinset → ℝ) :=
    { toFun := fun f C ↦ f.val (Γ.nonempty_of_mem_componentFinset C.property).choose
      invFun := fun g ↦ ⟨fun v ↦ g (compOf v), (hK _).mpr fun u v huv ↦
        congrArg g (hcomp_eq u (compOf v) (by simpa [compOf] using huv.symm))⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun v ↦ ((hK f.val).mp f.property v _ (by
        simpa [compOf] using (Γ.nonempty_of_mem_componentFinset
            (compOf v).property).choose_spec)).symm
      right_inv := fun g ↦ funext fun C ↦ congrArg g
        (hcomp_eq _ C (Γ.nonempty_of_mem_componentFinset C.property).choose_spec)
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl, map_smul' := fun _ _ ↦ funext fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq eqv, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- In a connected unoriented `c`-uniform hypergraph with positive vertex degrees, the largest
eigenvalue `c` is simple (`m_Γ(c) = 1`). -/
theorem IsConnected.lapMultiplicity_largestLapEig_eq_one [Nonempty V] {Γ : OrientedHypergraph V}
    (hconn : Γ.IsConnected) (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented)
    {c : ℕ} (hc : Γ.IsUniform c) : Γ.lapMultiplicity Γ.largestLapEig = 1 := by
  rw [IsUnoriented.IsUniform.largestLapEig_eq hdeg hu hc,
    IsUnoriented.IsUniform.lapMultiplicity_eq_componentCount hdeg hu hc,
    ← isConnected_iff_componentCount_eq_one]; exact hconn

end MulasBounds

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Connected `HasNonemptyEdges` sharpness witness: adding `∅` to `{0, 1}` on `Fin 2` yields a
connected bipartite hypergraph with `λ_N = 2 = max |e|` that is not uniform. -/
theorem exists_isConnected_emptyEdge_largestLapEig_eq_maxCard_not_isUniform :
    ∃ Γ : OrientedHypergraph (Fin 2),
      Γ.IsConnected ∧ Γ.edgeFinset.Nonempty ∧ ¬ Γ.HasNonemptyEdges ∧ Γ.IsBipartite ∧
        (∀ c, ¬ Γ.IsUniform c) ∧ ∃ hne : Γ.edgeFinset.Nonempty,
          Γ.largestLapEig = ((Γ.edgeFinset.sup' hne Finset.card : ℕ) : ℝ) := by
  let Γ : OrientedHypergraph (Fin 2) := allOutputOfEdgeSet {∅, {0, 1}}
  have hmap : Γ.edgeFinset = {∅, {0, 1}} := by
    ext s; simp only [mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton,
      allOutputOfEdgeSet_edges, Set.mem_insert_iff, Set.mem_singleton_iff, Γ]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (Finset.coe_eq_empty.mp h0))
      (fun h2 ↦ Or.inr (Finset.coe_injective (by simpa using h2))),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by simp [h0])) (fun h2 ↦ Or.inr (by simp [h2]))⟩
  have hconn : Γ.IsConnected := by
    rw [isConnected_iff]; refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    have h01 : Γ.VertReachable 0 1 := VertReachable.of_mem_edges (Or.inr rfl) (by simp) (by simp)
    fin_cases u <;> fin_cases v <;>
      first | exact VertReachable.refl Γ _ | exact h01 | exact h01.symm
  have hne : Γ.edgeFinset.Nonempty := ⟨{0, 1}, hmap ▸ by simp⟩
  have hnot_non : ¬ Γ.HasNonemptyEdges := fun h ↦ by
    obtain ⟨_, hx⟩ := (hasNonemptyEdges_iff.mp h) ∅ (Or.inl rfl); exact hx
  have hnot_unif : ∀ c, ¬ Γ.IsUniform c := fun c hc ↦ by
    have h0 := hc.ncard_eq (Or.inl rfl : (∅ : Set (Fin 2)) ∈ Γ.edges)
    have h2 := hc.ncard_eq (Or.inr rfl : ({0, 1} : Set (Fin 2)) ∈ Γ.edges)
    rw [Set.ncard_empty] at h0; rw [Set.ncard_pair (by decide)] at h2; omega
  have hdeg : ∀ v : Fin 2, Γ.degree v = 1 := fun v ↦ by
    rw [← Γ.card_incEdgeFinset v, incEdgeFinset_def, hmap]
    fin_cases v <;> simp [Finset.filter_insert, Finset.filter_singleton]
  have hdeg_pos : ∀ v : Fin 2, 0 < Γ.degree v := fun v ↦ by rw [hdeg v]; exact Nat.one_pos
  have hsup : Γ.edgeFinset.sup' hne Finset.card = 2 := by
    rw [show Γ.edgeFinset.sup' hne Finset.card = ({∅, {0, 1}} : Finset (Finset (Fin 2))).sup'
      ⟨{0, 1}, by simp⟩ Finset.card by simp only [hmap]]; decide
  have hlam : Γ.largestLapEig = 2 := by
    let f : Fin 2 → ℝ := 1
    have hf : f ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hL : Γ.normLapMatrix *ᵥ f = (2 : ℝ) • f := by
      ext v; have hK : (Γ.kirchhoffMatrix *ᵥ f) v = 2 := by
        simp only [Matrix.mulVec, dotProduct, kirchhoffMatrix_apply, f, Pi.one_apply, mul_one]
        rw [Finset.sum_comm, Finset.sum_coe_sort Γ.edgeFinset (fun e ↦ ∑ x : Fin 2,
          ((Γ.orient v (e : Set (Fin 2)) : ℤ) : ℝ) * ((Γ.orient x (e : Set (Fin 2)) : ℤ) : ℝ)),
          hmap, Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉
            ({({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2)))), Finset.sum_singleton]
        fin_cases v <;> simp [Γ, allOutputOfEdgeSet_orient_of_mem, orient_eq_zero_of_notMem] <;>
          norm_num
      rw [normLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply, hK, hdeg v]
      norm_num [f]
    have hle : Γ.largestLapEig ≤ ((2 : ℕ) : ℝ) :=
      (largestLapEig_le_maxCard_of_forall_degree_pos hdeg_pos hne).trans_eq (by rw [hsup])
    exact le_antisymm (by norm_num at hle; exact hle)
      ((rayleighQuotient_eq_of_normLapMatrix_mulVec hdeg_pos hf hL) ▸
        Γ.rayleighQuotient_le_largestLapEig hdeg_pos hf)
  exact ⟨Γ, hconn, hne, hnot_non, isBipartite_of_isAllOutput (allOutputOfEdgeSet_isAllOutput _),
    hnot_unif, hne, by simp [hlam, hsup]⟩

end Witnesses

end OrientedHypergraph
