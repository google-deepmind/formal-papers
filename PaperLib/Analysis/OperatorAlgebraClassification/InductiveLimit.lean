module

public import PaperLib.Analysis.OperatorAlgebraClassification.TorusMatrixStab

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Directed-Union Inductive Limits in Nonunital $C^*$-Algebra $K$-Theory

Establishes continuity of `NK0` and `NK1` along directed dense unions of nonunital
$C^*$-algebras (`exists_mem_nk0_of_dense_union`, `exists_eq_nk0_of_dense_union`,
`exists_mem_nk1_of_dense_union`, `exists_eq_nk1_of_dense_union`,
`nk0_map_bijective_of_dense_union`, `nk1_map_bijective_of_dense_union`).

## Main declarations

- `CStarAlgebra.cstarMatrix_norm_le_sum`,
  `CStarAlgebra.nearProjection_eq_self_of_isStarProjection`, `CStarAlgebra.map_nearProjection`,
  `CStarAlgebra.k0OfProj_eq_of_norm_sub_lt_one`, `CStarAlgebra.k1OfUnitary_eq_of_norm_sub_lt_two`:
  matrix norm estimates, functional-calculus projection approximation, and proximity invariance
  of $K_0$- and $K_1$-classes.
- `CStarAlgebra.exists_mem_nk0_of_dense_union`, `CStarAlgebra.exists_eq_nk0_of_dense_union`,
  `CStarAlgebra.exists_mem_nk1_of_dense_union`, `CStarAlgebra.exists_eq_nk1_of_dense_union`:
  surjectivity and eventual injectivity of `NK0` and `NK1` along directed dense unions.
- `CStarAlgebra.nk0_map_bijective_of_dense_union`,
  `CStarAlgebra.nk1_map_bijective_of_dense_union`: stage-zero bijectivity criteria for `NK0` and
  `NK1` on directed dense unions.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology

namespace CStarAlgebra

section InductiveLimit

open scoped WithCStarModule in
/-- Norm bound on a finite $C^*$-matrix by the sum of entry norms. -/
lemma cstarMatrix_norm_le_sum {n : ℕ} {R : Type*}
    [NonUnitalCStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (M : CStarMatrix (Fin n) (Fin n) R) :
    ‖M‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ := by
  rw [CStarMatrix.norm_def]
  refine (CStarMatrix.toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [CStarMatrix.toCLM_apply_eq_sum]
  apply (WithCStarModule.pi_norm_le_sum_norm _).trans
  rw [Finset.sum_comm, Finset.sum_mul]
  gcongr with j _
  rw [Finset.sum_mul]
  change ‖∑ i : Fin n, v i * M i j‖ ≤ ∑ i : Fin n, ‖M i j‖ * ‖v‖
  apply (norm_sum_le _ _).trans
  gcongr with i _
  apply (norm_mul_le _ _).trans
  rw [mul_comm]
  gcongr
  exact WithCStarModule.norm_apply_le_norm v i

/-- Applying `nearProjection` to an actual $*$-projection returns the projection itself. -/
lemma nearProjection_eq_self_of_isStarProjection {R : Type*} [CStarAlgebra R]
    {p : R} (hp : IsStarProjection p) :
    nearProjection p = p := by
  have hsq : p ^ 2 - p = 0 := by rw [sq, hp.isIdempotentElem.eq, sub_self]
  have hle : ‖nearProjection p - p‖ ≤ 0 := by
    simpa [hsq] using norm_nearProjection_sub_le hp.isSelfAdjoint (by rw [hsq, norm_zero]; norm_num)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Any unital $*$-homomorphism commutes with `nearProjection` on self-adjoint elements with
$\|a^2 - a\| < 1/4$. -/
lemma map_nearProjection {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (φ : R →⋆ₐ[ℂ] S) {a : R} (ha : IsSelfAdjoint a) (hnear : ‖a ^ 2 - a‖ < 1 / 4) :
    φ (nearProjection a) = nearProjection (φ a) := by
  have hnotMem := one_half_notMem_spectrum_of_norm_sq_sub_lt ha hnear
  have hcont :
      ContinuousOn ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) (spectrum ℝ a) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    refine ContinuousOn.piecewise (fun x hx ↦ ?_) continuousOn_const continuousOn_const
    have hfr : frontier (Set.Ioi (1 / 2 : ℝ)) = {1 / 2} := frontier_Ioi
    have hx2 : x = 1 / 2 := Set.mem_singleton_iff.mp (hfr ▸ hx.2)
    exact absurd (hx2 ▸ hx.1) hnotMem
  rw [nearProjection_def, nearProjection_def]
  exact StarAlgHom.map_cfc φ ((Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ)) a
    (hf := hcont) (hφa := ha.map φ)

/-- Two $n \times n$ matrix projections over a unital $C^*$-algebra whose $C^*$-matrix distance is
strictly less than $1$ represent the same $K_0$-class. -/
theorem k0OfProj_eq_of_norm_sub_lt_one {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {p q : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hdist : ‖CStarMatrix.ofMatrix p - CStarMatrix.ofMatrix q‖ < 1) :
    StarProjection.k0OfProj p hp = StarProjection.k0OfProj q hq := by
  let P : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix p
  let Q : CStarMatrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix q
  have hP : IsStarProjection P := hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hQ : IsStarProjection Q := hq.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  let u := hP.closeProjUnitary hQ hdist
  have hconj : (u : CStarMatrix (Fin n) (Fin n) R) * P * star (u : _) = Q :=
    hP.closeProjUnitary_conj hQ hdist
  let v : Matrix (Fin n) (Fin n) R := CStarMatrix.ofMatrix.symm ((u : _) * P)
  let e := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R)
  have hev : e v = u.val * P := e.apply_symm_apply _
  have hmvn : StarProjection.MurrayVonNeumannEquiv p q := by
    refine ⟨v, ?_, ?_⟩
    · apply EquivLike.injective e
      rw [map_mul, map_star, hev, star_mul, hP.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (star u.val), u.property.1, one_mul, hP.isIdempotentElem.eq]
      rfl
    · apply EquivLike.injective e
      rw [map_mul, map_star, hev, star_mul, hP.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc u.val P P, hP.isIdempotentElem.eq]
      exact hconj
  exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hmvn

/-- Simultaneous approximation of finitely many elements of `A` by elements in a single stage `B K`
of a directed dense union. -/
private lemma exists_stage_approx {A : Type*} [NonUnitalCStarAlgebra A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A)
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k)))
    {ι : Type*} [Finite ι] (a : ι → A) (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (_ : k₀ ≤ K) (b : ι → B K), ∀ i, ‖φ K (b i) - a i‖ < ε := by
  have hex : ∀ i : ι, ∃ k : ℕ, ∃ x : B k, ‖φ k x - a i‖ < ε := fun i ↦ by
    obtain ⟨y, hball, hy⟩ := Metric.dense_iff.mp hdense (a i) ε hε
    rw [Set.mem_iUnion] at hy
    obtain ⟨k, x, rfl⟩ := hy
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact ⟨k, x, hball⟩
  choose ks xs hxs using hex
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range ks).bddAbove
  let K : ℕ := max k₀ K₀
  have hk₀ : k₀ ≤ K := le_max_left _ _
  have hle : ∀ i, ks i ≤ K := fun i ↦ (hK₀ ⟨i, rfl⟩).trans (le_max_right _ _)
  refine ⟨K, hk₀, fun i ↦ f (hle i) (xs i), fun i ↦ ?_⟩
  have hcomm : φ K (f (hle i) (xs i)) = φ (ks i) (xs i) :=
    DFunLike.congr_fun (hf (hle i)) (xs i)
  rw [hcomm]
  exact hxs i

/-- Quantitative matrix norm bound for approximating the non-scalar parts of a `Unitization ℂ A`
matrix by elements from a subalgebra `B`. -/
@[nolint unusedArguments]
private lemma approx_matrix_sub_norm {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {N : ℕ} (φ : B →⋆ₙₐ[ℂ] A)
    (P : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))
    (b : Fin N × Fin N → B) {δ ε : ℝ}
    (hb : ∀ i j, ‖φ (b (i, j)) - (P i j).snd‖ < δ)
    (hδε : (N : ℝ) * (N : ℝ) * δ < ε) :
    ‖matrixMapStarAlgHom N (Unitization.starMap φ)
        (CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          Unitization.inl (P i j).fst + Unitization.inr (b (i, j)))) - P‖ < ε := by
  let X := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    Unitization.inl (P i j).fst + Unitization.inr (b (i, j)))
  have hent : ∀ i j, ‖(matrixMapStarAlgHom N (Unitization.starMap φ) X - P) i j‖ < δ := by
    intro i j
    rw [CStarMatrix.sub_apply, matrixMapStarAlgHom_apply]
    have hX : X i j = Unitization.inl (P i j).fst + Unitization.inr (b (i, j)) := rfl
    rw [hX, map_add, Unitization.starMap_inl, Unitization.starMap_inr,
      Unitization.algebraMap_eq_inl]
    have hsub : Unitization.inl (P i j).fst + Unitization.inr (φ (b (i, j))) - P i j =
        Unitization.inr (φ (b (i, j)) - (P i j).snd) := by
      nth_rw 2 [← Unitization.inl_fst_add_inr_snd_eq (P i j)]
      rw [add_sub_add_left_eq_sub, Unitization.inr_sub]
    rw [hsub, Unitization.norm_inr]
    exact hb i j
  calc ‖matrixMapStarAlgHom N (Unitization.starMap φ) X - P‖
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          ‖(matrixMapStarAlgHom N (Unitization.starMap φ) X - P) i j‖ :=
        cstarMatrix_norm_le_sum _
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, δ := by
        gcongr with i _ j _; exact (hent i j).le
    _ = (N : ℝ) * (N : ℝ) * δ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ < ε := hδε

/-- Matrix lifting of a unital $*$-homomorphism is injective when the base map is injective. -/
@[nolint unusedArguments]
private lemma mapMatrixStarAlgHom_injective (n : ℕ) {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    {ψ : R →⋆ₐ[ℂ] S} (hψ : Function.Injective ψ) :
    Function.Injective (matrixMapStarAlgHom n ψ) := by
  intro X Y hXY
  refine CStarMatrix.ext fun i j ↦ hψ ?_
  exact congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hXY) i) j

/-- Matrix lifting of an injective unital $*$-homomorphism preserves norms. -/
private lemma mapMatrixStarAlgHom_norm (n : ℕ) {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    {ψ : R →⋆ₐ[ℂ] S} (hψ : Function.Injective ψ)
    (X : CStarMatrix (Fin n) (Fin n) R) :
    ‖matrixMapStarAlgHom n ψ X‖ = ‖X‖ :=
  NonUnitalStarAlgHom.norm_map
    (matrixMapStarAlgHom n ψ).toNonUnitalStarAlgHom
    (mapMatrixStarAlgHom_injective n hψ) X

/-- Norm of a $*$-projection in a unital $C^*$-algebra is at most $1$. -/
private lemma norm_le_one_of_isStarProjection {R : Type*} [CStarAlgebra R]
    {p : R} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

/-- Every `NK0` class in the closure of a directed union of nonunital $C^*$-algebras comes from
some finite stage `B k`. -/
theorem exists_mem_nk0_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k))) (g : NK0 A) :
    ∃ (k : ℕ) (g₀ : NK0 (B k)), NK0.map (φ k) g₀ = g := by
  obtain ⟨n, p, hp, hp_fst, hg⟩ := exists_normalized_nk0 g
  let N := n + n
  let P : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A) := CStarMatrix.ofMatrix p
  have hP : IsStarProjection P :=
    hp.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin N) (A := Unitization ℂ A))
  let δ : ℝ := 1 / (100 * ((N : ℝ) * (N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨k, _, b, hb⟩ := exists_stage_approx φ f hf hdense
    (fun ij : Fin N × Fin N ↦ (p ij.1 ij.2).snd) 0 hδ
  let X₀ : CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B k)) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      Unitization.inl (p i j).fst + Unitization.inr (b (i, j)))
  let X : CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B k)) :=
    ((1 / 2 : ℝ) : ℂ) • (X₀ + star X₀)
  have hX_sa : IsSelfAdjoint X := by
    dsimp only [IsSelfAdjoint, X]
    rw [star_smul, star_add, star_star, add_comm, Complex.star_def, Complex.conj_ofReal]
  let ψ : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ k)
  have hψ_inj : Function.Injective ψ := Unitization.starMap_injective (hφ_inj k)
  let Φ := matrixMapStarAlgHom N ψ
  have hΦX₀_sub : ‖Φ X₀ - P‖ < 1 / 100 :=
    approx_matrix_sub_norm (φ k) P b (fun i j ↦ hb (i, j)) (by
      dsimp only [δ]
      rw [div_eq_mul_inv, ← mul_assoc, mul_one, mul_inv_lt_iff₀ (by positivity)]
      linarith)
  have hΦX_sub : ‖Φ X - P‖ < 1 / 100 := by
    have heq : Φ X - P = ((1 / 2 : ℝ) : ℂ) • ((Φ X₀ - P) + star (Φ X₀ - P)) := by
      have h12 : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
      dsimp only [X]
      rw [map_smul, map_add, map_star, star_sub, hP.isSelfAdjoint.star_eq,
        smul_add, smul_add, smul_sub, smul_sub]
      calc ((1 / 2 : ℝ) : ℂ) • Φ X₀ + ((1 / 2 : ℝ) : ℂ) • star (Φ X₀) - P
          = ((1 / 2 : ℝ) : ℂ) • Φ X₀ + ((1 / 2 : ℝ) : ℂ) • star (Φ X₀) -
              (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) • P := by rw [h12, one_smul]
        _ = _ := by rw [add_smul]; abel
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖(Φ X₀ - P) + star (Φ X₀ - P)‖ ≤ 2 * ‖Φ X₀ - P‖ := by
      calc ‖(Φ X₀ - P) + star (Φ X₀ - P)‖
          ≤ ‖Φ X₀ - P‖ + ‖star (Φ X₀ - P)‖ := norm_add_le _ _
        _ = 2 * ‖Φ X₀ - P‖ := by rw [norm_star]; ring
    linarith
  have hP_norm : ‖P‖ ≤ 1 := norm_le_one_of_isStarProjection hP
  have hΦX_norm : ‖Φ X‖ ≤ 101 / 100 := by
    calc ‖Φ X‖ = ‖P + (Φ X - P)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P‖ + ‖Φ X - P‖ := norm_add_le _ _
      _ ≤ 101 / 100 := by linarith
  have hΦX_sq : ‖(Φ X) ^ 2 - Φ X‖ < 4 / 100 := by
    have hid : (Φ X) ^ 2 - Φ X =
        (Φ X - P) * Φ X + P * (Φ X - P) - (Φ X - P) := by
      rw [sq, sub_mul, mul_sub, hP.isIdempotentElem.eq]; abel
    rw [hid]
    have h1 := norm_sub_le ((Φ X - P) * Φ X + P * (Φ X - P)) (Φ X - P)
    have h2 := norm_add_le ((Φ X - P) * Φ X) (P * (Φ X - P))
    have h3 := norm_mul_le (Φ X - P) (Φ X)
    have h4 := norm_mul_le P (Φ X - P)
    nlinarith [norm_nonneg (Φ X - P), norm_nonneg (Φ X), norm_nonneg P]
  have hX_sq : ‖X ^ 2 - X‖ < 1 / 4 := by
    have hnorm := mapMatrixStarAlgHom_norm N hψ_inj (X ^ 2 - X)
    rw [map_sub, map_pow] at hnorm
    linarith
  let Q : CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B k)) := nearProjection X
  have hQ : IsStarProjection Q := isStarProjection_nearProjection X
  let q : Matrix (Fin N) (Fin N) (Unitization ℂ (B k)) := CStarMatrix.ofMatrix.symm Q
  have hq : IsStarProjection q :=
    hQ.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin N) (A := Unitization ℂ (B k))).symm
  let Sstd : CStarMatrix (Fin N) (Fin N) ℂ := CStarMatrix.ofMatrix (stdScalarProj ℂ N n)
  have hSstd : IsStarProjection Sstd :=
    (isStarProjection_stdScalarProj ℂ N n).map
      (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin N) (A := ℂ))
  have hX_fst : matrixMapStarAlgHom N (unitizationFstHom (B k)) X = Sstd := by
    have hX₀_fst : matrixMapStarAlgHom N (unitizationFstHom (B k)) X₀ = Sstd := by
      refine CStarMatrix.ext fun i j ↦ ?_
      change unitizationFstHom (B k) (Unitization.inl (p i j).fst + Unitization.inr (b (i, j))) =
        stdScalarProj ℂ N n i j
      rw [unitizationFstHom_apply, Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr,
        add_zero]
      have h := congrFun (congrFun hp_fst i) j
      simpa [Matrix.map_apply] using h
    dsimp only [X]
    rw [map_smul, map_add, map_star, hX₀_fst, hSstd.isSelfAdjoint.star_eq, ← two_smul ℂ Sstd,
        smul_smul]
    norm_num
  have hq_fst : q.map (unitizationFstHom (B k)) = stdScalarProj ℂ N n := by
    apply CStarMatrix.ofMatrix.injective
    have h1 : CStarMatrix.ofMatrix (q.map (unitizationFstHom (B k))) =
        matrixMapStarAlgHom N (unitizationFstHom (B k)) Q := by
      refine CStarMatrix.ext fun _ _ ↦ rfl
    rw [h1]
    dsimp only [Q]
    rw [map_nearProjection (matrixMapStarAlgHom N (unitizationFstHom (B k)))
      hX_sa hX_sq, hX_fst, nearProjection_eq_self_of_isStarProjection hSstd]
  let g₀val : StarProjection.OrderedK0 (Unitization ℂ (B k)) :=
    StarProjection.k0OfProj q hq -
      StarProjection.k0OfProj (stdScalarProj (Unitization ℂ (B k)) N n)
        (isStarProjection_stdScalarProj _ _ _)
  have hg₀_ker : StarProjection.OrderedK0.map (unitizationFstHom (B k)) g₀val = 0 := by
    dsimp only [g₀val]
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
      k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj ℂ N n) hq_fst,
      k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj ℂ N n)
        (map_stdScalarProj (unitizationFstHom (B k)) N n), sub_self]
  refine ⟨k, ⟨g₀val, hg₀_ker⟩, Subtype.ext ?_⟩
  change StarProjection.OrderedK0.map ψ g₀val = g.val
  rw [hg]
  dsimp only [g₀val]
  rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj,
    k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj (Unitization ℂ A) N n)
      (map_stdScalarProj ψ N n)]
  congr 1
  refine k0OfProj_eq_of_norm_sub_lt_one _ hp ?_
  have hΦQ_eq : CStarMatrix.ofMatrix (q.map ψ) = Φ Q :=
    CStarMatrix.ext fun _ _ ↦ rfl
  rw [hΦQ_eq]
  have hΦQ_near : Φ Q = nearProjection (Φ X) :=
    map_nearProjection Φ hX_sa hX_sq
  have hdist1 : ‖Φ Q - Φ X‖ ≤ 2 * ‖(Φ X) ^ 2 - Φ X‖ := by
    rw [hΦQ_near]
    exact norm_nearProjection_sub_le (hX_sa.map Φ) (by linarith)
  calc ‖Φ Q - P‖ = ‖(Φ Q - Φ X) + (Φ X - P)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖Φ Q - Φ X‖ + ‖Φ X - P‖ := norm_add_le _ _
    _ < 1 := by linarith

/-- If two `NK0` classes at stage `B k` become equal in the closure `A`, then they already become
equal at some later finite stage `B m` (`k ≤ m`). -/
theorem exists_eq_nk0_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k)))
    {k : ℕ} {g₁ g₂ : NK0 (B k)} (h : NK0.map (φ k) g₁ = NK0.map (φ k) g₂) :
    ∃ (m : ℕ) (hkm : k ≤ m), NK0.map (f hkm) g₁ = NK0.map (f hkm) g₂ := by
  let g : NK0 (B k) := g₁ - g₂
  have hg0 : NK0.map (φ k) g = 0 := by
    rw [map_sub, h, sub_self]
  suffices ∃ (m : ℕ) (hkm : k ≤ m), NK0.map (f hkm) g = 0 by
    obtain ⟨m, hkm, hm⟩ := this
    exact ⟨m, hkm, sub_eq_zero.mp (by rwa [← map_sub])⟩
  obtain ⟨n, p, hp, _, hg_eq⟩ := exists_normalized_nk0 g
  let N₀ := n + n
  let stdk : Matrix (Fin N₀) (Fin N₀) (Unitization ℂ (B k)) :=
    stdScalarProj (Unitization ℂ (B k)) N₀ n
  have hstdk : IsStarProjection stdk := isStarProjection_stdScalarProj _ _ _
  let ψk : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ k)
  have hpk_eq : StarProjection.k0OfProj (p.map ψk)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ψk hp) =
      StarProjection.k0OfProj (stdk.map ψk)
        (StarProjection.MatrixProjection.isStarProjection_map_matrix ψk hstdk) := by
    have hval := congrArg Subtype.val hg0
    change StarProjection.OrderedK0.map ψk g.val = 0 at hval
    rw [hg_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj] at hval
    exact sub_eq_zero.mp hval
  obtain ⟨r, u, hu_conj⟩ := exists_unitary_stabilized_of_k0OfProj_eq
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ψk hp)
    (StarProjection.MatrixProjection.isStarProjection_map_matrix ψk hstdk) hpk_eq
  let M := (N₀ + r) + (N₀ + r)
  let δ : ℝ := 1 / (100 * ((M : ℝ) * (M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hkm, b, hb⟩ := exists_stage_approx φ f hf hdense
    (fun ij : Fin M × Fin M ↦ (u.val ij.1 ij.2).snd) k hδ
  let Bm : CStarMatrix (Fin M) (Fin M) (Unitization ℂ (B m)) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      Unitization.inl (u.val i j).fst + Unitization.inr (b (i, j)))
  let ψm : Unitization ℂ (B m) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ m)
  have hψm_inj : Function.Injective ψm := Unitization.starMap_injective (hφ_inj m)
  let Φm := matrixMapStarAlgHom M ψm
  have hBm_dist : ‖Φm Bm - u.val‖ < 1 / 100 :=
    approx_matrix_sub_norm (φ m) u.val b (fun i j ↦ hb (i, j)) (by
      dsimp only [δ]
      rw [div_eq_mul_inv, ← mul_assoc, mul_one, mul_inv_lt_iff₀ (by positivity)]
      linarith)
  have hΦm_pol := norm_star_mul_sub_one_lt_of_close_unitary (Φm Bm) u (by linarith)
  have hBm_1 : ‖star Bm * Bm - 1‖ < 1 := by
    have hn := mapMatrixStarAlgHom_norm M hψm_inj (star Bm * Bm - 1)
    rw [map_sub, map_mul, map_star, map_one] at hn
    linarith [hΦm_pol.1]
  have hBm_2 : ‖Bm * star Bm - 1‖ < 1 := by
    have hn := mapMatrixStarAlgHom_norm M hψm_inj (Bm * star Bm - 1)
    rw [map_sub, map_mul, map_star, map_one] at hn
    linarith [hΦm_pol.2]
  let v := polarUnitary Bm hBm_1 hBm_2
  have hv_dist : ‖Φm v.val - u.val‖ < 1 / 20 := by
    have hmap : Φm v.val = (polarUnitary (Φm Bm) (by linarith [hΦm_pol.1])
        (by linarith [hΦm_pol.2]) : CStarMatrix (Fin M) (Fin M) (Unitization ℂ A)) :=
      congrArg Subtype.val (map_polarUnitary Φm Bm hBm_1 hBm_2
        (by linarith [hΦm_pol.1]) (by linarith [hΦm_pol.2]))
    rw [hmap]
    have hle := norm_polarUnitary_sub_le (Φm Bm) u (by linarith)
      (by linarith [hΦm_pol.1]) (by linarith [hΦm_pol.2])
    linarith
  let ψkm : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ (B m) :=
    Unitization.starMap (f hkm)
  have hψcomp : ψm.comp ψkm = ψk := by
    rw [← Unitization.starMap_comp, hf hkm]
  let pm := p.map ψkm
  have hpm : IsStarProjection pm :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix ψkm hp
  let stdm := stdk.map ψkm
  have hstdm : IsStarProjection stdm :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix ψkm hstdk
  let Pm_mat : Matrix (Fin M) (Fin M) (Unitization ℂ (B m)) :=
    Matrix.finBlockDiag (Matrix.finBlockDiag pm (1 : Matrix (Fin r) (Fin r) _))
      (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _)
  let Qm_mat : Matrix (Fin M) (Fin M) (Unitization ℂ (B m)) :=
    Matrix.finBlockDiag (Matrix.finBlockDiag stdm (1 : Matrix (Fin r) (Fin r) _))
      (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _)
  have hPm_proj : IsStarProjection Pm_mat :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hpm (.one _)) (.zero _)
  have hQm_proj : IsStarProjection Qm_mat :=
    StarProjection.MatrixProjection.isStarProjection_finBlockDiag
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hstdm (.one _)) (.zero _)
  let Pm : CStarMatrix (Fin M) (Fin M) (Unitization ℂ (B m)) := CStarMatrix.ofMatrix Pm_mat
  let Qm : CStarMatrix (Fin M) (Fin M) (Unitization ℂ (B m)) := CStarMatrix.ofMatrix Qm_mat
  have hPm_star : IsStarProjection Pm :=
    hPm_proj.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin M) (A := Unitization ℂ (B m)))
  have hmap_bd : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin a) (Unitization ℂ (B m)))
      (Y : Matrix (Fin b) (Fin b) (Unitization ℂ (B m))),
      (Matrix.finBlockDiag X Y).map ψm = Matrix.finBlockDiag (X.map ψm) (Y.map ψm) := by
    intro a b X Y
    refine Matrix.ext fun x y ↦ ?_
    refine Fin.addCases (fun x' ↦ Fin.addCases (fun y' ↦ ?_) (fun y' ↦ ?_) y)
      (fun x' ↦ Fin.addCases (fun y' ↦ ?_) (fun y' ↦ ?_) y) x
    · simp [Matrix.finBlockDiag_castAdd_castAdd]
    · simp [Matrix.finBlockDiag_castAdd_natAdd]
    · simp [Matrix.finBlockDiag_natAdd_castAdd]
    · simp [Matrix.finBlockDiag_natAdd_natAdd]
  have hcomp_fn : (ψm : Unitization ℂ (B m) → Unitization ℂ A) ∘ ψkm = ψk := by
    funext z; exact DFunLike.congr_fun hψcomp z
  have hPA_map : CStarMatrix.ofMatrix.symm (Φm Pm) =
      Matrix.finBlockDiag (Matrix.finBlockDiag (p.map ψk) (1 : Matrix (Fin r) (Fin r) _))
        (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _) := by
    change Pm_mat.map ψm = _
    dsimp only [Pm_mat, pm]
    rw [hmap_bd, hmap_bd, Matrix.map_one ψm (map_zero _) (map_one _),
      Matrix.map_zero ψm (map_zero _), Matrix.map_map, hcomp_fn]
  have hQA_map : CStarMatrix.ofMatrix.symm (Φm Qm) =
      Matrix.finBlockDiag (Matrix.finBlockDiag (stdk.map ψk) (1 : Matrix (Fin r) (Fin r) _))
        (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _) := by
    change Qm_mat.map ψm = _
    dsimp only [Qm_mat, stdm]
    rw [hmap_bd, hmap_bd, Matrix.map_one ψm (map_zero _) (map_one _),
      Matrix.map_zero ψm (map_zero _), Matrix.map_map, hcomp_fn]
  have hu_conj' : u.val * Φm Pm * star u.val = Φm Qm := by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
      CStarMatrix.ofMatrix_symm_star, hPA_map, hQA_map]
    exact hu_conj
  have hvP_dist : ‖v.val * Pm * star v.val - Qm‖ < 1 := by
    rw [← mapMatrixStarAlgHom_norm M hψm_inj, map_sub, map_mul, map_mul, map_star, ← hu_conj']
    have hid : Φm v.val * Φm Pm * star (Φm v.val) - u.val * Φm Pm * star u.val =
        (Φm v.val - u.val) * Φm Pm * star (Φm v.val) + u.val * Φm Pm * star (Φm v.val - u.val) := by
      rw [star_sub, sub_mul, sub_mul, mul_sub]; abel
    rw [hid]
    have hP_le : ‖Φm Pm‖ ≤ 1 := norm_le_one_of_isStarProjection (hPm_star.map Φm)
    have hu_le : ‖u.val‖ ≤ 1 := by
      by_cases hnt : Nontrivial (CStarMatrix (Fin M) (Fin M) (Unitization ℂ A))
      · exact le_of_eq (CStarRing.norm_coe_unitary u)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [Subsingleton.elim u.val 0, norm_zero]; norm_num
    have hv_le : ‖Φm v.val‖ ≤ 1 := by
      by_cases hnt : Nontrivial (CStarMatrix (Fin M) (Fin M) (Unitization ℂ A))
      · exact le_of_eq (CStarRing.norm_coe_unitary (Unitary.mapStarAlgHom Φm v))
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [Subsingleton.elim (Φm v.val) 0, norm_zero]; norm_num
    have h1 := norm_add_le ((Φm v.val - u.val) * Φm Pm * star (Φm v.val))
      (u.val * Φm Pm * star (Φm v.val - u.val))
    have h2 : ‖(Φm v.val - u.val) * Φm Pm * star (Φm v.val)‖ ≤ ‖Φm v.val - u.val‖ := by
      calc ‖(Φm v.val - u.val) * Φm Pm * star (Φm v.val)‖
          ≤ ‖(Φm v.val - u.val) * Φm Pm‖ * ‖star (Φm v.val)‖ := norm_mul_le _ _
        _ ≤ (‖Φm v.val - u.val‖ * ‖Φm Pm‖) * ‖Φm v.val‖ := by
            rw [norm_star]; gcongr; exact norm_mul_le _ _
        _ ≤ (‖Φm v.val - u.val‖ * 1) * 1 := by gcongr
        _ = ‖Φm v.val - u.val‖ := by ring
    have h3 : ‖u.val * Φm Pm * star (Φm v.val - u.val)‖ ≤ ‖Φm v.val - u.val‖ := by
      calc ‖u.val * Φm Pm * star (Φm v.val - u.val)‖
          ≤ ‖u.val * Φm Pm‖ * ‖star (Φm v.val - u.val)‖ := norm_mul_le _ _
        _ ≤ (‖u.val‖ * ‖Φm Pm‖) * ‖Φm v.val - u.val‖ := by
            rw [norm_star]; gcongr; exact norm_mul_le _ _
        _ ≤ (1 * 1) * ‖Φm v.val - u.val‖ := by gcongr
        _ = ‖Φm v.val - u.val‖ := by ring
    linarith
  let VPv : Matrix (Fin M) (Fin M) (Unitization ℂ (B m)) :=
    CStarMatrix.ofMatrix.symm (v.val * Pm * star v.val)
  have hVPv_proj : IsStarProjection VPv := by
    have h1 : IsStarProjection (v.val * Pm * star v.val) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]
        calc v.val * Pm * star v.val * (v.val * Pm * star v.val)
            = v.val * Pm * ((star v.val * v.val) * Pm) * star v.val := by simp only [mul_assoc]
          _ = v.val * (Pm * Pm) * star v.val := by rw [v.property.1, one_mul]; simp only [mul_assoc]
          _ = v.val * Pm * star v.val := by rw [hPm_star.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_mul, star_mul, star_star, hPm_star.isSelfAdjoint.star_eq, mul_assoc]
    exact h1.map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin M) (A := Unitization ℂ (B m))).symm
  have hVPv_eq_Qm : StarProjection.k0OfProj VPv hVPv_proj =
      StarProjection.k0OfProj Qm_mat hQm_proj := by
    refine k0OfProj_eq_of_norm_sub_lt_one hVPv_proj hQm_proj ?_
    have hof : CStarMatrix.ofMatrix VPv - CStarMatrix.ofMatrix Qm_mat =
        v.val * Pm * star v.val - Qm := by
      rw [Equiv.apply_symm_apply]
    rw [hof]
    exact hvP_dist
  have hPm_eq_VPv : StarProjection.k0OfProj Pm_mat hPm_proj =
      StarProjection.k0OfProj VPv hVPv_proj := by
    let em := CStarMatrix.ofMatrixStarAlgEquiv (n := Fin M) (A := Unitization ℂ (B m))
    have hem : em (CStarMatrix.ofMatrix.symm (v.val * Pm)) = v.val * Pm := em.apply_symm_apply _
    refine StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv
      ⟨CStarMatrix.ofMatrix.symm (v.val * Pm), ?_, ?_⟩
    · apply EquivLike.injective em
      rw [map_mul, map_star, hem, star_mul, hPm_star.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (star v.val), v.property.1, one_mul, hPm_star.isIdempotentElem.eq]
      rfl
    · apply EquivLike.injective em
      rw [map_mul, map_star, hem, star_mul, hPm_star.isSelfAdjoint.star_eq,
        ← mul_assoc, mul_assoc v.val Pm Pm, hPm_star.isIdempotentElem.eq]
      exact (em.apply_symm_apply _).symm
  have hPm_eq_Qm : StarProjection.k0OfProj Pm_mat hPm_proj =
      StarProjection.k0OfProj Qm_mat hQm_proj := hPm_eq_VPv.trans hVPv_eq_Qm
  have hpm_eq_stdm : StarProjection.k0OfProj pm hpm = StarProjection.k0OfProj stdm hstdm := by
    have hsplit : ∀ {q : Matrix (Fin N₀) (Fin N₀) (Unitization ℂ (B m))}
        (hq : IsStarProjection q),
        StarProjection.k0OfProj
          (Matrix.finBlockDiag (Matrix.finBlockDiag q (1 : Matrix (Fin r) (Fin r) _))
            (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _))
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hq (.one _)) (.zero _)) =
          StarProjection.k0OfProj q hq +
            StarProjection.k0OfProj
              (1 : Matrix (Fin r) (Fin r) (Unitization ℂ (B m))) (.one _) := by
      intro q hq
      change StarProjection.toOrderedK0
        ((StarProjection.ProjectionMonoid.ofProj q hq +
            StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin r) (Fin r) _) (.one _)) +
          StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin (N₀ + r)) (Fin (N₀ + r)) _)
            (.zero _)) = _
      rw [StarProjection.ProjectionMonoid.ofProj_zero, add_zero, map_add]; rfl
    rw [hsplit hpm, hsplit hstdm] at hPm_eq_Qm
    exact add_right_cancel hPm_eq_Qm
  refine ⟨m, hkm, Subtype.ext ?_⟩
  change StarProjection.OrderedK0.map ψkm g.val = 0
  rw [hg_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
    StarProjection.OrderedK0.map_k0OfProj, hpm_eq_stdm, sub_self]

/-- Two matrix unitaries within distance $< 2$ represent the same $K_1$-class. -/
theorem k1OfUnitary_eq_of_norm_sub_lt_two {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    {u v : unitary (CStarMatrix (Fin n) (Fin n) R)}
    (huv : ‖(v : CStarMatrix (Fin n) (Fin n) R) - (u : _)‖ < 2) :
    k1OfUnitary u = k1OfUnitary v := by
  have hj : Joined u v := Unitary.joined u v huv
  have h1 : Joined (1 : unitary (CStarMatrix (Fin n) (Fin n) R)) (u * v⁻¹) := by
    have hmul := hj.symm.map (f := fun w ↦ w * v⁻¹) (continuous_id.mul continuous_const)
    simpa [mul_inv_cancel] using hmul
  have hmem : u * v⁻¹ ∈ Subgroup.pathComponentOne
      (unitary (CStarMatrix (Fin n) (Fin n) R)) := h1
  have h0 : k1OfUnitary (u * v⁻¹) = 0 := k1OfUnitary_eq_zero_of_mem_pathComponentOne hmem
  rw [k1OfUnitary_mul, k1OfUnitary_inv] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

/-- Every `NK1` class in the closure of a directed union of nonunital $C^*$-algebras comes from
some finite stage `B k`. -/
theorem exists_mem_nk1_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k))) (x : NK1 A) :
    ∃ (k : ℕ) (x₀ : NK1 (B k)), NK1.map (φ k) x₀ = x := by
  refine K1Group.ind (fun {n} u ↦ ?_) x
  let δ : ℝ := 1 / (100 * ((n : ℝ) * (n : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨k, _, b, hb⟩ := exists_stage_approx φ f hf hdense
    (fun ij : Fin n × Fin n ↦ (u.val ij.1 ij.2).snd) 0 hδ
  let Bk : CStarMatrix (Fin n) (Fin n) (Unitization ℂ (B k)) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦
      Unitization.inl (u.val i j).fst + Unitization.inr (b (i, j)))
  let ψk : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ k)
  have hψk_inj : Function.Injective ψk := Unitization.starMap_injective (hφ_inj k)
  let Φk := matrixMapStarAlgHom n ψk
  have hBk_dist : ‖Φk Bk - u.val‖ < 1 / 100 :=
    approx_matrix_sub_norm (φ k) u.val b (fun i j ↦ hb (i, j)) (by
      dsimp only [δ]
      rw [div_eq_mul_inv, ← mul_assoc, mul_one, mul_inv_lt_iff₀ (by positivity)]
      linarith)
  have hpol := norm_star_mul_sub_one_lt_of_close_unitary (Φk Bk) u (by linarith)
  have h1 : ‖star Bk * Bk - 1‖ < 1 := by
    have hn := mapMatrixStarAlgHom_norm n hψk_inj (star Bk * Bk - 1)
    rw [map_sub, map_mul, map_star, map_one] at hn
    linarith [hpol.1]
  have h2 : ‖Bk * star Bk - 1‖ < 1 := by
    have hn := mapMatrixStarAlgHom_norm n hψk_inj (Bk * star Bk - 1)
    rw [map_sub, map_mul, map_star, map_one] at hn
    linarith [hpol.2]
  let v := polarUnitary Bk h1 h2
  have hv_dist : ‖u.val - Φk v.val‖ < 2 := by
    rw [norm_sub_rev]
    have hmap : Φk v.val = (polarUnitary (Φk Bk) (by linarith [hpol.1])
        (by linarith [hpol.2]) : CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)) :=
      congrArg Subtype.val (map_polarUnitary Φk Bk h1 h2
        (by linarith [hpol.1]) (by linarith [hpol.2]))
    rw [hmap]
    have hle := norm_polarUnitary_sub_le (Φk Bk) u (by linarith)
      (by linarith [hpol.1]) (by linarith [hpol.2])
    linarith
  refine ⟨k, k1OfUnitary v, ?_⟩
  change k1OfUnitary (mapMatrixUnitary n ψk v) = k1OfUnitary u
  exact k1OfUnitary_eq_of_norm_sub_lt_two hv_dist

/-- If two `NK1` classes at stage `B k` become equal in the closure `A`, then they already become
equal at some later finite stage `B m` (`k ≤ m`). -/
theorem exists_eq_nk1_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k)))
    {k : ℕ} {x₁ x₂ : NK1 (B k)} (h : NK1.map (φ k) x₁ = NK1.map (φ k) x₂) :
    ∃ (m : ℕ) (hkm : k ≤ m), NK1.map (f hkm) x₁ = NK1.map (f hkm) x₂ := by
  let x : NK1 (B k) := x₁ - x₂
  have hx0 : NK1.map (φ k) x = 0 := by rw [map_sub, h, sub_self]
  suffices ∃ (m : ℕ) (hkm : k ≤ m), NK1.map (f hkm) x = 0 by
    obtain ⟨m, hkm, hm⟩ := this
    exact ⟨m, hkm, sub_eq_zero.mp (by rwa [← map_sub])⟩
  refine K1Group.ind (fun {n} u hx0' ↦ ?_) x hx0
  let ψk : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ k)
  have hrel : StablyHomotopic ⟨n, mapMatrixUnitary n ψk u⟩ ⟨0, 1⟩ :=
    (k1OfUnitary_eq_k1OfUnitary_iff _ _).mp hx0'
  obtain ⟨N, hnN, _, hpath⟩ := hrel
  have hpath1 : padOne hnN (mapMatrixUnitary n ψk u) ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A))) := by
    simpa [padOne_one] using hpath
  obtain ⟨γ⟩ := hpath1
  have huc : UniformContinuous (fun t : unitInterval ↦ (γ t : CStarMatrix (Fin N) (Fin N)
      (Unitization ℂ A))) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtypeVal.comp γ.continuous)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp huc (1 / 4) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / η)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep : 1 / (M : ℝ) < η := by
    have hMgt : 1 / η < (M : ℝ) := by
      have : (M₀ : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      linarith
    rwa [div_lt_iff₀ hM_pos, mul_comm, ← div_lt_iff₀ hη_pos]
  let pts : Fin (M + 1) → unitInterval := fun j ↦
    ⟨(j.val : ℝ) / (M : ℝ), by positivity,
      (div_le_one hM_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
  let upts : Fin (M + 1) → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)) :=
    fun j ↦ γ (pts j)
  have hpts_step : ∀ j : Fin M,
      ‖(upts j.succ : CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)) -
        (upts j.castSucc : _)‖ < 1 / 4 := fun j ↦ by
    have hd : dist (pts j.succ) (pts j.castSucc) < η := by
      change |(pts j.succ : ℝ) - (pts j.castSucc : ℝ)| < η
      have hdiff :
          ((j.succ.val : ℝ) / (M : ℝ)) - ((j.castSucc.val : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
        simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      change |((j.succ.val : ℝ) / (M : ℝ)) - ((j.castSucc.val : ℝ) / (M : ℝ))| < η
      rw [hdiff, abs_of_pos (by positivity)]
      exact hstep
    simpa [dist_eq_norm, upts] using hη hd
  let δ : ℝ := 1 / (20 * ((N : ℝ) * (N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hkm, b, hb⟩ := exists_stage_approx φ f hf hdense
    (fun p : Fin (M + 1) × Fin N × Fin N ↦ (upts p.1).val p.2.1 p.2.2 |>.snd) k hδ
  let ψm : Unitization ℂ (B m) →⋆ₐ[ℂ] Unitization ℂ A := Unitization.starMap (φ m)
  have hψm_inj : Function.Injective ψm := Unitization.starMap_injective (hφ_inj m)
  let Φm := matrixMapStarAlgHom N ψm
  let ψkm : Unitization ℂ (B k) →⋆ₐ[ℂ] Unitization ℂ (B m) :=
    Unitization.starMap (f hkm)
  have hψcomp : ψm.comp ψkm = ψk := by rw [← Unitization.starMap_comp, hf hkm]
  let Bm : Fin (M + 1) → CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B m)) := fun j ↦
    CStarMatrix.ofMatrix (Matrix.of fun r c ↦
      Unitization.inl ((upts j).val r c).fst + Unitization.inr (b (j, r, c)))
  have hBm_dist : ∀ j, ‖Φm (Bm j) - (upts j).val‖ < 1 / 20 := fun j ↦
    approx_matrix_sub_norm (φ m) (upts j).val (fun rc ↦ b (j, rc.1, rc.2))
      (fun r c ↦ hb (j, r, c)) (by
        dsimp only [δ]
        rw [div_eq_mul_inv, ← mul_assoc, mul_one, mul_inv_lt_iff₀ (by positivity)]
        linarith)
  let um : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B m))) :=
    padOne hnN (mapMatrixUnitary n ψkm u)
  let v : Fin (M + 1) → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B m))) := fun j ↦
    if j = 0 then 1
    else if j = Fin.last M then um
    else
      have hpol := norm_star_mul_sub_one_lt_of_close_unitary (Φm (Bm j)) (upts j)
        (by linarith [hBm_dist j])
      have h1 : ‖star (Bm j) * Bm j - 1‖ < 1 := by
        have hn := mapMatrixStarAlgHom_norm N hψm_inj (star (Bm j) * Bm j - 1)
        rw [map_sub, map_mul, map_star, map_one] at hn; linarith [hpol.1]
      have h2 : ‖Bm j * star (Bm j) - 1‖ < 1 := by
        have hn := mapMatrixStarAlgHom_norm N hψm_inj (Bm j * star (Bm j) - 1)
        rw [map_sub, map_mul, map_star, map_one] at hn; linarith [hpol.2]
      polarUnitary (Bm j) h1 h2
  have hv_dist : ∀ j : Fin (M + 1), ‖Φm (v j).val - (upts j).val‖ < 1 / 4 := fun j ↦ by
    dsimp only [v]
    split_ifs with h0 hlast
    · subst h0
      have hpt0 : pts 0 = 0 := Subtype.ext (by simp [pts])
      have hu0 : upts 0 = 1 := by simp [upts, hpt0]
      rw [hu0]; simp
    · subst hlast
      have hptM : pts (Fin.last M) = 1 := Subtype.ext (by simp [pts, hM_pos.ne'])
      have huM : upts (Fin.last M) = padOne hnN (mapMatrixUnitary n ψk u) := by
        simp [upts, hptM]
      have hΦum : Φm um.val = (padOne hnN (mapMatrixUnitary n ψk u)).val := by
        change (mapMatrixUnitary N ψm (padOne hnN (mapMatrixUnitary n ψkm u))).val = _
        rw [mapMatrixUnitary_padOne]
        congr 2; apply Subtype.ext; refine CStarMatrix.ext fun r c ↦ ?_
        change ψm (ψkm (u.val r c)) = ψk (u.val r c)
        exact DFunLike.congr_fun hψcomp (u.val r c)
      rw [huM, hΦum, sub_self, norm_zero]; norm_num
    · have hpol := norm_star_mul_sub_one_lt_of_close_unitary (Φm (Bm j)) (upts j)
        (by linarith [hBm_dist j])
      have h1 : ‖star (Bm j) * Bm j - 1‖ < 1 := by
        have hn := mapMatrixStarAlgHom_norm N hψm_inj (star (Bm j) * Bm j - 1)
        rw [map_sub, map_mul, map_star, map_one] at hn; linarith [hpol.1]
      have h2 : ‖Bm j * star (Bm j) - 1‖ < 1 := by
        have hn := mapMatrixStarAlgHom_norm N hψm_inj (Bm j * star (Bm j) - 1)
        rw [map_sub, map_mul, map_star, map_one] at hn; linarith [hpol.2]
      have hmap : Φm (polarUnitary (Bm j) h1 h2).val =
          (polarUnitary (Φm (Bm j)) (by linarith [hpol.1]) (by linarith [hpol.2])).val :=
        congrArg Subtype.val (map_polarUnitary Φm (Bm j) h1 h2
          (by linarith [hpol.1]) (by linarith [hpol.2]))
      rw [hmap]
      have hle := norm_polarUnitary_sub_le (Φm (Bm j)) (upts j) (by linarith [hBm_dist j])
        (by linarith [hpol.1]) (by linarith [hpol.2])
      linarith [hBm_dist j]
  have hv_step : ∀ j : Fin M, Joined (v j.castSucc) (v j.succ) := fun j ↦ by
    refine Unitary.joined (v j.castSucc) (v j.succ) ?_
    rw [← mapMatrixStarAlgHom_norm N hψm_inj, map_sub]
    have hrev : ‖(upts j.castSucc).val - Φm (v j.castSucc).val‖ =
        ‖Φm (v j.castSucc).val - (upts j.castSucc).val‖ := norm_sub_rev _ _
    calc ‖Φm (v j.succ).val - Φm (v j.castSucc).val‖
        = ‖(Φm (v j.succ).val - (upts j.succ).val) + ((upts j.succ).val - (upts j.castSucc).val) +
            ((upts j.castSucc).val - Φm (v j.castSucc).val)‖ := by congr 1; abel
      _ ≤ ‖Φm (v j.succ).val - (upts j.succ).val‖ + ‖(upts j.succ).val - (upts j.castSucc).val‖ +
            ‖(upts j.castSucc).val - Φm (v j.castSucc).val‖ := by
          apply (norm_add_le _ _).trans; gcongr; exact norm_add_le _ _
      _ = ‖Φm (v j.succ).val - (upts j.succ).val‖ + ‖(upts j.succ).val - (upts j.castSucc).val‖ +
            ‖Φm (v j.castSucc).val - (upts j.castSucc).val‖ := by rw [hrev]
      _ < 2 := by linarith [hv_dist j.succ, hv_dist j.castSucc, hpts_step j]
  have hv_chain :
      ∀ t : ℕ, (ht : t ≤ M) → Joined (v 0) (v ⟨t, Nat.lt_succ_of_le ht⟩) := by
    intro t
    induction t with
    | zero => intro _; exact Joined.refl _
    | succ s ih =>
      intro hs
      exact (ih (Nat.le_of_succ_le hs)).trans (hv_step ⟨s, hs⟩)
  have hj_end : Joined (1 : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ (B m)))) um := by
    have h0 : v 0 = 1 := by simp [v]
    have hMne : (Fin.last M : Fin (M + 1)) ≠ 0 := by
      intro h0'; have := congrArg Fin.val h0'; simp [M] at this
    have hlast : v ⟨M, Nat.lt_succ_of_le le_rfl⟩ = um := by
      change v (Fin.last M) = um; simp [v, hMne]
    simpa [h0, hlast] using hv_chain M le_rfl
  refine ⟨m, hkm, ?_⟩
  change k1OfUnitary (mapMatrixUnitary n ψkm u) = 0
  rw [← k1OfUnitary_padOne hnN]
  exact k1OfUnitary_eq_zero_of_mem_pathComponentOne hj_end

/-- If the connecting maps from stage `0` to every stage `k` of a directed dense union induce
bijections on `NK0`, then the inclusion `φ 0 : B 0 → A` induces a bijection on `NK0`. -/
theorem nk0_map_bijective_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k)))
    (hbij : ∀ k, Function.Bijective (NK0.map (f (Nat.zero_le k)))) :
    Function.Bijective (NK0.map (φ 0)) := by
  refine ⟨?_, ?_⟩
  · intro g₁ g₂ h
    obtain ⟨m, h0m, hm⟩ := exists_eq_nk0_of_dense_union φ hφ_inj f hf hdense h
    exact (hbij m).1 hm
  · intro g
    obtain ⟨k, gk, hgk⟩ := exists_mem_nk0_of_dense_union φ hφ_inj f hf hdense g
    obtain ⟨g₀, hg₀⟩ := (hbij k).2 gk
    refine ⟨g₀, ?_⟩
    rw [← hf (Nat.zero_le k), NK0.map_comp, AddMonoidHom.comp_apply, hg₀, hgk]

/-- If the connecting maps from stage `0` to every stage `k` of a directed dense union induce
bijections on `NK1`, then the inclusion `φ 0 : B 0 → A` induces a bijection on `NK1`. -/
theorem nk1_map_bijective_of_dense_union {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : ℕ → Type*} [∀ k, NonUnitalCStarAlgebra (B k)]
    [∀ k, PartialOrder (B k)] [∀ k, StarOrderedRing (B k)]
    (φ : ∀ k, B k →⋆ₙₐ[ℂ] A) (hφ_inj : ∀ k, Function.Injective (φ k))
    (f : ∀ {k m}, k ≤ m → (B k →⋆ₙₐ[ℂ] B m))
    (hf : ∀ {k m} (h : k ≤ m), (φ m).comp (f h) = φ k)
    (hdense : Dense (⋃ k, Set.range (φ k)))
    (hbij : ∀ k, Function.Bijective (NK1.map (f (Nat.zero_le k)))) :
    Function.Bijective (NK1.map (φ 0)) := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    obtain ⟨m, h0m, hm⟩ := exists_eq_nk1_of_dense_union φ hφ_inj f hf hdense h
    exact (hbij m).1 hm
  · intro x
    obtain ⟨k, xk, hxk⟩ := exists_mem_nk1_of_dense_union φ hφ_inj f hf hdense x
    obtain ⟨x₀, hx₀⟩ := (hbij k).2 xk
    refine ⟨x₀, ?_⟩
    rw [← hf (Nat.zero_le k), NK1.map_comp, AddMonoidHom.comp_apply, hx₀, hxk]

end InductiveLimit

end CStarAlgebra
