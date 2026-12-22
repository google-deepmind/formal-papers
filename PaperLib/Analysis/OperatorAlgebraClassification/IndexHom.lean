module

public import PaperLib.Analysis.OperatorAlgebraClassification.SplitExact

/-!
# Connecting Index Homomorphism $\delta : NK_1(B) \to NK_0(I)$

Constructs matrix reindexing/conjugation helpers, projection path homotopy, and the connecting
index homomorphism
$$\delta : NK_1(B) \to_+ NK_0(I)$$
for any short exact sequence $0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$ of complex
$C^*$-algebras, together with naturality and explicit lift formulas.

## Main declarations

- `CStarAlgebra.isStarProjection_submatrix_equiv`, `CStarAlgebra.k0OfProj_submatrix_equiv`,
  `CStarAlgebra.reindexUnitary_conj_submatrix`, `CStarAlgebra.mapMatrixUnitary_blockDiag`,
  `CStarAlgebra.isStarProj_unitary_conj`, `CStarAlgebra.k0OfProj_unitary_conj`,
  `CStarAlgebra.k0OfProj_eq_of_proj_path`,
  `CStarAlgebra.exists_blockDiagUnitary_of_commute_stdScalarProj`: matrix reindexing, unitary
  conjugation, projection path homotopy, and block-diagonal splitting helpers.
- `CStarAlgebra.exists_index_proj_lift`, `CStarAlgebra.indexOfLift`,
  `CStarAlgebra.indexOfLift_eq_of_proj`, `CStarAlgebra.indexOfLift_indep`,
  `CStarAlgebra.exists_unitary_lift_blockDiag_inv`, `CStarAlgebra.indexOfUnitary`,
  `CStarAlgebra.indexOfUnitary_eq_of_lift`, `CStarAlgebra.indexOfUnitary_one`,
  `CStarAlgebra.indexOfUnitary_reindex`, `CStarAlgebra.indexOfUnitary_blockDiag`,
  `CStarAlgebra.indexOfUnitary_padOne`,
  `CStarAlgebra.indexOfUnitary_eq_of_mul_inv_mem_pathComponentOne`: lift construction and
  invariance properties of the unitary index map.
- `CStarAlgebra.indexHom`, `CStarAlgebra.indexHom_k1OfUnitary`, `CStarAlgebra.indexHom_natural`:
  the connecting index homomorphism $\delta : NK_1(B) \to_+ NK_0(I)$, evaluation on unitary
  generators, and naturality for morphisms of short exact sequences.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

/-! ### Matrix Reindexing, Unitary Conjugation, and Projection Path Homotopy -/

section MatrixHelpers

/-- Reindexing a matrix star projection along any index equivalence `e : Fin n ≃ Fin m` preserves
the projection property. -/
lemma isStarProjection_submatrix_equiv {R : Type*} [NonUnitalSemiring R] [StarRing R]
    {m n : ℕ} (e : Fin n ≃ Fin m) {p : Matrix (Fin m) (Fin m) R}
    (hp : IsStarProjection p) :
    IsStarProjection (p.submatrix e e) := by
  refine ⟨?_, ?_⟩
  · change p.submatrix e e * p.submatrix e e = p.submatrix e e
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [e.sum_comp (fun r ↦ p (e i) r * p r (e k))]
    exact congrFun (congrFun hp.isIdempotentElem.eq (e i)) (e k)
  · change (p.submatrix e e)ᴴ = p.submatrix e e
    refine Matrix.ext fun i k ↦ ?_
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun hp.isSelfAdjoint.star_eq (e i)) (e k)

/-- Reindexing a matrix star projection along any equivalence `e : Fin n ≃ Fin m` preserves its
$K_0$-class. -/
lemma k0OfProj_submatrix_equiv {R : Type*} [NonUnitalSemiring R] [StarRing R]
    {m n : ℕ} (e : Fin n ≃ Fin m) {p : Matrix (Fin m) (Fin m) R}
    (hp : IsStarProjection p) :
    StarProjection.k0OfProj (p.submatrix e e) (isStarProjection_submatrix_equiv e hp) =
      StarProjection.k0OfProj p hp := by
  change StarProjection.toOrderedK0 _ = StarProjection.toOrderedK0 _
  congr 1
  apply StarProjection.ProjectionMonoid.ofProj_eq_ofProj_iff.mpr
  let V : Matrix (Fin m) (Fin n) R := Matrix.of fun i j ↦ p i (e j)
  refine ⟨V, ?_, ?_⟩
  · change Vᴴ * V = p.submatrix e e
    refine Matrix.ext fun a b ↦ ?_
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.submatrix_apply]
    have hstar : ∀ i : Fin m, star (p i (e a)) = p (e a) i := fun i ↦
      congrFun (congrFun hp.isSelfAdjoint.star_eq (e a)) i
    simp_rw [hstar]
    exact congrFun (congrFun hp.isIdempotentElem.eq (e a)) (e b)
  · change V * Vᴴ = p
    refine Matrix.ext fun i k ↦ ?_
    simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hstar : ∀ j : Fin n, star (p k (e j)) = p (e j) k := fun j ↦
      congrFun (congrFun hp.isSelfAdjoint.star_eq (e j)) k
    simp_rw [hstar]
    rw [e.sum_comp (fun r ↦ p i r * p r k)]
    exact congrFun (congrFun hp.isIdempotentElem.eq i) k

/-- Conjugation by a reindexed unitary commutes with `Matrix.submatrix`. -/
lemma reindexUnitary_conj_submatrix {R : Type*} [CStarAlgebra R] {m n : ℕ} (e : Fin m ≃ Fin n)
    (w : unitary (CStarMatrix (Fin m) (Fin m) R)) (P : Matrix (Fin m) (Fin m) R) :
    CStarMatrix.ofMatrix.symm (reindexUnitary e w).val * P.submatrix e.symm e.symm *
        (CStarMatrix.ofMatrix.symm (reindexUnitary e w).val)ᴴ =
      (CStarMatrix.ofMatrix.symm w.val * P * (CStarMatrix.ofMatrix.symm w.val)ᴴ).submatrix
        e.symm e.symm := by
  have hre : ∀ x y : Fin n, CStarMatrix.ofMatrix.symm (reindexUnitary e w).val x y =
      CStarMatrix.ofMatrix.symm w.val (e.symm x) (e.symm y) := fun _ _ ↦ rfl
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hre]
  rw [e.symm.sum_comp (fun r ↦
    (∑ s : Fin n, CStarMatrix.ofMatrix.symm w.val (e.symm a) (e.symm s) * P (e.symm s) r) *
      star (CStarMatrix.ofMatrix.symm w.val (e.symm b) r))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  exact e.symm.sum_comp (fun s ↦ CStarMatrix.ofMatrix.symm w.val (e.symm a) s * P s r)

/-- `mapMatrixUnitary` distributes over `blockDiagUnitary`. -/
@[nolint unusedArguments]
lemma mapMatrixUnitary_blockDiag {R S : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [CStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (φ : R →⋆ₐ[ℂ] S) {p q : ℕ}
    (a : unitary (CStarMatrix (Fin p) (Fin p) R))
    (b : unitary (CStarMatrix (Fin q) (Fin q) R)) :
    mapMatrixUnitary (p + q) φ (blockDiagUnitary a b) =
      blockDiagUnitary (mapMatrixUnitary p φ a) (mapMatrixUnitary q φ b) :=
  Subtype.ext (CStarMatrix.ext fun r s ↦ by
    refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) s)
      (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) s) r
    · simp only [coe_mapMatrixUnitary_apply, blockDiagUnitary_castAdd_castAdd]
    · simp only [coe_mapMatrixUnitary_apply, blockDiagUnitary_castAdd_natAdd, map_zero]
    · simp only [coe_mapMatrixUnitary_apply, blockDiagUnitary_natAdd_castAdd, map_zero]
    · simp only [coe_mapMatrixUnitary_apply, blockDiagUnitary_natAdd_natAdd])

/-- Conjugating a matrix star projection by a unitary matrix yields a star projection. -/
lemma isStarProj_unitary_conj {R : Type*} [CStarAlgebra R] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) R))
    {p : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) :
    IsStarProjection (CStarMatrix.ofMatrix.symm u.val * p *
        (CStarMatrix.ofMatrix.symm u.val)ᴴ) := by
  let U := CStarMatrix.ofMatrix.symm u.val
  have hUl : Uᴴ * U = 1 := by
    change CStarMatrix.ofMatrix.symm (star u.val * u.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
  have hpH : pᴴ = p := hp.isSelfAdjoint.star_eq
  refine ⟨?_, ?_⟩
  · change (U * p * Uᴴ) * (U * p * Uᴴ) = U * p * Uᴴ
    calc
      (U * p * Uᴴ) * (U * p * Uᴴ) = U * p * (Uᴴ * U) * p * Uᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U * (p * p) * Uᴴ := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * p * Uᴴ := by rw [hp.isIdempotentElem.eq]
  · change (U * p * Uᴴ)ᴴ = U * p * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hpH, Matrix.mul_assoc]

/-- Conjugating a matrix star projection by a unitary matrix preserves its $K_0$-class. -/
lemma k0OfProj_unitary_conj {R : Type*} [CStarAlgebra R] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) R))
    {p : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) :
    StarProjection.k0OfProj
        (CStarMatrix.ofMatrix.symm u.val * p * (CStarMatrix.ofMatrix.symm u.val)ᴴ)
        (isStarProj_unitary_conj u hp) =
      StarProjection.k0OfProj p hp := by
  let U := CStarMatrix.ofMatrix.symm u.val
  have hUl : star U * U = 1 := by
    change CStarMatrix.ofMatrix.symm (star u.val * u.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
  change StarProjection.toOrderedK0 _ = StarProjection.toOrderedK0 _
  congr 1
  symm
  refine StarProjection.ProjectionMonoid.ofProj_eq_of_murrayVonNeumannEquiv ?_
  refine ⟨U * p, ?_, ?_⟩
  · rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc
      (star U), hUl, one_mul, hp.isIdempotentElem.eq]
  · rw [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc
      (U * p), mul_assoc U p p, hp.isIdempotentElem.eq]; rfl

/-- A continuous path of matrix star projections over a unital $C^*$-algebra has constant
$K_0$-class. -/
theorem k0OfProj_eq_of_proj_path {R : Type*} [CStarAlgebra R] {n : ℕ}
    (p : unitInterval → Matrix (Fin n) (Fin n) R)
    (hp : ∀ t, IsStarProjection (p t))
    (hcont : ∀ i j : Fin n, Continuous fun t ↦ p t i j) :
    StarProjection.k0OfProj (p 0) (hp 0) = StarProjection.k0OfProj (p 1) (hp 1) := by
  let _ : PartialOrder R := CStarAlgebra.spectralOrder R
  let _ : StarOrderedRing R := CStarAlgebra.spectralOrderedRing R
  change StarProjection.toOrderedK0 _ = StarProjection.toOrderedK0 _
  congr 1
  refine StarProjection.ProjectionMonoid.ofProj_eq_of_murrayVonNeumannEquiv ?_
  let q : unitInterval → CStarMatrix (Fin n) (Fin n) R := fun t ↦ CStarMatrix.ofMatrix (p t)
  have hq_mat (t : unitInterval) : IsStarProjection (CStarMatrix.ofMatrix.symm (q t)) := hp t
  have hq_proj (t : unitInterval) : IsStarProjection (q t) :=
    (hq_mat t).map (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := R))
  have hq_uc : UniformContinuous q := CompactSpace.uniformContinuous_of_continuous
    (CStarMatrix.ofMatrixL.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ hcont i j))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hq_uc 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
  let pt : ∀ m : ℕ, m ≤ k + 1 → unitInterval := fun m hm ↦
    ⟨(m : ℝ) / ((k : ℝ) + 1),
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hm)⟩⟩
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ k + 1),
      StarProjection.MurrayVonNeumannEquiv
        (CStarMatrix.ofMatrix.symm (q (pt m (Nat.le_of_succ_le hm))))
        (CStarMatrix.ofMatrix.symm (q (pt (m + 1) hm))) := fun m hm ↦ by
    have hdist : dist (pt m (Nat.le_of_succ_le hm)) (pt (m + 1) hm) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, show ((m : ℝ) / ((k : ℝ) + 1)) -
        (((m + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) = -(1 / ((k : ℝ) + 1)) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hk
    have hnorm : ‖q (pt m (Nat.le_of_succ_le hm)) - q (pt (m + 1) hm)‖ < 1 := by
      simpa [dist_eq_norm] using hδ hdist
    let u := (hq_proj (pt m (Nat.le_of_succ_le hm))).closeProjUnitary
      (hq_proj (pt (m + 1) hm)) hnorm
    have hconj := (hq_proj (pt m (Nat.le_of_succ_le hm))).closeProjUnitary_conj
      (hq_proj (pt (m + 1) hm)) hnorm
    let qm : CStarMatrix (Fin n) (Fin n) R := q (pt m (Nat.le_of_succ_le hm))
    let um : CStarMatrix (Fin n) (Fin n) R := u
    have hqm_sa : star qm = qm := (hq_proj _).isSelfAdjoint.star_eq
    have hqm_id : qm * qm = qm := (hq_proj _).isIdempotentElem.eq
    refine ⟨CStarMatrix.ofMatrix.symm (um * qm), ?_, ?_⟩
    · change CStarMatrix.ofMatrix.symm (star (um * qm) * (um * qm)) =
        CStarMatrix.ofMatrix.symm qm
      congr 1
      rw [star_mul, hqm_sa, mul_assoc, ← mul_assoc (star um),
        Unitary.coe_star_mul_self, one_mul, hqm_id]
    · change CStarMatrix.ofMatrix.symm ((um * qm) * star (um * qm)) =
        CStarMatrix.ofMatrix.symm (q (pt (m + 1) hm))
      congr 1
      rw [star_mul, hqm_sa, ← mul_assoc (um * qm), mul_assoc um qm qm, hqm_id, hconj]
  have hind : ∀ (m : ℕ) (hm : m ≤ k + 1),
      StarProjection.MurrayVonNeumannEquiv
        (CStarMatrix.ofMatrix.symm (q (pt 0 (Nat.zero_le _))))
        (CStarMatrix.ofMatrix.symm (q (pt m hm))) := by
    intro m; induction m with
    | zero => intro _; exact StarProjection.murrayVonNeumannEquiv_refl (hq_mat _)
    | succ m ih =>
      intro hm
      exact StarProjection.MurrayVonNeumannEquiv.trans (hq_mat _) (hq_mat _) (hq_mat _)
        (ih (Nat.le_of_succ_le hm)) (hstep m hm)
  have hpt0 : pt 0 (Nat.zero_le _) = 0 := by ext; simp [pt]
  have hpt1 : pt (k + 1) (le_refl _) = 1 := by
    ext; simp only [pt, Set.Icc.coe_one, Nat.cast_add, Nat.cast_one]
    exact div_self (by positivity)
  have hfinal := hind (k + 1) (le_refl _); rwa [hpt0, hpt1] at hfinal

/-- A unitary over `CStarMatrix` that commutes with `stdScalarProj _ (m + n) m` splits
as a block-diagonal unitary `blockDiagUnitary u₁ u₂`. -/
lemma exists_blockDiagUnitary_of_commute_stdScalarProj {R : Type*} [CStarAlgebra R]
    {m n : ℕ} (w : unitary (CStarMatrix (Fin (m + n)) (Fin (m + n)) R))
    (hcomm : CStarMatrix.ofMatrix.symm w.val * stdScalarProj R (m + n) m *
        (CStarMatrix.ofMatrix.symm w.val)ᴴ = stdScalarProj R (m + n) m) :
    ∃ (u₁ : unitary (CStarMatrix (Fin m) (Fin m) R))
      (u₂ : unitary (CStarMatrix (Fin n) (Fin n) R)),
      w = blockDiagUnitary u₁ u₂ := by
  let W := CStarMatrix.ofMatrix.symm w.val
  let P := stdScalarProj R (m + n) m
  have hWl : Wᴴ * W = 1 := by
    change CStarMatrix.ofMatrix.symm (star w.val * w.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self w)
  have hWr : W * Wᴴ = 1 := by
    change CStarMatrix.ofMatrix.symm (w.val * star w.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self w)
  have hWP : W * P = P * W := by
    calc
      W * P = W * P * (Wᴴ * W) := by rw [hWl, Matrix.mul_one]
      _ = (W * P * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = P * W := by rw [hcomm]
  have hP_cast (i : Fin m) : P (Fin.castAdd n i) (Fin.castAdd n i) = 1 := by
    simp [P, stdScalarProj_apply]
  have hP_nat (i : Fin n) : P (Fin.natAdd m i) (Fin.natAdd m i) = 0 := by
    simp [P, stdScalarProj_apply]
  have hP_ne {a b : Fin (m + n)} (hab : a ≠ b) : P a b = 0 := by
    simp [P, stdScalarProj_apply, hab]
  have hoff1 (i : Fin m) (j : Fin n) : W (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
    have h := congrFun (congrFun hWP (Fin.castAdd n i)) (Fin.natAdd m j)
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single (Fin.natAdd m j) (fun k _ hk ↦ by rw [hP_ne hk, mul_zero])
          (by simp),
        Finset.sum_eq_single (Fin.castAdd n i) (fun k _ hk ↦ by rw [hP_ne hk.symm, zero_mul])
          (by simp)] at h
    simpa [hP_cast, hP_nat] using h.symm
  have hoff2 (i : Fin n) (j : Fin m) : W (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
    have h := congrFun (congrFun hWP (Fin.natAdd m i)) (Fin.castAdd n j)
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single (Fin.castAdd n j) (fun k _ hk ↦ by rw [hP_ne hk, mul_zero])
          (by simp),
        Finset.sum_eq_single (Fin.natAdd m i) (fun k _ hk ↦ by rw [hP_ne hk.symm, zero_mul])
          (by simp)] at h
    simpa [hP_cast, hP_nat] using h
  let M₁ : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ W (Fin.castAdd n i) (Fin.castAdd n j)
  let M₂ : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ W (Fin.natAdd m i) (Fin.natAdd m j)
  have hW_eq : W = Matrix.finBlockDiag M₁ M₂ := by
    refine Matrix.ext fun a b ↦ ?_
    refine Fin.addCases (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) b) a
    · simp [M₁]
    · simp [hoff1]
    · simp [hoff2]
    · simp [M₂]
  have hM12_l : Matrix.finBlockDiag (M₁ᴴ * M₁) (M₂ᴴ * M₂) =
      Matrix.finBlockDiag (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) := by
    rw [← Matrix.finBlockDiag_mul, ← Matrix.conjTranspose_finBlockDiag, ← hW_eq, hWl,
      Matrix.finBlockDiag_one_one]
  have hM12_r : Matrix.finBlockDiag (M₁ * M₁ᴴ) (M₂ * M₂ᴴ) =
      Matrix.finBlockDiag (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) := by
    rw [← Matrix.finBlockDiag_mul, ← Matrix.conjTranspose_finBlockDiag, ← hW_eq, hWr,
      Matrix.finBlockDiag_one_one]
  have hM₁_mem : CStarMatrix.ofMatrix M₁ ∈ unitary (CStarMatrix (Fin m) (Fin m) R) := by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ofMatrix.symm.injective ?_, CStarMatrix.ofMatrix.symm.injective ?_⟩
    · change M₁ᴴ * M₁ = 1
      refine Matrix.ext fun i j ↦ ?_
      have h := congrFun (congrFun hM12_l (Fin.castAdd n i)) (Fin.castAdd n j)
      simpa using h
    · change M₁ * M₁ᴴ = 1
      refine Matrix.ext fun i j ↦ ?_
      have h := congrFun (congrFun hM12_r (Fin.castAdd n i)) (Fin.castAdd n j)
      simpa using h
  have hM₂_mem : CStarMatrix.ofMatrix M₂ ∈ unitary (CStarMatrix (Fin n) (Fin n) R) := by
    rw [Unitary.mem_iff]
    refine ⟨CStarMatrix.ofMatrix.symm.injective ?_, CStarMatrix.ofMatrix.symm.injective ?_⟩
    · change M₂ᴴ * M₂ = 1
      refine Matrix.ext fun i j ↦ ?_
      have h := congrFun (congrFun hM12_l (Fin.natAdd m i)) (Fin.natAdd m j)
      simpa using h
    · change M₂ * M₂ᴴ = 1
      refine Matrix.ext fun i j ↦ ?_
      have h := congrFun (congrFun hM12_r (Fin.natAdd m i)) (Fin.natAdd m j)
      simpa using h
  refine ⟨⟨CStarMatrix.ofMatrix M₁, hM₁_mem⟩,
    ⟨CStarMatrix.ofMatrix M₂, hM₂_mem⟩, ?_⟩
  exact Subtype.ext (CStarMatrix.ofMatrix.symm.injective hW_eq)

end MatrixHelpers

/-! ### Connecting Index Homomorphism $\delta : NK_1(B) \to NK_0(I)$ -/

section IndexMap

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder I] [StarOrderedRing I] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] in
/-- Lift the conjugated projection $w \cdot \mathrm{diag}(1_n, 0_n) \cdot w^*$ over $A^{+1}$ to a
projection $p \in \mathrm{M}_{2n}(I^{+1})$ whenever $\pi^{+1}(w) = \mathrm{diag}(u, u^{-1})$. -/
lemma exists_index_proj_lift {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B)))
    (w : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    (hw : mapMatrixUnitary (n + n) (Unitization.starMap π) w = blockDiagUnitary u u⁻¹) :
    ∃ p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I),
      p.map (Unitization.starMap j) =
        CStarMatrix.ofMatrix.symm w.val * stdScalarProj (Unitization ℂ A) (n + n) n *
          (CStarMatrix.ofMatrix.symm w.val)ᴴ ∧
      IsStarProjection p ∧
      p.map (unitizationFstHom I) = stdScalarProj ℂ (n + n) n := by
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  let W := CStarMatrix.ofMatrix.symm w.val
  let P₀A := stdScalarProj (Unitization ℂ A) (n + n) n
  let P₀B := stdScalarProj (Unitization ℂ B) (n + n) n
  let q := W * P₀A * Wᴴ
  have hWπ : W.map (Unitization.starMap π) =
      CStarMatrix.ofMatrix.symm (blockDiagUnitary u u⁻¹).val := by
    refine Matrix.ext fun a b ↦ ?_
    exact congrFun (congrFun (congrArg (fun x ↦ CStarMatrix.ofMatrix.symm x.val) hw) a) b
  have hqπ : q.map (Unitization.starMap π) = P₀B := by
    dsimp only [q]
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (Unitization.starMap π) (map_star _), hWπ,
      map_stdScalarProj (Unitization.starMap π) (n + n) n]
    change Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val)
        (CStarMatrix.ofMatrix.symm (u⁻¹).val) * P₀B *
        (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val)
          (CStarMatrix.ofMatrix.symm (u⁻¹).val))ᴴ = P₀B
    have hP₀B : P₀B = Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) (Unitization ℂ B))
        (0 : Matrix (Fin n) (Fin n) (Unitization ℂ B)) :=
      (stdScalarProj_add_finBlockDiag (Unitization ℂ B) n).symm
    rw [hP₀B, Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul,
      Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
    have hur : CStarMatrix.ofMatrix.symm u.val * (CStarMatrix.ofMatrix.symm u.val)ᴴ = 1 := by
      change CStarMatrix.ofMatrix.symm (u.val * star u.val) = CStarMatrix.ofMatrix.symm 1
      exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self u)
    rw [hur]
  have hqfst : q.map (unitizationFstHom A) = stdScalarProj ℂ (n + n) n := by
    have hcomp : q.map (unitizationFstHom A) =
        (q.map (Unitization.starMap π)).map (unitizationFstHom B) := by
      rw [Matrix.map_map]
      refine Matrix.ext fun a b ↦ ?_
      simp [Unitization.algebraMap_eq_inl]
    rw [hcomp, hqπ, map_stdScalarProj (unitizationFstHom B) (n + n) n]
  have hscalar : q.map (Unitization.starMap π) =
      (q.map (unitizationFstHom A)).map (unitizationInlHom B) := by
    rw [hqπ, hqfst, map_stdScalarProj (unitizationInlHom B) (n + n) n]
  obtain ⟨p, hpj⟩ := exists_matrix_lift_of_starMap_eq_scalar hexact q hscalar
  have hq_proj : IsStarProjection q :=
    isStarProj_unitary_conj w (isStarProjection_stdScalarProj _ _ _)
  have hp_proj : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · change p * p = p
      apply Matrix.map_injective hjU
      dsimp only
      rw [Matrix.map_mul, hpj]
      exact hq_proj.isIdempotentElem.eq
    · change pᴴ = p
      apply Matrix.map_injective hjU
      dsimp only
      rw [Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hpj]
      exact hq_proj.isSelfAdjoint.star_eq
  have hpfst : p.map (unitizationFstHom I) = stdScalarProj ℂ (n + n) n := by
    have hcomp : p.map (unitizationFstHom I) =
        (p.map (Unitization.starMap j)).map (unitizationFstHom A) := by
      rw [Matrix.map_map]
      refine Matrix.ext fun a b ↦ ?_
      simp [Unitization.algebraMap_eq_inl]
    rw [hcomp, hpj, hqfst]
  exact ⟨p, hpj, hp_proj, hpfst⟩

omit [PartialOrder I] [StarOrderedRing I] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] in
/-- The `NK0 I` class determined by a lift `w` of `blockDiagUnitary u u⁻¹`. -/
noncomputable def indexOfLift {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))}
    (w : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    (hw : mapMatrixUnitary (n + n) (Unitization.starMap π) w = blockDiagUnitary u u⁻¹) :
    NK0 I :=
  let h := exists_index_proj_lift hj hexact u w hw
  let p := h.choose
  let hp := h.choose_spec.2.1
  let hpfst := h.choose_spec.2.2
  ⟨StarProjection.k0OfProj p hp -
      StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (n + n) n)
        (isStarProjection_stdScalarProj _ _ _), by
    rw [AddMonoidHom.mem_ker, map_sub, StarProjection.OrderedK0.map_k0OfProj,
      StarProjection.OrderedK0.map_k0OfProj]
    have h1 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationFstHom I) hp)
      (isStarProjection_stdScalarProj ℂ (n + n) n) hpfst
    have h2 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix (unitizationFstHom I)
        (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n))
      (isStarProjection_stdScalarProj ℂ (n + n) n)
      (map_stdScalarProj (unitizationFstHom I) (n + n) n)
    rw [h1, h2, sub_self]⟩

omit [PartialOrder I] [StarOrderedRing I] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] in
/-- Evaluates the underlying `OrderedK0` class of `indexOfLift hj hexact w hw` as
`[p]₀ - [stdScalarProj (Unitization ℂ I) (n + n) n]₀` for any matrix star projection `p` over
`Unitization ℂ I` lifting the `w`-conjugate of `stdScalarProj (Unitization ℂ A) (n + n) n`
along `Unitization.starMap j`. -/
lemma indexOfLift_eq_of_proj {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))}
    (w : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    (hw : mapMatrixUnitary (n + n) (Unitization.starMap π) w = blockDiagUnitary u u⁻¹)
    (p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I))
    (hp : IsStarProjection p)
    (hpj : p.map (Unitization.starMap j) =
      CStarMatrix.ofMatrix.symm w.val * stdScalarProj (Unitization ℂ A) (n + n) n *
        (CStarMatrix.ofMatrix.symm w.val)ᴴ) :
    (indexOfLift hj hexact w hw).val =
      StarProjection.k0OfProj p hp -
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  let h := exists_index_proj_lift hj hexact u w hw
  have heq : h.choose = p := Matrix.map_injective hjU (h.choose_spec.1.trans hpj.symm)
  change StarProjection.k0OfProj h.choose h.choose_spec.2.1 - _ = _
  rw [k0OfProj_eq_of_eq _ hp heq]

/-- `indexOfLift` is independent of the choice of unitary lift `w`. -/
lemma indexOfLift_indep {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))}
    (w₁ w₂ : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    (hw₁ : mapMatrixUnitary (n + n) (Unitization.starMap π) w₁ = blockDiagUnitary u u⁻¹)
    (hw₂ : mapMatrixUnitary (n + n) (Unitization.starMap π) w₂ = blockDiagUnitary u u⁻¹) :
    indexOfLift hj hexact w₁ hw₁ = indexOfLift hj hexact w₂ hw₂ := by
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hdiff : mapMatrixUnitary (n + n) (Unitization.starMap π) (w₂ * w₁⁻¹) = 1 := by
    rw [map_mul, map_inv, hw₂, hw₁, mul_inv_cancel]
  obtain ⟨v, hv⟩ := exists_unitary_lift_of_starMap_eq_one hj hexact (w₂ * w₁⁻¹) hdiff
  obtain ⟨p₁, hp₁j, hp₁, _⟩ := exists_index_proj_lift hj hexact u w₁ hw₁
  obtain ⟨p₂, hp₂j, hp₂, _⟩ := exists_index_proj_lift hj hexact u w₂ hw₂
  let V := CStarMatrix.ofMatrix.symm v.val
  let W₁ := CStarMatrix.ofMatrix.symm w₁.val
  let W₂ := CStarMatrix.ofMatrix.symm w₂.val
  have hVj : V.map (Unitization.starMap j) = W₂ * W₁ᴴ := by
    have h1 := congrArg (fun x ↦ CStarMatrix.ofMatrix.symm x.val) hv
    rw [Submonoid.coe_mul, CStarMatrix.ofMatrix_symm_mul, ← Unitary.star_eq_inv,
      Unitary.coe_star, CStarMatrix.ofMatrix_symm_star] at h1
    exact h1
  have hW₁l : W₁ᴴ * W₁ = 1 := by
    change CStarMatrix.ofMatrix.symm (star w₁.val * w₁.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self w₁)
  have hconj : V * p₁ * Vᴴ = p₂ := by
    apply Matrix.map_injective hjU
    dsimp only
    rw [Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hVj, hp₁j, hp₂j,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let P₀ := stdScalarProj (Unitization ℂ A) (n + n) n
    calc
      W₂ * W₁ᴴ * (W₁ * P₀ * W₁ᴴ) * (W₁ * W₂ᴴ)
          = W₂ * (W₁ᴴ * W₁) * P₀ * (W₁ᴴ * W₁) * W₂ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W₂ * P₀ * W₂ᴴ := by rw [hW₁l, Matrix.mul_one, Matrix.mul_one]
  refine Subtype.ext ?_
  rw [indexOfLift_eq_of_proj hj hexact w₁ hw₁ p₁ hp₁ hp₁j,
    indexOfLift_eq_of_proj hj hexact w₂ hw₂ p₂ hp₂ hp₂j]
  congr 1
  rw [← k0OfProj_unitary_conj v hp₁]
  exact k0OfProj_eq_of_eq _ hp₂ hconj

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
/-- Existence of a unitary lift of `blockDiagUnitary u u⁻¹` along `Unitization.starMap π`. -/
lemma exists_unitary_lift_blockDiag_inv
    {π : A →⋆ₙₐ[ℂ] B} (hπ : Function.Surjective π)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))) :
    ∃ w : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)),
      mapMatrixUnitary (n + n) (Unitization.starMap π) w = blockDiagUnitary u u⁻¹ := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  have hsurj := surjective_matrixMapStarAlgHom_of_surjective (n + n)
    (surjective_starMap_of_surjective hπ)
  obtain ⟨w, _, hw⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective hsurj
    (blockDiagUnitary_inv_mem_pathCompOne u)
  exact ⟨w, hw⟩

/-- Index of a single unitary matrix $u \in \mathcal{U}(\mathrm{M}_n(B^{+1}))$ in $NK_0(I)$. -/
noncomputable def indexOfUnitary {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))) : NK0 I :=
  let h := exists_unitary_lift_blockDiag_inv hπ u
  indexOfLift hj hexact h.choose h.choose_spec

/-- `indexOfUnitary` can be computed using ANY unitary lift `w` of `blockDiagUnitary u u⁻¹`. -/
lemma indexOfUnitary_eq_of_lift {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} {u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))}
    (w : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    (hw : mapMatrixUnitary (n + n) (Unitization.starMap π) w = blockDiagUnitary u u⁻¹) :
    indexOfUnitary hj hπ hexact u = indexOfLift hj hexact w hw :=
  indexOfLift_indep hj hexact (exists_unitary_lift_blockDiag_inv hπ u).choose w
    (exists_unitary_lift_blockDiag_inv hπ u).choose_spec hw

/-- `indexOfUnitary 1 = 0`. -/
lemma indexOfUnitary_one {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (n : ℕ) :
    indexOfUnitary hj hπ hexact
      (1 : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))) = 0 := by
  have hw : mapMatrixUnitary (n + n) (Unitization.starMap π)
      (1 : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A))) =
      blockDiagUnitary (1 : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B)))
        (1 : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B)))⁻¹ := by
    rw [inv_one, blockDiagUnitary_one_one, map_one]
  rw [indexOfUnitary_eq_of_lift hj hπ hexact 1 hw]
  refine Subtype.ext ?_
  rw [indexOfLift_eq_of_proj hj hexact 1 hw (stdScalarProj (Unitization ℂ I) (n + n) n)
    (isStarProjection_stdScalarProj _ _ _) (by
      rw [map_stdScalarProj (Unitization.starMap j) (n + n) n]
      change _ = (1 : Matrix (Fin (n + n)) (Fin (n + n)) _) * _ * (1 : Matrix _ _ _)ᴴ
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one])]
  exact sub_self _

/-- Doubled index equivalence `e ⊕ e : Fin (m + m) ≃ Fin (n + n)` via explicit `Fin` bounds. -/
private def doubleEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : Fin (m + m) ≃ Fin (n + n) where
  toFun i :=
    if h : i.val < m then Fin.castAdd n (e ⟨i.val, h⟩)
    else Fin.natAdd n (e ⟨i.val - m, by omega⟩)
  invFun i :=
    if h : i.val < n then Fin.castAdd m (e.symm ⟨i.val, h⟩)
    else Fin.natAdd m (e.symm ⟨i.val - n, by omega⟩)
  left_inv i := by
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt]
      ext; simp
    · simp only [h, ↓reduceDIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right n _),
        Nat.add_sub_cancel_left]
      ext; simp; omega
  right_inv i := by
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt]
      ext; simp
    · simp only [h, ↓reduceDIte, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m _),
        Nat.add_sub_cancel_left]
      ext; simp; omega

private lemma doubleEquiv_symm_cast {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin n) :
    (doubleEquiv e).symm (Fin.castAdd n i) = Fin.castAdd m (e.symm i) := by
  change (if h : (Fin.castAdd n i).val < n then Fin.castAdd m (e.symm ⟨_, h⟩) else _) = _
  simp [Fin.is_lt]

private lemma doubleEquiv_symm_nat {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin n) :
    (doubleEquiv e).symm (Fin.natAdd n i) = Fin.natAdd m (e.symm i) := by
  change (if h : (Fin.natAdd n i).val < n then _ else Fin.natAdd m (e.symm ⟨_, _⟩)) = _
  simp

private lemma stdScalarProj_doubleEquiv (R : Type*) [Semiring R] {m n : ℕ} (e : Fin m ≃ Fin n) :
    (stdScalarProj R (m + m) m).submatrix (doubleEquiv e).symm (doubleEquiv e).symm =
      stdScalarProj R (n + n) n := by
  refine Matrix.ext fun a b ↦ ?_
  have hcond : ∀ c : Fin (n + n), ((doubleEquiv e).symm c).val < m ↔ c.val < n := fun c ↦ by
    change (if h : c.val < n then Fin.castAdd m (e.symm ⟨c.val, h⟩)
      else Fin.natAdd m (e.symm ⟨c.val - n, by omega⟩)).val < m ↔ c.val < n
    split_ifs with h
    · simp [h]
    · simp [h]
  simp only [Matrix.submatrix_apply, stdScalarProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hcond a]
  · have hsym : (doubleEquiv e).symm a ≠ (doubleEquiv e).symm b := fun h ↦
      hab ((doubleEquiv e).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

/-- Reindexing a unitary matrix along `e : Fin m ≃ Fin n` preserves `indexOfUnitary`. -/
lemma indexOfUnitary_reindex {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {m n : ℕ} (e : Fin m ≃ Fin n)
    (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ B))) :
    indexOfUnitary hj hπ hexact (reindexUnitary e u) = indexOfUnitary hj hπ hexact u := by
  obtain ⟨w, hw⟩ := exists_unitary_lift_blockDiag_inv hπ u
  let e2 := doubleEquiv e
  let w' := reindexUnitary e2 w
  have hw' : mapMatrixUnitary (n + n) (Unitization.starMap π) w' =
      blockDiagUnitary (reindexUnitary e u) (reindexUnitary e u)⁻¹ := by
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    have hEntry : (mapMatrixUnitary (n + n) (Unitization.starMap π) w').val a b =
        (blockDiagUnitary u u⁻¹).val (e2.symm a) (e2.symm b) :=
      congrFun (congrFun (congrArg Subtype.val hw) (e2.symm a)) (e2.symm b)
    rw [hEntry]
    refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b)
      (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b) a
    · simp only [e2, doubleEquiv_symm_cast, blockDiagUnitary_castAdd_castAdd,
        coe_reindexUnitary_apply]
    · simp only [e2, doubleEquiv_symm_cast, doubleEquiv_symm_nat, blockDiagUnitary_castAdd_natAdd]
    · simp only [e2, doubleEquiv_symm_cast, doubleEquiv_symm_nat, blockDiagUnitary_natAdd_castAdd]
    · simp only [e2, doubleEquiv_symm_nat, blockDiagUnitary_natAdd_natAdd]
      rw [← map_inv (reindexUnitary e) u, coe_reindexUnitary_apply]
  obtain ⟨p, hpj, hp, _⟩ := exists_index_proj_lift hj hexact u w hw
  have hp'_j : (p.submatrix e2.symm e2.symm).map (Unitization.starMap j) =
      CStarMatrix.ofMatrix.symm w'.val * stdScalarProj (Unitization ℂ A) (n + n) n *
        (CStarMatrix.ofMatrix.symm w'.val)ᴴ := by
    have hmap : (p.submatrix e2.symm e2.symm).map (Unitization.starMap j) =
        (p.map (Unitization.starMap j)).submatrix e2.symm e2.symm := rfl
    rw [hmap, hpj, ← stdScalarProj_doubleEquiv (Unitization ℂ A) e]
    exact (reindexUnitary_conj_submatrix e2 w (stdScalarProj (Unitization ℂ A) (m + m) m)).symm
  rw [indexOfUnitary_eq_of_lift hj hπ hexact w' hw',
    indexOfUnitary_eq_of_lift hj hπ hexact w hw]
  refine Subtype.ext ?_
  rw [indexOfLift_eq_of_proj hj hexact w' hw' (p.submatrix e2.symm e2.symm)
        (isStarProjection_submatrix_equiv e2.symm hp) hp'_j,
    indexOfLift_eq_of_proj hj hexact w hw p hp hpj,
    k0OfProj_submatrix_equiv e2.symm hp]
  congr 1
  rw [← k0OfProj_submatrix_equiv e2.symm
    (isStarProjection_stdScalarProj (Unitization ℂ I) (m + m) m)]
  exact (k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n)
    (stdScalarProj_doubleEquiv (Unitization ℂ I) e)).symm

private def interleaveTo (m n x : ℕ) : ℕ :=
  if x < m then x
  else if x < m + m then (m + n) + (x - m)
  else if x < m + m + n then m + (x - (m + m))
  else (m + n) + m + (x - (m + m + n))

private def interleaveInv (m n x : ℕ) : ℕ :=
  if x < m then x
  else if x < m + n then (m + m) + (x - m)
  else if x < (m + n) + m then m + (x - (m + n))
  else (m + m + n) + (x - ((m + n) + m))

/-- Explicit four-block permutation equiv `Fin ((m + m) + (n + n)) ≃ Fin ((m + n) + (m + n))`
interleaving `(u, u⁻¹, v, v⁻¹)` into `(u, v, u⁻¹, v⁻¹)`. -/
private def interleaveEquiv (m n : ℕ) : Fin ((m + m) + (n + n)) ≃ Fin ((m + n) + (m + n)) where
  toFun i := ⟨interleaveTo m n i.val, by dsimp only [interleaveTo]; split_ifs <;> omega⟩
  invFun i := ⟨interleaveInv m n i.val, by dsimp only [interleaveInv]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [interleaveTo, interleaveInv]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [interleaveTo, interleaveInv]; split_ifs <;> omega

private lemma interleaveEquiv_symm_cast_cast (m n : ℕ) (i : Fin m) :
    (interleaveEquiv m n).symm (Fin.castAdd (m + n) (Fin.castAdd n i)) =
      Fin.castAdd (n + n) (Fin.castAdd m i) := by
  apply Fin.ext
  change interleaveInv m n (Fin.castAdd (m + n) (Fin.castAdd n i)).val = _
  dsimp only [interleaveInv]; simp only [Fin.val_castAdd]; split_ifs <;> omega

private lemma interleaveEquiv_symm_cast_nat (m n : ℕ) (i : Fin n) :
    (interleaveEquiv m n).symm (Fin.castAdd (m + n) (Fin.natAdd m i)) =
      Fin.natAdd (m + m) (Fin.castAdd n i) := by
  apply Fin.ext
  change interleaveInv m n (Fin.castAdd (m + n) (Fin.natAdd m i)).val = _
  dsimp only [interleaveInv]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma interleaveEquiv_symm_nat_cast (m n : ℕ) (i : Fin m) :
    (interleaveEquiv m n).symm (Fin.natAdd (m + n) (Fin.castAdd n i)) =
      Fin.castAdd (n + n) (Fin.natAdd m i) := by
  apply Fin.ext
  change interleaveInv m n (Fin.natAdd (m + n) (Fin.castAdd n i)).val = _
  dsimp only [interleaveInv]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma interleaveEquiv_symm_nat_nat (m n : ℕ) (i : Fin n) :
    (interleaveEquiv m n).symm (Fin.natAdd (m + n) (Fin.natAdd m i)) =
      Fin.natAdd (m + m) (Fin.natAdd n i) := by
  apply Fin.ext
  change interleaveInv m n (Fin.natAdd (m + n) (Fin.natAdd m i)).val = _
  dsimp only [interleaveInv]; simp only [Fin.val_natAdd]; split_ifs <;> omega

private lemma stdScalarProj_interleave (R : Type*) [Semiring R] (m n : ℕ) :
    (Matrix.finBlockDiag (stdScalarProj R (m + m) m) (stdScalarProj R (n + n) n)).submatrix
        (interleaveEquiv m n).symm (interleaveEquiv m n).symm =
      stdScalarProj R ((m + n) + (m + n)) (m + n) := by
  have hval : ∀ a : Fin ((m + n) + (m + n)),
      (a.val < m + n) ↔
        ((interleaveEquiv m n).symm a).val < m ∨
          (m + m ≤ ((interleaveEquiv m n).symm a).val ∧
            ((interleaveEquiv m n).symm a).val < m + m + n) := fun a ↦ by
    change a.val < m + n ↔
      interleaveInv m n a.val < m ∨
        (m + m ≤ interleaveInv m n a.val ∧ interleaveInv m n a.val < m + m + n)
    dsimp only [interleaveInv]; split_ifs <;> omega
  have hdiag : ∀ r s : Fin ((m + m) + (n + n)),
      Matrix.finBlockDiag (stdScalarProj R (m + m) m) (stdScalarProj R (n + n) n) r s =
        if r = s then
          if r.val < m ∨ (m + m ≤ r.val ∧ r.val < m + m + n) then 1 else 0
        else 0 := fun r s ↦ by
    refine Fin.addCases (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s)
      (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s) r
    · simp only [Matrix.finBlockDiag_castAdd_castAdd, stdScalarProj_apply,
        Fin.val_castAdd, Fin.castAdd_inj]
      by_cases hrs : r' = s'
      · subst hrs; simp only [↓reduceIte]
        have hiff : (r'.val < m) ↔ (r'.val < m ∨ (m + m ≤ r'.val ∧ r'.val < m + m + n)) :=
          ⟨Or.inl, fun h ↦ h.elim id fun ⟨hge, _⟩ ↦ by omega⟩
        exact if_congr hiff rfl rfl
      · simp only [hrs, ↓reduceIte]
    · have hne : Fin.castAdd (n + n) r' ≠ Fin.natAdd (m + m) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
    · have hne : Fin.natAdd (m + m) r' ≠ Fin.castAdd (n + n) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
    · simp only [Matrix.finBlockDiag_natAdd_natAdd, stdScalarProj_apply,
        Fin.val_natAdd, Fin.natAdd_inj]
      by_cases hrs : r' = s'
      · subst hrs; simp only [↓reduceIte]
        have hiff : (r'.val < n) ↔
            (m + m + r'.val < m ∨ (m + m ≤ m + m + r'.val ∧ m + m + r'.val < m + m + n)) :=
          ⟨fun h ↦ Or.inr ⟨Nat.le_add_right _ _, by omega⟩,
            fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨_, hlt⟩ ↦ by omega⟩
        exact if_congr hiff rfl rfl
      · simp only [hrs, ↓reduceIte]
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, hdiag]
  simp only [stdScalarProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hval a]
  · have hsym : (interleaveEquiv m n).symm a ≠ (interleaveEquiv m n).symm b := fun h ↦
      hab ((interleaveEquiv m n).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

/-- Additivity of `indexOfUnitary` under block-diagonal direct sum. -/
lemma indexOfUnitary_blockDiag {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {m n : ℕ} (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ B)))
    (v : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))) :
    indexOfUnitary hj hπ hexact (blockDiagUnitary u v) =
      indexOfUnitary hj hπ hexact u + indexOfUnitary hj hπ hexact v := by
  obtain ⟨w₁, hw₁⟩ := exists_unitary_lift_blockDiag_inv hπ u
  obtain ⟨w₂, hw₂⟩ := exists_unitary_lift_blockDiag_inv hπ v
  let e := interleaveEquiv m n
  let w := reindexUnitary e (blockDiagUnitary w₁ w₂)
  have hw : mapMatrixUnitary ((m + n) + (m + n)) (Unitization.starMap π) w =
      blockDiagUnitary (blockDiagUnitary u v) (blockDiagUnitary u v)⁻¹ := by
    have hre : mapMatrixUnitary ((m + n) + (m + n)) (Unitization.starMap π) w =
        reindexUnitary e
          (blockDiagUnitary (blockDiagUnitary u u⁻¹) (blockDiagUnitary v v⁻¹)) := by
      have h1 : mapMatrixUnitary ((m + n) + (m + n)) (Unitization.starMap π) w =
          reindexUnitary e (mapMatrixUnitary ((m + m) + (n + n)) (Unitization.starMap π)
            (blockDiagUnitary w₁ w₂)) := Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl)
      rw [h1, mapMatrixUnitary_blockDiag, hw₁, hw₂]
    rw [hre, ← blockDiagUnitary_inv]
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    refine Fin.addCases (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b)
      (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b) a
    · refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b')
        (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b') a' <;>
        simp only [e, coe_reindexUnitary_apply, interleaveEquiv_symm_cast_cast,
          interleaveEquiv_symm_cast_nat, blockDiagUnitary_castAdd_castAdd,
          blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
          blockDiagUnitary_natAdd_natAdd]
    · refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b')
        (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b') a' <;>
        simp only [e, coe_reindexUnitary_apply, interleaveEquiv_symm_cast_cast,
          interleaveEquiv_symm_cast_nat, interleaveEquiv_symm_nat_cast,
          interleaveEquiv_symm_nat_nat, blockDiagUnitary_castAdd_castAdd,
          blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
          blockDiagUnitary_natAdd_natAdd]
    · refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b')
        (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b') a' <;>
        simp only [e, coe_reindexUnitary_apply, interleaveEquiv_symm_cast_cast,
          interleaveEquiv_symm_cast_nat, interleaveEquiv_symm_nat_cast,
          interleaveEquiv_symm_nat_nat, blockDiagUnitary_castAdd_castAdd,
          blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
          blockDiagUnitary_natAdd_natAdd]
    · refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b')
        (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) b') a' <;>
        simp only [e, coe_reindexUnitary_apply, interleaveEquiv_symm_nat_cast,
          interleaveEquiv_symm_nat_nat, blockDiagUnitary_castAdd_castAdd,
          blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
          blockDiagUnitary_natAdd_natAdd]
  obtain ⟨p₁, hp₁j, hp₁, _⟩ := exists_index_proj_lift hj hexact u w₁ hw₁
  obtain ⟨p₂, hp₂j, hp₂, _⟩ := exists_index_proj_lift hj hexact v w₂ hw₂
  let p := (Matrix.finBlockDiag p₁ p₂).submatrix e.symm e.symm
  have hp : IsStarProjection p :=
    isStarProjection_submatrix_equiv e.symm
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp₁ hp₂)
  have hpj : p.map (Unitization.starMap j) =
      CStarMatrix.ofMatrix.symm w.val *
        stdScalarProj (Unitization ℂ A) ((m + n) + (m + n)) (m + n) *
        (CStarMatrix.ofMatrix.symm w.val)ᴴ := by
    have hdiag : (Matrix.finBlockDiag p₁ p₂).map (Unitization.starMap j) =
        CStarMatrix.ofMatrix.symm (blockDiagUnitary w₁ w₂).val *
          Matrix.finBlockDiag (stdScalarProj (Unitization ℂ A) (m + m) m)
            (stdScalarProj (Unitization ℂ A) (n + n) n) *
          (CStarMatrix.ofMatrix.symm (blockDiagUnitary w₁ w₂).val)ᴴ := by
      rw [Matrix.map_finBlockDiag, hp₁j, hp₂j]
      change Matrix.finBlockDiag _ _ =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm w₁.val) (CStarMatrix.ofMatrix.symm w₂.val) *
          Matrix.finBlockDiag _ _ *
          (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm w₁.val)
            (CStarMatrix.ofMatrix.symm w₂.val))ᴴ
      rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul]
    have hmap : p.map (Unitization.starMap j) =
        ((Matrix.finBlockDiag p₁ p₂).map (Unitization.starMap j)).submatrix e.symm e.symm := rfl
    rw [hmap, hdiag, ← stdScalarProj_interleave (Unitization ℂ A) m n]
    exact (reindexUnitary_conj_submatrix e (blockDiagUnitary w₁ w₂) _).symm
  rw [indexOfUnitary_eq_of_lift hj hπ hexact w hw,
    indexOfUnitary_eq_of_lift hj hπ hexact w₁ hw₁,
    indexOfUnitary_eq_of_lift hj hπ hexact w₂ hw₂]
  refine Subtype.ext ?_
  change (indexOfLift hj hexact w hw).val =
    (indexOfLift hj hexact w₁ hw₁).val + (indexOfLift hj hexact w₂ hw₂).val
  rw [indexOfLift_eq_of_proj hj hexact w hw p hp hpj,
    indexOfLift_eq_of_proj hj hexact w₁ hw₁ p₁ hp₁ hp₁j,
    indexOfLift_eq_of_proj hj hexact w₂ hw₂ p₂ hp₂ hp₂j,
    k0OfProj_submatrix_equiv e.symm
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp₁ hp₂)]
  have hp_sum : StarProjection.k0OfProj (Matrix.finBlockDiag p₁ p₂)
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp₁ hp₂) =
      StarProjection.k0OfProj p₁ hp₁ + StarProjection.k0OfProj p₂ hp₂ := by
    change StarProjection.toOrderedK0
      (StarProjection.ProjectionMonoid.ofProj p₁ hp₁ +
        StarProjection.ProjectionMonoid.ofProj p₂ hp₂) = _
    rw [map_add]; rfl
  have hP_sum : StarProjection.k0OfProj
        (stdScalarProj (Unitization ℂ I) ((m + n) + (m + n)) (m + n))
        (isStarProjection_stdScalarProj _ _ _) =
      StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (m + m) m)
        (isStarProjection_stdScalarProj _ _ _) +
      StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (n + n) n)
        (isStarProjection_stdScalarProj _ _ _) := by
    rw [← k0OfProj_eq_of_eq
      (isStarProjection_submatrix_equiv e.symm
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_stdScalarProj (Unitization ℂ I) (m + m) m)
          (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n)))
      (isStarProjection_stdScalarProj _ _ _)
      (stdScalarProj_interleave (Unitization ℂ I) m n),
      k0OfProj_submatrix_equiv e.symm]
    change StarProjection.toOrderedK0
      (StarProjection.ProjectionMonoid.ofProj (stdScalarProj (Unitization ℂ I) (m + m) m)
          (isStarProjection_stdScalarProj (Unitization ℂ I) (m + m) m) +
        StarProjection.ProjectionMonoid.ofProj (stdScalarProj (Unitization ℂ I) (n + n) n)
          (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n)) = _
    rw [map_add]; rfl
  rw [hp_sum, hP_sum]
  abel

/-- Stabilization invariance: `indexOfUnitary (padOne h u) = indexOfUnitary u`. -/
lemma indexOfUnitary_padOne {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {m N : ℕ} (h : m ≤ N) (u : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ B))) :
    indexOfUnitary hj hπ hexact (padOne h u) = indexOfUnitary hj hπ hexact u := by
  have hpad : padOne h u = reindexUnitary (finCongr (Nat.add_sub_of_le h))
      (blockDiagUnitary u
        (1 : unitary (CStarMatrix (Fin (N - m)) (Fin (N - m)) (Unitization ℂ B)))) := rfl
  rw [hpad, indexOfUnitary_reindex, indexOfUnitary_blockDiag, indexOfUnitary_one, add_zero]

private lemma blockDiagUnitary_one_conj_stdScalarProj {R : Type*} [CStarAlgebra R] {n : ℕ}
    (z : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    CStarMatrix.ofMatrix.symm (blockDiagUnitary (1 : unitary (CStarMatrix (Fin n)
        (Fin n) R)) z).val *
        stdScalarProj R (n + n) n *
        (CStarMatrix.ofMatrix.symm
          (blockDiagUnitary (1 : unitary (CStarMatrix (Fin n) (Fin n) R)) z).val)ᴴ =
      stdScalarProj R (n + n) n := by
  rw [← stdScalarProj_add_finBlockDiag]
  change Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) R) _ *
      Matrix.finBlockDiag 1 0 *
      (Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) R) _)ᴴ = _
  rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]

private lemma conj_mul_blockDiagUnitary_one {R : Type*} [CStarAlgebra R] {n : ℕ}
    (a : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) R))
    (z : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    CStarMatrix.ofMatrix.symm (a * blockDiagUnitary 1 z).val * stdScalarProj R (n + n) n *
        (CStarMatrix.ofMatrix.symm (a * blockDiagUnitary 1 z).val)ᴴ =
      CStarMatrix.ofMatrix.symm a.val * stdScalarProj R (n + n) n *
        (CStarMatrix.ofMatrix.symm a.val)ᴴ := by
  have hfac : CStarMatrix.ofMatrix.symm (a * blockDiagUnitary 1 z).val =
      CStarMatrix.ofMatrix.symm a.val * CStarMatrix.ofMatrix.symm (blockDiagUnitary 1 z).val :=
    CStarMatrix.ofMatrix_symm_mul _ _
  rw [hfac, Matrix.conjTranspose_mul]
  calc
    CStarMatrix.ofMatrix.symm a.val * CStarMatrix.ofMatrix.symm (blockDiagUnitary 1 z).val *
        stdScalarProj R (n + n) n *
        ((CStarMatrix.ofMatrix.symm (blockDiagUnitary 1 z).val)ᴴ *
          (CStarMatrix.ofMatrix.symm a.val)ᴴ)
        = CStarMatrix.ofMatrix.symm a.val *
            (CStarMatrix.ofMatrix.symm (blockDiagUnitary 1 z).val * stdScalarProj R (n + n) n *
              (CStarMatrix.ofMatrix.symm (blockDiagUnitary 1 z).val)ᴴ) *
            (CStarMatrix.ofMatrix.symm a.val)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [blockDiagUnitary_one_conj_stdScalarProj]

/-- Homotopy invariance: if `u₂ * u₁⁻¹ ∈ pathComponentOne`, then
`indexOfUnitary u₁ = indexOfUnitary u₂`. -/
lemma indexOfUnitary_eq_of_mul_inv_mem_pathComponentOne
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} {u₁ u₂ : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))}
    (hmem : u₂ * u₁⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B)))) :
    indexOfUnitary hj hπ hexact u₁ = indexOfUnitary hj hπ hexact u₂ := by
  have hsurj := surjective_matrixMapStarAlgHom_of_surjective n
    (surjective_starMap_of_surjective hπ)
  obtain ⟨y, hy_mem, hy_map⟩ :=
    Unitary.exists_mem_pathComponentOne_map_eq_of_surjective hsurj hmem
  rcases hy_mem with ⟨η⟩
  obtain ⟨w₁, hw₁⟩ := exists_unitary_lift_blockDiag_inv hπ u₁
  let w₂ : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)) :=
    blockDiagUnitary y 1 * w₁ * blockDiagUnitary 1 y⁻¹
  have hw₂ : mapMatrixUnitary (n + n) (Unitization.starMap π) w₂ =
      blockDiagUnitary u₂ u₂⁻¹ := by
    change mapMatrixUnitary n (Unitization.starMap π) y = u₂ * u₁⁻¹ at hy_map
    dsimp only [w₂]
    rw [map_mul, map_mul, mapMatrixUnitary_blockDiag, mapMatrixUnitary_blockDiag,
      map_one, map_inv, hy_map, hw₁, ← blockDiagUnitary_mul, ← blockDiagUnitary_mul]
    congr 1 <;> group
  have hqt : ∀ t : unitInterval,
      ∃ p : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I),
        p.map (Unitization.starMap j) =
          CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val *
            stdScalarProj (Unitization ℂ A) (n + n) n *
            (CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val)ᴴ ∧
        IsStarProjection p := fun t ↦ by
    let wt := blockDiagUnitary (η t) 1 * w₁ * blockDiagUnitary 1 (η t)⁻¹
    let ut := mapMatrixUnitary n (Unitization.starMap π) (η t) * u₁
    have hwt : mapMatrixUnitary (n + n) (Unitization.starMap π) wt =
        blockDiagUnitary ut ut⁻¹ := by
      dsimp only [wt, ut]
      rw [map_mul, map_mul, mapMatrixUnitary_blockDiag, mapMatrixUnitary_blockDiag,
        map_one, map_inv, hw₁, ← blockDiagUnitary_mul, ← blockDiagUnitary_mul]
      congr 1
      · rw [mul_one]
      · rw [one_mul, mul_inv_rev]
    obtain ⟨p, hpj, hp, _⟩ := exists_index_proj_lift hj hexact ut wt hwt
    exact ⟨p, hpj.trans (conj_mul_blockDiagUnitary_one _ _), hp⟩
  choose p hpj hp using hqt
  have hp_cont : ∀ a b : Fin (n + n), Continuous fun t ↦ p t a b := fun a b ↦ by
    have hj_isom : Isometry (Unitization.starMap j) :=
      NonUnitalStarAlgHom.isometry (Unitization.starMap j).toNonUnitalStarAlgHom
        (Unitization.starMap_injective hj)
    have hη_cont : Continuous fun t ↦
        CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val :=
      continuous_pi fun r ↦ continuous_pi fun s ↦ by
        refine Fin.addCases (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) s)
          (fun i ↦ Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) s) r
        · have hfn : (fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val
              (Fin.castAdd n i) (Fin.castAdd n k)) = fun t ↦ (η t).val i k :=
            funext fun t ↦ blockDiagUnitary_castAdd_castAdd (η t) 1 i k
          rw [hfn]
          exact (continuous_apply k).comp ((continuous_apply i).comp
            (CStarMatrix.ofMatrixL.symm.continuous.comp
              (continuous_subtypeVal.comp η.continuous)))
        · have hfn : (fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val
              (Fin.castAdd n i) (Fin.natAdd n k)) = fun _ ↦ 0 :=
            funext fun t ↦ blockDiagUnitary_castAdd_natAdd (η t) 1 i k
          rw [hfn]; exact continuous_const
        · have hfn : (fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val
              (Fin.natAdd n i) (Fin.castAdd n k)) = fun _ ↦ 0 :=
            funext fun t ↦ blockDiagUnitary_natAdd_castAdd (η t) 1 i k
          rw [hfn]; exact continuous_const
        · have hfn : (fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val
              (Fin.natAdd n i) (Fin.natAdd n k)) =
              fun _ ↦ (1 : CStarMatrix (Fin n) (Fin n) (Unitization ℂ A)) i k :=
            funext fun t ↦ blockDiagUnitary_natAdd_natAdd (η t) 1 i k
          rw [hfn]; exact continuous_const
    have h1 : Continuous fun t ↦
        CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val := by
      have heq : (fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val) =
          fun t ↦ CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1).val *
            CStarMatrix.ofMatrix.symm w₁.val := funext fun t ↦
        CStarMatrix.ofMatrix_symm_mul _ _
      rw [heq]; exact hη_cont.mul continuous_const
    have hmul_cont : Continuous fun t ↦
        CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val *
          stdScalarProj (Unitization ℂ A) (n + n) n *
          (CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val)ᴴ :=
      (h1.mul continuous_const).mul
        (continuous_pi fun r ↦ continuous_pi fun s ↦
          continuous_star.comp ((continuous_apply r).comp ((continuous_apply s).comp h1)))
    have hq_cont : Continuous fun t ↦ (p t).map (Unitization.starMap j) a b := by
      have hfn : (fun t ↦ (p t).map (Unitization.starMap j) a b) = fun t ↦
          (CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val *
            stdScalarProj (Unitization ℂ A) (n + n) n *
            (CStarMatrix.ofMatrix.symm (blockDiagUnitary (η t) 1 * w₁).val)ᴴ) a b :=
        funext fun t ↦ congrFun (congrFun (hpj t) a) b
      rw [hfn]
      exact (continuous_apply b).comp ((continuous_apply a).comp hmul_cont)
    rw [Metric.continuous_iff] at hq_cont ⊢
    intro t ε hε
    obtain ⟨δ, hδ, h⟩ := hq_cont t ε hε
    exact ⟨δ, hδ, fun s hs ↦ by rw [← hj_isom.dist_eq]; exact h s hs⟩
  have hpath := k0OfProj_eq_of_proj_path p hp hp_cont
  have hp0j : (p 0).map (Unitization.starMap j) =
      CStarMatrix.ofMatrix.symm w₁.val * stdScalarProj (Unitization ℂ A) (n + n) n *
        (CStarMatrix.ofMatrix.symm w₁.val)ᴴ := by
    rw [hpj 0, η.source, blockDiagUnitary_one_one, one_mul]
  have hp1j : (p 1).map (Unitization.starMap j) =
      CStarMatrix.ofMatrix.symm w₂.val * stdScalarProj (Unitization ℂ A) (n + n) n *
        (CStarMatrix.ofMatrix.symm w₂.val)ᴴ := by
    rw [hpj 1, η.target]
    exact (conj_mul_blockDiagUnitary_one (blockDiagUnitary y 1 * w₁) y⁻¹).symm
  rw [indexOfUnitary_eq_of_lift hj hπ hexact w₁ hw₁,
    indexOfUnitary_eq_of_lift hj hπ hexact w₂ hw₂]
  refine Subtype.ext ?_
  rw [indexOfLift_eq_of_proj hj hexact w₁ hw₁ (p 0) (hp 0) hp0j,
    indexOfLift_eq_of_proj hj hexact w₂ hw₂ (p 1) (hp 1) hp1j, hpath]

/-- The **connecting index homomorphism** $\delta : NK_1(B) \to_+ NK_0(I)$ associated to a short
exact sequence $0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$. -/
noncomputable def indexHom {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) :
    NK1 B →+ NK0 I where
  toFun := Quotient.lift (fun U : MatrixUnitary (Unitization ℂ B) ↦
      indexOfUnitary hj hπ hexact U.val) (fun U V hUV ↦ by
    rcases hUV with ⟨N, hm, hn, hmem⟩
    rw [← indexOfUnitary_padOne hj hπ hexact hm U.val,
      ← indexOfUnitary_padOne hj hπ hexact hn V.val]
    exact (indexOfUnitary_eq_of_mul_inv_mem_pathComponentOne hj hπ hexact hmem).symm)
  map_zero' := indexOfUnitary_one hj hπ hexact 0
  map_add' x y := by
    refine K1Group.ind (fun {m} u ↦ K1Group.ind (fun {n} v ↦ ?_) y) x
    rw [← k1OfUnitary_blockDiag]
    exact indexOfUnitary_blockDiag hj hπ hexact u v

/-- Evaluating the connecting index homomorphism `indexHom` on a unitary generator
`k1OfUnitary u` yields `indexOfUnitary u`. -/
@[simp]
lemma indexHom_k1OfUnitary {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {n : ℕ} (u : unitary (CStarMatrix (Fin n) (Fin n) (Unitization ℂ B))) :
    indexHom hj hπ hexact (k1OfUnitary u) = indexOfUnitary hj hπ hexact u := rfl

/-- **Naturality of the connecting index homomorphism** for a morphism of short exact sequences. -/
theorem indexHom_natural {I₂ A₂ B₂ : Type*}
    [NonUnitalCStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    [NonUnitalCStarAlgebra A₂] [PartialOrder A₂] [StarOrderedRing A₂]
    [NonUnitalCStarAlgebra B₂] [PartialOrder B₂] [StarOrderedRing B₂]
    {j₁ : I →⋆ₙₐ[ℂ] A} {π₁ : A →⋆ₙₐ[ℂ] B}
    (hj₁ : Function.Injective j₁) (hπ₁ : Function.Surjective π₁)
    (hex₁ : ∀ a : A, π₁ a = 0 ↔ ∃ x : I, j₁ x = a)
    {j₂ : I₂ →⋆ₙₐ[ℂ] A₂} {π₂ : A₂ →⋆ₙₐ[ℂ] B₂}
    (hj₂ : Function.Injective j₂) (hπ₂ : Function.Surjective π₂)
    (hex₂ : ∀ a : A₂, π₂ a = 0 ↔ ∃ x : I₂, j₂ x = a)
    {fI : I →⋆ₙₐ[ℂ] I₂} {fA : A →⋆ₙₐ[ℂ] A₂} {fB : B →⋆ₙₐ[ℂ] B₂}
    (hcomm₁ : fA.comp j₁ = j₂.comp fI) (hcomm₂ : fB.comp π₁ = π₂.comp fA) :
    (NK0.map fI).comp (indexHom hj₁ hπ₁ hex₁) =
      (indexHom hj₂ hπ₂ hex₂).comp (NK1.map fB) := by
  refine AddMonoidHom.ext (K1Group.ind fun {n} u ↦ ?_)
  change NK0.map fI (indexOfUnitary hj₁ hπ₁ hex₁ u) =
    indexOfUnitary hj₂ hπ₂ hex₂ (mapMatrixUnitary n (Unitization.starMap fB) u)
  obtain ⟨w₁, hw₁⟩ := exists_unitary_lift_blockDiag_inv hπ₁ u
  let w₂ := mapMatrixUnitary (n + n) (Unitization.starMap fA) w₁
  have hw₂ : mapMatrixUnitary (n + n) (Unitization.starMap π₂) w₂ =
      blockDiagUnitary (mapMatrixUnitary n (Unitization.starMap fB) u)
        (mapMatrixUnitary n (Unitization.starMap fB) u)⁻¹ := by
    have hstar : (Unitization.starMap π₂).comp (Unitization.starMap fA) =
        (Unitization.starMap fB).comp (Unitization.starMap π₁) := by
      rw [← Unitization.starMap_comp, ← Unitization.starMap_comp, hcomm₂]
    have hcomp : mapMatrixUnitary (n + n) (Unitization.starMap π₂) w₂ =
        mapMatrixUnitary (n + n) (Unitization.starMap fB)
          (mapMatrixUnitary (n + n) (Unitization.starMap π₁) w₁) :=
      Subtype.ext (CStarMatrix.ext fun a b ↦ DFunLike.congr_fun hstar (w₁.val a b))
    rw [hcomp, hw₁, mapMatrixUnitary_blockDiag, map_inv]
  obtain ⟨p₁, hp₁j, hp₁, _⟩ := exists_index_proj_lift hj₁ hex₁ u w₁ hw₁
  let p₂ := p₁.map (Unitization.starMap fI)
  have hp₂ : IsStarProjection p₂ :=
    StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap fI) hp₁
  have hp₂j : p₂.map (Unitization.starMap j₂) =
      CStarMatrix.ofMatrix.symm w₂.val * stdScalarProj (Unitization ℂ A₂) (n + n) n *
        (CStarMatrix.ofMatrix.symm w₂.val)ᴴ := by
    have hstar : (Unitization.starMap j₂).comp (Unitization.starMap fI) =
        (Unitization.starMap fA).comp (Unitization.starMap j₁) := by
      rw [← Unitization.starMap_comp, ← Unitization.starMap_comp, hcomm₁]
    have h1 : p₂.map (Unitization.starMap j₂) =
        (p₁.map (Unitization.starMap j₁)).map (Unitization.starMap fA) := by
      dsimp only [p₂]
      rw [Matrix.map_map, Matrix.map_map]
      refine Matrix.ext fun a b ↦ ?_
      exact DFunLike.congr_fun hstar (p₁ a b)
    rw [h1, hp₁j, Matrix.map_mul, Matrix.map_mul,
      Matrix.conjTranspose_map (Unitization.starMap fA) (map_star _),
      map_stdScalarProj (Unitization.starMap fA) (n + n) n]
    rfl
  rw [indexOfUnitary_eq_of_lift hj₁ hπ₁ hex₁ w₁ hw₁,
    indexOfUnitary_eq_of_lift hj₂ hπ₂ hex₂ w₂ hw₂]
  refine Subtype.ext ?_
  change StarProjection.OrderedK0.map (Unitization.starMap fI)
      (indexOfLift hj₁ hex₁ w₁ hw₁).val =
    (indexOfLift hj₂ hex₂ w₂ hw₂).val
  rw [indexOfLift_eq_of_proj hj₁ hex₁ w₁ hw₁ p₁ hp₁ hp₁j,
    indexOfLift_eq_of_proj hj₂ hex₂ w₂ hw₂ p₂ hp₂ hp₂j,
    map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
  congr 1
  exact k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj (Unitization ℂ I₂) (n + n) n)
    (map_stdScalarProj (Unitization.starMap fI) (n + n) n)

end IndexMap

end CStarAlgebra
