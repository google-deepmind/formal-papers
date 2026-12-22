module

public import PaperLib.Analysis.OperatorAlgebraClassification.UnitizedKTheory
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Split Exactness, Half-Exactness, and Orthogonal Additivity of Non-Unital $K$-Theory

Establishes lifting lemmas for unitizations of short exact sequences
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$, split exactness of `NK0` and `NK1`,
product decompositions `NK0.prodEquiv` and `NK1.prodEquiv`, additivity on orthogonal
$*$-homomorphisms, and half-exactness of `NK0` and `NK1`.

## Main declarations

* Unitization and matrix lifting helpers: `mem_range_starMap_iff`,
  `surjective_starMap_of_surjective`, `surjective_matrixMapStarAlgHom_of_surjective`,
  `exists_matrix_lift_of_starMap_eq_scalar`, `exists_unitary_lift_of_starMap_eq_one`,
  `isometry_mapMatrixUnitary_starMap`, `blockDiagUnitary_inv_mem_pathCompOne`.
* Split exactness and product decompositions: `nk0_split_exact`, `nk1_split_exact`,
  `NK0.prodEquiv`, `NK1.prodEquiv`.
* Orthogonal additivity and half-exactness: `NK0.map_orthogonalAddHom`,
  `NK1.map_orthogonalAddHom`, `nk0_half_exact`, `nk1_half_exact`.
-/

public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section Lifting

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Characterization of the image of `Unitization.starMap j` inside `Unitization ℂ A` when
$\ker \pi = \mathrm{range}\, j$. -/
lemma mem_range_starMap_iff {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (y : Unitization ℂ A) :
    (∃ z : Unitization ℂ I, Unitization.starMap j z = y) ↔
      Unitization.starMap π y = Unitization.inl y.fst := by
  constructor
  · rintro ⟨z, rfl⟩
    ext
    · simp [Unitization.algebraMap_eq_inl]
    · simp only [Unitization.starMap_apply, Unitization.snd_add,
        Unitization.algebraMap_eq_inl, Unitization.snd_inl, zero_add, Unitization.snd_inr]
      exact (hexact (j z.snd)).mpr ⟨z.snd, rfl⟩
  · intro h
    have h0 : π y.snd = 0 := by
      have hs := congrArg (fun z : Unitization ℂ B ↦ z.snd) h
      simpa [Unitization.starMap_apply, Unitization.algebraMap_eq_inl] using hs
    obtain ⟨x, hx⟩ := (hexact y.snd).mp h0
    refine ⟨Unitization.inl y.fst + Unitization.inr x, ?_⟩
    ext
    · simp [Unitization.algebraMap_eq_inl]
    · simp [Unitization.starMap_apply, Unitization.algebraMap_eq_inl, hx]

/-- Surjectivity of `Unitization.starMap π` when `π` is surjective. -/
lemma surjective_starMap_of_surjective {π : A →⋆ₙₐ[ℂ] B} (hπ : Function.Surjective π) :
    Function.Surjective (Unitization.starMap π) :=
  Unitization.starMap_surjective hπ

/-- Surjectivity of `matrixMapStarAlgHom N φ` for any surjective unital $*$-homomorphism
`φ : R →⋆ₐ[ℂ] S`. -/
lemma surjective_matrixMapStarAlgHom_of_surjective {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (N : ℕ) {φ : R →⋆ₐ[ℂ] S} (hφ : Function.Surjective φ) :
    Function.Surjective (matrixMapStarAlgHom N φ) := fun M ↦ by
  have hex : ∀ i k : Fin N, ∃ r : R, φ r = (CStarMatrix.ofMatrix.symm M) i k :=
    fun i k ↦ hφ _
  choose f hf using hex
  refine ⟨CStarMatrix.ofMatrix (Matrix.of f), ?_⟩
  exact CStarMatrix.ext fun i k ↦ hf i k

/-- Matrix lifting via `mem_range_starMap_iff`: when $\ker \pi = \mathrm{range}\, j$, a matrix
over `Unitization ℂ A` whose image under `Unitization.starMap π` equals its embedded scalar part
lifts to `Unitization ℂ I`. -/
lemma exists_matrix_lift_of_starMap_eq_scalar {j : I →⋆ₙₐ[ℂ] A}
    {π : A →⋆ₙₐ[ℂ] B}
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (Unitization ℂ A))
    (hM : M.map (Unitization.starMap π) =
      (M.map (unitizationFstHom A)).map (unitizationInlHom B)) :
    ∃ N : Matrix (Fin n) (Fin n) (Unitization ℂ I),
      N.map (Unitization.starMap j) = M := by
  have hex : ∀ i k : Fin n, ∃ z : Unitization ℂ I, Unitization.starMap j z = M i k :=
    fun i k ↦
    (mem_range_starMap_iff hexact (M i k)).mpr (by
      have h := congrFun (congrFun hM i) k
      simpa using h)
  choose f hf using hex
  exact ⟨Matrix.of f, Matrix.ext fun i k ↦ hf i k⟩

/-- Lift a matrix unitary over `Unitization ℂ A` whose image under `Unitization.starMap π` is `1`
to a matrix unitary over `Unitization ℂ I`, assuming `j` is injective and
$\ker \pi = \mathrm{range}\, j$. -/
@[nolint unusedArguments]
lemma exists_unitary_lift_of_starMap_eq_one
    [PartialOrder I] [StarOrderedRing I]
    [PartialOrder A] [StarOrderedRing A]
    [PartialOrder B] [StarOrderedRing B]
    {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    {N : ℕ} (w : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)))
    (hw : mapMatrixUnitary N (Unitization.starMap π) w = 1) :
    ∃ v : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)),
      mapMatrixUnitary N (Unitization.starMap j) v = w := by
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  let wMat := CStarMatrix.ofMatrix.symm w.val
  have hwπ : wMat.map (Unitization.starMap π) = 1 := by
    refine Matrix.ext fun a b ↦ ?_
    exact congrFun (congrFun (congrArg (fun x ↦ CStarMatrix.ofMatrix.symm x.val) hw) a) b
  have hwfst : (wMat.map (unitizationFstHom A)).map (unitizationInlHom B) = 1 := by
    have h1 : (wMat.map (Unitization.starMap π)).map (unitizationFstHom B) =
        wMat.map (unitizationFstHom A) := by
      rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
    rw [← h1, hwπ, Matrix.map_one (unitizationFstHom B) (map_zero _) (map_one _),
      Matrix.map_one (unitizationInlHom B) (map_zero _) (map_one _)]
  obtain ⟨vMat, hvMat⟩ := exists_matrix_lift_of_starMap_eq_scalar hexact wMat
    (hwπ.trans hwfst.symm)
  have hwl : wMatᴴ * wMat = 1 := by
    change CStarMatrix.ofMatrix.symm (star w.val * w.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self w)
  have hwr : wMat * wMatᴴ = 1 := by
    change CStarMatrix.ofMatrix.symm (w.val * star w.val) = CStarMatrix.ofMatrix.symm 1
    exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self w)
  have hvl : vMatᴴ * vMat = 1 := by
    apply Matrix.map_injective hjU
    dsimp only
    rw [Matrix.map_mul, Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hvMat,
      Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _)]
    exact hwl
  have hvr : vMat * vMatᴴ = 1 := by
    apply Matrix.map_injective hjU
    dsimp only
    rw [Matrix.map_mul, Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hvMat,
      Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _)]
    exact hwr
  refine ⟨⟨CStarMatrix.ofMatrix vMat,
    ⟨by apply CStarMatrix.ofMatrix.symm.injective
        change vMatᴴ * vMat = 1; exact hvl,
     by apply CStarMatrix.ofMatrix.symm.injective
        change vMat * vMatᴴ = 1; exact hvr⟩⟩, ?_⟩
  apply Subtype.ext; apply CStarMatrix.ofMatrix.symm.injective
  exact hvMat

/-- `mapMatrixUnitary N (Unitization.starMap j)` is an isometry whenever `j` is injective. -/
@[nolint unusedArguments]
lemma isometry_mapMatrixUnitary_starMap
    [PartialOrder I] [StarOrderedRing I]
    [PartialOrder A] [StarOrderedRing A]
    {j : I →⋆ₙₐ[ℂ] A} (hj : Function.Injective j) (N : ℕ) :
    Isometry (mapMatrixUnitary N (Unitization.starMap j)) := by
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hM_inj : Function.Injective (matrixMapStarAlgHom N (Unitization.starMap j)) := by
    intro X Y hXY
    exact CStarMatrix.ext fun a b ↦
      hjU (congrFun (congrFun (congrArg CStarMatrix.ofMatrix.symm hXY) a) b)
  have hM_iso : Isometry (matrixMapStarAlgHom N (Unitization.starMap j)) :=
    NonUnitalStarAlgHom.isometry
      (matrixMapStarAlgHom N (Unitization.starMap j)).toNonUnitalStarAlgHom hM_inj
  intro u₁ u₂
  exact hM_iso u₁.val u₂.val

end Lifting

section SplitAndHalfExact

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma k0OfProj_finBlockDiag_one_zero {R : Type*} [Ring R] [StarRing R]
    {n k : ℕ} (p : Matrix (Fin n) (Fin n) R) (hp : IsStarProjection p) :
    StarProjection.k0OfProj
        (Matrix.finBlockDiag (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) R))
          (0 : Matrix (Fin (n + k)) (Fin (n + k)) R))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)) (.zero _)) =
      StarProjection.k0OfProj p hp +
        StarProjection.k0OfProj (1 : Matrix (Fin k) (Fin k) R) (.one _) := by
  change StarProjection.toOrderedK0
      ((StarProjection.ProjectionMonoid.ofProj p hp +
        StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) R) (.one _)) +
        StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin (n + k)) (Fin (n + k)) R)
          (.zero _)) = _
  simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]

omit [PartialOrder I] [StarOrderedRing I] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] in
/-- **Split exactness of $NK_0$** for a split short exact sequence
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$ with splitting $s : B \to^{\star} A$. -/
theorem nk0_split_exact {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    {s : B →⋆ₙₐ[ℂ] A}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    (hsplit : π.comp s = NonUnitalStarAlgHom.id ℂ B) :
    Function.Injective (NK0.map j) ∧
      Function.Surjective (NK0.map π) ∧
      (∀ g : NK0 A, NK0.map π g = 0 ↔ ∃ x : NK0 I, NK0.map j x = g) := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hπs : (Unitization.starMap π).comp (Unitization.starMap s) =
      StarAlgHom.id ℂ (Unitization ℂ B) := by
    rw [← Unitization.starMap_comp, hsplit, Unitization.starMap_id]
  have hsurj : Function.Surjective (NK0.map π) := fun y ↦ by
    refine ⟨NK0.map s y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp, hsplit, NK0.map_id, AddMonoidHom.id_apply]
  have hinj : Function.Injective (NK0.map j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, p, hp, hp_fst, hx_eq⟩ := exists_normalized_nk0 x
    have hxA : StarProjection.k0OfProj (p.map (Unitization.starMap j))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
      have h0 : StarProjection.OrderedK0.map (Unitization.starMap j) x.val = 0 :=
        congrArg Subtype.val hx
      rw [hx_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at h0
      have h2 := k0OfProj_eq_of_eq
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap j)
          (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n))
        (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n)
        (map_stdScalarProj (Unitization.starMap j) (n + n) n)
      rw [h2] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨k, u, hu⟩ := exists_unitary_stabilized_of_k0OfProj_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp)
      (isStarProjection_stdScalarProj _ _ _) hxA
    let P_I := Matrix.finBlockDiag
      (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ I))
    let Q_I := Matrix.finBlockDiag
      (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ I) (n + n) n)
        (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ I))
    have hP_map : P_I.map (Unitization.starMap j) =
        Matrix.finBlockDiag (Matrix.finBlockDiag (p.map (Unitization.starMap j)) 1) 0 := by
      simp only [P_I, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap j) (map_zero _),
        Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _)]
    have hQ_map : Q_I.map (Unitization.starMap j) =
        Matrix.finBlockDiag (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ A) (n + n) n) 1)
          0 := by
      simp only [Q_I, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap j) (map_zero _),
        Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _), map_stdScalarProj]
    let uMat := CStarMatrix.ofMatrix.symm u.val
    let suMat := (uMat.map (Unitization.starMap π)).map (Unitization.starMap s)
    let vMat := suMatᴴ * uMat
    have hπ_PQ : (P_I.map (Unitization.starMap j)).map (Unitization.starMap π) =
        (Q_I.map (Unitization.starMap j)).map (Unitization.starMap π) := by
      have hπj : ∀ z : Unitization ℂ I,
          Unitization.starMap π (Unitization.starMap j z) =
            unitizationInlHom B (unitizationFstHom I z) := fun z ↦ by
        simpa [Unitization.algebraMap_eq_inl] using
          (mem_range_starMap_iff hexact (Unitization.starMap j z)).mp ⟨z, rfl⟩
      have heq : P_I.map (unitizationFstHom I) = Q_I.map (unitizationFstHom I) := by
        simp only [P_I, Q_I, Matrix.map_finBlockDiag,
          Matrix.map_zero (unitizationFstHom I) (map_zero _),
          Matrix.map_one (unitizationFstHom I) (map_zero _) (map_one _),
          hp_fst, map_stdScalarProj]
      refine Matrix.ext fun a b ↦ ?_
      change Unitization.starMap π (Unitization.starMap j (P_I a b)) =
        Unitization.starMap π (Unitization.starMap j (Q_I a b))
      rw [hπj, hπj]
      exact congrArg (unitizationInlHom B) (congrFun (congrFun heq a) b)
    have hu_mat_l : uMatᴴ * uMat = 1 := by
      change CStarMatrix.ofMatrix.symm (star u.val * u.val) = CStarMatrix.ofMatrix.symm 1
      exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
    have hu_mat_r : uMat * uMatᴴ = 1 := by
      change CStarMatrix.ofMatrix.symm (u.val * star u.val) = CStarMatrix.ofMatrix.symm 1
      exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self u)
    have hsu_star :
        suMatᴴ = (uMatᴴ.map (Unitization.starMap π)).map (Unitization.starMap s) := by
      dsimp [suMat]
      rw [← Matrix.conjTranspose_map (Unitization.starMap s) (map_star _),
        ← Matrix.conjTranspose_map (Unitization.starMap π) (map_star _)]
    have hsu_l : suMatᴴ * suMat = 1 := by
      rw [hsu_star]; dsimp [suMat]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hu_mat_l,
        Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _),
        Matrix.map_one (Unitization.starMap s) (map_zero _) (map_one _)]
    have hsu_r : suMat * suMatᴴ = 1 := by
      rw [hsu_star]; dsimp [suMat]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hu_mat_r,
        Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _),
        Matrix.map_one (Unitization.starMap s) (map_zero _) (map_one _)]
    have hQ_fix : suMatᴴ * Q_I.map (Unitization.starMap j) * suMat =
        Q_I.map (Unitization.starMap j) := by
      have hQ_sπ : ((Q_I.map (Unitization.starMap j)).map (Unitization.starMap π)).map
          (Unitization.starMap s) = Q_I.map (Unitization.starMap j) := by
        rw [hQ_map]
        simp only [Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap π) (map_zero _),
          Matrix.map_zero (Unitization.starMap s) (map_zero _),
          Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _),
          Matrix.map_one (Unitization.starMap s) (map_zero _) (map_one _),
          map_stdScalarProj]
      have hπ_hu : uMat.map (Unitization.starMap π) *
          (Q_I.map (Unitization.starMap j)).map (Unitization.starMap π) *
          (uMat.map (Unitization.starMap π))ᴴ =
          (Q_I.map (Unitization.starMap j)).map (Unitization.starMap π) := by
        nth_rw 1 [← hπ_PQ]
        rw [← Matrix.conjTranspose_map (Unitization.starMap π) (map_star _),
          ← Matrix.map_mul, ← Matrix.map_mul, hP_map, hu, ← hQ_map]
      have hs_hu : suMat * Q_I.map (Unitization.starMap j) * suMatᴴ =
          Q_I.map (Unitization.starMap j) := by
        have h := congrArg (Matrix.map · (Unitization.starMap s)) hπ_hu
        rw [Matrix.map_mul, Matrix.map_mul,
          Matrix.conjTranspose_map (Unitization.starMap s) (map_star _), hQ_sπ] at h
        exact h
      calc suMatᴴ * Q_I.map (Unitization.starMap j) * suMat
          = suMatᴴ * (suMat * Q_I.map (Unitization.starMap j) * suMatᴴ) * suMat := by rw [hs_hu]
        _ = (suMatᴴ * suMat) * Q_I.map (Unitization.starMap j) * (suMatᴴ * suMat) := by
            simp [Matrix.mul_assoc]
        _ = Q_I.map (Unitization.starMap j) := by rw [hsu_l, one_mul, mul_one]
    have hv_conj : vMat * P_I.map (Unitization.starMap j) * vMatᴴ =
        Q_I.map (Unitization.starMap j) := by
      dsimp [vMat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc suMatᴴ * uMat * P_I.map (Unitization.starMap j) * (uMatᴴ * suMat)
          = suMatᴴ * (uMat * P_I.map (Unitization.starMap j) * uMatᴴ) * suMat := by
            simp [Matrix.mul_assoc]
        _ = suMatᴴ * Q_I.map (Unitization.starMap j) * suMat := by rw [hP_map, hu, ← hQ_map]
        _ = Q_I.map (Unitization.starMap j) := hQ_fix
    have hv_π : vMat.map (Unitization.starMap π) = 1 := by
      dsimp [vMat]
      rw [Matrix.map_mul, hsu_star, Matrix.map_map]
      have hcomp : (Unitization.starMap π : Unitization ℂ A → Unitization ℂ B) ∘
          (Unitization.starMap s) = id := funext fun z ↦ DFunLike.congr_fun hπs z
      rw [hcomp, Matrix.map_id, ← Matrix.map_mul, hu_mat_l]
      exact Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _)
    have hv_fst : (vMat.map (unitizationFstHom A)).map (unitizationInlHom B) = 1 := by
      have h1 : (vMat.map (Unitization.starMap π)).map (unitizationFstHom B) =
          vMat.map (unitizationFstHom A) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      rw [← h1, hv_π, Matrix.map_one (unitizationFstHom B) (map_zero _) (map_one _),
        Matrix.map_one (unitizationInlHom B) (map_zero _) (map_one _)]
    obtain ⟨w, hw⟩ := exists_matrix_lift_of_starMap_eq_scalar hexact vMat
      (hv_π.trans hv_fst.symm)
    have hwl : wᴴ * w = 1 := by
      apply Matrix.map_injective hjU
      dsimp only
      rw [Matrix.map_mul, Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hw,
        Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _)]
      dsimp [vMat]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc suMat, hsu_r, one_mul, hu_mat_l]
    have hw_conj : w * P_I * wᴴ = Q_I := by
      apply Matrix.map_injective hjU
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul,
        Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hw, hv_conj]
    have hP_proj : IsStarProjection P_I :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)) (.zero _)
    have hQ_proj : IsStarProjection Q_I :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)
    have hPI_star : P_Iᴴ = P_I := by
      rw [← Matrix.star_eq_conjTranspose]; exact hP_proj.isSelfAdjoint.star_eq
    have hPQ_mvn : StarProjection.MurrayVonNeumannEquiv P_I Q_I := by
      refine ⟨w * P_I, ?_, ?_⟩
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPI_star,
          Matrix.mul_assoc, ← Matrix.mul_assoc wᴴ, hwl, one_mul, hP_proj.isIdempotentElem.eq]
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPI_star,
          ← Matrix.mul_assoc, Matrix.mul_assoc w P_I P_I, hP_proj.isIdempotentElem.eq, hw_conj]
    have hPQ_k0 : StarProjection.k0OfProj P_I hP_proj = StarProjection.k0OfProj Q_I hQ_proj :=
      StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv hPQ_mvn
    rw [k0OfProj_finBlockDiag_one_zero p hp,
      k0OfProj_finBlockDiag_one_zero _ (isStarProjection_stdScalarProj _ _ _)] at hPQ_k0
    exact Subtype.ext (by rw [hx_eq, add_right_cancel hPQ_k0, sub_self]; rfl)
  refine ⟨hinj, hsurj, fun g ↦ ⟨fun hπg ↦ ?_, ?_⟩⟩
  · obtain ⟨n, p, hp, hp_fst, hg_eq⟩ := exists_normalized_nk0 g
    have hπp : StarProjection.k0OfProj (p.map (Unitization.starMap π))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ B) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
      have h0 : StarProjection.OrderedK0.map (Unitization.starMap π) g.val = 0 :=
        congrArg Subtype.val hπg
      rw [hg_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at h0
      have h2 := k0OfProj_eq_of_eq
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap π)
          (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n))
        (isStarProjection_stdScalarProj (Unitization ℂ B) (n + n) n)
        (map_stdScalarProj (Unitization.starMap π) (n + n) n)
      rw [h2] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨k, u, hu⟩ := exists_unitary_stabilized_of_k0OfProj_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp)
      (isStarProjection_stdScalarProj _ _ _) hπp
    let P_A := Matrix.finBlockDiag
      (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) (Unitization ℂ A)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ A))
    let Q_A := Matrix.finBlockDiag
      (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ A) (n + n) n)
        (1 : Matrix (Fin k) (Fin k) (Unitization ℂ A)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ A))
    let suMat := (CStarMatrix.ofMatrix.symm u.val).map (Unitization.starMap s)
    have hsu_star : suMatᴴ = (CStarMatrix.ofMatrix.symm u.val)ᴴ.map (Unitization.starMap s) :=
      (Matrix.conjTranspose_map (Unitization.starMap s) (map_star _)).symm
    have hsu_l : suMatᴴ * suMat = 1 := by
      have hl : (CStarMatrix.ofMatrix.symm u.val)ᴴ * CStarMatrix.ofMatrix.symm u.val = 1 := by
        change CStarMatrix.ofMatrix.symm (star u.val * u.val) = CStarMatrix.ofMatrix.symm 1
        exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
      rw [hsu_star]; dsimp [suMat]; rw [← Matrix.map_mul, hl]
      exact Matrix.map_one (Unitization.starMap s) (map_zero _) (map_one _)
    let R_A := suMat * P_A * suMatᴴ
    have hPA_proj : IsStarProjection P_A :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)) (.zero _)
    have hQA_proj : IsStarProjection Q_A :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)
    have hPA_star : P_Aᴴ = P_A := by
      rw [← Matrix.star_eq_conjTranspose]; exact hPA_proj.isSelfAdjoint.star_eq
    have hRA_proj : IsStarProjection R_A := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]; dsimp [R_A]
        calc suMat * P_A * suMatᴴ * (suMat * P_A * suMatᴴ)
            = suMat * P_A * (suMatᴴ * suMat) * P_A * suMatᴴ := by simp [Matrix.mul_assoc]
          _ = suMat * (P_A * P_A) * suMatᴴ := by rw [hsu_l, mul_one]; simp [Matrix.mul_assoc]
          _ = suMat * P_A * suMatᴴ := by rw [hPA_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]; dsimp [R_A]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hPA_star, Matrix.mul_assoc]
    have hRA_π : R_A.map (Unitization.starMap π) = Q_A.map (Unitization.starMap π) := by
      dsimp [R_A]
      rw [Matrix.map_mul, Matrix.map_mul, hsu_star]
      dsimp [suMat]
      rw [Matrix.map_map, Matrix.map_map]
      have hcomp : (Unitization.starMap π : Unitization ℂ A → Unitization ℂ B) ∘
          (Unitization.starMap s) = id := funext fun z ↦ DFunLike.congr_fun hπs z
      rw [hcomp, Matrix.map_id, Matrix.map_id]
      have hPA_map : P_A.map (Unitization.starMap π) =
          Matrix.finBlockDiag (Matrix.finBlockDiag (p.map (Unitization.starMap π)) 1) 0 := by
        simp only [P_A, Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap π) (map_zero _),
          Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _)]
      have hQA_map : Q_A.map (Unitization.starMap π) =
          Matrix.finBlockDiag (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ B) (n + n) n) 1)
            0 := by
        simp only [Q_A, Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap π) (map_zero _),
          Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _), map_stdScalarProj]
      rw [hPA_map, hu, ← hQA_map]
    have hQA_scalar : Q_A.map (Unitization.starMap π) =
        (Q_A.map (unitizationFstHom A)).map (unitizationInlHom B) := by
      simp only [Q_A, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap π) (map_zero _),
        Matrix.map_zero (unitizationFstHom A) (map_zero _),
        Matrix.map_zero (unitizationInlHom B) (map_zero _),
        Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _),
        Matrix.map_one (unitizationFstHom A) (map_zero _) (map_one _),
        Matrix.map_one (unitizationInlHom B) (map_zero _) (map_one _),
        map_stdScalarProj]
    have hRA_fst : R_A.map (unitizationFstHom A) = Q_A.map (unitizationFstHom A) := by
      have h1 : (R_A.map (Unitization.starMap π)).map (unitizationFstHom B) =
          R_A.map (unitizationFstHom A) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      have h2 : (Q_A.map (Unitization.starMap π)).map (unitizationFstHom B) =
          Q_A.map (unitizationFstHom A) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      rw [← h1, hRA_π, h2]
    obtain ⟨R_I, hR_I⟩ := exists_matrix_lift_of_starMap_eq_scalar hexact R_A
      (hRA_π.trans (hQA_scalar.trans (by rw [hRA_fst])))
    have hRI_proj : IsStarProjection R_I := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]; apply Matrix.map_injective hjU; dsimp only
        rw [Matrix.map_mul, hR_I, hRA_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
        apply Matrix.map_injective hjU; dsimp only
        rw [Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hR_I,
          ← Matrix.star_eq_conjTranspose, hRA_proj.isSelfAdjoint.star_eq]
    let Q_I := Matrix.finBlockDiag
      (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ I) (n + n) n)
        (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ I))
    have hQI_proj : IsStarProjection Q_I :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)
    have hQI_map : Q_I.map (Unitization.starMap j) = Q_A := by
      simp only [Q_I, Q_A, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap j) (map_zero _),
        Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _), map_stdScalarProj]
    have hRI_fst : R_I.map (unitizationFstHom I) = Q_I.map (unitizationFstHom I) := by
      have h1 : (R_I.map (Unitization.starMap j)).map (unitizationFstHom A) =
          R_I.map (unitizationFstHom I) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      have h2 : (Q_I.map (Unitization.starMap j)).map (unitizationFstHom A) =
          Q_I.map (unitizationFstHom I) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      rw [← h1, hR_I, hRA_fst, ← hQI_map, h2]
    let x : NK0 I := ⟨StarProjection.k0OfProj R_I hRI_proj -
        StarProjection.k0OfProj Q_I hQI_proj, by
      change StarProjection.OrderedK0.map (unitizationFstHom I) _ = 0
      rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
      exact sub_eq_zero.mpr (k0OfProj_eq_of_eq _ _ hRI_fst)⟩
    refine ⟨x, Subtype.ext ?_⟩
    change StarProjection.OrderedK0.map (Unitization.starMap j) x.val = g.val
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    have h1 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hRI_proj) hRA_proj hR_I
    have h2 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hQI_proj) hQA_proj hQI_map
    have h3 : StarProjection.k0OfProj R_A hRA_proj = StarProjection.k0OfProj P_A hPA_proj := by
      refine (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ⟨suMat * P_A, ?_, ?_⟩).symm
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPA_star,
          Matrix.mul_assoc, ← Matrix.mul_assoc suMatᴴ, hsu_l, one_mul,
          hPA_proj.isIdempotentElem.eq]
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPA_star,
          ← Matrix.mul_assoc, Matrix.mul_assoc suMat P_A P_A, hPA_proj.isIdempotentElem.eq]
    rw [h1, h2, h3, k0OfProj_finBlockDiag_one_zero p hp,
      k0OfProj_finBlockDiag_one_zero _ (isStarProjection_stdScalarProj _ _ _), hg_eq]
    abel
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp]
    have hcomp : π.comp j = 0 := NonUnitalStarAlgHom.ext fun z ↦ (hexact (j z)).mpr ⟨z, rfl⟩
    rw [hcomp, NK0.map_zero_hom]; rfl

/-- **Split exactness of $NK_1$** for a split short exact sequence
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$ with splitting $s : B \to^{\star} A$. -/
theorem nk1_split_exact {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    {s : B →⋆ₙₐ[ℂ] A}
    (hj : Function.Injective j) (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a)
    (hsplit : π.comp s = NonUnitalStarAlgHom.id ℂ B) :
    Function.Injective (NK1.map j) ∧
      Function.Surjective (NK1.map π) ∧
      (∀ g : NK1 A, NK1.map π g = 0 ↔ ∃ x : NK1 I, NK1.map j x = g) := by
  have hπs : (Unitization.starMap π).comp (Unitization.starMap s) =
      StarAlgHom.id ℂ (Unitization ℂ B) := by
    rw [← Unitization.starMap_comp, hsplit, Unitization.starMap_id]
  have hsurj : Function.Surjective (NK1.map π) := fun y ↦ by
    refine ⟨NK1.map s y, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp, hsplit, NK1.map_id, AddMonoidHom.id_apply]
  have hinj : Function.Injective (NK1.map j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, u, hu_fst, rfl⟩ := exists_normalized_nk1 x
    have hx' : StablyHomotopic
        ⟨n, mapMatrixUnitary n (Unitization.starMap j) u⟩ ⟨0, 1⟩ :=
      Quotient.exact hx
    rcases hx' with ⟨N, hnN, _, hpath⟩
    rw [padOne_one, inv_one, mul_one] at hpath
    rcases hpath with ⟨γ⟩
    let γ' : unitInterval → unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ A)) :=
      fun t ↦ γ t * (mapMatrixUnitary N (Unitization.starMap s)
        (mapMatrixUnitary N (Unitization.starMap π) (γ t)))⁻¹
    have hγ'_π : ∀ t, mapMatrixUnitary N (Unitization.starMap π) (γ' t) = 1 := fun t ↦ by
      dsimp [γ']
      rw [map_mul, map_inv]
      have hcomp : mapMatrixUnitary N (Unitization.starMap π)
          (mapMatrixUnitary N (Unitization.starMap s)
            (mapMatrixUnitary N (Unitization.starMap π) (γ t))) =
          mapMatrixUnitary N (Unitization.starMap π) (γ t) := by
        refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
        exact DFunLike.congr_fun hπs ((mapMatrixUnitary N (Unitization.starMap π) (γ t)).val a b)
      rw [hcomp, mul_inv_cancel]
    have hlift_all : ∀ t, ∃ v : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ I)),
        mapMatrixUnitary N (Unitization.starMap j) v = γ' t :=
      fun t ↦ exists_unitary_lift_of_starMap_eq_one hj hexact (γ' t) (hγ'_π t)
    choose δ hδ using hlift_all
    have hcont_γ' : Continuous γ' :=
      γ.continuous.mul
        ((continuous_mapMatrixUnitary N (Unitization.starMap s)).comp
          ((continuous_mapMatrixUnitary N (Unitization.starMap π)).comp γ.continuous)).inv
    have hmap_isom : Isometry (mapMatrixUnitary N (Unitization.starMap j)) :=
      isometry_mapMatrixUnitary_starMap hj N
    have hcont_δ : Continuous δ := Metric.continuous_iff.mpr fun t ε hε ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuous_iff.mp hcont_γ' t ε hε
      exact ⟨r, hr, fun s hs ↦ by
        rw [← hmap_isom.dist_eq, hδ s, hδ t]
        exact hball s hs⟩
    have hδ0 : δ 0 = 1 := by
      apply hmap_isom.injective
      rw [hδ 0, map_one]; dsimp [γ']; rw [γ.source, map_one, map_one, inv_one, mul_one]
    have hδ1 : δ 1 = padOne hnN u := by
      apply hmap_isom.injective
      rw [hδ 1, mapMatrixUnitary_padOne]
      dsimp [γ']; rw [γ.target]
      have hπu : mapMatrixUnitary N (Unitization.starMap π)
          (padOne hnN (mapMatrixUnitary n (Unitization.starMap j) u)) = 1 := by
        rw [mapMatrixUnitary_padOne]
        have h1 : mapMatrixUnitary n (Unitization.starMap π)
            (mapMatrixUnitary n (Unitization.starMap j) u) = 1 := by
          refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
          have hπj := (mem_range_starMap_iff hexact
            (Unitization.starMap j (u.val a b))).mp ⟨u.val a b, rfl⟩
          have hf := congrFun (congrFun (congrArg
            (fun z ↦ CStarMatrix.ofMatrix.symm z.val) hu_fst) a) b
          change Unitization.starMap π (Unitization.starMap j (u.val a b)) =
            (1 : CStarMatrix (Fin n) (Fin n) (Unitization ℂ B)) a b
          rw [hπj]
          have hfst : (Unitization.starMap j (u.val a b)).fst =
              unitizationFstHom I (u.val a b) := by
            simp [Unitization.algebraMap_eq_inl]
          rw [hfst]
          have hf' : unitizationFstHom I (u.val a b) = (1 : Matrix (Fin n) (Fin n) ℂ) a b := hf
          rw [hf']
          by_cases hab : a = b
          · subst hab; simp [Unitization.inl_one]
          · simp [hab, Unitization.inl_zero]
        rw [h1, padOne_one]
      rw [hπu, map_one, inv_one, mul_one]
    exact Quotient.sound ⟨N, hnN, Nat.zero_le N, by
      rw [padOne_one, inv_one, mul_one]
      exact ⟨⟨⟨δ, hcont_δ⟩, hδ0, hδ1⟩⟩⟩
  refine ⟨hinj, hsurj, fun g ↦ ⟨fun hπg ↦ ?_, ?_⟩⟩
  · refine K1Group.ind (fun {n} u hπu ↦ ?_) g hπg
    have hπu' : StablyHomotopic
        ⟨n, mapMatrixUnitary n (Unitization.starMap π) u⟩ ⟨0, 1⟩ :=
      Quotient.exact hπu
    rcases hπu' with ⟨N, hnN, _, hpath⟩
    rw [padOne_one, inv_one, mul_one] at hpath
    let vB := padOne hnN (mapMatrixUnitary n (Unitization.starMap π) u)
    let w := padOne hnN u * (mapMatrixUnitary N (Unitization.starMap s) vB)⁻¹
    have hwπ : mapMatrixUnitary N (Unitization.starMap π) w = 1 := by
      dsimp [w, vB]
      rw [map_mul, map_inv, mapMatrixUnitary_padOne]
      have hcomp : mapMatrixUnitary N (Unitization.starMap π)
          (mapMatrixUnitary N (Unitization.starMap s)
            (padOne hnN (mapMatrixUnitary n (Unitization.starMap π) u))) =
          padOne hnN (mapMatrixUnitary n (Unitization.starMap π) u) := by
        refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
        exact DFunLike.congr_fun hπs _
      rw [hcomp, mul_inv_cancel]
    obtain ⟨vI, hvI⟩ := exists_unitary_lift_of_starMap_eq_one hj hexact w hwπ
    refine ⟨k1OfUnitary vI, ?_⟩
    change k1OfUnitary (mapMatrixUnitary N (Unitization.starMap j) vI) = k1OfUnitary u
    rw [hvI]
    dsimp [w]
    rw [k1OfUnitary_mul, k1OfUnitary_padOne, k1OfUnitary_inv,
      k1OfUnitary_eq_zero_of_mem_pathComponentOne
        (mapMatrixUnitary_mem_pathComponentOne N (Unitization.starMap s) hpath),
      neg_zero, add_zero]
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp]
    have hcomp : π.comp j = 0 := NonUnitalStarAlgHom.ext fun z ↦ (hexact (j z)).mpr ⟨z, rfl⟩
    rw [hcomp, NK1.map_zero_hom]; rfl

end SplitAndHalfExact

/-- Product decomposition $NK_0(A \times B) \simeq_+ NK_0(A) \times NK_0(B)$. -/
@[expose, nolint unusedArguments]
noncomputable def NK0.prodEquiv (A B : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    NK0 (A × B) ≃+ NK0 A × NK0 B where
  toFun g := (NK0.map (NK0.prodFstHom A B) g, NK0.map (NK0.prodSndHom A B) g)
  invFun p := NK0.map (NK0.prodInlHom A B) p.1 + NK0.map (NK0.prodInrHom A B) p.2
  left_inv g := by
    dsimp only
    have hj : Function.Injective (NK0.prodInlHom A B) := fun _ _ h ↦ congrArg Prod.fst h
    have hex : ∀ p : A × B, NK0.prodSndHom A B p = 0 ↔ ∃ a : A, NK0.prodInlHom A B a = p :=
      fun p ↦ ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨a, ha⟩ ↦ ha ▸ rfl⟩
    have hsp : (NK0.prodSndHom A B).comp (NK0.prodInrHom A B) = NonUnitalStarAlgHom.id ℂ B := by
      ext; rfl
    obtain ⟨_, _, hexact⟩ := nk0_split_exact hj hex hsp
    have hker : NK0.map (NK0.prodSndHom A B)
        (g - NK0.map (NK0.prodInrHom A B) (NK0.map (NK0.prodSndHom A B) g)) = 0 := by
      rw [map_sub, ← AddMonoidHom.comp_apply, ← NK0.map_comp, hsp, NK0.map_id,
        AddMonoidHom.id_apply, sub_self]
    obtain ⟨a, ha⟩ := (hexact _).mp hker
    have ha_eq : a = NK0.map (NK0.prodFstHom A B) g := by
      have hf := congrArg (NK0.map (NK0.prodFstHom A B)) ha
      rw [map_sub, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInlHom A B) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl, NK0.map_id, AddMonoidHom.id_apply,
        ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInrHom A B) = 0 by ext; rfl,
        NK0.map_zero_hom, AddMonoidHom.zero_apply, sub_zero] at hf
      exact hf
    rw [← ha_eq, ha, sub_add_cancel]
  right_inv p := Prod.ext
    (by
      dsimp only
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInlHom A B) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl, NK0.map_id, AddMonoidHom.id_apply,
        ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInrHom A B) = 0 by ext; rfl,
        NK0.map_zero_hom, AddMonoidHom.zero_apply, add_zero])
    (by
      dsimp only
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodSndHom A B).comp (NK0.prodInlHom A B) = 0 by ext; rfl,
        NK0.map_zero_hom, AddMonoidHom.zero_apply, zero_add,
        ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodSndHom A B).comp (NK0.prodInrHom A B) = NonUnitalStarAlgHom.id ℂ B by
          ext; rfl, NK0.map_id, AddMonoidHom.id_apply])
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

/-- Product decomposition $NK_1(A \times B) \simeq_+ NK_1(A) \times NK_1(B)$. -/
@[expose] noncomputable def NK1.prodEquiv (A B : Type*)
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    NK1 (A × B) ≃+ NK1 A × NK1 B where
  toFun g := (NK1.map (NK0.prodFstHom A B) g, NK1.map (NK0.prodSndHom A B) g)
  invFun p := NK1.map (NK0.prodInlHom A B) p.1 + NK1.map (NK0.prodInrHom A B) p.2
  left_inv g := by
    dsimp only
    have hj : Function.Injective (NK0.prodInlHom A B) := fun _ _ h ↦ congrArg Prod.fst h
    have hex : ∀ p : A × B, NK0.prodSndHom A B p = 0 ↔ ∃ a : A, NK0.prodInlHom A B a = p :=
      fun p ↦ ⟨fun h ↦ ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨a, ha⟩ ↦ ha ▸ rfl⟩
    have hsp : (NK0.prodSndHom A B).comp (NK0.prodInrHom A B) = NonUnitalStarAlgHom.id ℂ B := by
      ext; rfl
    obtain ⟨_, _, hexact⟩ := nk1_split_exact hj hex hsp
    have hker : NK1.map (NK0.prodSndHom A B)
        (g - NK1.map (NK0.prodInrHom A B) (NK1.map (NK0.prodSndHom A B) g)) = 0 := by
      rw [map_sub, ← AddMonoidHom.comp_apply, ← NK1.map_comp, hsp, NK1.map_id,
        AddMonoidHom.id_apply, sub_self]
    obtain ⟨a, ha⟩ := (hexact _).mp hker
    have ha_eq : a = NK1.map (NK0.prodFstHom A B) g := by
      have hf := congrArg (NK1.map (NK0.prodFstHom A B)) ha
      rw [map_sub, ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInlHom A B) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl, NK1.map_id, AddMonoidHom.id_apply,
        ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInrHom A B) = 0 by ext; rfl,
        NK1.map_zero_hom, AddMonoidHom.zero_apply, sub_zero] at hf
      exact hf
    rw [← ha_eq, ha, sub_add_cancel]
  right_inv p := Prod.ext
    (by
      dsimp only
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInlHom A B) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl, NK1.map_id, AddMonoidHom.id_apply,
        ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodFstHom A B).comp (NK0.prodInrHom A B) = 0 by ext; rfl,
        NK1.map_zero_hom, AddMonoidHom.zero_apply, add_zero])
    (by
      dsimp only
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodSndHom A B).comp (NK0.prodInlHom A B) = 0 by ext; rfl,
        NK1.map_zero_hom, AddMonoidHom.zero_apply, zero_add,
        ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodSndHom A B).comp (NK0.prodInrHom A B) = NonUnitalStarAlgHom.id ℂ B by
          ext; rfl, NK1.map_id, AddMonoidHom.id_apply])
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)

section SplitAndHalfExactCont

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

omit [PartialOrder B] [StarOrderedRing B] in
/-- **Additivity of $NK_0$ on orthogonal non-unital $*$-homomorphisms.** -/
theorem NK0.map_orthogonalAddHom {φ ψ : A →⋆ₙₐ[ℂ] B}
    (horth : ∀ a b, φ a * ψ b = 0) :
    NK0.map (NK0.orthogonalAddHom horth) = NK0.map φ + NK0.map ψ := by
  ext g
  have hdiag : NK0.map (NK0.prodDiagHom A) g =
      NK0.map (NK0.prodInlHom A A) g + NK0.map (NK0.prodInrHom A A) g := by
    apply (NK0.prodEquiv A A).injective
    refine Prod.ext ?_ ?_
    · change NK0.map (NK0.prodFstHom A A) (NK0.map (NK0.prodDiagHom A) g) =
        NK0.map (NK0.prodFstHom A A) (NK0.map (NK0.prodInlHom A A) g +
          NK0.map (NK0.prodInrHom A A) g)
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK0.map_comp, ← AddMonoidHom.comp_apply,
        ← NK0.map_comp, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodFstHom A A).comp (NK0.prodDiagHom A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodFstHom A A).comp (NK0.prodInlHom A A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodFstHom A A).comp (NK0.prodInrHom A A) = 0 by ext; rfl,
        NK0.map_id, NK0.map_zero_hom, AddMonoidHom.zero_apply, add_zero]
    · change NK0.map (NK0.prodSndHom A A) (NK0.map (NK0.prodDiagHom A) g) =
        NK0.map (NK0.prodSndHom A A) (NK0.map (NK0.prodInlHom A A) g +
          NK0.map (NK0.prodInrHom A A) g)
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK0.map_comp, ← AddMonoidHom.comp_apply,
        ← NK0.map_comp, ← AddMonoidHom.comp_apply, ← NK0.map_comp,
        show (NK0.prodSndHom A A).comp (NK0.prodDiagHom A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodSndHom A A).comp (NK0.prodInlHom A A) = 0 by ext; rfl,
        show (NK0.prodSndHom A A).comp (NK0.prodInrHom A A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        NK0.map_id, NK0.map_zero_hom, AddMonoidHom.zero_apply, zero_add]
  have h1 : (NK0.orthogonalPairHom horth).comp (NK0.prodInlHom A A) = φ := by
    ext a; change φ a + ψ 0 = φ a; simp
  have h2 : (NK0.orthogonalPairHom horth).comp (NK0.prodInrHom A A) = ψ := by
    ext a; change φ 0 + ψ a = ψ a; simp
  change (NK0.map (NK0.orthogonalAddHom horth) g).val = (NK0.map φ g + NK0.map ψ g).val
  congr 1
  rw [NK0.orthogonalAddHom_def, NK0.map_comp, AddMonoidHom.comp_apply, hdiag, map_add,
    ← AddMonoidHom.comp_apply, ← NK0.map_comp, h1,
    ← AddMonoidHom.comp_apply, ← NK0.map_comp, h2]

/-- **Additivity of $NK_1$ on orthogonal non-unital $*$-homomorphisms.** -/
theorem NK1.map_orthogonalAddHom {φ ψ : A →⋆ₙₐ[ℂ] B}
    (horth : ∀ a b, φ a * ψ b = 0) :
    NK1.map (NK0.orthogonalAddHom horth) = NK1.map φ + NK1.map ψ := by
  ext g
  have hdiag : NK1.map (NK0.prodDiagHom A) g =
      NK1.map (NK0.prodInlHom A A) g + NK1.map (NK0.prodInrHom A A) g := by
    apply (NK1.prodEquiv A A).injective
    refine Prod.ext ?_ ?_
    · change NK1.map (NK0.prodFstHom A A) (NK1.map (NK0.prodDiagHom A) g) =
        NK1.map (NK0.prodFstHom A A) (NK1.map (NK0.prodInlHom A A) g +
          NK1.map (NK0.prodInrHom A A) g)
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK1.map_comp, ← AddMonoidHom.comp_apply,
        ← NK1.map_comp, ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodFstHom A A).comp (NK0.prodDiagHom A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodFstHom A A).comp (NK0.prodInlHom A A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodFstHom A A).comp (NK0.prodInrHom A A) = 0 by ext; rfl,
        NK1.map_id, NK1.map_zero_hom, AddMonoidHom.zero_apply, add_zero]
    · change NK1.map (NK0.prodSndHom A A) (NK1.map (NK0.prodDiagHom A) g) =
        NK1.map (NK0.prodSndHom A A) (NK1.map (NK0.prodInlHom A A) g +
          NK1.map (NK0.prodInrHom A A) g)
      rw [map_add, ← AddMonoidHom.comp_apply, ← NK1.map_comp, ← AddMonoidHom.comp_apply,
        ← NK1.map_comp, ← AddMonoidHom.comp_apply, ← NK1.map_comp,
        show (NK0.prodSndHom A A).comp (NK0.prodDiagHom A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        show (NK0.prodSndHom A A).comp (NK0.prodInlHom A A) = 0 by ext; rfl,
        show (NK0.prodSndHom A A).comp (NK0.prodInrHom A A) = NonUnitalStarAlgHom.id ℂ A by
          ext; rfl,
        NK1.map_id, NK1.map_zero_hom, AddMonoidHom.zero_apply, zero_add]
  have h1 : (NK0.orthogonalPairHom horth).comp (NK0.prodInlHom A A) = φ := by
    ext a; change φ a + ψ 0 = φ a; simp
  have h2 : (NK0.orthogonalPairHom horth).comp (NK0.prodInrHom A A) = ψ := by
    ext a; change φ 0 + ψ a = ψ a; simp
  rw [NK0.orthogonalAddHom_def, NK1.map_comp, AddMonoidHom.comp_apply, hdiag, map_add,
    ← AddMonoidHom.comp_apply, ← NK1.map_comp, h1,
    ← AddMonoidHom.comp_apply, ← NK1.map_comp, h2]
  rfl

/-- `blockDiagUnitary u u⁻¹` lies in $\mathcal{U}_0(\mathrm{M}_{2n})$. -/
lemma blockDiagUnitary_inv_mem_pathCompOne {R : Type*}
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) R)) :
    blockDiagUnitary u u⁻¹ ∈
      Subgroup.pathComponentOne (unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) R)) := by
  let idx : Fin 2 × Fin n ≃ Fin (n + n) :=
    { toFun := fun p ↦ if p.1 = 0 then ⟨p.2.val, by omega⟩ else ⟨n + p.2.val, by omega⟩
      invFun := fun k ↦ if hk : k.val < n then (0, ⟨k.val, hk⟩) else (1, ⟨k.val - n, by omega⟩)
      left_inv := fun ⟨a, i⟩ ↦ by
        fin_cases a <;> simp [i.isLt, show ¬ (n + i.val < n) by omega]
      right_inv := fun k ↦ by
        apply Fin.ext; by_cases hk : k.val < n <;> [simp [hk]; (simp [hk]; omega)] }
  let e : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) R) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n + n)) (Fin (n + n)) R :=
    CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ R idx)
  have heq : Unitary.mapStarAlgHom e.toStarAlgHom (Unitary.diagTwo u (star u)) =
      blockDiagUnitary u u⁻¹ := by
    apply Subtype.ext; apply CStarMatrix.ofMatrix.symm.injective
    refine Matrix.ext fun i j ↦ ?_
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
      refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · have hi : idx.symm (Fin.castAdd n i₁) = (0, i₁) := by
        apply idx.injective; ext; simp [idx, i₁.isLt]
      have hj : idx.symm (Fin.castAdd n j₁) = (0, j₁) := by
        apply idx.injective; ext; simp [idx, j₁.isLt]
      change (Unitary.diagTwo u (star u) :
            CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) R))
          (idx.symm (Fin.castAdd n i₁)).1 (idx.symm (Fin.castAdd n j₁)).1
          (idx.symm (Fin.castAdd n i₁)).2 (idx.symm (Fin.castAdd n j₁)).2 =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val) (CStarMatrix.ofMatrix.symm (u⁻¹).val)
          (Fin.castAdd n i₁) (Fin.castAdd n j₁)
      rw [hi, hj, Matrix.finBlockDiag_castAdd_castAdd, Unitary.diagTwo_apply_zero_zero]; rfl
    · have hi : idx.symm (Fin.castAdd n i₁) = (0, i₁) := by
        apply idx.injective; ext; simp [idx, i₁.isLt]
      have hj : idx.symm (Fin.natAdd n j₂) = (1, j₂) := by
        apply idx.injective; ext; simp [idx]
      change (Unitary.diagTwo u (star u) :
            CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) R))
          (idx.symm (Fin.castAdd n i₁)).1 (idx.symm (Fin.natAdd n j₂)).1
          (idx.symm (Fin.castAdd n i₁)).2 (idx.symm (Fin.natAdd n j₂)).2 =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val) (CStarMatrix.ofMatrix.symm (u⁻¹).val)
          (Fin.castAdd n i₁) (Fin.natAdd n j₂)
      rw [hi, hj, Matrix.finBlockDiag_castAdd_natAdd, Unitary.diagTwo_apply_zero_one]; rfl
    · have hi : idx.symm (Fin.natAdd n i₂) = (1, i₂) := by
        apply idx.injective; ext; simp [idx]
      have hj : idx.symm (Fin.castAdd n j₁) = (0, j₁) := by
        apply idx.injective; ext; simp [idx, j₁.isLt]
      change (Unitary.diagTwo u (star u) :
            CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) R))
          (idx.symm (Fin.natAdd n i₂)).1 (idx.symm (Fin.castAdd n j₁)).1
          (idx.symm (Fin.natAdd n i₂)).2 (idx.symm (Fin.castAdd n j₁)).2 =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val) (CStarMatrix.ofMatrix.symm (u⁻¹).val)
          (Fin.natAdd n i₂) (Fin.castAdd n j₁)
      rw [hi, hj, Matrix.finBlockDiag_natAdd_castAdd, Unitary.diagTwo_apply_one_zero]; rfl
    · have hi : idx.symm (Fin.natAdd n i₂) = (1, i₂) := by
        apply idx.injective; ext; simp [idx]
      have hj : idx.symm (Fin.natAdd n j₂) = (1, j₂) := by
        apply idx.injective; ext; simp [idx]
      change (Unitary.diagTwo u (star u) :
            CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin n) (Fin n) R))
          (idx.symm (Fin.natAdd n i₂)).1 (idx.symm (Fin.natAdd n j₂)).1
          (idx.symm (Fin.natAdd n i₂)).2 (idx.symm (Fin.natAdd n j₂)).2 =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val) (CStarMatrix.ofMatrix.symm (u⁻¹).val)
          (Fin.natAdd n i₂) (Fin.natAdd n j₂)
      rw [hi, hj, Matrix.finBlockDiag_natAdd_natAdd, Unitary.diagTwo_apply_one_one]; rfl
  rw [← heq]
  exact Unitary.mapStarAlgHom_mem_pathComponentOne e.toStarAlgHom
    (Unitary.diagTwo_star_mem_pathComponentOne u)

omit [PartialOrder I] [StarOrderedRing I] [PartialOrder A] [StarOrderedRing A]
  [PartialOrder B] [StarOrderedRing B] in
/-- **Half-exactness of $NK_0$** for any short exact sequence
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$. -/
theorem nk0_half_exact {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) :
    ∀ g : NK0 A, NK0.map π g = 0 ↔ ∃ x : NK0 I, NK0.map j x = g := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  have hjU : Function.Injective (Unitization.starMap j) := Unitization.starMap_injective hj
  have hπU : Function.Surjective (Unitization.starMap π) := Unitization.starMap_surjective hπ
  intro g
  refine ⟨fun hπg ↦ ?_, ?_⟩
  · obtain ⟨n, p, hp, hp_fst, hg_eq⟩ := exists_normalized_nk0 g
    have hπp : StarProjection.k0OfProj (p.map (Unitization.starMap π))
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ B) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
      have h0 : StarProjection.OrderedK0.map (Unitization.starMap π) g.val = 0 :=
        congrArg Subtype.val hπg
      rw [hg_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at h0
      have h2 := k0OfProj_eq_of_eq
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap π)
          (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n))
        (isStarProjection_stdScalarProj (Unitization ℂ B) (n + n) n)
        (map_stdScalarProj (Unitization.starMap π) (n + n) n)
      rw [h2] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨k, u, hu⟩ := exists_unitary_stabilized_of_k0OfProj_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp)
      (isStarProjection_stdScalarProj _ _ _) hπp
    let M := (n + n + k) + (n + n + k)
    obtain ⟨W, _, hWπ⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
      (surjective_matrixMapStarAlgHom_of_surjective (M + M) hπU)
      (blockDiagUnitary_inv_mem_pathCompOne u)
    let P_A0 := Matrix.finBlockDiag
      (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) (Unitization ℂ A)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ A))
    let Q_A0 := Matrix.finBlockDiag
      (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ A) (n + n) n)
        (1 : Matrix (Fin k) (Fin k) (Unitization ℂ A)))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ A))
    let P_A := Matrix.finBlockDiag P_A0 (0 : Matrix (Fin M) (Fin M) (Unitization ℂ A))
    let Q_A := Matrix.finBlockDiag Q_A0 (0 : Matrix (Fin M) (Fin M) (Unitization ℂ A))
    let WMat := CStarMatrix.ofMatrix.symm W.val
    have hWl : WMatᴴ * WMat = 1 := by
      change CStarMatrix.ofMatrix.symm (star W.val * W.val) = CStarMatrix.ofMatrix.symm 1
      exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self W)
    let R_A := WMat * P_A * WMatᴴ
    have hPA0_proj : IsStarProjection P_A0 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)) (.zero _)
    have hQA0_proj : IsStarProjection Q_A0 :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)
    have hPA_proj : IsStarProjection P_A :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPA0_proj (.zero _)
    have hQA_proj : IsStarProjection Q_A :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hQA0_proj (.zero _)
    have hPA_star : P_Aᴴ = P_A := by
      rw [← Matrix.star_eq_conjTranspose]; exact hPA_proj.isSelfAdjoint.star_eq
    have hRA_proj : IsStarProjection R_A := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]; dsimp [R_A]
        calc WMat * P_A * WMatᴴ * (WMat * P_A * WMatᴴ)
            = WMat * P_A * (WMatᴴ * WMat) * P_A * WMatᴴ := by simp [Matrix.mul_assoc]
          _ = WMat * (P_A * P_A) * WMatᴴ := by rw [hWl, mul_one]; simp [Matrix.mul_assoc]
          _ = WMat * P_A * WMatᴴ := by rw [hPA_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]; dsimp [R_A]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hPA_star, Matrix.mul_assoc]
    have hWMat_π : WMat.map (Unitization.starMap π) =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm u.val)
          (CStarMatrix.ofMatrix.symm (u⁻¹).val) := by
      refine Matrix.ext fun a b ↦ ?_
      exact congrFun (congrFun (congrArg (fun z ↦ CStarMatrix.ofMatrix.symm z.val) hWπ) a) b
    have hRA_π : R_A.map (Unitization.starMap π) = Q_A.map (Unitization.starMap π) := by
      dsimp [R_A]
      rw [Matrix.map_mul, Matrix.map_mul,
        Matrix.conjTranspose_map (Unitization.starMap π) (map_star _), hWMat_π]
      have hPA_map : P_A.map (Unitization.starMap π) =
          Matrix.finBlockDiag (Matrix.finBlockDiag (Matrix.finBlockDiag
            (p.map (Unitization.starMap π)) 1) 0) 0 := by
        simp only [P_A, P_A0, Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap π) (map_zero _),
          Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _)]
      have hQA_map : Q_A.map (Unitization.starMap π) =
          Matrix.finBlockDiag (Matrix.finBlockDiag (Matrix.finBlockDiag
            (stdScalarProj (Unitization ℂ B) (n + n) n) 1) 0) 0 := by
        simp only [Q_A, Q_A0, Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap π) (map_zero _),
          Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _), map_stdScalarProj]
      rw [hPA_map, hQA_map, Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul,
        Matrix.finBlockDiag_mul, hu, mul_zero, zero_mul]
    have hQA_scalar : Q_A.map (Unitization.starMap π) =
        (Q_A.map (unitizationFstHom A)).map (unitizationInlHom B) := by
      simp only [Q_A, Q_A0, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap π) (map_zero _),
        Matrix.map_zero (unitizationFstHom A) (map_zero _),
        Matrix.map_zero (unitizationInlHom B) (map_zero _),
        Matrix.map_one (Unitization.starMap π) (map_zero _) (map_one _),
        Matrix.map_one (unitizationFstHom A) (map_zero _) (map_one _),
        Matrix.map_one (unitizationInlHom B) (map_zero _) (map_one _), map_stdScalarProj]
    have hRA_fst : R_A.map (unitizationFstHom A) = Q_A.map (unitizationFstHom A) := by
      have h1 : (R_A.map (Unitization.starMap π)).map (unitizationFstHom B) =
          R_A.map (unitizationFstHom A) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      have h2 : (Q_A.map (Unitization.starMap π)).map (unitizationFstHom B) =
          Q_A.map (unitizationFstHom A) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      rw [← h1, hRA_π, h2]
    obtain ⟨R_I, hR_I⟩ := exists_matrix_lift_of_starMap_eq_scalar hexact R_A
      (hRA_π.trans (hQA_scalar.trans (by rw [hRA_fst])))
    have hRI_proj : IsStarProjection R_I := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]; apply Matrix.map_injective hjU; dsimp only
        rw [Matrix.map_mul, hR_I, hRA_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
        apply Matrix.map_injective hjU; dsimp only
        rw [Matrix.conjTranspose_map (Unitization.starMap j) (map_star _), hR_I,
          ← Matrix.star_eq_conjTranspose, hRA_proj.isSelfAdjoint.star_eq]
    let Q_I := Matrix.finBlockDiag
      (Matrix.finBlockDiag (Matrix.finBlockDiag (stdScalarProj (Unitization ℂ I) (n + n) n)
        (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)))
        (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) (Unitization ℂ I)))
      (0 : Matrix (Fin M) (Fin M) (Unitization ℂ I))
    have hQI_proj : IsStarProjection Q_I :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)) (.zero _)
    have hQI_map : Q_I.map (Unitization.starMap j) = Q_A := by
      simp only [Q_I, Q_A, Q_A0, Matrix.map_finBlockDiag,
        Matrix.map_zero (Unitization.starMap j) (map_zero _),
        Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _), map_stdScalarProj]
    have hRI_fst : R_I.map (unitizationFstHom I) = Q_I.map (unitizationFstHom I) := by
      have h1 : (R_I.map (Unitization.starMap j)).map (unitizationFstHom A) =
          R_I.map (unitizationFstHom I) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      have h2 : (Q_I.map (Unitization.starMap j)).map (unitizationFstHom A) =
          Q_I.map (unitizationFstHom I) := by
        rw [Matrix.map_map]; ext a b; simp [Unitization.algebraMap_eq_inl]
      rw [← h1, hR_I, hRA_fst, ← hQI_map, h2]
    let x : NK0 I := ⟨StarProjection.k0OfProj R_I hRI_proj -
        StarProjection.k0OfProj Q_I hQI_proj, by
      change StarProjection.OrderedK0.map (unitizationFstHom I) _ = 0
      rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
      exact sub_eq_zero.mpr (k0OfProj_eq_of_eq _ _ hRI_fst)⟩
    refine ⟨x, Subtype.ext ?_⟩
    change StarProjection.OrderedK0.map (Unitization.starMap j) x.val = g.val
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    have h1 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hRI_proj) hRA_proj hR_I
    have h2 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hQI_proj) hQA_proj hQI_map
    have h3 : StarProjection.k0OfProj R_A hRA_proj = StarProjection.k0OfProj P_A hPA_proj := by
      refine (StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv ⟨WMat * P_A, ?_, ?_⟩).symm
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPA_star,
          Matrix.mul_assoc, ← Matrix.mul_assoc WMatᴴ, hWl, one_mul,
          hPA_proj.isIdempotentElem.eq]
      · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, hPA_star,
          ← Matrix.mul_assoc, Matrix.mul_assoc WMat P_A P_A, hPA_proj.isIdempotentElem.eq]
    have hPA_pad : StarProjection.k0OfProj P_A hPA_proj =
        StarProjection.k0OfProj P_A0 hPA0_proj := by
      change StarProjection.toOrderedK0
          (StarProjection.ProjectionMonoid.ofProj P_A0 hPA0_proj +
            StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin M) (Fin M) _) (.zero _)) = _
      rw [StarProjection.ProjectionMonoid.ofProj_zero, add_zero]; rfl
    have hQA_pad : StarProjection.k0OfProj Q_A hQA_proj =
        StarProjection.k0OfProj Q_A0 hQA0_proj := by
      change StarProjection.toOrderedK0
          (StarProjection.ProjectionMonoid.ofProj Q_A0 hQA0_proj +
            StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin M) (Fin M) _) (.zero _)) = _
      rw [StarProjection.ProjectionMonoid.ofProj_zero, add_zero]; rfl
    rw [h1, h2, h3, hPA_pad, hQA_pad, k0OfProj_finBlockDiag_one_zero p hp,
      k0OfProj_finBlockDiag_one_zero _ (isStarProjection_stdScalarProj _ _ _), hg_eq]
    abel
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NK0.map_comp]
    have hcomp : π.comp j = 0 := NonUnitalStarAlgHom.ext fun z ↦ (hexact (j z)).mpr ⟨z, rfl⟩
    rw [hcomp, NK0.map_zero_hom]; rfl

/-- **Half-exactness of $NK_1$** for any short exact sequence
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$. -/
theorem nk1_half_exact {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) :
    ∀ g : NK1 A, NK1.map π g = 0 ↔ ∃ x : NK1 I, NK1.map j x = g := by
  have hπU : Function.Surjective (Unitization.starMap π) := Unitization.starMap_surjective hπ
  intro g
  refine ⟨fun hπg ↦ ?_, ?_⟩
  · refine K1Group.ind (fun {n} u hπu ↦ ?_) g hπg
    have hπu' : StablyHomotopic
        ⟨n, mapMatrixUnitary n (Unitization.starMap π) u⟩ ⟨0, 1⟩ :=
      Quotient.exact hπu
    rcases hπu' with ⟨N, hnN, _, hpath⟩
    rw [padOne_one, inv_one, mul_one] at hpath
    obtain ⟨w, hw0, hwπ⟩ := Unitary.exists_mem_pathComponentOne_map_eq_of_surjective
      (surjective_matrixMapStarAlgHom_of_surjective N hπU) hpath
    let u' := padOne hnN u * w⁻¹
    have hu'π : mapMatrixUnitary N (Unitization.starMap π) u' = 1 := by
      dsimp [u']
      rw [map_mul, map_inv, mapMatrixUnitary_padOne]
      change padOne hnN (mapMatrixUnitary n (Unitization.starMap π) u) *
        (Unitary.mapStarAlgHom (matrixMapStarAlgHom N (Unitization.starMap π)) w)⁻¹ = 1
      rw [hwπ, mul_inv_cancel]
    obtain ⟨vI, hvI⟩ := exists_unitary_lift_of_starMap_eq_one hj hexact u' hu'π
    refine ⟨k1OfUnitary vI, ?_⟩
    change k1OfUnitary (mapMatrixUnitary N (Unitization.starMap j) vI) = k1OfUnitary u
    rw [hvI]
    dsimp [u']
    rw [k1OfUnitary_mul, k1OfUnitary_padOne, k1OfUnitary_inv,
      k1OfUnitary_eq_zero_of_mem_pathComponentOne hw0, neg_zero, add_zero]
  · rintro ⟨x, rfl⟩
    rw [← AddMonoidHom.comp_apply, ← NK1.map_comp]
    have hcomp : π.comp j = 0 := NonUnitalStarAlgHom.ext fun z ↦ (hexact (j z)).mpr ⟨z, rfl⟩
    rw [hcomp, NK1.map_zero_hom]; rfl

end SplitAndHalfExactCont

end CStarAlgebra
