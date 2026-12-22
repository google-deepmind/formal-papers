module

public import PaperLib.Analysis.OperatorAlgebraClassification.KTheoryIndex
import PaperLib.Analysis.CStarAlgebra.UnitaryComponent

/-!
# Exactness of the $K$-Theory Index Map

Proves exactness of the connecting index homomorphism $\partial_1 : K_1(Q) \to_+ K_0(I)$ at both
$K_1(Q)$ (`NonUnitalK1.indexMap_ker_eq_range`) and $K_0(I)$
(`NonUnitalK0.ker_map_eq_range_indexMap`), completing the six-term exact sequence up to Bott
periodicity:
$$K_1(I) \xrightarrow{j_*} K_1(E) \xrightarrow{q_*} K_1(Q) \xrightarrow{\partial_1}
  K_0(I) \xrightarrow{j_*} K_0(E) \xrightarrow{q_*} K_0(Q).$$

## Main declarations

- `CStarAlgebra.NonUnitalK1.indexMap_ker_eq_range`: exactness at $K_1(Q)$, showing
  $\ker \partial_1 = \mathrm{range}\, q_*$.
- `CStarAlgebra.NonUnitalK0.ker_map_eq_range_indexMap`: exactness at $K_0(I)$, showing
  $\ker j_* = \mathrm{range}\, \partial_1$.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

section IndexExactness

variable {I E Q : Type*} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E]
  [NonUnitalCStarAlgebra Q]

private lemma fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private lemma matrix_map_zero {R S : Type*} [Zero R] [Zero S] {m n : ℕ}
    (f : R → S) (hf : f 0 = 0) :
    (0 : Matrix (Fin m) (Fin n) R).map f = 0 :=
  Matrix.ext fun _ _ ↦ by simp [hf]

private lemma finBlockDiag_one {R : Type*} [Zero R] [One R] {p r : ℕ} :
    Matrix.finBlockDiag (1 : Matrix (Fin p) (Fin p) R) (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
  · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : Fin.castAdd r i₁ ≠ Fin.castAdd r j₁ := fun heq ↦ h (Fin.castAdd_injective _ _ heq)
      simp [h, hne]
  · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.one_apply]
    simp [fin_castAdd_ne_natAdd]
  · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.one_apply]
    simp [(fin_castAdd_ne_natAdd j₁ i₂).symm]
  · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : Fin.natAdd p i₂ ≠ Fin.natAdd p j₂ := fun heq ↦ h (Fin.natAdd_injective _ _ heq)
      simp [h, hne]

/-- **Exactness at $K_1(Q)$**: $\ker \partial_1 = \mathrm{range}\, q_*$. -/
theorem NonUnitalK1.indexMap_ker_eq_range {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK1 Q) :
    NonUnitalK1.indexMap hj hq hexact x = 0 ↔ x ∈ Set.range (NonUnitalK1.map q) := by
  let _ : PartialOrder (Unitization ℂ E) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ E) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  constructor
  · intro hx
    refine K1Group.ind (fun {n} u hu ↦ ?_) x hx
    rw [NonUnitalK1.indexMap_k1OfUnitary] at hu
    obtain ⟨W, hW⟩ := exists_lift_blockDiag_inv hq u
    obtain ⟨PI, hPI, hPI_map, hPI_fst⟩ := exists_indexProj_of_lift hj hexact hW
    rw [indexUnitary_eq_of_lift hj hq hexact hW hPI hPI_map hPI_fst] at hu
    have hk0 : StarProjection.k0OfProj PI hPI =
        StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I) :=
      sub_eq_zero.mp (congrArg NonUnitalK0.val hu)
    obtain ⟨m, hmvN⟩ := orderedK0_eq_implies_padOne_mvN hPI (isStarProjection_blockProj n I) hk0
    obtain ⟨VI, hVI1, hVI2, hVIconj⟩ := mvN_to_twoByTwo_unitary
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hPI (.one _))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (isStarProjection_blockProj n I) (.one _))
      hmvN
    let K := (n + n) + m
    let QI : Matrix (Fin (K + K)) (Fin (K + K)) (Unitization ℂ I) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n I) 1) 0
    let QE : Matrix (Fin (K + K)) (Fin (K + K)) (Unitization ℂ E) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0
    let PI_ext : Matrix (Fin (K + K)) (Fin (K + K)) (Unitization ℂ I) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag PI 1) 0
    let V0 := VI.map (Unitization.fstStarAlgHom ℂ I)
    have hV0_1 : V0ᴴ * V0 = 1 := by
      rw [← matrix_map_conjTranspose, ← matrix_map_mul, hVI1, matrix_map_one]
    have hV0_2 : V0 * V0ᴴ = 1 := by
      rw [← matrix_map_conjTranspose, ← matrix_map_mul, hVI2, matrix_map_one]
    have hPI_ext_fst :
        PI_ext.map (Unitization.fstStarAlgHom ℂ I) =
          QI.map (Unitization.fstStarAlgHom ℂ I) := by
      dsimp only [PI_ext, QI]
      rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
        Matrix.map_finBlockDiag, hPI_fst]
    have hQI_inl :
        (QI.map (Unitization.fstStarAlgHom ℂ I)).map (StarAlgHom.ofId ℂ (Unitization ℂ I)) =
          QI := by
      dsimp only [QI]
      have hbp : ((blockProj n I).map (Unitization.fstStarAlgHom ℂ I)).map
          (StarAlgHom.ofId ℂ (Unitization ℂ I)) = blockProj n I :=
        Matrix.ext fun i j ↦ by
          simp [Unitization.fstStarAlgHom_apply, StarAlgHom.ofId_apply,
            Unitization.algebraMap_eq_inl, (blockProj_apply_eq_inl_fst n I i j).symm]
      rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
        Matrix.map_finBlockDiag, matrix_map_zero _ (map_zero _), matrix_map_zero _ (map_zero _),
        matrix_map_one, matrix_map_one, hbp]
    have hV0_comm :
        V0 * (QI.map (Unitization.fstStarAlgHom ℂ I)) * V0ᴴ =
          QI.map (Unitization.fstStarAlgHom ℂ I) := by
      have h := congrArg (Matrix.map · (Unitization.fstStarAlgHom ℂ I)) hVIconj
      rwa [matrix_map_mul, matrix_map_mul, matrix_map_conjTranspose, hPI_ext_fst] at h
    let VI' := (V0ᴴ).map (StarAlgHom.ofId ℂ (Unitization ℂ I)) * VI
    have hVI'_1 : VI'ᴴ * VI' = 1 := by
      calc VI'ᴴ * VI'
          = VIᴴ * ((V0.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) *
              (V0ᴴ.map (StarAlgHom.ofId ℂ (Unitization ℂ I)))) * VI := by
            simp [VI', Matrix.conjTranspose_mul, matrix_map_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [← matrix_map_mul, hV0_2, matrix_map_one, Matrix.mul_one, hVI1]
    have hVI'_2 : VI' * VI'ᴴ = 1 := by
      calc VI' * VI'ᴴ
          = (V0ᴴ.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) * (VI * VIᴴ) *
              (V0.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) := by
            simp [VI', Matrix.conjTranspose_mul, matrix_map_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hVI2, Matrix.mul_one, ← matrix_map_mul, hV0_1, matrix_map_one]
    have hVI'_conj : VI' * PI_ext * VI'ᴴ = QI := by
      calc VI' * PI_ext * VI'ᴴ
          = (V0ᴴ.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) * (VI * PI_ext * VIᴴ) *
              (V0.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) := by
            simp [VI', Matrix.conjTranspose_mul, matrix_map_conjTranspose, Matrix.mul_assoc]
        _ = (V0ᴴ.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) * QI *
              (V0.map (StarAlgHom.ofId ℂ (Unitization ℂ I))) := by rw [hVIconj]
        _ = (V0ᴴ * (QI.map (Unitization.fstStarAlgHom ℂ I)) * V0).map
              (StarAlgHom.ofId ℂ (Unitization ℂ I)) := by
            rw [matrix_map_mul, matrix_map_mul, hQI_inl]
        _ = (QI.map (Unitization.fstStarAlgHom ℂ I)).map
              (StarAlgHom.ofId ℂ (Unitization ℂ I)) := by
            congr 1
            calc V0ᴴ * (QI.map (Unitization.fstStarAlgHom ℂ I)) * V0
                = V0ᴴ * (V0 * (QI.map (Unitization.fstStarAlgHom ℂ I)) * V0ᴴ) * V0 := by
                    rw [hV0_comm]
              _ = (V0ᴴ * V0) * (QI.map (Unitization.fstStarAlgHom ℂ I)) * (V0ᴴ * V0) := by
                    simp only [Matrix.mul_assoc]
              _ = QI.map (Unitization.fstStarAlgHom ℂ I) := by
                    rw [hV0_1, Matrix.one_mul, Matrix.mul_one]
        _ = QI := hQI_inl
    have hVI'_fst : VI'.map (Unitization.fstStarAlgHom ℂ I) = 1 := by
      rw [show VI' = (V0ᴴ).map (StarAlgHom.ofId ℂ (Unitization ℂ I)) * VI from rfl,
        matrix_map_mul]
      have h1 :
          ((V0ᴴ).map (StarAlgHom.ofId ℂ (Unitization ℂ I))).map
            (Unitization.fstStarAlgHom ℂ I) = V0ᴴ :=
        Matrix.ext fun a b ↦ by simp [Unitization.algebraMap_eq_inl]
      rw [h1, hV0_1]
    let VE := VI'.map (Unitization.starMap j)
    have hVE1 : VEᴴ * VE = 1 := by
      rw [← matrix_map_conjTranspose, ← matrix_map_mul, hVI'_1, matrix_map_one]
    have hVE2 : VE * VEᴴ = 1 := by
      rw [← matrix_map_conjTranspose, ← matrix_map_mul, hVI'_2, matrix_map_one]
    have hVE_q : VE.map (Unitization.starMap q) = 1 := by
      have hqj : (Unitization.starMap q).comp (Unitization.starMap j) =
          (StarAlgHom.ofId ℂ (Unitization ℂ Q)).comp (Unitization.fstStarAlgHom ℂ I) := by
        refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
        change Unitization.starMap q (Unitization.starMap j (Unitization.inr a)) =
          StarAlgHom.ofId ℂ (Unitization ℂ Q)
            (Unitization.fstStarAlgHom ℂ I (Unitization.inr a))
        simp [(hexact (j a)).mpr ⟨a, rfl⟩]
      have hcomp : VE.map (Unitization.starMap q) =
          (VI'.map (Unitization.fstStarAlgHom ℂ I)).map
            (StarAlgHom.ofId ℂ (Unitization ℂ Q)) :=
        Matrix.ext fun a b ↦ DFunLike.congr_fun hqj (VI' a b)
      rw [hcomp, hVI'_fst, matrix_map_one]
    let W_ext : Matrix (Fin (K + K)) (Fin (K + K)) (Unitization ℂ E) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (unitaryToMatrix W) 1) 1
    have hW_ext1 : W_extᴴ * W_ext = 1 := by
      dsimp only [W_ext]
      rw [finBlockDiag_conjTranspose, finBlockDiag_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_one, finBlockDiag_mul, finBlockDiag_mul,
        unitaryToMatrix_conjTranspose_mul, Matrix.one_mul, finBlockDiag_one, Matrix.one_mul,
        finBlockDiag_one]
    have hW_ext2 : W_ext * W_extᴴ = 1 := by
      dsimp only [W_ext]
      rw [finBlockDiag_conjTranspose, finBlockDiag_conjTranspose, Matrix.conjTranspose_one,
        Matrix.conjTranspose_one, finBlockDiag_mul, finBlockDiag_mul,
        unitaryToMatrix_mul_conjTranspose, Matrix.one_mul, finBlockDiag_one, Matrix.one_mul,
        finBlockDiag_one]
    let T := VE * W_ext
    have hT1 : Tᴴ * T = 1 := by
      calc Tᴴ * T = W_extᴴ * (VEᴴ * VE) * W_ext := by
            simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hVE1, Matrix.mul_one, hW_ext1]
    have hT2 : T * Tᴴ = 1 := by
      calc T * Tᴴ = VE * (W_ext * W_extᴴ) * VEᴴ := by
            simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW_ext2, Matrix.mul_one, hVE2]
    have hT_comm : T * QE = QE * T := by
      have h1 : T * QE * Tᴴ = QE := by
        have hQE_j : QI.map (Unitization.starMap j) = QE := by
          have hz : (0 : Matrix (Fin K) (Fin K) (Unitization ℂ I)).map
              (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
          rw [show QI = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n I) 1) 0 from rfl,
            Matrix.map_finBlockDiag, hz, Matrix.map_finBlockDiag, blockProj_map_starMap,
            matrix_map_one]
        have hPIe_j : PI_ext.map (Unitization.starMap j) = W_ext * QE * W_extᴴ := by
          have hz : (0 : Matrix (Fin K) (Fin K) (Unitization ℂ I)).map
              (Unitization.starMap j) = 0 := Matrix.ext fun _ _ ↦ by simp
          rw [show PI_ext = Matrix.finBlockDiag (Matrix.finBlockDiag PI 1) 0 from rfl,
            Matrix.map_finBlockDiag, hz, Matrix.map_finBlockDiag, hPI_map, matrix_map_one]
          dsimp only [W_ext, QE]
          rw [finBlockDiag_conjTranspose, finBlockDiag_conjTranspose, Matrix.conjTranspose_one,
            Matrix.conjTranspose_one, finBlockDiag_mul, finBlockDiag_mul, finBlockDiag_mul,
            finBlockDiag_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul]
        calc T * QE * Tᴴ = VE * (W_ext * QE * W_extᴴ) * VEᴴ := by
              simp [T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (VI' * PI_ext * VI'ᴴ).map (Unitization.starMap j) := by
              rw [matrix_map_mul, matrix_map_mul, matrix_map_conjTranspose, hPIe_j]
          _ = QE := by rw [hVI'_conj, hQE_j]
      calc T * QE = (T * QE * Tᴴ) * T := by rw [Matrix.mul_assoc (T * QE), hT1, Matrix.mul_one]
        _ = QE * T := by rw [h1]
    let ι : Fin (n + m) ↪ Fin (K + K) :=
      ⟨Fin.addCases (fun i ↦ Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)))
          (fun j ↦ Fin.castAdd K (Fin.natAdd (n + n) j)), by
        intro a b hab
        refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a hab
        · intro h; simp only [Fin.addCases_left] at h
          have h1 := Fin.castAdd_injective _ _
            (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h))
          rw [h1]
        · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
          have h1 := congrArg Fin.val (Fin.castAdd_injective _ _ h)
          simp at h1; omega
        · intro h; simp only [Fin.addCases_left, Fin.addCases_right] at h
          have h1 := congrArg Fin.val (Fin.castAdd_injective _ _ h)
          simp at h1; omega
        · intro h; simp only [Fin.addCases_right] at h
          have h1 := Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ h)
          rw [h1]⟩
    have hQE_diag : ∀ a b, QE a b = if a = b ∧ a ∈ Set.range ι then 1 else 0 := fun a b ↦ by
      have hι_left (i : Fin n) :
          ι (Fin.castAdd m i) = Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)) := by
        rw [show ι (Fin.castAdd m i) = Fin.addCases
          (fun i ↦ Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)))
          (fun j ↦ Fin.castAdd K (Fin.natAdd (n + n) j)) (Fin.castAdd m i) from rfl,
          Fin.addCases_left]
      have hι_right (j : Fin m) :
          ι (Fin.natAdd n j) = Fin.castAdd K (Fin.natAdd (n + n) j) := by
        rw [show ι (Fin.natAdd n j) = Fin.addCases
          (fun i ↦ Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)))
          (fun j ↦ Fin.castAdd K (Fin.natAdd (n + n) j)) (Fin.natAdd n j) from rfl,
          Fin.addCases_right]
      have hmem_iff (x : Fin (K + K)) : x ∈ Set.range ι ↔
          x.val < n ∨ (n + n ≤ x.val ∧ x.val < K) := by
        constructor
        · rintro ⟨y, rfl⟩
          refine Fin.addCases (fun i ↦ Or.inl ?_) (fun j ↦ Or.inr ⟨?_, ?_⟩) y
          · rw [hι_left]; simp [i.isLt]
          · rw [hι_right]; simp
          · rw [hι_right]; simp [K, j.isLt]
        · intro hx
          rcases hx with h1 | ⟨h1, h2⟩
          · exact ⟨Fin.castAdd m ⟨x.val, h1⟩, by rw [hι_left]; exact Fin.ext (by simp)⟩
          · exact ⟨Fin.natAdd n ⟨x.val - (n + n), by omega⟩, by
              rw [hι_right]; exact Fin.ext (by simp; omega)⟩
      refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
        (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
      · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁)
          (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b₁) a₁
        · refine Fin.addCases (fun p₁ ↦ Fin.addCases (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) j₁)
            (fun p₂ ↦ Fin.addCases (fun q₁ ↦ ?_) (fun q₂ ↦ ?_) j₁) i₁
          · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
              Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
              blockProj_def, Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply]
            have hmem : Fin.castAdd K (Fin.castAdd m (Fin.castAdd n p₁)) ∈ Set.range ι :=
              ⟨Fin.castAdd m p₁, hι_left p₁⟩
            by_cases hpq : p₁ = q₁
            · subst hpq; simp [hmem]
            · have hne : Fin.castAdd K (Fin.castAdd m (Fin.castAdd n p₁)) ≠
                  Fin.castAdd K (Fin.castAdd m (Fin.castAdd n q₁)) :=
                fun h ↦ hpq (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _
                  (Fin.castAdd_injective _ _ h)))
              simp only [hpq, hne, false_and, ↓reduceIte]
          · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
              Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
              blockProj_def, Matrix.finBlockDiag_castAdd_natAdd]
            have hne : Fin.castAdd K (Fin.castAdd m (Fin.castAdd n p₁)) ≠
                Fin.castAdd K (Fin.castAdd m (Fin.natAdd n q₂)) := fun h ↦
              fin_castAdd_ne_natAdd p₁ q₂ (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h))
            simp only [hne, false_and, ↓reduceIte]
          · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
              Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
              blockProj_def, Matrix.finBlockDiag_natAdd_castAdd]
            have hne : Fin.castAdd K (Fin.castAdd m (Fin.natAdd n p₂)) ≠
                Fin.castAdd K (Fin.castAdd m (Fin.castAdd n q₁)) := fun h ↦
              fin_castAdd_ne_natAdd q₁ p₂
                (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)).symm
            simp only [hne, false_and, ↓reduceIte]
          · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
              Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
              blockProj_def, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply]
            have hnot : Fin.castAdd K (Fin.castAdd m (Fin.natAdd n p₂)) ∉ Set.range ι := by
              rw [hmem_iff]; simp
            simp only [hnot, and_false, ↓reduceIte]
        · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
            Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_natAdd]
          have hne : Fin.castAdd K (Fin.castAdd m i₁) ≠ Fin.castAdd K (Fin.natAdd (n + n) j₂) :=
            fun h ↦ fin_castAdd_ne_natAdd i₁ j₂ (Fin.castAdd_injective _ _ h)
          simp only [hne, false_and, ↓reduceIte]
        · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
            Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
          have hne : Fin.castAdd K (Fin.natAdd (n + n) i₂) ≠ Fin.castAdd K (Fin.castAdd m j₁) :=
            fun h ↦ fin_castAdd_ne_natAdd j₁ i₂ (Fin.castAdd_injective _ _ h).symm
          simp only [hne, false_and, ↓reduceIte]
        · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
            Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd,
            Matrix.one_apply]
          have hmem : Fin.castAdd K (Fin.natAdd (n + n) i₂) ∈ Set.range ι :=
            ⟨Fin.natAdd n i₂, hι_right i₂⟩
          by_cases hij : i₂ = j₂
          · subst hij; simp [hmem]
          · have hne : Fin.castAdd K (Fin.natAdd (n + n) i₂) ≠
                Fin.castAdd K (Fin.natAdd (n + n) j₂) :=
              fun h ↦ hij (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ h))
            simp only [hij, hne, false_and, ↓reduceIte]
      · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
          Matrix.finBlockDiag_castAdd_natAdd]
        simp only [fin_castAdd_ne_natAdd, false_and, ↓reduceIte]
      · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
          Matrix.finBlockDiag_natAdd_castAdd]
        simp only [(fin_castAdd_ne_natAdd b₁ a₂).symm, false_and, ↓reduceIte]
      · rw [show QE = Matrix.finBlockDiag (Matrix.finBlockDiag (blockProj n E) 1) 0 from rfl,
          Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply]
        have hnot : Fin.natAdd K a₂ ∉ Set.range ι := by
          rw [hmem_iff]; simp; omega
        simp only [hnot, and_false, ↓reduceIte]
    have hT_off : ∀ a b, (a ∈ Set.range ι ∧ b ∉ Set.range ι) ∨
        (a ∉ Set.range ι ∧ b ∈ Set.range ι) → T a b = 0 := by
      intro a b hab
      have h := congrFun (congrFun hT_comm a) b
      rw [Matrix.mul_apply, Matrix.mul_apply] at h
      simp_rw [hQE_diag] at h
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hl : ∑ x : Fin (K + K), T a x * (if x = b ∧ x ∈ Set.range ι then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            by_cases hxb : x = b
            · subst hxb; simp [hb]
            · simp [hxb]
        have hr : ∑ x : Fin (K + K), (if a = x ∧ a ∈ Set.range ι then 1 else 0) * T x b =
            T a b := by
          rw [Finset.sum_eq_single a]
          · simp [ha]
          · intro x _ hxa; simp [hxa.symm]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        rw [hl, hr] at h; exact h.symm
      · have hl : ∑ x : Fin (K + K), T a x * (if x = b ∧ x ∈ Set.range ι then 1 else 0) =
            T a b := by
          rw [Finset.sum_eq_single b]
          · simp [hb]
          · intro x _ hxb; simp [hxb]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        have hr : ∑ x : Fin (K + K), (if a = x ∧ a ∈ Set.range ι then 1 else 0) * T x b = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [ha]
        rw [hl, hr] at h; exact h
    let TS : Matrix (Fin (n + m)) (Fin (n + m)) (Unitization ℂ E) :=
      Matrix.of fun a b ↦ T (ι a) (ι b)
    have hTS1 : TSᴴ * TS = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 := congrFun (congrFun hT1 (ι a)) (ι b)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have hsum : ∑ c : Fin (K + K), Tᴴ (ι a) c * T c (ι b) =
          ∑ k : Fin (n + m), Tᴴ (ι a) (ι k) * T (ι k) (ι b) := by
        trans ∑ c ∈ Finset.univ.map ι, Tᴴ (ι a) c * T c (ι b)
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
          have hnot : c ∉ Set.range ι := by
            rintro ⟨k, rfl⟩
            exact hc (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
          rw [hT_off c (ι b) (Or.inr ⟨hnot, ⟨b, rfl⟩⟩), mul_zero]
        · exact Finset.sum_map Finset.univ ι (fun c ↦ Tᴴ (ι a) c * T c (ι b))
      rw [hsum] at h1
      simpa [TS, Matrix.conjTranspose_apply, ι.injective.eq_iff] using h1
    have hTS2 : TS * TSᴴ = 1 := by
      refine Matrix.ext fun a b ↦ ?_
      rw [Matrix.mul_apply, Matrix.one_apply]
      have h2 := congrFun (congrFun hT2 (ι a)) (ι b)
      rw [Matrix.mul_apply, Matrix.one_apply] at h2
      have hsum : ∑ c : Fin (K + K), T (ι a) c * Tᴴ c (ι b) =
          ∑ k : Fin (n + m), T (ι a) (ι k) * Tᴴ (ι k) (ι b) := by
        trans ∑ c ∈ Finset.univ.map ι, T (ι a) c * Tᴴ c (ι b)
        · symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
          have hnot : c ∉ Set.range ι := by
            rintro ⟨k, rfl⟩
            exact hc (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
          rw [hT_off (ι a) c (Or.inl ⟨⟨a, rfl⟩, hnot⟩), zero_mul]
        · exact Finset.sum_map Finset.univ ι (fun c ↦ T (ι a) c * Tᴴ c (ι b))
      rw [hsum] at h2
      simpa [TS, Matrix.conjTranspose_apply, ι.injective.eq_iff] using h2
    let uE := matrixToUnitary TS hTS1 hTS2
    refine ⟨k1OfUnitary uE, ?_⟩
    change K1Group.map (Unitization.starMap q) (k1OfUnitary uE) = k1OfUnitary u
    rw [K1Group.map_k1OfUnitary]
    have hq_uE : mapMatrixUnitary (n + m) (Unitization.starMap q) uE =
        blockDiagUnitary u (1 : unitary (CStarMatrix (Fin m) (Fin m) (Unitization ℂ Q))) := by
      have hT_q : T.map (Unitization.starMap q) = W_ext.map (Unitization.starMap q) := by
        rw [show T = VE * W_ext from rfl, matrix_map_mul, hVE_q, Matrix.one_mul]
      have hι_left (i : Fin n) :
          ι (Fin.castAdd m i) = Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)) := by
        rw [show ι (Fin.castAdd m i) = Fin.addCases
          (fun i ↦ Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)))
          (fun j ↦ Fin.castAdd K (Fin.natAdd (n + n) j)) (Fin.castAdd m i) from rfl,
          Fin.addCases_left]
      have hι_right (j : Fin m) :
          ι (Fin.natAdd n j) = Fin.castAdd K (Fin.natAdd (n + n) j) := by
        rw [show ι (Fin.natAdd n j) = Fin.addCases
          (fun i ↦ Fin.castAdd K (Fin.castAdd m (Fin.castAdd n i)))
          (fun j ↦ Fin.castAdd K (Fin.natAdd (n + n) j)) (Fin.natAdd n j) from rfl,
          Fin.addCases_right]
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      have h := congrFun (congrFun hT_q (ι a)) (ι b)
      simp only [Matrix.map_apply] at h
      change Unitization.starMap q (T (ι a) (ι b)) = _
      rw [h]
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
      · rw [hι_left, hι_left, show W_ext = Matrix.finBlockDiag (Matrix.finBlockDiag
            (unitaryToMatrix W) 1) 1 from rfl, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_castAdd, blockDiagUnitary_castAdd_castAdd]
        have hw := congrFun (congrFun (congrArg Subtype.val hW) (Fin.castAdd n i₁))
          (Fin.castAdd n j₁)
        rw [coe_mapMatrixUnitary_apply, blockDiagUnitary_castAdd_castAdd] at hw
        exact hw
      · rw [hι_left, hι_right, show W_ext = Matrix.finBlockDiag (Matrix.finBlockDiag
            (unitaryToMatrix W) 1) 1 from rfl, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_natAdd, blockDiagUnitary_castAdd_natAdd, map_zero]
      · rw [hι_right, hι_left, show W_ext = Matrix.finBlockDiag (Matrix.finBlockDiag
            (unitaryToMatrix W) 1) 1 from rfl, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_castAdd, blockDiagUnitary_natAdd_castAdd, map_zero]
      · rw [hι_right, hι_right, show W_ext = Matrix.finBlockDiag (Matrix.finBlockDiag
            (unitaryToMatrix W) 1) 1 from rfl, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_natAdd, blockDiagUnitary_natAdd_natAdd, OneMemClass.coe_one,
          Matrix.one_apply, CStarMatrix.one_apply]
        split_ifs <;> simp
    rw [hq_uE, k1OfUnitary_blockDiag, k1OfUnitary_one, add_zero]
  · rintro ⟨y, rfl⟩
    refine K1Group.ind (fun {n} v ↦ ?_) y
    change NonUnitalK1.indexMap hj hq hexact
      (K1Group.map (Unitization.starMap q) (k1OfUnitary v)) = 0
    rw [K1Group.map_k1OfUnitary, NonUnitalK1.indexMap_k1OfUnitary]
    let W := blockDiagUnitary v v⁻¹
    have hW : mapMatrixUnitary (n + n) (Unitization.starMap q) W =
        blockDiagUnitary (mapMatrixUnitary n (Unitization.starMap q) v)
          (mapMatrixUnitary n (Unitization.starMap q) v)⁻¹ := by
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      rw [coe_mapMatrixUnitary_apply]
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
      · rw [show W = blockDiagUnitary v v⁻¹ from rfl, blockDiagUnitary_castAdd_castAdd,
          blockDiagUnitary_castAdd_castAdd, coe_mapMatrixUnitary_apply]
      · rw [show W = blockDiagUnitary v v⁻¹ from rfl, blockDiagUnitary_castAdd_natAdd,
          blockDiagUnitary_castAdd_natAdd, map_zero]
      · rw [show W = blockDiagUnitary v v⁻¹ from rfl, blockDiagUnitary_natAdd_castAdd,
          blockDiagUnitary_natAdd_castAdd, map_zero]
      · rw [show W = blockDiagUnitary v v⁻¹ from rfl, blockDiagUnitary_natAdd_natAdd,
          blockDiagUnitary_natAdd_natAdd]
        have hinv : mapMatrixUnitary n (Unitization.starMap q) v⁻¹ =
            (mapMatrixUnitary n (Unitization.starMap q) v)⁻¹ :=
          map_inv (Unitary.mapStarAlgHom (matrixMapStarAlgHom n (Unitization.starMap q))) v
        rw [← hinv, coe_mapMatrixUnitary_apply]
    have hP_map : (blockProj n I).map (Unitization.starMap j) =
        unitaryToMatrix W * blockProj n E * (unitaryToMatrix W)ᴴ := by
      rw [blockProj_map_starMap, show W = blockDiagUnitary v v⁻¹ from rfl,
        unitaryToMatrix_blockDiag, unitaryToMatrix_inv, blockProj_def,
        finBlockDiag_conjTranspose, finBlockDiag_mul, finBlockDiag_mul,
        Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, unitaryToMatrix_mul_conjTranspose]
    rw [indexUnitary_eq_of_lift hj hq hexact hW (isStarProjection_blockProj n I) hP_map rfl]
    apply NonUnitalK0.ext; exact sub_self _

private def indexPerm (N r m : ℕ) (hrN : r ≤ N) :
    Fin (((N + m) + (N + m)) + ((N - r) + (N - r))) ≃
      Fin (((N + m) + (N - r)) + ((N + m) + (N - r))) where
  toFun a :=
    if h1 : a.val < r then ⟨a.val, by omega⟩
    else if h2 : a.val < N then ⟨((N + m) + (N - r)) + (a.val - r), by omega⟩
    else if h3 : a.val < N + m then ⟨r + (a.val - N), by omega⟩
    else if h4 : a.val < (N + m) + (N + m) then
      ⟨((N + m) + (N - r)) + (N - r) + (a.val - (N + m)), by omega⟩
    else ⟨(r + m) + (a.val - ((N + m) + (N + m))), by omega⟩
  invFun b :=
    if h1 : b.val < r then ⟨b.val, by omega⟩
    else if h2 : b.val < r + m then ⟨N + (b.val - r), by omega⟩
    else if h3 : b.val < (N + m) + (N - r) then ⟨((N + m) + (N + m)) + (b.val - (r + m)), by omega⟩
    else if h4 : b.val < ((N + m) + (N - r)) + (N - r) then
      ⟨r + (b.val - ((N + m) + (N - r))), by omega⟩
    else ⟨(N + m) + (b.val - (((N + m) + (N - r)) + (N - r))), by omega⟩
  left_inv a := by
    apply Fin.ext
    by_cases h1 : a.val < r
    · simp [h1]
    · by_cases h2 : a.val < N
      · simp only [h1, h2, ↓reduceDIte]
        have c1 : ¬ ((N + m) + (N - r)) + (a.val - r) < r := by omega
        have c2 : ¬ ((N + m) + (N - r)) + (a.val - r) < r + m := by omega
        have c3 : ¬ ((N + m) + (N - r)) + (a.val - r) < (N + m) + (N - r) := by omega
        have c4 : ((N + m) + (N - r)) + (a.val - r) < ((N + m) + (N - r)) + (N - r) := by omega
        simp only [c1, c2, c3, c4, ↓reduceDIte]; omega
      · by_cases h3 : a.val < N + m
        · simp only [h1, h2, h3, ↓reduceDIte]
          have c1 : ¬ r + (a.val - N) < r := by omega
          have c2 : r + (a.val - N) < r + m := by omega
          simp only [c1, c2, ↓reduceDIte]; omega
        · by_cases h4 : a.val < (N + m) + (N + m)
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have c1 : ¬ ((N + m) + (N - r)) + (N - r) + (a.val - (N + m)) < r := by omega
            have c2 : ¬ ((N + m) + (N - r)) + (N - r) + (a.val - (N + m)) < r + m := by omega
            have c3 : ¬ ((N + m) + (N - r)) + (N - r) + (a.val - (N + m)) < (N + m) + (N - r) := by
              omega
            have c4 : ¬ ((N + m) + (N - r)) + (N - r) + (a.val - (N + m)) <
                ((N + m) + (N - r)) + (N - r) := by omega
            simp only [c1, c2, c3, c4, ↓reduceDIte]; omega
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have c1 : ¬ (r + m) + (a.val - ((N + m) + (N + m))) < r := by omega
            have c2 : ¬ (r + m) + (a.val - ((N + m) + (N + m))) < r + m := by omega
            have c3 : (r + m) + (a.val - ((N + m) + (N + m))) < (N + m) + (N - r) := by omega
            simp only [c1, c2, c3, ↓reduceDIte]; omega
  right_inv b := by
    apply Fin.ext
    by_cases h1 : b.val < r
    · simp [h1]
    · by_cases h2 : b.val < r + m
      · simp only [h1, h2, ↓reduceDIte]
        have c1 : ¬ N + (b.val - r) < r := by omega
        have c2 : ¬ N + (b.val - r) < N := by omega
        have c3 : N + (b.val - r) < N + m := by omega
        simp only [c1, c2, c3, ↓reduceDIte]; omega
      · by_cases h3 : b.val < (N + m) + (N - r)
        · simp only [h1, h2, h3, ↓reduceDIte]
          have c1 : ¬ ((N + m) + (N + m)) + (b.val - (r + m)) < r := by omega
          have c2 : ¬ ((N + m) + (N + m)) + (b.val - (r + m)) < N := by omega
          have c3 : ¬ ((N + m) + (N + m)) + (b.val - (r + m)) < N + m := by omega
          have c4 : ¬ ((N + m) + (N + m)) + (b.val - (r + m)) < (N + m) + (N + m) := by omega
          simp only [c1, c2, c3, c4, ↓reduceDIte]; omega
        · by_cases h4 : b.val < ((N + m) + (N - r)) + (N - r)
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have c1 : ¬ r + (b.val - ((N + m) + (N - r))) < r := by omega
            have c2 : r + (b.val - ((N + m) + (N - r))) < N := by omega
            simp only [c1, c2, ↓reduceDIte]; omega
          · simp only [h1, h2, h3, h4, ↓reduceDIte]
            have c1 : ¬ (N + m) + (b.val - (((N + m) + (N - r)) + (N - r))) < r := by omega
            have c2 : ¬ (N + m) + (b.val - (((N + m) + (N - r)) + (N - r))) < N := by omega
            have c3 : ¬ (N + m) + (b.val - (((N + m) + (N - r)) + (N - r))) < N + m := by omega
            have c4 : (N + m) + (b.val - (((N + m) + (N - r)) + (N - r))) < (N + m) + (N + m) := by
              omega
            simp only [c1, c2, c3, c4, ↓reduceDIte]; omega

private lemma indexPerm_lt_iff {N r m : ℕ} (hrN : r ≤ N)
    (a : Fin (((N + m) + (N + m)) + ((N - r) + (N - r)))) :
    (indexPerm N r m hrN a).val < (N + m) + (N - r) ↔
      a.val < r ∨ (N ≤ a.val ∧ a.val < N + m) ∨ (N + m) + (N + m) ≤ a.val := by
  dsimp only [indexPerm, Equiv.coe_fn_mk]
  by_cases h1 : a.val < r
  · simp only [h1, ↓reduceDIte]; exact iff_of_true (by omega) (Or.inl trivial)
  · by_cases h2 : a.val < N
    · simp only [h1, h2, ↓reduceDIte]
      exact iff_of_false (by omega) (by rintro (h | ⟨h, _⟩ | h) <;> omega)
    · by_cases h3 : a.val < N + m
      · simp only [h1, h2, h3, ↓reduceDIte]
        exact iff_of_true (by omega) (Or.inr (Or.inl ⟨by omega, trivial⟩))
      · by_cases h4 : a.val < (N + m) + (N + m)
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          exact iff_of_false (by omega) (by rintro (h | ⟨h, _⟩ | h) <;> omega)
        · simp only [h1, h2, h3, h4, ↓reduceDIte]
          exact iff_of_true (by omega) (Or.inr (Or.inr (by omega)))

private lemma scalarProjBlock_apply {A : Type*} [NonUnitalCStarAlgebra A]
    {N r m : ℕ} (hrN : r ≤ N)
    (a b : Fin (((N + m) + (N + m)) + ((N - r) + (N - r)))) :
    Matrix.finBlockDiag (Matrix.finBlockDiag
      (Matrix.finBlockDiag ((scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ A)))
        (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A)))
      (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ A)))
      (1 : Matrix (Fin ((N - r) + (N - r))) (Fin ((N - r) + (N - r))) (Unitization ℂ A)) a b =
    if a = b ∧ (indexPerm N r m hrN a).val < (N + m) + (N - r) then 1 else 0 := by
  simp only [indexPerm_lt_iff hrN]
  refine Fin.addCases (fun a₁ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b)
    (fun a₂ ↦ Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b) a
  · refine Fin.addCases (fun c₁ ↦ Fin.addCases (fun d₁ ↦ ?_) (fun d₂ ↦ ?_) b₁)
      (fun c₂ ↦ Fin.addCases (fun d₁ ↦ ?_) (fun d₂ ↦ ?_) b₁) a₁
    · refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d₁)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) d₁) c₁
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_castAdd, Matrix.map_apply]
        change StarAlgHom.ofId ℂ (Unitization ℂ A) ((Matrix.diagonal fun i : Fin N ↦
            if i.val < r then (1 : ℂ) else 0) i₁ j₁) = _
        rw [Matrix.diagonal_apply]
        have hcond : ((Fin.castAdd ((N - r) + (N - r))
              (Fin.castAdd (N + m) (Fin.castAdd m i₁))).val < r ∨
            (N ≤ (Fin.castAdd ((N - r) + (N - r))
              (Fin.castAdd (N + m) (Fin.castAdd m i₁))).val ∧
              (Fin.castAdd ((N - r) + (N - r))
                (Fin.castAdd (N + m) (Fin.castAdd m i₁))).val < N + m) ∨
            (N + m) + (N + m) ≤ (Fin.castAdd ((N - r) + (N - r))
              (Fin.castAdd (N + m) (Fin.castAdd m i₁))).val) ↔ i₁.val < r := by simp; omega
        by_cases hij : i₁ = j₁
        · subst hij
          simp only [↓reduceIte, hcond, true_and]
          split_ifs <;> simp [Unitization.algebraMap_eq_inl]
        · have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.castAdd m i₁)) ≠
              Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.castAdd m j₁)) :=
            fun h ↦ hij (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _
              (Fin.castAdd_injective _ _ h)))
          simp only [hij, hne, false_and, ↓reduceIte, map_zero]
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_natAdd]
        have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.castAdd m i₁)) ≠
            Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.natAdd N j₂)) := fun h ↦
          fin_castAdd_ne_natAdd i₁ j₂ (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h))
        simp only [hne, false_and, ↓reduceIte]
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_castAdd]
        have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.natAdd N i₂)) ≠
            Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.castAdd m j₁)) := fun h ↦
          fin_castAdd_ne_natAdd j₁ i₂ (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ h)).symm
        simp only [hne, false_and, ↓reduceIte]
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply]
        by_cases hij : i₂ = j₂
        · subst hij; simp
        · have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.natAdd N i₂)) ≠
              Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) (Fin.natAdd N j₂)) :=
            fun h ↦ hij (Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _
              (Fin.castAdd_injective _ _ h)))
          simp only [hij, hne, false_and, ↓reduceIte]
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_natAdd]
      have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) c₁) ≠
          Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) d₂) := fun h ↦
        fin_castAdd_ne_natAdd c₁ d₂ (Fin.castAdd_injective _ _ h)
      simp only [hne, false_and, ↓reduceIte]
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
      have hne : Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) c₂) ≠
          Fin.castAdd ((N - r) + (N - r)) (Fin.castAdd (N + m) d₁) := fun h ↦
        fin_castAdd_ne_natAdd d₁ c₂ (Fin.castAdd_injective _ _ h).symm
      simp only [hne, false_and, ↓reduceIte]
    · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.zero_apply]
      have hno : ¬ ((Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) c₂)).val < r ∨
          (N ≤ (Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) c₂)).val ∧
            (Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) c₂)).val < N + m) ∨
          (N + m) + (N + m) ≤ (Fin.castAdd ((N - r) + (N - r)) (Fin.natAdd (N + m) c₂)).val) := by
        simp; omega
      simp only [hno, and_false, ↓reduceIte]
  · rw [Matrix.finBlockDiag_castAdd_natAdd]
    simp only [fin_castAdd_ne_natAdd, false_and, ↓reduceIte]
  · rw [Matrix.finBlockDiag_natAdd_castAdd]
    simp only [(fin_castAdd_ne_natAdd b₁ a₂).symm, false_and, ↓reduceIte]
  · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply]
    by_cases hab : a₂ = b₂
    · subst hab; simp
    · have hne : Fin.natAdd ((N + m) + (N + m)) a₂ ≠ Fin.natAdd ((N + m) + (N + m)) b₂ :=
        fun h ↦ hab (Fin.natAdd_injective _ _ h)
      simp only [hab, hne, false_and, ↓reduceIte]

private lemma reindex_scalarProj_block (A : Type*) [NonUnitalCStarAlgebra A]
    {N r m : ℕ} (hrN : r ≤ N) :
    Matrix.reindex (indexPerm N r m hrN) (indexPerm N r m hrN)
      (Matrix.finBlockDiag (Matrix.finBlockDiag
        (Matrix.finBlockDiag ((scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ A)))
          (1 : Matrix (Fin m) (Fin m) (Unitization ℂ A)))
        (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ A)))
        (1 : Matrix (Fin ((N - r) + (N - r))) (Fin ((N - r) + (N - r))) (Unitization ℂ A))) =
      blockProj ((N + m) + (N - r)) A := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, scalarProjBlock_apply hrN,
    Equiv.apply_symm_apply]
  simp only [(indexPerm N r m hrN).symm.injective.eq_iff]
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
  · simp only [blockProj_def, Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply,
      Fin.val_castAdd, i₁.isLt, and_true]
    by_cases hij : i₁ = j₁
    · subst hij; simp
    · have hne : Fin.castAdd (N + m + (N - r)) i₁ ≠ Fin.castAdd (N + m + (N - r)) j₁ :=
        fun h ↦ hij (Fin.castAdd_injective _ _ h)
      simp only [hij, hne, ↓reduceIte]
  · simp only [blockProj_def, Matrix.finBlockDiag_castAdd_natAdd]
    simp only [fin_castAdd_ne_natAdd, false_and, ↓reduceIte]
  · simp only [blockProj_def, Matrix.finBlockDiag_natAdd_castAdd]
    simp only [(fin_castAdd_ne_natAdd j₁ i₂).symm, false_and, ↓reduceIte]
  · simp only [blockProj_def, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply,
      Fin.val_natAdd, show ¬ (N + m + (N - r) + i₂.val < N + m + (N - r)) by omega,
      and_false, ↓reduceIte]

private def indexSwapFour (k : ℕ) :
    Fin ((k + k) + (k + k)) ≃ Fin ((k + k) + (k + k)) where
  toFun := Fin.addCases
    (Fin.addCases (fun i ↦ Fin.castAdd (k + k) (Fin.castAdd k i))
      (fun i ↦ Fin.natAdd (k + k) (Fin.natAdd k i)))
    (Fin.addCases (fun i ↦ Fin.castAdd (k + k) (Fin.natAdd k i))
      (fun i ↦ Fin.natAdd (k + k) (Fin.castAdd k i)))
  invFun := Fin.addCases
    (Fin.addCases (fun i ↦ Fin.castAdd (k + k) (Fin.castAdd k i))
      (fun i ↦ Fin.natAdd (k + k) (Fin.castAdd k i)))
    (Fin.addCases (fun i ↦ Fin.natAdd (k + k) (Fin.natAdd k i))
      (fun i ↦ Fin.castAdd (k + k) (Fin.natAdd k i)))
  left_inv a := by
    refine Fin.addCases (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_))
      (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)) a <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv a := by
    refine Fin.addCases (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_))
      (Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)) a <;>
      simp only [Fin.addCases_left, Fin.addCases_right]

private lemma reindex_blockProj_diag (A : Type*) [NonUnitalCStarAlgebra A] (k : ℕ) :
    Matrix.reindex (indexSwapFour k) (indexSwapFour k)
      (Matrix.finBlockDiag (blockProj k A) (blockProj k A)) = blockProj (k + k) A := by
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  refine Fin.addCases (Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_))
    (Fin.addCases (fun i₃ ↦ ?_) (fun i₄ ↦ ?_)) a <;>
  refine Fin.addCases (Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_))
    (Fin.addCases (fun j₃ ↦ ?_) (fun j₄ ↦ ?_)) b <;>
  (dsimp only [indexSwapFour, Equiv.coe_fn_symm_mk]
   simp only [Fin.addCases_left, Fin.addCases_right, blockProj_def,
     Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_natAdd,
     Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd,
     Matrix.zero_apply, Matrix.one_apply])
  · by_cases h : i₁ = j₁
    · subst h; simp
    · have hne : Fin.castAdd k i₁ ≠ Fin.castAdd k j₁ :=
        fun heq ↦ h (Fin.castAdd_injective _ _ heq)
      simp only [h, hne, ↓reduceIte]
  · simp only [fin_castAdd_ne_natAdd, ↓reduceIte]
  · simp only [(fin_castAdd_ne_natAdd j₁ i₂).symm, ↓reduceIte]
  · by_cases h : i₂ = j₂
    · subst h; simp
    · have hne : Fin.natAdd k i₂ ≠ Fin.natAdd k j₂ :=
        fun heq ↦ h (Fin.natAdd_injective _ _ heq)
      simp only [h, hne, ↓reduceIte]

/-- **Exactness at $K_0(I)$**: $\ker j_* = \mathrm{range}\, \partial_1$. -/
theorem NonUnitalK0.ker_map_eq_range_indexMap {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK0 I) :
    NonUnitalK0.map j x = 0 ↔ x ∈ Set.range (NonUnitalK1.indexMap hj hq hexact) := by
  let _ : PartialOrder (Unitization ℂ Q) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ Q) := CStarAlgebra.spectralOrderedRing _
  constructor
  · intro hjx
    obtain ⟨N, r, hrN, P, hP, hPfst, hx⟩ := NonUnitalK0.exists_standard_rep x
    let srI : Matrix (Fin N) (Fin N) (Unitization ℂ I) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ I))
    let srE : Matrix (Fin N) (Fin N) (Unitization ℂ E) :=
      (scalarProjComplex N r).map (StarAlgHom.ofId ℂ (Unitization ℂ E))
    have hsrI : IsStarProjection srI :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ I)) (isStarProjection_scalarProjComplex N r)
    have hsrE : IsStarProjection srE :=
      StarProjection.MatrixProjection.isStarProjection_map_matrix
        (StarAlgHom.ofId ℂ (Unitization ℂ E)) (isStarProjection_scalarProjComplex N r)
    have hsr_j : srI.map (Unitization.starMap j) = srE :=
      Matrix.ext fun _ _ ↦ by
        simp [srI, srE, StarAlgHom.ofId_apply, Unitization.algebraMap_eq_inl]
    have hj_eq : StarProjection.k0OfProj (P.map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) =
        StarProjection.k0OfProj srE hsrE := by
      have hval : (NonUnitalK0.map j x).val = 0 := congrArg NonUnitalK0.val hjx
      change StarProjection.OrderedK0.map (Unitization.starMap j) x.val = 0 at hval
      rw [hx, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at hval
      have hsr_eq : StarProjection.k0OfProj (srI.map (Unitization.starMap j))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hsrI) =
          StarProjection.k0OfProj srE hsrE := by simp only [hsr_j]
      rw [hsr_eq] at hval
      exact sub_eq_zero.mp hval
    obtain ⟨m, hmvN⟩ := orderedK0_eq_implies_padOne_mvN
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) hsrE hj_eq
    obtain ⟨W₀, hW₀1, hW₀2, hW₀conj⟩ := mvN_to_twoByTwo_unitary
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrE (.one _))
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hP) (.one _))
      hmvN.symm
    let d := N - r
    let k := (N + m) + d
    let σ := indexPerm N r m hrN
    let Sbig_I : Matrix (Fin (((N + m) + (N + m)) + (d + d)))
        (Fin (((N + m) + (N + m)) + (d + d))) (Unitization ℂ I) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (Matrix.finBlockDiag srI 1) 0) 1
    let Sbig_E : Matrix (Fin (((N + m) + (N + m)) + (d + d)))
        (Fin (((N + m) + (N + m)) + (d + d))) (Unitization ℂ E) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (Matrix.finBlockDiag srE 1) 0) 1
    let Pbig_I : Matrix (Fin (((N + m) + (N + m)) + (d + d)))
        (Fin (((N + m) + (N + m)) + (d + d))) (Unitization ℂ I) :=
      Matrix.finBlockDiag (Matrix.finBlockDiag (Matrix.finBlockDiag P 1) 0) 1
    let P' := Matrix.reindex σ σ Pbig_I
    have hPbig_I : IsStarProjection Pbig_I :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.one _)) (.zero _))
        (.one _)
    have hP' : IsStarProjection P' := isStarProjection_reindex σ hPbig_I
    let W₁ := Matrix.finBlockDiag W₀
      (1 : Matrix (Fin (d + d)) (Fin (d + d)) (Unitization ℂ E))
    let W := Matrix.reindex σ σ W₁
    have hW₁1 : W₁ᴴ * W₁ = 1 := by
      dsimp only [W₁]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul, hW₀1,
        Matrix.one_mul, finBlockDiag_one]
    have hW₁2 : W₁ * W₁ᴴ = 1 := by
      dsimp only [W₁]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul, hW₀2,
        Matrix.one_mul, finBlockDiag_one]
    have hW1 : Wᴴ * W = 1 := by
      rw [show W = Matrix.reindex σ σ W₁ from rfl, Matrix.conjTranspose_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hW₁1,
        Matrix.submatrix_one_equiv]
    have hW2 : W * Wᴴ = 1 := by
      rw [show W = Matrix.reindex σ σ W₁ from rfl, Matrix.conjTranspose_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hW₁2,
        Matrix.submatrix_one_equiv]
    have hW_conj : W * blockProj k E * Wᴴ = P'.map (Unitization.starMap j) := by
      have hPbig_j : Pbig_I.map (Unitization.starMap j) =
          Matrix.finBlockDiag (Matrix.finBlockDiag
            (Matrix.finBlockDiag (P.map (Unitization.starMap j)) 1) 0) 1 := by
        rw [show Pbig_I = Matrix.finBlockDiag (Matrix.finBlockDiag
            (Matrix.finBlockDiag P 1) 0) 1 from rfl,
          Matrix.map_finBlockDiag, matrix_map_one, Matrix.map_finBlockDiag,
          matrix_map_zero _ (map_zero _), Matrix.map_finBlockDiag, matrix_map_one]
      have hP'_j : P'.map (Unitization.starMap j) =
          Matrix.reindex σ σ (Pbig_I.map (Unitization.starMap j)) := Matrix.ext fun _ _ ↦ rfl
      have hSE : Matrix.reindex σ σ Sbig_E = blockProj k E := reindex_scalarProj_block E hrN
      rw [hP'_j, hPbig_j, show W = Matrix.reindex σ σ W₁ from rfl, ← hSE,
        Matrix.conjTranspose_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      congr 1
      dsimp only [W₁, Sbig_E]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul, finBlockDiag_mul,
        Matrix.mul_one, Matrix.mul_one, hW₀conj]
    have hP'_fst :
        P'.map (Unitization.fstStarAlgHom ℂ I) =
          (blockProj k I).map (Unitization.fstStarAlgHom ℂ I) := by
      have hSI : Matrix.reindex σ σ Sbig_I = blockProj k I := reindex_scalarProj_block I hrN
      have hsrI_fst : srI.map (Unitization.fstStarAlgHom ℂ I) = scalarProjComplex N r :=
        Matrix.ext fun _ _ ↦ by simp [srI, Unitization.algebraMap_eq_inl]
      have hPbig_fst :
          Pbig_I.map (Unitization.fstStarAlgHom ℂ I) =
            Sbig_I.map (Unitization.fstStarAlgHom ℂ I) := by
        dsimp only [Pbig_I, Sbig_I]
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
          Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
          hPfst, hsrI_fst]
      rw [← hSI]
      exact Matrix.ext fun a b ↦ congrFun (congrFun hPbig_fst (σ.symm a)) (σ.symm b)
    have hWq_comm : W.map (Unitization.starMap q) * blockProj k Q =
        blockProj k Q * W.map (Unitization.starMap q) := by
      have hWq1 : (W.map (Unitization.starMap q))ᴴ * W.map (Unitization.starMap q) = 1 := by
        rw [← matrix_map_conjTranspose, ← matrix_map_mul, hW1, matrix_map_one]
      have hP'_qj : (P'.map (Unitization.starMap j)).map (Unitization.starMap q) =
          blockProj k Q := by
        have hqj : (Unitization.starMap q).comp (Unitization.starMap j) =
            (StarAlgHom.ofId ℂ (Unitization ℂ Q)).comp (Unitization.fstStarAlgHom ℂ I) := by
          refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
          change Unitization.starMap q (Unitization.starMap j (Unitization.inr a)) =
            StarAlgHom.ofId ℂ (Unitization ℂ Q)
              (Unitization.fstStarAlgHom ℂ I (Unitization.inr a))
          simp [(hexact (j a)).mpr ⟨a, rfl⟩]
        refine Matrix.ext fun a b ↦ ?_
        have h1 : Unitization.starMap q (Unitization.starMap j (P' a b)) =
            Unitization.inl (P' a b).fst := by
          simpa [Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl] using
            DFunLike.congr_fun hqj (P' a b)
        have h2 := congrFun (congrFun hP'_fst a) b
        simp only [Matrix.map_apply, Unitization.fstStarAlgHom_apply] at h2 ⊢
        rw [h1, h2]
        have h3 := blockProj_apply_eq_inl_fst k Q a b
        have h4 : (blockProj k I a b).fst = (blockProj k Q a b).fst := by
          rw [← unitization_starMap_fst j, ← unitization_starMap_fst q]
          have ha := congrFun (congrFun (blockProj_map_starMap j k) a) b
          have hb := congrFun (congrFun (blockProj_map_starMap q k) a) b
          simp only [Matrix.map_apply] at ha hb
          rw [ha, hb]
        rw [h4, ← h3]
      have hconj_q := congrArg (Matrix.map · (Unitization.starMap q)) hW_conj
      rw [matrix_map_mul, matrix_map_mul, matrix_map_conjTranspose, blockProj_map_starMap,
        hP'_qj] at hconj_q
      calc W.map (Unitization.starMap q) * blockProj k Q
          = (W.map (Unitization.starMap q) * blockProj k Q *
              (W.map (Unitization.starMap q))ᴴ) * W.map (Unitization.starMap q) := by
              rw [Matrix.mul_assoc (W.map (Unitization.starMap q) * blockProj k Q), hWq1,
                Matrix.mul_one]
        _ = blockProj k Q * W.map (Unitization.starMap q) := by rw [hconj_q]
    have hWq_off12 (i j : Fin k) :
        W.map (Unitization.starMap q) (Fin.castAdd k i) (Fin.natAdd k j) = 0 := by
      have h := congrFun (congrFun hWq_comm (Fin.castAdd k i)) (Fin.natAdd k j)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add (a := k) (b := k),
        Fin.sum_univ_add (a := k) (b := k)] at h
      simp only [blockProj_def, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply] at h
      rw [Finset.sum_eq_single i] at h
      · simp only [↓reduceIte, one_mul] at h; exact h.symm
      · intro c _ hci; simp [hci.symm]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have hWq_off21 (i j : Fin k) :
        W.map (Unitization.starMap q) (Fin.natAdd k i) (Fin.castAdd k j) = 0 := by
      have h := congrFun (congrFun hWq_comm (Fin.natAdd k i)) (Fin.castAdd k j)
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add (a := k) (b := k),
        Fin.sum_univ_add (a := k) (b := k)] at h
      simp only [blockProj_def, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.one_apply] at h
      rw [Finset.sum_eq_single j] at h
      · simp only [↓reduceIte, mul_one] at h; exact h
      · intro c _ hcj; simp [hcj]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    let uM : Matrix (Fin k) (Fin k) (Unitization ℂ Q) :=
      Matrix.of fun i j ↦ W.map (Unitization.starMap q) (Fin.castAdd k i) (Fin.castAdd k j)
    let vM : Matrix (Fin k) (Fin k) (Unitization ℂ Q) :=
      Matrix.of fun i j ↦ W.map (Unitization.starMap q) (Fin.natAdd k i) (Fin.natAdd k j)
    have hWq_bd : W.map (Unitization.starMap q) = Matrix.finBlockDiag uM vM := by
      refine Matrix.ext fun a b ↦ ?_
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
      · rw [Matrix.finBlockDiag_castAdd_castAdd]; rfl
      · rw [Matrix.finBlockDiag_castAdd_natAdd]; exact hWq_off12 i₁ j₂
      · rw [Matrix.finBlockDiag_natAdd_castAdd]; exact hWq_off21 i₂ j₁
      · rw [Matrix.finBlockDiag_natAdd_natAdd]; rfl
    have huM1 : uMᴴ * uM = 1 := by
      have h := congrArg (Matrix.map · (Unitization.starMap q)) hW1
      rw [matrix_map_mul, matrix_map_conjTranspose, matrix_map_one, hWq_bd,
        finBlockDiag_conjTranspose, finBlockDiag_mul] at h
      refine Matrix.ext fun i j ↦ ?_
      have hij := congrFun (congrFun h (Fin.castAdd k i)) (Fin.castAdd k j)
      rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply] at hij
      rw [Matrix.one_apply]
      simpa [(Fin.castAdd_injective k k).eq_iff] using hij
    have huM2 : uM * uMᴴ = 1 := by
      have h := congrArg (Matrix.map · (Unitization.starMap q)) hW2
      rw [matrix_map_mul, matrix_map_conjTranspose, matrix_map_one, hWq_bd,
        finBlockDiag_conjTranspose, finBlockDiag_mul] at h
      refine Matrix.ext fun i j ↦ ?_
      have hij := congrFun (congrFun h (Fin.castAdd k i)) (Fin.castAdd k j)
      rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.one_apply] at hij
      rw [Matrix.one_apply]
      simpa [(Fin.castAdd_injective k k).eq_iff] using hij
    let uQ := matrixToUnitary uM huM1 huM2
    let e14 := indexSwapFour k
    let W14 := Matrix.reindex e14 e14
      (Matrix.finBlockDiag W (1 : Matrix (Fin (k + k)) (Fin (k + k)) (Unitization ℂ E)))
    let W34 := Matrix.finBlockDiag
      (1 : Matrix (Fin (k + k)) (Fin (k + k)) (Unitization ℂ E)) Wᴴ
    let WtotM := W14 * W34
    have hW14_1 : W14ᴴ * W14 = 1 := by
      rw [show W14 = Matrix.reindex e14 e14 (Matrix.finBlockDiag W 1) from rfl,
        Matrix.conjTranspose_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul, hW1,
        Matrix.one_mul, finBlockDiag_one, Matrix.submatrix_one_equiv]
    have hW14_2 : W14 * W14ᴴ = 1 := by
      rw [show W14 = Matrix.reindex e14 e14 (Matrix.finBlockDiag W 1) from rfl,
        Matrix.conjTranspose_reindex]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul, hW2,
        Matrix.one_mul, finBlockDiag_one, Matrix.submatrix_one_equiv]
    have hW34_1 : W34ᴴ * W34 = 1 := by
      dsimp only [W34]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        finBlockDiag_mul, Matrix.one_mul, hW2, finBlockDiag_one]
    have hW34_2 : W34 * W34ᴴ = 1 := by
      dsimp only [W34]
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        finBlockDiag_mul, Matrix.one_mul, hW1, finBlockDiag_one]
    have hWtot1 : WtotMᴴ * WtotM = 1 := by
      calc WtotMᴴ * WtotM = W34ᴴ * (W14ᴴ * W14) * W34 := by
            simp [WtotM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW14_1, Matrix.mul_one, hW34_1]
    have hWtot2 : WtotM * WtotMᴴ = 1 := by
      calc WtotM * WtotMᴴ = W14 * (W34 * W34ᴴ) * W14ᴴ := by
            simp [WtotM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW34_2, Matrix.mul_one, hW14_2]
    let Wtot := matrixToUnitary WtotM hWtot1 hWtot2
    let uBig := blockDiagUnitary uQ (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ Q)))
    have hWtot_q : mapMatrixUnitary ((k + k) + (k + k)) (Unitization.starMap q) Wtot =
        blockDiagUnitary uBig uBig⁻¹ := by
      have hv1 : vM * vMᴴ = 1 := by
        have h := congrArg (Matrix.map · (Unitization.starMap q)) hW2
        rw [matrix_map_mul, matrix_map_conjTranspose, matrix_map_one, hWq_bd,
          finBlockDiag_conjTranspose, finBlockDiag_mul] at h
        refine Matrix.ext fun i j ↦ ?_
        have hij := congrFun (congrFun h (Fin.natAdd k i)) (Fin.natAdd k j)
        rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply] at hij
        rw [Matrix.one_apply]
        simpa [(Fin.natAdd_injective k k).eq_iff] using hij
      have hW14q : W14.map (Unitization.starMap q) =
          Matrix.finBlockDiag (Matrix.finBlockDiag uM 1) (Matrix.finBlockDiag 1 vM) := by
        refine Matrix.ext fun a b ↦ ?_
        rw [Matrix.map_apply, show W14 = Matrix.reindex e14 e14 (Matrix.finBlockDiag W 1) from rfl,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        refine Fin.addCases (Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_))
          (Fin.addCases (fun i₃ ↦ ?_) (fun i₄ ↦ ?_)) a <;>
        refine Fin.addCases (Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_))
          (Fin.addCases (fun j₃ ↦ ?_) (fun j₄ ↦ ?_)) b <;>
        (dsimp only [e14, indexSwapFour, Equiv.coe_fn_symm_mk]
         simp only [Fin.addCases_left, Fin.addCases_right, Matrix.finBlockDiag_castAdd_castAdd,
           Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_natAdd_castAdd,
           Matrix.finBlockDiag_natAdd_natAdd, map_zero])
        · rfl
        · exact hWq_off12 i₁ j₄
        · simp only [Matrix.one_apply]
          by_cases h : i₂ = j₂
          · subst h; simp
          · have hne : Fin.castAdd k i₂ ≠ Fin.castAdd k j₂ :=
              fun heq ↦ h (Fin.castAdd_injective _ _ heq)
            simp only [h, hne, ↓reduceIte, map_zero]
        · simp only [Matrix.one_apply, fin_castAdd_ne_natAdd, ↓reduceIte, map_zero]
        · simp only [Matrix.one_apply, (fin_castAdd_ne_natAdd j₂ i₃).symm, ↓reduceIte, map_zero]
        · simp only [Matrix.one_apply]
          by_cases h : i₃ = j₃
          · subst h; simp
          · have hne : Fin.natAdd k i₃ ≠ Fin.natAdd k j₃ :=
              fun heq ↦ h (Fin.natAdd_injective _ _ heq)
            simp only [h, hne, ↓reduceIte, map_zero]
        · exact hWq_off21 i₄ j₁
        · rfl
      have hW34q : W34.map (Unitization.starMap q) =
          Matrix.finBlockDiag (Matrix.finBlockDiag 1 1) (Matrix.finBlockDiag uMᴴ vMᴴ) := by
        rw [show W34 = Matrix.finBlockDiag 1 Wᴴ from rfl, Matrix.map_finBlockDiag, matrix_map_one,
          matrix_map_conjTranspose, hWq_bd, finBlockDiag_conjTranspose, finBlockDiag_one]
      have hprod : WtotM.map (Unitization.starMap q) =
          Matrix.finBlockDiag (Matrix.finBlockDiag uM 1) (Matrix.finBlockDiag uMᴴ 1) := by
        rw [show WtotM = W14 * W34 from rfl, matrix_map_mul, hW14q, hW34q, finBlockDiag_mul,
          finBlockDiag_mul, finBlockDiag_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, hv1]
      have hrhs : unitaryToMatrix (blockDiagUnitary uBig uBig⁻¹) =
          Matrix.finBlockDiag (Matrix.finBlockDiag uM 1) (Matrix.finBlockDiag uMᴴ 1) := by
        have h1 : unitaryToMatrix (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ Q))) =
            1 := Matrix.ext fun a b ↦ by
          change ((1 : CStarMatrix (Fin k) (Fin k) (Unitization ℂ Q)) a b) =
            (1 : Matrix (Fin k) (Fin k) (Unitization ℂ Q)) a b
          rw [CStarMatrix.one_apply, Matrix.one_apply]
        rw [unitaryToMatrix_blockDiag, unitaryToMatrix_inv,
          show uBig = blockDiagUnitary uQ 1 from rfl, unitaryToMatrix_blockDiag,
          finBlockDiag_conjTranspose, h1, Matrix.conjTranspose_one]
        rfl
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      exact congrFun (congrFun (hprod.trans hrhs.symm) a) b
    let Ptot := Matrix.reindex e14 e14 (Matrix.finBlockDiag P' (blockProj k I))
    have hPtot : IsStarProjection Ptot := isStarProjection_reindex e14
      (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP'
        (isStarProjection_blockProj k I))
    have hPtot_map : Ptot.map (Unitization.starMap j) =
        unitaryToMatrix Wtot * blockProj (k + k) E * (unitaryToMatrix Wtot)ᴴ := by
      have hW34_fix : W34 * blockProj (k + k) E * W34ᴴ = blockProj (k + k) E := by
        rw [show W34 = Matrix.finBlockDiag 1 Wᴴ from rfl, blockProj_def,
          finBlockDiag_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
          finBlockDiag_mul, finBlockDiag_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
          Matrix.zero_mul]
      have hstep : WtotM * blockProj (k + k) E * WtotMᴴ = W14 * blockProj (k + k) E * W14ᴴ := by
        calc WtotM * blockProj (k + k) E * WtotMᴴ
            = W14 * (W34 * blockProj (k + k) E * W34ᴴ) * W14ᴴ := by
              simp [WtotM, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = W14 * blockProj (k + k) E * W14ᴴ := by rw [hW34_fix]
      change Ptot.map (Unitization.starMap j) = WtotM * blockProj (k + k) E * WtotMᴴ
      rw [hstep, show W14 = Matrix.reindex e14 e14 (Matrix.finBlockDiag W 1) from rfl,
        ← reindex_blockProj_diag E k, Matrix.conjTranspose_reindex]
      have hPtot_j : Ptot.map (Unitization.starMap j) =
          Matrix.reindex e14 e14 (Matrix.finBlockDiag (P'.map (Unitization.starMap j))
            (blockProj k E)) := by
        have hm : (Matrix.finBlockDiag P' (blockProj k I)).map (Unitization.starMap j) =
            Matrix.finBlockDiag (P'.map (Unitization.starMap j)) (blockProj k E) := by
          rw [Matrix.map_finBlockDiag, blockProj_map_starMap]
        exact Matrix.ext fun a b ↦ congrFun (congrFun hm (e14.symm a)) (e14.symm b)
      rw [hPtot_j, ← hW_conj]
      dsimp only [e14]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      congr 1
      rw [finBlockDiag_conjTranspose, Matrix.conjTranspose_one, finBlockDiag_mul,
        finBlockDiag_mul, Matrix.one_mul, Matrix.mul_one]
    have hPtot_fst :
        Ptot.map (Unitization.fstStarAlgHom ℂ I) =
          (blockProj (k + k) I).map (Unitization.fstStarAlgHom ℂ I) := by
      rw [← reindex_blockProj_diag I k]
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.map_apply]
      change Unitization.fstStarAlgHom ℂ I
          (Matrix.finBlockDiag P' (blockProj k I) (e14.symm a) (e14.symm b)) =
        Unitization.fstStarAlgHom ℂ I
          (Matrix.finBlockDiag (blockProj k I) (blockProj k I) (e14.symm a) (e14.symm b))
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (e14.symm b))
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (e14.symm b)) (e14.symm a)
      · rw [Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_castAdd_castAdd]
        exact congrFun (congrFun hP'_fst i₁) j₁
      · rw [Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd]
      · rw [Matrix.finBlockDiag_natAdd_castAdd, Matrix.finBlockDiag_natAdd_castAdd]
      · rw [Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_natAdd]
    refine ⟨k1OfUnitary uBig, ?_⟩
    rw [NonUnitalK1.indexMap_k1OfUnitary,
      indexUnitary_eq_of_lift hj hq hexact hWtot_q hPtot hPtot_map hPtot_fst]
    apply NonUnitalK0.ext
    rw [indexElemOfProj_val, hx]
    have h1 : StarProjection.k0OfProj Ptot hPtot =
        StarProjection.k0OfProj P' hP' +
          StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) :=
      (k0OfProj_reindex e14 _ _).trans
        (k0OfProj_finBlockDiag P' hP' (blockProj k I) (isStarProjection_blockProj k I))
    have h2 : StarProjection.k0OfProj (blockProj (k + k) I)
          (isStarProjection_blockProj (k + k) I) =
        StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) +
          StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) := by
      have h := (k0OfProj_reindex e14 (Matrix.finBlockDiag (blockProj k I) (blockProj k I))
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (isStarProjection_blockProj k I) (isStarProjection_blockProj k I))).trans
        (k0OfProj_finBlockDiag (blockProj k I) (isStarProjection_blockProj k I)
          (blockProj k I) (isStarProjection_blockProj k I))
      exact (by dsimp only [e14]; simp only [reindex_blockProj_diag I k] :
        StarProjection.k0OfProj (blockProj (k + k) I) (isStarProjection_blockProj (k + k) I) =
        StarProjection.k0OfProj (Matrix.reindex e14 e14
          (Matrix.finBlockDiag (blockProj k I) (blockProj k I))) _).trans h
    have h3 : StarProjection.k0OfProj P' hP' =
        StarProjection.k0OfProj P hP +
          StarProjection.k0OfProj (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I)) (.one _) +
          StarProjection.k0OfProj (1 : Matrix (Fin (d + d)) (Fin (d + d)) (Unitization ℂ I))
            (.one _) := by
      refine (k0OfProj_reindex σ Pbig_I hPbig_I).trans ?_
      dsimp only [Pbig_I]
      have hP1 : IsStarProjection (Matrix.finBlockDiag P
          (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I))) :=
        StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP (.one _)
      have hP2 : IsStarProjection (Matrix.finBlockDiag (Matrix.finBlockDiag P
          (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I)))
          (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I))) :=
        StarProjection.MatrixProjection.isStarProjection_finBlockDiag hP1 (.zero _)
      rw [k0OfProj_finBlockDiag_one _ hP2, k0OfProj_finBlockDiag_zero _ hP1,
        k0OfProj_finBlockDiag_one P hP]
    have h4 : StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) =
        StarProjection.k0OfProj srI hsrI +
          StarProjection.k0OfProj (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I)) (.one _) +
          StarProjection.k0OfProj (1 : Matrix (Fin (d + d)) (Fin (d + d)) (Unitization ℂ I))
            (.one _) := by
      have hS1 : IsStarProjection (Matrix.finBlockDiag srI
          (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I))) :=
        StarProjection.MatrixProjection.isStarProjection_finBlockDiag hsrI (.one _)
      have hS2 : IsStarProjection (Matrix.finBlockDiag (Matrix.finBlockDiag srI
          (1 : Matrix (Fin m) (Fin m) (Unitization ℂ I)))
          (0 : Matrix (Fin (N + m)) (Fin (N + m)) (Unitization ℂ I))) :=
        StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS1 (.zero _)
      have hSbig_I : IsStarProjection Sbig_I :=
        StarProjection.MatrixProjection.isStarProjection_finBlockDiag hS2 (.one _)
      have h := k0OfProj_reindex σ Sbig_I hSbig_I
      have h' : StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) =
          StarProjection.k0OfProj Sbig_I hSbig_I :=
        (by dsimp only [σ, Sbig_I, srI, k, d]; simp only [reindex_scalarProj_block I hrN] :
          StarProjection.k0OfProj (blockProj k I) (isStarProjection_blockProj k I) =
          StarProjection.k0OfProj (Matrix.reindex σ σ Sbig_I) _).trans h
      rw [h']
      dsimp only [Sbig_I]
      rw [k0OfProj_finBlockDiag_one _ hS2, k0OfProj_finBlockDiag_zero _ hS1,
        k0OfProj_finBlockDiag_one srI hsrI]
    rw [h1, h2, h3, h4]; abel
  · rintro ⟨z, rfl⟩
    refine K1Group.ind (fun {n} u ↦ ?_) z
    rw [NonUnitalK1.indexMap_k1OfUnitary]
    obtain ⟨W, hW⟩ := exists_lift_blockDiag_inv hq u
    obtain ⟨PI, hPI, hPI_map, hPI_fst⟩ := exists_indexProj_of_lift hj hexact hW
    rw [indexUnitary_eq_of_lift hj hq hexact hW hPI hPI_map hPI_fst]
    apply NonUnitalK0.ext
    change StarProjection.OrderedK0.map (Unitization.starMap j)
      (StarProjection.k0OfProj PI hPI -
        StarProjection.k0OfProj (blockProj n I) (isStarProjection_blockProj n I)) = 0
    rw [map_sub, StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    have h1 : StarProjection.k0OfProj (PI.map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hPI) =
        StarProjection.k0OfProj (blockProj n E) (isStarProjection_blockProj n E) := by
      have ha : StarProjection.k0OfProj (PI.map (Unitization.starMap j))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hPI) =
          StarProjection.k0OfProj (unitaryToMatrix W * blockProj n E * (unitaryToMatrix W)ᴴ)
            (isStarProjection_unitary_conj (unitaryToMatrix_conjTranspose_mul W)
              (isStarProjection_blockProj n E)) := by simp only [hPI_map]
      rw [ha]
      exact StarProjection.k0OfProj_eq_of_murrayVonNeumannEquiv
        (mvN_of_unitary_conj (unitaryToMatrix_conjTranspose_mul W) (isStarProjection_blockProj n E))
    have h2 : StarProjection.k0OfProj ((blockProj n I).map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _
            (isStarProjection_blockProj n I)) =
        StarProjection.k0OfProj (blockProj n E) (isStarProjection_blockProj n E) := by
      simp only [blockProj_map_starMap]
    rw [h1, h2, sub_self]

end IndexExactness

end CStarAlgebra
