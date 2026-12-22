module

public import PaperLib.Analysis.OperatorAlgebraClassification.ReducedKTheory

/-!
# Finite Matrix Stability and Orthogonal Additivity in $K$-Theory

This module establishes finite matrix stability and orthogonal additivity for reduced non-unital
$K$-theory of complex $C^*$-algebras:
- Finite matrix flattening isomorphisms `flattenOrderedK0` and `flattenK1` for unital
  $C^*$-algebras $D$, showing that the upper-left corner inclusion
  `cornerInclusion D k : D →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) D` induces bijections on both
  `NonUnitalK0` and `NonUnitalK1` for every $k \ge 1$.
- Orthogonal additivity `NonUnitalK0.map_orthAdd` and `NonUnitalK1.map_orthAdd`: whenever
  $\varphi, \psi : A \to^{\star} B$ satisfy $\varphi(a_1) \psi(a_2) = 0$ for all $a_1, a_2$,
  $K_*(\varphi +_\perp \psi) = K_*(\varphi) + K_*(\psi)$.

## Main declarations

- `CStarAlgebra.matrixFlattenEquiv`, `CStarAlgebra.diagTwoStarAlgHom`,
  `CStarAlgebra.cornerInclusion`: block flattening $*$-isomorphism
  $\mathrm{M}_n(\mathrm{M}_k(D)) \simeq_{\star a} \mathrm{M}_{nk}(D)$, diagonal embedding
  $D \times D \to^{\star}_1 \mathrm{M}_2(D)$, and upper-left corner inclusion
  $A \to^{\star} \mathrm{M}_k(A)$.
- `CStarAlgebra.flattenOrderedK0`, `CStarAlgebra.flattenOrderedK0_comp_diagTwo`,
  `CStarAlgebra.flattenOrderedK0_comp_cornerInclusion`,
  `CStarAlgebra.cornerInclusion_comp_flattenOrderedK0`,
  `CStarAlgebra.NonUnitalK0.map_cornerInclusion_bijective`: finite matrix stability for $K_0$.
- `CStarAlgebra.flattenK1Fun`, `CStarAlgebra.flattenK1`, `CStarAlgebra.flattenK1_comp_diagTwo`,
  `CStarAlgebra.flattenK1_bijective`, `CStarAlgebra.NonUnitalK1.map_cornerInclusion_bijective`:
  finite matrix stability for $K_1$.
- `CStarAlgebra.orthAddHom`, `CStarAlgebra.NonUnitalK0.map_orthAdd`,
  `CStarAlgebra.NonUnitalK1.map_orthAdd`: orthogonal sum of $*$-homomorphisms and orthogonal
  additivity of $K_0$ and $K_1$.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

namespace CStarAlgebra

/-! ### Finite Matrix Flattening for Unital $K_0$ and $K_1$ -/

section MatrixFlattening

/-- Block flattening $*$-isomorphism $M_n(M_k(D)) \simeq_{\star a} M_{nk}(D)$. -/
def matrixFlattenEquiv {D : Type*} [CStarAlgebra D] (n k : ℕ) :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n * k)) (Fin (n * k)) D :=
  CStarMatrix.blockNonUnitalStarAlgEquiv.trans (CStarMatrix.reindexₐ ℂ D finProdFinEquiv)

/-- Entrywise formula for the block flattening isomorphism `matrixFlattenEquiv n k`. -/
lemma matrixFlattenEquiv_apply {D : Type*} [CStarAlgebra D] (n k : ℕ)
    (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D)) (a b : Fin (n * k)) :
    matrixFlattenEquiv n k M a b =
      M (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1
        (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := rfl

/-- Block-diagonal $*$-homomorphism $D \times D \to^{\star}_1 M_2(D)$. -/
def diagTwoStarAlgHom (D : Type*) [CStarAlgebra D] :
    D × D →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) D where
  toFun p := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then p.1 else if i = 1 ∧ j = 1 then p.2 else 0
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply]
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  commutes' z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.algebraMap_apply]
  map_star' p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply]

/-- The $(0, 0)$ entry of `diagTwoStarAlgHom D p` is `p.1`. -/
@[simp] lemma diagTwoStarAlgHom_apply_zero_zero {D : Type*} [CStarAlgebra D] (p : D × D) :
    diagTwoStarAlgHom D p 0 0 = p.1 := rfl

/-- The $(0, 1)$ entry of `diagTwoStarAlgHom D p` is `0`. -/
@[simp] lemma diagTwoStarAlgHom_apply_zero_one {D : Type*} [CStarAlgebra D] (p : D × D) :
    diagTwoStarAlgHom D p 0 1 = 0 := rfl

/-- The $(1, 0)$ entry of `diagTwoStarAlgHom D p` is `0`. -/
@[simp] lemma diagTwoStarAlgHom_apply_one_zero {D : Type*} [CStarAlgebra D] (p : D × D) :
    diagTwoStarAlgHom D p 1 0 = 0 := rfl

/-- The $(1, 1)$ entry of `diagTwoStarAlgHom D p` is `p.2`. -/
@[simp] lemma diagTwoStarAlgHom_apply_one_one {D : Type*} [CStarAlgebra D] (p : D × D) :
    diagTwoStarAlgHom D p 1 1 = p.2 := rfl

/-- Upper-left corner non-unital $*$-homomorphism $A \to^{\star} M_k(A)$, $a \mapsto E_{00}(a)$. -/
def cornerInclusion (A : Type*) [NonUnitalCStarAlgebra A] (k : ℕ) [NeZero k] :
    A →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) A where
  toFun a := CStarMatrix.ofMatrix <| Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then a else 0
  map_mul' a b := by
    ext i j
    rw [CStarMatrix.mul_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [Finset.sum_eq_single (0 : Fin k)]
      · simp
      · intro r _ hr; simp [hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hj, and_false, ↓reduceIte, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp).symm
    · simp only [hi, false_and, ↓reduceIte, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp).symm
    · simp only [hi, false_and, ↓reduceIte, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp).symm
  map_zero' := by ext i j; simp
  map_add' a b := by ext i j; by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  map_smul' z a := by ext i j; by_cases h : i = 0 ∧ j = 0 <;> simp [h]
  map_star' a := by
    ext i j; rw [CStarMatrix.star_apply]
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · have h' : ¬ (j = 0 ∧ i = 0) := fun ⟨hj, hi⟩ ↦ h ⟨hi, hj⟩
      simp [h, h']

/-- Entrywise evaluation of the upper-left corner inclusion `cornerInclusion A k`. -/
@[simp] lemma cornerInclusion_apply {A : Type*} [NonUnitalCStarAlgebra A] (k : ℕ) [NeZero k]
    (a : A) (i j : Fin k) :
    cornerInclusion A k a i j = if i = 0 ∧ j = 0 then a else 0 := rfl

private lemma flattenProjection_blockSum_stablyEquiv {D : Type*} [CStarAlgebra D] (k : ℕ)
    (P Q : StarProjection.MatrixProjection (CStarMatrix (Fin k) (Fin k) D)) :
    StarProjection.StablyEquiv
      (CStarMatrix.flattenMatrixProjection k (P.blockSum Q))
      ((CStarMatrix.flattenMatrixProjection k P).blockSum
        (CStarMatrix.flattenMatrixProjection k Q)) := by
  let e : Fin ((P.size + Q.size) * k) ≃ Fin (P.size * k + Q.size * k) :=
    finProdFinEquiv.symm.trans <|
      (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin k))).trans <|
      (Equiv.sumProdDistrib (Fin P.size) (Fin Q.size) (Fin k)).trans <|
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let U : Matrix (Fin (P.size * k + Q.size * k)) (Fin ((P.size + Q.size) * k)) D :=
    Matrix.of fun a b ↦ if a = e b then (1 : D) else 0
  let M : Matrix (Fin ((P.size + Q.size) * k)) (Fin ((P.size + Q.size) * k)) D :=
    CStarMatrix.flattenRect (Matrix.finBlockDiag P.proj Q.proj)
  have he_castAdd (i : Fin P.size) (r : Fin k) :
      e (finProdFinEquiv (Fin.castAdd Q.size i, r)) =
        Fin.castAdd (Q.size * k) (finProdFinEquiv (i, r)) := by
    simp [e]
  have he_natAdd (i : Fin Q.size) (r : Fin k) :
      e (finProdFinEquiv (Fin.natAdd P.size i, r)) =
        Fin.natAdd (P.size * k) (finProdFinEquiv (i, r)) := by
    simp [e]
  have hU_entry (a b : Fin ((P.size + Q.size) * k)) :
      M a b = Matrix.finBlockDiag (CStarMatrix.flattenRect P.proj)
        (CStarMatrix.flattenRect Q.proj) (e a) (e b) := by
    dsimp only [M]
    rw [← finProdFinEquiv.apply_symm_apply a, ← finProdFinEquiv.apply_symm_apply b]
    rcases finProdFinEquiv.symm a with ⟨ia, ra⟩
    rcases finProdFinEquiv.symm b with ⟨ib, rb⟩
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) ib)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) ib) ia
    · rw [he_castAdd, he_castAdd, CStarMatrix.flattenRect_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.finBlockDiag_castAdd_castAdd, CStarMatrix.flattenRect_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [he_castAdd, he_natAdd, CStarMatrix.flattenRect_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Matrix.finBlockDiag_castAdd_natAdd,
        Matrix.finBlockDiag_castAdd_natAdd]; simp
    · rw [he_natAdd, he_castAdd, CStarMatrix.flattenRect_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Matrix.finBlockDiag_natAdd_castAdd,
        Matrix.finBlockDiag_natAdd_castAdd]; simp
    · rw [he_natAdd, he_natAdd, CStarMatrix.flattenRect_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, Matrix.finBlockDiag_natAdd_natAdd,
        Matrix.finBlockDiag_natAdd_natAdd, CStarMatrix.flattenRect_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let V : Matrix (Fin (P.size * k + Q.size * k)) (Fin ((P.size + Q.size) * k)) D := U * M
  have hU1 : Uᴴ * U = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e a)]
    · by_cases hab : a = b
      · subst hab; simp [U]
      · simp [U, hab, e.injective.ne hab]
    · intro x _ hx; simp [U, hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hUconj : U * M * Uᴴ =
      Matrix.finBlockDiag (CStarMatrix.flattenRect P.proj) (CStarMatrix.flattenRect Q.proj) := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm x)]
      · simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, Equiv.apply_symm_apply,
          ↓reduceIte, one_mul, star_one, mul_one]
        simpa [Equiv.apply_symm_apply] using hU_entry (e.symm x) (e.symm y)
      · intro a _ ha
        have hne : x ≠ e a := fun h ↦ ha (e.injective (by simp [h]))
        simp [U, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      have hne : y ≠ e b := fun h ↦ hb (e.injective (by simp [h]))
      simp [U, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM : IsStarProjection M := CStarMatrix.isStarProjection_flattenRect
    (StarProjection.MatrixProjection.isStarProjection_finBlockDiag P.isStarProjection
      Q.isStarProjection)
  have hMct : Mᴴ = M := by
    rw [← Matrix.star_eq_conjTranspose, hM.isSelfAdjoint.star_eq]
  refine ⟨V, ?_, ?_⟩
  · change Vᴴ * V = M
    calc Vᴴ * V = Mᴴ * (Uᴴ * U) * M := by simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = M * M := by rw [hU1, Matrix.mul_one, hMct]
      _ = M := hM.isIdempotentElem.eq
  · change V * Vᴴ =
      Matrix.finBlockDiag (CStarMatrix.flattenRect P.proj) (CStarMatrix.flattenRect Q.proj)
    calc V * Vᴴ = U * (M * Mᴴ) * Uᴴ := by simp [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U * M * Uᴴ := by rw [hMct, hM.isIdempotentElem.eq]
      _ = _ := hUconj

/-- Flattening homomorphism `OrderedK0 (CStarMatrix (Fin k) (Fin k) D) →+ OrderedK0 D`. -/
def flattenOrderedK0 (D : Type*) [CStarAlgebra D] (k : ℕ) :
    StarProjection.OrderedK0 (CStarMatrix (Fin k) (Fin k) D) →+ StarProjection.OrderedK0 D :=
  StarProjection.OrderedK0.lift
    { toFun := Quotient.lift
        (fun P : StarProjection.MatrixProjection (CStarMatrix (Fin k) (Fin k) D) ↦
          StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
            (CStarMatrix.flattenMatrixProjection k P)))
        (fun _ _ h ↦ congrArg StarProjection.toOrderedK0
          (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
            (CStarMatrix.stablyEquiv_flattenMatrixProjection_iff.mpr h)))
      map_zero' := by
        have hzero : (0 : StarProjection.ProjectionMonoid (CStarMatrix (Fin k) (Fin k) D)) =
            Quotient.mk _ .zero := rfl
        rw [hzero, Quotient.lift_mk]
        have hz : (CStarMatrix.flattenMatrixProjection k
            (StarProjection.MatrixProjection.zero :
              StarProjection.MatrixProjection (CStarMatrix (Fin k) (Fin k) D))).proj = 0 :=
          Matrix.ext fun i _ ↦ (finCongr (Nat.zero_mul k) i).elim0
        rw [StarProjection.ProjectionMonoid.mk_eq_zero_iff.mpr hz, map_zero]
      map_add' := fun x y ↦
        StarProjection.ProjectionMonoid.ind (fun P ↦
          StarProjection.ProjectionMonoid.ind (fun Q ↦ by
            rw [← StarProjection.ProjectionMonoid.mk_blockSum]
            change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
                (CStarMatrix.flattenMatrixProjection k (P.blockSum Q))) =
              StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
                (CStarMatrix.flattenMatrixProjection k P)) +
              StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
                (CStarMatrix.flattenMatrixProjection k Q))
            rw [← map_add, ← StarProjection.ProjectionMonoid.mk_blockSum]
            exact congrArg StarProjection.toOrderedK0
              (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr
                (flattenProjection_blockSum_stablyEquiv k P Q))) y) x }

/-- Action of `flattenOrderedK0 D k` on the $K_0$-class of a matrix star projection. -/
@[simp] lemma flattenOrderedK0_k0OfProj {D : Type*} [CStarAlgebra D] (k : ℕ) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D)) (hP : IsStarProjection P) :
    flattenOrderedK0 D k (StarProjection.k0OfProj P hP) =
      StarProjection.k0OfProj (CStarMatrix.flattenRect P)
        (CStarMatrix.isStarProjection_flattenRect hP) := by
  rw [StarProjection.k0OfProj_def, flattenOrderedK0, StarProjection.OrderedK0.lift_toOrderedK0]
  rfl

/-- Flattening sends `diagTwoStarAlgHom D (p, q)` to `[p] + [q]` in `OrderedK0 D`. -/
theorem flattenOrderedK0_comp_diagTwo (D : Type*) [CStarAlgebra D]
    (x : StarProjection.OrderedK0 (D × D)) :
    flattenOrderedK0 D 2 (StarProjection.OrderedK0.map (diagTwoStarAlgHom D) x) =
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := D) (B := D)) x +
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.sndStarRingHom (A := D) (B := D)) x := by
  have hhom : (flattenOrderedK0 D 2).comp
      (StarProjection.OrderedK0.map (diagTwoStarAlgHom D)) =
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.fstStarRingHom (A := D) (B := D)) +
      StarProjection.OrderedK0.map
        (StarProjection.ProjectionMonoid.sndStarRingHom (A := D) (B := D)) := by
    refine StarProjection.OrderedK0.hom_ext fun z ↦
      StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply,
      StarProjection.OrderedK0.map_toOrderedK0, StarProjection.ProjectionMonoid.map_mk]
    change flattenOrderedK0 D 2 (StarProjection.k0OfProj (P.proj.map (diagTwoStarAlgHom D)) _) =
      StarProjection.k0OfProj (P.proj.map StarProjection.ProjectionMonoid.fstStarRingHom) _ +
      StarProjection.k0OfProj (P.proj.map StarProjection.ProjectionMonoid.sndStarRingHom) _
    rw [flattenOrderedK0_k0OfProj]
    let Q₁ := StarProjection.MatrixProjection.mk
      (P.proj.map StarProjection.ProjectionMonoid.fstStarRingHom)
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    let Q₂ := StarProjection.MatrixProjection.mk
      (P.proj.map StarProjection.ProjectionMonoid.sndStarRingHom)
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    rw [StarProjection.k0OfProj_def, StarProjection.k0OfProj_def, StarProjection.k0OfProj_def,
      ← map_add]
    change StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk
        (CStarMatrix.flattenMatrixProjection 2
          (StarProjection.MatrixProjection.mk (P.proj.map (diagTwoStarAlgHom D))
            (StarProjection.MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)))) =
      StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk Q₁ +
        StarProjection.ProjectionMonoid.mk Q₂)
    rw [← StarProjection.ProjectionMonoid.mk_blockSum]
    refine congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_)
    let e : Fin (P.size * 2) ≃ Fin (P.size + P.size) :=
      finProdFinEquiv.symm.trans <|
        (Equiv.prodComm (Fin P.size) (Fin 2)).trans <|
        { toFun := fun p ↦ if p.1 = 0 then Fin.castAdd P.size p.2 else Fin.natAdd P.size p.2
          invFun := fun k ↦ if hk : k.val < P.size then (0, ⟨k.val, hk⟩)
            else (1, ⟨k.val - P.size, by omega⟩)
          left_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> simp [i.isLt]
          right_inv := fun k ↦ by
            apply Fin.ext; by_cases hk : k.val < P.size <;> [simp [hk]; (simp [hk]; omega)] }
    let U : Matrix (Fin (P.size + P.size)) (Fin (P.size * 2)) D :=
      Matrix.of fun a b ↦ if a = e b then (1 : D) else 0
    have hU1 : Uᴴ * U = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e a)]
      · by_cases hab : a = b
        · subst hab; simp [U]
        · simp [U, hab, e.injective.ne hab]
      · intro x _ hx; simp [U, hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hUentry (a b : Fin (P.size * 2)) :
        CStarMatrix.flattenRect (P.proj.map (diagTwoStarAlgHom D)) a b =
          (Q₁.blockSum Q₂).proj (e a) (e b) := by
      rw [CStarMatrix.flattenRect_apply]
      generalize hpa : finProdFinEquiv.symm a = pa
      generalize hpb : finProdFinEquiv.symm b = pb
      rcases pa with ⟨ia, ra⟩; rcases pb with ⟨ib, rb⟩
      have hea : e a = if ra = 0 then Fin.castAdd P.size ia else Fin.natAdd P.size ia := by
        simp [e, hpa]
      have heb : e b = if rb = 0 then Fin.castAdd P.size ib else Fin.natAdd P.size ib := by
        simp [e, hpb]
      change (diagTwoStarAlgHom D (P.proj ia ib)) ra rb =
        Matrix.finBlockDiag Q₁.proj Q₂.proj (e a) (e b)
      rw [hea, heb]
      have hra : ra = 0 ∨ ra = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ra.isLt with h | h
        · left; exact Fin.ext (Nat.lt_one_iff.mp h)
        · right; exact Fin.ext h
      have hrb : rb = 0 ∨ rb = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp rb.isLt with h | h
        · left; exact Fin.ext (Nat.lt_one_iff.mp h)
        · right; exact Fin.ext h
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rcases hra with rfl | rfl <;> rcases hrb with rfl | rfl
      · simp only [↓reduceIte]
        exact (Matrix.finBlockDiag_castAdd_castAdd Q₁.proj Q₂.proj ia ib).symm
      · simp only [↓reduceIte, h10]
        exact (Matrix.finBlockDiag_castAdd_natAdd Q₁.proj Q₂.proj ia ib).symm
      · simp only [↓reduceIte, h10]
        exact (Matrix.finBlockDiag_natAdd_castAdd Q₁.proj Q₂.proj ia ib).symm
      · simp only [↓reduceIte, h10]
        exact (Matrix.finBlockDiag_natAdd_natAdd Q₁.proj Q₂.proj ia ib).symm
    let PF := CStarMatrix.flattenRect (P.proj.map (diagTwoStarAlgHom D))
    have hPF : IsStarProjection PF := CStarMatrix.isStarProjection_flattenRect
      (StarProjection.MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    have hPF_ct : PFᴴ = PF := by rw [← Matrix.star_eq_conjTranspose, hPF.isSelfAdjoint.star_eq]
    refine ⟨U * PF, ?_, ?_⟩
    · change (U * PF)ᴴ * (U * PF) = PF
      calc (U * PF)ᴴ * (U * PF) = PFᴴ * (Uᴴ * U) * PF := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = PF * PF := by rw [hU1, Matrix.mul_one, hPF_ct]
        _ = PF := hPF.isIdempotentElem.eq
    · change (U * PF) * (U * PF)ᴴ = (Q₁.blockSum Q₂).proj
      have h1 : (U * PF) * (U * PF)ᴴ = U * PF * Uᴴ := by
        calc (U * PF) * (U * PF)ᴴ = U * (PF * PFᴴ) * Uᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U * PF * Uᴴ := by rw [hPF_ct, hPF.isIdempotentElem.eq]
      rw [h1]
      ext x y
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm y)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm x)]
        · simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, Equiv.apply_symm_apply,
            ↓reduceIte, one_mul, star_one, mul_one]
          have h := hUentry (e.symm x) (e.symm y)
          rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
        · intro a _ ha
          have hne : x ≠ e a := fun h ↦ ha (e.injective (by simp [h]))
          simp [U, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro b _ hb
        have hne : y ≠ e b := fun h ↦ hb (e.injective (by simp [h]))
        simp [U, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
  exact DFunLike.congr_fun hhom x

/-- Finite matrix stability on `OrderedK0`: for $k \ge 1$, `cornerInclusion D k` induces an
isomorphism `OrderedK0 D ≃+ OrderedK0 (CStarMatrix (Fin k) (Fin k) D)` with inverse
`flattenOrderedK0 D k`. -/
theorem flattenOrderedK0_comp_cornerInclusion (D : Type*) [CStarAlgebra D] (k : ℕ) [NeZero k] :
    (flattenOrderedK0 D k).comp (StarProjection.OrderedK0.map (cornerInclusion D k)) =
      AddMonoidHom.id (StarProjection.OrderedK0 D) := by
  refine StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    StarProjection.OrderedK0.map_toOrderedK0, StarProjection.ProjectionMonoid.map_mk]
  change flattenOrderedK0 D k (StarProjection.k0OfProj (P.proj.map (cornerInclusion D k)) _) =
    StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P)
  rw [flattenOrderedK0_k0OfProj]
  refine congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_)
  let V : Matrix (Fin P.size) (Fin (P.size * k)) D :=
    Matrix.of fun i b ↦ if (finProdFinEquiv.symm b).2 = 0 then P.proj i (finProdFinEquiv.symm b).1
      else 0
  have hsa : P.projᴴ = P.proj := by
    rw [← Matrix.star_eq_conjTranspose, P.isStarProjection.isSelfAdjoint.star_eq]
  refine ⟨V, ?_, ?_⟩
  · change Vᴴ * V = CStarMatrix.flattenRect (P.proj.map (cornerInclusion D k))
    ext a b
    rw [Matrix.mul_apply, CStarMatrix.flattenRect_apply, Matrix.map_apply, cornerInclusion_apply]
    by_cases ha : (finProdFinEquiv.symm a).2 = 0 <;> by_cases hb : (finProdFinEquiv.symm b).2 = 0
    · simp only [ha, hb, and_self, ↓reduceIte]
      have hmul := congrFun (congrFun P.isStarProjection.isIdempotentElem.eq
        (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm b).1
      rw [← hmul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have he : star (P.proj i (finProdFinEquiv.symm a).1) =
          P.proj (finProdFinEquiv.symm a).1 i := by
        simpa [Matrix.conjTranspose_apply] using
          congrFun (congrFun hsa (finProdFinEquiv.symm a).1) i
      simp only [V, Matrix.of_apply, Matrix.conjTranspose_apply, ha, hb, ↓reduceIte, he]
    · simp only [ha, hb, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [V, Matrix.of_apply, hb, ↓reduceIte, mul_zero]
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [V, Matrix.of_apply, Matrix.conjTranspose_apply, ha, ↓reduceIte, star_zero,
          zero_mul]
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [V, Matrix.of_apply, hb, ↓reduceIte, mul_zero]
  · change V * Vᴴ = P.proj
    ext i j
    rw [Matrix.mul_apply]
    have hsum : ∑ b : Fin (P.size * k), V i b * Vᴴ b j =
        ∑ p : Fin P.size × Fin k,
          (if p.2 = 0 then P.proj i p.1 else 0) *
            star (if p.2 = 0 then P.proj j p.1 else 0) := by
      refine (Equiv.sum_comp finProdFinEquiv _).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [V, Matrix.of_apply, Matrix.conjTranspose_apply, Equiv.symm_apply_apply]
    rw [hsum, Fintype.sum_prod_type]
    have hmul := congrFun (congrFun P.isStarProjection.isIdempotentElem.eq i) j
    rw [← hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin k)]
    · have he : star (P.proj j x) = P.proj x j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsa x) j
      simp [he]
    · intro r _ hr; simp [hr]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Right-inverse half of finite matrix stability on `OrderedK0`: for $k \ge 1$,
`(OrderedK0.map (cornerInclusion D k)).comp (flattenOrderedK0 D k) = id`. -/
theorem cornerInclusion_comp_flattenOrderedK0 (D : Type*) [CStarAlgebra D] (k : ℕ) [NeZero k] :
    (StarProjection.OrderedK0.map (cornerInclusion D k)).comp (flattenOrderedK0 D k) =
      AddMonoidHom.id (StarProjection.OrderedK0 (CStarMatrix (Fin k) (Fin k) D)) := by
  refine StarProjection.OrderedK0.hom_ext fun z ↦
    StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) z
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  have hP0 : StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk P) =
      StarProjection.k0OfProj P.proj P.isStarProjection := rfl
  rw [hP0, flattenOrderedK0_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
  refine congrArg StarProjection.toOrderedK0 (StarProjection.ProjectionMonoid.mk_eq_mk_iff.mpr ?_)
  let E (r s : Fin k) : CStarMatrix (Fin k) (Fin k) D :=
    CStarMatrix.ofMatrix <| Matrix.of fun a b ↦ if a = r ∧ b = s then (1 : D) else 0
  have hE_mul (r s t u : Fin k) : E r s * E t u = if s = t then E r u else 0 := by
    ext a b
    rw [CStarMatrix.mul_apply]
    by_cases hst : s = t
    · subst hst
      rw [Finset.sum_eq_single s]
      · by_cases h : a = r ∧ b = u
        · rcases h with ⟨rfl, rfl⟩; simp [E]
        · by_cases har : a = r <;> simp [E, har]
      · intro x _ hx; simp [E, hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hst, ↓reduceIte, CStarMatrix.zero_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxs : x = s
        · subst hxs; simp [E, hst]
        · simp [E, hxs]
  have hE_star (r s : Fin k) : star (E r s) = E s r := by
    ext a b; rw [CStarMatrix.star_apply]
    by_cases h : a = s ∧ b = r
    · rcases h with ⟨rfl, rfl⟩; simp [E]
    · have h' : ¬ (b = r ∧ a = s) := fun ⟨hb, ha⟩ ↦ h ⟨ha, hb⟩
      simp [E, h, h']
  have hE_sum : ∑ r : Fin k, E r r = 1 := by
    ext a b; rw [CStarMatrix.sum_apply, CStarMatrix.one_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab; simp [E]
      · simp [E, hab, Ne.symm hab]
    · intro r _ hr; simp [E, Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hE_sand (r s : Fin k) (M : CStarMatrix (Fin k) (Fin k) D) :
      E 0 r * M * E s 0 = cornerInclusion D k (M r s) := by
    ext a b
    rw [CStarMatrix.mul_apply, cornerInclusion_apply]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · subst ha hb
      rw [Finset.sum_eq_single s]
      · rw [CStarMatrix.mul_apply, Finset.sum_eq_single r]
        · simp [E]
        · intro x _ hx; simp [E, hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y _ hy; simp [E, hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [ha, hb, and_false, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [E, hb]
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by
        rw [CStarMatrix.mul_apply]
        have hz : ∑ x : Fin k, E 0 r a x * M x y = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [E, ha]
        rw [hz, zero_mul]
    · simp only [ha, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ ↦ by simp [E, hb]
  let U : Matrix (Fin P.size) (Fin (P.size * k)) (CStarMatrix (Fin k) (Fin k) D) :=
    Matrix.of fun i b ↦
      if i = (finProdFinEquiv.symm b).1 then E (finProdFinEquiv.symm b).2 0 else 0
  have hU_right : U * Uᴴ = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ b : Fin (P.size * k), U i b * Uᴴ b j =
        ∑ p : Fin P.size × Fin k,
          (if i = p.1 then E p.2 0 else 0) * star (if j = p.1 then E p.2 0 else 0) := by
      refine (Equiv.sum_comp finProdFinEquiv _).symm.trans ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, Equiv.symm_apply_apply]
    rw [hsum, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, hE_star, hE_mul, hE_sum]
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hix : i = x
      · subst hix; simp [Ne.symm hij]
      · simp [hix]
  have hU_conj : Uᴴ * P.proj * U = (CStarMatrix.flattenRect P.proj).map (cornerInclusion D k) := by
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.map_apply, CStarMatrix.flattenRect_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm b).1]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (finProdFinEquiv.symm a).1]
      · simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, hE_star]
        exact hE_sand (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
          (P.proj (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
      · intro x _ hx
        simp only [U, Matrix.of_apply, Matrix.conjTranspose_apply, hx, ↓reduceIte, star_zero,
          zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro y _ hy
      simp only [U, Matrix.of_apply, hy, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPct : P.projᴴ = P.proj := by
    rw [← Matrix.star_eq_conjTranspose, P.isStarProjection.isSelfAdjoint.star_eq]
  refine ⟨P.proj * U, ?_, ?_⟩
  · change (P.proj * U)ᴴ * (P.proj * U) =
      (CStarMatrix.flattenRect P.proj).map (cornerInclusion D k)
    calc (P.proj * U)ᴴ * (P.proj * U) = Uᴴ * (P.projᴴ * P.proj) * U := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * P.proj * U := by rw [hPct, P.isStarProjection.isIdempotentElem.eq]
      _ = _ := hU_conj
  · change (P.proj * U) * (P.proj * U)ᴴ = P.proj
    calc (P.proj * U) * (P.proj * U)ᴴ = P.proj * (U * Uᴴ) * P.projᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P.proj * P.proj := by rw [hU_right, Matrix.mul_one, hPct]
      _ = P.proj := P.isStarProjection.isIdempotentElem.eq

private lemma padOne_matrixFlattenEquiv {D : Type*} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] {m N k : ℕ} (h : m ≤ N)
    (u : unitary (CStarMatrix (Fin m) (Fin m) (CStarMatrix (Fin k) (Fin k) D))) :
    Unitary.mapStarAlgHom (matrixFlattenEquiv N k).toStarAlgHom (padOne h u) =
      padOne (Nat.mul_le_mul_right k h)
        (Unitary.mapStarAlgHom (matrixFlattenEquiv m k).toStarAlgHom u) := by
  refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
  rw [Unitary.coe_mapStarAlgHom, StarAlgEquiv.toStarAlgHom_apply, matrixFlattenEquiv_apply,
    coe_padOne_apply, coe_padOne_apply]
  have hdiv (x : Fin (N * k)) :
      (finProdFinEquiv.symm x).1.val < m ↔ x.val < m * k := by
    rcases k with _ | k'
    · exact (Fin.elim0 (finProdFinEquiv.symm x).2)
    · exact Nat.div_lt_iff_lt_mul (Nat.succ_pos k')
  by_cases ha : (finProdFinEquiv.symm a).1.val < m <;>
    by_cases hb : (finProdFinEquiv.symm b).1.val < m
  · have ha' : a.val < m * k := (hdiv a).mp ha
    have hb' : b.val < m * k := (hdiv b).mp hb
    simp only [ha, hb, ha', hb', ↓reduceDIte, Unitary.coe_mapStarAlgHom,
      StarAlgEquiv.toStarAlgHom_apply, matrixFlattenEquiv_apply]
    have hsym (x : Fin (N * k)) (hx : (finProdFinEquiv.symm x).1.val < m) (hx' : x.val < m * k) :
        finProdFinEquiv.symm (⟨x.val, hx'⟩ : Fin (m * k)) =
          (⟨(finProdFinEquiv.symm x).1.val, hx⟩, (finProdFinEquiv.symm x).2) := by
      rcases k with _ | k'
      · exact (Fin.elim0 (finProdFinEquiv.symm x).2)
      · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    rw [hsym a ha ha', hsym b hb hb']
  · have ha' : a.val < m * k := (hdiv a).mp ha
    have hb' : ¬ b.val < m * k := mt (hdiv b).mpr hb
    simp only [ha, hb, ha', hb', ↓reduceDIte, CStarMatrix.zero_apply]
  · have ha' : ¬ a.val < m * k := mt (hdiv a).mpr ha
    have hab : a ≠ b := fun heq ↦ ha (heq ▸ hb)
    have h1 : (finProdFinEquiv.symm a).1 ≠ (finProdFinEquiv.symm b).1 :=
      fun heq ↦ ha (heq ▸ hb)
    simp only [ha, ha', hab, h1, ↓reduceDIte, ↓reduceIte, CStarMatrix.zero_apply]
  · have ha' : ¬ a.val < m * k := mt (hdiv a).mpr ha
    simp only [ha, ha', ↓reduceDIte]
    by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
    · simp only [h1, ↓reduceIte, CStarMatrix.one_apply]
      by_cases h2 : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2
      · have hab : a = b := finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        simp only [hab, ↓reduceIte]
      · have hab : a ≠ b := fun heq ↦ h2 (congrArg Prod.snd (congrArg finProdFinEquiv.symm heq))
        simp only [h2, hab, ↓reduceIte]
    · have hab : a ≠ b := fun heq ↦ h1 (congrArg Prod.fst (congrArg finProdFinEquiv.symm heq))
      simp only [h1, hab, ↓reduceIte, CStarMatrix.zero_apply]

/-- Underlying function of `flattenK1`. -/
def flattenK1Fun (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (k : ℕ) : K1Group (CStarMatrix (Fin k) (Fin k) D) → K1Group D :=
  Quotient.lift
    (fun U : MatrixUnitary (CStarMatrix (Fin k) (Fin k) D) ↦
      k1OfUnitary (Unitary.mapStarAlgHom (matrixFlattenEquiv U.size k).toStarAlgHom U.val))
    (fun U V ⟨N, hm, hn, hmem⟩ ↦ Quotient.sound <| by
      refine ⟨N * k, Nat.mul_le_mul_right k hm, Nat.mul_le_mul_right k hn, ?_⟩
      have hflat := Unitary.mapStarAlgHom_mem_pathComponentOne
        (matrixFlattenEquiv N k).toStarAlgHom hmem
      rwa [map_mul, map_inv, padOne_matrixFlattenEquiv hm U.val,
        padOne_matrixFlattenEquiv hn V.val] at hflat)

/-- Action of `flattenK1Fun D k` on the $K_1$-class of a matrix unitary. -/
lemma flattenK1Fun_k1OfUnitary (D : Type*) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (k : ℕ) {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D))) :
    flattenK1Fun D k (k1OfUnitary u) =
      k1OfUnitary (Unitary.mapStarAlgHom (matrixFlattenEquiv n k).toStarAlgHom u) := rfl

/-- Flattening homomorphism `K1Group (CStarMatrix (Fin k) (Fin k) D) →+ K1Group D`. -/
def flattenK1 (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] (k : ℕ) :
    K1Group (CStarMatrix (Fin k) (Fin k) D) →+ K1Group D where
  toFun := flattenK1Fun D k
  map_zero' := by
    have h0 : (0 : K1Group (CStarMatrix (Fin k) (Fin k) D)) =
        k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) (CStarMatrix (Fin k) (Fin k) D))) :=
      (k1OfUnitary_one (A := CStarMatrix (Fin k) (Fin k) D) (n := 0)).symm
    rw [h0, flattenK1Fun_k1OfUnitary, map_one, k1OfUnitary_one]
  map_add' x y := K1Group.ind (fun {m} u ↦ K1Group.ind (fun {n} v ↦ by
    have hl : k1OfUnitary u + k1OfUnitary v =
        k1OfUnitary (padOne (le_max_left m n) u * padOne (le_max_right m n) v) := by
      rw [← k1OfUnitary_padOne (le_max_left m n) u, ← k1OfUnitary_padOne (le_max_right m n) v,
        k1OfUnitary_mul]
    rw [hl, flattenK1Fun_k1OfUnitary, flattenK1Fun_k1OfUnitary, flattenK1Fun_k1OfUnitary,
      map_mul, padOne_matrixFlattenEquiv, padOne_matrixFlattenEquiv, k1OfUnitary_mul,
      k1OfUnitary_padOne, k1OfUnitary_padOne]) y) x

/-- Action of `flattenK1 D k` on the $K_1$-class of a matrix unitary. -/
@[simp] lemma flattenK1_k1OfUnitary (D : Type*) [CStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] (k : ℕ) {n : ℕ}
    (u : unitary (CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D))) :
    flattenK1 D k (k1OfUnitary u) =
      k1OfUnitary (Unitary.mapStarAlgHom (matrixFlattenEquiv n k).toStarAlgHom u) := rfl

/-- Flattening sends `diagTwoStarAlgHom D` on `K1Group (D × D)` to sum of projections. -/
theorem flattenK1_comp_diagTwo (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (x : K1Group (D × D)) :
    flattenK1 D 2 (K1Group.map (diagTwoStarAlgHom D) x) =
      K1Group.map (StarAlgHom.fst ℂ D D) x + K1Group.map (StarAlgHom.snd ℂ D D) x := by
  refine K1Group.ind (fun {n} u ↦ ?_) x
  rw [K1Group.map_k1OfUnitary, K1Group.map_k1OfUnitary, K1Group.map_k1OfUnitary,
    flattenK1_k1OfUnitary, ← k1OfUnitary_blockDiag]
  let e : Fin (n * 2) ≃ Fin (n + n) :=
    finProdFinEquiv.symm.trans <|
      (Equiv.prodComm (Fin n) (Fin 2)).trans <|
      { toFun := fun p ↦ if p.1 = 0 then Fin.castAdd n p.2 else Fin.natAdd n p.2
        invFun := fun k ↦ if hk : k.val < n then (0, ⟨k.val, hk⟩) else (1, ⟨k.val - n, by omega⟩)
        left_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> simp [i.isLt]
        right_inv := fun k ↦ by
          apply Fin.ext; by_cases hk : k.val < n <;> [simp [hk]; (simp [hk]; omega)] }
  let σ : Equiv.Perm (Fin (n + n)) := (finCongr (show n * 2 = n + n by omega)).symm.trans e
  have hre : reindexUnitary σ (reindexUnitary (finCongr (show n * 2 = n + n by omega))
      (Unitary.mapStarAlgHom (matrixFlattenEquiv n 2).toStarAlgHom
        (mapMatrixUnitary n (diagTwoStarAlgHom D) u))) =
      blockDiagUnitary (mapMatrixUnitary n (StarAlgHom.fst ℂ D D) u)
        (mapMatrixUnitary n (StarAlgHom.snd ℂ D D) u) := by
    refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
    rw [coe_reindexUnitary_apply, coe_reindexUnitary_apply, Unitary.coe_mapStarAlgHom,
      StarAlgEquiv.toStarAlgHom_apply, matrixFlattenEquiv_apply, coe_mapMatrixUnitary_apply]
    have hinv (z : Fin (n + n)) :
        (finCongr (show n * 2 = n + n by omega)).symm (σ.symm z) = e.symm z := by
      simp [σ]
    rw [hinv a, hinv b]
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) b) a
    · have ha : finProdFinEquiv.symm (e.symm (Fin.castAdd n i₁)) = (i₁, 0) := by simp [e, i₁.isLt]
      have hb : finProdFinEquiv.symm (e.symm (Fin.castAdd n j₁)) = (j₁, 0) := by simp [e, j₁.isLt]
      rw [ha, hb, blockDiagUnitary_castAdd_castAdd]; simp
    · have ha : finProdFinEquiv.symm (e.symm (Fin.castAdd n i₁)) = (i₁, 0) := by simp [e, i₁.isLt]
      have hb : finProdFinEquiv.symm (e.symm (Fin.natAdd n j₂)) = (j₂, 1) := by simp [e]
      rw [ha, hb, blockDiagUnitary_castAdd_natAdd]; simp
    · have ha : finProdFinEquiv.symm (e.symm (Fin.natAdd n i₂)) = (i₂, 1) := by simp [e]
      have hb : finProdFinEquiv.symm (e.symm (Fin.castAdd n j₁)) = (j₁, 0) := by simp [e, j₁.isLt]
      rw [ha, hb, blockDiagUnitary_natAdd_castAdd]; simp
    · have ha : finProdFinEquiv.symm (e.symm (Fin.natAdd n i₂)) = (i₂, 1) := by simp [e]
      have hb : finProdFinEquiv.symm (e.symm (Fin.natAdd n j₂)) = (j₂, 1) := by simp [e]
      rw [ha, hb, blockDiagUnitary_natAdd_natAdd]; simp
  rw [← hre, k1OfUnitary_reindex σ, k1OfUnitary_eq_k1OfUnitary_iff]
  refine ⟨n + n, le_of_eq (show n * 2 = n + n by omega), le_refl (n + n), ?_⟩
  have hcong : padOne (le_of_eq (show n * 2 = n + n by omega))
      (Unitary.mapStarAlgHom (matrixFlattenEquiv n 2).toStarAlgHom
        (mapMatrixUnitary n (diagTwoStarAlgHom D) u)) =
      reindexUnitary (finCongr (show n * 2 = n + n by omega))
        (Unitary.mapStarAlgHom (matrixFlattenEquiv n 2).toStarAlgHom
          (mapMatrixUnitary n (diagTwoStarAlgHom D) u)) := by
    refine Subtype.ext (CStarMatrix.ext fun i j ↦ ?_)
    rw [coe_padOne_apply, coe_reindexUnitary_apply]
    have hi : i.val < n * 2 := by omega
    have hj : j.val < n * 2 := by omega
    simp only [hi, hj, ↓reduceDIte]
    rfl
  rw [hcong, padOne_refl, mul_inv_cancel]
  exact Subgroup.one_mem _

/-- `flattenK1 D k` is bijective for every $k \ge 1$. -/
theorem flattenK1_bijective (D : Type*) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (k : ℕ) [NeZero k] :
    Function.Bijective (flattenK1 D k) := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  constructor
  · refine (injective_iff_map_eq_zero (flattenK1 D k)).mpr fun x hx ↦ ?_
    refine K1Group.ind (fun {n} u hu ↦ ?_) x hx
    rw [flattenK1_k1OfUnitary,
      show (0 : K1Group D) = k1OfUnitary (1 : unitary (CStarMatrix (Fin 0) (Fin 0) D)) from rfl,
      k1OfUnitary_eq_k1OfUnitary_iff] at hu
    rcases hu with ⟨N, hnk, _, hmem⟩
    rw [padOne_one, inv_one, mul_one] at hmem
    let m := max n N
    have hNm : N ≤ m * k := (le_max_right n N).trans (Nat.le_mul_of_pos_right m hkpos)
    have hmem' := padOne_mem_pathComponentOne hNm hmem
    rw [padOne_trans] at hmem'
    have hback := Unitary.mapStarAlgHom_mem_pathComponentOne
      (matrixFlattenEquiv (D := D) m k).symm.toStarAlgHom hmem'
    have hnm : n ≤ m := le_max_left n N
    have hpad_eq : Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) m k).symm.toStarAlgHom
        (padOne (hnk.trans hNm)
          (Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) n k).toStarAlgHom u)) =
        padOne hnm u := by
      have hinj : Function.Injective
          (Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) m k).toStarAlgHom) :=
        fun a b hab ↦ Subtype.ext ((matrixFlattenEquiv (D := D) m k).injective
          (by simpa [Unitary.coe_mapStarAlgHom] using congrArg Subtype.val hab))
      apply hinj
      have hlr : Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) m k).toStarAlgHom
          (Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) m k).symm.toStarAlgHom
            (padOne (hnk.trans hNm)
              (Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) n k).toStarAlgHom u))) =
          padOne (hnk.trans hNm)
            (Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) n k).toStarAlgHom u) :=
        Subtype.ext (by
          simp only [Unitary.coe_mapStarAlgHom, StarAlgEquiv.toStarAlgHom_apply,
            StarAlgEquiv.apply_symm_apply])
      rw [hlr, padOne_matrixFlattenEquiv hnm u]
    rw [hpad_eq] at hback
    rw [← k1OfUnitary_padOne hnm u]
    exact k1OfUnitary_eq_zero_of_mem_pathComponentOne hback
  · intro y
    refine K1Group.ind (fun {n} u ↦ ?_) y
    let v : unitary (CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin k) (Fin k) D)) :=
      Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) n k).symm.toStarAlgHom
        (padOne (Nat.le_mul_of_pos_right n hkpos) u)
    refine ⟨k1OfUnitary v, ?_⟩
    rw [flattenK1_k1OfUnitary]
    have hv : Unitary.mapStarAlgHom (matrixFlattenEquiv (D := D) n k).toStarAlgHom v =
        padOne (Nat.le_mul_of_pos_right n hkpos) u :=
      Subtype.ext (by
        simp only [v, Unitary.coe_mapStarAlgHom, StarAlgEquiv.toStarAlgHom_apply,
          StarAlgEquiv.apply_symm_apply])
    rw [hv, k1OfUnitary_padOne]

/-- `cornerInclusion D k` induces a bijection on `NonUnitalK1` for unital $D$ and $k \ge 1$. -/
theorem NonUnitalK1.map_cornerInclusion_bijective (D : Type*) [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (k : ℕ) [NeZero k] :
    Function.Bijective (NonUnitalK1.map (cornerInclusion D k)) := by
  let _ : PartialOrder (Unitization ℂ D) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ D) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ (CStarMatrix (Fin k) (Fin k) D)) :=
    CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ (CStarMatrix (Fin k) (Fin k) D)) :=
    CStarAlgebra.spectralOrderedRing _
  have hcomp : ((flattenK1 D k).comp
      (NonUnitalK1.unitalEquiv (CStarMatrix (Fin k) (Fin k) D)).toAddMonoidHom).comp
      (NonUnitalK1.map (cornerInclusion D k)) =
      (NonUnitalK1.unitalEquiv D).toAddMonoidHom := by
    refine AddMonoidHom.ext fun x ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [NonUnitalK1.unitalEquiv_apply, NonUnitalK1.unitalEquiv_apply]
    obtain ⟨n, u, hfst, hx⟩ := NonUnitalK1.exists_unitary_fst_eq_one x
    let ψ : Unitization ℂ D →⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) D :=
      (unitizationSndEquivHom (CStarMatrix (Fin k) (Fin k) D)).comp
        (Unitization.starMap (cornerInclusion D k))
    change flattenK1 D k (K1Group.map (unitizationSndEquivHom (CStarMatrix (Fin k) (Fin k) D))
        (K1Group.map (Unitization.starMap (cornerInclusion D k)) x)) =
      K1Group.map (unitizationSndEquivHom D) x
    have hcomp_map : K1Group.map (unitizationSndEquivHom (CStarMatrix (Fin k) (Fin k) D))
        (K1Group.map (Unitization.starMap (cornerInclusion D k)) (k1OfUnitary u)) =
        k1OfUnitary (mapMatrixUnitary n ψ u) := by
      rw [← AddMonoidHom.comp_apply, ← K1Group.map_comp, K1Group.map_k1OfUnitary]
    rw [hx, hcomp_map, flattenK1_k1OfUnitary, K1Group.map_k1OfUnitary]
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hpos_k : ∀ b : Fin (n * k), ¬ b.val < n → 0 < k - 1 := fun b hb ↦ by
      by_contra h0; have hk1 : k = 1 := by omega
      have hnk : n * k = n := by rw [hk1, mul_one]
      have := b.isLt; omega
    let quotFin (b : Fin (n * k)) (hb : ¬ b.val < n) : Fin n :=
      ⟨(b.val - n) / (k - 1), (Nat.div_lt_iff_lt_mul (hpos_k b hb)).mpr (by
        have := b.isLt; rw [Nat.mul_sub_left_distrib, mul_one]; omega)⟩
    let remFin (b : Fin (n * k)) (hb : ¬ b.val < n) : Fin k :=
      ⟨(b.val - n) % (k - 1) + 1, by have := Nat.mod_lt (b.val - n) (hpos_k b hb); omega⟩
    have hrem_ne (b : Fin (n * k)) (hb : ¬ b.val < n) : remFin b hb ≠ 0 :=
      fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)
    let σ : Equiv.Perm (Fin (n * k)) :=
      { toFun := fun a ↦
          let p := finProdFinEquiv.symm a
          if hp0 : p.2 =
              0 then ⟨p.1.val, Nat.lt_of_lt_of_le p.1.isLt (Nat.le_mul_of_pos_right n hk)⟩
          else ⟨n + p.1.val * (k - 1) + (p.2.val - 1), by
            have h1 := p.1.isLt; have h2 := p.2.isLt
            have hne : 0 < p.2.val := Nat.pos_of_ne_zero (fun h ↦ hp0 (Fin.ext h))
            have hle : (p.1.val + 1) * (k - 1) ≤ n * (k - 1) := Nat.mul_le_mul_right (k - 1) h1
            have hstep : n + p.1.val * (k - 1) + (p.2.val - 1) < n + (p.1.val + 1) * (k - 1) := by
              rw [Nat.add_mul, one_mul]; omega
            have htot : n + n * (k - 1) = n * k := by
              calc n + n * (k - 1) = n * 1 + n * (k - 1) := by rw [mul_one]
                _ = n * (1 + (k - 1)) := (Nat.mul_add n 1 (k - 1)).symm
                _ = n * k := by rw [Nat.add_sub_of_le hk]
            omega⟩
        invFun := fun b ↦
          if hb : b.val < n then finProdFinEquiv (⟨b.val, hb⟩, 0)
          else finProdFinEquiv (quotFin b hb, remFin b hb)
        left_inv := fun a ↦ by
          obtain ⟨⟨i, r⟩, rfl⟩ := finProdFinEquiv.surjective a
          dsimp only
          simp only [Equiv.symm_apply_apply]
          by_cases h0 : r = 0
          · subst h0
            simp only [↓reduceDIte, i.isLt, Fin.eta]
          · have hge : ¬ (n + i.val * (k - 1) + (r.val - 1) < n) := by omega
            simp only [h0, ↓reduceDIte, hge]
            have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
            have hlt : r.val - 1 < k - 1 := by have := r.isLt; omega
            have hsub : n + i.val * (k - 1) + (r.val - 1) - n = (r.val - 1) + (k - 1) * i.val := by
              ring_nf; omega
            have hq : (n + i.val * (k - 1) + (r.val - 1) - n) / (k - 1) = i.val := by
              rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
            have hr : (n + i.val * (k - 1) + (r.val - 1) - n) % (k - 1) + 1 = r.val := by
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
            congr 1
            exact Prod.ext (Fin.ext hq) (Fin.ext hr)
        right_inv := fun b ↦ by
          apply Fin.ext
          by_cases hb : b.val < n
          · simp [hb]
          · simp only [hb, ↓reduceDIte, Equiv.symm_apply_apply, hrem_ne b hb]
            change n + ((b.val - n) / (k - 1)) * (k - 1) + ((b.val - n) % (k - 1) + 1 - 1) = b.val
            have hdm := Nat.div_add_mod (b.val - n) (k - 1)
            have : (b.val - n) / (k - 1) * (k - 1) = (k - 1) * ((b.val - n) / (k - 1)) :=
              Nat.mul_comm _ _
            omega }
    have hre : reindexUnitary σ
        (Unitary.mapStarAlgHom (matrixFlattenEquiv n k).toStarAlgHom (mapMatrixUnitary n ψ u)) =
        padOne (Nat.le_mul_of_pos_right n hk)
          (mapMatrixUnitary n (unitizationSndEquivHom D) u) := by
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      rw [coe_reindexUnitary_apply, Unitary.coe_mapStarAlgHom, StarAlgEquiv.toStarAlgHom_apply,
        matrixFlattenEquiv_apply, coe_mapMatrixUnitary_apply, coe_padOne_apply]
      have hψ_apply (x : Unitization ℂ D) (r s : Fin k) :
          ψ x r s = if r = 0 ∧ s = 0 then unitizationSndEquivHom D x
            else if r = s then algebraMap ℂ D x.fst else 0 := by
        simp only [ψ, StarAlgHom.comp_apply, unitizationSndEquivHom_apply]
        have hfst_m : (Unitization.starMap (cornerInclusion D k) x).fst = x.fst := by
          conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
          simp [Unitization.algebraMap_eq_inl]
        have hsnd_m : (Unitization.starMap (cornerInclusion D k) x).snd =
            cornerInclusion D k x.snd := by
          conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
          simp [Unitization.algebraMap_eq_inl]
        rw [hfst_m, hsnd_m]
        change (algebraMap ℂ (CStarMatrix (Fin k) (Fin k) D) x.fst) r s +
            cornerInclusion D k x.snd r s = _
        rw [CStarMatrix.algebraMap_apply, cornerInclusion_apply]
        by_cases hr : r = 0 <;> by_cases hs : s = 0
        · subst hr hs; simp
        · simp [hr, hs, Ne.symm hs]
        · simp [hr, hs]
        · by_cases hrs : r = s <;> simp [hr, hs, hrs]
      have hfst_entry (i j : Fin n) :
          ((u : CStarMatrix (Fin n) (Fin n) (Unitization ℂ D)) i j).fst =
            if i = j then (1 : ℂ) else 0 := by
        have h := congrFun (congrFun (congrArg Subtype.val hfst) i) j
        simpa [coe_mapMatrixUnitary_apply, CStarMatrix.one_apply] using h
      rw [hψ_apply]
      by_cases ha : a.val < n <;> by_cases hb : b.val < n
      · simp [σ, ha, hb]
      · simp [σ, ha, hb, hrem_ne b hb, Ne.symm (hrem_ne b hb)]
      · have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
        simp [σ, ha, hb, hrem_ne a ha, hab]
      · simp only [σ, ha, hb, ↓reduceDIte, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk,
          hrem_ne a ha, false_and, ↓reduceIte, hfst_entry]
        by_cases hmod : (a.val - n) % (k - 1) = (b.val - n) % (k - 1)
        · have hr : remFin a ha = remFin b hb := Fin.ext (by simp [remFin, hmod])
          simp only [hr, ↓reduceIte]
          by_cases hdiv : (a.val - n) / (k - 1) = (b.val - n) / (k - 1)
          · have hab : a = b := Fin.ext <| by
              have ha1 := Nat.div_add_mod (a.val - n) (k - 1)
              have hb1 := Nat.div_add_mod (b.val - n) (k - 1)
              have hsub : a.val - n = b.val - n := by rw [← ha1, ← hb1, hdiv, hmod]
              omega
            simp [hab]
          · have hq : quotFin a ha ≠ quotFin b hb :=
              fun h ↦ hdiv (congrArg Fin.val h)
            have hab : a ≠ b := fun h ↦ hdiv (by rw [h])
            simp [hq, hab]
        · have hr : remFin a ha ≠ remFin b hb :=
            fun h ↦ hmod (Nat.succ.inj (congrArg Fin.val h))
          have hab : a ≠ b := fun h ↦ hmod (by rw [h])
          simp [hr, hab]
    rw [← k1OfUnitary_reindex σ, hre, k1OfUnitary_padOne]
  have hleft : Function.Bijective
      ((flattenK1 D k).comp
        (NonUnitalK1.unitalEquiv (CStarMatrix (Fin k) (Fin k) D)).toAddMonoidHom) :=
    (flattenK1_bijective D k).comp
      (NonUnitalK1.unitalEquiv (CStarMatrix (Fin k) (Fin k) D)).bijective
  have htot : Function.Bijective
      (((flattenK1 D k).comp
        (NonUnitalK1.unitalEquiv (CStarMatrix (Fin k) (Fin k) D)).toAddMonoidHom) ∘
        NonUnitalK1.map (cornerInclusion D k)) := by
    change Function.Bijective
      (((flattenK1 D k).comp
        (NonUnitalK1.unitalEquiv (CStarMatrix (Fin k) (Fin k) D)).toAddMonoidHom).comp
        (NonUnitalK1.map (cornerInclusion D k)))
    rw [hcomp]
    exact (NonUnitalK1.unitalEquiv D).bijective
  exact (Function.Bijective.of_comp_iff' hleft _).mp htot

/-- `cornerInclusion D k` induces a bijection on `NonUnitalK0` for unital $D$ and $k \ge 1$. -/
theorem NonUnitalK0.map_cornerInclusion_bijective (D : Type*) [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (k : ℕ) [NeZero k] :
    Function.Bijective (NonUnitalK0.map (cornerInclusion D k)) := by
  rw [NonUnitalK0.map_bijective_iff_orderedK0]
  exact ⟨Function.LeftInverse.injective
      (g := flattenOrderedK0 D k)
      (DFunLike.congr_fun (flattenOrderedK0_comp_cornerInclusion D k)),
    Function.RightInverse.surjective
      (g := flattenOrderedK0 D k)
      (DFunLike.congr_fun (cornerInclusion_comp_flattenOrderedK0 D k))⟩

end MatrixFlattening

/-! ### Orthogonal Additivity of `NonUnitalK0` and `NonUnitalK1` -/

section OrthogonalAdditivity

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Pointwise sum $\varphi +_\perp \psi$ of two orthogonal non-unital $*$-homomorphisms
($\varphi(a_1) \psi(a_2) = 0$). -/
def orthAddHom (φ ψ : A →⋆ₙₐ[ℂ] B) (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) : A →⋆ₙₐ[ℂ] B where
  toFun a := φ a + ψ a
  map_mul' a b := by
    have horth' : ψ a * φ b = 0 := by
      have h := congrArg star (horth (star b) (star a))
      simpa [star_mul, map_star] using h
    rw [add_mul, mul_add, mul_add, horth a b, horth', add_zero, zero_add, map_mul, map_mul]
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; abel
  map_smul' z a := by
    change φ (z • a) + ψ (z • a) = z • (φ a + ψ a)
    rw [map_smul, map_smul, smul_add]
  map_star' a := by simp only [map_star, star_add]

/-- Pointwise evaluation of the orthogonal sum `orthAddHom φ ψ horth`. -/
@[simp] lemma orthAddHom_apply (φ ψ : A →⋆ₙₐ[ℂ] B) (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0)
    (a : A) : orthAddHom φ ψ horth a = φ a + ψ a := rfl

private def mk2 {D : Type*} (a b c d : D) : CStarMatrix (Fin 2) (Fin 2) D :=
  CStarMatrix.ofMatrix (Matrix.of ![![a, b], ![c, d]])

private lemma mk2_mul {D : Type*} [NonUnitalRing D] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D) :
    mk2 a₁ b₁ c₁ d₁ * mk2 a₂ b₂ c₂ d₂ =
      mk2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  refine CStarMatrix.ext fun i j ↦ ?_
  rw [CStarMatrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

private lemma mk2_add {D : Type*} [Add D] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : D) :
    mk2 a₁ b₁ c₁ d₁ + mk2 a₂ b₂ c₂ d₂ =
      mk2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  refine CStarMatrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma mk2_smul {D : Type*} [SMul ℂ D] (z : ℂ) (a b c d : D) :
    z • mk2 a b c d = mk2 (z • a) (z • b) (z • c) (z • d) := by
  refine CStarMatrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma mk2_star {D : Type*} [Star D] (a b c d : D) :
    star (mk2 a b c d) = mk2 (star a) (star c) (star b) (star d) := by
  refine CStarMatrix.ext fun i j ↦ ?_
  rw [CStarMatrix.star_apply]
  fin_cases i <;> fin_cases j <;> rfl

private lemma mk2_zero {D : Type*} [Zero D] : mk2 (0 : D) 0 0 0 = 0 := by
  refine CStarMatrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

private def orthRotationNonUnital (φ ψ : A →⋆ₙₐ[ℂ] B)
    (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) (t : unitInterval) :
    A →⋆ₙₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) (Unitization ℂ B) :=
  let θ : ℝ := (t : ℝ) * (Real.pi / 2)
  let c : ℂ := (Real.cos θ : ℂ)
  let s : ℂ := (Real.sin θ : ℂ)
  { toFun := fun a ↦
      mk2 ((φ a + (c * c) • ψ a : B) : Unitization ℂ B)
        (((c * s) • ψ a : B) : Unitization ℂ B)
        (((s * c) • ψ a : B) : Unitization ℂ B)
        (((s * s) • ψ a : B) : Unitization ℂ B)
    map_mul' := fun a b ↦ by
      have horth' : ψ a * φ b = 0 := by
        have h := congrArg star (horth (star b) (star a))
        simpa [star_mul, map_star] using h
      have hcs : c * c + s * s = 1 := by
        dsimp only [c, s]; rw [← sq, ← sq]; exact_mod_cast Real.cos_sq_add_sin_sq θ
      have hcs1 : c * c * (c * c) + s * c * (c * s) = c * c := by
        calc c * c * (c * c) + s * c * (c * s) = c * c * (c * c + s * s) := by ring
          _ = c * c := by rw [hcs, mul_one]
      have hcs2 : c * s * (c * c) + s * s * (c * s) = c * s := by
        calc c * s * (c * c) + s * s * (c * s) = c * s * (c * c + s * s) := by ring
          _ = c * s := by rw [hcs, mul_one]
      have hcs3 : c * c * (s * c) + s * c * (s * s) = s * c := by
        calc c * c * (s * c) + s * c * (s * s) = s * c * (c * c + s * s) := by ring
          _ = s * c := by rw [hcs, mul_one]
      have hcs4 : c * s * (s * c) + s * s * (s * s) = s * s := by
        calc c * s * (s * c) + s * s * (s * s) = s * s * (c * c + s * s) := by ring
          _ = s * s := by rw [hcs, mul_one]
      rw [mk2_mul]
      congr 1
      · rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add]
        congr 1
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, horth, horth',
          smul_zero, add_zero, zero_add, map_mul, add_assoc, ← add_smul, hcs1]
      · rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add]
        congr 1
        simp only [add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, horth,
          zero_add, map_mul, ← add_smul, hcs2]
      · rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add]
        congr 1
        simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, horth',
          smul_zero, zero_add, map_mul, ← add_smul, hcs3]
      · rw [← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_add]
        congr 1
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, map_mul, ← add_smul, hcs4]
    map_zero' := by simp [mk2_zero]
    map_add' := fun a b ↦ by
      rw [mk2_add]
      congr 1
      · rw [← Unitization.inr_add]; congr 1; simp only [map_add, smul_add]; abel
      · rw [← Unitization.inr_add]; congr 1; simp only [map_add, smul_add]
      · rw [← Unitization.inr_add]; congr 1; simp only [map_add, smul_add]
      · rw [← Unitization.inr_add]; congr 1; simp only [map_add, smul_add]
    map_smul' := fun z a ↦ by
      change mk2 _ _ _ _ = z • mk2 _ _ _ _
      rw [mk2_smul]
      congr 1
      · rw [← Unitization.inr_smul]; congr 1; simp [smul_add, smul_comm z]
      · rw [← Unitization.inr_smul]; congr 1; simp [smul_comm z]
      · rw [← Unitization.inr_smul]; congr 1; simp [smul_comm z]
      · rw [← Unitization.inr_smul]; congr 1; simp [smul_comm z]
    map_star' := fun a ↦ by
      have hc : star c = c := by rw [Complex.star_def, Complex.conj_ofReal]
      have hs : star s = s := by rw [Complex.star_def, Complex.conj_ofReal]
      rw [mk2_star]
      congr 1
      · rw [← Unitization.inr_star]; congr 1; simp [hc, map_star]
      · rw [← Unitization.inr_star]; congr 1; simp [hc, hs, mul_comm c s, map_star]
      · rw [← Unitization.inr_star]; congr 1; simp [hc, hs, mul_comm s c, map_star]
      · rw [← Unitization.inr_star]; congr 1; simp [hs, map_star] }

private def orthRotationPath (φ ψ : A →⋆ₙₐ[ℂ] B) (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0)
    (t : unitInterval) : Unitization ℂ A →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) (Unitization ℂ B) :=
  Unitization.starLift (orthRotationNonUnital φ ψ horth t)

private lemma continuous_orthRotationPath (φ ψ : A →⋆ₙₐ[ℂ] B)
    (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) (x : Unitization ℂ A) :
    Continuous fun t ↦ orthRotationPath φ ψ horth t x := by
  have hθ : Continuous fun t : unitInterval ↦ ((t : ℝ) * (Real.pi / 2) : ℝ) :=
    continuous_subtypeVal.mul continuous_const
  have hc : Continuous fun t : unitInterval ↦ (Real.cos ((t : ℝ) * (Real.pi / 2)) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have hs : Continuous fun t : unitInterval ↦ (Real.sin ((t : ℝ) * (Real.pi / 2)) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
  have hfun : (fun t : unitInterval ↦ orthRotationPath φ ψ horth t x) =
      fun t : unitInterval ↦
        algebraMap ℂ (CStarMatrix (Fin 2) (Fin 2) (Unitization ℂ B)) x.fst +
          orthRotationNonUnital φ ψ horth t x.snd := by
    funext t
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x]
    rw [map_add]
    congr 1
    · rw [← Unitization.algebraMap_eq_inl, AlgHomClass.commutes]
    · exact DFunLike.congr_fun
        (Unitization.starLift.symm_apply_apply (orthRotationNonUnital φ ψ horth t)) x.snd
  rw [hfun]
  refine continuous_const.add
    (CStarMatrix.ofMatrixL.continuous.comp (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_))
  fin_cases i <;> fin_cases j
  · exact Unitization.continuous_inr.comp (continuous_const.add ((hc.mul hc).smul continuous_const))
  · exact Unitization.continuous_inr.comp ((hc.mul hs).smul continuous_const)
  · exact Unitization.continuous_inr.comp ((hs.mul hc).smul continuous_const)
  · exact Unitization.continuous_inr.comp ((hs.mul hs).smul continuous_const)

private lemma orthRotationPath_zero (φ ψ : A →⋆ₙₐ[ℂ] B)
    (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) :
    orthRotationPath φ ψ horth 0 =
      (diagTwoStarAlgHom (Unitization ℂ B)).comp
        ((Unitization.starMap (orthAddHom φ ψ horth)).prod
          ((StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A))) := by
  refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
  change orthRotationPath φ ψ horth 0 (Unitization.inr a) = _
  have hl : orthRotationPath φ ψ horth 0 (Unitization.inr a) =
      orthRotationNonUnital φ ψ horth 0 a :=
    DFunLike.congr_fun
      (Unitization.starLift.symm_apply_apply (orthRotationNonUnital φ ψ horth 0)) a
  rw [hl]
  refine CStarMatrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orthRotationNonUnital, mk2, Real.cos_zero, Real.sin_zero,
      Unitization.fstStarAlgHom_apply]

private lemma orthRotationPath_one (φ ψ : A →⋆ₙₐ[ℂ] B)
    (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) :
    orthRotationPath φ ψ horth 1 =
      (diagTwoStarAlgHom (Unitization ℂ B)).comp
        ((Unitization.starMap φ).prod (Unitization.starMap ψ)) := by
  refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
  change orthRotationPath φ ψ horth 1 (Unitization.inr a) = _
  have hl : orthRotationPath φ ψ horth 1 (Unitization.inr a) =
      orthRotationNonUnital φ ψ horth 1 a :=
    DFunLike.congr_fun
      (Unitization.starLift.symm_apply_apply (orthRotationNonUnital φ ψ horth 1)) a
  rw [hl]
  refine CStarMatrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [orthRotationNonUnital, mk2, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- **Orthogonal additivity of $K_0$**: if $\varphi(a_1) \psi(a_2) = 0$ for all $a_1, a_2$, then
$K_0(\varphi +_\perp \psi) = K_0(\varphi) + K_0(\psi)$. -/
theorem NonUnitalK0.map_orthAdd (φ ψ : A →⋆ₙₐ[ℂ] B) (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) :
    NonUnitalK0.map (orthAddHom φ ψ horth) = NonUnitalK0.map φ + NonUnitalK0.map ψ := by
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  have hhom := StarProjection.OrderedK0.map_eq_of_homotopy
    (continuous_orthRotationPath φ ψ horth)
  rw [orthRotationPath_zero, orthRotationPath_one] at hhom
  ext x
  have hfl := congrArg (flattenOrderedK0 (Unitization ℂ B) 2) (DFunLike.congr_fun hhom x.val)
  have hcomp_k0 (g : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B × Unitization ℂ B) :
      StarProjection.OrderedK0.map ((diagTwoStarAlgHom (Unitization ℂ B)).comp g) x.val =
      StarProjection.OrderedK0.map (diagTwoStarAlgHom (Unitization ℂ B))
        (StarProjection.OrderedK0.map g x.val) :=
    (DFunLike.congr_fun
      (orderedK0_map_comp_eq (diagTwoStarAlgHom (Unitization ℂ B)) g
        ((diagTwoStarAlgHom (Unitization ℂ B)).comp g) (fun _ ↦ rfl)) x.val).symm
  rw [hcomp_k0, hcomp_k0, flattenOrderedK0_comp_diagTwo, flattenOrderedK0_comp_diagTwo] at hfl
  have hfst (f₁ f₂ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B) :
      StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.fstStarRingHom
        (StarProjection.OrderedK0.map (f₁.prod f₂) x.val) =
      StarProjection.OrderedK0.map f₁ x.val :=
    DFunLike.congr_fun
      (orderedK0_map_comp_eq StarProjection.ProjectionMonoid.fstStarRingHom (f₁.prod f₂) f₁
        (fun _ ↦ rfl)) x.val
  have hsnd (f₁ f₂ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B) :
      StarProjection.OrderedK0.map StarProjection.ProjectionMonoid.sndStarRingHom
        (StarProjection.OrderedK0.map (f₁.prod f₂) x.val) =
      StarProjection.OrderedK0.map f₂ x.val :=
    DFunLike.congr_fun
      (orderedK0_map_comp_eq StarProjection.ProjectionMonoid.sndStarRingHom (f₁.prod f₂) f₂
        (fun _ ↦ rfl)) x.val
  rw [hfst, hsnd, hfst, hsnd] at hfl
  have hzero : StarProjection.OrderedK0.map
      ((StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A)) x.val =
      0 := by
    have hcomp := orderedK0_map_comp_eq (StarAlgHom.ofId ℂ (Unitization ℂ B))
      (Unitization.fstStarAlgHom ℂ A)
      ((StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A)) (fun _ ↦ rfl)
    rw [← DFunLike.congr_fun hcomp x.val, AddMonoidHom.comp_apply, x.val_mem, map_zero]
  rw [hzero, add_zero] at hfl
  exact hfl

/-- **Orthogonal additivity of $K_1$**: if $\varphi(a_1) \psi(a_2) = 0$ for all $a_1, a_2$, then
$K_1(\varphi +_\perp \psi) = K_1(\varphi) + K_1(\psi)$. -/
theorem NonUnitalK1.map_orthAdd (φ ψ : A →⋆ₙₐ[ℂ] B) (horth : ∀ a₁ a₂ : A, φ a₁ * ψ a₂ = 0) :
    NonUnitalK1.map (orthAddHom φ ψ horth) = NonUnitalK1.map φ + NonUnitalK1.map ψ := by
  let _ : PartialOrder (Unitization ℂ A) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ A) := CStarAlgebra.spectralOrderedRing _
  let _ : PartialOrder (Unitization ℂ B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (Unitization ℂ B) := CStarAlgebra.spectralOrderedRing _
  have hhom := K1Group.map_eq_of_homotopy (continuous_orthRotationPath φ ψ horth)
  rw [orthRotationPath_zero, orthRotationPath_one] at hhom
  refine AddMonoidHom.ext fun x ↦ ?_
  let y : K1Group (Unitization ℂ A) := x
  have hfl := congrArg (flattenK1 (Unitization ℂ B) 2) (DFunLike.congr_fun hhom y)
  rw [K1Group.map_comp, K1Group.map_comp, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    flattenK1_comp_diagTwo, flattenK1_comp_diagTwo] at hfl
  rw [← AddMonoidHom.comp_apply, ← K1Group.map_comp, ← AddMonoidHom.comp_apply, ← K1Group.map_comp,
    ← AddMonoidHom.comp_apply, ← K1Group.map_comp, ← AddMonoidHom.comp_apply, ← K1Group.map_comp]
    at hfl
  have h1 : (StarAlgHom.fst ℂ (Unitization ℂ B) (Unitization ℂ B)).comp
      ((Unitization.starMap (orthAddHom φ ψ horth)).prod
        ((StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A))) =
      Unitization.starMap (orthAddHom φ ψ horth) := StarAlgHom.ext fun _ ↦ rfl
  have h2 : (StarAlgHom.snd ℂ (Unitization ℂ B) (Unitization ℂ B)).comp
      ((Unitization.starMap (orthAddHom φ ψ horth)).prod
        ((StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A))) =
      (StarAlgHom.ofId ℂ (Unitization ℂ B)).comp (Unitization.fstStarAlgHom ℂ A) :=
    StarAlgHom.ext fun _ ↦ rfl
  have h3 : (StarAlgHom.fst ℂ (Unitization ℂ B) (Unitization ℂ B)).comp
      ((Unitization.starMap φ).prod (Unitization.starMap ψ)) =
      Unitization.starMap φ := StarAlgHom.ext fun _ ↦ rfl
  have h4 : (StarAlgHom.snd ℂ (Unitization ℂ B) (Unitization ℂ B)).comp
      ((Unitization.starMap φ).prod (Unitization.starMap ψ)) =
      Unitization.starMap ψ := StarAlgHom.ext fun _ ↦ rfl
  rw [h1, h2, h3, h4, K1Group.map_comp, AddMonoidHom.comp_apply] at hfl
  have hzero : K1Group.map (Unitization.fstStarAlgHom ℂ A) y = 0 :=
    NonUnitalK1.k1Group_complex_eq_zero _
  rw [hzero, map_zero, add_zero] at hfl
  exact hfl

end OrthogonalAdditivity

end CStarAlgebra
