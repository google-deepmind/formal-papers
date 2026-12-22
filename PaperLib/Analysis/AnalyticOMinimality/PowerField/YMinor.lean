module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.SmoothDecomp

/-!
# Minor Linear Algebra and Free `y`-Column Extensions

This module provides generic minor-rank linear algebra, `y`-Jacobian minor polynomials, and
coordinate-equivalence extensions for `SmoothPowerPiece`s reused across `FiberCut` and
`HilbertJump`.

Main results:
- `Real.matrix_col_mem_span_of_minors_zero`, `Real.cramer_solution_of_minors_zero`,
  `Real.not_surjective_xCoord_ker_of_all_yMinors_zero`: generic minor-rank linear algebra.
- `Real.yJacMinorPoly`, `Real.yJacDetPoly`, `Real.allYJacMinorPolys`: `y`-Jacobian minors.
- `Real.SmoothPowerPiece.changeCoordEquiv`, `Real.exists_coordEquiv_extend_yCols`,
  `Real.eval_tangentDerivPoly_xCoord_eq_zero`: extending a rank-`r` `y`-minor to a full
  `c × c` pivot basis whose tangent derivatives annihilate `x`-coordinates.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

/-! ### 1. Generic Matrix Minor Linear Algebra and `y`-Jacobian Polynomials -/

/-- If an `r × r` minor `(rowEmb, colEmb)` of `M` has nonzero determinant and every
`(r + 1) × (r + 1)` bordered minor `(Fin.snoc rowEmb row, Fin.snoc colEmb col)` vanishes, then
every column of `M` is a linear combination of the `r` pivot columns `colEmb` with Cramer
coefficients `u = S⁻¹ *ᵥ (M (rowEmb ·) col)`. -/
theorem matrix_col_mem_span_of_minors_zero {ι₁ ι₂ : Type*} {r : ℕ}
    (M : Matrix ι₁ ι₂ ℝ) (rowEmb : Fin r → ι₁) (colEmb : Fin r → ι₂)
    (hdet : (M.submatrix rowEmb colEmb).det ≠ 0)
    (hminors : ∀ (row : ι₁) (col : ι₂),
      (M.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0)
    (col : ι₂) :
    let u : Fin r → ℝ := (M.submatrix rowEmb colEmb)⁻¹ *ᵥ (fun a ↦ M (rowEmb a) col)
    ∀ row : ι₁, M row col = ∑ b : Fin r, u b * M row (colEmb b) := by
  intro u row
  let S : Matrix (Fin r) (Fin r) ℝ := M.submatrix rowEmb colEmb
  have hSu : S *ᵥ u = fun a ↦ M (rowEmb a) col := by
    dsimp only [u, S]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    M.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col)
  let U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    Matrix.of fun a b ↦
      (if a = b then (1 : ℝ) else 0) +
        Fin.lastCases (Fin.lastCases (0 : ℝ) (fun i ↦ -u i) a) (fun _ ↦ 0) b
  have hU_tri : U.IsUpperTriangular := by
    intro a b hab
    change (if a = b then (1 : ℝ) else 0) +
      Fin.lastCases (Fin.lastCases (0 : ℝ) (fun i ↦ -u i) a) (fun _ ↦ 0) b = 0
    have hne : a ≠ b := ne_of_gt hab
    simp only [hne, ↓reduceIte, zero_add]
    revert hab
    refine Fin.lastCases ?_ (fun j _ ↦ by simp) b
    intro hlt
    exact False.elim (not_lt_of_ge (Fin.le_last a) hlt)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    change (if a = a then (1 : ℝ) else 0) +
      Fin.lastCases (Fin.lastCases (0 : ℝ) (fun i ↦ -u i) a) (fun _ ↦ 0) a = 1
    simp only [↓reduceIte]
    refine Fin.lastCases (by simp) (fun j ↦ by simp) a
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := A * U
  have hB_left : ∀ (i : Fin (r + 1)) (j : Fin r), B i j.castSucc = A i j.castSucc := by
    intro i j
    simp only [B, Matrix.mul_apply, U, Matrix.of_apply, Fin.lastCases_castSucc, add_zero]
    rw [Finset.sum_eq_single j.castSucc]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hB_last : ∀ i : Fin (r + 1),
      B i (Fin.last r) = A i (Fin.last r) - ∑ b : Fin r, A i b.castSucc * u b := by
    intro i
    simp only [B, Matrix.mul_apply, U, Matrix.of_apply, Fin.lastCases_last, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, zero_add, Fin.lastCases_castSucc, mul_neg,
      Finset.sum_neg_distrib, add_zero, mul_one]
    ring
  have hB_last_cast : ∀ a : Fin r, B a.castSucc (Fin.last r) = 0 := by
    intro a
    rw [hB_last]
    have h1 : A a.castSucc (Fin.last r) = M (rowEmb a) col := by
      simp [A, Matrix.submatrix_apply, Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : (∑ b : Fin r, A a.castSucc b.castSucc * u b) = (S *ᵥ u) a := by
      simp only [S, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, Fin.snoc_castSucc]
    rw [h1, h2, hSu, sub_self]
  have hB_det : B.det = (B (Fin.last r) (Fin.last r)) * S.det := by
    rw [Matrix.det_succ_column B (Fin.last r), Fin.sum_univ_castSucc]
    have hsum0 : (∑ i : Fin r, (-1 : ℝ) ^ (i.castSucc.val + (Fin.last r).val) *
        B i.castSucc (Fin.last r) *
        (B.submatrix i.castSucc.succAbove (Fin.last r).succAbove).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hB_last_cast i, mul_zero, zero_mul]
    rw [hsum0, zero_add]
    have hsign : (-1 : ℝ) ^ ((Fin.last r).val + (Fin.last r).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : B.submatrix (Fin.last r).succAbove (Fin.last r).succAbove = S := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, hB_left, A, S, Fin.snoc_castSucc]
    rw [hsign, one_mul, hsub]
  have hB_det0 : B.det = 0 := by
    rw [Matrix.det_mul, hminors row col, hU_det, mul_one]
  rw [hB_det] at hB_det0
  have hval0 : B (Fin.last r) (Fin.last r) = 0 := (mul_eq_zero.mp hB_det0).resolve_right hdet
  rw [hB_last] at hval0
  have hlast_eq : A (Fin.last r) (Fin.last r) = M row col := by
    simp [A, Matrix.submatrix_apply, Fin.snoc_last]
  have hsum_eq : (∑ b : Fin r, A (Fin.last r) b.castSucc * u b) =
      ∑ b : Fin r, u b * M row (colEmb b) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [A, Matrix.submatrix_apply, Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
  rw [hlast_eq, hsum_eq, sub_eq_zero] at hval0
  exact hval0

/-- Cramer reconstruction: if `v = M *ᵥ w` and `M` has an invertible `r × r` minor
`(rowEmb, colEmb)` with all `(r + 1) × (r + 1)` bordered minors vanishing, then `v` equals the
linear combination of the `r` pivot columns with coefficients `S⁻¹ *ᵥ (v ∘ rowEmb)`. -/
theorem cramer_solution_of_minors_zero {ι₁ ι₂ : Type*} [Fintype ι₂] {r : ℕ}
    (M : Matrix ι₁ ι₂ ℝ) (rowEmb : Fin r → ι₁) (colEmb : Fin r → ι₂)
    (hdet : (M.submatrix rowEmb colEmb).det ≠ 0)
    (hminors : ∀ (row : ι₁) (col : ι₂),
      (M.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0)
    (v : ι₁ → ℝ) (w : ι₂ → ℝ) (hv : M *ᵥ w = v) :
    let lam : Fin r → ℝ := (M.submatrix rowEmb colEmb)⁻¹ *ᵥ (v ∘ rowEmb)
    ∀ row : ι₁, v row = ∑ b : Fin r, lam b * M row (colEmb b) := by
  intro lam row
  let S : Matrix (Fin r) (Fin r) ℝ := M.submatrix rowEmb colEmb
  let u : ι₂ → Fin r → ℝ := fun col ↦ S⁻¹ *ᵥ (fun a ↦ M (rowEmb a) col)
  have hspan : ∀ (col : ι₂) (row' : ι₁), M row' col = ∑ b : Fin r, u col b * M row' (colEmb b) :=
    fun col row' ↦ matrix_col_mem_span_of_minors_zero M rowEmb colEmb hdet hminors col row'
  let c : Fin r → ℝ := fun b ↦ ∑ col : ι₂, u col b * w col
  have hvc : ∀ row' : ι₁, v row' = ∑ b : Fin r, c b * M row' (colEmb b) := by
    intro row'
    rw [← hv]
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ col : ι₂, M row' col * w col
        = ∑ col : ι₂, (∑ b : Fin r, u col b * M row' (colEmb b)) * w col :=
          Finset.sum_congr rfl fun col _ ↦ by rw [hspan col row']
      _ = ∑ col : ι₂, ∑ b : Fin r, (u col b * w col) * M row' (colEmb b) :=
          Finset.sum_congr rfl fun col _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ b : Fin r, ∑ col : ι₂, (u col b * w col) * M row' (colEmb b) := Finset.sum_comm
      _ = ∑ b : Fin r, c b * M row' (colEmb b) :=
          Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul]
  have hc_eq : c = lam := by
    have hSc : S *ᵥ c = v ∘ rowEmb := by
      ext a
      simp only [S, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      rw [hvc (rowEmb a)]
      exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    dsimp only [lam, S]
    rw [← hSc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rw [← hc_eq]
  exact hvc row

/-- An `r × r` minor of the `y`-Jacobian of `H` indexed by `(rowEmb, colEmb)`. -/
noncomputable def yJacMinorPoly {n m s c r : ℕ} (exps : Fin s → ℝ)
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r → Fin c) (colEmb : Fin r → Fin m) :
    MvPolynomial (PowerVar n m s) ℝ :=
  (Matrix.of fun a b : Fin r ↦ pderivPower exps (Fin.natAdd n (colEmb b)) (H (rowEmb a))).det

lemma yJacMinorPoly_def {n m s c r : ℕ} (exps : Fin s → ℝ)
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (rowEmb : Fin r → Fin c) (colEmb : Fin r → Fin m) :
    yJacMinorPoly exps H rowEmb colEmb =
      (Matrix.of fun a b : Fin r ↦
        pderivPower exps (Fin.natAdd n (colEmb b)) (H (rowEmb a))).det := rfl

/-- The full `m × m` `y`-Jacobian determinant of `h : Fin m → MvPolynomial (PowerVar n m s) ℝ`. -/
noncomputable def yJacDetPoly {n m s : ℕ} (exps : Fin s → ℝ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) :
    MvPolynomial (PowerVar n m s) ℝ :=
  yJacMinorPoly exps h id id

lemma yJacDetPoly_def {n m s : ℕ} (exps : Fin s → ℝ)
    (h : Fin m → MvPolynomial (PowerVar n m s) ℝ) :
    yJacDetPoly exps h = yJacMinorPoly exps h id id := rfl

/-- List of all `k × k` `y`-Jacobian minors of `H`. -/
noncomputable def allYJacMinorPolys {n m s c : ℕ} (exps : Fin s → ℝ)
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    List (MvPolynomial (PowerVar n m s) ℝ) :=
  let e := (Fintype.equivFin ((Fin k → Fin c) × (Fin k → Fin m))).symm
  (List.finRange _).map fun idx ↦ yJacMinorPoly exps H (e idx).1 (e idx).2

lemma allYJacMinorPolys_def {n m s c : ℕ} (exps : Fin s → ℝ)
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) :
    allYJacMinorPolys exps H k =
      let e := (Fintype.equivFin ((Fin k → Fin c) × (Fin k → Fin m))).symm
      (List.finRange _).map fun idx ↦ yJacMinorPoly exps H (e idx).1 (e idx).2 := rfl

lemma mem_allYJacMinorPolys_iff {n m s c : ℕ} (exps : Fin s → ℝ)
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (k : ℕ)
    (p : MvPolynomial (PowerVar n m s) ℝ) :
    p ∈ allYJacMinorPolys exps H k ↔
      ∃ (rowEmb : Fin k → Fin c) (colEmb : Fin k → Fin m),
        p = yJacMinorPoly exps H rowEmb colEmb := by
  rw [allYJacMinorPolys_def, List.mem_map]
  let e := (Fintype.equivFin ((Fin k → Fin c) × (Fin k → Fin m))).symm
  constructor
  · rintro ⟨idx, _, rfl⟩; exact ⟨(e idx).1, (e idx).2, rfl⟩
  · rintro ⟨rowEmb, colEmb, rfl⟩
    refine ⟨e.symm (rowEmb, colEmb), List.mem_finRange _, ?_⟩
    change yJacMinorPoly exps H (e (e.symm (rowEmb, colEmb))).1 (e (e.symm (rowEmb, colEmb))).2 = _
    rw [Equiv.apply_symm_apply]

/-- If `J` is a `c × (n + m)` matrix of full row rank `c` whose `c × c` `y`-minors all vanish,
then `xCoord` is NOT surjective on `ker J`. -/
theorem not_surjective_xCoord_ker_of_all_yMinors_zero {n m c : ℕ}
    (J : Matrix (Fin c) (Fin (n + m)) ℝ)
    (hfull : ∃ colEmb : Fin c → Fin (n + m), (J.submatrix id colEmb).det ≠ 0)
    (hy0 : ∀ colEmb : Fin c → Fin m,
      (J.submatrix id (fun b ↦ Fin.natAdd n (colEmb b))).det = 0) :
    ¬ Function.Surjective (fun v : {v : Fin (n + m) → ℝ // J *ᵥ v = 0} ↦ xCoord v.val) := by
  classical
  intro hsurj
  obtain ⟨colEmb, hdet⟩ := hfull
  have hcol_inj : Function.Injective colEmb := by
    intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_column_eq hne fun r ↦ by
      simp [Matrix.submatrix_apply, hab])
  let S : Matrix (Fin c) (Fin c) ℝ := J.submatrix id colEmb
  let Jy : Matrix (Fin c) (Fin m) ℝ := Matrix.of fun a j ↦ J a (Fin.natAdd n j)
  have hJy_surj : Function.Surjective (fun w : Fin m → ℝ ↦ Jy *ᵥ w) := by
    intro b
    let u : Fin c → ℝ := S⁻¹ *ᵥ b
    let v₀ : Fin (n + m) → ℝ := fun k ↦ if h : ∃ i : Fin c, colEmb i = k then u h.choose else 0
    have hJv₀ : J *ᵥ v₀ = b := by
      have hSu : S *ᵥ u = b := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      rw [← hSu]
      ext a
      simp only [Matrix.mulVec, dotProduct, S, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image colEmb))]
      · rw [Finset.sum_image (fun x _ y _ hxy ↦ hcol_inj hxy)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hex : ∃ i' : Fin c, colEmb i' = colEmb i := ⟨i, rfl⟩
        have hch : hex.choose = i := hcol_inj hex.choose_spec
        simp only [v₀, hex, ↓reduceDIte, hch]
      · intro k _ hk
        have hnot : ¬ ∃ i : Fin c, colEmb i = k := fun ⟨i, hi⟩ ↦
          hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        simp [v₀, hnot]
    obtain ⟨⟨v₁, hv₁⟩, hv₁x⟩ := hsurj (xCoord v₀)
    refine ⟨yCoord (v₀ - v₁), ?_⟩
    have hsub : J *ᵥ (v₀ - v₁) = b := by rw [Matrix.mulVec_sub, hJv₀, hv₁, sub_zero]
    rw [← hsub]
    ext a
    simp only [Matrix.mulVec, dotProduct, Jy, Matrix.of_apply, yCoord_def, Fin.sum_univ_add]
    have hx0 : ∀ i : Fin n, (v₀ - v₁) (Fin.castAdd m i) = 0 := fun i ↦ by
      have hi := congrFun hv₁x i
      simp only [xCoord_def] at hi
      simp [Pi.sub_apply, hi]
    simp [hx0]
  let B : Matrix (Fin m) (Fin c) ℝ :=
    Matrix.of fun j i ↦ (hJy_surj (Pi.single i (1 : ℝ))).choose j
  have hJB : Jy * B = 1 := by
    ext a i
    have hi := congrFun (hJy_surj (Pi.single i (1 : ℝ))).choose_spec a
    simpa only [Matrix.mul_apply, B, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Pi.single_apply, eq_comm] using hi
  have hdet1 : (Jy * B).det = 1 := by rw [hJB, Matrix.det_one]
  have hdet0 : (Jy * B).det = 0 := by
    rw [← Matrix.det_transpose]
    have hrows : (Jy * B)ᵀ =
        fun i : Fin c ↦ ∑ j : Fin m, B j i • (fun a : Fin c ↦ Jy a j) := by
      ext i a
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [hrows]
    have hsum := (Matrix.detRowAlternating (R := ℝ) (n := Fin c)).toMultilinearMap.map_sum_finset
      (g := fun (i : Fin c) (j : Fin m) ↦ B j i • (fun a : Fin c ↦ Jy a j))
      (A := fun _ ↦ (Finset.univ : Finset (Fin m)))
    change (Matrix.detRowAlternating (R := ℝ) (n := Fin c)).toMultilinearMap
        (fun i ↦ ∑ j ∈ (Finset.univ : Finset (Fin m)), B j i • (fun a ↦ Jy a j)) = 0
    rw [hsum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    have hdetf : (Matrix.detRowAlternating (R := ℝ) (n := Fin c)).toMultilinearMap
        (fun i a ↦ Jy a (f i)) = 0 := by
      change (Matrix.of fun i a ↦ Jy a (f i)).det = 0
      rw [← Matrix.det_transpose]
      have hsub : (Matrix.of fun i a ↦ Jy a (f i))ᵀ =
          J.submatrix id (fun b ↦ Fin.natAdd n (f b)) := by
        ext a b; simp [Jy]
      rw [hsub]
      exact hy0 f
    rw [hdetf, mul_zero]
  linarith

/-! ### 2. Coordinate-Equivalence Switching and Free `y`-Column Extension -/

/-- Replacing the dependent-coordinate equivalence `P.e` of a `SmoothPowerPiece` by another
equivalence `e'` (adding `(jacDetPoly P.e P.H)^2` to `ineqs`) yields a smooth piece of the same
dimension `d` whose point set is `P.toSet ∩ {z | jacDetPoly e' P.H z ≠ 0}`. -/
noncomputable def SmoothPowerPiece.changeCoordEquiv {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (e' : Fin P.c ⊕ Fin d ≃ Fin (n + m)) :
    SmoothPowerPiece (n := n) (m := m) exps d where
  c := P.c
  e := e'
  H := P.H
  extraEqs := P.extraEqs
  ineqs := (jacDetPoly exps P.e P.H) ^ 2 :: P.ineqs
  hopen := by
    intro z₀ hz₀
    have hdet₀ : evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z₀ ≠ 0 := by
      have hsq : 0 < evalPowerPolyVec exps ((jacDetPoly exps P.e P.H) ^ 2) z₀ :=
        hz₀.2.2.2.2 _ List.mem_cons_self
      rw [evalPowerPolyVec_pow] at hsq
      intro h0; rw [h0] at hsq; norm_num at hsq
    have hz₀_P : z₀ ∈ P.toSet :=
      ⟨hz₀.1, hz₀.2.1, hz₀.2.2.1, hdet₀, fun g hg ↦ hz₀.2.2.2.2 g (List.mem_cons_of_mem _ hg)⟩
    obtain ⟨W₁, hW₁_open, hz₀_W₁, hW₁⟩ := P.hopen z₀ hz₀_P
    let W₂ : Set (Fin (n + m) → ℝ) :=
      {z | z ∈ posYDomain n m ∧ evalPowerPolyVec exps (jacDetPoly exps e' P.H) z ≠ 0}
    refine ⟨W₁ ∩ W₂, hW₁_open.inter (isOpen_inter_evalPowerPolyVec_ne_zero exps _),
      ⟨hz₀_W₁, P.subset_posYDomain hz₀_P, hz₀.2.2.2.1⟩, fun z ⟨hzW₁, hzW₂⟩ hH ↦ ?_⟩
    have hzP : z ∈ P.toSet := hW₁ z hzW₁ hH
    refine ⟨hzP.1, hzP.2.1, hzP.2.2.1, hzW₂.2, fun g hg ↦ ?_⟩
    rcases List.mem_cons.mp hg with rfl | hgP
    · rw [evalPowerPolyVec_pow]; exact sq_pos_of_ne_zero hzP.2.2.2.1
    · exact hzP.2.2.2.2 g hgP

@[simp] lemma SmoothPowerPiece.mem_changeCoordEquiv_toSet_iff {n m s d : ℕ} {exps : Fin s → ℝ}
    (P : SmoothPowerPiece (n := n) (m := m) exps d)
    (e' : Fin P.c ⊕ Fin d ≃ Fin (n + m)) (z : Fin (n + m) → ℝ) :
    z ∈ (P.changeCoordEquiv e').toSet ↔
      z ∈ P.toSet ∧ evalPowerPolyVec exps (jacDetPoly exps e' P.H) z ≠ 0 := by
  simp only [SmoothPowerPiece.toSet_def, SmoothPowerPiece.changeCoordEquiv, smoothPieceSet_def,
    mem_ofPred_eq, List.mem_cons]
  constructor
  · rintro ⟨hbox, hH, hEx, hdet', hgt⟩
    have hsq : 0 < evalPowerPolyVec exps ((jacDetPoly exps P.e P.H) ^ 2) z := hgt _ (Or.inl rfl)
    rw [evalPowerPolyVec_pow] at hsq
    have hdet : evalPowerPolyVec exps (jacDetPoly exps P.e P.H) z ≠ 0 := by
      intro h0; rw [h0] at hsq; norm_num at hsq
    exact ⟨⟨hbox, hH, hEx, hdet, fun g hg ↦ hgt g (Or.inr hg)⟩, hdet'⟩
  · rintro ⟨⟨hbox, hH, hEx, hdet, hgt⟩, hdet'⟩
    refine ⟨hbox, hH, hEx, hdet', fun g hg ↦ ?_⟩
    rcases hg with rfl | hgP
    · rw [evalPowerPolyVec_pow]; exact sq_pos_of_ne_zero hdet
    · exact hgt g hgP

/-- Extending `r < m` pivot `y`-columns of `J(z₀)` by `c - r` `x`-columns to an invertible `c × c`
submatrix of `J(z₀)`, leaving at least one free `y`-coordinate. -/
theorem exists_coordEquiv_extend_yCols {n m s c d r : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (z₀ : Fin (n + m) → ℝ)
    (hdet : evalPowerPolyVec exps (jacDetPoly exps e H) z₀ ≠ 0)
    (hr : r < m) (rowEmb : Fin r → Fin c) (colEmb : Fin r → Fin m)
    (hyDet : evalPowerPolyVec exps (yJacMinorPoly exps H rowEmb colEmb) z₀ ≠ 0)
    (hyMax : ∀ p ∈ allYJacMinorPolys exps H (r + 1), evalPowerPolyVec exps p z₀ = 0) :
    ∃ e' : Fin c ⊕ Fin d ≃ Fin (n + m),
      evalPowerPolyVec exps (jacDetPoly exps e' H) z₀ ≠ 0 ∧
      (∀ b : Fin r, ∃ k : Fin c, e' (Sum.inl k) = Fin.natAdd n (colEmb b)) ∧
      (∃ (a : Fin d) (j : Fin m), e' (Sum.inr a) = Fin.natAdd n j) := by
  classical
  let J : Matrix (Fin c) (Fin (n + m)) ℝ :=
    Matrix.of fun row col ↦ evalPowerPolyVec exps (pderivPower exps col (H row)) z₀
  let Jy : Matrix (Fin c) (Fin m) ℝ := Matrix.of fun row j ↦ J row (Fin.natAdd n j)
  have hJy_det : (Jy.submatrix rowEmb colEmb).det ≠ 0 := by
    have hsub : Jy.submatrix rowEmb colEmb = Matrix.of fun a b ↦
        evalPowerPolyVec exps (pderivPower exps (Fin.natAdd n (colEmb b)) (H (rowEmb a))) z₀ := by
      ext a b; rfl
    rw [hsub]
    simpa only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply] using hyDet
  have hJy_minors : ∀ (row : Fin c) (col : Fin m),
      (Jy.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0 := by
    intro row col
    have h0 := hyMax (yJacMinorPoly exps H (Fin.snoc rowEmb row) (Fin.snoc colEmb col))
      ((mem_allYJacMinorPolys_iff exps H (r + 1) _).mpr
        ⟨Fin.snoc rowEmb row, Fin.snoc colEmb col, rfl⟩)
    have hsub : Jy.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col) =
        Matrix.of fun (a b : Fin (r + 1)) ↦
          evalPowerPolyVec exps
            (pderivPower exps (Fin.natAdd n (Fin.snoc (α := fun _ ↦ Fin m) colEmb col b))
              (H (Fin.snoc (α := fun _ ↦ Fin c) rowEmb row a))) z₀ := by
      ext a b; rfl
    rw [hsub]
    simpa only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply] using h0
  let colVec : Fin (n + m) → (Fin c → ℝ) := fun col row ↦ J row col
  let yPiv : Fin r → (Fin c → ℝ) := fun b ↦ colVec (Fin.natAdd n (colEmb b))
  have hyPiv_li : LinearIndependent ℝ yPiv := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    have hSw : (Jy.submatrix rowEmb colEmb) *ᵥ w = 0 := by
      ext a
      have ha := congrFun hw (rowEmb a)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec,
        dotProduct, Matrix.submatrix_apply, yPiv, colVec, Jy, Matrix.of_apply, mul_comm] using ha
    have hinv := congrArg ((Jy.submatrix rowEmb colEmb)⁻¹ *ᵥ ·) hSw
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJy_det), Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact fun b ↦ congrFun hinv b
  let sSet : Set (Fin c → ℝ) := Set.range yPiv
  let xSet : Set (Fin c → ℝ) := Set.range (fun i : Fin n ↦ colVec (Fin.castAdd m i))
  let tSet : Set (Fin c → ℝ) := sSet ∪ xSet
  have hs_li : LinearIndepOn ℝ id sSet := by
    rw [linearIndepOn_iff']
    intro t g hts hg0 x hx
    have hcard_eq : ∀ y ∈ t, ∃ b : Fin r, yPiv b = y := fun y hy ↦ hts hy
    let w : Fin r → ℝ := fun b ↦ if yPiv b ∈ t then g (yPiv b) else 0
    have hsum : ∑ b : Fin r, w b • yPiv b = 0 := by
      have hinj := hyPiv_li.injective
      have hsub : t ⊆ Finset.univ.image yPiv := fun y hy ↦ by
        obtain ⟨b, rfl⟩ := hcard_eq y hy
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
      rw [← hg0]
      have h1 : ∑ b : Fin r, w b • yPiv b =
          ∑ y ∈ Finset.univ.image yPiv, (if y ∈ t then g y else 0) • y := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      rw [h1, ← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
      · intro y _ hyt; simp [hyt]
    obtain ⟨b, rfl⟩ := hcard_eq x hx
    have hwb := (Fintype.linearIndependent_iff.mp hyPiv_li w hsum) b
    simpa only [w, hx, ↓reduceIte] using hwb
  have hspan_t : Submodule.span ℝ tSet = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let S₀ : Matrix (Fin c) (Fin c) ℝ := Matrix.of fun row k ↦ J row (e (Sum.inl k))
    have hS₀_det : S₀.det ≠ 0 := by
      simpa only [jacDetPoly_def, jacMatrixPoly_def, evalPowerPolyVec_det, S₀, J,
        Matrix.of_apply] using hdet
    let u₀ : Fin c → ℝ := S₀⁻¹ *ᵥ v
    have hv_eq : v = ∑ k : Fin c, u₀ k • colVec (e (Sum.inl k)) := by
      have hSu : S₀ *ᵥ u₀ = v := by
        dsimp only [u₀]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀_det),
          Matrix.one_mulVec]
      rw [← hSu]
      ext row
      simp only [Matrix.mulVec, dotProduct, S₀, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, colVec, mul_comm]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) (e (Sum.inl k))
    · exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    · have hcol_j := matrix_col_mem_span_of_minors_zero Jy rowEmb colEmb hJy_det hJy_minors j
      have hvec_j : colVec (Fin.natAdd n j) =
          ∑ b : Fin r,
            ((Jy.submatrix rowEmb colEmb)⁻¹ *ᵥ (fun a ↦ Jy (rowEmb a) j)) b • yPiv b := by
        ext row
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec, yPiv, Jy,
          Matrix.of_apply] using hcol_j row
      rw [hvec_j]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨b, rfl⟩))
  obtain ⟨B, hBt, hsB, hB_span, hB_li⟩ :=
    exists_linearIndepOn_id_extension hs_li (Set.subset_union_left (t := xSet))
  have hB_fin : B.Finite := ((Set.finite_range yPiv).union (Set.finite_range _)).subset hBt
  let Sfin : Finset (Fin c → ℝ) := hB_fin.toFinset
  have hSfin_mem : ∀ w, w ∈ Sfin ↔ w ∈ B := fun w ↦ hB_fin.mem_toFinset
  have hSfin_li : LinearIndependent ℝ (Subtype.val : {w // w ∈ Sfin} → Fin c → ℝ) := by
    have hEq : (Subtype.val : {w // w ∈ Sfin} → Fin c → ℝ) =
        (Subtype.val : B → Fin c → ℝ) ∘ fun w ↦ ⟨w.val, (hSfin_mem w.val).mp w.property⟩ := rfl
    rw [hEq]
    exact hB_li.comp _ (fun x y h ↦ Subtype.ext (congrArg (Subtype.val : B → _) h))
  have hSfin_span :
      ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : {w // w ∈ Sfin} → Fin c → ℝ)) := by
    have hrange : Set.range (Subtype.val : {w // w ∈ Sfin} → Fin c → ℝ) = B := by
      ext w; simp [hSfin_mem]
    rw [hrange, ← hspan_t, Submodule.span_le]
    exact hB_span
  let bB := Module.Basis.mk hSfin_li hSfin_span
  have hcard : Fintype.card {w // w ∈ Sfin} = c := by
    have h1 := Module.finrank_eq_card_basis bB
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eB : Fin c ≃ {w // w ∈ Sfin} := (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let pickCoord : {w // w ∈ Sfin} → Fin (n + m) := fun w ↦
    if h : ∃ b : Fin r, yPiv b = w.val then Fin.natAdd n (colEmb h.choose)
    else Fin.castAdd m ((Or.resolve_left (hBt ((hSfin_mem w.val).mp w.property)) h).choose)
  have hpick_col : ∀ w : {w // w ∈ Sfin}, colVec (pickCoord w) = w.val := by
    intro w
    dsimp only [pickCoord]
    split_ifs with h
    · exact h.choose_spec
    · exact (Or.resolve_left (hBt ((hSfin_mem w.val).mp w.property)) h).choose_spec
  let dep : Fin c → Fin (n + m) := fun k ↦ pickCoord (eB k)
  have hdep_inj : Function.Injective dep := fun k₁ k₂ hk ↦ by
    have h1 : (eB k₁).val = (eB k₂).val := by
      rw [← hpick_col (eB k₁), ← hpick_col (eB k₂)]
      exact congrArg colVec hk
    exact eB.injective (Subtype.ext h1)
  let depSet : Finset (Fin (n + m)) := Finset.univ.image dep
  have hdepSet_card : depSet.card = c := by
    rw [Finset.card_image_of_injective _ hdep_inj, Finset.card_fin]
  have hcd : c + d = n + m := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  have hcompl_card : Fintype.card {x : Fin (n + m) // x ∉ depSet} = d := by
    have h1 : Fintype.card {x : Fin (n + m) // x ∉ depSet} = depSetᶜ.card := by
      rw [← Fintype.card_coe depSetᶜ]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ (Finset.mem_compl).symm)
    rw [h1, Finset.card_compl, Fintype.card_fin, hdepSet_card]
    omega
  let eDep : Fin c ≃ {x : Fin (n + m) // x ∈ depSet} :=
    Equiv.ofBijective (fun k ↦ ⟨dep k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
      ⟨fun k₁ k₂ h ↦ hdep_inj (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hx; ⟨k, Subtype.ext hk⟩⟩
  let eFree : Fin d ≃ {x : Fin (n + m) // x ∉ depSet} :=
    (finCongr hcompl_card.symm).trans (Fintype.equivFin _).symm
  let e' : Fin c ⊕ Fin d ≃ Fin (n + m) :=
    (eDep.sumCongr eFree).trans (Equiv.sumCompl (· ∈ depSet))
  have he'_inl : ∀ k : Fin c, e' (Sum.inl k) = dep k := fun k ↦ rfl
  refine ⟨e', ?_, ?_, ?_⟩
  · intro hdet0
    have hmat : (Matrix.of fun row k : Fin c ↦ J row (dep k)).det = 0 := by
      have hsub : Matrix.of (fun row k : Fin c ↦
          evalPowerPolyVec exps (jacMatrixPoly exps e' H row k) z₀) =
          Matrix.of fun row k : Fin c ↦ J row (dep k) := by
        ext row k
        simp only [jacMatrixPoly_def, Matrix.of_apply, J, he'_inl]
      rw [jacDetPoly_def, evalPowerPolyVec_det, hsub] at hdet0
      exact hdet0
    obtain ⟨w, hw_ne, hJw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmat
    have hlin : ∑ k : Fin c, w k • (eB k).val = 0 := by
      ext row
      have hrow := congrFun hJw row
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
      rw [Finset.sum_apply, Pi.zero_apply, ← hrow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hpick_col (eB k), mul_comm]
    have hli_eB : LinearIndependent ℝ (fun k : Fin c ↦ (eB k).val) :=
      hSfin_li.comp eB eB.injective
    exact hw_ne (funext fun k ↦ (Fintype.linearIndependent_iff.mp hli_eB w hlin) k)
  · intro b
    have hmem : yPiv b ∈ Sfin := (hSfin_mem _).mpr (hsB ⟨b, rfl⟩)
    let k : Fin c := eB.symm ⟨yPiv b, hmem⟩
    refine ⟨k, ?_⟩
    rw [he'_inl]
    dsimp only [dep, k, pickCoord]
    rw [Equiv.apply_symm_apply]
    have hex : ∃ b' : Fin r, yPiv b' = yPiv b := ⟨b, rfl⟩
    have hch : hex.choose = b := hyPiv_li.injective hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
  · have hnot_all : ¬ ∀ j : Fin m, Fin.natAdd n j ∈ depSet := by
      intro hall
      have hsub : Finset.univ.image (Fin.natAdd n) ⊆ Finset.univ.image (fun b : Fin r ↦
          Fin.natAdd n (colEmb b)) := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hall j)
        dsimp only [dep, pickCoord] at hk
        split_ifs at hk with h
        · exact Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, hk⟩
        · exfalso
          have hval := congrArg Fin.val hk
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (Fin.natAdd_injective m n), Finset.card_fin] at hle
      have hle2 : (Finset.univ.image (fun b : Fin r ↦ Fin.natAdd n (colEmb b))).card ≤ r :=
        (Finset.card_image_le).trans (by simp)
      omega
    push Not at hnot_all
    obtain ⟨j, hj⟩ := hnot_all
    refine ⟨eFree.symm ⟨Fin.natAdd n j, hj⟩, j, ?_⟩
    change (eFree (eFree.symm ⟨Fin.natAdd n j, hj⟩)).val = Fin.natAdd n j
    rw [Equiv.apply_symm_apply]

/-- When `e'` puts all `r` pivot `y`-columns into `Sum.inl` and all `(r + 1) × (r + 1)` `y`-minors
vanish at `z`, every free `y`-direction `a` annihilates every `x`-coordinate:
`tangentDerivPoly exps e' H a (X (Sum.inl i))` vanishes at `z`. -/
theorem eval_tangentDerivPoly_xCoord_eq_zero {n m s c d r : ℕ} (exps : Fin s → ℝ)
    (e' : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (z : Fin (n + m) → ℝ)
    (rowEmb : Fin r → Fin c) (colEmb : Fin r → Fin m)
    (hyDet : evalPowerPolyVec exps (yJacMinorPoly exps H rowEmb colEmb) z ≠ 0)
    (hyMax : ∀ p ∈ allYJacMinorPolys exps H (r + 1), evalPowerPolyVec exps p z = 0)
    (hpiv : ∀ b : Fin r, ∃ k : Fin c, e' (Sum.inl k) = Fin.natAdd n (colEmb b))
    (a : Fin d) (j_free : Fin m) (ha : e' (Sum.inr a) = Fin.natAdd n j_free)
    (i : Fin n) :
    evalPowerPolyVec exps (tangentDerivPoly exps e' H a (MvPolynomial.X (Sum.inl i))) z = 0 := by
  classical
  let Jy : Matrix (Fin c) (Fin m) ℝ :=
    Matrix.of fun row j ↦ evalPowerPolyVec exps (pderivPower exps (Fin.natAdd n j) (H row)) z
  have hJy_det : (Jy.submatrix rowEmb colEmb).det ≠ 0 := by
    have hsub : Jy.submatrix rowEmb colEmb = Matrix.of fun a b ↦
        evalPowerPolyVec exps (pderivPower exps (Fin.natAdd n (colEmb b)) (H (rowEmb a))) z := by
      ext a b; rfl
    rw [hsub]
    simpa only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply] using hyDet
  have hJy_minors : ∀ (row : Fin c) (col : Fin m),
      (Jy.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col)).det = 0 := by
    intro row col
    have h0 := hyMax (yJacMinorPoly exps H (Fin.snoc rowEmb row) (Fin.snoc colEmb col))
      ((mem_allYJacMinorPolys_iff exps H (r + 1) _).mpr
        ⟨Fin.snoc rowEmb row, Fin.snoc colEmb col, rfl⟩)
    have hsub : Jy.submatrix (Fin.snoc rowEmb row) (Fin.snoc colEmb col) =
        Matrix.of fun (a b : Fin (r + 1)) ↦
          evalPowerPolyVec exps
            (pderivPower exps (Fin.natAdd n (Fin.snoc (α := fun _ ↦ Fin m) colEmb col b))
              (H (Fin.snoc (α := fun _ ↦ Fin c) rowEmb row a))) z := by
      ext a b; rfl
    rw [hsub]
    simpa only [yJacMinorPoly_def, evalPowerPolyVec_det, Matrix.of_apply] using h0
  let u : Fin r → ℝ := (Jy.submatrix rowEmb colEmb)⁻¹ *ᵥ (fun t ↦ Jy (rowEmb t) j_free)
  have hspan : ∀ row : Fin c, Jy row j_free = ∑ b : Fin r, u b * Jy row (colEmb b) :=
    matrix_col_mem_span_of_minors_zero Jy rowEmb colEmb hJy_det hJy_minors j_free
  let kPiv : Fin r → Fin c := fun b ↦ (hpiv b).choose
  have hkPiv : ∀ b : Fin r, e' (Sum.inl (kPiv b)) = Fin.natAdd n (colEmb b) := fun b ↦
    (hpiv b).choose_spec
  let T : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ :=
    Matrix.of fun row col ↦
      let fn := Fin.lastCases (MvPolynomial.X (Sum.inl i)) H row
      let coord := Fin.lastCases (e' (Sum.inr a)) (fun k ↦ e' (Sum.inl k)) col
      evalPowerPolyVec exps (pderivPower exps coord fn) z
  have hT_eq : evalPowerPolyVec exps
      (tangentDerivPoly exps e' H a (MvPolynomial.X (Sum.inl i))) z = T.det := by
    rw [tangentDerivPoly_def, evalPowerPolyVec_det]
    congr 1
  rw [hT_eq]
  let w : Fin (c + 1) → ℝ :=
    Fin.lastCases (1 : ℝ) (fun k ↦ -(∑ b : Fin r, if kPiv b = k then u b else 0))
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, ?_, ?_⟩
  · intro hw0
    have h1 := congrFun hw0 (Fin.last c)
    simp [w] at h1
  · ext row
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.zero_apply]
    have hlast_w : w (Fin.last c) = 1 := by simp [w]
    have hcast_w : ∀ k : Fin c,
        w k.castSucc = -(∑ b : Fin r, if kPiv b = k then u b else 0) :=
      fun k ↦ by simp [w]
    have hsum_collapse : ∀ f : Fin c → ℝ,
        (∑ k : Fin c, f k * w k.castSucc) = -(∑ b : Fin r, u b * f (kPiv b)) := by
      intro f
      calc ∑ k : Fin c, f k * w k.castSucc
          = ∑ k : Fin c, -(∑ b : Fin r, if kPiv b = k then u b * f k else 0) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hcast_w k, mul_neg, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              split_ifs <;> ring
        _ = -(∑ k : Fin c, ∑ b : Fin r, if kPiv b = k then u b * f k else 0) :=
            Finset.sum_neg_distrib _
        _ = -(∑ b : Fin r, ∑ k : Fin c, if kPiv b = k then u b * f k else 0) := by
            rw [Finset.sum_comm]
        _ = -(∑ b : Fin r, u b * f (kPiv b)) := by
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ by simp
    refine Fin.lastCases ?_ (fun r' ↦ ?_) row
    · rw [hlast_w, mul_one, hsum_collapse]
      have hlast_0 : T (Fin.last c) (Fin.last c) = 0 := by
        simp [T, ha, pderivY_def]
      have hcast_0 : ∀ b : Fin r, T (Fin.last c) (kPiv b).castSucc = 0 := fun b ↦ by
        simp [T, hkPiv b, pderivY_def]
      simp [hlast_0, hcast_0]
    · rw [hlast_w, mul_one, hsum_collapse]
      have hlast_val : T r'.castSucc (Fin.last c) = Jy r' j_free := by
        simp [T, ha, Jy]
      have hcast_val : ∀ b : Fin r, T r'.castSucc (kPiv b).castSucc = Jy r' (colEmb b) := fun b ↦ by
        simp [T, hkPiv b, Jy]
      simp only [hlast_val, hcast_val]
      linarith [hspan r']

end Real
