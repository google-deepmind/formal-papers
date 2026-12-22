module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Siegel–HKZ Reduction and Finite Cone Volume for $\mathrm{SL}_n(\mathbb{R})$

Under standard Lean axioms, reduction theory and Lebesgue cone-volume bounds for
$\mathrm{SL}_n(\mathbb{R})$:

1. **Unimodular completion of primitive integer vectors**: via elementary $2 \times 2$ Bézout
   sweeps embedded in $\mathrm{SL}_n(\mathbb{Z})$, every primitive vector $z \in \mathbb{Z}^n$
   ($n \ge 2$) arises as the first column of a matrix $\gamma \in \mathrm{SL}_n(\mathbb{Z})$.
2. **Gram–Schmidt invariance and size reduction**: invariance of `InnerProductSpace.gramSchmidt`
   under linear isometries, block upper-triangular reductions, and right multiplication by
   upper-unitriangular matrices, together with integer size reduction to $|u_{jk}| \le 1/2$.
3. **Hermite–Korkine–Zolotareff (HKZ) reduction**: by induction on dimension using Minkowski's
   first theorem (`Dynamics.exists_norm_eq_cosetMinkowskiSystole`,
   `Dynamics.cosetMinkowskiSystole_le_sqrt`) and unimodular completion, every invertible real
   matrix $A \in \mathrm{GL}_n(\mathbb{R})$ admits $\gamma \in \mathrm{SL}_n(\mathbb{Z})$ whose
   columns $H = A \gamma$ satisfy the HKZ Gram–Schmidt inequalities and $|u_{jk}| \le 1/2$.
4. **Open Siegel sets and finite Lebesgue cone volume**: defining open left- and right-reduced
   Siegel sets in $\mathrm{SL}_n(\mathbb{R})$, every $g \in \mathrm{SL}_n(\mathbb{R})$ translates
   into the open left-reduced Siegel set `Dynamics.siegelLeftSet n` via $\mathrm{SL}_n(\mathbb{Z})$,
   and the scaled annulus $\{t \cdot g \mid t \in [1/2, 1],\; g \in \mathrm{siegelLeftSet}\ n\}$
   has finite Lebesgue measure in `Fin n → Fin n → ℝ` by iterated Fubini integration using
   `MeasureTheory.volume_preserving_piFinSuccAbove`.

## Main declarations

- `Dynamics.matrixCols`: columns of an $n \times n$ real matrix in `EuclideanSpace ℝ (Fin n)`.
- `Dynamics.siegelBound`, `Dynamics.siegelRightSet`, `Dynamics.siegelLeftSet`: open Siegel sets
  in $\mathrm{SL}_n(\mathbb{R})$ with strict Gram–Schmidt norm and shear bounds.
- `Dynamics.isOpen_siegelLeftSet`, `Dynamics.neg_mem_siegelLeftSet_iff`: openness and negation
  symmetry of `Dynamics.siegelLeftSet n`.
- `Dynamics.exists_slInt_mul_mem_siegelLeftSet`: every $g \in \mathrm{SL}_n(\mathbb{R})$ ($n \ge 1$)
  admits $\gamma \in \mathrm{SL}_n(\mathbb{Z})$ with $\gamma g \in \mathrm{siegelLeftSet}\ n$.
- `Dynamics.volume_annulus_siegelLeftSet_lt_top`: the matrix annulus
  $\{t \cdot g \mid t \in [1/2, 1],\; g \in \mathrm{siegelLeftSet}\ n\}$ has finite Lebesgue
  measure in `Fin n → Fin n → ℝ`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixGroups RealInnerProductSpace

namespace Dynamics

/-! ### 1. Matrix column representation and Gram–Schmidt helpers -/

/-- The columns of a real $n \times n$ matrix viewed in `EuclideanSpace ℝ (Fin n)`. -/
def matrixCols {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)

theorem matrixCols_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCols A = fun j ↦ WithLp.toLp 2 (fun i ↦ A i j) := by rfl

@[simp] theorem matrixCols_apply_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    (matrixCols A j).ofLp i = A i j := by rfl

/-- Strict Siegel upper bound $2 \cdot (\sqrt{n - k})^{n - k}$ for the $k$-th Gram–Schmidt step. -/
noncomputable def siegelBound (n k : ℕ) : ℝ :=
  2 * (Real.sqrt (n - k : ℕ)) ^ (n - k)

theorem siegelBound_def (n k : ℕ) :
    siegelBound n k = 2 * (Real.sqrt (n - k : ℕ)) ^ (n - k) := by rfl

lemma siegelBound_pos {n k : ℕ} (hk : k < n) : 0 < siegelBound n k := by
  rw [siegelBound_def]
  have hpos : (0 : ℝ) < (n - k : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)
  exact mul_pos two_pos (pow_pos (Real.sqrt_pos.mpr hpos) _)

/-- Open right-reduced Siegel set in $\mathrm{SL}_n(\mathbb{R})$ defined by strict Gram–Schmidt
shear bounds $|u_{jk}| < 1$ and strict HKZ volume bounds. -/
def siegelRightSet (n : ℕ) : Set SL(n, ℝ) :=
  {g : SL(n, ℝ) |
    (∀ j k : Fin n, j < k →
      |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| < 1) ∧
    (∀ k : Fin n,
      ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.val) j‖ < siegelBound n k.val)}

theorem siegelRightSet_def (n : ℕ) :
    siegelRightSet n =
      {g : SL(n, ℝ) |
        (∀ j k : Fin n, j < k →
          |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| < 1) ∧
        (∀ k : Fin n,
          ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ (n - k.val) *
            ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.val) j‖ < siegelBound n k.val)} := by
  rfl

/-- Open left-reduced Siegel set in $\mathrm{SL}_n(\mathbb{R})$, obtained from
`Dynamics.siegelRightSet` by matrix transposition. -/
def siegelLeftSet (n : ℕ) : Set SL(n, ℝ) :=
  {g : SL(n, ℝ) | (⟨g.valᵀ, by simp [g.property]⟩ : SL(n, ℝ)) ∈ siegelRightSet n}

theorem siegelLeftSet_def (n : ℕ) :
    siegelLeftSet n =
      {g : SL(n, ℝ) | (⟨g.valᵀ, by simp [g.property]⟩ : SL(n, ℝ)) ∈ siegelRightSet n} := by rfl

section PrivateSiegelHelpers

private lemma matrixCols_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    matrixCols (A * B) j = ∑ k : Fin n, B k j • matrixCols A k := by
  ext i
  simp only [matrixCols_apply_ofLp, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma matrixCols_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    matrixCols (c • A) j = c • matrixCols A j := by
  ext i; simp [matrixCols]

private lemma linearIndependent_matrixCols {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) : LinearIndependent ℝ (matrixCols A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : A.mulVec c = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, matrixCols_apply_ofLp] at hi
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
  exact fun i ↦ congr_fun (Matrix.eq_zero_of_mulVec_eq_zero hA hmul) i

private lemma gramSchmidt_smul_fun {ι E : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]
    [WellFoundedLT ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (f : ι → E) (k : ι) :
    gramSchmidt ℝ (fun i ↦ c • f i) k = c • gramSchmidt ℝ f k := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  rw [gramSchmidt_def, gramSchmidt_def, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_Iio.mp hj
  rw [ih j hjlt, Submodule.starProjection_singleton, Submodule.starProjection_singleton]
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [inner_smul_left, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    congr 1
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    rw [← mul_assoc, ← sq, mul_div_mul_left _ _ hc2, mul_comm]

private lemma gramSchmidt_comp_linearIsometry {ι E F : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (f : ι → E) (k : ι) :
    gramSchmidt ℝ (U ∘ f) k = U (gramSchmidt ℝ f k) := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  rw [gramSchmidt_def, gramSchmidt_def, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_Iio.mp hj
  simp only [Function.comp_apply, ih j hjlt, Submodule.starProjection_singleton, map_smul,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, RCLike.ofReal_real_eq_id,
    id_eq]

private lemma Iio_castSucc_eq {m : ℕ} (j : Fin m) :
    Finset.Iio j.castSucc = (Finset.Iio j).image Fin.castSucc := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_image]
  constructor
  · intro hi
    have hilt : i.val < j.val := by simpa [Fin.lt_def] using hi
    exact ⟨⟨i.val, lt_trans hilt j.isLt⟩, by simpa [Fin.lt_def] using hilt, by ext; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact Fin.castSucc_lt_castSucc_iff.mpr ha

private lemma gramSchmidt_castSucc_snoc {m n : ℕ}
    (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    gramSchmidt ℝ (Fin.snoc x y) j.castSucc = gramSchmidt ℝ x j := by
  induction j using WellFoundedLT.induction with | ind j ih =>
  rw [gramSchmidt_def, gramSchmidt_def, Fin.snoc_castSucc, Iio_castSucc_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_Iio.mp hi)]

/-! #### Unimodular completion of primitive integer vectors -/

private def bezoutSL2 (x y : ℤ) : SL(2, ℤ) :=
  if h : x = 0 ∧ y = 0 then 1
  else
    let d : ℤ := (Int.gcd x y : ℤ)
    let a : ℤ := Int.gcdA x y
    let b : ℤ := Int.gcdB x y
    let p : ℤ := x / d
    let q : ℤ := y / d
    ⟨!![a, b; -q, p], by
      have hd_ne : d ≠ 0 := by
        dsimp only [d]
        exact Int.natCast_ne_zero.mpr (by
          intro h0
          exact h ⟨(Int.gcd_eq_zero_iff.mp h0).1, (Int.gcd_eq_zero_iff.mp h0).2⟩)
      have hdp : d * p = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := x) (b := y))
      have hdq : d * q = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := x) (b := y))
      have hbez : d = x * a + y * b := Int.gcd_eq_gcd_ab x y
      have hmul : d * (a * p + b * q) = d * 1 := by
        calc d * (a * p + b * q) = (d * p) * a + (d * q) * b := by ring
          _ = x * a + y * b := by rw [hdp, hdq]
          _ = d := hbez.symm
          _ = d * 1 := (mul_one d).symm
      have hdet : a * p + b * q = 1 := mul_left_cancel₀ hd_ne hmul
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith⟩

private lemma bezoutSL2_mulVec_zero (x y : ℤ) :
    (bezoutSL2 x y).val.mulVec ![x, y] 0 = (Int.gcd x y : ℤ) := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; simp [bezoutSL2, Matrix.mulVec, dotProduct]
  · have hb : (bezoutSL2 x y).val =
        !![Int.gcdA x y, Int.gcdB x y; -(y / (Int.gcd x y : ℤ)), x / (Int.gcd x y : ℤ)] := by
      simp [bezoutSL2, h]
    rw [hb]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hbez := Int.gcd_eq_gcd_ab x y
    linarith

private lemma bezoutSL2_mulVec_one (x y : ℤ) :
    (bezoutSL2 x y).val.mulVec ![x, y] 1 = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · rcases h with ⟨rfl, rfl⟩; simp [bezoutSL2, Matrix.mulVec, dotProduct]
  · have hb : (bezoutSL2 x y).val =
        !![Int.gcdA x y, Int.gcdB x y; -(y / (Int.gcd x y : ℤ)), x / (Int.gcd x y : ℤ)] := by
      simp [bezoutSL2, h]
    rw [hb]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set d : ℤ := (Int.gcd x y : ℤ)
    have hdp : d * (x / d) = x := Int.mul_ediv_cancel' (Int.gcd_dvd_left (a := x) (b := y))
    have hdq : d * (y / d) = y := Int.mul_ediv_cancel' (Int.gcd_dvd_right (a := x) (b := y))
    calc -(y / d) * x + (x / d) * y
        = -(y / d) * (d * (x / d)) + (x / d) * (d * (y / d)) := by rw [hdp, hdq]
      _ = 0 := by ring

private def embedSL2Mat {m : ℕ} (j : Fin (m + 2)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  fun a b ↦
    if a = 0 ∧ b = 0 then M 0 0
    else if a = 0 ∧ b = j then M 0 1
    else if a = j ∧ b = 0 then M 1 0
    else if a = j ∧ b = j then M 1 1
    else if a = b ∧ a ≠ 0 ∧ a ≠ j then 1
    else 0

private def embedSL2 {m : ℕ} (j : Fin (m + 2)) (hj : j ≠ 0) (M : SL(2, ℤ)) : SL(m + 2, ℤ) :=
  ⟨embedSL2Mat j M.val, by
    let i1 : Fin (m + 2) := ⟨1, by omega⟩
    have hi1_ne0 : i1 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [i1] at this
    let e0 : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 m))
    let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) := e0.trans (Equiv.swap i1 j)
    have he0 : e (Sum.inl 0) = 0 := by
      have h0 : e0 (Sum.inl (0 : Fin 2)) = (0 : Fin (m + 2)) := by ext; simp [e0, finSumFinEquiv]
      change Equiv.swap i1 j (e0 (Sum.inl 0)) = 0
      rw [h0, Equiv.swap_apply_of_ne_of_ne hi1_ne0.symm hj.symm]
    have he1 : e (Sum.inl 1) = j := by
      have h1 : e0 (Sum.inl (1 : Fin 2)) = i1 := by ext; simp [e0, finSumFinEquiv, i1]
      change Equiv.swap i1 j (e0 (Sum.inl 1)) = j
      rw [h1, Equiv.swap_apply_left]
    have her_ne0 : ∀ k : Fin m, e (Sum.inr k) ≠ 0 := fun k hk ↦ by
      have := e.injective (hk.trans he0.symm); cases this
    have her_nej : ∀ k : Fin m, e (Sum.inr k) ≠ j := fun k hk ↦ by
      have := e.injective (hk.trans he1.symm); cases this
    have hsub : (embedSL2Mat j M.val).submatrix e e = Matrix.fromBlocks M.val 0 0 1 := by
      ext x y
      rcases x with a | a <;> rcases y with b | b
      · fin_cases a <;> fin_cases b <;>
          simp [embedSL2Mat, he0, he1, hj, hj.symm]
      · fin_cases a <;>
          simp [embedSL2Mat, he0, he1, hj, hj.symm, her_ne0 b, her_nej b, (her_ne0 b).symm,
            (her_nej b).symm]
      · fin_cases b <;>
          simp [embedSL2Mat, he0, he1, hj, hj.symm, her_ne0 a, her_nej a]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, embedSL2Mat,
          her_ne0 a, her_nej a, her_ne0 b, her_nej b, and_false, ↓reduceIte, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp [her_ne0 a, her_nej a]
        · have : e (Sum.inr a) ≠ e (Sum.inr b) := fun h ↦ hab (Sum.inr.inj (e.injective h))
          simp [hab, this]
    rw [← Matrix.det_submatrix_equiv_self e (embedSL2Mat j M.val), hsub,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, M.property]⟩

private lemma embedSL2_mulVec_zero {m : ℕ} (j : Fin (m + 2)) (hj : j ≠ 0) (M : SL(2, ℤ))
    (v : Fin (m + 2) → ℤ) :
    (embedSL2 j hj M).val.mulVec v 0 = M.val.mulVec ![v 0, v j] 0 := by
  simp only [embedSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Finset.sum_eq_add (0 : Fin (m + 2)) j hj.symm
    (fun b _ ⟨hb0, hbj⟩ ↦ by simp [embedSL2Mat, hb0, hbj])
    (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [embedSL2Mat, hj]

private lemma embedSL2_mulVec_j {m : ℕ} (j : Fin (m + 2)) (hj : j ≠ 0) (M : SL(2, ℤ))
    (v : Fin (m + 2) → ℤ) :
    (embedSL2 j hj M).val.mulVec v j = M.val.mulVec ![v 0, v j] 1 := by
  simp only [embedSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Finset.sum_eq_add (0 : Fin (m + 2)) j hj.symm
    (fun b _ ⟨hb0, hbj⟩ ↦ by simp [embedSL2Mat, hb0, hbj])
    (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [embedSL2Mat, hj, hj.symm]

private lemma embedSL2_mulVec_other {m : ℕ} (j : Fin (m + 2)) (hj : j ≠ 0) (M : SL(2, ℤ))
    (v : Fin (m + 2) → ℤ) {i : Fin (m + 2)} (hi0 : i ≠ 0) (hij : i ≠ j) :
    (embedSL2 j hj M).val.mulVec v i = v i := by
  simp only [embedSL2, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i
    (fun b _ hbi ↦ by simp [embedSL2Mat, hi0, hij, hbi.symm])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [embedSL2Mat, hi0, hij]

private lemma exists_slInt_mulVec_eq_single_zero {m : ℕ} (z : Fin (m + 2) → ℤ) (hz0 : z ≠ 0)
    (hprim : ∀ d : ℕ, 2 ≤ d → ¬ ∀ i : Fin (m + 2), (d : ℤ) ∣ z i) :
    ∃ γ : SL(m + 2, ℤ), γ.val.mulVec (Pi.single 0 1) = z := by
  have hsweep : ∀ k : ℕ, k ≤ m + 1 →
      ∃ U : SL(m + 2, ℤ),
        (1 ≤ k → 0 ≤ U.val.mulVec z 0) ∧
        ∀ i : Fin (m + 2), 0 < i.val → i.val ≤ k → U.val.mulVec z i = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1, fun h ↦ absurd h (by omega), fun i hi hle ↦ by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨U₀, _, hU₀⟩ := ih (by omega)
      let v : Fin (m + 2) → ℤ := U₀.val.mulVec z
      let j : Fin (m + 2) := ⟨k + 1, by omega⟩
      have hj : j ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j] at this
      let M : SL(2, ℤ) := bezoutSL2 (v 0) (v j)
      refine ⟨embedSL2 j hj M * U₀, fun _ ↦ ?_, fun i hi0 hile ↦ ?_⟩
      · rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec,
          embedSL2_mulVec_zero, bezoutSL2_mulVec_zero]
        exact Int.natCast_nonneg _
      · rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
        by_cases hij : i = j
        · subst hij; rw [embedSL2_mulVec_j, bezoutSL2_mulVec_one]
        · have hi0' : i ≠ 0 := by intro h; subst h; simp at hi0
          rw [embedSL2_mulVec_other j hj M v hi0' hij]
          have hival : i.val ≤ k := by
            have hne : i.val ≠ k + 1 := fun hv ↦ hij (Fin.ext hv)
            omega
          exact hU₀ i hi0 hival
  obtain ⟨U, hpos, hzero⟩ := hsweep (m + 1) le_rfl
  set d : ℤ := U.val.mulVec z 0
  have hd_nn : 0 ≤ d := hpos (by omega)
  have hUz : U.val.mulVec z = Pi.single 0 d := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [d]
    · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv)
      have hile : i.val ≤ m + 1 := by have := i.isLt; omega
      simp [hi, hzero i hi0 hile]
  have hz_eq : z = U⁻¹.val.mulVec (Pi.single 0 d) := by
    rw [← hUz, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hd_dvd : ∀ i : Fin (m + 2), (d.toNat : ℤ) ∣ z i := fun i ↦ by
    have hd_cast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd_nn
    rw [hd_cast, hz_eq]
    refine ⟨U⁻¹.val i 0, ?_⟩
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    apply hz0
    rw [hz_eq, hd0, Pi.single_zero, Matrix.mulVec_zero]
  have hd_lt2 : d.toNat < 2 := by
    by_contra hge
    exact hprim d.toNat (Nat.le_of_not_lt hge) hd_dvd
  have hd_eq1 : d = 1 := by omega
  refine ⟨U⁻¹, ?_⟩
  rw [hz_eq, hd_eq1]

/-! #### Gram–Schmidt block reduction and upper-unitriangular invariance -/

private lemma gramSchmidt_blockUpper_zero {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0) :
    gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 ∧
      ‖gramSchmidt ℝ (matrixCols M) 0‖ = |M 0 0| := by
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 :=
    gramSchmidt_bot ℝ (matrixCols M)
  refine ⟨hg0, ?_⟩
  rw [hg0, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have htail : ∑ i : Fin (m + 1), ‖(matrixCols M 0).ofLp i.succ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
  rw [htail, add_zero, matrixCols_apply_ofLp, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma gramSchmidt_blockUpper_succ {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) :
    ∀ k : Fin (m + 1),
      (gramSchmidt ℝ (matrixCols M) k.succ).ofLp 0 = 0 ∧
      (∀ i : Fin (m + 1),
        (gramSchmidt ℝ (matrixCols M) k.succ).ofLp i.succ =
          (gramSchmidt ℝ (matrixCols B) k).ofLp i) := by
  intro k
  induction k using WellFoundedLT.induction with | ind k ih =>
  have hg0 : gramSchmidt ℝ (matrixCols M) 0 = matrixCols M 0 :=
    gramSchmidt_bot ℝ (matrixCols M)
  have hnorm0 : ‖gramSchmidt ℝ (matrixCols M) 0‖ ^ 2 = M 0 0 ^ 2 := by
    rw [(gramSchmidt_blockUpper_zero M h0).2, sq_abs]
  have hinner0 : ∀ v : EuclideanSpace ℝ (Fin (m + 2)),
      ⟪gramSchmidt ℝ (matrixCols M) 0, v⟫_ℝ = M 0 0 * v.ofLp 0 := fun v ↦ by
    rw [hg0, PiLp.inner_apply, Fin.sum_univ_succ]
    have htail : ∑ i : Fin (m + 1),
        inner ℝ ((matrixCols M 0).ofLp i.succ) (v.ofLp i.succ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
    rw [htail, add_zero, matrixCols_apply_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
  have hIio_eq : Finset.Iio k.succ = insert 0 ((Finset.Iio k).image Fin.succ) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro j'
      simp [Fin.succ_lt_succ_iff]
  have h0not : (0 : Fin (m + 2)) ∉ (Finset.Iio k).image Fin.succ := by
    simp
  have hgs : gramSchmidt ℝ (matrixCols M) k.succ =
      matrixCols M k.succ -
        (M 0 k.succ / M 0 0) • matrixCols M 0 -
        ∑ j ∈ Finset.Iio k,
          (⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2) •
            gramSchmidt ℝ (matrixCols M) j.succ := by
    rw [gramSchmidt_def, hIio_eq, Finset.sum_insert h0not,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h), sub_add_eq_sub_sub]
    congr 1
    · congr 1
      rw [Submodule.starProjection_singleton, hinner0, hnorm0, hg0, matrixCols_apply_ofLp,
        RCLike.ofReal_real_eq_id, id_eq]
      congr 1
      field_simp [hM00]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.starProjection_singleton]
      rfl
  have hinner_eq : ∀ j ∈ Finset.Iio k,
      ⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ =
        ⟪gramSchmidt ℝ (matrixCols B) j, matrixCols B k⟫_ℝ := fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ, (ih j hjlt).1,
      inner_zero_left, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(ih j hjlt).2 i, matrixCols_apply_ofLp, matrixCols_apply_ofLp, hB i k]
  have hnorm_eq : ∀ j ∈ Finset.Iio k,
      ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2 = ‖gramSchmidt ℝ (matrixCols B) j‖ ^ 2 :=
    fun j hj ↦ by
    have hjlt : j < k := Finset.mem_Iio.mp hj
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      (ih j hjlt).1, norm_zero, zero_pow two_ne_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [(ih j hjlt).2 i]
  constructor
  · rw [hgs, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp]
    have hsum0 : ∑ j ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ (matrixCols M) j.succ, matrixCols M k.succ⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols M) j.succ‖ ^ 2) *
          (gramSchmidt ℝ (matrixCols M) j.succ).ofLp 0 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [(ih j (Finset.mem_Iio.mp hj)).1, mul_zero]
    rw [hsum0, sub_zero, div_mul_cancel₀ _ hM00, sub_self]
  · intro i
    rw [hgs, gramSchmidt_def, WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul,
      WithLp.ofLp_sum, WithLp.ofLp_sub, WithLp.ofLp_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, WithLp.ofLp_smul, smul_eq_mul,
      matrixCols_apply_ofLp, h0 i, mul_zero, sub_zero, hB i k]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Submodule.starProjection_singleton, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hinner_eq j hj, hnorm_eq j hj, (ih j (Finset.mem_Iio.mp hj)).2 i]
    rfl

private lemma gramSchmidt_blockUpper_norm_succ {m : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hM00 : M 0 0 ≠ 0) (h0 : ∀ i : Fin (m + 1), M i.succ 0 = 0)
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ i j : Fin (m + 1), B i j = M i.succ j.succ) (k : Fin (m + 1)) :
    ‖gramSchmidt ℝ (matrixCols M) k.succ‖ = ‖gramSchmidt ℝ (matrixCols B) k‖ := by
  have h := gramSchmidt_blockUpper_succ M hM00 h0 B hB k
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ, h.1, norm_zero,
    zero_pow two_ne_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h.2 i]

private lemma starProjection_sum_self_of_mem_span {n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (hli : ∀ j < k, gramSchmidt ℝ f j ≠ 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Submodule.span ℝ (f '' Set.Iio k)) :
    ∑ j ∈ Finset.Iio k, (ℝ ∙ gramSchmidt ℝ f j).starProjection v = v := by
  rw [← span_gramSchmidt_Iio ℝ f k] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i]
    · rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq,
        RCLike.ofReal_real_eq_id, id_eq,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hli i hi))), one_smul]
    · intro j hj hji
      rw [Submodule.starProjection_singleton, gramSchmidt_orthogonal ℝ f hji, zero_div, zero_smul]
    · intro hi'; exact absurd (Finset.mem_Iio.mpr hi) hi'
  · simp
  · intro x y _ _ hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]
  · intro a x _ hx
    simp only [map_smul, ← Finset.smul_sum, hx]

private lemma gramSchmidt_mul_upperUnitriangular {n : ℕ}
    (A U : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (hdiag : ∀ i : Fin n, U i i = 1) (hlow : ∀ i j : Fin n, j < i → U i j = 0) :
    ∀ k : Fin n, gramSchmidt ℝ (matrixCols (A * U)) k = gramSchmidt ℝ (matrixCols A) k := by
  have hli : LinearIndependent ℝ (matrixCols A) := linearIndependent_matrixCols hA
  intro k
  induction k using WellFoundedLT.induction with | ind k ih =>
  have hcol : matrixCols (A * U) k =
      matrixCols A k + ∑ i ∈ Finset.Iio k, U i k • matrixCols A i := by
    rw [matrixCols_mul]
    have hsplit : ∑ i : Fin n, U i k • matrixCols A i =
        U k k • matrixCols A k + ∑ i ∈ Finset.Iio k, U i k • matrixCols A i := by
      have hsum_ins := Finset.sum_insert (f := fun i : Fin n ↦ U i k • matrixCols A i)
        (Finset.notMem_Iio_self (b := k))
      rw [← hsum_ins]
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_Iio, not_or, not_lt] at hi
      have hlt : k < i := lt_of_le_of_ne hi.2 (Ne.symm hi.1)
      rw [hlow i k hlt, zero_smul]
    rw [hsplit, hdiag k, one_smul]
  have hmem : ∑ i ∈ Finset.Iio k, U i k • matrixCols A i ∈
      Submodule.span ℝ (matrixCols A '' Set.Iio k) :=
    Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
  rw [gramSchmidt_def, gramSchmidt_def]
  have hsum_eq : ∑ j ∈ Finset.Iio k,
      (ℝ ∙ gramSchmidt ℝ (matrixCols (A * U)) j).starProjection (matrixCols (A * U) k) =
    ∑ j ∈ Finset.Iio k,
      (ℝ ∙ gramSchmidt ℝ (matrixCols A) j).starProjection (matrixCols A k) +
    ∑ i ∈ Finset.Iio k, U i k • matrixCols A i := by
    calc ∑ j ∈ Finset.Iio k,
          (ℝ ∙ gramSchmidt ℝ (matrixCols (A * U)) j).starProjection (matrixCols (A * U) k)
        = ∑ j ∈ Finset.Iio k,
            (ℝ ∙ gramSchmidt ℝ (matrixCols A) j).starProjection
              (matrixCols A k + ∑ i ∈ Finset.Iio k, U i k • matrixCols A i) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Iio.mp hj), hcol]
      _ = ∑ j ∈ Finset.Iio k,
            (ℝ ∙ gramSchmidt ℝ (matrixCols A) j).starProjection (matrixCols A k) +
          ∑ j ∈ Finset.Iio k,
            (ℝ ∙ gramSchmidt ℝ (matrixCols A) j).starProjection
              (∑ i ∈ Finset.Iio k, U i k • matrixCols A i) := by
          simp_rw [map_add, Finset.sum_add_distrib]
      _ = _ := by
          congr 1
          exact starProjection_sum_self_of_mem_span (matrixCols A) k
            (fun j _ ↦ gramSchmidt_ne_zero j hli) hmem
  rw [hsum_eq, hcol, add_sub_add_right_eq_sub]

private def rowShearSLInt {n : ℕ} (r : Fin n) (m : Fin n → ℤ) : SL(n, ℤ) :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else if i = r ∧ r < j then m j else 0, by
    rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      have hnot : ¬ (i = r ∧ r < j) := fun ⟨hir, hrj⟩ ↦ by subst hir; exact not_lt.mpr hij.le hrj
      simp [hne, hnot]⟩

private lemma exists_upperUnitriangular_size_reduced {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ U : SL(n, ℤ),
      (∀ k : Fin n,
        gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) k =
          gramSchmidt ℝ (matrixCols A) k) ∧
      (∀ j k : Fin n, j < k →
        |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j,
          matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val) k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j‖ ^ 2| ≤
              1 / 2) := by
  have hstep : ∀ d : ℕ, d ≤ n →
      ∃ U : SL(n, ℤ),
        (∀ k : Fin n,
          gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) k =
            gramSchmidt ℝ (matrixCols A) k) ∧
        (∀ j k : Fin n, n - d ≤ j.val → j < k →
          |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j,
            matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val) k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix U.val)) j‖ ^ 2| ≤
              1 / 2) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨1, fun k ↦ by simp, fun j _ hj _ ↦ by have := j.isLt; omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨U₀, hgs₀, hred₀⟩ := ih (by omega)
      let H₀ : Matrix (Fin n) (Fin n) ℝ := A * (Int.castRingHom ℝ).mapMatrix U₀.val
      have hH₀_det : H₀.det ≠ 0 := by
        dsimp only [H₀]
        rw [Matrix.det_mul, ← RingHom.map_det, U₀.property, map_one, mul_one]
        exact hA
      let r : Fin n := ⟨n - (d + 1), by omega⟩
      let m : Fin n → ℤ := fun k ↦
        -round (⟪gramSchmidt ℝ (matrixCols H₀) r, matrixCols H₀ k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols H₀) r‖ ^ 2)
      let T : SL(n, ℤ) := rowShearSLInt r m
      let TR : Matrix (Fin n) (Fin n) ℝ := (Int.castRingHom ℝ).mapMatrix T.val
      have hT_diag : ∀ i : Fin n, TR i i = 1 := fun i ↦ by
        simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply]
      have hT_low : ∀ i j : Fin n, j < i → TR i j = 0 := fun i j hij ↦ by
        have hne : i ≠ j := ne_of_gt hij
        have hnot : ¬ (i = r ∧ r < j) := fun ⟨hir, hrj⟩ ↦ by subst hir; exact not_lt.mpr hij.le hrj
        simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, hne, hnot]
      have hH_eq : A * (Int.castRingHom ℝ).mapMatrix (U₀ * T).val = H₀ * TR := by
        rw [Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
      have hgs_T : ∀ k : Fin n, gramSchmidt ℝ (matrixCols (H₀ * TR)) k =
          gramSchmidt ℝ (matrixCols H₀) k :=
        gramSchmidt_mul_upperUnitriangular H₀ TR hH₀_det hT_diag hT_low
      have hcol_T : ∀ k : Fin n, r < k →
          matrixCols (H₀ * TR) k = matrixCols H₀ k + (m k : ℝ) • matrixCols H₀ r := fun k hrk ↦ by
        rw [matrixCols_mul]
        rw [Finset.sum_eq_add k r (ne_of_gt hrk)
          (fun i _ ⟨hik, hir⟩ ↦ by
            have h0 : TR i k = 0 := by
              simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, hik, hir]
            rw [h0, zero_smul])
          (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
        have hkk : TR k k = 1 := hT_diag k
        have hrk' : TR r k = (m k : ℝ) := by
          simp [TR, T, rowShearSLInt, RingHom.mapMatrix_apply, ne_of_lt hrk, hrk]
        rw [hkk, one_smul, hrk']
      refine ⟨U₀ * T, fun k ↦ by rw [hH_eq, hgs_T, hgs₀], fun j k hj hjk ↦ ?_⟩
      rw [hH_eq, hgs_T j]
      by_cases hjr : j = r
      · subst hjr
        rw [hcol_T k hjk, inner_add_right, inner_smul_right, add_div]
        have hwr_ne : gramSchmidt ℝ (matrixCols H₀) r ≠ 0 :=
          gramSchmidt_ne_zero r (linearIndependent_matrixCols hH₀_det)
        have hnorm_ne : ‖gramSchmidt ℝ (matrixCols H₀) r‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr hwr_ne)
        have hself : ⟪gramSchmidt ℝ (matrixCols H₀) r, matrixCols H₀ r⟫_ℝ =
            ‖gramSchmidt ℝ (matrixCols H₀) r‖ ^ 2 := by
          conv_rhs => rw [← real_inner_self_eq_norm_sq]
          rw [gramSchmidt_def'' ℝ (matrixCols H₀) r, inner_add_right, inner_sum]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
          have hsum0 : ∑ i ∈ Finset.Iio r,
              ⟪gramSchmidt ℝ (matrixCols H₀) r,
                (⟪gramSchmidt ℝ (matrixCols H₀) i, matrixCols H₀ r⟫_ℝ /
                  ‖gramSchmidt ℝ (matrixCols H₀) i‖ ^ 2) •
                  gramSchmidt ℝ (matrixCols H₀) i⟫_ℝ = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [inner_smul_right,
                gramSchmidt_orthogonal ℝ (matrixCols H₀) (ne_of_gt (Finset.mem_Iio.mp hi)),
                mul_zero]
          rw [hsum0, add_zero]
        rw [hself, mul_div_cancel_right₀ _ hnorm_ne]
        set x : ℝ := ⟪gramSchmidt ℝ (matrixCols H₀) r, matrixCols H₀ k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols H₀) r‖ ^ 2
        simpa [m, sub_eq_add_neg] using abs_sub_round x
      · have hgt : r < j := by
          have : j.val ≠ r.val := fun hv ↦ hjr (Fin.ext hv)
          change r.val < j.val; dsimp only [r] at this ⊢; omega
        have hrk : r < k := lt_trans hgt hjk
        rw [hcol_T k hrk, inner_add_right, inner_smul_right,
          gramSchmidt_inv_triangular ℝ (matrixCols H₀) hgt, mul_zero, add_zero]
        have hge : n - d ≤ j.val := by
          have hlt : r.val < j.val := hgt
          dsimp only [r] at hlt
          omega
        exact hred₀ j k hge hjk
  obtain ⟨U, hgs, hred⟩ := hstep n le_rfl
  exact ⟨U, hgs, fun j k hjk ↦ hred j k (by simp) hjk⟩

/-! #### Minkowski first theorem for $\mathrm{GL}_n(\mathbb{R})$ and HKZ reduction -/

private lemma exists_primitive_minkowski_gl {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧
      (∀ d : ℕ, 2 ≤ d → ¬ ∀ i : Fin n, (d : ℤ) ∣ z i) ∧
      ‖WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ))‖ ^ n ≤
        (Real.sqrt n) ^ n * |A.det| := by
  have _ : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hA
  let s : ℝ := |A.det| ^ (-(n : ℝ)⁻¹)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hdet_pos _
  let sgn : Fin n → ℤ := fun i ↦ if i.val = 0 ∧ A.det < 0 then -1 else 1
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (sgn i : ℝ))
  have hD_det : D.det = if A.det < 0 then -1 else 1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hj) (Fin.ext (by simp [h0, i0]))
        simp [sgn, hne], mul_one]
    dsimp only [sgn, i0]; simp
  have hdet_AD : (A * D).det = |A.det| := by
    rw [Matrix.det_mul, hD_det]
    by_cases hneg : A.det < 0
    · simp [hneg, abs_of_neg hneg]
    · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
  have hs_pow : s ^ n = |A.det|⁻¹ := by
    rw [← Real.rpow_natCast s n, ← Real.rpow_mul hdet_pos.le,
      neg_mul, inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
  let g' : SL(n, ℝ) := ⟨s • (A * D), by
    rw [Matrix.det_smul, Fintype.card_fin, hdet_AD, hs_pow, inv_mul_cancel₀ hdet_pos.ne']⟩
  obtain ⟨v', hv'_mem, hv'_ne, hv'_eq⟩ :=
    exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g')
  have hv'_le : ‖v'‖ ≤ Real.sqrt n := hv'_eq.trans_le (cosetMinkowskiSystole_le_sqrt _)
  rw [unimodularLatticeOfCoset_mk] at hv'_mem
  obtain ⟨z', hz'⟩ := mem_unimodularLatticeOfMatrix_iff.mp hv'_mem
  let z : Fin n → ℤ := fun i ↦ sgn i * z' i
  have hAz : WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) = s⁻¹ • v' := by
    rw [← hz']
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, g', Matrix.smul_mulVec,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, D, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [inv_mul_cancel_left₀ hs_pos.ne']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [z, mul_assoc]
  have hz_ne0 : z ≠ 0 := fun h0 ↦ by
    apply hv'_ne
    have h1 := hAz
    rw [h0] at h1
    have hzero : (fun i : Fin n ↦ ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
    rw [hzero, Matrix.mulVec_zero] at h1
    have h2 : s⁻¹ • v' = 0 := h1.symm.trans rfl
    exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero hs_pos.ne')
  have hprim : ∀ d : ℕ, 2 ≤ d → ¬ ∀ i : Fin n, (d : ℤ) ∣ z i := by
    intro d hd hdiv
    let w' : Fin n → ℤ := fun i ↦ sgn i * (z i / (d : ℤ))
    have hsgn_sq : ∀ i : Fin n, sgn i * sgn i = 1 := fun i ↦ by
      dsimp only [sgn]; split_ifs <;> norm_num
    have hz'_eq : ∀ i : Fin n, (d : ℤ) * w' i = z' i := fun i ↦ by
      calc (d : ℤ) * w' i = sgn i * ((d : ℤ) * (z i / (d : ℤ))) := by dsimp only [w']; ring
        _ = sgn i * z i := by rw [Int.mul_ediv_cancel' (hdiv i)]
        _ = (sgn i * sgn i) * z' i := by dsimp only [z]; ring
        _ = z' i := by rw [hsgn_sq i, one_mul]
    let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (g'.val.mulVec fun i ↦ (w' i : ℝ))
    have hu_mem : u ∈ unimodularLatticeOfMatrix g' :=
      mem_unimodularLatticeOfMatrix_iff.mpr ⟨w', rfl⟩
    have hv'_du : v' = (d : ℝ) • u := by
      rw [← hz']
      ext i
      simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hz'_eq j, Int.cast_mul, Int.cast_natCast]; ring
    have hu_ne : u ≠ 0 := fun h0 ↦ hv'_ne (by rw [hv'_du, h0, smul_zero])
    have hsys_le : ‖v'‖ ≤ ‖u‖ := by
      rw [hv'_eq, cosetMinkowskiSystole_mk]
      exact minkowskiSystole_le_norm hu_mem hu_ne
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hnorm_v : ‖v'‖ = (d : ℝ) * ‖u‖ := by
      rw [hv'_du, norm_smul, Real.norm_of_nonneg hd_pos.le]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  refine ⟨z, hz_ne0, hprim, ?_⟩
  rw [hAz, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), mul_pow, inv_pow, hs_pow,
    inv_inv, mul_comm |A.det|]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv'_le n) hdet_pos.le

private def blockOneSLInt {m : ℕ} (γ : SL(m + 1, ℤ)) : SL(m + 2, ℤ) :=
  ⟨Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ γ.val i' j') j) i, by
    rw [Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have htail : ∑ i : Fin (m + 1),
        (-1 : ℤ) ^ (i.succ : ℕ) *
          (Matrix.of fun a b ↦
            Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
              (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.val a' b') b) a) i.succ 0 *
          ((Matrix.of fun a b ↦
            Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
              (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.val a' b') b) a).submatrix
            i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp
    rw [htail, add_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
    have hsub : (Matrix.of fun a b ↦
        Fin.cases (Fin.cases (1 : ℤ) (fun _ ↦ 0) b)
          (fun a' ↦ Fin.cases 0 (fun b' ↦ γ.val a' b') b) a).submatrix
        (0 : Fin (m + 2)).succAbove Fin.succ = γ.val := by
      ext i j; simp [Fin.succAbove_zero]
    rw [hsub, γ.property]⟩

private lemma exists_slInt_hkz_norms : ∀ n : ℕ, 1 ≤ n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 →
      ∃ γ : SL(n, ℤ),
        ∀ k : Fin n,
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) k‖ ^ (n - k.val) *
            ∏ j ∈ Finset.Iio k,
              ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j‖ ≤
            (Real.sqrt (n - k.val : ℕ)) ^ (n - k.val) * |A.det| := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ A hA
    rcases m with _ | m
    · refine ⟨1, fun k ↦ ?_⟩
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      have hIio0 : Finset.Iio (0 : Fin 1) = ∅ := by ext x; simp
      have hgs0 : gramSchmidt ℝ (matrixCols A) 0 = matrixCols A 0 :=
        gramSchmidt_bot ℝ (matrixCols A)
      simp only [Matrix.SpecialLinearGroup.coe_one, map_one, mul_one, Fin.val_zero,
        Nat.sub_zero, hIio0, Finset.prod_empty]
      rw [hgs0, EuclideanSpace.norm_eq, Fin.sum_univ_one, matrixCols_apply_ofLp,
        Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), Matrix.det_fin_one]
      simp
    · obtain ⟨z, hz0, hprim, hmink⟩ := exists_primitive_minkowski_gl (by omega) A hA
      obtain ⟨γ₁, hγ₁⟩ := exists_slInt_mulVec_eq_single_zero z hz0 hprim
      let A₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := A * (Int.castRingHom ℝ).mapMatrix γ₁.val
      have hA₁_det : A₁.det = A.det := by
        dsimp only [A₁]
        rw [Matrix.det_mul, ← RingHom.map_det, γ₁.property, map_one, mul_one]
      have hcol0 : matrixCols A₁ 0 = WithLp.toLp 2 (A.mulVec fun i ↦ (z i : ℝ)) := by
        ext i
        simp only [matrixCols_apply_ofLp, A₁, Matrix.mul_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Int.coe_castRingHom, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : γ₁.val k 0 = z k := by
          have := congr_fun hγ₁ k
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        rw [hk]
      let v₀ : EuclideanSpace ℝ (Fin (m + 2)) := matrixCols A₁ 0
      have hv₀_ne : v₀ ≠ 0 := by
        intro h0
        have := linearIndependent_matrixCols (hA₁_det.symm ▸ hA)
        exact this.ne_zero 0 h0
      have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let u₀ : EuclideanSpace ℝ (Fin (m + 2)) := ‖v₀‖⁻¹ • v₀
      have hu₀_orth : Orthonormal ℝ (({0} : Set (Fin (m + 2))).domRestrict (fun _ ↦ u₀)) := by
        rw [orthonormal_iff_ite]
        intro i j
        have hi : i.val = 0 := i.property
        have hj : j.val = 0 := j.property
        have hij : i = j := Subtype.ext (hi.trans hj.symm)
        subst hij
        simp only [Set.domRestrict_apply, u₀, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, ↓reduceIte]
        field_simp [hv₀_pos.ne']
      obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (E := EuclideanSpace ℝ (Fin (m + 2))) (by simp) hu₀_orth
      have hb0_eq : b 0 = u₀ := hb0 0 rfl
      let U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) := b.repr
      let Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
        Matrix.of fun i j ↦ (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)).ofLp i
      have hQ_cols : ∀ M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ, ∀ j : Fin (m + 2),
          matrixCols (Q * M) j = U (matrixCols M j) := fun M j ↦ by
        have hdecomp : matrixCols M j =
            ∑ k : Fin (m + 2), M k j • EuclideanSpace.basisFun (Fin (m + 2)) ℝ k := by
          ext i
          simp [matrixCols, WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.basisFun_apply,
            Pi.single_apply]
        rw [hdecomp, map_sum]
        ext i
        rw [matrixCols_apply_ofLp, Matrix.mul_apply]
        simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Q, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hQ_orth : Qᵀ * Q = 1 := by
        ext i j
        rw [Matrix.mul_apply]
        simp only [Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
        have hinner := U.inner_map_map (EuclideanSpace.basisFun (Fin (m + 2)) ℝ i)
          (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)
        rw [PiLp.inner_apply] at hinner
        have hlhs : ∑ k : Fin (m + 2),
            (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ i)).ofLp k *
              (U (EuclideanSpace.basisFun (Fin (m + 2)) ℝ j)).ofLp k =
            ⟪EuclideanSpace.basisFun (Fin (m + 2)) ℝ i,
              EuclideanSpace.basisFun (Fin (m + 2)) ℝ j⟫_ℝ := by
          simpa [RCLike.inner_apply, mul_comm] using hinner
        rw [hlhs, OrthonormalBasis.inner_eq_ite, eq_comm]
      have hQ_abs_det : |Q.det| = 1 := by
        have hsq : Q.det ^ 2 = 1 := by
          calc Q.det ^ 2 = Q.det * Q.det := sq _
            _ = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]
            _ = (Qᵀ * Q).det := (Matrix.det_mul _ _).symm
            _ = 1 := by rw [hQ_orth, Matrix.det_one]
        nlinarith [sq_abs Q.det, abs_nonneg Q.det]
      let M₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := Q * A₁
      have hUv0 : U v₀ = ‖v₀‖ • EuclideanSpace.basisFun (Fin (m + 2)) ℝ 0 := by
        have hv0_eq : v₀ = ‖v₀‖ • b 0 := by
          rw [hb0_eq, smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
        conv_lhs => rw [hv0_eq, map_smul]
        refine congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ ‖v₀‖ • x) ?_
        ext i
        simp [U, EuclideanSpace.basisFun_apply, OrthonormalBasis.repr_self]
      have hM₁_00 : M₁ 0 0 = ‖v₀‖ := by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x.ofLp 0) (hQ_cols A₁ 0)
        simpa [M₁, v₀, hUv0, EuclideanSpace.basisFun_apply] using this
      have hM₁_col0 : ∀ i : Fin (m + 1), M₁ i.succ 0 = 0 := fun i ↦ by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦ x.ofLp i.succ) (hQ_cols A₁ 0)
        simpa [M₁, v₀, hUv0, EuclideanSpace.basisFun_apply] using this
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j ↦ M₁ i.succ j.succ
      have hM₁_det : M₁.det = ‖v₀‖ * B.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin (m + 1),
            (-1 : ℝ) ^ (i.succ : ℕ) * M₁ i.succ 0 *
              (M₁.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hM₁_col0 i]
        rw [htail, add_zero, hM₁_00]
        simp only [Fin.val_zero, pow_zero, one_mul]
        exact congrArg (‖v₀‖ * Matrix.det ·) (by ext i j; simp [B, Fin.succAbove_zero])
      have hB_abs_det : |B.det| = |A.det| / ‖v₀‖ := by
        have h1 : |M₁.det| = |A.det| := by
          rw [show M₁.det = Q.det * A₁.det from Matrix.det_mul Q A₁, abs_mul, hQ_abs_det,
            one_mul, hA₁_det]
        rw [hM₁_det, abs_mul, abs_of_pos hv₀_pos] at h1
        rw [eq_div_iff hv₀_pos.ne', mul_comm, h1]
      have hB_det : B.det ≠ 0 := by
        intro h0
        have := hB_abs_det
        rw [h0, abs_zero] at this
        exact div_ne_zero (abs_pos.mpr hA).ne' hv₀_pos.ne' this.symm
      obtain ⟨γ', hγ'⟩ := ih (by omega) B hB_det
      let γ₂ : SL(m + 2, ℤ) := blockOneSLInt γ'
      let M₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := M₁ * (Int.castRingHom ℝ).mapMatrix γ₂.val
      have hM₂_00 : M₂ 0 0 = ‖v₀‖ := by
        dsimp only [M₂]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ i : Fin (m + 1),
            M₁ 0 i.succ * ((Int.castRingHom ℝ).mapMatrix γ₂.val) i.succ 0 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [γ₂, blockOneSLInt]
        rw [htail, add_zero, hM₁_00]; simp [γ₂, blockOneSLInt]
      have hM₂_col0 : ∀ i : Fin (m + 1), M₂ i.succ 0 = 0 := fun i ↦ by
        dsimp only [M₂]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have htail : ∑ k : Fin (m + 1),
            M₁ i.succ k.succ * ((Int.castRingHom ℝ).mapMatrix γ₂.val) k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [γ₂, blockOneSLInt]
        rw [htail, add_zero, hM₁_col0 i, zero_mul]
      have hM₂_block : ∀ i j : Fin (m + 1),
          (B * (Int.castRingHom ℝ).mapMatrix γ'.val) i j = M₂ i.succ j.succ := fun i j ↦ by
        dsimp only [M₂]; symm
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hM₁_col0 i, zero_mul, zero_add, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ by simp [B, γ₂, blockOneSLInt]
      have hM₂_eq : M₂ = Q * (A * (Int.castRingHom ℝ).mapMatrix (γ₁ * γ₂).val) := by
        simp only [M₂, M₁, A₁, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
      have hnorm_Q : ∀ k : Fin (m + 2),
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix (γ₁ * γ₂).val)) k‖ =
            ‖gramSchmidt ℝ (matrixCols M₂) k‖ := fun k ↦ by
        have hfun : matrixCols M₂ =
            U ∘ matrixCols (A * (Int.castRingHom ℝ).mapMatrix (γ₁ * γ₂).val) :=
          funext fun j ↦ by rw [hM₂_eq, hQ_cols]; rfl
        rw [hfun, gramSchmidt_comp_linearIsometry, LinearIsometryEquiv.norm_map]
      refine ⟨γ₁ * γ₂, fun k ↦ ?_⟩
      simp_rw [hnorm_Q]
      refine Fin.cases ?_ ?_ k
      · have hIio0 : Finset.Iio (0 : Fin (m + 2)) = ∅ := by ext x; simp
        simp only [Fin.val_zero, Nat.sub_zero, hIio0, Finset.prod_empty, mul_one]
        rw [(gramSchmidt_blockUpper_zero M₂ hM₂_col0).2, hM₂_00, abs_of_pos hv₀_pos]
        simpa [v₀, hcol0] using hmink
      · intro k'
        have hIio : Finset.Iio k'.succ = insert 0 ((Finset.Iio k').image Fin.succ) := by
          ext j
          simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_image]
          refine Fin.cases (by simp) (fun j' ↦ by simp [Fin.succ_lt_succ_iff]) j
        rw [hIio, Finset.prod_insert (by simp),
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
          (gramSchmidt_blockUpper_zero M₂ hM₂_col0).2, hM₂_00, abs_of_pos hv₀_pos]
        have hgs_succ : ∀ j : Fin (m + 1),
            ‖gramSchmidt ℝ (matrixCols M₂) j.succ‖ =
              ‖gramSchmidt ℝ (matrixCols (B * (Int.castRingHom ℝ).mapMatrix γ'.val)) j‖ :=
          gramSchmidt_blockUpper_norm_succ M₂ (hM₂_00.symm ▸ hv₀_pos.ne') hM₂_col0 _ hM₂_block
        simp_rw [hgs_succ]
        have hsub : m + 2 - k'.succ.val = m + 1 - k'.val := by simp
        rw [hsub]
        have hstep := hγ' k'
        rw [hB_abs_det] at hstep
        have hmul := mul_le_mul_of_nonneg_right hstep hv₀_pos.le
        have hrhs : (Real.sqrt (m + 1 - k'.val : ℕ)) ^ (m + 1 - k'.val) *
            (|A.det| / ‖v₀‖) * ‖v₀‖ =
            (Real.sqrt (m + 1 - k'.val : ℕ)) ^ (m + 1 - k'.val) * |A.det| := by
          rw [mul_assoc, div_mul_cancel₀ _ hv₀_pos.ne']
        linarith

private lemma exists_slInt_hkz {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ γ : SL(n, ℤ),
      (∀ k : Fin n,
        ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k,
            ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j‖ ≤
          (Real.sqrt (n - k.val : ℕ)) ^ (n - k.val) * |A.det|) ∧
      (∀ j k : Fin n, j < k →
        |⟪gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j,
          matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val) k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (A * (Int.castRingHom ℝ).mapMatrix γ.val)) j‖ ^ 2| ≤
              1 / 2) := by
  obtain ⟨γ₁, hγ₁⟩ := exists_slInt_hkz_norms n hn A hA
  let H₁ : Matrix (Fin n) (Fin n) ℝ := A * (Int.castRingHom ℝ).mapMatrix γ₁.val
  have hH₁_det : H₁.det ≠ 0 := by
    dsimp only [H₁]
    rw [Matrix.det_mul, ← RingHom.map_det, γ₁.property, map_one, mul_one]
    exact hA
  obtain ⟨U, hU_gs, hU_red⟩ := exists_upperUnitriangular_size_reduced H₁ hH₁_det
  refine ⟨γ₁ * U, fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hmul : A * (Int.castRingHom ℝ).mapMatrix (γ₁ * U).val =
        H₁ * (Int.castRingHom ℝ).mapMatrix U.val := by
      simp [H₁, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
    rw [hmul]
    simp_rw [hU_gs]
    exact hγ₁ k
  · have hmul : A * (Int.castRingHom ℝ).mapMatrix (γ₁ * U).val =
        H₁ * (Int.castRingHom ℝ).mapMatrix U.val := by
      simp [H₁, Matrix.SpecialLinearGroup.coe_mul, map_mul, Matrix.mul_assoc]
    rw [hmul]
    exact hU_red j k hjk

/-! #### Measurability and Fubini volume bound for Siegel tuple sets -/

private def siegelTupleSet (n m : ℕ) : Set (Fin m → EuclideanSpace ℝ (Fin n)) :=
  {x |
    (∀ k : Fin m, gramSchmidt ℝ x k ≠ 0) ∧
    (∀ j k : Fin m, j < k →
      |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
    (∀ k : Fin m,
      ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val)}

private lemma measurable_gramSchmidt {m n : ℕ} (k : Fin m) :
    Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ gramSchmidt ℝ x k) := by
  induction k using WellFoundedLT.induction with | ind k ih =>
  have heq : (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦ gramSchmidt ℝ x k) =
      fun x ↦ x k - ∑ j ∈ Finset.Iio k,
        (⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
    funext x
    rw [gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.starProjection_singleton]
    rfl
  rw [heq]
  refine (measurable_pi_apply k).sub (Finset.measurable_sum _ fun j hj ↦ ?_)
  have hmj := ih j (Finset.mem_Iio.mp hj)
  have hinner : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ⟪gramSchmidt ℝ x j, x k⟫_ℝ) :=
    continuous_inner.measurable.comp (hmj.prodMk (measurable_pi_apply k))
  exact (hinner.div (hmj.norm.pow_const 2)).smul hmj

private lemma measurableSet_siegelTupleSet (n m : ℕ) : MeasurableSet (siegelTupleSet n m) := by
  have h1 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ k : Fin m, gramSchmidt ℝ x k ≠ 0} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun k ↦
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).preimage
        (measurable_gramSchmidt k) |>.compl
  have h2 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ j k : Fin m, j < k →
        |⟪gramSchmidt ℝ x j, x k⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun _ ↦ ?_
    have hinner : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
        ⟪gramSchmidt ℝ x j, x k⟫_ℝ) :=
      continuous_inner.measurable.comp ((measurable_gramSchmidt j).prodMk (measurable_pi_apply k))
    exact measurableSet_lt
      (continuous_abs.measurable.comp
        (hinner.div ((measurable_gramSchmidt j).norm.pow_const 2))) measurable_const
  have h3 : MeasurableSet {x : Fin m → EuclideanSpace ℝ (Fin n) |
      ∀ k : Fin m,
        ‖gramSchmidt ℝ x k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ x j‖ < siegelBound n k.val} := by
    simp_rw [ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact measurableSet_lt
      (((measurable_gramSchmidt k).norm.pow_const (n - k.val)).mul
        (Finset.measurable_prod _ fun j _ ↦ (measurable_gramSchmidt j).norm)) measurable_const
  exact h1.inter (h2.inter h3)

private lemma volume_fiber_le {n m : ℕ} (hm : m < n)
    (x : Fin m → EuclideanSpace ℝ (Fin n))
    (hx_ne : ∀ j : Fin m, gramSchmidt ℝ x j ≠ 0) :
    volume {y : EuclideanSpace ℝ (Fin n) |
      (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
          gramSchmidt ℝ x j‖ ^ (n - m) *
        ∏ j : Fin m, ‖gramSchmidt ℝ x j‖ < siegelBound n m} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * siegelBound n m) := by
  let w : Fin m → EuclideanSpace ℝ (Fin n) := fun j ↦ gramSchmidt ℝ x j
  have hw_pos : ∀ j : Fin m, 0 < ‖w j‖ := fun j ↦ norm_pos_iff.mpr (hx_ne j)
  let P : ℝ := ∏ j : Fin m, ‖w j‖
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hw_pos j
  let s : Set (Fin n) := {i : Fin n | i.val < m}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if h : i.val < m then ‖w ⟨i.val, h⟩‖⁻¹ • w ⟨i.val, h⟩ else 0
  have hv_orth : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val.val < m := a.property
    have hb : b.val.val < m := b.property
    simp only [Set.domRestrict_apply, v, ha, hb, ↓reduceDIte, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    by_cases hab : a = b
    · subst hab
      rw [real_inner_self_eq_norm_sq, ← mul_assoc, ← sq, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero 2 (hw_pos _).ne')]
      simp
    · have hne : (⟨a.val.val, ha⟩ : Fin m) ≠ ⟨b.val.val, hb⟩ := fun h ↦
        hab (Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))
      dsimp only [w]
      simp [gramSchmidt_orthogonal ℝ x hne, hab]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (E := EuclideanSpace ℝ (Fin n)) (by simp) hv_orth
  have hb_lt : ∀ j : Fin m, b ⟨j.val, lt_trans j.isLt hm⟩ = ‖w j‖⁻¹ • w j := fun j ↦ by
    have hmem : (⟨j.val, lt_trans j.isLt hm⟩ : Fin n) ∈ s := j.isLt
    simpa [v, j.isLt] using hb ⟨j.val, lt_trans j.isLt hm⟩ hmem
  let C : ℝ := siegelBound n m
  have hC_pos : 0 < C := siegelBound_pos hm
  let R : ℝ := (C / P) ^ ((n - m : ℕ) : ℝ)⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC_pos hP_pos) _
  have hR_pow : R ^ (n - m) = C / P := by
    have hnm_ne : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast R (n - m), ← Real.rpow_mul (div_pos hC_pos hP_pos).le,
      inv_mul_cancel₀ hnm_ne, Real.rpow_one]
  let lo : Fin n → ℝ := fun i ↦ if h : i.val < m then -‖w ⟨i.val, h⟩‖ else -R
  let hi : Fin n → ℝ := fun i ↦ if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R
  let box : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Ioo (lo i) (hi i)
  let e : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ) := fun y ↦ (b.repr y).ofLp
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).comp b.measurePreserving_repr
  have hsub : {y : EuclideanSpace ℝ (Fin n) |
      (∀ j : Fin m, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
      ‖y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ ^ (n - m) * P < C} ⊆
      e ⁻¹' box := by
    intro y ⟨hy_shear, hy_norm⟩ i _
    have hcoord : e y i = ⟪b i, y⟫_ℝ := by
      change (b.repr y).ofLp i = ⟪b i, y⟫_ℝ
      rw [OrthonormalBasis.repr_apply_apply]
    by_cases him : i.val < m
    · let j : Fin m := ⟨i.val, him⟩
      have hbi : b i = ‖w j‖⁻¹ • w j := by
        have hi_eq : i = ⟨j.val, lt_trans j.isLt hm⟩ := Fin.ext rfl
        rw [hi_eq, hb_lt j]
      have hinner : e y i = ‖w j‖⁻¹ * ⟪w j, y⟫_ℝ := by
        rw [hcoord, hbi, inner_smul_left, RCLike.conj_to_real]
      have habs : |e y i| < ‖w j‖ := by
        have hlt := hy_shear j
        rw [abs_div, abs_of_pos (pow_pos (hw_pos j) 2), div_lt_one (pow_pos (hw_pos j) 2)] at hlt
        rw [hinner, abs_mul, abs_of_pos (inv_pos.mpr (hw_pos j)),
          inv_mul_lt_iff₀ (hw_pos j)]
        simpa [sq] using hlt
      simpa [lo, hi, him, j] using abs_lt.mp habs
    · let yperp : EuclideanSpace ℝ (Fin n) :=
        y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j
      have hbi_orth : ∀ j : Fin m, ⟪b i, w j⟫_ℝ = 0 := fun j ↦ by
        have hne : i ≠ ⟨j.val, lt_trans j.isLt hm⟩ := fun h ↦
          him (by rw [h]; exact j.isLt)
        have h0 := b.orthonormal.2 hne
        dsimp only at h0
        rw [hb_lt j, inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hw_pos j).ne')
      have hinner_perp : ⟪b i, yperp⟫_ℝ = e y i := by
        rw [hcoord]
        simp only [yperp, inner_sub_right, inner_sum, inner_smul_right]
        have hsum0 : ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) * ⟪b i, w j⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hbi_orth j, mul_zero]
        rw [hsum0, sub_zero]
      have hle_perp : |e y i| ≤ ‖yperp‖ := by
        rw [← hinner_perp]
        simpa [b.orthonormal.1 i, one_mul] using abs_real_inner_le_norm (b i) yperp
      have hperp_lt : ‖yperp‖ < R := by
        have hpow_lt : ‖yperp‖ ^ (n - m) < R ^ (n - m) := by
          rw [hR_pow, lt_div_iff₀ hP_pos]
          exact hy_norm
        by_contra hge
        have hle' : R ≤ ‖yperp‖ := not_lt.mp hge
        exact not_le_of_gt hpow_lt (pow_le_pow_left₀ hR_pos.le hle' (n - m))
      have habs : |e y i| < R := lt_of_le_of_lt hle_perp hperp_lt
      simpa [lo, hi, him] using abs_lt.mp habs
  calc volume {y : EuclideanSpace ℝ (Fin n) |
        (∀ j : Fin m, |⟪w j, y⟫_ℝ / ‖w j‖ ^ 2| < 1) ∧
        ‖y - ∑ j : Fin m, (⟪w j, y⟫_ℝ / ‖w j‖ ^ 2) • w j‖ ^ (n - m) * P < C}
      ≤ volume (e ⁻¹' box) := measure_mono hsub
    _ = volume box :=
        he_mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet
    _ = ∏ i : Fin n, ENNReal.ofReal (hi i - lo i) := Real.volume_pi_Ioo
    _ = ENNReal.ofReal (∏ i : Fin n, (hi i - lo i)) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
          dsimp only [lo, hi]; split_ifs
          · linarith [hw_pos ⟨i.val, by assumption⟩]
          · linarith]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * C) := by
        congr 1
        have hfactor : ∀ i : Fin n, hi i - lo i =
            2 * (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) := fun i ↦ by
          dsimp only [lo, hi]; split_ifs <;> ring
        simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        congr 1
        let sFin : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < m
        have hsFin_eq : sFin = Finset.univ.image (Fin.castLE hm.le) := by
          ext i
          simp only [sFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < m)]
        have hleft : ∏ i ∈ sFin, (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = P := by
          rw [hsFin_eq, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm.le h)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [j.isLt]
        have hcard_lt : sFin.card = m := by
          rw [hsFin_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hm.le),
            Finset.card_fin]
        have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ ¬ i.val < m).card = n - m := by
          have hadd := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.val < m)
          rw [Finset.card_fin] at hadd
          change sFin.card + _ = n at hadd
          omega
        have hright : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
            (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = R ^ (n - m) := by
          have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < m),
              (if h : i.val < m then ‖w ⟨i.val, h⟩‖ else R) = R :=
            fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard_ge]
        rw [hleft, hright, hR_pow, mul_div_cancel₀ _ hP_pos.ne']

private lemma volume_siegelTupleSet_lt_top (n : ℕ) :
    ∀ m : ℕ, m ≤ n → volume (siegelTupleSet n m) < ⊤ := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : volume (Set.univ : Set (Fin 0 → EuclideanSpace ℝ (Fin n))) = 1 := by
      have h := Measure.pi_pi
        (fun _ : Fin 0 ↦ (volume : Measure (EuclideanSpace ℝ (Fin n)))) (fun _ ↦ Set.univ)
      rw [show (Set.univ.pi fun _ : Fin 0 ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) =
        Set.univ from by ext; simp, Fintype.prod_empty] at h
      exact h
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by rw [h1]; exact ENNReal.one_lt_top)
  | succ m ih =>
    intro hm
    have hm_lt : m < n := by omega
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin n))
      (Fin.last m)
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove _ (Fin.last m)
    let T : Set (EuclideanSpace ℝ (Fin n) × (Fin m → EuclideanSpace ℝ (Fin n))) :=
      e.symm ⁻¹' siegelTupleSet n (m + 1)
    have hT_meas : MeasurableSet T :=
      (measurableSet_siegelTupleSet n (m + 1)).preimage e.symm.measurable
    have hvol_eq : volume (siegelTupleSet n (m + 1)) = (volume.prod volume) T :=
      (he_mp.symm.measure_preimage
        (measurableSet_siegelTupleSet n (m + 1)).nullMeasurableSet).symm
    have he_symm_eq : ∀ (y : EuclideanSpace ℝ (Fin n)) (x : Fin m → EuclideanSpace ℝ (Fin n)),
        e.symm (y, x) = Fin.snoc x y := fun y x ↦ by
      funext i
      change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) (Fin.last m) y x i =
        Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) x y i
      rw [Fin.insertNth_last]
      rfl
    have hslice_mem : ∀ (x : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)),
        y ∈ (fun y ↦ (y, x)) ⁻¹' T →
          x ∈ siegelTupleSet n m ∧
          (∀ j : Fin m, |⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2| < 1) ∧
          ‖y - ∑ j : Fin m, (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) •
              gramSchmidt ℝ x j‖ ^ (n - m) *
            ∏ j : Fin m, ‖gramSchmidt ℝ x j‖ < siegelBound n m := by
      intro x y hy
      have hy' : Fin.snoc x y ∈ siegelTupleSet n (m + 1) := by
        simpa [T, he_symm_eq] using hy
      rcases hy' with ⟨hne, hshear, hnorm⟩
      have hx_mem : x ∈ siegelTupleSet n m := by
        refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
        · simpa [gramSchmidt_castSucc_snoc] using hne j.castSucc
        · simpa [gramSchmidt_castSucc_snoc, Fin.snoc_castSucc] using
            hshear j.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjk)
        · have hk := hnorm k.castSucc
          rw [Iio_castSucc_eq, Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hk
          simpa [gramSchmidt_castSucc_snoc] using hk
      refine ⟨hx_mem, fun j ↦ ?_, ?_⟩
      · have hj := hshear j.castSucc (Fin.last m) (Fin.castSucc_lt_last j)
        simpa [gramSchmidt_castSucc_snoc, Fin.snoc_last] using hj
      · have hlast := hnorm (Fin.last m)
        have hIio_last : Finset.Iio (Fin.last m) = Finset.univ.image Fin.castSucc := by
          ext i
          simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have hilt : i.val < m := by simpa [Fin.lt_def] using hi
            exact ⟨⟨i.val, hilt⟩, by ext; rfl⟩
          · rintro ⟨j, rfl⟩; exact Fin.castSucc_lt_last j
        have hgs_last : gramSchmidt ℝ (Fin.snoc x y) (Fin.last m) =
            y - ∑ j : Fin m,
              (⟪gramSchmidt ℝ x j, y⟫_ℝ / ‖gramSchmidt ℝ x j‖ ^ 2) • gramSchmidt ℝ x j := by
          rw [gramSchmidt_def, Fin.snoc_last, hIio_last,
            Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gramSchmidt_castSucc_snoc, Submodule.starProjection_singleton]
          rfl
        rw [hgs_last, hIio_last,
          Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)] at hlast
        simpa [gramSchmidt_castSucc_snoc] using hlast
    rw [hvol_eq, Measure.prod_apply_symm hT_meas]
    have hle : ∫⁻ x : Fin m → EuclideanSpace ℝ (Fin n),
        volume ((fun y ↦ (y, x)) ⁻¹' T) ∂volume ≤
        ∫⁻ x : Fin m → EuclideanSpace ℝ (Fin n),
          (siegelTupleSet n m).indicator
            (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n * siegelBound n m)) x ∂volume := by
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ siegelTupleSet n m
      · rw [Set.indicator_of_mem hx]
        exact (measure_mono fun y hy ↦ (hslice_mem x y hy).2).trans (volume_fiber_le hm_lt x hx.1)
      · rw [Set.indicator_of_notMem hx]
        have hemp : (fun y ↦ (y, x)) ⁻¹' T = ∅ :=
          Set.eq_empty_of_forall_notMem fun y hy ↦ hx (hslice_mem x y hy).1
        rw [hemp, measure_empty]
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_indicator (measurableSet_siegelTupleSet n m), setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ih (by omega))

end PrivateSiegelHelpers

/-! ### 2. Openness, negation symmetry, covering, and finite annulus volume -/

/-- `Dynamics.siegelRightSet n` is open in $\mathrm{SL}_n(\mathbb{R})$. -/
theorem isOpen_siegelRightSet (n : ℕ) : IsOpen (siegelRightSet n) := by
  have hcol_cont : ∀ j : Fin n,
      Continuous (fun g : SL(n, ℝ) ↦ matrixCols g.val j) := fun j ↦
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun i ↦ (continuous_apply_apply i j).comp continuous_subtypeVal)
  have hgs_cont : ∀ k : Fin n,
      Continuous (fun g : SL(n, ℝ) ↦ gramSchmidt ℝ (matrixCols g.val) k) := by
    intro k
    induction k using WellFoundedLT.induction with | ind k ih =>
    have heq : (fun g : SL(n, ℝ) ↦ gramSchmidt ℝ (matrixCols g.val) k) =
        fun g ↦ matrixCols g.val k - ∑ j ∈ Finset.Iio k,
          (⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
            ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2) •
            gramSchmidt ℝ (matrixCols g.val) j := by
      funext g
      rw [gramSchmidt_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Submodule.starProjection_singleton]; rfl
    rw [heq]
    refine (hcol_cont k).sub (continuous_finsetSum _ fun j hj ↦ ?_)
    have hcj := ih j (Finset.mem_Iio.mp hj)
    have hcoeff : Continuous fun g : SL(n, ℝ) ↦
        ⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2 :=
      (hcj.inner (hcol_cont k)).div (hcj.norm.pow 2) fun g ↦
        pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (gramSchmidt_ne_zero j (linearIndependent_matrixCols (A :=
              g.val) (by simp [g.property]))))
    exact hcoeff.smul hcj
  have h1 : IsOpen {g : SL(n, ℝ) | ∀ j k : Fin n, j < k →
      |⟪gramSchmidt ℝ (matrixCols g.val) j, matrixCols g.val k⟫_ℝ /
        ‖gramSchmidt ℝ (matrixCols g.val) j‖ ^ 2| < 1} := by
    simp_rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt ?_ continuous_const
    refine ((hgs_cont j).inner (hcol_cont k) |>.div ((hgs_cont j).norm.pow 2) fun g ↦ ?_).abs
    have hne := gramSchmidt_ne_zero j (linearIndependent_matrixCols (A :=
        g.val) (by simp [g.property]))
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have h2 : IsOpen {g : SL(n, ℝ) | ∀ k : Fin n,
      ‖gramSchmidt ℝ (matrixCols g.val) k‖ ^ (n - k.val) *
        ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.val) j‖ < siegelBound n k.val} := by
    simp_rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun k ↦ isOpen_lt ?_ continuous_const
    exact (((hgs_cont k).norm.pow (n - k.val)).mul
      (continuous_finsetProd _ fun j _ ↦ (hgs_cont j).norm))
  exact h1.inter h2

/-- `Dynamics.siegelLeftSet n` is open in $\mathrm{SL}_n(\mathbb{R})$. -/
theorem isOpen_siegelLeftSet (n : ℕ) : IsOpen (siegelLeftSet n) := by
  let τ : SL(n, ℝ) → SL(n, ℝ) := fun g ↦ ⟨g.valᵀ, by simp [g.property]⟩
  have hτ : Continuous τ := Continuous.subtype_mk
    (show Continuous fun g : SL(n, ℝ) ↦ g.valᵀ from
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply_apply j i).comp continuous_subtypeVal) _
  exact (isOpen_siegelRightSet n).preimage hτ

/-- For even $n$, `Dynamics.siegelLeftSet n` is invariant under negation $g \mapsto -g$. -/
theorem neg_mem_siegelLeftSet_iff {n : ℕ} (hn : Even n) (g : SL(n, ℝ)) :
    (⟨-g.val, by
      rw [Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow, one_mul, g.property]⟩ : SL(n, ℝ)) ∈
      siegelLeftSet n ↔ g ∈ siegelLeftSet n := by
  have hneg_cols : matrixCols (-g.val)ᵀ = fun j ↦ (-1 : ℝ) • matrixCols g.valᵀ j := by
    funext j; ext i; simp [matrixCols]
  have hgs_neg : ∀ k : Fin n,
      gramSchmidt ℝ (matrixCols (-g.val)ᵀ) k = (-1 : ℝ) • gramSchmidt ℝ (matrixCols g.valᵀ) k :=
    fun k ↦ by rw [hneg_cols, gramSchmidt_smul_fun]
  have hnorm_neg : ∀ k : Fin n,
      ‖gramSchmidt ℝ (matrixCols (-g.val)ᵀ) k‖ = ‖gramSchmidt ℝ (matrixCols g.valᵀ) k‖ :=
    fun k ↦ by rw [hgs_neg k, norm_smul]; simp
  have hinner_neg : ∀ j k : Fin n,
      ⟪gramSchmidt ℝ (matrixCols (-g.val)ᵀ) j, matrixCols (-g.val)ᵀ k⟫_ℝ =
        ⟪gramSchmidt ℝ (matrixCols g.valᵀ) j, matrixCols g.valᵀ k⟫_ℝ :=
    fun j k ↦ by rw [hgs_neg j, hneg_cols, inner_smul_left, inner_smul_right]; simp
  change ((∀ j k : Fin n, j < k →
        |⟪gramSchmidt ℝ (matrixCols (-g.val)ᵀ) j, matrixCols (-g.val)ᵀ k⟫_ℝ /
          ‖gramSchmidt ℝ (matrixCols (-g.val)ᵀ) j‖ ^ 2| < 1) ∧
      (∀ k : Fin n,
        ‖gramSchmidt ℝ (matrixCols (-g.val)ᵀ) k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols (-g.val)ᵀ) j‖ < siegelBound n k.val)) ↔ _
  simp only [hnorm_neg, hinner_neg]; rfl

/-- **Siegel covering theorem for $\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$.**
For every $n \ge 1$ and every $g \in \mathrm{SL}_n(\mathbb{R})$, there exists
$\gamma \in \mathrm{SL}_n(\mathbb{Z})$ such that $\gamma g \in \mathrm{siegelLeftSet}\ n$. -/
theorem exists_slInt_mul_mem_siegelLeftSet {n : ℕ} (hn : 1 ≤ n) (g : SL(n, ℝ)) :
    ∃ γ ∈ specialLinearIntSubgroup n, γ * g ∈ siegelLeftSet n := by
  have hdet : g.valᵀ.det ≠ 0 := by simp [g.property]
  obtain ⟨γ₀, hnorm, hshear⟩ := exists_slInt_hkz hn g.valᵀ hdet
  let γT : SL(n, ℤ) := ⟨γ₀.valᵀ, by simp [γ₀.property]⟩
  refine ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT,
    (mem_specialLinearIntSubgroup_iff _).mpr ⟨γT, rfl⟩, ?_⟩
  have hmap : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT : SL(n, ℝ)) :
      Matrix (Fin n) (Fin n) ℝ) = (Int.castRingHom ℝ).mapMatrix γT.val :=
    Matrix.SpecialLinearGroup.map_apply_coe (Int.castRingHom ℝ) γT
  have htrans : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT * g).valᵀ) =
      g.valᵀ * (Int.castRingHom ℝ).mapMatrix γ₀.val := by
    ext i j; simp [Matrix.SpecialLinearGroup.coe_mul, hmap, γT, Matrix.mul_apply, mul_comm]
  change (⟨(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γT * g).valᵀ, _⟩ : SL(n, ℝ)) ∈
    siegelRightSet n
  simp only [siegelRightSet_def, htrans]
  refine ⟨fun j k hjk ↦ lt_of_le_of_lt (hshear j k hjk) (by norm_num), fun k ↦ ?_⟩
  have hpos : 0 < (Real.sqrt (n - k.val : ℕ)) ^ (n - k.val) :=
    pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt))) _
  have hk := hnorm k
  rw [Matrix.det_transpose, g.property, abs_one, mul_one] at hk
  rw [siegelBound_def]; linarith

/-- The scaled matrix annulus
$\{t \cdot g \mid t \in [1/2, 1],\; g \in \mathrm{siegelLeftSet}\ n\}$ has finite Lebesgue
measure in `Fin n → Fin n → ℝ`. -/
theorem volume_annulus_siegelLeftSet_lt_top (n : ℕ) :
    volume {A : Fin n → Fin n → ℝ |
      ∃ t ∈ Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet n, Matrix.of A = t • g.val} < ⊤ := by
  let colsEquiv : (Fin n → Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin n)) :=
    fun A i ↦ WithLp.toLp 2 (A i)
  have hmp : MeasurePreserving colsEquiv volume volume :=
    volume_preserving_pi fun _ : Fin n ↦ PiLp.volume_preserving_toLp (Fin n)
  have hsub : {A : Fin n → Fin n → ℝ |
      ∃ t ∈ Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet n, Matrix.of A = t • g.val} ⊆
      colsEquiv ⁻¹' siegelTupleSet n n := by
    rintro A ⟨t, ht, g, hg, hA⟩
    have hA' : A = fun i j ↦ t * g.val i j := by
      ext i j; simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hA
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have hcols_eq : colsEquiv A = fun j ↦ t • matrixCols g.valᵀ j := by
      funext j; ext i; simp [colsEquiv, matrixCols, hA']
    have hgs_eq : ∀ k : Fin n,
        gramSchmidt ℝ (colsEquiv A) k = t • gramSchmidt ℝ (matrixCols g.valᵀ) k :=
      fun k ↦ by rw [hcols_eq, gramSchmidt_smul_fun]
    have hdet : g.valᵀ.det ≠ 0 := by simp [g.property]
    rcases hg with ⟨hg_shear, hg_norm⟩
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_, fun k ↦ ?_⟩
    · rw [hgs_eq k]
      exact smul_ne_zero ht_pos.ne' (gramSchmidt_ne_zero k (linearIndependent_matrixCols hdet))
    · rw [hgs_eq j, hcols_eq, inner_smul_left, inner_smul_right, norm_smul, Real.norm_of_nonneg
        ht_pos.le, mul_pow, RCLike.conj_to_real, ← mul_assoc, ← sq,
        mul_div_mul_left _ _ (pow_ne_zero 2 ht_pos.ne')]
      exact hg_shear j k hjk
    · simp_rw [hgs_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_const, Fin.card_Iio k]
      have hpow : t ^ (n - k.val) * t ^ k.val = t ^ n := by
        rw [← pow_add, Nat.sub_add_cancel k.isLt.le]
      have hprod_nn : 0 ≤ ‖gramSchmidt ℝ (matrixCols g.valᵀ) k‖ ^ (n - k.val) *
          ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.valᵀ) j‖ :=
        mul_nonneg (pow_nonneg (norm_nonneg _) _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc t ^ (n - k.val) * ‖gramSchmidt ℝ (matrixCols g.valᵀ) k‖ ^ (n - k.val) *
            (t ^ k.val * ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.valᵀ) j‖)
          = t ^ n * (‖gramSchmidt ℝ (matrixCols g.valᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.valᵀ) j‖) := by rw [← hpow]; ring
        _ ≤ 1 * (‖gramSchmidt ℝ (matrixCols g.valᵀ) k‖ ^ (n - k.val) *
              ∏ j ∈ Finset.Iio k, ‖gramSchmidt ℝ (matrixCols g.valᵀ) j‖) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ ht_pos.le ht.2) hprod_nn
        _ < siegelBound n k.val := by rw [one_mul]; exact hg_norm k
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [hmp.measure_preimage (measurableSet_siegelTupleSet n n).nullMeasurableSet]
  exact volume_siegelTupleSet_lt_top n n le_rfl

end Dynamics
