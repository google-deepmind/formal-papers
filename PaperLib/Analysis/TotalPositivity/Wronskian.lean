module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.CompoundMatrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.TotalPositivity.SignConsistency
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wronskian Criterion for Collocation Sign Consistency

Rectangular collocation matrices `Matrix.collocationMatrix` and rectangular real Wronskian matrices
`Matrix.wronskianRect`, Sylvester's Wronskian quotient-derivative reduction, the Bézout–Cauchy
column-by-column integral determinant identity, Karlin's Wronskian criterion for strict and
non-strict collocation sign consistency, and monomial witnesses with open-interval sharpness.

## Main declarations

* `Matrix.collocationMatrix`, `Matrix.collocationMatrix_def`, `Matrix.collocationMatrix_apply`,
  `Matrix.collocationMatrix_submatrix_left`, `Matrix.collocationMatrix_submatrix_right`:
  rectangular `n × m` collocation matrix `(f j (t i))` and submatrix compatibility.
* `Matrix.wronskianRect`, `Matrix.wronskianRect_def`, `Matrix.wronskianRect_apply`,
  `Matrix.wronskianRect_submatrix_left`, `Matrix.wronskianRect_submatrix_castLE`,
  `Matrix.contiguousSubmatrix_wronskianRect_eq`:
  rectangular `n × s` Wronskian matrix `(iteratedDeriv k.val (f j) t)` and submatrix
  compatibility.
* `Matrix.det_wronskianRect_eq_pow_mul_det_deriv_div`:
  Sylvester's Wronskian quotient identity `det W_{p+1}(g)(t) = g_0(t)^{p+1} det W_p((g/g_0)')(t)`.
* `Matrix.det_collocationMatrix_eq_prod_mul_det_integral_deriv_div`:
  the Bézout–Cauchy integral determinant factorization of `det M(g, t)` via `1`-dimensional
  interval integrals of `(g_{i+1} / g_0)'`.
* `Matrix.mul_det_collocationMatrix_pos_of_wronskian`,
  `Matrix.isStrictlySignConsistent_collocationMatrix_of_wronskian`:
  strict collocation sign consistency (`SSC_m`) on the open simplex `a < t_0 < ... < t_{m-1} < b`.
* `Matrix.mul_det_collocationMatrix_nonneg_of_wronskian`,
  `Matrix.isSignConsistent_collocationMatrix_of_wronskian`,
  `Matrix.mul_det_collocationMatrix_nonneg_of_wronskian_Icc`,
  `Matrix.isSignConsistent_collocationMatrix_of_wronskian_Icc`:
  non-strict collocation sign consistency (`SC_m`) on the open simplex and (under `ContinuousOn`
  on `[a, b]`) on the closed simplex `a ≤ t_0 < ... < t_{m-1} ≤ b`.
* `Matrix.isStrictlySignConsistent_collocationMatrix_monomial_Ioo`,
  `Matrix.isSignConsistent_collocationMatrix_monomial_Icc`,
  `Matrix.not_isStrictlySignConsistent_collocationMatrix_monomial_boundary`:
  monomial `(1, x, x^2)` non-vacuity and open-interval sharpness witnesses on `(0, 1)` / `[0, 1]`.

## References

* Maya V. Marmary, Christian Grussler, *Tractable Downfall of Basis Pursuit in Structured Sparse
  Optimization*, arXiv:2503.19126 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix Topology BigOperators

namespace Matrix

/-! ### 1. Rectangular collocation and Wronskian matrix carriers -/

section Carriers

/-- The rectangular `n × m` collocation matrix `(f j (t i))` associated with functions
`f : Fin n → ℝ → ℝ` and evaluation nodes `t : Fin m → ℝ`. -/
def collocationMatrix {n m : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ f j (t i)

/-- Definitional unfolding of `Matrix.collocationMatrix`. -/
theorem collocationMatrix_def {n m : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ) :
    collocationMatrix f t = Matrix.of fun j i ↦ f j (t i) := rfl

/-- Entrywise evaluation of `Matrix.collocationMatrix`. -/
@[simp, grind =]
theorem collocationMatrix_apply {n m : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ)
    (j : Fin n) (i : Fin m) :
    collocationMatrix f t j i = f j (t i) := rfl

/-- Row-submatrix compatibility for `Matrix.collocationMatrix`. -/
theorem collocationMatrix_submatrix_left {n m p : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ)
    (γ : Fin p → Fin n) :
    (collocationMatrix f t).submatrix γ id = collocationMatrix (f ∘ γ) t := rfl

/-- Column-submatrix compatibility for `Matrix.collocationMatrix`. -/
theorem collocationMatrix_submatrix_right {n m q : ℕ} (f : Fin n → ℝ → ℝ) (t : Fin m → ℝ)
    (δ : Fin q → Fin m) :
    (collocationMatrix f t).submatrix id δ = collocationMatrix f (t ∘ δ) := rfl

/-- The rectangular `n × s` real Wronskian matrix `(iteratedDeriv k.val (f j) t)` of a function
tuple `f : Fin n → ℝ → ℝ` evaluated at `t : ℝ`. -/
noncomputable def wronskianRect (s : ℕ) {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin s) ℝ :=
  Matrix.of fun j k ↦ iteratedDeriv k.val (f j) t

/-- Definitional unfolding of `Matrix.wronskianRect`. -/
theorem wronskianRect_def (s : ℕ) {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ) :
    wronskianRect s f t = Matrix.of fun j k ↦ iteratedDeriv k.val (f j) t := rfl

/-- Entrywise evaluation of `Matrix.wronskianRect`. -/
@[simp, grind =]
theorem wronskianRect_apply (s : ℕ) {n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ)
    (j : Fin n) (k : Fin s) :
    wronskianRect s f t j k = iteratedDeriv k.val (f j) t := rfl

/-- Row-submatrix compatibility for `Matrix.wronskianRect`. -/
theorem wronskianRect_submatrix_left (s : ℕ) {n p : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ)
    (γ : Fin p → Fin n) :
    (wronskianRect s f t).submatrix γ id = wronskianRect s (f ∘ γ) t := rfl

/-- Leading-column compatibility for `Matrix.wronskianRect`: restricting `wronskianRect m f t` to
its first `s ≤ m` columns via `Fin.castLE hsm` recovers `wronskianRect s f t`. -/
theorem wronskianRect_submatrix_castLE {s m n : ℕ} (hsm : s ≤ m) (f : Fin n → ℝ → ℝ) (t : ℝ) :
    (wronskianRect m f t).submatrix id (Fin.castLE hsm) = wronskianRect s f t := rfl

/-- Leading-column contiguous `s × s` submatrices of `wronskianRect m f t` (`s ≤ m`) agree with
those of `wronskianRect s f t`. -/
theorem contiguousSubmatrix_wronskianRect_eq {s m n : ℕ} (f : Fin n → ℝ → ℝ) (t : ℝ)
    {i₀ : ℕ} (hi : i₀ + s ≤ n) (hs : 0 + s ≤ m) (hs' : 0 + s ≤ s) :
    (wronskianRect m f t).contiguousSubmatrix s hi hs =
      (wronskianRect s f t).contiguousSubmatrix s hi hs' := by
  ext a b
  simp [contiguousSubmatrix_apply]

end Carriers

/-! ### 2. Sylvester's Wronskian quotient identity and Bézout–Cauchy integral factorization -/

section QuotientAndBezoutCauchy

/-- **Sylvester's Wronskian quotient identity**: if `g : Fin (p + 1) → ℝ → ℝ` is `C^p` at `t : ℝ`
and `g 0 t ≠ 0`, then `(wronskianRect (p + 1) g t).det` factors as `(g 0 t) ^ (p + 1)` times the
`p × p` Wronskian determinant of `i ↦ deriv (g i.succ / g 0)` at `t`. -/
theorem det_wronskianRect_eq_pow_mul_det_deriv_div {p : ℕ} (g : Fin (p + 1) → ℝ → ℝ) {t : ℝ}
    (hg : ∀ i, ContDiffAt ℝ (p : ℕ) (g i) t) (hg0 : g 0 t ≠ 0) :
    (wronskianRect (p + 1) g t).det =
      (g 0 t) ^ (p + 1) *
        (wronskianRect p (fun i : Fin p ↦ deriv (fun x ↦ g i.succ x / g 0 x)) t).det := by
  let gTilde : Fin (p + 1) → ℝ → ℝ := fun i x ↦ g i x / g 0 x
  have hgT_cd : ∀ i, ContDiffAt ℝ (p : ℕ) (gTilde i) t := fun i ↦ (hg i).div (hg 0) hg0
  have hg_mul : ∀ i : Fin (p + 1), g i =ᶠ[𝓝 t] fun x ↦ gTilde i x * g 0 x := fun i ↦ by
    filter_upwards [(hg 0).continuousAt.eventually_ne hg0] with x hx
    simp [gTilde, div_mul_cancel₀ _ hx]
  let U : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun l k ↦
    if l ≤ k then (k.val.choose l.val : ℝ) * iteratedDeriv (k.val - l.val) (g 0) t else 0
  have hmat : wronskianRect (p + 1) g t = wronskianRect (p + 1) gTilde t * U := by
    ext i k
    rw [wronskianRect_apply, (hg_mul i).iteratedDeriv_eq k.val]
    have hleib := iteratedDeriv_mul
      ((hgT_cd i).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)))
      ((hg 0).of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)))
    change iteratedDeriv k.val (gTilde i * g 0) t = _
    let term : ℕ → ℝ := fun l ↦
      iteratedDeriv l (gTilde i) t *
        (if l ≤ k.val then (k.val.choose l : ℝ) * iteratedDeriv (k.val - l) (g 0) t else 0)
    have hmul_sum :
        (wronskianRect (p + 1) gTilde t * U) i k = ∑ l ∈ Finset.range (p + 1), term l := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range term (p + 1)]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [U, Matrix.of_apply, wronskianRect_apply, term, Fin.le_def]
    rw [hleib, hmul_sum, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt k.isLt))]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [term, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl), ↓reduceIte]
      ring
    · intro l _ hlk
      simp [term, show ¬ l ≤ k.val from fun h ↦
        hlk (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))]
  have hU_tri : U.IsUpperTriangular := fun l k hkl ↦ by
    simp [U, not_le_of_gt (show k < l from hkl)]
  have hU_det : U.det = (g 0 t) ^ (p + 1) := by
    rw [det_of_isUpperTriangular hU_tri]
    simp [U]
  have hrow0 : ∀ k : Fin (p + 1), wronskianRect (p + 1) gTilde t 0 k = if k = 0 then 1 else 0 :=
    fun k ↦ by
      have hev : gTilde 0 =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(hg 0).continuousAt.eventually_ne hg0] with x hx
        simp [gTilde, div_self hx]
      rw [wronskianRect_apply, hev.iteratedDeriv_eq k.val, iteratedDeriv_const]
      by_cases hk : k = 0 <;> simp [hk]
  have hsub : (wronskianRect (p + 1) gTilde t).submatrix Fin.succ Fin.succ =
      wronskianRect p (fun i : Fin p ↦ deriv (gTilde i.succ)) t := by
    ext i k
    simp only [submatrix_apply, wronskianRect_apply, Fin.val_succ, iteratedDeriv_succ']
  rw [hmat, det_mul, hU_det, mul_comm, det_succ_row_zero, Fin.sum_univ_succ]
  have htail : ∑ k : Fin p, (-1 : ℝ) ^ (k.succ : ℕ) * wronskianRect (p + 1) gTilde t 0 k.succ *
      ((wronskianRect (p + 1) gTilde t).submatrix Fin.succ k.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hrow0 k.succ]
      simp
  rw [htail, add_zero, hrow0 0]
  simp only [↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hsub]
  rfl

private lemma contDiffOn_deriv_div_Ioo {a b : ℝ} {r : ℕ} {g : Fin (r + 2) → ℝ → ℝ}
    (hg : ∀ j, ContDiffOn ℝ (r + 1 : ℕ) (g j) (Set.Ioo a b))
    (hg0 : ∀ t ∈ Set.Ioo a b, g 0 t ≠ 0) (i : Fin (r + 1)) :
    ContDiffOn ℝ (r : ℕ) (fun t ↦ deriv (fun x ↦ g i.succ x / g 0 x) t) (Set.Ioo a b) := by
  intro t ht
  have hmem : Set.Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hdiv : ContDiffAt ℝ (r + 1 : ℕ) (fun x ↦ g i.succ x / g 0 x) t :=
    ((hg i.succ t ht).contDiffAt hmem).div ((hg 0 t ht).contDiffAt hmem) (hg0 t ht)
  have hdrv : ContDiffAt ℝ (r : ℕ) (deriv fun x ↦ g i.succ x / g 0 x) t := by
    simpa using hdiv.derivWithin (m := (r : ℕ)) (by norm_cast)
  exact hdrv.contDiffWithinAt

/-- **Bézout–Cauchy integral determinant identity**: for `g : Fin (r + 2) → ℝ → ℝ` of class
`C^{r + 1}` on `Set.Ioo a b` with `g 0 ≠ 0` on `Set.Ioo a b` and strictly increasing nodes `t` in
`Set.Ioo a b`, `(collocationMatrix g t).det` factors as `(∏ c, g 0 (t c))` times the determinant of
the `(r + 1) × (r + 1)` matrix of interval integrals of `(g_{i+1} / g_0)'` over `[t_c, t_{c+1}]`. -/
theorem det_collocationMatrix_eq_prod_mul_det_integral_deriv_div {a b : ℝ} {r : ℕ}
    (g : Fin (r + 2) → ℝ → ℝ) (hg : ∀ j, ContDiffOn ℝ (r + 1 : ℕ) (g j) (Set.Ioo a b))
    (hg0 : ∀ x ∈ Set.Ioo a b, g 0 x ≠ 0) {t : Fin (r + 2) → ℝ}
    (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) :
    (collocationMatrix g t).det =
      (∏ c : Fin (r + 2), g 0 (t c)) *
        (Matrix.of fun (i c : Fin (r + 1)) ↦
          ∫ x in t c.castSucc..t c.succ, deriv (fun y ↦ g i.succ y / g 0 y) x).det := by
  let gTilde : Fin (r + 2) → ℝ → ℝ := fun i x ↦ g i x / g 0 x
  let h : Fin (r + 1) → ℝ → ℝ := fun i x ↦ deriv (gTilde i.succ) x
  have hscale : collocationMatrix g t =
      collocationMatrix gTilde t * diagonal (fun c ↦ g 0 (t c)) := by
    ext i c
    simp [Matrix.mul_diagonal, gTilde, div_mul_cancel₀ _ (hg0 (t c) (ht_mem c))]
  let V : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := Matrix.of fun u v ↦
    if u = v then 1 else if u.val + 1 = v.val then -1 else 0
  have hV_tri : V.IsUpperTriangular := fun u v huv ↦ by
    have huv1 : u ≠ v := huv.ne'
    have huv2 : u.val + 1 ≠ v.val := by have : v.val < u.val := huv; omega
    simp [V, huv1, huv2]
  have hV_det : V.det = 1 := by
    rw [det_of_isUpperTriangular hV_tri]
    simp [V]
  let A : Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ := collocationMatrix gTilde t * V
  have hA_col0 : A 0 0 = 1 := by
    dsimp only [A]
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [V, gTilde, div_self (hg0 (t 0) (ht_mem 0))]
    · intro u _ hu0; simp [V, hu0]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  have hA_succ : ∀ (i : Fin (r + 2)) (c : Fin (r + 1)),
      A i c.succ = gTilde i (t c.succ) - gTilde i (t c.castSucc) := fun i c ↦ by
    dsimp only [A]
    rw [Matrix.mul_apply]
    have hne : c.castSucc ≠ c.succ := (Fin.castSucc_lt_succ (i := c)).ne
    rw [Finset.sum_eq_add c.castSucc c.succ hne]
    · have hval : (c.castSucc : Fin (r + 2)).val + 1 = c.succ.val := rfl
      simp only [collocationMatrix_apply, V, Matrix.of_apply, hne, ↓reduceIte, hval]; ring
    · rintro u _ ⟨hu1, hu2⟩
      simp [V, hu2, show u.val ≠ c.val from fun hEq ↦ hu1 (Fin.ext hEq)]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  have hA_row0_succ : ∀ c : Fin (r + 1), A 0 c.succ = 0 := fun c ↦ by
    rw [hA_succ 0 c]
    simp [gTilde, div_self (hg0 _ (ht_mem c.succ)), div_self (hg0 _ (ht_mem c.castSucc))]
  have hdet_gT : (collocationMatrix gTilde t).det =
      (Matrix.of fun (i c : Fin (r + 1)) ↦
        gTilde i.succ (t c.succ) - gTilde i.succ (t c.castSucc)).det := by
    calc (collocationMatrix gTilde t).det
        = (collocationMatrix gTilde t).det * V.det := by rw [hV_det, mul_one]
      _ = A.det := (det_mul _ _).symm
      _ = _ := by
        rw [det_succ_row_zero, Fin.sum_univ_succ]
        have htail : ∑ c : Fin (r + 1), (-1 : ℝ) ^ (c.succ : ℕ) * A 0 c.succ *
            (A.submatrix Fin.succ c.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun c _ ↦ by rw [hA_row0_succ c]; ring
        rw [htail, add_zero, hA_col0]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        congr 1
        ext i c
        exact hA_succ i.succ c
  have hftc : ∀ (i c : Fin (r + 1)),
      gTilde i.succ (t c.succ) - gTilde i.succ (t c.castSucc) =
        ∫ x in t c.castSucc..t c.succ, h i x := fun i c ↦ by
    have hlt : t c.castSucc < t c.succ := ht Fin.castSucc_lt_succ
    have hsub_Ioo : Set.uIcc (t c.castSucc) (t c.succ) ⊆ Set.Ioo a b := by
      rw [Set.uIcc_of_le hlt.le]
      intro x hx
      exact ⟨lt_of_lt_of_le (ht_mem c.castSucc).1 hx.1, lt_of_le_of_lt hx.2 (ht_mem c.succ).2⟩
    have hdiff : ∀ x ∈ Set.uIcc (t c.castSucc) (t c.succ), DifferentiableAt ℝ (gTilde i.succ) x :=
      fun x hx ↦ by
        have hx' := hsub_Ioo hx
        have hmem := Ioo_mem_nhds hx'.1 hx'.2
        have hcd : ContDiffAt ℝ (r + 1 : ℕ) (gTilde i.succ) x :=
          ((hg i.succ x hx').contDiffAt hmem).div ((hg 0 x hx').contDiffAt hmem) (hg0 x hx')
        exact hcd.differentiableAt (by simp)
    have hcont : ContinuousOn (h i) (Set.uIcc (t c.castSucc) (t c.succ)) :=
      ((contDiffOn_deriv_div_Ioo hg hg0 i).continuousOn).mono hsub_Ioo
    exact (intervalIntegral.integral_deriv_eq_sub' (gTilde i.succ) rfl hdiff hcont).symm
  rw [hscale, det_mul, det_diagonal, mul_comm, hdet_gT]
  congr 2
  ext i c
  exact hftc i c

private lemma det_updateCol_intervalIntegral {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (c₀ : Fin p) {α β : ℝ} (φ : Fin p → ℝ → ℝ)
    (hφ : ∀ i, ContinuousOn (φ i) (Set.uIcc α β)) :
    (Matrix.of fun i c ↦ if c = c₀ then ∫ x in α..β, φ i x else M i c).det =
      ∫ x in α..β, (Matrix.of fun i c ↦ if c = c₀ then φ i x else M i c).det := by
  rcases p with _ | q
  · exact c₀.elim0
  · let N : ℝ → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      fun x ↦ Matrix.of fun i c ↦ if c = c₀ then φ i x else M i c
    let Nint : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      Matrix.of fun i c ↦ if c = c₀ then ∫ x in α..β, φ i x else M i c
    change Nint.det = ∫ x in α..β, (N x).det
    have hsub_int : ∀ i : Fin (q + 1),
        Nint.submatrix i.succAbove c₀.succAbove = M.submatrix i.succAbove c₀.succAbove :=
      fun i ↦ by ext a b; simp [Nint, Fin.succAbove_ne c₀ b]
    have hsub_x : ∀ (x : ℝ) (i : Fin (q + 1)),
        (N x).submatrix i.succAbove c₀.succAbove = M.submatrix i.succAbove c₀.succAbove :=
      fun x i ↦ by ext a b; simp [N, Fin.succAbove_ne c₀ b]
    let C : Fin (q + 1) → ℝ :=
      fun i ↦ (-1 : ℝ) ^ (i.val + c₀.val) * (M.submatrix i.succAbove c₀.succAbove).det
    have hNint : Nint.det = ∑ i : Fin (q + 1), C i * ∫ x in α..β, φ i x := by
      rw [det_succ_column Nint c₀]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub_int i]; simp only [Nint, Matrix.of_apply, ↓reduceIte, C]; ring
    have hNx : ∀ x, (N x).det = ∑ i : Fin (q + 1), C i * φ i x := fun x ↦ by
      rw [det_succ_column (N x) c₀]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsub_x x i]; simp only [N, Matrix.of_apply, ↓reduceIte, C]; ring
    simp_rw [hNint, hNx]; rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_const_mul _ _).symm
    · exact fun i _ ↦ (continuousOn_const.mul (hφ i)).intervalIntegrable

private noncomputable def affineContractSeq (α β y : ℝ) (k : ℕ) : ℝ :=
  (1 - 1 / (k + 2 : ℝ)) * y + (1 / (k + 2 : ℝ)) * ((α + β) / 2)

private lemma affineContractSeq_mem_Ioo {α β y : ℝ} (hab : α < β) (hy : y ∈ Set.Icc α β) (k : ℕ) :
    affineContractSeq α β y k ∈ Set.Ioo α β := by
  dsimp [affineContractSeq]
  have hpos : 0 < 1 / (k + 2 : ℝ) := by positivity
  have hlt1 : 1 / (k + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  constructor <;> nlinarith [hy.1, hy.2]

private lemma tendsto_affineContractSeq (α β y : ℝ) :
    Tendsto (affineContractSeq α β y) atTop (𝓝 y) := by
  have htend_η : Tendsto (fun k : ℕ ↦ 1 / (k + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  change Tendsto (fun k ↦ affineContractSeq α β y k) atTop (𝓝 y)
  simpa [affineContractSeq] using
    (((tendsto_const_nhds (x := (1 : ℝ))).sub htend_η).mul (tendsto_const_nhds (x := y))).add
      (htend_η.mul (tendsto_const_nhds (x := (α + β) / 2)))

private lemma nonneg_Icc_of_nonneg_Ioo {α β : ℝ} (hab : α < β) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc α β)) (hnn : ∀ x ∈ Set.Ioo α β, 0 ≤ F x) :
    ∀ y ∈ Set.Icc α β, 0 ≤ F y := fun y hy ↦
  ge_of_tendsto'
    ((hF y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_affineContractSeq α β y)
      (Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (affineContractSeq_mem_Ioo hab hy k))))
    fun k ↦ hnn _ (affineContractSeq_mem_Ioo hab hy k)

private lemma intervalIntegral_pos_of_pos_Ioo {α β : ℝ} (hab : α < β) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc α β)) (hpos : ∀ x ∈ Set.Ioo α β, 0 < F x) :
    0 < ∫ x in α..β, F x := by
  have hIcc := nonneg_Icc_of_nonneg_Ioo hab hF fun x hx ↦ (hpos x hx).le
  have hm : (α + β) / 2 ∈ Set.Ioo α β := ⟨by linarith, by linarith⟩
  exact intervalIntegral.integral_pos hab hF (fun x hx ↦ hIcc x (Set.Ioc_subset_Icc_self hx))
    ⟨(α + β) / 2, Set.Ioo_subset_Icc_self hm, hpos _ hm⟩

private lemma intervalIntegral_nonneg_of_nonneg_Ioo {α β : ℝ} (hab : α < β) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc α β)) (hnn : ∀ x ∈ Set.Ioo α β, 0 ≤ F x) :
    0 ≤ ∫ x in α..β, F x :=
  intervalIntegral.integral_nonneg hab.le (nonneg_Icc_of_nonneg_Ioo hab hF hnn)

private noncomputable def hybridCollocMatrix {p : ℕ} (k : ℕ) (h : Fin p → ℝ → ℝ)
    (u v s : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i c ↦ if c.val < k then ∫ x in u c..v c, h i x else h i (s c)

private lemma hybridCollocMatrix_step_eq {p k : ℕ} (hk : k + 1 ≤ p) (h : Fin p → ℝ → ℝ)
    (u v s : Fin p → ℝ) (huv : ∀ c, u c < v c)
    (hcont : ∀ i c, ContinuousOn (h i) (Set.Icc (u c) (v c))) :
    (hybridCollocMatrix (k + 1) h u v s).det =
      ∫ x in u ⟨k, hk⟩..v ⟨k, hk⟩,
        (hybridCollocMatrix k h u v (Function.update s ⟨k, hk⟩ x)).det := by
  let c₀ : Fin p := ⟨k, hk⟩
  have h1 : hybridCollocMatrix (k + 1) h u v s =
      Matrix.of fun i c ↦
        if c = c₀ then ∫ x in u c₀..v c₀, h i x else hybridCollocMatrix k h u v s i c := by
    ext i c; simp only [hybridCollocMatrix, Matrix.of_apply]
    by_cases hc : c = c₀
    · subst hc; simp [c₀]
    · have hne : c.val ≠ k := Fin.val_injective.ne hc
      simp [hc, show c.val < k + 1 ↔ c.val < k by omega]
  have h2 : ∀ x, (Matrix.of fun i c ↦
        if c = c₀ then h i x else hybridCollocMatrix k h u v s i c) =
      hybridCollocMatrix k h u v (Function.update s c₀ x) := fun x ↦ by
    ext i c; simp only [hybridCollocMatrix, Matrix.of_apply]
    by_cases hc : c = c₀
    · subst hc; simp [c₀]
    · simp [hc]
  have hcont_uIcc : ∀ i, ContinuousOn (h i) (Set.uIcc (u c₀) (v c₀)) := fun i ↦ by
    rw [Set.uIcc_of_le (huv c₀).le]; exact hcont i c₀
  rw [h1, det_updateCol_intervalIntegral _ c₀ h hcont_uIcc]
  exact intervalIntegral.integral_congr fun x _ ↦ by rw [h2 x]

private lemma continuousOn_det_hybridCollocMatrix_update {p k : ℕ} (hk : k + 1 ≤ p)
    (h : Fin p → ℝ → ℝ) (u v s : Fin p → ℝ)
    (hcont : ∀ i c, ContinuousOn (h i) (Set.Icc (u c) (v c))) :
    ContinuousOn
      (fun x ↦ (hybridCollocMatrix k h u v (Function.update s ⟨k, hk⟩ x)).det)
      (Set.Icc (u ⟨k, hk⟩) (v ⟨k, hk⟩)) := by
  let c₀ : Fin p := ⟨k, hk⟩
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin p) (Fin p) ℝ → ℝ) :=
    continuous_id.matrix_det
  refine hdet_cont.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun c ↦ ?_)
  by_cases hc : c = c₀
  · subst hc
    have hEq : (fun x ↦ hybridCollocMatrix k h u v (Function.update s c₀ x) i c₀) = h i := by
      ext x; simp [hybridCollocMatrix, c₀]
    rw [hEq]; exact hcont i c₀
  · have hEq : (fun x ↦ hybridCollocMatrix k h u v (Function.update s c₀ x) i c) =
        fun _ ↦ hybridCollocMatrix k h u v s i c := by
      ext x; simp [hybridCollocMatrix, hc]
    rw [hEq]; exact continuousOn_const

private lemma mul_det_integral_prop_of_collocation {p : ℕ} (P : ℝ → Prop)
    (hP_int : ∀ {α β : ℝ} {F : ℝ → ℝ}, α < β → ContinuousOn F (Set.Icc α β) →
      (∀ x ∈ Set.Ioo α β, P (F x)) → P (∫ x in α..β, F x))
    (h : Fin p → ℝ → ℝ) (u v : Fin p → ℝ) (huv : ∀ c, u c < v c)
    (hcont : ∀ i c, ContinuousOn (h i) (Set.Icc (u c) (v c))) (ε : ℝ)
    (hP_colloc : ∀ s : Fin p → ℝ, (∀ c, s c ∈ Set.Ioo (u c) (v c)) →
      P (ε * (collocationMatrix h s).det)) :
    P (ε * (Matrix.of fun i c ↦ ∫ x in u c..v c, h i x).det) := by
  have hind : ∀ (k : ℕ) (hk : k ≤ p) (s : Fin p → ℝ),
      (∀ c : Fin p, k ≤ c.val → s c ∈ Set.Ioo (u c) (v c)) →
      P (ε * (hybridCollocMatrix k h u v s).det) := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      have h0 : hybridCollocMatrix 0 h u v s = collocationMatrix h s := by
        ext i c; simp [hybridCollocMatrix]
      rw [h0]
      exact hP_colloc s fun c ↦ hs c (Nat.zero_le _)
    | succ k ih =>
      intro hk s hs
      rw [hybridCollocMatrix_step_eq hk h u v s huv hcont, ← intervalIntegral.integral_const_mul]
      refine hP_int (huv ⟨k, hk⟩)
        (continuousOn_const.mul (continuousOn_det_hybridCollocMatrix_update hk h u v s hcont))
        fun x hx ↦ ih (Nat.le_of_succ_le hk) (Function.update s ⟨k, hk⟩ x) fun c hc ↦ ?_
      by_cases hck : c = ⟨k, hk⟩
      · subst hck; simpa using hx
      · have hne : c.val ≠ k := Fin.val_injective.ne hck
        simpa [hck] using hs c (by omega)
  have hp := hind p le_rfl u (fun c hc ↦ absurd hc (not_le_of_gt c.isLt))
  have hfull : hybridCollocMatrix p h u v u = Matrix.of fun i c ↦ ∫ x in u c..v c, h i x := by
    ext i c; simp [hybridCollocMatrix]
  rwa [hfull] at hp

end QuotientAndBezoutCauchy

/-! ### 3. Square Wronskian-to-collocation induction -/

section SquareInduction

private lemma strictMono_and_mem_Ioo_of_interlaced {a b : ℝ} {r : ℕ} {t : Fin (r + 2) → ℝ}
    (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) {s : Fin (r + 1) → ℝ}
    (hs : ∀ c, s c ∈ Set.Ioo (t c.castSucc) (t c.succ)) :
    StrictMono s ∧ ∀ c, s c ∈ Set.Ioo a b := by
  refine ⟨fun c₁ c₂ hc ↦ ?_, fun c ↦ ?_⟩
  · have hle : c₁.succ ≤ c₂.castSucc := by change c₁.val + 1 ≤ c₂.val; exact hc
    exact lt_of_lt_of_le (hs c₁).2 (le_trans (ht.monotone hle) (hs c₂).1.le)
  · exact ⟨lt_trans (ht_mem c.castSucc).1 (hs c).1, lt_trans (hs c).2 (ht_mem c.succ).2⟩

private lemma square_wronskian_quotient_prefix {a b : ℝ} {r p : ℕ} (hp : p ≤ r + 1)
    {g : Fin (r + 2) → ℝ → ℝ} (hg : ∀ j, ContDiffOn ℝ (r + 1 : ℕ) (g j) (Set.Ioo a b))
    (hg0 : ∀ x ∈ Set.Ioo a b, g 0 x ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ((wronskianRect (p + 1) g x).submatrix (Fin.castLE (Nat.succ_le_succ hp)) id).det =
      (g 0 x) ^ (p + 1) *
        ((wronskianRect p (fun i : Fin (r + 1) ↦ deriv (fun y ↦ g i.succ y / g 0 y)) x).submatrix
          (Fin.castLE hp) id).det := by
  rw [wronskianRect_submatrix_left, wronskianRect_submatrix_left]
  have hmem := Ioo_mem_nhds hx.1 hx.2
  have hcd : ∀ i : Fin (p + 1),
      ContDiffAt ℝ (p : ℕ) ((g ∘ Fin.castLE (Nat.succ_le_succ hp)) i) x := fun i ↦
    ((hg _ x hx).contDiffAt hmem).of_le (Nat.cast_le.mpr hp)
  exact det_wronskianRect_eq_pow_mul_det_deriv_div
    (g ∘ Fin.castLE (Nat.succ_le_succ hp)) hcd (hg0 x hx)

private lemma square_collocation_prop_of_wronskian {a b : ℝ} (P : ℝ → Prop)
    (hP_mul : ∀ {c x : ℝ}, 0 < c → P x → P (c * x))
    (hP_cancel : ∀ {c x : ℝ}, 0 < c → P (c * x) → P x)
    (hP_int : ∀ {α β : ℝ} {F : ℝ → ℝ}, α < β → ContinuousOn F (Set.Icc α β) →
      (∀ x ∈ Set.Ioo α β, P (F x)) → P (∫ x in α..β, F x)) :
    ∀ (m₀ : ℕ) (g : Fin (m₀ + 1) → ℝ → ℝ),
      (∀ j, ContDiffOn ℝ (m₀ : ℕ) (g j) (Set.Ioo a b)) →
      (∀ (s : ℕ), 1 ≤ s → (hs : s < m₀ + 1) →
        (∀ x ∈ Set.Ioo a b, 0 < ((wronskianRect s g x).submatrix (Fin.castLE hs.le) id).det) ∨
        (∀ x ∈ Set.Ioo a b, ((wronskianRect s g x).submatrix (Fin.castLE hs.le) id).det < 0)) →
      ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) →
      (∀ x ∈ Set.Ioo a b, P (ε * (wronskianRect (m₀ + 1) g x).det)) →
      ∀ {t : Fin (m₀ + 1) → ℝ}, StrictMono t → (∀ c, t c ∈ Set.Ioo a b) →
      P (ε * (collocationMatrix g t).det)
  | 0, g, _, _, ε, _, htop, t, _, ht_mem => by
    have hdet1 : (collocationMatrix g t).det = g 0 (t 0) := by rw [det_fin_one]; rfl
    have hdet2 : (wronskianRect 1 g (t 0)).det = g 0 (t 0) := by rw [det_fin_one]; simp
    rw [hdet1, ← hdet2]
    exact htop (t 0) (ht_mem 0)
  | r + 1, g, hg, hlow, ε, hε, htop, t, ht, ht_mem => by
    have hg0_sign : (∀ x ∈ Set.Ioo a b, 0 < g 0 x) ∨ (∀ x ∈ Set.Ioo a b, g 0 x < 0) := by
      have h1 := hlow 1 le_rfl (by omega : 1 < r + 2)
      simpa [det_fin_one] using h1
    obtain ⟨ε₁, hε₁, hg0_pos⟩ :
        ∃ ε₁ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ ∀ x ∈ Set.Ioo a b, 0 < ε₁ * g 0 x := by
      rcases hg0_sign with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun x hx ↦ by simpa using hpos x hx⟩
      · exact ⟨-1, Or.inr rfl, fun x hx ↦ by simpa using neg_pos.mpr (hneg x hx)⟩
    have hg0_ne : ∀ x ∈ Set.Ioo a b, g 0 x ≠ 0 := fun x hx hz ↦ by
      have := hg0_pos x hx; simp [hz] at this
    have hε₁_sq : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
    let h : Fin (r + 1) → ℝ → ℝ := fun i x ↦ deriv (fun y ↦ g i.succ y / g 0 y) x
    have hh_cd : ∀ i, ContDiffOn ℝ (r : ℕ) (h i) (Set.Ioo a b) :=
      contDiffOn_deriv_div_Ioo hg hg0_ne
    have hh_low : ∀ (s : ℕ), 1 ≤ s → (hs : s < r + 1) →
        (∀ x ∈ Set.Ioo a b, 0 < ((wronskianRect s h x).submatrix (Fin.castLE hs.le) id).det) ∨
        (∀ x ∈ Set.Ioo a b, ((wronskianRect s h x).submatrix (Fin.castLE hs.le) id).det < 0) := by
      intro s hs1 hs
      have hs' : s + 1 < r + 2 := Nat.succ_lt_succ hs
      have hpow_or : ε₁ ^ (s + 1) = 1 ∨ ε₁ ^ (s + 1) = -1 := by
        rcases hε₁ with rfl | rfl
        · exact Or.inl (one_pow _)
        · exact neg_one_pow_eq_or ℝ (s + 1)
      have hfac : ∀ x ∈ Set.Ioo a b,
          0 < ε₁ ^ (s + 1) * (g 0 x) ^ (s + 1) := fun x hx ↦ by
        rw [← mul_pow]
        exact pow_pos (hg0_pos x hx) (s + 1)
      rcases hlow (s + 1) (by omega) hs' with hWpos | hWneg <;>
        rcases hpow_or with hpow1 | hpow_neg
      · refine Or.inl fun x hx ↦ ?_
        have hgx := hfac x hx; rw [hpow1, one_mul] at hgx
        exact pos_of_mul_pos_right
          (square_wronskian_quotient_prefix hs.le hg hg0_ne hx ▸ hWpos x hx) hgx.le
      · refine Or.inr fun x hx ↦ ?_
        have hgx := hfac x hx; rw [hpow_neg, neg_one_mul, neg_pos] at hgx
        have := square_wronskian_quotient_prefix hs.le hg hg0_ne hx ▸ hWpos x hx; nlinarith
      · refine Or.inr fun x hx ↦ ?_
        have hgx := hfac x hx; rw [hpow1, one_mul] at hgx
        have := square_wronskian_quotient_prefix hs.le hg hg0_ne hx ▸ hWneg x hx; nlinarith
      · refine Or.inl fun x hx ↦ ?_
        have hgx := hfac x hx; rw [hpow_neg, neg_one_mul, neg_pos] at hgx
        have := square_wronskian_quotient_prefix hs.le hg hg0_ne hx ▸ hWneg x hx; nlinarith
    let ε' : ℝ := ε₁ ^ (r + 2) * ε
    have hε' : ε' = 1 ∨ ε' = -1 := by
      rcases hε₁ with rfl | rfl <;> rcases hε with rfl | rfl
      · exact Or.inl (by simp [ε'])
      · exact Or.inr (by simp [ε'])
      · rcases neg_one_pow_eq_or ℝ (r + 2) with hp | hp <;>
          [exact Or.inl (by simp [ε', hp]); exact Or.inr (by simp [ε', hp])]
      · rcases neg_one_pow_eq_or ℝ (r + 2) with hp | hp <;>
          [exact Or.inr (by simp [ε', hp]); exact Or.inl (by simp [ε', hp])]
    have hε₁_pow_sq : (ε₁ ^ (r + 2)) * (ε₁ ^ (r + 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, hε₁_sq, one_pow]
    have hmul_split (A B : ℝ) : ε * (A * B) = (ε₁ ^ (r + 2) * A) * (ε' * B) := by
      dsimp [ε']
      calc ε * (A * B) = ((ε₁ ^ (r + 2)) * (ε₁ ^ (r + 2))) * (ε * (A * B)) := by
            rw [hε₁_pow_sq, one_mul]
        _ = (ε₁ ^ (r + 2) * A) * (ε₁ ^ (r + 2) * ε * B) := by ring
    have hh_top : ∀ x ∈ Set.Ioo a b, P (ε' * (wronskianRect (r + 1) h x).det) := fun x hx ↦ by
      have hid := square_wronskian_quotient_prefix (le_rfl : r + 1 ≤ r + 1) hg hg0_ne hx
      simp only [Fin.castLE_rfl, submatrix_id_id] at hid
      have htx := htop x hx; rw [hid, hmul_split] at htx
      exact hP_cancel (by rw [← mul_pow]; exact pow_pos (hg0_pos x hx) (r + 2)) htx
    rw [det_collocationMatrix_eq_prod_mul_det_integral_deriv_div g hg hg0_ne ht ht_mem, hmul_split]
    have hprod_pos : 0 < ε₁ ^ (r + 2) * ∏ c : Fin (r + 2), g 0 (t c) := by
      rw [show ε₁ ^ (r + 2) * ∏ c : Fin (r + 2), g 0 (t c) = ∏ c : Fin (r + 2), (ε₁ * g 0 (t c)) by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      exact Finset.prod_pos fun c _ ↦ hg0_pos (t c) (ht_mem c)
    have hcont_sub : ∀ (i c : Fin (r + 1)),
        ContinuousOn (h i) (Set.Icc (t c.castSucc) (t c.succ)) := fun i c ↦
      (hh_cd i).continuousOn.mono fun x hx ↦
        ⟨lt_of_lt_of_le (ht_mem c.castSucc).1 hx.1, lt_of_le_of_lt hx.2 (ht_mem c.succ).2⟩
    refine hP_mul hprod_pos (mul_det_integral_prop_of_collocation P hP_int h
      (fun c ↦ t c.castSucc) (fun c ↦ t c.succ) (fun c ↦ ht Fin.castSucc_lt_succ) hcont_sub ε'
      fun s hs ↦ ?_)
    obtain ⟨hs_mono, hs_mem⟩ := strictMono_and_mem_Ioo_of_interlaced ht ht_mem hs
    exact square_collocation_prop_of_wronskian P hP_mul hP_cancel hP_int r h hh_cd hh_low
      ε' hε' hh_top hs_mono hs_mem

end SquareInduction

/-! ### 4. Main Wronskian criteria for rectangular collocation sign consistency -/

section MainTheorem

private lemma wronskianRect_contiguous_low_at {a b : ℝ} {n m q : ℕ} (hqm : q ≤ m)
    (f : Fin n → ℝ → ℝ)
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    {x : ℝ} (hx : x ∈ Set.Ioo a b) (k : ℕ) (hk1 : 1 ≤ k) (hkq : k < q) :
    (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
      0 < ((wronskianRect q f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ q)).det) ∨
    (∀ ⦃i₀ : ℕ⦄ (hi : i₀ + k ≤ n),
      ((wronskianRect q f x).contiguousSubmatrix k hi (by omega : 0 + k ≤ q)).det < 0) := by
  rcases hlow k hk1 (lt_of_lt_of_le hkq hqm) with hpos | hneg
  · exact Or.inl fun i₀ hi ↦ by
      rw [contiguousSubmatrix_wronskianRect_eq f x hi _ (Nat.zero_add k).le]; exact hpos x hx hi
  · exact Or.inr fun i₀ hi ↦ by
      rw [contiguousSubmatrix_wronskianRect_eq f x hi _ (Nat.zero_add k).le]; exact hneg x hx hi

private lemma leading_wronskian_signs_of_contiguous {a b : ℝ} {n m : ℕ} (f : Fin n → ℝ → ℝ)
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (γ : Fin m ↪o Fin n) :
    ∀ (s : ℕ), 1 ≤ s → (hs : s < m) →
      (∀ x ∈ Set.Ioo a b,
        0 < ((wronskianRect s (f ∘ γ) x).submatrix (Fin.castLE hs.le) id).det) ∨
      (∀ x ∈ Set.Ioo a b,
        ((wronskianRect s (f ∘ γ) x).submatrix (Fin.castLE hs.le) id).det < 0) := by
  intro s hs1 hsm
  let α : Fin s ↪o Fin n := (Fin.castLEOrderEmb hsm.le).trans γ
  have hsub_eq : ∀ x,
      (wronskianRect s (f ∘ γ) x).submatrix (Fin.castLE hsm.le) id =
        (wronskianRect s f x).submatrix α id := fun _ ↦ rfl
  rcases hlow s hs1 hsm with hpos | hneg
  · refine Or.inl fun x hx ↦ ?_
    rw [hsub_eq x]
    simpa using mul_det_submatrix_pos_of_leading_contiguous (wronskianRect s f x) 1 (Or.inl rfl)
      (wronskianRect_contiguous_low_at hsm.le f hlow hx)
      (fun i₀ hi ↦ by simpa using hpos x hx hi) α
  · refine Or.inr fun x hx ↦ ?_
    rw [hsub_eq x]
    simpa using mul_det_submatrix_pos_of_leading_contiguous (wronskianRect s f x) (-1)
      (Or.inr rfl) (wronskianRect_contiguous_low_at hsm.le f hlow hx)
      (fun i₀ hi ↦ by simpa using neg_pos.mpr (hneg x hx hi)) α

private lemma orderEmbedding_fin_self_eq' {k : ℕ} (f g : Fin k ↪o Fin k) : f = g :=
  (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).trans
    (Finset.orderEmbOfFin_unique' (Finset.card_fin k) fun _ ↦ Finset.mem_univ _).symm

/-- **Signed Wronskian criterion for strict positivity of collocation minors**: if `1 ≤ m`,
`f : Fin n → ℝ → ℝ` is `C^{m - 1}` on `Set.Ioo a b`, every lower contiguous Wronskian minor of
order `1 ≤ s < m` has a fixed strict sign on `Set.Ioo a b`, and every contiguous `m × m` Wronskian
minor satisfies `0 < ε * det` on `Set.Ioo a b` (`ε ∈ {1, -1}`), then every `m × m` minor of
`collocationMatrix f t` satisfies `0 < ε * det` whenever `a < t_0 < ... < t_{m-1} < b`. -/
theorem mul_det_collocationMatrix_pos_of_wronskian {a b : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop : ∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      0 < ε * ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det)
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b)
    (γ : Fin m ↪o Fin n) :
    0 < ε * ((collocationMatrix f t).submatrix γ id).det := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have htop_γ : ∀ x ∈ Set.Ioo a b, 0 < ε * (wronskianRect (m₀ + 1) (f ∘ γ) x).det := fun x hx ↦ by
    rw [← wronskianRect_submatrix_left]
    exact mul_det_submatrix_pos_of_leading_contiguous (wronskianRect (m₀ + 1) f x) ε hε
      (wronskianRect_contiguous_low_at le_rfl f hlow hx) (fun i₀ hi ↦ htop x hx hi) γ
  rw [collocationMatrix_submatrix_left]
  exact square_collocation_prop_of_wronskian (0 < ·) mul_pos
    (fun hc h ↦ pos_of_mul_pos_right h hc.le)
    (fun hab hF hpos ↦ intervalIntegral_pos_of_pos_Ioo hab hF hpos)
    m₀ (f ∘ γ) (fun i ↦ hf (γ i)) (leading_wronskian_signs_of_contiguous f hlow γ) ε hε htop_γ
    ht ht_mem

/-- **Wronskian criterion for strict collocation sign consistency (`SSC_m`)**: if `1 ≤ m ≤ n`,
`f : Fin n → ℝ → ℝ` is `C^{m - 1}` on `Set.Ioo a b`, and for each `1 ≤ s ≤ m` all contiguous
`s × s` Wronskian minors share a fixed strict sign across `Set.Ioo a b`, then
`(collocationMatrix f t).IsStrictlySignConsistent m` for every strictly increasing `t` in
`Set.Ioo a b`. -/
theorem isStrictlySignConsistent_collocationMatrix_of_wronskian {a b : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 < ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det < 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) :
    (collocationMatrix f t).IsStrictlySignConsistent m := by
  rw [isStrictlySignConsistent_fin_iff _ (le_min hmn le_rfl)]
  rcases htop with hpos | hneg
  · refine Or.inl fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_pos_of_wronskian hm hf 1 (Or.inl rfl) hlow
      (fun x hx i₀ hi ↦ by simpa using hpos x hx hi) ht ht_mem I
  · refine Or.inr fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_pos_of_wronskian hm hf (-1) (Or.inr rfl) hlow
      (fun x hx i₀ hi ↦ by simpa using neg_pos.mpr (hneg x hx hi)) ht ht_mem I

/-- **Signed Wronskian criterion for nonnegativity of collocation minors on `(a, b)`**: if `1 ≤ m`,
`f : Fin n → ℝ → ℝ` is `C^{m - 1}` on `Set.Ioo a b`, every lower contiguous Wronskian minor of
order `1 ≤ s < m` has a fixed strict sign on `Set.Ioo a b`, and every contiguous `m × m` Wronskian
minor satisfies `0 ≤ ε * det` on `Set.Ioo a b` (`ε ∈ {1, -1}`), then every `m × m` minor of
`collocationMatrix f t` satisfies `0 ≤ ε * det` on `a < t_0 < ... < t_{m-1} < b`. -/
theorem mul_det_collocationMatrix_nonneg_of_wronskian {a b : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop : ∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      0 ≤ ε * ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det)
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b)
    (γ : Fin m ↪o Fin n) :
    0 ≤ ε * ((collocationMatrix f t).submatrix γ id).det := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have htop_γ : ∀ x ∈ Set.Ioo a b, 0 ≤ ε * (wronskianRect (m₀ + 1) (f ∘ γ) x).det := fun x hx ↦ by
    rw [← wronskianRect_submatrix_left]
    exact mul_det_submatrix_nonneg_of_leading_contiguous (wronskianRect (m₀ + 1) f x) ε hε
      (wronskianRect_contiguous_low_at le_rfl f hlow hx) (fun i₀ hi ↦ htop x hx hi) γ
  rw [collocationMatrix_submatrix_left]
  exact square_collocation_prop_of_wronskian (0 ≤ ·) (fun hc h ↦ mul_nonneg hc.le h)
    (fun hc h ↦ nonneg_of_mul_nonneg_right h hc)
    (fun hab hF hnn ↦ intervalIntegral_nonneg_of_nonneg_Ioo hab hF hnn)
    m₀ (f ∘ γ) (fun i ↦ hf (γ i)) (leading_wronskian_signs_of_contiguous f hlow γ) ε hε htop_γ
    ht ht_mem

/-- **Wronskian criterion for collocation sign consistency (`SC_m`) on `(a, b)`**: if `1 ≤ m ≤ n`,
`f : Fin n → ℝ → ℝ` is `C^{m - 1}` on `Set.Ioo a b`, every lower contiguous Wronskian minor
(`1 ≤ s < m`) has a fixed strict sign on `Set.Ioo a b`, and all contiguous `m × m` Wronskian minors
are uniformly `≥ 0` (or uniformly `≤ 0`) on `Set.Ioo a b`, then
`(collocationMatrix f t).IsSignConsistent m` for every strictly increasing `t` in `Set.Ioo a b`. -/
theorem isSignConsistent_collocationMatrix_of_wronskian {a b : ℝ} {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 ≤ ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det ≤ 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo a b) :
    (collocationMatrix f t).IsSignConsistent m := by
  rw [isSignConsistent_fin_iff _ (le_min hmn le_rfl)]
  rcases htop with hpos | hneg
  · refine Or.inl fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_nonneg_of_wronskian hm hf 1 (Or.inl rfl) hlow
      (fun x hx i₀ hi ↦ by simpa using hpos x hx hi) ht ht_mem I
  · refine Or.inr fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_nonneg_of_wronskian hm hf (-1) (Or.inr rfl) hlow
      (fun x hx i₀ hi ↦ by simpa using neg_nonneg.mpr (hneg x hx hi)) ht ht_mem I

/-- **Signed Wronskian criterion for nonnegativity of collocation minors on `[a, b]`**: if `a < b`,
`1 ≤ m`, each `f j` is continuous on `Set.Icc a b` and `C^{m - 1}` on `Set.Ioo a b`, every lower
contiguous Wronskian minor (`1 ≤ s < m`) has a fixed strict sign on `Set.Ioo a b`, and every
contiguous `m × m` Wronskian minor satisfies `0 ≤ ε * det` on `Set.Ioo a b` (`ε ∈ {1, -1}`), then
`0 ≤ ε * ((collocationMatrix f t).submatrix γ id).det` for all strictly increasing `t` in
`Set.Icc a b`. -/
theorem mul_det_collocationMatrix_nonneg_of_wronskian_Icc {a b : ℝ} (hab : a < b) {n m : ℕ}
    (hm : 1 ≤ m) {f : Fin n → ℝ → ℝ} (hf_cont : ∀ j, ContinuousOn (f j) (Set.Icc a b))
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop : ∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
      0 ≤ ε * ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det)
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Icc a b)
    (γ : Fin m ↪o Fin n) :
    0 ≤ ε * ((collocationMatrix f t).submatrix γ id).det := by
  let tEta : ℕ → Fin m → ℝ := fun k c ↦ affineContractSeq a b (t c) k
  have htEta_mono : ∀ k, StrictMono (tEta k) := fun k c₁ c₂ hc ↦ by
    dsimp [tEta, affineContractSeq]
    have h1 : 0 < 1 - 1 / (k + 2 : ℝ) :=
      sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith)
    linarith [mul_lt_mul_of_pos_left (ht hc) h1]
  have htEta_mem : ∀ k c, tEta k c ∈ Set.Ioo a b := fun k c ↦
    affineContractSeq_mem_Ioo hab (ht_mem c) k
  have hseq : ∀ k, 0 ≤ ε * ((collocationMatrix f (tEta k)).submatrix γ id).det := fun k ↦
    mul_det_collocationMatrix_nonneg_of_wronskian hm hf ε hε hlow htop
      (htEta_mono k) (htEta_mem k) γ
  have htend_entry : ∀ (i c : Fin m),
      Tendsto (fun k ↦ f (γ i) (tEta k c)) atTop (𝓝 (f (γ i) (t c))) := fun i c ↦
    (hf_cont (γ i) (t c) (ht_mem c)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_affineContractSeq a b (t c))
        (Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (htEta_mem k c)))
  have htend_mat : Tendsto (fun k ↦ (collocationMatrix f (tEta k)).submatrix γ id) atTop
      (𝓝 ((collocationMatrix f t).submatrix γ id)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun c ↦ htend_entry i c
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin m) (Fin m) ℝ → ℝ) :=
    continuous_id.matrix_det
  exact ge_of_tendsto'
    (tendsto_const_nhds.mul ((hdet_cont.tendsto _).comp htend_mat)) hseq

/-- **Wronskian criterion for collocation sign consistency (`SC_m`) on `[a, b]`**: if `a < b`,
`1 ≤ m ≤ n`, each `f j` is continuous on `Set.Icc a b` and `C^{m - 1}` on `Set.Ioo a b`, every lower
contiguous Wronskian minor (`1 ≤ s < m`) has a fixed strict sign on `Set.Ioo a b`, and all
contiguous `m × m` Wronskian minors are uniformly `≥ 0` (or uniformly `≤ 0`) on `Set.Ioo a b`, then
`(collocationMatrix f t).IsSignConsistent m` for every strictly increasing `t` in `Set.Icc a b`. -/
theorem isSignConsistent_collocationMatrix_of_wronskian_Icc {a b : ℝ} (hab : a < b) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {f : Fin n → ℝ → ℝ}
    (hf_cont : ∀ j, ContinuousOn (f j) (Set.Icc a b))
    (hf : ∀ j, ContDiffOn ℝ (m - 1 : ℕ) (f j) (Set.Ioo a b))
    (hlow : ∀ s : ℕ, 1 ≤ s → s < m →
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        0 < ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + s ≤ n),
        ((wronskianRect s f x).contiguousSubmatrix s hi (Nat.zero_add s).le).det < 0))
    (htop :
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        0 ≤ ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det) ∨
      (∀ x ∈ Set.Ioo a b, ∀ ⦃i₀ : ℕ⦄ (hi : i₀ + m ≤ n),
        ((wronskianRect m f x).contiguousSubmatrix m hi (Nat.zero_add m).le).det ≤ 0))
    {t : Fin m → ℝ} (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Icc a b) :
    (collocationMatrix f t).IsSignConsistent m := by
  rw [isSignConsistent_fin_iff _ (le_min hmn le_rfl)]
  rcases htop with hpos | hneg
  · refine Or.inl fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_nonneg_of_wronskian_Icc hab hm hf_cont hf 1 (Or.inl rfl)
      hlow (fun x hx i₀ hi ↦ by simpa using hpos x hx hi) ht ht_mem I
  · refine Or.inr fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq' J (OrderIso.refl (Fin m)).toOrderEmbedding,
      rectCompoundMatrix_apply]
    simpa using mul_det_collocationMatrix_nonneg_of_wronskian_Icc hab hm hf_cont hf (-1)
      (Or.inr rfl) hlow (fun x hx i₀ hi ↦ by simpa using neg_nonneg.mpr (hneg x hx hi)) ht ht_mem I

end MainTheorem

/-! ### 5. Monomial `(1, x, x^2)` non-vacuity and open-interval sharpness witnesses -/

section Witnesses

private lemma monomial_finThree_wronskian_one_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {i₀ : ℕ} (hi : i₀ + 1 ≤ 3) :
    0 < ((wronskianRect 1 (fun (j : Fin 3) (y : ℝ) ↦ y ^ j.val) x).contiguousSubmatrix 1 hi
      (Nat.zero_add 1).le).det := by
  rw [det_fin_one, contiguousSubmatrix_apply, wronskianRect_apply]
  simpa using pow_pos hx.1 i₀

private lemma monomial_finThree_wronskian_two_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {i₀ : ℕ} (hi : i₀ + 2 ≤ 3) :
    0 < ((wronskianRect 2 (fun (j : Fin 3) (y : ℝ) ↦ y ^ j.val) x).contiguousSubmatrix 2 hi
      (Nat.zero_add 2).le).det := by
  rw [det_fin_two]
  have hi2 : i₀ < 2 := by omega
  interval_cases i₀
  · simp
  · simp only [contiguousSubmatrix_apply, wronskianRect_apply, Fin.val_zero, Fin.val_one,
      Nat.reduceAdd, iteratedDeriv_zero, iteratedDeriv_one, pow_one, deriv_id'']
    have hd2 : deriv (fun y : ℝ ↦ y ^ 2) x = 2 * x := by simp
    rw [hd2]
    nlinarith [sq_pos_of_pos hx.1]

/-- Active `Fin 3 × Fin 2` Wronskian witness on `Set.Ioo 0 1`: for the monomial system
`(1, x, x^2)`, every strictly increasing node pair `0 < t_0 < t_1 < 1` yields a strictly `2`-sign
consistent collocation matrix via `isStrictlySignConsistent_collocationMatrix_of_wronskian`. -/
theorem isStrictlySignConsistent_collocationMatrix_monomial_Ioo {t : Fin 2 → ℝ}
    (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Ioo (0 : ℝ) 1) :
    (collocationMatrix (fun (j : Fin 3) x ↦ x ^ j.val) t).IsStrictlySignConsistent 2 := by
  refine isStrictlySignConsistent_collocationMatrix_of_wronskian
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)
    (fun j ↦ (contDiff_id.pow j.val).contDiffOn)
    (fun s hs1 hs2 ↦ ?_)
    (Or.inl fun x hx i₀ hi ↦ monomial_finThree_wronskian_two_pos hx hi)
    ht ht_mem
  have hs_eq : s = 1 := by omega
  subst hs_eq
  exact Or.inl fun x hx i₀ hi ↦ monomial_finThree_wronskian_one_pos hx hi

/-- Active `Fin 3 × Fin 2` closed-simplex witness on `Set.Icc 0 1`: for `(1, x, x^2)`, every
strictly increasing node pair `0 ≤ t_0 < t_1 ≤ 1` yields a `2`-sign consistent collocation matrix
via `isSignConsistent_collocationMatrix_of_wronskian_Icc`. -/
theorem isSignConsistent_collocationMatrix_monomial_Icc {t : Fin 2 → ℝ}
    (ht : StrictMono t) (ht_mem : ∀ c, t c ∈ Set.Icc (0 : ℝ) 1) :
    (collocationMatrix (fun (j : Fin 3) x ↦ x ^ j.val) t).IsSignConsistent 2 := by
  refine isSignConsistent_collocationMatrix_of_wronskian_Icc (by norm_num : (0 : ℝ) < 1)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (fun j ↦ (continuous_pow j.val).continuousOn)
    (fun j ↦ (contDiff_id.pow j.val).contDiffOn) (fun s hs1 hs2 ↦ ?_)
    (Or.inl fun x hx i₀ hi ↦ (monomial_finThree_wronskian_two_pos hx hi).le) ht ht_mem
  obtain rfl : s = 1 := by omega
  exact Or.inl fun x hx i₀ hi ↦ monomial_finThree_wronskian_one_pos hx hi

/-- Sharpness of the open-interval requirement in the strict Wronskian criterion: although
`(1, x, x^2)` satisfies all hypotheses of `isStrictlySignConsistent_collocationMatrix_of_wronskian`
on `Set.Ioo 0 1` and `![0, 1 / 2]` is strictly increasing in `Set.Icc 0 1`, the boundary collocation
matrix `collocationMatrix (fun j x ↦ x ^ j.val) ![0, 1 / 2]` is `2`-sign consistent but **not**
strictly `2`-sign consistent because rows `{1, 2}` vanish at `0`. -/
theorem not_isStrictlySignConsistent_collocationMatrix_monomial_boundary :
    (collocationMatrix (fun (j : Fin 3) x ↦ x ^ j.val) ![0, 1 / 2]).IsSignConsistent 2 ∧
      ¬ (collocationMatrix (fun (j : Fin 3) x ↦ x ^ j.val) ![0, 1 / 2]).IsStrictlySignConsistent
          2 := by
  have ht : StrictMono (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have ht_mem : ∀ c : Fin 2, (![0, (1 / 2 : ℝ)] : Fin 2 → ℝ) c ∈ Set.Icc (0 : ℝ) 1 := fun c ↦ by
    fin_cases c <;> norm_num
  refine ⟨isSignConsistent_collocationMatrix_monomial_Icc ht ht_mem, fun hSSC ↦ ?_⟩
  rw [isStrictlySignConsistent_fin_iff _ (by decide)] at hSSC
  let I : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![1, 2] (by decide)
  let J : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
  have hz : rectCompoundMatrix 2
      (collocationMatrix (fun (j : Fin 3) x ↦ x ^ j.val) ![0, 1 / 2]) I J = 0 := by
    rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [I, J, collocationMatrix_apply]
  rcases hSSC with hpos | hneg
  · linarith [hpos I J]
  · linarith [hneg I J]

end Witnesses

end Matrix
