module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic
public import PaperLib.Analysis.ODE.PlanarStability
public import PaperLib.Dynamics.Flow.PlanarODE.BendixsonDulac

@[expose] public section

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson

/-!
# Planar Hurwitz Maps, Global Injectivity, and Bendixson-Dulac

This module formalizes:
1. Real `2 × 2` Hurwitz matrices (negative trace and positive determinant) and `2 × 2`
   `P`-matrices (positive diagonal entries and positive determinant), together with their
   eigenvalue characterization and sign-structure lemmas.
2. The planar Gale-Nikaido global injectivity theorem for differentiable maps `ℝ × ℝ → ℝ × ℝ`
   whose Jacobian is everywhere a `P`-matrix, via an elementary compactness and minimization
   argument on closed rectangles.
3. Perturbation-limit injectivity for `C¹` local diffeomorphisms, yielding global injectivity
   for everywhere-Hurwitz planar vector fields with nonpositive diagonal Jacobian entries, as
   well as the Olech-Meisters injectivity theorem when either the diagonal product or the
   off-diagonal product of Jacobian entries is everywhere nonvanishing.
4. Uniqueness of equilibria and the Bendixson-Dulac exclusion of non-constant periodic orbits
   for `C¹` planar vector fields with everywhere negative divergence (in particular, everywhere
   Hurwitz Jacobian).

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

/-! ### Section 1: 2x2 Hurwitz Matrices and P-Matrices -/

/-- A real `2 × 2` matrix is Hurwitz if its trace is strictly negative and its determinant is
strictly positive. -/
def IsHurwitz2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A.trace < 0 ∧ 0 < A.det

/-- A real `2 × 2` matrix is a `P`-matrix if both diagonal entries and its determinant are
strictly positive. -/
def IsPMatrix2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A 0 0 ∧ 0 < A 1 1 ∧ 0 < A.det

/-- A real `2 × 2` matrix is Hurwitz if and only if every complex root of its characteristic
polynomial has strictly negative real part. -/
theorem isHurwitz2_iff_charpoly_re_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHurwitz2 A ↔ ∀ μ : ℂ, (A.map Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 := by
  exact (ODE.forall_re_neg_of_charpoly_finTwo_iff A).symm

/-- Every `2 × 2` Hurwitz matrix has nonzero determinant. -/
lemma isHurwitz2_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A) :
    A.det ≠ 0 :=
  ne_of_gt hA.2

/-- If `-A` is a `2 × 2` `P`-matrix, then `A` is Hurwitz. -/
lemma isHurwitz2_of_neg_isPMatrix2 (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsPMatrix2 (-A)) :
    IsHurwitz2 A := by
  rcases hA with ⟨h00, h11, hdet⟩
  simp only [Matrix.neg_apply] at h00 h11
  simp only [Matrix.det_fin_two, Matrix.neg_apply, neg_mul_neg] at hdet
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_fin_two]
    linarith
  · rw [Matrix.det_fin_two]
    exact hdet

/-- If `A` is `2 × 2` Hurwitz with nonpositive diagonal entries, then for every `ε > 0` the
negated perturbed matrix `-(A - ε • 1)` is a `P`-matrix. -/
lemma isPMatrix2_neg_sub_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A)
    (h0 : A 0 0 ≤ 0) (h1 : A 1 1 ≤ 0) (ε : ℝ) (hε : 0 < ε) :
    IsPMatrix2 (-(A - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rcases hA with ⟨htr, hdet⟩
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linarith
  · simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    linarith
  · rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero, sub_zero]
    nlinarith

/-- A `2 × 2` `P`-matrix reverses the sign of no nonzero vector: if `v₁ (Av)₁ ≤ 0` and
`v₂ (Av)₂ ≤ 0`, then `v = (0, 0)`. -/
lemma isPMatrix2_no_sign_reversal {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsPMatrix2 A)
    (v : ℝ × ℝ) (h1 : v.1 * (A 0 0 * v.1 + A 0 1 * v.2) ≤ 0)
    (h2 : v.2 * (A 1 0 * v.1 + A 1 1 * v.2) ≤ 0) :
    v = (0, 0) := by
  rcases hA with ⟨h00, h11, hdet⟩
  rw [Matrix.det_fin_two] at hdet
  rcases v with ⟨x, y⟩
  simp only at h1 h2
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by
      by_contra hy
      have hpos : 0 < A 1 1 * y ^ 2 := mul_pos h11 (sq_pos_of_ne_zero hy)
      linarith [show y * (A 1 0 * 0 + A 1 1 * y) = A 1 1 * y ^ 2 by ring]
    simp [hy]
  · by_cases hy : y = 0
    · subst hy
      have hpos : 0 < A 0 0 * x ^ 2 := mul_pos h00 (sq_pos_of_ne_zero hx)
      linarith [show x * (A 0 0 * x + A 0 1 * 0) = A 0 0 * x ^ 2 by ring]
    · exfalso
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have h1' : A 0 0 * x ^ 2 ≤ -(A 0 1 * x * y) := by nlinarith
      have h2' : A 1 1 * y ^ 2 ≤ -(A 1 0 * x * y) := by nlinarith
      have hmul : A 0 0 * x ^ 2 * (A 1 1 * y ^ 2) ≤ -(A 0 1 * x * y) * -(A 1 0 * x * y) :=
        mul_le_mul h1' h2' (by positivity) (by nlinarith)
      have hxy : 0 < x ^ 2 * y ^ 2 := mul_pos hx2 hy2
      nlinarith [mul_pos hdet hxy]

/-- For any `2 × 2` `P`-matrix `A`, there exists a nonzero vector `v` in the nonpositive
quadrant whose image `A v` lies in the strictly negative open quadrant. -/
lemma isPMatrix2_exists_neg_dir (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsPMatrix2 A) :
    ∃ v : ℝ × ℝ, v.1 ≤ 0 ∧ v.2 ≤ 0 ∧ v ≠ (0, 0) ∧
      A 0 0 * v.1 + A 0 1 * v.2 < 0 ∧ A 1 0 * v.1 + A 1 1 * v.2 < 0 := by
  rcases hA with ⟨h00, h11, hdet⟩
  rw [Matrix.det_fin_two] at hdet
  by_cases h01 : 0 ≤ A 0 1 <;> by_cases h10 : 0 ≤ A 1 0
  · refine ⟨(-1, -1), by norm_num, by norm_num, by simp, ?_, ?_⟩ <;> linarith
  · push Not at h10
    set ε : ℝ := A 1 1 / (2 * (-A 1 0))
    have hε : 0 < ε := div_pos h11 (by linarith)
    refine ⟨(-ε, -1), by linarith, by norm_num, by simp, ?_, ?_⟩
    · nlinarith
    · have h : A 1 0 * -ε + A 1 1 * -1 = -A 1 1 / 2 := by
        dsimp [ε]
        have hne : A 1 0 ≠ 0 := ne_of_lt h10
        field_simp
        ring
      linarith
  · push Not at h01
    set ε : ℝ := A 0 0 / (2 * (-A 0 1))
    have hε : 0 < ε := div_pos h00 (by linarith)
    refine ⟨(-1, -ε), by norm_num, by linarith, by simp, ?_, ?_⟩
    · have h : A 0 0 * -1 + A 0 1 * -ε = -A 0 0 / 2 := by
        dsimp [ε]
        have hne : A 0 1 ≠ 0 := ne_of_lt h01
        field_simp
        ring
      linarith
    · nlinarith
  · push Not at h01 h10
    refine ⟨(-A 1 1 + A 0 1, -A 0 0 + A 1 0), by linarith, by linarith, ?_, ?_, ?_⟩
    · intro h
      have h1 : -A 1 1 + A 0 1 = 0 := congrArg Prod.fst h
      linarith
    · linarith
    · linarith

/-! ### Section 2: Planar Jacobian Matrix and Divergence -/

/-- The `2 × 2` Jacobian matrix of a planar map `F : ℝ × ℝ → ℝ × ℝ` at a point `p`. -/
noncomputable def planarJac (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p (1, 0),
     fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p (0, 1);
     fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p (1, 0),
     fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p (0, 1)]

/-- The divergence of a planar vector field `F : ℝ × ℝ → ℝ × ℝ` at a point `p`, defined as the
trace of its Jacobian matrix. -/
noncomputable def planarDiv (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (planarJac F p).trace

/-- The planar divergence equals the sum of the diagonal partial derivatives. -/
lemma planarDiv_eq_add (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    planarDiv F p =
      fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p (1, 0) +
      fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p (0, 1) := by
  simp [planarDiv, planarJac, Matrix.trace_fin_two]

/-- At any point where `F` is differentiable, multiplying the planar Jacobian matrix by a
vector `v` agrees with evaluating `fderiv ℝ F p v`. -/
lemma planarJac_mulVec_eq_fderiv (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) (v : ℝ × ℝ) :
    (planarJac F p 0 0 * v.1 + planarJac F p 0 1 * v.2,
     planarJac F p 1 0 * v.1 + planarJac F p 1 1 * v.2) = fderiv ℝ F p v := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hfv : fderiv ℝ F p v = v.1 • fderiv ℝ F p (1, 0) + v.2 • fderiv ℝ F p (0, 1) := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have h1 : fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F p) :=
    hF.hasFDerivAt.fst.fderiv
  have h2 : fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F p) :=
    hF.hasFDerivAt.snd.fderiv
  rw [hfv]
  ext
  · simp [planarJac, h1, mul_comm]
  · simp [planarJac, h2, mul_comm]

/-- If `F` is differentiable at `p` and its planar Jacobian has nonzero determinant, then
`fderiv ℝ F p` is a continuous linear equivalence on `ℝ × ℝ`. -/
lemma fderiv_continuousLinearEquiv_of_det_ne_zero (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) (hdet : (planarJac F p).det ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ F p := by
  set A := planarJac F p
  set d := A.det
  have hd : d = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  let invFun : ℝ × ℝ → ℝ × ℝ := fun w ↦
    ((A 1 1 * w.1 - A 0 1 * w.2) / d, (-A 1 0 * w.1 + A 0 0 * w.2) / d)
  have hinv_cont : Continuous invFun := by
    fun_prop
  have hleft : Function.LeftInverse invFun (fderiv ℝ F p) := by
    intro v
    rw [← planarJac_mulVec_eq_fderiv F p hF v]
    ext <;> dsimp [invFun] <;> field_simp [hdet] <;> rw [hd] <;> ring
  have hright : Function.RightInverse invFun (fderiv ℝ F p) := by
    intro w
    rw [← planarJac_mulVec_eq_fderiv F p hF (invFun w)]
    ext <;> dsimp [invFun] <;> field_simp [hdet] <;> rw [hd] <;> ring
  refine ⟨{
    toLinearMap := (fderiv ℝ F p).toLinearMap
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := (fderiv ℝ F p).continuous
    continuous_invFun := hinv_cont
  }, ?_⟩
  exact ContinuousLinearMap.ext fun _ ↦ rfl

/-! ### Section 3: 2D Gale-Nikaido Global Injectivity -/

/-- If `∂₁ F₁ > 0` everywhere on `ℝ × ℝ`, then `x ↦ (F (x, y)).1` is strictly increasing for
every `y : ℝ`. -/
lemma strictMono_fst_of_jac00_pos (F : ℝ × ℝ → ℝ × ℝ) (hF : Differentiable ℝ F)
    (h00 : ∀ p, 0 < planarJac F p 0 0) (y : ℝ) :
    StrictMono (fun x : ℝ ↦ (F (x, y)).1) := by
  let g : ℝ → ℝ := fun x ↦ (F (x, y)).1
  have hgd : ∀ x : ℝ, ∃ L : ℝ →L[ℝ] ℝ, 0 < L 1 ∧ HasFDerivAt g L x := by
    intro x
    have hg : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (F q).1) (x, y) :=
      differentiableAt_fst.comp (x, y) (hF (x, y))
    have hpair : HasFDerivAt (fun t : ℝ ↦ (t, y))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have hcomp := hg.hasFDerivAt.comp x hpair
    refine ⟨_, ?_, hcomp⟩
    simpa [planarJac] using h00 (x, y)
  have hinc : ∀ x : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, x < t → t < x + δ → g x < g t := by
    intro x
    obtain ⟨L, hd, hderiv⟩ := hgd x
    have ho := (hasFDerivAt_iff_isLittleO.mp hderiv).bound (half_pos hd)
    rw [Metric.eventually_nhds_iff] at ho
    obtain ⟨δ, hδ, hball⟩ := ho
    refine ⟨δ, hδ, fun t hxt htδ ↦ ?_⟩
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxt)]
      linarith
    have hb := hball hdist
    have hL : L (t - x) = (t - x) * L 1 := by
      simpa [smul_eq_mul] using L.map_smul (t - x) (1 : ℝ)
    rw [hL, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxt)] at hb
    have hle := neg_abs_le (g t - g x - (t - x) * L 1)
    nlinarith
  have hcont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hgd x).choose_spec.2.continuousAt
  intro x₁ x₂ hx
  obtain ⟨c, hcIcc, hcmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₁, Set.left_mem_Icc.mpr hx.le⟩ hcont.continuousOn
  have hcx₂ : c = x₂ := by
    by_contra hne
    have hlt : c < x₂ := lt_of_le_of_ne hcIcc.2 hne
    obtain ⟨δ, hδ, hgt⟩ := hinc c
    let t := min x₂ (c + δ / 2)
    have hct : c < t := lt_min hlt (by linarith)
    have htIcc : t ∈ Set.Icc x₁ x₂ := ⟨hcIcc.1.trans hct.le, min_le_left _ _⟩
    have htδ : t < c + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h1 : g c < g t := hgt t hct htδ
    have h2 : g t ≤ g c := hcmax htIcc
    linarith
  rw [hcx₂] at hcmax
  obtain ⟨δ, hδ, hgt⟩ := hinc x₁
  let t := min x₂ (x₁ + δ / 2)
  have hx₁t : x₁ < t := lt_min hx (by linarith)
  have htIcc : t ∈ Set.Icc x₁ x₂ := ⟨hx₁t.le, min_le_left _ _⟩
  have htδ : t < x₁ + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact lt_of_lt_of_le (hgt t hx₁t htδ) (hcmax htIcc)

/-- If `∂₂ F₂ > 0` everywhere on `ℝ × ℝ`, then `y ↦ (F (x, y)).2` is strictly increasing for
every `x : ℝ`. -/
lemma strictMono_snd_of_jac11_pos (F : ℝ × ℝ → ℝ × ℝ) (hF : Differentiable ℝ F)
    (h11 : ∀ p, 0 < planarJac F p 1 1) (x : ℝ) :
    StrictMono (fun y : ℝ ↦ (F (x, y)).2) := by
  have hg_fderiv : ∀ y : ℝ, HasFDerivAt (fun t : ℝ ↦ (F (x, t)).2)
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) (x, y)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) y := fun y ↦ by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (F q).2)
        (fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) (x, y)) (x, y) :=
      (hF (x, y)).snd.hasFDerivAt
    have h2 : HasFDerivAt (fun t : ℝ ↦ (x, t))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    exact h1.comp y h2
  have hg_cont : Continuous (fun t : ℝ ↦ (F (x, t)).2) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hg_fderiv y).continuousAt
  intro a b hab
  by_contra hle
  push Not at hle
  obtain ⟨c0, hc0_mem, hc0_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) hg_cont.continuousOn
  have ⟨c, hc_gt, hc_le, hc_min⟩ :
      ∃ c, a < c ∧ c ≤ b ∧ IsMinOn (fun t : ℝ ↦ (F (x, t)).2) (Set.Icc a b) c := by
    by_cases hca : a < c0
    · exact ⟨c0, hca, hc0_mem.2, hc0_min⟩
    · have hca_eq : c0 = a := le_antisymm (not_lt.mp hca) hc0_mem.1
      refine ⟨b, hab, le_rfl, fun t ht ↦ ?_⟩
      exact hle.trans (hca_eq ▸ hc0_min ht)
  set d : ℝ := planarJac F (x, c) 1 1
  have hd : 0 < d := h11 (x, c)
  have hL : ∀ s : ℝ,
      ((fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) (x, c)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) s = s * d := fun s ↦ by
    have hpair : ((0 : ℝ), s) = s • ((0 : ℝ), (1 : ℝ)) := by simp
    change fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) (x, c) ((0 : ℝ), s) = s * d
    rw [hpair, map_smul, smul_eq_mul]
    simp [d, planarJac]
  have ho := (hg_fderiv c).isLittleO.bound (by positivity : (0 : ℝ) < d / 2)
  rw [Metric.eventually_nhds_iff] at ho
  obtain ⟨δ, hδ_pos, hδ⟩ := ho
  set h : ℝ := min ((c - a) / 2) (δ / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have ht_mem : c - h ∈ Set.Icc a b :=
    ⟨by have : h ≤ (c - a) / 2 := min_le_left _ _; linarith, by linarith⟩
  have ht_dist : dist (c - h) c < δ := by
    rw [Real.dist_eq]
    have : h ≤ δ / 2 := min_le_right _ _
    rw [show c - h - c = -h by ring, abs_neg, abs_of_pos hh_pos]
    linarith
  have hbound := hδ ht_dist
  rw [hL (c - h - c)] at hbound
  have hmin : (F (x, c)).2 ≤ (F (x, c - h)).2 := hc_min ht_mem
  have hnorm1 : (F (x, c - h)).2 - (F (x, c)).2 - (c - h - c) * d ≤
      ‖(F (x, c - h)).2 - (F (x, c)).2 - (c - h - c) * d‖ :=
    le_abs_self _
  have hnorm2 : ‖c - h - c‖ = h := by
    rw [Real.norm_eq_abs, show c - h - c = -h by ring, abs_neg, abs_of_pos hh_pos]
  rw [hnorm2] at hbound
  have hcomb : (F (x, c - h)).2 - (F (x, c)).2 - (c - h - c) * d ≤ d / 2 * h :=
    hnorm1.trans hbound
  have hsub : (c - h - c) * d = -(h * d) := by ring
  rw [hsub] at hcomb
  nlinarith

/-- If `F (0, 0) = (0, 0)` and `planarJac F (0, 0)` is a `P`-matrix, then `(0, 0)` is isolated
in the nonpositive-value set inside the first quadrant. -/
lemma isolated_zero_of_isPMatrix2 (F : ℝ × ℝ → ℝ × ℝ)
    (hF : DifferentiableAt ℝ F (0, 0)) (hP : IsPMatrix2 (planarJac F (0, 0)))
    (h0 : F (0, 0) = (0, 0)) :
    ∃ δ > 0, ∀ z : ℝ × ℝ, 0 ≤ z.1 → 0 ≤ z.2 → z ≠ (0, 0) → ‖z‖ < δ →
      ¬ ((F z).1 ≤ 0 ∧ (F z).2 ≤ 0) := by
  let L := fderiv ℝ F (0, 0)
  let S : Set (ℝ × ℝ) := {v | 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ ‖v‖ = 1}
  let g : ℝ × ℝ → ℝ := fun v => max (L v).1 (L v).2
  have hS_compact : IsCompact S := by
    refine (isCompact_sphere (0 : ℝ × ℝ) 1).of_isClosed_subset ?_ (fun v hv => by simp [hv.2.2])
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq continuous_norm continuous_const))
  have hS_nonempty : S.Nonempty := ⟨(1, 0), by simp [S]⟩
  have hg_cont : Continuous g :=
    (continuous_fst.comp L.continuous).max (continuous_snd.comp L.continuous)
  obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_compact.exists_isMinOn hS_nonempty hg_cont.continuousOn
  have hc_pos : 0 < g v₀ := by
    by_contra hle
    push Not at hle
    have h1 : (L v₀).1 ≤ 0 := le_trans (le_max_left _ _) hle
    have h2 : (L v₀).2 ≤ 0 := le_trans (le_max_right _ _) hle
    have hmul := planarJac_mulVec_eq_fderiv F (0, 0) hF v₀
    have hv0_eq : v₀ = (0, 0) := by
      apply isPMatrix2_no_sign_reversal hP v₀
      · rw [show planarJac F (0, 0) 0 0 * v₀.1 + planarJac F (0, 0) 0 1 * v₀.2 = (L v₀).1 from
          congrArg Prod.fst hmul]
        exact mul_nonpos_of_nonneg_of_nonpos hv₀S.1 h1
      · rw [show planarJac F (0, 0) 1 0 * v₀.1 + planarJac F (0, 0) 1 1 * v₀.2 = (L v₀).2 from
          congrArg Prod.snd hmul]
        exact mul_nonpos_of_nonneg_of_nonpos hv₀S.2.1 h2
    have : ‖v₀‖ = 0 := by simp [hv0_eq]
    linarith [hv₀S.2.2]
  set c := g v₀
  have hev := (hF.hasFDerivAt.isLittleO).bound (half_pos hc_pos)
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun z hz1 hz2 hz_ne hz_norm hFz => ?_⟩
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let u : ℝ × ℝ := ‖z‖⁻¹ • z
  have huS : u ∈ S := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hz_pos.le) hz1,
      mul_nonneg (inv_nonneg.mpr hz_pos.le) hz2, ?_⟩
    simp [u, norm_smul, inv_mul_cancel₀ hz_pos.ne']
  have hgu : c ≤ g u := hv₀min huS
  have hgu_eq : g u = ‖z‖⁻¹ * g z := by
    simp only [g, u, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact (mul_max_of_nonneg _ _ (inv_nonneg.mpr hz_pos.le)).symm
  have hcz : c * ‖z‖ ≤ g z := by
    rw [hgu_eq] at hgu
    have := mul_le_mul_of_nonneg_right hgu hz_pos.le
    rwa [mul_comm (‖z‖⁻¹), inv_mul_cancel_right₀ hz_pos.ne'] at this
  have hrem : ‖F z - L z‖ ≤ c / 2 * ‖z‖ := by
    have hz_dist : dist z (0, 0) < δ := by
      change dist z 0 < δ
      rwa [dist_zero_right]
    have h1 := hbound hz_dist
    change ‖F z - F (0, 0) - L (z - 0)‖ ≤ c / 2 * ‖z - 0‖ at h1
    have h0' : F (0, 0) = 0 := h0
    simpa [h0'] using h1
  have hL1 : (L z).1 ≤ ‖F z - L z‖ := by
    have h1 : (L z).1 ≤ |(F z - L z).1| := by
      have : (L z).1 ≤ -((F z - L z).1) := by simp [hFz.1]
      exact le_trans this (neg_le_abs _)
    exact le_trans h1 (norm_fst_le (F z - L z))
  have hL2 : (L z).2 ≤ ‖F z - L z‖ := by
    have h2 : (L z).2 ≤ |(F z - L z).2| := by
      have : (L z).2 ≤ -((F z - L z).2) := by simp [hFz.2]
      exact le_trans this (neg_le_abs _)
    exact le_trans h2 (norm_snd_le (F z - L z))
  have hgz_le : g z ≤ c / 2 * ‖z‖ := le_trans (max_le hL1 hL2) hrem
  nlinarith

/-- On `[0, a] × [0, b]`, no nonzero point where `F ≤ 0` componentwise can minimize `x + y`
when `F (0, 0) = (0, 0)` and `planarJac F` is everywhere a `P`-matrix. -/
lemma not_isMinOn_sum_of_isPMatrix2 (F : ℝ × ℝ → ℝ × ℝ) (hF : Differentiable ℝ F)
    (hP : ∀ p, IsPMatrix2 (planarJac F p)) (h0 : F (0, 0) = (0, 0))
    (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (z : ℝ × ℝ)
    (hz : z ∈ {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ a ∧ 0 ≤ w.2 ∧ w.2 ≤ b ∧
      (F w).1 ≤ 0 ∧ (F w).2 ≤ 0 ∧ w ≠ (0, 0)}) :
    ¬ IsMinOn (fun w : ℝ × ℝ ↦ w.1 + w.2)
      {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ a ∧ 0 ≤ w.2 ∧ w.2 ≤ b ∧
        (F w).1 ≤ 0 ∧ (F w).2 ≤ 0 ∧ w ≠ (0, 0)} z := by
  intro hmin
  rcases hz with ⟨hz1_nonneg, hz1_le, hz2_nonneg, hz2_le, hFz1, hFz2, hz_ne⟩
  have hz1_pos : 0 < z.1 := by
    by_contra h
    have hz1_eq : z.1 = 0 := le_antisymm (not_lt.mp h) hz1_nonneg
    have hz2_pos : 0 < z.2 := by
      rcases lt_or_eq_of_le hz2_nonneg with h2 | h2
      · exact h2
      · exact absurd (Prod.ext hz1_eq h2.symm) hz_ne
    have hlt := strictMono_snd_of_jac11_pos F hF (fun p ↦ (hP p).2.1) 0 hz2_pos
    dsimp only at hlt
    have hFz_eq : (F (0, z.2)).2 = (F z).2 := by
      have : (0, z.2) = z := Prod.ext hz1_eq.symm rfl
      rw [this]
    rw [h0, hFz_eq] at hlt
    linarith
  have hz2_pos : 0 < z.2 := by
    by_contra h
    have hz2_eq : z.2 = 0 := le_antisymm (not_lt.mp h) hz2_nonneg
    have hlt := strictMono_fst_of_jac00_pos F hF (fun p ↦ (hP p).1) 0 hz1_pos
    dsimp only at hlt
    have hFz_eq : (F (z.1, 0)).1 = (F z).1 := by
      have : (z.1, 0) = z := Prod.ext rfl hz2_eq.symm
      rw [this]
    rw [h0, hFz_eq] at hlt
    linarith
  have hv_exists : ∃ v : ℝ × ℝ, v.1 ≤ 0 ∧ v.2 ≤ 0 ∧ v ≠ (0, 0) ∧
      ((F z).1 < 0 ∨ (fderiv ℝ F z v).1 < 0) ∧
      ((F z).2 < 0 ∨ (fderiv ℝ F z v).2 < 0) := by
    rcases lt_or_eq_of_le hFz1 with h1 | h1 <;> rcases lt_or_eq_of_le hFz2 with h2 | h2
    · exact ⟨(-1, -1), by norm_num, by norm_num, by norm_num, Or.inl h1, Or.inl h2⟩
    · refine ⟨(0, -1), by norm_num, by norm_num, by norm_num, Or.inl h1, Or.inr ?_⟩
      have hmul := congr_arg Prod.snd (planarJac_mulVec_eq_fderiv F z (hF z) (0, -1))
      dsimp at hmul
      linarith [(hP z).2.1]
    · refine ⟨(-1, 0), by norm_num, by norm_num, by norm_num, Or.inr ?_, Or.inl h2⟩
      have hmul := congr_arg Prod.fst (planarJac_mulVec_eq_fderiv F z (hF z) (-1, 0))
      dsimp at hmul
      linarith [(hP z).1]
    · rcases isPMatrix2_exists_neg_dir (planarJac F z) (hP z) with
        ⟨v, hv1, hv2, hv_ne, hAv1, hAv2⟩
      have hmul := planarJac_mulVec_eq_fderiv F z (hF z) v
      refine ⟨v, hv1, hv2, hv_ne, Or.inr ?_, Or.inr ?_⟩
      · rw [← congr_arg Prod.fst hmul]; exact hAv1
      · rw [← congr_arg Prod.snd hmul]; exact hAv2
  rcases hv_exists with ⟨v, hv1, hv2, hv_ne, hdir1, hdir2⟩
  have hv_sum_neg : v.1 + v.2 < 0 := by
    rcases lt_or_eq_of_le hv1 with h1 | h1
    · linarith
    · rcases lt_or_eq_of_le hv2 with h2 | h2
      · linarith
      · exact absurd (Prod.ext h1 h2) hv_ne
  have hγ : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hFγ : HasDerivAt (fun t : ℝ ↦ F (z + t • v)) (fderiv ℝ F z v) 0 := by
    have h1 : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
      simpa using (hF z).hasFDerivAt
    simpa [Function.comp_def] using (h1.comp 0 hγ.hasFDerivAt).hasDerivAt
  have hFγ1 : HasDerivAt (fun t : ℝ ↦ (F (z + t • v)).1) (fderiv ℝ F z v).1 0 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hFγ.hasFDerivAt).hasDerivAt
  have hFγ2 : HasDerivAt (fun t : ℝ ↦ (F (z + t • v)).2) (fderiv ℝ F z v).2 0 := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hFγ.hasFDerivAt).hasDerivAt
  have h_neg : ∀ (g : ℝ → ℝ) (d : ℝ), HasDerivAt g d 0 → g 0 ≤ 0 → (g 0 < 0 ∨ d < 0) →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g t ≤ 0 := by
    intro g d hg hg0 hcase
    rcases hcase with hlt | hd
    · exact ((hg.continuousAt.eventually (Iio_mem_nhds hlt)).filter_mono
        nhdsWithin_le_nhds).mono fun t ht ↦ le_of_lt ht
    · have hslope : Filter.Tendsto (slope g 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
        (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
          (nhdsWithin_mono 0 (fun t ht ↦ ne_of_gt ht))
      have hslope_neg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope g 0 t < 0 :=
        hslope.eventually (Iio_mem_nhds hd)
      filter_upwards [hslope_neg, self_mem_nhdsWithin] with t ht ht_pos
      have ht_pos' : 0 < t := ht_pos
      rw [slope_def_field, sub_zero] at ht
      have hdiff : g t - g 0 < 0 := by
        by_contra h
        push Not at h
        have : 0 ≤ (g t - g 0) / t := div_nonneg h (le_of_lt ht_pos')
        linarith
      linarith
  have hEv1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (F (z + t • v)).1 ≤ 0 := by
    apply h_neg _ _ hFγ1
    · simpa using hFz1
    · simpa using hdir1
  have hEv2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (F (z + t • v)).2 ≤ 0 := by
    apply h_neg _ _ hFγ2
    · simpa using hFz2
    · simpa using hdir2
  have hEv_pos1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (z + t • v).1 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (z + t • v).1) 0 := by fun_prop
    exact (hcont.eventually (Ioi_mem_nhds (by simpa using hz1_pos))).filter_mono nhdsWithin_le_nhds
  have hEv_pos2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (z + t • v).2 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (z + t • v).2) 0 := by fun_prop
    exact (hcont.eventually (Ioi_mem_nhds (by simpa using hz2_pos))).filter_mono nhdsWithin_le_nhds
  have hEv_all : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < t ∧ 0 < (z + t • v).1 ∧ 0 < (z + t • v).2 ∧
      (F (z + t • v)).1 ≤ 0 ∧ (F (z + t • v)).2 ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, hEv_pos1, hEv_pos2, hEv1, hEv2] with t ht hp1 hp2 hf1 hf2
    exact ⟨ht, hp1, hp2, hf1, hf2⟩
  rcases hEv_all.exists with ⟨t, ht_pos, hp1, hp2, hf1, hf2⟩
  have hmem : z + t • v ∈ {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ a ∧ 0 ≤ w.2 ∧ w.2 ≤ b ∧
      (F w).1 ≤ 0 ∧ (F w).2 ≤ 0 ∧ w ≠ (0, 0)} := by
    refine ⟨le_of_lt hp1, ?_, le_of_lt hp2, ?_, hf1, hf2, ?_⟩
    · have : t * v.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hv1
      dsimp; linarith
    · have : t * v.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hv2
      dsimp; linarith
    · intro heq
      have : (z + t • v).1 = 0 := congr_arg Prod.fst heq
      linarith
  have hle : z.1 + z.2 ≤ (z + t • v).1 + (z + t • v).2 := isMinOn_iff.mp hmin (z + t • v) hmem
  have hlt : (z + t • v).1 + (z + t • v).2 < z.1 + z.2 := by
    have : t * (v.1 + v.2) < 0 := mul_neg_of_pos_of_neg ht_pos hv_sum_neg
    dsimp; linarith
  linarith

/-- If `F : ℝ × ℝ → ℝ × ℝ` is differentiable with everywhere `P`-matrix Jacobian and
`F (0, 0) = (0, 0)`, then `F` has no zero in the strictly positive quadrant. -/
lemma galeNikaido_no_zero_in_pos_quadrant (F : ℝ × ℝ → ℝ × ℝ) (hF : Differentiable ℝ F)
    (hP : ∀ p, IsPMatrix2 (planarJac F p)) (h0 : F (0, 0) = (0, 0))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    F (a, b) ≠ (0, 0) := by
  intro hab
  let S : Set (ℝ × ℝ) :=
    {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ a ∧ 0 ≤ w.2 ∧ w.2 ≤ b ∧
      (F w).1 ≤ 0 ∧ (F w).2 ≤ 0 ∧ w ≠ (0, 0)}
  obtain ⟨δ, hδ, hδ_iso⟩ := isolated_zero_of_isPMatrix2 F (hF (0, 0)) (hP (0, 0)) h0
  have hS_eq : S = (((Set.Icc 0 a ×ˢ Set.Icc 0 b) ∩ {w : ℝ × ℝ | (F w).1 ≤ 0}) ∩
      {w : ℝ × ℝ | (F w).2 ≤ 0}) ∩ {w : ℝ × ℝ | δ ≤ ‖w‖} := by
    ext w
    simp only [S, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hw1, hwa, hw2, hwb, hF1, hF2, hne⟩
      refine ⟨⟨⟨⟨⟨hw1, hwa⟩, ⟨hw2, hwb⟩⟩, hF1⟩, hF2⟩, ?_⟩
      by_contra hlt
      exact hδ_iso w hw1 hw2 hne (not_le.mp hlt) ⟨hF1, hF2⟩
    · rintro ⟨⟨⟨⟨⟨hw1, hwa⟩, ⟨hw2, hwb⟩⟩, hF1⟩, hF2⟩, hnorm⟩
      refine ⟨hw1, hwa, hw2, hwb, hF1, hF2, ?_⟩
      intro hw0
      simp [hw0] at hnorm
      linarith
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.comp hF.continuous) continuous_const)).inter_right
      (isClosed_le (continuous_snd.comp hF.continuous) continuous_const)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hS_nonempty : S.Nonempty := by
    refine ⟨(a, b), ha.le, le_rfl, hb.le, le_rfl, ?_, ?_, ?_⟩
    · simp [hab]
    · simp [hab]
    · intro h
      have : a = 0 := congrArg Prod.fst h
      linarith
  obtain ⟨z, hzS, hzMin⟩ := hS_compact.exists_isMinOn hS_nonempty
    (continuous_fst.add continuous_snd).continuousOn
  exact not_isMinOn_sum_of_isPMatrix2 F hF hP h0 a b ha hb z hzS hzMin

/-- **Planar Gale-Nikaido Theorem**: every differentiable map `F : ℝ × ℝ → ℝ × ℝ` whose
Jacobian is everywhere a `2 × 2` `P`-matrix is globally injective. -/
theorem gale_nikaido_injective_of_isPMatrix2 (F : ℝ × ℝ → ℝ × ℝ) (hF : Differentiable ℝ F)
    (hP : ∀ p, IsPMatrix2 (planarJac F p)) :
    Function.Injective F := by
  intro p q hEq
  by_contra hpq
  by_cases h2 : p.2 = q.2
  · have hmono := strictMono_fst_of_jac00_pos F hF (fun r ↦ (hP r).1) p.2
    have h1 : p.1 = q.1 := hmono.injective (by
      have hq : (q.1, p.2) = q := Prod.ext rfl h2
      rw [hq]
      exact congrArg Prod.fst hEq)
    exact hpq (Prod.ext h1 h2)
  · by_cases h1 : p.1 = q.1
    · have hmono := strictMono_snd_of_jac11_pos F hF (fun r ↦ (hP r).2.1) p.1
      have h2' : p.2 = q.2 := hmono.injective (by
        have hq : (p.1, q.2) = q := Prod.ext h1 rfl
        rw [hq]
        exact congrArg Prod.snd hEq)
      exact hpq (Prod.ext h1 h2')
    · let s₁ : ℝ := if p.1 < q.1 then 1 else -1
      let s₂ : ℝ := if p.2 < q.2 then 1 else -1
      have hs₁ : s₁ * s₁ = 1 := by dsimp [s₁]; split_ifs <;> norm_num
      have hs₂ : s₂ * s₂ = 1 := by dsimp [s₂]; split_ifs <;> norm_num
      let a : ℝ := s₁ * (q.1 - p.1)
      let b : ℝ := s₂ * (q.2 - p.2)
      have ha : 0 < a := by
        dsimp [a, s₁]
        split_ifs with h
        · linarith
        · have : q.1 < p.1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h1)
          linarith
      have hb : 0 < b := by
        dsimp [b, s₂]
        split_ifs with h
        · linarith
        · have : q.2 < p.2 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h2)
          linarith
      let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (s₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hL_apply : ∀ v : ℝ × ℝ, L v = (s₁ * v.1, s₂ * v.2) := by
        intro v
        ext <;> simp [L]
      let φ : ℝ × ℝ → ℝ × ℝ := fun z ↦ p + L z
      let G : ℝ × ℝ → ℝ × ℝ := fun z ↦ L (F (φ z) - F p)
      have hφ_diff : Differentiable ℝ φ := (differentiable_const p).add L.differentiable
      have hG_diff : Differentiable ℝ G :=
        L.differentiable.comp ((hF.comp hφ_diff).sub (differentiable_const (F p)))
      have hφ0 : φ (0, 0) = p := by
        ext <;> simp [φ, hL_apply]
      have hG0 : G (0, 0) = (0, 0) := by
        simp [G, hφ0]; rfl
      have hφab : φ (a, b) = q := by
        ext
        · simp only [φ, hL_apply, Prod.fst_add, a]
          rw [← mul_assoc, hs₁, one_mul]
          ring
        · simp only [φ, hL_apply, Prod.snd_add, b]
          rw [← mul_assoc, hs₂, one_mul]
          ring
      have hGab : G (a, b) = (0, 0) := by
        simp [G, hφab, hEq]; rfl
      have hPG : ∀ z, IsPMatrix2 (planarJac G z) := by
        intro z
        have hφ_has : HasFDerivAt φ L z :=
          (L.hasFDerivAt (x := z)).const_add p
        have hFφ_has : HasFDerivAt (fun w ↦ F (φ w) - F p) ((fderiv ℝ F (φ z)).comp L) z :=
          ((hF (φ z)).hasFDerivAt.comp z hφ_has).sub_const (F p)
        have hG_has : HasFDerivAt G (L.comp ((fderiv ℝ F (φ z)).comp L)) z :=
          (L.hasFDerivAt (x := F (φ z) - F p)).comp z hFφ_has
        have hG_fderiv : fderiv ℝ G z = L.comp ((fderiv ℝ F (φ z)).comp L) := hG_has.fderiv
        have h10 := planarJac_mulVec_eq_fderiv G z (hG_diff z) (1, 0)
        have h01 := planarJac_mulVec_eq_fderiv G z (hG_diff z) (0, 1)
        have hF10 := planarJac_mulVec_eq_fderiv F (φ z) (hF (φ z)) (s₁, 0)
        have hF01 := planarJac_mulVec_eq_fderiv F (φ z) (hF (φ z)) (0, s₂)
        rw [hG_fderiv] at h10 h01
        simp only [ContinuousLinearMap.comp_apply, hL_apply, mul_one, mul_zero, add_zero,
            zero_add] at h10 h01 hF10 hF01
        rw [← hF10] at h10
        rw [← hF01] at h01
        have h00 : planarJac G z 0 0 = planarJac F (φ z) 0 0 := by
          have := congrArg Prod.fst h10
          dsimp at this
          rw [this]
          calc s₁ * (planarJac F (φ z) 0 0 * s₁)
              = (s₁ * s₁) * planarJac F (φ z) 0 0 := by ring
            _ = planarJac F (φ z) 0 0 := by rw [hs₁, one_mul]
        have h11 : planarJac G z 1 1 = planarJac F (φ z) 1 1 := by
          have := congrArg Prod.snd h01
          dsimp at this
          rw [this]
          calc s₂ * (planarJac F (φ z) 1 1 * s₂)
              = (s₂ * s₂) * planarJac F (φ z) 1 1 := by ring
            _ = planarJac F (φ z) 1 1 := by rw [hs₂, one_mul]
        have h01' : planarJac G z 0 1 = s₁ * s₂ * planarJac F (φ z) 0 1 := by
          have := congrArg Prod.fst h01
          dsimp at this
          rw [this]; ring
        have h10' : planarJac G z 1 0 = s₁ * s₂ * planarJac F (φ z) 1 0 := by
          have := congrArg Prod.snd h10
          dsimp at this
          rw [this]; ring
        have hdet : (planarJac G z).det = (planarJac F (φ z)).det := by
          simp only [Matrix.det_fin_two, h00, h11, h01', h10']
          calc planarJac F (φ z) 0 0 * planarJac F (φ z) 1 1 -
                s₁ * s₂ * planarJac F (φ z) 0 1 * (s₁ * s₂ * planarJac F (φ z) 1 0)
              = planarJac F (φ z) 0 0 * planarJac F (φ z) 1 1 -
                (s₁ * s₁) * (s₂ * s₂) * (planarJac F (φ z) 0 1 * planarJac F (φ z) 1 0) := by ring
            _ = planarJac F (φ z) 0 0 * planarJac F (φ z) 1 1 -
                planarJac F (φ z) 0 1 * planarJac F (φ z) 1 0 := by rw [hs₁, hs₂]; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [h00]; exact (hP (φ z)).1
        · rw [h11]; exact (hP (φ z)).2.1
        · rw [hdet]; exact (hP (φ z)).2.2
      exact galeNikaido_no_zero_in_pos_quadrant G hG_diff hPG hG0 a b ha hb hGab

/-! ### Section 4: Perturbation-Limit and Olech-Meisters Global Injectivity -/

/-- If `F : ℝ × ℝ → ℝ × ℝ` is `C¹` with everywhere invertible Jacobian and `p ↦ F p - ε • p`
is injective for every `ε > 0`, then `F` is injective. -/
lemma injective_of_sub_smul_injective (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hdet : ∀ p, (planarJac F p).det ≠ 0)
    (hinj : ∀ ε : ℝ, 0 < ε → Function.Injective (fun p ↦ F p - ε • p)) :
    Function.Injective F := by
  intro p q hpq
  by_contra hne
  set y : ℝ × ℝ := F p
  have h_exists : ∀ (p₀ : ℝ × ℝ), F p₀ = y → ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∃ x ∈ Metric.closedBall p₀ δ, F x - ε • x = y := by
    intro p₀ hp₀ δ hδ
    have hF_at : DifferentiableAt ℝ F p₀ := hF.differentiable (by simp) p₀
    obtain ⟨e, he⟩ := fderiv_continuousLinearEquiv_of_det_ne_zero F p₀ hF_at (hdet p₀)
    have hf : HasStrictFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p₀ := by
      rw [he]
      exact hF.contDiffAt.hasStrictFDerivAt hF_at.hasFDerivAt (by simp)
    set G : ℝ × ℝ → ℝ × ℝ := hf.localInverse F e p₀
    have hG_y : G y = p₀ := by
      simpa [hp₀] using hf.localInverse_apply_image
    have hFG : ∀ᶠ z in nhds y, F (G z) = z := by
      simpa [hp₀] using hf.eventually_right_inverse
    have hG_deriv : HasStrictFDerivAt G (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y := by
      simpa [hp₀] using hf.to_localInverse
    obtain ⟨r₁', hr₁', hFG_ball⟩ := Metric.eventually_nhds_iff_ball.mp hFG
    set r₁ : ℝ := r₁' / 2
    have hr₁ : 0 < r₁ := half_pos hr₁'
    have hFG_cb : ∀ z ∈ Metric.closedBall y r₁, F (G z) = z := fun z hz ↦
      hFG_ball z (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (half_lt_self hr₁'))
    obtain ⟨r₂', hr₂', hG_bound⟩ :=
      Metric.eventually_nhds_iff_ball.mp
        (hG_deriv.isLittleO.bound (show (0 : ℝ) < 1 by norm_num))
    set r₂ : ℝ := r₂' / 2
    have hr₂ : 0 < r₂ := half_pos hr₂'
    set L : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ + 1
    have hL : 0 < L := by positivity
    have hG_lip : ∀ u ∈ Metric.closedBall y r₂, ∀ v ∈ Metric.closedBall y r₂,
        ‖G u - G v‖ ≤ L * ‖u - v‖ := by
      intro u hu v hv
      have huv : (u, v) ∈ Metric.ball (y, y) r₂' := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hu) (half_lt_self hr₂'),
               lt_of_le_of_lt (Metric.mem_closedBall.mp hv) (half_lt_self hr₂')⟩
      have hb := hG_bound (u, v) huv
      simp only [one_mul] at hb
      calc ‖G u - G v‖
          = ‖(G u - G v - e.symm (u - v)) + e.symm (u - v)‖ := by abel_nf
        _ ≤ ‖G u - G v - e.symm (u - v)‖ + ‖e.symm (u - v)‖ := norm_add_le _ _
        _ ≤ ‖u - v‖ + ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖u - v‖ :=
            add_le_add hb ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _)
        _ = L * ‖u - v‖ := by ring
    set r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    set M : ℝ := ‖p₀‖ + δ + 1
    have hM : 0 < M := by positivity
    set ε₀ : ℝ := min (r / M) (min (δ / (L * M)) (1 / (2 * L)))
    have hε₀ : 0 < ε₀ := lt_min (div_pos hr hM)
      (lt_min (div_pos hδ (mul_pos hL hM)) (div_pos one_pos (by positivity)))
    refine ⟨ε₀, hε₀, fun ε hε hε_lt ↦ ?_⟩
    have hεM : ε * M ≤ r := by
      have h1 : ε < r / M := lt_of_lt_of_le hε_lt (min_le_left _ _)
      exact le_of_lt ((lt_div_iff₀ hM).mp h1)
    have hεLM : ε * L * M ≤ δ := by
      have h1 : ε < δ / (L * M) :=
        lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := (lt_div_iff₀ (mul_pos hL hM)).mp h1
      linarith
    have hεL : L * ε ≤ 1 / 2 := by
      have h1 : ε < 1 / (2 * L) :=
        lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp h1
      linarith
    set s : Set (ℝ × ℝ) := Metric.closedBall p₀ δ
    set T : ℝ × ℝ → ℝ × ℝ := fun x ↦ G (y + ε • x)
    have hnorm_le : ∀ x ∈ s, ‖x‖ ≤ M := by
      intro x hx
      have h1 : ‖x - p₀‖ ≤ δ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hx
      have h2 : ‖x‖ ≤ ‖x - p₀‖ + ‖p₀‖ := by
        simpa using norm_add_le (x - p₀) p₀
      linarith
    have hmem_r : ∀ x ∈ s, y + ε • x ∈ Metric.closedBall y r := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hε.le]
      exact (mul_le_mul_of_nonneg_left (hnorm_le x hx) hε.le).trans hεM
    have hmem_r₁ : ∀ x ∈ s, y + ε • x ∈ Metric.closedBall y r₁ := fun x hx ↦
      Metric.closedBall_subset_closedBall (min_le_left _ _) (hmem_r x hx)
    have hmem_r₂ : ∀ x ∈ s, y + ε • x ∈ Metric.closedBall y r₂ := fun x hx ↦
      Metric.closedBall_subset_closedBall (min_le_right _ _) (hmem_r x hx)
    have hsT : Set.MapsTo T s s := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖T x - p₀‖
          = ‖G (y + ε • x) - G y‖ := by rw [hG_y]
        _ ≤ L * ‖(y + ε • x) - y‖ :=
            hG_lip _ (hmem_r₂ x hx) y (Metric.mem_closedBall_self hr₂.le)
        _ = L * (ε * ‖x‖) := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        _ = ε * L * ‖x‖ := by ring
        _ ≤ ε * L * M := by gcongr; exact hnorm_le x hx
        _ ≤ δ := hεLM
    have hcontr : ContractingWith (1 / 2 : NNReal) (hsT.restrict T s s) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
      change dist (T u.val) (T v.val) ≤ ((1 / 2 : NNReal) : ℝ) * dist u.val v.val
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : (y + ε • u.val) - (y + ε • v.val) = ε • (u.val - v.val) := by
        rw [smul_sub]; abel
      calc ‖G (y + ε • u.val) - G (y + ε • v.val)‖
          ≤ L * ‖(y + ε • u.val) - (y + ε • v.val)‖ :=
            hG_lip _ (hmem_r₂ u.val u.property) _ (hmem_r₂ v.val v.property)
        _ = L * (ε * ‖u.val - v.val‖) := by
            rw [hsub, norm_smul, Real.norm_of_nonneg hε.le]
        _ = (L * ε) * ‖u.val - v.val‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖u.val - v.val‖ := by gcongr
        _ = ((1 / 2 : NNReal) : ℝ) * ‖u.val - v.val‖ := by norm_num
    obtain ⟨x, hx_mem, hx_fix, -, -⟩ :=
      hcontr.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hsT
        (Metric.mem_closedBall_self hδ.le) (edist_ne_top _ _)
    refine ⟨x, hx_mem, ?_⟩
    have hFx : F x = y + ε • x := by
      calc F x = F (G (y + ε • x)) := by rw [show G (y + ε • x) = x from hx_fix]
        _ = y + ε • x := hFG_cb _ (hmem_r₁ x hx_mem)
    rw [hFx, add_sub_cancel_right]
  have hdist : 0 < dist p q := dist_pos.mpr hne
  set δ : ℝ := dist p q / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨ε₁, hε₁, h₁⟩ := h_exists p rfl δ hδ
  obtain ⟨ε₂, hε₂, h₂⟩ := h_exists q hpq.symm δ hδ
  set ε : ℝ := min ε₁ ε₂ / 2
  have hε : 0 < ε := half_pos (lt_min hε₁ hε₂)
  have hε_lt₁ : ε < ε₁ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)
  have hε_lt₂ : ε < ε₂ := lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := h₁ ε hε hε_lt₁
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := h₂ ε hε hε_lt₂
  have hx_eq : x₁ = x₂ := hinj ε hε (hx₁_eq.trans hx₂_eq.symm)
  have hle₁ : dist p x₁ ≤ dist p q / 3 := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp hx₁_mem
  have hle₂ : dist x₁ q ≤ dist p q / 3 := by
    rw [hx_eq]
    exact Metric.mem_closedBall.mp hx₂_mem
  have htri : dist p q ≤ dist p x₁ + dist x₁ q := dist_triangle p x₁ q
  linarith

/-- Every `C¹` planar vector field with everywhere Hurwitz Jacobian and nonpositive diagonal
Jacobian entries is globally injective. -/
theorem injective_of_hurwitz_nonpos_diag (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (h00 : ∀ p, planarJac F p 0 0 ≤ 0) (h11 : ∀ p, planarJac F p 1 1 ≤ 0) :
    Function.Injective F := by
  refine injective_of_sub_smul_injective F hF (fun p ↦ isHurwitz2_det_ne_zero _ (hH p)) ?_
  intro ε hε
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ -(F p - ε • p)
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hG_diff : Differentiable ℝ G := (hF_diff.sub (differentiable_id.const_smul ε)).neg
  have hG_P : ∀ p, IsPMatrix2 (planarJac G p) := by
    intro p
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (G q).1)
        (-(fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p - ε • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      ((hF_diff p).fst.hasFDerivAt.sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul ε)).neg
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (G q).2)
        (-(fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p - ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hF_diff p).snd.hasFDerivAt.sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul ε)).neg
    have hjac : planarJac G p = -(planarJac F p - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [planarJac, h1.fderiv, h2.fderiv]
    rw [hjac]
    exact isPMatrix2_neg_sub_smul (planarJac F p) (hH p) (h00 p) (h11 p) ε hε
  have hG_inj : Function.Injective G := gale_nikaido_injective_of_isPMatrix2 G hG_diff hG_P
  intro p q hpq
  exact hG_inj (congrArg Neg.neg hpq)

/-- **Olech-Meisters Global Injectivity Theorem**: a `C¹` planar map with everywhere positive
Jacobian determinant is globally injective if either the diagonal product `∂₁ F₁ · ∂₂ F₂` or
the off-diagonal product `∂₂ F₁ · ∂₁ F₂` is everywhere nonvanishing. -/
theorem olech_meisters_injective_of_det_pos_nonvanishing (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hdet : ∀ p, 0 < (planarJac F p).det)
    (hprod : (∀ p, planarJac F p 0 0 * planarJac F p 1 1 ≠ 0) ∨
      (∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0)) :
    Function.Injective F := by
  have hFdiff : Differentiable ℝ F := hF.differentiable (by simp)
  have hF1 : Differentiable ℝ (fun q ↦ (F q).1) := differentiable_fst.comp hFdiff
  have hF2 : Differentiable ℝ (fun q ↦ (F q).2) := differentiable_snd.comp hFdiff
  have hneg1 : ∀ p, fderiv ℝ (fun q ↦ -(F q).1) p = -fderiv ℝ (fun q ↦ (F q).1) p :=
    fun p ↦ (hF1 p).hasFDerivAt.neg.fderiv
  have hneg2 : ∀ p, fderiv ℝ (fun q ↦ -(F q).2) p = -fderiv ℝ (fun q ↦ (F q).2) p :=
    fun p ↦ (hF2 p).hasFDerivAt.neg.fderiv
  have hFd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hjac_eq10 : ∀ p, (planarJac F p 0 0, planarJac F p 1 0) = fderiv ℝ F p (1, 0) := fun p ↦ by
    simpa using planarJac_mulVec_eq_fderiv F p (hFdiff p) (1, 0)
  have hjac_eq01 : ∀ p, (planarJac F p 0 1, planarJac F p 1 1) = fderiv ℝ F p (0, 1) := fun p ↦ by
    simpa using planarJac_mulVec_eq_fderiv F p (hFdiff p) (0, 1)
  have hcont_sign : ∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ p, g p ≠ 0) →
      (∀ p, 0 < g p) ∨ (∀ p, g p < 0) := by
    intro g hg hne
    rcases lt_or_gt_of_ne (hne (0, 0)) with h0 | h0
    · right
      intro p
      by_contra hle
      push Not at hle
      have hp : 0 < g p := lt_of_le_of_ne hle (hne p).symm
      have hmem : (0 : ℝ) ∈ g '' Set.univ :=
        (isPreconnected_univ.image g hg.continuousOn).Icc_subset
          ⟨(0, 0), trivial, rfl⟩ ⟨p, trivial, rfl⟩ ⟨h0.le, hp.le⟩
      rcases hmem with ⟨q, -, hq⟩
      exact hne q hq
    · left
      intro p
      by_contra hge
      push Not at hge
      have hp : g p < 0 := lt_of_le_of_ne hge (hne p)
      have hmem : (0 : ℝ) ∈ g '' Set.univ :=
        (isPreconnected_univ.image g hg.continuousOn).Icc_subset
          ⟨p, trivial, rfl⟩ ⟨(0, 0), trivial, rfl⟩ ⟨hp.le, h0.le⟩
      rcases hmem with ⟨q, -, hq⟩
      exact hne q hq
  have hca : Continuous (fun p ↦ planarJac F p 0 0) := by
    have h : (fun p ↦ planarJac F p 0 0) = fun p ↦ (fderiv ℝ F p (1, 0)).1 :=
      funext fun p ↦ congrArg Prod.fst (hjac_eq10 p)
    rw [h]
    exact continuous_fst.comp (hFd.clm_apply continuous_const)
  have hcb : Continuous (fun p ↦ planarJac F p 0 1) := by
    have h : (fun p ↦ planarJac F p 0 1) = fun p ↦ (fderiv ℝ F p (0, 1)).1 :=
      funext fun p ↦ congrArg Prod.fst (hjac_eq01 p)
    rw [h]
    exact continuous_fst.comp (hFd.clm_apply continuous_const)
  have hcc : Continuous (fun p ↦ planarJac F p 1 0) := by
    have h : (fun p ↦ planarJac F p 1 0) = fun p ↦ (fderiv ℝ F p (1, 0)).2 :=
      funext fun p ↦ congrArg Prod.snd (hjac_eq10 p)
    rw [h]
    exact continuous_snd.comp (hFd.clm_apply continuous_const)
  have hcd : Continuous (fun p ↦ planarJac F p 1 1) := by
    have h : (fun p ↦ planarJac F p 1 1) = fun p ↦ (fderiv ℝ F p (0, 1)).2 :=
      funext fun p ↦ congrArg Prod.snd (hjac_eq01 p)
    rw [h]
    exact continuous_snd.comp (hFd.clm_apply continuous_const)
  have hdet' : ∀ p, 0 < planarJac F p 0 0 * planarJac F p 1 1 -
      planarJac F p 0 1 * planarJac F p 1 0 := fun p ↦ by
    simpa [Matrix.det_fin_two] using hdet p
  have hinj_diag_pos : (∀ p, 0 < planarJac F p 0 0 * planarJac F p 1 1) →
      Function.Injective F := by
    intro had
    have ha_ne : ∀ p, planarJac F p 0 0 ≠ 0 := fun p ↦ left_ne_zero_of_mul (ne_of_gt (had p))
    have hd_ne : ∀ p, planarJac F p 1 1 ≠ 0 := fun p ↦ right_ne_zero_of_mul (ne_of_gt (had p))
    rcases hcont_sign _ hca ha_ne with ha | ha <;>
      rcases hcont_sign _ hcd hd_ne with hd | hd
    · exact gale_nikaido_injective_of_isPMatrix2 F hFdiff (fun p ↦ ⟨ha p, hd p, hdet p⟩)
    · exfalso
      have := mul_neg_of_pos_of_neg (ha (0, 0)) (hd (0, 0))
      linarith [had (0, 0)]
    · exfalso
      have := mul_neg_of_neg_of_pos (ha (0, 0)) (hd (0, 0))
      linarith [had (0, 0)]
    · let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-(F p).1, -(F p).2)
      have hGinj : Function.Injective G := by
        apply gale_nikaido_injective_of_isPMatrix2 G (hF1.neg.prodMk hF2.neg)
        intro p
        refine ⟨?_, ?_, ?_⟩
        · simpa [G, planarJac, hneg1 p] using neg_pos.mpr (ha p)
        · simpa [G, planarJac, hneg2 p] using neg_pos.mpr (hd p)
        · have h := hdet' p
          simp only [G, planarJac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, hneg1 p, hneg2 p, neg_apply] at h ⊢
          linarith
      intro p q hpq
      exact hGinj (by simp [G, hpq])
  have hinj_off_neg : (∀ p, planarJac F p 0 1 * planarJac F p 1 0 < 0) →
      Function.Injective F := by
    intro hbc
    have hb_ne : ∀ p, planarJac F p 0 1 ≠ 0 := fun p ↦ left_ne_zero_of_mul (ne_of_lt (hbc p))
    have hc_ne : ∀ p, planarJac F p 1 0 ≠ 0 := fun p ↦ right_ne_zero_of_mul (ne_of_lt (hbc p))
    rcases hcont_sign _ hcb hb_ne with hb | hb <;>
      rcases hcont_sign _ hcc hc_ne with hc | hc
    · exfalso
      have := mul_pos (hb (0, 0)) (hc (0, 0))
      linarith [hbc (0, 0)]
    · let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-(F p).2, (F p).1)
      have hGinj : Function.Injective G := by
        apply gale_nikaido_injective_of_isPMatrix2 G (hF2.neg.prodMk hF1)
        intro p
        refine ⟨?_, ?_, ?_⟩
        · simpa [G, planarJac, hneg2 p] using neg_pos.mpr (hc p)
        · simpa [G, planarJac] using hb p
        · have h := hdet' p
          simp only [G, planarJac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, hneg2 p, neg_apply] at h ⊢
          linarith
      intro p q hpq
      exact hGinj (by simp [G, hpq])
    · let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((F p).2, -(F p).1)
      have hGinj : Function.Injective G := by
        apply gale_nikaido_injective_of_isPMatrix2 G (hF2.prodMk hF1.neg)
        intro p
        refine ⟨?_, ?_, ?_⟩
        · simpa [G, planarJac] using hc p
        · simpa [G, planarJac, hneg1 p] using neg_pos.mpr (hb p)
        · have h := hdet' p
          simp only [G, planarJac, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, hneg1 p, neg_apply] at h ⊢
          linarith
      intro p q hpq
      exact hGinj (by simp [G, hpq])
    · exfalso
      have := mul_pos_of_neg_of_neg (hb (0, 0)) (hc (0, 0))
      linarith [hbc (0, 0)]
  rcases hprod with hdiag | hoff
  · rcases hcont_sign (fun p ↦ planarJac F p 0 0 * planarJac F p 1 1) (hca.mul hcd) hdiag with
      had | had
    · exact hinj_diag_pos had
    · exact hinj_off_neg fun p ↦ by linarith [had p, hdet' p]
  · rcases hcont_sign (fun p ↦ planarJac F p 0 1 * planarJac F p 1 0) (hcb.mul hcc) hoff with
      hbc | hbc
    · exact hinj_diag_pos fun p ↦ by linarith [hbc p, hdet' p]
    · exact hinj_off_neg hbc

/-- Every `C¹` planar vector field with everywhere Hurwitz Jacobian and everywhere nonvanishing
diagonal or off-diagonal Jacobian product is globally injective. -/
theorem olech_meisters_injective_of_hurwitz (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hprod : (∀ p, planarJac F p 0 0 * planarJac F p 1 1 ≠ 0) ∨
      (∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0)) :
    Function.Injective F :=
  olech_meisters_injective_of_det_pos_nonvanishing F hF (fun p ↦ (hH p).2) hprod

/-! ### Section 5: Uniqueness of Equilibria and Bendixson-Dulac Exclusion -/

/-- An injective planar vector field has at most one equilibrium. -/
theorem equilibrium_unique_of_injective {F : ℝ × ℝ → ℝ × ℝ} (hF : Function.Injective F)
    (p q : ℝ × ℝ) (hp : F p = 0) (hq : F q = 0) : p = q :=
  hF (hp.trans hq.symm)

/-- A `C¹` planar vector field with everywhere Hurwitz Jacobian and nonpositive diagonal
Jacobian entries has at most one equilibrium. -/
theorem equilibrium_unique_of_hurwitz_nonpos_diag {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (h00 : ∀ p, planarJac F p 0 0 ≤ 0) (h11 : ∀ p, planarJac F p 1 1 ≤ 0)
    (p q : ℝ × ℝ) (hp : F p = 0) (hq : F q = 0) : p = q :=
  equilibrium_unique_of_injective (injective_of_hurwitz_nonpos_diag F hF hH h00 h11) p q hp hq

/-- A `C¹` planar vector field with everywhere Hurwitz Jacobian and everywhere nonvanishing
diagonal or off-diagonal Jacobian product has at most one equilibrium. -/
theorem equilibrium_unique_of_hurwitz_nonvanishing {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hprod : (∀ p, planarJac F p 0 0 * planarJac F p 1 1 ≠ 0) ∨
      (∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0))
    (p q : ℝ × ℝ) (hp : F p = 0) (hq : F q = 0) : p = q :=
  equilibrium_unique_of_injective (olech_meisters_injective_of_hurwitz F hF hH hprod) p q hp hq

/-- **Bendixson-Dulac Theorem (Negative Divergence)**: a `C¹` planar vector field with
strictly negative divergence everywhere on `ℝ²` admits no non-constant periodic orbit. -/
theorem bendixson_dulac_no_periodicOrbit_of_div_neg (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hdiv : ∀ p, planarDiv F p < 0) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, HasDerivAt γ (F (γ t)) t) := by
  rintro ⟨γ, T, hT, hper, hnc, hγ⟩
  refine Dynamics.PlanarODE.bendixson_dulac_no_periodicOrbit_prod_of_lt_zero
    (U := Set.univ) (V := F) (ρ := fun _ ↦ (1 : ℝ))
    isOpen_univ convex_univ hF.contDiffOn ?_ ?_ ⟨γ, T, ?_⟩
  · intro x _ m _
    let p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ := fun k ↦
      match k with
      | 0 =>
        { toFun := fun _ ↦ (1 : ℝ)
          map_update_add' := fun _ i ↦ Fin.elim0 i
          map_update_smul' := fun _ i ↦ Fin.elim0 i
          cont := continuous_const }
      | _ + 1 => 0
    refine ⟨Set.univ, Filter.univ_mem, fun _ ↦ p,
      ⟨fun _ _ ↦ rfl, ?_, fun _ _ ↦ continuousOn_const⟩⟩
    intro k _ y _
    have h0 : (p (k + 1)).curryLeft = 0 :=
      ContinuousLinearMap.ext fun _ ↦ ContinuousMultilinearMap.ext fun _ ↦ rfl
    rw [h0]
    exact hasFDerivWithinAt_const (p k) y Set.univ
  · intro p _
    simpa only [one_smul, ← planarDiv_eq_add] using hdiv p
  · simp_all

/-- A `C¹` planar vector field with everywhere Hurwitz Jacobian admits no non-constant
periodic orbit. -/
theorem no_periodicOrbit_of_hurwitz (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hH : ∀ p, IsHurwitz2 (planarJac F p)) :
    ¬ ∃ (γ : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ Function.Periodic γ T ∧
      (¬ ∃ c, ∀ t, γ t = c) ∧ (∀ t, HasDerivAt γ (F (γ t)) t) :=
  bendixson_dulac_no_periodicOrbit_of_div_neg F hF (fun p ↦ (hH p).1)

end PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
