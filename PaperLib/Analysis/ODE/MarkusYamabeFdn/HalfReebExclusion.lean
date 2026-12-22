module

public import PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ClusterPt
public import Mathlib.Tactic

/-!
# Planar Unbounded Orbits and Half-Reeb Component Obstruction

This module formalizes:
1. Spectral geometry of planar Hurwitz matrices, including shifted-Hurwitz
   convexity, rotation invariance, and inflection-speed monotonicity.
2. Continuous angle lifting, angular variation, and the Poincaré winding index
   for nonvanishing planar $C^1$ curves, including homotopy invariance, index $+1$
   around Hurwitz equilibria, and index $0$ for zero-free star-shaped loops.
3. Planar $\omega$-limit sets and the Poincaré-Bendixson trichotomy for globally
   injective planar Hurwitz flows.
4. Liouville's determinant formula for planar variational ODEs and shifted-Hurwitz
   ray and polar-angle monotonicity obstructions.
5. Half-Reeb components for planar flows, their Poincaré-Liouville transition-flux
   contraction law under negative divergence, and index/secant obstructions for
   planar Hurwitz vector fields.

## References

* Pranav Agarwal, Gheorghe Craciun, Abhishek Deshpande, Jiaxin Jin, *Extinction in Reaction
  Network Models*, arXiv:2601.08801 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion

open PaperLib.Analysis.ODE.MarkusYamabeFdn.HurwitzInjectivityBendixson
open Filter Set Topology

/-! ### Section 1: Planar Vector Products and Hurwitz Spectral Geometry -/

/-- Planar cross product (signed area / $2 \times 2$ determinant) of two planar vectors. -/
def planarCross (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Planar Euclidean dot product of two planar vectors. -/
def planarDot (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Subtracting a nonnegative scalar multiple of the identity preserves the planar Hurwitz
property: if `A` is Hurwitz and `0 ≤ μ`, then `A - μ • 1` is Hurwitz. -/
lemma isHurwitz2_sub_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A)
    (μ : ℝ) (hμ : 0 ≤ μ) :
    IsHurwitz2 (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  simp only [IsHurwitz2, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hA ⊢
  simp only [↓reduceIte, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
  constructor <;> nlinarith

/-- The straight-line homotopy between any planar Hurwitz matrix `A` and `-1` stays
within the cone of planar Hurwitz matrices. -/
lemma isHurwitz2_convex_neg_one (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    IsHurwitz2 ((1 - s) • A + s • (-(1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  rcases hs with ⟨hs0, hs1⟩
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · simpa using hA
  · rcases hA with ⟨htr, hdet⟩
    simp only [Matrix.trace_fin_two] at htr
    simp only [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      nlinarith
    · simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, neg_zero, mul_zero,
        add_zero]
      have h1 : 0 ≤ (1 - s) ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by positivity
      have h2 : 0 ≤ s * (1 - s) * -(A 0 0 + A 1 1) :=
        mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (neg_nonneg.mpr htr.le)
      have h3 : 0 < s ^ 2 := by positivity
      have h_eq :
          ((1 - s) * A 0 0 + s * -1) * ((1 - s) * A 1 1 + s * -1) -
            (1 - s) * A 0 1 * ((1 - s) * A 1 0) =
          (1 - s) ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) +
            s * (1 - s) * -(A 0 0 + A 1 1) + s ^ 2 := by
        ring
      linarith

/-- At any nonzero vector `v` aligned with `A v` (zero planar cross product), a planar
Hurwitz matrix `A` satisfies `planarDot v (A v) < 0`. -/
lemma isHurwitz2_dot_neg_of_cross_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A)
    (v : ℝ × ℝ) (hv : v ≠ (0, 0))
    (hcross : planarCross v (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) = 0) :
    planarDot v (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) < 0 := by
  by_contra hle
  push Not at hle
  have hr : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have hxy : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    rcases hxy with hx | hy <;> positivity
  set w1 : ℝ := A 0 0 * v.1 + A 0 1 * v.2
  set w2 : ℝ := A 1 0 * v.1 + A 1 1 * v.2
  set μ : ℝ := planarDot v (w1, w2) / (v.1 ^ 2 + v.2 ^ 2)
  have hμ : 0 ≤ μ := div_nonneg hle hr.le
  have hdet : (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 :=
    isHurwitz2_det_ne_zero _ (isHurwitz2_sub_smul A hA μ hμ)
  have hμ_mul : μ * (v.1 ^ 2 + v.2 ^ 2) = v.1 * w1 + v.2 * w2 := by
    dsimp [μ, planarDot]
    exact div_mul_cancel₀ _ hr.ne'
  have hcross' : v.1 * w2 - v.2 * w1 = 0 := hcross
  have hw1 : (A 0 0 - μ) * v.1 + A 0 1 * v.2 = 0 := by
    have h1 : (w1 - μ * v.1) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      calc (w1 - μ * v.1) * (v.1 ^ 2 + v.2 ^ 2)
          = w1 * (v.1 ^ 2 + v.2 ^ 2) - (μ * (v.1 ^ 2 + v.2 ^ 2)) * v.1 := by ring
        _ = w1 * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w1 + v.2 * w2) * v.1 := by rw [hμ_mul]
        _ = -v.2 * (v.1 * w2 - v.2 * w1) := by ring
        _ = 0 := by rw [hcross']; ring
    have h1' : w1 - μ * v.1 = 0 := (mul_eq_zero.mp h1).resolve_right hr.ne'
    dsimp only [w1] at h1'
    linarith
  have hw2 : A 1 0 * v.1 + (A 1 1 - μ) * v.2 = 0 := by
    have h2 : (w2 - μ * v.2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      calc (w2 - μ * v.2) * (v.1 ^ 2 + v.2 ^ 2)
          = w2 * (v.1 ^ 2 + v.2 ^ 2) - (μ * (v.1 ^ 2 + v.2 ^ 2)) * v.2 := by ring
        _ = w2 * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w1 + v.2 * w2) * v.2 := by rw [hμ_mul]
        _ = v.1 * (v.1 * w2 - v.2 * w1) := by ring
        _ = 0 := by rw [hcross']; ring
    have h2' : w2 - μ * v.2 = 0 := (mul_eq_zero.mp h2).resolve_right hr.ne'
    dsimp only [w2] at h2'
    linarith
  have hdet0 : (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    have hdet_eq : (A - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
        (A 0 0 - μ) * (A 1 1 - μ) - A 0 1 * A 1 0 := by
      rw [Matrix.det_fin_two]
      simp
    rw [hdet_eq]
    have h3 : ((A 0 0 - μ) * (A 1 1 - μ) - A 0 1 * A 1 0) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      calc ((A 0 0 - μ) * (A 1 1 - μ) - A 0 1 * A 1 0) * (v.1 ^ 2 + v.2 ^ 2)
          = (((A 0 0 - μ) * v.1 + A 0 1 * v.2) * (A 1 1 - μ) -
              A 0 1 * (A 1 0 * v.1 + (A 1 1 - μ) * v.2)) * v.1 +
            ((A 0 0 - μ) * (A 1 0 * v.1 + (A 1 1 - μ) * v.2) -
              A 1 0 * ((A 0 0 - μ) * v.1 + A 0 1 * v.2)) * v.2 := by ring
        _ = 0 := by rw [hw1, hw2]; ring
    exact (mul_eq_zero.mp h3).resolve_right hr.ne'
  exact hdet hdet0

/-- Planar Hurwitz stability is invariant under orthogonal rotation conjugation. -/
lemma isHurwitz2_rotConj (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsHurwitz2 A) (φ : ℝ) :
    IsHurwitz2
      (Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]] * A *
       Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]) := by
  set R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]]
  set Rinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]]
  have htr : (Rinv * A * R).trace = A.trace := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [R, Rinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (A 0 0 + A 1 1) * Real.cos_sq_add_sin_sq φ
  have hdet : (Rinv * A * R).det = A.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have hR : R.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination Real.cos_sq_add_sin_sq φ
    have hRinv : Rinv.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [Rinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination Real.cos_sq_add_sin_sq φ
    rw [hR, hRinv, one_mul, mul_one]
  exact ⟨htr.symm ▸ hA.1, hdet.symm ▸ hA.2⟩

/-! ### Section 2: Continuous Angle Lifting, Angular Variation, and Winding Index -/

/-- Instantaneous angular velocity $\theta' = (v_1 v_2' - v_2 v_1') / (v_1^2 + v_2^2)$
of a planar curve `v` with derivative `v'`. -/
noncomputable def angularVelocity (v v' : ℝ × ℝ) : ℝ :=
  planarCross v v' / (v.1 ^ 2 + v.2 ^ 2)

/-- Total angular variation $\int_a^b \theta'(t)\,dt$ of a planar curve `v` on `[a, b]`. -/
noncomputable def angularVariation (v : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, angularVelocity (v t) (deriv v t)

/-- Continuous $C^1$ angle lifting: every nonvanishing $C^1$ planar curve `v` on `[a, b]`
admits a continuous angle function `θ` differentiable on `(a, b)` recovering
`v / ‖v‖ = (cos θ, sin θ)` whose net increment equals `angularVariation v a b`. -/
theorem exists_angleLift_of_hasDerivAt (v v' : ℝ → ℝ × ℝ) (a b : ℝ) (hab : a ≤ b)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Icc a b))
    (hne : ∀ t ∈ Icc a b, v t ≠ (0, 0)) :
    ∃ θ : ℝ → ℝ,
      ContinuousOn θ (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt θ (angularVelocity (v t) (v' t)) t) ∧
      (∀ t ∈ Icc a b,
        (v t).1 = Real.sqrt ((v t).1 ^ 2 + (v t).2 ^ 2) * Real.cos (θ t) ∧
        (v t).2 = Real.sqrt ((v t).1 ^ 2 + (v t).2 ^ 2) * Real.sin (θ t)) ∧
      θ b - θ a = angularVariation v a b := by
  set ρ : ℝ → ℝ := fun t => (v t).1 ^ 2 + (v t).2 ^ 2
  have hρ_pos : ∀ t ∈ Icc a b, 0 < ρ t := by
    intro t ht
    have hxy : (v t).1 ≠ 0 ∨ (v t).2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne t ht (Prod.ext h.1 h.2)
    dsimp only [ρ]
    rcases hxy with hx | hy <;> positivity
  have hv_cont : ContinuousOn v (Icc a b) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hv1_cont : ContinuousOn (fun t => (v t).1) (Icc a b) :=
    continuous_fst.comp_continuousOn hv_cont
  have hv2_cont : ContinuousOn (fun t => (v t).2) (Icc a b) :=
    continuous_snd.comp_continuousOn hv_cont
  have hρ_cont : ContinuousOn ρ (Icc a b) := (hv1_cont.pow 2).add (hv2_cont.pow 2)
  set ω : ℝ → ℝ := fun t => angularVelocity (v t) (v' t)
  have hω_cont : ContinuousOn ω (Icc a b) := by
    have h1' : ContinuousOn (fun t => (v' t).1) (Icc a b) := continuous_fst.comp_continuousOn hv'
    have h2' : ContinuousOn (fun t => (v' t).2) (Icc a b) := continuous_snd.comp_continuousOn hv'
    exact ((hv1_cont.mul h2').sub (hv2_cont.mul h1')).div hρ_cont
      (fun t ht => (hρ_pos t ht).ne')
  set r : ℝ → ℝ := fun t => Real.sqrt (ρ t)
  have hr_pos : ∀ t ∈ Icc a b, 0 < r t := fun t ht => Real.sqrt_pos.mpr (hρ_pos t ht)
  have hr_sq : ∀ t ∈ Icc a b, r t ^ 2 = ρ t :=
    fun t ht => Real.sq_sqrt (hρ_pos t ht).le
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hθ0_exists : ∃ θ0 : ℝ, Real.cos θ0 = (v a).1 / r a ∧ Real.sin θ0 = (v a).2 / r a := by
    have hu_sq : ((v a).1 / r a) ^ 2 + ((v a).2 / r a) ^ 2 = 1 := by
      have hrne : r a ≠ 0 := (hr_pos a ha_mem).ne'
      have hsq : r a ^ 2 = (v a).1 ^ 2 + (v a).2 ^ 2 := hr_sq a ha_mem
      rw [div_pow, div_pow, ← add_div, ← hsq, div_self (pow_ne_zero 2 hrne)]
    have hu1_mem : (v a).1 / r a ∈ Icc (-1 : ℝ) 1 := by
      have hsq : ((v a).1 / r a) ^ 2 ≤ 1 := by nlinarith [hu_sq, sq_nonneg ((v a).2 / r a)]
      constructor <;> nlinarith
    rcases Real.surjOn_cos hu1_mem with ⟨φ, hφ, hcos⟩
    have hsin_sq : Real.sin φ ^ 2 = ((v a).2 / r a) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq φ
      rw [hcos] at hcs
      linarith [hcs, hu_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_sq with hsin | hsin
    · exact ⟨φ, hcos, hsin⟩
    · refine ⟨-φ, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]
      · rw [Real.sin_neg, hsin, neg_neg]
  rcases hθ0_exists with ⟨θ0, hcos0, hsin0⟩
  set θ : ℝ → ℝ := fun t => θ0 + ∫ s in a..t, ω s
  have hω_int : IntervalIntegrable ω MeasureTheory.volume a b :=
    hω_cont.intervalIntegrable_of_Icc hab
  have hθ_cont : ContinuousOn θ (Icc a b) := by
    have hint_cont : ContinuousOn (fun t => ∫ s in a..t, ω s) (Icc a b) := by
      rw [← uIcc_of_le hab]
      exact intervalIntegral.continuousOn_primitive_interval' hω_int left_mem_uIcc
    exact continuousOn_const.add hint_cont
  have hθ_deriv : ∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t := by
    intro t ht
    have hω_int_t : IntervalIntegrable ω MeasureTheory.volume a t :=
      hω_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc (Ioo_subset_Icc_self ht)))
    have hcont_t : ContinuousAt ω t := hω_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hmeas : StronglyMeasurableAtFilter ω (𝓝 t) MeasureTheory.volume :=
      (hω_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    simpa [θ] using (intervalIntegral.integral_hasDerivAt_right hω_int_t hmeas hcont_t).const_add θ0
  set p : ℝ → ℝ := fun t => (v t).1 * Real.cos (θ t) + (v t).2 * Real.sin (θ t)
  set q : ℝ → ℝ := fun t => -(v t).1 * Real.sin (θ t) + (v t).2 * Real.cos (θ t)
  have hp_cont : ContinuousOn p (Icc a b) :=
    (hv1_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont)).add
      (hv2_cont.mul (Real.continuous_sin.comp_continuousOn hθ_cont))
  have hq_cont : ContinuousOn q (Icc a b) :=
    ((hv1_cont.neg).mul (Real.continuous_sin.comp_continuousOn hθ_cont)).add
      (hv2_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont))
  set F : ℝ → ℝ := fun t => (q t * q t) / ρ t
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hq_cont.mul hq_cont).div hρ_cont (fun t ht => (hρ_pos t ht).ne')
  have hF_deriv : ∀ t ∈ Ioo a b, HasDerivAt F 0 t := by
    intro t ht
    have ht_icc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hx : HasDerivAt (fun s => (v s).1) (v' t).1 t := (hv t ht_icc).fst
    have hy : HasDerivAt (fun s => (v s).2) (v' t).2 t := (hv t ht_icc).snd
    have hρ' : HasDerivAt ρ
        ((v' t).1 * (v t).1 + (v t).1 * (v' t).1 + ((v' t).2 * (v t).2 + (v t).2 * (v' t).2)) t
            := by
      have h := (hx.mul hx).add (hy.mul hy)
      have hfun : ((fun s => (v s).1) * (fun s => (v s).1) +
          (fun s => (v s).2) * (fun s => (v s).2)) = ρ := by
        ext s
        simp only [Pi.add_apply, Pi.mul_apply, ρ, sq]
      rw [hfun] at h
      exact h
    have hθ' : HasDerivAt θ (ω t) t := hθ_deriv t ht
    have hc' : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * ω t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hθ'
    have hs' : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * ω t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t hθ'
    have hq' : HasDerivAt q
        ((-(v' t).1 * Real.sin (θ t) + -(v t).1 * (Real.cos (θ t) * ω t)) +
          ((v' t).2 * Real.cos (θ t) + (v t).2 * (-Real.sin (θ t) * ω t))) t := by
      have h := (hx.neg.mul hs').add (hy.mul hc')
      have hfun : ((-(fun s => (v s).1)) * (fun s => Real.sin (θ s)) +
          (fun s => (v s).2) * (fun s => Real.cos (θ s))) = q := by
        ext s
        simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, q]
      rw [hfun] at h
      exact h
    have hρne : ρ t ≠ 0 := (hρ_pos t ht_icc).ne'
    have hF' := (hq'.mul hq').div hρ' hρne
    have hFfun : (q * q) / ρ = F := by
      ext s
      simp only [Pi.div_apply, Pi.mul_apply, F]
    rw [hFfun] at hF'
    have hzero :
        (((-(v' t).1 * Real.sin (θ t) + -(v t).1 * (Real.cos (θ t) * ω t) +
          ((v' t).2 * Real.cos (θ t) + (v t).2 * (-Real.sin (θ t) * ω t))) * q t +
          q t * (-(v' t).1 * Real.sin (θ t) + -(v t).1 * (Real.cos (θ t) * ω t) +
          ((v' t).2 * Real.cos (θ t) + (v t).2 * (-Real.sin (θ t) * ω t)))) * ρ t -
          (q * q) t * ((v' t).1 * (v t).1 + (v t).1 * (v' t).1 +
          ((v' t).2 * (v t).2 + (v t).2 * (v' t).2))) / ρ t ^ 2 = 0 := by
      dsimp only [Pi.mul_apply, q, ω, ρ, angularVelocity, planarCross] at hρne ⊢
      field_simp [hρne]
      ring
    rw [hzero] at hF'
    exact hF'
  have hθa : θ a = θ0 := by simp [θ]
  have hqa : q a = 0 := by
    dsimp only [q]
    rw [hθa, hcos0, hsin0]
    ring
  have hpa : p a = r a := by
    have hrne : r a ≠ 0 := (hr_pos a ha_mem).ne'
    dsimp only [p]
    rw [hθa, hcos0, hsin0]
    have hsq := hr_sq a ha_mem
    dsimp only [ρ] at hsq
    field_simp [hrne]
    linarith [hsq]
  have hFa : F a = 0 := by simp [F, hqa]
  have hq_zero : ∀ t ∈ Icc a b, q t = 0 := by
    intro t ht
    have hFt_sub : ∫ _ in a..t, (0 : ℝ) = F t - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hF_cont.mono (Icc_subset_Icc_right ht.2))
        (fun s hs => hF_deriv s (Ioo_subset_Ioo_right ht.2 hs))
        intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hFt_sub
    have hFt : F t = 0 := by linarith [hFa, hFt_sub]
    have hρne : ρ t ≠ 0 := (hρ_pos t ht).ne'
    have hqq : q t * q t = 0 := (div_eq_zero_iff.mp hFt).resolve_right hρne
    exact mul_self_eq_zero.mp hqq
  have hp_sq : ∀ t ∈ Icc a b, p t ^ 2 = ρ t := by
    intro t ht
    have hqt := hq_zero t ht
    have hsum : p t ^ 2 + q t ^ 2 = ρ t := by
      dsimp only [p, q, ρ]
      linear_combination ((v t).1 ^ 2 + (v t).2 ^ 2) * Real.cos_sq_add_sin_sq (θ t)
    rw [hqt] at hsum
    linarith
  have hp_eq : ∀ t ∈ Icc a b, p t = r t := by
    intro t ht
    have hp_pos : 0 < p t := by
      by_contra hle
      push Not at hle
      have h0_mem : (0 : ℝ) ∈ Icc (p t) (p a) := ⟨hle, by linarith [hpa, hr_pos a ha_mem]⟩
      have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
      obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc' ht.1 (hp_cont.mono hsub) h0_mem
      have hc_icc : c ∈ Icc a b := hsub hc
      have hcsq := hp_sq c hc_icc
      rw [hpc] at hcsq
      linarith [hρ_pos c hc_icc]
    have hsq : p t ^ 2 = r t ^ 2 := by rw [hp_sq t ht, hr_sq t ht]
    nlinarith [hp_pos, hr_pos t ht]
  refine ⟨θ, hθ_cont, hθ_deriv, ?_, ?_⟩
  · intro t ht
    have hpt := hp_eq t ht
    have hqt := hq_zero t ht
    constructor
    · change (v t).1 = r t * Real.cos (θ t)
      rw [← hpt]
      dsimp only [p, q] at hqt ⊢
      linear_combination -(v t).1 * Real.cos_sq_add_sin_sq (θ t) - Real.sin (θ t) * hqt
    · change (v t).2 = r t * Real.sin (θ t)
      rw [← hpt]
      dsimp only [p, q] at hqt ⊢
      linear_combination -(v t).2 * Real.cos_sq_add_sin_sq (θ t) + Real.cos (θ t) * hqt
  · dsimp only [θ, angularVariation]
    rw [intervalIntegral.integral_same, add_zero, add_sub_cancel_left]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp only [ω, (hv t ht).deriv]

/-- For any closed nonvanishing $C^1$ planar curve on `[a, b]`, the total angular variation
is an integer multiple of `2 * π`. -/
theorem exists_int_mul_two_pi_eq_angularVariation (v v' : ℝ → ℝ × ℝ) (a b : ℝ) (hab : a ≤ b)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Icc a b))
    (hne : ∀ t ∈ Icc a b, v t ≠ (0, 0))
    (hclosed : v a = v b) :
    ∃ k : ℤ, angularVariation v a b = 2 * Real.pi * k := by
  obtain ⟨θ, _, _, hθ_polar, hθ_var⟩ :=
    exists_angleLift_of_hasDerivAt v v' a b hab hv hv' hne
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hr_pos : 0 < Real.sqrt ((v a).1 ^ 2 + (v a).2 ^ 2) := by
    apply Real.sqrt_pos.mpr
    have hxy : (v a).1 ≠ 0 ∨ (v a).2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne a ha (Prod.ext h.1 h.2)
    rcases hxy with hx | hy <;> positivity
  have hcos : Real.cos (θ b) = Real.cos (θ a) := by
    have h1 := (hθ_polar a ha).1
    have h2 := (hθ_polar b hb).1
    rw [← hclosed] at h2
    exact mul_left_cancel₀ hr_pos.ne' (h2.symm.trans h1)
  have hsin : Real.sin (θ b) = Real.sin (θ a) := by
    have h1 := (hθ_polar a ha).2
    have h2 := (hθ_polar b hb).2
    rw [← hclosed] at h2
    exact mul_left_cancel₀ hr_pos.ne' (h2.symm.trans h1)
  have hcos_sub : Real.cos (θ b - θ a) = Real.cos 0 := by
    rw [Real.cos_sub, hcos, hsin, Real.cos_zero]
    linear_combination Real.cos_sq_add_sin_sq (θ a)
  rcases Real.cos_eq_cos_iff.mp hcos_sub with ⟨k, hk | hk⟩
  · refine ⟨-k, ?_⟩
    rw [← hθ_var]
    push_cast
    linarith
  · refine ⟨k, ?_⟩
    rw [← hθ_var]
    linarith

/-- Homotopy invariance of the Poincaré winding index (total angular variation) along a
$C^1$ homotopy of nonvanishing closed planar curves. -/
theorem angularVariation_homotopy_invariant (H : ℝ × ℝ → ℝ × ℝ) (a b : ℝ) (hab : a ≤ b)
    (hH : ContDiff ℝ 1 H)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, H (s, t) ≠ (0, 0))
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, a) = H (s, b)) :
    angularVariation (fun t ↦ H (0, t)) a b = angularVariation (fun t ↦ H (1, t)) a b := by
  have hderiv : ∀ s t, HasDerivAt (fun t ↦ H (s, t)) (fderiv ℝ H (s, t) (0, 1)) t := fun s t ↦
    (hH.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hfderiv : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ H p (0, 1)) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let Φ : ℝ × ℝ → ℝ := fun p ↦ angularVelocity (H p) (fderiv ℝ H p (0, 1))
  let g : ℝ → ℝ := fun s ↦ angularVariation (fun t ↦ H (s, t)) a b
  have hg_eq : ∀ s, g s = ∫ t in a..b, Φ (s, t) := fun s ↦ by
    simp only [g, angularVariation, Φ]
    congr 1 with t
    rw [(hderiv s t).deriv]
  have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦ planarCross (H p) (fderiv ℝ H p (0, 1))) := by
      unfold planarCross
      exact ((continuous_fst.comp hH.continuous).mul (continuous_snd.comp hfderiv)).sub
        ((continuous_snd.comp hH.continuous).mul (continuous_fst.comp hfderiv))
    have hden : Continuous (fun p : ℝ × ℝ ↦ (H p).1 ^ 2 + (H p).2 ^ 2) :=
      ((continuous_fst.comp hH.continuous).pow 2).add ((continuous_snd.comp hH.continuous).pow 2)
    refine hnum.continuousOn.div hden.continuousOn fun p hp ↦ ?_
    have hp_ne : H p ≠ (0, 0) := hne p.1 hp.1 p.2 hp.2
    intro h0
    apply hp_ne
    have h1 : (H p).1 = 0 := by nlinarith
    have h2 : (H p).2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  have hΦ_ucont : UniformContinuousOn Φ (Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    have hba : 0 < b - a + 1 := by linarith
    rcases Metric.uniformContinuousOn_iff.mp hΦ_ucont (ε / (b - a + 1)) (div_pos hε hba) with
      ⟨δ, hδ, hδ_spec⟩
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    have hint : ∀ u ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun t ↦ Φ (u, t)) MeasureTheory.volume a b := fun u hu ↦
      (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨hu, ht⟩)).intervalIntegrable_of_Icc hab
    rw [dist_eq_norm, hg_eq s, hg_eq s₀, ← intervalIntegral.integral_sub (hint s hs) (hint s₀ hs₀)]
    have hle : ‖∫ t in a..b, (Φ (s, t) - Φ (s₀, t))‖ ≤ (ε / (b - a + 1)) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le hab] at ht
      have ht' : t ∈ Icc a b := Set.Ioc_subset_Icc_self ht
      have hst : dist (s, t) (s₀, t) < δ := by
        simpa [Prod.dist_eq] using hdist
      exact le_of_lt (by simpa [dist_eq_norm] using hδ_spec (s, t) ⟨hs, ht'⟩ (s₀, t) ⟨hs₀, ht'⟩ hst)
    have habs : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
    rw [habs] at hle
    have hlt : (ε / (b - a + 1)) * (b - a) < (ε / (b - a + 1)) * (b - a + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos hε hba)
    rw [div_mul_cancel₀ _ hba.ne'] at hlt
    exact lt_of_le_of_lt hle hlt
  have hgv : ∀ s ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, g s = 2 * Real.pi * k := fun s hs ↦
    exists_int_mul_two_pi_eq_angularVariation (fun t ↦ H (s, t))
      (fun t ↦ fderiv ℝ H (s, t) (0, 1)) a b hab (fun t _ ↦ hderiv s t)
      (hfderiv.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t ht ↦ hne s hs t ht) (hclosed s hs)
  rcases hgv 0 ⟨le_rfl, zero_le_one⟩ with ⟨k₀, hk0⟩
  rcases hgv 1 ⟨zero_le_one, le_rfl⟩ with ⟨k₁, hk1⟩
  change g 0 = g 1
  by_contra hne_g
  have hk_ne : k₀ ≠ k₁ := fun h ↦ hne_g (by rw [hk0, hk1, h])
  have h2pi : 0 < 2 * Real.pi := by positivity
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · have hmem : 2 * Real.pi * ((k₀ : ℝ) + 1 / 2) ∈ Icc (g 0) (g 1) := by
      rw [hk0, hk1]
      have hk_le : (k₀ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
      constructor <;> nlinarith
    rcases intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hmem with ⟨s, hs, hgs⟩
    rcases hgv s hs with ⟨k, hk⟩
    have hkeq : (k : ℝ) = (k₀ : ℝ) + 1 / 2 := by nlinarith
    have h2k : (2 * k : ℤ) = 2 * k₀ + 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 2 * k₀
        + 1)
    omega
  · have hmem : 2 * Real.pi * ((k₁ : ℝ) + 1 / 2) ∈ Icc (g 1) (g 0) := by
      rw [hk0, hk1]
      have hk_le : (k₁ : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hgt
      constructor <;> nlinarith
    rcases intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hg_cont hmem with ⟨s, hs, hgs⟩
    rcases hgv s hs with ⟨k, hk⟩
    have hkeq : (k : ℝ) = (k₁ : ℝ) + 1 / 2 := by nlinarith
    have h2k : (2 * k : ℤ) = 2 * k₁ + 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 2 * k₁
        + 1)
    omega

/-- Every planar Hurwitz linear vector field has total angular variation `2 * π`
(Poincaré index `+1`) around the positively oriented unit circle. -/
theorem angularVariation_hurwitz_linear_circle (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsHurwitz2 A) :
    angularVariation
      (fun t ↦ (A 0 0 * Real.cos t + A 0 1 * Real.sin t,
                A 1 0 * Real.cos t + A 1 1 * Real.sin t)) 0 (2 * Real.pi) = 2 * Real.pi := by
  let H : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (((1 - p.1) * A 0 0 - p.1) * Real.cos p.2 + (1 - p.1) * A 0 1 * Real.sin p.2,
     (1 - p.1) * A 1 0 * Real.cos p.2 + ((1 - p.1) * A 1 1 - p.1) * Real.sin p.2)
  have hH : ContDiff ℝ 1 H := by fun_prop
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H (s, t) ≠ (0, 0) := by
    intro s hs t _ hzero
    set B : Matrix (Fin 2) (Fin 2) ℝ :=
      (1 - s) • A + s • (-(1 : Matrix (Fin 2) (Fin 2) ℝ))
    have hdet : B.det ≠ 0 :=
      isHurwitz2_det_ne_zero B (isHurwitz2_convex_neg_one A hA s hs)
    have h01 := Prod.mk.inj hzero
    have h0 : B 0 0 * Real.cos t + B 0 1 * Real.sin t = 0 := by
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, zero_ne_one, neg_zero, mul_zero, add_zero]
      linarith [h01.1]
    have h1 : B 1 0 * Real.cos t + B 1 1 * Real.sin t = 0 := by
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, one_ne_zero, neg_zero, mul_zero, add_zero]
      linarith [h01.2]
    have hcos : B.det * Real.cos t = 0 := by
      rw [Matrix.det_fin_two]
      linear_combination B 1 1 * h0 - B 0 1 * h1
    have hsin : B.det * Real.sin t = 0 := by
      rw [Matrix.det_fin_two]
      linear_combination -B 1 0 * h0 + B 0 0 * h1
    have hcos0 : Real.cos t = 0 := (mul_eq_zero.mp hcos).resolve_left hdet
    have hsin0 : Real.sin t = 0 := (mul_eq_zero.mp hsin).resolve_left hdet
    have htrig := Real.cos_sq_add_sin_sq t
    rw [hcos0, hsin0] at htrig
    norm_num at htrig
  have hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 2 * Real.pi) := by
    intro s _
    simp [H, Real.cos_two_pi, Real.sin_two_pi]
  have hhom :=
    angularVariation_homotopy_invariant H 0 (2 * Real.pi) (by positivity) hH hne hclosed
  have hH0 : (fun t ↦ H (0, t)) =
      (fun t ↦ (A 0 0 * Real.cos t + A 0 1 * Real.sin t,
                A 1 0 * Real.cos t + A 1 1 * Real.sin t)) := by
    ext t <;> simp [H]
  have hH1 : (fun t ↦ H (1, t)) = (fun t ↦ (-Real.cos t, -Real.sin t)) := by
    ext t <;> simp [H]
  rw [← hH0, hhom, hH1]
  have hvel : ∀ t : ℝ,
      angularVelocity (-Real.cos t, -Real.sin t)
        (deriv (fun t ↦ (-Real.cos t, -Real.sin t)) t) = 1 := by
    intro t
    have hd : deriv (fun t ↦ (-Real.cos t, -Real.sin t)) t = (- -Real.sin t, -Real.cos t) := by
      have hfd := ((Real.hasDerivAt_cos t).neg.hasFDerivAt.prodMk
        (Real.hasDerivAt_sin t).neg.hasFDerivAt).hasDerivAt
      simpa using hfd.deriv
    rw [hd]
    simp only [angularVelocity, planarCross]
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have hnum : -Real.cos t * -Real.cos t - -Real.sin t * - -Real.sin t = 1 := by
      linear_combination htrig
    have hden : (-Real.cos t) ^ 2 + (-Real.sin t) ^ 2 = 1 := by
      linear_combination htrig
    rw [hnum, hden, div_one]
  simp only [angularVariation, hvel, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero]

/-- Every $C^1$ planar vector field with a Hurwitz equilibrium `p₀` has total angular
variation `2 * π` (Poincaré index `+1`) on sufficiently small positively oriented circles
centered at `p₀`. -/
theorem angularVariation_hurwitz_small_circle (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (p₀ : ℝ × ℝ) (h0 : F p₀ = (0, 0)) (hH : IsHurwitz2 (planarJac F p₀)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t) ≠ (0, 0)) ∧
      angularVariation (fun t ↦ F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t))
        0 (2 * Real.pi) = 2 * Real.pi := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := planarJac F p₀
  set L : ℝ × ℝ → ℝ × ℝ :=
    fun v ↦ (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)
  have hdiff : HasFDerivAt F (fderiv ℝ F p₀) p₀ := (hF.differentiable one_ne_zero p₀).hasFDerivAt
  have hL : ∀ v : ℝ × ℝ, fderiv ℝ F p₀ v = L v := by
    intro v
    have h1 : fderiv ℝ (fun q ↦ (F q).1) p₀ =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ F p₀) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p₀ hdiff).fderiv
    have h2 : fderiv ℝ (fun q ↦ (F q).2) p₀ =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F p₀) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p₀ hdiff).fderiv
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [A, L, planarJac, h1, h2] <;> ring
  have hdet : A.det ≠ 0 := isHurwitz2_det_ne_zero A hH
  have hL_ne : ∀ t : ℝ, L (Real.cos t, Real.sin t) ≠ (0, 0) := by
    intro t ht
    have h1 : A 0 0 * Real.cos t + A 0 1 * Real.sin t = 0 := congr_arg Prod.fst ht
    have h2 : A 1 0 * Real.cos t + A 1 1 * Real.sin t = 0 := congr_arg Prod.snd ht
    have hdet_eq : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
    have hcx : A.det * Real.cos t = 0 := by
      rw [hdet_eq]
      linear_combination A 1 1 * h1 - A 0 1 * h2
    have hsy : A.det * Real.sin t = 0 := by
      rw [hdet_eq]
      linear_combination -A 1 0 * h1 + A 0 0 * h2
    have hc0 : Real.cos t = 0 := (mul_eq_zero.mp hcx).resolve_left hdet
    have hs0 : Real.sin t = 0 := (mul_eq_zero.mp hsy).resolve_left hdet
    have h1' := Real.cos_sq_add_sin_sq t
    rw [hc0, hs0] at h1'
    norm_num at h1'
  have hcont_norm : Continuous (fun t : ℝ ↦ ‖L (Real.cos t, Real.sin t)‖) := by
    refine Continuous.norm ?_
    exact ((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)).prodMk
      ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin))
  have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨t₀, _, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hpi_nonneg⟩ hcont_norm.continuousOn
  set c : ℝ := ‖L (Real.cos t₀, Real.sin t₀)‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (hL_ne t₀)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.eventually_nhds_iff.mp (hdiff.isLittleO.def (half_pos hc_pos))
  refine ⟨r₀, hr₀_pos, fun r hr ↦ ?_⟩
  rcases hr with ⟨hr_pos, hr_lt⟩
  have h_err : ∀ t : ℝ,
      ‖F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t) - r • L (Real.cos t, Real.sin t)‖ ≤
        c / 2 * r := by
    intro t
    set q : ℝ × ℝ := (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t)
    have hqp : q - p₀ = (r * Real.cos t, r * Real.sin t) := by
      ext <;> simp [q]
    have hnorm_qp : ‖q - p₀‖ ≤ r := by
      rw [hqp, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_cos_le_one t)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_right hr_pos.le (Real.abs_sin_le_one t)
    have hdist : dist q p₀ < r₀ := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm_qp hr_lt
    have hbound := hr₀ hdist
    have hfderiv_eq : fderiv ℝ F p₀ (q - p₀) = r • L (Real.cos t, Real.sin t) := by
      rw [hL, hqp]
      ext <;> simp [L] <;> ring
    have hsub : F q - F p₀ = F q := by
      rw [h0]
      ext <;> simp
    rw [hsub, hfderiv_eq] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left hnorm_qp (half_pos hc_pos).le)
  set H : ℝ × ℝ → ℝ × ℝ := fun st ↦
    (1 - st.1) • F (p₀.1 + r * Real.cos st.2, p₀.2 + r * Real.sin st.2) +
      st.1 • (r • L (Real.cos st.2, Real.sin st.2))
  have hH_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), H (s, t) ≠ (0, 0) := by
    intro s hs t ht
    set q : ℝ × ℝ := (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t)
    set w : ℝ × ℝ := r • L (Real.cos t, Real.sin t)
    have hH_eq : H (s, t) = w + (1 - s) • (F q - w) := by
      ext <;> simp [H, q, w] <;> ring
    have hw_norm : c * r ≤ ‖w‖ := by
      have hc_le : c ≤ ‖L (Real.cos t, Real.sin t)‖ := ht₀_min ht
      rw [show ‖w‖ = r * ‖L (Real.cos t, Real.sin t)‖ by
        simp [w, norm_smul, abs_of_pos hr_pos]]
      nlinarith
    have herr_norm : ‖(1 - s) • (F q - w)‖ ≤ c / 2 * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      calc (1 - s) * ‖F q - w‖
          ≤ 1 * ‖F q - w‖ := mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
        _ = ‖F q - w‖ := one_mul _
        _ ≤ c / 2 * r := h_err t
    have hpos : 0 < ‖H (s, t)‖ := by
      rw [hH_eq]
      have htri : ‖w‖ - ‖(1 - s) • (F q - w)‖ ≤ ‖w + (1 - s) • (F q - w)‖ := by
        have := norm_sub_le (w + (1 - s) • (F q - w)) ((1 - s) • (F q - w))
        simpa [add_sub_cancel_right] using this
      nlinarith
    exact norm_pos_iff.mp hpos
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa [H] using hH_ne 0 (left_mem_Icc.mpr zero_le_one) t ht
  · have hH_cd : ContDiff ℝ 1 H := by
      have h_fst : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦ st.1) := contDiff_fst
      have h_snd : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦ st.2) := contDiff_snd
      have h_cos : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦ Real.cos st.2) := Real.contDiff_cos.comp h_snd
      have h_sin : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦ Real.sin st.2) := Real.contDiff_sin.comp h_snd
      have h_circ : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦
          (p₀.1 + r * Real.cos st.2, p₀.2 + r * Real.sin st.2)) :=
        (contDiff_const.add (contDiff_const.mul h_cos)).prodMk
          (contDiff_const.add (contDiff_const.mul h_sin))
      have h_Fcirc : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦
          F (p₀.1 + r * Real.cos st.2, p₀.2 + r * Real.sin st.2)) := hF.comp h_circ
      have h_Lcirc : ContDiff ℝ 1 (fun st : ℝ × ℝ ↦ L (Real.cos st.2, Real.sin st.2)) :=
        ((contDiff_const.mul h_cos).add (contDiff_const.mul h_sin)).prodMk
          ((contDiff_const.mul h_cos).add (contDiff_const.mul h_sin))
      exact ((contDiff_const.sub h_fst).smul h_Fcirc).add
        (h_fst.smul (h_Lcirc.const_smul r))
    have hH_closed : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 2 * Real.pi) := by
      intro s _
      simp [H, Real.cos_two_pi, Real.sin_two_pi]
    have hhom :=
      angularVariation_homotopy_invariant H 0 (2 * Real.pi) hpi_nonneg hH_cd hH_ne hH_closed
    have h0_eq : (fun t ↦ H (0, t)) =
        (fun t ↦ F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t)) := by
      ext t <;> simp [H]
    have h1_eq : (fun t ↦ H (1, t)) = (fun t ↦ r • L (Real.cos t, Real.sin t)) := by
      ext t <;> simp [H]
    rw [h0_eq, h1_eq] at hhom
    rw [hhom]
    have hscale :
        angularVariation (fun t ↦ r • L (Real.cos t, Real.sin t)) 0 (2 * Real.pi) =
        angularVariation (fun t ↦ L (Real.cos t, Real.sin t)) 0 (2 * Real.pi) := by
      unfold angularVariation
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hderiv_r :
          deriv (fun τ ↦ r • L (Real.cos τ, Real.sin τ)) t =
            r • deriv (fun τ ↦ L (Real.cos τ, Real.sin τ)) t := by
        have hdiff_L : DifferentiableAt ℝ (fun τ ↦ L (Real.cos τ, Real.sin τ)) t := by
          refine DifferentiableAt.prodMk ?_ ?_
          · exact ((differentiableAt_const _).mul (Real.differentiableAt_cos)).add
              ((differentiableAt_const _).mul (Real.differentiableAt_sin))
          · exact ((differentiableAt_const _).mul (Real.differentiableAt_cos)).add
              ((differentiableAt_const _).mul (Real.differentiableAt_sin))
        exact deriv_const_smul r hdiff_L
      rw [hderiv_r]
      set v := L (Real.cos t, Real.sin t)
      set v' := deriv (fun τ ↦ L (Real.cos τ, Real.sin τ)) t
      simp only [angularVelocity, planarCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
      have hnum : r * v.1 * (r * v'.2) - r * v.2 * (r * v'.1) =
          r ^ 2 * (v.1 * v'.2 - v.2 * v'.1) := by ring
      have hden : (r * v.1) ^ 2 + (r * v.2) ^ 2 = r ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hr2]
    rw [hscale]
    exact angularVariation_hurwitz_linear_circle A hH

/-- If `F` is $C^1$ and nonvanishing on the star-shaped cone from `q₀` over a closed $C^1$
loop `γ`, then the total angular variation of `F ∘ γ` is `0`. -/
theorem angularVariation_eq_zero_of_starShaped_nonvanishing (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ 1 γ) (a b : ℝ) (hab : a ≤ b)
    (hclosed : γ a = γ b) (q₀ : ℝ × ℝ)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b,
      F (q₀ + s • (γ t - q₀)) ≠ (0, 0)) :
    angularVariation (F ∘ γ) a b = 0 := by
  let H : ℝ × ℝ → ℝ × ℝ := fun p ↦ F (q₀ + p.1 • (γ p.2 - q₀))
  have hH : ContDiff ℝ 1 H :=
    hF.comp (contDiff_const.add (contDiff_fst.smul ((hγ.comp contDiff_snd).sub contDiff_const)))
  have hhom := angularVariation_homotopy_invariant H a b hab hH hne
    (fun s _ ↦ by simp only [H, hclosed])
  have h1 : (fun t ↦ H (1, t)) = F ∘ γ := by
    funext t
    simp [H]
  have h0 : (fun t ↦ H (0, t)) = fun _ ↦ F q₀ := by
    funext t
    simp [H]
  rw [h0, h1] at hhom
  rw [← hhom]
  simp [angularVariation, angularVelocity, planarCross]

/-! ### Section 3: Planar Orbits, ω-Limit Sets, and Poincaré-Bendixson Trichotomy -/

/-- A curve `γ : ℝ → ℝ × ℝ` is a planar orbit of the vector field `F` if
`γ'(t) = F (γ t)` for all `t : ℝ`. -/
def IsPlanarOrbit (F : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt γ (F (γ t)) t

/-- The $\omega$-limit set of a planar curve `γ`, consisting of all cluster points of
`γ t` as `t → +∞`. -/
def omegaLimitSet (γ : ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | MapClusterPt p atTop γ}

/-- A planar curve `γ` escapes to infinity if `‖γ t‖ → +∞` as `t → +∞`. -/
def EscapesToInfinity (γ : ℝ → ℝ × ℝ) : Prop :=
  Tendsto (fun t ↦ ‖γ t‖) atTop atTop

/-- The $\omega$-limit set of a planar curve is empty if and only if the curve escapes to
infinity. -/
theorem omegaLimitSet_empty_iff_escapesToInfinity (γ : ℝ → ℝ × ℝ) :
    omegaLimitSet γ = ∅ ↔ EscapesToInfinity γ := by
  constructor
  · intro hempty
    by_contra hnot
    unfold EscapesToInfinity at hnot
    rw [Filter.tendsto_atTop_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨R, hR⟩
    have hne : (atTop ⊓ 𝓟 (γ ⁻¹' Metric.closedBall (0 : ℝ × ℝ) R)).NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro U hU
      rcases Filter.mem_atTop_sets.mp hU with ⟨a, ha⟩
      rcases hR a with ⟨t, ht, hlt⟩
      exact ⟨t, ha t ht, by simp [Metric.mem_closedBall, dist_zero_right, hlt.le]⟩
    have hle : Filter.map γ (atTop ⊓ 𝓟 (γ ⁻¹' Metric.closedBall (0 : ℝ × ℝ) R)) ≤
        𝓟 (Metric.closedBall (0 : ℝ × ℝ) R) := by
      rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
      exact inf_le_right
    rcases (isCompact_closedBall (0 : ℝ × ℝ) R).exists_clusterPt hle with ⟨p, _, hp⟩
    have hmem : p ∈ omegaLimitSet γ := hp.mono (Filter.map_mono inf_le_left)
    rw [hempty] at hmem
    exact hmem
  · intro hesc
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    rcases Filter.tendsto_atTop_atTop.mp hesc (‖p‖ + 1) with ⟨a, ha⟩
    have hball : Metric.ball p 1 ∈ 𝓝 p := Metric.ball_mem_nhds p zero_lt_one
    have hfar : {q : ℝ × ℝ | ‖p‖ + 1 ≤ ‖q‖} ∈ Filter.map γ atTop :=
      Filter.mem_map.mpr (Filter.mem_of_superset (Filter.Ici_mem_atTop a) (fun t ht ↦ ha t ht))
    have hinter : Metric.ball p 1 ∩ {q : ℝ × ℝ | ‖p‖ + 1 ≤ ‖q‖} ∈ 𝓝 p ⊓ Filter.map γ atTop :=
      Filter.inter_mem_inf hball hfar
    have : (𝓝 p ⊓ Filter.map γ atTop).NeBot := hp
    rcases Filter.nonempty_of_mem hinter with ⟨q, hqball, hqfar⟩
    rw [Metric.mem_ball, dist_eq_norm] at hqball
    simp only [Set.mem_ofPred_eq] at hqfar
    have htri := norm_add_le (q - p) p
    rw [sub_add_cancel] at htri
    linarith

/-- A continuous planar curve whose $\omega$-limit set is a singleton `{p₀}` necessarily
converges to `p₀` as `t → +∞` (by connectedness / intermediate value theorem on spheres). -/
theorem tendsto_of_continuous_omegaLimitSet_eq_singleton (γ : ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ)
    (hγ : Continuous γ) (hω : omegaLimitSet γ = {p₀}) :
    Tendsto γ atTop (𝓝 p₀) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨r, hr, hfar⟩
  rw [Filter.frequently_atTop] at hfar
  have hp₀ : MapClusterPt p₀ atTop γ := by
    have : p₀ ∈ omegaLimitSet γ := by rw [hω]; exact Set.mem_singleton p₀
    exact this
  have hnear : ∀ a : ℝ, ∃ b ≥ a, dist (γ b) p₀ < r / 2 := by
    have hfreq := (mapClusterPt_iff_frequently.mp hp₀) (Metric.ball p₀ (r / 2))
      (Metric.ball_mem_nhds p₀ (half_pos hr))
    rw [Filter.frequently_atTop] at hfreq
    simpa [Metric.mem_ball] using hfreq
  have hcont : Continuous (fun t ↦ dist (γ t) p₀) := hγ.dist continuous_const
  have hex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ dist (γ t) p₀ = r / 2 := by
    intro n
    rcases hnear n with ⟨t₁, ht₁, hlt⟩
    rcases hfar t₁ with ⟨t₂, ht₁₂, hge⟩
    have hmem : r / 2 ∈ Icc (dist (γ t₁) p₀) (dist (γ t₂) p₀) := ⟨by linarith, by linarith⟩
    rcases intermediate_value_Icc ht₁₂ hcont.continuousOn hmem with ⟨t, ht, hdist⟩
    exact ⟨t, le_trans ht₁ ht.1, hdist⟩
  choose u hu_ge hu_dist using hex
  have hu_top : Tendsto u atTop atTop :=
    tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop
  have hK : IsCompact (Metric.sphere p₀ (r / 2)) :=
    (isCompact_closedBall p₀ (r / 2)).of_isClosed_subset
      Metric.isClosed_sphere Metric.sphere_subset_closedBall
  rcases hK.tendsto_subseq (fun n ↦ Metric.mem_sphere.mpr (hu_dist n)) with
    ⟨q, hq_sph, φ, hφ, hq_tend⟩
  have hq_mem : q ∈ omegaLimitSet γ := by
    change ClusterPt q (map γ atTop)
    rw [ClusterPt]
    have hle1 : map (fun n ↦ γ (u (φ n))) atTop ≤ 𝓝 q := hq_tend
    have hle2 : map (fun n ↦ γ (u (φ n))) atTop ≤ map γ atTop := by
      change map (γ ∘ (u ∘ φ)) atTop ≤ map γ atTop
      rw [← Filter.map_map]
      exact Filter.map_mono (hu_top.comp hφ.tendsto_atTop)
    exact Filter.neBot_of_le (le_inf hle1 hle2)
  rw [hω, Set.mem_singleton_iff] at hq_mem
  rw [hq_mem, Metric.mem_sphere, dist_self] at hq_sph
  linarith

/-- Planar Poincaré-Bendixson trichotomy for globally injective $C^1$ Hurwitz vector fields:
every orbit either converges to the unique equilibrium `p₀`, escapes to infinity, or has a
regular $\omega$-limit point; moreover, no nonconstant periodic orbit exists anywhere. -/
theorem planar_orbit_trichotomy_of_hurwitz_injective (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hinj : Function.Injective F) (p₀ : ℝ × ℝ) (h0 : F p₀ = (0, 0))
    (γ : ℝ → ℝ × ℝ) (hγ : IsPlanarOrbit F γ) :
    (Tendsto γ atTop (𝓝 p₀) ∨ EscapesToInfinity γ ∨
      ∃ q ∈ omegaLimitSet γ, F q ≠ (0, 0)) ∧
    ¬ ∃ (η : ℝ → ℝ × ℝ) (T : ℝ),
      0 < T ∧ Function.Periodic η T ∧ (¬ ∃ c, ∀ t, η t = c) ∧ IsPlanarOrbit F η := by
  constructor
  · by_cases hEsc : EscapesToInfinity γ
    · exact Or.inr (Or.inl hEsc)
    · by_cases hReg : ∃ q ∈ omegaLimitSet γ, F q ≠ (0, 0)
      · exact Or.inr (Or.inr hReg)
      · left
        push Not at hReg
        have hne : (omegaLimitSet γ).Nonempty := by
          rw [← Set.ne_empty_iff_nonempty]
          intro hempty
          exact hEsc ((omegaLimitSet_empty_iff_escapesToInfinity γ).mp hempty)
        have hω : omegaLimitSet γ = {p₀} := by
          ext q
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hq
            exact hinj ((hReg q hq).trans h0.symm)
          · rintro rfl
            rcases hne with ⟨r, hr⟩
            have hrq : r = q := hinj ((hReg r hr).trans h0.symm)
            rwa [← hrq]
        have hcont : Continuous γ :=
          continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
        exact tendsto_of_continuous_omegaLimitSet_eq_singleton γ p₀ hcont hω
  · exact no_periodicOrbit_of_hurwitz F hF hH

/-! ### Section 4: Liouville's Formula and Shifted-Hurwitz Ray Obstructions -/

/-- Liouville's determinant formula for a $2 \times 2$ matrix variational ODE
`M'(t) = A(t) M(t)` with `M(0) = 1`: `det (M t) = exp (∫ s in 0..t, tr (A s))`. -/
theorem det_eq_exp_integral_trace_of_variationalODE
    (M A : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hM0 : M 0 = 1)
    (hode : ∀ t (i j : Fin 2), HasDerivAt (fun s ↦ M s i j) ((A t * M t) i j) t)
    (htr : Continuous (fun t ↦ (A t).trace)) (t : ℝ) :
    (M t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
  set g : ℝ → ℝ := fun u ↦ (M u).det * Real.exp (-(∫ s in (0 : ℝ)..u, (A s).trace))
  have hdet : ∀ u : ℝ, HasDerivAt (fun s ↦ (M s).det) ((A u).trace * (M u).det) u := by
    intro u
    have h1 := ((hode u 0 0).mul (hode u 1 1)).sub ((hode u 0 1).mul (hode u 1 0))
    have hfun : (fun s ↦ (M s).det) =
        fun s ↦ M s 0 0 * M s 1 1 - M s 0 1 * M s 1 0 := by
      ext s
      exact Matrix.det_fin_two (M s)
    rw [hfun]
    convert h1 using 1
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hg : ∀ u : ℝ, HasDerivAt g 0 u := by
    intro u
    have hI : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..s, (A x).trace) ((A u).trace) u :=
      intervalIntegral.integral_hasDerivAt_right (htr.intervalIntegrable 0 u)
        (htr.stronglyMeasurableAtFilter _ _) htr.continuousAt
    have hexp : HasDerivAt (fun s ↦ Real.exp (-(∫ x in (0 : ℝ)..s, (A x).trace)))
        (Real.exp (-(∫ x in (0 : ℝ)..u, (A x).trace)) * -(A u).trace) u :=
      hI.neg.exp
    convert (hdet u).mul hexp using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hg u).differentiableAt) (fun u ↦ (hg u).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, hM0]
  have hgt : (M t).det * Real.exp (-(∫ s in (0 : ℝ)..t, (A s).trace)) = 1 := by
    simpa [g, hg0] using hconst
  calc
    (M t).det = (M t).det * 1 := (mul_one _).symm
    _ = (M t).det * (Real.exp (-(∫ s in (0 : ℝ)..t, (A s).trace)) *
          Real.exp (∫ s in (0 : ℝ)..t, (A s).trace)) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ = ((M t).det * Real.exp (-(∫ s in (0 : ℝ)..t, (A s).trace))) *
          Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
      ring
    _ = Real.exp (∫ s in (0 : ℝ)..t, (A s).trace) := by
      rw [hgt, one_mul]

/-- Shifted-Hurwitz secant obstruction under nonpositive diagonal Jacobian entries:
for all distinct `p ≠ q` and all `μ ≥ 0`, `F q - F p ≠ μ • (q - p)`. -/
theorem no_pos_secant_of_hurwitz_nonpos_diag (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (h00 : ∀ p, planarJac F p 0 0 ≤ 0) (h11 : ∀ p, planarJac F p 1 1 ≤ 0)
    (p q : ℝ × ℝ) (hpq : p ≠ q) (μ : ℝ) (hμ : 0 ≤ μ) :
    F q - F p ≠ μ • (q - p) := by
  set G : ℝ × ℝ → ℝ × ℝ := fun x ↦ F x - μ • x
  have hG : ContDiff ℝ 1 G := hF.sub (contDiff_id.const_smul μ)
  have hjac : ∀ x, planarJac G x = planarJac F x - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x
    have hf1 : HasFDerivAt (fun q ↦ (F q).1) (fderiv ℝ (fun q ↦ (F q).1) x) x :=
      ((hF.differentiable one_ne_zero x).fst).hasFDerivAt
    have hf2 : HasFDerivAt (fun q ↦ (F q).2) (fderiv ℝ (fun q ↦ (F q).2) x) x :=
      ((hF.differentiable one_ne_zero x).snd).hasFDerivAt
    have hg1 : fderiv ℝ (fun q ↦ (G q).1) x =
        fderiv ℝ (fun q ↦ (F q).1) x - μ • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hf1.sub ((hasFDerivAt_fst).const_smul μ)).fderiv
    have hg2 : fderiv ℝ (fun q ↦ (G q).2) x =
        fderiv ℝ (fun q ↦ (F q).2) x - μ • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      (hf2.sub ((hasFDerivAt_snd).const_smul μ)).fderiv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarJac, hg1, hg2]
  have hHG : ∀ x, IsHurwitz2 (planarJac G x) := by
    intro x
    rw [hjac x]
    exact isHurwitz2_sub_smul _ (hH x) μ hμ
  have hG00 : ∀ x, planarJac G x 0 0 ≤ 0 := by
    intro x
    rw [hjac x]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [h00 x]
  have hG11 : ∀ x, planarJac G x 1 1 ≤ 0 := by
    intro x
    rw [hjac x]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [h11 x]
  have hinj : Function.Injective G :=
    injective_of_hurwitz_nonpos_diag G hG hHG hG00 hG11
  intro hsec
  rw [smul_sub] at hsec
  have hGeq : G q = G p := by
    dsimp only [G]
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact hsec
  exact hpq (hinj hGeq).symm

/-- Shifted-Hurwitz secant obstruction under nonvanishing off-diagonal Jacobian product:
for all distinct `p ≠ q` and all `μ ≥ 0`, `F q - F p ≠ μ • (q - p)`. -/
theorem no_pos_secant_of_hurwitz_offdiag_ne_zero (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hoff : ∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0)
    (p q : ℝ × ℝ) (hpq : p ≠ q) (μ : ℝ) (hμ : 0 ≤ μ) :
    F q - F p ≠ μ • (q - p) := by
  set G : ℝ × ℝ → ℝ × ℝ := fun x ↦ F x - μ • x
  have hG : ContDiff ℝ 1 G := hF.sub (contDiff_id.const_smul μ)
  have hjac : ∀ x, planarJac G x = planarJac F x - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro x
    have hFx : DifferentiableAt ℝ F x := hF.differentiable (by norm_num) x
    have hG1 : fderiv ℝ (fun q ↦ (G q).1) x =
        fderiv ℝ (fun q ↦ (F q).1) x - μ • ContinuousLinearMap.fst ℝ ℝ ℝ := by
      have h1 : HasFDerivAt (fun q ↦ (F q).1) (fderiv ℝ (fun q ↦ (F q).1) x) x :=
        hFx.fst.hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (μ • q).1)
          (μ • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul μ
      exact (h1.sub h2).fderiv
    have hG2 : fderiv ℝ (fun q ↦ (G q).2) x =
        fderiv ℝ (fun q ↦ (F q).2) x - μ • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      have h1 : HasFDerivAt (fun q ↦ (F q).2) (fderiv ℝ (fun q ↦ (F q).2) x) x :=
        hFx.snd.hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ (μ • q).2)
          (μ • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul μ
      exact (h1.sub h2).fderiv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planarJac, hG1, hG2]
  have hG_H : ∀ x, IsHurwitz2 (planarJac G x) := fun x ↦ by
    rw [hjac x]
    exact isHurwitz2_sub_smul _ (hH x) μ hμ
  have hG_off : ∀ x, planarJac G x 0 1 * planarJac G x 1 0 ≠ 0 := fun x ↦ by
    rw [hjac x]
    simpa using hoff x
  have hinj : Function.Injective G :=
    olech_meisters_injective_of_hurwitz G hG hG_H (Or.inr hG_off)
  intro hsec
  apply hpq
  apply hinj
  dsimp only [G]
  rw [smul_sub] at hsec
  exact (sub_eq_sub_iff_sub_eq_sub.mpr hsec).symm

/-- Polar-angle monotonicity on outward orbits: if `F` has no nonnegative secant eigenvalues
and `F p₀ = 0`, then at any time along an orbit `γ` away from `p₀` where the squared radial
distance is nondecreasing, the polar angular cross product `planarCross (γ t - p₀) (F (γ t))`
cannot vanish. -/
theorem polar_cross_ne_zero_of_radius_nondecreasing (F : ℝ × ℝ → ℝ × ℝ) (p₀ : ℝ × ℝ)
    (h0 : F p₀ = (0, 0))
    (hsec : ∀ p q, p ≠ q → ∀ μ : ℝ, 0 ≤ μ → F q - F p ≠ μ • (q - p))
    (γ : ℝ → ℝ × ℝ) (hγ : IsPlanarOrbit F γ) (t : ℝ) (hne : γ t ≠ p₀)
    (hrad : 0 ≤ deriv (fun s ↦ (γ s - p₀).1 ^ 2 + (γ s - p₀).2 ^ 2) t) :
    planarCross (γ t - p₀) (F (γ t)) ≠ 0 := by
  intro hcross
  have h1 : HasDerivAt (fun s ↦ (γ s - p₀).1) (F (γ t)).1 t :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)).sub_const p₀.1
  have h2 : HasDerivAt (fun s ↦ (γ s - p₀).2) (F (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ t)).sub_const p₀.2
  have h1sq : HasDerivAt (fun s ↦ (γ s - p₀).1 ^ 2)
      ((F (γ t)).1 * (γ t - p₀).1 + (γ t - p₀).1 * (F (γ t)).1) t := by
    simpa only [sq] using h1.fun_mul h1
  have h2sq : HasDerivAt (fun s ↦ (γ s - p₀).2 ^ 2)
      ((F (γ t)).2 * (γ t - p₀).2 + (γ t - p₀).2 * (F (γ t)).2) t := by
    simpa only [sq] using h2.fun_mul h2
  have hderiv := h1sq.fun_add h2sq
  rw [hderiv.deriv] at hrad
  set v : ℝ × ℝ := γ t - p₀
  set w : ℝ × ℝ := F (γ t)
  have hdot : 0 ≤ planarDot v w := by
    dsimp only [planarDot]
    linarith
  have hv : v ≠ (0, 0) := sub_ne_zero.mpr hne
  have hr : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have hxy : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    rcases hxy with hx | hy <;> positivity
  set μ : ℝ := planarDot v w / (v.1 ^ 2 + v.2 ^ 2)
  have hμ : 0 ≤ μ := div_nonneg hdot hr.le
  have hμ_mul : μ * (v.1 ^ 2 + v.2 ^ 2) = v.1 * w.1 + v.2 * w.2 := by
    dsimp only [μ, planarDot]
    exact div_mul_cancel₀ _ hr.ne'
  have hcross' : v.1 * w.2 - v.2 * w.1 = 0 := hcross
  have hw1 : w.1 - μ * v.1 = 0 := by
    have hmul : (w.1 - μ * v.1) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      calc (w.1 - μ * v.1) * (v.1 ^ 2 + v.2 ^ 2)
          = w.1 * (v.1 ^ 2 + v.2 ^ 2) - (μ * (v.1 ^ 2 + v.2 ^ 2)) * v.1 := by ring
        _ = w.1 * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w.1 + v.2 * w.2) * v.1 := by rw [hμ_mul]
        _ = -v.2 * (v.1 * w.2 - v.2 * w.1) := by ring
        _ = 0 := by rw [hcross']; ring
    exact (mul_eq_zero.mp hmul).resolve_right hr.ne'
  have hw2 : w.2 - μ * v.2 = 0 := by
    have hmul : (w.2 - μ * v.2) * (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      calc (w.2 - μ * v.2) * (v.1 ^ 2 + v.2 ^ 2)
          = w.2 * (v.1 ^ 2 + v.2 ^ 2) - (μ * (v.1 ^ 2 + v.2 ^ 2)) * v.2 := by ring
        _ = w.2 * (v.1 ^ 2 + v.2 ^ 2) - (v.1 * w.1 + v.2 * w.2) * v.2 := by rw [hμ_mul]
        _ = v.1 * (v.1 * w.2 - v.2 * w.1) := by ring
        _ = 0 := by rw [hcross']; ring
    exact (mul_eq_zero.mp hmul).resolve_right hr.ne'
  apply hsec p₀ (γ t) hne.symm μ hμ
  rw [h0]
  change w - 0 = μ • v
  rw [sub_zero]
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linarith
  · simp only [Prod.smul_snd, smul_eq_mul]
    linarith

/-- Inflection-speed obstruction for planar Hurwitz vector fields: along any regular orbit
of a $C^1$ Hurwitz field, at any time where the squared speed `‖F (γ t)‖²` is nondecreasing,
the trajectory angular velocity cannot vanish. -/
theorem angularVelocity_ne_zero_of_speed_nondecreasing (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (γ : ℝ → ℝ × ℝ) (hγ : IsPlanarOrbit F γ) (t : ℝ) (hne : F (γ t) ≠ (0, 0))
    (hspd : 0 ≤ deriv (fun s ↦ (F (γ s)).1 ^ 2 + (F (γ s)).2 ^ 2) t) :
    angularVelocity (F (γ t)) (deriv (F ∘ γ) t) ≠ 0 := by
  intro hzero
  set v : ℝ × ℝ := F (γ t)
  set A : Matrix (Fin 2) (Fin 2) ℝ := planarJac F (γ t)
  set w : ℝ × ℝ := (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)
  have hFd : DifferentiableAt ℝ F (γ t) :=
    (hF.differentiable (by norm_num)).differentiableAt
  have hw : fderiv ℝ F (γ t) v = w :=
    (planarJac_mulVec_eq_fderiv F (γ t) hFd v).symm
  have hFg : HasDerivAt (F ∘ γ) w t :=
    hw ▸ hFd.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hderiv : deriv (F ∘ γ) t = w := hFg.deriv
  have h1 : HasDerivAt (fun s ↦ (F (γ s)).1) w.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hFg
  have h2 : HasDerivAt (fun s ↦ (F (γ s)).2) w.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hFg
  have hsq : deriv (fun s ↦ (F (γ s)).1 ^ 2 + (F (γ s)).2 ^ 2) t = 2 * planarDot v w := by
    have hd : HasDerivAt (fun s ↦ (F (γ s)).1 ^ 2 + (F (γ s)).2 ^ 2)
        ((w.1 * v.1 + v.1 * w.1) + (w.2 * v.2 + v.2 * w.2)) t := by
      simp_rw [sq]
      exact (h1.mul h1).add (h2.mul h2)
    rw [hd.deriv]
    dsimp [planarDot, v]
    ring
  have hdot_nonneg : 0 ≤ planarDot v w := by linarith
  have hr : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    have hxy : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rcases hxy with hx | hy <;> positivity
  have hcross : planarCross v w = 0 := by
    rw [hderiv, angularVelocity] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right hr.ne'
  have hdot_neg : planarDot v w < 0 :=
    isHurwitz2_dot_neg_of_cross_eq_zero A (hH (γ t)) v hne hcross
  linarith

/-! ### Section 5: Half-Reeb Components and Exclusion Theorems -/

/-- Geometric data of a planar half-Reeb component for a vector field `F` along a
horizontal transversal segment `[a, b] × {0}` (`a < 0 < b`) with tangency at `(0, 0)`,
entering flux on `(0, b]`, exiting flux on `[a, 0)`, a $C^1$ transition map `τ`,
positive transit time `T` diverging as `x → b⁻`, and flow `Φ` with variational matrix `J`. -/
structure HalfReebComponent (F : ℝ × ℝ → ℝ × ℝ) where
  /-- Left endpoint of the horizontal transversal segment. -/
  a : ℝ
  /-- Right endpoint of the horizontal transversal segment. -/
  b : ℝ
  /-- The tangency point `0` lies strictly between `a` and `b`. -/
  ha : a < 0
  /-- The tangency point `0` lies strictly between `a` and `b`. -/
  hb : 0 < b
  /-- Entering transversal condition on `(0, b]`. -/
  h_enter : ∀ x ∈ Ioc (0 : ℝ) b, 0 < (F (x, 0)).2
  /-- Exiting transversal condition on `[a, 0)`. -/
  h_exit : ∀ x ∈ Ico a (0 : ℝ), (F (x, 0)).2 < 0
  /-- Tangency condition at the origin `(0, 0)`. -/
  h_tang : (F (0, 0)).2 = 0 ∧ (F (0, 0)).1 ≠ 0
  /-- Return/transition map sending entry abscissa `x ∈ (0, b)` to exit abscissa `τ x ∈ (a, 0)`. -/
  τ : ℝ → ℝ
  /-- Positive transit time from `(x, 0)` to `(τ x, 0)`. -/
  T : ℝ → ℝ
  /-- Transition map image lies in `(a, 0)`. -/
  hτ_mem : ∀ x ∈ Ioo (0 : ℝ) b, τ x ∈ Ioo a 0
  /-- Transit time is strictly positive on `(0, b)`. -/
  hT_pos : ∀ x ∈ Ioo (0 : ℝ) b, 0 < T x
  /-- Transition map is differentiable on `(0, b)`. -/
  hτ_diff : ∀ x ∈ Ioo (0 : ℝ) b, DifferentiableAt ℝ τ x
  /-- Transit time is differentiable on `(0, b)`. -/
  hT_diff : ∀ x ∈ Ioo (0 : ℝ) b, DifferentiableAt ℝ T x
  /-- Unbounded escape of transit time as `x → b⁻`. -/
  hT_escape : Tendsto T (𝓝[<] b) atTop
  /-- Planar flow family associated to `F` on the half-Reeb component. -/
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  /-- Flow initial condition `Φ 0 p = p`. -/
  hΦ_zero : ∀ p, Φ 0 p = p
  /-- Flow curves are orbits of `F`. -/
  hΦ_ode : ∀ p, IsPlanarOrbit F (fun t ↦ Φ t p)
  /-- Flow connects entry `(x, 0)` to exit `(τ x, 0)` at time `T x`. -/
  hΦ_return : ∀ x ∈ Ioo (0 : ℝ) b, Φ (T x) (x, 0) = (τ x, 0)
  /-- Spatial variational matrix `J x t = D_p Φ(t, (x, 0))` along the trajectory from `(x, 0)`. -/
  J : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  /-- Variational matrix starts at the identity `1`. -/
  hJ_zero : ∀ x ∈ Ioo (0 : ℝ) b, J x 0 = 1
  /-- Variational matrix satisfies the linearized variational ODE along `Φ t (x, 0)`. -/
  hJ_ode : ∀ x ∈ Ioo (0 : ℝ) b, ∀ t (i j : Fin 2),
    HasDerivAt (fun s ↦ J x s i j) ((planarJac F (Φ t (x, 0)) * J x t) i j) t
  /-- Chain rule along the return locus: `(τ' x, 0) = T' x • F(τ x, 0) + J x (T x) (1, 0)`. -/
  h_return_deriv : ∀ x ∈ Ioo (0 : ℝ) b,
    (deriv τ x, (0 : ℝ)) =
      deriv T x • F (τ x, 0) + (J x (T x) 0 0, J x (T x) 1 0)
  /-- Invariance of the vector field under the linearized flow:
  `J x (T x) * F (x, 0) = F (τ x, 0)`. -/
  hJ_F : ∀ x ∈ Ioo (0 : ℝ) b,
    (J x (T x) 0 0 * (F (x, 0)).1 + J x (T x) 0 1 * (F (x, 0)).2,
     J x (T x) 1 0 * (F (x, 0)).1 + J x (T x) 1 1 * (F (x, 0)).2) = F (τ x, 0)

/-- Poincaré-Liouville transition-flux identity for a half-Reeb component:
`τ'(x) * F₂(τ(x), 0) = F₂(x, 0) * exp (∫ s in 0..T(x), div F (Φ s (x, 0)))`. -/
theorem halfReeb_transition_deriv_mul_flux_eq (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (C : HalfReebComponent F) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) C.b) :
    deriv C.τ x * (F (C.τ x, 0)).2 =
      (F (x, 0)).2 * Real.exp (∫ s in (0 : ℝ)..C.T x, planarDiv F (C.Φ s (x, 0))) := by
  have hret := C.h_return_deriv x hx
  have h1 : deriv C.τ x = deriv C.T x * (F (C.τ x, 0)).1 + C.J x (C.T x) 0 0 := by
    simpa using congrArg Prod.fst hret
  have h2 : (0 : ℝ) = deriv C.T x * (F (C.τ x, 0)).2 + C.J x (C.T x) 1 0 := by
    simpa using congrArg Prod.snd hret
  have hJF := C.hJ_F x hx
  have hf1 : C.J x (C.T x) 0 0 * (F (x, 0)).1 + C.J x (C.T x) 0 1 * (F (x, 0)).2 =
      (F (C.τ x, 0)).1 := by
    simpa using congrArg Prod.fst hJF
  have hf2 : C.J x (C.T x) 1 0 * (F (x, 0)).1 + C.J x (C.T x) 1 1 * (F (x, 0)).2 =
      (F (C.τ x, 0)).2 := by
    simpa using congrArg Prod.snd hJF
  have h_alg : deriv C.τ x * (F (C.τ x, 0)).2 = (F (x, 0)).2 * (C.J x (C.T x)).det := by
    rw [Matrix.det_fin_two]
    calc deriv C.τ x * (F (C.τ x, 0)).2
        = deriv C.τ x * (F (C.τ x, 0)).2 - (0 : ℝ) * (F (C.τ x, 0)).1 := by ring
      _ = (deriv C.T x * (F (C.τ x, 0)).1 + C.J x (C.T x) 0 0) * (F (C.τ x, 0)).2 -
          (deriv C.T x * (F (C.τ x, 0)).2 + C.J x (C.T x) 1 0) * (F (C.τ x, 0)).1 := by
        rw [← h1, ← h2]
      _ = C.J x (C.T x) 0 0 * (F (C.τ x, 0)).2 - C.J x (C.T x) 1 0 * (F (C.τ x, 0)).1 := by
        ring
      _ = C.J x (C.T x) 0 0 *
            (C.J x (C.T x) 1 0 * (F (x, 0)).1 + C.J x (C.T x) 1 1 * (F (x, 0)).2) -
          C.J x (C.T x) 1 0 *
            (C.J x (C.T x) 0 0 * (F (x, 0)).1 + C.J x (C.T x) 0 1 * (F (x, 0)).2) := by
        rw [← hf1, ← hf2]
      _ = (F (x, 0)).2 *
            (C.J x (C.T x) 0 0 * C.J x (C.T x) 1 1 -
              C.J x (C.T x) 0 1 * C.J x (C.T x) 1 0) := by
        ring
  have hΦ_cont : Continuous (fun t ↦ C.Φ t (x, 0)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (C.hΦ_ode (x, 0) t).continuousAt
  have htr_cont : Continuous (fun t ↦ (planarJac F (C.Φ t (x, 0))).trace) := by
    have hF1 : Continuous (fderiv ℝ (fun q ↦ (F q).1)) :=
      (contDiff_fst.comp hF).continuous_fderiv (by simp)
    have hF2 : Continuous (fderiv ℝ (fun q ↦ (F q).2)) :=
      (contDiff_snd.comp hF).continuous_fderiv (by simp)
    have htr_p : Continuous (fun p ↦ (planarJac F p).trace) := by
      simp only [Matrix.trace_fin_two, planarJac, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact (hF1.clm_apply continuous_const).add (hF2.clm_apply continuous_const)
    exact htr_p.comp hΦ_cont
  have hdet := det_eq_exp_integral_trace_of_variationalODE
    (C.J x) (fun t ↦ planarJac F (C.Φ t (x, 0))) (C.hJ_zero x hx) (C.hJ_ode x hx)
    htr_cont (C.T x)
  rw [h_alg, hdet]
  rfl

/-- Strict flux contraction and monotonicity of the transition map for a half-Reeb component
of any $C^1$ divergence-negative planar vector field: on `(0, b)`, `τ'(x) < 0` and
`0 < τ'(x) * F₂(τ(x), 0) < F₂(x, 0)`. -/
theorem halfReeb_flux_strict_contraction (F : ℝ × ℝ → ℝ × ℝ) (hF : ContDiff ℝ 1 F)
    (hdiv : ∀ p, planarDiv F p < 0) (C : HalfReebComponent F)
    (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) C.b) :
    deriv C.τ x < 0 ∧
    0 < deriv C.τ x * (F (C.τ x, 0)).2 ∧
    deriv C.τ x * (F (C.τ x, 0)).2 < (F (x, 0)).2 := by
  have h_eq := halfReeb_transition_deriv_mul_flux_eq F hF C x hx
  have hT : 0 < C.T x := C.hT_pos x hx
  have hΦ_cont : Continuous (fun s ↦ C.Φ s (x, 0)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (C.hΦ_ode (x, 0) t).continuousAt
  have hdiv_cont : Continuous (planarDiv F) := by
    have h_fun : planarDiv F = fun p ↦
        fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).1) p (1, 0) +
        fderiv ℝ (fun q : ℝ × ℝ ↦ (F q).2) p (0, 1) :=
      funext (planarDiv_eq_add F)
    rw [h_fun]
    exact (((contDiff_fst.comp hF).continuous_fderiv (by simp)).clm_apply continuous_const).add
      (((contDiff_snd.comp hF).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcont : Continuous (fun s ↦ planarDiv F (C.Φ s (x, 0))) :=
    hdiv_cont.comp hΦ_cont
  have h_int_pos : 0 < ∫ s in (0 : ℝ)..C.T x, -planarDiv F (C.Φ s (x, 0)) :=
    intervalIntegral.integral_pos hT hcont.neg.continuousOn
      (fun s _ ↦ (neg_pos.mpr (hdiv _)).le)
      ⟨C.T x / 2, ⟨by linarith, by linarith⟩, neg_pos.mpr (hdiv _)⟩
  rw [intervalIntegral.integral_neg] at h_int_pos
  have h_int_neg : (∫ s in (0 : ℝ)..C.T x, planarDiv F (C.Φ s (x, 0))) < 0 := by linarith
  have hexp_pos : 0 < Real.exp (∫ s in (0 : ℝ)..C.T x, planarDiv F (C.Φ s (x, 0))) :=
    Real.exp_pos _
  have hexp_lt : Real.exp (∫ s in (0 : ℝ)..C.T x, planarDiv F (C.Φ s (x, 0))) < 1 :=
    Real.exp_lt_one_iff.mpr h_int_neg
  have hFx : 0 < (F (x, 0)).2 := C.h_enter x ⟨hx.1, hx.2.le⟩
  have hFτ : (F (C.τ x, 0)).2 < 0 := C.h_exit (C.τ x) ⟨(C.hτ_mem x hx).1.le, (C.hτ_mem x hx).2⟩
  have hprod_pos : 0 < deriv C.τ x * (F (C.τ x, 0)).2 := by
    rw [h_eq]
    exact mul_pos hFx hexp_pos
  have hprod_lt : deriv C.τ x * (F (C.τ x, 0)).2 < (F (x, 0)).2 := by
    rw [h_eq]
    nlinarith
  exact ⟨by nlinarith, hprod_pos, hprod_lt⟩

/-- Index obstruction for planar Hurwitz vector fields: no closed $C^1$ loop `γ` that is
star-shaped contractible in `{p | F p ≠ 0}` can be $C^1$-homotopic in `{p | F p ≠ 0}` to
any sufficiently small positively oriented circle around a Hurwitz equilibrium `p₀`. -/
theorem no_halfReeb_enclosing_equilibrium_of_hurwitz (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (p₀ : ℝ × ℝ) (h0 : F p₀ = (0, 0))
    (hH : IsHurwitz2 (planarJac F p₀)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      ∀ (γ : ℝ → ℝ × ℝ), ContDiff ℝ 1 γ → γ 0 = γ (2 * Real.pi) →
      (∃ q₀ : ℝ × ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
        F (q₀ + s • (γ t - q₀)) ≠ (0, 0)) →
      ¬ ∃ H : ℝ × ℝ → ℝ × ℝ,
        ContDiff ℝ 1 H ∧
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), F (H (s, t)) ≠ (0, 0)) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 2 * Real.pi)) ∧
        (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), H (0, t) = γ t) ∧
        (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
          H (1, t) = (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t)) := by
  obtain ⟨r₀, hr₀, hcirc⟩ := angularVariation_hurwitz_small_circle F hF p₀ h0 hH
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr γ hγ hclosed ⟨q₀, hq₀⟩ ⟨H, hH_cd, hH_ne, hH_closed, hH0, hH1⟩
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcongr : ∀ (u v : ℝ → ℝ × ℝ), (∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), u t = v t) →
      angularVariation u 0 (2 * Real.pi) = angularVariation v 0 (2 * Real.pi) := by
    intro u v huv
    dsimp only [angularVariation]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_pt : ∀ᵐ t : ℝ, t ≠ 2 * Real.pi := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne_pt] with t ht hmem
    rw [Set.uIoc_of_le h2pi] at hmem
    have hmem_oo : t ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    have heq : u =ᶠ[𝓝 t] v :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem_oo.1 hmem_oo.2)
        (fun s hs ↦ huv s ⟨hs.1.le, hs.2.le⟩)
    rw [huv t ⟨hmem_oo.1.le, hmem_oo.2.le⟩, heq.deriv_eq]
  have h_zero : angularVariation (F ∘ γ) 0 (2 * Real.pi) = 0 :=
    angularVariation_eq_zero_of_starShaped_nonvanishing F hF γ hγ 0 (2 * Real.pi) h2pi
      hclosed q₀ hq₀
  have h_hom :
      angularVariation (fun t ↦ (F ∘ H) (0, t)) 0 (2 * Real.pi) =
        angularVariation (fun t ↦ (F ∘ H) (1, t)) 0 (2 * Real.pi) :=
    angularVariation_homotopy_invariant (F ∘ H) 0 (2 * Real.pi) h2pi (hF.comp hH_cd) hH_ne
      (fun s hs ↦ congrArg F (hH_closed s hs))
  have h_lhs :
      angularVariation (fun t ↦ (F ∘ H) (0, t)) 0 (2 * Real.pi) =
        angularVariation (F ∘ γ) 0 (2 * Real.pi) :=
    hcongr _ _ (fun t ht ↦ congrArg F (hH0 t ht))
  have h_rhs :
      angularVariation (fun t ↦ (F ∘ H) (1, t)) 0 (2 * Real.pi) =
        angularVariation (fun t ↦ F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t))
          0 (2 * Real.pi) :=
    hcongr _ _ (fun t ht ↦ congrArg F (hH1 t ht))
  have h_val :
      angularVariation (fun t ↦ F (p₀.1 + r * Real.cos t, p₀.2 + r * Real.sin t))
        0 (2 * Real.pi) = 2 * Real.pi :=
    (hcirc r hr).2
  linarith [Real.pi_pos]

/-- Secant/opposing-chord obstruction for planar Hurwitz vector fields: if `F` is $C^1$
Hurwitz with either nonpositive diagonal Jacobian entries or nonvanishing off-diagonal
Jacobian product, then `F` admits no pair of distinct points `p ≠ q` with opposing
collinear vectors `F p = -c₁ • (q - p)` and `F q = c₂ • (q - p)` (`c₁, c₂ ≥ 0`). -/
theorem no_halfReeb_opposing_chord_of_hurwitz (F : ℝ × ℝ → ℝ × ℝ)
    (hF : ContDiff ℝ 1 F) (hH : ∀ p, IsHurwitz2 (planarJac F p))
    (hdiag : ((∀ p, planarJac F p 0 0 ≤ 0) ∧ (∀ p, planarJac F p 1 1 ≤ 0)) ∨
             (∀ p, planarJac F p 0 1 * planarJac F p 1 0 ≠ 0))
    (p q : ℝ × ℝ) (hpq : p ≠ q) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ¬ (F p = (-c₁) • (q - p) ∧ F q = c₂ • (q - p)) := by
  rintro ⟨hp, hq⟩
  have hsec : F q - F p = (c₁ + c₂) • (q - p) := by
    rw [hq, hp, neg_smul, sub_neg_eq_add, ← add_smul, add_comm]
  have hμ : 0 ≤ c₁ + c₂ := add_nonneg hc₁ hc₂
  rcases hdiag with ⟨h00, h11⟩ | hoff
  · exact no_pos_secant_of_hurwitz_nonpos_diag F hF hH h00 h11 p q hpq (c₁ + c₂) hμ hsec
  · exact no_pos_secant_of_hurwitz_offdiag_ne_zero F hF hH hoff p q hpq (c₁ + c₂) hμ hsec

end PaperLib.Analysis.ODE.MarkusYamabeFdn.HalfReebExclusion
