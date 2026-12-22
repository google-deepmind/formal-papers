module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Homogenization
public import PaperLib.Optimization.Conic.RealZeroPolynomial
public import Mathlib.Topology.Connected.Basic

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.PolyaSchur.Basic
import Mathlib.Topology.Sequences

/-!
# Real-Zero Polynomials, Directional Hyperbolicity, and Half-Plane Stability

Extends `PaperLib.Optimization.Conic.RealZeroPolynomial` with complex-ray stability
characterizations, directional hyperbolicity without homogeneity assumptions, connected-component
identifications for rigidly convex sets, and bivariate half-plane stability along nonvanishing
rays under standard Lean axioms,

- `MvPolynomial.IsRealZero.im_eq_zero_of_aeval_eq_zero`,
  `MvPolynomial.isRealZero_iff_forall_aeval_im_eq_zero`,
  `MvPolynomial.IsRealZero.eval_zero_ne_zero`, `MvPolynomial.IsRealZero.ne_zero`,
  `MvPolynomial.not_isRealZero_zero`, `MvPolynomial.isRealZero_one`,
  `MvPolynomial.isRealZero_C_iff`, `MvPolynomial.isRealZero_prod`,
  `MvPolynomial.isRealZero_one_add_linear`, `MvPolynomial.isRealZero_one_add_X`,
  `MvPolynomial.IsRealZero.aeval_linear`.
-:
  `MvPolynomial.IsHyperbolicInDir`, `MvPolynomial.isHyperbolicInDir_def`,
  `MvPolynomial.isHyperbolicInDir_iff`, `MvPolynomial.IsHyperbolicInDir.eval_ne_zero`,
  `MvPolynomial.IsHyperbolicInDir.ne_zero`,
  `MvPolynomial.isHalfPlaneStable_map_real_iff_forall_pos_isHyperbolicInDir`,
  `MvPolynomial.isHyperbolicInDir_optionNone_iff_isRealZero_dehomogenize`.
-
  `MvPolynomial.IsRealZero.openRigidlyConvexSet_eq_connectedComponentIn`,
  `MvPolynomial.IsRealZero.rigidlyConvexSet_eq_closure_connectedComponentIn`,
  `MvPolynomial.openRigidlyConvexSet_one_add_X`, `MvPolynomial.rigidlyConvexSet_one_add_X`.
-
  `MvPolynomial.isHalfPlaneStable_bivariate_of_realZero_ray`.

## References

* Alejandro González Nevado, *Guessing sequences of eigenvectors for LMPs defining spectrahedral
  relaxations of Eulerian rigidly convex sets*, arXiv:2507.18434 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Complex-Ray Characterization and Closure Properties of Real-Zero Polynomials -/

section RealZeroComplex

variable {σ : Type*}

private lemma algebraMap_real_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private lemma aeval_ofReal_eq_coe_eval (x : σ → ℝ) (p : MvPolynomial σ ℝ) :
    aeval (fun i ↦ (x i : ℂ)) p = (eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private lemma conj_aeval_complex (z : σ → ℂ) (p : MvPolynomial σ ℝ) :
    starRingEnd ℂ (aeval z p) = aeval (fun i ↦ starRingEnd ℂ (z i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private lemma eval_map_real_eq_aeval (z : σ → ℂ) (p : MvPolynomial σ ℝ) :
    eval z (p.map (algebraMap ℝ ℂ)) = aeval z p := by
  rw [eval_map, ← aeval_def]

private lemma aeval_aeval_real_complex {τ : Type*} (g : σ → MvPolynomial τ ℝ) (b : τ → ℂ)
    (p : MvPolynomial σ ℝ) :
    aeval b (aeval g p) = aeval (fun i ↦ aeval b (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X f i hf => simp [hf]

private lemma aeval_ne_zero_of_splits_im_pos {f : Polynomial ℝ} (hf0 : f ≠ 0) (hf : f.Splits)
    {z : ℂ} (hz : 0 < z.im) : Polynomial.aeval z f ≠ 0 := by
  rw [hf.eq_prod_roots, map_mul, Polynomial.aeval_C]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)) ?_
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
    refine mul_ne_zero (fun h0 ↦ ?_) ih
    simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_real_complex] at h0
    have him := congrArg Complex.im h0
    simp at him
    linarith

/-- Every complex root `z` along a real ray `x ↦ z • a` of a real-zero polynomial is real. -/
theorem IsRealZero.im_eq_zero_of_aeval_eq_zero {p : MvPolynomial σ ℝ} (hp : p.IsRealZero)
    (a : σ → ℝ) (z : ℂ) (hz : aeval (fun i ↦ z * (a i : ℂ)) p = 0) : z.im = 0 := by
  have hray : Polynomial.aeval z (rayPoly p a) = 0 := by
    rw [aeval_complex_rayPoly]
    simpa [mul_comm] using hz
  by_contra hzim
  rcases lt_or_gt_of_ne hzim with hneg | hpos
  · have hconj_pos : 0 < (starRingEnd ℂ z).im := by simp [hneg]
    have hconj0 : Polynomial.aeval (starRingEnd ℂ z) (rayPoly p a) = 0 := by
      rw [Polynomial.aeval_conj, hray, map_zero]
    exact aeval_ne_zero_of_splits_im_pos
      (hp.rayPoly_ne_zero a) (hp.rayPoly_splits a) hconj_pos hconj0
  · exact aeval_ne_zero_of_splits_im_pos
      (hp.rayPoly_ne_zero a) (hp.rayPoly_splits a) hpos hray

/-- Complex-ray characterization of `IsRealZero`: `p.IsRealZero` iff `0 < eval 0 p` and every
complex zero along every real ray has zero imaginary part. -/
theorem isRealZero_iff_forall_aeval_im_eq_zero {p : MvPolynomial σ ℝ} :
    p.IsRealZero ↔
      0 < eval 0 p ∧
        ∀ (a : σ → ℝ) (z : ℂ), aeval (fun i ↦ z * (a i : ℂ)) p = 0 → z.im = 0 := by
  refine ⟨fun hp ↦ ⟨hp.eval_zero_pos, fun a z hz ↦ hp.im_eq_zero_of_aeval_eq_zero a z hz⟩,
    fun ⟨hp0, h⟩ ↦ isRealZero_iff.mpr ⟨hp0, fun x ↦ ?_⟩⟩
  rw [← Polynomial.isRealHyperbolic_iff_splits]
  refine Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz h0 ↦ ?_
  rw [aeval_complex_rayPoly] at h0
  have h0' : aeval (fun i ↦ z * (x i : ℂ)) p = 0 := by simpa [mul_comm] using h0
  have him := h x z h0'
  linarith

/-- Every real-zero polynomial is nonvanishing at the origin: `eval 0 p ≠ 0`. -/
theorem IsRealZero.eval_zero_ne_zero {p : MvPolynomial σ ℝ} (hp : p.IsRealZero) :
    eval 0 p ≠ 0 :=
  hp.eval_zero_pos.ne'

/-- Every real-zero polynomial is nonzero. -/
theorem IsRealZero.ne_zero {p : MvPolynomial σ ℝ} (hp : p.IsRealZero) : p ≠ 0 := by
  rintro rfl
  exact hp.eval_zero_ne_zero (by simp)

/-- The zero polynomial is not real-zero. -/
theorem not_isRealZero_zero : ¬ (0 : MvPolynomial σ ℝ).IsRealZero :=
  fun h ↦ h.ne_zero rfl

/-- The constant polynomial `1` is real-zero. -/
theorem isRealZero_one : (1 : MvPolynomial σ ℝ).IsRealZero :=
  isRealZero_iff.mpr ⟨by simp, fun x ↦ by
    rw [show (1 : MvPolynomial σ ℝ) = C 1 from rfl, rayPoly_C]
    exact Polynomial.Splits.C 1⟩

/-- A constant polynomial `C c` is real-zero if and only if `0 < c`. -/
theorem isRealZero_C_iff {c : ℝ} : (C c : MvPolynomial σ ℝ).IsRealZero ↔ 0 < c :=
  ⟨fun hc ↦ by simpa using hc.eval_zero_pos,
    fun hc ↦ isRealZero_iff.mpr
      ⟨by simpa using hc, fun x ↦ by rw [rayPoly_C]; exact Polynomial.Splits.C c⟩⟩

/-- A finite product of real-zero polynomials is real-zero. -/
theorem isRealZero_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ)
    (hf : ∀ i ∈ s, (f i).IsRealZero) : (∏ i ∈ s, f i).IsRealZero := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRealZero_one : (1 : MvPolynomial σ ℝ).IsRealZero)
  | insert i s his ih =>
    rw [Finset.prod_insert his]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every affine-linear polynomial `1 + ∑ i ∈ s, C (c i) * X i` with constant term `1` is
real-zero. -/
theorem isRealZero_one_add_linear (c : σ → ℝ) {s : Finset σ} :
    (1 + ∑ i ∈ s, C (c i) * X i).IsRealZero := by
  rw [isRealZero_iff_forall_aeval_im_eq_zero]
  refine ⟨by simp, fun a z hz ↦ ?_⟩
  rw [map_add, map_one, map_sum] at hz
  have hsum : ∑ i ∈ s, (aeval fun j ↦ z * (a j : ℂ)) (C (c i) * X i) =
      z * ((∑ i ∈ s, c i * a i : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, aeval_C, aeval_X, Complex.ofReal_mul]
    rw [algebraMap_real_complex]
    ring
  rw [hsum] at hz
  set L : ℝ := ∑ i ∈ s, c i * a i
  have hL : L ≠ 0 := by
    rintro hL0
    rw [hL0, Complex.ofReal_zero, mul_zero, add_zero] at hz
    exact one_ne_zero hz
  have hz_eq : z = ((-L⁻¹ : ℝ) : ℂ) := by
    have hmul : z * (L : ℂ) = -1 := eq_neg_of_add_eq_zero_right hz
    have hL_c : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    rw [Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp [hL_c]
    linear_combination hmul
  rw [hz_eq, Complex.ofReal_im]

/-- For every indeterminate `X i`, the affine polynomial `1 + X i` is real-zero. -/
theorem isRealZero_one_add_X (i : σ) : (1 + X i : MvPolynomial σ ℝ).IsRealZero := by
  simpa using isRealZero_one_add_linear (fun _ ↦ (1 : ℝ)) (s := {i})

private lemma eval_aeval_linear_apply {τ : Type*} [Fintype τ] (M : σ → τ → ℝ)
    (p : MvPolynomial σ ℝ) (x : τ → ℝ) :
    eval x (aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p) =
      eval (fun i ↦ ∑ j : τ, M i j * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

/-- **Linear pullback invariance of real-zero polynomials**: pulling back a real-zero polynomial
along any real linear map `X i ↦ ∑ j : τ, C (M i j) * X j` produces a real-zero polynomial. -/
theorem IsRealZero.aeval_linear {τ : Type*} [Fintype τ] {p : MvPolynomial σ ℝ} (hp : p.IsRealZero)
    (M : σ → τ → ℝ) :
    (aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p).IsRealZero := by
  let q : MvPolynomial τ ℝ := aeval (fun i ↦ ∑ j : τ, C (M i j) * X j) p
  rw [isRealZero_iff]
  refine ⟨?_, fun b ↦ ?_⟩
  · have h0 : eval (0 : τ → ℝ) q = eval 0 p := by
      rw [eval_aeval_linear_apply]
      exact congrArg (fun v ↦ eval v p) (funext fun i ↦ by simp)
    rw [h0]
    exact hp.eval_zero_pos
  · let a : σ → ℝ := fun i ↦ ∑ j : τ, M i j * b j
    have hray : rayPoly q b = rayPoly p a := Polynomial.funext fun s ↦ by
      rw [eval_rayPoly, eval_rayPoly, eval_aeval_linear_apply]
      refine congrArg (fun v ↦ eval v p) (funext fun i ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hray]
    exact hp.rayPoly_splits a

end RealZeroComplex

/-! ### 2. Directional Hyperbolicity, Real Stability, and Dehomogenization -/

section Hyperbolic

variable {σ : Type*}

private lemma aeval_mul_eq_pow_mul {τ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {d : ℕ} {φ : MvPolynomial τ R} (hφ : φ.IsHomogeneous d) (t : S) (x : τ → S) :
    aeval (fun i ↦ t * x i) φ = t ^ d * aeval x φ := by
  classical
  rw [← φ.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  have hpow : ∏ a ∈ s.support, (t * x a) ^ s a =
      (∏ a ∈ s.support, t ^ s a) * ∏ a ∈ s.support, x a ^ s a := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ mul_pow t (x a) (s a)
  rw [hpow, Finset.prod_pow_eq_pow_sum, ← hφ.degree_eq_sum_deg_support hs]
  ring

/-- A real multivariate polynomial `p : MvPolynomial σ ℝ` is *hyperbolic in direction `e`* if
`eval e p ≠ 0` and for every `a : σ → ℝ`, every complex root `z : ℂ` of `p(a - z • e) = 0` is
real (`z.im = 0`). -/
def IsHyperbolicInDir (p : MvPolynomial σ ℝ) (e : σ → ℝ) : Prop :=
  eval e p ≠ 0 ∧
    ∀ (a : σ → ℝ) (z : ℂ), aeval (fun i ↦ (a i : ℂ) - z * (e i : ℂ)) p = 0 → z.im = 0

/-- Definitional expansion of `MvPolynomial.IsHyperbolicInDir`. -/
theorem isHyperbolicInDir_def (p : MvPolynomial σ ℝ) (e : σ → ℝ) :
    p.IsHyperbolicInDir e =
      (eval e p ≠ 0 ∧
        ∀ (a : σ → ℝ) (z : ℂ),
          aeval (fun i ↦ (a i : ℂ) - z * (e i : ℂ)) p = 0 → z.im = 0) := by
  rfl

@[simp, grind =]
theorem isHyperbolicInDir_iff {p : MvPolynomial σ ℝ} {e : σ → ℝ} :
    p.IsHyperbolicInDir e ↔
      eval e p ≠ 0 ∧
        ∀ (a : σ → ℝ) (z : ℂ),
          aeval (fun i ↦ (a i : ℂ) - z * (e i : ℂ)) p = 0 → z.im = 0 := by
  rfl

/-- Directional hyperbolicity in direction `e` implies `eval e p ≠ 0`. -/
theorem IsHyperbolicInDir.eval_ne_zero {p : MvPolynomial σ ℝ} {e : σ → ℝ}
    (hp : p.IsHyperbolicInDir e) : eval e p ≠ 0 := hp.1

/-- Every directionally hyperbolic polynomial is nonzero. -/
theorem IsHyperbolicInDir.ne_zero {p : MvPolynomial σ ℝ} {e : σ → ℝ}
    (hp : p.IsHyperbolicInDir e) : p ≠ 0 := by
  rintro rfl
  exact hp.1 (by simp)

/-- **Equivalence of homogeneous real upper-half-plane stability and positive-orthant
hyperbolicity**: for a degree-`d` homogeneous real polynomial `p : MvPolynomial σ ℝ`, its
complexification `p.map (algebraMap ℝ ℂ)` is upper-half-plane stable if and only if `p` is
hyperbolic in every strictly positive direction `e : σ → ℝ` (`∀ i, 0 < e i`). -/
theorem isHalfPlaneStable_map_real_iff_forall_pos_isHyperbolicInDir {d : ℕ} {p : MvPolynomial σ ℝ}
    (hphom : p.IsHomogeneous d) :
    (p.map (algebraMap ℝ ℂ)).IsHalfPlaneStable ↔
      ∀ e : σ → ℝ, (∀ i, 0 < e i) → p.IsHyperbolicInDir e := by
  refine ⟨fun hp e he ↦ ⟨?_, fun a z hz ↦ ?_⟩, fun h ↦ ?_⟩
  · intro he0
    have hI := hp.eval_ne_zero (z := fun i ↦ Complex.I * (e i : ℂ)) fun i ↦ by
      simp [he i]
    rw [eval_map_real_eq_aeval, aeval_mul_eq_pow_mul hphom, aeval_ofReal_eq_coe_eval, he0,
      Complex.ofReal_zero, mul_zero] at hI
    exact hI rfl
  · by_contra hzim
    rcases lt_or_gt_of_ne hzim with hneg | hpos
    · refine hp.eval_ne_zero (z := fun i ↦ (a i : ℂ) - z * (e i : ℂ)) (fun i ↦ ?_) ?_
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
          zero_sub]
        nlinarith [he i]
      · rwa [eval_map_real_eq_aeval]
    · have hconj : aeval (fun i ↦ (a i : ℂ) - starRingEnd ℂ z * (e i : ℂ)) p = 0 := by
        have hc := conj_aeval_complex (fun i ↦ (a i : ℂ) - z * (e i : ℂ)) p
        rw [hz, map_zero] at hc
        simpa using hc.symm
      refine hp.eval_ne_zero (z := fun i ↦ (a i : ℂ) - starRingEnd ℂ z * (e i : ℂ))
        (fun i ↦ ?_) ?_
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.conj_im,
          Complex.ofReal_re, mul_zero, zero_sub, neg_mul]
        linarith [mul_pos hpos (he i)]
      · rwa [eval_map_real_eq_aeval]
  · refine isHalfPlaneStable_iff.mpr ⟨?_, fun z hz ↦ ?_⟩
    · intro h0
      have hp0 : p = 0 := by
        ext m
        have hm := congrArg (fun q ↦ q.coeff m) h0
        simpa [coeff_map] using hm
      exact (h (fun _ ↦ 1) (fun _ ↦ one_pos)).ne_zero hp0
    · intro hev
      rw [eval_map_real_eq_aeval] at hev
      let a : σ → ℝ := fun i ↦ (z i).re
      let e : σ → ℝ := fun i ↦ (z i).im
      have hz_eq : z = fun i ↦ (a i : ℂ) - (-Complex.I) * (e i : ℂ) := by
        ext i
        dsimp [a, e]
        have hreim := Complex.re_add_im (z i)
        linear_combination -hreim
      rw [hz_eq] at hev
      have him := (h e hz).2 a (-Complex.I) hev
      simp at him

/-- **Directional hyperbolicity along `(1, 0)` and real-zero dehomogenization**: for a degree-`d`
homogeneous polynomial `P : MvPolynomial (Option σ) ℝ`, `0 < eval (1, 0) P` and `P` is hyperbolic
in direction `Option.elim' 1 0` if and only if its affine dehomogenization
`aeval (Option.elim' (1 : MvPolynomial σ ℝ) X) P` is a real-zero polynomial. -/
theorem isHyperbolicInDir_optionNone_iff_isRealZero_dehomogenize {d : ℕ}
    {P : MvPolynomial (Option σ) ℝ} (hPhom : P.IsHomogeneous d) :
    0 < eval (Option.elim' 1 0) P ∧ P.IsHyperbolicInDir (Option.elim' 1 0) ↔
      (aeval (Option.elim' (1 : MvPolynomial σ ℝ) X) P).IsRealZero := by
  set q : MvPolynomial σ ℝ := aeval (Option.elim' (1 : MvPolynomial σ ℝ) X) P
  have haeval_q : ∀ x : σ → ℂ, aeval x q = aeval (Option.elim' 1 x) P := fun x ↦ by
    dsimp [q]
    rw [aeval_aeval_real_complex]
    congr 1; ext (_ | i) <;> simp
  have heval0 : eval 0 q = eval (Option.elim' 1 0) P := by
    apply Complex.ofReal_injective
    rw [← aeval_ofReal_eq_coe_eval, ← aeval_ofReal_eq_coe_eval]
    simpa [show (fun _ : σ ↦ ((0 : σ → ℝ) _ : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero,
      show (fun k : Option σ ↦ ((Option.elim' (1 : ℝ) (0 : σ → ℝ) k : ℝ) : ℂ)) =
          Option.elim' 1 0 from funext fun k ↦ by cases k <;> simp] using haeval_q 0
  rw [isRealZero_iff_forall_aeval_im_eq_zero]
  refine ⟨fun ⟨hPpos, hP⟩ ↦ ⟨heval0 ▸ hPpos, fun b z hz ↦ ?_⟩,
    fun ⟨hq0, hq⟩ ↦ ⟨heval0 ▸ hq0, heval0 ▸ hq0.ne', fun a z hz ↦ ?_⟩⟩
  · by_contra hzim
    have hzne : z ≠ 0 := fun h0 ↦ hzim (by simp [h0])
    have hP0 : aeval (fun k : Option σ ↦
        ((Option.elim' (0 : ℝ) b k : ℝ) : ℂ) -
          (-z⁻¹) * ((Option.elim' (1 : ℝ) (0 : σ → ℝ) k : ℝ) : ℂ)) P = 0 := by
      have heq : aeval (fun k : Option σ ↦
          ((Option.elim' (0 : ℝ) b k : ℝ) : ℂ) -
            (-z⁻¹) * ((Option.elim' (1 : ℝ) (0 : σ → ℝ) k : ℝ) : ℂ)) P =
          (z⁻¹) ^ d * aeval (fun i : σ ↦ z * (b i : ℂ)) q := by
        rw [haeval_q, ← aeval_mul_eq_pow_mul hPhom z⁻¹]
        have hfun : (fun k : Option σ ↦
            ((Option.elim' (0 : ℝ) b k : ℝ) : ℂ) -
              (-z⁻¹) * ((Option.elim' (1 : ℝ) (0 : σ → ℝ) k : ℝ) : ℂ)) =
            fun k ↦ z⁻¹ * Option.elim' 1 (fun i ↦ z * (b i : ℂ)) k := by
          ext (_ | i)
          · simp
          · simp only [Option.elim'_some, Pi.zero_apply, Complex.ofReal_zero, mul_zero, sub_zero]
            field_simp [hzne]
        rw [hfun]
      rw [heq, hz, mul_zero]
    have him0 := hP.2 (Option.elim' 0 b) (-z⁻¹) hP0
    rw [Complex.neg_im, Complex.inv_im, neg_eq_zero, div_eq_zero_iff] at him0
    exact him0.elim (fun h1 ↦ hzim (neg_eq_zero.mp h1)) fun h2 ↦
      hzne (Complex.normSq_eq_zero.mp h2)
  · set w : ℂ := (a none : ℂ) - z
    rw [show (z.im = 0 ↔ w.im = 0) by dsimp [w]; simp]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have heq : aeval (fun k : Option σ ↦
          (a k : ℂ) - z * ((Option.elim' (1 : ℝ) (0 : σ → ℝ) k : ℝ) : ℂ)) P =
          w ^ d * aeval (fun i : σ ↦ w⁻¹ * (a (some i) : ℂ)) q := by
        rw [haeval_q, ← aeval_mul_eq_pow_mul hPhom w]
        congr 1; ext (_ | i)
        · simp [w]
        · simp [mul_inv_cancel_left₀ hw0]
      rw [heq, mul_eq_zero] at hz
      have hwinv := hq (fun i ↦ a (some i)) w⁻¹ (hz.resolve_left (pow_ne_zero d hw0))
      rw [Complex.inv_im, div_eq_zero_iff] at hwinv
      exact hwinv.elim neg_eq_zero.mp fun h2 ↦ absurd (Complex.normSq_eq_zero.mp h2) hw0

end Hyperbolic

/-! ### 3. Connected-Component Characterization of Rigidly Convex Sets -/

section ConnectedComponent

variable {σ : Type*}

/-- **Connected-component characterization of the open rigidly convex set**: for every real-zero
polynomial `p : MvPolynomial σ ℝ`, `p.openRigidlyConvexSet` coincides with the connected component
of the origin `0` in the nonvanishing locus `{x : σ → ℝ | eval x p ≠ 0}`. -/
theorem IsRealZero.openRigidlyConvexSet_eq_connectedComponentIn {p : MvPolynomial σ ℝ}
    (hp : p.IsRealZero) :
    p.openRigidlyConvexSet = connectedComponentIn {x : σ → ℝ | eval x p ≠ 0} 0 := by
  classical
  set U : Set (σ → ℝ) := {x : σ → ℝ | eval x p ≠ 0}
  set C : Set (σ → ℝ) := p.openRigidlyConvexSet
  have hCU : C ⊆ U := fun x hx ↦ (eval_pos_of_mem_openRigidlyConvexSet hp hx).ne'
  refine Set.Subset.antisymm
    ((convex_openRigidlyConvexSet hp).isPreconnected.subset_connectedComponentIn
      (zero_mem_openRigidlyConvexSet hp) hCU) ?_
  set D : Set (σ → ℝ) := connectedComponentIn U 0
  have hDU : D ⊆ U := connectedComponentIn_subset U 0
  have hUC : U ∩ closure C ⊆ C := by
    rintro x ⟨hxU, hxcl⟩
    rw [closure_openRigidlyConvexSet hp, mem_rigidlyConvexSet_iff] at hxcl
    rw [show C = p.openRigidlyConvexSet from rfl, mem_openRigidlyConvexSet_iff]
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simpa [U] using hxU
    · exact hxcl s ⟨hs.1, hlt⟩
  have hD_cov : D ⊆ C ∪ (closure C)ᶜ := fun x hxD ↦
    if hxcl : x ∈ closure C then Or.inl (hUC ⟨hDU hxD, hxcl⟩) else Or.inr hxcl
  have hD_disj : ¬ (D ∩ (closure C)ᶜ).Nonempty := fun hne ↦ by
    obtain ⟨_, -, hxC, hxcompl⟩ := isPreconnected_connectedComponentIn C (closure C)ᶜ
      (isOpen_openRigidlyConvexSet hp) isClosed_closure.isOpen_compl hD_cov
      ⟨0, mem_connectedComponentIn hp.eval_zero_ne_zero, zero_mem_openRigidlyConvexSet hp⟩ hne
    exact hxcompl (subset_closure hxC)
  exact fun x hxD ↦ (hD_cov hxD).elim id fun hxcompl ↦ absurd ⟨x, hxD, hxcompl⟩ hD_disj

/-- **Connected-component closure characterization of `rigidlyConvexSet`**: for every real-zero
polynomial `p : MvPolynomial σ ℝ`, `p.rigidlyConvexSet` is the closure of the connected component
of `0` in `{x : σ → ℝ | eval x p ≠ 0}`. -/
theorem IsRealZero.rigidlyConvexSet_eq_closure_connectedComponentIn {p : MvPolynomial σ ℝ}
    (hp : p.IsRealZero) :
    p.rigidlyConvexSet = closure (connectedComponentIn {x : σ → ℝ | eval x p ≠ 0} 0) := by
  rw [← hp.openRigidlyConvexSet_eq_connectedComponentIn, closure_openRigidlyConvexSet hp]

/-- Explicit witness: for any `i : σ`, `openRigidlyConvexSet (1 + X i)` is the open half-space
`{x : σ → ℝ | -1 < x i}`. -/
theorem openRigidlyConvexSet_one_add_X (i : σ) :
    (1 + X i : MvPolynomial σ ℝ).openRigidlyConvexSet = {x : σ → ℝ | -1 < x i} := by
  ext x
  simp only [mem_openRigidlyConvexSet_iff, Set.mem_ofPred_eq, eval_rayPoly, map_add, map_one,
    eval_X, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun hx r ⟨hr0, hr1⟩ ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hxi_neg : x i < 0 := by linarith
    let r : ℝ := (-x i)⁻¹
    refine h r ⟨inv_nonneg.mpr (by linarith), (inv_le_one₀ (by linarith)).mpr (by linarith)⟩ ?_
    have hne : x i ≠ 0 := hxi_neg.ne
    dsimp [r]; field_simp [hne]; ring
  · rcases le_or_gt 0 (x i) with hnn | hneg
    · exact (by nlinarith : 0 < 1 + r * x i).ne'
    · exact (by nlinarith : 0 < 1 + r * x i).ne'

/-- Explicit witness: for any `i : σ`, `rigidlyConvexSet (1 + X i)` is the closed half-space
`{x : σ → ℝ | -1 ≤ x i}`. -/
theorem rigidlyConvexSet_one_add_X (i : σ) :
    (1 + X i : MvPolynomial σ ℝ).rigidlyConvexSet = {x : σ → ℝ | -1 ≤ x i} := by
  ext x
  simp only [mem_rigidlyConvexSet_iff, Set.mem_ofPred_eq, eval_rayPoly, map_add, map_one, eval_X,
    Pi.smul_apply, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun hx r ⟨hr0, hr1⟩ ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hxi_neg : x i < 0 := by linarith
    let r : ℝ := (-x i)⁻¹
    refine h r ⟨inv_nonneg.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩ ?_
    have hne : x i ≠ 0 := hxi_neg.ne
    dsimp [r]; field_simp [hne]; ring
  · rcases le_or_gt 0 (x i) with hnn | hneg
    · exact (by nlinarith : 0 < 1 + r * x i).ne'
    · exact (by nlinarith : 0 < 1 + r * x i).ne'

end ConnectedComponent

/-! ### 4. Bivariate Half-Plane Stability Along Nonvanishing Rays -/

section BivariateLax

open Filter Metric Set
open scoped Topology

private lemma natDegree_and_coeff_mul_linear_pow :
    ∀ (e : ℕ) {n : ℕ} {P : Polynomial ℂ} (α β : ℂ), P.natDegree ≤ n →
      (P * (Polynomial.C α + Polynomial.C β * Polynomial.X) ^ e).natDegree ≤ n + e ∧
        (P * (Polynomial.C α + Polynomial.C β * Polynomial.X) ^ e).coeff (n + e) =
          P.coeff n * β ^ e
  | 0, _, _, _, _, hP => by simp [hP]
  | e + 1, n, P, α, β, hP => by
    obtain ⟨hdeg, hcoeff⟩ := natDegree_and_coeff_mul_linear_pow e α β hP
    set Q := P * (Polynomial.C α + Polynomial.C β * Polynomial.X) ^ e
    have hrw : P * (Polynomial.C α + Polynomial.C β * Polynomial.X) ^ (e + 1) =
        Q * Polynomial.C α + Q * (Polynomial.C β * Polynomial.X) := by
      rw [pow_succ, ← mul_assoc]
      ring
    rw [hrw]
    have hdeg1 : (Q * Polynomial.C α).natDegree ≤ n + e :=
      (Polynomial.natDegree_mul_C_le Q α).trans hdeg
    have hdeg2 : (Q * (Polynomial.C β * Polynomial.X)).natDegree ≤ n + (e + 1) := by
      have hlin : (Polynomial.C β * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    refine ⟨(Polynomial.natDegree_add_le _ _).trans (max_le (by omega) hdeg2), ?_⟩
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (by omega : (Q * Polynomial.C α).natDegree < n + (e + 1)),
      zero_add,
      show Q * (Polynomial.C β * Polynomial.X) = Polynomial.C β * (Q * Polynomial.X) by ring,
      Polynomial.coeff_C_mul, show n + (e + 1) = (n + e) + 1 by omega, Polynomial.coeff_mul_X,
      hcoeff]
    ring

private lemma natDegree_and_coeff_lineSlice_homogeneous {ι : Type*} {d : ℕ}
    {F : MvPolynomial ι ℂ} (hF : F.IsHomogeneous d) (x : ι → ℂ) (y : ι → ℝ) :
    (lineSlice x y F).natDegree ≤ d ∧
      (lineSlice x y F).coeff d = eval (fun i ↦ (y i : ℂ)) F := by
  classical
  have hmon : ∀ (m : ι →₀ ℕ) (c : ℂ),
      (lineSlice x y (monomial m c)).natDegree ≤ ∑ i ∈ m.support, m i ∧
        (lineSlice x y (monomial m c)).coeff (∑ i ∈ m.support, m i) =
          eval (fun i ↦ (y i : ℂ)) (monomial m c) := by
    intro m c
    rw [lineSlice_def, aeval_monomial, Polynomial.algebraMap_eq, eval_monomial, Finsupp.prod,
      Finsupp.prod]
    have hstep : ∀ (s : Finset ι),
        (Polynomial.C c *
          ∏ i ∈ s,
            (Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X) ^ m i).natDegree ≤
            ∑ i ∈ s, m i ∧
        (Polynomial.C c *
          ∏ i ∈ s,
            (Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X) ^ m i).coeff
            (∑ i ∈ s, m i) = c * ∏ i ∈ s, (y i : ℂ) ^ m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his,
          mul_comm ((Polynomial.C (x i) + Polynomial.C (y i : ℂ) * Polynomial.X) ^ m i),
          ← mul_assoc, add_comm (m i)]
        obtain ⟨hdeg, hcoeff⟩ :=
          natDegree_and_coeff_mul_linear_pow (m i) (x i) (y i : ℂ) ih.1
        exact ⟨hdeg, by rw [hcoeff, ih.2]; ring⟩
    simpa using hstep m.support
  rw [← F.support_sum_monomial_coeff, map_sum, map_sum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le (s := F.support) (n := d) _ fun m hm ↦ ?_, ?_⟩
  · rw [hF.degree_eq_sum_deg_support hm]
    exact (hmon m (F.coeff m)).1
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hF.degree_eq_sum_deg_support hm]
    exact (hmon m (F.coeff m)).2

private lemma continuous_coeff_lineSlice {ι : Type*} (F : MvPolynomial ι ℂ) (y : ι → ℝ)
    {x : ℝ → ι → ℂ} (hx : Continuous x) :
    ∀ k : ℕ, Continuous fun θ : ℝ ↦ (lineSlice (x θ) y F).coeff k := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    intro k; simp_rw [lineSlice_def, aeval_C, Polynomial.algebraMap_eq]; exact continuous_const
  | add f g hf hg =>
    intro k
    have hadd : ∀ θ : ℝ, (lineSlice (x θ) y (f + g)).coeff k =
        (lineSlice (x θ) y f).coeff k + (lineSlice (x θ) y g).coeff k := fun _ ↦ by
      rw [map_add, Polynomial.coeff_add]
    simp_rw [hadd]; exact (hf k).add (hg k)
  | mul_X f i hf =>
    intro k
    have hmul : ∀ θ : ℝ, (lineSlice (x θ) y (f * X i)).coeff k =
        (lineSlice (x θ) y f).coeff k * x θ i +
          if k = 0 then 0 else (lineSlice (x θ) y f).coeff (k - 1) * (y i : ℂ) := fun θ ↦ by
      rw [map_mul, lineSlice_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
      congr 1
      rw [show lineSlice (x θ) y f * (Polynomial.C (y i : ℂ) * Polynomial.X) =
        Polynomial.C (y i : ℂ) * (lineSlice (x θ) y f * Polynomial.X) by ring,
        Polynomial.coeff_C_mul]
      rcases k with _ | k <;> simp [mul_comm]
    simp_rw [hmul]
    refine ((hf k).mul ((continuous_apply i).comp hx)).add ?_
    by_cases hk0 : k = 0 <;> simp only [hk0, ↓reduceIte]
    · exact continuous_const
    · exact (hf (k - 1)).mul continuous_const

private lemma cauchy_bound_of_eval_eq_zero {d : ℕ} (hd : 1 ≤ d) {p : Polynomial ℂ} {c : ℂ}
    (hc : c ≠ 0) (hdeg : p.natDegree = d) (hlead : p.coeff d = c) {w : ℂ} (hw : p.eval w = 0) :
    ‖w‖ ≤ 1 + (∑ k ∈ Finset.range d, ‖p.coeff k‖) / ‖c‖ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hw1 : ‖w‖ ≤ 1
  · linarith [div_nonneg
      (Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) ↦ norm_nonneg (p.coeff k)) hc_pos.le]
  · push Not at hw1
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, hlead] at hw
    have heq : c * w ^ d = -(∑ k ∈ Finset.range d, p.coeff k * w ^ k) :=
      eq_neg_of_add_eq_zero_right hw
    have hnorm_lhs : ‖c * w ^ d‖ = (‖c‖ * ‖w‖) * ‖w‖ ^ (d - 1) := by
      rw [norm_mul, norm_pow]
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one, ← mul_assoc]
    have hnorm_rhs : ‖-(∑ k ∈ Finset.range d, p.coeff k * w ^ k)‖ ≤
        (∑ k ∈ Finset.range d, ‖p.coeff k‖) * ‖w‖ ^ (d - 1) := by
      rw [norm_neg, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hw1.le (by have := Finset.mem_range.mp hk; omega)) (norm_nonneg _)
    have hcw : ‖c‖ * ‖w‖ ≤ ∑ k ∈ Finset.range d, ‖p.coeff k‖ :=
      le_of_mul_le_mul_right (hnorm_lhs ▸ heq ▸ hnorm_rhs) (pow_pos (by linarith) _)
    linarith [(le_div_iff₀' hc_pos).mpr hcw]

/-- **Bivariate half-plane stability along a nonvanishing ray**: if `q : MvPolynomial (Fin 2) ℝ`
is a real-zero polynomial with `eval 0 q = 1`, `q.totalDegree ≤ d`, and `eval ![r, 0] q ≠ 0` for
every `r ∈ [0, 1]`, then for every `v₀ : ℝ` the bivariate slice
`aeval (Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]) (optionHomogenize d q)` has upper-half-plane
stable complexification. -/
theorem isHalfPlaneStable_bivariate_of_realZero_ray {d : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q.IsRealZero) (hq0 : eval 0 q = 1) (hd : q.totalDegree ≤ d)
    (hray : ∀ r ∈ Set.Icc (0 : ℝ) 1, eval ![r, 0] q ≠ 0) (v₀ : ℝ) :
    ((aeval (Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1])
      (optionHomogenize d q) : MvPolynomial (Fin 2) ℝ).map
        (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  classical
  set Q : MvPolynomial (Option (Fin 2)) ℝ := optionHomogenize d q
  set R : MvPolynomial (Fin 2) ℝ := aeval (Option.elim' (X 0 + X 1 + C v₀) ![X 1, 1]) Q
  have hQ_hom : Q.IsHomogeneous d := isHomogeneous_optionHomogenize d q
  have hdehom : aeval (Option.elim' (1 : MvPolynomial (Fin 2) ℝ) X) Q = q := by
    ext m; dsimp [Q]
    rw [optionHomogenize_def, map_sum, coeff_sum]
    have hsum : ∑ j ∈ Finset.range (d + 1),
        (aeval (Option.elim' (1 : MvPolynomial (Fin 2) ℝ) X)
          (homogeneousComponent j (rename Option.some q) * X none ^ (d - j))).coeff m =
        ∑ j ∈ Finset.range (d + 1), (homogeneousComponent j q).coeff m :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_pow, aeval_X, Option.elim'_none, one_pow, mul_one,
          ← rename_homogeneousComponent, aeval_rename,
          show Option.elim' 1 X ∘ Option.some = X from funext fun _ ↦ rfl, aeval_X_left_apply]
    rw [hsum]
    by_cases hmd : m.degree ≤ d
    · rw [Finset.sum_eq_single m.degree]
      · rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · exact fun j _ hjm ↦ by
          rw [coeff_homogeneousComponent, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjm]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)) hnot
    · rw [Finset.sum_eq_zero fun j hj ↦ ?_]
      · symm; by_contra hne0
        have hm_le : m.degree ≤ q.totalDegree := by
          have hdeg_eq : m.degree = m.sum fun _ e ↦ e := by
            rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one m]
            simp [Finsupp.weight_apply, Finsupp.sum]
          rw [hdeg_eq]
          exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
            (mem_support_iff.mpr hne0)
        exact hmd (hm_le.trans hd)
      · have hjd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [coeff_homogeneousComponent, ite_eq_right_iff.mpr (by omega)]
  have hQ_hyp : Q.IsHyperbolicInDir (Option.elim' 1 0) :=
    ((isHyperbolicInDir_optionNone_iff_isRealZero_dehomogenize hQ_hom).mpr (hdehom ▸ hq)).2
  have heval_R : ∀ z : Fin 2 → ℂ,
      eval z (R.map (algebraMap ℝ ℂ)) =
        aeval (Option.elim' (z 0 + z 1 + (v₀ : ℂ)) ![z 1, 1]) Q := fun z ↦ by
    rw [eval_map_real_eq_aeval]; dsimp [R]; rw [aeval_aeval_real_complex]
    congr 1; ext (_ | i)
    · simp
    · fin_cases i <;> simp
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hq_eq : q = 1 := by
      have hC := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
      have hc1 : q.coeff 0 = 1 := by
        simpa using (hC ▸ hq0 : eval 0 (C (q.coeff 0) : MvPolynomial (Fin 2) ℝ) = 1)
      rw [hC, hc1, map_one]
    have hR1 : R = 1 := by simp [R, Q, hq_eq, optionHomogenize_def]
    rw [hR1, map_one]; exact isHalfPlaneStable_one
  · refine isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
    set u₀ : ℂ := z 0
    set v_pt : ℂ := z 1
    have hu₀_im : 0 < u₀.im := hz 0
    have hv_im : 0 < v_pt.im := hz 1
    set s₀ : ℝ := u₀.im⁻¹
    have hs₀_pos : 0 < s₀ := inv_pos.mpr hu₀_im
    set F : MvPolynomial (Option (Fin 2)) ℂ := Q.map (algebraMap ℝ ℂ)
    have hF_hom : F.IsHomogeneous d := hQ_hom.map (algebraMap ℝ ℂ)
    let x_path (θ : ℝ) : Option (Fin 2) → ℂ :=
      Option.elim' (((θ * s₀ * (u₀.re + v₀) : ℝ) : ℂ) + Complex.I)
        ![0, ((θ * s₀ : ℝ) : ℂ)]
    let y_dir : Option (Fin 2) → ℝ := Option.elim' 1 ![1, 0]
    have hx_cont : Continuous x_path := by
      refine continuous_pi fun k ↦ ?_
      cases k with
      | none => dsimp [x_path]; fun_prop
      | some i => fin_cases i <;> dsimp [x_path] <;> fun_prop
    let G_poly (θ : ℝ) : Polynomial ℂ := lineSlice (x_path θ) y_dir F
    set c_lead : ℝ := eval ![1, 0] q
    have hc_ne : c_lead ≠ 0 := hray 1 ⟨zero_le_one, le_rfl⟩
    have hG_lead : ∀ θ : ℝ, (G_poly θ).coeff d = (c_lead : ℂ) := fun θ ↦ by
      rw [(natDegree_and_coeff_lineSlice_homogeneous hF_hom (x_path θ) y_dir).2,
        eval_map_real_eq_aeval]
      have hy_eq : (fun k : Option (Fin 2) ↦ (y_dir k : ℂ)) =
          fun k ↦ ((Option.elim' (1 : ℝ) ![1, 0] k : ℝ) : ℂ) := rfl
      rw [hy_eq, aeval_ofReal_eq_coe_eval]
      exact congrArg Complex.ofReal (eval_optionHomogenize_one hd ![1, 0])
    have hG_deg : ∀ θ : ℝ, (G_poly θ).natDegree = d := fun θ ↦
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        (natDegree_and_coeff_lineSlice_homogeneous hF_hom (x_path θ) y_dir).1
        (by rw [hG_lead]; exact Complex.ofReal_ne_zero.mpr hc_ne)
    have hG_coeff_cont : ∀ k : ℕ, Continuous fun θ : ℝ ↦ (G_poly θ).coeff k :=
      continuous_coeff_lineSlice F y_dir hx_cont
    have hG0_nonvanish : ∀ w : ℂ, 0 ≤ w.im → (G_poly 0).eval w ≠ 0 := by
      intro w hw_im hw0
      dsimp [G_poly] at hw0; rw [eval_lineSlice] at hw0
      have hpt0 : (fun k : Option (Fin 2) ↦ x_path 0 k + (y_dir k : ℂ) * w) =
          Option.elim' (Complex.I + w) ![w, 0] := by
        ext (_ | i)
        · simp [x_path, y_dir]
        · fin_cases i <;> simp [x_path, y_dir]
      rw [hpt0, show F = optionHomogenize d (q.map (algebraMap ℝ ℂ)) from
        map_optionHomogenize (algebraMap ℝ ℂ) d q] at hw0
      have hIw_ne : Complex.I + w ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him; linarith
      have hdeg_map : (q.map (algebraMap ℝ ℂ)).totalDegree ≤ d :=
        (Finset.sup_le fun m hm ↦ Finset.le_sup (f := fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
          (support_map_subset (algebraMap ℝ ℂ) q hm)).trans hd
      rw [eval_optionHomogenize_of_ne_zero hdeg_map ![w, 0] hIw_ne, mul_eq_zero] at hw0
      have hq_div : eval (fun i : Fin 2 ↦ (![w, 0] i) / (Complex.I + w))
          (q.map (algebraMap ℝ ℂ)) = 0 := hw0.resolve_left (pow_ne_zero d hIw_ne)
      rw [eval_map_real_eq_aeval] at hq_div
      set ζ : ℂ := w / (Complex.I + w)
      have hdiv_eq : (fun i : Fin 2 ↦ (![w, 0] i) / (Complex.I + w)) =
          fun i : Fin 2 ↦ ζ * (![(1 : ℝ), 0] i : ℂ) := by
        ext i; fin_cases i <;> simp [ζ]
      rw [hdiv_eq] at hq_div
      have hζ_im : ζ.im = 0 := hq.im_eq_zero_of_aeval_eq_zero ![1, 0] ζ hq_div
      set r : ℝ := ζ.re
      have hζ_eq : ζ = (r : ℂ) := Complex.ext rfl (by simp [r, hζ_im])
      have hw_rel : w = (r : ℂ) * (Complex.I + w) := (div_eq_iff hIw_ne).mp hζ_eq
      have hr_ne_one : 1 - r ≠ 0 := fun hr1 ↦ by
        rw [(by linarith : r = 1), Complex.ofReal_one, one_mul] at hw_rel
        exact Complex.I_ne_zero (by linear_combination -hw_rel)
      have hw_im_eq : w.im = r / (1 - r) := by
        have him := congrArg Complex.im (by push_cast; linear_combination hw_rel :
          ((1 - r : ℝ) : ℂ) * w = (r : ℂ) * Complex.I)
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.I_re, Complex.I_im, mul_one] at him
        exact (eq_div_iff hr_ne_one).mpr (by linarith)
      have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := by
        have hquot : 0 ≤ r / (1 - r) := hw_im_eq ▸ hw_im
        refine ⟨by
            by_contra hn; push Not at hn
            linarith [div_neg_of_neg_of_pos hn (by linarith : 0 < 1 - r)],
          by
            by_contra hg; push Not at hg
            linarith [div_neg_of_pos_of_neg (by linarith : 0 < r) (by linarith : 1 - r < 0)]⟩
      rw [hζ_eq] at hq_div
      have hreal_fun : (fun i : Fin 2 ↦ (r : ℂ) * (![(1 : ℝ), 0] i : ℂ)) =
          fun i : Fin 2 ↦ (![r, 0] i : ℂ) := by ext i; fin_cases i <;> simp
      rw [hreal_fun, aeval_ofReal_eq_coe_eval, Complex.ofReal_eq_zero] at hq_div
      exact hray r hr_mem hq_div
    have hG0_stable : (G_poly 0).IsHalfPlaneStable :=
      Polynomial.isHalfPlaneStable_iff_forall.mpr fun w hw ↦ hG0_nonvanish w hw.le
    have hG_real_ne : ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
        ∀ r : ℝ, (G_poly θ).eval (r : ℂ) ≠ 0 := by
      intro θ hθ r
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · exact hG0_nonvanish (r : ℂ) (by simp)
      · intro hr0
        dsimp [G_poly] at hr0; rw [eval_lineSlice, eval_map_real_eq_aeval] at hr0
        set s : ℝ := θ * s₀
        have hs_pos : 0 < s := mul_pos hθ_pos hs₀_pos
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        have hsc_c : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs_ne
        let a_vec : Option (Fin 2) → ℝ :=
          Option.elim' (u₀.re + s⁻¹ * r + v₀) ![s⁻¹ * r, 1]
        let z_val : ℂ := -((s⁻¹ : ℝ) : ℂ) * Complex.I
        have hscale : (fun k : Option (Fin 2) ↦ x_path θ k + (y_dir k : ℂ) * (r : ℂ)) =
            fun k ↦ (s : ℂ) * ((a_vec k : ℂ) -
              z_val * ((Option.elim' (1 : ℝ) (0 : Fin 2 → ℝ) k : ℝ) : ℂ)) := by
          ext (_ | i)
          · change (((s * (u₀.re + v₀) : ℝ) : ℂ) + Complex.I) + (1 : ℂ) * (r : ℂ) =
              (s : ℂ) * (((u₀.re + s⁻¹ * r + v₀ : ℝ) : ℂ) - z_val * (1 : ℂ))
            dsimp [z_val]; push_cast; linear_combination -(Complex.I + (r : ℂ)) * hsc_c
          · fin_cases i
            · change (0 : ℂ) + (1 : ℂ) * (r : ℂ) =
                (s : ℂ) * (((s⁻¹ * r : ℝ) : ℂ) - z_val * (0 : ℂ))
              push_cast; linear_combination -(r : ℂ) * hsc_c
            · change ((s : ℝ) : ℂ) + (0 : ℂ) * (r : ℂ) =
                (s : ℂ) * ((1 : ℂ) - z_val * (0 : ℂ))
              ring
        rw [hscale, aeval_mul_eq_pow_mul hQ_hom, mul_eq_zero] at hr0
        have him0 := hQ_hyp.2 a_vec z_val (hr0.resolve_left (pow_ne_zero d hs_ne))
        have hz_im : z_val.im = -s⁻¹ := by simp [z_val]
        rw [hz_im, neg_eq_zero, inv_eq_zero] at him0
        exact hs_pos.ne' him0
    set A : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | (G_poly θ).IsHalfPlaneStable}
    set B : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | ¬ (G_poly θ).IsHalfPlaneStable}
    have hA_closed : IsClosed A := by
      refine IsSeqClosed.isClosed fun u θ hu huθ ↦ ⟨isClosed_Icc.mem_of_tendsto huθ
        (Filter.Eventually.of_forall fun n ↦ (hu n).1), ?_⟩
      let M (t : ℝ) : MvPolynomial (Fin 1) ℂ := (uniqueAlgEquiv ℂ (Fin 1)).symm (G_poly t)
      have hM_deg : ∀ᶠ n in atTop, (M (u n)).totalDegree ≤ d :=
        Filter.Eventually.of_forall fun n ↦ by
          rw [totalDegree]
          refine Finset.sup_le fun m hm ↦ ?_
          rw [mem_support_iff, coeff_uniqueAlgEquiv_symm] at hm
          have hm_sum : (m.sum fun _ e ↦ e) = m default := by
            rw [Finsupp.unique_single m, Finsupp.sum_single_index rfl, Finsupp.single_eq_same]
          exact hm_sum ▸ (Polynomial.le_natDegree_of_ne_zero hm).trans (hG_deg (u n)).le
      have hM_coeff : ∀ m : Fin 1 →₀ ℕ,
          Tendsto (fun n ↦ (M (u n)).coeff m) atTop (𝓝 ((M θ).coeff m)) := fun m ↦ by
        simp_rw [M, coeff_uniqueAlgEquiv_symm]
        exact ((hG_coeff_cont (m default)).tendsto θ).comp huθ
      have hM_stab : ∃ᶠ n in atTop, (M (u n)).IsHalfPlaneStable :=
        (Filter.Eventually.of_forall fun n ↦
          (isHalfPlaneStable_unique_symm_iff (G_poly (u n))).mpr (hu n).2).frequently
      rcases eq_zero_or_isHalfPlaneStable_of_totalDegree_le hM_deg hM_coeff hM_stab with
        h0 | hstab
      · exfalso
        have hcoeff0 :=
          congrArg (fun P : MvPolynomial (Fin 1) ℂ ↦ P.coeff (Finsupp.single default d)) h0
        rw [coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same, hG_lead] at hcoeff0
        exact hc_ne (Complex.ofReal_eq_zero.mp (by simpa using hcoeff0))
      · exact (isHalfPlaneStable_unique_symm_iff (G_poly θ)).mp hstab
    have hB_closed : IsClosed B := by
      refine IsSeqClosed.isClosed fun u θ hu huθ ↦ ?_
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto huθ
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)
      refine ⟨hθ_mem, fun hθ_stab ↦ ?_⟩
      have hroot : ∀ n : ℕ, ∃ ζ : ℂ, 0 < ζ.im ∧ (G_poly (u n)).eval ζ = 0 := fun n ↦ by
        by_contra hall
        push Not at hall
        exact (hu n).2 (Polynomial.isHalfPlaneStable_iff_forall.mpr hall)
      choose ζ hζ_im hζ_eval using hroot
      have hc_c_ne : (c_lead : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
      set C_fun : ℝ → ℝ :=
        fun t ↦ 1 + (∑ k ∈ Finset.range d, ‖(G_poly t).coeff k‖) / ‖(c_lead : ℂ)‖
      have hC_cont : Continuous C_fun :=
        continuous_const.add
          ((continuous_finsetSum _ fun k _ ↦ (hG_coeff_cont k).norm).div_const _)
      obtain ⟨B_max, hB_max⟩ := isCompact_Icc.exists_bound_of_continuousOn hC_cont.continuousOn
      have hζ_mem : ∀ n : ℕ, ζ n ∈ Metric.closedBall (0 : ℂ) B_max := fun n ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (cauchy_bound_of_eval_eq_zero hd_pos hc_c_ne (hG_deg (u n)) (hG_lead (u n))
          (hζ_eval n)).trans ((le_abs_self (C_fun (u n))).trans
            (by simpa [Real.norm_eq_abs] using hB_max (u n) (hu n).1))
      obtain ⟨ζ₀, -, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_closedBall (0 : ℂ) B_max).tendsto_subseq hζ_mem
      have hζ₀_im : 0 ≤ ζ₀.im := ge_of_tendsto (Complex.continuous_im.tendsto ζ₀ |>.comp hφ_lim)
        (Filter.Eventually.of_forall fun n ↦ (hζ_im (φ n)).le)
      have hζ₀_eval : (G_poly θ).eval ζ₀ = 0 := by
        have heval_eq : ∀ n : ℕ, (G_poly (u (φ n))).eval (ζ (φ n)) =
            ∑ k ∈ Finset.range (d + 1),
              (G_poly (u (φ n))).coeff k * (ζ (φ n)) ^ k := fun n ↦ by
          rw [Polynomial.eval_eq_sum_range, hG_deg]
        have hlim_sum : Tendsto
            (fun n : ℕ ↦
              ∑ k ∈ Finset.range (d + 1), (G_poly (u (φ n))).coeff k * (ζ (φ n)) ^ k)
            atTop (𝓝 (∑ k ∈ Finset.range (d + 1), (G_poly θ).coeff k * ζ₀ ^ k)) :=
          tendsto_finsetSum _ fun k _ ↦
            (((hG_coeff_cont k).tendsto θ).comp (huθ.comp hφ_mono.tendsto_atTop)).mul
              (hφ_lim.pow k)
        have hlim0 : Tendsto
            (fun n : ℕ ↦ (G_poly (u (φ n))).eval (ζ (φ n))) atTop (𝓝 (0 : ℂ)) := by
          simp_rw [hζ_eval]
          exact tendsto_const_nhds
        rw [Polynomial.eval_eq_sum_range, hG_deg]
        exact tendsto_nhds_unique hlim_sum (hlim0.congr heval_eq)
      rcases eq_or_lt_of_le hζ₀_im with him0 | him_pos
      · rw [show ζ₀ = (ζ₀.re : ℂ) from Complex.ext rfl (by simp [← him0])] at hζ₀_eval
        exact hG_real_ne hθ_mem ζ₀.re hζ₀_eval
      · exact hθ_stab.eval_ne_zero him_pos hζ₀_eval
    have h1_in_A : (1 : ℝ) ∈ A := by
      by_contra h1_not_A
      have hsub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := fun t ht ↦
        if h : (G_poly t).IsHalfPlaneStable then .inl ⟨ht, h⟩ else .inr ⟨ht, h⟩
      obtain ⟨t, -, ⟨-, htA⟩, ⟨-, htB⟩⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc A B
        hA_closed hB_closed hsub ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, hG0_stable⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, fun h1s ↦
          h1_not_A ⟨⟨zero_le_one, le_rfl⟩, h1s⟩⟩
      exact htB htA
    have hw_im_pos : 0 < ((s₀ : ℂ) * v_pt).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hs₀_pos hv_im
    have h1_eval := h1_in_A.2.eval_ne_zero hw_im_pos
    dsimp [G_poly] at h1_eval
    rw [eval_lineSlice, eval_map_real_eq_aeval] at h1_eval
    have hpt1 : (fun k : Option (Fin 2) ↦ x_path 1 k + (y_dir k : ℂ) * ((s₀ : ℂ) * v_pt)) =
        fun k ↦ (s₀ : ℂ) * Option.elim' (u₀ + v_pt + (v₀ : ℂ)) ![v_pt, 1] k := by
      ext (_ | i)
      · change (((1 * s₀ * (u₀.re + v₀) : ℝ) : ℂ) + Complex.I) +
            (1 : ℂ) * ((s₀ : ℂ) * v_pt) = (s₀ : ℂ) * (u₀ + v_pt + (v₀ : ℂ))
        have hs₀_im : (s₀ : ℂ) * (u₀.im : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hu₀_im.ne'
        have hu₀_eq := Complex.re_add_im u₀
        push_cast
        linear_combination (s₀ : ℂ) * hu₀_eq - Complex.I * hs₀_im
      · fin_cases i <;> simp [x_path, y_dir]
    rw [hpt1, aeval_mul_eq_pow_mul hQ_hom] at h1_eval
    intro hRz
    rw [heval_R] at hRz
    have hRz' : aeval (Option.elim' (u₀ + v_pt + (v₀ : ℂ)) ![v_pt, 1]) Q = 0 := hRz
    rw [hRz', mul_zero] at h1_eval
    exact h1_eval rfl

end BivariateLax

end MvPolynomial
