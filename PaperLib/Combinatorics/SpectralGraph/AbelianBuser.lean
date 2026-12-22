/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Abelian Cayley Buser Inequality and Character Spectrum

This module develops discrete Bakry–Émery calculus, heat-semigroup gradient bounds, the
Klartag–Kozma–Ralli–Tetali (KKRT) Buser inequality, and Fourier character diagonalization for
combinatorial graph Laplacians on finite abelian Cayley graphs `SimpleGraph.addCayley S`.

## Main declarations

- **Abelian Cayley Laplacian, carré du champ, and heat semigroup**:
  `SimpleGraph.addCayley_lapMatrix_mulVec`, `SimpleGraph.addCayleyCarre`,
  `SimpleGraph.addCayleyCarre_def`, `SimpleGraph.addCayleyCarre_comm`,
  `SimpleGraph.addCayleyCarre_self_nonneg`, `SimpleGraph.addCayleyCarre_sq_le`,
  `SimpleGraph.addCayleyCarre_le_sqrt`, `SimpleGraph.two_mul_addCayleyCarre_eq`,
  `SimpleGraph.sum_addCayleyCarre_eq_dotProduct_lapMatrix`,
  `SimpleGraph.addCayleyHeat`, `SimpleGraph.addCayleyHeat_def`, `SimpleGraph.addCayleyHeat_zero`,
  `SimpleGraph.addCayleyHeat_add`, `SimpleGraph.addCayleyHeat_transpose`,
  `SimpleGraph.addCayleyHeat_comm_lapMatrix`, `SimpleGraph.addCayleyHeat_hasDerivAt_mulVec`,
  `SimpleGraph.addCayleyHeat_mulVec_one`, `SimpleGraph.addCayleyHeat_mulVec_const`,
  `SimpleGraph.addCayleyHeat_nonneg`, `SimpleGraph.addCayleyHeat_mulVec_mono`,
  `SimpleGraph.addCayleyHeat_mulVec_mem_Icc`.
- **Bakry–Émery curvature $CD(0, \infty)$ and heat gradient bounds**:
  `SimpleGraph.addCayley_carre_heat_le`, `SimpleGraph.addCayley_two_mul_carre_heat_le`,
  `SimpleGraph.addCayley_carre_heat_le_of_mem_Icc`.
- **Klartag–Kozma–Ralli–Tetali Buser inequality**:
  `SimpleGraph.addCayley_heat_indicator_le`, `SimpleGraph.addCayley_heat_indicator_ge`,
  `SimpleGraph.addCayley_algebraicConnectivity_le_sixteen_mul_edgeIsoperimetric_sq`.
- **Fourier diagonalization and character spectrum**:
  `SimpleGraph.addCayleyCharEig`, `SimpleGraph.addCayleyCharEig_def`,
  `SimpleGraph.addCayleyCharEig_eq_sum_cos`, `SimpleGraph.addCayleyCharEig_eq_two_mul_sum_sin_sq`,
  `SimpleGraph.addCayleyCharEig_nonneg`, `SimpleGraph.addCayleyCharEig_zero`,
  `SimpleGraph.addCayley_lapMatrix_mulVec_toCircle_re`,
  `SimpleGraph.addCayley_lapMatrix_mulVec_toCircle_im`,
  `SimpleGraph.addCayley_algebraicConnectivity_le_character`,
  `SimpleGraph.exists_nontrivial_character_algebraicConnectivity_eq`,
  `SimpleGraph.addCayley_algebraicConnectivity_eq_inf_character`.
- **Nontrivial witness**: `SimpleGraph.addCayley_zmod_four_algebraicConnectivity_eq_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Finite Abelian Cayley Laplacian and Discrete Carré du Champ -/

section AbelianCalculus

variable {G : Type*}

private lemma addCayley_adj_iff_sub_mem [AddGroup G] {S : Set G} (hSsymm : ∀ s ∈ S, -s ∈ S)
    {x y : G} : (addCayley S).Adj x y ↔ x ≠ y ∧ -x + y ∈ S := by
  rw [addCayley_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id fun h' ↦ ?_, Or.inl⟩
  simpa [neg_add_rev] using hSsymm (-y + x) h'

private lemma addCayley_neighborFinset [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T) (x : G) :
    (addCayley (T : Set G)).neighborFinset x = (T.erase 0).image (x + ·) := by
  ext y; simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_erase]
  rw [addCayley_adj_iff_sub_mem (S := (T : Set G)) (fun s hs ↦ hTsymm s hs)]
  exact ⟨fun ⟨hxy, hmem⟩ ↦ ⟨y - x, ⟨sub_ne_zero.mpr hxy.symm,
      by simpa [sub_eq_neg_add] using hmem⟩, add_sub_cancel x y⟩,
    fun ⟨s, ⟨hs0, hsT⟩, h⟩ ↦ h ▸ ⟨fun h' ↦ hs0 (by simpa using h'.symm), by simpa using hsT⟩⟩

/-- Explicit Laplacian action on an abelian Cayley graph with symmetric generating finset `T`. -/
theorem addCayley_lapMatrix_mulVec [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T) {R : Type*} [NonAssocRing R] (f : G → R) (x : G) :
    ((addCayley (T : Set G)).lapMatrix R *ᵥ f) x = ∑ s ∈ T, (f x - f (x + s)) := by
  rw [lapMatrix_mulVec_apply', addCayley_neighborFinset T hTsymm x,
    Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
  by_cases h0 : (0 : G) ∈ T
  · rw [← Finset.add_sum_erase T (fun s ↦ f x - f (x + s)) h0, add_zero, sub_self, zero_add]
  · rw [Finset.erase_eq_of_notMem h0]

/-- Discrete carré du champ
$\Gamma(f, g)(x) = \frac{1}{2} \sum_{s \in T} (f(x+s) - f(x))(g(x+s) - g(x))$. -/
noncomputable def addCayleyCarre [Add G] (T : Finset G) (f g : G → ℝ) (x : G) : ℝ :=
  (1 / 2 : ℝ) * ∑ s ∈ T, (f (x + s) - f x) * (g (x + s) - g x)

/-- Definitional unfolding of `SimpleGraph.addCayleyCarre`. -/
lemma addCayleyCarre_def [Add G] (T : Finset G) (f g : G → ℝ) (x : G) :
    addCayleyCarre T f g x = (1 / 2 : ℝ) * ∑ s ∈ T, (f (x + s) - f x) * (g (x + s) - g x) := rfl

/-- Symmetry of the discrete carré du champ. -/
theorem addCayleyCarre_comm [Add G] (T : Finset G) (f g : G → ℝ) (x : G) :
    addCayleyCarre T f g x = addCayleyCarre T g f x := by simp only [addCayleyCarre_def, mul_comm]

/-- Nonnegativity of the diagonal carré du champ. -/
theorem addCayleyCarre_self_nonneg [Add G] (T : Finset G) (f : G → ℝ) (x : G) :
    0 ≤ addCayleyCarre T f f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Cauchy–Schwarz inequality for `SimpleGraph.addCayleyCarre`. -/
theorem addCayleyCarre_sq_le [Add G] (T : Finset G) (f g : G → ℝ) (x : G) :
    addCayleyCarre T f g x ^ 2 ≤ addCayleyCarre T f f x * addCayleyCarre T g g x := by
  simp only [addCayleyCarre_def]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun s ↦ f (x + s) - f x) (fun s ↦ g (x + s) - g x)
  simp only [sq] at hcs ⊢; nlinarith

/-- Square-root Cauchy–Schwarz bound for `SimpleGraph.addCayleyCarre`. -/
theorem addCayleyCarre_le_sqrt [Add G] (T : Finset G) (f g : G → ℝ) (x : G) :
    addCayleyCarre T f g x ≤
      Real.sqrt (addCayleyCarre T f f x) * Real.sqrt (addCayleyCarre T g g x) := by
  rw [← Real.sqrt_mul (addCayleyCarre_self_nonneg T f x)]
  exact Real.le_sqrt_of_sq_le (addCayleyCarre_sq_le T f g x)

/-- Pointwise Leibniz identity relating `SimpleGraph.addCayleyCarre` to the graph Laplacian. -/
theorem two_mul_addCayleyCarre_eq [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T) (f g : G → ℝ) (x : G) :
    2 * addCayleyCarre T f g x =
      f x * ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ g) x +
      g x * ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ f) x -
      ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ (f * g)) x := by
  simp only [addCayleyCarre_def, addCayley_lapMatrix_mulVec T hTsymm, Pi.mul_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Integrated Green's identity: $\sum_{x \in G} \Gamma(f, g)(x) = f^\top L g$. -/
theorem sum_addCayleyCarre_eq_dotProduct_lapMatrix [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T) (f g : G → ℝ) :
    ∑ x : G, addCayleyCarre T f g x = f ⬝ᵥ ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ g) := by
  simp only [addCayleyCarre_def, ← Finset.mul_sum, dotProduct, addCayley_lapMatrix_mulVec T hTsymm]
  rw [Finset.sum_comm]
  have h1 : ∀ s ∈ T, ∑ x : G, (f (x + s) - f x) * (g (x + s) - g x) =
      ∑ x : G, (f x * g x - f x * g (x + s)) + ∑ x : G, (f x * g x - f x * g (x - s)) := by
    intro s _
    have hs1 : ∑ x : G, f (x + s) * g (x + s) = ∑ x : G, f x * g x := by
      simpa using Equiv.sum_comp (Equiv.addRight s) (fun y ↦ f y * g y)
    have hs2 : ∑ x : G, f (x + s) * g x = ∑ x : G, f x * g (x - s) := by
      simpa [add_sub_cancel_right] using Equiv.sum_comp (Equiv.addRight s) (fun y ↦ f y * g (y - s))
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hneg : ∑ s ∈ T, ∑ x : G, (f x * g x - f x * g (x - s)) =
      ∑ s ∈ T, ∑ x : G, (f x * g x - f x * g (x + s)) :=
    Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hTsymm s hs) (fun _ _ _ _ h ↦ neg_injective h)
      (fun s hs ↦ ⟨-s, hTsymm s hs, neg_neg s⟩) fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
  rw [hneg, ← two_mul, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma two_mul_indicator_carre [Add G] [DecidableEq G] (T A : Finset G) (x : G) :
    2 * addCayleyCarre T (fun y ↦ if y ∈ A then 1 else 0) (fun y ↦ if y ∈ A then 1 else 0) x =
      ((T.filter fun s ↦ (x ∈ A ∧ x + s ∉ A) ∨ (x ∉ A ∧ x + s ∈ A)).card : ℝ) := by
  rw [addCayleyCarre_def, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    by_cases hx : x ∈ A <;> by_cases hxs : x + s ∈ A <;> simp [hx, hxs]

end AbelianCalculus

/-! ### 2. Heat Semigroup on Finite Abelian Cayley Graphs -/

section HeatSemigroup

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The continuous-time heat semigroup $P_t = \exp(-t L)$ of `SimpleGraph.addCayley (T : Set G)`. -/
noncomputable def addCayleyHeat (T : Finset G) (t : ℝ) : Matrix G G ℝ :=
  NormedSpace.exp (t • (-(addCayley (T : Set G)).lapMatrix ℝ))

/-- Definitional unfolding of `SimpleGraph.addCayleyHeat`. -/
lemma addCayleyHeat_def (T : Finset G) (t : ℝ) :
    addCayleyHeat T t = NormedSpace.exp (t • (-(addCayley (T : Set G)).lapMatrix ℝ)) := rfl

@[simp, grind =]
theorem addCayleyHeat_zero (T : Finset G) : addCayleyHeat T 0 = 1 := by
  simp [addCayleyHeat_def, NormedSpace.exp_zero]

/-- Semigroup law for `SimpleGraph.addCayleyHeat`: $P_{s + t} = P_s P_t$. -/
theorem addCayleyHeat_add (T : Finset G) (s t : ℝ) :
    addCayleyHeat T (s + t) = addCayleyHeat T s * addCayleyHeat T t := by
  rw [addCayleyHeat_def, addCayleyHeat_def, addCayleyHeat_def, ← Matrix.exp_add_of_commute]
  · rw [add_smul]
  · exact ((Commute.refl _).smul_left s).smul_right t

@[simp, grind =]
theorem addCayleyHeat_transpose (T : Finset G) (t : ℝ) :
    (addCayleyHeat T t)ᵀ = addCayleyHeat T t := by
  rw [addCayleyHeat_def, ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg,
    isSymm_lapMatrix]

private lemma matrix_exp_hasSum {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • M ^ n) (NormedSpace.exp M) := by
  open scoped Matrix.Norms.Operator in
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M

private lemma exp_smul_neg_mulVec_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {u : V → ℝ} {μ : ℝ} (heig : A *ᵥ u = μ • u) (t : ℝ) :
    NormedSpace.exp (t • (-A)) *ᵥ u = Real.exp (-t * μ) • u := by
  have hpow : ∀ k : ℕ, (t • (-A)) ^ k *ᵥ u = (-t * μ) ^ k • u := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        Matrix.neg_mulVec, heig, smul_neg, smul_smul, ← neg_smul, smul_smul, pow_succ']
      congr 1; ring
  ext x
  let ev : Matrix V V ℝ →+ ℝ :=
    { toFun := fun M ↦ (M *ᵥ u) x
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec] }
  have hev_cont : Continuous ev := by
    change Continuous fun M : Matrix V V ℝ ↦ ∑ y, M x y * u y; fun_prop
  have hsum1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * (-t * μ) ^ n) * u x)
      ((NormedSpace.exp (t • (-A)) *ᵥ u) x) :=
    ((matrix_exp_hasSum (t • (-A))).map ev hev_cont).congr_fun fun n ↦ by
      symm; change (((n.factorial : ℝ)⁻¹ • (t • (-A)) ^ n) *ᵥ u) x = _
      rw [Matrix.smul_mulVec, hpow n]; simp [mul_assoc]
  have hexp : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (-t * μ) ^ n) (Real.exp (-t * μ)) := by
    simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (-t * μ)
  exact hsum1.unique (hexp.mul_right (u x))

private lemma lapMatrix_eigenvectorBasis_repr (T : Finset G) (f : G → ℝ) :
    let hH := (addCayley (T : Set G)).isHermitian_lapMatrix ℝ
    f = ∑ i : G, ⟪hH.eigenvectorBasis i, WithLp.toLp 2 f⟫_ℝ • ⇑(hH.eigenvectorBasis i) := by
  intro hH; ext x
  simpa using congrArg (fun w : EuclideanSpace ℝ G ↦ w x)
    (hH.eigenvectorBasis.sum_repr' (WithLp.toLp 2 f)).symm

private lemma addCayleyHeat_mulVec_eq_sum_eigenvectorBasis (T : Finset G) (t : ℝ) (f : G → ℝ) :
    let hH := (addCayley (T : Set G)).isHermitian_lapMatrix ℝ
    addCayleyHeat T t *ᵥ f = fun x ↦ ∑ i : G, Real.exp (-t * hH.eigenvalues i) *
      ⟪hH.eigenvectorBasis i, WithLp.toLp 2 f⟫_ℝ * hH.eigenvectorBasis i x := by
  intro hH; conv_lhs => rw [lapMatrix_eigenvectorBasis_repr T f]
  rw [Matrix.mulVec_sum]; ext x
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addCayleyHeat_def, exp_smul_neg_mulVec_of_eigenvector _ (hH.mulVec_eigenvectorBasis i) t]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The heat semigroup commutes with the Laplacian matrix: $P_t L = L P_t$. -/
theorem addCayleyHeat_comm_lapMatrix (T : Finset G) (t : ℝ) :
    addCayleyHeat T t * (addCayley (T : Set G)).lapMatrix ℝ =
      (addCayley (T : Set G)).lapMatrix ℝ * addCayleyHeat T t := by
  let hH := (addCayley (T : Set G)).isHermitian_lapMatrix ℝ
  ext x y
  have hcol : (addCayleyHeat T t * (addCayley (T : Set G)).lapMatrix ℝ) *ᵥ Pi.single y 1 =
      ((addCayley (T : Set G)).lapMatrix ℝ * addCayleyHeat T t) *ᵥ Pi.single y 1 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [lapMatrix_eigenvectorBasis_repr T (Pi.single y 1)]
    conv_rhs => rw [lapMatrix_eigenvectorBasis_repr T (Pi.single y 1)]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig := hH.mulVec_eigenvectorBasis i
    rw [heig, Matrix.mulVec_smul, addCayleyHeat_def, exp_smul_neg_mulVec_of_eigenvector _ heig t,
      Matrix.mulVec_smul, heig, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  simpa [Matrix.mulVec_single] using congrFun hcol x

/-- Time derivative of the heat flow: $\frac{d}{dt} (P_t f)(x) = -(P_t (L f))(x)$. -/
theorem addCayleyHeat_hasDerivAt_mulVec (T : Finset G) (f : G → ℝ) (x : G) (t : ℝ) :
    HasDerivAt (fun s ↦ (addCayleyHeat T s *ᵥ f) x)
      (-((addCayleyHeat T t *ᵥ ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ f)) x)) t := by
  let hH := (addCayley (T : Set G)).isHermitian_lapMatrix ℝ
  let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
  rw [show (fun s ↦ (addCayleyHeat T s *ᵥ f) x) =
      fun s ↦ ∑ i : G, Real.exp (-s * lam i) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x from
    funext fun s ↦ congrFun (addCayleyHeat_mulVec_eq_sum_eigenvectorBasis T s f) x]
  have hderiv : HasDerivAt
      (fun s ↦ ∑ i : G, Real.exp (-s * lam i) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x)
      (∑ i : G, (Real.exp (-t * lam i) * (-lam i)) * ⟪b i, WithLp.toLp 2 f⟫_ℝ * b i x) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (((by simpa using (hasDerivAt_id t).neg.mul_const (lam i) :
        HasDerivAt (fun s : ℝ ↦ -s * lam i) (-lam i) t).exp).mul_const _).mul_const _
  convert hderiv using 1
  have hLf : (addCayley (T : Set G)).lapMatrix ℝ *ᵥ f =
      ∑ i : G, (lam i * ⟪b i, WithLp.toLp 2 f⟫_ℝ) • ⇑(b i) := by
    conv_lhs => rw [lapMatrix_eigenvectorBasis_repr T f]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
  rw [hLf, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [addCayleyHeat_def, exp_smul_neg_mulVec_of_eigenvector _ (hH.mulVec_eigenvectorBasis i) t]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The heat semigroup preserves the constant function `1`. -/
theorem addCayleyHeat_mulVec_one (T : Finset G) (t : ℝ) :
    addCayleyHeat T t *ᵥ (1 : G → ℝ) = 1 := by
  ext x
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ (addCayleyHeat T u *ᵥ (1 : G → ℝ)) x) 0 s := fun s ↦ by
    have h := addCayleyHeat_hasDerivAt_mulVec T 1 x s
    rwa [lapMatrix_mulVec_one_eq_zero, Matrix.mulVec_zero, Pi.zero_apply, neg_zero] at h
  simpa [addCayleyHeat_zero] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- The heat semigroup preserves every constant function. -/
theorem addCayleyHeat_mulVec_const (T : Finset G) (t c : ℝ) :
    addCayleyHeat T t *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  rw [show (fun _ : G ↦ c) = c • (1 : G → ℝ) by ext; simp, Matrix.mulVec_smul,
    addCayleyHeat_mulVec_one]

open scoped Pointwise in
private lemma addCayley_isRegularOfDegree_symm (T : Finset G) :
    (addCayley (T : Set G)).IsRegularOfDegree ((T ∪ T.image Neg.neg).erase 0).card := by
  let T' : Finset G := T ∪ T.image Neg.neg
  have hsymm : ∀ s ∈ T', -s ∈ T' := fun s hs ↦ by
    simp only [T', Finset.mem_union, Finset.mem_image] at hs ⊢
    exact hs.elim (fun h ↦ Or.inr ⟨s, h, rfl⟩) fun ⟨a, ha, h⟩ ↦ Or.inl (by simpa [← h] using ha)
  have hgraph : addCayley (T : Set G) = addCayley (T' : Set G) := by
    rw [show (T' : Set G) = (T : Set G) ∪ -(T : Set G) by ext x; simp [T'],
      addCayley_union, addCayley_neg, sup_idem]
  intro x
  have hnb : (addCayley (T : Set G)).neighborFinset x =
      (addCayley (T' : Set G)).neighborFinset x := by ext y; simp [hgraph]
  rw [degree, hnb, addCayley_neighborFinset T' hsymm x,
    Finset.card_image_of_injective _ (add_right_injective x)]

/-- Entrywise nonnegativity of the heat kernel for $t \ge 0$. -/
theorem addCayleyHeat_nonneg (T : Finset G) {t : ℝ} (ht : 0 ≤ t) (x y : G) :
    0 ≤ addCayleyHeat T t x y := by
  let Γ := addCayley (T : Set G)
  let d : ℕ := ((T ∪ T.image Neg.neg).erase 0).card
  have hdeg : Γ.degMatrix ℝ = (d : ℝ) • (1 : Matrix G G ℝ) := by
    ext u v; by_cases huv : u = v
    · subst huv
      rw [degMatrix, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, (addCayley_isRegularOfDegree_symm T).degree_eq u]
    · simp [degMatrix, huv]
  have hnegL : t • (-Γ.lapMatrix ℝ) =
      (-(t * (d : ℝ))) • (1 : Matrix G G ℝ) + t • Γ.adjMatrix ℝ := by
    rw [lapMatrix, hdeg, neg_sub, smul_sub, smul_smul, sub_eq_add_neg, add_comm, ← neg_smul]
  have hsplit : addCayleyHeat T t =
      Real.exp (-(t * (d : ℝ))) • NormedSpace.exp (t • Γ.adjMatrix ℝ) := by
    rw [addCayleyHeat_def, hnegL,
      Matrix.exp_add_of_commute _ _ (((Commute.one_left _).smul_left _).smul_right _)]
    have hexp_scalar : NormedSpace.exp ((-(t * (d : ℝ))) • (1 : Matrix G G ℝ)) =
        Real.exp (-(t * (d : ℝ))) • (1 : Matrix G G ℝ) := by
      let r : ℝ := -(t * (d : ℝ))
      have h1 : r • (1 : Matrix G G ℝ) = Matrix.diagonal (fun _ : G ↦ r) := by
        ext u v; by_cases huv : u = v <;> simp [huv]
      have h2 : NormedSpace.exp (fun _ : G ↦ r) = fun _ : G ↦ Real.exp r := by
        ext u
        let evu : (G → ℝ) →+ ℝ :=
          { toFun := fun g ↦ g u, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hs1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (fun _ : G ↦ r)).map evu
          (continuous_apply u)
        have hs2 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * r ^ n) (Real.exp r) := by
          simpa [Real.exp_eq_exp_ℝ, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp r
        exact hs1.unique (hs2.congr_fun fun n ↦ by simp [evu])
      rw [show (-(t * (d : ℝ))) • (1 : Matrix G G ℝ) = Matrix.diagonal (fun _ : G ↦ r) from h1,
        Matrix.exp_diagonal, h2]
      ext u v; by_cases huv : u = v <;> simp [huv, r]
    rw [hexp_scalar, smul_mul_assoc, one_mul]
  rw [hsplit, Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_nonneg _) ?_
  have hpow : ∀ k : ℕ, ∀ u v : G, 0 ≤ ((t • Γ.adjMatrix ℝ) ^ k) u v := fun k ↦ by
    induction k with
    | zero => intro u v; by_cases huv : u = v <;> simp [huv]
    | succ k ih =>
      intro u v; rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) ?_
      simp only [Matrix.smul_apply, smul_eq_mul, adjMatrix_apply]; split_ifs <;> positivity
  let ev : Matrix G G ℝ →+ ℝ :=
    { toFun := fun M ↦ M x y, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum := (matrix_exp_hasSum (t • Γ.adjMatrix ℝ)).map ev
    ((continuous_apply y).comp (continuous_apply x))
  change 0 ≤ ev (NormedSpace.exp (t • Γ.adjMatrix ℝ))
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun k ↦ mul_nonneg (by positivity) (hpow k x y)

/-- Positivity-preserving monotonicity of the heat semigroup for $t \ge 0$. -/
theorem addCayleyHeat_mulVec_mono (T : Finset G) {t : ℝ} (ht : 0 ≤ t) {f g : G → ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : G) :
    (addCayleyHeat T t *ᵥ f) x ≤ (addCayleyHeat T t *ᵥ g) x :=
  Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hfg y) (addCayleyHeat_nonneg T ht x y)

/-- The heat semigroup preserves functions taking values in $[0, 1]$ for $t \ge 0$. -/
theorem addCayleyHeat_mulVec_mem_Icc (T : Finset G) {t : ℝ} (ht : 0 ≤ t) {f : G → ℝ}
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : G) :
    0 ≤ (addCayleyHeat T t *ᵥ f) x ∧ (addCayleyHeat T t *ᵥ f) x ≤ 1 :=
  ⟨by simpa [Matrix.mulVec_zero] using addCayleyHeat_mulVec_mono T ht (f := 0) (fun y ↦ (hf y).1) x,
   by simpa [addCayleyHeat_mulVec_one] using
     addCayleyHeat_mulVec_mono T ht (g := 1) (fun y ↦ (hf y).2) x⟩

end HeatSemigroup

/-! ### 3. Abelian Bakry–Émery Curvature $CD(0, \infty)$ and Heat Gradient Bounds -/

section BakryEmery

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma abelian_gammaTwo_nonneg (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    (u : G → ℝ) (x : G) :
    0 ≤ -((addCayley (T : Set G)).lapMatrix ℝ *ᵥ fun y ↦ addCayleyCarre T u u y) x +
      2 * addCayleyCarre T u ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ u) x := by
  have hid :
      -((addCayley (T : Set G)).lapMatrix ℝ *ᵥ fun y ↦ addCayleyCarre T u u y) x +
        2 * addCayleyCarre T u ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ u) x =
      (1 / 2 : ℝ) * ∑ r ∈ T, ∑ s ∈ T,
        ((u (x + r + s) - u (x + r)) - (u (x + s) - u x)) ^ 2 := by
    simp only [addCayley_lapMatrix_mulVec T hTsymm, addCayleyCarre_def]
    have h1 : -(∑ r ∈ T, ((1 / 2 : ℝ) * ∑ s ∈ T, (u (x + s) - u x) * (u (x + s) - u x) -
        (1 / 2 : ℝ) * ∑ s ∈ T, (u (x + r + s) - u (x + r)) * (u (x + r + s) - u (x + r)))) =
        (1 / 2 : ℝ) * ∑ r ∈ T, ∑ s ∈ T,
          ((u (x + r + s) - u (x + r)) ^ 2 - (u (x + s) - u x) ^ 2) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, sq]; ring
    have h2 : 2 * ((1 / 2 : ℝ) * ∑ s ∈ T, (u (x + s) - u x) *
        (∑ r ∈ T, (u (x + s) - u (x + s + r)) - ∑ r ∈ T, (u x - u (x + r)))) =
        (1 / 2 : ℝ) * ∑ r ∈ T, ∑ s ∈ T,
          (-2 * (u (x + s) - u x) * ((u (x + r + s) - u (x + r)) - (u (x + s) - u x))) := by
      rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      have h2a : ∑ s ∈ T, (u (x + s) - u x) *
          (∑ r ∈ T, (u (x + s) - u (x + s + r)) - ∑ r ∈ T, (u x - u (x + r))) =
          ∑ s ∈ T, ∑ r ∈ T, (u (x + s) - u x) *
            ((u (x + s) - u (x + s + r)) - (u x - u (x + r))) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h2a, Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [show x + s + r = x + r + s by abel]; ring
    rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((1 / 2 : ℝ) * ·) <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hid]
  exact mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma hasDerivAt_addCayleyHeat_sub (T : Finset G) (t : ℝ) (f : G → ℝ) (y : G) (s : ℝ) :
    HasDerivAt (fun r ↦ (addCayleyHeat T (t - r) *ᵥ f) y)
      (((addCayley (T : Set G)).lapMatrix ℝ *ᵥ (addCayleyHeat T (t - s) *ᵥ f)) y) s := by
  have h1 : HasDerivAt (fun r ↦ (addCayleyHeat T (t - r) *ᵥ f) y)
      (-((addCayleyHeat T (t - s) *ᵥ ((addCayley (T : Set G)).lapMatrix ℝ *ᵥ f)) y) * (0 - 1)) s :=
    (addCayleyHeat_hasDerivAt_mulVec T f y (t - s)).comp s
      ((hasDerivAt_const s t).fun_sub (hasDerivAt_id s))
  have hcomm : (addCayleyHeat T (t - s) * (addCayley (T : Set G)).lapMatrix ℝ) *ᵥ f =
      ((addCayley (T : Set G)).lapMatrix ℝ * addCayleyHeat T (t - s)) *ᵥ f := by
    rw [addCayleyHeat_comm_lapMatrix]
  convert h1 using 1
  rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]; ring

private lemma hasDerivAt_addCayleyHeat_mulVec_fun (T : Finset G) (g g' : ℝ → G → ℝ)
    (hg : ∀ y s, HasDerivAt (fun u ↦ g u y) (g' s y) s) (x : G) (s : ℝ) :
    HasDerivAt (fun u ↦ (addCayleyHeat T u *ᵥ g u) x)
      ((addCayleyHeat T s *ᵥ (-(addCayley (T : Set G)).lapMatrix ℝ *ᵥ g s + g' s)) x) s := by
  have hentry : ∀ y : G, HasDerivAt (fun u ↦ addCayleyHeat T u x y)
      (-((addCayleyHeat T s * (addCayley (T : Set G)).lapMatrix ℝ) x y)) s := fun y ↦ by
    have h := addCayleyHeat_hasDerivAt_mulVec T (Pi.single y 1) x s
    rw [Matrix.mulVec_mulVec] at h; simpa [Matrix.mulVec_single] using h
  have hsum : HasDerivAt (fun u ↦ ∑ y : G, addCayleyHeat T u x y * g u y)
      (∑ y : G, (-((addCayleyHeat T s * (addCayley (T : Set G)).lapMatrix ℝ) x y) * g s y +
        addCayleyHeat T s x y * g' s y)) s :=
    HasDerivAt.fun_sum fun y _ ↦ (hentry y).fun_mul (hg y s)
  change HasDerivAt (fun u ↦ ∑ y : G, addCayleyHeat T u x y * g u y) _ s
  convert hsum using 1
  rw [Matrix.mulVec_add, Pi.add_apply, Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply,
    Matrix.mulVec_mulVec, Finset.sum_add_distrib]
  congr 1; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, neg_mul]

/-- **Abelian Bakry–Émery gradient commutation (`CD(0, ∞)`)**:
$\Gamma(P_t f, P_t f)(x) \le (P_t \Gamma(f, f))(x)$ for all $t \ge 0$. -/
theorem addCayley_carre_heat_le (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    {t : ℝ} (ht : 0 ≤ t) (f : G → ℝ) (x : G) :
    addCayleyCarre T (addCayleyHeat T t *ᵥ f) (addCayleyHeat T t *ᵥ f) x ≤
      (addCayleyHeat T t *ᵥ fun y ↦ addCayleyCarre T f f y) x := by
  let L := (addCayley (T : Set G)).lapMatrix ℝ
  let u : ℝ → G → ℝ := fun s ↦ addCayleyHeat T (t - s) *ᵥ f
  let g : ℝ → G → ℝ := fun s y ↦ addCayleyCarre T (u s) (u s) y
  let g' : ℝ → G → ℝ := fun s y ↦ 2 * addCayleyCarre T (u s) (L *ᵥ u s) y
  have hg_deriv : ∀ y s, HasDerivAt (fun r ↦ g r y) (g' s y) s := fun y s ↦ by
    have hterm : ∀ r₀ : G, HasDerivAt (fun r ↦ (u r (y + r₀) - u r y) * (u r (y + r₀) - u r y))
        (2 * ((u s (y + r₀) - u s y) * ((L *ᵥ u s) (y + r₀) - (L *ᵥ u s) y))) s := fun r₀ ↦ by
      have hd := (hasDerivAt_addCayleyHeat_sub T t f (y + r₀) s).fun_sub
        (hasDerivAt_addCayleyHeat_sub T t f y s)
      convert hd.fun_mul hd using 1; ring
    have hsum := (HasDerivAt.fun_sum fun r₀ (_ : r₀ ∈ T) ↦ hterm r₀).const_mul (1 / 2 : ℝ)
    change HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ∑ r₀ ∈ T,
      (u r (y + r₀) - u r y) * (u r (y + r₀) - u r y)) _ s
    convert hsum using 1; simp only [g', addCayleyCarre_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let φ : ℝ → ℝ := fun s ↦ (addCayleyHeat T s *ᵥ g s) x
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ ((addCayleyHeat T s *ᵥ (-(L *ᵥ g s) + g' s)) x) s :=
    fun s ↦ by
      simpa [φ, Matrix.neg_mulVec] using hasDerivAt_addCayleyHeat_mulVec_fun T g g' hg_deriv x s
  have hmono : MonotoneOn φ (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt)
      fun s hs ↦ by
        simpa [Matrix.mulVec_zero] using addCayleyHeat_mulVec_mono T (interior_subset hs).1
          (f := 0) (g := -(L *ᵥ g s) + g' s) (fun y ↦ abelian_gammaTwo_nonneg T hTsymm (u s) y) x
  simpa [φ, g, u, addCayleyHeat_zero] using
    hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht

/-- **Abelian Bakry–Émery reverse Poincaré bound**:
$2 t \Gamma(P_t f, P_t f)(x) \le (P_t (f^2))(x) - ((P_t f)(x))^2$ for all $t \ge 0$. -/
theorem addCayley_two_mul_carre_heat_le (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    {t : ℝ} (ht : 0 ≤ t) (f : G → ℝ) (x : G) :
    2 * t * addCayleyCarre T (addCayleyHeat T t *ᵥ f) (addCayleyHeat T t *ᵥ f) x ≤
      (addCayleyHeat T t *ᵥ fun y ↦ f y ^ 2) x - (addCayleyHeat T t *ᵥ f) x ^ 2 := by
  let L := (addCayley (T : Set G)).lapMatrix ℝ
  let u : ℝ → G → ℝ := fun s ↦ addCayleyHeat T (t - s) *ᵥ f
  let g : ℝ → G → ℝ := fun s y ↦ u s y ^ 2
  let g' : ℝ → G → ℝ := fun s y ↦ 2 * u s y * (L *ᵥ u s) y
  have hg_deriv : ∀ y s, HasDerivAt (fun r ↦ g r y) (g' s y) s := fun y s ↦ by
    have hd := (hasDerivAt_addCayleyHeat_sub T t f y s).fun_pow 2
    convert hd using 1; simp [g', u, L, mul_assoc]
  let c : ℝ := 2 * addCayleyCarre T (addCayleyHeat T t *ᵥ f) (addCayleyHeat T t *ᵥ f) x
  let ψ : ℝ → ℝ := fun s ↦ (addCayleyHeat T s *ᵥ g s) x - c * s
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ ((addCayleyHeat T s *ᵥ (-(L *ᵥ g s) + g' s)) x - c) s := fun s ↦ by
    have h1 := hasDerivAt_addCayleyHeat_mulVec_fun T g g' hg_deriv x s
    have h2 : HasDerivAt (fun r : ℝ ↦ c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
    simpa [ψ, Matrix.neg_mulVec] using h1.fun_sub h2
  have hmono : MonotoneOn ψ (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hψ_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ_deriv s).hasDerivWithinAt)
      fun s hs ↦ by
        have hvec : -(L *ᵥ g s) + g' s = (2 : ℝ) • fun y ↦ addCayleyCarre T (u s) (u s) y := by
          ext y
          have hleib := two_mul_addCayleyCarre_eq T hTsymm (u s) (u s) y
          rw [show u s * u s = g s by ext z; simp [g, sq]] at hleib
          simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, g']; linarith
        have hPeq : addCayleyHeat T s *ᵥ u s = addCayleyHeat T t *ᵥ f := by
          rw [Matrix.mulVec_mulVec, ← addCayleyHeat_add, add_sub_cancel]
        have hcd0 := addCayley_carre_heat_le T hTsymm (interior_subset hs).1 (u s) x
        rw [hPeq] at hcd0
        rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; linarith
  have hle := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [ψ, g, u, sub_zero, sub_self, addCayleyHeat_zero, Matrix.one_mulVec, mul_zero] at hle
  linarith

/-- Pointwise gradient decay for $[0, 1]$-valued functions:
$\Gamma(P_t f, P_t f)(x) \le \frac{1}{8 t}$ for $t > 0$. -/
theorem addCayley_carre_heat_le_of_mem_Icc (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    {t : ℝ} (ht : 0 < t) {f : G → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : G) :
    addCayleyCarre T (addCayleyHeat T t *ᵥ f) (addCayleyHeat T t *ᵥ f) x ≤ 1 / (8 * t) := by
  have h1 := addCayley_two_mul_carre_heat_le T hTsymm ht.le f x
  have hPsq := addCayleyHeat_mulVec_mono T ht.le (f := fun y ↦ f y ^ 2) (g := f)
    (fun y ↦ by nlinarith [(hf y).1, (hf y).2]) x
  have hquad : (addCayleyHeat T t *ᵥ f) x - (addCayleyHeat T t *ᵥ f) x ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((addCayleyHeat T t *ᵥ f) x - 1 / 2)]
  rw [le_div_iff₀ (by positivity)]; linarith

end BakryEmery

/-! ### 4. Klartag–Kozma–Ralli–Tetali Buser Inequality -/

section BuserIndicatorBounds

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma sum_cut_pairs_eq_outCutArcCount (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    (A : Finset G) :
    ∑ x : G, (T.filter fun s ↦ x ∈ A ∧ x + s ∉ A).card =
      (addCayley (T : Set G)).toDigraph.outCutArcCount A := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.1 + p.2))
    (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.2.2, ?_⟩
      rw [toDigraph_adj, addCayley_adj_iff_sub_mem (fun s hs ↦ hTsymm s hs)]
      exact ⟨fun h : p.1 = p.1 + p.2 ↦ hp.2.2 (h ▸ hp.2.1), by simpa using hp.1⟩)
    (fun p₁ _ p₂ _ h ↦ Sigma.ext (congrArg Prod.fst h)
      (heq_of_eq (add_left_cancel ((show p₁.1 = p₂.1 from congrArg Prod.fst h) ▸
        (show p₁.1 + p₁.2 = p₂.1 + p₂.2 from congrArg Prod.snd h)))))
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj] at hq
      have hadj := (addCayley_adj_iff_sub_mem (fun s hs ↦ hTsymm s hs)).mp hq.2.2
      exact ⟨⟨q.1, -q.1 + q.2⟩, by simp [Finset.mem_coe.mp hadj.2, hq.1, hq.2.1], by simp⟩)

private lemma sum_indicator_carre_eq_outCutArcCount (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    (A : Finset G) :
    ∑ x : G, 2 * addCayleyCarre T (fun y ↦ if y ∈ A then 1 else 0)
        (fun y ↦ if y ∈ A then 1 else 0) x =
      2 * ((addCayley (T : Set G)).toDigraph.outCutArcCount A : ℝ) := by
  classical
  simp_rw [two_mul_indicator_carre T A]
  rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul]; congr 1
  have hsplit : ∀ x : G,
      (T.filter fun s ↦ (x ∈ A ∧ x + s ∉ A) ∨ (x ∉ A ∧ x + s ∈ A)).card =
        (T.filter fun s ↦ x ∈ A ∧ x + s ∉ A).card +
        (T.filter fun s ↦ x ∉ A ∧ x + s ∈ A).card := fun x ↦ by
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.1 h1.1
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hout2 : ∑ x : G, (T.filter fun s ↦ x ∉ A ∧ x + s ∈ A).card =
      (addCayley (T : Set G)).toDigraph.outCutArcCount A := by
    have h1 := sum_cut_pairs_eq_outCutArcCount T hTsymm Aᶜ
    have hcompl : (addCayley (T : Set G)).toDigraph.outCutArcCount Aᶜ =
        (addCayley (T : Set G)).toDigraph.outCutArcCount A := by
      rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter]
      exact Finset.card_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
          not_not, toDigraph_adj] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun q hq ↦ ⟨q.swap, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, not_not, toDigraph_adj] at hq ⊢; exact ⟨hq.2.1, hq.1, hq.2.2.symm⟩,
          Prod.swap_swap q⟩)
    simpa [hcompl] using h1
  rw [sum_cut_pairs_eq_outCutArcCount T hTsymm A, hout2, two_mul]

/-- Heat-semigroup upper bound on the indicator Dirichlet energy deficit:
$\langle \mathbf{1}_A, \mathbf{1}_A - P_t \mathbf{1}_A \rangle \le |E(A, A^c)| \sqrt{t}$. -/
theorem addCayley_heat_indicator_le (T : Finset G) (hTsymm : ∀ s ∈ T, -s ∈ T)
    (A : Finset G) {t : ℝ} (ht : 0 ≤ t) :
    let f : G → ℝ := fun x ↦ if x ∈ A then 1 else 0
    f ⬝ᵥ (f - addCayleyHeat T t *ᵥ f) ≤
      ((addCayley (T : Set G)).toDigraph.outCutArcCount A : ℝ) * Real.sqrt t := by
  intro f
  let L := (addCayley (T : Set G)).lapMatrix ℝ
  let c : ℝ := ((addCayley (T : Set G)).toDigraph.outCutArcCount A : ℝ)
  let η : ℝ → ℝ := fun s ↦ f ⬝ᵥ (f - addCayleyHeat T s *ᵥ f)
  have hf01 : ∀ y : G, 0 ≤ f y ∧ f y ≤ 1 := fun y ↦ by by_cases h : y ∈ A <;> simp [f, h]
  have hη_deriv : ∀ s : ℝ,
      HasDerivAt η (∑ x : G, addCayleyCarre T f (addCayleyHeat T s *ᵥ f) x) s := fun s ↦ by
    rw [sum_addCayleyCarre_eq_dotProduct_lapMatrix T hTsymm]
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have h1 := ((hasDerivAt_const s (f x)).fun_sub
      (addCayleyHeat_hasDerivAt_mulVec T f x s)).const_mul (f x)
    have hcomm : (addCayleyHeat T s * L) *ᵥ f = (L * addCayleyHeat T s) *ᵥ f := by
      rw [addCayleyHeat_comm_lapMatrix]
    convert h1 using 1; rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec]; ring
  have hη_bound : ∀ s : ℝ, 0 < s →
      ∑ x : G, addCayleyCarre T f (addCayleyHeat T s *ᵥ f) x ≤ c / (2 * Real.sqrt s) := by
    intro s hs
    have hpt : ∀ x : G, addCayleyCarre T f (addCayleyHeat T s *ᵥ f) x ≤
        (2 * addCayleyCarre T f f x) / (4 * Real.sqrt s) := fun x ↦ by
      set n : ℕ := (T.filter fun r ↦ (x ∈ A ∧ x + r ∉ A) ∨ (x ∉ A ∧ x + r ∈ A)).card
      have hn : 2 * addCayleyCarre T f f x = (n : ℝ) := two_mul_indicator_carre T A x
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rcases eq_or_ne n 0 with h0 | hn0
        · simp [h0]
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h16 : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hstep : Real.sqrt ((n : ℝ) / 2) * Real.sqrt (1 / (8 * s)) =
          Real.sqrt (n : ℝ) / (4 * Real.sqrt s) := by
        rw [← Real.sqrt_mul (by positivity),
          show (n : ℝ) / 2 * (1 / (8 * s)) = (n : ℝ) / (16 * s) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), h16]
      calc
        addCayleyCarre T f (addCayleyHeat T s *ᵥ f) x
            ≤ Real.sqrt ((n : ℝ) / 2) * Real.sqrt (1 / (8 * s)) :=
              (addCayleyCarre_le_sqrt T f _ x).trans <| by
                rw [show addCayleyCarre T f f x = (n : ℝ) / 2 by linarith]
                exact mul_le_mul_of_nonneg_left
                  (Real.sqrt_le_sqrt (addCayley_carre_heat_le_of_mem_Icc T hTsymm hs hf01 x))
                  (Real.sqrt_nonneg _)
        _ ≤ (n : ℝ) / (4 * Real.sqrt s) := hstep.trans_le (by gcongr)
        _ = (2 * addCayleyCarre T f f x) / (4 * Real.sqrt s) := by rw [hn]
    calc
      ∑ x : G, addCayleyCarre T f (addCayleyHeat T s *ᵥ f) x
          ≤ (∑ x : G, 2 * addCayleyCarre T f f x) / (4 * Real.sqrt s) := by
            rw [Finset.sum_div]; exact Finset.sum_le_sum fun x _ ↦ hpt x
      _ = (2 * c) / (4 * Real.sqrt s) := by rw [sum_indicator_carre_eq_outCutArcCount T hTsymm A]
      _ = c / (2 * Real.sqrt s) := by ring
  let g : ℝ → ℝ := fun s ↦ c * Real.sqrt s - η s
  have hmono : MonotoneOn g (Set.Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (((continuous_const.mul Real.continuous_sqrt).sub
        (continuous_iff_continuousAt.mpr fun s ↦ (hη_deriv s).continuousAt)).continuousOn)
      (fun s hs ↦ by
        have hs' : s ∈ Set.Ioo 0 t := by rwa [← interior_Icc]
        exact (((Real.hasDerivAt_sqrt (ne_of_gt hs'.1)).const_mul c).fun_sub
          (hη_deriv s)).hasDerivWithinAt)
      fun s hs ↦ by
        have hs' : s ∈ Set.Ioo 0 t := by rwa [← interior_Icc]
        have hb := hη_bound s hs'.1
        have : c * (1 / (2 * Real.sqrt s)) = c / (2 * Real.sqrt s) := by ring
        linarith
  have h0t := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hη0 : η 0 = 0 := by simp [η, addCayleyHeat_zero]
  simp only [g, Real.sqrt_zero, mul_zero, hη0, sub_zero, sub_nonneg] at h0t; exact h0t

/-- Spectral lower bound on the indicator Dirichlet energy deficit for $2 |A| \le |G|$. -/
theorem addCayley_heat_indicator_ge (T : Finset G) (A : Finset G)
    (hhalf : 2 * A.card ≤ Fintype.card G) {t : ℝ} (ht : 0 ≤ t) :
    let f : G → ℝ := fun x ↦ if x ∈ A then 1 else 0
    (1 - Real.exp (-t * (addCayley (T : Set G)).algebraicConnectivity)) * (A.card : ℝ) / 2 ≤
      f ⬝ᵥ (f - addCayleyHeat T t *ᵥ f) := by
  intro f; let Γ := addCayley (T : Set G)
  by_cases hA0 : A.card = 0
  · have hf0 : f = 0 := by ext x; simp [f, show x ∉ A by rw [Finset.card_eq_zero.mp hA0]; simp]
    simp [hA0, hf0]
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card G by omega)
  let hH := Γ.isHermitian_lapMatrix ℝ
  let b := hH.eigenvectorBasis; let lam := hH.eigenvalues
  let c0 : ℝ := (A.card : ℝ) / (Fintype.card G : ℝ)
  let wVec : G → ℝ := fun x ↦ f x - c0
  have hfsum : ∑ x : G, f x = (A.card : ℝ) := by simp [f]
  have hw_sum : ∑ x : G, wVec x = 0 := by
    simp only [wVec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hfsum, c0, mul_div_cancel₀ _ (ne_of_gt hNpos), sub_self]
  have hdot_eq : f ⬝ᵥ (f - addCayleyHeat T t *ᵥ f) =
      wVec ⬝ᵥ (wVec - addCayleyHeat T t *ᵥ wVec) := by
    have hsplit : f = wVec + fun _ ↦ c0 := by ext x; simp [wVec]
    have hP_sub : f - addCayleyHeat T t *ᵥ f = wVec - addCayleyHeat T t *ᵥ wVec := by
      conv_lhs => rw [hsplit]
      rw [Matrix.mulVec_add, addCayleyHeat_mulVec_const]
      ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hP_sub]; conv_lhs => rw [hsplit]
    rw [add_dotProduct]
    have hPw_sum : ∑ x : G, (addCayleyHeat T t *ᵥ wVec) x = 0 := by
      have h1 : (1 : G → ℝ) ⬝ᵥ (addCayleyHeat T t *ᵥ wVec) =
          (addCayleyHeat T t *ᵥ (1 : G → ℝ)) ⬝ᵥ wVec := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, addCayleyHeat_transpose]
      rw [addCayleyHeat_mulVec_one] at h1
      simpa [dotProduct] using h1.trans (by simpa [dotProduct] using hw_sum)
    have horth : (fun _ : G ↦ c0) ⬝ᵥ (wVec - addCayleyHeat T t *ᵥ wVec) = 0 := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, hw_sum,
        hPw_sum, sub_self, mul_zero]
    rw [horth, add_zero]
  let wLp : EuclideanSpace ℝ G := WithLp.toLp 2 wVec
  have hspec : wVec ⬝ᵥ (wVec - addCayleyHeat T t *ᵥ wVec) =
      ∑ i : G, (1 - Real.exp (-t * lam i)) * ⟪b i, wLp⟫_ℝ ^ 2 := by
    have hPw_repr : wVec - addCayleyHeat T t *ᵥ wVec =
        ∑ i : G, ((1 - Real.exp (-t * lam i)) * ⟪b i, wLp⟫_ℝ) • ⇑(b i) := by
      conv_lhs => enter [1]; rw [lapMatrix_eigenvectorBasis_repr T wVec]
      conv_lhs => enter [2, 2]; rw [lapMatrix_eigenvectorBasis_repr T wVec]
      rw [Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, addCayleyHeat_def,
        exp_smul_neg_mulVec_of_eigenvector _ (hH.mulVec_eigenvectorBasis i) t,
        smul_smul, ← sub_smul]
      congr 1; ring
    rw [hPw_repr, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hdot_i : wVec ⬝ᵥ ⇑(b i) = ⟪b i, wLp⟫_ℝ := by
      rw [PiLp.inner_apply]; simp only [wLp, dotProduct, RCLike.inner_apply, conj_trivial]
    rw [hdot_i]; ring
  have hnorm_w : ∑ i : G, ⟪b i, wLp⟫_ℝ ^ 2 = (A.card : ℝ) * (1 - c0) := by
    have hp := b.sum_sq_norm_inner_right wLp
    simp only [Real.norm_eq_abs, sq_abs] at hp
    rw [hp, EuclideanSpace.norm_sq_eq]
    have hfsq : ∑ x : G, f x ^ 2 = (A.card : ℝ) := by
      rw [← hfsum]; exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [f, hx]
    have h1 : ∑ x : G, ‖wLp x‖ ^ 2 = ∑ x : G, (f x - c0) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ by simp [wLp, wVec, Real.norm_eq_abs, sq_abs]
    rw [h1]
    have hexp : ∑ x : G, (f x - c0) ^ 2 =
        (∑ x : G, f x ^ 2) - 2 * c0 * (∑ x : G, f x) + (Fintype.card G : ℝ) * c0 ^ 2 := by
      have : ∀ x : G, (f x - c0) ^ 2 = (f x ^ 2 - 2 * c0 * f x) + c0 ^ 2 := fun _ ↦ by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, hfsq, hfsum]; dsimp [c0]; field_simp; ring
  have hcard_half : (A.card : ℝ) / 2 ≤ (A.card : ℝ) * (1 - c0) := by
    have h2 : 2 * (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hhalf
    have hc0_le : c0 ≤ 1 / 2 := by dsimp [c0]; rw [div_le_iff₀ hNpos]; linarith
    nlinarith [show (0 : ℝ) ≤ (A.card : ℝ) by positivity]
  rw [hdot_eq, hspec]
  by_cases hconn : Γ.Connected
  · have hterm_ge : ∀ i : G,
        (1 - Real.exp (-t * Γ.algebraicConnectivity)) * ⟪b i, wLp⟫_ℝ ^ 2 ≤
          (1 - Real.exp (-t * lam i)) * ⟪b i, wLp⟫_ℝ ^ 2 := fun i ↦ by
      by_cases hsum0 : ∑ x : G, b i x = 0
      · have hne : (⇑(b i) : G → ℝ) ≠ 0 := fun h0 ↦ by
          have hn := b.orthonormal.1 i
          simp [show b i = 0 from PiLp.ext fun x ↦ congrFun h0 x] at hn
        have hge :=
          algebraicConnectivity_le_of_eigenvector Γ hne hsum0 (hH.mulVec_eigenvectorBasis i)
        exact mul_le_mul_of_nonneg_right
          (by linarith [Real.exp_le_exp.mpr (show -t * lam i ≤ -t * Γ.algebraicConnectivity by
            nlinarith)]) (sq_nonneg _)
      · have hlam0 : hH.eigenvalues i = 0 := by
          have h1 : (1 : G → ℝ) ⬝ᵥ (Γ.lapMatrix ℝ *ᵥ ⇑(b i)) = 0 := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, isSymm_lapMatrix,
              lapMatrix_mulVec_one_eq_zero, zero_dotProduct]
          rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at h1
          have h1' : hH.eigenvalues i * ∑ x : G, b i x = 0 := by simpa [dotProduct] using h1
          exact (mul_eq_zero.mp h1').resolve_right hsum0
        have hker : Γ.lapMatrix ℝ *ᵥ ⇑(b i) = 0 := by
          rw [hH.mulVec_eigenvectorBasis i, hlam0, zero_smul]
        have hconst := (lapMatrix_mulVec_eq_zero_iff_forall_reachable Γ).mp hker
        have horth_i : ⟪b i, wLp⟫_ℝ = 0 := by
          rw [PiLp.inner_apply]
          have hall : ∀ x : G, b i x * wVec x = b i 0 * wVec x := fun x ↦
            congrArg (· * wVec x) (hconst x 0 (hconn x 0))
          simp only [wLp, RCLike.inner_apply, conj_trivial, mul_comm (wVec _)]
          rw [Finset.sum_congr rfl fun x _ ↦ hall x, ← Finset.mul_sum, hw_sum, mul_zero]
        simp [horth_i]
    have hexp_le1 : Real.exp (-t * Γ.algebraicConnectivity) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [algebraicConnectivity_nonneg Γ])
    calc
      (1 - Real.exp (-t * Γ.algebraicConnectivity)) * (A.card : ℝ) / 2
          = (1 - Real.exp (-t * Γ.algebraicConnectivity)) * ((A.card : ℝ) / 2) := by ring
      _ ≤ (1 - Real.exp (-t * Γ.algebraicConnectivity)) * ∑ i : G, ⟪b i, wLp⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left (hcard_half.trans_eq hnorm_w.symm) (by linarith)
      _ = ∑ i : G, (1 - Real.exp (-t * Γ.algebraicConnectivity)) * ⟪b i, wLp⟫_ℝ ^ 2 :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ i : G, (1 - Real.exp (-t * lam i)) * ⟪b i, wLp⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm_ge i
  · have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have ha0 : Γ.algebraicConnectivity = 0 := le_antisymm
      (not_lt.mp fun hp ↦ hconn ((algebraicConnectivity_pos_iff_connected Γ (by omega)).mp hp))
      (algebraicConnectivity_nonneg Γ)
    rw [ha0, mul_zero, Real.exp_zero, sub_self, zero_mul, zero_div]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
    have hlam_nn : 0 ≤ lam i := by
      have hpsd := (posSemidef_lapMatrix ℝ Γ).dotProduct_mulVec_nonneg ⇑(b i)
      rw [star_trivial, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul] at hpsd
      have hunit : (⇑(b i) : G → ℝ) ⬝ᵥ ⇑(b i) = 1 := by
        have hn := b.orthonormal.1 i
        have hnsq : ‖b i‖ ^ 2 = ∑ x : G, b i x ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
        rw [hn, one_pow] at hnsq
        simpa [dotProduct, sq] using hnsq.symm
      change 0 ≤ lam i * _ at hpsd
      rwa [hunit, mul_one] at hpsd
    linarith [Real.exp_le_one_iff.mpr (show -t * lam i ≤ 0 by nlinarith)]

end BuserIndicatorBounds

section BuserTheorem

variable {G : Type*} [AddCommGroup G] [Fintype G]

open scoped Pointwise in
/-- **Klartag–Kozma–Ralli–Tetali Buser Inequality**: for every finite abelian group `G` and every
subset `S : Set G`, the algebraic connectivity of `SimpleGraph.addCayley S` is bounded above by
`16` times the square of its unnormalized edge-isoperimetric number. -/
theorem addCayley_algebraicConnectivity_le_sixteen_mul_edgeIsoperimetric_sq [DecidableEq G]
    (S : Set G) [DecidableRel (addCayley S).Adj] :
    (addCayley S).algebraicConnectivity ≤ 16 * (addCayley S).edgeIsoperimetric ^ 2 := by
  classical
  let T : Finset G := Finset.univ.filter fun s ↦ s ∈ S ∨ -s ∈ S
  have hTsymm : ∀ s ∈ T, -s ∈ T := fun s hs ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at hs ⊢
    exact hs.symm
  have hgraph : addCayley S = addCayley (T : Set G) := by
    have hcoe : (T : Set G) = S ∪ -S := by ext s; simp [T]
    rw [hcoe, addCayley_union, addCayley_neg, sup_idem]
  have hconn_eq : (addCayley S).algebraicConnectivity =
      (addCayley (T : Set G)).algebraicConnectivity := by
    congr 1
  rw [hconn_eq, hgraph]
  let Γ := addCayley (T : Set G)
  by_cases hcard : 2 ≤ Fintype.card G
  · by_cases hpos : 0 < Γ.algebraicConnectivity
    · obtain ⟨A, hApos, hAhalf, hAiso⟩ := Γ.exists_finset_edgeIsoperimetric_eq hcard
      set lam : ℝ := Γ.algebraicConnectivity
      have ht : 0 ≤ 1 / lam := by positivity
      have hup := addCayley_heat_indicator_le T hTsymm A ht
      have hlo := addCayley_heat_indicator_ge T A hAhalf ht
      have hcomb : (1 - Real.exp (-(1 / lam) * lam)) * (A.card : ℝ) / 2 ≤
          (Γ.toDigraph.outCutArcCount A : ℝ) * Real.sqrt (1 / lam) := hlo.trans hup
      rw [show -(1 / lam) * lam = -1 from by field_simp] at hcomb
      have hexp1 : 1 / 2 ≤ 1 - Real.exp (-1) := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have hinv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        linarith
      have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
      have hquarter : (A.card : ℝ) / 4 ≤
          (Γ.toDigraph.outCutArcCount A : ℝ) * Real.sqrt (1 / lam) := by
        have : (A.card : ℝ) / 4 ≤ (1 - Real.exp (-1)) * (A.card : ℝ) / 2 := by nlinarith
        exact this.trans hcomb
      have hsqrt_div : Real.sqrt (1 / lam) = 1 / Real.sqrt lam := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [hsqrt_div] at hquarter
      have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hpos
      have hmul : (A.card : ℝ) * Real.sqrt lam ≤ 4 * (Γ.toDigraph.outCutArcCount A : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hquarter (by positivity : 0 ≤ 4 * Real.sqrt lam)
        have h2 : (Γ.toDigraph.outCutArcCount A : ℝ) * (1 / Real.sqrt lam) *
            (4 * Real.sqrt lam) = 4 * (Γ.toDigraph.outCutArcCount A : ℝ) := by
          field_simp [ne_of_gt hsqrt_pos]
        nlinarith
      have hsqrt_le : Real.sqrt lam ≤ 4 * Γ.edgeIsoperimetric := by
        rw [hAiso, ← mul_div_assoc, le_div_iff₀ hAposR]
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hsqrt_le 2
      rwa [Real.sq_sqrt hpos.le, mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] at hsq
    · have ha0 : Γ.algebraicConnectivity = 0 :=
        le_antisymm (not_lt.mp hpos) (algebraicConnectivity_nonneg Γ)
      rw [ha0]; positivity
  · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [algebraicConnectivity_of_subsingleton]; positivity

end BuserTheorem

/-! ### 5. Fourier Diagonalization and Character Spectrum -/

section CharacterSpectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Character eigenvalue $\lambda_S(\chi) = \sum_{s \in S} (1 - \mathrm{Re}(e^{2\pi i \chi(s)}))$
of the combinatorial Laplacian on `SimpleGraph.addCayley S`. -/
noncomputable def addCayleyCharEig (S : Set G) (χ : G →+ UnitAddCircle) : ℝ :=
  let _ := Classical.decPred (· ∈ S)
  ∑ s ∈ Finset.univ.filter (· ∈ S), (1 - (AddCircle.toCircle (χ s) : ℂ).re)

/-- Explicit `Finset` formula for `SimpleGraph.addCayleyCharEig`. -/
lemma addCayleyCharEig_def (S : Set G) [Fintype S] (χ : G →+ UnitAddCircle) :
    addCayleyCharEig S χ = ∑ s ∈ S.toFinset, (1 - (AddCircle.toCircle (χ s) : ℂ).re) := by
  classical
  unfold addCayleyCharEig
  exact Finset.sum_congr (by ext s; simp) fun _ _ ↦ rfl

private lemma toCircle_re_eq_cos_two_pi_norm (θ : UnitAddCircle) :
    (AddCircle.toCircle θ : ℂ).re = Real.cos (2 * Real.pi * ‖θ‖) := by
  induction θ using QuotientAddGroup.induction_on with | H r =>
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_zero, add_zero, UnitAddCircle.norm_eq]
  have hper : Real.cos (2 * Real.pi * |r - ↑(round r)|) =
      Real.cos (2 * Real.pi * (r - ↑(round r))) := by
    rcases abs_cases (r - ↑(round r)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [hper, mul_sub, show 2 * Real.pi * (round r : ℝ) = (round r : ℤ) * (2 * Real.pi) by ring,
    Real.cos_sub_int_mul_two_pi]

/-- Cosine representation of `SimpleGraph.addCayleyCharEig` in terms of `‖χ s‖`. -/
theorem addCayleyCharEig_eq_sum_cos (S : Set G) [Fintype S] (χ : G →+ UnitAddCircle) :
    addCayleyCharEig S χ = ∑ s ∈ S.toFinset, (1 - Real.cos (2 * Real.pi * ‖χ s‖)) := by
  rw [addCayleyCharEig_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [toCircle_re_eq_cos_two_pi_norm]

/-- Sine-squared representation of `SimpleGraph.addCayleyCharEig` in terms of `‖χ s‖`. -/
theorem addCayleyCharEig_eq_two_mul_sum_sin_sq (S : Set G) [Fintype S]
    (χ : G →+ UnitAddCircle) :
    addCayleyCharEig S χ = 2 * ∑ s ∈ S.toFinset, Real.sin (Real.pi * ‖χ s‖) ^ 2 := by
  rw [addCayleyCharEig_eq_sum_cos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show 2 * Real.pi * ‖χ s‖ = 2 * (Real.pi * ‖χ s‖) by ring, Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (Real.pi * ‖χ s‖)]

/-- Nonnegativity of `SimpleGraph.addCayleyCharEig`. -/
theorem addCayleyCharEig_nonneg (S : Set G) (χ : G →+ UnitAddCircle) :
    0 ≤ addCayleyCharEig S χ := by
  classical
  rw [addCayleyCharEig_eq_two_mul_sum_sin_sq]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =]
theorem addCayleyCharEig_zero (S : Set G) :
    addCayleyCharEig S (0 : G →+ UnitAddCircle) = 0 := by
  classical
  simp [addCayleyCharEig_def]

private noncomputable def toComplexAddChar (χ : G →+ UnitAddCircle) : AddChar G ℂ where
  toFun x := (AddCircle.toCircle (χ x) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddCircle.toCircle_add]; rfl

omit [Fintype G] in
private lemma toComplexAddChar_bijective [Finite G] :
    Function.Bijective (toComplexAddChar (G := G)) := by
  let toCircChar : AddChar UnitAddCircle Circle :=
    { toFun := AddCircle.toCircle
      map_zero_eq_one' := by simp
      map_add_eq_mul' := AddCircle.toCircle_add }
  have hbij1 : Function.Bijective
      (fun χ : G →+ UnitAddCircle ↦ toCircChar.compAddMonoidHom χ) := by
    refine ⟨fun χ₁ χ₂ h ↦ ?_, fun ψ ↦ ?_⟩
    · ext x
      have hx : AddCircle.toCircle (χ₁ x) = AddCircle.toCircle (χ₂ x) :=
        congrArg (fun φ : AddChar G Circle ↦ φ x) h
      exact AddCircle.injective_toCircle one_ne_zero hx
    · let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      have he : ∀ θ : UnitAddCircle, e θ = AddCircle.toCircle θ :=
        AddCircle.homeomorphCircle_apply one_ne_zero
      have hsymm_mul : ∀ u v : Circle, e.symm (u * v) = e.symm u + e.symm v := fun u v ↦
        AddCircle.injective_toCircle one_ne_zero <| by
          rw [AddCircle.toCircle_add, ← he, ← he, ← he, e.apply_symm_apply, e.apply_symm_apply,
            e.apply_symm_apply]
      have hsymm_one : e.symm 1 = 0 :=
        AddCircle.injective_toCircle one_ne_zero <| by rw [← he, e.apply_symm_apply]; simp
      refine ⟨{ toFun := fun x ↦ e.symm (ψ x)
                map_zero' := by rw [ψ.map_zero_eq_one, hsymm_one]
                map_add' := fun x y ↦ by rw [ψ.map_add_eq_mul, hsymm_mul] }, ?_⟩
      ext x
      have hx : AddCircle.toCircle (e.symm (ψ x)) = ψ x := by rw [← he, e.apply_symm_apply]
      exact congrArg (Subtype.val : Circle → ℂ) hx
  have hcomp : toComplexAddChar (G := G) =
      (AddChar.circleEquivComplex (α := G)) ∘
        (fun χ : G →+ UnitAddCircle ↦ toCircChar.compAddMonoidHom χ) := by
    ext χ x; rfl
  rw [hcomp]
  exact AddChar.circleEquivComplex.bijective.comp hbij1

private lemma lapMatrix_mulVec_toComplexAddChar [DecidableEq G] {S : Set G}
    [DecidableRel (addCayley S).Adj] (hSsymm : ∀ s ∈ S, -s ∈ S) (χ : G →+ UnitAddCircle) :
    (addCayley S).lapMatrix ℂ *ᵥ ⇑(toComplexAddChar χ) =
      (addCayleyCharEig S χ : ℂ) • ⇑(toComplexAddChar χ) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let T := S.toFinset
  have hTsymm : ∀ s ∈ T, -s ∈ T := fun s hs ↦
    Set.mem_toFinset.mpr (hSsymm s (Set.mem_toFinset.mp hs))
  have hlap : (addCayley S).lapMatrix ℂ = (addCayley (T : Set G)).lapMatrix ℂ := by
    have hgraph : addCayley S = addCayley (T : Set G) := by rw [Set.coe_toFinset]
    ext u v
    by_cases huv : u = v
    · subst huv
      have hnb : (addCayley S).neighborFinset u = (addCayley (T : Set G)).neighborFinset u := by
        ext w; simp [hgraph]
      simp only [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        Matrix.of_apply, (addCayley S).loopless.irrefl u, (addCayley (T : Set G)).loopless.irrefl u,
        ↓reduceIte, sub_zero, Nat.cast_inj]
      rw [degree, degree, hnb]
    · simp only [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ huv, Matrix.of_apply, zero_sub, neg_inj]
      by_cases h : (addCayley S).Adj u v
      · have h' : (addCayley (T : Set G)).Adj u v := hgraph ▸ h
        simp [h, h']
      · have h' : ¬ (addCayley (T : Set G)).Adj u v := hgraph ▸ h
        simp [h, h']
  ext x
  rw [hlap, addCayley_lapMatrix_mulVec T hTsymm (R := ℂ) (⇑(toComplexAddChar χ)) x,
    Pi.smul_apply, smul_eq_mul]
  have hfactor : ∑ s ∈ T, (toComplexAddChar χ x - toComplexAddChar χ (x + s)) =
      (∑ s ∈ T, (1 - toComplexAddChar χ s)) * toComplexAddChar χ x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(toComplexAddChar χ).map_add_eq_mul]; ring
  rw [hfactor]
  congr 1
  have him0 : ∑ s ∈ T, (AddCircle.toCircle (χ s) : ℂ).im = 0 := by
    have hneg : ∑ s ∈ T, (AddCircle.toCircle (χ s) : ℂ).im =
        ∑ s ∈ T, -(AddCircle.toCircle (χ s) : ℂ).im :=
      Finset.sum_bij (fun s _ ↦ -s) (fun s hs ↦ hTsymm s hs) (fun _ _ _ _ h ↦ neg_injective h)
        (fun s hs ↦ ⟨-s, hTsymm s hs, neg_neg s⟩) fun s _ ↦ by
          have h1 : (AddCircle.toCircle (χ (-s)) : ℂ) =
              starRingEnd ℂ (AddCircle.toCircle (χ s) : ℂ) := by
            rw [map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
          have him := congrArg Complex.im h1
          rw [Complex.conj_im] at him
          linarith
    rw [Finset.sum_neg_distrib] at hneg; linarith
  rw [addCayleyCharEig_def, Complex.ofReal_sum]
  apply Complex.ext
  · simp [toComplexAddChar, T]
  · simp [toComplexAddChar, T, Finset.sum_sub_distrib, him0]

omit [AddCommGroup G] in
private lemma lapMatrix_complex_entry_im [DecidableEq G] (H : SimpleGraph G) [DecidableRel H.Adj]
    (x y : G) : (H.lapMatrix ℂ x y).im = 0 := by
  by_cases hxy : x = y
  · subst hxy; simp [lapMatrix, degMatrix, adjMatrix]
  · by_cases hadj : H.Adj x y <;>
      simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hxy, adjMatrix, hadj]

omit [AddCommGroup G] in
private lemma lapMatrix_complex_entry_re [DecidableEq G] (H : SimpleGraph G) [DecidableRel H.Adj]
    (x y : G) : (H.lapMatrix ℂ x y).re = H.lapMatrix ℝ x y := by
  by_cases hxy : x = y
  · subst hxy; simp [lapMatrix, degMatrix, adjMatrix]
  · by_cases hadj : H.Adj x y <;>
      simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hxy, adjMatrix, hadj]

/-- The real part of a character `x ↦ Re(e^{2π i χ(x)})` is an eigenvector of the abelian Cayley
Laplacian with eigenvalue `SimpleGraph.addCayleyCharEig S χ`. -/
theorem addCayley_lapMatrix_mulVec_toCircle_re [DecidableEq G] {S : Set G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) [DecidableRel (addCayley S).Adj]
    (χ : G →+ UnitAddCircle) :
    (addCayley S).lapMatrix ℝ *ᵥ (fun x ↦ (AddCircle.toCircle (χ x) : ℂ).re) =
      addCayleyCharEig S χ • fun x ↦ (AddCircle.toCircle (χ x) : ℂ).re := by
  have hc := lapMatrix_mulVec_toComplexAddChar hSsymm χ
  ext x
  have hx := congrArg Complex.re (congrFun hc x)
  have hlhs : (((addCayley S).lapMatrix ℂ *ᵥ ⇑(toComplexAddChar χ)) x).re =
      ((addCayley S).lapMatrix ℝ *ᵥ fun y ↦ (AddCircle.toCircle (χ y) : ℂ).re) x := by
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Complex.mul_re, lapMatrix_complex_entry_re, lapMatrix_complex_entry_im, zero_mul, sub_zero]
    rfl
  have hrhs : (((addCayleyCharEig S χ : ℂ) • ⇑(toComplexAddChar χ)) x).re =
      (addCayleyCharEig S χ • fun y ↦ (AddCircle.toCircle (χ y) : ℂ).re) x := by
    simp [toComplexAddChar, Complex.mul_re]
  exact hlhs.symm.trans (hx.trans hrhs)

/-- The imaginary part of a character `x ↦ Im(e^{2π i χ(x)})` is an eigenvector of the abelian
Cayley Laplacian with eigenvalue `SimpleGraph.addCayleyCharEig S χ`. -/
theorem addCayley_lapMatrix_mulVec_toCircle_im [DecidableEq G] {S : Set G}
    (hSsymm : ∀ s ∈ S, -s ∈ S) [DecidableRel (addCayley S).Adj]
    (χ : G →+ UnitAddCircle) :
    (addCayley S).lapMatrix ℝ *ᵥ (fun x ↦ (AddCircle.toCircle (χ x) : ℂ).im) =
      addCayleyCharEig S χ • fun x ↦ (AddCircle.toCircle (χ x) : ℂ).im := by
  have hc := lapMatrix_mulVec_toComplexAddChar hSsymm χ
  ext x
  have hx := congrArg Complex.im (congrFun hc x)
  have hlhs : (((addCayley S).lapMatrix ℂ *ᵥ ⇑(toComplexAddChar χ)) x).im =
      ((addCayley S).lapMatrix ℝ *ᵥ fun y ↦ (AddCircle.toCircle (χ y) : ℂ).im) x := by
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Complex.mul_im, lapMatrix_complex_entry_re, lapMatrix_complex_entry_im, zero_mul, add_zero]
    rfl
  have hrhs : (((addCayleyCharEig S χ : ℂ) • ⇑(toComplexAddChar χ)) x).im =
      (addCayleyCharEig S χ • fun y ↦ (AddCircle.toCircle (χ y) : ℂ).im) x := by
    simp [toComplexAddChar, Complex.mul_im]
  exact hlhs.symm.trans (hx.trans hrhs)

/-- Every nontrivial character `χ ≠ 0` bounds `SimpleGraph.algebraicConnectivity` above. -/
theorem addCayley_algebraicConnectivity_le_character [DecidableEq G] {S : Set G}
    [DecidableRel (addCayley S).Adj]
    (hSsymm : ∀ s ∈ S, -s ∈ S) {χ : G →+ UnitAddCircle} (hχ : χ ≠ 0) :
    (addCayley S).algebraicConnectivity ≤ addCayleyCharEig S χ := by
  classical
  let u : G → ℝ := fun x ↦ (AddCircle.toCircle (χ x) : ℂ).re
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have h1 : u 0 = 1 := by simp [u]
    simp [hu0] at h1
  have hψ_ne : toComplexAddChar χ ≠ 0 := fun hψ0 ↦
    hχ (toComplexAddChar_bijective.injective (hψ0.trans (by ext x; simp [toComplexAddChar])))
  have hu_sum : ∑ x : G, u x = 0 := by
    have hcsum : ∑ x : G, toComplexAddChar χ x = 0 :=
      (AddChar.sum_eq_ite (toComplexAddChar χ)).trans (ite_eq_right_iff.mpr fun h ↦ (hψ_ne h).elim)
    simpa [u, toComplexAddChar, Complex.re_sum] using congrArg Complex.re hcsum
  exact algebraicConnectivity_le_of_eigenvector (addCayley S) hu_ne hu_sum
    (addCayley_lapMatrix_mulVec_toCircle_re hSsymm χ)

/-- On any nontrivial finite abelian group `G`, the algebraic connectivity of `addCayley S` is
attained by a nontrivial character `χ : G →+ UnitAddCircle`. -/
theorem exists_nontrivial_character_algebraicConnectivity_eq [DecidableEq G] [Nontrivial G]
    {S : Set G} [DecidableRel (addCayley S).Adj]
    (hSsymm : ∀ s ∈ S, -s ∈ S) :
    ∃ χ : G →+ UnitAddCircle, χ ≠ 0 ∧
      (addCayley S).algebraicConnectivity = addCayleyCharEig S χ := by
  classical
  obtain ⟨u, hu1, hu0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity (addCayley S)
  let uC : G → ℂ := fun x ↦ (u x : ℂ)
  have huC_ne : uC ≠ 0 := fun h ↦ by
    have : ∀ x, u x = 0 := fun x ↦ Complex.ofReal_eq_zero.mp (congrFun h x)
    simp [this] at hu1
  have huC_eig : (addCayley S).lapMatrix ℂ *ᵥ uC =
      ((addCayley S).algebraicConnectivity : ℂ) • uC := by
    ext x
    have hx := congrFun heig x
    have hlhs : ((addCayley S).lapMatrix ℂ *ᵥ uC) x = (((addCayley S).lapMatrix ℝ *ᵥ u) x : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      apply Complex.ext <;>
        simp [Complex.mul_re, Complex.mul_im, lapMatrix_complex_entry_re,
          lapMatrix_complex_entry_im, uC]
    rw [hlhs, hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul]
  let B := AddChar.complexBasis G
  have hrepr : uC = ∑ ψ : AddChar G ℂ, B.repr uC ψ • ⇑ψ := by
    have h := (B.sum_repr uC).symm
    simpa [B] using h
  have hc0 : B.repr uC 0 = 0 := by
    have hsumC : ∑ x : G, uC x = 0 := by
      simpa [uC, ← Complex.ofReal_sum] using congrArg (Complex.ofReal : ℝ → ℂ) hu0
    have h1 : ∑ x : G, uC x = ∑ ψ : AddChar G ℂ, B.repr uC ψ * ∑ x : G, ψ x := by
      conv_lhs => rw [hrepr]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : ∑ ψ : AddChar G ℂ, B.repr uC ψ * (∑ x : G, ψ x) =
        B.repr uC 0 * (Fintype.card G : ℂ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro ψ _ hψ0
        rw [AddChar.sum_eq_ite ψ, ite_eq_right_iff.mpr fun h ↦ (hψ0 h).elim, mul_zero]
      · simp
    rw [h1, h2] at hsumC
    exact (mul_eq_zero.mp hsumC).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hex : ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧ B.repr uC ψ ≠ 0 := by
    by_contra! hall
    apply huC_ne
    rw [hrepr]
    refine Finset.sum_eq_zero fun ψ _ ↦ ?_
    by_cases hψ : ψ = 0
    · subst hψ; simp [hc0]
    · simp [hall ψ hψ]
  obtain ⟨ψ, hψ_ne, hcψ⟩ := hex
  obtain ⟨χ, rfl⟩ := toComplexAddChar_bijective.surjective ψ
  have hχ_ne : χ ≠ 0 := fun h ↦ hψ_ne (by subst h; ext x; simp [toComplexAddChar])
  refine ⟨χ, hχ_ne, ?_⟩
  let inv : AddChar G ℂ → (G →+ UnitAddCircle) :=
    Function.surjInv (toComplexAddChar_bijective (G := G)).surjective
  have hLu1 : (addCayley S).lapMatrix ℂ *ᵥ uC =
      ∑ φ : AddChar G ℂ, (B.repr uC φ * ((addCayley S).algebraicConnectivity : ℂ)) • B φ := by
    rw [huC_eig]
    conv_lhs => rw [hrepr]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun φ _ ↦ by
      rw [AddChar.complexBasis_apply, smul_smul, mul_comm]
  have hLu2 : (addCayley S).lapMatrix ℂ *ᵥ uC =
      ∑ φ : AddChar G ℂ, (B.repr uC φ * (addCayleyCharEig S (inv φ) : ℂ)) • B φ := by
    conv_lhs => rw [hrepr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hφ : toComplexAddChar (inv φ) = φ :=
      Function.surjInv_eq (toComplexAddChar_bijective (G := G)).surjective φ
    rw [Matrix.mulVec_smul, ← hφ, lapMatrix_mulVec_toComplexAddChar hSsymm (inv φ), hφ,
      AddChar.complexBasis_apply, smul_smul]
  have hsinv : inv (toComplexAddChar χ) = χ :=
    (toComplexAddChar_bijective (G := G)).injective
      (Function.surjInv_eq (toComplexAddChar_bijective (G := G)).surjective _)
  have hcoeff := (B.ext_elem_iff.mp (hLu1.symm.trans hLu2)) (toComplexAddChar χ)
  have hcoeff' : (addCayley S).algebraicConnectivity = addCayleyCharEig S χ ∨
      B.repr uC (toComplexAddChar χ) = 0 := by
    simpa [Finsupp.single_apply, hsinv] using hcoeff
  exact hcoeff'.resolve_right hcψ

/-- **Fourier character formula for algebraic connectivity**: for every finite abelian group `G`
and symmetric subset `S`, the algebraic connectivity of `addCayley S` equals the infimum of
`addCayleyCharEig S χ` over nontrivial characters `χ ≠ 0`. -/
theorem addCayley_algebraicConnectivity_eq_inf_character [DecidableEq G] {S : Set G}
    [DecidableRel (addCayley S).Adj] (hSsymm : ∀ s ∈ S, -s ∈ S) :
    (addCayley S).algebraicConnectivity =
      sInf {r : ℝ | ∃ χ : G →+ UnitAddCircle, χ ≠ 0 ∧ r = addCayleyCharEig S χ} := by
  by_cases hsub : Subsingleton G
  · rw [algebraicConnectivity_of_subsingleton]
    have hempty : {r : ℝ | ∃ χ : G →+ UnitAddCircle, χ ≠ 0 ∧ r = addCayleyCharEig S χ} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro χ hχ _
      exact hχ (AddMonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero])
    rw [hempty, Real.sInf_empty]
  · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨χ₀, hχ₀_ne, hχ₀_eq⟩ := exists_nontrivial_character_algebraicConnectivity_eq hSsymm
    refine le_antisymm ?_ ?_
    · exact le_csInf ⟨addCayleyCharEig S χ₀, χ₀, hχ₀_ne, rfl⟩ fun _ ⟨χ, hχ, hr⟩ ↦
        hr ▸ addCayley_algebraicConnectivity_le_character hSsymm hχ
    · rw [hχ₀_eq]
      exact csInf_le ⟨0, fun _ ⟨χ, _, hr⟩ ↦ hr ▸ addCayleyCharEig_nonneg S χ⟩ ⟨χ₀, hχ₀_ne, rfl⟩

end CharacterSpectrum

/-! ### 6. Concrete `[Nontrivial]` Witness on `ZMod 4` -/

section Witness

/-- Concrete nontrivial witness: the `4`-cycle `SimpleGraph.addCayley ({1, 3} : Set (ZMod 4))` has
combinatorial Laplacian algebraic connectivity `2`. -/
theorem addCayley_zmod_four_algebraicConnectivity_eq_two :
    (addCayley ({1, 3} : Set (ZMod 4))).algebraicConnectivity = 2 := by
  let S : Set (ZMod 4) := {1, 3}
  have hSsymm : ∀ s ∈ S, -s ∈ S := by
    intro s hs; rcases hs with rfl | rfl
    · right; decide
    · left; decide
  have hpair : S.toFinset = ({1, 3} : Finset (ZMod 4)) := by ext x; simp [S]
  have heig_ge : ∀ χ : ZMod 4 →+ UnitAddCircle, χ ≠ 0 → 2 ≤ addCayleyCharEig S χ := by
    intro χ hχ
    rw [addCayleyCharEig_def, hpair, Finset.sum_pair (by decide : (1 : ZMod 4) ≠ 3)]
    have h3 : (3 : ZMod 4) = -(1 : ZMod 4) := by decide
    let z : Circle := AddCircle.toCircle (χ 1)
    have hz_inv : (AddCircle.toCircle (χ 3) : ℂ).re = (z : ℂ).re := by
      rw [h3, map_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_re]
    change 2 ≤ (1 - (z : ℂ).re) + (1 - (AddCircle.toCircle (χ 3) : ℂ).re)
    rw [hz_inv]
    have hz4 : z ^ 4 = 1 := by
      rw [← AddCircle.toCircle_nsmul, ← map_nsmul]
      have h4 : 4 • (1 : ZMod 4) = 0 := by decide
      rw [h4, map_zero, AddCircle.toCircle_zero]
    have hz_ne1 : z ≠ 1 := fun hz1 ↦ hχ <| AddMonoidHom.ext fun x ↦ by
      have hχ1 : χ 1 = 0 := AddCircle.injective_toCircle one_ne_zero (by simpa [z] using hz1)
      have hx_nsmul : x = x.val • (1 : ZMod 4) := by
        rw [nsmul_one, ZMod.natCast_zmod_val]
      change χ x = 0
      rw [hx_nsmul, map_nsmul, hχ1, nsmul_zero]
    have hzc4 : (z : ℂ) ^ 4 = 1 := by
      simpa using congrArg (Subtype.val : Circle → ℂ) hz4
    have hfac : ((z : ℂ) ^ 2 - 1) * ((z : ℂ) ^ 2 + 1) = 0 := by linear_combination hzc4
    rcases mul_eq_zero.mp hfac with hz2 | hz2
    · have hfac2 : ((z : ℂ) - 1) * ((z : ℂ) + 1) = 0 := by linear_combination hz2
      rcases mul_eq_zero.mp hfac2 with hm1 | hp1
      · exact False.elim (hz_ne1 (Subtype.ext (sub_eq_zero.mp hm1)))
      · have hzm1 : (z : ℂ) = -1 := eq_neg_of_add_eq_zero_left hp1
        rw [hzm1]; norm_num
    · have hz2' : (z : ℂ) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz2
      have hre_im : (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = -1 := by
        simpa [sq, Complex.mul_re] using congrArg Complex.re hz2'
      have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
        have hn1 : Complex.normSq (z : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
        simpa [Complex.normSq_apply, sq] using hn1
      have hre0 : (z : ℂ).re = 0 := sq_eq_zero_iff.mp (by linarith)
      rw [hre0]; norm_num
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  obtain ⟨χ₁, hχ₁_ne, hχ₁_eq⟩ := exists_nontrivial_character_algebraicConnectivity_eq hSsymm
  refine le_antisymm ?_ (hχ₁_eq ▸ heig_ge χ₁ hχ₁_ne)
  let χ₀ : ZMod 4 →+ UnitAddCircle := ZMod.toAddCircle
  have hχ₀_ne : χ₀ ≠ 0 := fun h ↦ by
    have h1 : ZMod.toAddCircle (1 : ZMod 4) = 0 := congrFun (congrArg DFunLike.coe h) 1
    rw [ZMod.toAddCircle_eq_zero] at h1
    revert h1; decide
  refine (addCayley_algebraicConnectivity_le_character hSsymm hχ₀_ne).trans ?_
  rw [addCayleyCharEig_eq_sum_cos, hpair, Finset.sum_pair (by decide : (1 : ZMod 4) ≠ 3)]
  have hn1 : ‖χ₀ 1‖ = 1 / 4 := by
    change ‖ZMod.toAddCircle ((1 : ℕ) : ZMod 4)‖ = 1 / 4
    rw [ZMod.toAddCircle_natCast, Nat.cast_one, Nat.cast_ofNat,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num),
      abs_of_pos (by norm_num)]
  have hn3 : ‖χ₀ 3‖ = 1 / 4 := by
    rw [show (3 : ZMod 4) = -1 by decide, map_neg, norm_neg, hn1]
  rw [hn1, hn3, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

end Witness

end SimpleGraph
