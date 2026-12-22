module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Discrete Multiplicative Derivatives, Gowers Box Norms, and $U^2$ Fourier Inversion

Finite-group higher-order Fourier foundations for `PaperLib.Dynamics.NilfactorGowers`:
discrete hypercube operations, multiplicative derivatives, Gowers box inner products, recursive
slice factorizations, the Gowers–Cauchy–Schwarz inequality, $U^d$ seminorm/norm laws, $U^2$
character Fourier inversion, and quadratic Gauss phase $U^2$-vs-$U^3$ separation on `ZMod N`.

## Main declarations
* `AddCommGroup.cubeWeight`, `AddCommGroup.parityConj`, `AddCommGroup.cubeShift`,
  `AddCommGroup.mulDeriv`, `AddCommGroup.iterMulDeriv`, `AddCommGroup.gowersBoxInner`,
  `AddCommGroup.gowersBoxDiag`, `AddCommGroup.gowersNorm`, `AddCommGroup.gowersSeminorm`,
  `AddCommGroup.WithGowersNorm`.
* `AddCommGroup.iterMulDeriv_eq_prod`, `AddCommGroup.gowersBoxInner_succ_eq_expect_mul_conj`,
  `AddCommGroup.gowersBoxInner_succ_eq_expect_gowersBoxInner`,
  `AddCommGroup.norm_gowersBoxInner_le`, `AddCommGroup.gowersNorm_add_le`,
  `AddCommGroup.gowersNorm_le_succ`, `AddCommGroup.gowersNorm_eq_zero_iff`.
* `AddChar.charFourierCoeff`, `AddChar.gowersNorm_two_pow_four_eq_sum_charFourierCoeff`,
  `AddChar.exists_sq_le_norm_charFourierCoeff`, `ZMod.quadGaussPhase`,
  `ZMod.gowersNorm_two_lt_gowersNorm_three_quadGaussPhase`.

## References

* Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov, *Asymptotically sharp bounds for affine subspace
  statistics in $\mathbb F_2^n$*, arXiv:2607.25920 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace AddCommGroup
/-! ### Discrete Cube Operations, Multiplicative Derivatives, and Gowers Box Norms -/
section Definitions
/-- Hamming weight $|\omega|_1 = \#\{i \mid \omega(i) = \mathrm{true}\}$ on $\{0, 1\}^d$. -/
def cubeWeight {d : ℕ} (ω : Fin d → Bool) : ℕ := #{i | ω i}

/-- Definitional unfolding of `AddCommGroup.cubeWeight`. -/
lemma cubeWeight_def {d : ℕ} (ω : Fin d → Bool) : cubeWeight ω = #{i | ω i} := rfl

private lemma cubeWeight_eq_sum {d : ℕ} (ω : Fin d → Bool) :
    cubeWeight ω = ∑ i, if ω i = true then 1 else 0 := by simp [cubeWeight]

/-- The empty hypercube vertex has Hamming weight $0$. -/
@[simp, grind =] lemma cubeWeight_zero (ω : Fin 0 → Bool) : cubeWeight ω = 0 := by simp [cubeWeight]

/-- The all-`false` vertex in $\{0, 1\}^d$ has Hamming weight $0$. -/
@[simp, grind =] lemma cubeWeight_const_false (d : ℕ) :
    cubeWeight (fun _ : Fin d ↦ false) = 0 := by simp [cubeWeight]

/-- The all-`true` vertex in $\{0, 1\}^d$ has Hamming weight $d$. -/
@[simp, grind =] lemma cubeWeight_const_true (d : ℕ) :
    cubeWeight (fun _ : Fin d ↦ true) = d := by simp [cubeWeight]

/-- Appending `false` to a hypercube vertex preserves its Hamming weight. -/
@[simp, grind =] lemma cubeWeight_snoc_false {d : ℕ} (ω : Fin d → Bool) :
    cubeWeight (Fin.snoc ω false) = cubeWeight ω := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum, Fin.sum_univ_castSucc]; simp

/-- Appending `true` to a hypercube vertex increases its Hamming weight by $1$. -/
@[simp, grind =] lemma cubeWeight_snoc_true {d : ℕ} (ω : Fin d → Bool) :
    cubeWeight (Fin.snoc ω true) = cubeWeight ω + 1 := by
  rw [cubeWeight_eq_sum, cubeWeight_eq_sum, Fin.sum_univ_castSucc]; simp

/-- The Hamming weight of a vertex in $\{0, 1\}^d$ is at most $d$. -/
lemma cubeWeight_le {d : ℕ} (ω : Fin d → Bool) : cubeWeight ω ≤ d := by
  simpa [cubeWeight] using card_filter_le (univ : Finset (Fin d)) (fun i ↦ ω i)

/-- Parity conjugation $\mathcal{C}^k(z)$ ($z$ for $k$ even, $\overline{z}$ for $k$ odd). -/
noncomputable def parityConj (k : ℕ) (z : ℂ) : ℂ := if Even k then z else starRingEnd ℂ z

/-- Definitional unfolding of `AddCommGroup.parityConj`. -/
lemma parityConj_def (k : ℕ) (z : ℂ) :
    parityConj k z = if Even k then z else starRingEnd ℂ z := rfl

/-- Parity conjugation of order $0$ is the identity. -/
@[simp, grind =] lemma parityConj_zero (z : ℂ) : parityConj 0 z = z := by simp [parityConj]

/-- Parity conjugation of order $1$ is complex conjugation. -/
@[simp, grind =] lemma parityConj_one (z : ℂ) : parityConj 1 z = starRingEnd ℂ z := by
  simp [parityConj]

/-- Parity conjugation of even order is the identity. -/
lemma parityConj_of_even {k : ℕ} (hk : Even k) (z : ℂ) : parityConj k z = z := by
  simp [parityConj, hk]

/-- Parity conjugation of odd order is complex conjugation. -/
lemma parityConj_of_odd {k : ℕ} (hk : Odd k) (z : ℂ) : parityConj k z = starRingEnd ℂ z := by
  simp [parityConj, Nat.not_even_iff_odd.mpr hk]

/-- Parity conjugation maps $0$ to $0$. -/
@[simp, grind =] lemma parityConj_zero_right (k : ℕ) : parityConj k 0 = 0 :=
  by simp only [parityConj]; split_ifs <;> simp

/-- Parity conjugation maps $1$ to $1$. -/
@[simp, grind =] lemma parityConj_one_right (k : ℕ) : parityConj k 1 = 1 :=
  by simp only [parityConj]; split_ifs <;> simp

/-- Parity conjugation distributes over addition. -/
@[simp, grind =] lemma parityConj_add_right (k : ℕ) (w z : ℂ) :
    parityConj k (w + z) = parityConj k w + parityConj k z := by
  simp only [parityConj]; split_ifs <;> simp

/-- Parity conjugation distributes over multiplication. -/
@[simp, grind =] lemma parityConj_mul_right (k : ℕ) (w z : ℂ) :
    parityConj k (w * z) = parityConj k w * parityConj k z := by
  simp only [parityConj]; split_ifs <;> simp

/-- Parity conjugation preserves the complex modulus. -/
@[simp, grind =] lemma norm_parityConj (k : ℕ) (z : ℂ) : ‖parityConj k z‖ = ‖z‖ :=
  by simp only [parityConj]; split_ifs <;> simp

/-- Parity conjugation of any fixed order is an involution. -/
@[simp, grind =] lemma parityConj_involutive (k : ℕ) (z : ℂ) :
    parityConj k (parityConj k z) = z := by simp only [parityConj]; split_ifs <;> simp

/-- Composition law $\mathcal{C}^{m+n}(z) = \mathcal{C}^m(\mathcal{C}^n(z))$. -/
lemma parityConj_add (m n : ℕ) (z : ℂ) : parityConj (m + n) z = parityConj m (parityConj n z) := by
  simp only [parityConj, Nat.even_add]
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [hm, hn]

/-- Parity conjugation commutes with complex conjugation. -/
lemma parityConj_conj (k : ℕ) (z : ℂ) :
    parityConj k (starRingEnd ℂ z) = starRingEnd ℂ (parityConj k z) :=
  by simp only [parityConj]; split_ifs <;> rfl

private lemma parityConj_sub {d k : ℕ} (hk : k ≤ d) (z : ℂ) :
    parityConj (d - k) z = parityConj d (parityConj k z) := by
  have h := parityConj_add (d - k) k (parityConj k z)
  rw [Nat.sub_add_cancel hk, parityConj_involutive] at h; exact h.symm

private lemma parityConj_prod {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℂ) :
    parityConj k (∏ i ∈ s, g i) = ∏ i ∈ s, parityConj k (g i) := by
  simp only [parityConj]; split_ifs <;> simp [map_prod]

private lemma parityConj_expect {ι : Type*} (s : Finset ι) (k : ℕ) (g : ι → ℂ) :
    parityConj k (𝔼 i ∈ s, g i) = 𝔼 i ∈ s, parityConj k (g i) := by
  simp only [parityConj]; split_ifs; exacts [rfl, map_expect (starRingEnd ℂ) g s]

/-- Hypercube dot shift $\omega \cdot h = \sum_{i=1}^d \omega_i h_i \in G$. -/
def cubeShift {d : ℕ} {G : Type*} [AddCommMonoid G] (ω : Fin d → Bool) (h : Fin d → G) : G :=
  ∑ i, if ω i then h i else 0

/-- Definitional unfolding of `AddCommGroup.cubeShift`. -/
lemma cubeShift_def {d : ℕ} {G : Type*} [AddCommMonoid G] (ω : Fin d → Bool) (h : Fin d → G) :
    cubeShift ω h = ∑ i, if ω i then h i else 0 := rfl

/-- The $0$-dimensional hypercube dot shift is $0$. -/
@[simp, grind =] lemma cubeShift_zero {G : Type*} [AddCommMonoid G] (ω : Fin 0 → Bool)
    (h : Fin 0 → G) : cubeShift ω h = 0 := by simp [cubeShift]

/-- The hypercube dot shift at the all-`false` vertex is $0$. -/
@[simp, grind =] lemma cubeShift_const_false {d : ℕ} {G : Type*} [AddCommMonoid G] (h : Fin d → G) :
    cubeShift (fun _ : Fin d ↦ false) h = 0 := by simp [cubeShift]

/-- The hypercube dot shift along the zero step tuple is $0$. -/
@[simp, grind =] lemma cubeShift_zero_right {d : ℕ} {G : Type*} [AddCommMonoid G]
    (ω : Fin d → Bool) : cubeShift ω (0 : Fin d → G) = 0 := by simp [cubeShift]

/-- Appending `false` drops the last step coordinate from `AddCommGroup.cubeShift`. -/
@[simp, grind =] lemma cubeShift_snoc_false {d : ℕ} {G : Type*} [AddCommMonoid G] (ω : Fin d → Bool)
    (h : Fin (d + 1) → G) : cubeShift (Fin.snoc ω false) h = cubeShift ω (Fin.init h) := by
  simp [cubeShift, Fin.sum_univ_castSucc, Fin.init]

/-- Appending `true` adds the last step coordinate to `AddCommGroup.cubeShift`. -/
@[simp, grind =] lemma cubeShift_snoc_true {d : ℕ} {G : Type*} [AddCommMonoid G] (ω : Fin d → Bool)
    (h : Fin (d + 1) → G) :
    cubeShift (Fin.snoc ω true) h = cubeShift ω (Fin.init h) + h (Fin.last d) := by
  simp [cubeShift, Fin.sum_univ_castSucc, Fin.init]

/-- Discrete multiplicative derivative $(\Delta_h f)(x) = f(x + h)\,\overline{f(x)}$. -/
noncomputable def mulDeriv {G : Type*} [Add G] (h : G) (f : G → ℂ) (x : G) : ℂ :=
  f (x + h) * starRingEnd ℂ (f x)

/-- Definitional unfolding of `AddCommGroup.mulDeriv`. -/
lemma mulDeriv_def {G : Type*} [Add G] (h : G) (f : G → ℂ) :
    mulDeriv h f = fun x ↦ f (x + h) * starRingEnd ℂ (f x) := rfl

/-- Pointwise evaluation of `AddCommGroup.mulDeriv`. -/
@[simp, grind =] lemma mulDeriv_apply {G : Type*} [Add G] (h : G) (f : G → ℂ) (x : G) :
    mulDeriv h f x = f (x + h) * starRingEnd ℂ (f x) := rfl

/-- The multiplicative derivative of the zero function is zero. -/
@[simp, grind =] lemma mulDeriv_zero_right {G : Type*} [Add G] (h : G) :
    mulDeriv h (0 : G → ℂ) = 0 := by ext; simp

/-- The multiplicative derivative of the constant unit function is $1$. -/
@[simp, grind =] lemma mulDeriv_one_right {G : Type*} [Add G] (h : G) :
    mulDeriv h (1 : G → ℂ) = 1 := by ext; simp

/-- At zero step $h = 0$, $(\Delta_0 f)(x) = |f(x)|^2$. -/
lemma mulDeriv_zero_step {G : Type*} [AddZeroClass G] (f : G → ℂ) (x : G) :
    mulDeriv 0 f x = (‖f x‖ : ℂ) ^ 2 := by
  rw [mulDeriv_apply, add_zero, mul_comm, Complex.conj_mul']

/-- Iterated discrete multiplicative derivative $\Delta_h^{(d)} f : G \to \mathbb{C}$. -/
noncomputable def iterMulDeriv : ∀ {d : ℕ} {G : Type*} [Add G], (Fin d → G) → (G → ℂ) → G → ℂ
  | 0, _, _, _, f => f
  | d + 1, _, _, h, f => mulDeriv (h (Fin.last d)) (iterMulDeriv (Fin.init h) f)

/-- The $0$-fold iterated multiplicative derivative is the identity. -/
@[simp, grind =] lemma iterMulDeriv_zero {G : Type*} [Add G] (h : Fin 0 → G) (f : G → ℂ) :
    iterMulDeriv h f = f := rfl

/-- Recursive step for the $(d + 1)$-fold iterated multiplicative derivative. -/
@[simp, grind =] lemma iterMulDeriv_succ {d : ℕ} {G : Type*} [Add G]
    (h : Fin (d + 1) → G) (f : G → ℂ) :
    iterMulDeriv h f = mulDeriv (h (Fin.last d)) (iterMulDeriv (Fin.init h) f) := rfl
section BoxDefs
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- Degree-$d$ Gowers box inner product $\langle f_\omega \rangle_{\square^d(G)}$. -/
noncomputable def gowersBoxInner {d : ℕ} (f : (Fin d → Bool) → G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : (Fin d → G),
    ∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (f ω (x + cubeShift ω h))

/-- Definitional unfolding of `AddCommGroup.gowersBoxInner`. -/
lemma gowersBoxInner_def {d : ℕ} (f : (Fin d → Bool) → G → ℂ) : gowersBoxInner f =
    𝔼 x : G, 𝔼 h : (Fin d → G),
      ∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (f ω (x + cubeShift ω h)) := rfl

/-- Diagonal degree-$d$ Gowers box evaluation $\Lambda_{\square^d}(f)$. -/
noncomputable def gowersBoxDiag (d : ℕ) (f : G → ℂ) : ℂ :=
  gowersBoxInner (fun _ : Fin d → Bool ↦ f)

/-- Definitional unfolding of `AddCommGroup.gowersBoxDiag`. -/
lemma gowersBoxDiag_def (d : ℕ) (f : G → ℂ) :
    gowersBoxDiag d f = gowersBoxInner (fun _ : Fin d → Bool ↦ f) := rfl

/-- Gowers $U^d(G)$ functional $\|f\|_{U^d(G)} = (\mathrm{Re}\,\Lambda_{\square^d}(f))^{1/2^d}$. -/
noncomputable def gowersNorm (d : ℕ) (f : G → ℂ) : ℝ :=
  (gowersBoxDiag d f).re ^ ((1 : ℝ) / (2 ^ d : ℝ))

/-- Definitional unfolding of `AddCommGroup.gowersNorm`. -/
lemma gowersNorm_def (d : ℕ) (f : G → ℂ) :
    gowersNorm d f = (gowersBoxDiag d f).re ^ ((1 : ℝ) / (2 ^ d : ℝ)) := rfl
end BoxDefs
end Definitions

/-! ### Cube-Derivative Expansion, Slice Factorizations, and Positivity -/
section RecursivePositivity
private def finSnocEquiv (d : ℕ) (α : Type*) : ((Fin d → α) × α) ≃ (Fin (d + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last d)),
    fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩

private lemma prod_cube_succ {d : ℕ} {M : Type*} [CommMonoid M] (F : (Fin (d + 1) → Bool) → M) :
    (∏ ω : (Fin (d + 1) → Bool), F ω) = (∏ ω' : (Fin d → Bool), F (Fin.snoc ω' false)) *
      (∏ ω' : (Fin d → Bool), F (Fin.snoc ω' true)) := by
  rw [← Fintype.prod_equiv (finSnocEquiv d Bool) (fun p ↦ F (Fin.snoc p.1 p.2)) F (fun _ ↦ rfl),
    Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.prod_bool, mul_comm]

private lemma expect_fin_succ {d : ℕ} {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (Fin (d + 1) → G) → M) :
    (𝔼 h : (Fin (d + 1) → G), F h) = 𝔼 h' : (Fin d → G), 𝔼 t : G, F (Fin.snoc h' t) := by
  rw [← Fintype.expect_equiv (finSnocEquiv d G) (fun p ↦ F (Fin.snoc p.1 p.2)) F (fun _ ↦ rfl),
    ← Finset.expect_product', Finset.univ_product_univ]

/-- **Cube-derivative expansion** of $\Delta_h^{(d)} f(x)$ over $\{0, 1\}^d$. -/
theorem iterMulDeriv_eq_prod {d : ℕ} {A : Type*} [AddCommMonoid A]
    (h : Fin d → A) (f : A → ℂ) (x : A) : iterMulDeriv h f x =
      ∏ ω : (Fin d → Bool), parityConj (d - cubeWeight ω) (f (x + cubeShift ω h)) := by
  induction d generalizing x with
  | zero => rw [iterMulDeriv_zero, Fintype.prod_unique]; simp
  | succ d ih =>
    rw [iterMulDeriv_succ, mulDeriv_apply, ih _ (x + h (Fin.last d)), ih _ x, prod_cube_succ,
      mul_comm]; congr 1
    · rw [map_prod]; refine Finset.prod_congr rfl fun ω' _ ↦ ?_
      have hle := cubeWeight_le ω'
      rw [cubeWeight_snoc_false, cubeShift_snoc_false, show d + 1 - cubeWeight ω' =
        1 + (d - cubeWeight ω') by omega, parityConj_add, parityConj_one]
    · exact Finset.prod_congr rfl fun ω' _ ↦ by
        rw [cubeWeight_snoc_true, cubeShift_snoc_true, Nat.add_sub_add_right,
          show x + h (Fin.last d) + cubeShift ω' (Fin.init h) =
            x + (cubeShift ω' (Fin.init h) + h (Fin.last d)) by abel]
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- Double expectation of $\Delta_h^{(d)} f(x)$ equals $\mathcal{C}^d(\Lambda_{\square^d}(f))$. -/
theorem expect_iterMulDeriv_eq_parityConj_gowersBoxDiag {d : ℕ} (f : G → ℂ) :
    (𝔼 x : G, 𝔼 h : (Fin d → G), iterMulDeriv h f x) = parityConj d (gowersBoxDiag d f) := by
  rw [gowersBoxDiag_def, gowersBoxInner_def, parityConj_expect]
  refine expect_congr rfl fun _ _ ↦ ?_; rw [parityConj_expect]
  refine expect_congr rfl fun _ _ ↦ ?_; rw [iterMulDeriv_eq_prod, parityConj_prod]
  exact prod_congr rfl fun ω _ ↦ parityConj_sub (cubeWeight_le ω) _

/-- **First recursive slice factorization** of `AddCommGroup.gowersBoxInner` at degree $d + 1$. -/
theorem gowersBoxInner_succ_eq_expect_mul_conj {d : ℕ} (f : (Fin (d + 1) → Bool) → G → ℂ) :
    gowersBoxInner f = 𝔼 h' : (Fin d → G),
      (𝔼 x : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' false) (x + cubeShift ω' h'))) *
      starRingEnd ℂ (𝔼 y : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' true) (y + cubeShift ω' h'))) := by
  rw [gowersBoxInner_def, expect_comm, expect_fin_succ]
  refine expect_congr rfl fun h' _ ↦ ?_; rw [expect_comm]
  have hprod (x t : G) : (∏ ω : (Fin (d + 1) → Bool),
      parityConj (cubeWeight ω) (f ω (x + cubeShift ω (Fin.snoc h' t)))) =
      (∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' false) (x + cubeShift ω' h'))) *
      starRingEnd ℂ (∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' true) ((x + t) + cubeShift ω' h'))) := by
    rw [prod_cube_succ, map_prod]; congr 1
    · exact prod_congr rfl fun _ _ ↦ by
        rw [cubeWeight_snoc_false, cubeShift_snoc_false, Fin.init_snoc]
    · exact prod_congr rfl fun ω' _ ↦ by
        rw [cubeWeight_snoc_true, add_comm (cubeWeight ω') 1, parityConj_add, parityConj_one,
          cubeShift_snoc_true, Fin.init_snoc, Fin.snoc_last,
          show x + (cubeShift ω' h' + t) = (x + t) + cubeShift ω' h' by abel]
  have hshift (x : G) : (𝔼 t : G, ∏ ω : (Fin (d + 1) → Bool),
      parityConj (cubeWeight ω) (f ω (x + cubeShift ω (Fin.snoc h' t)))) =
      (∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' false) (x + cubeShift ω' h'))) *
      starRingEnd ℂ (𝔼 y : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' true) (y + cubeShift ω' h'))) := by
    rw [expect_congr rfl fun t _ ↦ hprod x t, ← mul_expect, ← map_expect]
    congr 2; exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
  rw [expect_congr rfl fun x _ ↦ hshift x, ← expect_mul]

/-- **Second recursive slice factorization** of `AddCommGroup.gowersBoxInner` at degree $d + 1$. -/
theorem gowersBoxInner_succ_eq_expect_gowersBoxInner {d : ℕ} (f : (Fin (d + 1) → Bool) → G → ℂ) :
    gowersBoxInner f = 𝔼 t : G, gowersBoxInner (fun ω' x ↦
      f (Fin.snoc ω' false) x * starRingEnd ℂ (f (Fin.snoc ω' true) (x + t))) := by
  rw [gowersBoxInner_def]
  have hexp (x : G) : (𝔼 h : (Fin (d + 1) → G),
      ∏ ω : (Fin (d + 1) → Bool), parityConj (cubeWeight ω) (f ω (x + cubeShift ω h))) =
      𝔼 t : G, 𝔼 h' : (Fin d → G), ∏ ω' : (Fin d → Bool), parityConj (cubeWeight ω')
        (f (Fin.snoc ω' false) (x + cubeShift ω' h') *
          starRingEnd ℂ (f (Fin.snoc ω' true) ((x + cubeShift ω' h') + t))) := by
    rw [expect_fin_succ, expect_comm]
    refine expect_congr rfl fun t _ ↦ expect_congr rfl fun h' _ ↦ ?_
    rw [prod_cube_succ, ← prod_mul_distrib]; exact prod_congr rfl fun ω' _ ↦ by
      rw [cubeWeight_snoc_false, cubeShift_snoc_false, cubeWeight_snoc_true,
        add_comm (cubeWeight ω') 1, parityConj_add, parityConj_one, cubeShift_snoc_true,
        Fin.init_snoc, Fin.snoc_last, parityConj_mul_right, parityConj_conj, add_assoc]
  rw [expect_congr rfl fun x _ ↦ hexp x, expect_comm]; rfl

/-- Pointwise conjugation of all $2^d$ faces conjugates `AddCommGroup.gowersBoxInner`. -/
lemma gowersBoxInner_conj {d : ℕ} (f : (Fin d → Bool) → G → ℂ) :
    gowersBoxInner (fun ω x ↦ starRingEnd ℂ (f ω x)) = starRingEnd ℂ (gowersBoxInner f) := by
  rw [gowersBoxInner_def, gowersBoxInner_def, map_expect]
  refine expect_congr rfl fun _ _ ↦ ?_; rw [map_expect]; refine expect_congr rfl fun _ _ ↦ ?_
  rw [map_prod]; exact prod_congr rfl fun ω _ ↦ parityConj_conj (cubeWeight ω) _

private lemma gowersBoxDiag_conj (d : ℕ) (f : G → ℂ) :
    gowersBoxDiag d (fun x ↦ starRingEnd ℂ (f x)) = starRingEnd ℂ (gowersBoxDiag d f) :=
  gowersBoxInner_conj (fun _ ↦ f)

/-- At degree $d + 1$, $\Lambda_{\square^{d+1}}(f)$ is an expectation of squared slice moduli. -/
theorem gowersBoxDiag_succ_eq_expect_norm_sq {d : ℕ} (f : G → ℂ) :
    gowersBoxDiag (d + 1) f = 𝔼 h' : (Fin d → G),
      ((‖𝔼 x : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (f (x + cubeShift ω' h'))‖ ^ 2 : ℝ) : ℂ) := by
  rw [gowersBoxDiag_def, gowersBoxInner_succ_eq_expect_mul_conj]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]

/-- For every degree $d \ge 1$, $\mathrm{Im}\,\Lambda_{\square^d}(f) = 0$. -/
theorem gowersBoxDiag_im_eq_zero {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) : (gowersBoxDiag d f).im = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [gowersBoxDiag_succ_eq_expect_norm_sq, ← Complex.ofReal_expect, Complex.ofReal_im]

private lemma gowersBoxDiag_succ_re {d : ℕ} (f : G → ℂ) : (gowersBoxDiag (d + 1) f).re =
    𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ ω' : (Fin d → Bool),
      parityConj (cubeWeight ω') (f (x + cubeShift ω' h'))‖ ^ 2 := by
  rw [gowersBoxDiag_succ_eq_expect_norm_sq, ← Complex.ofReal_expect, Complex.ofReal_re]

/-- For every degree $d \ge 1$, $\mathrm{Re}\,\Lambda_{\square^d}(f) \ge 0$. -/
theorem gowersBoxDiag_re_nonneg {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) : 0 ≤ (gowersBoxDiag d f).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [gowersBoxDiag_succ_re]; exact Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Real-to-complex coercion of $\mathrm{Re}\,\Lambda_{\square^d}(f)$ for $d \ge 1$. -/
theorem ofReal_gowersBoxDiag_re {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    ((gowersBoxDiag d f).re : ℂ) = gowersBoxDiag d f :=
  Complex.ext (by simp) (by rw [Complex.ofReal_im, gowersBoxDiag_im_eq_zero hd])

/-- **Inductive difference formula** for $\Lambda_{\square^{d+1}}(f)$ ($d \ge 1$). -/
theorem gowersBoxDiag_succ_eq_expect_mulDeriv {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    gowersBoxDiag (d + 1) f = 𝔼 t : G, gowersBoxDiag d (mulDeriv t f) := by
  rw [gowersBoxDiag_def, gowersBoxInner_succ_eq_expect_gowersBoxInner]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  have hconj : (fun x : G ↦ f x * starRingEnd ℂ (f (x + t))) =
      fun x : G ↦ starRingEnd ℂ (mulDeriv t f x) := by ext x; simp [mulDeriv_apply, mul_comm]
  change gowersBoxDiag d (fun x ↦ f x * starRingEnd ℂ (f (x + t))) = gowersBoxDiag d (mulDeriv t f)
  rw [hconj, gowersBoxDiag_conj, ← ofReal_gowersBoxDiag_re hd (mulDeriv t f), Complex.conj_ofReal]

private lemma gowersBoxDiag_succ_re_eq_expect_mulDeriv {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    (gowersBoxDiag (d + 1) f).re = 𝔼 t : G, (gowersBoxDiag d (mulDeriv t f)).re := by
  rw [gowersBoxDiag_succ_eq_expect_mulDeriv hd f,
    show (𝔼 t : G, gowersBoxDiag d (mulDeriv t f)) =
      (((𝔼 t : G, (gowersBoxDiag d (mulDeriv t f)).re) : ℝ) : ℂ) from
      (Complex.ofReal_expect _ _).symm ▸ Finset.expect_congr rfl fun t _ ↦
        (ofReal_gowersBoxDiag_re hd (mulDeriv t f)).symm,
    Complex.ofReal_re]

/-- $2^d$-th power of $\|f\|_{U^d(G)}$ equals $\mathrm{Re}\,\Lambda_{\square^d}(f)$ ($d \ge 1$). -/
theorem gowersNorm_pow_two_pow {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    (gowersNorm d f) ^ (2 ^ d) = (gowersBoxDiag d f).re := by
  rw [gowersNorm_def, one_div, ← Nat.cast_ofNat, ← Nat.cast_pow,
    Real.rpow_inv_natCast_pow (gowersBoxDiag_re_nonneg hd f) (by positivity)]

/-- Nonnegativity $\|f\|_{U^d(G)} \ge 0$ for every $d \ge 1$. -/
theorem gowersNorm_nonneg {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) : 0 ≤ gowersNorm d f :=
  Real.rpow_nonneg (gowersBoxDiag_re_nonneg hd f) _

/-- At degree $d = 1$, $\|f\|_{U^1(G)} = \bigl|\mathbb{E}_{x \in G}\,f(x)\bigr|$. -/
theorem gowersNorm_one_eq_norm_expect (f : G → ℂ) : gowersNorm 1 f = ‖𝔼 x : G, f x‖ := by
  have hre : (gowersBoxDiag 1 f).re = ‖𝔼 x : G, f x‖ ^ 2 := by
    rw [gowersBoxDiag_succ_re (d := 0), Finset.univ_unique, Finset.expect_singleton]
    congr 2; exact Finset.expect_congr rfl fun _ _ ↦ by rw [Fintype.prod_unique]; simp
  exact (sq_eq_sq₀ (gowersNorm_nonneg (le_refl 1) f) (norm_nonneg _)).mp
    ((by simpa using gowersNorm_pow_two_pow (le_refl 1) f : (gowersNorm 1 f) ^ 2 = _).trans hre)

/-- On `[Nontrivial G]`, some nonzero zero-mean $f : G \to \mathbb{C}$ has $\|f\|_{U^1(G)} = 0$. -/
theorem exists_ne_zero_gowersNorm_one_eq_zero [Nontrivial G] :
    ∃ f : G → ℂ, f ≠ 0 ∧ (𝔼 x : G, f x) = 0 ∧ gowersNorm 1 f = 0 := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne G
  let f : G → ℂ := fun x ↦ (if x = x₀ then 1 else 0) - (if x = x₁ then 1 else 0)
  have hmean : (𝔼 x : G, f x) = 0 := by
    rw [expect_sub_distrib, Fintype.expect_ite_eq', Fintype.expect_ite_eq', sub_self]
  refine ⟨f, fun hf ↦ ?_, hmean, by rw [gowersNorm_one_eq_norm_expect, hmean, norm_zero]⟩
  have h0 := congr_fun hf x₀; simp [f, hne] at h0
end RecursivePositivity

/-! ### Gowers–Cauchy–Schwarz Inequality, Seminorm Laws, Monotonicity, and Faithfulness -/
section CauchySchwarzAndSeminorm
variable {G : Type*} [AddCommGroup G] [Fintype G]
private lemma expect_prod_rpow_le_prod_expect {α κ : Type*} [Fintype α] [Fintype κ] [Nonempty κ]
    (z : κ → α → ℝ) (hz : ∀ i t, 0 ≤ z i t) :
    𝔼 t : α, ∏ i : κ, (z i t) ^ ((Fintype.card κ : ℝ)⁻¹) ≤
      ∏ i : κ, (𝔼 t : α, z i t) ^ ((Fintype.card κ : ℝ)⁻¹) := by
  classical
  have hk_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hzero : ∃ i : κ, (𝔼 t : α, z i t) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hzt (t : α) : z i₀ t = 0 :=
      congr_fun ((Fintype.expect_eq_zero_iff_of_nonneg (hz i₀)).mp hi₀) t
    rw [expect_eq_zero fun t _ ↦ prod_eq_zero (mem_univ i₀)
      (by rw [hzt t, Real.zero_rpow (inv_ne_zero hk_ne)])]
    exact prod_nonneg fun i _ ↦ Real.rpow_nonneg (expect_nonneg fun t _ ↦ hz i t) _
  · push Not at hzero
    have hpos (i : κ) : 0 < 𝔼 t : α, z i t :=
      lt_of_le_of_ne (expect_nonneg fun t _ ↦ hz i t) (hzero i).symm
    rw [← div_le_one (prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _), expect_div]
    have hpt (t : α) : (∏ i : κ, (z i t) ^ ((Fintype.card κ : ℝ)⁻¹)) /
          (∏ i : κ, (𝔼 s : α, z i s) ^ ((Fintype.card κ : ℝ)⁻¹)) ≤
        ∑ i : κ, (Fintype.card κ : ℝ)⁻¹ * (z i t / 𝔼 s : α, z i s) := by
      rw [← prod_div_distrib, prod_congr rfl fun i _ ↦ (Real.div_rpow (hz i t) (hpos i).le _).symm]
      exact Real.geom_mean_le_arith_mean_weighted univ (fun _ ↦ (Fintype.card κ : ℝ)⁻¹)
        (fun i ↦ z i t / 𝔼 s : α, z i s) (fun _ _ ↦ by positivity) (by simp [hk_ne])
        fun i _ ↦ div_nonneg (hz i t) (hpos i).le
    refine (expect_le_expect fun t _ ↦ hpt t).trans_eq ?_
    rw [expect_sum_comm]; simp_rw [← mul_expect, ← expect_div, div_self (hzero _)]; simp [hk_ne]

private lemma norm_expect_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

private lemma norm_expect_mul_sq_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖𝔼 i ∈ s, u i * v i‖ ^ 2 ≤ (𝔼 i ∈ s, ‖u i‖ ^ 2) * (𝔼 i ∈ s, ‖v i‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_expect_le s _) 2).trans ?_
  simp_rw [norm_mul]; exact expect_mul_sq_le_sq_mul_sq s _ _

private lemma slice_dup_norm_pow_le {d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ g : (Fin d → Bool) → G → ℂ,
      ‖gowersBoxInner g‖ ^ (2 ^ d) ≤ ∏ ω' : (Fin d → Bool), (gowersBoxDiag d (g ω')).re)
    (g : (Fin d → Bool) → G → ℂ) :
    (𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ ω' : (Fin d → Bool),
      parityConj (cubeWeight ω') (g ω' (x + cubeShift ω' h'))‖ ^ 2) ^ (2 ^ d) ≤
      ∏ ω' : (Fin d → Bool), (gowersBoxDiag (d + 1) (g ω')).re := by
  let F : (Fin (d + 1) → Bool) → G → ℂ := fun ω ↦ g (Fin.init ω)
  have hF0 (ω' : Fin d → Bool) : F (Fin.snoc ω' false) = g ω' := by simp [F, Fin.init_snoc]
  have hF1 (ω' : Fin d → Bool) : F (Fin.snoc ω' true) = g ω' := by simp [F, Fin.init_snoc]
  have hF_re : (𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ ω' : (Fin d → Bool),
      parityConj (cubeWeight ω') (g ω' (x + cubeShift ω' h'))‖ ^ 2) = ‖gowersBoxInner F‖ := by
    rw [show gowersBoxInner F = (((𝔼 h' : (Fin d → G), ‖𝔼 x : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') (g ω' (x + cubeShift ω' h'))‖ ^ 2) : ℝ) : ℂ) from by
      rw [gowersBoxInner_succ_eq_expect_mul_conj, Complex.ofReal_expect]
      exact Finset.expect_congr rfl fun _ _ ↦ by
        simp_rw [hF0, hF1, Complex.mul_conj', Complex.ofReal_pow],
      Complex.norm_of_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)]
  have hF_step : ‖gowersBoxInner F‖ ≤ 𝔼 t : G, ∏ ω' : (Fin d → Bool),
      ((gowersBoxDiag d (mulDeriv t (g ω'))).re) ^ ((Fintype.card (Fin d → Bool) : ℝ)⁻¹) := by
    rw [gowersBoxInner_succ_eq_expect_gowersBoxInner]
    refine (norm_expect_le Finset.univ _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
    rw [show (fun ω' x ↦ F (Fin.snoc ω' false) x * starRingEnd ℂ (F (Fin.snoc ω' true) (x + t))) =
        fun ω' x ↦ starRingEnd ℂ (mulDeriv t (g ω') x) by
      ext; simp [hF0, hF1, mulDeriv_apply, mul_comm], gowersBoxInner_conj, Complex.norm_conj]
    have hrt := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (ih (fun ω' ↦ mulDeriv t (g ω')))
      (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity),
      ← Real.finsetProd_rpow _ _ (fun _ _ ↦ gowersBoxDiag_re_nonneg hd _)] at hrt
    simpa [show (Fintype.card (Fin d → Bool) : ℝ) = ((2 ^ d : ℕ) : ℝ) by simp] using hrt
  have hp := pow_le_pow_left₀ (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    (hF_re.trans_le (hF_step.trans (expect_prod_rpow_le_prod_expect
      (fun ω' t ↦ (gowersBoxDiag d (mulDeriv t (g ω'))).re)
      (fun _ _ ↦ gowersBoxDiag_re_nonneg hd _)))) (2 ^ d)
  rw [← Finset.prod_pow] at hp
  refine hp.trans_eq (Finset.prod_congr rfl fun ω' _ ↦ ?_)
  rw [show (Fintype.card (Fin d → Bool) : ℝ) = ((2 ^ d : ℕ) : ℝ) by simp,
    Real.rpow_inv_natCast_pow (Finset.expect_nonneg fun _ _ ↦ gowersBoxDiag_re_nonneg hd _)
      (by positivity), ← gowersBoxDiag_succ_re_eq_expect_mulDeriv hd (g ω')]

/-- **Gowers–Cauchy–Schwarz inequality ($2^d$-th power form)** for $d \ge 1$. -/
theorem norm_gowersBoxInner_pow_le {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → G → ℂ) :
    ‖gowersBoxInner f‖ ^ (2 ^ d) ≤ ∏ ω : (Fin d → Bool), (gowersBoxDiag d (f ω)).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd; clear hd
  induction k with
  | zero =>
    have huG : (Finset.univ : Finset (Fin 0 → G)) = {Fin.elim0} := Finset.univ_unique
    have huB : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := Finset.univ_unique
    have h0 (b : Bool) : ‖𝔼 x : G, parityConj (cubeWeight Fin.elim0)
          (f (Fin.snoc Fin.elim0 b) (x + cubeShift Fin.elim0 Fin.elim0))‖ ^ 2 =
          (gowersBoxDiag 1 (f (Fin.snoc Fin.elim0 b))).re := by
      rw [gowersBoxDiag_succ_re (d := 0), huG, Finset.expect_singleton]
      simp_rw [huB, Finset.prod_singleton]
    rw [gowersBoxInner_succ_eq_expect_mul_conj (d := 0), huG, expect_singleton]
    simp_rw [huB, prod_singleton]; rw [norm_mul, Complex.norm_conj, mul_pow, pow_one, h0 false,
      h0 true, prod_cube_succ (d := 0), huB, prod_singleton, prod_singleton]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    have hcs := norm_expect_mul_sq_le univ
      (fun h' : Fin (k + 1) → G ↦ 𝔼 x : G, ∏ ω' : (Fin (k + 1) → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' false) (x + cubeShift ω' h')))
      (fun h' : Fin (k + 1) → G ↦ starRingEnd ℂ (𝔼 y : G, ∏ ω' : (Fin (k + 1) → Bool),
        parityConj (cubeWeight ω') (f (Fin.snoc ω' true) (y + cubeShift ω' h'))))
    simp only [← gowersBoxInner_succ_eq_expect_mul_conj, Complex.norm_conj] at hcs
    have hp := pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ (k + 1))
    rw [← pow_mul, show 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) by ring, mul_pow] at hp
    rw [prod_cube_succ]
    exact hp.trans (mul_le_mul (slice_dup_norm_pow_le hk1 ih (fun ω' ↦ f (Fin.snoc ω' false)))
      (slice_dup_norm_pow_le hk1 ih (fun ω' ↦ f (Fin.snoc ω' true)))
      (pow_nonneg (expect_nonneg fun _ _ ↦ sq_nonneg _) _)
      (prod_nonneg fun _ _ ↦ gowersBoxDiag_re_nonneg (by omega) _))

/-- **Gowers–Cauchy–Schwarz inequality (norm form)** for $d \ge 1$. -/
theorem norm_gowersBoxInner_le {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → Bool) → G → ℂ) :
    ‖gowersBoxInner f‖ ≤ ∏ ω : (Fin d → Bool), gowersNorm d (f ω) := by
  have hrt := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (norm_gowersBoxInner_pow_le hd f)
    (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity),
    ← Real.finsetProd_rpow _ _ (fun _ _ ↦ gowersBoxDiag_re_nonneg hd _)] at hrt
  refine hrt.trans_eq (Finset.prod_congr rfl fun _ _ ↦ ?_)
  rw [gowersNorm_def, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- At $f = 0$ and $d \ge 1$, $\|0\|_{U^d(G)} = 0$. -/
@[simp, grind =] theorem gowersNorm_zero {d : ℕ} (hd : 1 ≤ d) : gowersNorm d (0 : G → ℂ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hdiag : (gowersBoxDiag (k + 1) (0 : G → ℂ)).re = 0 := by
    rw [gowersBoxDiag_succ_re]; refine Finset.expect_eq_zero fun _ _ ↦ ?_
    rw [Finset.expect_eq_zero fun _ _ ↦
      Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ false)) (by simp), norm_zero, sq, zero_mul]
  rw [gowersNorm_def, hdiag, Real.zero_rpow (by positivity)]

/-- Scalar homogeneity $\|c \cdot f\|_{U^d(G)} = \|c\|\,\|f\|_{U^d(G)}$ for $d \ge 1$. -/
theorem gowersNorm_smul {d : ℕ} (hd : 1 ≤ d) (c : ℂ) (f : G → ℂ) :
    gowersNorm d (c • f) = ‖c‖ * gowersNorm d f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hprod_c (x : G) (h' : Fin k → G) :
      (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω') ((c • f) (x + cubeShift ω' h'))) =
      (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω') c) *
        (∏ ω' : (Fin k → Bool), parityConj (cubeWeight ω') (f (x + cubeShift ω' h'))) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun _ _ ↦ parityConj_mul_right _ _ _
  have hre : (gowersBoxDiag (k + 1) (c • f)).re =
      ‖c‖ ^ (2 ^ (k + 1)) * (gowersBoxDiag (k + 1) f).re := by
    rw [gowersBoxDiag_succ_re, gowersBoxDiag_succ_re, mul_expect]
    refine expect_congr rfl fun _ _ ↦ ?_
    simp_rw [hprod_c, ← mul_expect, norm_mul, show ‖∏ ω' : (Fin k → Bool),
      parityConj (cubeWeight ω') c‖ = ‖c‖ ^ (2 ^ k) by rw [norm_prod]; simp, mul_pow, ← pow_mul,
      show 2 ^ k * 2 = 2 ^ (k + 1) by ring]
  rw [gowersNorm_def, hre, Real.mul_rpow (pow_nonneg (norm_nonneg c) _)
    (gowersBoxDiag_re_nonneg hd f), gowersNorm_def, show ((1 : ℝ) / (2 ^ (k + 1) : ℝ)) =
      (((2 ^ (k + 1) : ℕ) : ℝ))⁻¹ by rw [one_div, Nat.cast_pow, Nat.cast_ofNat],
    Real.pow_rpow_inv_natCast (norm_nonneg c) (by positivity)]

/-- Conjugation symmetry $\|\overline{f}\|_{U^d(G)} = \|f\|_{U^d(G)}$. -/
@[simp, grind =] theorem gowersNorm_conj (d : ℕ) (f : G → ℂ) :
    gowersNorm d (starRingEnd ℂ ∘ f) = gowersNorm d f := by
  rw [gowersNorm_def, gowersNorm_def, show (gowersBoxDiag d (starRingEnd ℂ ∘ f)).re =
    (gowersBoxDiag d f).re from by
      change (gowersBoxDiag d (fun x ↦ starRingEnd ℂ (f x))).re = _; rw [gowersBoxDiag_conj]; rfl]

/-- Translation invariance $\|x \mapsto f(x + a)\|_{U^d(G)} = \|f\|_{U^d(G)}$. -/
theorem gowersNorm_translate (d : ℕ) (f : G → ℂ) (a : G) :
    gowersNorm d (fun x ↦ f (x + a)) = gowersNorm d f := by
  have hdiag : gowersBoxDiag d (fun x ↦ f (x + a)) = gowersBoxDiag d f := by
    rw [gowersBoxDiag_def, gowersBoxDiag_def, gowersBoxInner_def, gowersBoxInner_def]
    refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x ↦
      Finset.expect_congr rfl fun h _ ↦ Finset.prod_congr rfl fun ω _ ↦ ?_
    simpa only [Equiv.coe_addRight] using congr_arg (fun y ↦ parityConj (cubeWeight ω) (f y))
      (show x + cubeShift ω h + a = x + a + cubeShift ω h by abel)
  rw [gowersNorm_def, gowersNorm_def, hdiag]

/-- **Triangle inequality** $\|f + g\|_{U^d(G)} \le \|f\|_{U^d(G)} + \|g\|_{U^d(G)}$ ($d \ge 1$). -/
theorem gowersNorm_add_le {d : ℕ} (hd : 1 ≤ d) (f g : G → ℂ) :
    gowersNorm d (f + g) ≤ gowersNorm d f + gowersNorm d g := by
  let ch : Bool → G → ℂ := fun b ↦ if b then g else f
  have hexpand : gowersBoxDiag d (f + g) =
      ∑ σ : ((Fin d → Bool) → Bool), gowersBoxInner (fun ω ↦ ch (σ ω)) := by
    rw [gowersBoxDiag_def, gowersBoxInner_def]
    have hpt (x : G) (h : Fin d → G) :
        (∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) ((f + g) (x + cubeShift ω h))) =
          ∑ σ : ((Fin d → Bool) → Bool),
            ∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (ch (σ ω) (x + cubeShift ω h)) := by
      simp_rw [show ∀ ω : Fin d → Bool, parityConj (cubeWeight ω) ((f + g) (x + cubeShift ω h)) =
        ∑ b : Bool, parityConj (cubeWeight ω) (ch b (x + cubeShift ω h)) from fun _ ↦ by
          rw [Fintype.sum_bool]; simp [ch, add_comm]]
      exact prod_univ_sum _ _
    simp_rw [hpt, expect_sum_comm]; rfl
  have hre_le : (gowersBoxDiag d (f + g)).re ≤ (gowersNorm d f + gowersNorm d g) ^ (2 ^ d) := by
    have h1 : (gowersBoxDiag d (f + g)).re ≤
        ∑ σ : ((Fin d → Bool) → Bool), ∏ ω : (Fin d → Bool), gowersNorm d (ch (σ ω)) := by
      rw [hexpand, Complex.re_sum]
      exact sum_le_sum fun _ _ ↦ (Complex.re_le_norm _).trans (norm_gowersBoxInner_le hd _)
    refine h1.trans_eq ?_
    rw [← (by simp : #(univ : Finset (Fin d → Bool)) = 2 ^ d), ← prod_const,
      show gowersNorm d f + gowersNorm d g = ∑ b : Bool, gowersNorm d (ch b) by
        rw [Fintype.sum_bool]; simp [ch, add_comm], prod_univ_sum]; rfl
  have hrt := Real.rpow_le_rpow (gowersBoxDiag_re_nonneg hd _) hre_le
    (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (add_nonneg (gowersNorm_nonneg hd f) (gowersNorm_nonneg hd g))
    (by positivity)] at hrt
  rwa [gowersNorm_def, show ((1 : ℝ) / (2 ^ d : ℝ)) = (((2 ^ d : ℕ) : ℝ))⁻¹ by
    rw [one_div, Nat.cast_pow, Nat.cast_ofNat]]

/-- Bundled Gowers $U^d(G)$ uniformity seminorm on $G \to \mathbb{C}$ for $d \ge 1$. -/
noncomputable def gowersSeminorm {d : ℕ} (hd : 1 ≤ d) : Seminorm ℂ (G → ℂ) :=
  Seminorm.of (gowersNorm d) (gowersNorm_add_le hd) (gowersNorm_smul hd)

/-- Definitional unfolding of `AddCommGroup.gowersSeminorm`. -/
lemma gowersSeminorm_def {d : ℕ} (hd : 1 ≤ d) : gowersSeminorm (G := G) hd =
    Seminorm.of (gowersNorm d) (gowersNorm_add_le hd) (gowersNorm_smul hd) := rfl

/-- Evaluation of `AddCommGroup.gowersSeminorm` returns `AddCommGroup.gowersNorm`. -/
@[simp, grind =] lemma gowersSeminorm_apply {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    gowersSeminorm hd f = gowersNorm d f := rfl

/-- Constant unit function has $U^d$ norm $1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =] theorem gowersNorm_one_const (d : ℕ) : gowersNorm d (1 : G → ℂ) = 1 := by
  have hdiag : gowersBoxDiag d (1 : G → ℂ) = 1 := by
    rw [gowersBoxDiag_def, gowersBoxInner_def]
    exact (expect_congr rfl fun _ _ ↦ (expect_congr rfl fun _ _ ↦
      prod_eq_one fun _ _ ↦ parityConj_one_right _).trans (expect_const univ_nonempty 1)).trans
      (expect_const univ_nonempty 1)
  rw [gowersNorm_def, hdiag, Complex.one_re, Real.one_rpow]

/-- **Degree monotonicity**: $\|f\|_{U^d(G)} \le \|f\|_{U^{d+1}(G)}$ for every $d \ge 1$. -/
theorem gowersNorm_le_succ {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    gowersNorm d f ≤ gowersNorm (d + 1) f := by
  let F : (Fin (d + 1) → Bool) → G → ℂ := fun ω ↦ if ω (Fin.last d) then 1 else f
  have hF0 (ω' : Fin d → Bool) : F (Fin.snoc ω' false) = f := by simp [F]
  have hF1 (ω' : Fin d → Bool) : F (Fin.snoc ω' true) = 1 := by simp [F]
  have hbox : gowersBoxInner F = gowersBoxDiag d f := by
    rw [gowersBoxInner_succ_eq_expect_mul_conj]; simp_rw [hF0, hF1]
    simp_rw [show ∀ h' : Fin d → G, (𝔼 y : G, ∏ ω' : (Fin d → Bool),
        parityConj (cubeWeight ω') ((1 : G → ℂ) (y + cubeShift ω' h'))) = 1 from fun _ ↦
      (expect_congr rfl fun _ _ ↦ prod_eq_one fun _ _ ↦ parityConj_one_right _).trans
        (expect_const univ_nonempty 1), map_one, mul_one]
    rw [gowersBoxDiag_def, gowersBoxInner_def, expect_comm]
  have hcs := norm_gowersBoxInner_le (Nat.le_add_left 1 d) F
  rw [hbox, ← ofReal_gowersBoxDiag_re hd f, Complex.norm_of_nonneg (gowersBoxDiag_re_nonneg hd f),
    ← gowersNorm_pow_two_pow hd f, prod_cube_succ] at hcs
  simp_rw [hF0, hF1, gowersNorm_one_const (d + 1), prod_const_one, mul_one, prod_const] at hcs
  rw [show #(univ : Finset (Fin d → Bool)) = 2 ^ d by simp] at hcs
  have hrt := Real.rpow_le_rpow (pow_nonneg (gowersNorm_nonneg hd f) _) hcs
    (by positivity : (0 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (gowersNorm_nonneg hd f) (by positivity),
    Real.pow_rpow_inv_natCast (gowersNorm_nonneg (Nat.le_add_left 1 d) f) (by positivity)] at hrt

/-- Monotonicity $\|f\|_{U^{d_1}(G)} \le \|f\|_{U^{d_2}(G)}$ for $1 \le d_1 \le d_2$. -/
theorem gowersNorm_mono {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) (f : G → ℂ) :
    gowersNorm d₁ f ≤ gowersNorm d₂ f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih => exact (ih (Nat.le_add_right d₁ k)).trans (gowersNorm_le_succ (by omega) f)

/-- Lower bound $\|f\|_{U^1(G)} \le \|f\|_{U^d(G)}$ for every $d \ge 1$. -/
theorem gowersNorm_one_le {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) : gowersNorm 1 f ≤ gowersNorm d f :=
  gowersNorm_mono (le_refl 1) hd f

/-- **$L^{2^d}$ upper bound** on $\|f\|_{U^d(G)}$ for $d \ge 1$. -/
theorem gowersNorm_le_expect_norm_pow {d : ℕ} (hd : 1 ≤ d) (f : G → ℂ) :
    gowersNorm d f ≤ (𝔼 x : G, ‖f x‖ ^ (2 ^ d)) ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  refine Real.rpow_le_rpow (gowersBoxDiag_re_nonneg hd f) ?_ (by positivity)
  have hnorm : (gowersBoxDiag d f).re ≤ 𝔼 p : G × (Fin d → G), ‖∏ ω : (Fin d → Bool),
      parityConj (cubeWeight ω) (f (p.1 + cubeShift ω p.2))‖ := by
    rw [gowersBoxDiag_def, gowersBoxInner_def, ← expect_product', univ_product_univ]
    exact (Complex.re_le_norm _).trans (norm_expect_le univ _)
  have hprod_eq (p : G × (Fin d → G)) :
      ‖∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (f (p.1 + cubeShift ω p.2))‖ =
        ∏ ω : (Fin d → Bool),
          (‖f (p.1 + cubeShift ω p.2)‖ ^ (2 ^ d)) ^ ((Fintype.card (Fin d → Bool) : ℝ)⁻¹) := by
    rw [norm_prod]; refine prod_congr rfl fun _ _ ↦ ?_
    rw [norm_parityConj, show (Fintype.card (Fin d → Bool) : ℝ) = ((2 ^ d : ℕ) : ℝ) by simp,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (by positivity)]
  have hhold := expect_prod_rpow_le_prod_expect (α := G × (Fin d → G)) (κ := Fin d → Bool)
    (fun ω p ↦ ‖f (p.1 + cubeShift ω p.2)‖ ^ (2 ^ d)) (fun _ _ ↦ by positivity)
  simp_rw [show ∀ ω : Fin d → Bool, (𝔼 p : G × (Fin d → G),
      ‖f (p.1 + cubeShift ω p.2)‖ ^ (2 ^ d)) = 𝔼 x : G, ‖f x‖ ^ (2 ^ d) from fun ω ↦ by
    rw [← univ_product_univ, expect_product, expect_comm]
    simp_rw [fun h : Fin d → G ↦ Fintype.expect_equiv (Equiv.addRight (cubeShift ω h))
      (fun x ↦ ‖f (x + cubeShift ω h)‖ ^ (2 ^ d)) (fun x ↦ ‖f x‖ ^ (2 ^ d)) (fun _ ↦ rfl),
      Fintype.expect_const]] at hhold
  rw [prod_const, card_univ, Real.rpow_inv_natCast_pow (expect_nonneg fun _ _ ↦ by positivity)
    (by positivity)] at hhold
  exact hnorm.trans (by simp_rw [hprod_eq]; exact hhold)

/-- Pointwise $1$-bounded functions have $U^d$ norm at most $1$ for every $d \ge 1$. -/
theorem gowersNorm_le_one_of_norm_le_one {d : ℕ} (hd : 1 ≤ d) {f : G → ℂ}
    (hf : ∀ x : G, ‖f x‖ ≤ 1) : gowersNorm d f ≤ 1 :=
  (gowersNorm_le_expect_norm_pow hd f).trans ((Real.rpow_le_rpow
    (expect_nonneg fun _ _ ↦ by positivity)
    (expect_le univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x))
    (by positivity)).trans_eq (Real.one_rpow _))

/-- Fourth power of $\|f\|_{U^2(G)}$ as the mean squared expectation of $\Delta_t f$. -/
lemma gowersNorm_two_pow_four_eq_expect (f : G → ℂ) :
    (gowersNorm 2 f) ^ 4 = 𝔼 t : G, ‖𝔼 x : G, mulDeriv t f x‖ ^ 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, gowersNorm_pow_two_pow (by decide : 1 ≤ 2) f,
    gowersBoxDiag_succ_re_eq_expect_mulDeriv (le_refl 1) f]
  exact Finset.expect_congr rfl fun t _ ↦ by
    rw [← gowersNorm_pow_two_pow (le_refl 1) (mulDeriv t f), pow_one, gowersNorm_one_eq_norm_expect]

/-- **Norm faithfulness for $d \ge 2$**: $\|f\|_{U^d(G)} = 0 \iff f = 0$. -/
@[simp, grind =] theorem gowersNorm_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {f : G → ℂ} :
    gowersNorm d f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf ▸ gowersNorm_zero (by omega)⟩
  have hu2_zero : gowersNorm 2 f = 0 :=
    le_antisymm ((gowersNorm_mono (by decide) hd f).trans_eq h0) (gowersNorm_nonneg (by decide) f)
  have hall := (Fintype.expect_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)).mp
    (by rw [← gowersNorm_two_pow_four_eq_expect, hu2_zero, zero_pow (by decide)] :
      𝔼 t : G, ‖𝔼 x : G, mulDeriv t f x‖ ^ 2 = 0)
  have hre0 : 𝔼 x : G, ‖f x‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp
    ((show (𝔼 x : G, mulDeriv 0 f x) = (((𝔼 x : G, ‖f x‖ ^ 2) : ℝ) : ℂ) by
      rw [Complex.ofReal_expect]; exact expect_congr rfl fun _ _ ↦ by
        rw [mulDeriv_zero_step, Complex.ofReal_pow]) ▸
      norm_eq_zero.mp (sq_eq_zero_iff.mp (congr_fun hall 0)))
  have hfx := (Fintype.expect_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)).mp hre0
  ext x; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congr_fun hfx x))

/-- Non-vacuity witness on `[Nontrivial G]`: $\exists f$, $\|f\|_{U^1(G)} = 0 < \|f\|_{U^2(G)}$. -/
theorem exists_gowersNorm_two_pos [Nontrivial G] :
    ∃ f : G → ℂ, gowersNorm 1 f = 0 ∧ 0 < gowersNorm 2 f := by
  obtain ⟨f, hf_ne, _, hf1⟩ := exists_ne_zero_gowersNorm_one_eq_zero (G := G)
  exact ⟨f, hf1, lt_of_le_of_ne (gowersNorm_nonneg (by decide) f)
    fun h2 ↦ hf_ne ((gowersNorm_eq_zero_iff (le_refl 2)).mp h2.symm)⟩
end CauchySchwarzAndSeminorm

/-- Type wrapper equipping $G \to \mathbb{C}$ with the Gowers $U^d(G)$ uniformity (semi)norm. -/
@[ext] structure WithGowersNorm (d : ℕ) (G : Type*) where
  /-- Wraps a function $f : G \to \mathbb{C}$ in `AddCommGroup.WithGowersNorm d G`. -/
  toGowers (d) ::
  /-- Extracts the underlying function $G \to \mathbb{C}$. -/
  ofGowers : G → ℂ

namespace WithGowersNorm
section Basic
variable {d : ℕ} {G : Type*}
/-- Canonical equivalence between `WithGowersNorm d G` and `G → ℂ`. -/
def equiv (d : ℕ) (G : Type*) : WithGowersNorm d G ≃ (G → ℂ) :=
  ⟨ofGowers, toGowers d, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `WithGowersNorm.equiv` extracts the underlying function. -/
@[simp, grind =] lemma equiv_apply (x : WithGowersNorm d G) : equiv d G x = x.ofGowers := rfl

/-- Evaluation of `(WithGowersNorm.equiv d G).symm` wraps a function via `toGowers`. -/
@[simp] lemma equiv_symm_apply (f : G → ℂ) : (equiv d G).symm f = toGowers d f := rfl

/-- Unwrapping a wrapped function returns the original function. -/
@[simp] lemma ofGowers_toGowers (f : G → ℂ) : (toGowers d f).ofGowers = f := rfl

/-- Wrapping an unwrapped `WithGowersNorm` element returns the original element. -/
@[simp] lemma toGowers_ofGowers (x : WithGowersNorm d G) : toGowers d x.ofGowers = x := rfl

/-- `AddCommGroup.WithGowersNorm d G` is nontrivial whenever `G` is nonempty. -/
instance instNontrivial [Nonempty G] : Nontrivial (WithGowersNorm d G) := (equiv d G).nontrivial

/-- Pointwise `AddCommGroup` structure on `AddCommGroup.WithGowersNorm d G`. -/
instance instAddCommGroup : AddCommGroup (WithGowersNorm d G) := (equiv d G).addCommGroup

/-- Pointwise $\mathbb{C}$-module structure on `AddCommGroup.WithGowersNorm d G`. -/
instance instModule : Module ℂ (WithGowersNorm d G) :=
  (AddEquiv.mk (equiv d G) fun _ _ ↦ rfl).module ℂ

/-- Canonical $\mathbb{C}$-linear equivalence between `WithGowersNorm d G` and `G → ℂ`. -/
def linearEquiv (d : ℕ) (G : Type*) : WithGowersNorm d G ≃ₗ[ℂ] (G → ℂ) :=
  { AddEquiv.mk (equiv d G) fun _ _ ↦ rfl with map_smul' _ _ := rfl }

/-- Evaluation of `WithGowersNorm.linearEquiv` extracts the underlying function. -/
@[simp, grind =] lemma linearEquiv_apply (x : WithGowersNorm d G) :
    linearEquiv d G x = x.ofGowers := rfl

/-- Evaluation of `(WithGowersNorm.linearEquiv d G).symm` wraps a function via `toGowers`. -/
@[simp] lemma linearEquiv_symm_apply (f : G → ℂ) : (linearEquiv d G).symm f = toGowers d f := rfl

/-- Unwrapping `0` in `WithGowersNorm d G` yields the zero function. -/
@[simp, grind =] lemma ofGowers_zero : (0 : WithGowersNorm d G).ofGowers = 0 := rfl

/-- Wrapping the zero function yields `0` in `WithGowersNorm d G`. -/
@[simp, grind =] lemma toGowers_zero : toGowers d (0 : G → ℂ) = 0 := rfl

/-- Unwrapping distributes over addition in `WithGowersNorm d G`. -/
@[simp, grind =] lemma ofGowers_add (x y : WithGowersNorm d G) :
    (x + y).ofGowers = x.ofGowers + y.ofGowers := rfl

/-- Wrapping distributes over addition of functions. -/
@[simp, grind =] lemma toGowers_add (f g : G → ℂ) :
    toGowers d (f + g) = toGowers d f + toGowers d g := rfl

/-- Unwrapping distributes over subtraction in `WithGowersNorm d G`. -/
@[simp, grind =] lemma ofGowers_sub (x y : WithGowersNorm d G) :
    (x - y).ofGowers = x.ofGowers - y.ofGowers := rfl

/-- Wrapping distributes over subtraction of functions. -/
@[simp, grind =] lemma toGowers_sub (f g : G → ℂ) :
    toGowers d (f - g) = toGowers d f - toGowers d g := rfl

/-- Unwrapping commutes with negation in `WithGowersNorm d G`. -/
@[simp, grind =] lemma ofGowers_neg (x : WithGowersNorm d G) : (-x).ofGowers = -x.ofGowers := rfl

/-- Wrapping commutes with negation of functions. -/
@[simp, grind =] lemma toGowers_neg (f : G → ℂ) : toGowers d (-f) = -toGowers d f := rfl

/-- Unwrapping commutes with scalar multiplication in `WithGowersNorm d G`. -/
@[simp, grind =] lemma ofGowers_smul (c : ℂ) (x : WithGowersNorm d G) :
    (c • x).ofGowers = c • x.ofGowers := rfl

/-- Wrapping commutes with scalar multiplication of functions. -/
@[simp, grind =] lemma toGowers_smul (c : ℂ) (f : G → ℂ) :
    toGowers d (c • f) = c • toGowers d f := rfl
end Basic

section Norm
variable {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
/-- `Norm` instance on `AddCommGroup.WithGowersNorm d G` given by `AddCommGroup.gowersNorm d`. -/
noncomputable instance instNorm : Norm (WithGowersNorm d G) := ⟨fun x ↦ gowersNorm d x.ofGowers⟩

/-- Definitional unfolding of the norm on `WithGowersNorm d G`. -/
@[simp, grind =] lemma norm_def (x : WithGowersNorm d G) : ‖x‖ = gowersNorm d x.ofGowers := rfl

/-- The norm of `toGowers d f` equals `gowersNorm d f`. -/
@[simp, grind =] lemma norm_toGowers (f : G → ℂ) : ‖toGowers d f‖ = gowersNorm d f := rfl

/-- `SeminormedSpace.Core` data on `WithGowersNorm d G` for $d \ge 1$. -/
lemma seminormedSpaceCore (hd : 1 ≤ d) : SeminormedSpace.Core ℂ (WithGowersNorm d G) where
  norm_nonneg x := gowersNorm_nonneg hd x.ofGowers
  norm_smul c x := gowersNorm_smul hd c x.ofGowers
  norm_triangle x y := gowersNorm_add_le hd x.ofGowers y.ofGowers

/-- `SeminormedAddCommGroup` structure on `WithGowersNorm d G` for $d \ge 1$. -/
@[instance_reducible] noncomputable def seminormedAddCommGroup (hd : 1 ≤ d) :
    SeminormedAddCommGroup (WithGowersNorm d G) := .ofCore (seminormedSpaceCore hd)

/-- Typeclass `SeminormedAddCommGroup` instance on `WithGowersNorm d G` under `[Fact (1 ≤ d)]`. -/
noncomputable instance instSeminormedAddCommGroup [hd : Fact (1 ≤ d)] :
    SeminormedAddCommGroup (WithGowersNorm d G) := seminormedAddCommGroup hd.out

/-- `NormedSpace.Core` data on `WithGowersNorm d G` for $d \ge 2$. -/
lemma normedSpaceCore (hd : 2 ≤ d) : NormedSpace.Core ℂ (WithGowersNorm d G) where
  __ := seminormedSpaceCore (by omega)
  norm_eq_zero_iff x := (gowersNorm_eq_zero_iff hd).trans
    ⟨fun h ↦ WithGowersNorm.ext h, congrArg ofGowers⟩

/-- `NormedAddCommGroup` structure on `WithGowersNorm d G` for $d \ge 2$. -/
@[instance_reducible] noncomputable def normedAddCommGroup (hd : 2 ≤ d) :
    NormedAddCommGroup (WithGowersNorm d G) := .ofCore (normedSpaceCore hd)

/-- Typeclass `NormedAddCommGroup` instance on `WithGowersNorm d G` under `[Fact (2 ≤ d)]`. -/
noncomputable instance instNormedAddCommGroup [hd : Fact (2 ≤ d)] :
    NormedAddCommGroup (WithGowersNorm d G) := normedAddCommGroup hd.out

/-- Typeclass `NormedSpace ℂ` instance on `WithGowersNorm d G` under `[Fact (1 ≤ d)]`. -/
noncomputable instance instNormedSpace [hd : Fact (1 ≤ d)] : NormedSpace ℂ (WithGowersNorm d G) :=
  ⟨fun c x ↦ (gowersNorm_smul hd.out c x.ofGowers).le⟩

/-- Typeclass `NormedSpace ℂ` instance on `WithGowersNorm d G` under `[Fact (2 ≤ d)]`. -/
noncomputable instance instNormedSpaceOfTwoLe [hd : Fact (2 ≤ d)] :
    @NormedSpace ℂ (WithGowersNorm d G) _ (normedAddCommGroup hd.out).toSeminormedAddCommGroup :=
  ⟨fun c x ↦ (gowersNorm_smul (by have := hd.out; omega) c x.ofGowers).le⟩
end Norm
end WithGowersNorm
end AddCommGroup

namespace AddChar
open AddCommGroup
/-! ### Exact $U^2$ Fourier Identity, Direct/Inverse Theorem, and Gauss Phase Separation -/
section FourierU2
private lemma expect_dual_char_mul_conj {G : Type*} [AddCommGroup G] [Finite G] (x y : G)
    [Decidable (y = x)] :
    (𝔼 χ : AddChar G ℂ, χ x * starRingEnd ℂ (χ y)) = if y = x then 1 else 0 := by
  classical
  simp_rw [show ∀ χ : AddChar G ℂ, χ x * starRingEnd ℂ (χ y) = χ (x - y) from fun _ ↦ by
    rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, inv_apply_eq_conj],
    AddChar.expect_apply_eq_ite, sub_eq_zero, eq_comm]
variable {G : Type*} [AddCommGroup G] [Fintype G]
/-- Normalized Fourier coefficient $\widehat{f}(\chi) = \mathbb{E}_x\,f(x)\,\overline{\chi(x)}$. -/
noncomputable def charFourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, f x * starRingEnd ℂ (χ x)

/-- Definitional unfolding of `AddChar.charFourierCoeff`. -/
lemma charFourierCoeff_def (f : G → ℂ) :
    charFourierCoeff f = fun χ : AddChar G ℂ ↦ 𝔼 x : G, f x * starRingEnd ℂ (χ x) := rfl

/-- Pointwise evaluation of `AddChar.charFourierCoeff`. -/
@[simp, grind =] lemma charFourierCoeff_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    charFourierCoeff f χ = 𝔼 x : G, f x * starRingEnd ℂ (χ x) := rfl

/-- The Fourier transform of the zero function is identically zero. -/
@[simp, grind =] lemma charFourierCoeff_zero : charFourierCoeff (0 : G → ℂ) = 0 := by ext; simp

private lemma expect_mul_conj_char (χ ψ : AddChar G ℂ) [Decidable (ψ = χ)] :
    (𝔼 x : G, ψ x * starRingEnd ℂ (χ x)) = if ψ = χ then 1 else 0 := by
  classical
  simp_rw [show ∀ x : G, ψ x * starRingEnd ℂ (χ x) = (ψ - χ) x from fun _ ↦ by
    rw [sub_apply, map_neg_eq_inv, inv_apply_eq_conj], AddChar.expect_eq_ite, sub_eq_zero]

/-- Orthogonality of additive characters: $\widehat{\psi}(\chi) = \delta_{\psi, \chi}$. -/
lemma charFourierCoeff_char (ψ χ : AddChar G ℂ) [Decidable (ψ = χ)] :
    charFourierCoeff (⇑ψ) χ = if ψ = χ then 1 else 0 := expect_mul_conj_char χ ψ

/-- **Finite-abelian Fourier inversion** $f(x) = \sum_{\chi} \widehat{f}(\chi)\,\chi(x)$. -/
theorem sum_charFourierCoeff_mul_char (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, charFourierCoeff f χ * χ x) = f x := by
  classical
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [charFourierCoeff_apply, expect_mul, ← expect_sum_comm, mul_assoc]
  have hinner (y : G) : (∑ χ : AddChar G ℂ, f y * (starRingEnd ℂ (χ y) * χ x)) =
      if y = x then (Fintype.card G : ℂ) * f y else 0 := by
    rw [show (∑ χ : AddChar G ℂ, f y * (starRingEnd ℂ (χ y) * χ x)) =
        f y * ∑ χ : AddChar G ℂ, χ x * starRingEnd ℂ (χ y) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring,
      ← Fintype.card_mul_expect, AddChar.card_eq, expect_dual_char_mul_conj]
    split_ifs <;> ring
  simp_rw [hinner, Fintype.expect_ite_eq', NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast]
  field_simp

private lemma expect_char_mul_conj (f : G → ℂ) (χ : AddChar G ℂ) :
    (𝔼 x : G, χ x * starRingEnd ℂ (f x)) = starRingEnd ℂ (charFourierCoeff f χ) := by
  rw [charFourierCoeff_apply, map_expect]; exact expect_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- **Parseval's identity** $\mathbb{E}_{x \in G}\,|f(x)|^2 = \sum_{\chi} |\widehat{f}(\chi)|^2$. -/
theorem expect_norm_sq_eq_sum_charFourierCoeff (f : G → ℂ) :
    (𝔼 x : G, ‖f x‖ ^ 2) = ∑ χ : AddChar G ℂ, ‖charFourierCoeff f χ‖ ^ 2 := by
  refine Complex.ofReal_inj.mp ?_
  rw [Complex.ofReal_expect, Complex.ofReal_sum]
  have hlhs (x : G) : ((‖f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ : AddChar G ℂ, charFourierCoeff f χ * (χ x * starRingEnd ℂ (f x)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← sum_charFourierCoeff_mul_char f x, sum_mul]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hlhs, expect_sum_comm, ← mul_expect, expect_char_mul_conj, Complex.mul_conj',
    Complex.ofReal_pow]

private lemma expect_mulDeriv_eq_sum_charFourierCoeff (f : G → ℂ) (t : G) :
    (𝔼 x : G, mulDeriv t f x) =
      ∑ χ : AddChar G ℂ, ((‖charFourierCoeff f χ‖ ^ 2 : ℝ) : ℂ) * χ t := by
  have hshift (x : G) : mulDeriv t f x =
      ∑ χ : AddChar G ℂ, charFourierCoeff f χ * χ t * (χ x * starRingEnd ℂ (f x)) := by
    rw [mulDeriv_apply, ← sum_charFourierCoeff_mul_char f (x + t), sum_mul]
    exact sum_congr rfl fun _ _ ↦ by rw [map_add_eq_mul]; ring
  simp_rw [hshift, expect_sum_comm, ← mul_expect]
  exact sum_congr rfl fun _ _ ↦ by
    rw [expect_char_mul_conj, mul_right_comm, Complex.mul_conj', Complex.ofReal_pow]

/-- **Exact $U^2$ fourth-moment identity** $\|f\|_{U^2}^4 = \sum_{\chi} |\widehat{f}(\chi)|^4$. -/
theorem gowersNorm_two_pow_four_eq_sum_charFourierCoeff (f : G → ℂ) :
    (gowersNorm 2 f) ^ 4 = ∑ χ : AddChar G ℂ, ‖charFourierCoeff f χ‖ ^ 4 := by
  classical
  let g : G → ℂ := fun t ↦ 𝔼 x : G, mulDeriv t f x
  have hg_coeff (ψ : AddChar G ℂ) :
      charFourierCoeff g ψ = ((‖charFourierCoeff f ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [charFourierCoeff_apply]; simp_rw [g, expect_mulDeriv_eq_sum_charFourierCoeff, sum_mul,
      expect_sum_comm, mul_assoc, ← mul_expect, expect_mul_conj_char, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
  rw [gowersNorm_two_pow_four_eq_expect]
  exact (expect_norm_sq_eq_sum_charFourierCoeff g).trans (sum_congr rfl fun ψ _ ↦ by
    rw [hg_coeff, Complex.norm_of_nonneg (sq_nonneg _), ← pow_mul])

/-- **$U^2$ direct estimate** $|\widehat{f}(\chi)| \le \|f\|_{U^2(G)}$. -/
theorem norm_charFourierCoeff_le_gowersNorm_two (f : G → ℂ) (χ : AddChar G ℂ) :
    ‖charFourierCoeff f χ‖ ≤ gowersNorm 2 f := by
  have hrt := Real.rpow_le_rpow (by positivity)
    (show ‖charFourierCoeff f χ‖ ^ 4 ≤ (gowersNorm 2 f) ^ 4 by
      rw [gowersNorm_two_pow_four_eq_sum_charFourierCoeff]
      exact single_le_sum (f := fun ψ ↦ ‖charFourierCoeff f ψ‖ ^ 4)
        (fun _ _ ↦ by positivity) (mem_univ χ)) (by positivity : (0 : ℝ) ≤ (((4 : ℕ) : ℝ))⁻¹)
  rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide),
    Real.pow_rpow_inv_natCast (gowersNorm_nonneg (by decide) f) (by decide)] at hrt

/-- Every additive character $\chi : G \to \mathbb{C}$ has exact $U^2$ norm $1$. -/
@[simp, grind =] theorem gowersNorm_two_char (χ : AddChar G ℂ) : gowersNorm 2 (⇑χ) = 1 := by
  classical
  have hrt := congr_arg (fun r : ℝ ↦ r ^ ((((4 : ℕ) : ℝ))⁻¹)) (show (gowersNorm 2 (⇑χ)) ^ 4 = 1 by
    rw [gowersNorm_two_pow_four_eq_sum_charFourierCoeff]; simp_rw [charFourierCoeff_char,
      show ∀ ψ : AddChar G ℂ, ‖(if χ = ψ then (1 : ℂ) else 0)‖ ^ 4 =
        if χ = ψ then (1 : ℝ) else 0 from fun _ ↦ by split_ifs <;> norm_num,
      sum_ite_eq, mem_univ, ite_true])
  rwa [Real.pow_rpow_inv_natCast (gowersNorm_nonneg (by decide) (⇑χ)) (by decide),
    Real.one_rpow] at hrt

/-- **Quantitative $U^2$ inverse bound** via $\max_{\chi} |\widehat{f}(\chi)|^2$. -/
theorem gowersNorm_two_pow_four_le_sup_mul_expect (f : G → ℂ) : (gowersNorm 2 f) ^ 4 ≤
      (univ.sup' univ_nonempty (fun χ : AddChar G ℂ ↦ ‖charFourierCoeff f χ‖ ^ 2)) *
        (𝔼 x : G, ‖f x‖ ^ 2) := by
  rw [gowersNorm_two_pow_four_eq_sum_charFourierCoeff, expect_norm_sq_eq_sum_charFourierCoeff,
    mul_sum]
  refine sum_le_sum fun χ hχ ↦ ?_
  rw [show ‖charFourierCoeff f χ‖ ^ 4 = ‖charFourierCoeff f χ‖ ^ 2 * ‖charFourierCoeff f χ‖ ^ 2 by
    ring]
  exact mul_le_mul_of_nonneg_right (le_sup' (fun ψ ↦ ‖charFourierCoeff f ψ‖ ^ 2) hχ) (sq_nonneg _)

/-- **$U^2$ inverse theorem ($L^2$ form)**: $\exists \chi$, $|\widehat{f}(\chi)| \ge \delta^2$. -/
theorem exists_sq_le_norm_charFourierCoeff {f : G → ℂ} {δ : ℝ} (hf : (𝔼 x : G, ‖f x‖ ^ 2) ≤ 1)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ gowersNorm 2 f) :
    ∃ χ : AddChar G ℂ, δ ^ 2 ≤ ‖charFourierCoeff f χ‖ := by
  obtain ⟨χ, _, hsup⟩ := exists_mem_eq_sup' univ_nonempty (fun ψ ↦ ‖charFourierCoeff f ψ‖ ^ 2)
  refine ⟨χ, (sq_le_sq₀ (sq_nonneg δ) (norm_nonneg _)).mp ?_⟩
  simpa [← pow_mul] using (pow_le_pow_left₀ hδ₀ hδ 4).trans
    ((gowersNorm_two_pow_four_le_sup_mul_expect f).trans
      (by rw [hsup]; exact (mul_le_mul_of_nonneg_left hf (sq_nonneg _)).trans_eq (mul_one _)))

/-- **Pointwise-$1$ $U^2$ inverse**: $\exists \chi$, $|\widehat{f}(\chi)| \ge \delta^2$. -/
theorem exists_sq_le_norm_charFourierCoeff_of_norm_le_one {f : G → ℂ} {δ : ℝ}
    (hf : ∀ x : G, ‖f x‖ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ gowersNorm 2 f) :
    ∃ χ : AddChar G ℂ, δ ^ 2 ≤ ‖charFourierCoeff f χ‖ :=
  exists_sq_le_norm_charFourierCoeff
    (expect_le univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x)) hδ₀ hδ
end FourierU2
end AddChar

namespace ZMod
open AddCommGroup AddChar
/-! ### Quadratic Gauss Phase and Strict $U^2$-versus-$U^3$ Separation -/
section QuadGaussPhase
/-- Quadratic Gauss phase $q_N(x) = \exp(2\pi i x^2 / N)$ on `ZMod N` (`[NeZero N]`). -/
noncomputable def quadGaussPhase (N : ℕ) [NeZero N] (x : ZMod N) : ℂ := ZMod.stdAddChar (x * x)

/-- Definitional unfolding of `ZMod.quadGaussPhase`. -/
lemma quadGaussPhase_def (N : ℕ) [NeZero N] :
    quadGaussPhase N = fun x : ZMod N ↦ (ZMod.stdAddChar (x * x) : ℂ) := rfl

/-- Pointwise evaluation of `ZMod.quadGaussPhase`. -/
@[simp, grind =] lemma quadGaussPhase_apply (N : ℕ) [NeZero N] (x : ZMod N) :
    quadGaussPhase N x = (ZMod.stdAddChar (x * x) : ℂ) := rfl

/-- Every value of `ZMod.quadGaussPhase` has complex norm $1$. -/
theorem norm_quadGaussPhase (N : ℕ) [NeZero N] (x : ZMod N) : ‖quadGaussPhase N x‖ = 1 :=
  AddChar.norm_apply _ _

private lemma mulDeriv_quadGaussPhase (N : ℕ) [NeZero N] (t x : ZMod N) :
    mulDeriv t (quadGaussPhase N) x = ZMod.stdAddChar (2 * t * x + t * t) := by
  rw [mulDeriv_apply, quadGaussPhase_apply, quadGaussPhase_apply, ← inv_apply_eq_conj,
    ← map_neg_eq_inv, ← map_add_eq_mul]; congr 1; ring

private lemma mulDeriv_mulDeriv_quadGaussPhase (N : ℕ) [NeZero N] (s t x : ZMod N) :
    mulDeriv s (mulDeriv t (quadGaussPhase N)) x = ZMod.stdAddChar (2 * t * s) := by
  rw [mulDeriv_apply, mulDeriv_quadGaussPhase, mulDeriv_quadGaussPhase, ← inv_apply_eq_conj,
    ← map_neg_eq_inv, ← map_add_eq_mul]; congr 1; ring

/-- The quadratic Gauss phase on `ZMod N` has exact $U^3$ norm $1$ for every nonzero $N$. -/
@[simp, grind =] theorem gowersNorm_three_quadGaussPhase (N : ℕ) [NeZero N] :
    gowersNorm 3 (quadGaussPhase N) = 1 := by
  have hdiag3 : (gowersBoxDiag 3 (quadGaussPhase N)).re = 1 := by
    rw [gowersBoxDiag_succ_re_eq_expect_mulDeriv (by decide : 1 ≤ 2)]
    refine (expect_congr rfl fun t _ ↦ ?_).trans (expect_const univ_nonempty 1)
    rw [gowersBoxDiag_succ_re_eq_expect_mulDeriv (le_refl 1)]
    refine (expect_congr rfl fun s _ ↦ ?_).trans (expect_const univ_nonempty 1)
    rw [← gowersNorm_pow_two_pow (le_refl 1), pow_one, gowersNorm_one_eq_norm_expect]
    simp_rw [mulDeriv_mulDeriv_quadGaussPhase, expect_const univ_nonempty, AddChar.norm_apply,
      one_pow]
  rw [gowersNorm_def, hdiag3, Real.one_rpow]

/-- **Flat Fourier spectrum**: $|\widehat{q_N}(\chi)| = N^{-1/2}$ for odd $N$. -/
theorem norm_charFourierCoeff_quadGaussPhase {N : ℕ} [NeZero N] (hN_odd : Odd N)
    (χ : AddChar (ZMod N) ℂ) :
    ‖charFourierCoeff (quadGaussPhase N) χ‖ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  obtain ⟨a, rfl⟩ := (AddChar.zmodAddEquiv (n := N)).surjective χ
  have hchar (x : ZMod N) : (AddChar.zmodAddEquiv a : AddChar (ZMod N) ℂ) x =
      ZMod.stdAddChar (a * x) := rfl
  have hnorm_sq :
      ‖charFourierCoeff (quadGaussPhase N) (AddChar.zmodAddEquiv a)‖ ^ 2 = (N : ℝ)⁻¹ := by
    refine Complex.ofReal_inj.mp ?_
    rw [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast, ← Complex.mul_conj',
      charFourierCoeff_apply, map_expect, Fintype.expect_mul_expect]
    have hshift (y : ZMod N) :
        (𝔼 x : ZMod N, (quadGaussPhase N y * starRingEnd ℂ ((AddChar.zmodAddEquiv a) y)) *
            starRingEnd ℂ (quadGaussPhase N x * starRingEnd ℂ ((AddChar.zmodAddEquiv a) x))) =
        𝔼 x : ZMod N, ZMod.stdAddChar ((y - x) * (y - x) - a * (y - x)) *
            ZMod.stdAddChar (2 * (y - x) * x) := Finset.expect_congr rfl fun _ _ ↦ by
      simp_rw [quadGaussPhase_apply, hchar, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        ← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hshift]; rw [expect_comm]
    simp_rw [fun x : ZMod N ↦ Fintype.expect_equiv (Equiv.subRight x)
      (fun y ↦ ZMod.stdAddChar ((y - x) * (y - x) - a * (y - x)) *
        ZMod.stdAddChar (2 * (y - x) * x))
      (fun t ↦ ZMod.stdAddChar (t * t - a * t) * ZMod.stdAddChar ((2 * t) * x))
      (fun _ ↦ by simp [mul_assoc])]
    rw [expect_comm]; simp_rw [← mul_expect]
    have h2t (t : ZMod N) : 2 * t = 0 ↔ t = 0 := ⟨fun h0 ↦ by
      obtain ⟨m, hm⟩ := hN_odd
      have h1 : (N : ZMod N) * t = 0 := by rw [ZMod.natCast_self, zero_mul]
      rwa [show (N : ZMod N) = 2 * (m : ZMod N) + 1 by rw [hm]; push_cast; rfl, add_mul, one_mul,
        mul_right_comm 2 (m : ZMod N) t, h0, zero_mul, zero_add] at h1, fun ht ↦ by simp [ht]⟩
    classical
    have horth (t : ZMod N) :
        (𝔼 x : ZMod N, ZMod.stdAddChar ((2 * t) * x)) = if t = 0 then 1 else 0 := by
      rw [Fintype.expect_eq_sum_div_card, ZMod.card]
      by_cases ht : t = 0
      · simp [ht, Nat.cast_ne_zero.mpr (NeZero.ne N)]
      · simp [ht, show (∑ x : ZMod N, ZMod.stdAddChar ((2 * t) * x)) = 0 by
          simpa [mul_comm] using AddChar.sum_eq_zero_of_ne_one
            (ZMod.isPrimitive_stdAddChar N (mt (h2t t).mp ht))]
    simp_rw [horth, mul_ite, mul_one, mul_zero]
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ (0 : ZMod N)), zero_mul, mul_zero, sub_zero,
      AddChar.map_zero_eq_one, one_div]
  rw [show ‖charFourierCoeff (quadGaussPhase N) (AddChar.zmodAddEquiv a)‖ =
      ((N : ℝ)⁻¹) ^ ((1 : ℝ) / 2) by
    rw [← hnorm_sq, show ((1 : ℝ) / 2) = (((2 : ℕ) : ℝ))⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide)],
    Real.inv_rpow (Nat.cast_nonneg N), ← Real.rpow_neg (Nat.cast_nonneg N), neg_div]

/-- For odd $N$, the quadratic Gauss phase has exact $U^2$ norm $N^{-1/4}$. -/
theorem gowersNorm_two_quadGaussPhase {N : ℕ} [NeZero N] (hN_odd : Odd N) :
    gowersNorm 2 (quadGaussPhase N) = (N : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp4 : (gowersNorm 2 (quadGaussPhase N)) ^ 4 = (N : ℝ)⁻¹ := by
    rw [gowersNorm_two_pow_four_eq_sum_charFourierCoeff]
    have hterm (χ : AddChar (ZMod N) ℂ) :
        ‖charFourierCoeff (quadGaussPhase N) χ‖ ^ 4 = ((N : ℝ)⁻¹) ^ 2 := by
      rw [norm_charFourierCoeff_quadGaussPhase hN_odd χ, ← Real.rpow_natCast,
        ← Real.rpow_mul hN_pos.le, show -(1 : ℝ) / 2 * ((4 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hrt := congr_arg (fun r : ℝ ↦ r ^ ((((4 : ℕ) : ℝ))⁻¹)) hp4
  rwa [Real.pow_rpow_inv_natCast (gowersNorm_nonneg (by decide) _) (by decide),
    Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le,
    show -((((4 : ℕ) : ℝ))⁻¹) = -(1 : ℝ) / 4 by norm_num] at hrt

/-- **Strict $U^2$-versus-$U^3$ separation**: $\|q_N\|_{U^2} < \|q_N\|_{U^3}$ for odd $N \ge 3$. -/
theorem gowersNorm_two_lt_gowersNorm_three_quadGaussPhase {N : ℕ} [NeZero N]
    (hN_odd : Odd N) (hN : 3 ≤ N) :
    gowersNorm 2 (quadGaussPhase N) < gowersNorm 3 (quadGaussPhase N) := by
  rw [gowersNorm_two_quadGaussPhase hN_odd, gowersNorm_three_quadGaussPhase]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < N)) (by norm_num)

/-- Concrete `[Nontrivial]` separation witness on `ZMod 3` via `quadGaussPhase 3`. -/
theorem exists_quadGaussPhase_separation_zmod_three :
    ∃ q : ZMod 3 → ℂ, Nontrivial (ZMod 3) ∧ (∀ x, ‖q x‖ = 1) ∧
      gowersNorm 2 q = (3 : ℝ) ^ (-(1 : ℝ) / 4) ∧ gowersNorm 3 q = 1 ∧
      gowersNorm 2 q < gowersNorm 3 q :=
  ⟨quadGaussPhase 3, inferInstance, norm_quadGaussPhase 3,
    gowersNorm_two_quadGaussPhase (by decide), gowersNorm_three_quadGaussPhase 3,
    gowersNorm_two_lt_gowersNorm_three_quadGaussPhase (by decide) (le_refl 3)⟩
end QuadGaussPhase
end ZMod
