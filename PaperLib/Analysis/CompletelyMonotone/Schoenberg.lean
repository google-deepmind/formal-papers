module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import PaperLib.Analysis.CompletelyMonotone.HankelKernel
import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Conditionally Negative-Definite Kernels and Schoenberg's Theorems

This module develops conditionally negative-definite kernels on general carriers and real
inner-product spaces together with Schoenberg's exponential, composition, and radial
positive-definiteness theorems:

1. **Conditionally negative-definite kernels (`TauCeti.IsConditionallyNegDef`)**: cone closure,
   separable/constant kernels, Hermitian shifts $c - \mathrm{Re}\, P(x, y)$, and $\|x - y\|^2$.
2. **Schoenberg's exponential theorem**: $K$ is conditionally negative definite iff
   $\mathrm{e}^{-t K}$ is positive semidefinite for all $t > 0$ (equivalently $t \ge 0$).
3. **Bernstein/completely monotone composition**: stability of $f \circ K$ and $g \circ K$, and
   fractional-power / symmetric $\beta$-stable kernels $\mathrm{e}^{-t \|x - y\|^{\beta}}$.
4. **Schoenberg's radial theorem**: characterizations across all $\mathbb{R}^d$ ($d \in \mathbb{N}$)
   and on any infinite-dimensional real inner-product space (without completeness).
5. **Fixed-dimension sharpness (`TauCeti.schoenbergCosSqrt`)**: $t \mapsto \cos(\sqrt{t})$ on
   $\mathbb{R}^1$ is continuous and positive definite yet equals $-1$ at $\pi^2$.

## Main declarations

* `TauCeti.IsConditionallyNegDef`, `TauCeti.isConditionallyNegDef_def`,
  `TauCeti.isConditionallyNegDef_iff`, `TauCeti.IsConditionallyNegDef.sum_nonpos`,
  `TauCeti.IsConditionallyNegDef.comp`, `TauCeti.isConditionallyNegDef_const_sub_re`,
  `TauCeti.isConditionallyNegDef_norm_sub_sq`.
* `TauCeti.schoenberg_exp_kernel_tfae`, `TauCeti.isConditionallyNegDef_iff_posSemidef_exp_pos`,
  `TauCeti.isConditionallyNegDef_iff_posSemidef_exp_nonneg`,
  `TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_pos`,
  `TauCeti.isConditionallyNegDef_iff_posSemidef_real_exp_nonneg`.
* `TauCeti.IsContinuousCompletelyMonotoneOnIoi.posSemidef_comp_isConditionallyNegDef`,
  `TauCeti.IsBernsteinFunction.nonneg_and_isConditionallyNegDef_comp`,
  `TauCeti.isConditionallyNegDef_norm_sub_rpow`, `TauCeti.posSemidef_exp_neg_mul_norm_sub_rpow`,
  `TauCeti.isPositiveDefiniteSub_exp_neg_mul_norm_rpow`.
* `TauCeti.schoenberg_radial_tfae`,
  `TauCeti.isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_euclidean`,
  `TauCeti.isContinuousCompletelyMonotoneOnIoi_iff_isPositiveDefiniteSub_euclidean`,
  `TauCeti.isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_norm_sub_sq`.
* `TauCeti.schoenbergCosSqrt`, `TauCeti.continuous_schoenbergCosSqrt_norm_sq`,
  `TauCeti.isPositiveDefiniteSub_schoenbergCosSqrt_norm_sq`, `TauCeti.schoenbergCosSqrt_pi_sq`,
  `TauCeti.not_isCompletelyMonotoneOnIoi_schoenbergCosSqrt`,
  `TauCeti.not_isContinuousCompletelyMonotoneOnIoi_schoenbergCosSqrt`.
-/

public section

open Filter MeasureTheory Matrix Set
open scoped ComplexConjugate ComplexOrder ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti

section KernelBridges
private lemma posSemidef_congr_fun {X R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    {M N : X → X → R} (hM : Matrix.PosSemidef M) (h : ∀ x y, M x y = N x y) :
    Matrix.PosSemidef N := by
  have heq : M = N := funext fun x ↦ funext fun y ↦ h x y
  exact heq ▸ hM

private lemma posSemidef_real_iff_fin {X : Type*} {M : X → X → ℝ} :
    Matrix.PosSemidef M ↔ (∀ x y, M x y = M y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * M (x i) (x j) := by
  rw [posSemidef_iff_finite_sum]
  refine ⟨fun ⟨hsymm, hpos⟩ ↦ ⟨fun x y ↦ by simpa only [star_trivial] using hsymm x y,
    fun n x c ↦ (hpos x c).trans_eq <| Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [star_trivial]; ring⟩, fun ⟨hsymm, hpos⟩ ↦ ?_⟩
  refine ⟨fun x y ↦ by rw [star_trivial]; exact hsymm x y, fun {ι : Type} _ v c ↦ ?_⟩
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine (hpos (Fintype.card ι) (fun i ↦ v (e i)) (fun i ↦ c (e i))).trans_eq ?_
  refine Fintype.sum_equiv e _ (fun i ↦ ∑ j, star (c i) * M (v i) (v j) * c j) fun i ↦ ?_
  refine Fintype.sum_equiv e _ (fun j ↦ star (c (e i)) * M (v (e i)) (v j) * c j) fun j ↦ ?_
  rw [star_trivial]; ring

private lemma posSemidef_of_isEmpty {X : Type*} [IsEmpty X] (M : X → X → ℂ) :
    Matrix.PosSemidef M := by
  refine posSemidef_iff_finite_sum.mpr ⟨fun a ↦ isEmptyElim a, fun {ι : Type} _ v _ ↦ ?_⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι; exact isEmptyElim (v i₀)
  · have : IsEmpty ι := not_nonempty_iff.mp hι; simp

end KernelBridges

/-! ### Conditionally negative-definite kernels and closure properties -/

section ConditionallyNegDef
variable {X : Type*}

/-- A real-valued kernel `K : X → X → ℝ` is **conditionally negative definite** if it is symmetric
and every zero-sum finite quadratic form satisfies `∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0`. -/
def IsConditionallyNegDef (K : X → X → ℝ) : Prop :=
  (∀ x y, K x y = K y x) ∧ ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
    ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0

/-- Definitional unfolding of `IsConditionallyNegDef`. -/
theorem isConditionallyNegDef_def (K : X → X → ℝ) :
    IsConditionallyNegDef K = ((∀ x y, K x y = K y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
        ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0) := by rfl

/-- Characterization of `IsConditionallyNegDef` by symmetry and zero-sum nonpositivity. -/
@[simp, grind =]
theorem isConditionallyNegDef_iff {K : X → X → ℝ} :
    IsConditionallyNegDef K ↔ (∀ x y, K x y = K y x) ∧
      ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
        ∑ i, c i = 0 → ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0 := by rfl

/-- Every conditionally negative-definite kernel is symmetric. -/
theorem IsConditionallyNegDef.symm {K : X → X → ℝ} (hK : IsConditionallyNegDef K) (x y : X) :
    K x y = K y x := hK.1 x y

/-- Zero-sum nonpositivity of a conditionally negative-definite kernel over `Fin n`. -/
theorem IsConditionallyNegDef.fin_sum_nonpos {K : X → X → ℝ} (hK : IsConditionallyNegDef K)
    {n : ℕ} (x : Fin n → X) {c : Fin n → ℝ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0 := hK.2 n x c hc

/-- Zero-sum nonpositivity of a conditionally negative-definite kernel over any `[Fintype ι]`. -/
theorem IsConditionallyNegDef.sum_nonpos {ι : Type*} [Fintype ι] {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (x : ι → X) {c : ι → ℝ} (hc : ∑ i, c i = 0) :
    ∑ i, ∑ j, c i * c j * K (x i) (x j) ≤ 0 := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hc' : ∑ i : Fin (Fintype.card ι), c (e i) = 0 := by
    rw [Fintype.sum_equiv e (fun i ↦ c (e i)) c fun _ ↦ rfl, hc]
  have heq : (∑ i, ∑ j, c (e i) * c (e j) * K (x (e i)) (x (e j))) =
      ∑ i : ι, ∑ j : ι, c i * c j * K (x i) (x j) :=
    Fintype.sum_equiv e _ (fun i ↦ ∑ j, c i * c j * K (x i) (x j)) fun i ↦
      Fintype.sum_equiv e _ (fun j ↦ c (e i) * c j * K (x (e i)) (x j)) fun _ ↦ rfl
  exact heq.symm.trans_le (hK.fin_sum_nonpos (fun i ↦ x (e i)) hc')

/-- Pointwise congruence for `IsConditionallyNegDef`. -/
theorem IsConditionallyNegDef.congr {K L : X → X → ℝ} (hK : IsConditionallyNegDef K)
    (h : ∀ x y, K x y = L x y) : IsConditionallyNegDef L := by
  refine ⟨fun x y ↦ by rw [← h, ← h, hK.symm x y], fun n x c hc ↦ ?_⟩
  simp_rw [← h]; exact hK.fin_sum_nonpos x hc

/-- Pullback of a conditionally negative-definite kernel along an arbitrary map `g : Y → X`. -/
theorem IsConditionallyNegDef.comp {Y : Type*} {K : X → X → ℝ} (hK : IsConditionallyNegDef K)
    (g : Y → X) : IsConditionallyNegDef (fun x y : Y ↦ K (g x) (g y)) :=
  ⟨fun x y ↦ hK.symm (g x) (g y), fun _ x _ hc ↦ hK.fin_sum_nonpos (fun i ↦ g (x i)) hc⟩

/-- Invariance of `IsConditionallyNegDef` under pullback along an equivalence `e : Y ≃ X`. -/
theorem isConditionallyNegDef_comp_equiv_iff {Y : Type*} {K : X → X → ℝ} (e : Y ≃ X) :
    IsConditionallyNegDef (fun x y : Y ↦ K (e x) (e y)) ↔ IsConditionallyNegDef K :=
  ⟨fun h ↦ (h.comp e.symm).congr fun _ _ ↦ by simp only [Equiv.apply_symm_apply], fun h ↦ h.comp e⟩

/-- Conditionally negative-definite kernels are closed under pointwise addition. -/
theorem IsConditionallyNegDef.add {K L : X → X → ℝ} (hK : IsConditionallyNegDef K)
    (hL : IsConditionallyNegDef L) : IsConditionallyNegDef (fun x y ↦ K x y + L x y) := by
  refine ⟨fun x y ↦ by dsimp only; rw [hK.symm x y, hL.symm x y], fun n x c hc ↦ ?_⟩
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_nonpos (hK.fin_sum_nonpos x hc) (hL.fin_sum_nonpos x hc)

/-- Conditionally negative-definite kernels are closed under nonnegative real scalar multiples. -/
theorem IsConditionallyNegDef.smul {K : X → X → ℝ} (hK : IsConditionallyNegDef K) {r : ℝ}
    (hr : 0 ≤ r) : IsConditionallyNegDef (fun x y ↦ r * K x y) := by
  refine ⟨fun x y ↦ by dsimp only; rw [hK.symm x y], fun n x c hc ↦ ?_⟩
  have heq : (∑ i, ∑ j, c i * c j * (r * K (x i) (x j))) =
      r * ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hr (hK.fin_sum_nonpos x hc)

/-- Separable additive kernels `(x, y) ↦ φ x + φ y` are conditionally negative definite. -/
theorem isConditionallyNegDef_add_sep (φ : X → ℝ) :
    IsConditionallyNegDef (fun x y : X ↦ φ x + φ y) := by
  refine ⟨fun x y ↦ add_comm (φ x) (φ y), fun n x c hc ↦ ?_⟩
  have heq : (∑ i, ∑ j, c i * c j * (φ (x i) + φ (x j))) =
      (∑ j, c j) * (∑ i, c i * φ (x i)) + (∑ i, c i) * (∑ j, c j * φ (x j)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        ring
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, hc, zero_mul, zero_add]

/-- Every constant kernel `(x, y) ↦ c` (`c : ℝ`) is conditionally negative definite. -/
theorem isConditionallyNegDef_const (c : ℝ) : IsConditionallyNegDef (fun _ _ : X ↦ c) :=
  (isConditionallyNegDef_add_sep (fun _ : X ↦ c / 2)).congr fun _ _ ↦ add_halves c

/-- The zero kernel is conditionally negative definite. -/
theorem isConditionallyNegDef_zero : IsConditionallyNegDef (0 : X → X → ℝ) :=
  isConditionallyNegDef_const 0

/-- Conditionally negative-definite kernels are closed under finite sums. -/
theorem IsConditionallyNegDef.sum {ι : Type*} {s : Finset ι} {K : ι → X → X → ℝ}
    (hK : ∀ i ∈ s, IsConditionallyNegDef (K i)) :
    IsConditionallyNegDef (fun x y ↦ ∑ i ∈ s, K i x y) :=
  (Finset.sum_induction K IsConditionallyNegDef (fun _ _ hA hB ↦ hA.add hB)
    isConditionallyNegDef_zero hK).congr fun _ _ ↦ by simp only [Finset.sum_apply]

/-- For positive-semidefinite `P : X → X → ℂ`, `(x, y) ↦ -(P x y).re` is conditionally negative
definite. -/
theorem isConditionallyNegDef_neg_re {P : X → X → ℂ} (hP : Matrix.PosSemidef P) :
    IsConditionallyNegDef (fun x y : X ↦ -(P x y).re) := by
  obtain ⟨hsymm, hpos⟩ := posSemidef_iff_finite_sum.mp hP
  refine ⟨fun x y ↦ by
    simpa only [RCLike.star_def, Complex.conj_re, neg_inj] using
      congrArg (fun z : ℂ ↦ -z.re) (hsymm x y), fun n x c _ ↦ ?_⟩
  have hC := (Complex.nonneg_iff.mp (hpos x (fun i ↦ (c i : ℂ)))).1
  have hre : (∑ i, ∑ j, star (c i : ℂ) * P (x i) (x j) * (c j : ℂ)).re =
      ∑ i, ∑ j, c i * c j * (P (x i) (x j)).re := by
    simp only [Complex.re_sum, RCLike.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]; ring
  have hneg : (∑ i, ∑ j, c i * c j * -(P (x i) (x j)).re) =
      -∑ i, ∑ j, c i * c j * (P (x i) (x j)).re := by simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- For positive-semidefinite `P : X → X → ℂ` and `c : ℝ`, `(x, y) ↦ c - (P x y).re` is
conditionally negative definite. -/
theorem isConditionallyNegDef_const_sub_re {P : X → X → ℂ} (hP : Matrix.PosSemidef P) (c : ℝ) :
    IsConditionallyNegDef (fun x y : X ↦ c - (P x y).re) :=
  ((isConditionallyNegDef_const c).add (isConditionallyNegDef_neg_re hP)).congr
    fun _ _ ↦ (sub_eq_add_neg _ _).symm

end ConditionallyNegDef
section HilbertSquaredDistance
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On any real inner-product space `V`, `(x, y) ↦ ‖x - y‖ ^ 2` is conditionally negative
definite. -/
theorem isConditionallyNegDef_norm_sub_sq : IsConditionallyNegDef (fun x y : V ↦ ‖x - y‖ ^ 2) := by
  refine ⟨fun x y ↦ by dsimp only; rw [norm_sub_rev], fun n x c hc ↦ ?_⟩
  have hsep := (isConditionallyNegDef_add_sep (fun v : V ↦ ‖v‖ ^ 2)).fin_sum_nonpos x hc
  have hgram : (∑ i, ∑ j, c i * c j * ⟪x i, x j⟫) = ‖∑ i, c i • x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hexpand : (∑ i, ∑ j, c i * c j * ‖x i - x j‖ ^ 2) =
      (∑ i, ∑ j, c i * c j * (‖x i‖ ^ 2 + ‖x j‖ ^ 2)) - 2 * ‖∑ i, c i • x i‖ ^ 2 := by
    rw [← hgram, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [norm_sub_sq_real]; ring
  linarith [sq_nonneg ‖∑ i, c i • x i‖]

/-- On any real inner-product space `V`, `(x, y) ↦ ‖x - y‖ ^ 2` is nonnegative and conditionally
negative definite. -/
theorem nonneg_and_isConditionallyNegDef_norm_sub_sq :
    (∀ x y : V, 0 ≤ ‖x - y‖ ^ 2) ∧ IsConditionallyNegDef (fun x y : V ↦ ‖x - y‖ ^ 2) :=
  ⟨fun x y ↦ sq_nonneg ‖x - y‖, isConditionallyNegDef_norm_sub_sq⟩

end HilbertSquaredDistance
section RealWitnesses
/-- Positive witness on `ℝ`: `(x, y) ↦ (x - y) ^ 2` is conditionally negative definite. -/
theorem isConditionallyNegDef_sub_sq : IsConditionallyNegDef (fun x y : ℝ ↦ (x - y) ^ 2) :=
  isConditionallyNegDef_norm_sub_sq.congr fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Negative witness on `ℝ`: `(x, y) ↦ -(x - y) ^ 2` is symmetric but not conditionally negative
definite. -/
theorem not_isConditionallyNegDef_neg_sub_sq :
    ¬ IsConditionallyNegDef (fun x y : ℝ ↦ -(x - y) ^ 2) := by
  intro hK
  have hc : ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 := by simp [Fin.sum_univ_two]
  have hle := hK.fin_sum_nonpos (![0, 1] : Fin 2 → ℝ) hc
  norm_num [Fin.sum_univ_two] at hle

/-- Non-vacuity witness on `ℝ` for `IsConditionallyNegDef`. -/
theorem exists_isConditionallyNegDef_real : ∃ K : ℝ → ℝ → ℝ, IsConditionallyNegDef K :=
  ⟨fun x y ↦ (x - y) ^ 2, isConditionallyNegDef_sub_sq⟩

/-- Non-tautology witness on `ℝ`: a symmetric kernel on `ℝ` failing `IsConditionallyNegDef`. -/
theorem exists_symm_not_isConditionallyNegDef_real :
    ∃ K : ℝ → ℝ → ℝ, (∀ x y, K x y = K y x) ∧ ¬ IsConditionallyNegDef K :=
  ⟨fun x y ↦ -(x - y) ^ 2, fun x y ↦ by ring, not_isConditionallyNegDef_neg_sub_sq⟩

end RealWitnesses
/-! ### Schoenberg's exponential kernel theorem -/
section SchoenbergExpKernel
variable {X : Type*}

private lemma posSemidef_gromov_of_isConditionallyNegDef {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (x₀ : X) :
    Matrix.PosSemidef (fun x y : X ↦ -(1 / 2 : ℝ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)) := by
  rw [posSemidef_real_iff_fin]
  refine ⟨fun x y ↦ by rw [hK.symm x y, hK.symm x x₀, hK.symm x₀ y]; ring, fun n x c ↦ ?_⟩
  let S : ℝ := ∑ i, c i
  let x' : Fin (n + 1) → X := Fin.cons x₀ x
  let c' : Fin (n + 1) → ℝ := Fin.cons (-S) c
  have hc' : ∑ p : Fin (n + 1), c' p = 0 := by
    simp only [Fin.sum_univ_succ, c', Fin.cons_zero, Fin.cons_succ, S, neg_add_cancel]
  have hnonpos := hK.fin_sum_nonpos x' hc'
  have hlhs : (∑ p, ∑ q, c' p * c' q * K (x' p) (x' q)) =
      S ^ 2 * K x₀ x₀ - S * (∑ j, c j * K x₀ (x j)) - S * (∑ i, c i * K (x i) x₀) +
        ∑ i, ∑ j, c i * c j * K (x i) (x j) := by
    simp only [Fin.sum_univ_succ, x', c', Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
    have h1 : (∑ i, c i * -S * K (x i) x₀) = -S * ∑ i, c i * K (x i) x₀ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ j, -S * c j * K x₀ (x j)) = -S * ∑ j, c j * K x₀ (x j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]; ring
  have hrhs : (-2 * ∑ i, ∑ j,
        c i * c j * (-(1 / 2 : ℝ) * (K (x i) (x j) - K (x i) x₀ - K x₀ (x j) + K x₀ x₀))) =
      (∑ i, ∑ j, c i * c j * K (x i) (x j)) - S * (∑ i, c i * K (x i) x₀) -
        S * (∑ j, c j * K x₀ (x j)) + S ^ 2 * K x₀ x₀ := by
    have hterm (i j : Fin n) : -2 * (c i * c j *
          (-(1 / 2 : ℝ) * (K (x i) (x j) - K (x i) x₀ - K x₀ (x j) + K x₀ x₀))) =
        c i * c j * K (x i) (x j) - (c i * K (x i) x₀) * c j -
          c i * (c j * K x₀ (x j)) + c i * (c j * K x₀ x₀) := by ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp only [S]; ring
  linarith

private lemma posSemidef_exp_of_posSemidef_real {A : X → X → ℝ} (hA : Matrix.PosSemidef A) :
    Matrix.PosSemidef (fun x y : X ↦ Real.exp (A x y)) := by
  have hsymm (x y : X) : A x y = A y x := (posSemidef_real_iff_fin.mp hA).1 x y
  rw [posSemidef_real_iff_fin]
  refine ⟨fun x y ↦ by rw [hsymm x y], fun n x c ↦ ?_⟩
  have hpow (m : ℕ) : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * (A (x i) (x j)) ^ m :=
    (posSemidef_real_iff_fin.mp (hA.hadamard_pow m)).2 n x c
  have hpart (N : ℕ) : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * ∑ m ∈ Finset.range N, (A (x i) (x j)) ^ m / (m.factorial : ℝ) := by
    have hlhs_eq : (∑ i : Fin n, ∑ j : Fin n, c i * c j *
          ∑ m ∈ Finset.range N, (A (x i) (x j)) ^ m / (m.factorial : ℝ)) =
        ∑ i : Fin n, ∑ m ∈ Finset.range N,
          (m.factorial : ℝ)⁻¹ * ∑ j : Fin n, c i * c j * (A (x i) (x j)) ^ m := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [div_eq_inv_mul]; ring
    have hswap : (∑ i : Fin n, ∑ m ∈ Finset.range N,
          (m.factorial : ℝ)⁻¹ * ∑ j : Fin n, c i * c j * (A (x i) (x j)) ^ m) =
        ∑ m ∈ Finset.range N,
          ((m.factorial : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, c i * c j * (A (x i) (x j)) ^ m) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hlhs_eq, hswap]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hpow m)
  have hlim : Tendsto
      (fun N : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, c i * c j *
        ∑ m ∈ Finset.range N, (A (x i) (x j)) ^ m / (m.factorial : ℝ))
      atTop (𝓝 (∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.exp (A (x i) (x j)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (A (x i) (x j))).tendsto_sum_nat
  exact ge_of_tendsto hlim (Eventually.of_forall hpart)

/-- Real-valued positive semidefiniteness of `Real.exp (-(t * K x y))` for conditionally
negative-definite `K` and `t ≥ 0`. -/
theorem IsConditionallyNegDef.posSemidef_real_exp_of_nonneg {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * K x y))) := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let B : X → X → ℝ := fun x y ↦ -(1 / 2 : ℝ) * (K x y - K x x₀ - K x₀ y + K x₀ x₀)
    have hB : Matrix.PosSemidef (fun x y : X ↦ 2 * t * B x y) := by
      have hsmul := (posSemidef_gromov_of_isConditionallyNegDef hK x₀).smul
        (mul_nonneg zero_le_two ht)
      have heq : (2 * t) • Matrix.of B = fun x y : X ↦ 2 * t * B x y := by
        ext x y; simp [Matrix.smul_apply, smul_eq_mul]
      exact heq ▸ hsmul
    have hexpB := posSemidef_exp_of_posSemidef_real hB
    let g : X → ℝ := fun x ↦ Real.exp (t * K x₀ x₀ / 2 - t * K x x₀)
    have hhad := (Matrix.posSemidef_vecMulVec_star_self g).hadamard hexpB
    have heq : Matrix.vecMulVec (star g) g ⊙
          Matrix.of (fun x y : X ↦ Real.exp (2 * t * B x y)) =
        fun x y : X ↦ Real.exp (-(t * K x y)) := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.of_apply, g, star_trivial,
        ← Real.exp_add]
      congr 1; dsimp only [B]; rw [hK.symm y x₀]; ring
    exact heq ▸ hhad
  · have : IsEmpty X := not_nonempty_iff.mp hX
    exact Matrix.posSemidef_ofReal_iff.mp (posSemidef_of_isEmpty _)

/-- **Forward direction of Schoenberg's exponential kernel theorem (`t ≥ 0`).** -/
theorem IsConditionallyNegDef.posSemidef_exp_of_nonneg {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)) :=
  Matrix.posSemidef_ofReal_iff.mpr (hK.posSemidef_real_exp_of_nonneg ht)

/-- **Forward direction of Schoenberg's exponential kernel theorem (`t > 0`).** -/
theorem IsConditionallyNegDef.posSemidef_exp_of_pos {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)) :=
  hK.posSemidef_exp_of_nonneg ht.le

/-- **Reverse direction of Schoenberg's exponential kernel theorem.** If
`(x, y) ↦ (Real.exp (-(t * K x y)) : ℂ)` is positive semidefinite for every `t > 0`, then `K` is
conditionally negative definite. -/
theorem isConditionallyNegDef_of_posSemidef_exp {K : X → X → ℝ}
    (hexp : ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ))) :
    IsConditionallyNegDef K := by
  have hsymm (x y : X) : K x y = K y x := by
    linarith [Real.exp_injective
      ((posSemidef_real_iff_fin.mp (Matrix.posSemidef_ofReal_iff.mp (hexp 1 one_pos))).1 x y)]
  refine ⟨hsymm, fun n x c hc ↦ ?_⟩
  have hzero_sum : ∑ i, ∑ j, c i * c j = 0 := by
    have hfac : (∑ i, ∑ j, c i * c j) = (∑ i, c i) * (∑ j, c j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfac, hc, zero_mul]
  have hquot_nonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ ∑ i, ∑ j, c i * c j * ((Real.exp (-(t * K (x i) (x j))) - 1) / t) := by
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hpsd :=
      (posSemidef_real_iff_fin.mp (Matrix.posSemidef_ofReal_iff.mp (hexp t ht_pos))).2 n x c
    have heq : ((∑ i, ∑ j, c i * c j * Real.exp (-(t * K (x i) (x j)))) - ∑ i, ∑ j, c i * c j) /
          t = ∑ i, ∑ j, c i * c j * ((Real.exp (-(t * K (x i) (x j))) - 1) / t) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← heq, hzero_sum, sub_zero]; exact div_nonneg hpsd ht_pos.le
  have hlim : Tendsto
      (fun t : ℝ ↦ ∑ i, ∑ j, c i * c j * ((Real.exp (-(t * K (x i) (x j))) - 1) / t))
      (𝓝[>] 0) (𝓝 (∑ i, ∑ j, c i * c j * (-K (x i) (x j)))) := by
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul ?_
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * K (x i) (x j)))) (-K (x i) (x j)) 0 := by
      simpa using ((hasDerivAt_mul_const (K (x i) (x j))).neg).exp (x := 0)
    simpa only [zero_add, Real.exp_zero, neg_zero, zero_mul, smul_eq_mul, inv_mul_eq_div] using
      hd.tendsto_slope_zero_right
  have hge := ge_of_tendsto hlim hquot_nonneg
  have hneg : (∑ i, ∑ j, c i * c j * (-K (x i) (x j))) = -∑ i, ∑ j, c i * c j * K (x i) (x j) := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Schoenberg's exponential kernel theorem (`List.TFAE`).** -/
theorem schoenberg_exp_kernel_tfae (K : X → X → ℝ) :
    [IsConditionallyNegDef K,
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)),
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ))].TFAE := by
  tfae_have 1 → 3 := fun hK _ ht ↦ hK.posSemidef_exp_of_nonneg ht
  tfae_have 3 → 2 := fun h t ht ↦ h t ht.le
  tfae_have 2 → 1 := isConditionallyNegDef_of_posSemidef_exp
  tfae_finish

/-- **Schoenberg's exponential kernel theorem (`t > 0`, complex kernel).** -/
theorem isConditionallyNegDef_iff_posSemidef_exp_pos {K : X → X → ℝ} :
    IsConditionallyNegDef K ↔
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)) :=
  (schoenberg_exp_kernel_tfae K).out 1 2

/-- **Schoenberg's exponential kernel theorem (`t ≥ 0`, complex kernel).** -/
theorem isConditionallyNegDef_iff_posSemidef_exp_nonneg {K : X → X → ℝ} :
    IsConditionallyNegDef K ↔
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)) :=
  (schoenberg_exp_kernel_tfae K).out 1 3

/-- Positive semidefiniteness of `(x, y) ↦ (Real.exp (-(t * K x y)) : ℂ)` for `t > 0` vs `t ≥ 0`. -/
theorem posSemidef_exp_pos_iff_posSemidef_exp_nonneg {K : X → X → ℝ} :
    (∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ))) ↔
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ (Real.exp (-(t * K x y)) : ℂ)) :=
  (schoenberg_exp_kernel_tfae K).out 2 3

/-- **Schoenberg's exponential kernel theorem (`t > 0`, real kernel).** -/
theorem isConditionallyNegDef_iff_posSemidef_real_exp_pos {K : X → X → ℝ} :
    IsConditionallyNegDef K ↔
      ∀ t : ℝ, 0 < t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * K x y))) :=
  isConditionallyNegDef_iff_posSemidef_exp_pos.trans <|
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Matrix.posSemidef_ofReal_iff

/-- **Schoenberg's exponential kernel theorem (`t ≥ 0`, real kernel).** -/
theorem isConditionallyNegDef_iff_posSemidef_real_exp_nonneg {K : X → X → ℝ} :
    IsConditionallyNegDef K ↔
      ∀ t : ℝ, 0 ≤ t → Matrix.PosSemidef (fun x y : X ↦ Real.exp (-(t * K x y))) :=
  isConditionallyNegDef_iff_posSemidef_exp_nonneg.trans <|
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ Matrix.posSemidef_ofReal_iff

end SchoenbergExpKernel
/-! ### Stability under completely monotone and Bernstein functions -/
section BernsteinComposition
section GeneralCarrier
variable {X : Type*}

/-- **Completely monotone composition with a nonnegative conditionally negative-definite kernel
(real form).** -/
theorem IsContinuousCompletelyMonotoneOnIoi.posSemidef_real_comp_isConditionallyNegDef
    {f : ℝ → ℝ} (hf : IsContinuousCompletelyMonotoneOnIoi f) {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (hKnonneg : ∀ x y, 0 ≤ K x y) :
    Matrix.PosSemidef (fun x y : X ↦ f (K x y)) := by
  rw [posSemidef_real_iff_fin]
  refine ⟨fun x y ↦ by rw [hK.symm x y], fun n x c ↦ ?_⟩
  let μ : Measure ℝ≥0 := bernsteinMeasure f
  have hterm (i j : Fin n) : c i * c j * f (K (x i) (x j)) =
      ∫ p : ℝ≥0, c i * c j * Real.exp (-((p : ℝ) * K (x i) (x j))) ∂μ := by
    rw [← laplaceTransform_bernsteinMeasure hf (hKnonneg (x i) (x j)), laplaceTransform_apply,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [mul_comm (K (x i) (x j)) (p : ℝ)])
  simp_rw [hterm]
  have hint (i j : Fin n) :
      Integrable (fun p : ℝ≥0 ↦ c i * c j * Real.exp (-((p : ℝ) * K (x i) (x j)))) μ :=
    ((integrable_exp_neg_mul μ (hKnonneg (x i) (x j))).const_mul (c i * c j)).congr
      (.of_forall fun p ↦ by simp only [mul_comm (K (x i) (x j)) (p : ℝ)])
  simp_rw [← integral_finsetSum Finset.univ fun j _ ↦ hint _ j]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact integral_nonneg fun p ↦
    (posSemidef_real_iff_fin.mp (hK.posSemidef_real_exp_of_nonneg p.coe_nonneg)).2 n x c

/-- **Completely monotone composition with a nonnegative conditionally negative-definite kernel
(complex form).** -/
theorem IsContinuousCompletelyMonotoneOnIoi.posSemidef_comp_isConditionallyNegDef
    {f : ℝ → ℝ} (hf : IsContinuousCompletelyMonotoneOnIoi f) {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (hKnonneg : ∀ x y, 0 ≤ K x y) :
    Matrix.PosSemidef (fun x y : X ↦ (f (K x y) : ℂ)) :=
  Matrix.posSemidef_ofReal_iff.mpr (hf.posSemidef_real_comp_isConditionallyNegDef hK hKnonneg)

/-- **Bernstein composition preserves conditional negative definiteness.** -/
theorem IsBernsteinFunction.isConditionallyNegDef_comp {g : ℝ → ℝ}
    (hg : IsBernsteinFunction g) {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (hKnonneg : ∀ x y, 0 ≤ K x y) :
    IsConditionallyNegDef (fun x y : X ↦ g (K x y)) := by
  rw [isConditionallyNegDef_iff_posSemidef_exp_nonneg]
  exact fun t ht ↦ posSemidef_congr_fun
    ((hg.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul ht).posSemidef_comp_isConditionallyNegDef
      hK hKnonneg) fun _ _ ↦ by simp only [neg_mul]

/-- **Bernstein composition preserves nonnegativity and conditional negative definiteness.** -/
theorem IsBernsteinFunction.nonneg_and_isConditionallyNegDef_comp {g : ℝ → ℝ}
    (hg : IsBernsteinFunction g) {K : X → X → ℝ}
    (hK : IsConditionallyNegDef K) (hKnonneg : ∀ x y, 0 ≤ K x y) :
    (∀ x y : X, 0 ≤ g (K x y)) ∧ IsConditionallyNegDef (fun x y : X ↦ g (K x y)) :=
  ⟨fun x y ↦ hg.nonneg (hKnonneg x y), hg.isConditionallyNegDef_comp hK hKnonneg⟩

end GeneralCarrier
section FractionalPower
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On any real inner-product space `V`, `(x, y) ↦ ‖x - y‖ ^ β` is conditionally negative definite
for every `β ∈ (0, 2]`. -/
theorem isConditionallyNegDef_norm_sub_rpow {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    IsConditionallyNegDef (fun x y : V ↦ ‖x - y‖ ^ β) := by
  refine ((isBernsteinFunction_rpow (by linarith : 0 ≤ β / 2) (by linarith : β / 2 ≤ 1))
    |>.isConditionallyNegDef_comp (isConditionallyNegDef_norm_sub_sq (V := V))
      fun x y ↦ sq_nonneg ‖x - y‖).congr fun x y ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring

/-- For `β ∈ (0, 2]` and `t ≥ 0`, `(x, y) ↦ Real.exp (-(t * ‖x - y‖ ^ β))` is positive
semidefinite on any real inner-product space `V`. -/
theorem posSemidef_real_exp_neg_mul_norm_sub_rpow {β t : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (ht : 0 ≤ t) :
    Matrix.PosSemidef (fun x y : V ↦ Real.exp (-(t * ‖x - y‖ ^ β))) :=
  (isConditionallyNegDef_norm_sub_rpow hβ₀ hβ₂).posSemidef_real_exp_of_nonneg ht

/-- For `β ∈ (0, 2]` and `t ≥ 0`, `(x, y) ↦ (Real.exp (-(t * ‖x - y‖ ^ β)) : ℂ)` is positive
semidefinite on any real inner-product space `V`. -/
theorem posSemidef_exp_neg_mul_norm_sub_rpow {β t : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (ht : 0 ≤ t) :
    Matrix.PosSemidef (fun x y : V ↦ (Real.exp (-(t * ‖x - y‖ ^ β)) : ℂ)) :=
  (isConditionallyNegDef_norm_sub_rpow hβ₀ hβ₂).posSemidef_exp_of_nonneg ht

/-- For `β ∈ (0, 2]` and `t ≥ 0`, `x ↦ (Real.exp (-(t * ‖x‖ ^ β)) : ℂ)` is
translation-positive-definite on any real inner-product space `V`. -/
theorem isPositiveDefiniteSub_exp_neg_mul_norm_rpow {β t : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) (ht : 0 ≤ t) :
    IsPositiveDefiniteSub (fun x : V ↦ (Real.exp (-(t * ‖x‖ ^ β)) : ℂ)) :=
  IsPositiveDefiniteSub.of_posSemidef (posSemidef_exp_neg_mul_norm_sub_rpow hβ₀ hβ₂ ht)

end FractionalPower
end BernsteinComposition
/-! ### Schoenberg's radial positive-definiteness theorem -/
section SchoenbergRadial

/-- If `f` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`, then on any seminormed
group `V` the radial function `x ↦ f (‖x‖ ^ 2)` is continuous. -/
theorem IsContinuousCompletelyMonotoneOnIoi.continuous_norm_sq {V : Type*}
    [SeminormedAddCommGroup V] {f : ℝ → ℝ} (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    Continuous (fun x : V ↦ f (‖x‖ ^ 2)) :=
  hf.continuousOn.comp_continuous (continuous_norm.pow 2) fun x ↦ sq_nonneg ‖x‖

section RadialForward
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {f : ℝ → ℝ}

/-- If `f` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`, then on any real
inner-product space `V` `(x, y) ↦ (f (‖x - y‖ ^ 2) : ℂ)` is positive semidefinite. -/
theorem IsContinuousCompletelyMonotoneOnIoi.posSemidef_norm_sub_sq
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    Matrix.PosSemidef (fun x y : V ↦ (f (‖x - y‖ ^ 2) : ℂ)) :=
  hf.posSemidef_comp_isConditionallyNegDef isConditionallyNegDef_norm_sub_sq
    fun x y ↦ sq_nonneg ‖x - y‖

/-- If `f` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`, then on any real
inner-product space `V` `x ↦ (f (‖x‖ ^ 2) : ℂ)` is translation-positive-definite. -/
theorem IsContinuousCompletelyMonotoneOnIoi.isPositiveDefiniteSub_norm_sq
    (hf : IsContinuousCompletelyMonotoneOnIoi f) :
    IsPositiveDefiniteSub (fun x : V ↦ (f (‖x‖ ^ 2) : ℂ)) :=
  IsPositiveDefiniteSub.of_posSemidef hf.posSemidef_norm_sub_sq

end RadialForward

private lemma norm_sqrt_smul_unit_sq {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖Real.sqrt r • u‖ ^ 2 = r := by
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), hu, mul_one, Real.sq_sqrt hr]

private lemma continuousWithinAt_zero_of_continuous_norm_sq {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {u : V} (hu : ‖u‖ = 1) {f : ℝ → ℝ}
    (hcont : Continuous (fun x : V ↦ f (‖x‖ ^ 2))) : ContinuousWithinAt f (Ici 0) 0 :=
  (((hcont.comp (by fun_prop : Continuous fun r : ℝ ↦ Real.sqrt r • u)).continuousOn).congr
    fun _ hr ↦ by simp only [Function.comp_apply, norm_sqrt_smul_unit_sq hu hr])
    |>.continuousWithinAt (mem_Ici.mpr le_rfl)

/-- **Dimension-asymptotic converse of Schoenberg's radial theorem.** -/
theorem isContinuousCompletelyMonotoneOnIoi_of_posSemidef_euclidean {f : ℝ → ℝ}
    (hc0 : ContinuousWithinAt f (Ici 0) 0)
    (hpsd : ∀ d : ℕ, Matrix.PosSemidef
      (fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ))) :
    IsContinuousCompletelyMonotoneOnIoi f := by
  rw [isContinuousCompletelyMonotoneOnIoi_iff_posSemidef]
  refine ⟨hc0, ?_, ?_⟩
  · have hF : IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin 1) ↦ (f (‖x‖ ^ 2) : ℂ)) :=
      IsPositiveDefiniteSub.of_posSemidef (hpsd 1)
    have he0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0
    refine isBounded_iff_forall_norm_le.mpr ⟨f 0, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    simpa only [norm_sqrt_smul_unit_sq he0 hr, Complex.norm_real, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_re] using
      hF.norm_apply_le_map_zero_re (Real.sqrt r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  · rw [posSemidef_additiveHankelKernel_iff_real_sum]
    intro n c t
    let S₀ : ℝ := ∑ i : Fin n, ∑ j : Fin n, c i * c j * f ((t i : ℝ) + (t j : ℝ))
    let D : ℝ := ∑ i : Fin n, c i ^ 2 * (f 0 - f ((t i : ℝ) + (t i : ℝ)))
    have hM_nonneg (m : ℕ) : 0 ≤ S₀ + (1 / ((m : ℝ) + 1)) * D := by
      set M : ℕ := m + 1
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      let e : Fin n × Fin M ≃ Fin (n * M) := finProdFinEquiv
      let u : Fin (n * M) → EuclideanSpace ℝ (Fin (n * M)) :=
        fun k ↦ EuclideanSpace.single k (1 : ℝ)
      have hu : Orthonormal ℝ u := EuclideanSpace.orthonormal_single
      let v : Fin n × Fin M → EuclideanSpace ℝ (Fin (n * M)) :=
        fun p ↦ Real.sqrt (t p.1 : ℝ) • u (e p)
      let w : Fin n × Fin M → ℝ := fun p ↦ c p.1 / (M : ℝ)
      have hdist (p q : Fin n × Fin M) :
          f (‖v p - v q‖ ^ 2) = f ((t p.1 : ℝ) + (t q.1 : ℝ)) +
            if p = q then f 0 - f ((t p.1 : ℝ) + (t p.1 : ℝ)) else 0 := by
        by_cases hpq : p = q
        · subst hpq; simp
        · simp only [hpq, ↓reduceIte, add_zero]
          have horth : ⟪v p, v q⟫ = 0 := by
            simp only [v, real_inner_smul_left, real_inner_smul_right,
              hu.inner_eq_zero (e.injective.ne hpq), mul_zero]
          rw [norm_sub_sq_real, horth, norm_sqrt_smul_unit_sq (hu.norm_eq_one (e p))
            (t p.1).coe_nonneg, norm_sqrt_smul_unit_sq (hu.norm_eq_one (e q)) (t q.1).coe_nonneg]
          ring_nf
      refine ((posSemidef_iff_finite_sum.mp (Matrix.posSemidef_ofReal_iff.mp (hpsd (n * M)))).2 v w)
        |>.trans_eq ?_
      have hrew (p q : Fin n × Fin M) :
          star (w p) * f (‖v p - v q‖ ^ 2) * w q =
            (c p.1 / (M : ℝ)) * (c q.1 / (M : ℝ)) * f ((t p.1 : ℝ) + (t q.1 : ℝ)) +
              if p = q then (c p.1 / (M : ℝ)) ^ 2 * (f 0 - f ((t p.1 : ℝ) + (t p.1 : ℝ)))
              else 0 := by
        rw [star_trivial, hdist p q]; dsimp only [w]
        split_ifs with hpq <;> [subst hpq; skip] <;> ring
      simp_rw [hrew, Finset.sum_add_distrib]
      congr 1
      · simp only [S₀, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hM_ne]
      · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fintype.sum_prod_type,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hM_cast : ((m : ℝ) + 1) = (M : ℝ) := by simp [M]
        rw [hM_cast]; dsimp only [D]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hM_ne]
    have hlim : Tendsto (fun m : ℕ ↦ S₀ + (1 / ((m : ℝ) + 1)) * D) atTop (𝓝 S₀) := by
      simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := S₀)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul (tendsto_const_nhds (x := D)))
    exact ge_of_tendsto hlim (Eventually.of_forall hM_nonneg)

/-- **Schoenberg's radial positive-definiteness theorem (`List.TFAE`).** -/
theorem schoenberg_radial_tfae (f : ℝ → ℝ) :
    [IsContinuousCompletelyMonotoneOnIoi f,
      ∃ μ : Measure ℝ≥0, RepresentsLaplace μ f,
      ContinuousWithinAt f (Ici 0) 0 ∧ ∀ d : ℕ, Matrix.PosSemidef
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ)),
      ∀ d : ℕ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) ∧
        IsPositiveDefiniteSub
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (‖x‖ ^ 2) : ℂ))].TFAE := by
  tfae_have 1 ↔ 2 := hausdorff_bernstein_widder f
  tfae_have 1 → 4 := fun hf d ↦ ⟨hf.continuous_norm_sq, hf.isPositiveDefiniteSub_norm_sq⟩
  tfae_have 4 → 3 := fun hd ↦
    ⟨continuousWithinAt_zero_of_continuous_norm_sq
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).norm_eq_one 0) (hd 1).1,
      fun d ↦ (hd d).2.posSemidef⟩
  tfae_have 3 → 1 := fun ⟨hc0, hpsd⟩ ↦
    isContinuousCompletelyMonotoneOnIoi_of_posSemidef_euclidean hc0 hpsd
  tfae_finish

/-- **Schoenberg's radial kernel characterization across all Euclidean dimensions.** -/
theorem isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_euclidean {f : ℝ → ℝ} :
    IsContinuousCompletelyMonotoneOnIoi f ↔ ContinuousWithinAt f (Ici 0) 0 ∧
      ∀ d : ℕ, Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ)) :=
  (schoenberg_radial_tfae f).out 1 3

/-- **Schoenberg's radial function characterization across all Euclidean dimensions.** -/
theorem isContinuousCompletelyMonotoneOnIoi_iff_isPositiveDefiniteSub_euclidean {f : ℝ → ℝ} :
    IsContinuousCompletelyMonotoneOnIoi f ↔
      ∀ d : ℕ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) ∧
        IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (‖x‖ ^ 2) : ℂ)) :=
  (schoenberg_radial_tfae f).out 1 4

/-- Finite-measure Laplace representation iff radial kernel positive semidefiniteness across all
Euclidean dimensions. -/
theorem exists_representsLaplace_iff_posSemidef_euclidean {f : ℝ → ℝ} :
    (∃ μ : Measure ℝ≥0, RepresentsLaplace μ f) ↔ ContinuousWithinAt f (Ici 0) 0 ∧
      ∀ d : ℕ, Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ)) :=
  (schoenberg_radial_tfae f).out 2 3

/-- Finite-measure Laplace representation iff radial continuity and translation-positive
definiteness across all Euclidean dimensions. -/
theorem exists_representsLaplace_iff_isPositiveDefiniteSub_euclidean {f : ℝ → ℝ} :
    (∃ μ : Measure ℝ≥0, RepresentsLaplace μ f) ↔
      ∀ d : ℕ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) ∧
        IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (‖x‖ ^ 2) : ℂ)) :=
  (schoenberg_radial_tfae f).out 2 4

/-- Radial kernel positive semidefiniteness with right-continuity at `0` iff radial continuity and
translation-positive-definiteness across all Euclidean dimensions. -/
theorem posSemidef_euclidean_iff_isPositiveDefiniteSub_euclidean {f : ℝ → ℝ} :
    (ContinuousWithinAt f (Ici 0) 0 ∧ ∀ d : ℕ, Matrix.PosSemidef
        (fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ))) ↔
      ∀ d : ℕ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) ∧
        IsPositiveDefiniteSub (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (‖x‖ ^ 2) : ℂ)) :=
  (schoenberg_radial_tfae f).out 3 4

section InfiniteDimensional
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def linearIsometryOfOrthonormal {d : ℕ} {u : Fin d → H} (hu : Orthonormal ℝ u) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] H where
  toLinearMap :=
    { toFun := fun x ↦ ∑ i : Fin d, x i • u i
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| calc
    ‖∑ i : Fin d, x i • u i‖ ^ 2 = ⟪∑ i : Fin d, x i • u i, ∑ i : Fin d, x i • u i⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∑ i : Fin d, starRingEnd ℝ (x i) * x i := hu.inner_sum x x Finset.univ
    _ = ∑ i : Fin d, ‖x i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
      rw [starRingEnd_apply, star_trivial, ← sq, Real.norm_eq_abs, sq_abs]
    _ = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm

/-- **Infinite-dimensional Schoenberg theorem (kernel form).** Completeness of `H` is not
required. -/
theorem isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_norm_sub_sq
    (hH : ¬ FiniteDimensional ℝ H) {f : ℝ → ℝ} :
    IsContinuousCompletelyMonotoneOnIoi f ↔ ContinuousWithinAt f (Ici 0) 0 ∧
      Matrix.PosSemidef (fun x y : H ↦ (f (‖x - y‖ ^ 2) : ℂ)) := by
  refine ⟨fun hf ↦ ⟨hf.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl),
      hf.posSemidef_norm_sub_sq⟩, fun ⟨hc0, hpsdH⟩ ↦ ?_⟩
  refine isContinuousCompletelyMonotoneOnIoi_of_posSemidef_euclidean hc0 fun d ↦ ?_
  obtain ⟨u, hu⟩ := exists_orthonormal_fin_of_not_finiteDimensional hH d
  let ι := linearIsometryOfOrthonormal hu
  have hsub := hpsdH.submatrix ι
  have heq : (Matrix.of fun x y : H ↦ (f (‖x - y‖ ^ 2) : ℂ)).submatrix ι ι =
      fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (‖x - y‖ ^ 2) : ℂ) := by
    ext x y; simp only [Matrix.submatrix_apply, Matrix.of_apply, ← map_sub, LinearIsometry.norm_map]
  exact heq ▸ hsub

/-- **Infinite-dimensional Schoenberg theorem (translation-positive-definite form).** -/
theorem isContinuousCompletelyMonotoneOnIoi_iff_isPositiveDefiniteSub_norm_sq
    (hH : ¬ FiniteDimensional ℝ H) {f : ℝ → ℝ} :
    IsContinuousCompletelyMonotoneOnIoi f ↔
      Continuous (fun x : H ↦ f (‖x‖ ^ 2)) ∧
        IsPositiveDefiniteSub (fun x : H ↦ (f (‖x‖ ^ 2) : ℂ)) := by
  rw [isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_norm_sub_sq hH]
  refine ⟨fun ⟨hc0, hpsd⟩ ↦ ?_, fun ⟨hcont, hpd⟩ ↦ ?_⟩
  · have hf := (isContinuousCompletelyMonotoneOnIoi_iff_posSemidef_norm_sub_sq hH).mpr ⟨hc0, hpsd⟩
    exact ⟨hf.continuous_norm_sq, hf.isPositiveDefiniteSub_norm_sq⟩
  · obtain ⟨u, hu⟩ := exists_orthonormal_fin_of_not_finiteDimensional hH 1
    exact ⟨continuousWithinAt_zero_of_continuous_norm_sq (hu.norm_eq_one 0) hcont, hpd.posSemidef⟩

end InfiniteDimensional
end SchoenbergRadial
/-! ### Sharpness of quantifying over all dimensions (`schoenbergCosSqrt`) -/
section FixedDimSharpness

/-- The fixed-dimension Schoenberg counterexample profile `t ↦ cos (√t)` for `t ≥ 0`, extended
continuously by `1` for `t < 0`. -/
noncomputable def schoenbergCosSqrt (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.cos (Real.sqrt t) else 1

/-- Definitional unfolding of `schoenbergCosSqrt`. -/
theorem schoenbergCosSqrt_def (t : ℝ) :
    schoenbergCosSqrt t = if 0 ≤ t then Real.cos (Real.sqrt t) else 1 := by rfl

/-- On `[0, ∞)`, `schoenbergCosSqrt t = Real.cos (Real.sqrt t)`. -/
theorem schoenbergCosSqrt_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    schoenbergCosSqrt t = Real.cos (Real.sqrt t) := by
  simp only [schoenbergCosSqrt_def, ht, ↓reduceIte]

/-- On `(-∞, 0)`, `schoenbergCosSqrt t = 1`. -/
theorem schoenbergCosSqrt_of_neg {t : ℝ} (ht : t < 0) : schoenbergCosSqrt t = 1 := by
  simp only [schoenbergCosSqrt_def, not_le.mpr ht, ↓reduceIte]

/-- At `0`, `schoenbergCosSqrt 0 = 1`. -/
@[simp, grind =]
theorem schoenbergCosSqrt_zero : schoenbergCosSqrt 0 = 1 := by
  rw [schoenbergCosSqrt_of_nonneg le_rfl, Real.sqrt_zero, Real.cos_zero]

/-- On every square `r ^ 2` (`r : ℝ`), `schoenbergCosSqrt (r ^ 2) = Real.cos r`. -/
@[simp, grind =]
theorem schoenbergCosSqrt_sq (r : ℝ) : schoenbergCosSqrt (r ^ 2) = Real.cos r := by
  rw [schoenbergCosSqrt_of_nonneg (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.cos_abs]

/-- At `π²`, `schoenbergCosSqrt (π²) = cos π = -1`. -/
theorem schoenbergCosSqrt_pi_sq : schoenbergCosSqrt (Real.pi ^ 2) = -1 := by
  rw [schoenbergCosSqrt_sq, Real.cos_pi]

/-- `schoenbergCosSqrt` is continuous on all of `ℝ`. -/
theorem continuous_schoenbergCosSqrt : Continuous schoenbergCosSqrt := by
  refine continuous_if_le continuous_const continuous_id
    (Real.continuous_cos.comp Real.continuous_sqrt).continuousOn continuousOn_const ?_
  intro x hx; subst hx; simp

/-- On `EuclideanSpace ℝ (Fin 1)`, `x ↦ schoenbergCosSqrt (‖x‖ ^ 2)` is continuous. -/
theorem continuous_schoenbergCosSqrt_norm_sq :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ schoenbergCosSqrt (‖x‖ ^ 2)) :=
  continuous_schoenbergCosSqrt.comp (continuous_norm.pow 2)

/-- On `EuclideanSpace ℝ (Fin 1)`, `x ↦ (schoenbergCosSqrt (‖x‖ ^ 2) : ℂ)` is
translation-positive-definite (`cos (x₀ - y₀) = cos x₀ cos y₀ + sin x₀ sin y₀`). -/
theorem isPositiveDefiniteSub_schoenbergCosSqrt_norm_sq :
    IsPositiveDefiniteSub
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (schoenbergCosSqrt (‖x‖ ^ 2) : ℂ)) := by
  refine IsPositiveDefiniteSub.of_posSemidef ?_
  have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hadd := (Matrix.posSemidef_vecMulVec_star_self
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (x 0) : ℂ))).add
    (Matrix.posSemidef_vecMulVec_star_self
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.sin (x 0) : ℂ)))
  have heq : Matrix.vecMulVec (star fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (x 0) : ℂ))
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.cos (x 0) : ℂ)) +
        Matrix.vecMulVec (star fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.sin (x 0) : ℂ))
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ (Real.sin (x 0) : ℂ)) =
      fun x y : EuclideanSpace ℝ (Fin 1) ↦ (schoenbergCosSqrt (‖x - y‖ ^ 2) : ℂ) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def,
      Complex.conj_ofReal, hnorm, schoenbergCosSqrt_sq, PiLp.sub_apply, Real.cos_sub]
    push_cast; rfl
  exact heq ▸ hadd

/-- `schoenbergCosSqrt` is not completely monotone on `(0, ∞)` (`schoenbergCosSqrt (π²) = -1`). -/
theorem not_isCompletelyMonotoneOnIoi_schoenbergCosSqrt :
    ¬ IsCompletelyMonotoneOnIoi schoenbergCosSqrt := by
  intro hf
  have hnonneg := hf.nonneg (sq_pos_of_pos Real.pi_pos)
  rw [schoenbergCosSqrt_pi_sq] at hnonneg
  norm_num at hnonneg

/-- `schoenbergCosSqrt` fails `IsContinuousCompletelyMonotoneOnIoi`. -/
theorem not_isContinuousCompletelyMonotoneOnIoi_schoenbergCosSqrt :
    ¬ IsContinuousCompletelyMonotoneOnIoi schoenbergCosSqrt :=
  fun hf ↦ not_isCompletelyMonotoneOnIoi_schoenbergCosSqrt hf.isCompletelyMonotoneOnIoi

/-- **Fixed-dimension sharpness of Schoenberg's radial theorem.** Radial continuity and
translation-positive-definiteness on `EuclideanSpace ℝ (Fin 1)` do not imply complete
monotonicity. -/
theorem sharpness_schoenbergCosSqrt_fin_one :
    Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ schoenbergCosSqrt (‖x‖ ^ 2)) ∧
      IsPositiveDefiniteSub
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (schoenbergCosSqrt (‖x‖ ^ 2) : ℂ)) ∧
      schoenbergCosSqrt (Real.pi ^ 2) = -1 ∧
      ¬ IsContinuousCompletelyMonotoneOnIoi schoenbergCosSqrt ∧
      ¬ IsCompletelyMonotoneOnIoi schoenbergCosSqrt :=
  ⟨continuous_schoenbergCosSqrt_norm_sq, isPositiveDefiniteSub_schoenbergCosSqrt_norm_sq,
    schoenbergCosSqrt_pi_sq, not_isContinuousCompletelyMonotoneOnIoi_schoenbergCosSqrt,
    not_isCompletelyMonotoneOnIoi_schoenbergCosSqrt⟩

end FixedDimSharpness
end TauCeti
